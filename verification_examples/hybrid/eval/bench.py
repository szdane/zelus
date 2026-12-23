#!/usr/bin/env python3
"""Refinement-checking benchmark for the hybrid motivating examples.

Runs the instrumented compiler (ZELUS_VERIFY_STATS) on the existing examples in
verification_examples/hybrid: WARMUP unrecorded runs, then RUNS recorded runs
per example, sequentially. Each run is a fresh `zeluc -verify` process on a copy
of the source in a scratch work directory, so the repository stays clean.

Measured time (total_ms) = wall time of the refinement pass only
(Liquidrefinement.implementation_list), i.e. VC generation + all solver calls.
It excludes parsing, scoping, Hindley-Milner typing, causality/initialization
analyses and code generation. solver_ms = summed wall time of every
`fixpoint` invocation (process spawn + Liquid Fixpoint + its Z3 start-up and
solving; every query starts a fresh fixpoint/Z3, so solver initialization is
INCLUDED, once per query). vcgen_ms = total_ms - solver_ms (VC construction,
.fq serialization, temp-file I/O, console printing to /dev/null).

Usage (from the repository root, after `dune build compiler/zeluc.exe lib/std/stdlib.zci`):
    python3 verification_examples/hybrid/eval/bench.py [--runs 30] [--warmup 5] [--out DIR]
"""
import argparse, csv, json, os, platform, re, shutil, statistics, subprocess, sys, tempfile, time

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", "..", ".."))
HYB = os.path.join(ROOT, "verification_examples", "hybrid")
ZELUC = os.path.join(ROOT, "_build", "default", "compiler", "zeluc.exe")
STDLIB = os.path.join(ROOT, "_build", "default", "lib", "std")

def braking_two_guard(path):
    """The paper's two-guard braking model (Sec. 5.2/9.2). It exists in
    cruisecontrol.zls as the commented-out block "Slower than car in front";
    it is assembled verbatim from that file (constants + block + main)."""
    src = open(os.path.join(HYB, "cruisecontrol.zls")).read()
    consts = re.search(r"^let brake.*?^let security_distance[^\n]*\n", src, re.S | re.M).group(0)
    block = re.search(r"\(\* Slower than car in front \*\)\n(.*?)\n\n+\(\* With max_speed", src, re.S).group(1)
    block = re.sub(r"^\(\* let lead_speed(.*?) \*\)?$", r"let lead_speed\1", block, flags=re.M)
    block = block.replace("in distance, speed, acceleration, acceleration *)",
                          "in distance, speed, acceleration, acceleration")
    block = block.replace("(* let lead_speed", "let lead_speed")
    main = src[src.index("let hybrid main"):]
    open(path, "w").write(consts + block + "\n\n" + main)

# (row id, paper example, source file or generator)
EXAMPLES = [
    ("watertank_vector", "Water Tank", "watertank_vector.zls"),
    ("cruisecontrol_2guard", "Event-Triggered Automatic Braking (paper model)", braking_two_guard),
    ("cruisecontrol", "Event-Triggered Automatic Braking (active code, 3 guards)", "cruisecontrol.zls"),
    ("cruise_control", "Automatic Braking, stationary obstacle (README model)", "cruise_control.zls"),
    ("cruise_p", "Proportional Controller", "cruise_p.zls"),
    ("sawtooth", "Sawtooth Function (increasing, constant reset)", "sawtooth.zls"),
    ("sawtooth_dec", "Sawtooth Function (App. D.1, decreasing, fby reset stream)", "sawtooth_dec.zls"),
    ("bouncing_ball", "Bouncing Ball", "bouncing_ball.zls"),
]

FIELDS = ["total_ms", "solver_ms", "vcgen_ms"]

def run_once(work, name, stats_path, log=None):
    if os.path.exists(stats_path):
        os.remove(stats_path)
    env = dict(os.environ, ZELUS_VERIFY_STATS=stats_path,
               ZELUS_FQ_DUMP_DIR=os.path.join(work, "liquid_failures"))
    t0 = time.perf_counter()
    p = subprocess.run([ZELUC, "-stdlib", STDLIB, "-verify", "-nodeadcode", "-s", "main",
                        name + ".zls"], cwd=work, env=env,
                       stdout=log or subprocess.DEVNULL, stderr=subprocess.STDOUT)
    wall = 1000 * (time.perf_counter() - t0)
    lines = open(stats_path).read().splitlines() if os.path.exists(stats_path) else []
    st = json.loads(lines[-1]) if lines else {}
    return p.returncode, wall, st

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--runs", type=int, default=30)
    ap.add_argument("--warmup", type=int, default=5)
    ap.add_argument("--out", default=os.path.join(HYB, "eval", "results"))
    ap.add_argument("--only", nargs="*")
    a = ap.parse_args()
    os.makedirs(a.out, exist_ok=True)
    work = tempfile.mkdtemp(prefix="zelus_bench_")
    raw = open(os.path.join(a.out, "raw_timings.csv"), "w", newline="")
    w = csv.writer(raw)
    cols = ["example", "phase", "run", "exit_code", "status", "total_ms", "solver_ms", "vcgen_ms",
            "process_wall_ms", "queries", "quiet_queries", "quiet_accepted", "failed", "constraints",
            "darboux_atoms", "di_atoms", "cut_checks", "guarded_segments"]
    w.writerow(cols)
    summary = []
    for rid, label, src in EXAMPLES:
        if a.only and rid not in a.only:
            continue
        dst = os.path.join(work, rid + ".zls")
        if callable(src):
            src(dst)
        else:
            shutil.copy(os.path.join(HYB, src), dst)
        shutil.copy(dst, os.path.join(a.out, rid + ".zls"))  # exact source measured
        with open(os.path.join(a.out, rid + ".log"), "w") as log:  # one full log
            run_once(work, rid, os.path.join(work, "s.json"), log)
        meas = []
        for i in range(a.warmup + a.runs):
            phase = "warmup" if i < a.warmup else "measured"
            code, wall, st = run_once(work, rid, os.path.join(work, "s.json"))
            w.writerow([rid, phase, i - a.warmup if phase == "measured" else i, code,
                        st.get("status")] + [st.get(c) for c in FIELDS] + [round(wall, 3)] +
                       [st.get(c) for c in cols[9:]])
            raw.flush()
            if phase == "measured":
                meas.append(st)
            print(f"{rid} {phase} {i} exit={code} total={st.get('total_ms')}", file=sys.stderr)
        row = {"example": rid, "label": label, "status": meas[0]["status"], "n": len(meas)}
        for c in FIELDS:
            xs = [m[c] for m in meas]
            row[c + "_mean"] = statistics.mean(xs)
            row[c + "_sd"] = statistics.stdev(xs) if len(xs) > 1 else 0.0
            row[c + "_median"] = statistics.median(xs)
        for c in cols[9:]:
            row[c] = meas[0][c]
        summary.append(row)
    raw.close()
    with open(os.path.join(a.out, "summary.csv"), "w", newline="") as f:
        dw = csv.DictWriter(f, fieldnames=list(summary[0].keys()))
        dw.writeheader(); dw.writerows(summary)
    shutil.rmtree(work, ignore_errors=True)

if __name__ == "__main__":
    main()
