#!/usr/bin/env python3
"""Per-test view of the hybrid regression suite (test/hybrid_good, test/hybrid_bad).

Mirrors test/hybrid_typing.ml's oracle, one isolated `zeluc -verify` process
per file: a valid test must be accepted (exit 0); an invalid test must be
rejected by a refinement-checker Failure whose message contains the marker
written in the file's first comment (e.g. "T2-1-establish"). Any other outcome
(acceptance, a different premise, a parser/typing error, a crash, a missing
solver) is reported as unexpected. Each test is assigned exactly ONE category.

Usage (repository root): python3 verification_examples/hybrid/eval/regress.py [--out DIR]
"""
import argparse, csv, os, re, shutil, subprocess, tempfile

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", "..", ".."))
ZELUC = os.path.join(ROOT, "_build", "default", "compiler", "zeluc.exe")
STDLIB = os.path.join(ROOT, "_build", "default", "lib", "std")

# One category per invalid test (primary feature exercised).
CATEGORY = {
    # unsafe initializer: T1 entry obligation
    "initial_safety": "Unsafe initializer", "initial_invariant": "Unsafe initializer",
    "main": "Unsafe initializer", "darboux_initial": "Unsafe initializer",
    "vector_initial_invariant": "Unsafe initializer",
    # unsafe reset: T2 entry obligation
    "reset_safety": "Unsafe reset", "reset_invariant": "Unsafe reset",
    "darboux_reset": "Unsafe reset", "bounce_energy_increase": "Unsafe reset",
    "vector_reset_safety": "Unsafe reset", "cubic_crossing_reset": "Unsafe reset",
    # reset stream whose (missing or first-instant-only) refinement does not
    # constrain every sampled value, so the reset is not shown safe
    "stream_unannotated": "Unsafe reset", "stream_first_instant": "Unsafe reset",
    # invalid Darboux cofactor
    "darboux_wrong_cofactor": "Invalid Darboux cofactor",
    "darboux_incorrect_hint": "Invalid Darboux cofactor",
    "darboux_equality": "Invalid Darboux cofactor",
    # circular reasoning (self/forward cut, hint, or safety at the flow state)
    "cut_self_assumption": "Circular invariant reasoning",
    "cut_forward_assumption": "Circular invariant reasoning",
    "darboux_self_assumption": "Circular invariant reasoning",
    "vector_flow": "Circular invariant reasoning",
    # invalid differential invariant (not preserved by the flow)
    "flow": "Invalid differential invariant", "reset_flow": "Invalid differential invariant",
    # inactive zero-crossing guard (stationary / outward at entry)
    "stationary_boundary": "Inactive zero-crossing guard",
    "outward_boundary": "Inactive zero-crossing guard",
    "vector_reset_flow": "Inactive zero-crossing guard",
    # invariant + domain too weak for safety
    "bridge": "Insufficient invariant (bridge)", "reset_bridge": "Insufficient invariant (bridge)",
    "stream_bridge": "Insufficient invariant (bridge)",
    # reset stream whose fby refinement is not inductive (T-FBY base / step)
    "stream_base": "Invalid reset stream (fby)", "stream_step": "Invalid reset stream (fby)",
    # exported safety too weak for the declared return type (T3)
    "body": "Unsafe return (T3)", "vector_body": "Unsafe return (T3)",
    # outside the supported fragment / missing annotations
    "initial_self_reference": "Ill-formed or unsupported annotation",
    "vector_initial_self_reference": "Ill-formed or unsupported annotation",
    "local_alias": "Ill-formed or unsupported annotation",
    "vector_last_rhs": "Ill-formed or unsupported annotation",
    "missing_initializer": "Ill-formed or unsupported annotation",
    "missing_invariant": "Ill-formed or unsupported annotation",
    "reset_missing_invariant": "Ill-formed or unsupported annotation",
    "multiple_states": "Ill-formed or unsupported annotation",
    "placement": "Ill-formed or unsupported annotation",
    "temporal_invariant": "Ill-formed or unsupported annotation",
    "stream_reads_state": "Ill-formed or unsupported annotation",
}

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", default=os.path.join(ROOT, "verification_examples", "hybrid", "eval", "results"))
    a = ap.parse_args()
    os.makedirs(a.out, exist_ok=True)
    work = tempfile.mkdtemp(prefix="zelus_regress_")
    rows = []
    for kind in ["hybrid_good", "hybrid_bad"]:
        d = os.path.join(ROOT, "test", kind)
        for fn in sorted(f for f in os.listdir(d) if f.endswith(".zls")):
            name = fn[:-4]
            src = open(os.path.join(d, fn)).read()
            shutil.copy(os.path.join(d, fn), os.path.join(work, fn))
            env = dict(os.environ, ZELUS_FQ_DUMP_DIR=os.path.join(work, "dumps"))
            p = subprocess.run([ZELUC, "-stdlib", STDLIB, "-verify", fn], cwd=work, env=env,
                               capture_output=True, text=True, errors="replace")
            out = re.sub(r"\x1b\[[0-9;]*m", "", p.stdout + p.stderr)
            m = re.findall(r'Fatal error: exception Failure\("(.*?)"\)', out, re.S)
            failure = m[-1] if m else ""
            other = "" if (p.returncode == 0 or m) else (out.strip().splitlines() or ["?"])[-1]
            if kind == "hybrid_good":
                cat, expected = "Valid hybrid program", "accepted"
                ok = p.returncode == 0
                actual = "accepted" if ok else (failure or other)
            else:
                cat = CATEGORY.get(name, "UNCATEGORIZED")
                expected = src[3:src.index(" *)")]
                ok = p.returncode != 0 and bool(failure) and expected in failure
                actual = failure or ("ACCEPTED" if p.returncode == 0 else "non-refinement error: " + other)
            premise = re.search(r"(T\d(?:-\d+)?-[a-z]+(?:-\d+)?)", actual)
            rows.append(dict(test=f"{kind}/{fn}", category=cat, expected=expected,
                             exit_code=p.returncode, actual=actual,
                             premise=premise.group(1) if premise else "",
                             expected_outcome=ok))
            print(f"{'OK ' if ok else 'BAD'} {kind}/{fn}: {actual[:90]}")
    with open(os.path.join(a.out, "regression.csv"), "w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=list(rows[0].keys())); w.writeheader(); w.writerows(rows)
    shutil.rmtree(work, ignore_errors=True)
    print(f"{sum(r['expected_outcome'] for r in rows)}/{len(rows)} expected outcomes")

if __name__ == "__main__":
    main()
