#!/bin/sh
# Print the experimental environment (run from the repository root).
echo "date: $(date -u +%Y-%m-%dT%H:%M:%SZ)"
echo "cpu: $(sysctl -n machdep.cpu.brand_string 2>/dev/null || grep -m1 'model name' /proc/cpuinfo)"
echo "cores: $(sysctl -n hw.ncpu 2>/dev/null || nproc)"
echo "ram_bytes: $(sysctl -n hw.memsize 2>/dev/null || grep MemTotal /proc/meminfo)"
echo "os: $(sw_vers -productName 2>/dev/null) $(sw_vers -productVersion 2>/dev/null) ($(uname -srm))"
echo "ocaml: $(ocaml -version)"
echo "dune: $(dune --version)"
echo "zelus_commit: $(git rev-parse HEAD) (dirty files: $(git status --porcelain | wc -l | tr -d ' '))"
echo "fixpoint_path: $(command -v fixpoint)"
LF=${LIQUID_FIXPOINT_SRC:-$HOME/Desktop/liquid-fixpoint}
[ -d "$LF/.git" ] && echo "liquid_fixpoint_commit: $(git -C "$LF" rev-parse HEAD)"
[ -f "$LF/liquid-fixpoint.cabal" ] && echo "liquid_fixpoint_version: $(grep -m1 '^version:' "$LF/liquid-fixpoint.cabal")"
echo "z3_path: $(command -v z3)"
echo "z3: $(z3 --version)"
