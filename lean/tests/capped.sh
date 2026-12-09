#!/usr/bin/env bash
# Run a command (e.g. `lake build`) capped at 4 cores and 20 GB of memory.
# Usage: bash tests/capped.sh lake build
#        bash tests/capped.sh lake env lean Dng/Proofs/Ljpeg.lean
set -euo pipefail
CORES="${CAP_CORES:-0-3}"
MEM="${CAP_MEM:-20G}"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"
if command -v systemd-run >/dev/null 2>&1 && systemd-run --user --scope -q true 2>/dev/null; then
  exec systemd-run --user --scope -q -p MemoryMax="$MEM" -p MemorySwapMax=0 \
    -p CPUQuota=400% --setenv=LEAN_NUM_THREADS="$LEAN_NUM_THREADS" \
    taskset -c "$CORES" "$@"
fi
# Fallback: per-process virtual memory limit (coarser) + CPU pinning.
ulimit -v $(( ${MEM%G} * 1024 * 1024 ))
exec taskset -c "$CORES" "$@"
