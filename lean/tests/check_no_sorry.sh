#!/usr/bin/env bash
set -euo pipefail
# Fail if any proof/model source contains sorry/admit.
root="$(cd "$(dirname "$0")/.." && pwd)"
bad=$(grep -RIn --include='*.lean' -E '\b(sorry|admit)\b' "$root/Dng" "$root/Diff" "$root/tests" || true)
# allow the descriptive comment in Ljpeg.lean that mentions "no sorry/admit"
bad=$(echo "$bad" | grep -v 'no `sorry`/`admit`' || true)
if [ -n "$bad" ]; then
  echo "FOUND sorry/admit:" >&2
  echo "$bad" >&2
  exit 1
fi
echo "ok: no sorry/admit in lean/Dng lean/Diff lean/tests"
