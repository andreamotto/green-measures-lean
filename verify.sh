#!/usr/bin/env bash
# Run from the project directory using "lake env bash verify.sh" with mathlib available.
set -euo pipefail
tmpdir="$(mktemp -d)"
trap 'rm -rf "$tmpdir"' EXIT
cp Green.lean Audit.lean Replay.lean "$tmpdir/"
lean --version
if command -v sha256sum >/dev/null; then
  sha256sum Green.lean Audit.lean Replay.lean lean-toolchain lakefile.toml verify.sh
fi
# Lake may supply paths relative to the project. Keep those valid after cd.
IFS=: read -r -a dirs <<< "${LEAN_PATH:-}"
export LEAN_PATH="$tmpdir"
for dir in "${dirs[@]}"; do
  case "$dir" in
    "") continue ;;
    /*) LEAN_PATH="$LEAN_PATH:$dir" ;;
    *) LEAN_PATH="$LEAN_PATH:$PWD/$dir" ;;
  esac
done
cd "$tmpdir"
echo '$ lean -o Green.olean Green.lean'
lean -o Green.olean Green.lean
echo 'Compilation passed.'
echo '$ lean --run Replay.lean'
lean --run Replay.lean
echo '$ lean Audit.lean'
lean Audit.lean
echo 'Compilation, kernel replay, and statement audit completed successfully.'
