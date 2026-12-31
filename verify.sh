#!/usr/bin/env bash
# Clean, local verification. Requires a compatible Lake project and SDK, both supplied explicitly.
set -euo pipefail
root="$(cd "$(dirname "$0")" && pwd -P)"
cache="$(cd "${1:?provide a prepared project with .lake/packages}/.lake/packages" && pwd -P)"
sdk="$(cd "${2:?provide the root of the Lean 4.32.0-rc1 SDK}" && pwd -P)"
export LEAN_SYSROOT="$sdk" PATH="$sdk/bin:$PATH" LEAN_NUM_THREADS=2 LEAN_ABORT_ON_PANIC=1
export GIT_ALLOW_PROTOCOL=file GIT_NO_LAZY_FETCH=1 GIT_OPTIONAL_LOCKS=0
export MATHLIB_NO_CACHE_ON_UPDATE=1
unset LEAN_PATH LEAN_SRC_PATH
cd "$root"
python3 -IB checks/verify.py
test -x "$sdk/bin/leanchecker"
work="$(mktemp -d "${TMPDIR:-/tmp}/exact-hits.XXXXXXXX")"
echo "Fresh directory $work"
export TMPDIR="$work"
mkdir "$work/logs"
cp -R lean "$work/"
cp -R checks "$work/"
cd "$work/lean"
test ! -e .lake
mkdir .lake
if [[ "$(uname -s)" == Darwin ]]; then
  cp -cR "$cache" .lake/packages
else
  cp -a "$cache" .lake/packages
fi
test ! -e .lake/build
lean --version | tee "$work/logs/Version.log"
grep -q '4.32.0-rc1,.*b4812ae53eea93439ad5dce5a5c26591c31cb697' "$work/logs/Version.log"
python3 -IB - <<'PY'
from pathlib import Path
import subprocess,json
for p in json.loads(Path('lake-manifest.json').read_text())['packages']:
    r=Path('.lake/packages')/p['name']
    assert r.is_dir()
    assert subprocess.check_output(['git','-C',str(r),'rev-parse','HEAD'],text=True).strip()==p['rev']
    assert not subprocess.check_output(['git','-C',str(r),'status','--porcelain','--untracked-files=no'])
PY
checked() {
  local step="$1"
  shift
  echo "Checking $step"
  if ! "$@" >"$work/logs/$step.log" 2>&1; then
    head -12 "$work/logs/$step.log"; tail -8 "$work/logs/$step.log"; exit 1
  fi
  if grep -iE 'panic at|uncaught exception|error:|warning:|sorryAx' "$work/logs/$step.log"; then
    exit 1
  fi
}
checked Build lake --no-cache --rehash --wfail build
checked Current lake --no-cache --rehash --wfail --no-build build
cat "$work/logs/Current.log" >> "$work/logs/Build.log"
lake env printenv LEAN_PATH > "$work/path"
export LEAN_PATH="$(cat "$work/path")" LEAN_NUM_THREADS=1
base=(lean -j1 -M7200 -DwarningAsError=true -DautoImplicit=false)
for name in Contracts Types Axioms; do
  checked "$name" "${base[@]}" "../checks/$name.lean"
done
checked Replay "${base[@]}" --run ../checks/Replay.lean
test "$(tail -1 "$work/logs/Replay.log")" = 'kernel replay passed'
checked Modules leanchecker -v Analysis ExactTime Nonvertex Plane Slow Tetra Vertex Witness Explicit Pairs LocalRays PlanarOrder Relative BlockRates ExactTermination
for file in *.lean lakefile.toml lake-manifest.json lean-toolchain; do cmp "$file" "$root/lean/$file"; done
for file in ../checks/*.lean; do cmp "$file" "$root/checks/${file##*/}"; done
cd "$root"
python3 -IB checks/verify.py "$work/logs"
echo 'PASS (fresh Lean compilation, statement checks, kernel replay and SDK module replay)'
