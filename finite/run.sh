#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
bin="$(mktemp)"
trap 'rm -f "$bin"' EXIT
mode="${FLINT_MODE:-auto}"
if [[ "$mode" == "auto" ]]; then
  if printf '#include <flint/arb_hypgeom.h>\n' | g++ -E -x c++ - >/dev/null 2>&1; then
    mode=system
  else
    mode=wheel
  fi
fi
if [[ "$mode" == "system" ]]; then
  echo 'Using system FLINT headers and -lflint' >&2
  g++ -O3 -std=c++17 -DSYSTEM_FLINT -fopenmp sum.cpp -lflint -o "$bin"
  OMP_NUM_THREADS="${OMP_NUM_THREADS:-7}" "$bin"
  exit 0
fi
[[ "$mode" == "wheel" ]] || exit 2
echo 'Using python-flint binary wheel (Linux x86-64 LP64)' >&2
lib="$("${PYTHON:-python}" - <<'PY'
import flint,pathlib
print(next((pathlib.Path(flint.__file__).resolve().parent.parent/'python_flint.libs').glob('libflint-*.so*')))
PY
)"
g++ -O3 -std=c++17 -fopenmp sum.cpp "$lib" -Wl,-rpath,"$(dirname "$lib")" -o "$bin"
OMP_NUM_THREADS="${OMP_NUM_THREADS:-7}" LD_LIBRARY_PATH="$(dirname "$lib"):${LD_LIBRARY_PATH:-}" "$bin"
