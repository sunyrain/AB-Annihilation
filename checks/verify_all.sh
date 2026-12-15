#!/bin/bash
# Linux LP64, Python 3.10+, python-flint==0.9.0, g++ and OpenMP.
set -euo pipefail
cd "$(dirname "$0")/.."
exec python checks/reproduce.py --cpp
