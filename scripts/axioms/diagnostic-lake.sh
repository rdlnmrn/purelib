#!/usr/bin/env bash
set -euo pipefail
repo_root=$(CDPATH= cd -- "$(dirname -- "$(readlink -f -- "$0")")/../.." && pwd)

if [[ $# == 3 && $1 == env && $2 == /usr/bin/env && $3 == -0 ]]; then
  # Validate the combined compiler provider before reading Lake's environment.
  exec "$repo_root/scripts/run-clojure.sh" --cores 1 --heap-mib 1024 -- -m purelib.profiling.build "$@"
fi

args=("$@")
fatal=0
while (($#)); do
  case "$1" in
    --quiet|--no-build) shift ;;
    --wfail) fatal=1; shift ;;
    *) break ;;
  esac
done
if ((!fatal || $# < 3)) || [[ $1 != build || ${!#} != fraction_regression ]]; then
  printf '%s\n' 'Invalid axiom diagnostic artifact request' >&2
  exit 2
fi
shift
if [[ $1 != +?* ]]; then
  printf '%s\n' 'Axiom diagnostic artifact request requires a module target' >&2
  exit 2
fi
while (($# > 1)) && [[ $1 == +?* ]]; do
  if [[ $1 == *:* || $1 == */* ]]; then
    printf 'Invalid axiom diagnostic module target: %s\n' "$1" >&2
    exit 2
  fi
  shift
done
if (($# == 2)) && [[ $1 =~ ^[A-Za-z0-9_][A-Za-z0-9_-]*$ ]]; then
  shift
fi
if (($# != 1)); then
  printf '%s\n' 'Invalid axiom diagnostic native prerequisite' >&2
  exit 2
fi

# The diagnostic auditor checks these artifacts and executes the regression itself.
export PURELIB_AXIOM_ARTIFACTS=1
exec "$repo_root/scripts/run-clojure.sh" --cores 1 --heap-mib 512 -- -m purelib.profiling.build "${args[@]}"
