#!/usr/bin/env bash
set -euo pipefail
repo_root=$(CDPATH= cd -- "$(dirname -- "$(readlink -f -- "$0")")/.." && pwd)
exec "$repo_root/scripts/run-clojure.sh" --cores 16 --heap-mib 1536 -- -m purelib.profiling.chains --root "$repo_root" "$@"
