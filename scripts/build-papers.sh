#!/usr/bin/env bash
set -euo pipefail
repo_root=$(CDPATH= cd -- "$(dirname -- "$(readlink -f -- "$0")")/.." && pwd)
exec "$repo_root/scripts/run-clojure.sh" --cores 1 --heap-mib 256 -- -m purelib.maintenance.papers "$@"
