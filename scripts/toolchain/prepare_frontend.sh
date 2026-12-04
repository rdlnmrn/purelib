#!/usr/bin/env bash
set -euo pipefail
repo_root=$(CDPATH= cd -- "$(dirname -- "$(readlink -f -- "$0")")/../.." && pwd)
exec "$repo_root/scripts/run-clojure.sh" --cores auto --heap-mib 1024 -- -m purelib.toolchain.sdk frontend "$@"
