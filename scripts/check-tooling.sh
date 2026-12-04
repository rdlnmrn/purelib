#!/usr/bin/env bash
set -euo pipefail
repo_root=$(CDPATH= cd -- "$(dirname -- "$(readlink -f -- "$0")")/.." && pwd)
export MIMALLOC_EAGER_COMMIT="${MIMALLOC_EAGER_COMMIT-0}"
export MIMALLOC_ARENA_EAGER_COMMIT="${MIMALLOC_ARENA_EAGER_COMMIT-0}"
heap=256
for arg in "$@"; do
  case "$arg" in
    # Direct controllers bind the same compiled inventory as the standalone run.
    --suite|--reuse-only) heap=1536; break ;;
  esac
done
exec "$repo_root/scripts/run-clojure.sh" --cores auto --heap-mib "$heap" -- -m purelib.verification.tooling "$@"
