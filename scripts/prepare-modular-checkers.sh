#!/usr/bin/env bash
set -euo pipefail
repo_root=$(CDPATH= cd -- "$(dirname -- "$(readlink -f -- "$0")")/.." && pwd)
build_lock=$repo_root/.lake/BUILD.lock
if [[ ! -f $build_lock || -L $build_lock ]]; then
  printf '%s\n' 'Prepare the checked SDK with scripts/run-lake.sh --prepare.' >&2
  exit 1
fi
exec 8<"$build_lock"
if ! flock --shared --nonblock 8; then
  printf '%s\n' 'Another completion-check run is active in this worktree' >&2
  exit 1
fi
lock_dir=$repo_root/.external/modular-checkers
mkdir -p "$lock_dir"
exec 9>"$lock_dir/BUILD.lock"
flock --exclusive 9
exec bb --classpath "$repo_root/scripts/bb:$repo_root/scripts/clojure/src" -m purelib.build.modular-tools \
  --tool-root "$repo_root" "$@"
