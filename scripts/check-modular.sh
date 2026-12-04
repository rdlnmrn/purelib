#!/usr/bin/env bash
set -euo pipefail
tool_root=$(CDPATH= cd -- "$(dirname -- "$(readlink -f -- "$0")")/.." && pwd)
root=$(pwd -P)
lock_file=$root/.lake/BUILD.lock
lock_fd=${CCL_BUILD_LOCK_FD:-}
if [[ -n $lock_fd ]]; then
  if ! [[ $lock_fd =~ ^[0-9]+$ && /proc/$$/fd/$lock_fd -ef $lock_file ]] ||
     ! rg -q 'FLOCK +ADVISORY +WRITE' "/proc/$$/fdinfo/$lock_fd"; then
    echo "modular checking: invalid inherited build lock" >&2
    exit 1
  fi
else
  exec 9<"$lock_file"
  if ! flock --shared --nonblock 9; then
    echo "modular checking: the project build lock is busy" >&2
    exit 1
  fi
fi
exec bb --classpath "$tool_root/scripts/bb:$tool_root/scripts/clojure/src" -m purelib.build.modular \
  --tool-root "$tool_root" "$@"
