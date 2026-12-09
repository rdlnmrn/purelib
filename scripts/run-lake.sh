#!/usr/bin/env bash
set -euo pipefail
repo_root=$(CDPATH= cd -- "$(dirname -- "$(readlink -f -- "$0")")/.." && pwd)
unset PURELIB_AXIOM_ARTIFACTS

# Match the checked Core build's lazy allocator commitment during parallel compilation.
export MIMALLOC_EAGER_COMMIT="${MIMALLOC_EAGER_COMMIT-0}"
export MIMALLOC_ARENA_EAGER_COMMIT="${MIMALLOC_ARENA_EAGER_COMMIT-0}"

# Raise the soft open-file limit up to 65536 (within the hard limit) for large parallel builds.
if soft_nofile=$(ulimit -Sn 2>/dev/null) && hard_nofile=$(ulimit -Hn 2>/dev/null); then
  if [[ $soft_nofile =~ ^[0-9]+$ && $soft_nofile -lt 65536 ]]; then
    target_nofile=65536
    if [[ $hard_nofile =~ ^[0-9]+$ && $hard_nofile -lt $target_nofile ]]; then
      target_nofile=$hard_nofile
    fi
    ulimit -Sn "$target_nofile" 2>/dev/null || true
  fi
fi

project_directory() {
  local current
  current=$(pwd -P)
  while [[ $current == "$repo_root/"* && ! -f $current/lakefile.lean && ! -f $current/lakefile.toml ]]; do
    current=${current%/*}
  done
  [[ $current == "$repo_root" ]]
}

project_build() {
  [[ -f $repo_root/scripts/toolchain/config.json ]] || return 1
  project_directory || return 1
  local command= value=0 argument
  for argument do
    if ((value)); then
      value=0
      continue
    fi
    case "$argument" in
      --) break ;;
      --profile|--cold|--threshold|--threshold=*|--profile-jobs|--profile-jobs=*|-h|--help|-d|-d?*|-f|-f?*|--dir|--dir=*|"--dir "*|--file|--file=*|"--file "*) return 1 ;;
      -K|-o|--config|--log-level|--fail-level|--packages|--scope|--service|--repo|--toolchain|--platform|--rev|--max-revs|--linters|--lint-only|--only)
        value=1 ;;
      ""|-?*) ;;
      *) if [[ -z $command ]]; then command=$argument; fi ;;
    esac
  done
  [[ $command == build ]]
}

mode=
case "${1-}" in
  --prepare|--native|--print-supervisor) mode=$1; shift ;;
esac
if [[ -z $mode ]] && project_build "$@"; then mode=--native; fi
if [[ -n $mode ]]; then
  mkdir -p "$repo_root/.lake"
  build_lock=$repo_root/.lake/BUILD.lock
  if [[ -L $build_lock || ( -e $build_lock && ! -f $build_lock ) ]]; then
    printf '%s\n' 'Build lock must be a regular file' >&2
    exit 1
  fi
  if [[ -n ${CCL_BUILD_LOCK_FD-} ]]; then
    if [[ ! $CCL_BUILD_LOCK_FD =~ ^[0-9]+$ || ! /proc/self/fd/$CCL_BUILD_LOCK_FD -ef $build_lock ]] ||
        ! rg -q '^lock:\s+\d+:\s+FLOCK\s+ADVISORY\s+WRITE\s' "/proc/$$/fdinfo/$CCL_BUILD_LOCK_FD"; then
      printf '%s\n' 'Invalid inherited build lock' >&2
      exit 1
    fi
  else
    exec {build_fd}<>"$build_lock"
    if ! flock -xn "$build_fd"; then
      printf '%s\n' 'Another completion-check run is active in this worktree' >&2
      exit 1
    fi
    export CCL_BUILD_LOCK_FD=$build_fd
  fi
  if [[ $mode == --prepare ]]; then
    [[ $# == 0 ]] || { printf '%s\n' '--prepare takes no arguments' >&2; exit 2; }
    cd "$repo_root"
    exec "$repo_root/scripts/run-clojure.sh" --cores auto --heap-mib 2048 -- -m purelib.toolchain.build-selection
  fi
  selection=(bb -cp "$repo_root/scripts/bb:$repo_root/scripts/clojure/src" -m purelib.build.launcher)
  if [[ $mode == --print-supervisor ]]; then
    [[ $# == 0 ]] || { printf '%s\n' '--print-supervisor takes no arguments' >&2; exit 2; }
    exec "${selection[@]}" supervisor "$repo_root"
  fi
  if ! project_directory; then
    printf '%s\n' 'The checked SDK belongs to a different Lake workspace' >&2
    exit 1
  fi
  for argument do
    case "$argument" in
      --) break ;;
      -d|-d?*|-f|-f?*|--dir|--dir=*|"--dir "*|--file|--file=*|"--file "*)
        printf '%s\n' 'The checked build uses the current workspace configuration' >&2
        exit 1 ;;
    esac
  done
  sdk=$("${selection[@]}" print "$repo_root")
  mapfile -t settings <<< "$sdk"
  [[ ${#settings[@]} == 7 ]]
  export LEAN_SYSROOT=${settings[0]} LEAN_GITHASH=${settings[2]}
  export CCL_CORE_PREFIX=${settings[4]}
  export LEAN_NUM_THREADS=${settings[5]} PURELIB_COMPILER_THREADS=${settings[6]}
  export PURELIB_TOTAL_CORES=$(( settings[5] * settings[6] ))
  export PATH="$LEAN_SYSROOT/bin:${settings[1]}/bin:$PATH" LAKE_OVERRIDE_LEAN=true ELAN_NO_UPDATE_CHECK=1
  unset CCL_MODULE_DIRECTORY CCL_MODULE_WORKERS
  export PURELIB_NATIVE_BUILD=1
  exec "$LEAN_SYSROOT/bin/purelib-supervise" -- bash "$repo_root/scripts/toolchain/run_build.sh" "$repo_root" "${settings[3]}" "$@"
fi

exec "$repo_root/scripts/run-clojure.sh" --cores auto --heap-mib 512 -- -m purelib.profiling.build "$@"
