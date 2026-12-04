#!/usr/bin/env bash
# Resolve the pinned project once, then replace this process with the selected JVM.
set -euo pipefail
repo_root=$(CDPATH= cd -- "$(dirname -- "$(readlink -f -- "$0")")/.." && pwd)
invocation_dir=$PWD
available_cores() {
  local host selected
  host=$(nproc 2>/dev/null || echo 1)
  [[ $host =~ ^[1-9][0-9]*$ ]] || host=1
  selected=${LEAN_NUM_THREADS:-$host}
  [[ $selected =~ ^[1-9][0-9]*$ ]] || selected=$host
  if (( selected > host )); then selected=$host; fi
  printf '%s\n' "$selected"
}
cores=1
heap_mib=1024
while (($#)); do
  case "$1" in
    --cores)
      if (($# < 2)) || { [[ $2 != auto ]] && [[ ! $2 =~ ^[1-9][0-9]*$ ]]; }; then
        printf '%s requires auto or a positive integer\n' "$1" >&2; exit 2
      fi
      if [[ $2 == auto ]]; then cores=$(available_cores); else cores=$2; fi
      shift 2 ;;
    --heap-mib)
      if (($# < 2)) || [[ ! $2 =~ ^[1-9][0-9]*$ ]]; then
        printf '%s requires a positive integer\n' "$1" >&2; exit 2
      fi
      heap_mib=$2
      shift 2 ;;
    --) shift; break ;;
    *) break ;;
  esac
done
if [[ -n ${JAVA_HOME:-} ]]; then
  java=$JAVA_HOME/bin/java
else
  java=$(command -v java || true)
fi
if [[ ! -x $java ]] || ! command -v clojure >/dev/null; then
  printf '%s\n' 'Repository tooling requires Clojure CLI and JDK 25+; set JAVA_HOME or PATH' >&2
  exit 1
fi
java=$(readlink -f -- "$java")
java_home=${java%/bin/java}
feature=$(sed -n 's/^JAVA_VERSION="\([0-9][0-9]*\).*/\1/p' "$java_home/release")
if [[ -z $feature || $feature -lt 25 ]]; then
  printf '%s\n' 'Repository tooling requires JDK 25+' >&2; exit 1
fi
export JAVA_HOME=$java_home
classpath=$(cd "$repo_root/scripts/clojure" && timeout --signal=TERM --kill-after=15s 120s clojure -Srepro -Spath)
IFS=: read -r -a entries <<< "$classpath"
classpath=
for entry in "${entries[@]}"; do
  [[ $entry == /* ]] || entry=$repo_root/scripts/clojure/$entry
  if [[ ! -e $entry ]]; then printf 'Incomplete Clojure classpath: %s\n' "$entry" >&2; exit 1; fi
  entry=$(readlink -f -- "$entry")
  classpath=${classpath:+$classpath:}$entry
done
[[ -n $classpath ]] || { printf '%s\n' 'Empty Clojure classpath' >&2; exit 1; }
exec "$java" --enable-native-access=ALL-UNNAMED -XX:-UsePerfData -Xms32m "-Xmx${heap_mib}m" \
  "-XX:ActiveProcessorCount=$cores" "-Dpurelib.invocation.cwd=$invocation_dir" \
  -cp "$classpath" clojure.main "$@"
