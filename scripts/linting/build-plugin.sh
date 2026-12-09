#!/usr/bin/env bash
set -euo pipefail

supervisor=$1
lean=$2
leanc=$3
source=$4
directory=$5
module_name=$6

run() {
  if [[ -n $supervisor ]]; then
    "$supervisor" --timeout 120 -- "$@"
  else
    timeout --signal=TERM --kill-after=15s 120s "$@"
  fi
}

module=$directory/${module_name}.lean
c_source=$directory/${module_name}.c
so_output=$directory/${module_name}.so
cp -- "$source" "$module"
run "$lean" -R "$directory" -DwarningAsError=true -o "$directory/${module_name}.olean" -c "$c_source" "$module"
run "$leanc" -shared -fPIC -O3 -DLEAN_EXPORTING -o "$so_output" "$c_source"
