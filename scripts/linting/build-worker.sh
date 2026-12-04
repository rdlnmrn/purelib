#!/usr/bin/env bash
set -euo pipefail

supervisor=$1
lean=$2
leanc=$3
source=$4
directory=$5
shift 5

run() {
  if [[ -n $supervisor ]]; then
    "$supervisor" --timeout 120 -- "$@"
  else
    timeout --signal=TERM --kill-after=15s 120s "$@"
  fi
}

module=$directory/RunBuiltinLint.lean
c_source=$directory/worker.c
cp -- "$source" "$module"
run "$lean" -R "$directory" -DwarningAsError=true -o "$directory/RunBuiltinLint.olean" -c "$c_source" "$module"
old='res = runtime_initialize_RunBuiltinLint(1 /* builtin */);'
if [[ $(rg --count-matches -F -- "$old" "$c_source" || :) != 1 ]]; then
  printf '%s\n' 'Pinned native lint entrypoint initialization changed' >&2
  exit 1
fi
sed -i 's|res = runtime_initialize_RunBuiltinLint(1 /\* builtin \*/);|res = initialize_RunBuiltinLint(1 /* builtin */);|' "$c_source"
lean_lib_dir=$(dirname "$1")
if [[ -f "$lean_lib_dir/libLake_shared.so" && -f "$lean_lib_dir/libleanshared.so" && -f "$lean_lib_dir/libInit_shared.so" ]]; then
  run "$leanc" -o "$directory/worker" "$c_source" -O3 \
    "-L$lean_lib_dir" "-Wl,-rpath,$lean_lib_dir" \
    -Wl,--export-dynamic -lLake_shared -lleanshared -lInit_shared
else
  run "$leanc" -o "$directory/worker" "$c_source" -O3 -Wl,--export-dynamic -Wl,--whole-archive "$@" -Wl,--no-whole-archive
fi
