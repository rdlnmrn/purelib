#!/usr/bin/env bash
# Record the full Lake target's checked inputs for a supervised release run.
set -euo pipefail

if [[ -z ${PURELIB_RELEASE_EVIDENCE:-} ]]; then exit 0; fi
fail() { printf 'release evidence: %s\n' "$*" >&2; exit 1; }

root=$(pwd -P)
output=$PURELIB_RELEASE_EVIDENCE
directory=${output%/*}
case "$output" in
  "$root/.lake/releases/"*/lake-evidence.json) ;;
  *) fail 'expected a new lake-evidence.json in the release run directory' ;;
esac
[[ -d "$directory" && "$directory" == "$(realpath -e -- "$directory")" ]] || fail 'invalid release run directory'
[[ $# -ge 4 && $1 == --version ]] || fail 'expected --version VERSION --input NAME=PATH ...'
version=$2
shift 2
[[ $version =~ ^[0-9]+\.[0-9]+\.[0-9]+(-[0-9A-Za-z.-]+)?(\+[0-9A-Za-z.-]+)?$ ]] || fail 'invalid package version'

declare -A names=()
manifests=()
while (($#)); do
  [[ $# -ge 2 && $1 == --input && $2 == *=* ]] || fail 'expected --input NAME=PATH'
  name=${2%%=*}
  [[ $name =~ ^[a-z][a-z0-9-]*$ && ! ${names[$name]+present} ]] || fail "invalid or duplicate verification manifest name: $name"
  names[$name]=1
  path=$(realpath -e -- "${2#*=}")
  [[ $path == "$root/"* && -f $path && -s $path ]] || fail "expected a nonempty build manifest in the worktree: $path"
  before=$(stat -Lc '%d:%i:%s:%y:%z' -- "$path")
  bytes=$(stat -Lc '%s' -- "$path")
  sha=$(sha256sum < "$path")
  [[ $before == "$(stat -Lc '%d:%i:%s:%y:%z' -- "$path")" ]] || fail "verification manifest changed while reading: $path"
  manifests+=("\"$name\":{\"bytes\":$bytes,\"sha256\":\"${sha%% *}\"}")
  shift 2
done

source_ids=$(timeout --signal=TERM --kill-after=15s 30s git --no-replace-objects rev-parse 'HEAD^{commit}' 'HEAD^{tree}')
mapfile -t oids <<< "$source_ids"
[[ ${#oids[@]} == 2 && ${oids[0]} =~ ^[0-9a-f]{40}$ && ${oids[1]} =~ ^[0-9a-f]{40}$ ]] || fail 'cannot identify the release commit and tree'

pending=$(mktemp -- "$directory/.lake-evidence.XXXXXXXX")
trap 'rm -f -- "$pending"' EXIT
(
  IFS=,
  printf '{"schema":"purelib-lake-release-evidence-v1","target":"verify","version":"%s","source_commit":"%s","source_tree":"%s","manifests":{%s}}\n' \
    "$version" "${oids[0]}" "${oids[1]}" "${manifests[*]}"
) > "$pending"
sync -d -- "$pending"
ln -T -- "$pending" "$output"
sync -- "$directory"
