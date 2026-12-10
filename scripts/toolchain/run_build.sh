#!/usr/bin/env bash
set -euo pipefail
repo_root=$1
receipt=$2
shift 2

release_evidence=${PURELIB_RELEASE_EVIDENCE-}
release_fresh=${PURELIB_RELEASE_FRESH-}
unset PURELIB_RELEASE_REQUEST PURELIB_RELEASE_EVIDENCE PURELIB_RELEASE_FRESH
jobserver_dir=
jobserver_fd=
cleanup_build_state() {
  if [[ -n ${PURELIB_RELEASE_REQUEST-} ]]; then
    rm -f -- "$PURELIB_RELEASE_REQUEST" "$PURELIB_RELEASE_REQUEST.pending"
  fi
  if [[ -n $jobserver_fd ]]; then
    eval "exec ${jobserver_fd}>&-" 2>/dev/null || true
  fi
  if [[ -n $jobserver_dir ]]; then
    rm -rf -- "$jobserver_dir"
  fi
}
trap cleanup_build_state EXIT

if [[ -n $release_evidence ]]; then
  if [[ -n $release_fresh ]]; then export PURELIB_RELEASE_FRESH=1; fi
  directory=${release_evidence%/*}
  if [[ $release_evidence != "$repo_root/.lake/releases/"*/lake-evidence.json ||
        ! -d $directory || $directory != "$(realpath -e -- "$directory")" ||
        -e $release_evidence || -L $release_evidence ]]; then
    printf '%s\n' 'Expected an absent Lake evidence file in a canonical release run directory' >&2
    exit 1
  fi
  export PURELIB_RELEASE_REQUEST="$directory/.lake-verify-inputs"
  if [[ -e $PURELIB_RELEASE_REQUEST || -L $PURELIB_RELEASE_REQUEST ||
        -e $PURELIB_RELEASE_REQUEST.pending || -L $PURELIB_RELEASE_REQUEST.pending ]]; then
    printf '%s\n' 'Release staging requires a fresh run directory' >&2
    exit 1
  fi
fi

if [[ -z ${PURELIB_JOBSERVER_FIFO-} ]]; then
  jobserver_slots=${PURELIB_TOTAL_CORES:-${LEAN_NUM_THREADS:-$(nproc 2>/dev/null || echo 1)}}
  if ! [[ $jobserver_slots =~ ^[1-9][0-9]*$ ]]; then jobserver_slots=1; fi
  if (( jobserver_slots > 4096 )); then jobserver_slots=4096; fi
  jobserver_dir=$(mktemp -d)
  jobserver_fifo="$jobserver_dir/fifo"
  mkfifo -m 600 "$jobserver_fifo"
  exec {jobserver_fd}<>"$jobserver_fifo"
  printf '%*s' "$jobserver_slots" '' | tr ' ' '+' >&"$jobserver_fd"
  export PURELIB_JOBSERVER_FIFO="$jobserver_fifo"
fi

build=0
target=0
full=0
help_flag=0
ansi_flag=0
wfail_flag=0
value=
fail_level=warning
lake_args=()
while (($#)); do
  arg=$1
  shift
  if [[ -n $value ]]; then
    if [[ $value == --fail-level ]]; then fail_level=$arg; fi
    value=
  else
    case "$arg" in
      --) set -- "$arg" "$@"; break ;;
      --ansi|--no-ansi) ansi_flag=1 ;;
      --fail-level=*|"--fail-level "*) fail_level=${arg:13} ;;
      --iofail) fail_level=info ;;
      --wfail) fail_level=warning; wfail_flag=1 ;;
      -d|-f|-K|-o|--dir|--file|--config|--log-level|--fail-level|--packages|--scope|--service|--repo|--toolchain|--platform|--rev|--max-revs|--linters|--lint-only|--only)
        value=$arg ;;
      -h|--help) full=1; help_flag=1 ;;
      ""|-?*) ;;
      *)
        if ((build)); then
          target=1
          case "$arg" in
            verify|verifyRequested|verifyModules|verifyRegressions|verifyAxioms|verifyModular|verifyModularConLeche|verifyModularConRon|verifyTooling|verifySelectedAxioms|verifySelectedModular)
              full=1 ;;
          esac
        elif [[ $arg == build ]]; then
          build=1
        else
          lake_args+=("$arg")
          break
        fi ;;
    esac
  fi
  lake_args+=("$arg")
done
if ((build && !help_flag)) && [[ -z $value ]]; then
  if ((target && !full)); then lake_args+=(verifyRequested); fi
  if ((! ansi_flag)) && [[ ! -t 1 || ${TERM-} == dumb || -n ${CI-} || -n ${NO_COLOR-} || -n ${ANTIGRAVITY_AGENT-} || -n ${CODEX_TOOL_CALL_ID-} ]]; then
    lake_args+=(--no-ansi)
  elif ((! ansi_flag)) && [[ -t 1 ]]; then
    lake_args+=(--ansi)
  fi
  if ((! wfail_flag)); then
    case "${fail_level,,}" in
      trace|info|information) ;;
      *) lake_args+=(--wfail) ;;
    esac
  fi
  "$LEAN_SYSROOT/bin/lake" "${lake_args[@]}" "$@" | perl -e '
    BEGIN { $| = 1; }
    my $buf = "";
    while (sysread(STDIN, my $chunk, 4096)) {
      $buf .= $chunk;
      while ($buf =~ s/\A([^\r\n]*[\r\n])//) {
        my $seg = $1;
        my $plain = $seg;
        $plain =~ s/\e\[[0-9;?]*[ -\/]*[\@-~]//g;
        next if $plain =~ /\A\xe2\x8a\x98 \[\d+\/\d+\] Canceled /;
        print $seg;
      }
    }
    if (length $buf) {
      my $plain = $buf;
      $plain =~ s/\e\[[0-9;?]*[ -\/]*[\@-~]//g;
      print $buf unless $plain =~ /\A\xe2\x8a\x98 \[\d+\/\d+\] Canceled /;
    }
  '
else
  "$LEAN_SYSROOT/bin/lake" "${lake_args[@]}" "$@"
fi
bb -cp "$repo_root/scripts/bb:$repo_root/scripts/clojure/src" -m purelib.build.launcher check "$repo_root" "$receipt"
if [[ -n $release_evidence ]]; then
  if [[ ! -f $PURELIB_RELEASE_REQUEST || -L $PURELIB_RELEASE_REQUEST ||
        $(stat -c %s -- "$PURELIB_RELEASE_REQUEST") -gt 65536 ]]; then
    printf '%s\n' 'Full Lake verification did not produce a current release request' >&2
    exit 1
  fi
  mapfile -d '' -t inputs < "$PURELIB_RELEASE_REQUEST"
  if [[ ${#inputs[@]} != 6 ]]; then
    printf '%s\n' 'Malformed Lake release request' >&2
    exit 1
  fi
  (
    cd "$repo_root"
    export PURELIB_RELEASE_EVIDENCE=$release_evidence
    "$LEAN_SYSROOT/bin/purelib-supervise" --timeout 120 -- bash scripts/verification/write-release-evidence.sh \
      --version "${inputs[0]}" --input "sources=${inputs[1]}" --input "module-checks=${inputs[2]}" \
      --input "axioms=${inputs[3]}" --input "modular=${inputs[4]}" --input "tooling=${inputs[5]}"
  )
fi
