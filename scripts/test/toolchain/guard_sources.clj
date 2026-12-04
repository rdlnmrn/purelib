(ns purelib.test.guard-sources)

(def examples
  {"lean" "#!/bin/sh
case \"$1\" in
  Timeout.lean) trap 'exit 0' TERM; while :; do /bin/sleep .02; done;;
  Exit.lean) exit 17;;
  Signal.lean) kill -KILL $$;;
  Nested.lean) exec \"$GUARD_NESTED_COMPILER\" Inner.lean;;
  Crash.lean)
    trap 'exit 0' TERM
    echo $$ > \"$GUARD_CRASH_DIRECTORY/leader\"
    /usr/bin/setsid /bin/sh -c 'echo $$ > \"$GUARD_CRASH_DIRECTORY/orphan\"; exec /bin/sleep 60' &
    wait;;
  *) /bin/sleep .03; printf '%s\\n' \"$1\";;
esac
"

   "lake" "#!/bin/sh
case \"$1\" in
  build)
    case \"$2\" in
      timeout) exec \"${0%/*}/lean\" Timeout.lean;;
      exit) exec \"${0%/*}/lean\" Exit.lean;;
      signal) exec \"${0%/*}/lean\" Signal.lean;;
      nested) exec \"${0%/*}/lean\" Nested.lean;;
      crash)
        \"${0%/*}/lean\" Crash.lean &
        job=$!
        while [ ! -s \"$GUARD_CRASH_DIRECTORY/leader\" ] || [ ! -s \"$GUARD_CRASH_DIRECTORY/orphan\" ]; do
          kill -0 \"$job\" 2>/dev/null || exit 31
          /bin/sleep .01
        done
        kill -KILL \"$PPID\"
        wait \"$job\";;
    esac
    pids=
    for index in 1 2 3 4 5 6; do
      \"${0%/*}/lean\" \"Module$index.lean\" &
      pids=\"$pids $!\"
    done
    status=0
    for pid in $pids; do wait \"$pid\" || status=$?; done
    exit \"$status\";;
  --version) printf 'fixture Lake metadata\\n';;
  *) exit 29;;
esac
"})
