(ns purelib.testing.audit
  "Finite compiled-format fixtures for the real policy, cache and audit controller."
  (:refer-clojure :exclude [run!])
  (:require [clojure.string :as str] [purelib.testing :as t] [purelib.testing.artifacts :as artifacts]
            [purelib.artifacts.audit :as audit]
            [purelib.axioms.workflow :as workflow] [purelib.verification.driver :as driver])
  (:import [java.io StringWriter] [java.nio.file Files]))

(set! *warn-on-reflection* true)

(def ^:private check-read-lease
  (str "if [ -n \"${EXPECT_AUDIT_LEASE-}\" ]; then\n"
       "  if flock -n -x \"$root/.lake/BUILD.lock\" true; then exit 19; fi\n"
       "  if [ \"$EXPECT_AUDIT_LEASE\" = shared ]; then flock -n -s \"$root/.lake/BUILD.lock\" true; fi\n"
       "fi\n"))
(def runner
  (str "#!/bin/sh\nset -eu\nroot=$(CDPATH= cd -- \"$(dirname \"$0\")/..\" && pwd)\n"
       "printf '%s\\0' \"$@\" >> \"$root/calls\"\nprintf '\\n' >> \"$root/calls\"\n"
       "case \" $* \" in *' build '*) if [ -n \"${FAIL_BUILD-}\" ]; then exit 7; fi; exit 0;; esac\n"
       "if [ \"$1:$2:$3\" = env:/usr/bin/env:-0 ]; then\n"
       check-read-lease
       "export LEAN_PATH=\"$root/.shadow:$root/.lake/build/lib/lean\" LEAN_SYSROOT=\"$root/.lake/fixture-sdk\"\nexec /usr/bin/env -0\nfi\nexit 9\n"))
(def replay
  (str "#!/bin/sh\nset -eu\nroot=$(CDPATH= cd -- \"$(dirname \"$0\")/../../..\" && pwd)\n"
       check-read-lease
       "printf 'replay\\n' >> \"$root/replays\"\n"
       "if [ -n \"${ADD_SHADOW-}\" ]; then mkdir -p \"$root/.shadow/Purelib\"; fi\n"
       "if [ -n \"${ADD_SOURCE-}\" ]; then printf -- '-- New scope\\n' > \"$root/Purelib/AddedDuringAudit.lean\"; fi\n"
       "if [ -n \"${MUTATE_ARTIFACT-}\" ]; then printf changed >> \"$root/.lake/build/lib/lean/Purelib/Target.olean\"; fi\n"
       "printf 'regression passed\\n'\nif [ -n \"${FAIL_REPLAY-}\" ]; then exit 11; fi\n"))
(defn with-workflow! [f]
  (t/with-temp [root "audit-workflow-"]
    (let [library (.resolve root ".lake/build/lib/lean") writer (artifacts/artifacts library)
          module! (fn [name declarations & [{:keys [source] :or {source true} :as metadata}]]
                    (writer name declarations (dissoc metadata :source))
                    (when source (t/put! root (str (str/replace name "." "/") ".lean") "-- Finite compiled-format fixture, not a mathematical proof.\n")))
          environment (assoc t/*environment* "AXIOM_AUDIT_CACHE" "1"
                                            "AXIOM_AUDIT_CACHE_DIR" (str (.resolve root "cache")))]
      (Files/createDirectories (.resolve root ".shadow") (make-array java.nio.file.attribute.FileAttribute 0))
      (t/executable! root "scripts/run-lake.sh" runner)
      (t/executable! root ".lake/build/bin/fraction_regression" replay)
      (t/put! root "lean-toolchain" "finite protocol fixture\n")
      (t/put! root "lakefile.toml" (str "[[lean_exe]]\nname='fraction_regression'\nroot='" (get audit/policy "regression_module") "'\n"))
      (doseq [[index name] (map-indexed vector (get audit/policy "support"))]
        (module! name [[(str "Support" index) 1 1 nil]] {:source (not (str/starts-with? name "Lean."))}))
      (doseq [name ["Purelib.Target" "Purelib.Other" (get audit/policy "regression_module")]]
        (module! name [[(str name ".value") 1 1 nil]]))
      (module! "Purelib.Empty" [])
      (f {:root root :library library :module! module! :environment environment :cache (.resolve root "cache/passes-v1.tsv")}))))
(defn run!
  ([data arguments] (run! data arguments {}))
  ([{:keys [root environment]} arguments overrides]
   (let [env (merge environment overrides)
         out (StringWriter.)
         code (binding [*out* out *err* out workflow/*capture-io* true]
                (try
                  (let [options (workflow/arguments arguments env)]
                    (if (:help options)
                      (do (println workflow/usage) 0)
                      (workflow/check! (str root) (str root) options env)))
                  (catch Throwable error
                    (println (or (.getMessage error) (str error)))
                    (let [raw (:raw-exit (ex-data error))
                          code (when raw (driver/exit-code raw))]
                      (cond (:usage (ex-data error)) 2
                            (instance? InterruptedException error) 130
                            (:exit-code (ex-data error)) (:exit-code (ex-data error))
                            (and code (not (zero? code))) code
                            :else 1)))))]
     {:raw-exit-code code :timed-out false :cancelled false :out (str out)})))
