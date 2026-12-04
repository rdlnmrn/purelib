(ns preparation-test
  "Synthetic compiler bytes exercise metadata and recovery, not mathematical verification."
  (:require [clojure.test :refer [deftest is run-tests]] [clojure.string :as str] [purelib.artifacts.bytes :as b]
            [purelib.file-input :as file-input]
            [purelib.json :as j] [purelib.kernel.inputs :as inputs] [purelib.runtime :as runtime]
            [purelib.toolchain.files :as f] [purelib.toolchain.preparation :as sdk]
            [purelib.toolchain.prefix :as prefix]
            [purelib.toolchain.sdk :as cli] [purelib.verification.lock :as lock] [purelib.verification.linux :as linux])
  (:import [java.nio.file Files FileVisitOption] [java.nio.file.attribute FileTime]))

(defn temporary [function]
  (let [directory (Files/createTempDirectory "clojure-sdk-" (make-array java.nio.file.attribute.FileAttribute 0))]
    (try (function directory)
      (finally
        (with-open [paths (Files/walk directory (make-array FileVisitOption 0))]
          (doseq [path (reverse (sort (iterator-seq (.iterator paths))))] (Files/deleteIfExists path)))))))
(defn put [root filename content]
  (let [path (f/child root filename)] (sdk/mkdir! (.getParent path)) (spit (str path) content) path))

(deftest sdk-input-workers-exit-before-the-next-stage
  (let [rows (vec (repeat 512 {"path" "input" "signature" :current}))
        caller (Thread/currentThread)]
    (dotimes [_ 50]
      (let [seen (atom #{})]
        (with-redefs [sdk/signature (fn [_] (swap! seen conj (Thread/currentThread)) :current)]
          (sdk/verify-rows! rows))
        (is (not-any? #(.isAlive ^Thread %) (disj @seen caller)))))))

(deftest unchanged-metadata-does-not-rehash-and-refresh-is-immutable
  (temporary
    (fn [root]
      (let [path (put root "input" "original") rows [(sdk/bind! (inputs/bindings) path)]]
        (with-redefs [b/file-sha (fn [& _] (throw (ex-info "warm rehash" {})))]
          (is (= rows (sdk/refresh-rows rows))))
        (Files/setLastModifiedTime path (FileTime/fromMillis 1))
        (let [counted (atom 0) original b/file-sha
              updated (with-redefs [b/file-sha (fn [path] (swap! counted inc) (original path))]
                        (sdk/refresh-rows (into rows rows)))]
          (is (= 1 @counted)) (is (= 2 (count updated)))
          (is (not= (get-in rows [0 "signature"]) (get-in updated [0 "signature"]))))
        (spit (str path) "changed!")
        ;; Do not rely on the filesystem clock advancing between fast writes.
        (Files/setLastModifiedTime path (FileTime/fromMillis 2))
        (is (nil? (sdk/refresh-rows rows)))
        (Files/delete path) (is (nil? (sdk/refresh-rows rows)))
        (doseq [bad [nil {} [nil] [{}] [{"path" (str path)}]]]
          (is (nil? (sdk/refresh-rows bad))))))))
(deftest symlink-retargeting-changed-bytes-is-rejected
  (temporary
    (fn [root]
      (let [first (put root "first" "original") second (put root "second" "changed!") link (f/child root "link")]
        (Files/createSymbolicLink link first (make-array java.nio.file.attribute.FileAttribute 0))
        (let [rows [(sdk/bind! (inputs/bindings) link)]]
          (Files/delete link) (Files/createSymbolicLink link second (make-array java.nio.file.attribute.FileAttribute 0))
          (is (nil? (sdk/refresh-rows rows))))))))
(deftest emission-requires-exactly-seven-complete-original-output-paths
  (temporary
    (fn [root]
      (let [stem (f/child root "Module") rows (mapv #(sdk/bind! (inputs/bindings) (put root (str "Module" %) %)) sdk/parts)]
        (is (= rows (sdk/emission rows stem)))
        (doseq [bad [[] (vec (butlast rows)) (assoc-in rows [0 "path"] (str root "/Other.olean")) (conj rows (first rows))]]
          (is (nil? (sdk/emission bad stem))))
        (spit (str stem ".olean.private") "damaged proof") (is (nil? (sdk/emission rows stem)))))))
(deftest overlays-detach-replacements-and-retain-the-other-owners
  (temporary
    (fn [root]
      (let [prefix (f/child root "base") target (f/child root "target")
            owner (put prefix "lib/lean/Lean/Meta/Changed.olean" "parent") other (put prefix "lib/lean/Lean/Meta/Other.olean" "unchanged")
            replacement (put root "replacement" "candidate") lake (put prefix "bin/lake" "lake executable")]
        (sdk/overlay! prefix target {"lib/lean/Lean/Meta/Changed.olean" replacement "lib/lean/Lean/Meta/New.c" replacement "bin/lake" lake})
        (let [selected (f/child target "lib/lean/Lean/Meta/Changed.olean")]
          (is (not (Files/isSymbolicLink selected))) (is (= "candidate" (slurp (str selected))))
          (is (not (Files/isSymbolicLink (f/child target "bin/lake"))))
          (is (Files/isSymbolicLink (f/child target "lib/lean/Lean/Meta/Other.olean")))
          (spit (str selected) "edited") (is (= "parent" (slurp (str owner))))
          (is (= "unchanged" (slurp (str other)))))))))
(deftest input-trees-follow-the-selected-root-and-reject-a-new-header
  (temporary
    (fn [root]
      (let [actual (f/child root "actual") _ (put actual "nested/header.h" "header") linked (f/child root "linked")
            _ (Files/createSymbolicLink linked actual (make-array java.nio.file.attribute.FileAttribute 0)) session (sdk/session)]
        (is (= [(f/child linked "nested/header.h")] (sdk/tree! session linked true nil)))
        (sdk/verify! session) (put actual "new.h" "added")
        (is (thrown-with-msg? Exception #"input census changed" (sdk/verify! session)))))))
(deftest combined-prefix-verdict-retains-complete-current-validation
  (temporary
    (fn [root]
      (let [core (sdk/mkdir! (f/child root "core")) base (sdk/mkdir! (f/child root "original"))
            config (put root "core.json" "{}") frontend (put root "frontend.json" "{}")
            _ (put base "lib/lean/Fixture.olean" "installed part")
            setup (put root "job/setup.json" "checked nested setup")
            pin (partial f/bind! (inputs/bindings))
            parts (into {} (map (fn [part] [part (pin (put core (str "lib/lean/Fixture" part) part))])) sdk/parts)
            setup-pin (pin setup)
            native (pin (put root "native.json" "{}"))
            manifest {"epoch_key" "accepted" "base_sysroot" (str base) "native_test_receipt" native
                      "rows" [{"module" "Fixture" "parts" parts}]}
            manifest-path (put core "CORE-PREFIX.json" (j/encoded manifest))
            cache (f/child root "cache") runs (atom 0) reader (atom {"key" "original validator"})
            full! (fn [session config core frontend]
                    (swap! runs inc)
                    (let [binding (:binding session)]
                      (doseq [path [(f/child core "CORE-PREFIX.json") config frontend]] (f/bind! binding path))
                      (doseq [ref (into [native setup-pin] (vals parts))] (f/verify! binding ref))
                      (sdk/tree! session (f/child base "lib/lean") true ".olean")
                      "accepted"))
            validate! (fn []
                        (let [session (sdk/session {}) seen (f/read! (:binding session) manifest-path)
                              epoch (prefix/check-combined! session config core frontend cache seen)]
                          (is (= "accepted" epoch))
                          (is (= (get setup-pin "sha256") (:sha256 (get-in @(:binding session) [:rows (str setup)]))))
                          (sdk/verify! session)))]
        (with-redefs [prefix/check! full! sdk/reader! (fn [_ _] @reader)]
          (validate!) (is (= 1 @runs))
          (let [file-sha b/file-sha]
            (with-redefs [b/file-sha (fn [path]
                                      (is (not (str/starts-with? (str path) (str (f/child core "lib/lean")))))
                                      (file-sha path))]
              (validate!)))
          (is (= 1 @runs))
          (let [file (first (sdk/files-in (f/child cache "accepted-core") false ".json"))
                saved (j/read-file file)
                verdict (get saved "verdict")
                without-setup (update verdict "inputs" #(filterv (fn [row] (not= (str setup) (get-in row ["row" "path"]))) %))]
            (sdk/write! file {"digest" (get saved "digest") "verdict" without-setup})
            (validate!) (is (= 2 @runs))
            (let [part (get-in parts [".olean.private" "path"])
                  incomplete (update verdict "inputs" #(filterv (fn [row] (not= part (get-in row ["row" "path"]))) %))
                  payload (j/encoded incomplete)]
              (spit (str file) (str "{\"digest\":\"" (file-input/sha256-text payload) "\",\"verdict\":" payload "}"))
              (validate!) (is (= 3 @runs))))
          (spit (str setup) "changed nested setup")
          (is (thrown-with-msg? Exception #"missing or stale bytes" (validate!)))
          (is (= 4 @runs))
          (spit (str setup) "checked nested setup") (validate!) (is (= 5 @runs))
          (put base "lib/lean/New.olean" "changed installed census")
          (validate!) (is (= 6 @runs))
          (reset! reader {"key" "different validator"})
          (validate!) (is (= 7 @runs)))))))
(deftest complete-checkpoints-reuse-and-invalid-ones-recompile
  (temporary
    (fn [root]
      (let [session (sdk/session) stem (f/child root "Module") executions (atom 0)
            run (fn [& _] (swap! executions inc) (doseq [part sdk/parts] (put root (str "Module" part) part)))
            compile (fn [] (sdk/compile! session (inputs/bindings) root {} "compile" ["compiler" "Source.lean"] "key" stem))]
        (with-redefs [sdk/run! run]
          (compile) (is (= 1 @executions))
          (compile) (is (= 1 @executions))
          (Files/delete (f/child root "Module.olean.private")) (compile) (is (= 2 @executions))
          (sdk/write! (f/child root "compile.json") {"key" "key" "outputs" []}) (compile) (is (= 3 @executions))
          (Files/delete (f/child root "compile.json")) (compile) (is (= 4 @executions)))))))
(deftest incomplete-emission-and-changing-inputs-never-publish-a-compile-checkpoint
  (temporary
    (fn [root]
      (let [session (sdk/session) source (put root "Input.lean" "pinned") stem (f/child root "Module")]
        (f/sha! (:binding session) source)
        (with-redefs [sdk/run! (fn [& _] (doseq [part (take 4 sdk/parts)] (put root (str "Module" part) part)))]
          (is (thrown? Exception (sdk/compile! session (inputs/bindings) root {} "compile" ["compiler"] "key" stem))))
        (is (not (Files/exists (f/child root "compile.json") b/no-links)))
        (with-redefs [sdk/run! (fn [& _] (doseq [part sdk/parts] (put root (str "Module" part) part)) (spit (str source) "changed"))]
          (is (thrown-with-msg? Exception #"changed invocation input" (sdk/compile! session (inputs/bindings) root {} "compile" ["compiler"] "key" stem))))
        (is (not (Files/exists (f/child root "compile.json") b/no-links)))))))
(deftest standalone-command-failure-and-term-success-keep-their-raw-receipts
  (temporary
    (fn [root]
      (is (thrown-with-msg? Exception #"failed \(7\)" (sdk/run! ["/bin/sh" "-c" "exit 7"] root {} "rejected")))
      (is (= 7 (get (j/read-file (f/child root "rejected-exit.json")) "raw_exit_code")))
      (is (thrown-with-msg? Exception #"failed \(124\)"
                           (sdk/run! ["/bin/sh" "-c" "trap 'exit 0' TERM; while :; do :; done" "Fixture.lean"] root {} "overrun"
                                     {:timeout-ms 200 :grace-ms 80})))
      (let [report (j/read-file (f/child root "process-receipts/overrun.json"))]
        (is (true? (get report "timed_out"))) (is (= 0 (get report "raw_exit_code"))))
      (is (= 0 (get (j/read-file (f/child root "overrun-exit.json")) "raw_exit_code"))))))
(deftest phase-identities-bind-the-actual-dependency-closure
  (temporary
    (fn [root]
      (let [sources {'fixture.root (put root "root.clj" "(ns fixture.root (:require fixture.dependency))")
                     'fixture.dependency (put root "dependency.clj" "(ns fixture.dependency)")
                     'purelib.runtime (put root "runtime.clj" "(ns purelib.runtime)")
                     'fixture.unrelated (put root "unrelated.clj" "(ns fixture.unrelated)")}
            vm (put root "runtime.jar" "jar")
            key (fn [] (let [binding (inputs/bindings)]
                         (doseq [path (vals sources)] (inputs/add! binding path "host-reader-source"))
                         (inputs/add! binding vm "host-runtime")
                         (runtime/phase-key binding ['fixture.root])))]
        (with-redefs [runtime/source #(some-> (get sources %) .toUri .toURL)]
          (let [original (key)]
            (spit (str (sources 'fixture.unrelated)) "(ns fixture.unrelated)\n; changed generator")
            (is (= original (key)))
            (spit (str (sources 'fixture.dependency)) "(ns fixture.dependency)\n; changed reader")
            (is (not= original (key))))
          (let [original (key)] (spit (str vm) "changed JVM") (is (not= original (key)))))))))
(deftest successful-lock-acquisition-ignores-stale-errno
  (temporary
    (fn [root]
      (let [attempts (atom 0) closed (atom [])]
        (with-redefs [linux/call (fn [_ arguments]
                                  (if (= 3 (count arguments)) [42 11]
                                    (case (swap! attempts inc) 1 [-1 11] 2 [0 11]
                                      (throw (ex-info "retried after successful flock" {})))))
                      linux/close! #(swap! closed conj %)]
          (is (= :entered (lock/with-lock! (f/child root "lock") true (fn [] :entered)))))
        (is (= 2 @attempts)) (is (= [42] @closed))))))
(deftest cli-validates-mode-and-required-paths
  (doseq [bad [[] ["frontend"] ["lake" "--prefix" "p"] ["prepare" "--prefix" "p" "--cache" "c"]
               ["frontend" "--prefix" "p" "--cache" "c" "--unknown" "x"]]]
    (is (thrown? Exception (cli/arguments bad))))
  (is (= {:mode "frontend" :prefix "p" :cache "c" :selection true}
         (cli/arguments ["frontend" "--prefix=p" "--cache" "c" "--selection"]))))

(deftest native-sdk-reuse-keeps-provenance-and-checks-legacy-recipes-and-bytes
  (temporary
    (fn [root]
      (let [cache (sdk/mkdir! (f/child root "cache")) target (sdk/mkdir! (f/child root "sdk"))
            source (put root "native-source" "source") output (put target "lean" "checked native bytes")
            legacy {"schema" "purelib-sdk-reader-v1" "key" "original producer" "java" "JVM" "resources" {}}
            current {"schema" "purelib-sdk-reader-v2" "contract" "purelib-native-sdk-v1"
                     "key" "compatible helper change" "java" "JVM" "resources" {}}
            recipe {"schema" "fixture-sdk" "config" "native recipe" "reader" (sdk/reader-identity current)}
            old-key (f/record-key (assoc recipe "reader" legacy))
            saved {"key" old-key "reader" legacy "prefix" (str target)
                   "inputs" [(sdk/bind! (inputs/bindings) source)]
                   "outputs" [(sdk/bind! (inputs/bindings) output)] "links" {}}
            select (fn [recipe reader] (sdk/selection! (sdk/session) cache recipe reader "prefix"))]
        (let [older (assoc legacy "key" "older compatible producer")
              older-key (f/record-key (assoc recipe "reader" older))
              path (f/child cache (str older-key ".json"))]
          (sdk/write! path (assoc saved "key" older-key "reader" older))
          (Files/setLastModifiedTime path (FileTime/fromMillis 0)))
        (sdk/write! (f/child cache (str old-key ".json")) saved)
        (let [adopted (select recipe current)]
          (is (= (str target) (get adopted "prefix")))
          (is (= legacy (get adopted "reader")))
          (is (= (f/record-key recipe) (get adopted "key"))))
        (is (some? (select recipe (assoc current "key" "another compatible implementation"))))
        (is (nil? (select (assoc recipe "config" "changed native recipe") current)))
        (let [changed (assoc current "contract" "unknown")]
          (is (nil? (select (assoc recipe "reader" (sdk/reader-identity changed)) changed))))
        (let [changed (assoc current "java" "another JVM")]
          (is (nil? (select (assoc recipe "reader" (sdk/reader-identity changed)) changed))))
        (spit (str source) "changed source")
        (is (nil? (select recipe current)))
        (spit (str source) "source") (spit (str output) "damaged native output")
        (is (nil? (select recipe current)))))))

(when-not (some-> (resolve (quote purelib.testing/*in-process*)) deref)
  (let [result (run-tests 'preparation-test)]
    (shutdown-agents)
    (System/exit (if (zero? (+ (:fail result) (:error result))) 0 1))))
