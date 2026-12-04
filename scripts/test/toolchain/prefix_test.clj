(ns prefix-test
  (:require [clojure.test :refer [deftest is run-tests]] [clojure.string :as str] [purelib.artifacts.bytes :as b]
            [purelib.json :as j] [purelib.kernel.inputs :as inputs] [purelib.toolchain.files :as f]
            [purelib.toolchain.prefix :as prefix])
  (:import [java.nio.file Files OpenOption]))

(def root (b/path (first *command-line-args*)))
(def config (.resolve root "configuration.json"))
(def target (.resolve root "prefix"))
(def receipt (.resolve target "CORE-PREFIX.json"))
(def options (into {} (map (fn [[key value]] [(keyword key) value])) (get (j/read-file (.resolve root "request.json")) "options")))
(defn checked [] (prefix/check! (inputs/bindings) config target))
(defn with-bytes [filename function]
  (let [path (f/path filename) original (Files/readAllBytes path)]
    (try (function path) (finally (Files/write path original (make-array OpenOption 0))))))
(defn with-json [path transform function]
  (with-bytes path #(do (j/write-file! % (transform (j/read-file %)) false) (function))))
(defn fresh-options [] (assoc options :prefix (str (.resolve root (str "case-" (random-uuid))))))
(defn materialize [] (prefix/materialize! (inputs/bindings) (fresh-options)))
(defn sha [path] (b/file-sha (f/path path)))

(deftest every-retained-byte-is-checked-including-private-proof-bodies
  (let [record (j/read-file receipt) references (concat (get record "selected_source_inputs") (get record "selected_sources")
                                                      (get record "native_inputs") (mapcat #(vals (get % "parts")) (get record "rows")))
        key (get record "epoch_key")]
    (is (= key (checked)))
    (doseq [reference references]
      (with-bytes (get reference "path")
        #(do (Files/write % (.getBytes "corrupted retained bytes" java.nio.charset.StandardCharsets/UTF_8) (make-array OpenOption 0))
             (is (thrown? Exception (checked)) (get reference "path")))))
    (is (= key (checked)))))
(deftest review-config-boundaries-and-incomplete-records-cannot-pass
  (doseq [field ["epoch_key" "rows" "native_inputs" "selected_source_inputs" "selected_sources" "required_roots_missing"]]
    (with-json receipt #(dissoc % field) #(is (thrown-with-msg? Exception #"incomplete Core prefix" (checked)) field)))
  (with-json receipt #(assoc % "required_roots_missing" ["Lean.Missing"])
    #(is (thrown-with-msg? Exception #"boundary providers are missing" (checked))))
  (with-json receipt #(update % "rows" (fn [rows] (mapv (fn [row] (dissoc row "parts")) rows)))
    #(is (thrown-with-msg? Exception #"missing Core provider parts" (checked))))
  (doseq [transform [#(assoc % "production_review_pending" true) #(dissoc % "production_review_pending")]]
    (with-json config transform #(is (thrown-with-msg? Exception #"compatibility review is pending" (checked)))))
  (with-bytes config #(do (spit (str %) "\n" :append true)
                          (is (thrown-with-msg? Exception #"configuration changed" (checked))))))
(deftest repeated-references-reuse-their-checked-byte-observation
  (with-json receipt
    #(update % "native_inputs" (fn [rows] (into rows (concat rows rows))))
    (fn []
      (let [counts (atom {}) original b/file-sha]
        (with-redefs [b/file-sha (fn [path] (swap! counts update (str path) (fnil inc 0)) (original path))]
          (is (= (get (j/read-file receipt) "epoch_key") (checked))))
        (is (> (count @counts) 10))
        (is (every? #(= 1 %) (vals @counts)))))))
(deftest epoch-record-format-is-exact-and-preserves-path-spelling
  (is (= "source.patch" (str (f/child (f/path ".") "source.patch"))))
  (is (= "a/../b" (str (f/path "./a/../b"))))
  (is (= "{\"a\": [true, null, 12], \"z\": \"\\u007f\\ud83d\\ude00\\u00e9/\"}"
         (f/record-text {"z" (str (char 127) "😀é/") "a" [true nil 12]})))
  (is (= "{\"\": 1, \"\\ud800\\udc00\": 2}"
         (str/replace (f/record-text {"𐀀" 2 "" 1}) "\\ue000" ""))))
(deftest symlink-routes-with-parent-traversal-select-the-actual-bytes
  (let [binding (inputs/bindings) driver (.resolve root "driver.cpp")
        route (.resolve root "base/linked-directory/../driver.cpp") counts (atom 0) original b/file-sha]
    (with-redefs [b/file-sha (fn [path] (swap! counts inc) (original path))]
      (is (= (f/sha! binding driver) (f/sha! binding route)))
      (is (= 1 @counts)))
    (is (= (str driver) (str (f/canonical route))))
    (is (= (j/read-file config) (f/read! (inputs/bindings) (.resolve root "base/linked-directory/../configuration.json"))))))
(deftest unsafe-prefixes-source-mismatches-and-incomplete-providers-are-rejected
  (doseq [destination [(:base options) (str (:base options) "/inside") (:prefix options)]]
    (is (thrown? Exception (prefix/materialize! (inputs/bindings) (assoc options :prefix destination)))))
  (doseq [[transform message] [[#(assoc % "upstream_compiler_sha256" "wrong") #"pinned baseline"]
                               [#(assoc-in % ["sources" 0 "original_source_sha256"] "wrong") #"original Core source mismatch"]
                               [#(assoc-in % ["sources" 0 "patch_sha256"] "wrong") #"patch mismatch"]
                               [#(assoc-in % ["sources" 0 "candidate_source_sha256"] "wrong") #"patched source mismatch"]
                               [#(assoc % "native_driver_source_sha256" "wrong") #"native CLI source mismatch"]]]
    (with-json config transform #(is (thrown-with-msg? Exception message (materialize)))))
  (with-json (.resolve root "epoch.json") #(update % "rows" (fn [rows] (filterv (fn [row] (not= ".ir.sig" (get row "part"))) rows)))
    #(is (thrown-with-msg? Exception #"incomplete Core provider artifact set" (materialize))))
  (with-json (.resolve root "epoch.json") #(assoc-in % ["compiled_rows" 0 "parts" ".c" "sha256"] "wrong")
    #(is (thrown? Exception (materialize)))))
(deftest native-archive-assignments-and-required-replacements-are-checked
  (doseq [[transform message]
          [[#(assoc-in % ["archives" 0 "name"] "other.a") #"unsupported native archive"]
           [#(assoc-in % ["archives" 0 "binding" "sha256"] "wrong") #"main native archive differs"]
           [#(update % "archives" conj (get-in % ["archives" 1])) #"duplicate native archive"]
           [#(update % "archives" (fn [rows] (filterv (fn [row] (= "libLean.a" (get row "name"))) rows))) #"replacement archives are missing"]
           [#(assoc-in % ["object_archives" 0 "object" "sha256"] "wrong") #"object archive assignments differ"]
           [#(assoc-in % ["object_archives" 0 "archive"] "unknown.a") #"object archive is missing"]]]
    (with-json (.resolve root "objects.json") transform #(is (thrown-with-msg? Exception message (materialize))))))
(deftest single-object-default-assignment-is-still-supported
  (with-json config #(assoc % "native_replacements" [{}])
    (fn []
      (let [options (assoc (fresh-options) :objects-json nil :object "lean.o" :object-sha256 (sha (.resolve root "lean.o")))
            result (prefix/materialize! (inputs/bindings) options)
            record (j/read-file result)]
        (is (= 4 (count (get record "native_inputs"))))
        (is (= 1 (count (get record "rows"))))
        (is (= (get record "epoch_key") (prefix/check! (inputs/bindings) config (.getParent result))))))))
(deftest malformed-object-arrays-and-duplicate-missing-roots-retain-their-contracts
  (doseq [key ["objects" "archives" "object_archives"]]
    (with-json (.resolve root "objects.json") #(assoc % key nil)
      #(is (thrown-with-msg? Exception #"incomplete native object receipt" (materialize)))))
  (with-json config #(update % "project_boundary_roots" into ["Lean.Missing" "Lean.Missing"])
    (fn []
      (let [record (j/read-file (materialize))]
        (is (= ["Lean.Missing"] (get record "required_roots_missing")))))))
(deftest command-deadline-failure-keeps-raw-success-and-diagnostics
  (let [error (try
                (f/run! ["/bin/sh" "-c" "trap 'exit 0' TERM; printf out; printf err >&2; while :; do :; done"]
                        {:capture? true :timeout-ms 200 :grace-ms 80})
                (catch Exception error error))]
    (is (re-find #"exit 124, raw 0" (.getMessage ^Throwable error)))
    (is (:timed-out (ex-data error)))
    (is (= 0 (get-in (ex-data error) [:raw-exit :raw-exit-code])))
    (is (= "out" (get-in (ex-data error) [:result :stdout])))
    (is (= "err" (get-in (ex-data error) [:result :stderr])))))
(deftest input-changes-during-smoke-prevent-publication
  (with-bytes (.resolve root "driver.cpp")
    (fn [driver]
      (let [options (fresh-options) original f/run!]
        (with-redefs [f/run! (fn
                              ([command] (original command))
                              ([command options]
                               (let [result (original command options)]
                                 (when (= "--print-libdir" (last command)) (spit (str driver) "changed\n" :append true)) result)))]
          (is (thrown-with-msg? Exception #"changed invocation input" (prefix/materialize! (inputs/bindings) options))))
        (is (not (Files/exists (f/child (:prefix options) "CORE-PREFIX.json") b/no-links)))))))
(deftest failed-native-smoke-cannot-publish-a-prefix-record
  (with-bytes (.resolve root "host")
    (fn [host]
      (spit (str host) "#!/bin/sh\necho /wrong/prefix\n")
      (with-json (.resolve root "native-tests.json") #(assoc % "host" {"path" (str host) "sha256" (sha host)})
        (fn []
          (let [options (fresh-options)]
            (is (thrown-with-msg? Exception #"wrong detached prefix" (prefix/materialize! (inputs/bindings) options)))
            (is (not (Files/exists (f/child (:prefix options) "CORE-PREFIX.json") b/no-links)))))))))
(deftest detached-copy-never-overwrites-an-ordinary-file
  (let [source (.resolve root "driver.cpp") destination (.resolve root "already-present")]
    (spit (str destination) "keep me")
    (is (thrown-with-msg? Exception #"refusing to overwrite" (f/copy-new! (inputs/bindings) source destination)))
    (is (= "keep me" (slurp (str destination))))))

(let [result (run-tests 'prefix-test)]
  (shutdown-agents)
  (System/exit (if (zero? (+ (:fail result) (:error result))) 0 1)))
