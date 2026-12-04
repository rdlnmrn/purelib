(ns core-bootstrap-test
  "Synthetic proof-part bytes exercise orchestration; real C and ar exercise native checkpoint contracts."
  (:require [clojure.test :refer [deftest is run-tests]] [clojure.string :as str]
            [purelib.artifacts.bytes :as b] [purelib.json :as j]
            [purelib.kernel.inputs :as inputs] [purelib.toolchain.core-bootstrap :as core]
            [purelib.toolchain.epoch-job :as job] [purelib.toolchain.files :as f]
            [purelib.toolchain.preparation :as sdk])
  (:import [java.nio.file Files FileVisitOption]))

(defn temporary [function]
  (let [root (Files/createTempDirectory "core-bootstrap-" (make-array java.nio.file.attribute.FileAttribute 0))]
    (try (function root)
      (finally (with-open [paths (Files/walk root (make-array FileVisitOption 0))]
                 (doseq [path (reverse (sort (iterator-seq (.iterator paths))))] (Files/deleteIfExists path)))))))
(defn put [root filename contents]
  (let [path (f/child root filename)] (sdk/mkdir! (.getParent path)) (spit (str path) contents) path))
(defn executable [root filename contents]
  (let [path (put root filename contents)] (.setExecutable (.toFile path) true false) path))
(defn fixture [root]
  (let [base (sdk/mkdir! (f/child root "base")) cache (sdk/mkdir! (f/child root "cache"))
        _ (executable base "bin/lean"
            (str "#!/bin/sh\nset -eu\nsource=$6\nmode=$(cat \"$source\")\n"
                 "while [ \"$1\" != -o ]; do shift; done\nstem=${2%.olean}\nname=${stem##*/}\n"
                 "counts=$(dirname \"$0\")/counts\nmkdir -p \"$counts\"\nprintf 'compiled\\n' >> \"$counts/$name\"\n"
                 "case $mode in fail) exit 7;; mutate) printf 'changed during compile' > \"$source\";; esac\n"
                 "for extension in .olean .olean.server .olean.private .ir.sig .ir .ilean .c; do\n"
                 "if [ \"$mode:$extension\" = missing:.olean.private ]; then continue; fi\n"
                 "if [ \"$extension\" = .c ]; then\n"
                 "if [ \"$name\" = M ]; then printf 'int initialize_M(void){return 0;}\\n'; else\n"
                 "printf 'extern int initialize_M(void);\\nint initialize_PrivateLeanCLI(int n){return initialize_M();}\\n"
                 "int runtime_initialize_PrivateLeanCLI(int n){return 4;}\\n"
                 "int main(void){int res; res = runtime_initialize_PrivateLeanCLI(1 /* builtin */); return res;}\\n'\n"
                 "fi\nelse printf 'SYNTHETIC PROOF PART ONLY %s%s' \"$name\" \"$extension\"; fi > \"$stem$extension\"\ndone\n"))
        _ (executable base "bin/leanc" "#!/bin/sh\nexec /usr/bin/cc \"$@\"\n")
        source (put cache "source/M.lean" "ok")
        cli (put root "driver.lean" "synthetic driver")
        config-path (put root "config.json" "{}")
        parts (into {} (for [module ["Dep" "M"]]
                         [module (into {} (for [part job/parts]
                                           [part (core/canonical-bind! (inputs/bindings)
                                                   (put base (str "lib/lean/" module part) (str "SYNTHETIC INPUT " module part)))]))]))
        contexts (into {} (for [module ["M" "Dep"]]
                            [module {"module" module "package" "synthetic" "isModule" true "parts" (parts module)}]))
        _ (put root "original.c" "int initialize_M(void){return 7;}\n")
        _ (put root "other.c" "int initialize_other(void){return 0;}\n")
        original (f/child root "first/M.c.o.export") other (f/child root "second/M.c.o.export")
        _ (sdk/mkdir! (.getParent original)) _ (sdk/mkdir! (.getParent other))
        _ (f/run! ["/usr/bin/cc" "-c" (f/child root "original.c") "-o" original] {:capture? true})
        _ (f/run! ["/usr/bin/cc" "-c" (f/child root "other.c") "-o" other] {:capture? true})
        _ (f/run! ["ar" "qcs" (f/child base "lib/lean/libLean.a") original other] {:capture? true})
        _ (doseq [name ["libInit.a" "libStd.a" "libleancpp.a" "libleanrt.a"]]
            (f/run! ["ar" "rcs" (f/child base (str "lib/lean/" name))] {:capture? true}))
        config {"native_bootstrap_modules" [] "upstream_native_tools" {}
                "sources" [{"module" "M" "candidate_source_sha256" (b/file-sha source)}]
                "native_replacements" [{"module" "M" "archive_member" "M.c.o.export" "instance" 1
                                        "original_member_count" 2 "initializer_symbol" "initialize_M"}]
                "native_driver_source" "driver.lean" "native_driver_source_sha256" (b/file-sha cli)
                "native_driver_imports" ["M"]}]
    {:base base :cache cache :config config :config-path config-path :contexts contexts
     :graph {"Dep" [] "M" ["Dep"]} :sources {"M" (core/canonical-bind! (inputs/bindings) source)} :source source}))
(defn prepare
  ([fixture] (prepare fixture false))
  ([fixture reuse-only?]
   (core/prepare! (assoc (sdk/session) :reuse-only? reuse-only?) (:base fixture) (:cache fixture) (:config fixture) (:config-path fixture)
                 (:graph fixture) (:contexts fixture) (:sources fixture))))

(deftest unchanged-native-bootstrap-source-binds-both-original-and-detached-bytes
  (temporary
    (fn [root]
      (let [base (sdk/mkdir! (f/child root "base"))
            upstream (put base "src/lean/Lean/Attributes.lean" "original installer")
            detached (put root "source/Lean/Attributes.lean" "original installer")
            pin (core/canonical-bind! (inputs/bindings) detached)
            module "Lean.Attributes"
            row {"module" module "reemit_source_sha256" (get pin "sha256")}
            config {"combined_frontend" {} "native_replacements" [row]}
            originals [{"module" module "immutable" pin}]
            candidate {"Other" {"sha256" "patched"}}
            bind (fn [cfg sources pins] (core/bootstrap-sources! (inputs/bindings) base cfg sources pins))]
        (is (= (assoc candidate module pin) (bind config candidate originals)))
        (is (= candidate (bind (assoc config "native_replacements" [(dissoc row "reemit_source_sha256")]) candidate originals)))
        (is (thrown-with-msg? Exception #"invalid unchanged native source" (bind config candidate [])))
        (is (thrown-with-msg? Exception #"invalid unchanged native source" (bind config (assoc candidate module pin) originals)))
        (is (thrown-with-msg? Exception #"invalid unchanged native source"
                              (bind (dissoc config "combined_frontend") candidate originals)))
        (spit (str detached) "different copy")
        (is (thrown-with-msg? Exception #"stale bytes" (bind config candidate originals)))
        (spit (str detached) "original installer")
        (spit (str upstream) "other upstream installer")
        (is (thrown-with-msg? Exception #"invalid unchanged native source" (bind config candidate originals)))))))

(deftest dependency-closure-and-selected-order-reject-incomplete-graphs
  (is (= #{"a" "b" "c"} (core/closure {"a" ["b"] "b" ["c"] "c" []} ["a"])))
  (is (= ["a" "b" "c"] (core/topological {"a" [] "b" ["a"] "c" ["b"]} ["c" "b" "a"])))
  (is (thrown? Exception (core/closure {"a" ["missing"]} ["a"])))
  (is (thrown? Exception (core/topological {"a" ["b"] "b" ["a"]} ["a" "b"]))))

(deftest interrupted-copy-does-not-publish-a-partial-source
  (temporary
    (fn [root]
      (let [source (put root "original.lean" "complete source") destination (f/child root "owned/source.lean")
            binding (inputs/bindings)]
        (is (thrown? Exception
              (with-redefs [f/copy-new! (fn [_ _ temporary] (spit (str temporary) "partial") (throw (ex-info "interrupted copy" {})))]
                (core/copy-checked! binding source destination))))
        (is (not (Files/exists destination b/no-links)))
        (is (empty? (sdk/files-in (.getParent destination) false nil)))
        (core/copy-checked! binding source destination)
        (is (= "complete source" (b/read-text destination)))
        (is (thrown? Exception (core/copy-checked! binding source source)))))))

(deftest native-archive-selects-one-duplicate-and-host-uses-full-initialization
  (temporary
    (fn [root]
      (let [fixture (fixture root) first-run (prepare fixture) cache (:cache fixture)
            _ (is (= 0 (:raw-exit-code (f/run! [(get-in first-run [:host "path"])] {:capture? true}))))
            members (:stdout (f/run! ["ar" "t" (get-in first-run [:archive "archive" "path"])] {:capture? true}))
            _ (is (= ["M.c.o.export"] (str/split-lines members)))
            checkpoints (concat [(f/child cache "native/ARCHIVE.json") (f/child cache "native/HOST.json")
                                  (f/child cache "native/M.OBJECT.json")]
                                (sdk/files-in (f/child cache "bootstrap") true ".COMPILE.json"))
            before (into {} (map #(vector % [(b/file-sha %) (Files/getLastModifiedTime % b/no-links)])) checkpoints)
            second-run (prepare fixture)]
        (is (= (:host first-run) (:host second-run)))
        (is (= before (into {} (map #(vector % [(b/file-sha %) (Files/getLastModifiedTime % b/no-links)])) checkpoints)))
        (doseq [name ["M" "PrivateLeanCLI"]]
          (is (= "compiled\n" (b/read-text (f/child (:base fixture) (str "bin/counts/" name))))))
        (spit (get-in second-run [:host "path"]) "CORRUPT HOST")
        (is (thrown-with-msg? Exception #"stale bytes" (prepare fixture)))))))

(deftest incomplete-corrupt-and-failed-compiler-outputs-are-not-checkpoints
  (doseq [mode ["missing" "fail" "mutate"]]
    (temporary
      (fn [root]
        (let [fixture (fixture root) _ (spit (str (:source fixture)) mode)
              pin (core/canonical-bind! (inputs/bindings) (:source fixture))
              fixture (-> fixture (assoc-in [:sources "M"] pin)
                          (assoc-in [:config "sources" 0 "candidate_source_sha256"] (get pin "sha256")))]
          (is (thrown? Exception (prepare fixture)))
          (is (not (Files/exists (f/child (:cache fixture) "bootstrap/M.COMPILE.json") b/no-links)))
          (is (= (if (= mode "fail") 7 0)
                 (get (j/read-file (f/child (:cache fixture) "bootstrap/M-exit.json")) "raw_exit_code"))))))))

(deftest mismatched-declared-source-is-rejected-before-any-compiler
  (temporary
    (fn [root]
      (let [fixture (fixture root)]
        (is (thrown-with-msg? Exception #"native source differs"
              (prepare (assoc-in fixture [:sources "M" "sha256"] "wrong"))))
        (is (not (Files/exists (f/child (:base fixture) "bin/counts/M") b/no-links)))))))

(deftest archive-instance-and-repeated-selection-are-checked-before-publication
  (temporary
    (fn [root]
      (let [fixture (fixture root)]
        (is (thrown-with-msg? Exception #"wrong archive member instance"
              (prepare (assoc-in fixture [:config "native_replacements" 0 "instance"] 2))))
        (is (not (Files/exists (f/child (:cache fixture) "native/ARCHIVE.json") b/no-links)))))))

(deftest duplicate-replacements-share-one-original-archive-inventory-and-never-publish
  (temporary
    (fn [root]
      (let [fixture (fixture root) queries (atom 0) query sdk/query!]
        (with-redefs [sdk/query! (fn [session command cwd]
                                 (when (= ["ar" "t"] (vec (take 2 command))) (swap! queries inc))
                                 (query session command cwd))]
          (is (thrown-with-msg? Exception #"duplicate native archive member selection"
                (prepare (update-in fixture [:config "native_replacements"] #(into % %))))))
        (is (= 1 @queries))
        (is (not (Files/exists (f/child (:cache fixture) "native/ARCHIVE.json") b/no-links)))))))

(deftest corrupt-bootstrap-private-part-is-retained-and-rejected
  (temporary
    (fn [root]
      (let [fixture (fixture root) _ (prepare fixture)
            receipt (f/child (:cache fixture) "bootstrap/M.COMPILE.json") before (b/read-text receipt)
            private-part (get-in (j/read-file receipt) ["parts" ".olean.private" "path"])]
        (spit private-part "CORRUPT PRIVATE INPUT")
        (is (thrown-with-msg? Exception #"stale bytes" (prepare fixture)))
        (is (= before (b/read-text receipt)))))))

(deftest native-only-inspection-reuses-success-and-refuses-a-new-link
  (temporary
    (fn [root]
      (let [fixture (fixture root) first-run (prepare fixture) host (f/path (get-in first-run [:host "path"]))
            before (b/file-sha host) receipt (f/child (:cache fixture) "native/HOST.json")]
        (is (= (:host first-run) (:host (prepare fixture true))))
        (Files/delete receipt)
        (is (thrown-with-msg? Exception #"cannot replace the native compiler" (prepare fixture true)))
        (is (= before (b/file-sha host)))
        (doseq [name ["M" "PrivateLeanCLI"]]
          (is (= "compiled\n" (b/read-text (f/child (:base fixture) (str "bin/counts/" name))))))))))

(when-not (some-> (resolve (quote purelib.testing/*in-process*)) deref)
  (let [result (run-tests 'core-bootstrap-test)]
    (shutdown-agents)
    (System/exit (if (zero? (+ (:fail result) (:error result))) 0 1))))
