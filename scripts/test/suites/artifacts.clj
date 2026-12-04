(ns purelib.test.artifacts
  "Binary reader rejection, retained observations and complete compiled-input identities."
  (:require [clojure.data.json :as json] [clojure.test :refer [deftest is]] [purelib.testing :as t] [purelib.testing.artifacts :as fixtures]
            [purelib.artifacts.bytes :as b] [purelib.artifacts.cli :as cli]
            [purelib.artifacts.identity :as identity] [purelib.artifacts.imports :as imports]
            [purelib.artifacts.preparation :as preparation]
            [purelib.artifacts.inputs :as inputs] [purelib.artifacts.module-data :as data]
            [purelib.kernel.writer :as writer] [purelib.verification.lock :as lock]))

(deftest binary-storage-import-and-equality-controls
  (t/with-temp [directory "reader-controls-"]
    (is (zero? (:raw-exit-code
                (t/suite! directory "scripts/test/lean_module_data/artifacts_test.clj"
                          "purelib.artifacts-test/run-suite" (fixtures/fixtures directory) {}))))))

(defn- request [directory roots & [shared]]
  (inputs/execute {"modules" roots "search" [(str (.resolve directory "modules"))] "shared" (or shared [])}))

(deftest input-consumers-retain-the-same-header-observation
  (t/with-temp [directory "input-observations-"]
    (fixtures/fixtures directory)
    (let [module (imports/load! (imports/context [(str (.resolve directory "modules"))]) "Good" false)
          parts (.-parts (.-decoder module)) roots (set (map #(.-root %) (.-roots module)))
          calls (volatile! 0) ctor b/ctor]
      (with-redefs [b/ctor (fn [& args]
                            (when (and (identical? parts (first args)) (roots (second args))) (vswap! calls inc))
                            (apply ctor args))]
        (inputs/input-imports module)
        (doseq [private? [false true false true]] (imports/module-imports module private?))
        (doseq [region (.-roots module)] (data/header module region))
        (is (= 3 (count roots) @calls))))))

(deftest complete-byte-identities-and-shared-support
  (t/with-temp [directory "input-identities-"]
    (fixtures/fixtures directory)
    (let [first (request directory ["Good"])]
      (is (= "purelib-compiled-inputs-v1" (:schema first)))
      (is (= (:keys first) (:keys (request directory ["«Good»"]))))
      (doseq [suffix [".olean.private" ".ir"]]
        (let [path (.resolve directory (str "modules/Good" suffix)) original (java.nio.file.Files/readAllBytes path) changed (aclone original)
              at (dec (alength changed))]
          (aset-byte changed at (unchecked-byte (bit-xor 1 (aget changed at))))
          (t/put! directory (str "modules/Good" suffix) changed)
          (is (not= (:keys first) (:keys (request directory ["Good"]))))
          (t/put! directory (str "modules/Good" suffix) original)
          (is (= (:keys first) (:keys (request directory ["Good"])))))))
    (let [first (request directory ["Good" "Other"] ["Other"])
          path (.resolve directory "modules/Other.olean") changed (java.nio.file.Files/readAllBytes path) at (dec (alength changed))]
      (aset-byte changed at (unchecked-byte (bit-xor 1 (aget changed at))))
      (t/put! directory "modules/Other.olean" changed)
      (let [later (request directory ["Good" "Other"] ["Other"])]
        (is (= (get (into {} (:keys first)) "Good") (get (into {} (:keys later)) "Good")))
        (is (not= (get (into {} (:cache_keys first)) "Good") (get (into {} (:cache_keys later)) "Good")))))))

(deftest invalid-inputs-fail-before-publishing-keys
  (t/with-temp [directory "input-rejections-"]
    (fixtures/fixtures directory)
    (doseq [roots [[] ["Good" "Good"] ["Good" "«Good»"] ["Cycle"] ["MissingIR"] ["MissingPrivate"] ["BadFlags"]]]
      (is (thrown? Exception (request directory roots)) (str roots)))
    (is (thrown? Exception (request directory ["Good"] ["Missing"])))
    (let [changed (java.nio.file.Files/readAllBytes (.resolve directory "modules/Good.olean.private"))]
      (aset-byte changed 40 (unchecked-byte (bit-xor 1 (aget changed 40))))
      (t/put! directory "modules/Good.olean.private" changed)
      (is (thrown? Exception (request directory ["Good"]))))))


(defn- comparison-inputs! [directory {:keys [target owner fields] :or {target "Inputs.one" owner "Inputs.Helpers"}}]
  (let [write! (fixtures/artifacts directory)]
    (write! "Inputs.Values" [["Inputs.one" 0 0] ["Inputs.two" 0 0]])
    (write! owner [["_private.Inputs.Helpers.0.helper" 1 0 target fields]] {:imports ["Inputs.Values"]})
    (write! "Inputs.Entry" [["Inputs.entry" 1 0 "_private.Inputs.Helpers.0.helper"]] {:imports [owner]})
    {:modules ["Inputs.Entry"] :search [(str directory)]}))

(deftest selected-compiled-identity-retains-private-closure-and-field-evidence
  (t/with-temp [directory "selected-compiled-identity-"]
    (let [side (fn [label options] (comparison-inputs! (.resolve directory label) options))
          left (side "left" {})
          same (side "same" {})
          changed (side "changed" {:target "Inputs.two"})
          moved (side "moved" {:owner "Inputs.Moved"})
          missing (side "missing" {:target "Inputs.unresolved"})
          metadata (side "metadata" {:fields {:metadata "retained metadata"}})
          metadata-altered (side "metadata-altered" {:fields {:metadata "altered metadata"}})
          cache (side "cache" {:fields {:cache (bit-shift-left 1 47)}})
          selected ["Inputs.entry"] helper "_private.Inputs.Helpers.0.helper"
          compare! #(identity/compare! %1 %2 selected)
          equal (compare! left same)
          different (compare! left changed)
          different-owner (compare! left moved)
          partial (compare! left missing)
          md (compare! metadata metadata-altered)
          inconclusive (compare! left cache)]
      (is (= :equal (:status equal)))
      (is (= ["Inputs.entry" helper "Inputs.one"] (mapv :declaration (:bindings equal))))
      (is (= ["Inputs.Helpers" "Inputs.Helpers"] (mapv :owner ((juxt :left :right) (second (:bindings equal))))))
      (is (not= (get-in equal [:left :artifacts "resolutions"]) (get-in equal [:right :artifacts "resolutions"])))
      (is (= :different (:status different)))
      (is (= helper (get-in different [:first_difference :declaration])))
      (is (= #{"Inputs.entry" helper "Inputs.one" "Inputs.two"} (set (map :declaration (:bindings different)))))
      (is (= :different (:status different-owner)))
      (is (= :owner (get-in different-owner [:first_difference :field])))
      (is (= :inconclusive (:status partial)))
      (is (= {:reason :missing-binding :declaration "Inputs.unresolved" :sides [:left :right]} (first (:unresolved partial))))
      (is (= helper (get-in partial [:first_difference :declaration])))
      (is (= :different (:status md)))
      (is (= :atom (get-in md [:first_difference :field])))
      (is (= :inconclusive (:status inconclusive)))
      (is (= :cache-word (get-in inconclusive [:unresolved 0 :reason])))
      (is (nil? (:first_difference inconclusive)))
      (doseq [field [:binder-info :nondep]]
        (let [before (side (str (name field) "-original") {:fields {field 0}})
              after (side (str (name field) "-changed")
                          {:fields {field 1 :cache (bit-shift-left 1 47)}})
              result (compare! before after)]
          (is (= :different (:status result)) (name field))
          (is (= {:declaration helper :field :scalar :kind "Expr" :path [0 1]}
                 (:first_difference result)) (name field))))
      (is (thrown? Exception (identity/compare! left same [])))
      (is (thrown? Exception (identity/compare! left same ["Inputs.entry" "Inputs.«entry»"])))
      (let [output (with-out-str
                     (is (= 2 (cli/main! ["compare-contracts"
                                          "--left-module" "Inputs.Entry" "--right-module" "Inputs.Entry"
                                          "--left-search-path" (first (:search left))
                                          "--right-search-path" (first (:search cache)) "Inputs.entry"]))))]
        (is (= "inconclusive" (get (json/read-str output) "status")))))))

(deftest selected-compiled-identity-rechecks-package-routing
  (t/with-temp [directory "compiled-identity-route-"]
    (let [left (comparison-inputs! (.resolve directory "left") {})
          right (comparison-inputs! (.resolve directory "right") {})
          redirect (.resolve directory "redirect")
          right (update right :search #(into [(str redirect)] %))
          verify! preparation/verify-resolutions!]
      (with-redefs [preparation/verify-resolutions!
                    (fn [side]
                      (when (= (mapv str (:search side)) (:search right)) (comparison-inputs! redirect {}))
                      (verify! side))]
        (is (thrown-with-msg? Exception #"compiled module resolution changed"
                              (identity/compare! left right ["Inputs.entry"])))))))


(deftest selected-compiled-identity-refuses-a-live-build-writer
  (t/with-temp [directory "compiled-identity-lease-"]
    (let [package (.resolve directory ".lake/packages/unbuilt")
          unavailable (.resolve package ".lake/build/lib/lean")
          search (.resolve directory ".lake/build/lib/lean")
          request ["compare-contracts" "--left-module" "Inputs.Entry" "--right-module" "Inputs.Entry"
                   "--left-search-path" (str unavailable) "--right-search-path" (str unavailable)
                   "--left-search-path" (str search) "--right-search-path" (str search) "Inputs.entry"]
          error (java.io.StringWriter.)
          output (java.io.StringWriter.)]
      (t/put! directory ".git" "worktree marker")
      (t/put! package ".git" "unbuilt package marker")
      (comparison-inputs! search {})
      (lock/with-lock! (.resolve directory ".lake/BUILD.lock")
        #(binding [*err* error] (is (= 2 (cli/main! request)))))
      (is (re-find #"another completion-check run is active" (str error)))
      (binding [*out* output] (is (= 0 (cli/main! request))))
      (is (= "equal" (get (json/read-str (str output)) "status"))))))

(defn- format-four-header []
  (let [header (writer/little-buffer 80)]
    (.put header (byte-array [111 108 101 97 110 4 1]))
    (.put header (.getBytes "4.37.0-rc1" java.nio.charset.StandardCharsets/UTF_8))
    (.position header 40)
    (.put header (.getBytes "0b77e12952ad39077d80d8bd6b66d601f225c321"
                            java.nio.charset.StandardCharsets/UTF_8))
    (.array header)))

(deftest format-four-payload-rejects-trailer-pointers-and-length-changes
  (t/with-temp [directory "format-four-"]
    (let [packet (writer/writer (format-four-header) 65536)
          empty-array (writer/array! packet [])
          root (writer/ctor! packet 0 [empty-array empty-array empty-array empty-array empty-array 1 1]
                             (byte-array [0]))
          module-path (.resolve directory "Example.olean")]
      (writer/write! packet module-path root)
      (let [module (imports/open-module (imports/context [directory]) "Example" module-path false)]
        (is (= [] (imports/module-imports module false)))
        (is (= 7 (count (imports/data module false)))))
      (let [raw (java.nio.file.Files/readAllBytes module-path)
            position (- (alength raw) 8)]
        (doseq [[offset value] [[88 8] [96 (+ (:base packet) position)] [position 1]]]
          (let [bad (java.nio.ByteBuffer/wrap (aclone raw))]
            (.order bad java.nio.ByteOrder/LITTLE_ENDIAN)
            (.putLong bad offset value)
            (t/put! directory "Example.olean" (.array bad))
            (is (thrown? Exception
                  (imports/open-module (imports/context [directory]) "Example" module-path false)))))))))

(deftest split-interpreter-artifacts-bind-the-signature-and-body
  (t/with-temp [directory "interpreter-layout-four-"]
    (let [signature (.resolve directory "Example.ir.sig")
          body (.resolve directory "Example.ir")
          module-root (fn [packet is-module shared-array]
                        (writer/ctor! packet 0 (into (vec (repeat 5 shared-array)) [1 1])
                                      (byte-array [(if is-module 1 0)])))
          write-signature! (fn [extra?]
                             (let [packet (writer/writer (format-four-header) 262144)
                                   shared (writer/array! packet [])]
                               (when extra? (writer/string! packet "new signature content"))
                               (writer/write! packet signature (module-root packet false shared))
                               shared))
          check #(inputs/execute {"modules" ["Example"] "search" [(str directory)] "ir_imports" true})]
      (doseq [[suffix base] [["" 65536] [".server" 131072] [".private" 196608]]]
        (let [packet (writer/writer (format-four-header) base)]
          (writer/write! packet (.resolve directory (str "Example.olean" suffix))
                         (module-root packet true (writer/array! packet [])))))
      (let [shared (write-signature! false)
            packet (writer/writer (format-four-header) 327680)]
        (writer/write! packet body (module-root packet true shared)))
      (let [before (check)
            _ (write-signature! true)
            after (check)]
        (is (= [(str signature) (str body)] (get-in after [:inventory :modules 0 :interpreter_files])))
        (is (= (:metadata_keys before) (:metadata_keys after)))
        (is (not= (:keys before) (:keys after))))
      (java.nio.file.Files/delete signature)
      (is (thrown? java.nio.file.NoSuchFileException (check))))))
