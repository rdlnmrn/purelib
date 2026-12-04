(ns source-catalog-test
  (:require [clojure.test :refer [deftest is run-tests]] [clojure.data.json :as json]
            [purelib.source.catalog :as catalog] [purelib.source.checks :as checks]
            [purelib.source.lex :as lex]
            [purelib.source.facts :as facts] [purelib.source.policy :as policy]
            [purelib.source.surfaces :as surfaces]
            [purelib.source.authored-names :as authored] [purelib.source.namespace-prefixes :as prefixes]
            [purelib.kernel.inputs :as inputs] [purelib.toml :as toml] [purelib.artifacts.bytes :as b] [purelib.json :as j])
  (:import [java.nio.file Files Path]))
(defn temporary [f]
  (let [root (Files/createTempDirectory "source-check-test-" (make-array java.nio.file.attribute.FileAttribute 0))]
    (try (f root)
         (finally (with-open [paths (Files/walk root (make-array java.nio.file.FileVisitOption 0))]
                    (doseq [path (reverse (sort (iterator-seq (.iterator paths))))] (Files/deleteIfExists path)))))))
(defn put! [root relative text]
  (let [path (.resolve ^Path root ^String relative)]
    (Files/createDirectories (.getParent path) (make-array java.nio.file.attribute.FileAttribute 0))
    (spit (str path) text :encoding "UTF-8") path))
(defn bad? [f pattern] (try (f) false (catch Exception error (boolean (re-find pattern (.getMessage error))))))
(def minimal-config "[[lean_lib]]\nname = 'Scripts'\nroots = ['scripts.Check']\n")
(deftest complete-toml-parsing
  (let [source (str "title = 'literal # text'\nquoted = \"a\\nb\"\n[table]\nitems = [1, 2,]\n"
                    "\"key.with.dots\" = {a = true, b = ['x', 'y']}\n[[targets]]\nname='first'\n[[targets]]\nname='second'\n")]
    (is (= {"title" "literal # text" "quoted" "a\nb" "table" {"items" [1 2] "key.with.dots" {"a" true "b" ["x" "y"]}}
            "targets" [{"name" "first"} {"name" "second"}]} (toml/parse source))))
  (doseq [source ["a=1\na=2" "valid=true\n[broken" "valid=true\narray=[1" "[table]\na=1\n[table]\nb=2" "a=wrong"]]
    (is (bad? #(toml/parse source) #"invalid TOML"))))
(deftest source-census-and-currentness
  (temporary
    (fn [root]
      (let [source (put! root "Purelib/Subject.lean" "module\r\ndef x := 1\r\n")]
        (put! root ".worktrees/child/Purelib/Other.lean" "module\n")
        (put! root ".lake/Generated.lean" "module\n")
        (put! root "scripts/Check.lean" "module\n")
        (put! root "scripts/NotConfigured.lean" "module\n")
        (put! root "lakefile.toml" minimal-config)
        (is (= [source] (catalog/discover-active root {} false)))
        (is (= ["Purelib.Subject" "scripts.Check"] (mapv #(catalog/module-name (catalog/label root %))
                                                                       (catalog/discover-active root (toml/parse minimal-config) true))))
        (let [session (catalog/session root) paths (catalog/scope! session :active [])]
          (is (= 2 (catalog/reduce-sources session paths (fn [n _ analysis] (is (instance? purelib.source.facts.Analysis analysis)) (inc n)) 0)))
          (is (nil? (catalog/verify! session)))
          (let [attrs (Files/getLastModifiedTime source b/no-links)]
            (put! root "Purelib/Subject.lean" "module\r\ndef x := 2\r\n")
            (Files/setLastModifiedTime source attrs)
            (is (bad? #(catalog/verify! session) #"changed invocation input"))))
        (let [session (catalog/session root)]
          (catalog/scope! session :active [])
          (put! root "Purelib/New.lean" "module\n")
          (is (bad? #(catalog/verify! session) #"changed source scope")))
        (put! root "Unclassified.lean" "module\n")
        (is (bad? #(catalog/discover-active root {} false) #"unclassified"))
        (Files/delete (.resolve root "Unclassified.lean"))
        (Files/delete (.resolve root "scripts/Check.lean"))
        (is (bad? #(catalog/discover-active root (toml/parse minimal-config) true) #"missing configured"))))))
(deftest strict-files-and-explicit-scopes
  (temporary
    (fn [root]
      (let [source (put! root "File.lean" "module\n")]
        (is (bad? #(catalog/scope! (catalog/session root) :git [source source]) #"distinct"))
        (is (bad? #(catalog/scope! (catalog/session root) :git [(.resolve root "Missing.lean")]) #"existing"))
        (is (bad? #(catalog/scope! (catalog/session root) :git [(put! root "Wrong.txt" "module")]) #"existing"))
        (Files/write source (byte-array [(unchecked-byte 255)]) (make-array java.nio.file.OpenOption 0))
        (is (thrown? java.nio.charset.CharacterCodingException (catalog/read! (catalog/session root) source)))))))
(deftest ordinary-file-links-retain-module-identities-without-following-directory-links
  (temporary
    (fn [root]
      (let [source (put! root "Purelib/Original.lean" "module\n") alias (.resolve root "Purelib/Alias.lean")]
        (Files/createSymbolicLink alias source (make-array java.nio.file.attribute.FileAttribute 0))
        (Files/createSymbolicLink (.resolve root "Purelib/Directory.lean") (.resolve root "Purelib") (make-array java.nio.file.attribute.FileAttribute 0))
        (is (= ["Purelib.Alias" "Purelib.Original"] (mapv #(catalog/module-name (catalog/label root %)) (catalog/discover-active root {} false))))))))
(deftest git-and-rg-source-scopes
  (temporary
    (fn [root]
      (catalog/command-output root ["git" "init" "-q"])
      (put! root ".gitignore" ".lake/\n")
      (put! root "Tracked.lean" "module\n")
      (catalog/command-output root ["git" "add" "Tracked.lean"])
      (put! root "New.lean" "module\n")
      (put! root "name with\nnewline.lean" "module\n")
      (put! root ".Hidden.lean" "module\n")
      (put! root ".lake/Generated.lean" "module\n")
      (is (= #{"Tracked.lean" "New.lean" "name with\nnewline.lean" ".Hidden.lean"} (set (map #(catalog/label root %) (catalog/visible root :git)))))
      (is (= #{"Tracked.lean" "New.lean" "name with\nnewline.lean" ".Hidden.lean"} (set (map #(catalog/label root %) (catalog/visible root :rg))))))))
(deftest one-source-observation
  (let [calls (atom 0) original lex/lex source "module\nnamespace Purelib.Subject\ndef x := 1\nend Purelib.Subject\n"]
    (with-redefs [lex/lex (fn [text] (swap! calls inc) (original text))]
      (let [analysis (facts/prepare source)]
        (is (identical? analysis (facts/prepare analysis)))
        (is (= [] (policy/violations analysis)))
        (is (= 1 (:declarations (authored/inspect-source "Fixture.lean" analysis))))
        (is (= [] (:prefixes (prefixes/inspect-source "Fixture.lean" analysis))))
        (is (= [] (facts/imports analysis)))
        (is (identical? (:code analysis) @(:labeled analysis)))
        (is (identical? (:code analysis) @(:quoted analysis)))
        (is (identical? (:tokens analysis) (:raw-tokens (meta @(:inventory analysis)))))
        (is (identical? (:text analysis) (:text (meta @(:inventory analysis)))))
        (is (= 1 @calls))))))
(deftest streaming-source-checks-cover-distinct-scopes-and-detect-changed-inputs
  (temporary
    (fn [root]
      (catalog/command-output root ["git" "init" "-q"])
      (put! root "lakefile.toml" minimal-config)
      (let [subject (put! root "Purelib/Subject.lean" (str "module\n" (apply str (for [n (range 6)]
                                                                      (str "def x" n " := Purelib.LongSubject.DeepNamespace.value" n "\n")))))
            script (put! root "scripts/Check.lean" "module\n") session (catalog/session root)
            calls (atom 0) lex! lex/lex
            result (with-redefs [lex/lex (fn [text] (swap! calls inc) (lex! text))] (checks/scan! session))
            observations (inputs/observations (:binding session) (inputs/rows (:binding session)))]
        (is (= 2 @calls)) (is (= [] (:policy result))) (is (= 2 (:surface_modules result)))
        (is (string? (:surface_error result)))
        (let [session (catalog/session root)
              report (checks/prefix-report session [subject] prefixes/defaults)]
          (is (= 1 (:scanned_files report))) (is (= 1 (:flagged_files report)))
          (is (= ["Purelib/Subject.lean"] (mapv :path (:files report))))
          (is (zero? (:flagged_files (checks/prefix-report session [script] prefixes/defaults))))
          (is (= 0 (checks/main! root "policy" [])))
          (put! root "Purelib/Subject.lean" "module\ndef changed := 1\n")
          (is (bad? #(inputs/adopt-observations! (inputs/bindings)
                                                 (json/read-str (j/encoded observations)))
                    #"shared input changed")))))))
(deftest project-import-all-and-import-depth-enforcement
  (is (= [] (policy/violations (facts/prepare "module\nimport all Lean.Expr\nmeta import all Init.Core\n"))))
  (doseq [header ["import all Purelib.Leaf"
                  "public import all Purelib.Leaf"
                  "private meta import all TestPurelib.Case"
                  "meta import all papers.CCL.CCL"]]
    (let [candidates (policy/candidates (facts/prepare (str "module\n" header "\n")))]
      (is (= [:engineering] (mapv :kind candidates)))
      (is (re-find #"forbidden project-internal import all:" (:message (first candidates))))))
  (let [chain-graph {"Purelib.A" #{"Purelib.B"} "Purelib.B" #{"Purelib.C"} "Purelib.C" #{}}]
    (is (= [3 ["Purelib.A" "Purelib.B" "Purelib.C"]] (surfaces/max-import-chain chain-graph)))
    (is (nil? (surfaces/check-import-depth chain-graph 3)))
    (is (bad? #(surfaces/check-import-depth chain-graph 2)
              #"project import chain depth 3 exceeds limit 2: Purelib\.A -> Purelib\.B -> Purelib\.C")))
  (is (bad? #(surfaces/max-import-chain {"Purelib.A" #{"Purelib.B"} "Purelib.B" #{"Purelib.A"}})
            #"project import cycle")))

(when-not (some-> (resolve (quote purelib.testing/*in-process*)) deref)
  (let [result (run-tests)] (when (pos? (+ (:fail result) (:error result))) (System/exit 1))))
