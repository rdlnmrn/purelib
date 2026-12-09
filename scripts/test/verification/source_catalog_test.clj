(ns source-catalog-test
  (:require [clojure.test :refer [deftest is run-tests]] [clojure.data.json :as json]
            [purelib.source.catalog :as catalog] [purelib.source.checks :as checks]
            [purelib.source.lex :as lex]
            [purelib.source.facts :as facts] [purelib.source.policy :as policy]
            [purelib.source.surfaces :as surfaces]
            [purelib.source.structure-limits :as limits]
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
              #"project import chain depth 3 exceeds limit 2: Purelib\.A -> Purelib\.B -> Purelib\.C"))
    (is (nil? (surfaces/check-public-import-depth chain-graph 3)))
    (is (bad? #(surfaces/check-public-import-depth chain-graph 2)
              #"project public-import chain depth 3 exceeds limit 2: Purelib\.A -> Purelib\.B -> Purelib\.C"))
    (is (= #{"Purelib.B"}
           (surfaces/public-dependencies #{"Purelib.A" "Purelib.B" "Purelib.C"}
                                         [["Purelib.B" "public"] ["Purelib.C" "ordinary"] ["Init.Prelude" "public"]]))))
  (is (bad? #(surfaces/max-import-chain {"Purelib.A" #{"Purelib.B"} "Purelib.B" #{"Purelib.A"}})
            #"project import cycle"))
  (is (nil? (surfaces/check-domain-dag
              {"Purelib.Curves.A" #{"Purelib.Data.B" "Purelib.Algebra.C"}
               "Purelib.Examples.Demo" #{"Purelib.Examples.Helper" "Purelib.Curves.A"}
               "Purelib.Data.B" #{"Purelib.Logic.Core"}
               "Purelib.Algebra.C" #{"Purelib.Data.B"}
               "Purelib.Logic.Core" #{}})))
  (let [solver "Purelib.LinearAlgebra.LinearProgramming.Duality"]
    (doseq [owner ["Purelib.Measure.OptimalTransport.Solver" "Purelib.Measure.Filtration.NoArbitrage.SingleStep"]]
      (is (nil? (surfaces/check-domain-dag {owner #{solver}})))
      (is (bad? #(surfaces/check-domain-dag {owner #{"Purelib.LinearAlgebra.Matrix.Determinant"}})
                #"Measure -/-> LinearAlgebra"))
      (is (bad? #(surfaces/check-domain-dag {solver #{owner}}) #"LinearAlgebra -/-> Measure")))
    (is (bad? #(surfaces/check-domain-dag {"Purelib.Measure.Distribution.Basic" #{solver}})
              #"Measure -/-> LinearAlgebra")))
  (is (bad? #(surfaces/check-domain-dag {"Purelib.Data.B" #{"Purelib.Curves.A"} "Purelib.Curves.A" #{}})
            #"forbidden upward domain imports: Purelib\.Data\.B -> Purelib\.Curves\.A \(Data -/-> Curves\)"))
  (is (bad? #(surfaces/check-domain-dag {"Purelib.Polynomial.P" #{"Purelib.Dynamics.D"} "Purelib.Dynamics.D" #{}})
            #"Polynomial -/-> Dynamics"))
  (is (bad? #(surfaces/check-domain-dag {"Purelib.Data.B" #{"Purelib.Examples.Demo"} "Purelib.Examples.Demo" #{}})
            #"Data -/-> Examples"))
  (is (bad? #(surfaces/check-domain-dag {"Purelib.Elab.Macro" #{"Purelib.Curves.A"} "Purelib.Curves.A" #{}})
            #"Elab -/-> Curves"))
  (is (bad? #(surfaces/check-domain-dag {"Purelib.Geometry.G" #{"Purelib.RootIsolation.R"} "Purelib.RootIsolation.R" #{}})
            #"Geometry -/-> RootIsolation"))
  (is (bad? #(surfaces/check-domain-dag {"Purelib.LinearAlgebra.L" #{"Purelib.Curves.C"} "Purelib.Curves.C" #{}})
            #"LinearAlgebra -/-> Curves"))
  (is (bad? #(surfaces/check-domain-dag {"Purelib.Topology.T" #{"Purelib.RootIsolation.R"} "Purelib.RootIsolation.R" #{}})
            #"Topology -/-> RootIsolation"))
  (is (bad? #(surfaces/check-domain-dag {"Purelib.Algebra.A" #{"Purelib.Riemann.R"} "Purelib.Riemann.R" #{}})
            #"Algebra -/-> Riemann"))
  (is (bad? #(surfaces/check-domain-dag {"Purelib.Approximation.A" #{"Purelib.Calculus.C"} "Purelib.Calculus.C" #{}})
            #"Approximation -/-> Calculus"))
  (is (bad? #(surfaces/check-domain-dag {"Purelib.Data.D" #{"Purelib.Polynomial.P"} "Purelib.Polynomial.P" #{}})
            #"Data -/-> Polynomial"))
  (is (bad? #(surfaces/check-domain-dag {"Purelib.Elab.E" #{"Purelib.Data.D"} "Purelib.Data.D" #{}})
            #"Elab -/-> Data"))
  (is (bad? #(surfaces/check-domain-dag {"Purelib.Computation.C" #{"Purelib.Approximation.A"} "Purelib.Approximation.A" #{}})
            #"Computation -/-> Approximation"))
  (is (bad? #(surfaces/check-domain-dag {"Purelib.Topology.T" #{"Purelib.Curves.C"} "Purelib.Curves.C" #{}})
            #"Topology -/-> Curves"))
  (is (bad? #(surfaces/check-domain-dag {"Purelib.Topology.T" #{"Purelib.RationalFunctions.R"} "Purelib.RationalFunctions.R" #{}})
            #"Topology -/-> RationalFunctions"))
  (is (bad? #(surfaces/check-domain-dag {"Purelib.Geometry.G" #{"Purelib.Calculus.C"} "Purelib.Calculus.C" #{}})
            #"Geometry -/-> Calculus"))
  (is (bad? #(surfaces/check-domain-dag {"Purelib.Approximation.A" #{"Purelib.RationalFunctions.R"} "Purelib.RationalFunctions.R" #{}})
            #"Approximation -/-> RationalFunctions"))
  (is (bad? #(surfaces/check-domain-dag {"Purelib.RootIsolation.R" #{"Purelib.Integration.I"} "Purelib.Integration.I" #{}})
            #"RootIsolation -/-> Integration"))
  (is (nil? (surfaces/check-subtree-depths
              {"Purelib.Curves.Superelliptic.A" #{"Purelib.Curves.Superelliptic.B"}
               "Purelib.Curves.Superelliptic.B" #{}}
              {"Purelib.Curves.Superelliptic.A" #{"Purelib.Curves.Superelliptic.B"}
               "Purelib.Curves.Superelliptic.B" #{}}
              {"Purelib.Curves.Superelliptic." {:all 2 :public 2}})))
  (is (bad? #(surfaces/check-subtree-depths
               {"Purelib.Curves.Superelliptic.A" #{"Purelib.Curves.Superelliptic.B"}
                "Purelib.Curves.Superelliptic.B" #{}}
               nil
               {"Purelib.Curves.Superelliptic." {:all 1 :public 1}})
            #"subtree Purelib\.Curves\.Superelliptic\. import depth 2 exceeds limit 1"))
  (is (nil? (surfaces/check-test-public-imports
              {"TestPurelib.All" #{"TestPurelib.Foo" "TestPurelib.Bar"}
               "TestPurelib.Foo" #{"Purelib.Data.X"}}
              1)))
  (is (bad? #(surfaces/check-test-public-imports
               {"TestPurelib.All" #{"TestPurelib.Foo"}
                "TestPurelib.Foo" #{"Purelib.Data.X" "Purelib.Data.Y"}}
               1)
            #"TestPurelib non-facade public-import edges 2 exceed limit 1")))

(deftest structure-field-and-variable-line-ratchets
  (let [mk-struct (fn [name n]
                    (str "module\nstructure " name " where\n"
                         (apply str (for [i (range n)]
                                      (str "  /-- doc " i " -/\n  field" i " : Nat\n    := " i "\n")))))
        mk-header-struct (fn [name n]
                           (str "module\nstructure " name " "
                                (apply str (for [i (range n)] (str "(p" i " : Nat) ")))
                                "where\n  x : Nat\n"))
        mk-decl (fn [kind name n]
                  (str "module\n" kind " " name " "
                       (apply str (for [i (range n)] (str "(p" i " : Nat) ")))
                       ": Nat := 0\n"))
        mk-ind (fn [iname cname n]
                 (str "module\ninductive " iname " where\n  | " cname " "
                      (apply str (for [i (range n)] (str "(a" i " : Nat) ")))
                      ": " iname "\n"))
        mk-vars (fn [n]
                  (str "module\n/- variable ignored -/\n"
                       (apply str (for [i (range n)] (str "variable (x" i " : Nat)\n")))))]
    (is (= [{:name "Small" :line 2 :fields 3 :field-names ["field0" "field1" "field2"] :soa-parallel 0
             :original-witnesses 0 :uncached-eq-pairs 0 :header-binders 0 :extends-parents 0}]
           (limits/inspect-structures (mk-struct "Small" 3))))
    (is (= [] (limits/violations "Purelib/New.lean" (mk-struct "Ok" 8) {:soa-limit 100})))
    (let [bad (limits/violations "Purelib/New.lean" (mk-struct "TooWide" 9) {:soa-limit 100})]
      (is (= 1 (count bad)))
      (is (= 2 (:line (first bad))))
      (is (re-find #"structure TooWide has 9 fields \(limit 8\)" (:message (first bad)))))
    (is (= [] (limits/violations "Purelib/Legacy.lean" (mk-struct "Legacy" 10)
                                 {:struct-ratchets {["Purelib/Legacy.lean" "Legacy"] 10} :soa-limit 100})))
    (is (= 1 (count (limits/violations "Purelib/Legacy.lean" (mk-struct "Legacy" 11)
                                       {:struct-ratchets {["Purelib/Legacy.lean" "Legacy"] 10} :soa-limit 100}))))
    (let [inline-doc-src (str "module\nstructure InlineDocs where\n"
                              "  private mk ::\n"
                              "  /-- short -/ a : Nat\n"
                              "  /-- much longer inline doc -/ b : Nat\n"
                              "  /-- multi-line doc\n"
                              "wrapped to col 0 -/ c : Nat\n"
                              "  d : Nat\n")]
      (is (= [{:name "InlineDocs" :line 2 :fields 4 :field-names ["a" "b" "c" "d"] :soa-parallel 0
               :original-witnesses 0 :uncached-eq-pairs 0 :header-binders 0 :extends-parents 0}]
             (limits/inspect-structures inline-doc-src))))
    (let [lr-soa (str "module\nstructure Split where\n"
                      "  leftA : Nat\n  rightA : Nat\n  leftB : Nat\n  rightB : Nat\n  leftC : Nat\n  rightC : Nat\n")
          lu-soa (str "module\nstructure Bounds where\n"
                      "  lowerA : Nat\n  upperA : Nat\n  lowerB : Nat\n  upperB : Nat\n  lowerC : Nat\n  upperC : Nat\n")
          num-soa (str "module\nstructure Quad where\n  x0 : Nat\n  x1 : Nat\n  x2 : Nat\n  x3 : Nat\n")
          orig-src (str "module\nstructure Copied where\n"
                        "  a_original : Nat\n  b_original : Nat\n  cOriginal : Nat\n  d_original : Nat\n")
          eq-src (str "module\nstructure Uncached where\n"
                      "  a : Nat\n  a_eq : a = 0\n  b : Nat\n  bEq : b = 0\n"
                      "  c : Nat\n  c_spec : c = 0\n  d : Nat\n  d_eq : d = 0\n")]
      (is (= 6 (limits/soa-parallel-count ["leftA" "rightA" "leftB" "rightB" "leftC" "rightC"])))
      (is (= 6 (limits/soa-parallel-count ["lowerA" "upperA" "lowerB" "upperB" "lowerC" "upperC"])))
      (is (= 4 (limits/soa-parallel-count ["x0" "x1" "x2" "x3"])))
      (is (= 0 (limits/soa-parallel-count ["leftA" "rightA" "leftB" "rightB"])))
      (is (= 4 (limits/original-witness-count ["original" "a_original" "b_original" "cOriginal" "d_original"])))
      (is (= 4 (limits/uncached-eq-pair-count ["a" "a_eq" "b" "bEq" "c" "c_spec" "d" "d_eq"])))
      (is (re-find #"structure Split has 6 parallel SoA fields \(limit 3\)"
                   (:message (first (limits/violations "Purelib/New.lean" lr-soa)))))
      (is (re-find #"structure Bounds has 6 parallel SoA fields \(limit 3\)"
                   (:message (first (limits/violations "Purelib/New.lean" lu-soa)))))
      (is (re-find #"structure Quad has 4 parallel SoA fields \(limit 3\)"
                   (:message (first (limits/violations "Purelib/New.lean" num-soa)))))
      (is (re-find #"structure Copied has 4 `\*_original` witness fields \(limit 3\)"
                   (:message (first (limits/violations "Purelib/New.lean" orig-src)))))
      (is (re-find #"structure Uncached has 4 uncached `\(x, x_eq\)` pairs \(limit 3\)"
                   (:message (first (limits/violations "Purelib/New.lean" eq-src)))))
      (is (= [] (limits/violations "Purelib/Legacy.lean" num-soa
                                   {:soa-ratchets {["Purelib/Legacy.lean" "Quad"] 4}})))
      (is (= [] (limits/violations "Purelib/Legacy.lean" orig-src
                                   {:original-witness-ratchets {["Purelib/Legacy.lean" "Copied"] 4}})))
      (is (= [] (limits/violations "Purelib/Legacy.lean" eq-src
                                   {:uncached-eq-ratchets {["Purelib/Legacy.lean" "Uncached"] 4}}))))
    (is (= [] (limits/violations "Purelib/New.lean" (mk-header-struct "OkHdr" 15))))
    (let [bad (limits/violations "Purelib/New.lean" (mk-header-struct "WideHdr" 16))]
      (is (= 1 (count bad)))
      (is (re-find #"structure WideHdr has 16 header binders \(limit 15\)" (:message (first bad)))))
    (is (= [] (limits/violations "Purelib/Legacy.lean" (mk-header-struct "LegacyHdr" 18)
                                 {:header-ratchets {["Purelib/Legacy.lean" "LegacyHdr"] 18}})))
    (is (= [] (limits/violations "Purelib/New.lean" "module\nstructure Child extends Parent where\n  a : Nat\n")))
    (let [bad-multi (limits/violations "Purelib/New.lean" "module\nstructure Child extends A, B where\n  a : Nat\n")
          bad-wide (limits/violations "Purelib/New.lean"
                                      (str "module\nstructure Child extends A where\n"
                                           (apply str (for [i (range 9)] (str "  f" i " : Nat\n"))))
                                      {:struct-limit 100 :soa-limit 100})]
      (is (= 1 (count bad-multi)))
      (is (re-find #"extends 2 parents \(limit 1\)" (:message (first bad-multi))))
      (is (= 1 (count bad-wide)))
      (is (re-find #"uses `extends` with 9 own fields \(limit 8\)" (:message (first bad-wide)))))
    (is (= [] (limits/violations "Purelib/New.lean" (mk-decl "def" "okDecl" 30))))
    (let [bad (limits/violations "Purelib/New.lean" (mk-decl "theorem" "wideThm" 31))]
      (is (= 1 (count bad)))
      (is (re-find #"theorem wideThm has 31 binders \(limit 30\)" (:message (first bad)))))
    (is (= [] (limits/violations "Purelib/New.lean" (mk-ind "OkInd" "mk" 15))))
    (let [bad (limits/violations "Purelib/New.lean" (mk-ind "WideInd" "step" 16))]
      (is (= 1 (count bad)))
      (is (re-find #"inductive constructor WideInd\.step has 16 binders \(limit 15\)" (:message (first bad)))))
    (is (= [] (limits/violations "Purelib/Legacy.lean" (mk-ind "LegacyInd" "step" 18)
                                 {:inductive-ctor-ratchets {["Purelib/Legacy.lean" "LegacyInd.step"] 18}})))
    (is (= [] (limits/violations "Purelib/New.lean" "module\nabbrev Pair3 := Nat × Nat × Nat\nabbrev OneSigma := Σ a : Nat, Fin a\n")))
    (let [bad-sigma (limits/violations "Purelib/New.lean" "module\nabbrev BadSigma := Σ a : Nat, Σ b : Fin a, Nat\n")
          bad-def-sigma (limits/violations "Purelib/New.lean" "module\ndef BadDefSigma : Type := PSigma fun a : Nat => PSigma fun b : Fin a => Nat\n")
          bad-prod (limits/violations "Purelib/New.lean" "module\nabbrev BadProd := Nat × Nat × Nat × Nat\n")]
      (is (= 1 (count bad-sigma)))
      (is (re-find #"type alias BadSigma nests 2 `Sigma`/`PSigma` levels \(limit 1\)" (:message (first bad-sigma))))
      (is (= 1 (count bad-def-sigma)))
      (is (re-find #"type alias BadDefSigma nests 2 `Sigma`/`PSigma` levels \(limit 1\)" (:message (first bad-def-sigma))))
      (is (= 1 (count bad-prod)))
      (is (re-find #"type alias BadProd has 4 `Prod` \(`×`\) factors \(limit 3\)" (:message (first bad-prod)))))
    (is (= {:count 50 :line 3} (limits/count-variable-lines (mk-vars 50))))
    (is (= [] (limits/violations "Purelib/New.lean" (mk-vars 50))))
    (let [bad (limits/violations "Purelib/New.lean" (mk-vars 51))]
      (is (= 1 (count bad)))
      (is (= 3 (:line (first bad))))
      (is (re-find #"module has 51 `variable` lines \(limit 50\)" (:message (first bad)))))
    (is (= [] (limits/violations "Purelib/Legacy.lean" (mk-vars 60) {:var-ratchets {"Purelib/Legacy.lean" 60}})))
    (is (= 1 (count (limits/violations "Purelib/Legacy.lean" (mk-vars 61) {:var-ratchets {"Purelib/Legacy.lean" 60}}))))
    (let [empty-opts {:struct-ratchets {} :header-ratchets {} :extends-fields-ratchets {} :soa-ratchets {}
                      :original-witness-ratchets {} :uncached-eq-ratchets {}
                      :decl-ratchets {} :inductive-ctor-ratchets {} :sigma-ratchets {} :prod-ratchets {}
                      :var-ratchets {}}
          opts (assoc empty-opts
                      :struct-ratchets {["Purelib/A.lean" "Exact"] 10
                                        ["Purelib/A.lean" "Tighten"] 10
                                        ["Purelib/A.lean" "Cleaned"] 10
                                        ["Purelib/A.lean" "Missing"] 10})
          src (str "module\n"
                   "structure Exact where\n" (apply str (for [i (range 10)] (str "  a" i " : Nat\n")))
                   "structure Tighten where\n" (apply str (for [i (range 9)] (str "  b" i " : Nat\n")))
                   "structure Cleaned where\n" (apply str (for [i (range 8)] (str "  c" i " : Nat\n"))))
          obs (limits/observe-analysis limits/empty-observations "Purelib/A.lean" (limits/analyze-file src) opts)
          stale (limits/stale-ratchets obs opts)]
      (is (= 3 (count stale)))
      (is (some #(re-find #"Cleaned.*<= default limit 8" %) stale))
      (is (some #(re-find #"Missing.*not found in active sources" %) stale))
      (is (some #(re-find #"Tighten.*tighten ratchet to 9" %) stale))
      (is (bad? #(limits/check-ratchets! obs opts) #"stale structure/variable ratchets found"))
      (let [tight (assoc empty-opts :struct-ratchets {["Purelib/A.lean" "Exact"] 10
                                                      ["Purelib/A.lean" "Tighten"] 9})
            obs2 (limits/observe-analysis limits/empty-observations "Purelib/A.lean" (limits/analyze-file src) tight)]
        (is (= [] (limits/stale-ratchets obs2 tight)))))
    (is (bad? #(limits/check-all! ["Purelib/New.lean:2: structure TooWide has 9 fields (limit 8)"])
              #"structure/variable size limits exceeded"))))

(when-not (some-> (resolve (quote purelib.testing/*in-process*)) deref)
  (let [result (run-tests)] (when (pos? (+ (:fail result) (:error result))) (System/exit 1))))
