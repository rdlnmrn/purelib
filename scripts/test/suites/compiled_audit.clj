(ns purelib.test.compiled-audit
  "Real compiled roots, transitive helper closures and interpreter-byte rejection controls."
  (:require [clojure.test :refer [deftest is]] [clojure.string :as str]
            [purelib.artifacts.audit :as audit] [purelib.artifacts.bytes :as b]
            [purelib.artifacts.identity :as identity] [purelib.artifacts.imports :as imports] [purelib.artifacts.names :as names]
            [purelib.artifacts.observations :as obs]
            [purelib.compiled-graph :as graph]
            [purelib.testing.compiled-audit :as fixture])
  (:import [java.nio.file Files]))

(def module "ModuleVerification.RootMetadata")
(defn- sources [name] (get @(load-file "scripts/test/axioms/backend_sources.clj") name))
(defn- roots [rows] (into {} (for [row rows :when (= "root" (get row "kind"))] [(get row "name") row])))

(deftest ^{:kernel true :memory-gib 4 :heap-mib 1536} quotient-primitives-are-rejected-through-a-clean-private-dependency
  (fixture/with-compiler!
    (fn [data]
      (let [owner "ModuleVerification.QuotientOwner"
            leaf "ModuleVerification.QuotientClient"
            policy {"canonical" [owner] "support" [owner]}
            check! #(fixture/audit! data [leaf] {:policy policy})]
        (fixture/compile! data owner
          "module
public import Init
namespace ModuleVerification

/-- A natural computed using a quotient primitive. -/
private def retainedQuotient : Nat :=
  Quot.lift (fun _ : Nat => 7) (fun _ _ _ => rfl)
    (Quot.mk (fun (_ _ : Nat) => True) 5)

/-- A value with a private retained dependency. -/
public def seed : Nat := retainedQuotient

end ModuleVerification
")
        (fixture/compile! data leaf
          "module
public import ModuleVerification.QuotientOwner

/-- A finite value independent of the imported owner. -/
public def ModuleVerification.Quot : List Nat := [7]
")
        (let [{:keys [result path]} (check!)
              findings (mapv graph/parse-json (str/split-lines (b/read-text (str path ".constructions.jsonl"))))]
          (is (true? (:ok result)) (:message result))
          (is (every? #(= "conditional_construction" (get % "kind")) findings)))
        (fixture/compile! data leaf
          "module
public import ModuleVerification.QuotientOwner

/-- A value retaining the imported owner's definition. -/
public def ModuleVerification.quotientClient : Nat := ModuleVerification.seed
")
        (let [{:keys [result rows path]} (check!)
              findings (mapv graph/parse-json (str/split-lines (b/read-text (str path ".constructions.jsonl"))))
              lift (first (filter #(= "Quot.lift" (get % "name")) findings))
              chain (get lift "dependency_path")]
          (is (false? (:ok result)))
          (is (not (Files/exists path b/no-links)))
          (is (= #{"ModuleVerification.quotientClient"} (set (keys (roots rows)))))
          (is (= [] (get-in (roots rows) ["ModuleVerification.quotientClient" "axioms"])))
          (is (= {"kind" "construction_violation" "scanned_module" leaf
                  "rule" "quotient-primitive-exclusion-v1" "combined_certification" false}
                 (select-keys lift ["kind" "scanned_module" "rule" "combined_certification"])))
          (is (= 4 (count chain)))
          (is (= ["ModuleVerification.quotientClient" "ModuleVerification.seed"] (vec (take 2 chain))))
          (is (str/ends-with? (get chain 2 "") ".ModuleVerification.retainedQuotient"))
          (is (= "Quot.lift" (last chain))))))))

(deftest ^{:kernel true :memory-gib 4 :heap-mib 1536} rejects-stale-exported-axiom-summaries-after-a-provider-changes
  (fixture/with-compiler!
    (fn [{:keys [search] :as data}]
      (let [provider "SummaryFixture.Provider"
            consumer "SummaryFixture.Consumer"
            name "SummaryFixture.witness"
            policy {"canonical" [provider] "support" [provider]}
            provider-source #(str "module\n\n/-- Proof selected by the consumer. -/\n"
                                  "public theorem SummaryFixture." %1 " : True = True := " %2 "\n")
            check! #(fixture/audit! data [consumer] {:policy policy})
            stored (fn []
                     (let [context (imports/context search)
                           env (imports/environment context [consumer] true)
                           pool (.-names (:store context))
                           entry (obs/persisted-axioms env (java.util.HashMap.) (names/query pool (names/parse name)))]
                       (imports/verify! context)
                       entry))]
        (fixture/compile! data provider (provider-source "bridge" "rfl"))
        (let [artifact (fixture/compile! data consumer
                         "module\npublic import SummaryFixture.Provider\n\n/-- Retained proof dependency. -/\npublic theorem SummaryFixture.witness : True = True := SummaryFixture.bridge\n")
              parts [artifact (b/path (str artifact ".private"))]
              source-pins (mapv b/file-sha parts)]
          (is (= [] (stored)))
          (is (true? (get-in (check!) [:result :ok])))
          (fixture/compile! data provider (provider-source "bridge" "propext Iff.rfl"))
          (is (= source-pins (mapv b/file-sha parts)))
          (is (= [] (stored)))
          (let [{:keys [result rows path]} (check!)]
            (is (false? (:ok result)))
            (is (= ["propext"] (get-in (roots rows) [name "axioms"])))
            (is (str/includes? (:message result)
                               "path: SummaryFixture.witness -> SummaryFixture.bridge -> propext"))
            (is (= ["SummaryFixture.bridge"]
                   (some #(when (= "dirty" (get % "kind")) (get % "external")) rows)))
            (is (not (Files/exists path b/no-links))))
          (fixture/compile! data provider (provider-source "replacement" "rfl"))
          (let [{:keys [result path]} (check!)]
            (is (false? (:ok result)))
            (is (str/includes? (:message result) "missing retained kernel declaration"))
            (is (not (Files/exists path b/no-links)))))))))

(deftest ^{:kernel true :memory-gib 4 :heap-mib 1536} ir-diagnostics-retain-the-same-ordered-mathematical-roots
  (fixture/with-compiler!
    (fn [data]
      (let [policy {"canonical" [module] "support" [module]}]
        (fixture/compile! data module (first (sources "check_parallel_records")))
        (let [plain (fixture/audit! data [module] {:policy policy})
              diagnostic (fixture/audit! data [module] {:policy policy :ir true})]
          (is (= true (get-in plain [:result :ok]) (get-in diagnostic [:result :ok])))
          (is (= (:rows plain) (:rows diagnostic)))
          (is (= #{"ModuleVerification.cleanValue"} (set (keys (roots (:rows plain))))))
          (is (not (Files/exists (b/path (str (:path plain) ".ir-only.jsonl")) b/no-links)))
          (is (Files/isRegularFile (b/path (str (:path diagnostic) ".ir-only.jsonl")) b/no-links)))))))

(deftest ^{:kernel true :memory-gib 4 :heap-mib 1536} native-meta-unsafe-rewrites-and-generated-helpers-have-their-actual-policy
  (fixture/with-compiler!
    (fn [data]
      (let [policy {"canonical" [module] "support" [module]}]
        (fixture/compile! data module (first (sources "actual_meta_unsafe_registered_rewrite_and_partial_helpers")))
        (let [normal (fixture/audit! data [module] {:policy policy}) normal-roots (roots (:rows normal))
              diagnostic (fixture/audit! data [module] {:policy policy :ir true})]
          (is (false? (get-in normal [:result :ok])))
          (is (= ["propext"] (get-in normal-roots ["ModuleVerification.replacementCertificate" "axioms"])))
          (doseq [name ["ModuleVerification.metaValue" "ModuleVerification.unsafeValue"]]
            (is (not (contains? normal-roots name))))
          (is (not-any? #(str/includes? % "_unsafe_rec") (keys normal-roots)))
          (is (= (:rows normal) (:rows diagnostic)))
          (is (not (Files/exists (b/path (str (:path normal) ".ir-only.jsonl")) b/no-links))))))))

(deftest ^{:kernel true :memory-gib 4 :heap-mib 1536} excluded-independent-roots-remain-in-the-retained-transitive-closure
  (fixture/with-compiler!
    (fn [data]
      (let [policy {"canonical" [module] "support" [module]}
            [independent consumer] (sources "generated_equation_is_excluded_only_as_an_independent_root")]
        (fixture/compile! data module independent)
        (is (true? (get-in (fixture/audit! data [module] {:policy policy}) [:result :ok])))
        (fixture/compile! data module consumer)
        (let [result (fixture/audit! data [module] {:policy policy}) selected (roots (:rows result))]
          (is (false? (get-in result [:result :ok])))
          (is (not (contains? selected "ModuleVerification.generatedEquation.eq_def")))
          (is (= ["propext"] (get-in selected ["ModuleVerification.consumer" "axioms"]))))))))

(deftest ^{:kernel true :memory-gib 4 :heap-mib 1536} canonical-cohort-uses-the-same-mathematical-root-predicate
  (fixture/with-compiler!
    (fn [data]
      (let [policy (assoc audit/policy "canonical" [module] "support" [module])
            canonical! #(fixture/audit! data [module] {:assigned [] :canonical true :policy policy})]
        (fixture/compile! data module (first (sources "check_parallel_records")))
        (let [ordinary (fixture/audit! data [module] {:policy policy}) canonical (canonical!)]
          (is (= true (get-in ordinary [:result :ok]) (get-in canonical [:result :ok])))
          (is (= (mapv #(assoc % "canonical" true) (:rows ordinary)) (:rows canonical)))
          (is (= ["canonical\t@canonical\t1"] (str/split-lines (b/read-text (:path canonical))))))
        (fixture/compile! data module (first (sources "actual_meta_unsafe_registered_rewrite_and_partial_helpers")))
        (let [canonical (canonical!) selected (roots (:rows canonical))]
          (is (false? (get-in canonical [:result :ok])))
          (is (= {"canonical" true "axioms" ["propext"]}
                 (select-keys (get selected "ModuleVerification.replacementCertificate") ["canonical" "axioms"])))
          (is (not (Files/exists (:path canonical) b/no-links))))))))

(deftest ^{:kernel true :memory-gib 4 :heap-mib 1536} missing-interpreter-or-unsupported-revision-cannot-publish-keys-or-a-pass
  (fixture/with-compiler!
    (fn [{:keys [objects] :as data}]
      (let [artifact (fixture/compile! data module (first (sources "consumed_interpreter_identity_and_missing_part")))
            ir (.resolve objects "ModuleVerification/RootMetadata.ir") raw (Files/readAllBytes ir)
            original (:keys (fixture/keys! data [module]))]
        (Files/delete ir)
        (is (thrown-with-msg? Exception #"missing compiled interpreter input" (fixture/keys! data [module])))
        (Files/write ir raw (make-array java.nio.file.OpenOption 0))
        (is (= original (:keys (fixture/keys! data [module]))))
        (let [changed (aclone raw)]
          (aset-byte changed 40 (unchecked-byte (bit-xor 1 (aget changed 40))))
          (Files/write ir changed (make-array java.nio.file.OpenOption 0))
          (is (thrown-with-msg? Exception #"compiler revision mismatch" (fixture/keys! data [module]))))
        (Files/write ir raw (make-array java.nio.file.OpenOption 0))
        (let [changed (Files/readAllBytes artifact)]
          (aset-byte changed 40 (unchecked-byte (bit-xor 1 (aget changed 40))))
          (Files/write artifact changed (make-array java.nio.file.OpenOption 0))
          (is (thrown-with-msg? Exception #"compiler revision mismatch" (fixture/audit! data [module]))))))))

(deftest ^{:kernel true :memory-gib 6 :heap-mib 1536} scoped-rewrite-roots-follow-the-registration-module
  (fixture/with-compiler!
    (fn [{:keys [search] :as data}]
      (let [definer "ScopedRewriteFixture.Proofs"
            registrar "ScopedRewriteFixture.Registrations"
            modules [definer registrar]
            scoped "ScopedRewriteFixture.scopedProof.eq_def"
            global "ScopedRewriteFixture.globalProof.eq_def"
            ordinary "ScopedRewriteFixture.ordinaryProof"
            policy {"canonical" [definer] "support" [definer]}]
        (fixture/compile! data definer
          "module
           namespace ScopedRewriteFixture
           @[noinline] public def reference (n : Nat) : Nat := n + 1
           @[noinline] public def replacement (n : Nat) : Nat := n + 1
           public theorem scopedProof.eq_def : @reference = @replacement :=
             Eq.mp (propext Iff.rfl) (rfl)
           public theorem globalProof.eq_def : @reference = @replacement := (rfl)
           public theorem ordinaryProof : @reference = @replacement := (rfl)
           end ScopedRewriteFixture")
        (fixture/compile! data registrar
          "module
           public import ScopedRewriteFixture.Proofs
           namespace ScopedRewriteFixture.First
           attribute [scoped csimp] ScopedRewriteFixture.scopedProof.eq_def
           end ScopedRewriteFixture.First
           namespace ScopedRewriteFixture.Second
           attribute [scoped csimp] ScopedRewriteFixture.scopedProof.eq_def
           end ScopedRewriteFixture.Second
           attribute [csimp] ScopedRewriteFixture.globalProof.eq_def ScopedRewriteFixture.ordinaryProof")
        (let [context (imports/context search)
              env (imports/environment context modules true)
              metadata (obs/root-metadata env)
              registrations (filter #(= registrar (:owner %)) (:compiler-rewrites metadata))
              audit! #(fixture/audit! data modules {:policy policy :imports modules :assigned %})
              defining (audit! [definer])
              registering (audit! [registrar])
              combined (audit! modules)
              root-rows #(filterv (fn [row] (= "root" (get row "kind"))) (:rows %))
              normalize #(select-keys % ["scanned_module" "owner" "name"])
              expected [{"scanned_module" registrar "owner" definer "name" scoped}
                        {"scanned_module" registrar "owner" definer "name" global}
                        {"scanned_module" registrar "owner" definer "name" ordinary}]]
          (is (= [[scoped "ScopedRewriteFixture.First"]
                  [scoped "ScopedRewriteFixture.Second"]
                  [global nil]
                  [ordinary nil]]
                 (mapv (fn [{:keys [proof scope]}]
                         [(names/render proof) (some-> scope names/render)]) registrations)))
          (is (true? (get-in defining [:result :ok])))
          (is (empty? (filter #(#{scoped global} (get % "name")) (root-rows defining))))
          (is (false? (get-in registering [:result :ok])))
          (is (= expected (mapv normalize (root-rows registering))))
          (is (= [["propext"] [] []] (mapv #(get % "axioms") (root-rows registering))))
          (is (= [definer registrar] (into [] (comp (filter #(= ordinary (get % "name"))) (map #(get % "scanned_module")))
                                          (root-rows combined))))
          (is (= (into (root-rows defining) (root-rows registering)) (root-rows combined)))
          (imports/verify! context))))))


(deftest ^{:kernel true :memory-gib 4 :heap-mib 1536} selected-compiled-identity-compares-emitted-private-bodies
  (fixture/with-compiler!
    (fn [{:keys [root environment] :as compiler}]
      (let [module "IdentityFixture"
            builtin (str (get environment "LEAN_SYSROOT") "/lib/lean")
            source (fn [value]
                     (str "module\npublic import Init.Prelude\nnamespace IdentityFixture\n"
                          "/-- A private retained natural. -/\nprivate def seed : Nat := " value "\n"
                          "/-- The selected public result. -/\npublic def selected : Nat := seed\n"
                          "end IdentityFixture\n"))
            emit! (fn [label value]
                    (let [source-root (.resolve root (str label "/source"))
                          objects (.resolve root (str label "/objects"))
                          search [(str objects) builtin]]
                      (fixture/compile! (assoc compiler :source source-root :objects objects
                                               :environment (assoc environment "LEAN_PATH" (str/join ":" search)))
                                        module (source value))
                      {:modules [module] :search search}))
            left (emit! "left" 7)
            same (emit! "same" 7)
            changed (emit! "changed" 8)
            selected ["IdentityFixture.selected"]
            equal (identity/compare! left same selected)
            different (identity/compare! left changed selected)
            helper "_private.IdentityFixture.0.IdentityFixture.seed"]
        (is (= :equal (:status equal)))
        (is (some #(and (= helper (:declaration %)) (= ".olean.private" (get-in % [:left :part])))
                  (:bindings equal)))
        (is (= :different (:status different)))
        (is (= helper (get-in different [:first_difference :declaration])))))))
