(ns purelib.test.implemented-by
  "Original retained parametric replacement registrations from the checked compiler."
  (:require [clojure.string :as str]
            [clojure.test :refer [deftest is]]
            [purelib.artifacts.bytes :as b]
            [purelib.artifacts.implemented-by :as implemented-by]
            [purelib.artifacts.imports :as imports]
            [purelib.artifacts.names :as names]
            [purelib.artifacts.observations :as obs]
            [purelib.kernel.inputs :as inputs]
            [purelib.testing :as t]
            [purelib.testing.artifacts :as artifacts]
            [purelib.testing.compiled-audit :as fixture])
  (:import [java.nio.file Files Path]
           [java.nio.file.attribute FileAttribute]
           [java.util.concurrent Callable ExecutionException Executors Future TimeUnit]))

(defn- compile-parallel! [specs]
  (let [specs (vec specs)
        pool (Executors/newFixedThreadPool (min 4 (max 1 (count specs))))]
    (try
      (let [futs (mapv (fn [[compiler module text]]
                         (.submit pool ^Callable (bound-fn [] (fixture/compile! compiler module text))))
                       specs)]
        (mapv (fn [^Future fut]
                (try (.get fut)
                     (catch ExecutionException e (throw (or (.getCause e) e)))))
              futs))
      (finally
        (.shutdownNow pool)
        (.awaitTermination pool 15 TimeUnit/SECONDS)))))

(defn- interpreter-files [kernel]
  (let [format (.-format ^purelib.artifacts.bytes.Region (b/open-region (b/page-cache) kernel))
        body (inputs/interpreter-path (str kernel))]
    (case format 2 [body] 4 [(b/path (str body ".sig")) body])))

(deftest ^{:kernel true :memory-gib 4 :heap-mib 1536} retains-authored-and-programmatic-rows-in-original-module-data
  (fixture/with-compiler!
    (fn [{:keys [search] :as data}]
      (let [owner "ImplementedByFixture.Owner"
            client "ImplementedByFixture.Client"
            support "ImplementedByFixture.Support"]
        (fixture/compile! data owner
          "module
           meta import Lean.Compiler.ImplementedByAttr
           meta import Lean.Elab.Command

           namespace ImplementedByFixture
           public def target : Nat := 8
           @[implemented_by target] public opaque attributed : Nat := 1

           private def hiddenTarget : Nat := 9
           @[implemented_by hiddenTarget] private opaque hidden : Nat := 2

           public def registered : Nat := 3

           run_elab do
             Lean.setImplementedBy `ImplementedByFixture.registered `ImplementedByFixture.target
             Lean.setImplementedBy `ImplementedByFixture.orphan `ImplementedByFixture.target
           end ImplementedByFixture")
        (let [context (imports/context search)
              env (imports/environment context [owner] true)
              module (get-in env [:state owner :module])
              rows (obs/implemented-by-module module)
              pool (.-names ^purelib.artifacts.typed.Store (:store context))
              name-of #(names/query pool (names/parse (str "ImplementedByFixture." %)))
              lookup (obs/implemented-by-reader env)
              named (into {} (map (fn [{:keys [source target]}]
                                    [(names/render-parts (obs/user-parts source))
                                     (names/render-parts (obs/user-parts target))]))
                          rows)]
          (is (= {"ImplementedByFixture.attributed" "ImplementedByFixture.target"
                  "ImplementedByFixture.hidden" "ImplementedByFixture.hiddenTarget"
                  "ImplementedByFixture.orphan" "ImplementedByFixture.target"
                  "ImplementedByFixture.registered" "ImplementedByFixture.target"}
                 named))
          (is (= 4 (count rows)))
          (is (= #{owner} (into #{} (map :owner) rows)))
          (is (= (name-of "target") (:target (lookup (name-of "attributed")))
                                    (:target (lookup (name-of "registered")))))
          (is (nil? (lookup (name-of "orphan"))))
          (is (every? #(re-matches #"[0-9a-f]{64}" (get-in % [:artifact :sha256])) rows))
          (is (thrown-with-msg? clojure.lang.ExceptionInfo #"original kernel module"
                               (obs/implemented-by-module (get-in env [:state owner :ir]))))
          (imports/verify! context))
        (fixture/compile! data client
          "module
           public import ImplementedByFixture.Owner
           public def ImplementedByFixture.client : Nat := 7")
        (fixture/compile! data support
          "module
           public def ImplementedByFixture.support : Nat := 9")
        (let [options {:policy {"canonical" [support] "support" [support]} :canonical true}
              plain (fixture/audit! data [client] options)
              context (imports/context (:search data))
              env (imports/environment context [client] true)
              tables (into {} (map (juxt #(get-in % [:owner :module]) identity))
                           (map #(implemented-by/table env %) (implemented-by/scoped-modules env [client])))
              owner-id {:module owner :name_parts [[1 "ImplementedByFixture"] [1 "Owner"]]}
              registrations (into {} (map (juxt #(get-in % [:source :name]) identity))
                                  (get-in tables [owner :registrations]))
              registered (get registrations "ImplementedByFixture.registered")
              orphan (get registrations "ImplementedByFixture.orphan")]
          (is (true? (get-in plain [:result :ok])) (:result plain))
          (is (= owner-id (get-in tables [owner :owner])))
          (is (= [] (get-in tables [client :registrations])))
          (let [paths (interpreter-files (.resolve ^Path (:objects data) "ImplementedByFixture/Owner.olean"))
                parts (mapv #(hash-map :path (str %) :sha256 (b/file-sha %)) paths)]
            (if (= 2 (count paths))
              (is (= parts (get-in tables [owner :interpreter_parts])))
              (is (not (contains? (get tables owner) :interpreter_parts))))
            (is (= (peek parts) (get-in tables [owner :interpreter_part]))))
          (is (nil? (get tables support)))
          (is (= 4 (count registrations)))
          (is (= {:name "ImplementedByFixture.registered" :original_owner owner-id
                  :name_parts [[1 "ImplementedByFixture"] [1 "registered"]]}
                 (:source registered)))
          (is (= {:name "ImplementedByFixture.orphan" :original_owner nil
                  :name_parts [[1 "ImplementedByFixture"] [1 "orphan"]]}
                 (:source orphan)))
          (is (= owner-id (get-in orphan [:target :original_owner])))
          (is (some #(= [1 "_private"] (first (get-in % [:source :name_parts]))) (vals registrations)))
          (is (= (select-keys (:artifact orphan) [:path :sha256])
                 (some #(when (= (:path %) (get-in orphan [:artifact :path])) %)
                       (get-in tables [owner :kernel_parts]))))
          (imports/verify! context))))))

(defn- variant [{:keys [root search] :as data} label]
  (let [directory (.resolve root label)
        objects (.resolve directory "objects")
        paths (into [(str objects)] (rest search))]
    (-> data
        (assoc :source (.resolve directory "source") :objects objects :search paths)
        (assoc-in [:environment "LEAN_PATH"] (str/join ":" paths)))))

(defn- reviewed-pins [env roots]
  (into {}
        (map (fn [artifact]
               (let [{:keys [owner kernel_parts interpreter_part interpreter_parts]} (implemented-by/table env artifact)]
                 [(:module owner) {:kernel_part_sha256 (mapv :sha256 kernel_parts)
                                   :interpreter_part_sha256 (mapv :sha256 (or interpreter_parts [interpreter_part]))}])))
        (implemented-by/scoped-modules env roots)))

(deftest checks-original-single-part-baseline-versions
  (t/with-temp [directory "legacy-registration-baseline-"]
    (let [owner "LegacyRegistration"
          missing "LegacyNoInterpreter"
          write-module! (artifacts/artifacts directory)
          original-path (write-module! owner [[(str owner ".decl") 1 1 nil]])
          missing-path (write-module! missing [[(str missing ".decl") 1 1 nil]])
          body (.resolve directory "LegacyRegistration.ir")
          _ (Files/copy original-path body (make-array java.nio.file.CopyOption 0))
          roots [owner missing]
          original (imports/environment (imports/context [directory]) roots true)
          current (imports/environment (imports/context [directory]) roots true)
          expected {owner {:kernel_part_sha256 [(b/file-sha original-path)]
                           :interpreter_sha256 (b/file-sha body)}
                    missing {:kernel_part_sha256 [(b/file-sha missing-path)] :interpreter_sha256 nil}}
          reviewed {:schema "purelib-retained-implemented-by-baseline-v1" :roots roots :module_inputs expected}
          compare! #(implemented-by/compare-retained! current roots original %)
          census {:source_revision (apply str (repeat 40 "1"))
                  :source_snapshot_sha256 (apply str (repeat 64 "2"))
                  :source_search [(str directory)]
                  :artifact_search [(str directory)]
                  :setup_providers []}
          v2 (assoc reviewed :schema "purelib-retained-implemented-by-baseline-v2" :provider_census census)
          v3 (assoc reviewed :schema "purelib-retained-implemented-by-baseline-v3"
                             :module_inputs (reviewed-pins original roots))
          absence {:path (str (.resolve directory "LegacyNoInterpreter.ir")) :sha256 nil}
          missing-table (implemented-by/table original (get-in original [:state missing :module]))]
      (is (= #{:owner :kernel_parts :interpreter_part :registrations} (set (keys missing-table))))
      (is (= absence (:interpreter_part missing-table)))
      (is (= [] (:coverage_obligations (compare! reviewed))))
      (is (= [] (:historical_absences (compare! v2))))
      (is (= [] (:coverage_obligations (compare! v3))))
      (is (thrown-with-msg? clojure.lang.ExceptionInfo #"original compiled part hashes"
                            (compare! (assoc-in reviewed [:module_inputs owner :interpreter_sha256] nil))))
      (spit (:path absence) "a newly created legacy interpreter")
      (is (thrown-with-msg? clojure.lang.ExceptionInfo #"no longer confirmed absent"
                            (compare! reviewed))))))

(deftest ^{:kernel true :memory-gib 4 :heap-mib 1536} compares-retained-rows-against-the-checked-original-closure
  (fixture/with-compiler!
    (fn [data]
      (let [owner "RegistrationBaselineFixture.Owner"
            extra "RegistrationBaselineFixture.Extra"
            before (variant data "reviewed")
            after (variant data "current")
            common "module
                    namespace RegistrationBaselineFixture
                    private def stableTarget : Nat := 3
                    @[implemented_by stableTarget] private opaque stable : Nat := 3
                    public def firstTarget : Nat := 1
                    public def secondTarget : Nat := 2"
            source (fn [target extra-source]
                     (str common "\n@[implemented_by " target "] public opaque retargeted : Nat := 1\n"
                          extra-source "\nend RegistrationBaselineFixture"))]
        (compile-parallel!
          [[before owner (source "firstTarget" "@[implemented_by firstTarget] public opaque removed : Nat := 1")]
           [after owner (source "secondTarget" "public opaque removed : Nat := 1
                                  @[implemented_by firstTarget] public opaque added : Nat := 1")]
           [after extra "module
            public def RegistrationBaselineFixture.extra : Nat := 5"]])
        (let [original (imports/environment (imports/context (:search before)) [owner] true)
              current (imports/environment (imports/context (:search after)) [owner extra] true)
              reviewed {:schema "purelib-retained-implemented-by-baseline-v3" :roots [owner]
                        :module_inputs (reviewed-pins original [owner])}
              compare! #(implemented-by/compare-retained! current [owner extra] original %)
              result (compare! reviewed)
              owner-rows (filter #(= owner (get-in % [:registrar :module])) (:comparisons result))
              observed (into {} (map (juxt #(get-in % [:current :source :name]) identity))
                             (filter :current owner-rows))
              stable (some #(when (= [1 "stable"] (peek (get-in % [:current :source :name_parts]))) %) (vals observed))
              retargeted (get observed "RegistrationBaselineFixture.retargeted")
              added (get observed "RegistrationBaselineFixture.added")
              removals (filter #(= :removed-registration (:status %)) owner-rows)
              interpreter (interpreter-files (.resolve ^Path (:objects before) "RegistrationBaselineFixture/Owner.olean"))
              split? (= 2 (count interpreter))
              interpreter-pin [:module_inputs owner :interpreter_part_sha256]]
          (is (= 3 (count observed)))
          (is (= :unchanged-registration (:status stable)))
          (is (= [1 "_private"] (first (get-in stable [:current :source :name_parts]))))
          (is (= (get-in stable [:original :source :name_parts]) (get-in stable [:current :source :name_parts])))
          (is (= :retargeted-registration (:status retargeted)))
          (is (= "RegistrationBaselineFixture.firstTarget" (get-in retargeted [:original :target :name])))
          (is (= "RegistrationBaselineFixture.secondTarget" (get-in retargeted [:current :target :name])))
          (is (= :new-registration (:status added)))
          (is (nil? (:original added)))
          (is (= [{:name "RegistrationBaselineFixture.removed"
                   :target "RegistrationBaselineFixture.firstTarget"
                   :current nil}]
                 (mapv (fn [row] {:name (get-in row [:original :source :name])
                                  :target (get-in row [:original :target :name])
                                  :current (:current row)})
                       removals)))
          (is (empty? (filter #(= owner (get-in % [:registrar :module]))
                              (:comparisons (implemented-by/compare-retained! current [extra] original reviewed)))))
          (is (= [:missing-original-registrar-coverage] (mapv :kind (:coverage_obligations result))))
          (is (= extra (get-in result [:coverage_obligations 0 :current :owner :module])))
          (is (= [] (get-in result [:coverage_obligations 0 :current :registrations])))
          (is (:diagnostic_only result))
          (is (= :unresolved (:transient_compiler_provenance result)))
          (is (thrown-with-msg? clojure.lang.ExceptionInfo #"exact original module closure"
                               (compare! (update reviewed :module_inputs dissoc owner))))
          (is (thrown-with-msg? clojure.lang.ExceptionInfo #"exact original import environment"
                               (implemented-by/compare-retained! current [owner] current reviewed)))
          (is (thrown-with-msg? clojure.lang.ExceptionInfo #"original compiled part hashes"
                               (compare! (assoc-in reviewed [:module_inputs owner :kernel_part_sha256 0] (apply str (repeat 64 "0"))))))
          (is (= (mapv b/file-sha interpreter) (get-in reviewed interpreter-pin)))
          (let [v1 (assoc reviewed :schema "purelib-retained-implemented-by-baseline-v1")]
            (if split?
              (is (thrown-with-msg? clojure.lang.ExceptionInfo #"v1/v2 requires 4.32" (compare! v1)))
              (let [legacy (update v1 :module_inputs update-vals
                                   #(-> %
                                        (assoc :interpreter_sha256 (peek (:interpreter_part_sha256 %)))
                                        (dissoc :interpreter_part_sha256)))]
                (is (= (:comparisons result) (:comparisons (compare! legacy)))))))
          (doseq [changed (cond-> [#(subvec % 1) #(assoc % (dec (count %)) (apply str (repeat 64 "0")))]
                            split? (into [#(vec (rseq %)) #(assoc % 0 (second %)) #(assoc % 1 (first %))]))]
            (is (thrown-with-msg? clojure.lang.ExceptionInfo #"original compiled part hashes"
                                  (compare! (update-in reviewed interpreter-pin changed)))))
          (spit (str (first interpreter)) "a replaced interpreter part")
          (is (thrown-with-msg? clojure.lang.ExceptionInfo
                                (if split? #"artifact changed: .*Owner[.]ir[.]sig$" #"artifact changed: .*Owner[.]ir$")
                                (compare! reviewed))))))))

(deftest ^{:kernel true :memory-gib 4 :heap-mib 1536} checks-retained-rows-for-historically-absent-providers
  (fixture/with-compiler!
    (fn [data]
      (let [owner "HistoricalRegistrar.Owner"
            empty-owner "HistoricalRegistrar.Empty"
            added-owner "HistoricalRegistrar.Added"
            before (variant data "provider-before")
            after (variant data "provider-after")]
        (compile-parallel!
          [[before owner "module\npublic def HistoricalRegistrar.owner : Nat := 1"]
           [after empty-owner "module\npublic def HistoricalRegistrar.empty : Nat := 2"]
           [after added-owner
            "module
             namespace HistoricalRegistrar
             public def replacement : Nat := 3
             @[implemented_by replacement] public opaque added : Nat := 3
             end HistoricalRegistrar"]])
        (let [roots [empty-owner added-owner]
              original (imports/environment (imports/context (:search before)) [owner] true)
              current (imports/environment (imports/context (:search after)) roots true)
              pins (reviewed-pins original [owner])
              source-root (:source before)
              reviewed {:schema "purelib-retained-implemented-by-baseline-v3" :roots [owner] :module_inputs pins
                        :provider_census {:source_revision (apply str (repeat 40 "1"))
                                          :source_snapshot_sha256 (apply str (repeat 64 "2"))
                                          :source_search [(str source-root)]
                                          :artifact_search (:search before)
                                          :setup_providers []}}
              run! #(implemented-by/compare-retained! current roots original %)
              result (run! reviewed)
              by-owner (into {} (map (juxt #(get-in % [:current :owner :module]) identity))
                             (:historical_absences result))
              added (filter #(= added-owner (get-in % [:registrar :module])) (:comparisons result))
              gaps (fn [report] (mapv #(get-in % [:current :owner :module]) (:coverage_obligations report)))
              historical-source (.resolve ^Path source-root "HistoricalRegistrar/Empty.lean")
              historical-ir (.resolve ^Path (:objects before) "HistoricalRegistrar/Added.ir")
              historical-signature (.resolve ^Path (:objects before) "HistoricalRegistrar/Added.ir.sig")]
          (is (= #{empty-owner added-owner} (set (keys by-owner))))
          (is (= [] (get-in by-owner [empty-owner :current :registrations])))
          (is (empty? (gaps result)))
          (is (= [:new-registration] (mapv :status added)))
          (is (= ["HistoricalRegistrar.added"] (mapv #(get-in % [:current :source :name]) added)))
          (is (= :unresolved (:transient_compiler_provenance result)))
          (is (= [added-owner] (gaps (run! (assoc-in reviewed [:provider_census :setup_providers] [added-owner])))))
          (is (thrown-with-msg? clojure.lang.ExceptionInfo #"artifact search differs"
                               (run! (update-in reviewed [:provider_census :artifact_search] #(subvec % 1)))))
          (spit (str historical-source) "module")
          (is (= [empty-owner] (gaps (run! reviewed))))
          (is (thrown-with-msg? clojure.lang.ExceptionInfo #"historical registrar absence changed"
                               (implemented-by/verify-historical-absences! result)))
          (Files/delete historical-source)
          (spit (str historical-ir) "an out-of-closure interpreter artifact")
          (is (= [added-owner] (gaps (run! reviewed))))
          (Files/delete historical-ir)
          (spit (str historical-signature) "an out-of-closure interpreter signature")
          (is (= [added-owner] (gaps (run! reviewed))))
          (is (thrown-with-msg? clojure.lang.ExceptionInfo #"historical registrar absence changed"
                                (implemented-by/verify-historical-absences! result)))
          (Files/delete historical-signature)
          (Files/createSymbolicLink historical-source
                                    (.resolve ^Path source-root "missing-source.lean")
                                    (make-array FileAttribute 0))
          (is (= [empty-owner] (gaps (run! reviewed)))))))))

(deftest historical-sdk-aliases-require-exact-owner-and-pinned-inputs
  (t/with-temp [directory "historical-sdk-alias-"]
    (let [attributes (make-array FileAttribute 0)
          core (.resolve directory ".lake/core-toolchain")
          frontend (.resolve directory ".lake/frontend-toolchain/selected")
          lake-patch (.resolve directory ".lake/lake-toolchain/selected")
          sdk (.resolve directory ".lake/module-toolchain/selected")
          stock (.resolve directory "stock")
          sources (.resolve sdk "src/lean")
          artifacts (.resolve sdk "lib/lean")
          private-var #(ns-resolve 'purelib.artifacts.implemented-by %)
          provider (private-var 'provider-census!)
          absent (private-var 'original-absence)
          pin (fn [path] {:path (str path) :sha256 (b/file-sha path)})
          owner "Lean.OriginalRegistrar"
          exact-owner {:module owner :name_parts (names/parse owner)}]
      (doseq [path [(.resolve frontend "src/lean/Lean")
                    (.resolve core "lib/lean/Lean") artifacts lake-patch stock]]
        (Files/createDirectories path attributes))
      (Files/createSymbolicLink (.resolve sdk "src") (.resolve frontend "src") attributes)
      (Files/createSymbolicLink (.resolve artifacts "Lean") (.resolve core "lib/lean/Lean") attributes)
      (let [guard (t/put! sdk "MODULE-GUARD.json"
                          (str "{\"schema\":\"purelib-module-guard-v2\",\"prefix\":\"" lake-patch "\"}"))
            manifest (t/put! core "CORE-PREFIX.json"
                             (str "{\"base_sysroot\":\"" stock "\",\"upstream_compiler\":{\"path\":\""
                                  (.resolve stock "bin/lean") "\"}}"))
            census {:source_revision (apply str (repeat 40 "1"))
                    :source_snapshot_sha256 (apply str (repeat 64 "2"))
                    :source_search [(str sources)] :artifact_search [(str artifacts)]
                    :setup_providers []}
            old {:schema "purelib-retained-implemented-by-baseline-v2" :provider_census census}
            approved (assoc-in old [:provider_census :sdk_alias_authority]
                               {:guard (pin guard) :core_manifest (pin manifest)})
            env {:context (imports/context [(str artifacts)])}
            routes (absent (provider env approved) owner)
            result {:historical_alias_census approved
                    :historical_absences [{:current {:owner exact-owner} :original_routes routes}]}]
        (is (nil? (absent (provider env old) owner)))
        (is (= 5 (count routes)))
        (is (= 4 (count (filter :canonical_absence routes))))
        (is (nil? (implemented-by/verify-historical-absences! result)))
        (is (thrown-with-msg? clojure.lang.ExceptionInfo #"digest mismatch"
              (provider env (assoc-in approved [:provider_census :sdk_alias_authority :guard :sha256]
                                      (apply str (repeat 64 "0"))))))
        (is (thrown-with-msg? clojure.lang.ExceptionInfo #"requires pinned guard and core inputs"
              (provider env (update-in approved [:provider_census :sdk_alias_authority] dissoc :core_manifest))))
        (is (thrown-with-msg? clojure.lang.ExceptionInfo #"historical registrar absence changed"
              (implemented-by/verify-historical-absences!
                (assoc-in result [:historical_absences 0 :current :owner]
                          {:module "Lean.Other" :name_parts (names/parse "Lean.Other")}))))
        (is (thrown-with-msg? clojure.lang.ExceptionInfo #"historical registrar absence changed"
              (implemented-by/verify-historical-absences!
                (update-in result [:historical_absences 0 :original_routes] pop))))
        (is (thrown-with-msg? clojure.lang.ExceptionInfo #"historical registrar absence changed"
              (implemented-by/verify-historical-absences! (dissoc result :historical_alias_census))))
        (let [present (t/put! core "lib/lean/Lean/OriginalRegistrar.ir" "an original interpreter part")]
          (is (nil? (absent (provider env approved) owner)))
          (is (thrown-with-msg? clojure.lang.ExceptionInfo #"historical registrar absence changed"
                (implemented-by/verify-historical-absences! result)))
          (Files/delete present))
        (Files/delete (.resolve artifacts "Lean"))
        (Files/createDirectories (.resolve core "lib/lean/Other") attributes)
        (Files/createSymbolicLink (.resolve artifacts "Lean") (.resolve core "lib/lean/Other") attributes)
        (is (nil? (absent (provider env approved) owner)))))))

(deftest ^{:kernel true :memory-gib 4 :heap-mib 1536} observes-constructor-index-bodies-in-compiled-rows
  (fixture/with-compiler!
    (fn [data]
      (let [owner "ConstructorIndexFixture.Owner"
            before (variant data "constructor-index-before")
            generated (variant data "constructor-index-generated")
            altered (variant data "constructor-index-altered")
            header "module
                    meta import Lean.Compiler.ImplementedByAttr
                    meta import Lean.Elab.Command

                    namespace ConstructorIndexFixture
                    "
            datatype "public inductive Choice where | left | right\n"]
        (let [[_ kernel] (compile-parallel!
                           [[before owner (str header "public def witness : Nat := 0\nend ConstructorIndexFixture")]
                            [generated owner (str header datatype "end ConstructorIndexFixture")]])
              split? (= 2 (count (interpreter-files kernel)))]
          (when split?
            (fixture/compile! altered owner
              (str header "set_option genCtorIdx false in\n" datatype
                   "run_elab do
                  let source := Lean.Name.mkStr ``Choice \"ctorIdx\"
                  let target := Lean.Name.mkStr source \"_impl\"
                  let carrier := Lean.mkConst ``Choice
                  let output := Lean.mkConst ``Nat
                  let type := Lean.Expr.forallE `x carrier output .default
                  let motive := Lean.Expr.lam `x carrier output .default
                  let logic := Lean.mkAppN (Lean.mkConst ``Choice.casesOn [Lean.Level.one])
                    #[motive, Lean.mkBVar 0, Lean.mkRawNatLit 0, Lean.mkRawNatLit 1]
                  Lean.addDecl (.defnDecl {
                    name := source, levelParams := [], type,
                    value := Lean.Expr.lam `x carrier logic .default,
                    hints := .regular 1, safety := .safe })
                  Lean.addDecl (.defnDecl {
                    name := target, levelParams := [], type,
                    value := Lean.Expr.lam `x carrier (Lean.mkRawNatLit 7) .default,
                    hints := .opaque, safety := .unsafe })
                  Lean.setImplementedBy source target
                end ConstructorIndexFixture")))
          (let [original (imports/environment (imports/context (:search before)) [owner] true)
                reviewed {:schema "purelib-retained-implemented-by-baseline-v3" :roots [owner]
                          :module_inputs (reviewed-pins original [owner])}
                read-env #(imports/environment (imports/context (:search %)) [owner] true)
                scope (fn [env] (implemented-by/compare-retained! env [owner] original reviewed))
                retains-row (fn [result]
                              (first (filter #(= owner (get-in % [:registrar :module])) (:comparisons result))))]
            (if split?
              (let [exact (scope (read-env generated))
                    changed (scope (read-env altered))
                    positive (retains-row exact)
                    negative (retains-row changed)]
                (is (= :new-registration (:status positive) (:status negative)))
                (is (= (select-keys (:current positive) [:source :target])
                       (select-keys (:current negative) [:source :target])))
                (is (= {:status "matched" :rule "constructor-ordinal-tag-read-v1"
                        :inductive "ConstructorIndexFixture.Choice" :constructor_count 2
                        :tag_primitive "getObjTagNat"
                        :pending ["compiler-registration-origin" "selected-native-call"
                                  "canonical-constructor-representation"]}
                       (:constructor_index_shape positive)))
                (is (= {:status "unresolved" :reason "retained-shape-mismatch"}
                       (:constructor_index_shape negative)))
                (is (= :unresolved (:transient_compiler_provenance exact)
                                   (:transient_compiler_provenance changed))))
              (let [generated-env (read-env generated)
                    exact (scope generated-env)
                    pool (.-names ^purelib.artifacts.typed.Store (get-in generated-env [:context :store]))
                    index (names/query pool (names/parse "ConstructorIndexFixture.Choice.ctorIdx"))
                    replacement (names/query pool (conj (names/parts index) [1 "_impl"]))]
                (is (= 1 (get-in generated-env [:by-name index :kind])))
                (is (nil? (get (:by-name generated-env) replacement)))
                (is (nil? (retains-row exact)))))))))))
