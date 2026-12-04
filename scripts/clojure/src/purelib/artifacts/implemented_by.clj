(ns purelib.artifacts.implemented-by
  "Artifact-bound retained compiler replacement tables and baseline comparison."
  (:require [clojure.string :as str]
            [purelib.artifacts.bytes :as b]
            [purelib.artifacts.contracts :as contracts]
            [purelib.artifacts.expression-shapes :as shapes]
            [purelib.artifacts.imports :as imports]
            [purelib.artifacts.names :as names]
            [purelib.artifacts.observations :as obs]
            [purelib.artifacts.typed :as t]
            [purelib.json :as json]
            [purelib.kernel.inputs :as inputs])
  (:import [java.nio.file Files LinkOption Path]
           [java.util HashMap]))

(set! *warn-on-reflection* true)

(defn scoped-modules
  "Recover the exact private import closure in the already retained environment."
  [env roots]
  (b/require! (and (vector? roots) (seq roots)
                   (= (count roots) (count (set roots)))
                   (every? (:state env) roots))
              "retained implemented_by requires a nonempty original scope")
  (let [[order state] (imports/import-order (:context env) roots true)]
    (mapv (fn [owner]
            (let [{:keys [module all]} (get-in env [:state owner])]
              (b/require! (and module all (identical? module (get-in state [owner :module])))
                          (str "implemented_by requires the retained kernel module for " owner))
              module))
          order)))

(defn- module-identity [module]
  (when module {:module module :name_parts (names/parse module)}))

(defn- part-identity [^purelib.artifacts.bytes.Region region]
  {:path (str (.-path region)) :sha256 (.-sha region)})

(defn- artifact-format [^purelib.artifacts.imports.Module artifact]
  (.-format ^purelib.artifacts.bytes.Region (first (.-roots artifact))))

(defn- interpreter-paths [^purelib.artifacts.imports.Module artifact]
  (let [body (inputs/interpreter-path (.-path artifact))]
    (if (= 4 (artifact-format artifact))
      [(b/path (str body ".sig")) body]
      [body])))

(defn- interpreter-parts [env ^purelib.artifacts.imports.Module artifact]
  (let [paths (interpreter-paths artifact)
        format (artifact-format artifact)]
    (if-some [^purelib.artifacts.imports.Module ir (get-in env [:state (.-name artifact) :ir])]
      (let [regions (vec (.-roots ir))]
        (b/require! (and (= paths (mapv #(.-path ^purelib.artifacts.bytes.Region %) regions))
                         (every? #(= format (.-format ^purelib.artifacts.bytes.Region %)) regions))
                    (str "unbound compiled interpreter parts for " (.-name artifact)))
        (mapv part-identity regions))
      (do (b/require! (not (.-modern artifact)) (str "missing compiled interpreter part for " (.-name artifact)))
          [{:path (str (peek paths)) :sha256 nil}]))))

(defn- artifact-inputs [env ^purelib.artifacts.imports.Module artifact]
  (let [interpreter (interpreter-parts env artifact)]
    (cond-> {:kernel_parts (mapv part-identity (.-roots artifact))
             :interpreter_part (peek interpreter)}
      (= 4 (artifact-format artifact)) (assoc :interpreter_parts interpreter))))

(defn verify-inputs!
  "Check retained file incarnations, selected routes and recorded interpreter absence."
  [env]
  (let [context (:context env)]
    (imports/verify! context)
    (doseq [owner (:order env)
            :let [^purelib.artifacts.imports.Module module (get-in env [:state owner :module])]]
      (b/require! (= (.normalize (b/path (.-path module)))
                     (.normalize (b/path (imports/find-olean (:search context) owner))))
                  (str "implemented_by module route changed for " owner))
      (when-not (:sha256 (peek (interpreter-parts env module)))
        (doseq [path (interpreter-paths module)]
          (b/require! (Files/notExists path b/no-links)
                      (str "compiled interpreter input is no longer confirmed absent: " path)))))))

(defn table
  "Observe one retained registrar, its artifact parts and original endpoint identities."
  [env ^purelib.artifacts.imports.Module artifact]
  (when (.isInterrupted (Thread/currentThread))
    (throw (InterruptedException. "retained implemented_by table read interrupted")))
  (let [owner (.-name artifact)
        ^HashMap owners (:owners env)
        endpoint (fn [name]
                   {:name (names/render name) :name_parts (names/parts name)
                    :original_owner (module-identity (.get owners name))})]
    (b/require! (identical? artifact (get-in env [:state owner :module]))
                (str "implemented_by table does not belong to its retained environment: " owner))
    (assoc (artifact-inputs env artifact)
           :owner (module-identity owner)
           :registrations (mapv (fn [{:keys [source target artifact]}]
                                  {:source (endpoint source) :target (endpoint target) :artifact artifact})
                                (obs/implemented-by-module artifact)))))

(def ^:private baseline-fields #{:schema :roots :module_inputs})
(def ^:private baseline-census-fields (conj baseline-fields :provider_census))
(def ^:private split-baseline-schema "purelib-retained-implemented-by-baseline-v3")

(defn- checked-original [env {:keys [schema roots module_inputs] :as reviewed}]
  (let [fields (set (keys reviewed))
        split? (= split-baseline-schema schema)
        _ (b/require! (and (case schema
                             "purelib-retained-implemented-by-baseline-v1" (= baseline-fields fields)
                             "purelib-retained-implemented-by-baseline-v2" (= baseline-census-fields fields)
                             "purelib-retained-implemented-by-baseline-v3" (or (= baseline-fields fields)
                                                                             (= baseline-census-fields fields))
                             false)
                           (map? module_inputs))
                      "invalid reviewed implemented_by baseline")
        modules (scoped-modules env roots)
        owner-name (fn [^purelib.artifacts.imports.Module artifact] (.-name artifact))
        _ (b/require! (= (:order env) (mapv owner-name modules))
                      "reviewed implemented_by baseline requires the exact original import environment")
        part-sha (into {}
                       (map (fn [^purelib.artifacts.imports.Module artifact]
                              (let [interpreter (interpreter-parts env artifact)
                                    hashes {:kernel_part_sha256 (mapv #(.-sha ^purelib.artifacts.bytes.Region %)
                                                                       (.-roots artifact))}]
                                [(owner-name artifact)
                                 (if split?
                                   (assoc hashes :interpreter_part_sha256 (mapv :sha256 interpreter))
                                   (do (b/require! (= 2 (artifact-format artifact))
                                                   "reviewed baseline v1/v2 requires 4.32 compiled artifacts")
                                       (assoc hashes :interpreter_sha256 (:sha256 (peek interpreter)))))])))
                       modules)]
    (b/require! (= (set (keys part-sha)) (set (keys module_inputs)))
                "reviewed implemented_by baseline does not cover the exact original module closure")
    (b/require! (= part-sha module_inputs)
                "reviewed implemented_by baseline differs from the original compiled part hashes")
    (into {} (map (fn [artifact] [(owner-name artifact) (table env artifact)])) modules)))

(def ^:private no-follow (into-array LinkOption [LinkOption/NOFOLLOW_LINKS]))

(defn- ordered-roots! [paths]
  (b/require! (and (vector? paths) (seq paths) (= (count paths) (count (set paths)))
                   (every? string? paths))
              "historical provider search must list nonempty, unique roots")
  (mapv (fn [text]
          (let [path (Path/of ^String text (make-array String 0))]
            (b/require! (and (.isAbsolute path) (= path (.normalize path)))
                        (str "historical provider root must be an absolute normalized path: " text))
            path))
        paths))

(defn- pinned-json! [binding {:keys [path sha256] :as pin}]
  (let [file (first (ordered-roots! [path]))]
    (b/require! (and (= #{:path :sha256} (set (keys pin)))
                     (string? sha256) (re-matches #"[0-9a-f]{64}" sha256)
                     (= sha256 (:sha256 (inputs/observe! binding file "historical-sdk-authority" true))))
                (str "historical SDK authority digest mismatch: " path))
    (let [record (json/read-file file)]
      (inputs/verify-signatures! binding)
      record)))

(defn- sdk-alias-authority! [evidence sources artifacts]
  (when evidence
    (b/require! (= #{:guard :core_manifest} (set (keys evidence)))
                "historical SDK alias evidence requires pinned guard and core inputs")
    (let [binding (inputs/bindings)
          guard (pinned-json! binding (:guard evidence))
          core (pinned-json! binding (:core_manifest evidence))
          guard-path (b/path (get-in evidence [:guard :path]))
          sdk (.getParent guard-path)
          module-prefix (.getParent sdk)
          lake (.getParent module-prefix)
          core-root (.resolve lake "core-toolchain")
          source (.resolve sdk "src/lean")
          artifacts-root (.resolve sdk "lib/lean")
          selected-source (.toRealPath source b/no-links)
          frontend (.getParent (.getParent selected-source))
          ^Path stock (first (ordered-roots! [(get core "base_sysroot")]))
          ^Path lake-patch (first (ordered-roots! [(get guard "prefix")]))]
      (b/require! (and (= "purelib-module-guard-v2" (get guard "schema"))
                       (= "MODULE-GUARD.json" (str (.getFileName guard-path)))
                       (= "module-toolchain" (str (.getFileName module-prefix)))
                       (= ".lake" (str (.getFileName lake)))
                       (= (str (.resolve core-root "CORE-PREFIX.json"))
                          (get-in evidence [:core_manifest :path]))
                       (.startsWith lake-patch (.resolve lake "lake-toolchain"))
                       (some #{source} sources) (some #{artifacts-root} artifacts)
                       (.startsWith frontend (.resolve lake "frontend-toolchain"))
                       (= selected-source (.resolve frontend "src/lean"))
                       (= (str (.resolve stock "bin/lean")) (get-in core ["upstream_compiler" "path"])))
                  "historical SDK alias evidence does not identify the selected guarded SDK")
      {:records evidence :logical-roots {source "src/lean" artifacts-root "lib/lean"}
       :physical-roots [(.toRealPath core-root b/no-links) frontend
                        (.toRealPath lake-patch b/no-links) (.toRealPath stock b/no-links)]})))

(defn- provider-census! [env {:keys [provider_census schema] :as reviewed}]
  (when (contains? reviewed :provider_census)
    (let [{:keys [source_revision source_snapshot_sha256 source_search artifact_search setup_providers
                   sdk_alias_authority]} provider_census
          allowed (cond-> #{:source_revision :source_snapshot_sha256 :source_search :artifact_search :setup_providers}
                    sdk_alias_authority (conj :sdk_alias_authority))]
      (b/require! (and (= allowed (set (keys provider_census)))
                       (string? source_revision) (re-matches #"(?:[0-9a-f]{40}|[0-9a-f]{64})" source_revision)
                       (string? source_snapshot_sha256) (re-matches #"[0-9a-f]{64}" source_snapshot_sha256)
                       (vector? setup_providers) (= (count setup_providers) (count (set setup_providers)))
                       (every? string? setup_providers))
                  "invalid reviewed historical provider census")
      (let [sources (ordered-roots! source_search)
            artifacts (ordered-roots! artifact_search)]
        (b/require! (or (nil? env) (= artifacts (:search (:context env))))
                    "reviewed historical artifact search differs from the original environment")
        (b/require! (every? #(Files/isDirectory ^Path % b/no-links) sources)
                    "reviewed historical source provider root is unavailable")
        {:sources sources :artifacts artifacts :setup-providers (set setup_providers)
         :sdk-aliases (sdk-alias-authority! sdk_alias_authority sources artifacts)
         :compiled-suffixes (into [".olean" ".olean.server" ".olean.private"]
                                  (if (= split-baseline-schema schema) [".ir.sig" ".ir"] [".ir"]))}))))

(defn- registrar-relative [owner]
  (let [parts (names/parse owner)]
    (b/require! (and (seq parts) (every? (fn [[tag text]]
                                          (and (= 1 tag) (seq text) (not (#{"." ".."} text))
                                               (not (str/includes? text "/")))) parts))
                (str "invalid registrar module path: " owner))
    (str/join "/" (map second parts))))

(defn- negative-route [^Path root ^Path file]
  (when (Files/notExists file no-follow)
    (loop [missing file]
      (let [parent (.getParent ^Path missing)]
        (cond
          (Files/isDirectory parent b/no-links)
          (let [destination (.toRealPath parent b/no-links)
                canonical-root (when (Files/isDirectory root b/no-links) (.toRealPath root b/no-links))]
            (when (if canonical-root (.startsWith destination canonical-root) (.startsWith root parent))
              {:root (str root) :path (str file) :first_missing (str missing)
               :existing_parent (str destination) :parent_identity (subvec (b/identity-of parent) 0 2)}))
          (Files/notExists parent no-follow) (recur parent))))))

(defn- sdk-negative-route [{:keys [logical-roots physical-roots]} ^Path root ^Path file]
  (when-some [^String sdk-relative (get logical-roots root)]
    (when (Files/notExists file no-follow)
      (let [parent (loop [^Path path (.getParent file)]
                     (cond
                       (not (.startsWith path root)) nil
                       (Files/isDirectory path b/no-links) path
                       :else (recur (.getParent path))))]
        (when parent
          (let [physical (.toRealPath ^Path parent b/no-links)
                relative (.relativize root parent)]
            (when (some #(= physical (.resolve (.resolve ^Path % sdk-relative) relative)) physical-roots)
              (when-some [canonical (negative-route physical (.resolve physical (.relativize ^Path parent file)))]
                {:root (str root) :path (str file) :logical_parent (str parent)
                 :canonical_absence canonical}))))))))

(defn- original-absence [census owner]
  (when (and census (not ((:setup-providers census) owner)))
    (let [relative (registrar-relative owner)
          source (for [root (:sources census)] [root (str relative ".lean")])
          compiled (for [root (:artifacts census) suffix (:compiled-suffixes census)] [root (str relative suffix)])
          routes (mapv (fn [[^Path root ^String file]]
                         (let [path (.resolve root file)]
                           (or (negative-route root path)
                               (sdk-negative-route (:sdk-aliases census) root path))))
                       (concat source compiled))]
      (when (every? some? routes) routes))))

(defn verify-historical-absences!
  "Recheck every reported negative route while the reviewed original provider roots are leased."
  [result]
  (if-some [reviewed (:historical_alias_census result)]
    (let [census (provider-census! nil reviewed)]
      (b/require! (:sdk-aliases census) "missing historical SDK alias evidence")
      (doseq [{:keys [current original_routes]} (:historical_absences result)
              :let [owner (get-in current [:owner :module])]]
        (b/require! (and (= (module-identity owner) (:owner current))
                         (seq original_routes)
                         (= original_routes (original-absence census owner)))
                    (str "historical registrar absence changed before publication: " owner))))
    (doseq [{:keys [original_routes]} (:historical_absences result)
            {:keys [root path] :as row} original_routes]
      (b/require! (= row (negative-route (b/path root) (b/path path)))
                  (str "historical registrar absence changed before publication: " path)))))

(defn- source-name [row] (get-in row [:source :name_parts]))

(defn- compare-table [before after]
  (let [old-rows (:registrations before)
        current-rows (:registrations after)
        registrar (:owner after)
        old-by-source (into {} (map (juxt source-name identity)) old-rows)
        current-sources (into #{} (map source-name) current-rows)
        comparisons (mapv (fn [current]
                            (let [original (old-by-source (source-name current))
                                  status (cond
                                           (nil? original) :new-registration
                                           (not= (get-in original [:target :name_parts])
                                                 (get-in current [:target :name_parts]))
                                           :retargeted-registration
                                           (or (not= (get-in original [:source :original_owner :name_parts])
                                                     (get-in current [:source :original_owner :name_parts]))
                                               (not= (get-in original [:target :original_owner :name_parts])
                                                     (get-in current [:target :original_owner :name_parts])))
                                           :changed-owner-resolution
                                           :else :unchanged-registration)]
                              {:status status :registrar registrar :original original :current current}))
                          current-rows)]
    (into comparisons
          (for [original old-rows
                :when (not (current-sources (source-name original)))]
            {:status :removed-registration :registrar registrar :original original :current nil}))))

(def ^:private builtin-tag-types
  ;; Pinned 4.37 Lean.Compiler.LCNF.builtinRuntimeTypes.
  (set (map names/parse ["String" "UInt8" "UInt16" "UInt32" "UInt64" "USize" "Float" "Float32"
                         "Thunk" "Task" "Array" "ByteArray" "FloatArray" "Nat" "Int"])))

(defn- index-shape! [valid?]
  (when-not valid?
    (throw (ex-info "constructor-index shape did not match" {::index-shape-mismatch true}))))

(defn- retained-ref! [env module key kind]
  (let [ref (.get ^java.util.Map (:by-name env) key)]
    (index-shape! (and (= kind (:kind ref)) (identical? module (:module ref))
                       (= (.-name ^purelib.artifacts.imports.Module module)
                          (.get ^HashMap (:owners env) key))))
    ref))

(defn- decoded-field [ref kind at]
  (t/decode (:decoder ref) kind (nth (:fields ref) at)))

(defn- retained-nat [store id]
  (.-atom (t/node store id)))

(defn- retained-levels [ref]
  (let [store (contracts/store ref)]
    (mapv #(t/observe-name store %) (t/list-items store (imports/levels-id ref)))))

(defn- exact-telescope! [store tag size expression]
  (loop [n size expr expression domains []]
    (let [node (shapes/strip-metadata store expr)]
      (if (zero? n)
        (do (index-shape! (not= tag (.-tag node))) [domains expr])
        (do (index-shape! (= tag (.-tag node)))
            (recur (dec n) (t/child node 2) (conj domains (t/child node 1))))))))

(defn- exact-application! [store expression key size]
  (let [[^purelib.artifacts.typed.Node head args] (shapes/application store expression)]
    (index-shape! (and (= size (count args)) (= 4 (.-tag head))
                       (= key (t/observe-name store (t/child head 0)))))
    [(t/list-items store (t/child head 1)) args]))

(defn- bound-span? [store args start stop]
  (and (= (count args) (- start stop))
       (every? true? (map #(shapes/matches? store %1 [] [:bound %2]) args (range start stop -1)))))

(defn- level-parameters? [store levels expected]
  (and (= (count levels) (count expected))
       (every? true?
               (map (fn [id param]
                      (let [node (t/node store id)]
                        (and (= 4 (.-tag node)) (= param (t/observe-name store (t/child node 0))))))
                    levels expected))))

(defn- level-one? [store id]
  (let [level (t/node store id)]
    (and (= 1 (.-tag level)) (zero? (.-tag (t/node store (t/child level 0)))))))

(defn- exact-ordinal-cases!
  [store cases-rec recursor constructors p i]
  (let [c (count constructors)
        rec-levels (retained-levels recursor)
        cases-levels (retained-levels cases-rec)
        [_ _ q j motives minors rules] (:fields recursor)
        [q j motives minors] (mapv #(t/integer-value (:decoder recursor) % false) [q j motives minors])
        prefix (+ q motives minors)
        [_ body] (exact-telescope! store 6 (+ p i c 2) (contracts/body-id cases-rec))
        [levels args] (exact-application! store body (:key recursor) (+ prefix j 1))
        rules (t/list-items store (t/decode (:decoder recursor) "List:RecursorRule" rules))
        by-ctor (into {} (map (fn [id]
                               (let [rule (t/node store id)]
                                 [(t/observe-name store (t/child rule 0)) rule]))) rules)]
    (index-shape! (and (= p q) (= i j) (zero? (first (:scalar recursor)))
                       (= cases-levels rec-levels) (level-parameters? store levels cases-levels)
                       (= (count by-ctor) (count rules) c)
                       (bound-span? store (subvec args 0 p) (+ p i c 1) (+ i c 1))
                       (bound-span? store (subvec args prefix) (+ i c) (dec c))))
    (doseq [[ordinal [ctor fields]] (map-indexed vector constructors)
            :let [rule (get by-ctor ctor)]]
      (index-shape! (and rule (= fields (retained-nat store (t/child rule 1)))))
      (let [[_ rhs] (exact-telescope! store 6 (+ prefix fields) (t/child rule 2))
            [^purelib.artifacts.typed.Node minor supplied] (shapes/application store rhs)]
        (index-shape! (= 0 (.-tag minor)))
        (let [slot (- (+ prefix fields) 1 (retained-nat store (t/child minor 0)))
              arity (count supplied)]
          (index-shape! (and (<= (+ p motives) slot) (< slot prefix) (<= fields arity)
                             (bound-span? store (subvec supplied 0 fields) (dec fields) -1)))
          (let [[_ selected] (exact-telescope! store 6 arity (nth args slot))
                [^purelib.artifacts.typed.Node alt operands] (shapes/application store selected)]
            ;; A recursor may pass induction hypotheses after the fields. The
            ;; inspected casesOn alternative consumes only those original fields.
            (index-shape! (and (= 0 (.-tag alt))
                               (= (+ arity (- c ordinal 1)) (retained-nat store (t/child alt 0)))
                               (bound-span? store operands (dec arity) (- arity fields 1))))))))))

(defn- constructor-index-shape! [env module parts source-name target-name]
  (let [^purelib.artifacts.typed.Store store (get-in env [:context :store])
        pool (.-names store) key #(names/query pool %)
        source (retained-ref! env module (key source-name) 1)
        target (retained-ref! env module (key target-name) 1)
        parent (retained-ref! env module (key parts) 5)
        cases-rec (retained-ref! env module (key (conj parts [1 "casesOn"])) 1)
        recursor (retained-ref! env module (key (conj parts [1 "rec"])) 7)
        tag-name (key [[1 "getObjTagNat"]])
        tag (retained-ref! env (get-in env [:state "Init.Prelude" :module]) tag-name 3)
        owner-levels (retained-levels parent)
        level-schema (mapv #(vector :parameter %) (range (count owner-levels)))
        p (retained-nat store (decoded-field parent "Nat" 1))
        i (retained-nat store (decoded-field parent "Nat" 2))
        cs (t/list-items store (decoded-field parent "List:Name" 4))
        c (count cs) slots (+ p i)
        ind-name (:key parent)
        nat [:app "Nat" [] []]
        type-id (imports/type-id source)
        case-level-params (retained-levels cases-rec)
        tag-level-params (retained-levels tag)
        same? #(= (imports/equality source %1) (imports/equality source %2))]
    (index-shape! (and (not (builtin-tag-types parts)) (<= 0 c 244) (<= slots 64)
                       (= [0] (:scalar target)) (= [1] (:scalar tag))
                       (= 1 (count tag-level-params))
                       (shapes/matches? store (imports/type-id tag) tag-level-params
                                        [:forall :carrier [:sort [:parameter 0]]
                                         [:forall :value [:variable :carrier] nat]])
                       (= 2 (.-tag (t/node store (decoded-field source "Hints" 2))))
                       (= 0 (.-tag (t/node store (decoded-field target "Hints" 2))))
                       (same? type-id (imports/type-id target))
                       (= owner-levels (retained-levels source) (retained-levels target))
                       (= (inc (count owner-levels)) (count case-level-params))
                       (= owner-levels (subvec case-level-params 1))))
    (let [[type-domains result] (exact-telescope! store 7 (inc slots) type-id)
          [logical-domains logical-body] (exact-telescope! store 6 (inc slots) (contracts/body-id source))
          [impl-domains impl-body] (exact-telescope! store 6 (inc slots) (contracts/body-id target))
          [carrier-domains ind-sort] (exact-telescope! store 7 slots (imports/type-id parent))
          ind-sort (shapes/strip-metadata store ind-sort)
          major [:app ind-name level-schema (mapv #(vector :bound %) (range (dec slots) -1 -1))]
          constructors (mapv (fn [ordinal id]
                               (let [ctor-name (t/observe-name store id)
                                     ctor (retained-ref! env module ctor-name 6)
                                     owner (t/observe-name store (decoded-field ctor "Name" 1))
                                     metadata (mapv #(retained-nat store (decoded-field ctor "Nat" %)) [2 3 4])]
                                 (index-shape! (and (= ind-name owner)
                                                    (= [ordinal p] (subvec metadata 0 2))
                                                    (= owner-levels (retained-levels ctor))))
                                 [ctor-name (peek metadata) (obs/unsafe? ctor)]))
                             (range) cs)
          [case-levels case-args] (exact-application! store logical-body (:key cases-rec) (+ slots c 2))
          [impl-levels impl-args] (exact-application! store impl-body tag-name 2)]
      (index-shape! (and (= 3 (.-tag ind-sort))
                         (= 1 (count impl-levels))
                         (same? (t/child ind-sort 0) (first impl-levels))
                         (every? true? (map same? type-domains logical-domains))
                         (every? true? (map same? type-domains impl-domains))
                         (every? true? (map same? (pop type-domains) carrier-domains))
                         (shapes/matches? store (peek type-domains) owner-levels major)
                         (shapes/matches? store (first impl-args) owner-levels
                                          (assoc major 3 (mapv #(vector :bound %) (range slots 0 -1))))
                         (shapes/matches? store (peek impl-args) [] [:bound 0])
                         (shapes/matches? store result [] nat)))
      (let [[_ motive] (exact-telescope! store 6 (inc i) (nth case-args p))]
        (index-shape! (and (seq case-levels) (level-one? store (first case-levels))
                           (level-parameters? store (subvec case-levels 1) owner-levels)
                           (bound-span? store (subvec case-args 0 p) slots i)
                           (bound-span? store (subvec case-args (inc p) (+ slots 2)) i -1)
                           (shapes/matches? store motive [] nat))))
      (doseq [[ordinal [_ fields _] alt]
              (map vector (range) constructors (subvec case-args (+ slots 2)))]
        (let [[_ result] (exact-telescope! store 6 fields alt)]
          (index-shape! (shapes/matches? store result [] [:nat-literal ordinal]))))
      (exact-ordinal-cases! store cases-rec recursor constructors p i)
      (if (or (not= [1] (:scalar source)) (obs/unsafe? parent)
              (not= [1] (:scalar cases-rec)) (obs/unsafe? recursor)
              (some #(nth % 2) constructors))
        {:status "unresolved" :reason "unsafe-logical-definition"}
        {:status "matched"
         :rule "constructor-ordinal-tag-read-v1"
         :inductive (names/render (:key parent))
         :constructor_count c
         :tag_primitive (names/render tag-name)
         :pending ["compiler-registration-origin" "selected-native-call"
                   "canonical-constructor-representation"]}))))

(defn constructor-index-evidence
  "Check the retained ordinal eliminator and tag reader in their original owner."
  [env owner src dst]
  (when (and (= [1 "ctorIdx"] (peek src)) (= dst (conj src [1 "_impl"])))
    (let [module (get-in env [:state owner :module])]
      (try (constructor-index-shape! env module (pop src) src dst)
           (catch clojure.lang.ExceptionInfo error
             (if (::index-shape-mismatch (ex-data error))
               {:status "unresolved" :reason "retained-shape-mismatch"}
               (throw error)))))))

(defn- constructor-index-diagnostic [env {:keys [status registrar current] :as row}]
  (if (and (= :new-registration status)
           (= registrar (get-in current [:source :original_owner]) (get-in current [:target :original_owner])))
    (if-some [evidence (constructor-index-evidence env (:module registrar)
                         (get-in current [:source :name_parts]) (get-in current [:target :name_parts]))]
      (assoc row :constructor_index_shape evidence)
      row)
    row))

(defn compare-retained!
  "Compare retained rows against independently reviewed original artifact pins.

  The supplied pins must cover the exact original private import closure and
  bind interpreter parts as well as kernel parts for endpoint ownership.
  Compare original registrar, source and target identities structurally across
  the two decoder arenas. Versions 1 and 2 retain the original 4.32 scalar
  interpreter pin. Version 3 binds the interpreter signature and body in
  that order and retains the legacy absence as a nil body pin. Versions 2
  and 3 accept independently reviewed complete source and artifact searches
  and original explicit setup providers tied to the historical source
  snapshot. A registrar outside the original
  closure requires checked absence across those providers or retains a
  coverage obligation. Optional digest-bound SDK authority permits resolved
  archive aliases at the two selected SDK search roots and retains the original
  provider order. Every retained row of a confirmed-absent registrar
  is a new registration. A removed row requires original and current
  tables for the same registrar. The caller keeps both contexts and the census
  current and rechecks absence routes through publication. The constructor-index
  diagnostic records the retained logical and replacement shapes. It leaves
  compiler registration origin, native selection and value representation open."
  [env roots original-env reviewed]
  (let [original (checked-original original-env reviewed)
        census (provider-census! original-env reviewed)
        current (scoped-modules env roots)
        result (reduce (fn [result ^purelib.artifacts.imports.Module artifact]
                         (let [after (table env artifact) owner (.-name artifact)]
                           (if-some [before (get original owner)]
                             (update result :comparisons into (compare-table before after))
                             (if-some [routes (original-absence census owner)]
                               (-> result
                                   (update :comparisons into (compare-table nil after))
                                   (update :historical_absences conj {:current after :original_routes routes}))
                               (update result :coverage_obligations conj
                                       {:kind :missing-original-registrar-coverage :current after})))))
                       (cond-> {:diagnostic_only true :baseline_sha256 (json/digest reviewed)
                                :comparisons [] :coverage_obligations []
                                :transient_compiler_provenance :unresolved}
                         census (assoc :historical_absences [])
                         (:sdk-aliases census) (assoc :historical_alias_census
                                                     (select-keys reviewed [:schema :provider_census])))
                       current)
        result (update result :comparisons #(mapv (partial constructor-index-diagnostic env) %))]
    (verify-inputs! original-env)
    (verify-inputs! env)
    (verify-historical-absences! result)
    result))
