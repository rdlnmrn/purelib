(ns purelib.artifacts.observations
  "Source-root metadata, exact cached entries and finite dependency projections."
  (:require [purelib.artifacts.bytes :as b] [purelib.artifacts.names :as names]
            [purelib.artifacts.typed :as t] [purelib.artifacts.imports :as imports]
            [purelib.json :as json])
  (:import [java.util ArrayDeque HashMap HashSet]
           [java.util.concurrent ConcurrentHashMap]))

(set! *warn-on-reflection* true)

(defonce ^:private ^ConcurrentHashMap shared-rewrites-cache (ConcurrentHashMap.))
(defonce ^:private ^ConcurrentHashMap shared-implemented-by-cache (ConcurrentHashMap.))
(defonce ^:private ^ConcurrentHashMap shared-tables-cache (ConcurrentHashMap.))
(defonce ^:private ^ConcurrentHashMap shared-axioms-cache (ConcurrentHashMap.))
(defonce ^:private ^ConcurrentHashMap shared-logical-deps-cache (ConcurrentHashMap.))

(defn- cache-put! [^ConcurrentHashMap cache key value]
  (when (< (.size cache) 65536)
    (.putIfAbsent cache key value))
  value)

(def range-tag "Lean.declRangeExt")
(def meta-tag "_private.Lean.Compiler.MetaAttr.0.Lean.metaExt")
(def csimp-tag "Lean.Compiler.CSimp.ext")
(def ^:private implemented-by-tag "Lean.Compiler.implementedByAttr")
(def axiom-tag "_private.Lean.Util.CollectAxioms.0.Lean.exportedAxiomsExt")

(defn extension-entries
  ([module tag part] (extension-entries module tag part false))
  ([module tag part unique?] (extension-entries module tag part unique? false))
  ([^purelib.artifacts.imports.Module module tag part unique? required?]
   (let [^purelib.artifacts.typed.Decoder d (.-decoder module) store (.-store d) parts (.-parts d)
         fields (if (nil? part) (imports/data module true)
                    (let [^purelib.artifacts.bytes.Region region (.get ^java.util.ArrayList (.-roots module) (int part))]
                      (nth (b/module-data parts region) 2)))
         key (names/query (.-names ^purelib.artifacts.typed.Store store) (names/parse tag))
         entries (reduce (fn [found pointer]
                           (let [[_ _ fields] (b/ctor parts pointer 0 2 0)
                                 actual (imports/decode-name d (long (first fields)))]
                             (if (= actual key)
                               (do (b/require! (or (not unique?) (nil? found)) (str "duplicate retained extension: " tag))
                                   (b/array-pointers parts (second fields)))
                               found)))
                         nil (b/array-pointers parts (nth fields 4)))]
     (b/require! (or (not required?) (some? entries)) (str "missing retained extension: " tag))
     (or entries []))))

(defn table-find [table name key-fn]
  (loop [lo 0 hi (count table)]
    (when (< lo hi)
      (let [mid (quot (+ lo hi) 2) row (nth table mid) relation (names/quick-compare (key-fn row) name)]
        (cond (neg? relation) (recur (inc mid) hi) (pos? relation) (recur lo mid) :else row)))))

(defn- persisted-name [^purelib.artifacts.typed.Decoder decoder pointer]
  (imports/decode-name decoder (long pointer)))

(defn- registration-input [parts pointer]
  (let [[^purelib.artifacts.bytes.Region region offset] (b/locate parts pointer)]
    {:path (str (.-path region)) :sha256 (.-sha region) :offset offset}))

(defn- module-compiler-rewrites [owner ^purelib.artifacts.imports.Module module]
  (imports/verify-module-regions! module)
  (let [ck (imports/module-cache-key module [:csimp owner])]
    (or (when ck (.get shared-rewrites-cache ck))
        (let [^purelib.artifacts.typed.Decoder decoder (.-decoder module)
              parts (.-parts decoder)
              rows (mapv (fn [pointer]
                           (let [[region offset] (b/locate parts pointer)
                                 tag (int (b/u8 region (+ offset 7)))
                                 [scope payload] (case tag
                                                   0 [nil (first (nth (b/ctor parts pointer 0 1 0) 2))]
                                                   1 (nth (b/ctor parts pointer 1 2 0) 2)
                                                   (throw (ex-info "unsupported CSimp entry" {:owner owner})))
                                 [source target proof] (nth (b/ctor parts payload 0 3 0) 2)]
                             {:kind :csimp :owner owner :scope (when scope (persisted-name decoder scope))
                              :source (persisted-name decoder source)
                              :target (persisted-name decoder target)
                              :proof (persisted-name decoder proof)
                              :artifact (registration-input parts pointer)}))
                         (extension-entries module csimp-tag nil))]
          (when ck (cache-put! shared-rewrites-cache ck rows))
          rows))))

(defn- compiler-rewrites [env]
  (into []
        (mapcat (fn [owner]
                  (when-let [^purelib.artifacts.imports.Module module (get-in env [:state owner :module])]
                    (module-compiler-rewrites owner module))))
        (:order env)))

(defn- implemented-by-part [^purelib.artifacts.imports.Module module part strict?]
  (imports/verify-module-regions! module)
  (let [owner (.-name module)
        ck (imports/module-cache-key module [:impl-by owner part (boolean strict?)])]
    (or (when ck (.get shared-implemented-by-cache ck))
        (let [^purelib.artifacts.typed.Decoder decoder (.-decoder module)
              parts (.-parts decoder)
              rows (reduce (fn [rows pointer]
                             (let [[_ _ [source target]] (b/ctor parts pointer 0 2 0)
                                   source (persisted-name decoder source)
                                   previous (:source (peek rows))]
                               (b/require! (or (not strict?) (nil? previous) (neg? (names/quick-compare previous source)))
                                           (str "unordered or duplicate retained implemented_by source in " owner))
                               (conj rows {:kind :implemented-by :owner owner :source source
                                           :target (persisted-name decoder target)
                                           :artifact (registration-input parts pointer)})))
                           [] (extension-entries module implemented-by-tag part strict?))]
          (when ck (cache-put! shared-implemented-by-cache ck rows))
          rows))))

(defn implemented-by-module
  "Read every registration retained by one module, including private and programmatic rows.

  The last part supplies the full table in Lean's lookup order. For modern
  modules, confirm that the exported and server tables agree and retain the
  same targets in the full table. Rows with no declaration owner are still
  registration observations."
  [^purelib.artifacts.imports.Module module]
  (b/require! (and module (.endsWith ^String (.-path module) ".olean"))
              "implemented_by census requires the original kernel module")
  (let [modern? (.-modern module)
        parts-count (.size ^java.util.ArrayList (.-roots module))
        _ (b/require! (= parts-count (if modern? 3 1))
                      (str "incomplete registration metadata for " (.-name module)))
        retained (implemented-by-part module (dec parts-count) true)]
    (when modern?
      (let [pairs (fn [rows] (mapv (juxt :source :target) rows))
            exported (pairs (implemented-by-part module 0 true))
            server (pairs (implemented-by-part module 1 true))
            full (into {} (pairs retained))]
        (b/require! (and (= exported server)
                         (every? (fn [[source target]] (= target (get full source))) exported))
                    (str "implemented_by tables disagree across artifact parts for " (.-name module)))))
    retained))

(defn implemented-by-public-module
  "Read the original exported implemented_by table without inferring import phase."
  [^purelib.artifacts.imports.Module module]
  (b/require! (and module (.-modern module) (.endsWith ^String (.-path module) ".olean")
                   (= 3 (.size ^java.util.ArrayList (.-roots module))))
              "exported implemented_by lookup requires the original kernel module")
  (implemented-by-part module 0 true))

(defn implemented-by-reader
  "Read a name's effective imported parametric registration from its original owner."
  [env]
  (let [^HashMap owners (:owners env) tables (HashMap.)]
    (fn [name]
      (when-let [owner (.get owners name)]
        (when-not (.containsKey tables owner)
          (.put tables owner
                (when-let [^purelib.artifacts.imports.Module module (get-in env [:state owner :module])]
                  (let [part (dec (.size ^java.util.ArrayList (.-roots module)))
                        rows (implemented-by-part module part false)
                        table (into {} (map (juxt :source identity)) rows)]
                    (b/require! (= (count rows) (count table)) "duplicate retained implemented_by mapping")
                    table))))
        (get (.get tables owner) name)))))

(defn replacement-endpoints
  "Return the original and replacement structural names from the retained registration tables."
  [env metadata]
  (let [registrations (mapcat #(implemented-by-module (get-in env [:state % :module])) (:order env))]
    (into #{} (comp (mapcat (juxt :source :target)) (map names/parts))
          (concat (:compiler-rewrites metadata) registrations))))

(defn root-metadata [env]
  (let [rewrites (compiler-rewrites env)]
    {:env env :ranges (HashMap.) :meta (HashMap.) :compiler-rewrites rewrites
     :rewrite-proofs (reduce (fn [modules {:keys [owner proof]}]
                               (update modules owner (fnil conj []) proof))
                             {} rewrites)}))

(defn rewrite-proofs
  "Return proof names in the persisted registration order of this module."
  [metadata module]
  (get-in metadata [:rewrite-proofs module] []))

(defn tables! [metadata owner]
  (let [^HashMap ranges (:ranges metadata) ^HashMap meta (:meta metadata)
        module (:module (get (:state (:env metadata)) owner))]
    (when-not (.containsKey ranges owner)
      (if-not module (do (.put ranges owner []) (.put meta owner []))
        (let [^purelib.artifacts.imports.Module module module
              _ (imports/verify-module-regions! module)
              ck (imports/module-cache-key module :tables)
              [r-val m-val] (or (when ck (.get shared-tables-cache ck))
                                (let [^purelib.artifacts.typed.Decoder d (.-decoder module)
                                      parts (.-parts d)
                                      rv (mapv (fn [part]
                                                 (mapv (fn [pointer]
                                                         (let [fields (nth (b/ctor parts pointer 0 2 0) 2)]
                                                           (imports/decode-name d (long (first fields)))))
                                                       (extension-entries module range-tag part)))
                                               [(dec (.size ^java.util.ArrayList (.-roots module))) (if (.-modern module) 1 0)])
                                      mv (mapv #(imports/decode-name d (long %)) (extension-entries module meta-tag nil))
                                      pair [rv mv]]
                                  (when ck (cache-put! shared-tables-cache ck pair))
                                  pair))]
          (.put ranges owner r-val)
          (.put meta owner m-val))))
    [(.get ranges owner) (.get meta owner)]))

(defn has-range? [metadata name]
  (when-some [owner (.get ^HashMap (:owners (:env metadata)) name)]
    (some #(some? (table-find % name identity)) (first (tables! metadata owner)))))
(defn marked-meta? [metadata name]
  (when-some [owner (.get ^HashMap (:owners (:env metadata)) name)]
    (some? (table-find (second (tables! metadata owner)) name identity))))

(defn unsafe? [ref]
  (let [kind (:kind ref) scalar (:scalar ref)]
    (cond (= kind 1) (zero? (first scalar)) (#{0 3 6} kind) (not (zero? (first scalar)))
          (#{5 7} kind) (not (zero? (second scalar))) :else false)))
(defn user-parts [name]
  (let [parts (names/parts name)]
    (if (= [1 "_private"] (first parts))
      (or (some (fn [i] (let [[tag value] (nth parts i)]
                         (when (= tag 2) (if (zero? value) (subvec parts (inc i)) parts)))) (range (count parts))) parts)
      parts)))

(defn audit-root?
  "Check the source-facing root predicate independently of compiler registrations."
  [env metadata name ref]
  (let [parts (user-parts name) text (names/render name)
        constructor-api
        (when (or (.endsWith ^String text ".inj") (.endsWith ^String text ".injEq"))
          (let [prefix (names/query (.-names ^purelib.artifacts.typed.Store (:store (:context env)))
                                    (pop (names/parts name)))
                ctor (.get ^java.util.LinkedHashMap (:by-name env) prefix)]
            (when (= 6 (:kind ctor))
              (let [^purelib.artifacts.typed.Decoder d (:decoder ctor)]
                (has-range? metadata (t/observe-name (.-store d) (t/decode d "Name" (nth (:fields ctor) 1))))))))
        excluded (or (and (some #(and (= 1 (first %)) (.startsWith ^String (second %) "_")) parts)
                          (not (has-range? metadata name)) (not constructor-api))
                     (some #(.endsWith ^String text %) [".congr_simp" ".eq_def" ".induct_unfolding"])
                     (unsafe? ref) (marked-meta? metadata name))]
    (not excluded)))

(defn inventory [env module-name]
  (let [^purelib.artifacts.imports.Module module (:module (get (:state env) module-name))]
    (b/require! module (str "missing module data: " module-name))
    (let [^purelib.artifacts.typed.Decoder d (.-decoder module)]
      (into (mapv (fn [row]
                    (let [name (nth row 0)]
                      (b/require! (.containsKey ^java.util.LinkedHashMap (:by-name env) name)
                                  (str "missing kernel declaration in " module-name ": " (names/render name)))
                      name)) (imports/entries module true))
            (map #(imports/decode-name d (long %))
                 (b/array-pointers (.-parts d) (nth (imports/data module true) 3)))))))

(defn mathematical-roots
  "Select source-facing declarations and proofs registered by the scanned module.

  A module can register an imported proof. Select it under the registration
  module while retaining the defining owner in the environment."
  [env metadata module inventory]
  (let [^java.util.LinkedHashMap by-name (:by-name env)
        proofs (rewrite-proofs metadata module)
        registered? (set proofs)]
    (doseq [name proofs]
      (b/require! (.containsKey by-name name)
                  (str "missing compiler rewrite proof: " module ": " (names/render name))))
    (filterv (fn [name]
               (or (registered? name)
                   (when-some [ref (.get by-name name)]
                     (audit-root? env metadata name ref))))
             (distinct (into inventory proofs)))))

(defn selected-roots [env metadata modules]
  (into [] (mapcat (fn [module]
                     (map #(vector module %) (mathematical-roots env metadata module (inventory env module)))))
        modules))

(defn logical-roots-sha256
  "Hash the exact selected assignments independently of observation and report order."
  [roots]
  (json/digest ["purelib-logical-root-assignments-v1"
                (sort (map (juxt :scanned_module :owner :name_parts) roots))]))

(defn persisted-axioms [env ^HashMap tables name]
  (when-some [owner (.get ^HashMap (:owners env) name)]
    (when-not (.containsKey tables owner)
      (let [^purelib.artifacts.imports.Module module (:module (get (:state env) owner))]
        (.put tables owner
          (if-not module []
            (do (imports/verify-module-regions! module)
                (let [ck (imports/module-cache-key module :axioms)]
                  (or (when ck (.get shared-axioms-cache ck))
                      (let [^purelib.artifacts.typed.Decoder d (.-decoder module) parts (.-parts d)
                            rows (mapv (fn [pointer]
                                         (let [fields (nth (b/ctor parts pointer 0 2 0) 2)]
                                           [(imports/decode-name d (long (first fields)))
                                            (mapv #(imports/decode-name d (long %)) (b/array-pointers parts (second fields)))]))
                                       (extension-entries module axiom-tag nil))]
                        (when ck (cache-put! shared-axioms-cache ck rows))
                        rows))))))))
    (when-some [entry (table-find (.get tables owner) name first)] (second entry))))

(defn release-import-arena!
  "Retain original references and names after finishing decoded metadata observations."
  [env]
  (doseq [^purelib.artifacts.imports.Module module
          (concat (.values ^HashMap (:modules (:context env))) (remove nil? (.values ^HashMap (:ir (:context env)))))]
    (.clear ^HashMap (.-cache ^purelib.artifacts.typed.Decoder (.-decoder module))) (.clear ^HashSet (.-active ^purelib.artifacts.typed.Decoder (.-decoder module)))
    (.clear ^HashMap (.-refs module)) (.clear ^HashMap (.-rows module)))
  (t/release! (:store (:context env))))

(defn seal!
  "Discard decoded import DAGs after retaining names, references and imported axiom tables."
  [env tables]
  (let [seen (HashSet.)]
    (doseq [[name owner] (:owners env) :when (.add seen owner)] (persisted-axioms env tables name)))
  (release-import-arena! env))

(defn expression-names
  ([store root projections?] (expression-names store root projections? nil))
  ([^purelib.artifacts.typed.Store store root projections? literal-owners]
   (let [tasks (ArrayDeque.) seen (HashSet.) named (HashSet.) out (java.util.ArrayList.)]
     (.push tasks root)
     (while (not (.isEmpty tasks))
       (let [id (.pop tasks) n (t/node store id)]
         (when (.add seen (.-equality n))
           (let [tag (.-tag n) ^ints children (.-children n)]
             (cond
               (or (= tag 4) (and (= tag 11) projections?))
               (let [name (t/observe-name store (t/child n 0))]
                 (when (.add named name) (.add out name)))

               (and (= tag 9) literal-owners)
               (doseq [name (nth literal-owners (.-tag (t/node store (t/child n 0))))]
                 (when (.add named name) (.add out name))))
             (case tag
               5 (do (.push tasks (aget children 1)) (.push tasks (aget children 0)))
               6 (do (.push tasks (aget children 2)) (.push tasks (aget children 1)))
               7 (do (.push tasks (aget children 2)) (.push tasks (aget children 1)))
               8 (do (.push tasks (aget children 3)) (.push tasks (aget children 2)) (.push tasks (aget children 1)))
               10 (.push tasks (aget children 1))
               11 (.push tasks (aget children 2))
               nil)))))
     (vec out))))

(defn- declaration-decoder ^purelib.artifacts.typed.Decoder [ref pool]
  (let [^purelib.artifacts.typed.Decoder original (:decoder ref)
        store (t/store pool) decoder (t/decoder (.-parts original) store)
        own (t/observe-name store (t/decode decoder "Name" (first (:base ref))))]
    (b/require! (= own (:key ref)) "declaration changed during dependency projection")
    decoder))

(defn body-constants
  "Read syntactically retained constants in a definition or opaque body."
  [ref pool]
  (when (#{1 3} (:kind ref))
    (let [decoder (declaration-decoder ref pool)]
      (expression-names (.-store decoder) (t/decode decoder "Expr" (nth (:fields ref) 1)) false))))

(defn- expr-names-direct
  "Collect referenced constant, projection, and literal owner names directly from compact Expr bytes."
  [^purelib.artifacts.typed.Decoder decoder ^long root literal-owners]
  (let [^purelib.artifacts.bytes.Parts parts (.-parts decoder)
        ^java.util.ArrayList regions (.-regions parts)
        rcount (.size regions)
        named (HashSet.)
        out (java.util.ArrayList.)]
    (loop [^longs stack (long-array 256)
           sp (int 1)
           ^longs visited (long-array 512)
           vmask (int 511)
           vcount (int 0)
           ^purelib.artifacts.bytes.Region last-r nil
           last-base (long 0)
           last-first (long 0)
           last-end (long 0)
           last-pno (long -1)
           ^java.nio.ByteBuffer last-buf nil]
      (if (zero? sp)
        (vec out)
        (let [sp1 (unchecked-dec-int sp)
              ptr (if (and (zero? sp1) (zero? vcount)) root (aget stack sp1))]
          (b/require! (and (not= ptr 0) (zero? (bit-and ptr 7))) "expected aligned saved object pointer")
          ;; Probe primitive open-addressed long[] visited set (0 = empty sentinel; valid aligned ptr != 0)
          (let [h0 (unchecked-multiply ptr -7046029254386353131)
                slot (loop [idx (unchecked-int (bit-and (unsigned-bit-shift-right h0 32) vmask))]
                       (let [cur (aget visited idx)]
                         (cond
                           (== cur ptr) -1
                           (zero? cur) idx
                           :else (recur (bit-and (unchecked-inc-int idx) vmask)))))]
            (if (neg? slot)
              (recur stack sp1 visited vmask vcount last-r last-base last-first last-end last-pno last-buf)
              (let [vcount1 (unchecked-inc-int vcount)
                    ^longs visited
                    (if (> (unchecked-multiply-int vcount1 10) (unchecked-multiply-int (alength visited) 7))
                      (let [old-cap (alength visited)
                            new-cap (unchecked-multiply-int old-cap 2)
                            new-mask (unchecked-dec-int new-cap)
                            ^longs new-arr (long-array new-cap)]
                        (aset visited slot ptr)
                        (loop [i (int 0)]
                          (when (< i old-cap)
                            (let [v (aget visited i)]
                              (when-not (zero? v)
                                (let [vh (unchecked-multiply v -7046029254386353131)]
                                  (loop [j (unchecked-int (bit-and (unsigned-bit-shift-right vh 32) new-mask))]
                                    (if (zero? (aget new-arr j))
                                      (aset new-arr j v)
                                      (recur (bit-and (unchecked-inc-int j) new-mask)))))))
                            (recur (unchecked-inc-int i))))
                        new-arr)
                      (do (aset visited slot ptr) visited))
                    vmask (unchecked-dec-int (alength visited))
                    ;; Locate region (fast path checks last-r first)
                    off-try (unchecked-subtract ptr last-base)
                    ^purelib.artifacts.bytes.Region r
                    (if (and (some? last-r)
                             (not (neg? (Long/compareUnsigned ptr last-base)))
                             (<= last-first off-try)
                             (<= off-try (- last-end 8)))
                      last-r
                      (loop [i (int 0)]
                        (if (< i rcount)
                          (let [^purelib.artifacts.bytes.Region cand (.get regions i)
                                off (unchecked-subtract ptr (.-base cand))]
                            (if (and (not (neg? (Long/compareUnsigned ptr (.-base cand))))
                                     (<= (.-first-object cand) off)
                                     (<= off (- (.-data-end cand) 8)))
                              cand
                              (recur (unchecked-inc-int i))))
                          (throw (ex-info "unresolved saved object pointer" {:pointer (b/unsigned-text ptr)})))))
                    same-r? (identical? r last-r)
                    r-base (if same-r? last-base (.-base r))
                    r-first (if same-r? last-first (.-first-object r))
                    r-end (if same-r? last-end (.-data-end r))
                    offset (unchecked-subtract ptr r-base)
                    pno (unsigned-bit-shift-right offset 16)
                    at (int (bit-and offset 65535))
                    ^java.nio.ByteBuffer buf (if (and same-r? (== pno last-pno)) last-buf (b/page r pno))
                    ;; Fast inline path when 56-byte max Expr fits inside the current 64 KiB page
                    ^longs stack (if (> (unchecked-add-int sp1 4) (alength stack))
                                   (java.util.Arrays/copyOf stack (unchecked-multiply-int (alength stack) 2))
                                   stack)]
                (if (and (<= (+ at 56) 65536) (<= (+ offset 56) r-end))
                  (let [hdr (.getLong buf at)
                        tag (int (unsigned-bit-shift-right hdr 56))]
                    (case tag
                      0 (do (b/require! (== hdr 0x0001001800000000) "wrong compact constructor shape")
                            (recur stack sp1 visited vmask vcount1 r r-base r-first r-end pno buf))
                      1 (do (b/require! (== hdr 0x0101001800000000) "wrong compact constructor shape")
                            (recur stack sp1 visited vmask vcount1 r r-base r-first r-end pno buf))
                      2 (do (b/require! (== hdr 0x0201001800000000) "wrong compact constructor shape")
                            (recur stack sp1 visited vmask vcount1 r r-base r-first r-end pno buf))
                      3 (do (b/require! (== hdr 0x0301001800000000) "wrong compact constructor shape")
                            (recur stack sp1 visited vmask vcount1 r r-base r-first r-end pno buf))
                      4 (do (b/require! (== hdr 0x0402002000000000) "wrong compact constructor shape")
                            (let [name (imports/decode-name decoder (.getLong buf (unchecked-add-int at 8)))]
                              (when (.add named name) (.add out name)))
                            (recur stack sp1 visited vmask vcount1 r r-base r-first r-end pno buf))
                      5 (do (b/require! (== hdr 0x0502002000000000) "wrong compact constructor shape")
                            (aset stack sp1 (.getLong buf (unchecked-add-int at 16)))
                            (aset stack (unchecked-inc-int sp1) (.getLong buf (unchecked-add-int at 8)))
                            (recur stack (unchecked-add-int sp1 2) visited vmask vcount1 r r-base r-first r-end pno buf))
                      6 (let [extra (bit-and 255 (.get buf (unchecked-add-int at 40)))]
                          (b/require! (== hdr 0x0603003000000000) "wrong compact constructor shape")
                          (b/require! (<= extra 3) "invalid typed scalar discriminator")
                          (aset stack sp1 (.getLong buf (unchecked-add-int at 24)))
                          (aset stack (unchecked-inc-int sp1) (.getLong buf (unchecked-add-int at 16)))
                          (recur stack (unchecked-add-int sp1 2) visited vmask vcount1 r r-base r-first r-end pno buf))
                      7 (let [extra (bit-and 255 (.get buf (unchecked-add-int at 40)))]
                          (b/require! (== hdr 0x0703003000000000) "wrong compact constructor shape")
                          (b/require! (<= extra 3) "invalid typed scalar discriminator")
                          (aset stack sp1 (.getLong buf (unchecked-add-int at 24)))
                          (aset stack (unchecked-inc-int sp1) (.getLong buf (unchecked-add-int at 16)))
                          (recur stack (unchecked-add-int sp1 2) visited vmask vcount1 r r-base r-first r-end pno buf))
                      8 (let [extra (bit-and 255 (.get buf (unchecked-add-int at 48)))]
                          (b/require! (== hdr 0x0804003800000000) "wrong compact constructor shape")
                          (b/require! (or (zero? extra) (= extra 1)) "invalid scalar Bool")
                          (aset stack sp1 (.getLong buf (unchecked-add-int at 32)))
                          (aset stack (unchecked-inc-int sp1) (.getLong buf (unchecked-add-int at 24)))
                          (aset stack (unchecked-add-int sp1 2) (.getLong buf (unchecked-add-int at 16)))
                          (recur stack (unchecked-add-int sp1 3) visited vmask vcount1 r r-base r-first r-end pno buf))
                      9 (do (b/require! (== hdr 0x0901001800000000) "wrong compact constructor shape")
                            (let [lit-ptr (.getLong buf (unchecked-add-int at 8))
                                  [lr loff] (b/locate parts lit-ptr)
                                  ltag (int (b/u8 lr (+ (long loff) 7)))]
                              (b/require! (or (zero? ltag) (= ltag 1)) (str "unrecognized typed constructor: Literal/" ltag))
                              (b/ctor parts lit-ptr ltag 1 0)
                              (when literal-owners
                                (doseq [name (nth literal-owners ltag)]
                                  (when (.add named name) (.add out name)))))
                            (recur stack sp1 visited vmask vcount1 r r-base r-first r-end pno buf))
                      10 (do (b/require! (== hdr 0x0a02002000000000) "wrong compact constructor shape")
                             (aset stack sp1 (.getLong buf (unchecked-add-int at 16)))
                             (recur stack (unchecked-inc-int sp1) visited vmask vcount1 r r-base r-first r-end pno buf))
                      11 (do (b/require! (== hdr 0x0b03002800000000) "wrong compact constructor shape")
                             (let [name (imports/decode-name decoder (.getLong buf (unchecked-add-int at 8)))]
                               (when (.add named name) (.add out name)))
                             (aset stack sp1 (.getLong buf (unchecked-add-int at 24)))
                             (recur stack (unchecked-inc-int sp1) visited vmask vcount1 r r-base r-first r-end pno buf))
                      (throw (ex-info (str "unrecognized typed constructor: Expr/" tag) {}))))
                  ;; Boundary fallback using b/ctor
                  (let [tag (int (b/u8 r (+ offset 7)))
                        next-sp
                        (case tag
                          0 (do (b/ctor parts ptr 0 1 8) sp1)
                          1 (do (b/ctor parts ptr 1 1 8) sp1)
                          2 (do (b/ctor parts ptr 2 1 8) sp1)
                          3 (do (b/ctor parts ptr 3 1 8) sp1)
                          4 (let [[_ _ fields] (b/ctor parts ptr 4 2 8)
                                  name (imports/decode-name decoder (long (nth fields 0)))]
                              (when (.add named name) (.add out name)) sp1)
                          5 (let [[_ _ fields] (b/ctor parts ptr 5 2 8)]
                              (aset stack sp1 (long (nth fields 1)))
                              (aset stack (unchecked-inc-int sp1) (long (nth fields 0)))
                              (unchecked-add-int sp1 2))
                          6 (let [[r2 scalar fields] (b/ctor parts ptr 6 3 9)
                                  extra (int (b/u8 r2 (+ (long scalar) 8)))]
                              (b/require! (<= extra 3) "invalid typed scalar discriminator")
                              (aset stack sp1 (long (nth fields 2)))
                              (aset stack (unchecked-inc-int sp1) (long (nth fields 1)))
                              (unchecked-add-int sp1 2))
                          7 (let [[r2 scalar fields] (b/ctor parts ptr 7 3 9)
                                  extra (int (b/u8 r2 (+ (long scalar) 8)))]
                              (b/require! (<= extra 3) "invalid typed scalar discriminator")
                              (aset stack sp1 (long (nth fields 2)))
                              (aset stack (unchecked-inc-int sp1) (long (nth fields 1)))
                              (unchecked-add-int sp1 2))
                          8 (let [[r2 scalar fields] (b/ctor parts ptr 8 4 9)
                                  extra (int (b/u8 r2 (+ (long scalar) 8)))]
                              (b/require! (or (zero? extra) (= extra 1)) "invalid scalar Bool")
                              (aset stack sp1 (long (nth fields 3)))
                              (aset stack (unchecked-inc-int sp1) (long (nth fields 2)))
                              (aset stack (unchecked-add-int sp1 2) (long (nth fields 1)))
                              (unchecked-add-int sp1 3))
                          9 (let [[_ _ fields] (b/ctor parts ptr 9 1 8)
                                  lit-ptr (long (nth fields 0))
                                  [lr loff] (b/locate parts lit-ptr)
                                  ltag (int (b/u8 lr (+ (long loff) 7)))]
                              (b/require! (or (zero? ltag) (= ltag 1)) (str "unrecognized typed constructor: Literal/" ltag))
                              (b/ctor parts lit-ptr ltag 1 0)
                              (when literal-owners
                                (doseq [name (nth literal-owners ltag)]
                                  (when (.add named name) (.add out name))))
                              sp1)
                          10 (let [[_ _ fields] (b/ctor parts ptr 10 2 8)]
                               (aset stack sp1 (long (nth fields 1)))
                               (unchecked-inc-int sp1))
                          11 (let [[_ _ fields] (b/ctor parts ptr 11 3 8)
                                   name (imports/decode-name decoder (long (nth fields 0)))]
                               (when (.add named name) (.add out name))
                               (aset stack sp1 (long (nth fields 2)))
                               (unchecked-inc-int sp1))
                          (throw (ex-info (str "unrecognized typed constructor: Expr/" tag) {})))]
                    (recur stack next-sp visited vmask vcount1 r r-base r-first r-end pno buf)))))))))))

(defn- list-names-direct
  "Decode a compact List:Name directly without populating a typed Store."
  [^purelib.artifacts.typed.Decoder decoder ^long root]
  (let [^purelib.artifacts.bytes.Parts parts (.-parts decoder)
        seen (HashSet.)
        out (java.util.ArrayList.)]
    (loop [ptr root]
      (when (not= ptr 1)
        (b/require! (.add seen (Long/valueOf ptr)) "cyclic compact List:Name")
        (let [[_ _ fields] (b/ctor parts ptr 1 2 0)]
          (.add out (imports/decode-name decoder (long (nth fields 0))))
          (recur (long (nth fields 1))))))
    (vec out)))

(defn- recursor-rules-direct
  "Collect constructor and RHS Expr dependencies from a compact List:RecursorRule directly."
  [^purelib.artifacts.typed.Decoder decoder ^long root literal-owners]
  (let [^purelib.artifacts.bytes.Parts parts (.-parts decoder)
        seen (HashSet.)
        out (java.util.ArrayList.)]
    (loop [ptr root]
      (when (not= ptr 1)
        (b/require! (.add seen (Long/valueOf ptr)) "cyclic compact List:RecursorRule")
        (let [[_ _ fields] (b/ctor parts ptr 1 2 0)
              [_ _ rfields] (b/ctor parts (long (nth fields 0)) 0 3 0)]
          (.add out (imports/decode-name decoder (long (nth rfields 0))))
          (doseq [dep (expr-names-direct decoder (long (nth rfields 2)) literal-owners)]
            (.add out dep))
          (recur (long (nth fields 1))))))
    (vec out)))

(defn logical-dependency-reader
  "Read original logical dependencies, including literal and projection owners and recursor rules."
  [pool]
  (let [literal-owners (mapv #(mapv (fn [name] (names/query pool (names/parse name))) %)
                             [["Nat"] ["String" "Char.ofNat" "String.ofList"]])
        shared? (identical? pool names/shared-pool)
        verified (HashSet.)
        mod-caches (HashMap.)]
    (fn [ref]
      (let [^purelib.artifacts.imports.Module module (:module ref)
            _ (when (and module (.add verified module))
                (imports/verify-module-regions! module))
            ^ConcurrentHashMap mod-cache
            (when (and shared? module)
              (or (.get mod-caches module)
                  (when-let [ck (imports/module-cache-key module :lde)]
                    (let [m (or (.get shared-logical-deps-cache ck)
                                (let [fresh (ConcurrentHashMap.)]
                                  (if (< (.size shared-logical-deps-cache) 65536)
                                    (or (.putIfAbsent shared-logical-deps-cache ck fresh) fresh)
                                    fresh)))]
                      (.put mod-caches module m)
                      m))))
            ptr (:pointer ref)]
        (or (when mod-cache (.get mod-cache ptr))
            (let [^purelib.artifacts.typed.Decoder original (:decoder ref)
                  same-pool? (identical? pool (.-names ^purelib.artifacts.typed.Store (.-store original)))
                  fields (:fields ref)
                  deps
                  (if same-pool?
                    (let [own (imports/decode-name original (long (first (:base ref))))]
                      (b/require! (= own (:key ref)) "declaration changed during dependency projection")
                      (into (expr-names-direct original (long (nth (:base ref) 2)) literal-owners)
                            (case (int (:kind ref))
                              (1 2 3) (expr-names-direct original (long (nth fields 1)) literal-owners)
                              5 (into (list-names-direct original (long (nth fields 3)))
                                      (list-names-direct original (long (nth fields 4))))
                              6 [(imports/decode-name original (long (nth fields 1)))]
                              7 (into (list-names-direct original (long (nth fields 1)))
                                      (recursor-rules-direct original (long (nth fields 6)) literal-owners))
                              [])))
                    (let [decoder (declaration-decoder ref pool) store (.-store decoder)
                          expr-names #(expression-names store % true literal-owners)
                          named #(t/observe-name store (t/decode decoder "Name" %))
                          list-names #(mapv (fn [id] (t/observe-name store id))
                                            (t/list-items store (t/decode decoder "List:Name" %)))
                          type (t/decode decoder "Expr" (nth (:base ref) 2))]
                      (into (expr-names type)
                            (case (int (:kind ref))
                              (1 2 3) (expr-names (t/decode decoder "Expr" (nth fields 1)))
                              5 (into (list-names (nth fields 3)) (list-names (nth fields 4)))
                              6 [(named (nth fields 1))]
                              7 (into (list-names (nth fields 1))
                                      (mapcat (fn [id]
                                                (let [rule (t/node store id)]
                                                  (cons (t/observe-name store (t/child rule 0))
                                                        (expr-names (t/child rule 2))))))
                                      (t/list-items store (t/decode decoder "List:RecursorRule" (nth fields 6))))
                              []))))]
              (when mod-cache (.putIfAbsent mod-cache ptr deps))
              deps))))))

(defn project
  "Decode one original declaration locally and derive ordered edges and the distinct used view."
  [ref pool used?]
  (let [decoder (declaration-decoder ref pool) store (.-store decoder)
        type (when (or used? (not= 4 (:kind ref))) (t/decode decoder "Expr" (nth (:base ref) 2)))
        body (when (#{1 2 3} (:kind ref)) (t/decode decoder "Expr" (nth (:fields ref) 1)))
        type-names (if type (expression-names store type false) [])
        body-names (if body (expression-names store body false) [])
        constructors (when (= 5 (:kind ref))
                       (mapv #(t/observe-name store %) (t/list-items store (t/decode decoder "List:Name" (nth (:fields ref) 4)))))
        deps (into (into (if (= 4 (:kind ref)) [] type-names) body-names) constructors)
        used (when used? (into (set (concat type-names body-names))
                               (cond body [] (= 5 (:kind ref)) constructors
                                     (= 7 (:kind ref)) (map #(t/observe-name store %) (t/list-items store (t/decode decoder "List:Name" (nth (:fields ref) 1))))
                                     (= 6 (:kind ref)) [(:key ref)] :else [])))]
    {:dependencies deps :used used}))
