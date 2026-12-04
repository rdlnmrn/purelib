(ns purelib.artifacts.declaration-graph
  "Complete raw declaration closures, atomic groups and shared-expression estimates."
  (:require [clojure.data.json :as json]
            [purelib.artifacts.bytes :as b] [purelib.artifacts.names :as names]
            [purelib.artifacts.typed :as t] [purelib.artifacts.imports :as imports]
            [purelib.artifacts.observations :as obs] [purelib.artifacts.contracts :as contracts]
            [purelib.artifacts.query :as query] [purelib.compiled-graph :as output])
  (:import [java.util ArrayList HashMap HashSet LinkedHashMap]))

(set! *warn-on-reflection* true)

(defn list-names [ref pointer]
  (let [decoder (:decoder ref) store (contracts/store ref)]
    (mapv #(t/observe-name store %) (t/list-items store (t/decode decoder "List:Name" pointer)))))

(defn recursors [env]
  (reduce (fn [result ref]
            (if (= 7 (:kind ref))
              (reduce #(update %1 %2 (fnil conj #{}) (:key ref)) result (list-names ref (nth (:fields ref) 1))) result))
          {} (.values ^LinkedHashMap (:by-name env))))

(defn roots [env modules]
  (let [metadata (obs/root-metadata env) ^LinkedHashMap declarations (:by-name env)]
    (reduce (fn [result module]
              (let [inventory (obs/inventory env module)
                    roots (obs/mathematical-roots env metadata module inventory)
                    selected? (set roots)
                    auxiliary? (fn [name]
                                 (let [ref (.get declarations name)]
                                   (and (not (selected? name)) (= 1 (:kind ref)) (= 2 (first (:scalar ref)))
                                        (.endsWith ^String (names/render name) "._unsafe_rec"))))]
                (-> result
                    (update :roots into (map #(vector module %) roots))
                    (update :aux into (comp (filter auxiliary?) (map #(vector module %)))
                            (distinct inventory)))))
            {:roots [] :aux []} modules)))

(defn alpha-index
  "Keep the original estimate's binder-name and cached-scalar equivalence."
  [store roots]
  (let [^ints memo (int-array (.size ^ArrayList (.-nodes ^purelib.artifacts.typed.Store store))) ids (HashMap.)]
    (java.util.Arrays/fill memo (int -1))
    (doseq [root roots]
      (loop [tasks [[root false]]]
        (when (seq tasks)
          (let [[id finish?] (peek tasks) tasks (pop tasks) node (t/node store id)
                children (vec (.-children node)) tag (.-tag node)]
            (cond (not= -1 (aget memo (int id))) (recur tasks)
                  (not finish?) (recur (into (conj tasks [id true])
                                            (keep (fn [child] (when (= "Expr" (.-kind (t/node store child))) [child false])) (rseq children))))
                  :else
                  (let [observed (mapv (fn [child]
                                         (let [child-node (t/node store child)]
                                           (if (= "Expr" (.-kind child-node)) [:expr (aget memo (int child))]
                                             [:raw (.-equality child-node)]))) children)
                        key [tag (if (#{6 7 8} tag) (subvec observed 1) observed)
                             (bit-and (.-scalar node) 0xffffffff) (when (= tag 8) (.-extra node))]
                        identity (if-some [identity (.get ids key)] identity
                                     (let [identity (.size ids)] (.put ids key identity) identity))]
                    (aset-int memo (int id) (int identity)) (recur tasks)))))))
    memo))

(defn graph-node [env recs name]
  (let [original (.get ^LinkedHashMap (:by-name env) name)
        _ (b/require! original (str "nanoda graph: unresolved declaration " (names/render name)))
        _ (b/require! (not (obs/unsafe? original)) (str "nanoda graph: unsafe dependency " (names/render name)))
        ref (query/local-reference env original) store (contracts/store ref) decoder (:decoder ref) fields (:fields ref)
        pool (.-names ^purelib.artifacts.typed.Store store) named #(names/query pool (names/parse %))
        group (case (int (:kind ref))
                5 (let [inds (list-names ref (nth fields 3))]
                    (into (into inds (mapcat (fn [name]
                                              (let [ref (query/local-reference env (.get ^LinkedHashMap (:by-name env) name))]
                                                (list-names ref (nth (:fields ref) 4)))) inds))
                          (sort names/quick-compare (get recs name))))
                6 [(t/observe-name store (t/decode decoder "Name" (nth fields 1)))]
                7 (list-names ref (nth fields 1))
                4 (mapv named ["Quot" "Quot.mk" "Quot.lift" "Quot.ind"]) [])
        rules (when (= 7 (:kind ref)) (t/list-items store (t/decode decoder "List:RecursorRule" (nth fields 6))))
        exprs (into (cond-> [(imports/type-id ref)] (#{1 2 3} (:kind ref)) (conj (contracts/body-id ref)))
                    (map #(t/child (t/node store %) 2) rules))
        alpha (alpha-index store exprs) dependencies (HashSet. ^java.util.Collection group) counter (volatile! 0)]
    (when (= 4 (:kind ref)) (.add dependencies (named "Eq")))
    (doseq [root exprs]
      (loop [tasks [root] seen #{}]
        (when (seq tasks)
          (let [id (peek tasks) tasks (pop tasks) identity (aget ^ints alpha (int id)) node (t/node store id) tag (.-tag node)]
            (if (contains? seen identity) (recur tasks seen)
              (do (vswap! counter inc)
                  (when (and (= 4 tag) (not= 4 (:kind ref))) (.add dependencies (t/observe-name store (t/child node 0))))
                  (when (= 9 tag)
                    (let [literal (t/node store (t/child node 0))]
                      (doseq [text (if (zero? (.-tag literal)) ["Nat"] ["Char.ofNat" "String.ofList"])
                              :let [key (named text)] :when (.containsKey ^LinkedHashMap (:by-name env) key)]
                        (.add dependencies key))))
                  (recur (into tasks (rseq (query/expression-children node))) (conj seen identity))))))))
    (let [ordered (vec (sort names/quick-compare dependencies))]
      [{:name (names/render name) :owner (.get ^HashMap (:owners env) name) :dependencies (mapv names/render ordered)
        :atomic (mapv names/render group) :expression_estimate @counter} ordered])))

(defn execute
  ([request] (execute request nil))
  ([request retained-context]
  (let [modules (get request "modules")
        _ (b/require! (and (vector? modules) (seq modules)) "empty declaration graph request")
        context (or retained-context (imports/context (get request "search")))
        _ (b/require! (= (mapv str (:search context)) (mapv #(str (b/path %)) (get request "search"))) "declaration graph context has a different search path")
        env (imports/environment context modules true)
        selected (roots env modules) recs (recursors env) _ (obs/release-import-arena! env)
        seen (HashSet.)
        pairs (fn [rows]
                (mapv (fn [[module name]]
                        {:scanned_module module :owner (.get ^HashMap (:owners env) name)
                         :name (names/render name)})
                      rows))]
    (letfn [(rows [queue]
              (lazy-seq
                (loop [queue queue]
                  (when (seq queue)
                    (let [name (peek queue) queue (pop queue)]
                      (if-not (.add seen name) (recur queue)
                        (let [[row dependencies] (graph-node env recs name)]
                          (cons (contracts/compress row) (rows (into queue (remove #(.contains seen %) dependencies)))))))))))]
      (output/write-lines! (get request "output")
                          (cons (contracts/compress {:schema 1 :roots (pairs (:roots selected)) :runtime_auxiliaries (pairs (:aux selected))})
                                (rows (into clojure.lang.PersistentQueue/EMPTY (map second (:roots selected)))))))
    (imports/verify! context)
    {:schema "purelib-declaration-graph-v1" :roots (count (:roots selected)) :declarations (.size seen)})))

(defn -main [& arguments]
  (try
    (b/require! (= 2 (count arguments)) "expected declaration graph request and response paths")
    (let [request (json/read-str (slurp (first arguments)))]
      (output/write-result (second arguments)
        (if (get request "metadata")
          (do (output/write-lines! (get request "output")
                                   [(contracts/compress {:meta {:exporter {:name "lean4export" :version "3.1.0"}
                                                               :format {:version "3.1.0"}
                                                               :lean {:version b/version :githash b/revision}}})])
              {:schema "purelib-declaration-graph-v1" :roots 0 :declarations 0})
          (execute request))))
    (catch Throwable error (binding [*out* *err*] (println (.getMessage error))) (System/exit 1))))
