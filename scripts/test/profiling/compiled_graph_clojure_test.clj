(ns compiled-graph-clojure-test
  (:require [clojure.data.json :as json]
            [clojure.test :refer [deftest is run-tests]])
  (:import [java.nio.file Files]
           [java.nio.file.attribute FileAttribute]
           [java.security MessageDigest]
           [java.util HexFormat Random]))

(require '[purelib.compiled-graph :as graph])

(defn row [name deps axiom]
  {"name" name "owner" "Fixture" "dependencies" deps "atomic" []
   "expression_estimate" 0 "axiom" axiom})

(defn with-graph [rows roots operation]
  (let [path (Files/createTempFile "compiled-graph-test-" ".jsonl" (make-array FileAttribute 0))
        owners (into {} (map (juxt #(get % "name") #(get % "owner")) rows))
        header {"schema" 1 "roots" (mapv #(hash-map "name" % "module" (get owners %)) roots)
                "runtime_auxiliaries" []}]
    (try
      (spit (.toFile path) (str (json/write-str header) "\n"
                                (apply str (map #(str (json/write-str %) "\n") rows))))
      (operation (str path))
      (finally (Files/deleteIfExists path)))))

(defn closure [rows root]
  (let [nodes (into {} (map (juxt #(get % "name") identity) rows))]
    (loop [pending [root] seen #{} axioms #{}]
      (if (empty? pending) axioms
        (let [name (peek pending) pending (pop pending)]
          (if (seen name) (recur pending seen axioms)
            (let [node (get nodes name)]
              (recur (into pending (get node "dependencies")) (conj seen name)
                     (if (get node "axiom") (conj axioms name) axioms)))))))))

(deftest cycles-shared-tail-and-exact-readback
  (let [rows [(row "Root" ["A" "B" "B"] false)
              (row "A" ["Tail"] false) (row "B" ["Tail"] false)
              (row "Tail" ["Root" "Axiom"] false) (row "Axiom" ["Axiom"] true)]
        roots (mapv #(get % "name") rows)]
    (with-graph rows roots
      (fn [input]
        (doseq [workers [1 5]]
          (let [[result graph] (graph/execute input workers 3)]
            (is (= roots (:roots result)))
            (is (= (mapv #(closure rows %) roots) (mapv set (:axioms result))))
            (is (= 8 (:edge_count result)))
            (is (= 1 (:axiom_count result)))
            (is (<= 0 (:readback_seconds result) (:build_seconds result)))
            (is (= "reverse-reachability-long-masks" (:strategy result)))
            (is (= (:graph_sha256 result) (graph/graph-fingerprint graph)))
            (is (= (.formatHex (HexFormat/of)
                              (.digest (MessageDigest/getInstance "SHA-256")
                                       (Files/readAllBytes (.toPath (java.io.File. input)))))
                   (:input_sha256 result)))))))))

(deftest more-than-sixty-three-axioms
  (let [axioms (mapv #(str "Axiom." %) (range 70))
        rows (into [(row "Root" axioms false)] (map #(row % [] true) axioms))]
    (with-graph rows ["Root" "Axiom.64"]
      (fn [input]
        (let [[result _] (graph/execute input 5 2)]
          (is (= [ (set axioms) #{"Axiom.64"}] (mapv set (:axioms result))))
          (is (= "reverse-reachability-bitsets" (:strategy result))))))))

(deftest no-axioms-and-forward-names
  (with-graph [(row "Root" ["B"] false) (row "B" ["Root"] false)] ["Root" "B"]
    (fn [input]
      (let [[result _] (graph/execute input 1 1)]
        (is (= [[] []] (:axioms result)))
        (is (= 0 (:axiom_count result)))))))

(deftest malformed-graphs-rejected
  (doseq [[rows roots]
          [[[(row "Root" ["Missing"] false)] ["Root"]]
           [[(row "Root" [] false) (row "Root" [] false)] ["Root"]]
           [[(row "Root" [] false)] ["Root" "Root"]]
           [[(assoc (row "Root" [] false) "axiom" 1)] ["Root"]]
           [[(row "Root" [] false)] ["Missing"]]]]
    (with-graph rows roots
      (fn [input] (is (thrown? clojure.lang.ExceptionInfo (graph/read-graph input))))))
  (is (thrown? clojure.lang.ExceptionInfo (graph/parse-json "{\"name\":\"a\",\"name\":\"b\"}")))
  (is (= {"name" "a"} (graph/parse-json " {\"name\":\"a\"} \t\r\n")))
  (doseq [text ["{} {}" "[] nope" "null false" "true\u00a0"]]
    (is (thrown? clojure.lang.ExceptionInfo (graph/parse-json text)))))

(deftest metadata-and-edge-occurrences-remain-distinct
  (let [base [(row "Root" ["A"] false) (row "A" [] true)]]
    (with-graph base ["Root"]
      (fn [input]
        (let [[before _] (graph/execute input 1 1)]
          (with-graph [(row "Root" ["A" "A"] false) (row "A" [] true)] ["Root"]
            (fn [other]
              (let [[after _] (graph/execute other 1 1)]
                (is (= (:axioms before) (:axioms after)))
                (is (not= (:graph_sha256 before) (:graph_sha256 after)))))))))))

(deftest deterministic-random-graphs-agree-with-independent-dfs
  (let [random (Random. 1729)]
    (dotimes [_ 30]
      (let [names (mapv #(str "N." %) (range 20))
            rows (mapv (fn [name]
                         (let [deps (mapv (fn [_] (nth names (.nextInt random 20)))
                                          (range (.nextInt random 5)))]
                           (row name deps (zero? (.nextInt random 5))))) names)]
        (with-graph rows names
          (fn [input]
            (let [[result _] (graph/execute input 1 1)]
              (is (= (mapv #(closure rows %) names) (mapv set (:axioms result)))))))))))

(when-not (some-> (resolve (quote purelib.testing/*in-process*)) deref)
  (let [result (run-tests)]
    (when (pos? (+ (:fail result) (:error result))) (System/exit 1))))
