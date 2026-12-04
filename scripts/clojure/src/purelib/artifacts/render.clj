(ns purelib.artifacts.render
  "Exact original Repr observers over the shared pinned typed arena."
  (:require [purelib.artifacts.format :as f] [purelib.artifacts.names :as names]
            [purelib.artifacts.typed :as t])
  (:import [java.util HashMap]))

(set! *warn-on-reflection* true)

(def max-prec 1024)
(def binders ["Lean.BinderInfo.default" "Lean.BinderInfo.implicit" "Lean.BinderInfo.strictImplicit" "Lean.BinderInfo.instImplicit"])
(def safety ["Lean.DefinitionSafety.unsafe" "Lean.DefinitionSafety.safe" "Lean.DefinitionSafety.partial"])
(defn renderer [store] {:store store :cache (HashMap.)})
(defn derived [name args prec]
  (let [body (reduce #(f/append (f/append %1 f/line) %2) (f/text name) args)
        body [:group [:nest (if (>= prec max-prec) 1 2) body] false]]
    (if (>= prec max-prec) (f/bracket "(" body ")") body)))
(defn name-string [store id] (names/render (t/observe-name store id)))

(defn dependencies [store id _prec]
  (let [^purelib.artifacts.typed.Node node (t/node store id) kind (.-kind node) tag (.-tag node) c (vec (.-children node))]
    (cond
      (#{"Nat" "String" "Bool" "Int" "Substring"} kind) []
      (= kind "Name") (if (and (pos? tag) (or (= tag 2) (some #(= 2 (first %)) (names/parts (t/observe-name store (first c))))))
                        [[(first c) max-prec] [(second c) 0]] [])
      (.startsWith ^String kind "List:") (mapv #(vector % 0) (t/list-items store id))
      (or (.startsWith ^String kind "Array:") (= kind "Pair:Name:DataValue")) (mapv #(vector % 0) c)
      (= kind "KVMap") [[(first c) 0]]
      (= kind "SourceInfo") (if (zero? tag) [[(first c) max-prec] [(nth c 2) max-prec]] [])
      :else (mapv #(vector % max-prec) c))))

(defn build [renderer id prec]
  (let [store (:store renderer) ^HashMap cache (:cache renderer) ^purelib.artifacts.typed.Node node (t/node store id)
        kind (.-kind node) tag (.-tag node) c (vec (.-children node)) atom (.-atom node)
        get (fn ([id] (.get cache [id max-prec])) ([id p] (.get cache [id p])))
        scalar #(t/scalar-byte node %) pos (fn [i] (f/text (str "{ byteIdx := " (.-atom (t/node store i)) " }")))
        args #(mapv get c)]
    (cond
      (= kind "Nat") (f/text (str atom))
      (= kind "String") (f/text (f/quote-string atom))
      (= kind "Bool") (f/text (if atom "true" "false"))
      (= kind "Int") (let [body (f/text (str atom))] (if (and (neg? atom) (>= prec max-prec)) (f/bracket "(" body ")") body))
      (= kind "Name")
      (cond (zero? tag) (f/text "Lean.Name.anonymous")
            (and (= tag 1) (not-any? #(= 2 (first %)) (names/parts (t/observe-name store (first c)))))
            (f/text (str "`" (name-string store id)))
            :else (let [body (f/append (f/append (f/append (f/text (if (= tag 2) "Lean.Name.mkNum " "Lean.Name.mkStr "))
                                                                         (get (first c))) (f/text " ")) (get (second c) 0))]
                    (if (>= prec max-prec) (f/bracket "(" body ")") body)))
      (.startsWith ^String kind "List:")
      (let [items (t/list-items store id)]
        (if (empty? items) (f/text "[]")
          (f/bracket "[" (f/join (map #(get % 0) items) (f/append (f/text ",") f/line)) "]"
                     (contains? #{"Bool" "Nat" "Int" "String"} (.substring ^String kind 5)))))
      (.startsWith ^String kind "Array:")
      (if (empty? c) (f/text "#[]") (f/bracket "#[" (f/join (map #(get % 0) c) (f/append (f/text ",") f/line)) "]" true))
      (= kind "Pair:Name:DataValue") (f/bracket "(" (f/join (map #(get % 0) c) (f/append (f/text ",") f/line)) ")")
      (= kind "KVMap") (f/bracket "{ " (f/append (f/text "entries := ") [:group [:nest 11 (get (first c) 0)] false]) " }")
      (= kind "Substring") (f/text (str (f/quote-string (apply t/substring-equality (map #(.-atom (t/node store %)) c))) ".toRawSubstring"))
      (= kind "Expr")
      (derived (nth ["Lean.Expr.bvar" "Lean.Expr.fvar" "Lean.Expr.mvar" "Lean.Expr.sort" "Lean.Expr.const" "Lean.Expr.app"
                     "Lean.Expr.lam" "Lean.Expr.forallE" "Lean.Expr.letE" "Lean.Expr.lit" "Lean.Expr.mdata" "Lean.Expr.proj"] tag)
               (cond-> (args) (#{6 7} tag) (conj (derived (nth binders (scalar 8)) [] max-prec))
                       (= tag 8) (conj (f/text (if (zero? (scalar 8)) "false" "true")))) prec)
      (= kind "Level") (derived (nth ["Lean.Level.zero" "Lean.Level.succ" "Lean.Level.max" "Lean.Level.imax" "Lean.Level.param" "Lean.Level.mvar"] tag) (args) prec)
      (= kind "Literal") (derived (nth ["Lean.Literal.natVal" "Lean.Literal.strVal"] tag) (args) prec)
      (= kind "DataValue") (derived (nth ["Lean.DataValue.ofString" "Lean.DataValue.ofBool" "Lean.DataValue.ofName" "Lean.DataValue.ofNat" "Lean.DataValue.ofInt" "Lean.DataValue.ofSyntax"] tag)
                                    (if (= tag 1) [(f/text (if (zero? (scalar 0)) "false" "true"))] (args)) prec)
      (= kind "Syntax") (derived (nth ["Lean.Syntax.missing" "Lean.Syntax.node" "Lean.Syntax.atom" "Lean.Syntax.ident"] tag) (args) prec)
      (= kind "Preresolved") (derived (nth ["Lean.Syntax.Preresolved.namespace" "Lean.Syntax.Preresolved.decl"] tag) (args) prec)
      (= kind "SourceInfo")
      (derived (nth ["Lean.SourceInfo.original" "Lean.SourceInfo.synthetic" "Lean.SourceInfo.none"] tag)
               (case tag 0 [(get (nth c 0)) (pos (nth c 1)) (get (nth c 2)) (pos (nth c 3))]
                         1 [(pos (nth c 0)) (pos (nth c 1)) (f/text (if (zero? (scalar 0)) "false" "true"))] []) prec)
      :else (throw (ex-info (str "no original Repr contract for " kind) {})))))

(defn format-node
  ([renderer id] (format-node renderer id 0))
  ([renderer id prec]
   (let [^HashMap cache (:cache renderer)]
     (loop [tasks [[id prec false]]]
       (when (seq tasks)
         (let [[i p finish?] (peek tasks) tasks (pop tasks)]
           (cond (.containsKey cache [i p]) (recur tasks)
                 finish? (do (.put cache [i p] (build renderer i p)) (recur tasks))
                 :else (recur (into (conj tasks [i p true])
                                    (map (fn [[j q]] [j q false]) (reverse (dependencies (:store renderer) i p)))))))))
     (.get cache [id prec]))))
(defn repr
  ([renderer id] (f/pretty (format-node renderer id)))
  ([renderer id options] (f/pretty (format-node renderer id) options)))
