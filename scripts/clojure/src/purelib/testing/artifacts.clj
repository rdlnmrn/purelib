(ns purelib.testing.artifacts
  "Finite binary inputs for current metadata readers; no artifact verdict is trusted."
  (:require [clojure.string :as str] [purelib.kernel.writer :as w]
            [purelib.artifacts.names :as names]
            [purelib.testing :as t])
  (:import [java.nio.file Files Path]))

(set! *warn-on-reflection* true)

(def header
  (let [out (byte-array 80)]
    (doseq [[at text] [[0 "olean\u0002\u0001"] [7 "4.32.2"] [40 "f3b06c705e6c85f5314019d5d3baab0fec5b580c"]]]
      (let [data (.getBytes ^String text java.nio.charset.StandardCharsets/UTF_8)]
        (System/arraycopy data 0 out at (alength data)))) out))
(defn words [& values]
  (let [out (w/little-buffer (* 8 (count values)))]
    (doseq [value values] (.putLong out (unchecked-long value))) (.array out)))
(defn bytes-value [& values] (byte-array (map unchecked-byte values)))
(defn artifacts
  "Return a fixture writer with distinct module address ranges."
  [^Path directory]
  (let [ordinal (volatile! 0) pool (names/pool)]
    (fn write-module
      ([module declarations] (write-module module declarations {}))
      ([module declarations {:keys [imports meta csimp cached namespaces] :or {imports [] meta [] csimp [] cached [] namespaces []}}]
       (let [writer (w/writer header (* 65536 (vswap! ordinal inc)))
             name #(w/name! writer (names/parse %))
             expression (fn [target {:keys [cache metadata binder-info nondep] :or {cache 0}}]
                          (let [sort-expr (w/ctor! writer 3 [1] (words 0))
                                body (if target (w/ctor! writer 4 [(name target) 1] (words cache))
                                         (w/ctor! writer 3 [1] (words cache)))
                                fields #(byte-array (concat (words 0) (bytes-value %)))]
                            (cond
                              (some? binder-info)
                              (w/ctor! writer 6 [(name "binder") sort-expr body] (fields binder-info))
                              (some? nondep)
                              (w/ctor! writer 8 [(name "binder") sort-expr sort-expr body] (fields nondep))
                              metadata
                              (let [value (w/ctor! writer 0 [(w/string! writer metadata)])
                                    entry (w/ctor! writer 0 [(name "fixture.metadata") value])]
                                (w/ctor! writer 10 [(w/list! writer [entry]) body] (words 0)))
                              :else body)))
             entries (mapv (fn [[text kind safety target options]]
                             (let [own (name text) base (w/ctor! writer 0 [own 1 (w/ctor! writer 3 [1] (words 0))])
                                   value (w/ctor! writer 0 (if (zero? kind) [base] [base (expression target options) 1 (w/list! writer [own])])
                                                  (bytes-value safety))]
                               [own (w/ctor! writer kind [value])])) declarations)
             extension (fn [tag values] (w/ctor! writer 0 [(name tag) (w/array! writer values)]))
             extensions [(extension "_private.Lean.Compiler.MetaAttr.0.Lean.metaExt" (mapv name meta))
                         (extension "_private.Lean.Namespace.0.Lean.namespacesExt" (mapv name namespaces))
                         (extension "Lean.Compiler.CSimp.ext"
                           (mapv #(w/ctor! writer 0 [(w/ctor! writer 0 [(name "source") (name "target") (name %)])]) csimp))
                         (extension "_private.Lean.Util.CollectAxioms.0.Lean.exportedAxiomsExt"
                           (mapv (fn [[n axes]] (w/ctor! writer 0 [(name n) (w/array! writer (mapv name axes))]))
                             (sort (fn [[a _] [c _]] (names/quick-compare (names/query pool (names/parse a)) (names/query pool (names/parse c)))) cached)))]
             root (w/ctor! writer 0 [(w/array! writer (mapv #(w/ctor! writer 0 [(name %)] (bytes-value 0 1 0)) imports))
                                    (w/array! writer (mapv first entries)) (w/array! writer (mapv second entries))
                                    (w/array! writer []) (w/array! writer extensions)] (bytes-value 0))
             path (.resolve directory (str (str/replace module "." "/") ".olean"))]
         (Files/createDirectories (.getParent path) (make-array java.nio.file.attribute.FileAttribute 0))
         (w/write! writer path root) path)))))

(defn- mpz! [writer value]
  (let [magnitude (.abs (.toBigInteger (bigint value))) limbs (quot (+ (.bitLength magnitude) 63) 64)
        raw (.toByteArray magnitude) out (w/little-buffer (+ 24 (* 8 limbs)))]
    (.putInt out 0) (.putShort out (unchecked-short (+ 24 (* 8 limbs))))
    (.put out (byte 0)) (.put out (unchecked-byte 250))
    (.putInt out limbs) (.putInt out (if (neg? value) (- limbs) limbs))
    (.putLong out (+ (:base writer) (w/position (:storage writer)) 24))
    (dotimes [i (* 8 limbs)] (.put out (if (< i (alength raw)) (aget raw (- (alength raw) i 1)) (byte 0))))
    (w/add! writer (.array out))))

(defn fixtures
  "Construct bounded binary reader controls, including intentionally malformed packets."
  [^Path directory]
  (let [writer (w/writer header 65536) name (w/name! writer (names/parse "Root.x"))
        changed (w/ctor! writer 1 [1 (w/string! writer "Root")] (words 73))
        values {"directory" (str directory)
                "name-a" ["Name" name]
                "name-b" ["Name" (w/ctor! writer 1 [changed (w/string! writer "x")]
                                           (words (reduce (fn [h [tag atom]] (names/extend-hash h tag atom)) 1723 (names/parse "Root.x"))))]
                "expr-a" ["Expr" (w/ctor! writer 0 [1] (words 17))]
                "expr-b" ["Expr" (w/ctor! writer 0 [1] (words (bit-or 17 (bit-shift-left 1 47))))]
                "expr-c" ["Expr" (w/ctor! writer 0 [1] (words 18))]}
        text (w/string! writer "😀abc") info (w/ctor! writer 1 [1 1] (bytes-value 0))
        big (+ (bigint (.shiftLeft java.math.BigInteger/ONE 128)) 17)
        values (assoc values
                 "substring-a" ["Substring" (w/ctor! writer 0 [text 3 15])]
                 "substring-b" ["Substring" (w/ctor! writer 0 [text 1 1])]
                 "syntax-a" ["Syntax" (w/ctor! writer 2 [5 text])]
                 "syntax-b" ["Syntax" (w/ctor! writer 2 [info text])]
                 "big-nat" (str big) "nat" ["Nat" (mpz! writer big)] "negative-int" ["Int" (mpz! writer -19)]
                 "cycle" ["Name" (w/ctor! writer 1 [(+ (:base writer) (w/position (:storage writer))) text] (words 0))]
                 "bad-bool" ["Bool" 7] "bad-tag" ["Expr" (w/ctor! writer 12 [])]
                 "bad-utf8" ["String" (w/add! writer (byte-array (concat (words 0xf900000100000000 2 2 1) (bytes-value 255 0))))]
                 "deep-packet" ["Raw" (nth (iterate #(w/ctor! writer 0 [%]) 1) 3000)]
                 "runtime-packet" ["Raw" (w/add! writer (bytes-value 0 0 0 0 0 0 0 248))])
        examples @(load-file "scripts/test/lean_module_data/name_examples.clj")
        pages (byte-array (map #(unchecked-byte (mod % 251)) (range (* 4 65536))))
        ordinal (volatile! 10)]
    (w/write! writer (.resolve directory "typed.bin") name)
    (System/arraycopy header 0 pages 0 80)
    (System/arraycopy (words 65536 65632) 0 pages 80 16)
    (doseq [stem ["pages" "replace" "replacement" "truncate" "remove"]] (t/put! directory (str stem ".bin") pages))
    (doseq [[stem at] [["bad-version" 7] ["bad-pin" 40]]]
      (let [bad (aclone pages)] (aset-byte bad at (unchecked-byte (bit-xor 1 (aget bad at)))) (t/put! directory (str stem ".bin") bad)))
    (t/put! directory "short.bin" header)
    (doseq [^String prefix ["first/Root" "second/Root"]] (Files/createDirectories (.resolve directory prefix) (make-array java.nio.file.attribute.FileAttribute 0)))
    (t/put! directory "second/Root/Child.olean" pages)
    (letfn [(module! [module {:keys [imports modern unsafe ir private kind inventory-name]
                             :or {imports [] modern false unsafe 0 ir true private true kind 0}}]
              (doseq [suffix (if modern [".olean" ".olean.server" ".olean.private" ".ir"] [".olean"])
                      :when (and (or ir (not= suffix ".ir")) (or private (not= suffix ".olean.private")))]
                (let [writer (w/writer header (* 65536 (vswap! ordinal inc))) name #(w/name! writer (names/parse %))
                      edges (mapv (fn [[imported flags]] (w/ctor! writer 0 [(name imported)] (apply bytes-value flags))) imports)
                      key (name "shared") type (w/ctor! writer 3 [1] (words 0)) base (w/ctor! writer 0 [key 1 type])
                      value (if (zero? kind) (w/ctor! writer 0 [base] (bytes-value unsafe))
                                (w/ctor! writer 0 [base type (w/list! writer [key])]))
                      root (w/ctor! writer 0 [(w/array! writer edges) (w/array! writer [(if inventory-name (name inventory-name) key)])
                                             (w/array! writer [(w/ctor! writer kind [value])]) (w/array! writer []) (w/array! writer [])]
                                    (bytes-value (if modern 1 0)))]
                  (w/write! writer (.resolve directory (str "modules/" module suffix)) root))))]
      (doseq [[name options] [["Good" {:modern true}] ["Protected" {:imports [["Good" [0 1 0]]] :kind 2}]
                              ["BadName" {:inventory-name "different"}] ["MissingIR" {:modern true :ir false}]
                              ["MissingPrivate" {:modern true :private false}] ["Cycle" {:imports [["Cycle" [0 1 0]]]}]
                              ["Other" {:unsafe 1}] ["Collision" {:imports [["Good" [0 1 0]] ["Other" [0 1 0]]]}]
                              ["BadFlags" {:imports [["Good" [2 1 0]]]}]]]
        (module! name options)))
    (merge values examples)))
