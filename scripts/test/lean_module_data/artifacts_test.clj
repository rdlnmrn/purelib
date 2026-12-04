(ns purelib.artifacts-test
  (:require [clojure.test :refer [deftest is run-tests]] [clojure.data.json :as json]
            [purelib.artifacts.bytes :as b] [purelib.artifacts.names :as n]
            [purelib.artifacts.typed :as t] [purelib.artifacts.imports :as i]
            [purelib.artifacts.observations :as o] [purelib.kernel.writer :as w])
  (:import [java.nio.file Files StandardCopyOption]))

(def fixture (atom nil))
(defn file [name] (str (@fixture "directory") "/" name))
(defn decoder []
  (let [parts (b/parts)]
    (b/add-region! parts (b/page-cache b/page-size) (file "typed.bin"))
    (t/decoder parts (t/store))))
(defn decode [d key] (let [[kind pointer] (get @fixture key)] (t/decode d kind pointer)))

(deftest storage-and-equality
  (let [d (decoder) s (.-store d)]
    (doseq [[a c equal?] [["expr-a" "expr-b" true] ["expr-a" "expr-c" false]
                          ["name-a" "name-b" true] ["syntax-a" "syntax-b" true]
                          ["substring-a" "substring-b" true]]]
      (let [x (decode d a) y (decode d c)]
        (is (not= x y) (str a " keeps original storage"))
        (is (= equal? (= (.-equality (t/node s x)) (.-equality (t/node s y)))) a)))
    (is (= (bigint (@fixture "big-nat")) (.-atom (t/node s (decode d "nat")))))
    (is (= -19 (.-atom (t/node s (decode d "negative-int")))))
    (is (= (get @fixture "name-observation") (n/encode (t/observe-name s (decode d "name-a")))))
    (is (thrown? Exception (decode d "cycle")))
    (is (thrown? Exception (decode d "bad-bool")))
    (is (thrown? Exception (decode d "bad-utf8")))
    (is (thrown? Exception (decode d "bad-tag"))))
  (let [p (n/pool) a (n/query p [[1 "Root"] [2 18446744073709551616N]])]
    (is (= (get @fixture "big-name") (n/encode a)))
    (is (pos? (n/string-compare "😀" "\ue000")))
    (is (= [[1 "Root"] [1 "embedded.dot"] [2 123N]] (n/parse "Root.«embedded.dot».123")))
    (is (= 2050 (count (n/parse (str "Root.x" (apply str (repeat 2048 ".tail")))))))
    (doseq [text ["Root." ".Root" "Root..x" "Root.«missing" "Root.bad-name"]]
      (is (thrown? Exception (n/parse text))))))

(deftest bounded-pages-and-mutation
  (let [cache (b/page-cache b/page-size) r (b/open-region cache (file "pages.bin"))]
    (doseq [offset [96 65534 131070 196600]]
      (is (= (mapv #(mod % 251) (range offset (+ offset 8))) (mapv #(bit-and 255 %) (b/bytes r offset 8)))))
    (is (<= (.size (.-pages cache)) 1))
    (is (thrown? Exception (b/bytes r -1 1)))
    (is (thrown? Exception (b/bytes r (.-size r) 1))))
  (doseq [change ["replace" "truncate" "remove"]]
    (let [path (b/path (file (str change ".bin"))) cache (b/page-cache b/page-size)
          r (b/open-region cache path)]
      (b/bytes r 65536 8) (b/bytes r 131072 8)
      (case change
        "replace" (Files/move (b/path (file "replacement.bin")) path
                              (into-array StandardCopyOption [StandardCopyOption/REPLACE_EXISTING]))
        "truncate" (with-open [f (java.io.RandomAccessFile. (.toFile path) "rw")] (.setLength f 96))
        "remove" (Files/delete path))
      (is (thrown? Exception (b/bytes r 65536 8)))
      (is (thrown? Exception (b/verify! r)))))
  (doseq [name ["bad-version.bin" "bad-pin.bin" "short.bin"]]
    (is (thrown? Exception (b/open-region (b/page-cache) (file name)))))
  (let [parts (b/parts) cache (b/page-cache)]
    (b/add-region! parts cache (file "typed.bin"))
    (is (thrown? Exception (b/add-region! parts cache (file "typed.bin"))))))

(deftest exact-name-orders
  (let [pool (n/pool)
        values (mapv (fn [[cached parts]]
                       (let [value (n/query pool (mapv (fn [[tag atom]] [tag (if (= tag 2) (bigint atom) atom)]) parts))]
                         (n/value pool (.longValue (java.math.BigInteger. cached)) (.-payload ^purelib.artifacts.names.Value value))))
                     (@fixture "comparison-names"))
        sign #(clojure.core/compare % 0)]
    (is (= (@fixture "quick-orders") (mapv (fn [a] (mapv #(sign (n/quick-compare a %)) values)) values)))
    (is (= (@fixture "name-orders") (mapv (fn [a] (mapv #(sign (n/compare a %)) values)) values)))))

(deftest imports-fail-closed
  (let [search [(file "modules")]]
    (is (= 1 (count (:by-name (i/environment (i/context search) ["Good"] true)))))
    (let [env (i/environment (i/context search) ["Protected"] true)
          [name ref] (first (:by-name env))]
      (is (= 2 (:kind ref)))
      (is (= "Protected" (.-name ^purelib.artifacts.imports.Module (:module ref))))
      (is (= "Good" (.get ^java.util.HashMap (:owners env) name))))
    (is (thrown? Exception (o/inventory (i/environment (i/context search) ["BadName"] true) "BadName")))
    (doseq [module ["MissingIR" "MissingPrivate" "Cycle" "Collision" "BadFlags"]]
      (is (thrown? Exception (i/environment (i/context search) [module] true))) module))
  (let [search [(file "first") (file "second")]]
    (is (= (str (first search) "/Root/Child.olean") (i/find-olean (mapv b/path search) "Root.Child")))
    (is (thrown? Exception (i/find-olean (mapv b/path search) "Root.123")))))

(deftest shared-kernel-packet-relocation
  (let [d (decoder) parts (.-parts d) region (.get (.-regions parts) 0)
        writer (w/writer (b/bytes region 0 96) 0x700000000000)
        keys ["expr-a" "expr-b" "nat" "negative-int" "syntax-b"]
        pointers (mapv #(second (get @fixture %)) keys)
        relocated (mapv #(w/clone! writer parts %) pointers)
        _ (is (= (first relocated) (w/clone! writer parts (first pointers))) "shared original object is written once")
        text (str "😀" (apply str (repeat 10000 "x")))
        text-pointer (w/string! writer text)
        path (w/write! writer (file "kernel.compact") (w/array! writer (conj relocated text-pointer)))
        new-parts (b/parts) output (b/add-region! new-parts (b/page-cache) path)
        new-decoder (t/decoder new-parts (.-store d))]
    (doseq [[key original relocated] (map vector keys pointers relocated)
            :let [kind (first (get @fixture key))]]
      (is (= (t/decode d kind original) (t/decode new-decoder kind relocated))
          (str key " retains exact storage and caches")))
    (is (= text (b/string-value new-parts text-pointer false)))
    (is (= (conj relocated text-pointer) (b/array-pointers new-parts (.-root output))))
    (is (= 9 (w/clone! writer parts 9)))
    (is (integer? (w/clone! writer parts (second (@fixture "deep-packet")))) "deep graphs use finite explicit tasks")
    (is (thrown-with-msg? Exception #"runtime tag" (w/clone! writer parts (second (@fixture "runtime-packet")))))
    (is (thrown-with-msg? Exception #"cyclic" (w/clone! writer parts (second (@fixture "cycle")))))
    (is (thrown-with-msg? Exception #"string|UTF|Input" (w/clone! writer parts (second (@fixture "bad-utf8")))))
    (is (thrown? Exception (w/ctor! writer 244 [])))
    (is (thrown? Exception (w/writer (byte-array 80) 7)))))

(defn run-suite [manifest]
  (reset! fixture (json/read-str (slurp manifest)))
  (let [result (run-tests 'purelib.artifacts-test)]
    (when (pos? (+ (:fail result) (:error result))) (System/exit 1))))
