(ns purelib.test.toolchain
  "Detached SDK byte ownership, archive materialization and native installer recovery."
  (:require [clojure.test :refer [deftest is]] [clojure.string :as str] [purelib.testing :as t]
            [purelib.testing.prefix :as fixture] [purelib.artifacts.bytes :as b] [purelib.json :as j]
            [purelib.toolchain.prefix :as prefix])
  (:import [java.io StringWriter] [java.nio.file Files Path]))

(defn- prefix-shell [root args]
  (t/run! (into [(str (.resolve (t/root) "scripts/toolchain/prepare_prefix.sh"))] args) {:cwd root}))
(defn- resolve-prefix-args [^Path root args]
  (let [path-flags #{"--config" "--prefix" "--epoch" "--base" "--native-tests" "--archive" "--objects-json" "--object"}]
    (loop [remaining (seq args) acc []]
      (if-not remaining
        acc
        (let [arg (first remaining)]
          (if (and (path-flags arg) (next remaining))
            (recur (nnext remaining) (conj acc arg (str (.resolve root ^String (str (second remaining))))))
            (recur (next remaining) (conj acc (str arg)))))))))
(defn- prefix-command [root args]
  (let [out (StringWriter.)
        code (binding [*out* out *err* out]
               (prefix/main! (resolve-prefix-args root args)))]
    {:raw-exit-code code :out (str out)}))
(defn- materialize! [root options]
  (let [result (prefix-command root (into ["materialize"] (mapcat (fn [[key value]] [(str "--" key) value]) (sort options))))]
    (b/require! (zero? (:raw-exit-code result)) (:out result))
    result))

(deftest materialization-preserves-the-base-and-archive-members-and-rejects-replacement
  (t/with-temp [root "core-prefix-é-😀-"]
    (let [options (fixture/fixture! root) base (.resolve root "base") prefix (.resolve root "prefix")
          original (fixture/snapshot base)]
      (materialize! root options)
      (let [snapshot (fixture/snapshot prefix) repeated (prefix-command root
                         (into ["materialize"] (mapcat (fn [[key value]] [(str "--" key) value]) options)))
            _ (j/read-file (.resolve prefix "CORE-PREFIX.json"))]
        (is (= 1 (:raw-exit-code repeated)))
        (is (str/includes? (:out repeated) "use a fresh detached prefix"))
        (is (= snapshot (fixture/snapshot prefix))))
      (is (= original (fixture/snapshot base)))
      (is (not (Files/isSymbolicLink (.resolve prefix "linked-directory"))))
      (is (not (Files/isSymbolicLink (.resolve prefix "linked-directory/plain"))))
      (is (Files/isSymbolicLink (.resolve prefix "linked-directory/inner-link")))
      (is (Files/isSymbolicLink (.resolve prefix "lib/lean/unchanged")))
      (let [record (j/read-file (.resolve prefix "CORE-PREFIX.json")) checked (prefix-command root ["check" "--config" "configuration.json" "--prefix" "prefix"])]
        (is (= 0 (:raw-exit-code checked)) (:out checked))
        (is (= (str (get record "epoch_key") "\n") (:out checked))))
      (doseq [[archive object] (map vector fixture/archives ["lean.o" "init.o" "std.o"])]
        (is (= (b/read-text (.resolve root object))
               (:out (t/exec! ["ar" "p" (.resolve prefix (str "lib/lean/" archive)) object]))))))))

(deftest retained-byte-corruption-recovery-and-single-hash-observations
  (t/with-temp [root "core-prefix-recovery-"]
    (materialize! root (fixture/fixture! root))
    (is (zero? (:raw-exit-code
      (t/script! "scripts/test/toolchain/prefix_test.clj" [root] {:cwd root}))))))

(deftest prefix-cli-rejects-incomplete-and-unrecognized-requests
  (t/with-temp [root "core-prefix-options-"]
    (fixture/fixture! root)
    (is (= 0 (:raw-exit-code (prefix-shell root ["--help"]))))
    (doseq [[args expected] [[[] 2] [["--help"] 0] [["check" "--config" "configuration.json"] 2]
                             [["materialize" "--config" "configuration.json" "--prefix" "prefix"] 1]
                             [["check" "--config" "configuration.json" "--prefix" "prefix" "--unexpected" "x"] 2]]]
      (let [result (prefix-command root args)] (is (= expected (:raw-exit-code result)) (:out result))))))

(deftest semantic-workspaces-native-checkpoints-and-interrupted-publication
  (is (zero? (:raw-exit-code (t/script! "scripts/test/toolchain/rebuild_test.clj")))))
