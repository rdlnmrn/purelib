(ns purelib.kernel-inputs-test
  (:require [clojure.test :refer [deftest is run-tests]] [clojure.data.json :as json]
            [purelib.artifacts.bytes :as b]
            [purelib.artifacts.imports :as imports] [purelib.kernel.writer :as writer]
            [purelib.kernel.inputs :as inputs]
            [purelib.runtime :as runtime] [purelib.verification.policy :as policy] [purelib.watchdog :as watchdog])
  (:import [java.nio.file Files] [java.nio.file.attribute FileTime]))

(def fixture (atom nil))
(defn file [name] (b/path (str (@fixture "directory") "/" name)))
(defn header []
  (byte-array (concat [111 108 101 97 110 4 1] (.getBytes b/version) (repeat (- 33 (count b/version)) 0) (.getBytes b/revision))))

(deftest watchdog-completion-waits-for-the-expiry-interrupt
  (let [state (atom {:expired false :complete false}) entered (promise) release (promise)
        expiry-done (promise) complete (promise) result (promise)
        caller (Thread. (fn []
                          (try
                            (#'watchdog/complete! state)
                            (deliver complete true)
                            @expiry-done
                            (deliver result (.isInterrupted (Thread/currentThread)))
                            (catch InterruptedException _ (deliver result :late-interrupt)))))
        expiry (Thread. (fn []
                          (try
                            (#'watchdog/expire! state #(do (deliver entered true) @release (.interrupt caller)))
                            (finally (deliver expiry-done true)))))]
    (try
      (.start expiry)
      (is (= true (deref entered 2000 :timeout)))
      (.start caller)
      (let [deadline (+ (System/nanoTime) 2000000000)
            phase (loop []
                    (cond
                      (= java.lang.Thread$State/BLOCKED (.getState caller)) :blocked
                      (realized? complete) :complete
                      (>= (System/nanoTime) deadline) :timeout
                      :else (do (Thread/yield) (recur))))]
        (is (= :blocked phase)))
      (deliver release true)
      (is (= false (deref result 2000 :timeout)))
      (finally
        (deliver release true)
        (.join expiry 2000) (.join caller 2000)
        (is (not (.isAlive expiry))) (is (not (.isAlive caller)))))))

(deftest watchdog-completion-prevents-expiry-and-preserves-unrelated-interrupts
  (let [state (atom {:expired false :complete false}) interrupts (atom 0)]
    (#'watchdog/complete! state)
    (is (nil? (#'watchdog/expire! state #(swap! interrupts inc))))
    (is (zero? @interrupts)))
  (is (= :returned (watchdog/within! 1000 100 (fn [check!] (check!) :returned))))
  (let [error (ex-info "local phase failure" {})]
    (is (identical? error (try (watchdog/within! 1000 100 (fn [_] (throw error)))
                              (catch Exception caught caught)))))
  (let [result (promise)
        caller (Thread. (fn []
                          (.interrupt (Thread/currentThread))
                          (watchdog/within! 1000 100 (fn [check!] (check!)))
                          (deliver result (.isInterrupted (Thread/currentThread)))))]
    (.start caller)
    (try (is (= true (deref result 2000 :timeout)))
         (finally (.join caller 2000) (is (not (.isAlive caller)))))))

(deftest complete-absence-bytes-and-resolution-binding
  (let [path (file "absent") binding (inputs/bindings)]
    (inputs/add! binding path "selected-ir") (inputs/verify! binding)
    (spit (str path) "present")
    (is (thrown-with-msg? Exception #"changed invocation input" (inputs/verify! binding))))
  (let [path (file "restored-bytes") binding (inputs/bindings)]
    (spit (str path) "same bytes") (inputs/add! binding path "selected-artifact")
    (Files/setLastModifiedTime path (FileTime/fromMillis 1))
    (is (thrown-with-msg? Exception #"changed invocation input" (inputs/verify! binding))))
  (let [path (file "changed") binding (inputs/bindings)]
    (spit (str path) "original")
    (inputs/add! binding path "selected-artifact") (inputs/add! binding path "old-input")
    (is (= ["old-input" "selected-artifact"] (:roles (first (inputs/rows binding)))))
    (spit (str path) "modified")
    (is (thrown-with-msg? Exception #"changed consumed input" (inputs/add! binding path "again")))
    (is (thrown-with-msg? Exception #"changed invocation input" (inputs/verify! binding))))
  (let [a (file "a") c (file "c") route (file "route") binding (inputs/bindings)]
    (spit (str a) "same bytes") (spit (str c) "same bytes")
    (Files/createSymbolicLink route a (make-array java.nio.file.attribute.FileAttribute 0))
    (inputs/add! binding route "selected-artifact") (inputs/verify! binding)
    (Files/delete route) (Files/createSymbolicLink route c (make-array java.nio.file.attribute.FileAttribute 0))
    (is (thrown-with-msg? Exception #"changed invocation input" (inputs/verify! binding)))))

(deftest interpreter-path-preserves-hidden-and-ir-suffixes
  (is (= (str (file ".hidden.ir")) (str (inputs/interpreter-path (file ".hidden")))))
  (is (= (str (file "Module.ir")) (str (inputs/interpreter-path (file "Module.ir"))))))

(deftest decoded-modules-reuse-observed-hashes-and-reject-mutations
  (let [path (file "observed.olean") w (writer/writer (header) 0x700000000000)
        empty (writer/array! w [])
        _ (writer/write! w path (writer/ctor! w 0 (vec (repeat 7 empty)) (byte-array [0])))
        module (imports/open-module (imports/context []) "Observed" (str path) false)
        binding (inputs/bindings)]
    (with-redefs [b/file-sha (fn [_] (throw (ex-info "decoded bytes must not be hashed again" {})))]
      (inputs/module! binding module "first")
      (inputs/module! binding module "second"))
    (is (= ["first" "second"] (:roles (first (inputs/rows binding)))))
    (inputs/verify! binding)
    (spit (str path) "changed decoded module")
    (is (thrown-with-msg? Exception #"artifact changed" (inputs/module! binding module "third")))
    (is (thrown-with-msg? Exception #"changed invocation input" (inputs/verify! binding)))))

(deftest runtime-binds-jvm-image-and-procfs-does-not-require-available
  (is (re-find #"VmRSS:" (b/read-text "/proc/self/status")))
  (is (seq (b/read-text "/proc/self/maps")))
  (let [binding (inputs/bindings) runtime (inputs/runtime! binding) rows (inputs/rows binding)]
    (is (some #(.endsWith ^String (:path %) "/lib/modules") rows))
    (is (some #(.endsWith ^String (:path %) "/kernel/inputs.clj") rows))
    (is (some #(.endsWith ^String (:path %) "/lib/server/libjvm.so") rows))
    (is (seq (:java runtime))) (inputs/verify! binding)))

(deftest installed-native-inventory-rejects-mutation-and-new-libraries
  (doseq [change [:bytes :addition :removal]]
    (let [directory (file (str "native-" (name change)))
          server (.resolve directory "server") library (.resolve server "libfixture.so.1")
          helper (.resolve directory "jspawnhelper") binding (inputs/bindings)]
      (Files/createDirectories server (make-array java.nio.file.attribute.FileAttribute 0))
      (spit (str library) "library") (spit (str helper) "helper")
      (spit (str (.resolve directory "unrelated.txt")) "support notes")
      (inputs/runtime-libraries! binding directory)
      (is (= #{(str library) (str helper)} (set (map :path (inputs/rows binding)))))
      (inputs/verify! binding) (inputs/verify-signatures! binding)
      (case change
        :bytes (spit (str library) "changed library")
        :addition (spit (str (.resolve server "liblater.so")) "new library")
        :removal (Files/delete library))
      (is (thrown? Exception (inputs/verify! binding)))
      (is (thrown? Exception (inputs/verify-signatures! binding))))))

(deftest native-linker-initialization-does-not-change-runtime-identity
  (let [early (inputs/bindings) _ (inputs/runtime! early)
        key (runtime/phase-key early ['purelib.kernel.inputs])]
    (is (some #(.endsWith ^String (:path %) "/lib/libsyslookup.so") (inputs/rows early)))
    (is (some #(.endsWith ^String (:path %) "/lib/jspawnhelper") (inputs/rows early)))
    (is (seq (policy/affinity)))
    (let [late (inputs/bindings) _ (inputs/runtime! late)]
      (is (= key (runtime/phase-key late ['purelib.kernel.inputs]))))
    (inputs/verify-signatures! early)))

(defn run-suite [manifest]
  (reset! fixture (json/read-str (slurp manifest)))
  (let [result (run-tests 'purelib.kernel-inputs-test)]
    (when (pos? (+ (:fail result) (:error result))) (System/exit 1))))
