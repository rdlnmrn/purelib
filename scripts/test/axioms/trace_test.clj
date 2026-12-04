(ns trace-controller-test
  (:require [clojure.test :refer [deftest is run-tests]] [clojure.string :as str]
            [purelib.artifacts.bytes :as b] [purelib.artifacts.trace :as trace]
            [purelib.kernel.inputs :as inputs]))

(def root (b/path "/tmp/trace-controller α"))
(defn fixture [environment result]
  (let [events (atom []) binding (inputs/bindings) forced (atom 0) runtime (delay (swap! forced inc))
        selected {:guard (.resolve root "guard") :session {:binding binding :runtime runtime}}
        boundaries {:environment {"BASE_ENVIRONMENT" "retained"}
                    :select-sdk! (fn [actual original]
                                   (swap! events conj [:sdk actual original]) selected)
                    :environment! (fn [actual actual-selected]
                                    (is (= root actual)) (is (identical? selected actual-selected))
                                    (swap! events conj [:environment]) environment)
                    :command! (fn [argv options]
                                (is (identical? binding (:binding options)))
                                (is (identical? runtime (:runtime options)))
                                (is (= #{:binding :runtime} (set (keys options))))
                                (swap! events conj [:command argv]) result)}]
    {:boundaries boundaries :events events :binding binding :runtime runtime :forced forced}))
(defn command-arguments [events] (second (first (filter #(= :command (first %)) @events))))

(deftest parser-preserves-modes-private-quoted-unicode-and-numeric-name-order
  (doseq [[args expected]
          [[["Example" "Example.f"] {:mode "axiom" :target "Quot.sound" :module "Example" :declarations ["Example.f"]}]
           [["--use" "Example.operation" "Example" "Example.f" "Example.g"]
            {:mode "use" :target "Example.operation" :module "Example" :declarations ["Example.f" "Example.g"]}]
           [["--axiom" "propext" "Example" "_private.Example.0.Example.f"]
            {:mode "axiom" :target "propext" :module "Example" :declarations ["_private.Example.0.Example.f"]}]
           [["--use" "«目标».184467440737095516160.α" "«模块».«名 with spaces»" "_private.«模块».12.«名.with.dot»" "M.0007.f" "«雪😀»"]
            {:mode "use" :target "«目标».184467440737095516160.α" :module "«模块».«名 with spaces»"
             :declarations ["_private.«模块».12.«名.with.dot»" "M.0007.f" "«雪😀»"]}]]]
    (is (= expected (trace/arguments args)))))
(deftest invalid-requests-stop-before-any-sdk-or-environment-work
  (let [calls (atom []) boundaries {:select-sdk! (fn [& _] (swap! calls conj :sdk) (throw (Exception. "unexpected SDK work")))}]
    (doseq [args [[] ["Example"] ["--use"] ["--axiom" "propext" "Example"]
                  ["--unknown" "Example" "Example.f"] ["--axiom" "--use" "Example" "Example.f"]
                  ["Example" "bad;command"] ["bad/module" "Example.f"] ["Example" "Example..f"]
                  ["Example" "«unterminated"] ["Example" "Example.1ff"] [nil "Example.f"]]]
      (is (thrown? clojure.lang.ExceptionInfo (trace/execute! root args boundaries))))
    (is (empty? @calls))))
(deftest dispatch-shares-selected-runtime-and-explicit-ordered-search-roots
  (let [{:keys [boundaries events forced]} (fixture {"LEAN_PATH" "first::./second:first:/outside/../outside::"
                                                   "LEAN_SYSROOT" (str (.resolve root "selected-prefix"))} 17)
        declarations ["_private.«模块».3.«叶»" "Example.184467440737095516160.f" "«雪😀»"]
        args (into ["--use" "«操作».α" "«模块»"] declarations)]
    (is (= 17 (trace/execute! root args boundaries)))
    (is (= [[:sdk root {"BASE_ENVIRONMENT" "retained"}] [:environment]] (subvec @events 0 2)))
    (is (= ["trace" "--mode" "use" "--target" "«操作».α"
            "--search-path" (str (.resolve root "first")) "--search-path" (str root)
            "--search-path" (str (.resolve root "second")) "--search-path" "/outside"
            "--search-path" (str (.resolve root "selected-prefix/lib/lean"))
            "«模块»" "_private.«模块».3.«叶»" "Example.184467440737095516160.f" "«雪😀»"]
           (command-arguments events)))
    (is (zero? @forced))))
(deftest empty-lean-path-components-preserve-current-directory-and-prefix-order
  (doseq [environment [{} {"LEAN_PATH" ""} {"LEAN_PATH" "::"}
                       {"LEAN_PATH" (str "::" (.resolve root "guard/lib/lean") ":.")}]]
    (let [{:keys [boundaries events]} (fixture environment 0)]
      (is (= 0 (trace/execute! root ["Example" "Example.f"] boundaries)))
      (is (= ["trace" "--mode" "axiom" "--target" "Quot.sound"
              "--search-path" (str root) "--search-path" (str (.resolve root "guard/lib/lean")) "Example" "Example.f"]
             (command-arguments events))))))
(deftest missing-checked-prefix-and-reader-failures-cannot-invent-success
  (let [called (atom false)]
    (is (thrown-with-msg? Exception #"checked compiler prefix"
          (trace/execute! root ["Example" "Example.f"]
                          {:select-sdk! (fn [& _] {}) :environment! (fn [& _] {})
                           :command! (fn [& _] (reset! called true))})))
    (is (false? @called)))
  (let [{:keys [boundaries]} (fixture {} 0)]
    (is (thrown-with-msg? Exception #"original reader failure"
          (trace/execute! root ["Example" "Example.f"]
                          (assoc boundaries :command! (fn [& _] (throw (ex-info "original reader failure" {:raw-exit {:raw-exit-code 9}})))))))))
(deftest public-help-invalid-arguments-error-status-and-explicit-root
  (doseq [args [["--help"] ["-h"]]]
    (let [output (java.io.StringWriter.)]
      (with-redefs [inputs/repository (fn [] (throw (Exception. "help accessed repository")))
                    trace/execute! (fn [& _] (throw (Exception. "help dispatched a reader")))]
        (binding [*out* output] (is (= 0 (trace/main! args)))))
      (is (str/includes? (str output) "--use"))))
  (doseq [[data expected] [[{:usage true} 2] [{:timed-out true} 124] [{} 1]]]
    (with-redefs [inputs/repository (constantly root)
                  trace/execute! (fn [& _] (throw (ex-info "fixture trace failure" data)))]
      (binding [*err* (java.io.StringWriter.)] (is (= expected (trace/main! ["Example" "Example.f"]))))))
  (let [seen (atom [])]
    (with-redefs [inputs/repository (fn [] (throw (Exception. "explicit root was ignored")))
                  trace/execute! (fn [actual args] (swap! seen conj [actual args]) 9)]
      (is (= 9 (trace/main! ["--root" (str root) "--axiom" "propext" "Example" "Example.f"]))))
    (is (= [[root ["--axiom" "propext" "Example" "Example.f"]]] @seen))))

(deftest selected-helper-failures-retain-native-status
  (doseq [[raw expected] [[{:raw-exit-code 17 :timed-out false} 17]
                         [{:raw-exit-code 0 :timed-out true} 124]
                         [{:raw-exit-code -15 :cancelled true} 130]]]
    (with-redefs [trace/execute! (fn [& _] (throw (ex-info "native setup failed" {:raw-exit raw})))]
      (is (= expected (trace/main! ["Init.Prelude" "False.elim"]))))))

(when-not (some-> (resolve (quote purelib.testing/*in-process*)) deref)
  (let [result (run-tests 'trace-controller-test)]
    (shutdown-agents)
    (System/exit (if (zero? (+ (:fail result) (:error result))) 0 1))))
