(ns purelib.test.ir-calls
  "Direct IR call-site, flow, and projected closure observation tests."
  (:require [clojure.test :refer [deftest is]]
            [purelib.artifacts.imports :as imports]
            [purelib.artifacts.ir-calls :as ir]
            [purelib.artifacts.ir-calls.core :as ir-core]
            [purelib.artifacts.ir-flow :as flow]
            [purelib.artifacts.names :as names]
            [purelib.testing.compiled-audit :as fixture]))

(deftest reports-join-operand-agreement-from-all-structural-predecessors
  (let [operand (fn [variable] {:kind :variable :variable variable})
        bind (fn [instruction variable kind site]
               {:kind :definition :instruction instruction :pointer instruction
                :site site :variable variable :type :tobject :source {:kind kind}})
        scope (fn [instruction part] {:kind :join :instruction instruction :part part})
        alternatives (fn [index] {:kind :case :instruction 4 :alternative index :arm :constructor})
        caller {:instruction 1 :site [(scope 0 :body)] :arguments [(operand 2)]}
        cursor (fn [index] [(scope 0 :continuation) (alternatives index)])
        join (fn [id instruction site]
               {:kind :join :join id :instruction instruction :site site
                :parameters [{:variable (inc id) :type :tobject :borrowed? false}]})
        jump (fn [instruction alternative variable]
               {:kind :jump :join 1 :instruction instruction :pointer instruction
                :site (cursor alternative) :arguments [(operand variable)]})
        common [(join 1 0 []) (bind 2 3 :direct-result [(scope 0 :continuation)])
                (bind 3 1 :literal [(scope 0 :continuation)]) (jump 5 0 3)]
        observe (fn [records] (flow/observe [] [caller] records false))
        explain (fn [records] (get-in (observe records) [:uses 0 :operand-origins 0]))
        agree (explain (conj common (jump 6 1 3)))
        different (conj common (jump 6 1 1))
        disagree (explain different)
        [observed-join] (:control-joins (observe different))]
    (is (= [:observed :direct-result 2] ((juxt :status #(get-in % [:origin :kind]) #(get-in % [:origin :instruction])) agree)))
    (is (= [5 6] (mapv :instruction (get-in agree [:forwarding 0 :predecessors]))))
    (is (= [:unresolved :predecessor-disagreement] ((juxt :status :reason) disagree)))
    (is (= [3 1] (mapv #(get-in % [:argument :variable]) (get-in disagree [:forwarding 0 :predecessors]))))
    (is (nil? (:origin disagree)))
    (is (= (select-keys (first common) [:instruction :join :site :parameters])
           (dissoc observed-join :predecessors)))
    (is (= [[5 (cursor 0) [(operand 3)] :direct-result]
            [6 (cursor 1) [(operand 1)] :literal]]
           (mapv (juxt :instruction :site :arguments #(get-in % [:operand-origins 0 :origin :kind]))
                 (:predecessors observed-join))))
    (is (empty? (:control-joins (observe (conj common (assoc (jump 6 1 1) :arguments []))))))
    (is (empty? (:control-joins (flow/observe [] [caller] different true))))
    (doseq [duplicate [(assoc (join 1 6 (cursor 1)) :parameters [])
                       (bind 6 2 :literal (cursor 1))]]
      (let [records (conj common duplicate)]
        (is (= :ambiguous-binder (:reason (explain records))))
        (is (empty? (:control-joins (observe records))))))
    (let [orphan (join 5 6 (cursor 1))
          orphan-jmp (assoc (jump 7 1 1) :site (conj (cursor 1) (scope 6 :body)))]
      (is (= :observed (:status (explain (into common [orphan orphan-jmp])))))
      (is (= :unreached-block
             (get-in (flow/observe [] [(assoc caller :instruction 7 :site (:site orphan-jmp))]
                                    (into common [orphan orphan-jmp]) false)
                     [:uses 0 :operand-origins 0 :reason]))))
    (is (= :unresolved-predecessor
           (:reason (explain (into common [(bind 6 5 :direct-result (cursor 0)) (jump 7 1 5)])))))
    (is (= :unclassified-producer
           (:reason (explain (mapv #(if (= 2 (:instruction %)) (assoc-in % [:source :kind] :closure-result) %) common)))))))

(deftest scopes-selected-call-origins-across-shared-acyclic-joins
  (let [variable (fn [v] {:kind :variable :variable v})
        param (fn [v] {:variable v :type :tobject :borrowed? false})
        parameters (mapv param [1 2])
        define (fn [v type target arguments child]
                 {:kind :definition :type type :variable v :children [child]
                  :source {:kind :direct-result :target target :arguments (mapv variable arguments)}})
        choose (fn [v type left right]
                 {:kind :case :type type :variable v :alternatives [0 1] :children [left right]})
        jump (fn [arg] {:kind :jump :join 1 :join-declaration 2 :arguments [arg] :children []})
        graph {:entry 0
               :nodes (mapv #(assoc %2 :instruction %1) (range)
                        [(choose 1 :tobject 1 8)
                         (define 3 :tobject "Fixture.source" [1] 2)
                         {:kind :join :join 1 :parameters [(param 5)] :children [3 5]}
                         (define 4 :uint8 "Nat.decEq" [3 2] 4)
                         (choose 2 :tobject 9 9)
                         (choose 1 :tobject 6 7)
                         (jump (variable 1))
                         (jump {:kind :erased})
                         {:kind :inc :variable 2 :children [10]}
                         (choose 4 :uint8 10 10)
                         {:kind :return :argument (variable 2) :children []}])}
        request {:instruction 3 :consumer {:instruction 9 :kind :case}}
        read-site (fn [body] (flow/scoped-call-origins parameters body [request]))
        [proof] (read-site graph)]
    (is (= [[:definition 3 1] [:entry-parameter 2 nil]]
           (mapv (juxt :kind :variable :instruction) (:operands proof))))
    (is (= [:case 9 4 [10 10]] ((juxt :kind :instruction :variable :children) (:consumer proof))))
    (let [with-argument (assoc-in graph [:nodes 9]
                          (assoc (define 6 :object "Fixture.check" [4 2] 10) :instruction 9))
          select (fn [slot]
                   (flow/scoped-call-origins parameters with-argument
                     [{:instruction 3 :consumer {:instruction 9 :kind :direct-argument :argument-index slot}}]))]
      (is (= "Fixture.check" (get-in (first (select 0)) [:consumer :source :target])))
      (is (nil? (select 1))))
    (doseq [[label path changed]
            [[:bypassed-definition [:nodes 8 :children] [3]]
             [:bypassed-result-producer [:nodes 8 :children] [9]]
             [:bypassed-consumer [:nodes 4 :children] [9 10]]
             [:different-consumed-value [:nodes 9 :variable] 2]
             [:unresolved-join-parameter [:nodes 3 :source :arguments 0] (variable 5)]
             [:wrong-join [:nodes 7 :join-declaration] 1]
             [:duplicate-variable [:nodes 1 :variable] 2]
             [:cycle [:nodes 8 :children] [0]]]]
      (is (nil? (read-site (assoc-in graph path changed))) (str label)))
    (is (= :shared-body
           (get-in (flow/observe parameters [{:instruction 3 :site [] :arguments [(variable 3)]}]
                     (:nodes graph) true) [:uses 0 :operand-origins 0 :reason])))))

(deftest compact-module-index-evicts-its-least-recently-used-owner
  (let [opened (volatile! [])]
    (with-redefs-fn {#'imports/load! (fn [_ owner _] (vswap! opened conj owner) owner)
                    #'ir-core/entries identity}
      (fn []
        (let [lookup (ir-core/module-table {} 2)]
          (is (= [["A" "A"] ["B" "B"] ["A" "A"] ["C" "C"] ["A" "A"] ["B" "B"]]
                 (mapv lookup ["A" "B" "A" "C" "A" "B"])))
          (is (= ["A" "B" "C" "B"] @opened)))))))

(deftest ^{:kernel true :memory-gib 4 :heap-mib 1536} checks-original-projected-closure-call
  (fixture/with-compiler!
    (fn [{:keys [search] :as compiler}]
      (let [owner "ProjectedClosureFixture"
            _ (fixture/compile! compiler owner
                "module
                 public section
                 namespace ProjectedClosureFixture
                 @[noinline] def pair (left right : Nat) : Nat × Nat := (left, right)
                 @[noinline] def capture (left : Nat) : (Nat → Nat × Nat) × Nat := (pair left, left)
                 @[noinline] def saved : (Nat → Nat × Nat) × Nat := capture 11
                 @[noinline] def invoke (right : Nat) : Nat × Nat := saved.1 right
                 end ProjectedClosureFixture")
            context (imports/context search)
            env (imports/environment context [owner] true)
            pool (.-names ^purelib.artifacts.typed.Store (:store context))
            caller (names/parse (str owner ".invoke"))
            target (names/parse (str owner ".pair"))
            expanded (into #{} (map #(names/parse (str owner %))) [".capture" ".saved._closed_0"])
            constructor (names/parse "Prod.mk")
            raw ((ir/call-site-observer env #{owner}) (names/query pool caller))
            [site] (filterv #(= :indirect (:kind %)) (:calls raw))
            observe (ir/original-projected-closure-call-observer env #{} expanded constructor)
            proof (observe caller (:instruction site))]
        (is (= ir/projected-closure-call-rule (:rule proof)))
        (is (= (:artifact raw) (get-in proof [:caller :artifact])))
        (is (= target (get-in proof [:target :name])))
        (is (= [1 11 :original-operand] [(:fixed proof) (get-in proof [:ordered 0 :value])
                                        (get-in proof [:ordered 1 :kind])]))
        (is (= 0 (get-in proof [:projection :index])))
        (is (nil? ((ir/original-projected-closure-call-observer env #{} #{} constructor) caller (:instruction site))))
        (is (nil? ((ir/original-projected-closure-call-observer env #{target} expanded constructor) caller (:instruction site))))
        (is (nil? ((ir/original-projected-closure-call-observer env #{} expanded (names/parse "List.cons")) caller (:instruction site))))
        (imports/verify! context)))))
