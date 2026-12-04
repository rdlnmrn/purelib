(ns purelib.artifacts.structural-fields.geometry
  "Logical admission for geometry, topology, sewing, cut-tree, and recovery structural-field families."
  (:require [purelib.artifacts.child-enumeration :as enumeration]
            [purelib.artifacts.contracts :as contracts]
            [purelib.artifacts.expression-shapes :as shapes]
            [purelib.artifacts.imports :as imports]
            [purelib.artifacts.names :as names]
            [purelib.artifacts.structural-fields.core :as core]))

(set! *warn-on-reflection* true)

(def box-tree-rule "structural-indexed-rational-box-tree-v1")

(def ^:private integral-cut-tree-module "Purelib.Geometry.Rational.Box.Polynomial.Integral.Subdivision")

(def integral-cut-tree-name "Purelib.Geometry.Rational.Box.PolynomialBoundary.Family.Integrates.CutTree")

(def integral-cut-tree-rule "structural-indexed-integral-cut-tree-v1")

(def ^:private conforming-cut-tree-module "Purelib.Geometry.Surfaces.Atlas.Refinement.CutTree.Topology")

(def conforming-cut-tree-rule "structural-indexed-conforming-cut-tree-v1")

(def corner-refinement-module "Purelib.Geometry.Surfaces.Triangulation.Refinement")

(def corner-refinement-rule "structural-indexed-corner-refinement-v1")

(def ^:private gap-homotopy-module "Purelib.LinearAlgebra.SpectralFlow.Suspension.Canonical")

(def gap-homotopy-name "Purelib.LinearAlgebra.SpectralFlow.Suspension.GapHomotopic")

(def gap-homotopy-rule "structural-indexed-hermitian-gap-homotopy-v1")

(def recovery-iteration-family "Purelib.Geometry.Triangles.BoxRefinement.RecoveryIteration")

(def ^:private recovery-iteration-module recovery-iteration-family)

(def recovery-iteration-rule "structural-indexed-recovery-iteration-v1")

(def recovery-sequence-family "Purelib.Geometry.Triangles.BoxRefinement.RecoverySequence")

(def recovery-sequence-rule "structural-indexed-recovery-sequence-v1")

(def recovery-bank-sequence-family "Purelib.Geometry.Triangles.BoxRefinement.RecoveryBankSequence")

(def recovery-bank-sequence-module "Purelib.Geometry.Triangles.BoxRefinement.RecoveryIncidence.BankSequence")

(def recovery-bank-sequence-rule "structural-indexed-recovery-bank-sequence-v1")

(def ^:private recovery-bank-iteration-module
  "Purelib.Geometry.Triangles.BoxRefinement.RecoveryIncidence.BankIteration")

(def recovery-bank-iteration-family "Purelib.Geometry.Triangles.BoxRefinement.RecoveryBankIteration")

(def recovery-bank-iteration-rule "structural-indexed-recovery-bank-iteration-v1")

(def dual-walk-module "Purelib.Topology.Mesh.DualWalks")

(def dual-walk-rule "structural-indexed-dual-face-walk-v1")

(def sewing-history-module "Purelib.Topology.Surface.Sewing.SewingTree")

(def sewing-history-rule "structural-indexed-sewing-history-v1")

(def pair-vertex-join-module "Purelib.Topology.Surface.Cut.VertexGluing")

(def pair-vertex-join-rule "structural-indexed-pair-vertex-join-proof-v1")

(def dual-replay-module "Purelib.Topology.Mesh.Replay.DualReplay")

(def dual-replay-rule "structural-indexed-invalid-dual-replay-v1")

(defn recovery-iteration-evidence [env family]
  (core/require-shape! (= recovery-iteration-module (get (:owners env) (:key family)))
                  "unmatched_evidence" "missing original recovery iteration owner")
  (let [{:keys [index_count constructor_fields] :as evidence} (core/indexed-family-evidence env family 10000)
        prefix (str recovery-iteration-family ".")]
    (core/require-shape! (and (= 2 index_count)
                         (= (mapv (partial str prefix) ["zero" "exhausted" "recovered" "clear"])
                            (mapv :constructor constructor_fields))
                         (= [[] [] [] [6]] (mapv :recursive_fields constructor_fields)))
                    "unmatched_evidence" "recovery iteration changes its original cases or stored continuation")
    (assoc evidence :pending_contracts ["admitted original face list, refinement and recovery evidence"
                                        "admitted motive, constructor cases and execution dependencies"
                                        "actual crossing-count measure, recursion step and strict decrease"])))


(defn recovery-bank-iteration-evidence [env family]
  (core/require-shape! (= recovery-bank-iteration-module (get (:owners env) (:key family)))
                  "unmatched_evidence" "missing original bank recovery iteration owner")
  ;; The dependent bank and selection proof types are repeated in the original telescope.
  (let [{:keys [index_count constructor_fields] :as evidence} (core/indexed-family-evidence env family 25000)
        prefix (str recovery-bank-iteration-family ".")]
    (core/require-shape! (and (= 4 index_count)
                         (= (mapv (partial str prefix) ["zero" "limit" "exhausted" "recovered" "clear"])
                            (mapv :constructor constructor_fields))
                         (= [5 4 7 12 14] (mapv :field_count constructor_fields))
                         (= [[] [] [] [] [13]] (mapv :recursive_fields constructor_fields)))
                    "unmatched_evidence" "bank recovery iteration changes its original cases or stored continuation")
    (assoc evidence :pending_contracts ["admitted original line work, face list, refinement and incidence bank"
                                        "admitted motive, case evidence and executable callbacks"
                                        "actual predecessor-fuel builder and selected scan and flip contracts"])))


(defn recovery-sequence-evidence [env family owner expected-index-count field-counts retained-inputs]
  (core/require-shape! (= owner (get (:owners env) (:key family)))
                  "unmatched_evidence" "missing original recovery sequence owner")
  (let [{:keys [index_count constructor_fields] :as evidence} (core/indexed-family-evidence env family 10000)
        prefix (str (names/render (:key family)) ".")]
    (core/require-shape! (and (= expected-index-count index_count)
                         (= (mapv (partial str prefix) ["nil" "stopped" "cons"])
                            (mapv :constructor constructor_fields))
                         (= field-counts (mapv :field_count constructor_fields))
                         (= [[] [] [9]] (mapv :recursive_fields constructor_fields)))
                    "unmatched_evidence" "recovery sequence changes its original cases or stored tail")
    (assoc evidence :pending_contracts [retained-inputs
                                        "admitted motive, case evidence and executable callbacks"
                                        "actual sequence builder, recovered decision and terminal readback"])))


(defn box-tree-evidence [env family]
  (let [owner (:key family)
        key (partial core/named-key env)
        box-key (key "Purelib.Geometry.Rational.Box")
        box (core/constant-schema box-key [])
        nat-key (key "Nat")
        nat (core/constant-schema nat-key [])
        separated-key (key "Purelib.Geometry.Rational.Box.SeparatedChildren")
        separated (get (:by-name env) separated-key)
        sample-key (key "Purelib.Geometry.Rational.Box.NonzeroSample")
        sample (get (:by-name env) sample-key)
        leaf (key "Purelib.Geometry.Rational.Box.Tree.leaf")
        fork (key "Purelib.Geometry.Rational.Box.Tree.fork")
        carrier #(core/datum owner [] [%1 %2])
        parent [:variable :parent]
        depth [:variable :depth]
        children [:variable :children]
        children-type (core/datum separated-key [] [parent])
        left-key (key "Purelib.Geometry.Rational.Box.SeparatedChildren.left")
        right-key (key "Purelib.Geometry.Rational.Box.SeparatedChildren.right")
        left (core/datum left-key [] [parent children])
        right (core/datum right-key [] [parent children])
        indices [[:box box] [:depth nat]]
        cases [{:constructor leaf
                :fields [[:parent box] [:sample (core/datum sample-key [] [parent])]]
                :result [parent (shapes/nat-numeral 0)]}
               {:constructor fork
                :fields [[:parent box] [:depth nat] [:children children-type]
                         [:left-tree (carrier left depth)] [:right-tree (carrier right depth)]]
                :result [parent (shapes/nat-add-one depth)]
                :children [{:indices [left depth] :field 3} {:indices [right depth] :field 4}]}]
        {:keys [ref store levels natural names]} (core/read-reference env (core/original-ref env family owner 5))
        [_ nparams nindices group constructors nested] (:fields ref)]
    (core/require-shape! (and (= "Purelib.Geometry.Rational.Box.Tree" (get (:owners env) owner))
                         (= "Purelib.Geometry.Rational.Box.Basic" (get (:owners env) box-key))
                         (= "Init.Prelude" (get (:owners env) nat-key))
                         (= 5 (get-in env [:by-name box-key :kind]) (get-in env [:by-name nat-key :kind]))
                         (= [1 0 0] (:scalar ref)) (empty? levels)
                         (= [0 2 0] (mapv natural [nparams nindices nested]))
                         (= [owner] (names group)) (= [leaf fork] (names constructors))
                         (shapes/matches? store (imports/type-id ref) levels
                                          (core/bind-schema :forall indices (core/type-sort [:zero]))))
                    "unmatched_evidence" "rational box tree changes its original box or depth indices")
    (doseq [[structure structure-key module] [[separated separated-key "Purelib.Geometry.Rational.Box.Subdivision"]
                                               [sample sample-key "Purelib.Geometry.Rational.Box.Sample"]]]
      (let [{:keys [ref store levels natural names]} (core/read-reference env (core/original-ref env structure structure-key 5))
            [_ nparams nindices group constructors nested] (:fields ref)]
        (core/require-shape! (and (= module (get (:owners env) structure-key)) (= [0 0 0] (:scalar ref))
                             (empty? levels) (= [1 0 0] (mapv natural [nparams nindices nested]))
                             (= [structure-key] (names group)) (= 1 (count (names constructors)))
                             (shapes/matches? store (imports/type-id ref) levels [:forall :parent box (core/type-sort [:zero])]))
                        "unmatched_evidence" "rational box tree changes its original separated children or sample carrier")))
    (doseq [[field projection] (map-indexed vector [left-key right-key])]
      (let [{:keys [ref store levels]} (core/read-reference env (core/original-ref env separated projection 1))
            params [[:parent box] [:children children-type]]]
        (core/require-shape! (and (= [1] (:scalar ref)) (empty? levels)
                             (shapes/matches? store (imports/type-id ref) levels (core/bind-schema :forall params box))
                             (shapes/matches? store (contracts/body-id ref) levels
                                              (core/bind-schema :lambda params [:projection (names/render separated-key) field children])))
                        "unmatched_evidence" "rational box tree changes an original retained child projection")))
    (doseq [[ordinal {:keys [constructor fields result]}] (map-indexed vector cases)]
      (let [{:keys [ref store levels natural name]} (core/read-reference env (core/original-ref env family constructor 6))
            [_ parent index nparams nfields] (:fields ref)]
        (core/require-shape! (and (= [0] (:scalar ref)) (= owner (name parent)) (empty? levels)
                             (= [ordinal 0 (count fields)] (mapv natural [index nparams nfields]))
                             (shapes/matches? store (imports/type-id ref) levels
                                              (core/bind-schema :forall fields (apply carrier result))))
                        "unmatched_evidence" "rational box tree constructor changes an original child owner or depth")))
    (core/require-shape! (= [(key "Purelib.Geometry.Rational.Box.Tree.rec")] (core/original-family-recursors env ref #{owner}))
                    "unmatched_evidence" "rational box tree changes its original recursor inventory")
    (assoc (core/indexed-recursor! env family {:description "rational box tree" :universe [] :original-levels []
                                       :elimination "Sort" :parameters [] :indices indices :carrier carrier :cases cases})
           :pending_contracts ["admitted original boxes, separated children and cached samples"
                               "complete actual motive, constructor cases and execution dependencies"])))


(defn gap-homotopy-evidence [env family]
  (let [owner (:key family)
        key (partial core/named-key env)
        member #(key (str gap-homotopy-name "." %))
        path (key "Purelib.LinearAlgebra.SpectralFlow.Suspension.GapPath")
        {:keys [ref store levels natural names]} (core/read-reference env (core/original-ref env family owner 5))
        [_ nparams nindices group constructors nested] (:fields ref)
        dimension [:variable :dimension]
        scalar (core/constant-schema "Purelib.Data.Gaussian.Basic.Canonical" [])
        matrix (core/datum "Purelib.LinearAlgebra.Matrix" [[:zero]] [scalar dimension])
        parameters [[:dimension (core/constant-schema "Nat" [])]]
        indices [[:first matrix] [:last matrix]]
        prop [:sort [:zero]]
        carrier #(core/datum owner [] [dimension %1 %2])
        first [:variable :first]
        middle [:variable :middle]
        last [:variable :last]
        refl (member "refl")
        step (member "step")
        trans (member "trans")
        cases [{:constructor refl :fields [[:first matrix]] :result [first first]}
               {:constructor step
                :fields (conj indices [:path (core/datum path [] [dimension first last])])
                :result [first last]}
               {:constructor trans
                :fields [[:first matrix] [:middle matrix] [:last matrix]
                         [:initial (carrier first middle)] [:final (carrier middle last)]]
                :result [first last]
                :children [{:indices [first middle] :field 3} {:indices [middle last] :field 4}]}]
        inputs [["Nat" "Init.Prelude" 5]
                ["Purelib.LinearAlgebra.Matrix" "Purelib.LinearAlgebra.Matrix.Basic" 1]
                ["Purelib.Data.Gaussian.Basic.Canonical" "Purelib.Data.Gaussian.Basic" 5]]
        family-type (core/bind-schema :forall (into parameters indices) prop)]
    (core/require-shape! (and (= gap-homotopy-module (get (:owners env) owner))
                         (core/original-indexed-inputs? env inputs)
                         (= [1 0 0] (:scalar ref)) (empty? levels)
                         (= [1 2 0] (mapv natural [nparams nindices nested]))
                         (= [owner] (names group)) (= [refl step trans] (names constructors))
                         (shapes/matches? store (imports/type-id ref) levels family-type))
                    "unmatched_evidence" "Hermitian gap homotopy changes its original dimension, endpoints or Prop carrier")
    (let [{:keys [ref store levels]} (core/read-reference env (core/original-ref env family path 5))]
      (core/require-shape! (and (= [0 0 0] (:scalar ref)) (empty? levels)
                           (shapes/matches? store (imports/type-id ref) levels family-type))
                      "unmatched_evidence" "Hermitian gap homotopy changes its original single-step proof type"))
    (doseq [[ordinal {:keys [constructor fields result]}] (map-indexed vector cases)]
      (let [{:keys [ref store levels natural name]} (core/read-reference env (core/original-ref env family constructor 6))
            [_ parent index nparams nfields] (:fields ref)]
        (core/require-shape! (and (= [0] (:scalar ref)) (empty? levels) (= owner (name parent))
                             (= [ordinal 1 (count fields)] (mapv natural [index nparams nfields]))
                             (shapes/matches? store (imports/type-id ref) levels
                                              (core/bind-schema :forall (into parameters fields) (apply carrier result))))
                        "unmatched_evidence" "Hermitian gap homotopy constructor changes a path or original endpoint")))
    (core/require-shape! (= [(member "rec")] (core/original-family-recursors env ref #{owner}))
                    "unmatched_evidence" "Hermitian gap homotopy changes its original recursor inventory")
    (assoc (core/indexed-recursor! env family {:description "Hermitian gap homotopy" :universe [] :original-levels []
                                       :elimination "Prop" :parameters parameters :indices indices
                                       :carrier carrier :cases cases})
           :pending_contracts ["admitted original matrices and uniform-gap path witnesses"
                               "complete actual motive and constructor-case proof dependencies"])))


(defn dual-walk-evidence [env family]
  (let [owner (:key family)
        member #(core/named-key env (str (names/render owner) "." %))
        {:keys [ref store levels natural names]} (core/read-reference env (core/original-ref env family owner 5))
        [_ nparams nindices group constructors nested] (:fields ref)
        pool (.-names ^purelib.artifacts.typed.Store (get-in env [:context :store]))
        stokes "Purelib.Topology.Polygon.Stokes"
        triangle (str stokes ".OrientedTriangle")
        boundary (str triangle ".boundary")
        edge (str stokes ".OrientedEdge")
        reverse-edge (str edge ".reverse")
        zero [:zero]
        nat (core/constant-schema "Nat" [])
        vertex-count [:variable :vertex-count]
        face-count [:variable :face-count]
        faces [:variable :faces]
        face (core/datum "Fin" [] [face-count])
        edge-type (core/datum edge [] [vertex-count])
        edge-list (core/datum "List" [zero] [edge-type])
        parameters [[:vertex-count nat] [:face-count nat]
                    [:faces [:forall :face-index face (core/datum triangle [] [vertex-count])]]]
        indices [[:first face] [:last face]]
        carrier #(core/datum owner [] [vertex-count face-count faces %1 %2])
        first [:variable :first]
        next [:variable :next]
        last [:variable :last]
        shared [:variable :edge]
        occurrence (fn [position oriented]
                     (core/datum "Membership.mem" [zero zero]
                            [edge-type edge-list (core/datum "List.instMembership" [zero] [edge-type])
                             (core/datum boundary [] [vertex-count [:apply faces position]]) oriented]))
        empty-walk (member "nil")
        step (member "cons")
        cases [{:constructor empty-walk :fields [[:first face]] :result [first first]}
               {:constructor step
                :fields [[:first face] [:next face] [:last face] [:edge edge-type]
                         [:first-occurrence (occurrence first shared)]
                         [:next-occurrence (occurrence next (core/datum reverse-edge [] [vertex-count shared]))]
                         [:tail (carrier next last)]]
                :result [first last] :children [{:indices [next last] :field 6}]}]
        inputs [["Nat" "Init.Prelude" 5] ["Fin" "Init.Prelude" 5] ["Membership.mem" "Init.Prelude" 1]
                [triangle stokes 5] [boundary stokes 1] [edge stokes 5] [reverse-edge stokes 1]]]
    (core/require-shape! (and (= dual-walk-module (get (:owners env) owner))
                         (core/original-indexed-inputs? env inputs)
                         (enumeration/original-membership? env pool)
                         (core/original-list-membership-instance? env)
                         (= [1 0 0] (:scalar ref)) (empty? levels)
                         (= [3 2 0] (mapv natural [nparams nindices nested]))
                         (= [owner] (names group)) (= [empty-walk step] (names constructors))
                         (shapes/matches? store (imports/type-id ref) levels
                                          (core/bind-schema :forall (into parameters indices) (core/type-sort zero))))
                    "unmatched_evidence" "dual face walk changes its original face bank, endpoints or carrier")
    (doseq [[ordinal {:keys [constructor fields result]}] (map-indexed vector cases)]
      (let [{:keys [ref store levels natural name]} (core/read-reference env (core/original-ref env family constructor 6))
            [_ parent index nparams nfields] (:fields ref)]
        (core/require-shape! (and (= [0] (:scalar ref)) (empty? levels) (= owner (name parent))
                             (= [ordinal 3 (count fields)] (mapv natural [index nparams nfields]))
                             (shapes/matches? store (imports/type-id ref) levels
                                              (core/bind-schema :forall (into parameters fields) (apply carrier result))))
                        "unmatched_evidence" "dual face walk constructor changes an original occurrence or endpoint")))
    (core/require-shape! (= [(member "rec")] (core/original-family-recursors env ref #{owner}))
                    "unmatched_evidence" "dual face walk changes its original recursor inventory")
    (assoc (core/indexed-recursor! env family {:description "dual face walk" :universe [] :original-levels []
                                       :elimination "Sort" :parameters parameters :indices indices
                                       :carrier carrier :cases cases})
           :pending_contracts ["admitted original face family, boundary edges and occurrence proofs"
                               "complete actual motive, constructor cases and execution dependencies"])))


(defn sewing-history-evidence [env family]
  (let [owner (:key family)
        key (partial core/named-key env)
        member #(key (str (names/render owner) "." %))
        {:keys [ref store levels natural names]} (core/read-reference env (core/original-ref env family owner 5))
        [_ nparams nindices group constructors nested] (:fields ref)
        pool (.-names ^purelib.artifacts.typed.Store (get-in env [:context :store]))
        stokes "Purelib.Topology.Polygon.Stokes"
        sewing "Purelib.Topology.Surface.Sewing.PolygonSewing"
        triangle (str stokes ".OrientedTriangle")
        boundary (str triangle ".boundary")
        edge (str stokes ".OrientedEdge")
        reverse-edge (str edge ".reverse")
        split (str sewing ".PolygonStokes.BoundarySplit")
        tree (key sewing-history-module)
        tree-leaf (key (str sewing-history-module ".leaf"))
        tree-join (key (str sewing-history-module ".join"))
        zero [:zero]
        nat (core/constant-schema "Nat" [])
        vertex-count [:variable :vertex-count]
        face-count [:variable :face-count]
        faces [:variable :faces]
        face (core/datum "Fin" [] [face-count])
        tree-type (core/datum tree [] [face-count])
        edge-type (core/datum edge [] [vertex-count])
        edge-list (core/datum "List" [zero] [edge-type])
        parameters [[:vertex-count nat] [:face-count nat]
                    [:faces [:forall :index face (core/datum triangle [] [vertex-count])]]]
        indices [[:tree tree-type] [:boundary edge-list] [:seams edge-list]]
        carrier #(core/datum owner [] [vertex-count face-count faces %1 %2 %3])
        split-at #(core/datum split [] [vertex-count %])
        split-field (fn [field boundary witness]
                      (core/datum (str split "." field) [] [vertex-count boundary witness]))
        length #(core/datum "List.length" [zero] [edge-type %])
        append-instance (core/datum "instHAppendOfAppend" [zero]
                               [edge-list (core/datum "List.instAppend" [zero] [edge-type])])
        append #(core/datum "HAppend.hAppend" [zero zero zero]
                       [edge-list edge-list edge-list append-instance %1 %2])
        index [:variable :index]
        first-tree [:variable :first-tree]
        second-tree [:variable :second-tree]
        first-boundary [:variable :first-boundary]
        second-boundary [:variable :second-boundary]
        first-seams [:variable :first-seams]
        second-seams [:variable :second-seams]
        first-child [first-tree first-boundary first-seams]
        second-child [second-tree second-boundary second-seams]
        first-split #(split-field % first-boundary [:variable :first-split])
        second-split #(split-field % second-boundary [:variable :second-split])
        first-edge (first-split "edge")
        selected-opposite (core/datum "Eq" [[:successor zero]]
                                 [edge-type (second-split "edge") (core/datum reverse-edge [] [vertex-count first-edge])])
        leaf (member "leaf")
        join (member "join")
        cases [{:constructor leaf :fields [[:index face]]
                :result [(core/datum tree-leaf [] [face-count index])
                         (core/datum boundary [] [vertex-count [:apply faces index]])
                         (core/datum "List.nil" [zero] [edge-type])]}
               {:constructor join
                :fields [[:first-tree tree-type] [:second-tree tree-type]
                         [:first-boundary edge-list] [:second-boundary edge-list]
                         [:first-seams edge-list] [:second-seams edge-list]
                         [:first-history (apply carrier first-child)] [:second-history (apply carrier second-child)]
                         [:first-split (split-at first-boundary)] [:second-split (split-at second-boundary)]
                         [:opposite selected-opposite]]
                :result [(core/datum tree-join [] [face-count first-tree second-tree
                                             (length (first-split "before")) (length (second-split "before"))])
                         (append (first-split "rest") (second-split "rest"))
                         (core/datum "List.cons" [zero] [edge-type first-edge (append first-seams second-seams)])]
                :children [{:indices first-child :field 6} {:indices second-child :field 7}]}]
        inputs [["Nat" "Init.Prelude" 5] ["Fin" "Init.Prelude" 5] ["Eq" "Init.Prelude" 5]
                ["List.length" "Init.Prelude" 1] ["HAppend.hAppend" "Init.Prelude" 1]
                ["instHAppendOfAppend" "Init.Prelude" 1] ["List.instAppend" "Init.Data.List.Basic" 1]
                [triangle stokes 5] [boundary stokes 1] [edge stokes 5] [reverse-edge stokes 1]
                [split sewing 5] [(str split ".before") sewing 1] [(str split ".edge") sewing 1]
                [(str split ".rest") sewing 1]]]
    (core/require-shape! (and (= sewing-history-module (get (:owners env) owner))
                         (core/original-indexed-inputs? env inputs)
                         (enumeration/original-list? env pool)
                         (= [1 0 0] (:scalar ref)) (empty? levels)
                         (= [3 3 0] (mapv natural [nparams nindices nested]))
                         (= [owner] (names group)) (= [leaf join] (names constructors))
                         (shapes/matches? store (imports/type-id ref) levels
                                          (core/bind-schema :forall (into parameters indices) [:sort zero])))
                    "unmatched_evidence" "sewing history changes its original face bank, indices or Prop carrier")
    (core/original-ref env family tree 5)
    (core/original-ref env family tree-leaf 6)
    (core/original-ref env family tree-join 6)
    (doseq [[ordinal {:keys [constructor fields result]}] (map-indexed vector cases)]
      (let [{:keys [ref store levels natural name]} (core/read-reference env (core/original-ref env family constructor 6))
            [_ parent index nparams nfields] (:fields ref)]
        (core/require-shape! (and (= [0] (:scalar ref)) (empty? levels) (= owner (name parent))
                             (= [ordinal 3 (count fields)] (mapv natural [index nparams nfields]))
                             (shapes/matches? store (imports/type-id ref) levels
                                              (core/bind-schema :forall (into parameters fields) (apply carrier result))))
                        "unmatched_evidence" "sewing history constructor changes an original seam, tree or ordered boundary")))
    (core/require-shape! (= [(member "rec")] (core/original-family-recursors env ref #{owner}))
                    "unmatched_evidence" "sewing history changes its original recursor inventory")
    (assoc (core/indexed-recursor! env family {:description "sewing history" :universe [] :original-levels []
                                       :elimination "Prop" :parameters parameters :indices indices
                                       :carrier carrier :cases cases})
           :pending_contracts ["admitted original sewing trees, face bank, occurrence splits and ordered list operations"
                               "complete actual motive and constructor-case proof dependencies"])))


(defn pair-vertex-join-evidence [env family]
  (let [owner (:key family)
        key (partial core/named-key env)
        ctor #(key (str (names/render owner) "." %))
        [refl start finish symm trans :as expected] (mapv ctor ["refl" "start" "finish" "symm" "trans"])
        {:keys [ref store levels natural names]} (core/read-reference env (core/original-ref env family owner 5))
        [_ nparams nindices group constructors nested] (:fields ref)
        pool (.-names ^purelib.artifacts.typed.Store (get-in env [:context :store]))
        zero [:zero]
        prop [:sort zero]
        nat (core/constant-schema "Nat" [])
        source [:variable :source-size]
        target [:variable :target-size]
        labels [:variable :labels]
        pairs [:variable :pairs]
        vertex (core/datum "Fin" [] [source])
        vertex-label (core/datum "Fin" [] [target])
        pair-name "Purelib.Topology.Surface.Word.ProjectedEdgePairs.ProjectedEdgePair"
        edge-name "Purelib.Topology.Polygon.Stokes.OrientedEdge"
        pair-parameters [source target labels]
        pair-type (core/datum pair-name [] pair-parameters)
        list-type (core/datum "List" [zero] [pair-type])
        parameters [[:source-size nat] [:target-size nat] [:labels [:forall nil vertex vertex-label]]
                    [:pairs list-type]]
        indices [[:first vertex] [:last vertex]]
        carrier #(core/datum owner [] [source target labels pairs %1 %2])
        pair [:variable :pair]
        member (core/datum "Membership.mem" [zero zero]
                      [pair-type list-type (core/datum "List.instMembership" [zero] [pair-type]) pairs pair])
        endpoint (fn [side endpoint]
                   (core/datum (str edge-name "." endpoint) []
                          [source (core/datum (str pair-name "." side) [] (conj pair-parameters pair))]))
        pair-fields [[:pair pair-type] [:member member]]
        first [:variable :first]
        middle [:variable :middle]
        last [:variable :last]
        cases [{:constructor refl :fields [[:first vertex]] :result [first first]}
               {:constructor start :fields pair-fields
                :result [(endpoint "first" "start") (endpoint "second" "finish")]}
               {:constructor finish :fields pair-fields
                :result [(endpoint "first" "finish") (endpoint "second" "start")]}
               {:constructor symm
                :fields [[:first vertex] [:last vertex] [:subproof (carrier first last)]]
                :result [last first] :children [{:indices [first last] :field 2}]}
               {:constructor trans
                :fields [[:first vertex] [:middle vertex] [:last vertex]
                         [:first-proof (carrier first middle)] [:last-proof (carrier middle last)]]
                :result [first last]
                :children [{:indices [first middle] :field 3} {:indices [middle last] :field 4}]}]
        pair-owner "Purelib.Topology.Surface.Word.ProjectedEdgePairs"
        edge-owner "Purelib.Topology.Polygon.Stokes"
        inputs [["Nat" "Init.Prelude" 5] ["Fin" "Init.Prelude" 5] ["Membership.mem" "Init.Prelude" 1]
                [pair-name pair-owner 5]
                [(str pair-name ".first") pair-owner 1] [(str pair-name ".second") pair-owner 1]
                [edge-name edge-owner 5]
                [(str edge-name ".start") edge-owner 1] [(str edge-name ".finish") edge-owner 1]]]
    (core/require-shape! (and (= pair-vertex-join-module (get (:owners env) owner))
                         (core/original-indexed-inputs? env inputs)
                         (enumeration/original-membership? env pool)
                         (core/original-list-membership-instance? env)
                         (= [1 0 0] (:scalar ref)) (empty? levels)
                         (= [4 2 0] (mapv natural [nparams nindices nested]))
                         (= [owner] (names group)) (= expected (names constructors))
                         (shapes/matches? store (imports/type-id ref) levels
                                          (core/bind-schema :forall (into parameters indices) prop)))
                    "unmatched_evidence" "pair vertex join changes its original labels, pairs or vertex indices")
    (doseq [[ordinal {:keys [constructor fields result]}] (map-indexed vector cases)]
      (let [{:keys [ref store levels natural name]} (core/read-reference env (core/original-ref env family constructor 6))
            [_ parent index nparams nfields] (:fields ref)]
        (core/require-shape! (and (= [0] (:scalar ref)) (empty? levels) (= owner (name parent))
                             (= [ordinal 4 (count fields)] (mapv natural [index nparams nfields]))
                             (shapes/matches? store (imports/type-id ref) levels
                                              (core/bind-schema :forall (into parameters fields) (apply carrier result))))
                        "unmatched_evidence"
                        "pair vertex join constructor changes its original endpoints or subproof")))
    (core/require-shape! (= [(ctor "rec")] (core/original-family-recursors env ref #{owner}))
                    "unmatched_evidence" "pair vertex join changes its original recursor inventory")
    (assoc (core/indexed-recursor! env family {:description "pair vertex join" :universe [] :original-levels []
                                         :elimination "Prop" :parameters parameters :indices indices
                                         :carrier carrier :cases cases})
           :pending_contracts ["admitted original vertex indices, labels, retained pairs and membership proofs"
                               "complete actual motive and constructor-case proof dependencies"])))

;; Conforming.cut retains these same integral split fields before its own incidence data.

(defn- integral-cut-layout [integral-tree]
  (let [box-name "Purelib.Geometry.Rational.Box"
        cut-name (str box-name ".CoordinateCut")
        child-name (str cut-name ".child")
        family-name (str box-name ".PolynomialBoundary.Family")
        meaning-name (str family-name ".Integrates")
        canonical-name "Purelib.Data.Gaussian.Basic.Canonical"
        program-name "Purelib.Integration.Program.Gaussian.Cached.Basic.CachedProgram"
        rational-name "Purelib.Data.Rat.Fraction.Rational"
        zero-name "Purelib.Data.Rat.Fraction.instZeroRational"
        sparse-name "Purelib.Polynomial.Multivariate.Sparse"
        canonical (core/constant-schema canonical-name [])
        box (core/constant-schema box-name [])
        program (core/constant-schema program-name [])
        rational (core/constant-schema rational-name [])
        nat (core/constant-schema "Nat" [])
        two (shapes/nat-numeral 2)
        bound (core/datum "Fin" [] [two])
        nonzero (core/datum "Purelib.Data.Nat.successorNeZero" [] [(shapes/nat-numeral 1)])
        position (fn [n]
                   (let [literal [:nat-literal n]]
                     (core/datum "OfNat.ofNat" [[:zero]]
                            [bound literal (core/datum "Fin.instOfNat" [] [two nonzero literal])])))
        coefficients [:forall :degree nat (core/datum sparse-name []
                                                  [rational (core/constant-schema zero-name []) two])]
        source [:variable :source]
        root [:variable :box]
        parent [:variable :parent]
        first-program [:variable :first-program]
        last-program [:variable :last-program]
        cut [:variable :cut]
        child #(core/datum child-name [] [root cut (position %)])
        first-box (child 0)
        last-box (child 1)
        polynomial-family #(core/datum family-name [] [%1 [:variable %2] [:variable %3]])
        meaning #(core/datum meaning-name [] [%1 [:variable %2] [:variable %3] [:variable %4]
                                         source [:variable %5] %6])
        parameters [[:source [:forall :point canonical rational]]]
        indices [[:box box] [:parent program]]
        carrier #(core/datum integral-tree [] [source %1 %2])
        split-fields [[:box box] [:parent program] [:first-program program] [:last-program program]
                     [:cut (core/datum cut-name [] [root])]
                     [:horizontal coefficients] [:vertical coefficients]
                     [:first-horizontal coefficients] [:first-vertical coefficients]
                     [:last-horizontal coefficients] [:last-vertical coefficients]
                     [:parent-family (polynomial-family root :horizontal :vertical)]
                     [:first-family (polynomial-family first-box :first-horizontal :first-vertical)]
                     [:last-family (polynomial-family last-box :last-horizontal :last-vertical)]
                     [:scale rational] [:first-scale rational] [:last-scale rational]
                     [:parent-meaning (meaning root :horizontal :vertical :parent-family :scale parent)]
                     [:first-meaning (meaning first-box :first-horizontal :first-vertical
                                              :first-family :first-scale first-program)]
                     [:last-meaning (meaning last-box :last-horizontal :last-vertical
                                             :last-family :last-scale last-program)]
                     [:first-tree (carrier first-box first-program)] [:last-tree (carrier last-box last-program)]]
        inputs [[box-name (str box-name ".Basic") 5]
                [canonical-name "Purelib.Data.Gaussian.Basic" 5]
                [rational-name "Purelib.Data.Rat.Fraction" 5]
                [zero-name "Purelib.Data.Rat.Fraction.Arithmetic" 1]
                [program-name "Purelib.Integration.Program.Gaussian.Cached.Basic" 1]
                [cut-name (str box-name ".Subdivision.Coordinate") 5]
                [child-name (str box-name ".Subdivision.Coordinate") 1]
                [sparse-name "Purelib.Polynomial.Multivariate.Sparse" 5]
                [family-name (str box-name ".Polynomial.Program") 1]
                [meaning-name (str box-name ".Polynomial.Integral") 5]
                ["Nat" "Init.Prelude" 5] ["Fin" "Init.Prelude" 5] ["OfNat.ofNat" "Init.Prelude" 1]
                ["instOfNatNat" "Init.Prelude" 1] ["Fin.instOfNat" "Init.Data.Fin.Basic" 1]
                ["Purelib.Data.Nat.successorNeZero" "Purelib.Data.Nat.Order" 2]]]
    {:parameters parameters :indices indices :carrier carrier :split-fields split-fields
     :box box :program program :nat nat :canonical canonical :first-box first-box :last-box last-box
     :inputs inputs}))


(defn integral-cut-tree-evidence [env family]
  (let [owner (:key family)
        key (partial core/named-key env)
        ctor #(key (str integral-cut-tree-name "." %))
        [leaf split :as expected-constructors] (mapv ctor ["leaf" "split"])
        {:keys [ref store levels natural names]} (core/read-reference env (core/original-ref env family owner 5))
        [_ nparams nindices group constructors nested] (:fields ref)
        {:keys [parameters indices carrier split-fields first-box last-box inputs]} (integral-cut-layout owner)
        root [:variable :box]
        parent [:variable :parent]
        cases [{:constructor leaf :fields indices :result [root parent]}
               {:constructor split :fields split-fields :result [root parent]
                :children [{:indices [first-box [:variable :first-program]] :field 20}
                           {:indices [last-box [:variable :last-program]] :field 21}]}]]
    (core/require-shape! (and (= integral-cut-tree-module (get (:owners env) owner))
                         (core/original-indexed-inputs? env inputs)
                         (= [1 0 0] (:scalar ref)) (empty? levels)
                         (= [1 2 0] (mapv natural [nparams nindices nested]))
                         (= [owner] (names group)) (= expected-constructors (names constructors))
                         (shapes/matches? store (imports/type-id ref) levels
                                          (core/bind-schema :forall (into parameters indices) (core/type-sort [:zero]))))
                    "unmatched_evidence" "integral cut tree changes its original source or indexed carrier")
    (doseq [[ordinal {:keys [constructor fields result]}] (map-indexed vector cases)]
      (let [{:keys [ref store levels natural name]} (core/read-reference env (core/original-ref env family constructor 6))
            [_ parent index nparams nfields] (:fields ref)]
        (core/require-shape! (and (= [0] (:scalar ref)) (= owner (name parent)) (empty? levels)
                             (= [ordinal 1 (count fields)] (mapv natural [index nparams nfields]))
                             (shapes/matches? store (imports/type-id ref) levels
                                              (core/bind-schema :forall (into parameters fields) (apply carrier result))))
                        "unmatched_evidence" "integral cut tree constructor changes an original box, program or certificate")))
    (core/require-shape! (= [(ctor "rec")] (core/original-family-recursors env ref #{owner}))
                    "unmatched_evidence" "integral cut tree changes its original recursor inventory")
    (assoc (core/indexed-recursor! env family {:description "integral cut tree" :universe [] :original-levels []
                                         :elimination "Sort" :parameters parameters :indices indices
                                         :carrier carrier :cases cases})
           :pending_contracts ["admitted actual source, cut and ordered child box operations"
                               "admitted polynomial families, cached programs and integration certificates"
                               "complete actual motive, constructor cases and execution dependencies"])))


(defn conforming-cut-tree-evidence [env family]
  (let [owner (:key family)
        key (partial core/named-key env)
        ctor #(key (str integral-cut-tree-name ".Conforming." %))
        [disk fan cut relabel :as expected-constructors] (mapv ctor ["disk" "fan" "cut" "relabel"])
        {:keys [ref store levels natural names]} (core/read-reference env (core/original-ref env family owner 5))
        [_ nparams nindices group constructors nested] (:fields ref)
        {:keys [parameters split-fields first-box last-box inputs box program nat canonical]
         integral-tree :carrier} (integral-cut-layout (key integral-cut-tree-name))
        pool (.-names ^purelib.artifacts.typed.Store (get-in env [:context :store]))
        ground [[:zero]]
        stokes "Purelib.Topology.Polygon.Stokes"
        triangulation-name (str stokes ".Triangulation")
        edge-name (str stokes ".OrientedEdge")
        disk-name "Purelib.Topology.Surface.Triangulation.Quadrilateral.disk"
        strict-name "Purelib.Geometry.Rational.Box.StrictContains"
        successor-name "Purelib.Data.Fin.Cyclic.Predecessor.cyclicSuccessor"
        bijection-name "Purelib.Data.Fin.Bijection"
        four-banks (str integral-cut-tree-name ".FourBanks")
        matched-cut (str integral-cut-tree-name ".MatchedCut")
        sewing-triangulation (str triangulation-name ".IntervalSewing.triangulation")
        source [:variable :source]
        root [:variable :box]
        parent [:variable :parent]
        tree [:variable :tree]
        vertices [:variable :vertices]
        faces [:variable :faces]
        original [:variable :original]
        banks [:variable :banks]
        result [:variable :result]
        triangulation #(core/datum triangulation-name [] [%1 %2])
        incidence #(core/datum four-banks [] [%1 %2 %3 %4])
        bounded #(core/datum "Fin" [] [%])
        edges #(core/datum "List" ground [(core/datum edge-name [] [%])])
        equality #(core/datum "Eq" [[:successor [:zero]]] [%1 %2 %3])
        plus #(core/datum "HAdd.hAdd" [[:zero] [:zero] [:zero]]
                     [nat nat nat (core/datum "instHAdd" ground [nat (core/constant-schema "instAddNat" [])]) %1 %2])
        indices [[:box box] [:parent program] [:tree (integral-tree root parent)]
                 [:vertices nat] [:faces nat] [:owner (triangulation vertices faces)]
                 [:banks (incidence root vertices faces [:variable :owner])]]
        carrier (fn [& indices] (core/datum owner [] (into [source] indices)))
        leaf-tree (core/datum (str integral-cut-tree-name ".leaf") [] [source root parent])
        disk-vertices (shapes/nat-numeral 4)
        disk-faces (shapes/nat-numeral 2)
        disk-owner (core/constant-schema disk-name [])
        fan-vertices (shapes/nat-add-one [:variable :count])
        fan-edge (core/datum edge-name [] [fan-vertices])
        boundary [:variable :boundary]
        length (core/datum "List.length" ground [fan-edge boundary])
        positive [:variable :positive]
        index [:variable :index]
        next (core/datum successor-name [] [length positive index])
        edge-at #(core/datum "List.get" ground [fan-edge boundary %])
        joined [:forall :index (bounded length)
                (equality (bounded fan-vertices)
                          (core/datum (str edge-name ".finish") [] [fan-vertices (edge-at index)])
                          (core/datum (str edge-name ".start") [] [fan-vertices (edge-at next)]))]
        center [:variable :center]
        fan-owner (core/datum (str triangulation-name ".ofBoundaryFan") []
                         [fan-vertices center boundary positive [:variable :joined]])
        coordinates #(core/datum (str four-banks ".coordinate") [] %)
        side-word #(core/datum (str four-banks ".side") [] %)
        sides (shapes/nat-numeral 4)
        segments [:variable :segments]
        first-vertices [:variable :first-vertices]
        last-vertices [:variable :last-vertices]
        first-faces [:variable :first-faces]
        last-faces [:variable :last-faces]
        first-owner [:variable :first-owner]
        last-owner [:variable :last-owner]
        left [:variable :left]
        right [:variable :right]
        seam-vertices (shapes/nat-add-one segments)
        left-size (plus seam-vertices first-vertices)
        right-size (plus seam-vertices last-vertices)
        cut-left [first-box [:variable :first-program] [:variable :first-tree] left-size first-faces first-owner left]
        cut-right [last-box [:variable :last-program] [:variable :last-tree] right-size last-faces last-owner right]
        sewing-inputs [segments first-vertices last-vertices first-faces last-faces first-owner last-owner]
        match-inputs (into [root [:variable :cut]] (conj sewing-inputs left right))
        saved-match (conj match-inputs [:variable :matched])
        saved-sewing (core/datum (str matched-cut ".sewing") [] saved-match)
        sewn-owner (core/datum sewing-triangulation [] (conj sewing-inputs saved-sewing))
        sewn-banks (core/datum (str matched-cut ".result") [] saved-match)
        split-tree (core/datum (str integral-cut-tree-name ".split") [] (into [source] (core/binder-values split-fields)))
        prior [root parent tree vertices faces original banks]
        forward (core/datum (str bijection-name ".forward") [] [vertices vertices [:variable :relabeling]])
        mapped (core/datum (str triangulation-name ".map") [] [vertices vertices faces forward original])
        mapped-edge (core/datum (str edge-name ".map") [] [vertices vertices forward])
        cases [{:constructor disk
                :fields [[:box box] [:parent program]
                         [:banks (incidence root disk-vertices disk-faces disk-owner)]]
                :result [root parent leaf-tree disk-vertices disk-faces disk-owner banks]}
               {:constructor fan
                :fields [[:box box] [:parent program] [:count nat] [:center (bounded fan-vertices)]
                         [:boundary (edges fan-vertices)] [:size (equality nat length [:variable :count])]
                         [:positive (core/datum "LT.lt" ground
                                           [nat (core/constant-schema "instLTNat" []) (shapes/nat-numeral 0) length])]
                         [:joined joined] [:banks (incidence root fan-vertices length fan-owner)]
                         [:center-inside (core/datum strict-name []
                                                [root (coordinates [root fan-vertices length fan-owner banks center])])]]
                :result [root parent leaf-tree fan-vertices length fan-owner banks]}
               {:constructor cut
                :fields (into split-fields
                              [[:segments nat] [:first-vertices nat] [:last-vertices nat] [:first-faces nat] [:last-faces nat]
                               [:first-owner (triangulation left-size first-faces)]
                               [:last-owner (triangulation right-size last-faces)]
                               [:left (incidence first-box left-size first-faces first-owner)]
                               [:right (incidence last-box right-size last-faces last-owner)]
                               [:first-topology (apply carrier cut-left)] [:last-topology (apply carrier cut-right)]
                               [:matched (core/datum matched-cut [] match-inputs)]])
                :result [root parent split-tree (plus seam-vertices (plus first-vertices last-vertices))
                         (plus first-faces last-faces) sewn-owner sewn-banks]
                :children [{:indices cut-left :field 31} {:indices cut-right :field 32}]}
               {:constructor relabel
                :fields [[:box box] [:parent program] [:tree (integral-tree root parent)] [:vertices nat] [:faces nat]
                         [:original (triangulation vertices faces)] [:banks (incidence root vertices faces original)]
                         [:prior (apply carrier prior)] [:relabeling (core/datum bijection-name [] [vertices vertices])]
                         [:result (incidence root vertices faces mapped)]
                         [:coordinates
                          [:forall :index (bounded vertices)
                           (equality canonical
                                     (coordinates [root vertices faces mapped result [:apply forward index]])
                                     (coordinates [root vertices faces original banks index]))]]
                         [:sides
                          [:forall :side (bounded sides)
                           (equality (edges vertices)
                                     (side-word [root vertices faces mapped result [:variable :side]])
                                     (core/datum "List.map" [[:zero] [:zero]]
                                            [(core/datum edge-name [] [vertices]) (core/datum edge-name [] [vertices])
                                             mapped-edge
                                             (side-word [root vertices faces original banks [:variable :side]])]))]]]
                :result [root parent tree vertices faces mapped result]
                :children [{:indices prior :field 7}]}]
        inputs (into inputs
                     [[integral-cut-tree-name integral-cut-tree-module 5]
                      [(str integral-cut-tree-name ".leaf") integral-cut-tree-module 6]
                      [(str integral-cut-tree-name ".split") integral-cut-tree-module 6]
                      [triangulation-name stokes 5] [edge-name stokes 5]
                      [(str edge-name ".start") stokes 1] [(str edge-name ".finish") stokes 1]
                      [(str edge-name ".map") (str stokes ".Relabeling") 1]
                      [(str triangulation-name ".map") (str stokes ".Relabeling") 1]
                      [(str triangulation-name ".ofBoundaryFan") (str stokes ".BoundaryFan") 1]
                      [sewing-triangulation "Purelib.Topology.Surface.Sewing.Interval" 1]
                      [disk-name "Purelib.Topology.Surface.Triangulation.Quadrilateral" 1]
                      [strict-name "Purelib.Geometry.Rational.Box.Basic" 1]
                      [successor-name "Purelib.Data.Fin.Cyclic.Predecessor" 1]
                      [bijection-name "Purelib.Data.Fin.Bijection.Basic" 5]
                      [(str bijection-name ".forward") "Purelib.Data.Fin.Bijection.Basic" 1]
                      [four-banks conforming-cut-tree-module 5]
                      [(str four-banks ".coordinate") conforming-cut-tree-module 1]
                      [(str four-banks ".side") conforming-cut-tree-module 1]
                      [matched-cut conforming-cut-tree-module 5]
                      [(str matched-cut ".sewing") conforming-cut-tree-module 1]
                      [(str matched-cut ".result") conforming-cut-tree-module 1]
                      ["Eq" "Init.Prelude" 5] ["LT.lt" "Init.Prelude" 1] ["instLTNat" "Init.Prelude" 1]
                      ["HAdd.hAdd" "Init.Prelude" 1] ["instHAdd" "Init.Prelude" 1] ["instAddNat" "Init.Prelude" 1]
                      ["List.length" "Init.Prelude" 1] ["List.get" "Init.Prelude" 1] ["List.map" "Init.Prelude" 1]])]
    (core/require-shape! (and (= conforming-cut-tree-module (get (:owners env) owner))
                         (core/original-indexed-inputs? env inputs)
                         (enumeration/original-list? env pool)
                         (= [1 0 0] (:scalar ref)) (empty? levels)
                         (= [1 7 0] (mapv natural [nparams nindices nested]))
                         (= [owner] (names group)) (= expected-constructors (names constructors))
                         (shapes/matches? store (imports/type-id ref) levels
                                          (core/bind-schema :forall (into parameters indices) (core/type-sort [:zero]))))
                    "unmatched_evidence" "conforming cut tree changes its original source or indexed carrier")
    (doseq [[ordinal {:keys [constructor fields result]}] (map-indexed vector cases)]
      (let [{:keys [ref store levels natural name]} (core/read-reference env (core/original-ref env family constructor 6))
            [_ parent index nparams nfields] (:fields ref)]
        (core/require-shape! (and (= [0] (:scalar ref)) (= owner (name parent)) (empty? levels)
                             (= [ordinal 1 (count fields)] (mapv natural [index nparams nfields]))
                             (shapes/matches? store (imports/type-id ref) levels
                                              (core/bind-schema :forall (into parameters fields) (apply carrier result))))
                        "unmatched_evidence" "conforming cut tree constructor changes an original incidence or index")))
    (core/require-shape! (= [(ctor "rec")] (core/original-family-recursors env ref #{owner}))
                    "unmatched_evidence" "conforming cut tree changes its original recursor inventory")
    (assoc (core/indexed-recursor! env family {:description "conforming cut tree" :universe [] :original-levels []
                                         :elimination "Sort" :parameters parameters :indices indices
                                         :carrier carrier :cases cases})
           :pending_contracts ["admitted original integral tree, triangulations and finite incidence banks"
                               "admitted fan, sewing and relabeling operations and their original witnesses"
                               "complete actual motive, constructor cases and execution dependencies"])))


(defn corner-refinement-evidence [env family]
  (let [owner (:key family)
        key (partial core/named-key env)
        ctor #(key (str corner-refinement-module ".Corner." %))
        [original cut permute :as constructors-expected] (mapv ctor ["original" "cut" "permute"])
        {:keys [ref store levels natural names]} (core/read-reference env (core/original-ref env family owner 5))
        [_ nparams nindices group constructors nested] (:fields ref)
        pool (.-names ^purelib.artifacts.typed.Store (get-in env [:context :store]))
        ground [[:zero]]
        occurrence [:variable :occurrence-type]
        forms [:variable :forms]
        sectors [:variable :sectors]
        form [:variable :form]
        rational (core/constant-schema "Purelib.Data.Rat.Fraction.Rational" [])
        gram (core/datum "Purelib.Geometry.Plane.Metric.Gram" ground
                    [rational (core/constant-schema "Purelib.Data.Rat.Fraction.instExplicitField" [])])
        sector #(core/datum "Purelib.Geometry.Triangles.Metric.Sector" [] [%])
        sector-at #(core/datum "Purelib.Geometry.Triangles.Metric.Sector.ofCorner" [] (into [form] %))
        point (core/datum "Purelib.Geometry.Plane.Point" ground [rational])
        metric-corner #(core/datum "Purelib.Geometry.Triangles.Metric.Corner" [] (into [form] %))
        list-type (core/datum "List" ground [occurrence])
        parameters [[:occurrence-type (core/type-sort [:zero])]
                    [:forms [:forall :occurrence occurrence gram]]
                    [:sectors [:forall :occurrence occurrence (sector [:apply forms [:variable :occurrence]])]]
                    [:form gram]]
        indices [[:sector (sector form)] [:occurrences list-type]]
        carrier #(core/datum owner [] [occurrence forms sectors form %1 %2])
        original-sector [:variable :sector]
        original-occurrence [:variable :occurrence]
        singleton (core/datum "List.cons" ground [occurrence original-occurrence (core/datum "List.nil" ground [occurrence])])
        isometry (core/datum "Purelib.Geometry.Triangles.Metric.Sector.Isometry" []
                        [form [:apply forms original-occurrence] original-sector [:apply sectors original-occurrence]])
        base [:variable :base]
        start [:variable :start]
        finish [:variable :finish]
        middle [:variable :middle]
        before [:variable :before]
        after [:variable :after]
        source-sector (sector-at [base start finish [:variable :corner]])
        initial-sector (sector-at [base start middle [:variable :initial]])
        terminal-sector (sector-at [base middle finish [:variable :terminal]])
        append-instance (core/datum "instHAppendOfAppend" ground [list-type (core/datum "List.instAppend" ground [occurrence])])
        appended (core/datum "HAppend.hAppend" [[:zero] [:zero] [:zero]]
                        [list-type list-type list-type append-instance before after])
        ordering (core/datum "List.Perm" ground [occurrence before after])
        cases [{:constructor original
                :fields [[:sector (sector form)] [:occurrence occurrence] [:chart isometry]]
                :result [original-sector singleton]}
               {:constructor cut
                :fields [[:base point] [:start point] [:finish point] [:middle point]
                         [:corner (metric-corner [base start finish])]
                         [:initial (metric-corner [base start middle])]
                         [:terminal (metric-corner [base middle finish])]
                         [:before list-type] [:after list-type]
                         [:first-cut (carrier initial-sector before)] [:last-cut (carrier terminal-sector after)]]
                :result [source-sector appended]
                :children [{:indices [initial-sector before] :field 9}
                           {:indices [terminal-sector after] :field 10}]}
               {:constructor permute
                :fields [[:sector (sector form)] [:before list-type] [:after list-type]
                         [:original (carrier original-sector before)] [:ordering ordering]]
                :result [original-sector after]
                :children [{:indices [original-sector before] :field 3}]}]
        inputs [["Purelib.Geometry.Plane.Metric.Gram" "Purelib.Geometry.Plane.Metric.Gram" 5]
                ["Purelib.Data.Rat.Fraction.Rational" "Purelib.Data.Rat.Fraction" 5]
                ["Purelib.Data.Rat.Fraction.instExplicitField" "Purelib.Data.Rat.Fraction.Field" 1]
                ["Purelib.Geometry.Plane.Point" "Purelib.Geometry.Plane.Point.Basic" 5]
                ["Purelib.Geometry.Triangles.Metric.Corner" "Purelib.Geometry.Triangles.Metric" 5]
                ["Purelib.Geometry.Triangles.Metric.Sector" "Purelib.Geometry.Triangles.Metric.Refinement" 5]
                ["Purelib.Geometry.Triangles.Metric.Sector.ofCorner" "Purelib.Geometry.Triangles.Metric.Refinement" 1]
                ["Purelib.Geometry.Triangles.Metric.Sector.Isometry" "Purelib.Geometry.Triangles.Metric.Sector" 5]
                ["HAppend.hAppend" "Init.Prelude" 1]
                ["instHAppendOfAppend" "Init.Prelude" 1]
                ["List.instAppend" "Init.Data.List.Basic" 1]
                ["List.Perm" "Init.Data.List.Basic" 5]]]
    (core/require-shape! (and (= corner-refinement-module (get (:owners env) owner))
                         (enumeration/original-list? env pool)
                         (every? (fn [[name module kind]]
                                   (let [key (key name)
                                         actual (get (:by-name env) key)]
                                     (and (= module (get (:owners env) key)) (= kind (:kind actual))
                                          (identical? (:module actual) (get-in env [:state module :module])))))
                                 inputs)
                         (= [1 0 0] (:scalar ref)) (empty? levels)
                         (= [4 2 0] (mapv natural [nparams nindices nested]))
                         (= [owner] (names group)) (= constructors-expected (names constructors))
                         (shapes/matches? store (imports/type-id ref) levels
                                          (core/bind-schema :forall (into parameters indices) (core/type-sort [:zero]))))
                    "unmatched_evidence" "corner refinement changes its original form, sector or occurrence family")
    (doseq [[ordinal {:keys [constructor fields result]}] (map-indexed vector cases)]
      (let [{:keys [ref store levels natural name]} (core/read-reference env (core/original-ref env family constructor 6))
            [_ parent index nparams nfields] (:fields ref)]
        (core/require-shape! (and (= [0] (:scalar ref)) (empty? levels) (= owner (name parent))
                             (= [ordinal 4 (count fields)] (mapv natural [index nparams nfields]))
                             (shapes/matches? store (imports/type-id ref) levels
                                              (core/bind-schema :forall (into parameters fields) (apply carrier result))))
                        "unmatched_evidence" "corner refinement constructor changes an original child sector or occurrence list")))
    (core/require-shape! (= [(ctor "rec")] (core/original-family-recursors env ref #{owner}))
                    "unmatched_evidence" "corner refinement changes its original recursor inventory")
    (assoc (core/indexed-recursor! env family {:description "corner refinement" :universe [] :original-levels []
                                         :elimination "Sort" :parameters parameters :indices indices
                                         :carrier carrier :cases cases})
           :pending_contracts ["admitted original Gram, corner, isometry and occurrence instances"
                               "admitted ordered occurrence concatenation and permutation proof"
                               "complete actual motive, constructor cases and execution dependencies"])))


(defn- dual-replay-step! [env family]
  (let [step-name (str dual-replay-module ".DualStep")
        step (core/named-key env step-name)
        mk (core/named-key env (str step-name ".mk"))
        {:keys [ref store levels natural names]} (core/read-reference env (core/original-ref env family step 5))
        [_ nparams nindices group constructors nested] (:fields ref)
        nat (core/constant-schema "Nat" [])
        face-count [:variable :face-count]
        face (core/datum "Fin" [] [face-count])
        step-type (core/datum step [] [face-count])
        parameters [[:face-count nat]]
        fields [["next" face] ["firstPosition" nat] ["nextPosition" nat]]
        projection-params (conj parameters [:step step-type])]
    (core/require-shape! (and (= [0 0 0] (:scalar ref)) (empty? levels)
                         (= [1 0 0] (mapv natural [nparams nindices nested]))
                         (= [step] (names group)) (= [mk] (names constructors))
                         (shapes/matches? store (imports/type-id ref) levels
                                          (core/bind-schema :forall parameters (core/type-sort [:zero]))))
                    "unmatched_evidence" "dual replay step changes its original face count or carrier")
    (let [{:keys [ref store levels natural name]} (core/read-reference env (core/original-ref env family mk 6))
          [_ parent ordinal nparams nfields] (:fields ref)]
      (core/require-shape! (and (= [0] (:scalar ref)) (= step (name parent)) (empty? levels)
                           (= [0 1 (count fields)] (mapv natural [ordinal nparams nfields]))
                           (shapes/matches? store (imports/type-id ref) levels
                                            (core/bind-schema :forall (into parameters fields) step-type)))
                      "unmatched_evidence" "dual replay step changes its original stored face or positions"))
    (doseq [[index [field type]] (map-indexed vector fields)]
      (let [projection (core/named-key env (str step-name "." field))
            {:keys [ref store levels]} (core/read-reference env (core/original-ref env family projection 1))]
        (core/require-shape! (and (= [1] (:scalar ref)) (empty? levels)
                             (shapes/matches? store (imports/type-id ref) levels
                                              (core/bind-schema :forall projection-params type))
                             (shapes/matches? store (contracts/body-id ref) levels
                                              (core/bind-schema :lambda projection-params
                                                           [:projection step-name index [:variable :step]])))
                        "unmatched_evidence" "dual replay step projection changes an original stored field")))))


(defn dual-replay-evidence [env family]
  (let [owner (:key family)
        member #(core/named-key env (str (names/render owner) "." %))
        {:keys [ref store levels natural names]} (core/read-reference env (core/original-ref env family owner 5))
        [_ nparams nindices group constructors nested] (:fields ref)
        pool (.-names ^purelib.artifacts.typed.Store (get-in env [:context :store]))
        stokes "Purelib.Topology.Polygon.Stokes"
        sewing "Purelib.Topology.Surface.Sewing.PolygonSewing"
        triangle (str stokes ".OrientedTriangle")
        boundary (str triangle ".boundary")
        edge (str stokes ".OrientedEdge")
        reverse-edge (str edge ".reverse")
        split (str sewing ".PolygonStokes.BoundarySplit")
        positioned (str split ".Positioned")
        invalid-position (str split ".InvalidPosition")
        split-at (str positioned ".split")
        split-edge (str split ".edge")
        step-name (str dual-replay-module ".DualStep")
        zero [:zero]
        nat (core/constant-schema "Nat" [])
        vertex-count [:variable :vertex-count]
        face-count [:variable :face-count]
        faces [:variable :faces]
        face (core/datum "Fin" [] [face-count])
        step-type (core/datum step-name [] [face-count])
        raw-steps (core/datum "List" [zero] [step-type])
        edge-type (core/datum edge [] [vertex-count])
        parameters [[:vertex-count nat] [:face-count nat]
                    [:faces [:forall :index face (core/datum triangle [] [vertex-count])]]]
        indices [[:first face] [:last face] [:steps raw-steps]]
        carrier #(core/datum owner [] [vertex-count face-count faces %1 %2 %3])
        first [:variable :first]
        last [:variable :last]
        step [:variable :step]
        remaining [:variable :remaining]
        stored #(core/datum (str step-name "." %) [] [face-count step])
        next (stored "next")
        boundary-at #(core/datum boundary [] [vertex-count [:apply faces %]])
        first-index [vertex-count (boundary-at first) (stored "firstPosition")]
        next-index [vertex-count (boundary-at next) (stored "nextPosition")]
        position-edge (fn [[count boundary :as index] occurrence]
                        (core/datum split-edge [] [count boundary (core/datum split-at [] (conj index occurrence))]))
        first-edge (position-edge first-index [:variable :first-at])
        next-edge (position-edge next-index [:variable :next-at])
        reversed-first (core/datum reverse-edge [] [vertex-count first-edge])
        relation (fn [predicate type left right]
                   (core/datum predicate [[:successor zero]] [type left right]))
        end-fields [[:first face] [:last face]]
        step-fields (into end-fields [[:step step-type] [:remaining raw-steps]])
        first-at [:first-at (core/datum positioned [] first-index)]
        both-at (into step-fields [first-at [:next-at (core/datum positioned [] next-index)]])
        step-result [first last (core/datum "List.cons" [zero] [step-type step remaining])]
        [endpoint first-position next-position orientation tail :as expected]
        (mapv member ["endpoint" "firstPosition" "nextPosition" "orientation" "tail"])
        cases [{:constructor endpoint
                :fields (conj end-fields [:different (relation "Ne" face first last)])
                :result [first last (core/datum "List.nil" [zero] [step-type])]}
               {:constructor first-position
                :fields (conj step-fields [:invalid (core/datum invalid-position [] first-index)])
                :result step-result}
               {:constructor next-position
                :fields (into step-fields [first-at [:invalid (core/datum invalid-position [] next-index)]])
                :result step-result}
               {:constructor orientation
                :fields (conj both-at [:not-opposite (relation "Ne" edge-type next-edge reversed-first)])
                :result step-result}
               {:constructor tail
                :fields (into both-at [[:opposite (relation "Eq" edge-type next-edge reversed-first)]
                                       [:failure (carrier next last remaining)]])
                :result step-result :children [{:indices [next last remaining] :field 7}]}]
        inputs [["Nat" "Init.Prelude" 5] ["Fin" "Init.Prelude" 5]
                [triangle stokes 5] [boundary stokes 1] [edge stokes 5] [reverse-edge stokes 1]
                [split sewing 5] [split-edge sewing 1] [positioned sewing 5] [split-at sewing 1]
                [invalid-position sewing 5]]]
    (core/require-shape! (and (= dual-replay-module (get (:owners env) owner))
                         (core/original-indexed-inputs? env inputs)
                         (enumeration/original-list? env pool)
                         (= [1 0 0] (:scalar ref)) (empty? levels)
                         (= [3 3 0] (mapv natural [nparams nindices nested]))
                         (= [owner] (names group)) (= expected (names constructors))
                         (shapes/matches? store (imports/type-id ref) levels
                                          (core/bind-schema :forall (into parameters indices) (core/type-sort zero))))
                    "unmatched_evidence" "dual replay failure changes its original face bank, endpoints or raw path")
    (dual-replay-step! env family)
    (doseq [[ordinal {:keys [constructor fields result]}] (map-indexed vector cases)]
      (let [{:keys [ref store levels natural name]} (core/read-reference env (core/original-ref env family constructor 6))
            [_ parent index nparams nfields] (:fields ref)]
        (core/require-shape! (and (= [0] (:scalar ref)) (empty? levels) (= owner (name parent))
                             (= [ordinal 3 (count fields)] (mapv natural [index nparams nfields]))
                             (shapes/matches? store (imports/type-id ref) levels
                                              (core/bind-schema :forall (into parameters fields) (apply carrier result))))
                        "unmatched_evidence" "dual replay failure constructor changes an original position, edge or path")))
    (core/require-shape! (= [(member "rec")] (core/original-family-recursors env ref #{owner}))
                    "unmatched_evidence" "dual replay failure changes its original recursor inventory")
    (assoc (core/indexed-recursor! env family {:description "dual replay failure" :universe [] :original-levels []
                                       :elimination "Sort" :parameters parameters :indices indices
                                       :carrier carrier :cases cases})
           :pending_contracts ["admitted original face bank, boundary positions and crossing evidence"
                               "complete actual motive, constructor cases and execution dependencies"])))

