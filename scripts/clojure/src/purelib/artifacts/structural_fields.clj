(ns purelib.artifacts.structural-fields
  "Logical admission of recursive families whose children are original stored fields."
  (:require [purelib.artifacts.structural-fields.core :as core]
            [purelib.artifacts.structural-fields.data :as data]
            [purelib.artifacts.structural-fields.geometry :as geometry]
            [purelib.artifacts.structural-fields.nested :as nested]))

(set! *warn-on-reflection* true)

(defn reader
  "Check original whole recursors for stored recursive data and indexed spines.

  Nested rules require exact stored container layouts and all specialized
  motives and equations. The checked natural order, list membership and list
  permutation and pairwise recursors eliminate to Prop and keep each immediate stored
  subproof at its original indices. The permutation obstruction keeps the
  source tail and actual remainder of the stored extraction. The vector recursor follows the original length and
  immediate stored tail. The dependent vector retains the original family and
  its successor restriction. The list path retains its source, ordered word
  and the stored tail at the original intermediate vertex. The polynomial scan
  receipt follows the stored proof at the original candidate tail, evaluation
  suffix and result. Query history
  retains its original remaining steps and advances through the stored next
  code. The rational box tree follows the two stored subtrees at their own
  separated child boxes and original depth. The integral cut tree follows
  both ordered boxes and their respective stored programs. The conforming
  tree retains both child incidences and its original incidence before
  relabeling. Corner refinement
  follows both original sectors of a cut and the unchanged subtree of a permutation. A dual
  face walk follows its stored tail at the next and last faces with both original edge occurrences. The
  sewing history proof follows both stored histories at their own exact tree, boundary and
  seam lists. Hermitian gap homotopy follows both stored proofs at their shared intermediate
  matrix. The pair vertex join proof retains the original endpoints, the stored symmetry
  subproof and the two transitivity subproofs at their shared vertex. The
  dual replay failure follows the stored defect after the displayed crossing, at the original
  next face, final face and remaining raw path. The word cancellation rule retains both stored subtrees at the distinct inside
  and outside segments of the exact selected chord. The recursively dense
  polynomial rules cover both members, their
  original arity and both recursors. The machine syntax
  recursors cover both members and the original stored instruction list.
  Otherwise, an indexed singleton can establish its exact immediate stored
  children from the original constructors and recursor. A multi-constructor
  proposition uses the same checks with elimination to Prop.
  Application-specific contracts stay open."
  [env]
  (let [env (assoc env ::core/binder-domain (core/binder-domain-reader env))
        natural-order (core/named-key env "Nat.le")
        equality-families (set (keep (partial core/named-key env) ["Eq" "HEq"]))
        list-membership (core/named-key env "List.Mem")
        list-pairwise (core/named-key env "List.Pairwise")
        list-permutation (core/named-key env "List.Perm")
        permutation-obstruction (core/named-key env (str data/permutation-obstruction-module ".Invalid"))
        vector-name (core/named-key env "Purelib.Data.Vector")
        dependent-vector-name (core/named-key env "Purelib.Data.Vector.DependentVector")
        list-path-name (core/named-key env "Purelib.Data.List.Path")
        interval-chain (core/named-key env (str data/interval-family ".Chain"))
        polynomial-scan (core/named-key env (str data/polynomial-scan-module ".Receipt"))
        box-tree-name (core/named-key env "Purelib.Geometry.Rational.Box.Tree")
        integral-cut-tree (core/named-key env geometry/integral-cut-tree-name)
        conforming-cut-tree (core/named-key env (str geometry/integral-cut-tree-name ".Conforming"))
        corner-name (core/named-key env (str geometry/corner-refinement-module ".Corner"))
        gap-homotopy (core/named-key env geometry/gap-homotopy-name)
        recovery-iteration (core/named-key env geometry/recovery-iteration-family)
        recovery-sequence (core/named-key env geometry/recovery-sequence-family)
        recovery-bank-sequence (core/named-key env geometry/recovery-bank-sequence-family)
        recovery-bank-iteration (core/named-key env geometry/recovery-bank-iteration-family)
        dual-walk (core/named-key env (str geometry/dual-walk-module ".DualWalk"))
        sewing-history (core/named-key env (str geometry/sewing-history-module ".SewingHistory"))
        pair-vertex-join (core/named-key env (str geometry/pair-vertex-join-module ".PairVertexJoin"))
        dual-replay (core/named-key env (str geometry/dual-replay-module ".DualWalk.InvalidReplay"))
        word-cancellation (core/named-key env (str data/word-cancellation-module ".WordCancellation"))
        query-chain (core/named-key env (str data/query-history-module ".Chain"))
        query-defect (core/named-key env (str data/query-history-module ".Chain.Invalid"))
        polynomial-members (mapv #(core/named-key env (str data/polynomial-module "." %)) ["Expression" "Coefficients"])
        present-polynomials (set (remove nil? polynomial-members))
        polynomial (delay (core/inspect-indexed data/mutual-polynomial-rule #(data/polynomial-evidence env polynomial-members)))
        machine-members (mapv #(core/named-key env (str "Purelib.Computation.Machine." %)) ["Value" "Instruction"])
        present-machine-members (set (remove nil? machine-members))
        machine (delay (core/inspect-indexed data/machine-rule #(data/machine-evidence env machine-members)))]
    (fn [ref]
      (cond
        (and natural-order (= natural-order (:key ref)))
        [(core/inspect-indexed data/natural-order-rule #(data/natural-order-evidence env ref))]

        (equality-families (:key ref))
        [(core/inspect-indexed "structural-indexed-equality-proof-v1" #(data/equality-evidence env ref))]

        (and list-membership (= list-membership (:key ref)))
        [(core/inspect-indexed data/list-membership-rule #(data/list-membership-evidence env ref))]

        (and list-pairwise (= list-pairwise (:key ref)))
        [(core/inspect-indexed data/list-pairwise-rule #(data/list-pairwise-evidence env ref))]

        (and list-permutation (= list-permutation (:key ref)))
        [(core/inspect-indexed data/list-permutation-rule #(data/list-permutation-evidence env ref))]

        (and permutation-obstruction (= permutation-obstruction (:key ref)))
        [(core/inspect-indexed data/permutation-obstruction-rule #(data/permutation-obstruction-evidence env ref))]

        (and vector-name (= vector-name (:key ref)))
        [(core/inspect-indexed data/vector-rule #(data/vector-evidence env ref))]

        (and dependent-vector-name (= dependent-vector-name (:key ref)))
        [(core/inspect-indexed data/dependent-vector-rule #(data/dependent-vector-evidence env ref))]

        (and list-path-name (= list-path-name (:key ref)))
        [(core/inspect-indexed data/list-path-rule #(data/list-path-evidence env ref))]

        (and interval-chain (= interval-chain (:key ref)))
        [(core/inspect-indexed data/interval-chain-rule #(data/interval-chain-evidence env ref))]

        (and polynomial-scan (= polynomial-scan (:key ref)))
        [(core/inspect-indexed data/polynomial-scan-rule #(data/polynomial-scan-evidence env ref))]

        (and box-tree-name (= box-tree-name (:key ref)))
        [(core/inspect-indexed geometry/box-tree-rule #(geometry/box-tree-evidence env ref))]

        (and integral-cut-tree (= integral-cut-tree (:key ref)))
        [(core/inspect-indexed geometry/integral-cut-tree-rule #(geometry/integral-cut-tree-evidence env ref))]

        (and conforming-cut-tree (= conforming-cut-tree (:key ref)))
        [(core/inspect-indexed geometry/conforming-cut-tree-rule #(geometry/conforming-cut-tree-evidence env ref))]

        (and corner-name (= corner-name (:key ref)))
        [(core/inspect-indexed geometry/corner-refinement-rule #(geometry/corner-refinement-evidence env ref))]

        (and gap-homotopy (= gap-homotopy (:key ref)))
        [(core/inspect-indexed geometry/gap-homotopy-rule #(geometry/gap-homotopy-evidence env ref))]

        (and recovery-bank-iteration (= recovery-bank-iteration (:key ref)))
        [(core/inspect-indexed geometry/recovery-bank-iteration-rule #(geometry/recovery-bank-iteration-evidence env ref))]

        (and recovery-sequence (= recovery-sequence (:key ref)))
        [(core/inspect-indexed geometry/recovery-sequence-rule
           #(geometry/recovery-sequence-evidence env ref geometry/recovery-sequence-family 3 [2 9 10]
              "admitted original targets, faces, refinements and terminal record"))]

        (and recovery-bank-sequence (= recovery-bank-sequence (:key ref)))
        [(core/inspect-indexed geometry/recovery-bank-sequence-rule
           #(geometry/recovery-sequence-evidence env ref geometry/recovery-bank-sequence-module 4 [3 9 10]
              "admitted original requests, faces, refinements, terminal runs and banks"))]

        (and recovery-iteration (= recovery-iteration (:key ref)))
        [(core/inspect-indexed geometry/recovery-iteration-rule #(geometry/recovery-iteration-evidence env ref))]

        (and dual-walk (= dual-walk (:key ref)))
        [(core/inspect-indexed geometry/dual-walk-rule #(geometry/dual-walk-evidence env ref))]

        (and sewing-history (= sewing-history (:key ref)))
        [(core/inspect-indexed geometry/sewing-history-rule #(geometry/sewing-history-evidence env ref))]

        (and pair-vertex-join (= pair-vertex-join (:key ref)))
        [(core/inspect-indexed geometry/pair-vertex-join-rule #(geometry/pair-vertex-join-evidence env ref))]

        (and dual-replay (= dual-replay (:key ref)))
        [(core/inspect-indexed geometry/dual-replay-rule #(geometry/dual-replay-evidence env ref))]

        (and word-cancellation (= word-cancellation (:key ref)))
        [(core/inspect-indexed data/word-cancellation-rule #(data/word-cancellation-evidence env ref))]

        (and query-chain (= query-chain (:key ref)))
        [(core/inspect-indexed data/query-chain-rule #(data/query-chain-evidence env ref false))]

        (and query-defect (= query-defect (:key ref)))
        [(core/inspect-indexed data/query-chain-rule #(data/query-chain-evidence env ref true))]

        (contains? present-polynomials (:key ref))
        [@polynomial]

        (contains? present-machine-members (:key ref))
        [@machine]

        (and (= 5 (:kind ref)) (= [1 0 0] (:scalar ref)))
        (let [{:keys [natural names] :as view} (core/read-reference env ref)
              [_ nparams indices group constructors nested] (:fields ref)
              nindices (natural indices)
              nested-count (natural nested)]
          (when (= [(:key ref)] (names group))
            (cond
              (zero? nindices)
              [(if (zero? nested-count)
                 (core/inspect env view nparams constructors)
                 (nested/inspect-nested env ref))]

              (zero? nested-count)
              (if (core/indexed-proposition? view (+ (natural nparams) nindices))
                (when (<= 2 (count (names constructors)))
                  [(core/inspect-indexed core/indexed-proof-rule #(core/indexed-family-evidence env ref 500000 "Prop"))])
                [(core/inspect-indexed core/indexed-data-rule #(core/indexed-family-evidence env ref 500000))]))))))))
