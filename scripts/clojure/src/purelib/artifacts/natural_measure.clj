(ns purelib.artifacts.natural-measure
  "Logical admission for the original natural number family and natural-measure recursion."
  (:require [purelib.artifacts.bytes]
            [purelib.artifacts.imports]
            [purelib.artifacts.names :as names]
            [purelib.artifacts.natural-measure.arithmetic :as arithmetic]
            [purelib.artifacts.natural-measure.core :as core]
            [purelib.artifacts.natural-measure.division :as division]
            [purelib.artifacts.natural-measure.order :as order]
            [purelib.artifacts.natural-measure.protocols :as protocols]
            [purelib.artifacts.natural-measure.utf8 :as utf8]
            [purelib.artifacts.typed])
  (:import [java.util HashMap]))

(set! *warn-on-reflection* true)

(def retained-list-length arithmetic/retained-list-length)
(def retained-list-length? arithmetic/retained-list-length?)
(def sub-two-pow-owner arithmetic/sub-two-pow-owner)
(def retained-sub-two-pow arithmetic/retained-sub-two-pow)
(def fin-check-evidence protocols/fin-check-evidence)

(defn- current-compiler-record? [ref]
  (let [^purelib.artifacts.imports.Module module (:module ref)
        ^purelib.artifacts.bytes.Region main (first (.-roots module))]
    (= 4 (.-format main))))


(defn reader
  "Check the original Nat family, logical fuel operator and retained fuel applications.

  The generic fuel operator leaves the actual measure and callback open. The
  original GCD application fixes these to the retained first field and one
  remainder request on the nonzero branch. Bitwise AND checks the original
  Boolean callback and halving of both positive operands. The original binary
  logarithm descends by one fuel step with a guarded halving request. Division
  checks the original bound and single predecessor request on subtraction.
  The remainder bound follows the guarded value equations by induction on
  their original fuel, including the strict-order complement on the selected
  small dividend.
  Subtraction eliminates its original subtrahend with the saturating predecessor.
  The two original query traversals additionally match the Core below/result
  pairs and their generated minor bodies. The JSON grammar uses one packed
  natural motive and projects predecessor closures in each successor branch.
  The string decoder
  checks its byte-list entry, strictly shorter suffix projections and the
  original continuation-byte, first-byte-tag and assembled scalar matchers.
  The one- and two-byte assemblers retain their original payloads and validity
  witnesses. The two-byte rules match the original list and indexed dispatch
  independently.
  Supplied procedures,
  parser fuel sufficiency and native execution still require their own evidence."
  [env]
  (let [pool (.-names ^purelib.artifacts.typed.Store (get-in env [:context :store]))
        carrier (names/query pool (names/parse "Nat"))
        operator (names/query pool (names/parse core/fix))
        original-reflection (names/query pool (names/parse "Nat.decLe._proof_1"))
        nat-add (names/query pool (names/parse "Nat.add"))
        addition-proof-entries (into #{} (map #(names/query pool (names/parse %))) division/addition-proof-names)
        successor-bound (names/query pool (names/parse "Nat.lt_succ_self"))
        contradiction (names/query pool (names/parse "absurd"))
        conditional-equation-names (into #{} (map #(names/query pool (names/parse (first %)))) order/conditional-equations)
        tag-disjointness (names/query pool (names/parse "noConfusion_of_Nat"))
        fuel-matcher (names/query pool (names/parse "Nat.div.go.match_1"))
        congr-arg (names/query pool (names/parse "congrArg"))
        disjointness (names/query pool (names/parse "Nat.noConfusion"))
        equality-ndrec (names/query pool (names/parse "Eq.ndrec"))
        equality-symm (names/query pool (names/parse "Eq.symm"))
        equality-from-heterogeneous (names/query pool (names/parse "eq_of_heq"))
        successor-lift (names/query pool (names/parse "Nat.succ_le_succ"))
        no-successor-below-self (names/query pool (names/parse "Nat.not_succ_le_self"))
        cancellation (names/query pool (names/parse "Nat.le_of_succ_le_succ"))
        natural-transitivity (names/query pool (names/parse "Nat.le_trans"))
        zero-from-order (names/query pool (names/parse "Nat.eq_zero_of_le_zero"))
        predecessor-bound (names/query pool (names/parse "Nat.pred_le"))
        division-decrease (names/query pool (names/parse "Nat.div_rec_lemma"))
        gcd-wrapper (names/query pool (names/parse core/gcd))
        land-wrapper (names/query pool (names/parse arithmetic/land-name))
        gcd-application (names/query pool (names/parse core/gcd-unary))
        log2-application (names/query pool (names/parse core/log2))
        div-application (names/query pool (names/parse "Nat.div"))
        remainder-bound (names/query pool (names/parse "Nat.mod_lt"))
        remainder-fuel-equality (names/query pool (names/parse division/remainder-fuel-congruence))
        remainder-core-equation (names/query pool (names/parse (str division/remainder-owner ".core_eq")))
        quotient-remainder-sum-name (names/query pool (names/parse (str division/division-owner ".mod_add_div")))
        bool-order (names/query pool (names/parse "Nat.ble"))
        reflected-order (names/query pool (names/parse "Nat.decLe"))
        sub-application (names/query pool (names/parse "Nat.sub"))
        bounded-subtraction (names/query pool (names/parse division/bounded-subtraction-name))
        iterate-application (names/query pool (names/parse core/iterate-name))
        query-list-application (names/query pool (names/parse core/query-list-name))
        utf8-application (names/query pool (names/parse utf8/utf8-decoder))
        ascii-assembler (names/query pool (names/parse utf8/utf8-ascii-assembler))
        indexed-decoder (names/query pool (names/parse utf8/utf8-indexed-decoder))
        raw-next-entry (names/query pool (names/parse utf8/raw-next))
        raw-end-entry (names/query pool (names/parse utf8/raw-at-end))
        raw-boundary-entry (names/query pool (names/parse utf8/raw-boundary-valid))
        string-list (names/query pool (names/parse "String.toList"))
        finite-scan (names/query pool (names/parse protocols/fin-check-name))
        parser-value (names/query pool (names/parse (protocols/parser-name "value")))
        ^HashMap owners (:owners env)
        family (delay (core/unmatched-family env pool))
        fuel (delay (core/fuel-finding env pool @family))
        congruence (delay (order/equality-provider-finding env pool "congrArg"))
        transport (delay (order/equality-provider-finding env pool "Eq.ndrec"))
        symmetry (delay (order/equality-provider-finding env pool "Eq.symm"))
        from-heterogeneous (delay (order/equality-provider-finding env pool "eq_of_heq"))
        constructor-disjointness (delay (order/natural-disjointness-finding env pool @family @transport))
        successor-lifting (delay (order/natural-successor-lift-finding env pool @family))
        successor-cancellation (delay (order/natural-cancellation-finding env pool @family))
        transitivity (delay (order/natural-transitivity-finding env pool @family))
        predecessor-order (delay (order/predecessor-bound-finding env pool @family))
        decrease-proof (delay (order/division-decrease-finding env pool @family))
        euclidean (delay (arithmetic/gcd-finding env pool @fuel))
        bitwise-and (delay (arithmetic/land-finding env pool @fuel))
        binary-log (delay (arithmetic/log2-finding env pool @family))
        product-family (delay (core/unmatched-spine-product env pool))
        addition (delay (order/natural-addition-finding env pool @family @product-family))
        original-successor-bound (delay (order/natural-successor-bound-finding env pool @addition))
        original-contradiction (delay (order/contradiction-finding env pool))
        conditional-equation (delay (order/conditional-equation-finding env pool [@transport @original-contradiction]))
        tag-proof (delay (order/natural-tag-disjointness-finding env pool @family @product-family @congruence))
        impossible-fuel (delay (order/impossible-fuel-finding env pool @tag-proof))
        successor-irreflexivity (delay (order/natural-not-successor-below-self-finding env pool @family @product-family))
        natural-zero-from-order (delay (order/natural-zero-from-order-finding
                                        env pool [@transitivity @successor-lifting @successor-cancellation
                                                  @successor-irreflexivity @constructor-disjointness @original-contradiction
                                                  @transport @symmetry @from-heterogeneous]))
        natural-division (delay (arithmetic/division-finding env pool @family @product-family))
        comparison (delay (arithmetic/comparison-finding env pool @family @product-family))
        order-decision (delay (arithmetic/order-decision-finding env pool @comparison))
        order-proof (delay (order/reflected-order-proof-finding
                            env pool [@order-decision @tag-proof @transport @symmetry @from-heterogeneous
                                      @original-contradiction @successor-lifting @addition]))
        natural-subtraction (delay (arithmetic/subtraction-finding env pool @family @product-family))
        remainder-bound-proof (delay (division/remainder-bound-finding
                                       env pool [@order-proof @original-successor-bound @decrease-proof
                                                 @impossible-fuel @constructor-disjointness @transitivity
                                                 @successor-irreflexivity @successor-cancellation @natural-subtraction]))
        remainder-fuel-proof (delay (division/remainder-fuel-congruence-finding
                                      env pool [@impossible-fuel @order-proof @conditional-equation @symmetry
                                                @decrease-proof @predecessor-order @transitivity @successor-cancellation
                                                @successor-irreflexivity @constructor-disjointness @natural-subtraction]))
        remainder-bridge (delay (division/remainder-bridge-finding env pool [@remainder-fuel-proof @original-successor-bound]))
        original-addition-proofs (delay (division/addition-proof-finding env pool [@addition @congruence @symmetry]))
        bounded-subtraction-proof (delay (division/bounded-subtraction-finding
                                           env pool [@original-addition-proofs @natural-subtraction @decrease-proof
                                                     @successor-cancellation @constructor-disjointness
                                                     @original-contradiction]))
        quotient-remainder-sum-proof (delay (division/joint-division-finding
                                              env pool [@remainder-bridge @congruence @bounded-subtraction-proof]))
        iterate (delay (protocols/query-spine-finding env pool @family @product-family core/iterate-name))
        query-list (delay (protocols/query-spine-finding env pool nil @product-family core/query-list-name))
        parser (delay (protocols/parser-finding env pool @family @product-family))
        utf8 (delay (utf8/utf8-decoder-finding env pool @product-family))
        ascii-assembly (delay (utf8/utf8-ascii-finding env pool))
        continuation (delay (utf8/utf8-continuation-finding env pool @utf8))
        utf8-dispatch (delay (utf8/utf8-entry-dispatch-finding env pool @utf8))
        two-words (delay (utf8/checked-assembly env pool (utf8/utf8-two-byte-records)))
        three-words (delay (utf8/checked-assembly env pool (utf8/utf8-three-byte-records)))
        four-words (delay (utf8/checked-assembly env pool (utf8/utf8-four-byte-records)))
        two-assembly (delay (utf8/utf8-two-byte-finding @continuation @utf8-dispatch @two-words))
        three-assembly (delay (utf8/utf8-three-byte-finding @continuation @utf8-dispatch @three-words))
        four-assembly (delay (utf8/utf8-four-byte-finding @continuation @utf8-dispatch @four-words))
        indexed-utf8
        (delay (utf8/utf8-indexed-findings
                 env pool [[2 "oneMore" "byte-array-utf8-two-byte-indexed-dispatch-v1"
                            utf8/utf8-two-assembler @two-words]
                           [3 "twoMore" "byte-array-utf8-three-byte-indexed-dispatch-v1"
                            utf8/utf8-three-assembler @three-words]
                           [4 "threeMore" "byte-array-utf8-four-byte-indexed-dispatch-v1"
                            utf8/utf8-four-assembler @four-words]]))
        storage (delay (utf8/utf8-storage-finding env pool))
        raw-successor (delay (utf8/raw-next-finding env pool))
        raw-end (delay (utf8/raw-end-finding env pool))
        raw-boundary (delay (utf8/raw-boundary-finding env pool @raw-successor))
        finite-scan-evidence (delay (protocols/fin-check-evidence env))]
    (fn [ref]
      (let [name (:key ref)]
        (cond
          (and (= name carrier) (= "Init.Prelude" (.get owners name))) [(core/family-finding @family)]
          (= name operator) [@fuel]
          (and (= name original-reflection) (current-compiler-record? ref)) [@order-proof]
          (and (= name nat-add) (current-compiler-record? ref)) [@addition]
          (and (contains? addition-proof-entries name) (current-compiler-record? ref)) [@original-addition-proofs]
          (and (= name successor-bound) (current-compiler-record? ref)) [@original-successor-bound]
          (and (= name contradiction) (current-compiler-record? ref)) [@original-contradiction]
          (and (contains? conditional-equation-names name) (current-compiler-record? ref)) [@conditional-equation]
          (and (= name tag-disjointness) (current-compiler-record? ref)) [@tag-proof]
          (and (= name fuel-matcher) (current-compiler-record? ref)) [@impossible-fuel]
          (and (= name congr-arg) (current-compiler-record? ref)) [@congruence]
          (and (= name disjointness) (current-compiler-record? ref)) [@constructor-disjointness]
          (and (= name equality-ndrec) (current-compiler-record? ref)) [@transport]
          (and (= name equality-symm) (current-compiler-record? ref)) [@symmetry]
          (and (= name equality-from-heterogeneous) (current-compiler-record? ref)) [@from-heterogeneous]
          (and (= name successor-lift) (current-compiler-record? ref)) [@successor-lifting]
          (and (= name no-successor-below-self) (current-compiler-record? ref)) [@successor-irreflexivity]
          (and (= name cancellation) (current-compiler-record? ref)) [@successor-cancellation]
          (and (= name natural-transitivity) (current-compiler-record? ref)) [@transitivity]
          (and (= name zero-from-order) (current-compiler-record? ref)) [@natural-zero-from-order]
          (and (= name predecessor-bound) (current-compiler-record? ref)) [@predecessor-order]
          (and (= name division-decrease) (current-compiler-record? ref)) [@decrease-proof]
          (= name gcd-application) [@euclidean]
          (and (= name land-wrapper)
               (current-compiler-record? ref)) [@bitwise-and]
          (= name log2-application) [@binary-log]
          (and (= name div-application) (current-compiler-record? ref)) [@natural-division]
          (and (= name remainder-bound) (current-compiler-record? ref)) [@remainder-bound-proof]
          (and (= name remainder-fuel-equality) (current-compiler-record? ref)) [@remainder-fuel-proof]
          (and (= name remainder-core-equation) (current-compiler-record? ref)) [@remainder-bridge]
          (and (= name quotient-remainder-sum-name) (current-compiler-record? ref)) [@quotient-remainder-sum-proof]
          (and (= name bool-order) (current-compiler-record? ref)) [@comparison]
          (and (= name reflected-order) (current-compiler-record? ref)) [@order-decision]
          (and (= name sub-application) (current-compiler-record? ref)) [@natural-subtraction]
          (and (= name bounded-subtraction) (current-compiler-record? ref)) [@bounded-subtraction-proof]
          (= name iterate-application) [@iterate]
          (= name query-list-application) [@query-list]
          (= name parser-value) [@parser]
          (= name utf8-application)
          (cond-> [@utf8 @continuation @utf8-dispatch]
            (current-compiler-record? ref) (conj @two-assembly @three-assembly @four-assembly))
          (and (= name ascii-assembler) (current-compiler-record? ref)) [@ascii-assembly]
          (and (= name indexed-decoder) (current-compiler-record? ref)) @indexed-utf8
          (and (= name raw-next-entry) (current-compiler-record? ref)) [@raw-successor]
          (and (= name raw-end-entry) (current-compiler-record? ref)) [@raw-end]
          (and (= name raw-boundary-entry) (current-compiler-record? ref)) [@raw-boundary]
          (and (= name string-list)
               (current-compiler-record? ref)) [@storage]
          (and finite-scan (= name finite-scan)) [@finite-scan-evidence]
          (and (= name gcd-wrapper) (some #{core/gcd} (:unmatched_declarations @euclidean))) [@euclidean])))))
