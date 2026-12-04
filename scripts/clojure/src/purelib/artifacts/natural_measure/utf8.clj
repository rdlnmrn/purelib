(ns purelib.artifacts.natural-measure.utf8
  "Logical admission for UTF-8 byte decoding, scalar assembly, and indexed string boundary operations."
  (:require [purelib.artifacts.expression-shapes :as shapes]
            [purelib.artifacts.names :as names]
            [purelib.artifacts.natural-measure.arithmetic :as arithmetic]
            [purelib.artifacts.natural-measure.core :as core]
            [purelib.artifacts.observations :as obs]))

(set! *warn-on-reflection* true)

(def ^:private utf8-decoder-owner "Init.Data.String.Decode")

(def utf8-decoder "String.Internal.utf8DecodeList")

(def ^:private utf8-decoder-rule "string-utf8-list-structural-spine-v1")

(def ^:private utf8-storage-rule "string-utf8-original-byte-list-v1")


(defn- utf8-decoder-records []
  (let [byte (core/constant "UInt8")
        char (core/constant "Char")
        unit (core/constant "Unit")
        bytes (core/app "List" [core/zero] byte)
        chars (core/app "List" [core/zero] char)
        first-byte "ByteArray.utf8DecodeChar?.FirstByte"
        first-byte-type (core/constant first-byte)
        char-option (core/app "Option" [core/zero] char)
        empty-list #(core/app "List.nil" [core/zero] %)
        cons-bytes (fn [heads tail]
                     (reduce #(core/app "List.cons" [core/zero] byte %2 %1) tail (reverse heads)))
        decoder (fn [suffix] (str utf8-decoder suffix))
        decode-char (fn [suffix & args]
                      (apply core/app (str "ByteArray.utf8DecodeChar?." suffix) [] args))
        suffix (core/variable :suffix)
        lead (core/variable :lead)
        input (core/variable :input)
        spine (core/variable :spine)
        motive (core/bind :lambda [[nil bytes]] chars)
        below #(core/app "List.below" [core/one core/zero] byte motive %)
        empty (empty-list char)
        prefix-tag (decode-char "parseFirstByte" lead)
        declarations [[1 "done" "assemble₁" nil]
                      [2 "oneMore" "assemble₂" ".match_3"]
                      [3 "twoMore" "assemble₃" ".match_6"]
                      [4 "threeMore" "assemble₄" ".match_8"]]
        continuation (fn [width]
                       (core/parser-projection spine (conj (vec (repeat (dec width) 1)) 0)))
        result (fn [width assembled]
                 (core/app (decoder ".match_1") [core/one] (core/bind :lambda [[nil char-option]] chars) assembled
                      (core/bind :lambda [[:scalar char]]
                            (core/app "List.cons" [core/zero] char (core/variable :scalar) (continuation width)))
                      (core/bind :lambda [[nil unit]] empty)))
        branch (fn [[width tag assemble match-suffix]]
                 (let [hypothesis [:tag (core/eq first-byte-type prefix-tag (core/constant (str first-byte "." tag)))]
                       byte-binders (vec (take (dec width) [[:second byte] [:third byte] [:fourth byte]]))
                       more-bytes (mapv (comp core/variable first) byte-binders)]
                   (core/bind :lambda [hypothesis]
                         (if match-suffix
                           (core/app (decoder match-suffix) [core/one]
                                (core/bind :lambda [[:suffix bytes]] (core/arrow (below (cons-bytes [lead] suffix)) chars))
                                suffix
                                (core/bind :lambda (conj byte-binders [:suffix bytes]
                                                    [:spine (below (cons-bytes (into [lead] more-bytes) suffix))])
                                      (result width (apply decode-char assemble lead more-bytes)))
                                (core/bind :lambda [[:suffix bytes] [nil (below (cons-bytes [lead] suffix))]] empty)
                                spine)
                           (result width (decode-char assemble lead (core/variable :tag)))))))
        decode-step (apply core/app "ByteArray.utf8DecodeChar?.match_1" [core/one]
                           (core/bind :lambda [[nil first-byte-type]] chars) prefix-tag
                           (core/bind :lambda [[nil (core/eq first-byte-type prefix-tag (core/constant (str first-byte ".invalid")))]] empty)
                           (map branch declarations))
        callback-type [[:input bytes] [:spine (below input)]]
        match-motive (core/bind :lambda [[:input bytes]] (core/arrow (below input) chars))
        nil-branch (core/bind :lambda [[nil unit] [nil (below (empty-list byte))]] empty)
        cons-branch (core/bind :lambda [[:lead byte] [:suffix bytes] [:spine (below (cons-bytes [lead] suffix))]] decode-step)]
    [[utf8-decoder 1 [1] 0 (core/arrow bytes chars)
      (core/bind :lambda [[:input bytes]]
            (core/app "List.brecOn" [core/one core/zero] byte motive input (core/constant (decoder "._f"))))]
     [(decoder "._f") 1 [1] 0 (core/bind :forall callback-type chars)
      (core/bind :lambda callback-type
            (core/app (decoder ".match_10") [core/one] match-motive input nil-branch cons-branch spine))]]))


(defn utf8-storage-finding [env pool]
  (let [string (core/constant "String")
        byte (core/constant "UInt8")
        input (core/variable :input)
        original-list (core/app "Array.toList" [core/zero] byte
                           (core/app "ByteArray.data" [] (core/app "String.toByteArray" [] input)))
        record ["String.toList" 1 [1] 0 (core/arrow string (core/app "List" [core/zero] (core/constant "Char")))
                (core/bind :lambda [[:input string]] (core/app utf8-decoder [] original-list))]]
    (if (core/record-matches? env pool "Init.Data.String.Basic" record)
      {:kind "conditional_construction" :rule utf8-storage-rule
       :decoder utf8-decoder :retained_input ["String.toByteArray" "ByteArray.data" "Array.toList"]
       :pending_contracts ["original scalar readback and UTF-8 validity" "actual linked string and cursor access"]}
      {:kind "construction_obligation" :rule utf8-storage-rule
       :reason "the original string list does not retain the checked stored-byte decoder application"
       :unmatched_declarations ["String.toList"]})))


(defn utf8-decoder-finding [env pool product-family]
  (let [local (utf8-decoder-records)
        spine (core/spine-records "List")
        failures (into (into (core/unmatched-list env pool) product-family)
                       (concat (keep (fn [record]
                                       (when-not (core/record-matches? env pool "Init.Prelude" record) (first record))) spine)
                               (keep (fn [record]
                                       (when-not (core/record-matches? env pool utf8-decoder-owner record) (first record))) local)))]
    (if (seq failures)
      {:kind "construction_obligation" :rule utf8-decoder-rule
       :reason "the original UTF-8 list decoder or stored-tail evidence has an unmatched declaration"
       :unmatched_declarations failures}
      {:kind "conditional_construction" :rule utf8-decoder-rule
       :recursor "List.brecOn" :kernel_recursor "List.rec"
       :recursive_tail_projections [[0] [1 0] [1 1 0] [1 1 1 0]]
       :checked_declarations (into ["List" "List.nil" "List.cons" "List.rec" "PProd" "PProd.mk" "PUnit" "PUnit.unit"]
                                   (map first (concat spine local)))
       :pending_contracts ["matcher dispatch and supporting arithmetic and proof dependencies"
                           "byte classification, scalar assembly and original readback and validity"
                           "raw cursor proofs and actual linked getter, successor and caller ingress"]})))


(def ^:private utf8-continuation-rule "string-utf8-continuation-dispatch-v1")

(def ^:private utf8-sparse-cases (str utf8-decoder "._sparseCasesOn_3"))


(defn- list-ctor-index [level element list-value]
  (core/app "List.ctorIdx" [level] element list-value))


(defn- utf8-mask-miss [level element list-value]
  (core/app "Nat.hasNotBit" [] [:nat-literal 2] (list-ctor-index level element list-value)))


(defn- utf8-sparse-cases-record []
  (let [element (core/variable :element)
        carrier (core/app "List" [core/v] element)
        input (core/variable :input)
        empty-list (core/app "List.nil" [core/v] element)
        fields [[:head element] [:tail carrier]]
        cons-value (core/app "List.cons" [core/v] element (core/variable :head) (core/variable :tail))
        miss-type #(core/arrow (utf8-mask-miss core/v element %) (core/call :motive %))
        fixed [[:element [:sort [:successor core/v]]] [:motive (core/arrow carrier [:sort core/u])]
               [:input carrier] [:cons (core/bind :forall fields (core/call :motive cons-value))]]
        case-type #(core/arrow (miss-type %) (core/call :motive %))
        result (case-type input)
        one-value (shapes/nat-numeral 1)
        failed-bit (core/app "Nat.land" [] one-value (core/app "Nat.shiftRight" [] [:nat-literal 2] [:nat-literal 0]))
        nil-mask-proof (core/app "Nat.ne_of_beq_eq_false" [] failed-bit one-value
                            (core/app "Eq.refl" [core/one] core/bool-type (core/constant "Bool.false")))
        nil-branch (core/bind :lambda [[:miss (miss-type empty-list)]] (core/call :miss nil-mask-proof))
        cons-branch (core/bind :lambda (into fields [[nil (case-type (core/variable :tail))]
                                                [nil (miss-type cons-value)]])
                          (core/call :cons (core/variable :head) (core/variable :tail)))]
    [utf8-sparse-cases 1 [1] 2 (core/bind :forall fixed result)
     (core/bind :lambda fixed
           (core/app "List.rec" [core/u core/v] element (core/bind :lambda [[:input carrier]] (case-type input))
                nil-branch cons-branch input))]))


(defn- utf8-continuation-record [count-bytes matcher-suffix]
  (let [byte (core/constant "UInt8")
        bytes (core/app "List" [core/zero] byte)
        input (core/variable :input)
        cons-prefix (fn [head-terms tail]
                      (reduce #(core/app "List.cons" [core/zero] byte %2 %1) tail (reverse head-terms)))
        head-names (vec (take count-bytes [:first :second :third]))
        heads (mapv core/variable head-names)
        result-type (fn [head-terms tail] (core/call :motive (cons-prefix head-terms tail)))
        type-binders [[:motive (core/arrow bytes [:sort core/u])]
                      [:input bytes]
                      [:success (core/bind :forall
                                      (conj (mapv #(vector % byte) head-names) [:rest bytes])
                                      (result-type heads (core/variable :rest)))]
                      [:truncated (core/bind :forall [[:partial bytes]] (core/call :motive (core/variable :partial)))]]
        dispatch (fn inspect-prefix [selected suffix remaining]
                   (if-let [head (first remaining)]
                     (let [tail (keyword (str "tail-" (name head)))]
                       (core/app utf8-sparse-cases [core/u core/zero] byte
                            (core/bind :lambda [[:candidate bytes]] (result-type selected (core/variable :candidate)))
                            suffix
                            (core/bind :lambda [[head byte] [tail bytes]]
                                  (inspect-prefix (conj selected (core/variable head)) (core/variable tail) (next remaining)))
                            (core/bind :lambda [[nil (utf8-mask-miss core/zero byte suffix)]]
                                  (core/call :truncated (cons-prefix selected suffix)))))
                     (apply core/call :success (conj selected suffix))))]
    [(str utf8-decoder matcher-suffix) 1 [1] 1 (core/bind :forall type-binders (core/call :motive input))
     (core/bind :lambda type-binders (dispatch [] input head-names))]))


(defn- utf8-list-mask-records []
  (let [element (core/variable :element)
        carrier (core/app "List" [core/u] element)
        fields [[:element [:sort [:successor core/u]]] [:input carrier]]
        mask (core/variable :mask) index (core/variable :index)
        bit-fields [[:mask core/nat] [:index core/nat]]
        one-value (shapes/nat-numeral 1)]
    [["Init.Prelude"
      ["List.ctorIdx" 1 [1] 1 (core/bind :forall fields core/nat)
       (core/bind :lambda fields
             (core/app "List.casesOn" [core/one core/u] element (core/bind :lambda [[nil carrier]] core/nat)
                  (core/variable :input) [:nat-literal 0]
                  (core/bind :lambda [[nil element] [nil carrier]] [:nat-literal 1])))]]
     [arithmetic/bitwise-owner
      ["Nat.hasNotBit" 1 [1] 0 (core/bind :forall bit-fields [:sort core/zero])
       (core/bind :lambda bit-fields
             (core/app "Ne" [core/one] core/nat (core/app arithmetic/land-name [] one-value (core/app "Nat.shiftRight" [] mask index)) one-value))]]]))


(defn utf8-continuation-finding [env pool decoder]
  (let [matchers (into [(utf8-sparse-cases-record)]
                       (map (fn [[width suffix]] (utf8-continuation-record width suffix)))
                       [[1 ".match_3"] [2 ".match_6"] [3 ".match_8"]])
        records (into (utf8-list-mask-records) (map #(vector utf8-decoder-owner %)) matchers)
        failures (into (vec (:unmatched_declarations decoder))
                       (keep (fn [[owner record]]
                               (when-not (core/record-matches? env pool owner record) (first record))))
                       records)]
    (if (seq failures)
      {:kind "construction_obligation" :rule utf8-continuation-rule
       :reason "the original continuation-byte dispatch or its stored-list evidence has an unmatched declaration"
       :unmatched_declarations failures}
      {:kind "conditional_construction" :rule utf8-continuation-rule
       :recursor "List.rec" :checked_declarations (mapv (comp first second) records)
       :matched_continuation_lengths [1 2 3]
       :complete_branch "passes the original continuation bytes and untouched tail in order"
       :truncated_branch "passes the original partial suffix and requests no decoded tail"
       :empty_list_mask_proof ["Nat.ne_of_beq_eq_false" "Nat.land" "Nat.shiftRight"]
       :pending_contracts ["byte classification and scalar assembly"
                           "original scalar readback, string validity and raw cursor proofs"
                           "retained arithmetic and proof dependencies and actual linked execution"]})))


(def ^:private utf8-entry-dispatch-rule "string-utf8-entry-tag-and-scalar-dispatch-v1")

(def ^:private utf8-first-byte-family "ByteArray.utf8DecodeChar?.FirstByte")

(def ^:private utf8-first-byte-tags ["invalid" "done" "oneMore" "twoMore" "threeMore"])


(defn- utf8-entry-record []
  (let [byte (core/constant "UInt8")
        bytes (core/app "List" [core/zero] byte)
        payload [[:head byte] [:tail bytes]]
        empty-list (core/app "List.nil" [core/zero] byte)
        cons-value (core/app "List.cons" [core/zero] byte (core/variable :head) (core/variable :tail))
        input (core/variable :input)
        args [[:motive (core/arrow bytes [:sort core/u])] [:input bytes]
              [:empty (core/arrow (core/constant "Unit") (core/call :motive empty-list))]
              [:nonempty (core/bind :forall payload (core/call :motive cons-value))]]]
    [(str utf8-decoder ".match_10") 1 [1] 1 (core/bind :forall args (core/call :motive input))
     (core/bind :lambda args
           (core/app "List.casesOn" [core/u core/zero] byte (core/bind :lambda [[:input bytes]] (core/call :motive input)) input
                (core/call :empty (core/constant "Unit.unit"))
                (core/bind :lambda payload (core/call :nonempty (core/variable :head) (core/variable :tail)))))]))


(defn- utf8-option-matcher-record []
  (let [char (core/constant "Char")
        option (core/app "Option" [core/zero] char)
        scalar (core/variable :scalar)
        input (core/variable :input)
        some-value (core/app "Option.some" [core/zero] char scalar)
        none-value (core/app "Option.none" [core/zero] char)
        args [[:motive (core/arrow option [:sort core/u])] [:input option]
              [:success (core/bind :forall [[:scalar char]] (core/call :motive some-value))]
              [:empty (core/arrow (core/constant "Unit") (core/call :motive none-value))]]]
    [(str utf8-decoder ".match_1") 1 [1] 1 (core/bind :forall args (core/call :motive input))
     (core/bind :lambda args
           (core/app "Option.casesOn" [core/u core/zero] char (core/bind :lambda [[:input option]] (core/call :motive input)) input
                (core/call :empty (core/constant "Unit.unit"))
                (core/bind :lambda [[:scalar char]] (core/call :success scalar))))]))


(defn- utf8-option-kernel-records []
  (let [element (core/variable :element)
        element-of (fn [level] [:element [:sort [:successor level]]])
        carrier (fn [level] (core/app "Option" [level] element))
        option (carrier core/v)
        input (core/variable :input)
        payload [[:value element]]
        selected (core/variable :value)
        motive [:motive (core/arrow option [:sort core/u])]
        none-argument [:none (core/call :motive (core/app "Option.none" [core/v] element))]
        some-argument [:some (core/bind :forall payload (core/call :motive (core/app "Option.some" [core/v] element selected)))]
        recursor-args [(element-of core/v) motive none-argument some-argument]
        cases-args [(element-of core/v) motive [:input option] none-argument some-argument]
        result (core/call :motive input)]
    (into [[core/data-matches? ["Option" [0 0 0] 1 1 ["Option.none" "Option.some"]
                          (core/bind :forall [(element-of core/u)] [:sort [:successor core/u]])]]
          [core/constructor-matches? ["Option.none" "Option" 1 0 1 0 (core/bind :forall [(element-of core/u)] (carrier core/u))]]
          [core/constructor-matches? ["Option.some" "Option" 1 1 1 1 (core/bind :forall (into [(element-of core/u)] payload) (carrier core/u))]]
          [core/recursor-matches? ["Option.rec" "Option" 2 1
                              (core/bind :forall (conj recursor-args [:input option]) result)
                              [["Option.none" 0 (core/bind :lambda recursor-args (core/variable :none))]
                               ["Option.some" 1 (core/bind :lambda (into recursor-args payload) (core/call :some selected))]]]]
          [core/record-matches? ["Option.casesOn" 1 [1] 2 (core/bind :forall cases-args result)
                            (core/bind :lambda cases-args
                                  (core/app "Option.rec" [core/u core/v] element (core/variable :motive) (core/variable :none)
                                       (core/bind :lambda payload (core/call :some selected)) input))]]]
          (core/unit-kernel-records))))


(defn- utf8-first-byte-records []
  (let [family utf8-first-byte-family
        carrier (core/constant family)
        constructors (mapv #(str family "." %) utf8-first-byte-tags)
        cases (mapv keyword utf8-first-byte-tags)
        major (core/variable :major)
        premise [:motive (core/arrow carrier [:sort core/u])]
        indexed (fn [tag] (core/call :motive (core/constant tag)))
        minors (mapv (fn [branch tag] [branch (indexed tag)]) cases constructors)
        checked-rules (into [premise] minors)
        handlers (mapv core/variable cases)
        cases-binders (into [premise [:major carrier]] minors)
        dependent-minors (mapv (fn [branch tag]
                                 [branch (core/arrow (core/eq carrier major (core/constant tag)) (indexed tag))])
                               cases constructors)
        matcher-binders (into [premise [:major carrier]] dependent-minors)
        specified (core/variable :specified)
        dependent-motive (core/bind :lambda [[:specified carrier]]
                               (core/arrow (core/eq carrier major specified) (core/call :motive specified)))
        cases-app
        (core/bind :lambda [[:specified carrier]]
              (apply core/app (str family ".casesOn") [core/u] dependent-motive specified handlers))]
    (into [[core/data-matches? [family [0 0 0] 0 0 constructors [:sort core/one]]]
           [core/recursor-matches? [(str family ".rec") family 1 0
                               (core/bind :forall (conj checked-rules [:major carrier]) (core/call :motive major))
                               (mapv #(vector %1 0 (core/bind :lambda checked-rules %2)) constructors handlers)]]
           [core/record-matches? [(str family ".casesOn") 1 [1] 1 (core/bind :forall cases-binders (core/call :motive major))
                             (core/bind :lambda cases-binders
                                   (apply core/app (str family ".rec") [core/u] (core/variable :motive) (conj handlers major)))]]
           [core/record-matches? ["ByteArray.utf8DecodeChar?.match_1" 1 [1] 1
                             (core/bind :forall matcher-binders (core/call :motive major))
                             (core/bind :lambda matcher-binders
                                   [:apply [:apply cases-app major] (core/app "Eq.refl" [core/one] carrier major)])]]]
          (map-indexed (fn [index tag] [core/constructor-matches? [tag family 0 index 0 0 carrier]]))
          constructors)))


(defn utf8-entry-dispatch-finding [env pool decoder]
  (let [matchers [[core/record-matches? (utf8-entry-record)] [core/record-matches? (utf8-option-matcher-record)]]
        records (into (mapv #(into ["Init.Prelude"] %) (utf8-option-kernel-records))
                      (map #(into [utf8-decoder-owner] %))
                      (concat matchers (utf8-first-byte-records)))
        failures (into (vec (:unmatched_declarations decoder))
                       (keep (fn [[owner match record]]
                               (when-not (match env pool owner record) (first record))))
                       records)]
    (if (seq failures)
      {:kind "construction_obligation" :rule utf8-entry-dispatch-rule
       :reason "the original list entry, first-byte tag or assembled scalar dispatch has an unmatched declaration"
       :unmatched_declarations failures}
      {:kind "conditional_construction" :rule utf8-entry-dispatch-rule
       :list_cases ["nil returns the empty scalar list" "cons forwards the original head and tail"]
       :first_byte_tags utf8-first-byte-tags
       :tag_selection "the original tag selects its own handler with the reflexive equality witness"
       :assembly_cases ["none returns the empty scalar list" "some forwards the original assembled Char"]
       :checked_declarations (mapv (comp first peek) records)
       :pending_contracts ["leading-byte classification, scalar assembly arithmetic and original scalar readback and validity"
                           "raw cursor proofs and actual linked getter, successor and caller ingress"]})))


(def utf8-ascii-assembler "ByteArray.utf8DecodeChar?.assemble₁")

(def ^:private utf8-ascii-assembly-rule "string-utf8-one-byte-scalar-v1")


(defn- byte-bound [width]
  (core/app "HPow.hPow" [core/zero core/zero core/zero] core/nat core/nat core/nat
       (core/app "instHPow" [core/zero core/zero] core/nat core/nat (core/app "instPowNat" [core/zero] core/nat (core/constant "instNatPowNat")))
       (shapes/nat-numeral 2) width))


(defn- scalar-validity [value]
  (let [low (shapes/nat-numeral 55296)
        high (shapes/nat-numeral 57343)
        limit (shapes/nat-numeral 1114112)]
    (core/app "Or" [] (core/lt value low) (core/app "And" [] (core/lt high value) (core/lt value limit)))))


(defn- uint-payload-records [uint width nat-owner]
  (let [carrier (core/constant uint)
        field-type (core/app "BitVec" [] (shapes/nat-numeral width))
        constructor (str uint ".ofBitVec")
        projection (str uint ".toBitVec")
        input (core/variable :input)
        args [[:input carrier]]]
    [["Init.Prelude" core/data-matches? [uint [0 0 0] 0 0 [constructor] [:sort core/one]]]
     ["Init.Prelude" core/constructor-matches? [constructor uint 0 0 0 1 (core/arrow field-type carrier)]]
     ["Init.Prelude" core/record-matches? [projection 1 [1] 0 (core/arrow carrier field-type)
                                     (core/bind :lambda args [:projection uint 0 input])]]
     [nat-owner core/record-matches? [(str uint ".toNat") 1 [1] 0 (core/arrow carrier core/nat)
                                 (core/bind :lambda args
                                       (core/app "BitVec.toNat" [] (shapes/nat-numeral width)
                                            (core/app projection [] input)))]]]))


(defn- bitvector-payload-records []
  (let [capacity (core/variable :capacity)
        width (core/variable :width)
        value (core/variable :value)
        bounded (core/app "Fin" [] capacity)
        payload (core/app "Fin" [] (byte-bound width))
        vector-type (core/app "BitVec" [] width)
        fin-parameters [[:capacity core/nat]]
        fin-args (conj fin-parameters [:value bounded])
        vector-parameters [[:width core/nat]]
        vector-args (conj vector-parameters [:value vector-type])]
    (conj (mapv #(into ["Init.Prelude"] %)
            [[core/data-matches? ["Fin" [0 0 0] 0 1 ["Fin.mk"] (core/arrow core/nat [:sort core/one])]]
             [core/constructor-matches? ["Fin.mk" "Fin" 0 0 1 2
                                     (core/bind :forall (conj fin-parameters [:value core/nat] [nil (core/lt value capacity)]) bounded)]]
             [core/record-matches? ["Fin.val" 1 [1] 0 (core/bind :forall fin-args core/nat)
                               (core/bind :lambda fin-args [:projection "Fin" 0 value])]]
             [core/record-matches? ["Fin.isLt" 2 [] 0 (core/bind :forall fin-args (core/lt (core/app "Fin.val" [] capacity value) capacity))
                               (core/bind :lambda fin-args [:projection "Fin" 1 value])]]
             [core/data-matches? ["BitVec" [0 0 0] 0 1 ["BitVec.ofFin"] (core/arrow core/nat [:sort core/one])]]
             [core/constructor-matches? ["BitVec.ofFin" "BitVec" 0 0 1 1
                                     (core/bind :forall (conj vector-parameters [nil payload]) vector-type)]]
             [core/record-matches? ["BitVec.toFin" 1 [1] 0 (core/bind :forall vector-args payload)
                               (core/bind :lambda vector-args [:projection "BitVec" 0 value])]]
             [core/record-matches? ["BitVec.toNat" 1 [1] 0 (core/bind :forall vector-args core/nat)
                               (core/bind :lambda vector-args
                                     (core/app "Fin.val" [] (byte-bound width) (core/app "BitVec.toFin" [] width value)))]]])
          ["Init.Data.BitVec.BasicAux" core/record-matches?
           ["BitVec.isLt" 2 [] 0
            (core/bind :forall vector-args (core/lt (core/app "BitVec.toNat" [] width value) (byte-bound width)))
            (core/bind :lambda vector-args
                  (core/app "Fin.isLt" [] (byte-bound width) (core/app "BitVec.toFin" [] width value)))]])))


(defn- utf8-scalar-payload-records []
  (let [byte (core/constant "UInt8")
        wide (core/constant "UInt32")
        char (core/constant "Char")
        input (core/variable :input)
        byte-args [[:input byte]]
        payload (core/app "UInt8.toNat" [] input)
        from-width (shapes/nat-numeral 8)
        to-width (shapes/nat-numeral 32)
        convert "UInt8.toUInt32"
        conversion-bound (str convert "._proof_1")
        widen (core/app convert [] input)
        read-widened (core/app "UInt32.toNat" [] widen)
        valid (fn [value] (core/app "UInt32.isValidChar" [] value))
        char-args [[:input char]]
        wide-args [[:input wide]]
        nat-args [[:input core/nat]]]
    (into [["Init.Data.UInt.BasicAux" core/record-matches?
            [convert 1 [1] 0 (core/arrow byte wide)
             (core/bind :lambda byte-args
                   (core/app "UInt32.ofBitVec" []
                        (core/app "BitVec.ofFin" [] to-width
                             (core/app "Fin.mk" [] (byte-bound to-width) payload
                                  (core/app "Nat.lt_trans" [] payload (byte-bound from-width) (byte-bound to-width)
                                       (core/app "BitVec.isLt" [] from-width (core/app "UInt8.toBitVec" [] input))
                                       (core/constant conversion-bound))))))]]
           ["Init.Data.UInt.BasicAux" core/record-matches?
            [conversion-bound 2 [] 0 (core/lt (byte-bound from-width) (byte-bound to-width))]]
           ["Init.Data.UInt.Lemmas" core/record-matches?
            ["UInt8.toNat_toUInt32" 2 [] 0 (core/bind :forall byte-args (core/eq core/nat read-widened payload))
             (core/bind :lambda byte-args (core/app "rfl" [core/one] core/nat read-widened))]]
           ["Init.Prelude" core/data-matches? ["Char" [0 0 0] 0 0 ["Char.mk"] [:sort core/one]]]
           ["Init.Prelude" core/constructor-matches?
            ["Char.mk" "Char" 0 0 0 2 (core/bind :forall (conj wide-args [nil (valid input)]) char)]]
           ["Init.Prelude" core/record-matches?
            ["Char.val" 1 [1] 0 (core/arrow char wide) (core/bind :lambda char-args [:projection "Char" 0 input])]]
           ["Init.Prelude" core/record-matches?
            ["Char.valid" 2 [] 0 (core/bind :forall char-args (valid (core/app "Char.val" [] input)))
             (core/bind :lambda char-args [:projection "Char" 1 input])]]
           ["Init.Prelude" core/record-matches?
            ["UInt32.isValidChar" 1 [1] 0 (core/arrow wide [:sort core/zero])
             (core/bind :lambda wide-args (core/app "Nat.isValidChar" [] (core/app "UInt32.toNat" [] input)))]]
           ["Init.Prelude" core/record-matches?
            ["Nat.isValidChar" 1 [1] 0 (core/arrow core/nat [:sort core/zero]) (core/bind :lambda nat-args (scalar-validity input))]]
           ["Init.Data.Char.Basic" core/record-matches?
            ["Char.toNat" 1 [1] 0 (core/arrow char core/nat)
             (core/bind :lambda char-args (core/app "UInt32.toNat" [] (core/app "Char.val" [] input)))]]]
          (concat (uint-payload-records "UInt8" 8 "Init.Data.UInt.BasicAux")
                  (uint-payload-records "UInt32" 32 "Init.Prelude")
                  (bitvector-payload-records)))))


(defn- utf8-ascii-records []
  (let [byte (core/constant "UInt8")
        char (core/constant "Char")
        input (core/variable :input)
        validity-proof (str utf8-ascii-assembler "._proof_1")
        widen (core/app "UInt8.toUInt32" [] input)
        read-widened (core/app "UInt32.toNat" [] widen)
        tag (core/eq (core/constant utf8-first-byte-family)
                (core/app "ByteArray.utf8DecodeChar?.parseFirstByte" [] input)
                (core/constant (str utf8-first-byte-family ".done")))
        args [[:input byte] [:tag tag]]]
    (into [[utf8-decoder-owner core/record-matches?
            [utf8-ascii-assembler 1 [1] 0 (core/bind :forall args (core/app "Option" [core/zero] char))
             (core/bind :lambda args
                   (core/app "Option.some" [core/zero] char
                        (core/app "Char.mk" [] widen (core/app validity-proof [] input (core/variable :tag)))))]]
           [utf8-decoder-owner core/record-matches?
            [validity-proof 2 [] 0 (core/bind :forall args (scalar-validity read-widened))]]]
          (utf8-scalar-payload-records))))


(defn utf8-ascii-finding [env pool]
  (let [records (utf8-ascii-records)
        failures (into []
                       (keep (fn [[owner match record]]
                               (when-not (match env pool owner record) (first record))))
                       records)]
    (if (seq failures)
      {:kind "construction_obligation" :rule utf8-ascii-assembly-rule
       :reason "the original one-byte scalar assembly, widened payload or validity interface has an unmatched declaration"
       :unmatched_declarations failures}
      {:kind "conditional_construction" :rule utf8-ascii-assembly-rule
       :input "original UInt8 with the original classifier's done equation"
       :result "Option.some of the Char containing the original byte's natural payload"
       :payload_preservation "UInt8.toNat_toUInt32"
       :validity_proof (str utf8-ascii-assembler "._proof_1")
       :checked_declarations (mapv (comp first peek) records)
       :pending_contracts ["classifier masks and the supporting validity proof dependencies"
                           "multi-byte assembly arithmetic and general encoded-list, string and raw-cursor readback"
                           "actual native widening, getter, successor and caller ingress"]})))


(def utf8-two-assembler "ByteArray.utf8DecodeChar?.assemble₂")

(def ^:private utf8-two-assembly-rule "string-utf8-two-byte-scalar-v1")


(defn- uint-numeral [uint value]
  (let [literal [:nat-literal value]]
    (core/app "OfNat.ofNat" [core/zero] (core/constant uint) literal
         (core/app (str uint ".instOfNat") [] literal))))


(defn- utf8-mask-byte [input mask]
  (let [byte (core/constant "UInt8")]
    (core/app "HAnd.hAnd" [core/zero core/zero core/zero] byte byte byte
         (core/app "instHAndOfAndOp" [core/zero] byte (core/constant "instAndOpUInt8"))
         input (uint-numeral "UInt8" mask))))


(defn- utf8-shift-word [payload width]
  (let [word (core/constant "UInt32")]
    (core/app "HShiftLeft.hShiftLeft" [core/zero core/zero core/zero] word word word
         (core/app "instHShiftLeftOfShiftLeft" [core/zero] word (core/constant "instShiftLeftUInt32"))
         payload (uint-numeral "UInt32" width))))


(defn- utf8-join-words [high low]
  (let [word (core/constant "UInt32")]
    (core/app "HOr.hOr" [core/zero core/zero core/zero] word word word
         (core/app "instHOrOfOrOp" [core/zero] word (core/constant "instOrOpUInt32")) high low)))


(def ^:private utf8-continuation-byte "UInt8.isUTF8ContinuationByte")


(defn- utf8-invalid-continuation [byte]
  (core/app "Bool.not" [] (core/app utf8-continuation-byte [] byte)))


(defn- utf8-continuation-byte-record []
  (let [byte (core/constant "UInt8")]
    [utf8-decoder-owner core/record-matches?
     [utf8-continuation-byte 1 [1] 0 (core/arrow byte (core/constant "Bool"))
      (core/bind :lambda [[:input byte]]
            (core/app "BEq.beq" [core/zero] byte
                 (core/app "instBEqOfDecidableEq" [core/zero] byte (core/constant "instDecidableEqUInt8"))
                 (utf8-mask-byte (core/variable :input) 192) (uint-numeral "UInt8" 128)))]]))


(defn- utf8-rejected-continuations [bytes]
  (reduce #(core/app "Bool.or" [] %1 %2) (map utf8-invalid-continuation bytes)))


(defn- utf8-bool-or-record []
  (let [bool (core/constant "Bool")]
    ["Init.Prelude" core/record-matches?
     ["Bool.or" 1 [1] 0 (core/arrow bool (core/arrow bool bool))
      (core/bind :lambda [[:left bool] [:right bool]]
            (core/app "Bool.rec" [core/one] (core/bind :lambda [[nil bool]] bool)
                 (core/variable :right) (core/constant "Bool.true") (core/variable :left)))]]))


(defn- utf8-assembly-word-record [name args leading-mask]
  (let [byte (core/constant "UInt8")
        wide (core/constant "UInt32")
        lanes (subvec [:masked-first :masked-second :masked-third :masked-fourth] 0 (count args))
        shifts (reverse (take (count args) (range 0 24 6)))
        values (map (fn [lane shift]
                      (let [value (core/app "UInt8.toUInt32" [] (core/variable lane))]
                        (if (zero? shift) value (utf8-shift-word value shift))))
                    lanes shifts)
        masks (cons leading-mask (repeat 63))
        bindings (mapv (fn [lane [input _] mask] [lane (utf8-mask-byte (core/variable input) mask)])
                       lanes args masks)
        packed (reduce (fn [body [lane value]] [:let lane byte value body])
                       (reduce utf8-join-words values) (rseq bindings))]
    [name 1 [1] 0 (core/bind :forall args wide) (core/bind :lambda args packed)]))


(defn utf8-two-byte-records []
  (let [byte (core/constant "UInt8")
        wide (core/constant "UInt32")
        char (core/constant "Char")
        bool (core/constant "Bool")
        option (core/app "Option" [core/zero] char)
        none (core/app "Option.none" [core/zero] char)
        left (core/variable :left)
        right (core/variable :right)
        word (core/variable :word)
        args [[:left byte] [:right byte]]
        checked utf8-two-assembler
        unchecked (str checked "Unchecked")
        validity-proof (str checked "._proof_1")
        true-value (core/constant "Bool.true")
        invalid-byte (utf8-invalid-continuation right)
        boundary (uint-numeral "UInt32" 128)
        below (core/app "LT.lt" [core/zero] wide (core/constant "instLTUInt32") word boundary)
        assembled (core/app unchecked [] left right)]
    (into [[utf8-decoder-owner core/record-matches?
            [checked 1 [1] 0 (core/bind :forall args option)
             (core/bind :lambda args
                   (core/app "ite" [core/one] option (core/eq bool invalid-byte true-value)
                        (core/app "instDecidableEqBool" [] invalid-byte true-value) none
                        [:let :word wide assembled
                         (core/app "ite" [core/one] option below (core/app "UInt32.decLt" [] word boundary) none
                              (core/app "Option.some" [core/zero] char
                                   (core/app "Char.mk" [] word (core/app validity-proof [] left right))))]))]]
           [utf8-decoder-owner core/record-matches? (utf8-assembly-word-record unchecked args 31)]
           [utf8-decoder-owner core/record-matches?
            [validity-proof 2 [] 0 (core/bind :forall args (scalar-validity (core/app "UInt32.toNat" [] assembled)))]]
           (utf8-continuation-byte-record)]
          (utf8-scalar-payload-records))))


(defn checked-assembly [env pool records]
  {:declarations (mapv (comp first peek) records)
   :failures (core/unmatched-records env pool records)})


(defn- unmatched-list-assembly [continuation dispatch assembly-failures]
  (vec (distinct (concat (:unmatched_declarations continuation)
                         (:unmatched_declarations dispatch)
                         assembly-failures))))


(defn utf8-two-byte-finding [continuation dispatch {:keys [declarations failures]}]
  (let [failures (unmatched-list-assembly continuation dispatch failures)]
    (if (seq failures)
      {:kind "construction_obligation" :rule utf8-two-assembly-rule
       :reason "the original two-byte assembly, validity witness or list dispatch has an unmatched declaration"
       :unmatched_declarations failures}
      {:kind "conditional_construction" :rule utf8-two-assembly-rule
       :input "original two bytes and remaining list, with the original classifier's oneMore equation"
       :continuation_test "(second & 192) = 128"
       :payload "((first & 31) << 6) | (second & 63), with both original masked bytes widened exactly"
       :overlong_limit 128
       :assembler utf8-two-assembler
       :dispatch [utf8-decoder (str utf8-decoder "._f") (str utf8-decoder ".match_3") (str utf8-decoder ".match_1")]
       :success "the original Char and its stored validity proof, followed by decoding the untouched list tail"
       :validity_proof (str utf8-two-assembler "._proof_1")
       :checked_declarations declarations
       :pending_contracts ["selected bitwise operations and comparisons, and supporting validity proof dependencies"
                           "leading-byte classification, three- and four-byte assembly, indexed and cursor readback"
                           "actual linked decoder and cursor operations"]})))


(def utf8-three-assembler "ByteArray.utf8DecodeChar?.assemble₃")

(def ^:private utf8-three-assembly-rule "string-utf8-three-byte-scalar-v1")


(defn- utf8-surrogate-guard-records []
  (let [wide (core/constant "UInt32")
        left (core/variable :left)
        right (core/variable :right)
        args [[:left wide] [:right wide]]
        word-le (core/app "LE.le" [core/zero] wide (core/constant "instLEUInt32") left right)
        width (shapes/nat-numeral 32)
        bitvec (core/app "BitVec" [] width)
        bits #(core/app "UInt32.toBitVec" [] %)
        num #(core/app "BitVec.toNat" [] width (bits %))
        p (core/variable :p)
        q (core/variable :q)
        dp (core/variable :dp)
        dq (core/variable :dq)
        both (core/app "And" [] p q)
        decide (fn [prop witness] (core/app "Decidable.decide" [] prop witness))
        conjunction-args [[:p [:sort core/zero]] [:q [:sort core/zero]]
                          [:dp (core/app "Decidable" [] p)] [:dq (core/app "Decidable" [] q)]]]
    (mapv #(vector "Init.Prelude" core/record-matches? %)
          [["instLEUInt32" 1 [1] 0 (core/app "LE" [core/zero] wide)
            (core/app "LE.mk" [core/zero] wide
                 (core/bind :lambda args (core/app "LE.le" [core/zero] bitvec (core/app "instLEBitVec" [] width)
                                        (bits left) (bits right))))]
           ["UInt32.decLe" 1 [1] 0 (core/bind :forall args (core/app "Decidable" [] word-le))
            (core/bind :lambda args (core/app "Decidable.intro" [] word-le (core/app "Nat.ble" [] (num left) (num right))
                                   (core/app "Nat.decLe._proof_1" [] (num left) (num right))))]
           ["instDecidableAnd" 1 [1] 0 (core/bind :forall conjunction-args (core/app "Decidable" [] both))
            (core/bind :lambda conjunction-args
                  (core/app "Decidable.intro" [] both (core/app "Bool.and" [] (decide p dp) (decide q dq))
                       (core/app "instDecidableAnd._proof_1" [] p q dp dq)))]
           (core/dependent-if-record true)])))


(defn utf8-three-byte-records []
  (let [byte (core/constant "UInt8")
        wide (core/constant "UInt32")
        char (core/constant "Char")
        bool (core/constant "Bool")
        option (core/app "Option" [core/zero] char)
        none (core/app "Option.none" [core/zero] char)
        lead (core/variable :lead)
        second-byte (core/variable :second)
        third-byte (core/variable :third)
        word (core/variable :word)
        args [[:lead byte] [:second byte] [:third byte]]
        inputs [lead second-byte third-byte]
        checked utf8-three-assembler
        unchecked (str checked "Unchecked")
        validity-proof (str checked "._proof_1")
        assembled (apply core/app unchecked [] inputs)
        bad-continuation (utf8-rejected-continuations [second-byte third-byte])
        true-value (core/constant "Bool.true")
        shortest (uint-numeral "UInt32" 2048)
        below (core/app "LT.lt" [core/zero] wide (core/constant "instLTUInt32") word shortest)
        low (uint-numeral "UInt32" 55296)
        high (uint-numeral "UInt32" 57343)
        le (fn [left right] (core/app "LE.le" [core/zero] wide (core/constant "instLEUInt32") left right))
        surrogate (fn [value] (core/app "And" [] (le low value) (le value high)))
        decide-surrogate (core/app "instDecidableAnd" [] (le low word) (le word high)
                              (core/app "UInt32.decLe" [] low word) (core/app "UInt32.decLe" [] word high))
        outside #(core/app "Not" [] (surrogate %))
        success (core/app "Option.some" [core/zero] char
                     (core/app "Char.mk" [] word (apply core/app validity-proof [] (conj inputs (core/variable :outside)))))
        surrogate-branch (core/app "dite" [core/one] option (surrogate word) decide-surrogate
                              (core/bind :lambda [[nil (surrogate word)]] none)
                              (core/bind :lambda [[:outside (outside word)]] success))]
    (into [[utf8-decoder-owner core/record-matches?
            [checked 1 [1] 0 (core/bind :forall args option)
             (core/bind :lambda args
                   (core/app "ite" [core/one] option (core/eq bool bad-continuation true-value)
                        (core/app "instDecidableEqBool" [] bad-continuation true-value) none
                        [:let :word wide assembled
                         (core/app "ite" [core/one] option below (core/app "UInt32.decLt" [] word shortest) none surrogate-branch)]))]]
           [utf8-decoder-owner core/record-matches? (utf8-assembly-word-record unchecked args 15)]
           [utf8-decoder-owner core/record-matches?
            [validity-proof 2 [] 0 (core/bind :forall (conj args [nil (outside assembled)])
                                        (core/app "UInt32.isValidChar" [] assembled))]]
           (utf8-continuation-byte-record)
           (utf8-bool-or-record)]
          (concat (utf8-surrogate-guard-records) (utf8-scalar-payload-records)))))


(defn utf8-three-byte-finding [continuation dispatch {:keys [declarations failures]}]
  (let [failures (unmatched-list-assembly continuation dispatch failures)]
    (if (seq failures)
      {:kind "construction_obligation" :rule utf8-three-assembly-rule
       :reason "the original three-byte assembly, guards, validity or list dispatch has an unmatched declaration"
       :unmatched_declarations failures}
      {:kind "conditional_construction" :rule utf8-three-assembly-rule
       :input "original three bytes and remaining list, with the original classifier's twoMore equation"
       :continuation_tests ["(second & 192) = 128" "(third & 192) = 128"]
       :payload "((first & 15) << 12) | ((second & 63) << 6) | (third & 63)"
       :overlong_limit 2048
       :surrogate_range [55296 57343]
       :assembler utf8-three-assembler
       :dispatch [utf8-decoder (str utf8-decoder "._f") (str utf8-decoder ".match_6") (str utf8-decoder ".match_1")]
       :success "the original Char and its stored validity proof, followed by decoding the untouched list tail"
       :validity_proof (str utf8-three-assembler "._proof_1")
       :checked_declarations declarations
       :pending_contracts ["leading-byte classifier, numerical operators and proof dependencies"
                           "three-byte indexed branch, four-byte assembly and raw cursor readback"
                           "actual linked decoder and cursor operations"]})))


(def utf8-four-assembler "ByteArray.utf8DecodeChar?.assemble₄")

(def ^:private utf8-four-assembly-rule "string-utf8-four-byte-scalar-v1")


(defn- utf8-word-lt [left right]
  (core/app "LT.lt" [core/zero] (core/constant "UInt32") (core/constant "instLTUInt32") left right))


(defn- utf8-word-order-records []
  (let [wide (core/constant "UInt32")
        left (core/variable :left)
        right (core/variable :right)
        args [[:left wide] [:right wide]]
        less (utf8-word-lt left right)
        width (shapes/nat-numeral 32)
        vector-type (core/app "BitVec" [] width)
        bits #(core/app "UInt32.toBitVec" [] %)
        value #(core/app "BitVec.toNat" [] width (bits %))]
    (mapv #(vector "Init.Prelude" core/record-matches? %)
          [["instLTUInt32" 1 [1] 0 (core/app "LT" [core/zero] wide)
            (core/app "LT.mk" [core/zero] wide
                 (core/bind :lambda args (core/app "LT.lt" [core/zero] vector-type (core/app "instLTBitVec" [] width)
                                        (bits left) (bits right))))]
           ["UInt32.decLt" 1 [1] 0 (core/bind :forall args (core/app "Decidable" [] less))
            (core/bind :lambda args
                  (core/app "Decidable.intro" [] less (core/app "Nat.ble" [] (core/succ (value left)) (value right))
                       (core/app "instDecidableLtBitVec._proof_1" [] width (bits left) (bits right))))]
           (core/dependent-if-record true)])))


(defn utf8-four-byte-records []
  (let [byte (core/constant "UInt8")
        wide (core/constant "UInt32")
        char (core/constant "Char")
        bool (core/constant "Bool")
        option (core/app "Option" [core/zero] char)
        none (core/app "Option.none" [core/zero] char)
        args [[:lead byte] [:second byte] [:third byte] [:fourth byte]]
        inputs (mapv (comp core/variable first) args)
        word (core/variable :word)
        checked utf8-four-assembler
        unchecked (str checked "Unchecked")
        validity-proof (str checked "._proof_1")
        assembled (apply core/app unchecked [] inputs)
        bad-continuation (utf8-rejected-continuations (subvec inputs 1))
        true-value (core/constant "Bool.true")
        lower (uint-numeral "UInt32" 65536)
        upper (uint-numeral "UInt32" 1114111)
        reject (fn [left right witness otherwise]
                 (let [guard (utf8-word-lt left right)]
                   (core/app "dite" [core/one] option guard (core/app "UInt32.decLt" [] left right)
                        (core/bind :lambda [[nil guard]] none)
                        (core/bind :lambda [[witness (core/app "Not" [] guard)]] otherwise))))
        success (core/app "Option.some" [core/zero] char
                     (core/app "Char.mk" [] word
                          (apply core/app validity-proof [] (conj inputs (core/variable :minimum) (core/variable :maximum)))))
        checked-word (reject word lower :minimum (reject upper word :maximum success))
        proof-args (conj args [nil (core/app "Not" [] (utf8-word-lt assembled lower))]
                         [nil (core/app "Not" [] (utf8-word-lt upper assembled))])]
    (into [[utf8-decoder-owner core/record-matches?
            [checked 1 [1] 0 (core/bind :forall args option)
             (core/bind :lambda args
                   (core/app "ite" [core/one] option (core/eq bool bad-continuation true-value)
                        (core/app "instDecidableEqBool" [] bad-continuation true-value) none
                        [:let :word wide assembled checked-word]))]]
           [utf8-decoder-owner core/record-matches? (utf8-assembly-word-record unchecked args 7)]
           [utf8-decoder-owner core/record-matches?
            [validity-proof 2 [] 0 (core/bind :forall proof-args (core/app "UInt32.isValidChar" [] assembled))]]
           (utf8-continuation-byte-record)
           (utf8-bool-or-record)]
          (concat (utf8-word-order-records) (utf8-scalar-payload-records)))))


(defn utf8-four-byte-finding [continuation dispatch {:keys [declarations failures]}]
  (let [failures (unmatched-list-assembly continuation dispatch failures)]
    (if (seq failures)
      {:kind "construction_obligation" :rule utf8-four-assembly-rule
       :reason "the original four-byte assembly, guards, validity or list dispatch has an unmatched declaration"
       :unmatched_declarations failures}
      {:kind "conditional_construction" :rule utf8-four-assembly-rule
       :input "original four bytes and remaining list, with the original classifier's threeMore equation"
       :continuation_tests ["(second & 192) = 128" "(third & 192) = 128" "(fourth & 192) = 128"]
       :payload "((first & 7) << 18) | ((second & 63) << 12) | ((third & 63) << 6) | (fourth & 63)"
       :overlong_limit 65536
       :maximum_scalar 1114111
       :assembler utf8-four-assembler
       :dispatch [utf8-decoder (str utf8-decoder "._f") (str utf8-decoder ".match_8") (str utf8-decoder ".match_1")]
       :success "the original Char and its stored validity proof, followed by decoding the untouched list tail"
       :validity_proof (str utf8-four-assembler "._proof_1")
       :checked_declarations declarations
       :pending_contracts ["leading-byte classifier, numerical operators and proof dependencies"
                           "four-byte indexed dispatch and raw cursor readback"
                           "actual linked decoder and cursor operations"]})))


(def utf8-indexed-decoder "ByteArray.utf8DecodeChar?")

(def ^:private byte-array-get-instance "ByteArray.instGetElemNatUInt8LtSize")


(defn- indexed-byte-bound [array idx]
  (core/lt idx (core/app "ByteArray.size" [] array)))


(defn- indexed-byte-bindings []
  [[:array (core/constant "ByteArray")] [:index core/nat]])


(defn- indexed-byte-predicate []
  (core/bind :lambda (indexed-byte-bindings) (indexed-byte-bound (core/variable :array) (core/variable :index))))


(defn- utf8-indexed-record []
  (let [array-type (core/constant "ByteArray")
        byte (core/constant "UInt8")
        char (core/constant "Char")
        option (core/app "Option" [core/zero] char)
        none (core/app "Option.none" [core/zero] char)
        first-byte (core/constant utf8-first-byte-family)
        match-tag (str utf8-indexed-decoder ".match_1")
        array (core/variable :array)
        index (core/variable :index)
        size (core/app "ByteArray.size" [] array)
        at (fn [idx witness]
             (core/app "GetElem.getElem" [core/zero core/zero core/zero] array-type core/nat byte (indexed-byte-predicate)
                  (core/constant byte-array-get-instance) array idx witness))
        initial (at index (core/variable :here))
        tag (core/app (str utf8-indexed-decoder ".parseFirstByte") [] initial)
        index+ (fn [idx step] (core/natural-add idx (shapes/nat-numeral step)))
        bounded (fn [idx proof success]
                  (let [inside (core/lt idx size)]
                    (core/app "dite" [core/one] option inside (core/app "Nat.decLt" [] idx size)
                         (core/bind :lambda [[proof inside]] success)
                         (core/bind :lambda [[nil (core/app "Not" [] inside)]] none))))
        read-continuations
        (fn [assembler offsets]
          (let [last-index (index+ index (peek offsets))
                proof (core/variable :last-bound)
                preceding (for [offset (pop offsets)
                                :let [idx (index+ index offset)
                                      gap (- (peek offsets) offset)]]
                            (at idx (core/app "Nat.lt_of_le_of_lt" [] idx (index+ idx gap) size
                                         (core/app "Nat.le_add_right" [] idx (shapes/nat-numeral gap)) proof)))]
            (bounded last-index :last-bound
                     (apply core/app (str utf8-indexed-decoder "." assembler) [] initial
                            (concat preceding [(at last-index proof)])))))
        tags (mapv (fn [name result]
                     (core/bind :lambda [[:tag (core/eq first-byte tag (core/constant (str utf8-first-byte-family "." name)))]]
                           result))
                   utf8-first-byte-tags
                   [none (core/app utf8-ascii-assembler [] initial (core/variable :tag))
                    (read-continuations "assemble₂" [1])
                    (read-continuations "assemble₃" [1 2])
                    (read-continuations "assemble₄" [1 2 3])])
        selected (apply core/app match-tag [core/one] (core/bind :lambda [[nil first-byte]] option) tag tags)
        args (indexed-byte-bindings)]
    [utf8-indexed-decoder 1 [1] 0 (core/bind :forall args option)
     (core/bind :lambda args (bounded index :here selected))]))


(defn- indexed-access-records []
  (let [byte (core/constant "UInt8")
        bytes (core/constant "ByteArray")
        packed (core/app "Array" [core/zero] byte)
        array (core/variable :array)
        index (core/variable :index)
        bound (core/variable :bound)
        data (core/variable :data)
        array-of (fn [data] (core/app "ByteArray.mk" [] data))
        packed-bound (fn [data idx] (core/lt idx (core/app "Array.size" [core/zero] byte data)))
        originals (indexed-byte-bindings)
        bounds (conj originals [:bound (indexed-byte-bound array index)])
        predicate (indexed-byte-predicate)
        packed-predicate (core/bind :lambda [[:data packed] [:index core/nat]] (packed-bound data index))]
    [["Init.Data.ByteArray.Basic" core/record-matches?
      [byte-array-get-instance 1 [1] 0 (core/app "GetElem" [core/zero core/zero core/zero] bytes core/nat byte predicate)
       (core/app "GetElem.mk" [core/zero core/zero core/zero] bytes core/nat byte predicate
            (core/bind :lambda bounds (core/app "ByteArray.get" [] array index bound)))]]
     ["Init.Data.ByteArray.Basic" core/record-matches?
      ["ByteArray.get" 1 [1] 0 (core/bind :forall bounds byte)
       (core/bind :lambda bounds
             (core/app "ByteArray.get.match_1" [core/one] (core/bind :lambda bounds byte) array index bound
                  (core/bind :lambda [[:data packed] [:index core/nat] [:bound (indexed-byte-bound (array-of data) index)]]
                        (core/app "GetElem.getElem" [core/zero core/zero core/zero] packed core/nat byte packed-predicate
                             (core/app "Array.instGetElemNatLtSize" [core/zero] byte) data index bound))))]]
     ["Init.Prelude" core/record-matches?
      ["ByteArray.size" 1 [1] 0 (core/arrow bytes core/nat)
       (core/bind :lambda [[:array bytes]]
             (core/app "ByteArray.size.match_1" [core/one] (core/bind :lambda [[nil bytes]] core/nat) array
                  (core/bind :lambda [[:data packed]] (core/app "Array.size" [core/zero] byte data))))]]]))


(defn- indexed-storage-records []
  (let [container (core/variable :container)
        index-type (core/variable :index-type)
        element (core/variable :element)
        fits (core/variable :fits)
        element-type [:sort [:successor core/w]]
        parameters [[:container [:sort [:successor core/u]]] [:index-type [:sort [:successor core/v]]]
                    [:element (core/app "outParam" [[:successor [:successor core/w]]] element-type)]
                    [:fits (core/app "outParam" [[:max [:successor core/u] [:successor core/v]]]
                                (core/arrow container (core/arrow index-type [:sort core/zero])))]]
        collection (core/app "GetElem" [core/u core/v core/w] container index-type element fits)
        getter (conj parameters [:instance collection])
        read-type (core/bind :forall [[:source container] [:idx index-type]
                                 [nil (core/call :fits (core/variable :source) (core/variable :idx))]] element)
        alpha (core/variable :alpha)
        array (core/variable :array)
        index (core/variable :index)
        bound (core/variable :bound)
        structure (core/app "Array" [core/u] alpha)
        stored (core/app "Array.toList" [core/u] alpha array)
        limit (core/app "Array.size" [core/u] alpha array)
        length (core/app "List.length" [core/u] alpha stored)
        args [[:alpha [:sort [:successor core/u]]] [:array structure]]
        valid (conj args [:index core/nat] [:bound (core/lt index limit)])
        read (core/app "Array.getInternal" [core/u] alpha array index bound)
        predicate (core/bind :lambda [[:array structure] [:index core/nat]] (core/lt index limit))
        instance-type (core/app "GetElem" [core/u core/zero core/u] structure core/nat alpha predicate)]
    [["Init.GetElem" core/record-matches?
      ["GetElem.getElem" 1 [1] 3 (core/bind :forall getter read-type)
       (core/bind :lambda getter [:projection "GetElem" 0 (core/variable :instance)])]]
     ["Init.GetElem" core/record-matches?
      ["Array.instGetElemNatLtSize" 1 [1] 1 (core/bind :forall [(first args)] instance-type)
       (core/bind :lambda [(first args)]
             (core/app "GetElem.mk" [core/u core/zero core/u] structure core/nat alpha predicate
                  (core/bind :lambda (subvec valid 1) read)))]]
     ["Init.Prelude" core/record-matches?
      ["Array.getInternal" 1 [1] 1 (core/bind :forall valid alpha)
       (core/bind :lambda valid
             (core/app "List.get" [core/u] alpha stored (core/app "Fin.mk" [] length index bound)))]]
     ["Init.Prelude" core/record-matches?
      ["Array.size" 1 [1] 1 (core/bind :forall args core/nat) (core/bind :lambda args length)]]]))


(defn- indexed-bound-records []
  (let [a (core/variable :a)
        b (core/variable :b)
        c (core/variable :c)
        args [[:a core/nat] [:b core/nat]]
        le (fn [left right] (core/app "LE.le" [core/zero] core/nat (core/constant "instLENat") left right))]
    [["Init.Prelude" core/record-matches? (core/natural-lt-decision-record)]
     ["Init.Prelude" core/record-matches?
      ["Nat.lt_of_le_of_lt" 2 [] 0
       (core/bind :forall (conj args [:c core/nat] [nil (le a b)] [nil (core/lt b c)]) (core/lt a c))]]
     ["Init.Data.Nat.Basic" core/record-matches?
      ["Nat.le_add_right" 2 [] 0 (core/bind :forall args (le a (core/natural-add a b)))]]]))


(defn- indexed-offset [offset]
  (if (zero? offset) "i" (str "i + " offset)))


(defn- indexed-width-finding [records shared-failures [width tag rule assembler assembly]]
  (let [{:keys [declarations failures]} assembly
        failures (into (vec failures) shared-failures)
        last-offset (dec width)]
    (if (seq failures)
      {:kind "construction_obligation" :rule rule :encoding_width width
       :reason "the original indexed dispatcher, bounds, reads or scalar assembly have an unmatched declaration"
       :unmatched_declarations failures}
      {:kind "conditional_construction" :rule rule
       :dispatcher utf8-indexed-decoder
       :selected_tag (str tag " on the original bytes[i]")
       :reads (mapv (fn [offset]
                      (let [index (indexed-offset offset)]
                        {:index index :bound (str index " < bytes.size")}))
                    (range width))
       :transported_bounds
       (mapv (fn [offset] {:index (indexed-offset offset)
                          :from_guard (str (indexed-offset last-offset) " < bytes.size")
                          :added (- last-offset offset)
                          :proof_calls ["Nat.le_add_right" "Nat.lt_of_le_of_lt"]})
             (range 1 last-offset))
       :truncated_result "Option.none"
       :success "returns the original assembled Char and its stored validity witness"
       :validity_proof (str assembler "._proof_1")
       :encoding_width width
       :result_carrier "Option Char"
       :checked_declarations (into (mapv (comp first peek) records) declarations)
       :pending_contracts ["complete storage, numeral, classifier and arithmetic dependency closure"
                           "retained production links for list suffix identity and raw cursor advancement"
                           "actual linked decoder and cursor operations"]})))


(defn utf8-indexed-findings [env pool widths]
  (let [records (into [[utf8-decoder-owner core/record-matches? (utf8-indexed-record)]]
                      (concat (indexed-access-records)
                              (indexed-storage-records)
                              (indexed-bound-records)
                              [["Init.Prelude" core/record-matches? (core/dependent-if-record true)]]
                              (map #(into [utf8-decoder-owner] %) (utf8-first-byte-records))
                              (map #(into ["Init.Prelude"] %) (utf8-option-kernel-records))))
        failures (core/unmatched-records env pool records)]
    (mapv #(indexed-width-finding records failures %) widths)))


(def raw-next "String.Pos.Raw.next")

(def raw-at-end "String.Pos.Raw.atEnd")

(def ^:private raw-next-rule "string-raw-next-scalar-width-v1")

(def ^:private raw-end-rule "string-raw-end-byte-size-v1")

(def ^:private raw-type (core/constant "String.Pos.Raw"))

(def ^:private string-type (core/constant "String"))

(def ^:private raw-offset "String.Pos.Raw.byteIdx")

(def ^:private raw-ctor "String.Pos.Raw.mk")

(def ^:private string-core-owner "Init.Data.String.Basic")


(defn- raw-byteIdx [pos] (core/app raw-offset [] pos))


(defn- original-string-bytes [s] (core/app "String.toByteArray" [] s))


(defn- original-string-size [s] (core/app "ByteArray.size" [] (original-string-bytes s)))


(defn- raw-position-records []
  (let [pos (core/variable :pos)]
    [["Init.Prelude" core/data-matches? ["String.Pos.Raw" [0 0 0] 0 0 [raw-ctor] [:sort core/one]]]
     ["Init.Prelude" core/constructor-matches? [raw-ctor "String.Pos.Raw" 0 0 0 1 (core/arrow core/nat raw-type)]]
     ["Init.Prelude" core/record-matches?
      [raw-offset 1 [1] 0 (core/arrow raw-type core/nat)
       (core/bind :lambda [[:pos raw-type]] [:projection "String.Pos.Raw" 0 pos])]]]))


(defn- raw-width-records []
  (let [char (core/constant "Char")
        wide (core/constant "UInt32")
        value (core/variable :value)
        code (core/variable :code)
        pick (fn [rest [value-width n proof]]
               (let [literal (shapes/nat-numeral n)
                     capacity (core/constant "UInt32.size")
                     bound (core/lt literal capacity)
                     fits (core/app "of_decide_eq_true" [] bound (core/app "Nat.decLt" [] literal capacity) (core/constant proof))
                     word (core/app "UInt32.ofNatLT" [] literal fits)
                     le (core/app "LE.le" [core/zero] wide (core/constant "instLEUInt32") value word)]
                 (core/app "ite" [core/one] core/nat le (core/app "UInt32.decLe" [] value word)
                      (shapes/nat-numeral value-width) rest)))
        width-cases [[3 65535 "Char.utf8Size._proof_3"]
                     [2 2047 "Char.utf8Size._proof_2"]
                     [1 127 "Char.utf8Size._proof_1"]]]
    [["Init.Prelude" core/record-matches?
      ["Char.utf8Size" 1 [1] 0 (core/arrow char core/nat)
       (core/bind :lambda [[:code char]]
             [:let :value wide (core/app "Char.val" [] code) (reduce pick (shapes/nat-numeral 4) width-cases)])]]
     ["Init.Prelude" core/record-matches?
      ["UInt32.size" 1 [1] 0 core/nat (shapes/nat-numeral 4294967296)]]
     ["Init.Prelude" core/record-matches?
      ["UInt32.ofNatLT" 1 [1] 0
       (core/bind :forall [[:value core/nat] [nil (core/lt value (core/constant "UInt32.size"))]] wide)
       (core/bind :lambda [[:value core/nat] [:fits (core/lt value (core/constant "UInt32.size"))]]
             (core/app "UInt32.ofBitVec" []
                  (core/app "BitVec.ofNatLT" [] (shapes/nat-numeral 32) value (core/variable :fits))))]]]))


(defn- raw-next-records []
  (let [char (core/constant "Char")
        list-type (core/app "List" [core/zero] char)
        code (core/variable :code)
        pos (core/variable :pos)
        s (core/variable :s)
        input [[:s string-type] [:pos raw-type]]
        add-instance (core/constant "String.instHAddRawChar")
        add-char #(core/app "HAdd.hAdd" [core/zero core/zero core/zero] raw-type char raw-type add-instance %1 %2)
        raw-add-type (core/app "HAdd" [core/zero core/zero core/zero] raw-type char raw-type)
        raw-zero [:nat-literal 0]
        getter "String.Pos.Raw.get"
        raw-get-aux "String.Pos.Raw.utf8GetAux"
        offset-after (core/natural-add (raw-byteIdx pos) (core/app "Char.utf8Size" [] code))
        args [[:alpha [:sort [:successor core/u]]] [:beta [:sort [:successor core/v]]]
              [:gamma (core/app "outParam" [[:successor [:successor core/w]]] [:sort [:successor core/w]])]]
        alpha (core/variable :alpha) beta (core/variable :beta) gamma (core/variable :gamma)
        instance (core/app "HAdd" [core/u core/v core/w] alpha beta gamma)
        operator (conj args [:instance instance])]
    (into [[string-core-owner core/record-matches?
            [raw-next 1 [1] 0 (core/bind :forall input raw-type)
             (core/bind :lambda input [:let :code char (core/app getter [] s pos) (add-char pos code)])]]
           [string-core-owner core/record-matches?
            [getter 1 [1] 0 (core/bind :forall input char)
             (core/bind :lambda input
                   (core/app raw-get-aux [] (core/app "String.toList" [] s)
                        (core/app "OfNat.ofNat" [core/zero] raw-type raw-zero (core/constant "String.instOfNatRaw")) pos))]]
           [string-core-owner core/record-matches?
            [raw-get-aux 1 [1] 0 (core/arrow list-type (core/arrow raw-type (core/arrow raw-type char)))
             (core/bind :lambda [[:chars list-type] [:from raw-type] [:pos raw-type]]
                   (core/app "List.brecOn" [core/one core/zero] char
                        (core/bind :lambda [[nil list-type]] (core/arrow raw-type (core/arrow raw-type char)))
                        (core/variable :chars) (core/constant (str raw-get-aux "._f")) (core/variable :from) pos))]]
           ["Init.Data.String.Bootstrap" core/record-matches?
            ["String.instOfNatRaw" 1 [1] 0 (core/app "OfNat" [core/zero] raw-type raw-zero)
             (core/app "OfNat.mk" [core/zero] raw-type raw-zero (core/app raw-ctor [] (shapes/nat-numeral 0)))]]
           ["Init.Data.String.PosRaw" core/record-matches?
            ["String.instHAddRawChar" 1 [1] 0 raw-add-type
             (core/app "HAdd.mk" [core/zero core/zero core/zero] raw-type char raw-type
                  (core/bind :lambda [[:pos raw-type] [:code char]] (core/app raw-ctor [] offset-after)))]]
           ["Init.Prelude" core/record-matches?
            ["HAdd.hAdd" 1 [1] 3 (core/bind :forall operator (core/arrow alpha (core/arrow beta gamma)))
             (core/bind :lambda operator [:projection "HAdd" 0 (core/variable :instance)])]]]
          (concat (raw-position-records) (raw-width-records)
                  (filter (fn [[_ _ [name]]] (#{"instLEUInt32" "UInt32.decLe"} name))
                          (utf8-surrogate-guard-records))))))


(defn- raw-end-records []
  (let [bool (core/constant "Bool")
        s (core/variable :s)
        pos (core/variable :pos)
        input [[:s string-type] [:pos raw-type]]
        matcher "String.Pos.Raw.get?.match_1"
        size (core/app "String.utf8ByteSize" [] s)
        offset (raw-byteIdx pos)
        decide (core/app "Decidable.decide" [] (core/app "GE.ge" [core/zero] core/nat (core/constant "instLENat") offset size)
                    (core/app "Nat.decLe" [] size offset))
        args (conj (into [[:motive (core/arrow string-type (core/arrow raw-type [:sort core/u]))]] input)
                   [:case (core/bind :forall input (core/call :motive s pos))])]
    (into [[string-core-owner core/record-matches?
            [raw-at-end 1 [1] 0 (core/bind :forall input bool)
             (core/bind :lambda input
                   (core/app matcher [core/one] (core/bind :lambda input bool) s pos (core/bind :lambda input decide)))]]
           [string-core-owner core/record-matches?
            [matcher 1 [1] 1 (core/bind :forall args (core/call :motive s pos))
             (core/bind :lambda args (core/call :case s pos))]]
           ["Init.Prelude" core/record-matches?
            ["String.utf8ByteSize" 1 [1] 0 (core/arrow string-type core/nat)
             (core/bind :lambda [[:s string-type]] (original-string-size s))]]]
          (raw-position-records))))


(defn raw-next-finding [env pool]
  (let [records (raw-next-records)
        failures (core/unmatched-records env pool records)]
    (if (seq failures)
      {:kind "construction_obligation" :rule raw-next-rule
       :reason "the original raw successor, scalar getter or positive-width offset has an unmatched declaration"
       :unmatched_declarations failures}
      {:kind "conditional_construction" :rule raw-next-rule
       :input "the original string and original raw byte offset"
       :result "the original offset plus the positive UTF-8 width of the scalar returned by the original getter"
       :scalar_widths [1 2 3 4]
       :checked_declarations (mapv (comp first peek) records)
       :pending_contracts ["valid scalar boundary, arbitrary interior and beyond-end readback"
                           "original linked runtime provider and caller input obligations"]})))


(defn raw-end-finding [env pool]
  (let [records (raw-end-records)
        failures (core/unmatched-records env pool records)]
    (if (seq failures)
      {:kind "construction_obligation" :rule raw-end-rule
       :reason "the original end comparison, stored byte size or original raw offset has an unmatched declaration"
       :unmatched_declarations failures}
      {:kind "conditional_construction" :rule raw-end-rule
       :result "the test decides whether the original offset is at least the original stored byte size"
       :checked_declarations (mapv (comp first peek) records)
       :pending_contracts ["the original linked end-test implementation"]})))


(def ^:private raw-boundary-owner "Purelib.Data.ByteArray.UTF8")

(def ^:private raw-boundary-rule "string-raw-next-valid-byte-boundary-v1")

(def ^:private raw-boundary-prefix (str "_private." raw-boundary-owner ".0." raw-boundary-owner "."))

(def ^:private raw-boundary-step (str raw-boundary-prefix "rawCursorStep"))

(def raw-boundary-valid (str raw-boundary-owner ".rawNextValid"))

(def ^:private raw-boundary-successor (str raw-boundary-prefix "validSuccessor"))


(defn- raw-boundary-records []
  (let [s (core/variable :s)
        pos (core/variable :pos)
        width (core/variable :width)
        byte (core/constant "UInt8")
        bytes-type (core/constant "ByteArray")
        char (core/constant "Char")
        chars (core/app "List" [core/zero] char)
        storage (original-string-bytes s)
        original (raw-byteIdx pos)
        valid? #(core/app "String.Pos.Raw.IsValid" [] s %)
        next (core/app raw-next [] s pos)
        read-byte (core/app "GetElem.getElem" [core/zero core/zero core/zero] bytes-type core/nat byte (indexed-byte-predicate)
                       (core/constant byte-array-get-instance) storage original (core/variable :inside))
        leading (str raw-boundary-prefix "leadingWidth")
        width-class (str raw-boundary-prefix "widthClass")
        width-body
        (reduce (fn [rest [limit result]]
                  (let [n (shapes/nat-numeral limit)]
                    (core/app "ite" [core/one] core/nat (core/lt (core/variable :n) n) (core/app "Nat.decLt" [] (core/variable :n) n)
                         (shapes/nat-numeral result) rest)))
                (shapes/nat-numeral 1) [[248 4] [240 3] [224 2] [192 1]])
        offset-result (core/natural-add original (core/app leading [] read-byte))
        args [[:s string-type] [:pos raw-type] [nil (valid? pos)]
              [:inside (core/lt original (original-string-size s))]]
        span (core/variable :span)
        decoded (core/app (str raw-boundary-owner ".Decoded") [] span)
        readback
        (core/app "Option.map" [core/zero core/zero] decoded chars
             (core/bind :lambda [[:witness decoded]]
                   (core/app "Subtype.val" [core/one] chars
                        (core/bind :lambda [[:characters chars]]
                              (core/eq bytes-type span (core/app "List.utf8Encode" [] (core/variable :characters))))
                        (core/variable :witness)))
             (core/app (str raw-boundary-owner ".decode?") [] span))
        scalar (core/app "String.Pos.Raw.get" [] s pos)
        singleton (core/app "List.cons" [core/zero] char scalar (core/app "List.nil" [core/zero] char))
        result (core/app "And" [] (core/eq core/nat (raw-byteIdx next) (core/natural-add original width))
                    (core/app "And" [] (valid? next)
                         (core/app "And" []
                              (core/eq (core/app "Option" [core/zero] chars) readback (core/app "Option.some" [core/zero] chars singleton))
                              (core/app (str raw-boundary-prefix "ScalarGet") [] scalar
                                   (core/app "Purelib.Data.ByteArray.toList" [] span)))))]
    (mapv #(vector raw-boundary-owner core/record-matches? %)
          [[width-class 1 [1] 0 (core/arrow core/nat core/nat) (core/bind :lambda [[:n core/nat]] width-body)]
           [leading 1 [1] 0 (core/arrow byte core/nat)
            (core/bind :lambda [[:byte byte]] (core/app width-class [] (core/app "UInt8.toNat" [] (core/variable :byte))))]
           [raw-boundary-successor 2 [] 0 (core/bind :forall args (valid? (core/app raw-ctor [] offset-result)))]
           [raw-boundary-step 2 [] 0
            (core/bind :forall args
                  [:let :width core/nat (core/app leading [] read-byte)
                   [:let :span bytes-type (core/app "ByteArray.extract" [] storage original (core/natural-add original width))
                    result]])]
           [raw-boundary-valid 2 [] 0 (core/bind :forall args (valid? next))]])))


(defn raw-boundary-finding [env pool raw]
  (let [records (raw-boundary-records)
        logical-dependencies (obs/logical-dependency-reader pool)
        retain-all? (fn [from to]
                      (when-let [ref (core/declaration env pool raw-boundary-owner from)]
                        (let [selected (set (map names/render (logical-dependencies ref)))]
                          (every? selected to))))
        failures (into (vec (:unmatched_declarations raw))
                       (core/unmatched-records env pool records))
        failures (cond-> failures
                   (not (retain-all? raw-boundary-valid [raw-boundary-step]))
                   (conj raw-boundary-valid)
                   (not (retain-all? raw-boundary-step [raw-boundary-successor]))
                   (conj raw-boundary-step))]
    (if (seq failures)
      {:kind "construction_obligation" :rule raw-boundary-rule
       :reason "the original valid-cursor successor or its checked byte-width proof has an unmatched declaration"
       :unmatched_declarations (vec (distinct failures))}
      {:kind "conditional_construction" :rule raw-boundary-rule
       :premises ["the original raw position is a valid boundary of the original string"
                  "the original offset is below the original byte-array size"]
       :result "the next valid original boundary is the original offset plus the selected leading-byte width"
       :width_intervals [[0 192 1] [192 224 2] [224 240 3] [240 248 4] [248 256 1]]
       :proof_references [raw-boundary-successor raw-boundary-step raw-boundary-valid]
       :checked_declarations (mapv (comp first peek) records)
       :pending_contracts ["arbitrary interior and beyond-end cursor cases"
                           "the original linked runtime provider and actual caller ingress"]})))

