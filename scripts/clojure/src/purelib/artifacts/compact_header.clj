(ns purelib.artifacts.compact-header
  "Bounded framing for compacted Lean module data without runtime closures."
  (:require [purelib.validation :refer [require!]])
  (:import [java.nio ByteBuffer]))

(set! *warn-on-reflection* true)

(defn read!
  "Return the saved address, root and object bounds using a little-endian byte reader."
  [file-size read-bytes]
  (let [^ByteBuffer fixed (read-bytes 0 96)
        layout (.get fixed 5)
        base (.getLong fixed 80)]
    (require! (and (= [111 108 101 97 110] (mapv #(.get fixed (int %)) (range 5)))
                   (= 1 (.get fixed 6)) (zero? (bit-and file-size 7)))
              "invalid compact artifact marker, alignment or numeral flags")
    (case layout
      2 {:format layout :base base :root (.getLong fixed 88) :first-object 96 :data-end file-size}
      4 (let [data-size (.getLong fixed 88)]
          ;; Lean's module writers disallow closures. Their relocation trailer is two zero UInt32s.
          (require! (and (<= 8 data-size) (= data-size (- file-size 104)))
                    "invalid compact artifact data size")
          (let [data-end (+ 96 data-size)
                ^ByteBuffer root (read-bytes 96 8)
                ^ByteBuffer trailer (read-bytes data-end 8)]
            (require! (zero? (.getLong trailer 0)) "unexpected compact artifact relocation trailer")
            {:format layout :base base :root (.getLong root 0) :first-object 104 :data-end data-end}))
      (throw (ex-info "unsupported compact artifact format" {:format layout})))))

(defn module-fields [format]
  (case (int format)
    2 5
    4 7))
