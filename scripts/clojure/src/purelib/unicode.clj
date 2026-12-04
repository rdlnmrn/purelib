(ns purelib.unicode
  "Ordering of Unicode names by codepoint.")

(set! *warn-on-reflection* true)

(defn compare-points [^String a ^String b]
  (loop [i 0 j 0]
    (if (or (= i (.length a)) (= j (.length b)))
      (compare (- (.length a) i) (- (.length b) j))
      (let [x (.codePointAt a i) y (.codePointAt b j)]
        (if (= x y)
          (recur (+ i (Character/charCount x)) (+ j (Character/charCount y)))
          (compare x y))))))
