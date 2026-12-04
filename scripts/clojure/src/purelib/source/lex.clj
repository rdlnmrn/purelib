(ns purelib.source.lex
  "Finite Lean source tokens and literal masking with codepoint offsets."
  (:require [clojure.string :as str] [purelib.source.text :as s] [purelib.validation :refer [require!]])
  (:import [java.util.regex Matcher Pattern]))

(set! *warn-on-reflection* true)

(def ^Pattern name-pattern (s/pattern #"(?:«[^»]+»|[^\W\d][\w'!?₀-₉]*)(?:\.(?:«[^»]+»|[^\W\d][\w'!?₀-₉]*))*"))
(def ^Pattern raw-pattern (s/pattern #"r(#+)?\""))
(def ^Pattern char-pattern (s/pattern #"'(?:\\(?:u\{[0-9a-fA-F]+\}|x[0-9a-fA-F]{2}|.)|[^'\n])'"))
(def ^:private token-pattern
  (re-pattern (str "(--)|(/-)|(" (.pattern raw-pattern) ")|(\")|(" (.pattern char-pattern)
                   ")|(" (.pattern name-pattern) ")")))
(def ^:private comment-delimiter #"/-|-/")
(def ^:private string-delimiter #"[\"\\]")

(defn- comment-end [^String raw start original]
  (let [^Matcher marks (re-matcher comment-delimiter raw)]
    (.region marks (+ start 2) (.length raw))
    (loop [depth 1]
      (require! (.find marks) (str "unclosed comment at offset " original))
      (let [next (+ depth (if (= \/ (.charAt raw (.start marks))) 1 -1))]
        (if (zero? next) (.end marks) (recur next))))))

(defn- string-end [^String raw start original]
  (let [^Matcher marks (re-matcher string-delimiter raw) size (.length raw)]
    (loop [cursor (inc start)]
      (require! (and (< cursor size) (.find marks (int cursor))) (str "unclosed string at offset " original))
      (if (= \" (.charAt raw (.start marks))) (.end marks)
        (recur (inc (.end marks)))))))

(defn lex [value]
  (let [text (s/source value) ^String raw (s/text text)
        ^Matcher tokens (re-matcher token-pattern raw) size (.length raw)]
    (loop [cursor 0 out (transient [])]
      (if (and (< cursor size) (.find tokens (int cursor)))
        (let [begin (.start tokens) finish (.end tokens) start (s/codepoint text begin)
              [kind end]
              (cond
                (not (neg? (.start tokens 1)))
                ["comment" (let [e (.indexOf raw "\n" begin)] (if (neg? e) size e))]
                (not (neg? (.start tokens 2)))
                [(if (.startsWith raw "/--" begin) "doc" "comment") (comment-end raw begin start)]
                (not (neg? (.start tokens 3)))
                (let [marker (str "\"" (.group tokens 4)) e (.indexOf raw marker finish)]
                  (require! (not (neg? e)) (str "unclosed raw string at offset " start))
                  ["string" (+ e (.length marker))])
                (not (neg? (.start tokens 5))) ["string" (string-end raw begin start)]
                (not (neg? (.start tokens 6))) ["string" finish]
                :else ["ident" finish])]
          (recur (long end) (conj! out {:kind kind :start start :end (s/codepoint text end)
                                :text (.substring raw begin end)})))
        (persistent! out)))))

(defn blank-literal
  "Mask a source interval, retaining CR/LF and its codepoint width."
  [text]
  (str/replace text #"[^\r\n]+" (fn [^String part] (.repeat " " (.codePointCount part 0 (.length part))))))

(defn masked [value tokens]
  (let [text (s/source value) literals (remove #(= "ident" (:kind %)) tokens)]
    (if-not (seq literals) text
      (let [out (StringBuilder.)]
        (loop [cursor 0 tokens (seq literals)]
          (if-let [{:keys [start end]} (first tokens)]
            (do (.append out ^String (s/sub text cursor start))
                (.append out ^String (blank-literal (s/sub text start end)))
                (recur (long end) (next tokens)))
            (do (.append out ^String (s/sub text cursor)) (s/source (.toString out)))))))))
(defn mask [value tokens] (s/text (masked value tokens)))
