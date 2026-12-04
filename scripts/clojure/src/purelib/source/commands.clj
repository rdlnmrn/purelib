(ns purelib.source.commands
  "Validate original frontend command attribution and assign source policy diagnostics."
  (:require [purelib.file-input :as file]
            [purelib.source.policy :as policy]
            [purelib.validation :refer [require!]])
  (:import [java.nio ByteBuffer] [java.nio.charset StandardCharsets]))

(set! *warn-on-reflection* true)

(defn- names? [values]
  (and (vector? values) (every? #(and (string? %) (seq %)) values)
       (= (count values) (count (set values)))))

(defn- offset-increment [^bytes source start end]
  (let [buffer (ByteBuffer/wrap source (int start) (int (- end start)))
        segment (str (.decode (.newDecoder StandardCharsets/UTF_8) buffer))]
    (.codePointCount ^String segment 0 (.length ^String segment))))

(defn decode
  "Check the command journal against bound UTF-8 bytes and the exact kernel name census.

  Callers must establish its provenance by running the checked frontend. A
  decoded journal alone establishes no source or mathematical policy pass."
  [journal module filename source inventory]
  (let [^bytes source (.getBytes ^String source StandardCharsets/UTF_8)
        length (alength source)
        sha (file/sha256 source)
        header (get journal "header_end_byte")
        commands (get journal "commands")]
    (require! (and (= #{"schema" "module" "source_path" "source_sha256" "source_bytes"
                          "header_end_byte" "complete" "monotone" "canonical_private_match"
                          "final_introduced" "commands"} (set (keys journal)))
                     (= 1 (get journal "schema")) (= module (get journal "module"))
                     (= (str filename) (get journal "source_path")) (= sha (get journal "source_sha256"))
                     (= length (get journal "source_bytes"))
                     (every? #(true? (get journal %)) ["complete" "monotone" "canonical_private_match"])
                     (integer? header) (<= 0 header length) (vector? commands) (seq commands))
                "source command journal disagrees with the bound owner, bytes or inventory")
    (loop [rows (seq commands) index 0 cursor header offset (offset-increment source 0 header) seen #{} out []]
      (if-let [row (first rows)]
        (let [start (get row "start_byte") end (get row "end_byte") introduced (get row "introduced")
              principals (get row "principals") introduced? (set introduced)
              kind (get row "syntax_kind") principal-names (mapv #(get % "name") principals)]
          (require! (and (= #{"index" "start_byte" "end_byte" "syntax_kind" "introduced" "principals"}
                              (set (keys row)))
                           (= index (get row "index")) (= cursor start) (integer? end) (<= cursor end length)
                           (string? kind) (seq kind)
                           (names? introduced) (not-any? seen introduced)
                           (or (empty? introduced) (< cursor end))
                           (vector? principals) (or (empty? introduced) (seq principals))
                           (names? principal-names) (every? introduced? principal-names)
                           (every? (fn [principal]
                                     (let [kind (get principal "syntax_kind")]
                                       (and (= #{"name" "syntax_kind" "is_meta" "is_unsafe"} (set (keys principal)))
                                            (string? kind) (seq kind)
                                            (every? #(boolean? (get principal %)) ["is_meta" "is_unsafe"]))))
                                   principals))
                      "invalid original source command span or declaration census")
          (let [next-offset (+ offset (offset-increment source cursor end))]
            (recur (next rows) (inc index) end next-offset (into seen introduced)
                   (conj out {:start offset :end next-offset :introduced introduced}))))
        (do (require! (and (= cursor length) (= seen inventory)
                             (= (into [] (mapcat :introduced) out) (get journal "final_introduced")))
                        "original command journal omitted source or retained declarations")
            out)))))

(defn violations
  "Attribute mathematical tokens only to complete commands outside the retained scope.

  The live checker supplies the omitted declarations after auditing every
  applicable mathematical and executable dependency. Engineering checks and
  completed-import checks still require their own evidence."
  [candidates commands omitted]
  (let [permitted? (fn [{:keys [kind start end]}]
                     (when (and (= :mathematics kind) (integer? start) (integer? end) (<= 0 start) (< start end))
                       (some (fn [command]
                               (let [{first-offset :start last-offset :end names :introduced} command]
                                 (and (<= first-offset start end last-offset)
                                      (seq names) (every? omitted names))))
                             commands)))]
    (policy/diagnostics (remove permitted? candidates))))
