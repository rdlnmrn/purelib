(ns purelib.procfs
  "Linux creation identities and resident-page observations for owned tooling processes."
  (:require [clojure.string :as str] [purelib.artifacts.bytes :as b])
  (:import [java.nio ByteBuffer ByteOrder] [java.nio.file Files Path NoSuchFileException FileSystemException] [java.lang.foreign ValueLayout]))

(set! *warn-on-reflection* true)

(def page-size
  (delay
    (let [word (.byteSize ValueLayout/ADDRESS)
          _ (b/require! (#{4 8} word) "unsupported Linux auxiliary-vector word size")
          data (doto (ByteBuffer/wrap (Files/readAllBytes (b/path "/proc/self/auxv"))) (.order (ByteOrder/nativeOrder)))
          read-word #(if (= word 8) (.getLong data) (Integer/toUnsignedLong (.getInt data)))]
      (loop []
        (b/require! (>= (.remaining data) (* 2 word)) "missing Linux page-size auxiliary entry")
        (let [kind (read-word) value (read-word)]
          (b/require! (not (zero? kind)) "missing Linux page-size auxiliary entry")
          (if (= kind 6)
            (do (b/require! (and (pos? value) (zero? (bit-and value (dec value)))) "invalid Linux page size") value)
            (recur)))))))
(defn child-pids
  "Read direct children from every kernel thread of one process, tolerating vanished tasks."
  [pid]
  (try
    (with-open [tasks (Files/newDirectoryStream (b/path (str "/proc/" pid "/task")))]
      (into [] (mapcat (fn [^Path task]
                        (try (let [text (str/trim (Files/readString (.resolve task "children")))]
                               (if (empty? text) [] (mapv #(Long/parseLong %) (str/split text #"\s+"))))
                             (catch FileSystemException error
                               (if (or (instance? NoSuchFileException error) (= "No such process" (.getReason error)))
                                 [] (throw error))))))
            (iterator-seq (.iterator tasks))))
    (catch FileSystemException error
      (if (or (instance? NoSuchFileException error) (= "No such process" (.getReason error)))
        [] (throw error)))))

(defn stat [pid]
  (try
    (let [text (b/read-text (str "/proc/" pid "/stat")) fields (str/split (subs text (+ 2 (.lastIndexOf ^String text ")"))) #" +")]
      {:state (first fields) :parent (Long/parseLong (nth fields 1)) :group (Long/parseLong (nth fields 2))
       :session (Long/parseLong (nth fields 3)) :started (Long/parseLong (nth fields 19))
       :rss (* @page-size (Long/parseLong (nth fields 21)))})
    (catch java.io.IOException _ nil)))
