(ns purelib.verification.linux
  "Checked Linux libc downcalls with errno captured before JVM code can overwrite it."
  (:require [purelib.artifacts.bytes :as b])
  (:import [java.lang.foreign Arena MemoryLayout ValueLayout FunctionDescriptor Linker Linker$Option MemoryLayout$PathElement]
           [java.lang.invoke MethodHandle]))

(set! *warn-on-reflection* true)

(def ^:private abi
  (delay
    (b/require! (and (= "Linux" (System/getProperty "os.name")) (= 8 (.byteSize ValueLayout/ADDRESS)))
                "verification native operations require 64-bit Linux")
    (let [^MemoryLayout state (Linker$Option/captureStateLayout)]
      {:linker (Linker/nativeLinker) :state state
       :errno (.byteOffset state (into-array MemoryLayout$PathElement [(MemoryLayout$PathElement/groupElement "errno")]))})))
(defn bind
  "Bind the selected libc symbol to its explicit installed C ABI and capture errno."
  [name result arguments & options]
  (let [^Linker linker (:linker @abi)]
    (.downcallHandle linker (.orElseThrow (.find (.defaultLookup linker) name))
      (FunctionDescriptor/of result (into-array MemoryLayout arguments))
      (into-array Linker$Option (cons (Linker$Option/captureCallState (into-array String ["errno"])) options)))))
(defn call
  "Return the native result and the errno captured by that same downcall."
  [^MethodHandle handle arguments]
  (with-open [arena (Arena/ofConfined)]
    (let [{:keys [state errno]} @abi capture (.allocate arena ^MemoryLayout state)
          result (.invokeWithArguments handle ^java.util.List (into [capture] arguments))]
      [result (.get capture ValueLayout/JAVA_INT (long errno))])))

(def ^:private close-call (delay (bind "close" ValueLayout/JAVA_INT [ValueLayout/JAVA_INT])))
(defn close!
  "Close an owned descriptor once; Linux releases it even when reporting EINTR."
  [fd]
  (let [[result errno] (call @close-call [(int fd)])]
    (b/require! (or (zero? result) (= errno 4)) (str "cannot close verification descriptor: errno " errno))))
