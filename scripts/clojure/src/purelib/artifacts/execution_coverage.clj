(ns purelib.artifacts.execution-coverage
  "Complete physical IR execution closure, pinned Lean 4.37 standard-runtime trust,
   and project implemented_by enforcement."
  (:require [clojure.string :as str]
            [purelib.artifacts.bytes :as b]
            [purelib.artifacts.constructions :as constructions]
            [purelib.artifacts.graph :as queries]
            [purelib.artifacts.implemented-by :as implemented-by]
            [purelib.artifacts.ir-calls :as ir]
            [purelib.artifacts.names :as names]
            [purelib.artifacts.observations :as obs]
            [purelib.artifacts.typed :as t]
            [purelib.kernel.inputs :as inputs])
  (:import [java.util ArrayDeque HashMap HashSet LinkedHashMap]))

(set! *warn-on-reflection* true)

(def rule-standard-runtime "standard-runtime-trust-v1")
(def rule-project-implemented-by "project-implemented-by-policy-v1")
(def rule-physical-ir-closure "physical-ir-execution-closure-v1")

;; Pinned Lean 4.37.0-rc1 native runtime headers and static archives.
;; Native correctness and termination under the reviewed primitive contracts are
;; trusted explicitly (AGENTS.md / docs/verification.md standard-runtime trust decision), bound to exact
;; byte digests so any runtime change invalidates prior acceptance.
(def lean-437-runtime-pins
  [["include/lean/lean.h"   "f996ee1ef856c03e969ecf9563c4012c565e322df61f3636d3e58bdb1ae18cd5"]
   ["include/lean/config.h" "e1abf0687bccdf7496ec031aa6a958aff29c8e7141ff32b62e90934fbe929873"]
   ["lib/lean/libleanrt.a"  "26646dbeb0d92a4f284bd3ef5ef2bb9969cf93d71c32787720f3992663dbfb59"]
   ["lib/lean/libInit.a"    "7d2674096496ffe62789cd5b923dd24e0363cf012f1f776c1169a9dfc0e7fdcf"]
   ["lib/libgmp.a"          "e104f4f49980de8dc81f407ea0a28719ddedeb1da62f27fc6404a31c4587cf8b"]])

(defn observe-runtime-pins!
  "Observe and verify the pinned Lean 4.37 native runtime files in sysroot.

  Binds each file into `binding` so any subsequent byte change invalidates the
  audit before publication. Returns {:verified true :rule ... :inputs [...]}
  when all pinned files match exact SHA-256 digests, or {:verified false ...}."
  [binding sysroot]
  (if-not (and (string? sysroot) (seq sysroot))
    {:verified false :rule rule-standard-runtime :reason "missing-sysroot" :inputs []}
    (let [root (b/path sysroot)
          rows (mapv (fn [[rel expected]]
                       (let [obs (inputs/observe! binding (.resolve root ^String rel)
                                                  "standard-runtime-trust" false)]
                         {:file rel :path (:path obs) :expected expected
                          :sha256 (:sha256 obs) :matched (= expected (:sha256 obs))}))
                     lean-437-runtime-pins)
          mismatches (filterv (complement :matched) rows)]
      (if (empty? mismatches)
        {:verified true :rule rule-standard-runtime
         :inputs (mapv #(select-keys % [:file :path :sha256]) rows)}
        {:verified false :rule rule-standard-runtime :reason "runtime-pin-mismatch"
         :mismatches (mapv #(select-keys % [:file :path :expected :sha256]) mismatches)
         :inputs (mapv #(select-keys % [:file :path :sha256]) rows)}))))

;; Explicitly inspected and pinned Lean 4.37 Init.* extern primitives.
;; Each row fixes [owner name c-symbol kernel-kind parameters result-type category].
;; Namespace origin alone never grants admission: any unlisted extern or ABI/symbol
;; mismatch fails closed.
(def ^:private admitted-extern-specs
  [;; Core Task (pure parallel evaluation) & Thunk primitives
   ["Init.Core" "Task.bind" "lean_task_bind" 1 [[:erased false] [:erased false] [:object false] [:object false] [:tobject false] [:uint8 false]] :object :task-parallel]
   ["Init.Core" "Task.get" "lean_task_get_own" 1 [[:erased false] [:object false]] :tobject :task-parallel]
   ["Init.Core" "Task.map" "lean_task_map" 1 [[:erased false] [:erased false] [:tobject false] [:object false] [:tobject false] [:uint8 false]] :object :task-parallel]
   ["Init.Core" "Task.spawn" "lean_task_spawn" 1 [[:erased false] [:tobject false] [:tobject false]] :object :task-parallel]
   ["Init.Core" "Thunk.get" "lean_thunk_get_own" 1 [[:erased false] [:object true]] :tobject :thunk]
   ["Init.Core" "Thunk.mk" "lean_mk_thunk" 6 [[:erased false] [:tobject false]] :object :thunk]
   ["Init.Core" "Thunk.pure" "lean_thunk_pure" 1 [[:erased false] [:tobject false]] :object :thunk]
   ;; Finite Array & ByteArray containers
   ["Init.Data.Array.Basic" "Array.pop" "lean_array_pop" 1 [[:erased false] [:object false]] :object :container]
   ["Init.Data.Array.Basic" "Array.uget" "lean_array_uget" 1 [[:erased false] [:object true] [:usize false] [:erased false]] :tobject :container]
   ["Init.Data.Array.Basic" "Array.ugetBorrowed" "lean_array_uget_borrowed" 3 [[:erased false] [:object true] [:usize false] [:erased false]] :tobject :container]
   ["Init.Data.Array.Set" "Array.set" "lean_array_fset" 1 [[:erased false] [:object false] [:tobject true] [:tobject false] [:erased false]] :object :container]
   ["Init.Data.ByteArray.Basic" "ByteArray.beq" "lean_sarray_dec_eq" 1 [[:object true] [:object true]] :uint8 :container]
   ["Init.Data.ByteArray.Basic" "ByteArray.copySlice" "lean_byte_array_copy_slice" 1 [[:object true] [:tobject false] [:object false] [:tobject false] [:tobject false] [:uint8 false]] :object :container]
   ["Init.Data.ByteArray.Basic" "ByteArray.get" "lean_byte_array_fget" 1 [[:object true] [:tobject true] [:erased false]] :uint8 :container]
   ["Init.Data.ByteArray.Basic" "ByteArray.hash" "lean_byte_array_hash" 3 [[:object true]] :uint64 :container]
   ["Init.Prelude" "Array.getInternal" "lean_array_fget" 1 [[:erased false] [:object true] [:tobject true] [:erased false]] :tobject :container]
   ["Init.Prelude" "Array.getInternalBorrowed" "lean_array_fget_borrowed" 3 [[:erased false] [:object true] [:tobject true] [:erased false]] :tobject :container]
   ["Init.Prelude" "Array.mk" "lean_array_mk" 6 [[:erased false] [:tobject false]] :object :container]
   ["Init.Prelude" "Array.mkEmpty" "lean_mk_empty_array_with_capacity" 1 [[:erased false] [:tobject true]] :object :container]
   ["Init.Prelude" "Array.push" "lean_array_push" 1 [[:erased false] [:object false] [:tobject false]] :object :container]
   ["Init.Prelude" "Array.size" "lean_array_get_size" 1 [[:erased false] [:object true]] :tagged :container]
   ["Init.Prelude" "Array.toList" "lean_array_to_list" 1 [[:erased false] [:object false]] :tobject :container]
   ["Init.Prelude" "ByteArray.data" "lean_byte_array_data" 1 [[:object false]] :object :container]
   ["Init.Prelude" "ByteArray.emptyWithCapacity" "lean_mk_empty_byte_array" 1 [[:tobject true]] :object :container]
   ["Init.Prelude" "ByteArray.mk" "lean_byte_array_mk" 6 [[:object false]] :object :container]
   ["Init.Prelude" "ByteArray.push" "lean_byte_array_push" 1 [[:object false] [:uint8 false]] :object :container]
   ["Init.Prelude" "ByteArray.size" "lean_byte_array_size" 1 [[:object true]] :tagged :container]
   ;; Arbitrary-precision Int & Nat arithmetic
   ["Init.Data.Int.Basic" "Int.add" "lean_int_add" 1 [[:tobject true] [:tobject true]] :tobject :arithmetic]
   ["Init.Data.Int.Basic" "Int.decEq" "lean_int_dec_eq" 1 [[:tobject true] [:tobject true]] :uint8 :arithmetic]
   ["Init.Data.Int.Basic" "Int.decLe" "lean_int_dec_le" 1 [[:tobject true] [:tobject true]] :uint8 :arithmetic]
   ["Init.Data.Int.Basic" "Int.decLt" "lean_int_dec_lt" 1 [[:tobject true] [:tobject true]] :uint8 :arithmetic]
   ["Init.Data.Int.Basic" "Int.mul" "lean_int_mul" 1 [[:tobject true] [:tobject true]] :tobject :arithmetic]
   ["Init.Data.Int.Basic" "Int.natAbs" "lean_nat_abs" 1 [[:tobject true]] :tobject :arithmetic]
   ["Init.Data.Int.Basic" "Int.neg" "lean_int_neg" 1 [[:tobject true]] :tobject :arithmetic]
   ["Init.Data.Int.Basic" "Int.negSucc" "lean_int_neg_succ_of_nat" 6 [[:tobject false]] :tobject :arithmetic]
   ["Init.Data.Int.Basic" "Int.ofNat" "lean_nat_to_int" 6 [[:tobject false]] :tobject :arithmetic]
   ["Init.Data.Int.Basic" "Int.sub" "lean_int_sub" 1 [[:tobject true] [:tobject true]] :tobject :arithmetic]
   ["Init.Data.Int.DivMod.Basic" "Int.ediv" "lean_int_ediv" 1 [[:tobject true] [:tobject true]] :tobject :arithmetic]
   ["Init.Data.Int.DivMod.Basic" "Int.emod" "lean_int_emod" 1 [[:tobject true] [:tobject true]] :tobject :arithmetic]
   ["Init.Data.Nat.Gcd" "Nat.gcd" "lean_nat_gcd" 1 [[:tobject true] [:tobject true]] :tobject :arithmetic]
   ["Init.Data.Nat.Log2" "Nat.log2" "lean_nat_log2" 1 [[:tobject true]] :tobject :arithmetic]
   ["Init.Data.Nat.PowMod" "Nat.powMod" "lean_nat_powmod" 1 [[:tobject true] [:tobject true] [:tobject true]] :tobject :arithmetic]
   ["Init.Prelude" "Nat.add" "lean_nat_add" 1 [[:tobject true] [:tobject true]] :tobject :arithmetic]
   ["Init.Prelude" "Nat.beq" "lean_nat_dec_eq" 1 [[:tobject true] [:tobject true]] :uint8 :arithmetic]
   ["Init.Prelude" "Nat.ble" "lean_nat_dec_le" 1 [[:tobject true] [:tobject true]] :uint8 :arithmetic]
   ["Init.Prelude" "Nat.decEq" "lean_nat_dec_eq" 1 [[:tobject true] [:tobject true]] :uint8 :arithmetic]
   ["Init.Prelude" "Nat.decLe" "lean_nat_dec_le" 1 [[:tobject true] [:tobject true]] :uint8 :arithmetic]
   ["Init.Prelude" "Nat.decLt" "lean_nat_dec_lt" 1 [[:tobject true] [:tobject true]] :uint8 :arithmetic]
   ["Init.Prelude" "Nat.div" "lean_nat_div" 1 [[:tobject true] [:tobject true]] :tobject :arithmetic]
   ["Init.Prelude" "Nat.mod" "lean_nat_mod" 1 [[:tobject true] [:tobject true]] :tobject :arithmetic]
   ["Init.Prelude" "Nat.mul" "lean_nat_mul" 1 [[:tobject true] [:tobject true]] :tobject :arithmetic]
   ["Init.Prelude" "Nat.pow" "lean_nat_pow" 1 [[:tobject true] [:tobject true]] :tobject :arithmetic]
   ["Init.Prelude" "Nat.pred" "lean_nat_pred" 1 [[:tobject true]] :tobject :arithmetic]
   ["Init.Prelude" "Nat.sub" "lean_nat_sub" 1 [[:tobject true] [:tobject true]] :tobject :arithmetic]
   ;; Bitwise & machine-width unsigned scalars
   ["Init.Data.Nat.Bitwise.Basic" "Nat.land" "lean_nat_land" 1 [[:tobject true] [:tobject true]] :tobject :bit-scalar]
   ["Init.Data.Nat.Bitwise.Basic" "Nat.shiftLeft" "lean_nat_shiftl" 1 [[:tobject true] [:tobject true]] :tobject :bit-scalar]
   ["Init.Data.Nat.Bitwise.Basic" "Nat.shiftRight" "lean_nat_shiftr" 1 [[:tobject true] [:tobject true]] :tobject :bit-scalar]
   ["Init.Data.UInt.Basic" "UInt32.shiftRight" "lean_uint32_shift_right" 1 [[:uint32 false] [:uint32 false]] :uint32 :bit-scalar]
   ["Init.Data.UInt.Basic" "UInt64.decLe" "lean_uint64_dec_le" 1 [[:uint64 false] [:uint64 false]] :uint8 :bit-scalar]
   ["Init.Data.UInt.Basic" "UInt64.toUSize" "lean_uint64_to_usize" 1 [[:uint64 false]] :usize :bit-scalar]
   ["Init.Data.UInt.Basic" "UInt8.land" "lean_uint8_land" 1 [[:uint8 false] [:uint8 false]] :uint8 :bit-scalar]
   ["Init.Data.UInt.Basic" "UInt8.lor" "lean_uint8_lor" 1 [[:uint8 false] [:uint8 false]] :uint8 :bit-scalar]
   ["Init.Data.UInt.BasicAux" "UInt32.ofNat" "lean_uint32_of_nat" 1 [[:tobject true]] :uint32 :bit-scalar]
   ["Init.Data.UInt.BasicAux" "UInt32.toUInt8" "lean_uint32_to_uint8" 1 [[:uint32 false]] :uint8 :bit-scalar]
   ["Init.Data.UInt.BasicAux" "UInt64.ofNat" "lean_uint64_of_nat" 1 [[:tobject true]] :uint64 :bit-scalar]
   ["Init.Data.UInt.BasicAux" "UInt64.toNat" "lean_uint64_to_nat" 1 [[:uint64 false]] :tobject :bit-scalar]
   ["Init.Data.UInt.BasicAux" "UInt8.toNat" "lean_uint8_to_nat" 1 [[:uint8 false]] :tagged :bit-scalar]
   ["Init.Data.UInt.BasicAux" "USize.add" "lean_usize_add" 1 [[:usize false] [:usize false]] :usize :bit-scalar]
   ["Init.Data.UInt.BasicAux" "USize.decLt" "lean_usize_dec_lt" 1 [[:usize false] [:usize false]] :uint8 :bit-scalar]
   ["Init.Data.UInt.BasicAux" "USize.ofNat" "lean_usize_of_nat" 1 [[:tobject true]] :usize :bit-scalar]
   ["Init.Data.UInt.BasicAux" "USize.sub" "lean_usize_sub" 1 [[:usize false] [:usize false]] :usize :bit-scalar]
   ["Init.Prelude" "Char.ofNatAux" "lean_uint32_of_nat" 1 [[:tobject true] [:erased false]] :uint32 :bit-scalar]
   ["Init.Prelude" "UInt32.decEq" "lean_uint32_dec_eq" 1 [[:uint32 false] [:uint32 false]] :uint8 :bit-scalar]
   ["Init.Prelude" "UInt32.decLe" "lean_uint32_dec_le" 1 [[:uint32 false] [:uint32 false]] :uint8 :bit-scalar]
   ["Init.Prelude" "UInt32.ofNatLT" "lean_uint32_of_nat" 1 [[:tobject true] [:erased false]] :uint32 :bit-scalar]
   ["Init.Prelude" "UInt32.toNat" "lean_uint32_to_nat" 1 [[:uint32 false]] :tobject :bit-scalar]
   ["Init.Prelude" "UInt8.decEq" "lean_uint8_dec_eq" 1 [[:uint8 false] [:uint8 false]] :uint8 :bit-scalar]
   ["Init.Prelude" "UInt8.ofNat" "lean_uint8_of_nat" 1 [[:tobject true]] :uint8 :bit-scalar]
   ["Init.Prelude" "UInt8.ofNatLT" "lean_uint8_of_nat" 1 [[:tobject true] [:erased false]] :uint8 :bit-scalar]
   ["Init.Prelude" "UInt8.toBitVec" "lean_uint8_to_nat" 1 [[:uint8 false]] :tobject :bit-scalar]
   ["Init.Prelude" "USize.decEq" "lean_usize_dec_eq" 1 [[:usize false] [:usize false]] :uint8 :bit-scalar]
   ["Init.Prelude" "USize.ofNatLT" "lean_usize_of_nat" 1 [[:tobject true] [:erased false]] :usize :bit-scalar]
   ;; UTF-8 Strings & Repr
   ["Init.Data.Repr" "USize.repr" "lean_string_of_usize" 1 [[:usize false]] :object :string]
   ["Init.Data.String.Basic" "String.Pos.Raw.atEnd" "lean_string_utf8_at_end" 1 [[:object true] [:tobject true]] :uint8 :string]
   ["Init.Data.String.Basic" "String.Pos.Raw.extract" "lean_string_utf8_extract" 1 [[:object true] [:tobject true] [:tobject true]] :object :string]
   ["Init.Data.String.Basic" "String.Pos.Raw.get" "lean_string_utf8_get" 1 [[:object true] [:tobject true]] :uint32 :string]
   ["Init.Data.String.Basic" "String.Pos.Raw.next" "lean_string_utf8_next" 1 [[:object true] [:tobject true]] :tobject :string]
   ["Init.Data.String.Basic" "String.Pos.next" "lean_string_utf8_next_fast" 1 [[:object true] [:tobject true] [:erased false]] :tagged :string]
   ["Init.Data.String.Basic" "String.decodeChar" "lean_string_utf8_get_fast" 1 [[:object true] [:tobject true] [:erased false]] :uint32 :string]
   ["Init.Data.String.Basic" "String.extract" "lean_string_utf8_extract_fast" 1 [[:object true] [:tobject true] [:tobject true]] :object :string]
   ["Init.Data.String.Bootstrap" "String.Internal.append" "lean_string_append" 3 [[:object false] [:object true]] :object :string]
   ["Init.Data.String.Bootstrap" "String.Internal.atEnd" "lean_string_utf8_at_end" 3 [[:object true] [:tobject true]] :uint8 :string]
   ["Init.Data.String.Bootstrap" "String.Internal.extract" "lean_string_utf8_extract" 3 [[:object true] [:tobject true] [:tobject true]] :object :string]
   ["Init.Data.String.Bootstrap" "String.Internal.get" "lean_string_utf8_get" 3 [[:object true] [:tobject true]] :uint32 :string]
   ["Init.Data.String.Bootstrap" "String.Internal.length" "lean_string_length" 3 [[:object true]] :tobject :string]
   ["Init.Data.String.Bootstrap" "String.Internal.next" "lean_string_utf8_next" 3 [[:object true] [:tobject true]] :tobject :string]
   ["Init.Data.String.Bootstrap" "String.Internal.offsetOfPos" "lean_string_offsetofpos" 3 [[:object false] [:tobject false]] :tobject :string]
   ["Init.Data.String.Bootstrap" "String.Internal.posOf" "lean_string_posof" 3 [[:object false] [:uint32 false]] :tobject :string]
   ["Init.Data.String.Bootstrap" "String.Internal.pushn" "lean_string_pushn" 3 [[:object false] [:uint32 false] [:tobject false]] :object :string]
   ["Init.Data.String.Defs" "String.append" "lean_string_append" 1 [[:object false] [:object true]] :object :string]
   ["Init.Data.String.PosRaw" "String.getUTF8Byte" "lean_string_get_byte_fast" 1 [[:object true] [:tobject false] [:erased false]] :uint8 :string]
   ["Init.Prelude" "String.decEq" "lean_string_dec_eq" 1 [[:object true] [:object true]] :uint8 :string]
   ["Init.Prelude" "String.ofByteArray" "lean_string_from_utf8_unchecked" 6 [[:object false] [:erased false]] :object :string]
   ["Init.Prelude" "String.ofList" "lean_string_mk" 1 [[:tobject false]] :object :string]
   ["Init.Prelude" "String.toByteArray" "lean_string_to_utf8" 1 [[:object false]] :object :string]
   ["Init.Prelude" "String.utf8ByteSize" "lean_string_utf8_byte_size" 1 [[:object true]] :tagged :string]
   ;; Runtime constructor tag read, panic trap, platform queries
   ["Init.Prelude" "getObjTagNat" "lean_obj_tag_nat" 3 [[:erased false] [:tobject true]] :tagged :runtime-tag]
   ["Init.Prelude" "panicCore" "lean_panic_fn_borrowed" 1 [[:erased false] [:tobject true] [:object false]] :tobject :runtime-panic]
   ["Init.Prelude" "System.Platform.getNumBits" "lean_system_platform_nbits" 3 [[:tagged false]] :tobject :platform]
   ["Init.System.Platform" "System.Platform.getIsWindows" "lean_system_platform_windows" 3 [[:tagged false]] :uint8 :platform]
   ;; Standard host IO runtime primitives (disallowed from pure mathematical modules)
   ["Init.System.IO" "BaseIO.asTask" "lean_io_as_task" 3 [[:erased false] [:object false] [:tobject false] [:void false]] :object :host-io]
   ["Init.System.IO" "IO.FS.Handle.flush" "lean_io_prim_handle_flush" 3 [[:tobject true] [:void false]] :object :host-io]
   ["Init.System.IO" "IO.FS.Handle.getLine" "lean_io_prim_handle_get_line" 3 [[:tobject true] [:void false]] :object :host-io]
   ["Init.System.IO" "IO.FS.Handle.mk" "lean_io_prim_handle_mk" 3 [[:object true] [:uint8 false] [:void false]] :object :host-io]
   ["Init.System.IO" "IO.FS.Handle.putStr" "lean_io_prim_handle_put_str" 3 [[:tobject true] [:object true] [:void false]] :object :host-io]
   ["Init.System.IO" "IO.FS.Handle.read" "lean_io_prim_handle_read" 3 [[:tobject true] [:usize false] [:void false]] :object :host-io]
   ["Init.System.IO" "IO.FS.Handle.write" "lean_io_prim_handle_write" 3 [[:tobject true] [:object true] [:void false]] :object :host-io]
   ["Init.System.IO" "IO.FS.createDir" "lean_io_create_dir" 3 [[:object true] [:void false]] :object :host-io]
   ["Init.System.IO" "IO.FS.hardLink" "lean_io_hard_link" 3 [[:object true] [:object true] [:void false]] :object :host-io]
   ["Init.System.IO" "IO.FS.realPath" "lean_io_realpath" 3 [[:object false] [:void false]] :object :host-io]
   ["Init.System.IO" "IO.FS.removeFile" "lean_io_remove_file" 3 [[:object true] [:void false]] :object :host-io]
   ["Init.System.IO" "IO.FS.rename" "lean_io_rename" 3 [[:object true] [:object true] [:void false]] :object :host-io]
   ["Init.System.IO" "IO.Process.Child.kill" "lean_io_process_child_kill" 3 [[:object true] [:object true] [:uint8 false] [:void false]] :object :host-io]
   ["Init.System.IO" "IO.Process.Child.pid" "lean_io_process_child_pid" 3 [[:object true] [:object true]] :uint32 :host-io]
   ["Init.System.IO" "IO.Process.Child.takeStdin" "lean_io_process_child_take_stdin" 3 [[:object true] [:object false] [:void false]] :object :host-io]
   ["Init.System.IO" "IO.Process.Child.tryWait" "lean_io_process_child_try_wait" 3 [[:object true] [:object true] [:void false]] :object :host-io]
   ["Init.System.IO" "IO.Process.Child.wait" "lean_io_process_child_wait" 3 [[:object true] [:object true] [:void false]] :object :host-io]
   ["Init.System.IO" "IO.Process.getPID" "lean_io_process_get_pid" 3 [[:void false]] :uint32 :host-io]
   ["Init.System.IO" "IO.Process.spawn" "lean_io_process_spawn" 3 [[:object false] [:void false]] :object :host-io]
   ["Init.System.IO" "IO.appPath" "lean_io_app_path" 3 [[:void false]] :object :host-io]
   ["Init.System.IO" "IO.getEnv" "lean_io_getenv" 3 [[:object true] [:void false]] :tobject :host-io]
   ["Init.System.IO" "IO.getStdin" "lean_get_stdin" 3 [[:void false]] :object :host-io]
   ["Init.System.IO" "IO.getStdout" "lean_get_stdout" 3 [[:void false]] :object :host-io]
   ["Init.System.IO" "IO.getTaskState" "lean_io_get_task_state" 3 [[:erased false] [:object true] [:void false]] :uint8 :host-io]
   ["Init.System.IO" "IO.monoMsNow" "lean_io_mono_ms_now" 3 [[:void false]] :tobject :host-io]
   ["Init.System.IO" "IO.monoNanosNow" "lean_io_mono_nanos_now" 3 [[:void false]] :tobject :host-io]
   ["Init.System.IO" "IO.setStdout" "lean_get_set_stdout" 3 [[:object false] [:void false]] :object :host-io]
   ["Init.System.IO" "IO.wait" "lean_io_wait" 3 [[:erased false] [:object false] [:void false]] :tobject :host-io]
   ["Init.System.IO" "System.FilePath.metadata" "lean_io_metadata" 3 [[:object true] [:void false]] :object :host-io]
   ["Init.System.IO" "System.FilePath.readDir" "lean_io_read_dir" 3 [[:object true] [:void false]] :object :host-io]
   ["Init.System.IO" "System.FilePath.symlinkMetadata" "lean_io_symlink_metadata" 3 [[:object true] [:void false]] :object :host-io]
   ;; Diagnostic tracing primitives (permitted only in test/script harnesses, never math library roots)
   ["Init.Util" "dbgSleep" "lean_dbg_sleep" 1 [[:erased false] [:uint32 false] [:tobject false]] :tobject :diagnostic-trace]
   ["Init.Util" "dbgTrace" "lean_dbg_trace" 1 [[:erased false] [:object false] [:tobject false]] :tobject :diagnostic-trace]])

(def admitted-externs
  "Map from [owner name] to pinned standard-runtime contract."
  (into {}
        (map (fn [[owner name c-symbol kernel-kind params result-type category]]
               [[owner name] {:owner owner :name name :c-symbol c-symbol :kernel-kind kernel-kind
                              :parameters params :result-type result-type :category category}]))
        admitted-extern-specs))

;; Explicitly inspected Lean 4.37 Core unsafe primitives (besides verified T.ctorIdx._impl).
;; Every non-extern body is still traversed in the IR call graph.
(def admitted-core-unsafes
  #{["Init.Prelude" "getObjTagNat"]
    ["Init.Prelude" "Array.getInternalBorrowed"]
    ["Init.Data.Array.Basic" "Array.ugetBorrowed"]
    ["Init.Data.Array.Basic" "_private.Init.Data.Array.Basic.0.Array.foldrMUnsafe.fold"]})

;; Explicitly inspected Lean 4.37 Core partial helpers (host IO EOF/directory loops and
;; finite Format pretty-printer worklist). Project partial definitions are always disallowed.
;; Every body is still traversed in the IR call graph.
(def admitted-core-partials
  #{["Init.System.IO" "IO.FS.Handle.readBinToEndInto"]
    ["Init.System.IO" "_private.Init.System.IO.0.IO.FS.Handle.readBinToEndInto.loop"]
    ["Init.System.IO" "IO.FS.Stream.readBinToEndInto"]
    ["Init.System.IO" "_private.Init.System.IO.0.IO.FS.Stream.readBinToEndInto.loop"]
    ["Init.System.IO" "IO.FS.createDirAll"]
    ["Init.Data.Format.Basic" "_private.Init.Data.Format.Basic.0.Std.Format.spaceUptoLine'"]
    ["Init.Data.Format.Basic" "_private.Init.Data.Format.Basic.0.Std.Format.be"]})

;; Explicitly reviewed upstream implemented_by edges traversed during IR execution
;; (outside verified T.ctorIdx -> T.ctorIdx._impl tag reads). Currently empty: any
;; unlisted upstream implemented_by fails closed.
(def admitted-upstream-implemented-by #{})

(def ^:private noncomputable-tag "Lean.noncomputableExt")

(defn mathematical-library-module?
  "Return true for reusable mathematical library, paper, and formalisation modules."
  [module]
  (and (string? module)
       (or (= "Purelib" module) (str/starts-with? module "Purelib.")
           (= "papers" module) (str/starts-with? module "papers.")
           (= "formalisations" module) (str/starts-with? module "formalisations."))))

(defn pure-mathematical-module?
  "Return true for pure mathematical library modules (excluding host IO wrappers and CLI example drivers)."
  [module]
  (and (mathematical-library-module? module)
       (not= "Purelib.System.IO" module)
       (not (str/starts-with? module "Purelib.System."))
       (not= "Purelib.Examples" module)
       (not (str/starts-with? module "Purelib.Examples."))))

(defn- partial-def? [ref]
  (and (= 1 (:kind ref)) (= 2 (first (:scalar ref)))))

(defn- partial-decl? [^LinkedHashMap declarations pool owner rendered ref n pure-math?]
  (and ref
       (or pure-math? (not (contains? admitted-core-partials [owner rendered])))
       (or (partial-def? ref)
           (and (= 3 (:kind ref))
                (not (contains? admitted-externs [owner rendered]))
                (when-let [unsafe-rec (names/query pool (conj (names/parts n) [1 "_unsafe_rec"]))]
                  (.containsKey declarations unsafe-rec))))))

(defn- noncomputable-module-decls [^purelib.artifacts.imports.Module module]
  (when module
    (let [^purelib.artifacts.typed.Decoder d (.-decoder module)
          store (.-store d)]
      (mapv #(t/observe-name store (t/decode d "Name" %))
            (obs/extension-entries module noncomputable-tag nil)))))

(defn- prop-typed-ref? [pool ref]
  (let [d (t/decoder (.-parts ^purelib.artifacts.typed.Decoder (:decoder ref)) (t/store pool))
        s (.-store d)
        ty (t/decode d "Expr" (nth (:base ref) 2))]
    (loop [e ty]
      (let [node (t/node s e)
            tag (.-tag node)]
        (cond
          (= tag 10) (recur (t/child node 1))
          (= tag 7) (recur (t/child node 2))
          (= tag 3) (zero? (.-tag (t/node s (t/child node 0))))
          :else false)))))

(defn- trace-path [^HashMap visited node]
  (loop [cur node acc []]
    (if (or (nil? cur) (>= (count acc) 64))
      (vec (rseq acc))
      (let [{:keys [parent via]} (.get visited cur)]
        (recur parent (conj acc (if via (str (names/render cur) " [" (name via) "]")
                                    (names/render cur))))))))

(defn- verify-ctor-idx-impl [env owner name-parts]
  (when (and (vector? name-parts) (>= (count name-parts) 2)
             (= [1 "_impl"] (peek name-parts))
             (= [1 "ctorIdx"] (peek (pop name-parts))))
    (let [evidence (implemented-by/constructor-index-evidence env owner (pop name-parts) name-parts)]
      (when (= "matched" (:status evidence))
        evidence))))

(defn check-project-implemented-by
  "Reject any project-module implemented_by registration except verified compiler-generated
   T.ctorIdx -> T.ctorIdx._impl tag reads."
  [env project-owners]
  (let [^HashMap owners (:owners env)
        project? (set project-owners)
        verified (atom 0)
        violations (atom [])]
    (doseq [owner (:order env)
            :when (project? owner)
            :let [module (get-in env [:state owner :module])]
            :when module]
      (doseq [{:keys [source target]} (obs/implemented-by-module module)]
        (let [src-owner (.get owners source)
              dst-owner (.get owners target)
              src-parts (names/parts source)
              dst-parts (names/parts target)
              evidence (when (= owner src-owner dst-owner)
                         (implemented-by/constructor-index-evidence env owner src-parts dst-parts))]
          (if (= "matched" (:status evidence))
            (swap! verified inc)
            (swap! violations conj
                   {:kind :disallowed-project-implemented-by
                    :rule rule-project-implemented-by
                    :owner owner
                    :source (names/render source)
                    :target (names/render target)
                    :source_owner src-owner
                    :target_owner dst-owner
                    :reason (or (:reason evidence) "new-or-unverified-implemented-by")})))))
    {:verified-ctor-idx @verified
     :violations @violations}))

(defn- match-admitted-extern [env owner name ir-decl]
  (let [rendered (names/render name)
        spec (get admitted-externs [owner rendered])
        ref (.get ^LinkedHashMap (:by-name env) name)
        c-ext (:c-extern ir-decl)]
    (cond
      (nil? spec)
      {:admitted false :reason "unlisted-extern"}

      (not= :standard (:kind c-ext))
      {:admitted false :reason "non-standard-c-extern" :observed (:kind c-ext)}

      (not= (:c-symbol spec) (:symbol c-ext))
      {:admitted false :reason "extern-symbol-mismatch"
       :expected (:c-symbol spec) :observed (:symbol c-ext)}

      (and ref (not= (:kernel-kind spec) (:kind ref)))
      {:admitted false :reason "extern-kernel-kind-mismatch"
       :expected (:kernel-kind spec) :observed (:kind ref)}

      (not= (:parameters spec) (:parameters ir-decl))
      {:admitted false :reason "extern-parameter-abi-mismatch"
       :expected (:parameters spec) :observed (:parameters ir-decl)}

      (not= (:result-type spec) (:result-type ir-decl))
      {:admitted false :reason "extern-result-abi-mismatch"
       :expected (:result-type spec) :observed (:result-type ir-decl)}

      :else
      {:admitted true :spec spec})))

(defn- add-violation! [{:keys [violations]} violation]
  (vswap! violations conj violation))

(defn- enqueue! [{:keys [^HashMap visited ^ArrayDeque pending]} n parent via tier]
  (when (and n (not (.containsKey visited n)))
    (.put visited n {:parent parent :via via :tier tier})
    (.add pending n)))

(defn- check-ir-artifacts!
  [{:keys [env metadata ^LinkedHashMap declarations ^HashMap owners pool project?
           module-declarations observe opaque-roots] :as ctx}
   modules]
  (doseq [m modules]
    (when-not (module-declarations m)
      (add-violation! ctx {:kind :missing-ir-artifact
                           :rule rule-physical-ir-closure
                           :module m
                           :reason "compiled-ir-artifact-unavailable"}))
    ;; Reject non-meta Lean.noncomputableExt declarations in all assigned project modules
    (when (contains? project? m)
      (when-let [mod-obj (get-in env [:state m :module])]
        (doseq [n (noncomputable-module-decls mod-obj)
                :when (not (obs/marked-meta? metadata n))]
          (let [rendered (names/render n)]
            (add-violation! ctx {:kind :disallowed-noncomputable
                                 :rule rule-physical-ir-closure
                                 :owner m :name rendered
                                 :dependency_path [rendered]})))))
    ;; In mathematical library modules, also reject non-meta unsafe declarations
    ;; (even if excluded from obs/mathematical-roots) and verify every non-meta
    ;; data-valued opaque has compiled IR audited in closure.
    (when (and (contains? project? m)
               (mathematical-library-module? m))
      (let [tier (if (pure-mathematical-module? m) :pure-math :math-io-example)]
        (doseq [n (obs/inventory env m)
                :let [ref (.get declarations n)
                      owner (.get owners n)]
                :when (and ref (= owner m) (not (obs/marked-meta? metadata n)))]
          (let [rendered (names/render n)
                parts (names/parts n)]
            (when (obs/unsafe? ref)
              (when-not (or (contains? admitted-core-unsafes [owner rendered])
                            (verify-ctor-idx-impl env owner parts))
                (add-violation! ctx {:kind :unadmitted-unsafe
                                     :rule rule-physical-ir-closure
                                     :owner owner :name rendered
                                     :dependency_path [rendered]})))
            (when (= 3 (:kind ref))
              (let [obs-ir (observe n)]
                (cond
                  (#{:function :extern} (:kind obs-ir))
                  (vswap! opaque-roots update tier conj n)

                  (and (not (partial-decl? declarations pool owner rendered ref n (= tier :pure-math)))
                       (not (prop-typed-ref? pool ref)))
                  (add-violation! ctx {:kind :missing-opaque-ir
                                       :rule rule-physical-ir-closure
                                       :owner owner :name rendered
                                       :dependency_path [rendered]}))))))))))

(defn- seed-requests!
  [{:keys [env ^LinkedHashMap declarations ^HashMap owners pool observe impl-reader csimp-by-source] :as ctx}
   reqs tier]
  (let [pure-math? (= tier :pure-math)]
    (doseq [{:keys [name]} reqs]
      (let [ref (.get declarations name)
            owner (.get owners name)
            rendered (names/render name)
            parts (names/parts name)]
        (when (partial-decl? declarations pool owner rendered ref name pure-math?)
          (add-violation! ctx {:kind :disallowed-partial
                               :rule rule-physical-ir-closure
                               :owner owner :name rendered
                               :dependency_path [rendered]}))
        (when (and ref (obs/unsafe? ref))
          (let [admitted?
                (cond
                  (contains? admitted-core-unsafes [owner rendered]) true
                  (and owner (verify-ctor-idx-impl env owner parts)) true
                  :else false)]
            (when-not admitted?
              (add-violation! ctx {:kind :unadmitted-unsafe
                                   :rule rule-physical-ir-closure
                                   :owner owner :name rendered
                                   :dependency_path [rendered]}))))
        (doseq [[cand via] [[name :root]
                            [(names/query pool (conj parts [1 "_boxed"])) :root-boxed]
                            [(names/query pool (conj parts [1 "_redArg"])) :root-redarg]]]
          (when (and cand (#{:function :extern} (:kind (observe cand))))
            (enqueue! ctx cand nil via tier)))
        (when-let [{:keys [target]} (impl-reader name)]
          (when (#{:function :extern} (:kind (observe target)))
            (enqueue! ctx target name :implemented-by tier)))
        (doseq [{:keys [target]} (get csimp-by-source name)]
          (when (#{:function :extern} (:kind (observe target)))
            (enqueue! ctx target name :csimp tier)))))))

(defn- inspect-extern!
  [{:keys [env ^HashMap visited ^HashMap admitted-extern-counts] :as ctx}
   owner n rendered obs-ir pure-math? math-lib?]
  (let [check (match-admitted-extern env owner n obs-ir)]
    (if-not (:admitted check)
      (add-violation! ctx (merge {:kind :unadmitted-extern
                                  :rule rule-standard-runtime
                                  :owner owner :name rendered
                                  :c_symbol (get-in obs-ir [:c-extern :symbol])
                                  :dependency_path (trace-path visited n)}
                                 (dissoc check :admitted)))
      (let [category (get-in check [:spec :category])]
        (cond
          (and math-lib? (= :diagnostic-trace category))
          (add-violation! ctx {:kind :disallowed-diagnostic-trace
                               :rule rule-standard-runtime
                               :owner owner :name rendered
                               :c_symbol (get-in obs-ir [:c-extern :symbol])
                               :dependency_path (trace-path visited n)})

          (and pure-math? (= :runtime-panic category))
          (add-violation! ctx {:kind :disallowed-runtime-panic
                               :rule rule-standard-runtime
                               :owner owner :name rendered
                               :c_symbol (get-in obs-ir [:c-extern :symbol])
                               :dependency_path (trace-path visited n)})

          (and pure-math? (= :host-io category))
          (add-violation! ctx {:kind :disallowed-host-io
                               :rule rule-standard-runtime
                               :owner owner :name rendered
                               :c_symbol (get-in obs-ir [:c-extern :symbol])
                               :dependency_path (trace-path visited n)})

          :else
          (.put admitted-extern-counts [owner rendered]
                (inc (long (or (.get admitted-extern-counts [owner rendered]) 0)))))))))

(defn- drain-tier!
  [{:keys [env ^LinkedHashMap declarations ^HashMap owners pool project? observe impl-reader csimp-by-source
           ^ArrayDeque pending ^HashMap visited ^HashMap admitted-unsafe-counts
           ^HashSet checked-csimp ^HashSet checked-ctor-idx csimp-proof-edges] :as ctx}
   tier]
  (let [pure-math? (= tier :pure-math)
        math-lib? (not= tier :harness)]
    (while (not (.isEmpty pending))
      (let [n (.poll pending)
            owner (.get owners n)
            ref (.get declarations n)
            rendered (names/render n)]
        ;; Check partial (explicit DefinitionSafety.partial or opaque partial def with ._unsafe_rec companion)
        (when (partial-decl? declarations pool owner rendered ref n pure-math?)
          (add-violation! ctx {:kind :disallowed-partial
                               :rule rule-physical-ir-closure
                               :owner owner :name rendered
                               :dependency_path (trace-path visited n)}))
        ;; Check unsafe
        (when (and ref (obs/unsafe? ref))
          (let [admitted?
                (cond
                  (contains? admitted-core-unsafes [owner rendered])
                  (do (.put admitted-unsafe-counts [owner rendered]
                            (inc (long (or (.get admitted-unsafe-counts [owner rendered]) 0))))
                      true)
                  (and owner (verify-ctor-idx-impl env owner (names/parts n)))
                  (do (.add checked-ctor-idx [owner rendered])
                      true)
                  :else false)]
            (when-not admitted?
              (add-violation! ctx {:kind :unadmitted-unsafe
                                   :rule rule-physical-ir-closure
                                   :owner owner :name rendered
                                   :dependency_path (trace-path visited n)}))))
        ;; Follow implemented_by (and fail closed on unlisted upstream implemented_by edges)
        (when-let [{:keys [target]} (impl-reader n)]
          (let [target-owner (.get owners target)
                target-rendered (names/render target)]
            (when (and owner (not (contains? project? owner))
                       (not (verify-ctor-idx-impl env target-owner (names/parts target)))
                       (not (contains? admitted-upstream-implemented-by [owner rendered target-owner target-rendered])))
              (add-violation! ctx {:kind :unadmitted-upstream-implemented-by
                                   :rule rule-project-implemented-by
                                   :owner owner :source rendered
                                   :target target-rendered :target_owner target-owner
                                   :dependency_path (trace-path visited n)})))
          (enqueue! ctx target n :implemented-by tier))
        ;; Follow and check csimp rewrites (proof axiom/construction closure audited below)
        (doseq [{:keys [target proof owner]} (get csimp-by-source n)]
          (when (.add checked-csimp [n target proof])
            (let [proof-ref (.get declarations proof)]
              (if (or (nil? proof-ref) (= 0 (:kind proof-ref)))
                (add-violation! ctx {:kind :invalid-csimp-proof
                                     :rule rule-physical-ir-closure
                                     :owner owner :source rendered
                                     :target (names/render target)
                                     :proof (names/render proof)
                                     :reason (if (nil? proof-ref) "missing-csimp-proof" "axiom-csimp-proof")
                                     :dependency_path (trace-path visited n)})
                (vswap! csimp-proof-edges conj
                        {:owner owner :source rendered
                         :target (names/render target)
                         :proof proof :proof-rendered (names/render proof)
                         :path (trace-path visited n)}))))
          (enqueue! ctx target n :csimp tier))
        ;; Inspect physical IR declaration
        (let [obs-ir (observe n)]
          (case (:kind obs-ir)
            :extern
            (inspect-extern! ctx owner n rendered obs-ir pure-math? math-lib?)
            :function
            (do
              (when-let [sorry (:sorry obs-ir)]
                (add-violation! ctx {:kind :ir-sorry
                                     :rule rule-physical-ir-closure
                                     :owner owner :name rendered
                                     :sorry (names/render sorry)
                                     :dependency_path (trace-path visited n)}))
              (doseq [callee (:targets obs-ir)]
                (enqueue! ctx callee n :call tier)))
            :unresolved
            (add-violation! ctx {:kind :unresolved-ir-callee
                                 :rule rule-physical-ir-closure
                                 :owner owner :name rendered
                                 :reason (:reason obs-ir)
                                 :dependency_path (trace-path visited n)})))))))

(defn- audit-csimp-proofs! [{:keys [env ^HashMap owners csimp-proof-edges] :as ctx}]
  (let [edges @csimp-proof-edges]
    (when (seq edges)
      (let [proofs (vec (distinct (map :proof edges)))
            svc (queries/service env nil)
            axioms-by-proof (into {} (map vector proofs (queries/closures svc proofs)))
            proof-reqs (mapv (fn [p] {:module (.get owners p) :name p}) proofs)
            c-findings (remove #(= "conditional_construction" (:kind %))
                               (constructions/findings env proof-reqs
                                 [constructions/quotient-violations
                                  (constructions/accessibility-obligations env)
                                  (constructions/large-eliminating-recursive-prop-obligations env)
                                  (constructions/infinity-namespace-exclusions env)]
                                 (fn [ref] (.get ^HashMap (:projections svc) (:key ref)))))
            c-by-root (group-by :root c-findings)]
        (doseq [{:keys [owner source target proof proof-rendered path]} edges]
          (let [axs (get axioms-by-proof proof)
                cfs (get c-by-root proof-rendered)]
            (when (seq axs)
              (add-violation! ctx {:kind :invalid-csimp-proof
                                   :rule rule-physical-ir-closure
                                   :owner owner :source source :target target :proof proof-rendered
                                   :reason "csimp-proof-uses-axioms"
                                   :axioms (mapv names/render axs)
                                   :dependency_path path}))
            (when (seq cfs)
              (add-violation! ctx {:kind :invalid-csimp-proof
                                   :rule rule-physical-ir-closure
                                   :owner owner :source source :target target :proof proof-rendered
                                   :reason "csimp-proof-construction-violation"
                                   :rules (vec (distinct (map :rule cfs)))
                                   :dependency_path path}))))))))

(defn check-scope!
  "Audit complete physical IR execution coverage for one worker environment.

  Verifies:
  1. Every project module in (:order env) obeys project-implemented-by-policy-v1,
     and any upstream implemented_by edge reached in IR is explicitly admitted.
  2. Every assigned/canonical module has a present compiled .ir artifact;
     assigned project modules contain zero non-meta Lean.noncomputableExt entries;
     non-meta data-valued project opaque declarations have compiled IR audited in closure.
  3. Every physical IR declaration in every assigned/canonical module, plus every
     non-erased mathematical root (including ._boxed / ._redArg / implemented_by /
     csimp entries), has a complete transitive physical IR closure with:
       - 0 IR sorry dependencies
       - 0 unresolved IR callees
       - 0 project partial definitions (and 0 admitted Core partials from pure math)
       - 0 unadmitted unsafe declarations
       - 0 unadmitted/mismatched externs (including 0 project @[extern]s)
       - 0 invalid csimp rewrites (including full axiom & construction audit on csimp proofs)
       - 0 diagnostic-trace externs from mathematical library modules
       - 0 runtime-panic or host-IO externs from pure mathematical modules.
  Caller must call imports/verify! and verify runtime pins before publishing."
  [env metadata requests assigned-modules canonical-modules project-owners]
  (let [impl-policy (check-project-implemented-by env project-owners)
        {:keys [module-declarations observe]} (ir/closure-observer env)
        visited (HashMap.)
        admitted-extern-counts (HashMap.)
        admitted-unsafe-counts (HashMap.)
        checked-csimp (HashSet.)
        checked-ctor-idx (HashSet.)
        violations (volatile! (vec (:violations impl-policy)))
        opaque-roots (volatile! {:pure-math [] :math-io-example []})
        ctx {:env env
             :metadata metadata
             :declarations (:by-name env)
             :owners (:owners env)
             :pool (.-names ^purelib.artifacts.typed.Store (:store (:context env)))
             :project? (set project-owners)
             :module-declarations module-declarations
             :observe observe
             :impl-reader (obs/implemented-by-reader env)
             :csimp-by-source (group-by :source (:compiler-rewrites metadata))
             :pending (ArrayDeque.)
             :visited visited
             :admitted-extern-counts admitted-extern-counts
             :admitted-unsafe-counts admitted-unsafe-counts
             :checked-csimp checked-csimp
             :checked-ctor-idx checked-ctor-idx
             :violations violations
             :csimp-proof-edges (volatile! [])
             :opaque-roots opaque-roots}
        scope-modules (vec (distinct (concat assigned-modules canonical-modules)))
        pure-math-reqs (filterv #(pure-mathematical-module? (:module %)) requests)
        math-io-example-reqs (filterv #(and (mathematical-library-module? (:module %))
                                            (not (pure-mathematical-module? (:module %))))
                                      requests)
        other-reqs (filterv #(not (mathematical-library-module? (:module %))) requests)]
    ;; Verify every assigned/canonical module has a compiled .ir artifact, zero noncomputable
    ;; entries in project modules, and audited IR for project opaques.
    (check-ir-artifacts! ctx scope-modules)
    ;; Phase 1: pure mathematical roots (blocks trace, panic, host-io, and Core partials)
    (doseq [n (:pure-math @opaque-roots)] (enqueue! ctx n nil :opaque-root :pure-math))
    (seed-requests! ctx pure-math-reqs :pure-math)
    (drain-tier! ctx :pure-math)
    ;; Phase 2: host IO & CLI example modules under Purelib.{System,Examples} (blocks trace)
    (doseq [n (:math-io-example @opaque-roots)] (enqueue! ctx n nil :opaque-root :math-io-example))
    (seed-requests! ctx math-io-example-reqs :math-io-example)
    (drain-tier! ctx :math-io-example)
    ;; Phase 3: remaining harness/test/script roots in the same visited closure
    (seed-requests! ctx other-reqs :harness)
    (drain-tier! ctx :harness)
    ;; Audit logical axiom and construction closure of every traversed csimp proof
    (audit-csimp-proofs! ctx)
    {:ok (empty? @violations)
     :rules [rule-standard-runtime rule-project-implemented-by rule-physical-ir-closure]
     :visited_ir_nodes (.size visited)
     :verified_ctor_idx_registrations (:verified-ctor-idx impl-policy)
     :verified_ctor_idx_reached (.size checked-ctor-idx)
     :checked_csimp_edges (.size checked-csimp)
     :admitted_externs (into (sorted-map) (map (fn [[[o nm] cnt]] [(str o ":" nm) cnt])) admitted-extern-counts)
     :admitted_core_unsafes (into (sorted-map) (map (fn [[[o nm] cnt]] [(str o ":" nm) cnt])) admitted-unsafe-counts)
     :violations @violations}))
