module

-- Public operations retain the original IO actions and state execution carriers.
public import Init.System.IO
-- The public state execution alias retains the original finite state transformer.
public import Init.Control.State
import Init.Control.Except
-- Inline newline writers retain the native String append owner publicly.
public import Purelib.Data.String.Basic

/-!
# UTF8 filesystem, stream and process operations

The original binary reading procedures retain their handles, buffers, metadata
and byte arrays. Successful text conversion uses an exact retained UTF8 witness;
read errors and invalid-text diagnostics retain the original IO contracts.
Newline writers retain their handles and streams, and process output retains
the original spawn arguments and captured-output fields.
-/

namespace Purelib.System.IO

universe u

open _root_.String (append)
open Purelib.Data.String (fromUTF8?)

/-- Read the complete original file bytes as exactly certified UTF8 text.

The original binary file reader retains metadata, buffers and handle behavior.
A failed UTF8 conversion throws the original path-bearing user-error diagnostic. -/
public def FS.readFile (path : _root_.System.FilePath) : IO String := do
  let bytes ← _root_.IO.FS.readBinFile path
  match fromUTF8? bytes with
  | some text => return text
  | none =>
      throw (.userError (append (append "Tried to read file '" path.toString)
        "' containing non UTF-8 data."))

/-- Read an original file handle's remaining bytes as exactly certified UTF8 text.

The original binary handle reader retains its buffers and does not close the
handle. A failed conversion preserves the original handle-specific diagnostic. -/
public def FS.Handle.readToEnd (handle : _root_.IO.FS.Handle) : IO String := do
  let bytes ← handle.readBinToEnd
  match fromUTF8? bytes with
  | some text => return text
  | none => throw (.userError "Tried to read from handle containing non UTF-8 data.")

/-- Read an original stream's remaining bytes as exactly certified UTF8 text.

The original binary stream reader retains its buffers and does not close the
stream. A failed conversion preserves the original stream-specific diagnostic. -/
public def FS.Stream.readToEnd (stream : _root_.IO.FS.Stream) : IO String := do
  let bytes ← stream.readBinToEnd
  match fromUTF8? bytes with
  | some text => return text
  | none => throw (.userError "Tried to read from stream containing non UTF-8 data.")

/-- Write original UTF8 text and one trailing newline to its retained file handle.

The same original handle receives the complete text followed by the original
single line-feed byte. Its write ordering and filesystem exceptions are those
of the original putStr operation. -/
public def FS.Handle.putStrLn (handle : _root_.IO.FS.Handle) (text : String) : IO Unit :=
  handle.putStr (append text "\n")

/-- Write original UTF8 text and one trailing newline to its retained stream.

The same original stream receives the complete text followed by the original
single line-feed byte. Its write operation and exceptions are retained without
replacing the stream or selecting another output destination. -/
public def FS.Stream.putStrLn (stream : _root_.IO.FS.Stream) (text : String) : IO Unit :=
  stream.putStr (append text "\n")

/-- Render a supplied value and write one trailing newline to the original standard output.

The original ToString instance renders the value exactly once. The same current
standard-output stream receives that text and a single line feed through its
original putStr operation, preserving redirected streams and write failures. -/
public def println {Alpha : Type u} [ToString Alpha] (value : Alpha) : IO Unit :=
  _root_.IO.print (append (ToString.toString value) "\n")

set_option backward.match.sparseCases false in
/-- Run the original process request and capture its complete UTF8 output.

The original spawn configuration, optional input writes, dedicated stdout task,
stderr read and wait order are retained. Both streams use the exactly certified
UTF8 conversion. A failed stdout read throws its original structured IO error. -/
public def Process.output (args : _root_.IO.Process.SpawnArgs)
    (input? : Option String := none) : IO _root_.IO.Process.Output := do
  let child ←
    if let some input := input? then
      let (stdin, child) ← (← _root_.IO.Process.spawn
        { args with stdout := .piped, stderr := .piped, stdin := .piped }).takeStdin
      stdin.putStr input
      stdin.flush
      pure child
    else
      _root_.IO.Process.spawn
        { args with stdout := .piped, stderr := .piped, stdin := .null }
  let stdout ← _root_.IO.asTask (FS.Handle.readToEnd child.stdout) Task.Priority.dedicated
  let stderr ← FS.Handle.readToEnd child.stderr
  let exitCode ← child.wait
  let stdout ← liftExcept stdout.get
  pure { exitCode := exitCode, stdout := stdout, stderr := stderr }

public section

/-- Error-preserving execution with one explicitly threaded finite cache.

The state lies below the error transformer. Both success and the original
structured IO error therefore return the complete updated cache.
-/
abbrev StateExecution (Cache : Type) := ExceptT _root_.IO.Error (StateT Cache BaseIO)

namespace StateExecution

/-- Run the supplied execution and return its outcome with the same updated cache. -/
@[expose] def run {Cache Alpha : Type} (action : StateExecution Cache Alpha) (cache : Cache) :
    BaseIO (Except _root_.IO.Error Alpha × Cache) := ExceptT.run action cache

/-- Lift one original IO action without discarding the current finite cache on failure. -/
@[expose] def liftIO {Cache Alpha : Type} (action : _root_.IO Alpha) : StateExecution Cache Alpha :=
  fun cache => do
    let result ← action.toBaseIO
    return (result, cache)

/-- Execute original IO effects inside an error-preserving finite cache execution. -/
instance {Cache : Type} : MonadLift _root_.IO (StateExecution Cache) := ⟨StateExecution.liftIO⟩

end StateExecution

end

end Purelib.System.IO
