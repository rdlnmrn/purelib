module

import Purelib.Data.Format
import Purelib.Data.String.Basic
import Init.System.IO

namespace TestPurelib.Data.Format

open Std (Format)

/-- Check a format against its independently specified byte output. -/
private def check (label : String) (format : Format) (width indent column : Nat)
    (expected : String) : IO Unit := do
  let actual := Purelib.Data.Format.pretty format width indent column
  unless Purelib.Data.String.beq actual expected do
    throw (IO.userError s!"{label}: expected '{expected}', got '{actual}'")

/-- Exercise hard-line regrouping, fill, indentation and Unicode scalar widths. -/
public def run : IO Unit := do
  check "hard lines in cached text"
    (.nest 2 (.append (.text "é\n🙂\n") (.text "x"))) 80 0 0 "é\n  🙂\n  x"
  check "hard line recomputes group fit"
    (.group (.append (.text "head\né") (.append .line (.text "x"))) .allOrNone)
    3 0 0 "head\né x"
  let words := Format.joinSep ([.text "one", .text "two", .text "three"] : List Format) .line
  check "fill fits one separator" (.group words .fill) 7 0 0 "one two\nthree"
  check "empty and trailing hard lines preserve indentation"
    (.text "é\n\nz\n") 80 2 0 "é\n  \n  z\n  "
  check "align uses the specified initial column"
    (.nest 3 (.append (.text "é") (.append (.align true) (.text "x"))))
    80 1 1 "é  x"
  check "tag and negative indentation"
    (.tag 12 (.nest (-1) (.append (.text "a") (.append .line (.text "b")))))
    80 0 0 "a\nb"
  let stdout ← IO.getStdout
  stdout.putStr "finite format scalar widths, hard lines, group fitting and indentation passed\n"

end TestPurelib.Data.Format
