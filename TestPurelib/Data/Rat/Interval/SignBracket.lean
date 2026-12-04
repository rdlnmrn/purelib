module

import Purelib.Data.Rat.Interval.SignBracket

/-! Exact midpoint and weak-endpoint regressions for finite sign bisection. -/

namespace TestPurelib.Data.Rat.Interval.SignBracket

open Purelib.Data.Rat
open Purelib.Data.Rat.Interval.SignBracket

/-- The identity brackets zero on the rational interval from minus one to one. -/
private def identityBracket : Bracket (fun x => x) :=
  ⟨⟨-1, 1, by decide⟩, by decide, by decide⟩

/-- An exact zero midpoint is retained as the lower endpoint of the selected half. -/
example : identityBracket.bisect.interval.lower = 0 := by decide

/-- Repeated bisection preserves the exact root at the lower endpoint. -/
example : (identityBracket.iterate 4).interval.lower = 0 := by decide

/-- Repeated finite bisections halve the interval width each time. -/
example : (identityBracket.iterate 4).interval.width = (1 / 8 : Fraction.Rational) := by decide

end TestPurelib.Data.Rat.Interval.SignBracket
