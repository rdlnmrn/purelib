module

import Purelib.RationalFunctions.Curve.Turning.RationalMapWord

/-!
# Ordered mapped-scan word regression

The word uses the same moving cell twice, its genuine reversal, and a
stationary cell. Its bank and whole scan remain the original supplied values.
-/

namespace TestPurelib.Approximation.Gaussian.Logarithm.RationalMapWord

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational.Plane
open Purelib.Geometry.Rational.Plane.Turn.Path
open Purelib.RationalFunctions.Curve
open Purelib.RationalFunctions.Curve.RationalCurve
open Purelib.RationalFunctions.Curve.RationalCurve.Logarithm

variable {curve : RationalCurve} {start stop parameter : Rational}
variable (prepared : Turning.Prepared curve start stop) {source target : BranchAt curve}
variable (moving : Cell prepared.differential source target) (reverse : Cell.Reversal moving)
variable (stationary : Cell prepared.differential source source) (targetNonzero : curve.point target.time ≠ 0)

/-- Two visits to the same moving cell surround its reverse and a stationary cell. -/
def mixedWord : Word.Oriented prepared.differential source [target, source, source, target] :=
  .cons (Cell.Oriented.forward moving)
    (.cons (Cell.Oriented.backward moving reverse)
      (.cons (Cell.Oriented.forward stationary)
        (.cons (Cell.Oriented.forward moving) (.nil _ targetNonzero))))

/-- The retained order includes the genuine backward occurrence. -/
example : (mixedWord prepared moving reverse stationary targetNonzero).orientations = [false, true, false, false] := rfl

variable (whole : Winding.Comparison prepared.edge parameter)
variable (strict : ∀ index, ((mixedWord prepared moving reverse stationary targetNonzero).sourceIndex index).time ≠
  ((mixedWord prepared moving reverse stationary targetNonzero).targetIndex index).time →
  Cell.Oriented.Strict ((mixedWord prepared moving reverse stationary targetNonzero).step index))
variable (sourceInside : ∀ index, whole.interval.Contains
  ((mixedWord prepared moving reverse stationary targetNonzero).sourceIndex index).time)
variable (targetInside : ∀ index, whole.interval.Contains
  ((mixedWord prepared moving reverse stationary targetNonzero).targetIndex index).time)

/-- The supplied original scans are materialized once at all four positions. -/
def bank := Word.Oriented.restrictionBank prepared whole (mixedWord prepared moving reverse stationary targetNonzero)
  strict sourceInside targetInside

local notation "retainedBank" =>
  bank prepared moving reverse stationary targetNonzero whole strict sourceInside targetInside
local notation "actualWord" => mixedWord prepared moving reverse stationary targetNonzero

/-- The repeated moving occurrences retain their distinct original positions. -/
example (index : Fin 4) :
    (retainedBank).mappedWord.get index = (retainedBank).mappedOccurrence index :=
  (retainedBank).mappedWord_get index

/-- Each original occurrence has its own retained entry's crossing. -/
example (index : Fin 4) :
    ((retainedBank).mappedWord.get index).crossings = ((retainedBank).entries.get index).crossings :=
  ((retainedBank).mappedWord.get index).crossings_eq_entry

/-- The ordered word crossing reads the supplied original occurrence crossings. -/
example : (retainedBank).mappedWord.crossings =
    ((actualWord).positions.map (fun index => ((retainedBank).mappedWord.get index).crossings)).foldl Int.add 0 :=
  (retainedBank).mappedWord.crossings_eq_fold

/-- The ordered scan agrees with the original bank for this mixed word. -/
example :
    (retainedBank).mappedWord.crossings =
      ((actualWord).positions.map (fun index => ((retainedBank).entries.get index).crossings)).foldl Int.add 0 :=
  (retainedBank).mappedWord.crossings_eq_bank

/-- The real source and target meetings identify the ordered mapped fold with the independent whole scan. -/
example (first : source.time = prepared.edge.start) (last : target.time = prepared.edge.stop) :
    (retainedBank).mappedWord.crossings = whole.traversal.crossings :=
  (retainedBank).mappedWord.crossings_eq_whole first last

/-- Sequential branches use the same mapped fold for their final winding. -/
example {initial : Turn.Lifted parameter}
    (branches : Branch.Mixed.Sequential (retainedBank).entries.get (actualWord).positions initial)
    (first : source.time = prepared.edge.start) (last : target.time = prepared.edge.stop) :
    branches.final.winding = initial.winding + (retainedBank).mappedWord.crossings :=
  (retainedBank).mappedWord.final_winding branches first last

end TestPurelib.Approximation.Gaussian.Logarithm.RationalMapWord
