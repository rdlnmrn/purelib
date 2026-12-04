module

public import Purelib.Geometry.Surfaces.Implicit.Curvature.Area.Patch
public import Purelib.Geometry.Surfaces.Implicit.Curvature.Period.Jet
import Purelib.Integration.Partition.Interval.Reading
import Purelib.Tactic.Ring

/-! # Variation of the original bracket-lifted curvature source -/

namespace Purelib.Geometry.Surfaces.Implicit

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Integration.Partition.Interval (taggedReading taggedReading_congr)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh (Sample)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

variable {equation : Sparse Rational 3} {ambient : Space.Box} {normal : Fin 3}
variable {first : DerivativeRanges equation ambient}

/-- A fixed rational coefficient can be moved out of the original signed quarter-time fold. -/
private theorem taggedReading_scale (cells : List Purelib.Integration.Partition.Interval) (coefficient : Rational)
    (read : Rational → Rational) :
    taggedReading cells (fun time => coefficient * read time) = coefficient * taggedReading cells read := by
  induction cells with
  | nil =>
    change (0 : Rational) = coefficient * 0
    ring1
  | cons cell rest tail =>
    change cell.signedLength * (coefficient * read cell.start) +
      taggedReading rest (fun time => coefficient * read time) =
      coefficient * (cell.signedLength * read cell.start + taggedReading rest read)
    rw [tail]
    ring1

/-- The signed normalized area value uses exactly the original quarter tags and their actual integrand. -/
public theorem PolynomialJet.fullTurnValue_periodReading (jet : PolynomialJet first) (normal : Fin 3)
    (grid : QuarterPeriod.Quadrature) (point : Fin 3 → Rational) :
    jet.fullTurnValue normal grid point =
      taggedReading grid.cells (jet.periodValue normal point) / grid.fullTurnDenominator := by
  rw [jet.fullTurnValue_formula, grid.density_eq_tagged]
  let grad := PolynomialJet.gradient first normal point
  let hessian := jet.hessian normal point
  let parameter := (Graph.gram (Graph.slope grad)).determinant
  apply congrArg (fun value => value / grid.fullTurnDenominator)
  rw [← taggedReading_scale]
  apply taggedReading_congr
  intro cell member
  rw [jet.periodValue_eq, periodDensity_eq]

namespace Graph.Patch

/-- Compute the uniform spatial and auxiliary rates for the original signed graph patch. -/
public def periodVariation (patch : Patch equation ambient normal) (jet : PolynomialJet first) :
    PolynomialJet.PeriodVariation jet normal :=
  jet.periodVariation normal patch.orientation.margin patch.orientation.margin_pos
    (fun _ inside => patch.orientation.margin_le_abs (patch.gradient_pivot_mem first inside))

/-- Retain the signed compact period source at the actual original finite bracket lift.

One sampled normal clock produces the original derivative values. The
compact numerator and denominator factors serve every auxiliary reading
above that same spatial sample.
-/
public def taggedPeriodSource (patch : Patch equation ambient normal) (jet : PolynomialJet first)
    (depth : Nat) (tag : Canonical) :
    {read : Rational → Rational // ∀ time, patch.parameterBox.Contains tag →
      read time = jet.periodValue normal (patch.taggedLift depth tag) time} := by
  let point := patch.prepareTaggedLift depth tag
  let gradient := PolynomialJet.gradient first normal point.val
  let hessian := jet.hessian normal point.val
  let saved := preparePeriodQuotient gradient hessian
  refine ⟨saved.val, ?_⟩
  intro time inside
  have liftInside : ambient.Contains point.val := by
    rw [point.property, patch.taggedLift_eq depth tag inside]
    exact patch.liftAt_inside _ _ depth
  have pivot := patch.orientation.ne_zero (patch.gradient_pivot_mem first liftInside)
  calc
    saved.val time = periodQuotient gradient hessian time := saved.property time
    _ = periodDensity gradient hessian time := periodQuotient_eq_density _ _ _ pivot
    _ = jet.periodValue normal point.val time := (jet.periodValue_eq normal point.val time).symm
    _ = jet.periodValue normal (patch.taggedLift depth tag) time :=
      congrArg (fun lift => jet.periodValue normal lift time) point.property

/-- The original cached signed area reading is the same weighted fold of compact original bracket samples. -/
public theorem sample_value_periodReading (patch : Patch equation ambient normal) (jet : PolynomialJet first)
    (grid : QuarterPeriod.Quadrature) (depth : Nat)
    (sample : Sample (jet.fullTurnSource normal grid (patch.taggedLift depth)))
    (inside : patch.parameterBox.Contains sample.tag.point) :
    sample.value = taggedReading grid.cells (patch.taggedPeriodSource jet depth sample.tag.point).val /
      grid.fullTurnDenominator := by
  rw [sample.value_eq, jet.fullTurnSource_eval, jet.fullTurnValue_periodReading]
  apply congrArg (fun value => value / grid.fullTurnDenominator)
  apply taggedReading_congr
  intro cell member
  exact ((patch.taggedPeriodSource jet depth _).property cell.start inside).symm

/-- Two finite lifted parameter samples obey the patch's single retained period variation bound. -/
public theorem taggedPeriodSource_difference_sq_le (patch : Patch equation ambient normal)
    (jet : PolynomialJet first) (saved : PolynomialJet.PeriodVariation jet normal) (leftDepth rightDepth : Nat)
    (left right : Canonical)
    (leftInside : patch.parameterBox.Contains left) (rightInside : patch.parameterBox.Contains right)
    (leftTime rightTime distanceSq : Rational) (leftLower : 0 ≤ leftTime) (leftUpper : leftTime ≤ 1)
    (rightLower : 0 ≤ rightTime) (rightUpper : rightTime ≤ 1) (distanceNonnegative : 0 ≤ distanceSq)
    (coordinatePaid : ∀ coordinate, (patch.taggedLift leftDepth left coordinate -
      patch.taggedLift rightDepth right coordinate) ^ 2 ≤ distanceSq) :
    ((patch.taggedPeriodSource jet leftDepth left).val leftTime -
      (patch.taggedPeriodSource jet rightDepth right).val rightTime) ^ 2 ≤
      saved.spatial * distanceSq + saved.auxiliary * (leftTime - rightTime) ^ 2 := by
  rw [(patch.taggedPeriodSource jet leftDepth left).property leftTime leftInside,
    (patch.taggedPeriodSource jet rightDepth right).property rightTime rightInside]
  have leftAmbient : ambient.Contains (patch.taggedLift leftDepth left) := by
    rw [patch.taggedLift_eq leftDepth left leftInside]
    exact patch.liftAt_inside _ _ leftDepth
  have rightAmbient : ambient.Contains (patch.taggedLift rightDepth right) := by
    rw [patch.taggedLift_eq rightDepth right rightInside]
    exact patch.liftAt_inside _ _ rightDepth
  exact saved.paid _ _ leftTime rightTime distanceSq leftAmbient rightAmbient leftLower leftUpper rightLower rightUpper
    distanceNonnegative coordinatePaid

end Graph.Patch

end Purelib.Geometry.Surfaces.Implicit
