module

public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Inspection.Simplex.Stability
public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Inspection.Regularity
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Interval.Arithmetic.Width
import Purelib.Tactic.Ring

/-! # Uniform regularity of sign-separated crossings on the original tetrahedron -/

namespace Purelib.Geometry.Surfaces.Implicit.TetrahedronInspection.MixedAttempt.BernsteinCrossing

open Purelib.Polynomial.Ascending.Rational.Bernstein
open SignSeparated (bernsteinValue_zero bernsteinValue_one clockScaleFloor clockScaleFloor_pos
  clearanceFloor clearanceFloor_pos clearanceFloor_le ratioWindow ratioWindow_lower_pos secantFloor)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Interval.Bisection (Bracket)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Tetrahedron renaming Fiber → TetraFiber
open Purelib.Polynomial.Multivariate (Sparse)
open FaceValueRange.Simplex (RowSigned fiberCoefficients)

variable {equation : Sparse Rational 3} {box : Box} {index : Fin 6}
variable {readings : VertexReadings equation box index} {attempt : MixedAttempt readings}

/-- The normalized secant floor uses only both original face clearances and the shared window. -/
public def normalizedFloor (crossing : BernsteinCrossing attempt) : Rational :=
  clearanceFloor (clearance attempt) crossing.pivot
    (ratioWindow crossing.window crossing.window_positive crossing.window_before_one)

/-- The shared normalized secant floor is strictly positive. -/
public theorem normalizedFloor_pos (crossing : BernsteinCrossing attempt) : 0 < crossing.normalizedFloor := by
  apply clearanceFloor_pos crossing.clearance_positive
  exact ratioWindow_lower_pos crossing.window crossing.window_positive crossing.window_before_one

/-- The shared normalized floor is paid by the actual grouped clock of each original fiber. -/
public theorem normalizedFloor_le (crossing : BernsteinCrossing attempt) (fiber : TetraFiber readings.label) :
    crossing.normalizedFloor ≤ secantFloor (fiberCoefficients crossing.tables crossing.rows fiber) crossing.pivot
      (ratioWindow crossing.window crossing.window_positive crossing.window_before_one) := by
  let ratios := ratioWindow crossing.window crossing.window_positive crossing.window_before_one
  have positive : 0 < ratios.lower :=
    ratioWindow_lower_pos crossing.window crossing.window_positive crossing.window_before_one
  have ends := endpoints attempt fiber
  let read := RowSigned.restrict_bernsteinValue (saved := crossing.rows) (pivot := crossing.pivot)
    crossing.signed fiber
  have first := (read 0 (by decide) (by decide)).trans (bernsteinValue_zero _)
  have last := (read 1 (by decide) (by decide)).trans (bernsteinValue_one _)
  apply clearanceFloor_le crossing.pivot ratios positive
  · rw [← first]
    have bound := Arithmetic.neg_le_neg_direct ends.1
    rwa [show -(-clearance attempt) = clearance attempt by ring1] at bound
  · rw [← last]
    exact ends.2

/-- The common floor pays the normalized small-residual bound and a full clock at larger residuals. -/
public def clockFloor (crossing : BernsteinCrossing attempt) : Rational :=
  min (halfClearance attempt) (clockScaleFloor crossing.pivot crossing.window * crossing.normalizedFloor)

/-- Both terms of the uniform original clock floor are strictly positive. -/
public theorem clockFloor_pos (crossing : BernsteinCrossing attempt) : 0 < crossing.clockFloor := by
  exact Basic.lt_min crossing.halfClearance_pos
    (Arithmetic.mul_pos_direct
      (clockScaleFloor_pos crossing.pivot crossing.window crossing.window_positive crossing.window_before_one)
      crossing.normalizedFloor_pos)

/-- Dividing by the uniform floor pays the padding used by each of the original fibers. -/
public theorem padding_le_div (crossing : BernsteinCrossing attempt) (fiber : TetraFiber readings.label)
    {residual : Rational} (nonnegative : 0 ≤ residual) :
    crossing.padding fiber residual ≤ residual / crossing.clockFloor := by
  let window := crossing.window
  let scale := clockScaleFloor crossing.pivot window
  let actual := secantFloor (fiberCoefficients crossing.tables crossing.rows fiber) crossing.pivot
    (ratioWindow window crossing.window_positive crossing.window_before_one)
  have scalePos := clockScaleFloor_pos crossing.pivot window crossing.window_positive crossing.window_before_one
  have actualBound : crossing.normalizedFloor ≤ actual := crossing.normalizedFloor_le fiber
  have actualPos := crossing.normalizedFloor_pos.trans_le actualBound
  have floorScale : crossing.clockFloor ≤ scale * actual :=
    (Basic.min_le_right (halfClearance attempt) _).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct actualBound scalePos.le)
  have floorFace : crossing.clockFloor ≤ halfClearance attempt := Basic.min_le_left _ _
  have originalPaid : RowSigned.residualPad crossing.tables crossing.rows fiber crossing.pivot window
      crossing.window_positive crossing.window_before_one residual ≤ residual / crossing.clockFloor := by
    apply (Field.le_div_iff_pos crossing.clockFloor_pos).2
    rw [RowSigned.residualPad_eq]
    have nonnegativePaid := Field.div_nonneg_direct (Field.div_nonneg_direct nonnegative scalePos.le) actualPos.le
    calc
      _ ≤ (residual / scale / actual) * (scale * actual) :=
        Arithmetic.mul_le_mul_of_nonneg_left_direct floorScale nonnegativePaid
      _ = (residual / scale / actual * actual) * scale := by ring1
      _ = residual := by
        rw [Fraction.Field.div_mul_cancel_of_ne _ _ actualPos.ne',
          Fraction.Field.div_mul_cancel_of_ne _ _ scalePos.ne']
  have facePaid := Field.div_le_div_of_nonneg_left_direct nonnegative crossing.clockFloor_pos floorFace
  rw [padding_eq]
  exact Basic.max_le originalPaid facePaid

/-- The same uniform floor pays every original bracket residual at every retained refinement depth. -/
public theorem near (crossing : BernsteinCrossing attempt) (fiber : TetraFiber readings.label)
    (saved : Bracket (fiber.restrict (box.tetrahedronVertices index) (spatialEval equation)) 0)
    (lowerUnit : 0 ≤ saved.interval.lower) (upperUnit : saved.interval.upper ≤ 1)
    (time residual : Rational) (lower : 0 ≤ time) (upper : time ≤ 1)
    (small : Fraction.abs (fiber.restrict (box.tetrahedronVertices index) (spatialEval equation) time) ≤ residual) :
    saved.interval.lower - residual / crossing.clockFloor ≤ time ∧
      time ≤ saved.interval.upper + residual / crossing.clockFloor := by
  have localBound := crossing.bracket_contains_of_residual fiber saved ⟨lowerUnit, upperUnit⟩ ⟨lower, upper⟩ small
  have pay := crossing.padding_le_div fiber ((Arithmetic.abs_nonneg_direct _).trans small)
  exact ⟨(Arithmetic.sub_le_sub_left_direct pay _).trans localBound.1,
    localBound.2.trans (Arithmetic.add_le_add_direct (Basic.le_refl _) pay)⟩

/-- The residual cutoff pays both a uniform forward clock margin and the original derivative floor. -/
public def derivativeCutoff (crossing : BernsteinCrossing attempt) : Rational :=
  let scale := clockScaleFloor crossing.pivot crossing.window
  min (halfClearance attempt / 2) (scale * (scale * crossing.normalizedFloor / 2) /
    ((equation.totalDegree + 1 : Nat) : Rational))

private theorem degree_plus_one_pos (degree : Nat) : (0 : Rational) < ((degree + 1 : Nat) : Rational) :=
  Fraction.Cast.Order.natCast_pos_direct (Nat.zero_lt_succ degree)

/-- Both residual conditions use strictly positive uniform cutoffs. -/
public theorem derivativeCutoff_pos (crossing : BernsteinCrossing attempt) : 0 < crossing.derivativeCutoff := by
  let scale := clockScaleFloor crossing.pivot crossing.window
  have scalePos := clockScaleFloor_pos crossing.pivot crossing.window
    crossing.window_positive crossing.window_before_one
  have two : (0 : Rational) < 2 := by decide
  exact Basic.lt_min (Field.div_pos_direct crossing.halfClearance_pos two)
    (Field.div_pos_direct (Arithmetic.mul_pos_direct scalePos
      (Field.div_pos_direct (Arithmetic.mul_pos_direct scalePos crossing.normalizedFloor_pos) two))
      (degree_plus_one_pos equation.totalDegree))

private def maxAxis (read : Fin 3 → Rational) : Rational :=
  max (max (read 0) (read 1)) (read 2)

private theorem le_maxAxis (read : Fin 3 → Rational) : ∀ axis, read axis ≤ maxAxis read :=
  Fin.cases ((Basic.le_max_left _ _).trans (Basic.le_max_left _ _))
    (Fin.cases ((Basic.le_max_right _ _).trans (Basic.le_max_left _ _))
      (Fin.cases (Basic.le_max_right _ _) (fun empty => empty.elim0)))

/-- Half the retained original clock floor pays the actual ambient derivative at sufficiently small residuals. -/
public theorem derivative_ge (crossing : BernsteinCrossing attempt) (fiber : TetraFiber readings.label)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1)
    (small : Fraction.abs (fiber.restrict (box.tetrahedronVertices index) (spatialEval equation) time) ≤
      crossing.derivativeCutoff) :
    crossing.clockFloor / 2 ≤ fiberDerivative equation fiber (box.tetrahedronVertices index)
      (spatialCoordinate ((fiber.atTime time lower upper).position (box.tetrahedronVertices index))) := by
  let magnitude := Fraction.abs (fiber.restrict (box.tetrahedronVertices index) (spatialEval equation) time)
  let window := crossing.window
  let scale := clockScaleFloor crossing.pivot window
  let actual := secantFloor (fiberCoefficients crossing.tables crossing.rows fiber) crossing.pivot
    (ratioWindow window crossing.window_positive crossing.window_before_one)
  let degree := (equation.totalDegree : Rational)
  let bumped := (((equation.totalDegree + 1 : Nat) : Rational))
  let target := scale * crossing.normalizedFloor / 2
  have scalePos := clockScaleFloor_pos crossing.pivot window crossing.window_positive crossing.window_before_one
  have floorBound : crossing.normalizedFloor ≤ actual := crossing.normalizedFloor_le fiber
  have magnitude_nonneg : 0 ≤ magnitude := Arithmetic.abs_nonneg_direct _
  have fitsMargin : magnitude ≤ halfClearance attempt / 2 := small.trans (Basic.min_le_left _ _)
  have room := crossing.window_forward_room fiber ⟨lower, upper⟩ (Basic.le_refl _) fitsMargin
  have step := Arithmetic.add_lt_add_left_direct crossing.headroom_pos time
  rw [show time + 0 = time by ring1] at step
  have before : time < window.upper := step.trans_le room.2
  have fitsScale : magnitude ≤ scale * target / bumped := small.trans (Basic.min_le_right _ _)
  have raised := (Field.le_div_iff_pos (degree_plus_one_pos equation.totalDegree)).mp fitsScale
  have degree_le : degree ≤ bumped := Fraction.Cast.Order.natCast_le_direct (Nat.le_succ _)
  have bounded : magnitude * degree ≤ scale * target :=
    (Arithmetic.mul_le_mul_of_nonneg_left_direct degree_le magnitude_nonneg).trans raised
  have turn : magnitude / scale * degree ≤ target := by
    apply Arithmetic.le_of_mul_le_mul_right_direct (c := scale) _ scalePos
    rw [Fraction.Field.mul_comm scale target] at bounded
    calc
      (magnitude / scale * degree) * scale = (magnitude / scale * scale) * degree := by ring1
      _ = magnitude * degree := by rw [Fraction.Field.div_mul_cancel_of_ne _ _ scalePos.ne']
      _ ≤ _ := bounded
  have targetPaid : target ≤ scale * actual / 2 :=
    Field.divide_mono (Arithmetic.mul_le_mul_of_nonneg_left_direct floorBound scalePos.le) (by decide)
  have ambient :=
    RowSigned.fiberDerivative_ge_of_small crossing.signed fiber crossing.faces window
      crossing.window_positive crossing.window_before_one room.1 before
      (le_maxAxis (fun axis => (box.axis axis).magnitude)) (le_maxAxis (fun axis => (box.axis axis).width))
      (turn.trans targetPaid)
  have lowerFloor : crossing.clockFloor ≤ scale * crossing.normalizedFloor := Basic.min_le_right _ _
  exact (Field.divide_mono lowerFloor (by decide +kernel)).trans (targetPaid.trans ambient)

/-- The original ambient derivative pairs positively with every original fiber at a sufficiently small residual. -/
public theorem derivative_pos (crossing : BernsteinCrossing attempt) (fiber : TetraFiber readings.label)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1)
    (small : Fraction.abs (fiber.restrict (box.tetrahedronVertices index) (spatialEval equation) time) ≤
      crossing.derivativeCutoff) :
    0 < fiberDerivative equation fiber (box.tetrahedronVertices index)
      (spatialCoordinate ((fiber.atTime time lower upper).position (box.tetrahedronVertices index))) :=
  (Field.div_pos_direct crossing.clockFloor_pos (by decide +kernel)).trans_le
    (crossing.derivative_ge fiber time lower upper small)

/-- Construct the complete uniform certificate for the same original mixed tetrahedron and labels. -/
public def regularity (crossing : BernsteinCrossing attempt) :
    FiberRegularity equation box index readings.label :=
  ⟨crossing.clockFloor, crossing.clockFloor_pos, crossing.near,
    crossing.derivativeCutoff, crossing.derivativeCutoff_pos,
    fun fiber time lower upper small => crossing.derivative_ge fiber time lower upper small.le⟩

end Purelib.Geometry.Surfaces.Implicit.TetrahedronInspection.MixedAttempt.BernsteinCrossing
