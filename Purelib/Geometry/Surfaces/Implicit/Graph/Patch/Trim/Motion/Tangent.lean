module

public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Motion
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Interval.Arithmetic.Width
import Purelib.Tactic.Ring

/-! # Secant errors against the original two-equation trim tangent -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.Patch

open Purelib.Data.Rat
open Bounds.Abs (abs_add_le_direct abs_mul_direct abs_neg_direct)
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Purelib.Geometry.Space (Box)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Trim (clockAxis clockCoordinate solvingAxis Differential)

variable {equation trim : Sparse Rational 3} {box : Box} {normal : Fin 3}
  {surface : DerivativeRanges equation box} {clip : DerivativeRanges trim box}
  {surfaceJet : PolynomialJet surface} {clipJet : PolynomialJet clip}
  {start finish : Fin 3 → Rational} {clock : Bool}

/-- The derivative of the trim after eliminating the dependent graph coordinate. -/
private def correctedPartial (equation trim : Sparse Rational 3) (normal axis : Fin 3)
    (point : Fin 3 → Rational) : Rational :=
  let f := fun axis => (equation.coordinateDerivative axis).eval point
  let g := fun axis => (trim.coordinateDerivative axis).eval point
  (g axis * f normal - f axis * g normal) / f normal

/-- The actual tangent annihilates the two original graph-corrected trim derivatives. -/
private theorem corrected_tangent (patch : Patch equation box normal) (startInside : box.Contains start)
    (motion : Differential (PolynomialJet.gradient surface normal start) (PolynomialJet.gradient clip normal start)
      (surfaceJet.hessian normal start) (clipJet.hessian normal start) clock) :
    correctedPartial equation trim normal (clockAxis normal clock) start +
      clockCoordinate (!clock) motion.velocity *
        correctedPartial equation trim normal (solvingAxis normal clock) start = 0 := by
  let f := fun axis => (equation.coordinateDerivative axis).eval start
  let g := fun axis => (trim.coordinateDerivative axis).eval start
  let v := motion.velocity
  let axes := graphAxes normal
  have regular : f normal ≠ 0 :=
    patch.orientation.ne_zero ((patch.tests.secants normal).derivative_contains startInside)
  have first : f axes.t * v.t + f axes.r * v.r + f normal * v.s = 0 := by
    have law : (PolynomialJet.gradient surface normal start).dot v = 0 := motion.first_tangent
    rw [PolynomialJet.gradient_original] at law
    exact law
  have last : g axes.t * v.t + g axes.r * v.r + g normal * v.s = 0 := by
    have law : (PolynomialJet.gradient clip normal start).dot v = 0 := motion.last_tangent
    rw [PolynomialJet.gradient_original] at law
    exact law
  have cleared : (g axes.t * f normal - f axes.t * g normal) * v.t +
      (g axes.r * f normal - f axes.r * g normal) * v.r = 0 := by
    calc
      _ = (g axes.t * v.t + g axes.r * v.r + g normal * v.s) * f normal -
        (f axes.t * v.t + f axes.r * v.r + f normal * v.s) * g normal := by ring1
      _ = _ := by rw [first, last]; ring1
  change (g (clockAxis normal clock) * f normal - f (clockAxis normal clock) * g normal) / f normal +
    clockCoordinate (!clock) v * ((g (solvingAxis normal clock) * f normal -
      f (solvingAxis normal clock) * g normal) / f normal) = 0
  have cancel (x : Rational) : (x / f normal) * f normal = x :=
    Fraction.Field.div_mul_cancel_of_ne x _ regular
  apply Fraction.Field.mul_right_cancel_of_ne regular
  rw [show ∀ a b c d : Rational, (a + b * c) * d = a * d + b * (c * d) by intro a b c d; ring1,
    cancel, cancel, Fraction.Field.zero_mul_direct]
  have clockUnit := motion.velocity_clock
  cases clock
  · change v.r = 1 at clockUnit
    rw [clockUnit] at cleared
    exact (show (g axes.r * f normal - f axes.r * g normal) +
        v.t * (g axes.t * f normal - f axes.t * g normal) = _ by
      calc
        _ = (g axes.t * f normal - f axes.t * g normal) * v.t +
            (g axes.r * f normal - f axes.r * g normal) * 1 := by ring1
        _ = 0 := cleared)
  · change v.t = 1 at clockUnit
    rw [clockUnit] at cleared
    exact (show (g axes.t * f normal - f axes.t * g normal) +
        v.r * (g axes.r * f normal - f axes.r * g normal) = _ by
      calc
        _ = (g axes.t * f normal - f axes.t * g normal) * 1 +
            (g axes.r * f normal - f axes.r * g normal) * v.r := by ring1
        _ = 0 := cleared)

/-- The original trim secant differs from its original clock tangent by retained slope and level widths.

The exact graph-corrected coordinate secants and the differentiated
values lie in the same rational slope ranges. Both original level
residuals are paid explicitly, so either endpoint can be a retained
finite bracket reading.
-/
public theorem abs_trim_solve_tangent_defect_le (patch : Patch equation box normal) (ranges : SecantRanges trim box)
    (signed : StrictSign (patch.trimSlopeRange ranges (solvingAxis normal clock)))
    (startInside : box.Contains start) (finishInside : box.Contains finish)
    (motion : Differential (PolynomialJet.gradient surface normal start) (PolynomialJet.gradient clip normal start)
      (surfaceJet.hessian normal start) (clipJet.hessian normal start) clock) :
    let along := clockAxis normal clock
    let solve := solvingAxis normal clock
    let tangent := clockCoordinate (!clock) motion.velocity
    Fraction.abs (finish solve - start solve - (finish along - start along) * tangent) ≤
      (Fraction.abs (trim.eval finish - trim.eval start) +
        Fraction.abs (equation.eval finish - equation.eval start) * (patch.trimResidualRange ranges).magnitude +
        Fraction.abs (finish along - start along) * ((patch.trimSlopeRange ranges along).width +
          Fraction.abs tangent * (patch.trimSlopeRange ranges solve).width)) / signed.margin := by
  let along := clockAxis normal clock
  let solve := solvingAxis normal clock
  let v := clockCoordinate (!clock) motion.velocity
  let dx := finish along - start along
  let dy := finish solve - start solve
  let df := equation.eval finish - equation.eval start
  let dg := trim.eval finish - trim.eval start
  let da := correctedPartial equation trim normal along start
  let db := correctedPartial equation trim normal solve start
  have daIn : (patch.trimSlopeRange ranges along).Contains da :=
    patch.trimSlopeRange_contains_derivative ranges along startInside
  have dbIn : (patch.trimSlopeRange ranges solve).Contains db :=
    patch.trimSlopeRange_contains_derivative ranges solve startInside
  have tangent : da + v * db = 0 := corrected_tangent patch startInside motion
  obtain ⟨a, b, c, aIn, bIn, cIn, secant⟩ := patch.trim_clock_factors ranges clock startInside finishInside
  change dg = dx * a + dy * b + df * c at secant
  have isolate : (dy - dx * v) * b = dg + -(df * c) + -(dx * ((a - da) + v * (b - db))) := by
    rw [secant]
    calc
      _ = dx * a + dy * b + df * c + -(df * c) + -(dx * ((a - da) + v * (b - db))) -
          dx * (da + v * db) := by ring1
      _ = _ := by rw [tangent]; ring1
  have deltaPay : Fraction.abs ((a - da) + v * (b - db)) ≤ (patch.trimSlopeRange ranges along).width +
      Fraction.abs v * (patch.trimSlopeRange ranges solve).width := by
    apply (abs_add_le_direct _ _).trans
    rw [abs_mul_direct]
    exact Arithmetic.add_le_add_direct (Bounds.abs_sub_le_width aIn daIn)
      (Arithmetic.mul_le_mul_of_nonneg_left_direct (Bounds.abs_sub_le_width bIn dbIn)
        (Arithmetic.abs_nonneg_direct v))
  dsimp only
  apply (Field.le_div_iff_pos signed.margin_pos).2
  calc
    _ ≤ Fraction.abs ((dy - dx * v) * b) := by
      rw [abs_mul_direct]
      exact Arithmetic.mul_le_mul_of_nonneg_left_direct (signed.margin_le_abs bIn) (Arithmetic.abs_nonneg_direct _)
    _ ≤ Fraction.abs dg + Fraction.abs (df * c) + Fraction.abs (dx * ((a - da) + v * (b - db))) := by
      rw [isolate]
      have split := (abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct
        (abs_add_le_direct dg (-(df * c))) (Basic.le_refl (Fraction.abs (-(dx * ((a - da) + v * (b - db)))))))
      rw [abs_neg_direct, abs_neg_direct] at split
      exact split
    _ ≤ _ := by
      rw [abs_mul_direct, abs_mul_direct]
      exact Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct le_rfl
        (Arithmetic.mul_le_mul_of_nonneg_left_direct (Bounds.abs_le_magnitude cIn) (Arithmetic.abs_nonneg_direct df)))
        (Arithmetic.mul_le_mul_of_nonneg_left_direct deltaPay (Arithmetic.abs_nonneg_direct dx))

end Purelib.Geometry.Surfaces.Implicit.Graph.Patch
