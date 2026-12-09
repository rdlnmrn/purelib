module

public import Purelib.Approximation.Gaussian.Process.Coherence.Basic
public import Purelib.Approximation.Gaussian.Process.Homography.Affine
import Purelib.Geometry.Projective.Homography.Norm
import Purelib.Tactic.Ring

/-! Coherence of a homography computed on one retained Gaussian process state. -/

namespace Purelib.Approximation.Gaussian.Process.Homography.DenominatorFloor

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.LinearAlgebra.Coordinates2.Matrix
open Purelib.Approximation.Gaussian.Process.Coherence.Basic

/-- A coherent input gives a coherent affine homographic process with the original state's scaled allowance.

Each comparison applies the matrix determinant bound directly to its two possible source values. The accuracy
threshold accounts for the single input refinement performed by the affine chart. -/
@[expose] public def coherent {source : Gaussian.Process} {base : source.State} {matrix : GaussianMatrix}
    (chart : DenominatorFloor source base matrix) (input : Coherent source) : Coherent chart.affine where
  allowance s := chart.coefficient * input.allowance s.source
  allowance_nonneg s := Arithmetic.mul_nonneg_direct chart.coefficient_pos.le (input.allowance_nonneg s.source)
  ball_radius_le s :=
    Arithmetic.mul_le_mul_of_nonneg_left_direct (input.ball_radius_le s.source) chart.coefficient_pos.le
  possible_close := by
    rintro s t _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    have image := Geometry.Projective.Homography.normSq_homographic_sub_le matrix x y chart.positive chart.positive
      (chart.lower (s.persists hx)) (chart.lower (t.persists hy))
    have movement := input.possible_close hx hy
    let a := input.allowance s.source + input.allowance t.source
    have ha : 0 ≤ a := add_nonneg (input.allowance_nonneg _) (input.allowance_nonneg _)
    have hk : chart.sensitivity ≤ chart.coefficient := by
      calc
        _ = 1 * chart.sensitivity := (one_mul _).symm
        _ ≤ 4 * chart.sensitivity := Arithmetic.mul_le_mul_of_nonneg_right_direct (by decide) chart.sensitivity_nonneg
        _ ≤ _ := le_add_of_nonneg_right (by decide : (0 : Rational) ≤ 1)
    calc
      _ ≤ chart.sensitivity * (4 * a) :=
        image.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct movement chart.sensitivity_nonneg)
      _ ≤ chart.coefficient * (4 * a) :=
        Arithmetic.mul_le_mul_of_nonneg_right_direct hk (Arithmetic.mul_nonneg_direct (by decide) ha)
      _ = _ := by dsimp only [a]; ring1
  accuracyRequest target := input.accuracyRequest (target / chart.coefficient) * chart.coefficient
  accuracyRequest_pos h := Arithmetic.mul_pos_direct
    (input.accuracyRequest_pos (Field.div_pos_direct h chart.coefficient_pos)) chart.coefficient_pos
  refine_accurate := by
    intro s target positive request requested small
    have threshold := (Field.div_lt_iff_pos chart.coefficient_pos).2 small
    have h := input.refine_accurate s.source (target / chart.coefficient)
      (Field.div_pos_direct positive chart.coefficient_pos) (request / chart.coefficient)
      (Field.div_pos_direct requested chart.coefficient_pos) threshold
    exact (Rat.Fraction.Field.mul_comm _ _).trans_lt ((Field.lt_div_iff_pos chart.coefficient_pos).mp h)

end Purelib.Approximation.Gaussian.Process.Homography.DenominatorFloor
