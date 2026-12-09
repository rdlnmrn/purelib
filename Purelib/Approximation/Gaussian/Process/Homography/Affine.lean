module

public import Purelib.Approximation.Gaussian.Enclosure.Ball.Apart
public import Purelib.Approximation.Gaussian.Process.Based
public import Purelib.Approximation.Gaussian.Process.Observation
public import Purelib.Geometry.Projective.Line.Matrix
public import Purelib.Geometry.Projective.Homography.Norm
public import Purelib.Data.Rat.Fraction.Order.Arithmetic
public import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Gaussian.Field
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-! Affine readout of a single-source homography on an explicitly separated denominator chart. -/

namespace Purelib.Approximation.Gaussian.Process.Homography

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_nonneg)
open Purelib.Geometry.Projective.Homography.Basic (denominator homographic)
open Purelib.LinearAlgebra.Coordinates2.Matrix
open Purelib.Approximation.Gaussian.Process.Based

/-- A positive denominator quadrance floor for the original possible values at a single process state. -/
public structure DenominatorFloor (source : Gaussian.Process) (base : source.State) (matrix : GaussianMatrix) where
  /-- The squared norm lower bound in the original affine scale. -/
  lowerSq : Rational
  /-- The lower bound excludes the affine pole. -/
  positive : 0 < lowerSq
  /-- Every original possibility meets the same floor. -/
  lower : ∀ {z}, source.Possible base z → lowerSq ≤ normSq (denominator matrix z)

constructive_injectivity DenominatorFloor

namespace DenominatorFloor

variable {source : Gaussian.Process} {base : source.State} {matrix : GaussianMatrix}

open Purelib.Geometry.Projective

/-- Enter an inverse matrix's affine chart using a whole-ball certificate already held at the original state.

The scale contributes its exact squared norm to the denominator floor. The input retains the same base state. -/
@[expose] public def ofApartInversion (source : Gaussian.Process) (base : source.State)
    (scale : Data.Gaussian.Basic.Canonical) (nonzero : scale ≠ 0) (apart : Enclosure.Ball.Apart (source.ball base)) :
    DenominatorFloor source base (Line.Matrix.invert scale) where
  lowerSq := normSq scale * apart.lowerSq
  positive := Arithmetic.mul_pos_direct (Data.Gaussian.Norm.Basic.normSq_pos nonzero) apart.positive
  lower := by
    intro z hz
    change normSq scale * apart.lowerSq ≤ normSq (scale * z + 0)
    rw [Data.Gaussian.Basic.add_zero, Data.Gaussian.Norm.Basic.normSq_mul]
    exact Arithmetic.mul_le_mul_of_nonneg_left_direct (apart.lower (source.possible_inside hz)) (normSq_nonneg _)

/-- Squared-distance sensitivity on the supplied affine chart. -/
@[expose] public def sensitivity (chart : DenominatorFloor source base matrix) : Rational :=
  Geometry.Projective.Homography.affineSensitivity matrix chart.lowerSq

/-- The determinant sensitivity is nonnegative, including for a constant homography. -/
public theorem sensitivity_nonneg (chart : DenominatorFloor source base matrix) : 0 ≤ chart.sensitivity :=
  Field.div_nonneg_direct (normSq_nonneg _) (Arithmetic.mul_nonneg_direct chart.positive.le chart.positive.le)

/-- A positive request coefficient pays the source ball's four-radius pairwise spread. -/
@[expose] public def coefficient (chart : DenominatorFloor source base matrix) : Rational :=
  Geometry.Projective.Homography.affineBallCoefficient matrix chart.lowerSq

/-- Even a constant affine transformation accepts all positive refinement targets. -/
public theorem coefficient_pos (chart : DenominatorFloor source base matrix) : 0 < chart.coefficient :=
  Arithmetic.add_pos_of_nonneg_of_pos_direct
    (Arithmetic.mul_nonneg_direct (by decide) chart.sensitivity_nonneg) (by decide)

/-- Two source candidates at any retained future state have homographic readings in one paid squared radius. -/
public theorem possible_spread (chart : DenominatorFloor source base matrix) (s : BasedState source base)
    {x y : Data.Gaussian.Basic.Canonical} (hx : source.Possible s.source x) (hy : source.Possible s.source y) :
    normSq (homographic matrix x - homographic matrix y) ≤ chart.coefficient * (source.ball s.source).radiusSq := by
  have image := Geometry.Projective.Homography.normSq_homographic_sub_le matrix x y chart.positive chart.positive
    (chart.lower (s.persists hx)) (chart.lower (s.persists hy))
  have pair := (source.observation s.source).pairwise hx hy
  calc
    _ ≤ chart.sensitivity * (4 * (source.ball s.source).radiusSq) :=
      image.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct pair chart.sensitivity_nonneg)
    _ = (4 * chart.sensitivity) * (source.ball s.source).radiusSq := by ring1
    _ ≤ _ := Arithmetic.mul_le_mul_of_nonneg_right_direct
      (le_add_of_nonneg_right (by decide : (0 : Rational) ≤ 1)) (source.ball s.source).radiusSq_nonneg

/-- Evaluate the matrix on one source state, using a supplied uniform bound on the images of base candidates. -/
@[expose] public def affineWithBound (chart : DenominatorFloor source base matrix) (bound : Rational)
    (nonnegative : 0 ≤ bound)
    (bounded : ∀ {z}, source.Possible base z → normSq (homographic matrix z) ≤ bound) : Gaussian.Process where
  State := BasedState source base
  ball s := ⟨homographic matrix (source.witness s.source).val, chart.coefficient * (source.ball s.source).radiusSq,
    Arithmetic.mul_nonneg_direct chart.coefficient_pos.le (source.ball s.source).radiusSq_nonneg⟩
  Possible s z := ∃ x, source.Possible s.source x ∧ z = homographic matrix x
  witness s := ⟨homographic matrix (source.witness s.source).val, _, (source.witness s.source).property, rfl⟩
  refine s target positive := (based source base).refine s (target / chart.coefficient)
    (Field.div_pos_direct positive chart.coefficient_pos)
  centerBound := bound
  laws := {
    possible_inside := by
      rintro s _ ⟨x, hx, rfl⟩
      exact chart.possible_spread s hx (source.witness s.source).property
    refine_persists := by
      rintro s target positive _ ⟨x, hx, rfl⟩
      exact ⟨x, source.refine_persists s.source _ _ hx, rfl⟩
    accurate := by
      intro s target positive
      have h := (Field.lt_div_iff_pos chart.coefficient_pos).mp
        (source.accurate s.source (target / chart.coefficient) (Field.div_pos_direct positive chart.coefficient_pos))
      exact (Rat.Fraction.Field.mul_comm _ _).trans_lt h
    centerBound_nonneg := nonnegative
    center_bounded := fun s => bounded (s.persists (source.witness s.source).property) }

/-- Uniform squared-norm bound on all images of the retained base candidates. -/
public theorem affine_bounded (chart : DenominatorFloor source base matrix)
    {z : Data.Gaussian.Basic.Canonical} (hz : source.Possible base z) :
    normSq (homographic matrix z) ≤
      2 * (normSq (homographic matrix (source.witness base).val) + chart.coefficient * (source.ball base).radiusSq) :=
  Data.Gaussian.Norm.Bounds.value_normSq_le_of_offset
    (chart.possible_spread (BasedState.initial source base) hz (source.witness base).property)

/-- Bound the image using the original base witness and one enclosing ball. -/
@[expose] public def affine (chart : DenominatorFloor source base matrix) : Gaussian.Process :=
  chart.affineWithBound (2 * (normSq (homographic matrix (source.witness base).val) +
    chart.coefficient * (source.ball base).radiusSq))
    (Arithmetic.mul_nonneg_direct (by decide) (add_nonneg (normSq_nonneg _)
      (Arithmetic.mul_nonneg_direct chart.coefficient_pos.le (source.ball base).radiusSq_nonneg)))
    chart.affine_bounded

/-- Lift the cached source witness and ball together through the same affine refinement. -/
@[expose] public def observe (chart : DenominatorFloor source base matrix) (bound : Rational)
    (nonnegative : 0 ≤ bound)
    (bounded : ∀ {z}, source.Possible base z → normSq (homographic matrix z) ≤ bound)
    (state : BasedState source base) (original : Process.Observation source state.source) :
    Process.Observation (chart.affineWithBound bound nonnegative bounded) state := by
  let image := homographic matrix original.witness.val
  let ball : Enclosure.Ball := ⟨image, chart.coefficient * original.ball.radiusSq,
    Arithmetic.mul_nonneg_direct chart.coefficient_pos.le original.ball.radiusSq_nonneg⟩
  exact Process.Observation.ofReadings _ _ ball
    (by dsimp only [ball, image]; rw [original.ballEq, original.witnessEq]; rfl)
    ⟨image, _, original.witness.property, rfl⟩
    (by apply Subtype.ext; exact congrArg (fun w => homographic matrix (Subtype.val w)) original.witnessEq)

section

variable {scale : Data.Gaussian.Basic.Canonical}
variable (chart : DenominatorFloor source base (Line.Matrix.invert scale))

/-- The single inversion matrix reads the inverse of the scaled source in its affine chart. -/
public theorem invert_value (scale z : Data.Gaussian.Basic.Canonical) :
    homographic (Line.Matrix.invert scale) z = (scale * z)⁻¹ := by
  change (0 * z + 1) * (scale * z + 0)⁻¹ = _
  rw [Data.Gaussian.Basic.zero_mul, Data.Gaussian.Basic.zero_add,
    Data.Gaussian.Basic.add_zero, Data.Gaussian.Basic.one_mul]

/-- The affine reciprocal has squared norm at most the inverse of its retained denominator floor. -/
public theorem inverse_bounded {z : Data.Gaussian.Basic.Canonical} (hz : source.Possible base z) :
    normSq (homographic (Line.Matrix.invert scale) z) ≤ chart.lowerSq⁻¹ := by
  have lower := chart.lower hz
  change chart.lowerSq ≤ normSq (scale * z + 0) at lower
  rw [Data.Gaussian.Basic.add_zero] at lower
  have positive := chart.positive.trans_le lower
  have nonzero : scale * z ≠ 0 := fun zero => positive.ne' (zero ▸ Data.Gaussian.Norm.Basic.normSq_zero)
  rw [invert_value, Data.Gaussian.Field.inv_eq, Data.Gaussian.Field.normSq_inv _ nonzero]
  exact Field.inv_le_inv_of_pos_direct chart.positive lower

/-- Evaluate inversion with an upper bound computed solely from the paid denominator floor. -/
@[expose] public def inverseAffine : Gaussian.Process :=
  chart.affineWithBound chart.lowerSq⁻¹ (Field.inv_pos_direct chart.positive).le chart.inverse_bounded

/-- Use the retained source observation for both the affine inverse ball and its witness. -/
@[expose] public def observeInverse (state : BasedState source base)
    (original : Process.Observation source state.source) :
    Process.Observation chart.inverseAffine state :=
  chart.observe _ (Field.inv_pos_direct chart.positive).le chart.inverse_bounded state original

end

end DenominatorFloor

end Purelib.Approximation.Gaussian.Process.Homography
