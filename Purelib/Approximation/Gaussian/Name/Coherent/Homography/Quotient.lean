module

public import Purelib.Approximation.Gaussian.Affine.Observation
public import Purelib.Approximation.Gaussian.Name.Coherent.Homography
import Purelib.Approximation.Gaussian.Name.Coherent.Based
import Purelib.Approximation.Gaussian.Process.Coherence.Multiplication
import Purelib.Algebra.Field.ExplicitField

/-! # The affine homography and its two coherent matrix rows -/

public section

namespace Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed

open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.LinearAlgebra.Coordinates2.Matrix (GaussianMatrix)
open Purelib.Geometry.Projective.Homography.Basic (homographic denominator numerator)
open Process.Homography (DenominatorFloor)
open Process.Coherence.Basic.Coherent (productInputTarget productInputTarget_pos mul_allowances_lt_target)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Equivalence.Observation (Reading PaidPair Request)

/-- Multiplying the single-source affine output by its original denominator row recovers the numerator row.

One request on the input's retained refinement future supplies the value for
both rows and the homography. The denominator floor may start at any input
state, and the matrix may be singular.
-/
public def homographyAt_cleared (input : CoherentNamed) (base : input.name.process.State) {m : GaussianMatrix}
    (chart : DenominatorFloor input.name.process base m) :
    NamedEquivalent ((Affine.row m.d m.c input).mul (input.homographyAt base chart)).name
      (Affine.row m.b m.a input).name := by
  apply PaidPair.equivalent
  intro target positive
  apply Nonempty.intro
  let den := Affine.row m.d m.c input
  let image := input.homographyAt base chart
  let inner := productInputTarget den.name.process image.name.process target
  have hi : 0 < inner := productInputTarget_pos _ _ positive
  let imageTarget := inner / chart.coefficient
  let denTarget := Affine.readingTarget m.c input inner
  let numTarget := Affine.readingTarget m.a input target
  let common := min imageTarget (min denTarget numTarget)
  have hc : 0 < common := Fraction.Order.Basic.lt_min (Field.div_pos_direct hi chart.coefficient_pos)
    (Fraction.Order.Basic.lt_min (Affine.readingTarget_pos _ _ hi) (Affine.readingTarget_pos _ _ positive))
  let request := Request.build (input.based base) common hc
  let s := request.reading.state
  let x : Reading input := ⟨s.source, request.reading.value, request.reading.possible,
    request.reading.radius, request.reading.radius_eq⟩
  have paid : input.coherent.allowance x.state < common := request.allowance_lt
  have pair := paid.trans_le (Fraction.Order.Basic.min_le_right imageTarget (min denTarget numTarget))
  let bottom := Affine.reading m.d m.c x
  let top := Affine.reading m.b m.a x
  have bottomPaid := Affine.reading_paid m.d m.c x hi (pair.trans_le (Fraction.Order.Basic.min_le_left _ _))
  have topPaid := Affine.reading_paid m.b m.a x positive (pair.trans_le (Fraction.Order.Basic.min_le_right _ _))
  have imagePaid : image.coherent.allowance s < inner :=
    (Fraction.Field.mul_comm _ _).trans_lt ((Field.lt_div_iff_pos chart.coefficient_pos).mp
      (paid.trans_le (Fraction.Order.Basic.min_le_left _ _)))
  let z := homographic m x.value
  have hz : image.name.process.Possible s z := ⟨x.value, x.possible, rfl⟩
  let product := Reading.retain (den.mul image) (bottom.state, s) (bottom.value * z)
    ⟨bottom.value, z, bottom.possible, hz, rfl⟩
  have hden : denominator m x.value ≠ 0 := by
    intro zero
    have bound := chart.lower (s.persists request.reading.possible)
    change chart.lowerSq ≤ normSq (denominator m x.value) at bound
    rw [zero, Purelib.Data.Gaussian.Norm.Basic.normSq_zero] at bound
    exact chart.positive.not_ge bound
  have equal : product.value = top.value := by
    change bottom.value * z = top.value
    rw [Affine.reading_value, Affine.reading_value, add_comm m.d, add_comm m.b, mul_comm]
    exact Purelib.Algebra.Field.ExplicitField.div_mul_cancel _ hden
  refine ⟨product, top, ?_, topPaid, 0, ?_, positive⟩
  · exact mul_allowances_lt_target (left := den.name.process) (right := image.name.process)
      (den.coherent.allowance_nonneg _) (image.coherent.allowance_nonneg _) positive bottomPaid imagePaid
  · rw [equal, Purelib.Data.Gaussian.Basic.sub_self, Purelib.Data.Gaussian.Norm.Basic.normSq_zero]

end Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed
