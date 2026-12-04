module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Lift.BernsteinSpatialTangentNormal
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Tactic.Ring

/-!
# The actual Gram determinant discrepancy on a contracted implicit face

Each normal is the cross product of the actual chart's two tangents.
The existing first-order normal rate therefore pays the normalized
determinant gap, with an exact fourth power of the chart width
for the unnormalized determinant.
-/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.BernsteinFace.Subtriangle

open Purelib.Data.Fin (divNat)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs (abs_add_le_direct abs_mul_direct abs_of_nonnegative)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Space
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open FaceLift (ConvexWeights)

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {face : Fin prepared.flat.faceCount} {weights : Fin 3 → Rational}
  {seed : FaceLift prepared face weights} {anchor reference : ConvexWeights} {depth clockDepth queryDepth : Nat}

/-- The actual squared normal gap is paid by the coordinate gaps times their original magnitudes. -/
private theorem quadrance_gap_le (source target : Vector3 Rational) (rate : Fin 3 → Rational)
    (width : Rational)
    (paid : ∀ axis, Fraction.abs (spatialCoordinate source axis - spatialCoordinate target axis) ≤ rate axis * width) :
    Fraction.abs (source.quadrance - target.quadrance) ≤
      ((Fraction.abs (source.t + target.t) * rate 0 + Fraction.abs (source.r + target.r) * rate 1) +
        Fraction.abs (source.s + target.s) * rate 2) * width := by
  let a (axis : Fin 3) := spatialCoordinate source axis
  let b (axis : Fin 3) := spatialCoordinate target axis
  let weight (axis : Fin 3) := Fraction.abs (a axis + b axis)
  have coordinate (axis : Fin 3) :
      Fraction.abs (a axis ^ 2 - b axis ^ 2) ≤ weight axis * (rate axis * width) := by
    rw [show a axis ^ 2 - b axis ^ 2 = (a axis + b axis) * (a axis - b axis) by ring1, abs_mul_direct]
    exact Arithmetic.mul_le_mul_of_nonneg_left_direct (paid axis) (Arithmetic.abs_nonneg_direct _)
  have split : source.quadrance - target.quadrance =
      (a 0 ^ 2 - b 0 ^ 2) + (a 1 ^ 2 - b 1 ^ 2) + (a 2 ^ 2 - b 2 ^ 2) := by
    dsimp only [Vector3.quadrance, Vector3.dot]
    change source.t * source.t + source.r * source.r + source.s * source.s -
      (target.t * target.t + target.r * target.r + target.s * target.s) =
      source.t ^ 2 - target.t ^ 2 + (source.r ^ 2 - target.r ^ 2) + (source.s ^ 2 - target.s ^ 2)
    ring1
  rw [split]
  refine (abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct ((abs_add_le_direct _ _).trans
    (Arithmetic.add_le_add_direct (coordinate 0) (coordinate 1))) (coordinate 2)) |>.trans_eq ?_
  dsimp only [weight, a, b]
  change Fraction.abs (source.t + target.t) * (rate 0 * width) +
    Fraction.abs (source.r + target.r) * (rate 1 * width) +
      Fraction.abs (source.s + target.s) * (rate 2 * width) = _
  ring1

/-- The measured Gram determinant gap decays at fifth order for the actual contracted chart.

Four width factors transport the parent determinant into the child's
parameter units. The remaining factor is the already retained normal
rate at the same finite original implicit point.
-/
public theorem determinant_gap_le_halfPower (saved : Subtriangle seed anchor depth clockDepth)
    (query : (seed.withWeights (subtriangleWeights anchor depth reference)).CrossingSample queryDepth)
    (derivatives : DerivativeRanges equation (input.partition.leaves.get (divNat seed.cell)))
    (sufficient : (seed.withWeights (subtriangleWeights anchor depth reference)).interiorDepth ≤ queryDepth)
    (nodesDeep : depth + depth ≤ clockDepth) (queryDeep : depth + depth ≤ queryDepth) :
    let point : Point Rational := ⟨parameter reference 0, parameter reference 1⟩
    let lift := seed.withWeights (subtriangleWeights anchor depth reference)
    let time := query.bracket.interval.lower
    let gradient := PolynomialJet.gradient derivatives 2 query.point
    let original := (Transversal.gram gradient lift.clockDirection
      (lift.chartTangent 0 time) (lift.chartTangent 1 time)).determinant
    let width := (1 / 2 : Rational) ^ depth
    let first := originalTangent query derivatives 0
    let last := originalTangent query derivatives 1
    let target := first.cross last
    let source := saved.parentNormal reference
    let rate := normalRate seed first last
    Fraction.abs ((saved.controls.metric.formAt point).determinant - (width ^ 2) ^ 2 * original) ≤
      ((Fraction.abs (source.t + target.t) * rate 0 + Fraction.abs (source.r + target.r) * rate 1) +
        Fraction.abs (source.s + target.s) * rate 2) * width ^ 5 := by
  dsimp only
  let point : Point Rational := ⟨parameter reference 0, parameter reference 1⟩
  let lift := seed.withWeights (subtriangleWeights anchor depth reference)
  let time := query.bracket.interval.lower
  let gradient := PolynomialJet.gradient derivatives 2 query.point
  let width := (1 / 2 : Rational) ^ depth
  let first := originalTangent query derivatives 0
  let last := originalTangent query derivatives 1
  let source := saved.parentNormal reference
  let target := first.cross last
  let original := (Transversal.gram gradient lift.clockDirection
    (lift.chartTangent 0 time) (lift.chartTangent 1 time)).determinant
  let chartDet := (saved.controls.metric.formAt point).determinant
  have targetDet : original = target.quadrance := by
    unfold original target first last
    rw [Transversal.gram_eq, Face.Chart.gram_determinant, originalTangent_eq, originalTangent_eq]
  have nonzero := (Arithmetic.pow_pos_direct (by decide +kernel : (0 : Rational) < 1 / 2) depth).ne'
  have scale : width ^ 4 * (width⁻¹ ^ 2) ^ 2 = 1 := by
    calc
      _ = (width * width⁻¹) ^ 4 := by ring1
      _ = _ := by rw [Fraction.Field.mul_inv_cancel _ nonzero]; decide +kernel
  have sourceDet : chartDet = width ^ 4 * source.quadrance := by
    have readback := saved.parentNormal_scaled reference
    change source = ((saved.controls.tangent 0 point).cross (saved.controls.tangent 1 point)).scale
      (width⁻¹ ^ 2) at readback
    rw [readback, Vector3.quadrance_scale, ← saved.controls.metric_determinant point,
      ← mul_assoc, scale, one_mul]
  change Fraction.abs (chartDet - (width ^ 2) ^ 2 * original) ≤ _
  rw [sourceDet, targetDet, show width ^ 4 * source.quadrance - (width ^ 2) ^ 2 * target.quadrance =
    width ^ 4 * (source.quadrance - target.quadrance) by ring1, abs_mul_direct,
    abs_of_nonnegative (Arithmetic.pow_nonneg_direct (Arithmetic.pow_nonneg_direct (by decide +kernel) depth) 4)]
  have paid := quadrance_gap_le source target (normalRate seed first last) width
    (saved.parentNormal_gap_le_halfPower query derivatives sufficient nodesDeep queryDeep reference)
  exact (Arithmetic.mul_le_mul_of_nonneg_left_direct paid
    (Arithmetic.pow_nonneg_direct (Arithmetic.pow_nonneg_direct (by decide +kernel) depth) 4)).trans_eq (by ring1)

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.BernsteinFace.Subtriangle
