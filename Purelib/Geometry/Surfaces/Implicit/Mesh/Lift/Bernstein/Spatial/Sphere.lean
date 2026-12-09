module

public import Purelib.Geometry.Surfaces.Bernstein.Metric
public import Purelib.Data.Rat.Fraction.Order.Basic
public import Purelib.Geometry.Surfaces.Implicit.Local
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Lift.Bernstein.Spatial
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Lift
import Purelib.Geometry.Surfaces.Implicit.Mesh.Lift.BernsteinSpatialTangentAcceleration
public import Purelib.Geometry.Space.Sphere.Implicit
import Purelib.Geometry.Surfaces.Bernstein.Metric.Sphere
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-!
# The sphere second-form rate on the original retained Bernstein sides

The six node observations still belong to their original implicit
fibers. Cubic node clock precision and the actual first-order tangent
comparison pay the normalized midpoint sphere defect on each side of
the contracted triangle.
-/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.BernsteinFace.Subtriangle

open Purelib.Geometry.Surfaces.Bernstein
open Purelib.Data.Fin (divNat)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs (abs_mul_direct abs_of_nonnegative)
open Purelib.Geometry.Space
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Topology.Surface.Triangulation (Corner)
open FaceLift (ConvexWeights)
open FaceLift.CrossingSample (reweightTangentRate)

variable {box : Box} {input : SectionInput box} {prepared : Prepared input Sphere.equation}
  {face : Fin prepared.flat.faceCount} {weights : Fin 3 → Rational}
  {seed : FaceLift prepared face weights} {anchor reference : ConvexWeights} {depth clockDepth queryDepth : Nat}

/-- The squared original first-order coefficients of the three actual ambient coordinates. -/
public def sagittaRateSq (seed : FaceLift prepared face weights) : Rational :=
  (12 * reweightTangentRate seed 0) ^ 2 + (12 * reweightTangentRate seed 1) ^ 2 +
    (12 * reweightTangentRate seed 2) ^ 2

/-- Each retained node's squared-radius residual is its actual original bracket residual. -/
private theorem sphereResidual_eq {lifted : FaceLift prepared face weights}
    (sample : lifted.CrossingSample depth) :
    sample.bracket.lowerValue = (⟨sample.point 0, sample.point 1, sample.point 2⟩ : Vector3 Rational).quadrance - 1 :=
  sample.value_eq.trans (Sphere.equation_eval sample.point)

/-- The same midpoint geometry makes the sagitta square shrink at fourth order on an original side. -/
private theorem sagitta_quadrance_le (saved : Subtriangle seed anchor depth clockDepth)
    (query : (seed.withWeights (subtriangleWeights anchor depth reference)).CrossingSample queryDepth)
    (derivatives : DerivativeRanges Sphere.equation (input.partition.leaves.get (divNat seed.cell)))
    (sufficient : (seed.withWeights (subtriangleWeights anchor depth reference)).interiorDepth ≤ queryDepth)
    (nodesDeep : depth + depth ≤ clockDepth) (queryDeep : depth + depth ≤ queryDepth)
    (side : Fin 3) :
    let first := saved.controls.vertices.get side
    let last := saved.controls.vertices.get (Corner.nextPosition side)
    let node := saved.midpoints.get side
    let middle : Vector3 Rational := ⟨node.point 0, node.point 1, node.point 2⟩
    (Triangle.Quadratic.sagitta first middle last).quadrance ≤
      sagittaRateSq seed * ((1 / 2 : Rational) ^ depth) ^ 4 := by
  let width := (1 / 2 : Rational) ^ depth
  let rate (axis : Fin 3) := 12 * reweightTangentRate seed axis
  let acceleration := saved.controls.accelerationOnEdge side
  let point := saved.midpoints.get side
  let middle : Vector3 Rational := ⟨point.point 0, point.point 1, point.point 2⟩
  let sagitta := Triangle.Quadratic.sagitta (saved.controls.vertices.get side) middle
    (saved.controls.vertices.get (Corner.nextPosition side))
  have square (axis : Fin 3) :
      (spatialCoordinate acceleration axis) ^ 2 ≤ (4 * rate axis * width ^ 2) ^ 2 := by
    have paid := saved.edgeAcceleration_abs_le query derivatives sufficient nodesDeep queryDeep side axis
    have exactBound := Arithmetic.pow_le_pow_direct (Arithmetic.abs_nonneg_direct _) paid 2
    rw [Bounds.Abs.abs_sq_direct] at exactBound
    exact exactBound
  have quadrance : acceleration.quadrance ≤
      (4 * rate 0 * width ^ 2) ^ 2 + (4 * rate 1 * width ^ 2) ^ 2 + (4 * rate 2 * width ^ 2) ^ 2 := by
    have paid := Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct (square 0) (square 1)) (square 2)
    dsimp only [Vector3.quadrance, Vector3.dot]
    rw [← pow_two acceleration.t, ← pow_two acceleration.r, ← pow_two acceleration.s]
    exact paid
  have original : acceleration.quadrance = 16 * sagitta.quadrance :=
    saved.controls.midpoint_acceleration_quadrance side middle (saved.side_eq side)
  rw [original] at quadrance
  change sagitta.quadrance ≤ sagittaRateSq seed * width ^ 4
  apply Arithmetic.le_of_mul_le_mul_right_direct _ (by decide +kernel : (0 : Rational) < 16)
  exact (mul_comm sagitta.quadrance 16).le.trans
    (quadrance.trans_eq (by unfold sagittaRateSq rate; ring1))

/-- The normalized second-form defect of each actual sphere side tends to zero at the parent spatial rate.

Each radius residual reads the original node clock at cubic precision.
The remaining squared sagitta uses the same actual first-order tangent
estimate and therefore contributes one higher power of the contraction width.
-/
public theorem midpoint_sphereDefect_le_halfPower (saved : Subtriangle seed anchor depth clockDepth)
    (query : (seed.withWeights (subtriangleWeights anchor depth reference)).CrossingSample queryDepth)
    (derivatives : DerivativeRanges Sphere.equation (input.partition.leaves.get (divNat seed.cell)))
    (sufficient : (seed.withWeights (subtriangleWeights anchor depth reference)).interiorDepth ≤ queryDepth)
    (nodesDeep : depth + depth ≤ clockDepth) (nodesCubic : depth + depth + depth ≤ clockDepth)
    (queryDeep : depth + depth ≤ queryDepth) (side : Fin 3) :
    let node := saved.midpoints.get side
    let middle : Vector3 Rational := ⟨node.point 0, node.point 1, node.point 2⟩
    let width := (1 / 2 : Rational) ^ depth
    Fraction.abs ((middle.dot (saved.controls.accelerationOnEdge side) +
      (saved.controls.velocityOnEdge side (1 / 2)).quadrance) / width ^ 2) ≤
      (8 * seed.attempt.slope.magnitude) * width + sagittaRateSq seed * width ^ 2 := by
  let width := (1 / 2 : Rational) ^ depth
  let first := saved.controls.vertices.get side
  let last := saved.controls.vertices.get (Corner.nextPosition side)
  let node := saved.midpoints.get side
  let middle : Vector3 Rational := ⟨node.point 0, node.point 1, node.point 2⟩
  let residual := fun point : Vector3 Rational => Fraction.abs (point.quadrance - 1)
  let slope := seed.attempt.slope.magnitude
  let focus := middle.dot (saved.controls.accelerationOnEdge side) +
    (saved.controls.velocityOnEdge side (1 / 2)).quadrance
  have scale : (1 / 2 : Rational) ^ (depth + depth + depth) = width ^ 3 := by
    rw [pow_add, pow_add]
    ring1
  have firstBound : residual first ≤ slope * width ^ 3 := by
    unfold residual first
    rw [saved.vertex_eq side, ← sphereResidual_eq]
    rw [← scale]
    exact (saved.vertices.get side).residual_abs_le_halfPower _ nodesCubic
  have lastBound : residual last ≤ slope * width ^ 3 := by
    unfold residual last
    rw [saved.vertex_eq, ← sphereResidual_eq]
    rw [← scale]
    exact (saved.vertices.get (Corner.nextPosition side)).residual_abs_le_halfPower _ nodesCubic
  have middleBound : residual middle ≤ slope * width ^ 3 := by
    unfold residual middle
    rw [← sphereResidual_eq]
    rw [← scale]
    exact node.residual_abs_le_halfPower _ nodesCubic
  have saw := saved.sagitta_quadrance_le query derivatives sufficient nodesDeep queryDeep side
  have raw := saved.controls.midpoint_sphereDefect_abs_le side ⟨0, 0, 0⟩ middle 1 (saved.side_eq side)
  dsimp only at raw saw
  have removeZero (point : Vector3 Rational) : point.sub ⟨0, 0, 0⟩ = point := by
    apply Vector3.ext <;> dsimp only [Vector3.sub] <;> ring1
  rw [removeZero middle, removeZero first, removeZero last] at raw
  change Fraction.abs focus ≤
    2 * (residual first + residual last + 2 * residual middle) +
      (Triangle.Quadratic.sagitta first middle last).quadrance at raw
  have magnitude : Fraction.abs focus ≤ 8 * slope * width ^ 3 + sagittaRateSq seed * width ^ 4 := by
    have combined := Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct firstBound lastBound)
      (Arithmetic.mul_le_mul_of_nonneg_left_direct middleBound (by decide +kernel : (0 : Rational) ≤ 2))
    exact raw.trans ((Arithmetic.add_le_add_direct
      (Arithmetic.mul_le_mul_of_nonneg_left_direct combined (by decide +kernel)) saw).trans_eq (by ring1))
  have squarePositive : 0 < width ^ 2 :=
    Arithmetic.pow_pos_direct (Arithmetic.pow_pos_direct (by decide +kernel) depth) 2
  have invPositive := Field.inv_pos_direct squarePositive
  change Fraction.abs (focus / width ^ 2) ≤ _
  rw [Fraction.Field.div_eq_mul_inv_direct, abs_mul_direct, abs_of_nonnegative invPositive.le]
  apply (Arithmetic.mul_le_mul_of_nonneg_right_direct magnitude invPositive.le).trans_eq
  calc
    _ = (8 * slope * width + sagittaRateSq seed * width ^ 2) * (width ^ 2 * (width ^ 2)⁻¹) := by ring1
    _ = _ := by rw [Fraction.Field.mul_inv_cancel _ squarePositive.ne', mul_one]

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.BernsteinFace.Subtriangle
