module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Lift.Bernstein.Spatial.Tangent
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Lift.Tangent.Frame
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-!
# Normal convergence on an original polynomial implicit subtriangle

Normalize both retained polynomial tangents to the parent face's
parameter units before taking their cross product. The existing
two first-order tangent bounds then pay the actual ambient normal.
-/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.BernsteinFace.Subtriangle

open Purelib.Data.Fin (divNat)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs (abs_add_le_direct abs_mul_direct abs_neg_direct)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Space (Box)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Surface.Triangulation (Corner)
open FaceLift (ConvexWeights)
open FaceLift.CrossingSample (reweightTangentRate coordinate_scale)

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {face : Fin prepared.flat.faceCount} {weights : Fin 3 → Rational}
  {seed : FaceLift prepared face weights} {anchor reference : ConvexWeights} {depth clockDepth queryDepth : Nat}

/-- The two original scaled tangents give the polynomial subtriangle's normal in parent parameter units. -/
public def parentNormal (saved : Subtriangle seed anchor depth clockDepth) (point : ConvexWeights) :
    Vector3 Rational :=
  let parameterPoint := (⟨parameter point 0, parameter point 1⟩ : Point Rational)
  let inverse := ((1 / 2 : Rational) ^ depth)⁻¹
  ((saved.controls.tangent 0 parameterPoint).scale inverse).cross
    ((saved.controls.tangent 1 parameterPoint).scale inverse)

/-- Read the actual parent-normalized normal as the square rescaling of the original polynomial normal. -/
public theorem parentNormal_scaled (saved : Subtriangle seed anchor depth clockDepth) (point : ConvexWeights) :
    let location : Point Rational := ⟨parameter point 0, parameter point 1⟩
    saved.parentNormal point =
      ((saved.controls.tangent 0 location).cross (saved.controls.tangent 1 location)).scale
        (((1 / 2 : Rational) ^ depth)⁻¹ ^ 2) := by
  unfold parentNormal
  dsimp only
  rw [Vector3.cross_scale_left, Vector3.cross_scale_right, Vector3.scale_scale, pow_two]

/-- The cross product of the original two corrected tangents is a positive multiple of the sampled gradient.

Positivity uses the original outward face orientation and its interior
clock derivative. The factor keeps the same uncorrected chart tangents
and transversal that generated the original correction.
-/
public theorem originalNormal_gradient (query :
    (seed.withWeights (subtriangleWeights anchor depth reference)).CrossingSample queryDepth)
    (derivatives : DerivativeRanges equation (input.partition.leaves.get (divNat seed.cell)))
    (sufficient : (seed.withWeights (subtriangleWeights anchor depth reference)).interiorDepth ≤ queryDepth) :
    let original := seed.withWeights (subtriangleWeights anchor depth reference)
    let time := query.bracket.interval.lower
    let gradient := PolynomialJet.gradient derivatives 2 query.point
    let source := original.chartTangent 0 time
    let target := original.chartTangent 1 time
    let factor := original.clockDirection.dot (source.cross target) / gradient.dot original.clockDirection
    0 < factor ∧ (originalTangent query derivatives 0).cross (originalTangent query derivatives 1) =
      gradient.scale factor := by
  dsimp only
  let original := seed.withWeights (subtriangleWeights anchor depth reference)
  let time := query.bracket.interval.lower
  let gradient := PolynomialJet.gradient derivatives 2 query.point
  let source := original.chartTangent 0 time
  let target := original.chartTangent 1 time
  have interior := query.clock_interior sufficient
  have frame : 0 < original.clockDirection.dot (source.cross target) := by
    rw [Vector3.dot_comm, Vector3.scalar_triple_product]
    exact original.chartFrame_pos time interior.1 interior.2
  have pivot := query.gradient_dot_clockDirection_pos derivatives sufficient
  refine ⟨Field.div_pos_direct frame pivot, ?_⟩
  rw [originalTangent_eq query derivatives 0, originalTangent_eq query derivatives 1]
  exact Transversal.cross_tangents gradient original.clockDirection source target pivot.ne'

/-- Each cyclic cross product component is the original difference of two scalar products. -/
private theorem cross_coordinate (first last : Vector3 Rational) (axis : Fin 3) :
    spatialCoordinate (first.cross last) axis =
      spatialCoordinate first (Corner.nextPosition axis) * spatialCoordinate last (Corner.previousPosition axis) -
        spatialCoordinate first (Corner.previousPosition axis) * spatialCoordinate last (Corner.nextPosition axis) := by
  have all : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide +kernel
  have next₀ : Corner.nextPosition 0 = 1 := by decide +kernel
  have next₁ : Corner.nextPosition 1 = 2 := by decide +kernel
  have next₂ : Corner.nextPosition 2 = 0 := by decide +kernel
  have prev₀ : Corner.previousPosition 0 = 2 := by decide +kernel
  have prev₁ : Corner.previousPosition 1 = 0 := by decide +kernel
  have prev₂ : Corner.previousPosition 2 = 1 := by decide +kernel
  rcases all axis with rfl | rfl | rfl
  · rw [next₀, prev₀]
    change first.r * last.s - last.r * first.s = first.r * last.s - first.s * last.r
    ring1
  · rw [next₁, prev₁]
    change first.s * last.t - last.s * first.t = first.s * last.t - first.t * last.s
    ring1
  · rw [next₂, prev₂]
    change first.t * last.r - last.t * first.r = first.t * last.r - first.r * last.t
    ring1

/-- The two actual corrected original tangents give one coefficient for the ambient normal error. -/
@[expose] public def normalRate (seed : FaceLift prepared face weights) (first last : Vector3 Rational)
    (axis : Fin 3) : Rational :=
  let rate := fun axis => 12 * reweightTangentRate seed axis
  let product := fun a b => rate a * (Fraction.abs (spatialCoordinate last b) + rate b) +
    Fraction.abs (spatialCoordinate first a) * rate b
  product (Corner.nextPosition axis) (Corner.previousPosition axis) +
    product (Corner.previousPosition axis) (Corner.nextPosition axis)

/-- The actual polynomial parent normal converges to the original sampled tangent cross product.

Both samples and their original clock budgets are retained. The same
dyadic width that pays the two actual first derivatives pays all three
ambient normal coordinates after restoring the parent parameter units.
-/
public theorem parentNormal_gap_le_halfPower (saved : Subtriangle seed anchor depth clockDepth)
    (query : (seed.withWeights (subtriangleWeights anchor depth reference)).CrossingSample queryDepth)
    (derivatives : DerivativeRanges equation (input.partition.leaves.get (divNat seed.cell)))
    (sufficient : (seed.withWeights (subtriangleWeights anchor depth reference)).interiorDepth ≤ queryDepth)
    (nodesDeep : depth + depth ≤ clockDepth) (queryDeep : depth + depth ≤ queryDepth)
    (point : ConvexWeights) (axis : Fin 3) :
    let first := originalTangent query derivatives 0
    let last := originalTangent query derivatives 1
    Fraction.abs (spatialCoordinate (saved.parentNormal point) axis - spatialCoordinate (first.cross last) axis) ≤
      normalRate seed first last axis * (1 / 2 : Rational) ^ depth := by
  dsimp only
  let parameterPoint := (⟨parameter point 0, parameter point 1⟩ : Point Rational)
  let width := (1 / 2 : Rational) ^ depth
  let original := originalTangent query derivatives
  let value := fun direction => (saved.controls.tangent direction parameterPoint).scale width⁻¹
  let rate := fun axis => 12 * reweightTangentRate seed axis
  let product := fun a b => rate a * (Fraction.abs (spatialCoordinate (original 1) b) + rate b) +
    Fraction.abs (spatialCoordinate (original 0) a) * rate b
  have positive : 0 < width := Arithmetic.pow_pos_direct (by decide +kernel) _
  have unit : width ≤ 1 := (Arithmetic.pow_le_pow_direct (by decide +kernel : (0 : Rational) ≤ 1 / 2)
    (by decide +kernel : (1 / 2 : Rational) ≤ 1) depth).trans_eq (one_pow _)
  have gap (direction : Fin 2) (coordinate : Fin 3) :
      Fraction.abs (spatialCoordinate (value direction) coordinate -
        spatialCoordinate (original direction) coordinate) ≤ rate coordinate * width := by
    unfold value
    rw [coordinate_scale, mul_comm width⁻¹]
    exact saved.tangent_gap_le_halfPower query derivatives sufficient nodesDeep queryDeep point direction coordinate
  have nonnegative (coordinate : Fin 3) : 0 ≤ rate coordinate := by
    apply Arithmetic.le_of_mul_le_mul_right_direct _ positive
    rw [zero_mul]
    exact (Arithmetic.abs_nonneg_direct _).trans (gap 0 coordinate)
  have bound (coordinate : Fin 3) :
      Fraction.abs (spatialCoordinate (value 1) coordinate) ≤
        Fraction.abs (spatialCoordinate (original 1) coordinate) + rate coordinate := by
    let a := spatialCoordinate (value 1) coordinate
    let b := spatialCoordinate (original 1) coordinate
    have paid := (abs_add_le_direct b (a - b)).trans
      (Arithmetic.add_le_add_direct le_rfl (gap 1 coordinate))
    rw [show b + (a - b) = a by ring1] at paid
    exact paid.trans (Arithmetic.add_le_add_direct le_rfl
      ((Arithmetic.mul_le_mul_of_nonneg_left_direct unit (nonnegative coordinate)).trans_eq (mul_one _)))
  have product_gap_le (a b : Fin 3) :
      Fraction.abs (spatialCoordinate (value 0) a * spatialCoordinate (value 1) b -
        spatialCoordinate (original 0) a * spatialCoordinate (original 1) b) ≤ product a b * width := by
    let v₀ := spatialCoordinate (value 0) a
    let v₁ := spatialCoordinate (value 1) b
    let u₀ := spatialCoordinate (original 0) a
    let u₁ := spatialCoordinate (original 1) b
    change Fraction.abs (v₀ * v₁ - u₀ * u₁) ≤ _
    rw [show v₀ * v₁ - u₀ * u₁ = (v₀ - u₀) * v₁ + u₀ * (v₁ - u₁) by ring1]
    refine (abs_add_le_direct _ _).trans ?_
    rw [abs_mul_direct, abs_mul_direct]
    have first := Arithmetic.mul_le_mul_direct (gap 0 a) (bound b)
      (Arithmetic.abs_nonneg_direct _) (Arithmetic.mul_nonneg_direct (nonnegative a) positive.le)
    have last := Arithmetic.mul_le_mul_of_nonneg_left_direct (gap 1 b) (Arithmetic.abs_nonneg_direct u₀)
    exact (Arithmetic.add_le_add_direct first last).trans_eq (by unfold product; ring1)
  let a := Corner.nextPosition axis
  let b := Corner.previousPosition axis
  change Fraction.abs (spatialCoordinate ((value 0).cross (value 1)) axis -
    spatialCoordinate ((original 0).cross (original 1)) axis) ≤ _
  rw [cross_coordinate, cross_coordinate]
  let first := spatialCoordinate (value 0) a * spatialCoordinate (value 1) b
  let last := spatialCoordinate (value 0) b * spatialCoordinate (value 1) a
  let originalFirst := spatialCoordinate (original 0) a * spatialCoordinate (original 1) b
  let originalLast := spatialCoordinate (original 0) b * spatialCoordinate (original 1) a
  change Fraction.abs ((first - last) - (originalFirst - originalLast)) ≤ _
  rw [show (first - last) - (originalFirst - originalLast) =
    (first - originalFirst) + -(last - originalLast) by ring1]
  refine (abs_add_le_direct _ _).trans ?_
  rw [abs_neg_direct]
  exact (Arithmetic.add_le_add_direct (product_gap_le a b) (product_gap_le b a)).trans_eq (by
    unfold normalRate product rate original a b
    ring1)

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.BernsteinFace.Subtriangle
