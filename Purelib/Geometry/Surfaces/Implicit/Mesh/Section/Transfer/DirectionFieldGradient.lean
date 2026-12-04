module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Transfer.DirectionField
public import Purelib.Geometry.Surfaces.Implicit.Jet.Polynomial
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Embedding
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Interval.Arithmetic.Width
import Purelib.Geometry.Surfaces.Implicit.Crossing
import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.Interpolant.Fiber
import Purelib.Tactic.Ring

/-! # Quantitative transversality of the original polynomial gradient directions -/

namespace Purelib.Geometry.Surfaces.Implicit

open Purelib.Algebra.FiniteSum.Fin (sumFin)
open Purelib.Data.Rat.Bounds.Abs (abs_mul_direct)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction renaming abs → ratAbs
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Interval.Bounds
open Purelib.Geometry.Space (Box)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Surface.Triangulation (Corner)

variable {box regularity : Box} {equation : Sparse Rational 3}

/-- Evaluate the exact original gradient in ambient coordinate order from the retained derivative polynomials. -/
public def ambientGradient (first : DerivativeRanges equation box) (point : Fin 3 → Rational) : Vector3 Rational :=
  PolynomialJet.gradient first 2 point

/-- Each original axis reads the exact corresponding polynomial derivative. -/
public theorem ambientGradient_read (first : DerivativeRanges equation box) (point : Fin 3 → Rational) (axis : Fin 3) :
    spatialCoordinate (ambientGradient first point) axis = (equation.coordinateDerivative axis).eval point := by
  rw [ambientGradient, PolynomialJet.gradient_original]
  let derivative := fun axis => (equation.coordinateDerivative axis).eval point
  change spatialCoordinate ⟨derivative 0, derivative 1, derivative 2⟩ axis = derivative axis
  exact spatialCoordinate_assembled derivative axis

namespace SecantRanges

/-- The rational loss in pairing a gradient with a vector enclosed by the same original secant ranges.

Each term is the magnitude of one original gradient component times
the width of the actual signed coordinate secant range.
-/
@[expose] public def gradientLoss (secants : SecantRanges equation regularity)
    (gradient : Vector3 Rational) : Rational :=
  ratAbs gradient.t * (secants 0).range.width +
    ratAbs gradient.r * (secants 1).range.width +
    ratAbs gradient.s * (secants 2).range.width

/-- The actual sampled direction pays the retained coordinatewise secant loss. -/
private theorem pairing_ge (secants : SecantRanges equation regularity) (sampled gradient : Vector3 Rational)
    (insideSampled : ∀ axis, (secants axis).range.Contains (spatialCoordinate sampled axis))
    (insideGradient : ∀ axis, (secants axis).range.Contains (spatialCoordinate gradient axis)) :
    gradient.dot gradient - secants.gradientLoss gradient ≤ sampled.dot gradient := by
  have coordinate (axis : Fin 3) :
      let g := spatialCoordinate gradient axis
      let a := spatialCoordinate sampled axis
      g * g - ratAbs g * (secants axis).range.width ≤ a * g := by
    let g := spatialCoordinate gradient axis
    let a := spatialCoordinate sampled axis
    let width := (secants axis).range.width
    have gap : ratAbs (a - g) ≤ width := abs_sub_le_width (insideSampled axis) (insideGradient axis)
    have error : ratAbs ((a - g) * g) ≤ ratAbs g * width := by
      rw [abs_mul_direct, mul_comm (ratAbs (a - g))]
      exact Arithmetic.mul_le_mul_of_nonneg_left_direct gap (Arithmetic.abs_nonneg_direct g)
    have absolute : -ratAbs ((a - g) * g) ≤ (a - g) * g := by
      have neg := Arithmetic.neg_le_neg_direct (Basic.le_max_right ((a - g) * g) (-((a - g) * g)))
      exact neg.trans_eq (neg_neg _)
    have paid := (Arithmetic.neg_le_neg_direct error).trans absolute
    calc
      _ = g * g + -(ratAbs g * width) := by ring1
      _ ≤ g * g + (a - g) * g := Arithmetic.add_le_add_direct (Basic.le_refl _) paid
      _ = _ := by ring1
  calc
    _ = (gradient.t * gradient.t - ratAbs gradient.t * (secants 0).range.width) +
        (gradient.r * gradient.r - ratAbs gradient.r * (secants 1).range.width) +
        (gradient.s * gradient.s - ratAbs gradient.s * (secants 2).range.width) := by
      dsimp only [Vector3.dot, gradientLoss]
      ring1
    _ ≤ _ := Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct (coordinate 0) (coordinate 1)) (coordinate 2)

end SecantRanges

namespace SectionVolume

/-- The exact gradient at an original point makes a transverse sampled ray under the secant loss bound.

The original target leaf and the gradient point both lie in the same
enclosing regularity box. Actual target affine gradient components
and actual original derivatives consequently share the three secant
ranges, so their dot product is positive under the stated rational budget.
-/
public theorem affineGradientSlope_pos {partition : box.Partition} (volume : SectionVolume equation partition)
    (proper : box.Proper) (leaf : Fin partition.leaves.length) (index : Fin 6)
    (first : DerivativeRanges equation box) (secants : SecantRanges equation regularity)
    (enclosed : (partition.leaves.get leaf).Refines regularity) {point : Fin 3 → Rational}
    (located : regularity.Contains point)
    (paid : secants.gradientLoss (ambientGradient first point) <
      (ambientGradient first point).dot (ambientGradient first point)) :
    0 < volume.affineDirectionalSlope leaf index (spatialCoordinate (ambientGradient first point)) := by
  let gradient := ambientGradient first point
  let plane := volume.affineExtensionPlane leaf index
  have sampled (axis : Fin 3) := volume.affineExtensionPlane_axis_contains proper leaf index secants enclosed axis
  have original (axis : Fin 3) : (secants axis).range.Contains (spatialCoordinate gradient axis) := by
    rw [ambientGradient_read]
    exact (secants axis).derivative_contains located
  have positive := (Arithmetic.sub_pos_direct paid).trans_le
    (SecantRanges.pairing_ge secants plane.normal gradient sampled original)
  rw [← volume.affineExtensionPlane_slope]
  have reads : (⟨spatialCoordinate gradient 0, spatialCoordinate gradient 1,
    spatialCoordinate gradient 2⟩ : Vector3 Rational) = gradient := Vector3.ext rfl rfl rfl
  exact (congrArg plane.normal.dot reads).symm ▸ positive

end SectionVolume

namespace SectionInput.Prepared

variable {input : SectionInput box} {prepared : Prepared input equation}

/-- Choose the original polynomial gradient at each actual source mesh vertex from one derivative cache. -/
public def gradientDirections (prepared : Prepared input equation) (proposal : MeshProposal prepared.flat.source)
    (first : DerivativeRanges equation box) (vertex : Fin proposal.vertexCount) : Vector3 Rational :=
  ambientGradient first (spatialCoordinate (prepared.meshVertexPosition proposal vertex))

/-- The blended original gradient field is strictly transverse wherever its three actual corner budgets are paid. -/
public theorem gradientDirections_slope_pos {proposal : MeshProposal prepared.flat.source} (mesh : SectionMesh proposal)
    (first : DerivativeRanges equation box) (face : Fin prepared.flat.faceCount) (weights : Fin 3 → Rational)
    (nonnegative : ∀ slot, 0 ≤ weights slot) (total : sumFin weights = 1)
    {target : box.Partition} (next : SectionVolume equation target) (leaf : Fin target.leaves.length) (index : Fin 6)
    (secants : SecantRanges equation regularity) (enclosed : (target.leaves.get leaf).Refines regularity)
    (inside : ∀ slot,
      regularity.Contains (spatialCoordinate (prepared.meshVertexPosition proposal
        (Corner.mk face slot : Corner mesh.owner).vertex)))
    (paid : ∀ slot,
      let direction := prepared.gradientDirections proposal first (Corner.mk face slot : Corner mesh.owner).vertex
      secants.gradientLoss direction < direction.dot direction) :
    0 < next.affineDirectionalSlope leaf index
      (spatialCoordinate (mesh.directionAt (prepared.gradientDirections proposal first) face weights)) :=
  mesh.directionAt_slope_pos _ face weights nonnegative total next leaf index
    (fun slot => next.affineGradientSlope_pos prepared.proper leaf index first secants enclosed
      (inside slot) (paid slot))

end SectionInput.Prepared

end Purelib.Geometry.Surfaces.Implicit
