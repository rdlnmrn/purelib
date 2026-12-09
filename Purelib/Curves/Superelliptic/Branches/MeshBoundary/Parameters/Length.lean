module

public import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Frame.Length
import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Parameters
import Purelib.Data.Gaussian.Power.Bounds
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Tactic.Ring

/-! # The reciprocal motion on the original native outer square -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.List
open Purelib.Polynomial
open Purelib.Polynomial.Geometry.Grid
open Purelib.Polynomial.Geometry.Grid.FramedClearGrid (AmbientFrame)
open Purelib.Data.Gaussian.Components.Basic (point)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Affine.Segment.ForwardDirection (coordinateLength)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_nonneg)
open Purelib.Data.Gaussian.Power.Bounds
open Purelib.Geometry.Rational.Affine.Segment.ForwardDirection (normSq_le_coordinateLength_sq)
open Purelib.Data.Rat.Fraction (Rational)

variable {chosenDepth : Nat} {sheets : Nat}
  {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors

variable {faces : PuncturedFaces bank} {degree : Nat.Positive.RootDegree}
  {frames : RootIsolation.Power.Grid.FrameBank bank.grid degree}
  {edges : RootIsolation.Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : Refinement cells chosenDepth} {exteriors : Exteriors refined}
  {sewing : exteriors.Sewing} {vertices : VertexBank refined} {identified : sewing.Vertices vertices}
  {meshes : identified.Meshes}

namespace Sewing.Vertices.Meshes.Incidence.BoundaryPreparation.FrameSources

variable {assembly : Incidence meshes} {neighbors : faces.NeighborBank} {sides : sewing.Sides neighbors}
  {prepared : assembly.BoundaryPreparation sides} {frame : AmbientFrame bank.grid}
  {walk : Walks.Walk bank.grid
    (point bank.ambient.xLower bank.ambient.yLower)
    (point bank.ambient.xLower bank.ambient.yLower)}

namespace SourceOccurrences

variable {saved : prepared.FrameSources frame walk}

/-- The actual reciprocal endpoints have a chord bound normalized by the same enclosing radius.

Both observations retain the original signed affine occurrence. The
coordinate length and time difference are read on that exact occurrence.
-/
public theorem reciprocal_chord_sq_le (occurrences : saved.SourceOccurrences) (source : Fin saved.positions.length)
    {first last : Rational} (firstInside : 0 ≤ first ∧ first ≤ 1) (lastInside : 0 ≤ last ∧ last ≤ 1) :
    let occurrence := occurrences.get source
    let direction := occurrence.key.2 - occurrence.key.1
    normSq ((occurrence.point first)⁻¹ - (occurrence.point last)⁻¹) ≤
      (2 * (bank.radius ^ 2)⁻¹ * coordinateLength direction * Rat.Fraction.abs (first - last)) ^ 2 := by
  intro occurrence direction
  let inverse := (bank.radius ^ 2)⁻¹
  let length := coordinateLength direction
  let gap := first - last
  have slope : inverseSlope bank.ambient.normSqBound (bank.radius ^ 2) 1 = 4 * inverse ^ 2 := by
    unfold inverseSlope ApproximationQuotientVariation.powerSlope
    rw [pow_zero, pow_one, Rat.Fraction.Field.div_eq_mul_inv_direct, Rat.Fraction.Field.inv_mul_direct]
    change 2 * (2 * (0 * bank.ambient.normSqBound + 1)) * (inverse * inverse) = 4 * inverse ^ 2
    ring1
  have factorNonnegative : 0 ≤ 4 * inverse ^ 2 := Arithmetic.mul_nonneg_direct (by decide)
    (Arithmetic.sq_nonneg_direct inverse)
  have scale := Arithmetic.mul_le_mul_of_nonneg_right_direct
    (Arithmetic.mul_le_mul_of_nonneg_left_direct (normSq_le_coordinateLength_sq direction) factorNonnegative)
    (Arithmetic.sq_nonneg_direct gap)
  have bound := (occurrences.reciprocal_variation source firstInside lastInside).trans_eq
    (congrArg (fun value => value * normSq direction * gap ^ 2) slope)
  refine bound.trans (scale.trans_eq ?_)
  calc
    _ = (2 * inverse * length) ^ 2 * gap ^ 2 := by ring1
    _ = (2 * inverse * length) ^ 2 * (Rat.Fraction.abs gap) ^ 2 :=
      congrArg ((2 * inverse * length) ^ 2 * ·) (Rat.Bounds.Abs.abs_sq_direct gap).symm
    _ = (2 * inverse * length * Rat.Fraction.abs gap) ^ 2 := by ring1

end SourceOccurrences
end Sewing.Vertices.Meshes.Incidence.BoundaryPreparation.FrameSources
end PuncturedFaces.CellMeshes.Refinement.Exteriors
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
