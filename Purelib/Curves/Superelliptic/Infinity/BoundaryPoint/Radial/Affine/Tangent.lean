module

public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Radial.Affine
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Radial.BaseObservation.Domain
import Purelib.Data.Gaussian.Norm.Reciprocal
import Purelib.Data.Gaussian.Power
import Purelib.Data.Rat.Fraction.Order.Arithmetic

/-! # An original signed rim tangent bound from its fixed ambient clearance -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_nonneg normSq_mul)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order.Arithmetic (mul_le_mul_of_nonneg_left_direct)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)

namespace ComponentPoint

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart}
  {widths : Option (List Rational)} {payment : OuterRadius retained widths}
  {source : Fin saved.sources.positions.length}
  {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets} {requested : Nat}
  {endpoint : Subdivision.Endpoint}

/-- The fixed ambient box bounds every signed base tangent of the original rim. -/
@[expose] public def boundaryTangentBound (saved : BoundaryGrid retained neighborhoods higher movementStart) :
    Rational :=
  let lower := min 1 (saved.framed.bank.ambient.normSqBound⁻¹ / 4)
  normSq (-(curve.infinityBasePower : Canonical)) * lower⁻¹ ^ (curve.infinityBasePower + 1)

/-- Every stage at every original signed clock uses the same ambient tangent bound.

The reciprocal floor comes from the original Point's affine base
observation. It is independent of the scheduled depth and sample index.
-/
public theorem boundaryTangent_le
    (entry : ComponentPoint saved payment source coordinates sheet requested endpoint) (stage : Nat) :
    normSq (entry.boundaryTangent stage) ≤ boundaryTangentBound saved := by
  let slope := -(curve.infinityBasePower : Canonical)
  let power := curve.infinityBasePower + 1
  let q := entry.boundaryParameter.sample stage
  let lower := min 1 (saved.framed.bank.ambient.normSqBound⁻¹ / 4)
  have paid := entry.boundaryParameter_base_error stage
  have positive : 0 < lower := paid.1
  have lowerBound : lower ≤ normSq q := paid.2.1
  have inverseBound := Purelib.Data.Gaussian.Norm.Reciprocal.power_normSq_le positive lowerBound power
  exact (normSq_mul slope (q⁻¹ ^ power)).trans_le
    (mul_le_mul_of_nonneg_left_direct inverseBound (normSq_nonneg slope))

/-- The tangent uses the same signed inverse power as the original primitive increment estimate. -/
public theorem boundaryTangent_eq
    (entry : ComponentPoint saved payment source coordinates sheet requested endpoint) (stage : Nat) :
    entry.boundaryTangent stage = -(curve.infinityBasePower : Canonical) *
      ((entry.boundaryParameter.sample stage) ^ (curve.infinityBasePower + 1))⁻¹ :=
  congrArg (fun power : Canonical => -(curve.infinityBasePower : Canonical) * power)
    (Purelib.Data.Gaussian.Power.inv_pow _ (entry.boundaryParameter_nonzero stage) _).symm

end ComponentPoint
end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
