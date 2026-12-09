module

public import Purelib.Curves.Superelliptic.Branches.Collars.Paid.FixedSlope
public import Purelib.Curves.Superelliptic.Differentials.BranchCharts.FixedSlope.Primitive.Uniform
public import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.Energy.Cut.Reserve
public import Purelib.Data.Vector.Basic

/-! # Select the actual cap geometry at uniform normalized primitive slopes -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data
open Rat.Fraction (Rational)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
  (branchEnergyReserve branchEnergyReserve_positive)

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}

namespace Framed.FixedSlopeFrame

/-- Cache the common primitive slope at every original branch's own fixed model support. -/
public def uniformPrimitiveSlopes (frame : FixedSlopeFrame original) (depth : Nat) :
    Data.Vector Rational curve.polynomial.natDegree :=
  vectorOfFn fun branch =>
    let support := (frame.get branch).support
    support.uniformPrimitiveLipschitzBound depth support.cap.box

/-- Read the common slope at the actual saved support of an original branch. -/
public theorem uniformPrimitiveSlopes_get (frame : FixedSlopeFrame original) (depth : Nat)
    (branch : Fin curve.polynomial.natDegree) :
    let support := (frame.get branch).support
    frame.uniformPrimitiveSlopes depth branch = support.uniformPrimitiveLipschitzBound depth support.cap.box :=
  vectorOfFn_apply _ branch

/-- Each actual retained normalized slope is nonnegative. -/
public theorem uniformPrimitiveSlopes_nonnegative (frame : FixedSlopeFrame original) (depth : Nat)
    (branch : Fin curve.polynomial.natDegree) : 0 ≤ frame.uniformPrimitiveSlopes depth branch :=
  let support := (frame.get branch).support
  ((support.uniformPrimitiveLipschitzBound_positive depth support.cap.box).le).trans_eq
    (frame.uniformPrimitiveSlopes_get depth branch).symm

end Framed.FixedSlopeFrame

namespace LiftedMeshes.VertexPreparation.Collars

open Framed (FixedSlopeFrame)

set_option cleanup.letToHave false in
/-- Prepare the original fixed-slope collars at one reserve per original branch.

The supplied ordinary floor sets the original per-branch allocations.
A single finite bank of the fixed model slopes determines their actual
dyadic collar depths before any normalized coefficients are chosen.
-/
public def prepareUniformFixedSlopeGeometry (frame : FixedSlopeFrame original)
    (prepared : LiftedMeshes frame.domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩)
    (realized : prepared.VertexPreparation) (atLeastTwo : 2 ≤ sheets)
    (start : Nat) (requested : Rational) (positive : 0 < requested) (current modelStart minimum depth : Nat)
    (ordinaryFloor : Rational) (ordinaryPositive : 0 < ordinaryFloor) :
    FixedSlopeGeometry frame realized start requested (frame.uniformPrimitiveSlopes depth)
      (branchEnergyReserve ordinaryFloor curve.polynomial.natDegree) current modelStart minimum :=
  let slopes := frame.uniformPrimitiveSlopes depth
  prepareFixedSlopeGeometry frame prepared realized atLeastTwo start requested positive current modelStart minimum
    slopes (branchEnergyReserve ordinaryFloor curve.polynomial.natDegree)
    (frame.uniformPrimitiveSlopes_nonnegative depth) (branchEnergyReserve_positive ordinaryPositive _)

end LiftedMeshes.VertexPreparation.Collars
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
