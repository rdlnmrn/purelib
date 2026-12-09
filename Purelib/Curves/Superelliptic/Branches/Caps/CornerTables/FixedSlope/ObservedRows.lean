module

public import Purelib.Curves.Superelliptic.Branches.Caps.CornerTables.FixedSlope.Payments
import Purelib.Data.Vector.Dependent

/-! # The original fixed-slope cap observations and their retained primitive readback -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate (DensePrimitive)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Rational (Box)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Framed (FixedSlopeFrame)
open PuncturedFaces.CellMeshes.Refinement
open Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps.ParameterPath.Polygon

namespace LiftedMeshes.VertexPreparation.Collars.Caps

open Collar.SeparatedBalancedPreparation (FaceQuery)
open Collar.SeparatedBalancedPreparation.FaceQuery.CornerBank (FixedSlopeOuterPayments)

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {frame : FixedSlopeFrame original}
  {prepared : LiftedMeshes frame.domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {start : Nat} {requested : Fraction.Rational}
  {squareAt : Fin prepared.faces.holes.length → Box}
  {saved : realized.Collars start requested squareAt} {fine : saved.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
  {coefficients : GaussianVector curve.differentialDimension}

namespace FixedSlopeContactPayments

variable {caps : Caps saved fine fineRealized} {rows : curve.RowPolynomials coefficients}
  {depth firstStart lastStart : Nat} {target : Fraction.Rational}

set_option cleanup.letToHave false in
/-- Sample each original cap row with the primitive previously held by its comparison bank.

The original corner queries and physical support certificates are
reused. The row readback identifies the exact primitive value sampled
at every original hole.
-/
public def observeRows (paid : FixedSlopeContactPayments frame caps rows depth firstStart lastStart target)
    (radiusBound : ∀ hole,
      let branch := (prepared.faces.holes[hole.val]'hole.isLt).index
      (saved.2.2.get hole).overlaps.cap.radius * 2 ≤ (frame.get branch).support.cap.radius)
    (sampleStage : Nat) :
    {entries : DependentVector (FixedSlopeRow frame paid.1 rows sampleStage depth) //
      ∀ hole, (entries.get hole).2.primitive.value = (paid.get hole).1.1.value} := by
  let observed (hole : Fin prepared.faces.holes.length) :=
    FixedSlopeOuterPayments.observe (saved.2.2.get hole).geometry (caps.get hole) (paid.get hole)
      (radiusBound hole) sampleStage
  let entry (hole : Fin prepared.faces.holes.length) : FixedSlopeRow frame paid.1 rows sampleStage depth hole :=
    let sample := observed hole
    ⟨sample.1, sample.2.val⟩
  refine ⟨DependentVector.ofFn entry, ?_⟩
  intro hole
  have selected := DependentVector.ofFn_get entry hole
  exact (congrArg (fun row : FixedSlopeRow frame paid.1 rows sampleStage depth hole => row.2.primitive.value)
    selected).trans (congrArg (fun primitive : DensePrimitive _ _ => primitive.value) (observed hole).2.property)

end FixedSlopeContactPayments
end LiftedMeshes.VertexPreparation.Collars.Caps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
