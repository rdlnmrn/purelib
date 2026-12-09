module

import Purelib.Curves.Superelliptic.Branches.Caps.CornerTables.FixedSlope.ObservedRows
public import Purelib.Curves.Superelliptic.Branches.Caps.CornerTables.FixedSlope.Payments
public import Purelib.Curves.Superelliptic.Branches.Caps.CornerTables.ContactsCapFixedSlope.Native
import Purelib.Data.Vector.Dependent
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box

/-! # Observe the original cap family at its common paid fixed-slope stage -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Polynomial.Dense.Gaussian.Bounds.Box (denseLipschitzBound)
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
/-- A paid common stage bounds the literal observed cap rows from the same comparison bank.

The exact polynomial readback transfers the slope threshold to the
stored native values. The finite cap bank's maximum pays both
observation indices of every original row.
-/
public theorem sampled_outer_rows_paid
    (paid : FixedSlopeContactPayments frame caps rows depth firstStart lastStart target)
    {floor sampleStage : Nat} (later : paid.stage floor ≤ sampleStage)
    (entries : DependentVector (FixedSlopeRow frame paid.1 rows sampleStage depth))
    (samePrimitive : ∀ hole, (entries.get hole).2.primitive.value = (paid.get hole).1.1.value) :
    let tables : FixedSlopeTables frame caps rows sampleStage depth := ⟨paid.1, entries⟩
    ∀ hole : Fin prepared.faces.holes.length, tables.OuterRowsPaid hole target := by
  intro tables hole index
  let geometry := (saved.2.2.get hole).geometry
  let cap := caps.get hole
  let original := paid.get hole
  let support := (frame.get (prepared.faces.holes[hole.val]'hole.isLt).index).support
  have sameGoal :
      target / denseLipschitzBound (tables.get hole).2.primitive.value support.cap.box =
        target / denseLipschitzBound original.1.1.value support.cap.box :=
    congrArg (fun polynomial => target / denseLipschitzBound polynomial support.cap.box) (samePrimitive hole)
  have covered : FixedSlopeOuterPayments.stage geometry cap original 0 ≤ sampleStage :=
    (paid.stage_at_le floor hole).trans later
  exact (FixedSlopeOuterPayments.samples_lt geometry cap original 0 sampleStage covered index).trans_le
    sameGoal.symm.le

set_option cleanup.letToHave false in
/-- Read the original cap corner table at a stage paid by all its retained row comparisons. -/
public def observeAt (paid : FixedSlopeContactPayments frame caps rows depth firstStart lastStart target)
    (radiusBound : ∀ hole,
      let branch := (prepared.faces.holes[hole.val]'hole.isLt).index
      (saved.2.2.get hole).overlaps.cap.radius * 2 ≤ (frame.get branch).support.cap.radius)
    (floor sampleStage : Nat) (later : paid.stage floor ≤ sampleStage) :
    {tables : FixedSlopeTables frame caps rows sampleStage depth //
      ∀ hole : Fin prepared.faces.holes.length, tables.OuterRowsPaid hole target} :=
  let observed := paid.observeRows radiusBound sampleStage
  ⟨⟨paid.1, observed.val⟩, paid.sampled_outer_rows_paid later observed.val observed.property⟩

end FixedSlopeContactPayments
end LiftedMeshes.VertexPreparation.Collars.Caps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
