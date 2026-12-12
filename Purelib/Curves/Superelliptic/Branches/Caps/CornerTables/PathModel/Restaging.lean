module
public import Purelib.Integration.Program.Gaussian.Basic

public import Purelib.Curves.Superelliptic.Branches.Caps.CornerTables.PathModel
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.PathModel.Restaging
import Purelib.Integration.Polynomial.Gaussian.Path.Allowance

/-! # The installed branch cap’s original directed geometric path program -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Gaussian.Basic (Canonical)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Integration.Polynomial.Gaussian.Path.Basic (PathModel)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (SourceEdge)
open Purelib.Data.Rat
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Roots
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes.Refinement
open Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps.ParameterPath.Polygon

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original}

namespace LiftedMeshes.VertexPreparation.Collars

variable {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {start : Nat} {requested : Fraction.Rational}

namespace Caps

open Collar.SeparatedBalancedPreparation (FaceQuery)

variable {squareAt : Fin prepared.faces.holes.length → Geometry.Rational.Box}
  {saved : realized.Collars start requested squareAt} {fine : saved.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}

variable {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients}

namespace PrimitiveCornerTables

/-- A coherent program whose stages are the original signed models of one installed cap source. -/
@[expose] public def SourceRefinementAt (caps : Caps saved fine fineRealized)
    (branches : (stage : Nat) → caps.BranchPrimitives rows stage) (cornerBanks : caps.CornerBanks)
    (modelStage observation : Nat → Nat)
    (row : Fin caps.counts.count) (edge : SourceEdge (rowTriangles fineRealized caps row).length) :=
  {program : RefinementProgram // ∀ index,
    program.model index = sourcePathModelAt caps (branches (modelStage index))
      cornerBanks (observation index) row edge ∧ (program.model index).aggregateAllowance = 0}

/-- Read the same held program under pointwise identities of the original models. -/
private def retagModelSeries {before after : Nat → PathModel}
    (original : {program : RefinementProgram // ∀ index,
      program.model index = before index ∧ (program.model index).aggregateAllowance = 0})
    (read : ∀ index, before index = after index) :
    {program : RefinementProgram // ∀ index,
      program.model index = after index ∧ (program.model index).aggregateAllowance = 0} :=
  ⟨original.val, fun index =>
    ⟨(original.property index).1.trans (read index), (original.property index).2⟩⟩

set_option cleanup.letToHave false in
/-- Prepare the geometric program of one original installed cap row and signed face side.

The branch-stage family supplies its retained cap primitive, while the
independent observation clock reads the same saved corner queries. The
program retains the exact source model, including its zero cell allowance.
-/
public def prepareSourceRefinementAt (caps : Caps saved fine fineRealized)
    (branches : (stage : Nat) → caps.BranchPrimitives rows stage) (cornerBanks : caps.CornerBanks)
    (modelStage observation : Nat → Nat) (modelFloor : ∀ index, index ≤ modelStage index)
    (observationFloor : ∀ index, index ≤ observation index)
    (row : Fin caps.counts.count) (edge : SourceEdge (rowTriangles fineRealized caps row).length)
    (support : Geometry.Rational.Box) :
    let physical := (saved.2.2.get (Fin.cast caps.counts.count_eq row)).overlaps.cap
    ∀ (_strict : physical.box.StrictInterior support)
      (_gap : physical.radius ≤ Geometry.Rational.Box.Interior.strictBoxGap physical.box support),
      SourceRefinementAt caps branches cornerBanks modelStage observation row edge := by
  intros physical strict gap
  let hole := Fin.cast caps.counts.count_eq row
  let geometry := (saved.2.2.get hole).geometry
  let cap := caps.get hole
  let bank := cornerBanks.get hole
  let queries := fun face corner => FaceQuery.CornerBank.queries geometry cap bank face corner
  let original := FaceQuery.prepareSourceRefinement geometry cap modelStage observation modelFloor
    observationFloor (fun stage => (branches stage).get hole)
    queries edge support strict gap
  exact retagModelSeries original (sourceModelsAt_eq caps branches cornerBanks modelStage observation row edge)

end PrimitiveCornerTables
end Caps
end LiftedMeshes.VertexPreparation.Collars
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
