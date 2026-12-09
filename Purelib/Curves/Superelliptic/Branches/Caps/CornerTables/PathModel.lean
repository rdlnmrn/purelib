module

public import Purelib.Curves.Superelliptic.Branches.Caps.CornerTables
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.PathModel
import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts

/-! # Branch-chart integration on the original installed cap rows -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Gaussian.Basic (Canonical)
open Purelib.Integration.Polynomial.Gaussian.Path.Basic (PathModel)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (SourceEdge)
open Purelib.Data.Rat
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Topology.Surface.Sewing.PrimitiveSewing (PrimitiveValues)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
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
  {rows : curve.RowPolynomials coefficients} {stage : Nat}

namespace PrimitiveCornerTables

/-- Build the observed path block for the same signed source of an installed branch cap row.

The row chooses its original hole once. The same saved mixed polynomial
and original two face queries determine the observed integration cell.
-/
public def sourcePathModelAt (caps : Caps saved fine fineRealized)
    (primitives : caps.BranchPrimitives rows stage) (cornerBanks : caps.CornerBanks)
    (sampleStage : Nat) (row : Fin caps.counts.count) (edge : SourceEdge (rowTriangles fineRealized caps row).length) :
    PathModel :=
  let hole := Fin.cast caps.counts.count_eq row
  let geometry := (saved.2.2.get hole).geometry
  let cap := caps.get hole
  let entry := primitives.get hole
  let queries := cornerBanks.get hole
  FaceQuery.sourcePathModel geometry cap entry.model
    (fun face corner => FaceQuery.CornerBank.queries geometry cap queries face corner) sampleStage edge

/-- The original cap row model integrates the corresponding cached directed corner difference. -/
public theorem sourcePathModelAt_integral (caps : Caps saved fine fineRealized)
    (primitives : caps.BranchPrimitives rows stage) (cornerBanks : caps.CornerBanks)
    (sampleStage : Nat) (row : Fin caps.counts.count) (edge : SourceEdge (rowTriangles fineRealized caps row).length) :
    (sourcePathModelAt caps primitives cornerBanks sampleStage row edge).integralSample =
      edge.increment (fun face =>
        (preparePrimitiveCornerTablesAt caps primitives cornerBanks sampleStage).get row face) := by
  let hole := Fin.cast caps.counts.count_eq row
  let geometry := (saved.2.2.get hole).geometry
  let cap := caps.get hole
  let entry := primitives.get hole
  let queries := cornerBanks.get hole
  let read := fun face corner => FaceQuery.CornerBank.queries geometry cap queries face corner
  have whole := prepare_get_at caps primitives cornerBanks sampleStage row edge.source
  have source := congrArg (fun values : PrimitiveValues 3 => (values edge.last - values edge.first : Canonical)) whole
  exact (FaceQuery.sourcePathModel_integral geometry cap (model := entry.model) entry.primitive
    read sampleStage edge).trans source.symm

/-- Every installed cap model is the original signed query path at its supplied clocks. -/
public theorem sourceModelsAt_eq (caps : Caps saved fine fineRealized)
    (branches : (stage : Nat) → caps.BranchPrimitives rows stage) (cornerBanks : caps.CornerBanks)
    (modelStage observation : Nat → Nat)
    (row : Fin caps.counts.count) (edge : SourceEdge (rowTriangles fineRealized caps row).length) :
    let hole := Fin.cast caps.counts.count_eq row
    let geometry := (saved.2.2.get hole).geometry
    let cap := caps.get hole
    let queries := cornerBanks.get hole
    ∀ index,
      FaceQuery.sourcePathModel geometry cap ((branches (modelStage index)).get hole).model
        (fun face corner => FaceQuery.CornerBank.queries geometry cap queries face corner) (observation index) edge =
      sourcePathModelAt caps (branches (modelStage index)) cornerBanks (observation index) row edge :=
  (fun _ => rfl)

end PrimitiveCornerTables
end Caps
end LiftedMeshes.VertexPreparation.Collars
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
