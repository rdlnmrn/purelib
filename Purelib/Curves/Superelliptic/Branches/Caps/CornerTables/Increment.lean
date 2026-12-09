module

public import Purelib.Curves.Superelliptic.Branches.Caps.CornerTables
import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts

/-! # Native increments of the retained branch cap corner tables -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Gaussian.Basic (Canonical)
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

variable {squareAt : Fin prepared.faces.holes.length → Purelib.Geometry.Rational.Box}
  {saved : realized.Collars start requested squareAt} {fine : saved.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}

variable {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {stage : Nat}

namespace PrimitiveCornerTables

/-- The native source increment reads the original primitive at the common observation stage.

Both original ordered corners come from the stored value of their native
face. This reads the exact signed increment used by the cap pullback and
the internal cap cancellations.
-/
public theorem prepare_increment_at (caps : Caps saved fine fineRealized)
    (primitives : caps.BranchPrimitives rows stage) (cornerBanks : caps.CornerBanks)
    (sampleStage : Nat) (row : Fin caps.counts.count) (edge : SourceEdge (rowTriangles fineRealized caps row).length) :
    let hole := Fin.cast caps.counts.count_eq row
    let geometry := (saved.2.2.get hole).geometry
    let cap := caps.get hole
    let entry := primitives.get hole
    let queries := cornerBanks.get hole
    edge.increment (fun face => (preparePrimitiveCornerTablesAt caps primitives cornerBanks sampleStage).get row face) =
      edge.increment (FaceQuery.cornerValuesAt geometry cap (model := entry.model) entry.primitive
        (fun face corner => FaceQuery.CornerBank.queries geometry cap queries face corner) sampleStage) :=
  congrArg (fun values : PrimitiveValues 3 => (values edge.last - values edge.first : Canonical))
    (prepare_get_at caps primitives cornerBanks sampleStage row edge.source)

/-- The native source increment uses the same original primitive and stationary corner queries.

Both original ordered corners come from the stored value of their native
face. This reads the exact signed increment used by the cap pullback and
the internal cap cancellations.
-/
public theorem prepare_increment (caps : Caps saved fine fineRealized)
    (primitives : caps.BranchPrimitives rows stage) (cornerBanks : caps.CornerBanks)
    (row : Fin caps.counts.count) (edge : SourceEdge (rowTriangles fineRealized caps row).length) :
    let hole := Fin.cast caps.counts.count_eq row
    let geometry := (saved.2.2.get hole).geometry
    let cap := caps.get hole
    let entry := primitives.get hole
    let queries := cornerBanks.get hole
    edge.increment (fun face => (preparePrimitiveCornerTables caps primitives cornerBanks).get row face) =
      edge.increment (FaceQuery.cornerValues geometry cap (model := entry.model) entry.primitive
        (fun face corner => FaceQuery.CornerBank.queries geometry cap queries face corner)) :=
  congrArg (fun values : PrimitiveValues 3 => (values edge.last - values edge.first : Canonical))
    (prepare_get caps primitives cornerBanks row edge.source)

end PrimitiveCornerTables
end Caps
end LiftedMeshes.VertexPreparation.Collars
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
