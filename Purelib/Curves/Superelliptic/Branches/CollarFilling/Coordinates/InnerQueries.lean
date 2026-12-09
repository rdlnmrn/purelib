module

public import Purelib.Curves.Superelliptic.Branches.CollarFilling.PreparedCap
import Purelib.Curves.Superelliptic.Branches.PolygonCollar.InnerBoundary
import Purelib.Curves.Superelliptic.Branches.Holes.Overlap
import Purelib.Data.Fin.Family
import Purelib.Curves.Superelliptic.Charts.Branch.Cap

open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces
open Purelib.Polynomial.Dense.Gaussian

/-!
# Prepared queries of the original inner filling

The saved cap and local chart law determine a point at the supplied
original inner face and scalar clocks.
-/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.List
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Fin.Cyclic
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Purelib.RootIsolation
open Purelib.Riemann.Branches.ClearSheetContinuation
open Purelib.Topology.Polygon
open Purelib.Topology.Mesh
open Purelib.Topology.Mesh.IndexedQuadrilaterals
open Purelib.Topology.Surface.Sewing
open Purelib.Topology.Surface.Boundary
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes.Refinement (Exteriors)

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

namespace ParameterPath.Polygon

open BoundaryCurve
open Purelib.Data.Fin.Product
open Purelib.Data.Fin (addCases addCases_left addCases_right addCases_split)
open Purelib.Geometry.Rational.Polygon.Collar
open ParameterPath.SpatialRefinement (FineWords)
open Purelib.Topology.Surface.Sewing.SewingTree
open Purelib.Topology.Surface.Sewing.PolygonSewing.PolygonStokes (BoundarySplit)

namespace Collar.SeparatedBalancedPreparation

open LiftedMeshes.VertexPreparation.Collars (LabelRow)

variable {sheets : Nat}
  {DegreeShape : Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original} {faces : PuncturedFaces domains.val.bank}
  {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : CellMeshes.Refinement cells}
  {exteriors : CellMeshes.Refinement.Exteriors refined}
  {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
  {sewing : exteriors.Sewing} {vertices : CellMeshes.Refinement.VertexBank refined}
  {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
  {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {base : Fin sheets}
  {common : Nat} {fine : CellMeshes.Refinement cells (cells.depth + common)}
  {fineExteriors : CellMeshes.Refinement.Exteriors fine}
  {fineSewing : fineExteriors.Sewing}
  {fineVertices : CellMeshes.Refinement.VertexBank fine}
  {cycle : lifted.Cycle base} {start : Nat}

namespace PreparedCapAt

variable {square : Geometry.Rational.Box} {overlaps : BranchOverlaps cycle start square}
  {budget : Fraction.Rational} {path : ParameterPath overlaps budget}
  {polygon : Polygon path} {directions : polygon.CornerDirections} {collar : Collar polygon directions}
  {fineIdentified : fineSewing.Vertices fineVertices}
  {blockCount : Nat} {blockSizes : Nat → Nat} {blockTotal : Nat}
  {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes} {block : Fin blockCount}
  {blockSize_eq : collar.count = blockSizes block.val}

/-- The original saved filling's point query at its actual face and two scalar clocks. -/
@[expose] def InnerQuery
    (cap : PreparedCapAt path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (face : Fin (collar.count - 3 + 1)) (outer inner : Fraction.Rational) : Type 1 :=
  let filled := cap.subdivisionTail.fillingTail.inner.2
  PSigma fun inside : (overlaps.cap.neighborhoods.box (faces.holes[hole.val]'hole.isLt).index).Contains
      (InnerFilling.facePoint polygon collar filled face outer inner) =>
    Cap.Point overlaps.cap.neighborhoods (faces.holes[hole.val]'hole.isLt).index
      (InnerFilling.facePoint polygon collar filled face outer inner) inside

/-- Prepare the original filling point from the same actual cap and retained local chart law. -/
private def prepareInnerAt
    (cap : PreparedCapAt path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (charted : ChartContains polygon collar) (face : Fin (collar.count - 3 + 1))
    (outer inner : Fraction.Rational) (outerUnit : 0 ≤ outer ∧ outer ≤ 1)
    (innerUnit : 0 ≤ inner ∧ inner ≤ 1) : InnerQuery cap face outer inner :=
  InnerFilling.prepareFace (requested := budget) (path := path) overlaps polygon collar
    cap.subdivisionTail.fillingTail.inner.2 charted face outer inner outerUnit innerUnit

end PreparedCapAt

variable {requested : Fraction.Rational}
  {square : Geometry.Rational.Box} {overlaps : BranchOverlaps cycle start square}
  {fineIdentified : fineSewing.Vertices fineVertices}
  {blockCount : Nat} {blockSizes : Nat → Nat} {blockTotal : Nat}
  {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes} {block : Fin blockCount}

/-- An original inner-face query retains the same Cap.Point at its original successful filling. -/
@[expose] def InnerQuery
    (G : SeparatedBalancedPreparation cycle overlaps requested)
    {blockSize_eq : G.collar.count = blockSizes block.val}
    (cap : PreparedCap G common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (face : Fin (G.collar.count - 3 + 1))
    (outer inner : Fraction.Rational) : Type 1 :=
  PreparedCapAt.InnerQuery cap face outer inner

/-- Prepare an original inner-face reading using the automatic collar's internally retained chart certificate. -/
def prepareInnerQuery
    (G : SeparatedBalancedPreparation cycle overlaps requested)
    {blockSize_eq : G.collar.count = blockSizes block.val}
    (cap : PreparedCap G common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (face : Fin (G.collar.count - 3 + 1))
    (outer inner : Fraction.Rational)
    (outerUnit : 0 ≤ outer ∧ outer ≤ 1) (innerUnit : 0 ≤ inner ∧ inner ≤ 1) :
    InnerQuery G cap face outer inner :=
  let polygon := G.polygon
  let directions := G.directions
  let collar := G.collar
  have original : ChartContains polygon G.result.1.val := G.result.1.property.2.2.2.1
  have charted : ChartContains polygon collar :=
    Eq.mp (congrArg (fun actual : Collar polygon directions => ChartContains polygon actual)
      G.result_collar) original
  PreparedCapAt.prepareInnerAt (budget := G.samplingPreparation.budget)
    (path := G.retainedPath) (polygon := polygon) (collar := collar)
    cap charted face outer inner outerUnit innerUnit

end Collar.SeparatedBalancedPreparation

end ParameterPath.Polygon

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

end
