module

public import Purelib.Curves.Superelliptic.Branches.OuterWall.FanChild

/-! # The ordinary host of the retained fan -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open PuncturedFaces
open Purelib.Riemann.Branches.ClearSheetContinuation
open Purelib.RootIsolation
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Polynomial
open Purelib.Data.Fin.Product
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (SourceEdge)
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes.Refinement
open Exteriors.Sewing.Vertices.Meshes (Incidence)
open Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
open ParameterPath.Polygon
open Collar.SeparatedBalancedPreparation (PreparedCap)

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary

namespace CollarPreparation

variable {sheets : Nat} {DegreeShape : Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original} {faces : PuncturedFaces domains.val.bank}
  {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges} {refined : CellMeshes.Refinement cells}
  {exteriors : CellMeshes.Refinement.Exteriors refined} {neighbors : faces.HoleNeighborBank}
  {hole : Fin faces.holes.length} {sewing : exteriors.Sewing} {vertices : CellMeshes.Refinement.VertexBank refined}
  {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole} {common : Nat}
  {fine : CellMeshes.Refinement cells (cells.depth + common)}
  {fineExteriors : CellMeshes.Refinement.Exteriors fine} {fineSewing : fineExteriors.Sewing}
  {fineVertices : CellMeshes.Refinement.VertexBank fine} {start : Nat} {requested : Fraction.Rational}
  {square : Purelib.Geometry.Rational.Box} {fineIdentified : fineSewing.Vertices fineVertices} {blockCount : Nat}
  {blockSizes : Nat → Nat} {blockTotal : Nat} {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes}
  {block : Fin blockCount}

set_option cleanup.letToHave false in
/-- Read the original ordinary source of the selected outer fan of this retained cap.

The entry reads its saved spatial refinement and occurrence word on
the supplied ordinary incidence.
-/
@[expose] public def outerFanHostSource
    (row : CollarPreparation boundary identified start requested square)
    {blockSize_eq : row.geometry.collar.count = blockSizes block.val}
    (cap : PreparedCap row.geometry common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (index : Fin row.geometry.collar.count) (fan : Fin (cap.interior + 1))
    {meshes : fineIdentified.Meshes} (assembly : Incidence meshes) :
    SourceEdge assembly.count :=
  let geometry := row.geometry
  let polygon := geometry.polygon
  let collar := geometry.collar
  let outer := cap.subdivisionTail
  let entry := BoundaryCurve.OuterSubdivision.fanEntry polygon collar cap.stages.interior outer.indexed index fan
  entry.hostSource outer.spatial outer.words assembly

end CollarPreparation

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
