module

public import Purelib.Curves.Superelliptic.Branches.OuterWall.FanChild.HostSource
import Purelib.Data.Fin.Cyclic.Successor

/-! # The ordinary host of the retained fan -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data.Fin.Cyclic.Successor (cyclicSuccessor)
open Purelib.Data
open Purelib.Data.Rat
open PuncturedFaces
open Purelib.RootIsolation
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes.Refinement
open Exteriors.Sewing.Vertices.Meshes (Incidence)
open Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
open ParameterPath.Polygon
open Collar.SeparatedBalancedPreparation (PreparedCap)

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary

namespace CollarPreparation

set_option cleanup.letToHave false in
/-- Closed statement that the retained outer fan's original host keeps its positive corner order. -/
@[expose] public def outerFanHostSource_cyclicStatement : Prop :=
  ∀ {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type} {curve : Curve sheets DegreeShape}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    {original : BranchGrid neighborhoods higher} {domains : ChartDomains original}
    {faces : PuncturedFaces domains.val.bank}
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
    (row : CollarPreparation boundary identified start requested square)
    {blockSize_eq : row.geometry.collar.count = blockSizes block.val}
    (cap : PreparedCap row.geometry common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (index : Fin row.geometry.collar.count) (fan : Fin (cap.interior + 1))
    {meshes : fineIdentified.Meshes} (assembly : Incidence meshes),
    let host := row.outerFanHostSource cap index fan assembly
    host.last = cyclicSuccessor (by decide) host.first

set_option cleanup.letToHave false in
/-- The retained outer fan's original host keeps its positive corner order. -/
public theorem outerFanHostSource_cyclic : outerFanHostSource_cyclicStatement := by
  intro _sheets _DegreeShape _curve _neighborhoods _higher _original _domains _faces _frames _edges _cells _refined
    _exteriors _neighbors _hole _sewing _vertices _identified _boundary _common _fine _fineExteriors _fineSewing
    _fineVertices _start _requested _square _fineIdentified _blockCount _blockSizes _blockTotal _blockTotal_eq _block
    row _blockSize_eq cap index fan _meshes assembly _host
  let geometry := row.geometry
  let polygon := geometry.polygon
  let collar := geometry.collar
  let outer := cap.subdivisionTail
  let entry := BoundaryCurve.OuterSubdivision.fanEntry polygon collar cap.stages.interior outer.indexed index fan
  exact entry.hostSource_cyclic outer.spatial outer.words assembly

end CollarPreparation

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
