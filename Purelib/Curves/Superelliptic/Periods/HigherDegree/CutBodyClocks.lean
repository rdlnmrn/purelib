module

public import Purelib.Curves.Superelliptic.Branches.Caps.CornerTables.FixedSlope.Selection
public import Purelib.Curves.Superelliptic.Branches.Collars.Paid
public import Purelib.Curves.Superelliptic.Branches.Grid.Frame.Residual.FixedSlope
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.BaseFrame
import Purelib.Curves.Superelliptic.Periods.HigherDegree.SurfaceCuts
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.ClosedCut
import Purelib.Curves.Superelliptic.Branches.Collars.Paid.FixedSlope

/-! # Atomic-argument mesh, radius, and cut-cycle wrappers on `ClosedCutBody` -/

namespace Purelib.Curves.Superelliptic.Periods.HigherDegree

open Purelib
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Topology.Surface.Cut.BoundaryWord (ClosedCutWord)
open Purelib.Topology.Surface.Sewing (SewingForest)
open Purelib.Topology.Surface.Sewing.SewingConnected.SewingForest (SinglePolygon)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid (LiftedMeshes)
open BranchGrid.Framed (ChartDomains FixedSlopeFrame)
open BranchGrid.LiftedMeshes.VertexPreparation (EnergyCollars)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars (Caps fixedSlope_radius_bound)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars.Caps (FixedSlopeSupportRadii FrameAttachment)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement (Coordinates)
open Purelib.Curves.Superelliptic.Charts.Infinity
open RootProducts
open RootProducts.ComponentCoordinates
open ReciprocalPreparation
open BoundaryGrid

/-- Pure-topology transport of `CyclePreparation` along an equality of closed-cut polygons. -/
public def transportCutCycles {v f : Nat} {t : Topology.Polygon.Stokes.Triangulation v f}
    {c1 c2 : (forest : SewingForest t.faces) × SinglePolygon forest}
    (h : c1 = c2)
    (cyc : ClosedCutWord.CyclePreparation c1.2.patch.cut.vertexLabels c1.2.patch.cut.boundary c1.2.patch.cut.anchor) :
    ClosedCutWord.CyclePreparation c2.2.patch.cut.vertexLabels c2.2.patch.cut.boundary c2.2.patch.cut.anchor :=
  h ▸ cyc

/-- Transporting `CyclePreparation` preserves the pivot count. -/
private theorem transportCutCycles_count {v f : Nat} {t : Topology.Polygon.Stokes.Triangulation v f}
    {c1 c2 : (forest : SewingForest t.faces) × SinglePolygon forest}
    (h : c1 = c2)
    (cyc : ClosedCutWord.CyclePreparation c1.2.patch.cut.vertexLabels c1.2.patch.cut.boundary c1.2.patch.cut.anchor) :
    (transportCutCycles h cyc).2.1.2.pivots.length = cyc.2.1.2.pivots.length := by
  cases h; rfl

attribute [local irreducible] transportCutCycles

/-- Atomic-argument wrapper for `congrArg meshOwnerAt sameOrdinary`. -/
public theorem sameMesh_of {sheets : Nat} {curve : Curve sheets}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    {products : RootProducts curve} {charts : ComponentCoordinates products}
    {refRows : curve.RowPolynomials (referenceCoefficients curve)}
    {saved : BoundaryGrid (prepareReciprocals charts refRows 3) neighborhoods higher 7}
    {domains : ChartDomains saved.source}
    {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
    {realized : prepared.VertexPreparation}
    (sameOrdinary : SameOrdinary saved saved.source domains ⟨prepared, realized⟩) :
    let Mesh := fun f : (base : BoundaryGrid.Source neighborhoods higher) × BoundaryGrid.Framing base =>
      BoundaryGrid.Meshes f.2
    (⟨⟨saved.source, saved.framed⟩, saved.meshes⟩ : Sigma Mesh) = ⟨⟨saved.source, domains.val⟩, prepared⟩ :=
  congrArg meshOwnerAt sameOrdinary

/-- Atomic-argument wrapper for `fixedSlope_radius_bound`. -/
public theorem radiusBound_of {sheets : Nat} {curve : Curve sheets}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    {original : BranchGrid neighborhoods higher}
    (frame : FixedSlopeFrame original)
    {prepared : LiftedMeshes frame.domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
    {realized : prepared.VertexPreparation}
    {slope reserve : Fin curve.polynomial.natDegree → Rational}
    (energyCollars : EnergyCollars (domains := frame.domains) realized frame.paidAt 3 1 slope reserve) :
    FixedSlopeSupportRadii frame energyCollars.val :=
  fun hole => fixedSlope_radius_bound (frame := frame) energyCollars hole

/-- Atomic-argument wrapper for transported handle-cycle count from `ClosedCutBody`. -/
public theorem cutBody_cyclesCount_of {sheets : Nat} {curve : Curve sheets}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    {original : BranchGrid neighborhoods higher} {domains : ChartDomains original}
    {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
    {realized : prepared.VertexPreparation} {squareAt : Fin prepared.faces.holes.length → Geometry.Rational.Box}
    {collars : realized.Collars 3 1 squareAt} {fine : collars.Refinement}
    {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
    {caps : Caps collars fine fineRealized} {fineCoords : Coordinates fine.2.val}
    {attached : FrameAttachment fineRealized caps} {perimeter : attached.Perimeter}
    (closed : perimeter.Closure) (cutBody : ClosedCutBody fineCoords attached perimeter closed) :
    (@transportCutCycles _ _ closed.2.val.attachment.indexed.triangulation
      cutBody.closedCut.val (perimeter.prepareClosedCut closed fineCoords cutBody.finiteCut.2)
      cutBody.closedCut.property cutBody.cycles.val).2.1.2.pivots.length =
      curve.differentialDimension :=
  (@transportCutCycles_count _ _ closed.2.val.attachment.indexed.triangulation
    cutBody.closedCut.val (perimeter.prepareClosedCut closed fineCoords cutBody.finiteCut.2)
    cutBody.closedCut.property cutBody.cycles.val).trans cutBody.cycles.property

end Purelib.Curves.Superelliptic.Periods.HigherDegree
