module

public import Purelib.Curves.Superelliptic.Branches.OuterWall.FanChild.HostSource
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.OuterFanWedge
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.SourceWedgeFaces
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Topology.Surface.Sewing.SewnPrimitiveFaces

/-! # Per-boundary dyadic wedge contact bounds for ordinary–cap outer fans -/

namespace Purelib.Curves.Superelliptic.Periods.HigherDegree

open Purelib
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Riemann.Normalization
open Purelib.RootIsolation
open Purelib.Topology.Polygon.Stokes (PrimitivePoint)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveFaces (corner)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid (PuncturedFaces)
open BranchGrid.Framed (ChartDomains)
open BranchGrid.PuncturedFaces.CellMeshes (InverseSources Refinement)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement (Coordinates Exteriors VertexBank)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Coordinates (LeafModels LeafPrimitives)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes (Incidence)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary (CollarPreparation)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle
open BranchOverlaps.ParameterPath.Polygon
open BranchOverlaps.ParameterPath.Polygon.Collar (SeparatedBalancedPreparation)
open BranchOverlaps.ParameterPath.Polygon.Collar.SeparatedBalancedPreparation
  (AnnularQuery FaceQuery PreparedCap PreparedCapAt)
open BranchOverlaps.ParameterPath.SpatialRefinement (FineWords)

attribute [local irreducible]
  SeparatedBalancedPreparation.localPreparation
  PreparedCapAt.triangles
  PreparedCapAt.indexed
  PreparedCapAt.subdivisionTail
  PreparedCapAt.annularIndex
  FaceQuery
  FaceQuery.CornerBank
  FaceQuery.chartParameter
  LeafPrimitives.facePolynomial
  FineWords.get

set_option cleanup.letToHave false in
/-- Closed statement for the native-chart outer-fan dyadic wedge bound on a plain `CollarPreparation` and
`PreparedCap`. -/
@[expose] public def outerFanNative_defect_leStatement : Prop :=
  ∀ {sheets : Nat} {curve : Curve sheets} {neighborhoods : Neighborhoods curve}
    {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
    {domains : ChartDomains original} {faces : PuncturedFaces domains.val.bank}
    {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
    {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
    {refined : Refinement cells} {exteriors : Exteriors refined}
    {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
    {sewing : exteriors.Sewing} {vertices : VertexBank refined}
    {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
    {start : Nat} {requested : Rational} {square : Box}
    (row : CollarPreparation boundary identified start requested square)
    {common : Nat} {fine : Refinement cells (cells.depth + common)}
    {fineExteriors : Exteriors fine} {fineSewing : fineExteriors.Sewing}
    {fineVertices : VertexBank fine}
    {fineIdentified : fineSewing.Vertices fineVertices} {meshes : fineIdentified.Meshes}
    {blockCount : Nat} {blockSizes : Nat → Nat} {blockTotal : Nat}
    {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes} {block : Fin blockCount}
    {blockSize_eq : row.geometry.collar.count = blockSizes block.val}
    (cap : PreparedCap row.geometry common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    {coordinates : Coordinates fine} {savedPolynomial : CoefficientPolynomial}
    {constants : InverseRootComparison.Power.MismatchConstants ⟨sheets, neighborhoods.sheetsPositive⟩}
    {ceiling : {value : Rational //
      value = InverseRootPolynomial.Power.threshold ⟨sheets, neighborhoods.sheetsPositive⟩ ∧ 0 < value}}
    {sources : InverseSources cells savedPolynomial constants ceiling}
    {current modelStart ordStage capDepth sampleStage : Nat}
    (models : LeafModels (curve := curve) (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      coordinates sources current modelStart)
    {firstCoeffs lastCoeffs : GaussianVector curve.differentialDimension}
    (firstRows : curve.RowPolynomials firstCoeffs) (lastRows : curve.RowPolynomials lastCoeffs)
    (firstOrd : LeafPrimitives (curve := curve) (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      (refined := fine) (coordinates := coordinates) (sources := sources) firstRows models ordStage)
    (lastOrd : LeafPrimitives (curve := curve) (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      (refined := fine) (coordinates := coordinates) (sources := sources) lastRows models ordStage)
    (assembly : Incidence meshes)
    (bank : FaceQuery.CornerBank row.geometry cap)
    (index : Fin row.geometry.collar.count) (fan : Fin (cap.interior + 1))
    {branchSource : Cap neighborhoods (faces.holes[hole.val]'hole.isLt).index}
    (support : branchSource.FixedSlopeSupport higher)
    (leftPoly rightPoly : CoefficientPolynomial),
    leftPoly = (support.prepareCornerPrimitive firstRows capDepth).1.value →
    rightPoly = (support.prepareCornerPrimitive lastRows capDepth).1.value →
    ∀ (d : Nat) (target : Rational),
      PreparedCapOuterFanDefect row.geometry cap models firstRows lastRows bank index fan support
        firstOrd lastOrd capDepth sampleStage d target →
      let ordRead (f : Fin assembly.count) (w : Canonical) : PrimitivePoint :=
        ⟨(firstOrd.facePolynomial assembly f).eval w, (lastOrd.facePolynomial assembly f).eval w⟩
      let capRead (_ : Fin cap.triangles.length) (w : Canonical) : PrimitivePoint :=
        ⟨leftPoly.eval w, rightPoly.eval w⟩
      let ordPt (f : Fin assembly.count) (s : Fin 3) : Canonical :=
        fineVertices.coordinate (corner (assembly.triangulation.faces f) s)
      let capPt (face : Fin cap.triangles.length) (s : Fin 3) : Canonical :=
        FaceQuery.chartParameter row.geometry cap
          (FaceQuery.CornerBank.queries row.geometry cap bank face s) sampleStage
      normSq (dyadicDefectOf ordRead ordPt d (row.outerFanHostSource cap index fan assembly) +
        dyadicDefectOf capRead capPt d ⟨cap.annularIndex index fan.castSucc, 0, 1⟩) ≤ target

set_option cleanup.letToHave false in
/-- Native-chart outer-fan dyadic wedge bound on a plain `CollarPreparation` and `PreparedCap`
(zero `Collars`/`Caps`/`FixedSlopeFrame`/`FixedSlopeTables`/`AttachmentPreparation` binders). -/
public theorem outerFanNative_defect_le : outerFanNative_defect_leStatement :=
  fun {_ _ _ _ _ _ _ _ _ _} {_ _ _ _ _ _ _ boundary _ _ _} row
    {_ _ _ _ _ _ _ _ _ _ _ _ _} cap {_ _ _ _ _ _ _ _ capDepth sampleStage} models
    {_ _} firstRows lastRows firstOrd lastOrd assembly bank index fan
    {_} support leftPoly rightPoly hPrimL hPrimR d target hOuterFanAt =>
    let G := row.geometry
    let entry := AnnularQuery.fanEntry G cap index fan
    let outer := cap.subdivisionTail
    let selected := outer.words.get (BoundaryCurve.row G.polygon entry.parent.index)
    let globalPos := Fin.cast (FineWords.spatial_count outer.words).symm (entry.spatialIndex outer.spatial)
    let cell := (boundary.occurrence selected.source.position).face
    let host := selected.hosts.get (Fin.cast selected.hosts_count.symm globalPos)
    let capRead (_ : Fin cap.triangles.length) (w : Canonical) : PrimitivePoint :=
      ⟨leftPoly.eval w, rightPoly.eval w⟩
    let capPt (face : Fin cap.triangles.length) (s : Fin 3) : Canonical :=
      FaceQuery.chartParameter G cap (FaceQuery.CornerBank.queries G cap bank face s) sampleStage
    normSq_add_le_of_eq_swap
      ((dyadicDefectOf_eq capRead capPt d ⟨cap.annularIndex index fan.castSucc, 0, 1⟩).trans
        (dyadicEdgeWedge_pair_congr hPrimL hPrimR rfl rfl d))
      (ordDefect_sourceOfHost firstOrd lastOrd assembly cell host d)
      (PreparedCapOuterFanDefect.unpack G cap models firstRows lastRows bank index fan support firstOrd lastOrd
        capDepth sampleStage d target hOuterFanAt)

end Purelib.Curves.Superelliptic.Periods.HigherDegree
