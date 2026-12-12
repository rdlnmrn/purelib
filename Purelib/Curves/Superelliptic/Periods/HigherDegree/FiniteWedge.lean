module

public import Purelib.Curves.Superelliptic.Branches.OuterWall.FanChild.HostSource
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.OuterFanWedge
import Purelib.Curves.Superelliptic.Periods.HigherDegree.SourceWedgeFaces
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Topology.Surface.Sewing.SewnPrimitiveFaces
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.FixedSlopeSources
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.OuterFanWedgeClocks
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.SourceWedgeCapContacts
import Purelib.Data.Fin.Cyclic.Successor

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! # Finite-region (ordinary and branch-cap) dyadic wedge bounds for a pair of differentials -/

namespace Purelib.Curves.Superelliptic.Periods.HigherDegree

section

open Purelib
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Integration.InverseModel
open Purelib.Roots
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

end

section

open Purelib
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Integration.InverseModel
open Purelib.Roots
open Purelib.Topology.Polygon.Stokes (PrimitivePoint)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveFaces (corner)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid (LiftedMeshes)
open BranchGrid.Framed (FixedSlopeFrame)
open BranchGrid.LiftedMeshes.VertexPreparation (Collars)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars (Caps)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars.Caps (FixedSlopeTables rowTriangles)
open BranchGrid.PuncturedFaces.CellMeshes (InverseSources)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement (Coordinates)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Coordinates (LeafModels LeafPrimitives)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle
open BranchOverlaps.ParameterPath.Polygon.Collar.SeparatedBalancedPreparation (FaceQuery)

set_option cleanup.letToHave false in
/-- Convert an existential `PreparedCapOuterFanDefect` depth into the native-source `dyadicDefectOf` bound
needed by `finiteRegion_sourceWedge` (zero `Perimeter`/`Closure`/`Disk`/`SinglePolygon` binders). -/
public theorem outerFan_bound_of_depth
    {sheets : Nat} {curve : Curve sheets}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    {original : BranchGrid neighborhoods higher} (frame : FixedSlopeFrame original)
    {preparedMeshes : LiftedMeshes frame.domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
    {realized : preparedMeshes.VertexPreparation}
    {collarStart : Nat} {collarRequest : Rational}
    {squareAt : Fin preparedMeshes.faces.holes.length → Box}
    {collars : Collars (domains := frame.domains) realized collarStart collarRequest squareAt}
    {fine : collars.Refinement}
    {fineRealized : preparedMeshes.VertexPreparation ⟨preparedMeshes.cells.depth + fine.1, fine.2.val⟩}
    (caps : Caps collars fine fineRealized)
    (assembly : BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes.Incidence
      fineRealized.meshes)
    {ordinaryCoordinates : Coordinates fine.2.val}
    {ordinaryPolynomial : CoefficientPolynomial}
    {constants : InverseRootComparison.Power.MismatchConstants ⟨sheets, neighborhoods.sheetsPositive⟩}
    {ceiling : {value : Rational //
      value = InverseRootPolynomial.Power.threshold ⟨sheets, neighborhoods.sheetsPositive⟩ ∧ 0 < value}}
    {sources : InverseSources preparedMeshes.cells ordinaryPolynomial constants ceiling}
    {current modelStart ordStage : Nat}
    (models : LeafModels (curve := curve) (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      ordinaryCoordinates sources current modelStart)
    {firstCoeffs lastCoeffs : GaussianVector curve.differentialDimension}
    (firstRows : curve.RowPolynomials firstCoeffs) (lastRows : curve.RowPolynomials lastCoeffs)
    (firstOrd : LeafPrimitives (curve := curve) (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      (refined := fine.2.val) (coordinates := ordinaryCoordinates) (sources := sources) firstRows models ordStage)
    (lastOrd : LeafPrimitives (curve := curve) (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      (refined := fine.2.val) (coordinates := ordinaryCoordinates) (sources := sources) lastRows models ordStage)
    {capSample capDepth : Nat}
    (leftTbl : FixedSlopeTables frame caps firstRows capSample capDepth)
    (rightTbl : FixedSlopeTables frame caps lastRows capSample capDepth)
    (hPrimL : ∀ hole : Fin preparedMeshes.faces.holes.length,
      (leftTbl.get hole).2.primitive.value =
        ((frame.get (preparedMeshes.faces.holes[hole.val]'hole.isLt).index).support.prepareCornerPrimitive
          firstRows capDepth).1.value)
    (hPrimR : ∀ hole : Fin preparedMeshes.faces.holes.length,
      (rightTbl.get hole).2.primitive.value =
        ((frame.get (preparedMeshes.faces.holes[hole.val]'hole.isLt).index).support.prepareCornerPrimitive
          lastRows capDepth).1.value)
    (t : Rational)
    (hFanDepth : ∃ d0 : Nat, ∀ d, d0 ≤ d →
      ∀ (capFamily : Fin caps.counts.count)
        (index : Fin (collars.2.2.get
          (Fin.cast caps.counts.count_eq capFamily)).geometry.collar.count)
        (fan : Fin ((caps.get (Fin.cast caps.counts.count_eq capFamily)).interior + 1)),
        let hole := Fin.cast caps.counts.count_eq capFamily
        let branch := (preparedMeshes.faces.holes[hole.val]'hole.isLt).index
        @PreparedCapOuterFanDefect sheets curve neighborhoods higher original frame.domains preparedMeshes.faces
          preparedMeshes.frames preparedMeshes.edges preparedMeshes.cells preparedMeshes.refined realized.sewn.1
          collars.1 hole realized.sewn.2 realized.vertices realized.identified (collars.2.1.get hole)
          (collars.2.2.get hole).continuations (collars.2.2.get hole).lift (collars.2.2.get hole).packet.1
          fine.1 fine.2.val fineRealized.sewn.1 fineRealized.sewn.2 fineRealized.vertices
          (collars.2.2.get hole).packet.2 collarStart collarRequest (squareAt hole) (collars.2.2.get hole).overlaps
          fineRealized.identified caps.counts.count caps.counts.sizes caps.counts.total caps.counts.total_eq
          (Fin.cast caps.counts.count_eq.symm hole) (collars.2.2.get hole).geometry
          (caps.counts.size_eq hole).symm (caps.get hole) ordinaryCoordinates ordinaryPolynomial constants ceiling
          sources current modelStart models firstCoeffs lastCoeffs firstRows lastRows (leftTbl.1.get hole) index fan
          (frame.get branch).1.val (frame.get branch).support ordStage firstOrd lastOrd capDepth capSample d t) :
    let ordRead (f : Fin assembly.count) (w : Canonical) : PrimitivePoint :=
      ⟨(firstOrd.facePolynomial assembly f).eval w, (lastOrd.facePolynomial assembly f).eval w⟩
    let capRead (r : Fin caps.counts.count) (_ : Fin (rowTriangles fineRealized caps r).length)
        (w : Canonical) : PrimitivePoint :=
      let hole := Fin.cast caps.counts.count_eq r
      ⟨(leftTbl.get hole).2.primitive.value.eval w, (rightTbl.get hole).2.primitive.value.eval w⟩
    let ordPt (f : Fin assembly.count) (s : Fin 3) : Canonical :=
      fineRealized.vertices.coordinate (corner (assembly.triangulation.faces f) s)
    let capPt (r : Fin caps.counts.count) (face : Fin (rowTriangles fineRealized caps r).length) (s : Fin 3) :
        Canonical :=
      let hole := Fin.cast caps.counts.count_eq r
      FaceQuery.chartParameter (collars.2.2.get hole).geometry (caps.get hole)
        (FaceQuery.CornerBank.queries (collars.2.2.get hole).geometry (caps.get hole) (leftTbl.1.get hole) face s)
        capSample
    ∃ dFan : Nat, ∀ d, dFan ≤ d →
      ∀ (capFamily : Fin caps.counts.count)
        (index : Fin (collars.2.2.get
          (Fin.cast caps.counts.count_eq capFamily)).geometry.collar.count)
        (fan : Fin ((caps.get (Fin.cast caps.counts.count_eq capFamily)).interior + 1)),
        let hole := Fin.cast caps.counts.count_eq capFamily
        let cap := caps.get hole
        normSq (dyadicDefectOf ordRead ordPt d ((collars.2.2.get hole).outerFanHostSource cap index fan assembly) +
          dyadicDefectOf (capRead capFamily) (capPt capFamily) d ⟨cap.annularIndex index fan.castSucc, 0, 1⟩) ≤ t :=
  hFanDepth.elim fun dFan hdFan => ⟨dFan, fun d hD capFamily index fan =>
    let hole := Fin.cast caps.counts.count_eq capFamily
    let cap := caps.get hole
    let branch := (preparedMeshes.faces.holes[hole.val]'hole.isLt).index
    @outerFanNative_defect_le sheets curve neighborhoods higher original frame.domains preparedMeshes.faces
      preparedMeshes.frames preparedMeshes.edges preparedMeshes.cells preparedMeshes.refined realized.sewn.1
      collars.1 hole realized.sewn.2 realized.vertices realized.identified (collars.2.1.get hole)
      collarStart collarRequest (squareAt hole) (collars.2.2.get hole)
      fine.1 fine.2.val fineRealized.sewn.1 fineRealized.sewn.2 fineRealized.vertices fineRealized.identified
      fineRealized.meshes caps.counts.count caps.counts.sizes caps.counts.total caps.counts.total_eq
      (Fin.cast caps.counts.count_eq.symm hole) (caps.counts.size_eq hole).symm cap
      ordinaryCoordinates ordinaryPolynomial constants ceiling sources
      current modelStart ordStage capDepth capSample models firstCoeffs lastCoeffs
      firstRows lastRows firstOrd lastOrd assembly (leftTbl.1.get hole) index fan
      (frame.get branch).1.val (frame.get branch).support
      (leftTbl.get hole).2.primitive.value (rightTbl.get hole).2.primitive.value
      (hPrimL hole) (hPrimR hole) d t (hdFan d hD capFamily index fan)⟩

end

section

open Purelib
open Purelib.Data.Fin.Cyclic.Successor (cyclicSuccessor)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate.DensePrimitive (dyadicTriangleBoundaryWedge)
open Purelib.Integration.InverseModel
open Purelib.Roots
open Purelib.Topology.Polygon.Stokes (PrimitivePoint triangleWedgeArea)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (SourceContact SourceEdge)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveFaces (corner)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid (LiftedMeshes)
open BranchGrid.Framed (FixedSlopeFrame)
open BranchGrid.LiftedMeshes.VertexPreparation (Collars)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars (Caps)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars.Caps
  (AttachmentPreparation FixedSlopeSupportRadii rowTriangles)
open BranchGrid.PuncturedFaces.CellMeshes (InverseSources)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement (Coordinates Exteriors)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Coordinates
  (LeafModels LeafPrimitives LeafRefinements)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle
open BranchOverlaps.ParameterPath.Polygon.Collar.SeparatedBalancedPreparation (FaceQuery)

set_option cleanup.letToHave false in
/-- All finite-region (ordinary + cap + outer-fan) dyadic face and contact wedge bounds at a paid stage
(zero `BoundaryGrid`/`RootProducts`/`Perimeter`/`Closure`/`SinglePolygon`/`ContactBank` binders). -/
public theorem finiteRegion_sourceWedge
    {sheets : Nat} {curve : Curve sheets}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    {original : BranchGrid neighborhoods higher} (frame : FixedSlopeFrame original)
    {prepared : LiftedMeshes frame.domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
    {realized : prepared.VertexPreparation} {collarStart : Nat} {collarRequest : Rational}
    {squareAt : Fin prepared.faces.holes.length → Box}
    (collars : Collars (domains := frame.domains) realized collarStart collarRequest squareAt)
    {fine : collars.Refinement}
    {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
    (caps : Caps collars fine fineRealized)
    (radiusBound : FixedSlopeSupportRadii frame collars)
    (attached : AttachmentPreparation fineRealized caps)
    {fineCoords : Coordinates fine.2.val}
    {ordinaryPolynomial : CoefficientPolynomial}
    {constants : InverseRootComparison.Power.MismatchConstants ⟨sheets, neighborhoods.sheetsPositive⟩}
    {ceiling : {value : Rational //
      value = InverseRootPolynomial.Power.threshold ⟨sheets, neighborhoods.sheetsPositive⟩ ∧ 0 < value}}
    {sources : InverseSources prepared.cells ordinaryPolynomial constants ceiling}
    {current modelStart : Nat}
    (models : LeafModels (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      fineCoords sources current modelStart)
    (ordered : sources.depth ≤ prepared.cells.depth + fine.1)
    (internal : fineCoords.InternalContacts)
    {retained : Exteriors.Sewing.Coordinates fineRealized.sewn.2 fineCoords}
    (exterior : Exteriors.Sewing.Contacts fineRealized.sewn.2 fineCoords retained)
    (banks : caps.CornerBanks)
    {firstCoeffs lastCoeffs : GaussianVector curve.differentialDimension}
    (firstRows : curve.RowPolynomials firstCoeffs) (lastRows : curve.RowPolynomials lastCoeffs)
    {ordTol : Rational} (ordTolPos : 0 < ordTol)
    (ordPaid : LeafRefinements (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) models ordTol)
    (firstOrd : LeafPrimitives (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) firstRows models ordPaid.stage)
    (lastOrd : LeafPrimitives (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) lastRows models ordPaid.stage)
    (capSample capDepth : Nat)
    (t : Rational) (htPos : 0 < t)
    (hOrdContact : ordTol ≤ (ordContactTolerance (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      models firstRows lastRows attached.assembly internal exterior t htPos).val)
    (hOrdTol : ordTol ≤ (prepareOuterFanWedgeSchedule frame collars caps models
      firstRows lastRows banks t htPos).ordTol)
    (hCapRef : capRefDepth frame firstRows lastRows t htPos ≤ capDepth)
    (hFanCap : (prepareOuterFanWedgeSchedule frame collars caps models firstRows lastRows banks t htPos).capDepth ≤
      capDepth)
    (hFanEnd : (prepareOuterFanWedgeSchedule frame collars caps models firstRows lastRows banks t htPos).endStage ≤
      capSample)
    (hCapGap : capRowGapStage frame caps banks firstRows lastRows t htPos ≤ capSample) :
    let leftTbl := prepareFixedSlopeTablesOnBanks frame caps banks radiusBound firstRows capSample capDepth
    let rightTbl := prepareFixedSlopeTablesOnBanks frame caps banks radiusBound lastRows capSample capDepth
    let ordRead (f : Fin attached.assembly.count) (w : Canonical) : PrimitivePoint :=
      ⟨(firstOrd.facePolynomial attached.assembly f).eval w, (lastOrd.facePolynomial attached.assembly f).eval w⟩
    let capRead (r : Fin caps.counts.count) (_ : Fin (rowTriangles fineRealized caps r).length)
        (w : Canonical) : PrimitivePoint :=
      let hole := Fin.cast caps.counts.count_eq r
      ⟨(leftTbl.get hole).2.primitive.value.eval w, (rightTbl.get hole).2.primitive.value.eval w⟩
    let ordPt (f : Fin attached.assembly.count) (s : Fin 3) : Canonical :=
      fineRealized.vertices.coordinate (corner (attached.assembly.triangulation.faces f) s)
    let capPt (r : Fin caps.counts.count) (face : Fin (rowTriangles fineRealized caps r).length) (s : Fin 3) :
        Canonical :=
      let hole := Fin.cast caps.counts.count_eq r
      FaceQuery.chartParameter (collars.2.2.get hole).geometry (caps.get hole)
        (FaceQuery.CornerBank.queries (collars.2.2.get hole).geometry (caps.get hole) (banks.get hole) face s)
        capSample
    let dOrd := ordFaceDepth (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      models firstRows lastRows attached.assembly t htPos
    let dCap := capFaceAndRowDepth frame firstRows lastRows t htPos
    (∀ d, dOrd ≤ d → ∀ i : Fin attached.assembly.count,
      triangleWedgeArea ⟨firstOrd.cornerValues attached.assembly i 0, lastOrd.cornerValues attached.assembly i 0⟩
        ⟨firstOrd.cornerValues attached.assembly i 1, lastOrd.cornerValues attached.assembly i 1⟩
        ⟨firstOrd.cornerValues attached.assembly i 2, lastOrd.cornerValues attached.assembly i 2⟩ =
        triangleWedgeArea (ordRead i (ordPt i 0)) (ordRead i (ordPt i 1)) (ordRead i (ordPt i 2)) ∧
      normSq (dyadicTriangleBoundaryWedge (ordRead i) (ordPt i 0) (ordPt i 1) (ordPt i 2) d) ≤ t) ∧
    (∀ d, dCap ≤ d → ∀ (r : Fin caps.counts.count) (i : Fin (rowTriangles fineRealized caps r).length),
      triangleWedgeArea ⟨leftTbl.primitiveTables.get r i 0, rightTbl.primitiveTables.get r i 0⟩
        ⟨leftTbl.primitiveTables.get r i 1, rightTbl.primitiveTables.get r i 1⟩
        ⟨leftTbl.primitiveTables.get r i 2, rightTbl.primitiveTables.get r i 2⟩ =
        triangleWedgeArea (capRead r i (capPt r i 0)) (capRead r i (capPt r i 1)) (capRead r i (capPt r i 2)) ∧
      normSq (dyadicTriangleBoundaryWedge (capRead r i) (capPt r i 0) (capPt r i 1) (capPt r i 2) d) ≤ t) ∧
    (∀ d (c : SourceContact attached.assembly.triangulation.faces),
      c.left.last = cyclicSuccessor (by decide) c.left.first ∧
        c.right.last = cyclicSuccessor (by decide) c.right.first →
      normSq (dyadicDefectOf ordRead ordPt d c.left + dyadicDefectOf ordRead ordPt d c.right) ≤ t) ∧
    (∀ d, dCap ≤ d → ∀ (c : SourceContact attached.family.attachment.indexed.faces),
      attached.assembly.count ≤ c.left.source.val → attached.assembly.count ≤ c.right.source.val →
      c.left.last = cyclicSuccessor (by decide) c.left.first ∧
        c.right.last = cyclicSuccessor (by decide) c.right.first →
      ∃ (row : Fin caps.counts.count) (e1 e2 : SourceEdge (rowTriangles fineRealized caps row).length),
        c.left = attached.family.embedSource (.inr ⟨row, e1⟩) ∧
        c.right = attached.family.embedSource (.inr ⟨row, e2⟩) ∧
        normSq (dyadicDefectOf (capRead row) (capPt row) d e1 +
          dyadicDefectOf (capRead row) (capPt row) d e2) ≤ t) ∧
    (∃ dFan : Nat, ∀ d, dFan ≤ d →
      ∀ (r : Fin caps.counts.count)
        (i : Fin (collars.2.2.get
          (Fin.cast caps.counts.count_eq r)).geometry.collar.count)
        (k : Fin ((caps.get (Fin.cast caps.counts.count_eq r)).interior + 1)),
        let hole := Fin.cast caps.counts.count_eq r
        let cap := caps.get hole
        normSq (dyadicDefectOf ordRead ordPt d ((collars.2.2.get hole).outerFanHostSource cap i k attached.assembly) +
          dyadicDefectOf (capRead r) (capPt r) d ⟨cap.annularIndex i k.castSucc, 0, 1⟩) ≤ t) := by
  intro leftTbl rightTbl ordRead capRead ordPt capPt dOrd dCap
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact fun d hD i => ordFace_wedge_readback (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      firstOrd lastOrd attached.assembly ordered t htPos d hD i
  · exact fun d hD r i => capFace_wedge_readback frame caps firstRows lastRows t htPos
      leftTbl rightTbl rfl hCapRef d hD r i
  · intro d c hCyc
    exact (congrArg (fun x => normSq x ≤ t)
      (congrArg₂ (· + ·) (dyadicDefectOf_eq ordRead ordPt d c.left)
        (dyadicDefectOf_eq ordRead ordPt d c.right))).mpr
      (ordContact_defect_le (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
        models firstRows lastRows attached.assembly ordered internal exterior t htPos ordTolPos hOrdContact
        ordPaid firstOrd lastOrd c hCyc d)
  · exact fun d hD c hOL hOR hCyc => capContacts_witness frame caps firstRows lastRows attached
      leftTbl rightTbl t htPos hCapRef hCapGap d hD c hOL hOR hCyc
  · exact outerFan_bound_of_depth frame caps attached.assembly models firstRows lastRows firstOrd lastOrd
      leftTbl rightTbl
      (fun h => congrArg (·.value)
        (prepareFixedSlopeRowsOnBanks_primitive frame caps banks radiusBound firstRows capSample capDepth h))
      (fun h => congrArg (·.value)
        (prepareFixedSlopeRowsOnBanks_primitive frame caps banks radiusBound lastRows capSample capDepth h))
      t (outerFanWedge_exists_depth frame collars caps models firstRows lastRows radiusBound attached ordered
        banks t htPos ordPaid ordTolPos firstOrd lastOrd capSample capDepth leftTbl.2 hOrdTol hFanCap hFanEnd)

end

end Purelib.Curves.Superelliptic.Periods.HigherDegree
