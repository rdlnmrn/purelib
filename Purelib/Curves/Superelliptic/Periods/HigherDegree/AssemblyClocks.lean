module

public import Purelib.Curves.Superelliptic.Periods.HigherDegree.FreeCutStage
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.Linearity
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.SplitAssemble
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.UniformOrdinary
import Purelib.Data.Rat.Geometric.QuarterRadius

/-! # Pure `Type 0` assembly data, basis clock bundle, and non-beta peeling lemmas -/

namespace Purelib.Curves.Superelliptic.Periods.HigherDegree

open Purelib
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius quarterRadius_pos)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Topology.Polygon.Stokes (OrientedEdge OrientedTriangle Triangulation)
open Purelib.Topology.Surface.Boundary.BoundaryCaps (DiskClosure)
open Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment (FamilyPreparation)
open Purelib.Topology.Surface.Boundary.BoundaryCaps.DiskClosure.NativePath (ChartSourceFamily)
open Purelib.Topology.Surface.Boundary.BoundaryContactSources (BoundaryContactBank)
open Purelib.Topology.Surface.Cut.BoundaryWord (ClosedCutWord)
open Purelib.Topology.Surface.Sewing (SewingForest)
open Purelib.Topology.Surface.Sewing.PrimitiveSewing (PrimitiveValues)
open Purelib.Topology.Surface.Sewing.SewingConnected.SewingForest (SinglePolygon)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (ContactBank)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid (LiftedMeshes)
open BranchGrid.Framed (FixedSlopeFrame)
open BranchGrid.LiftedMeshes.VertexPreparation (Collars EnergyCollars)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars (Caps ModelScalars)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars.Caps (FixedSlopeSupportRadii FrameAttachment)
open BranchGrid.PuncturedFaces.CellMeshes (InverseSources)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement (Coordinates Exteriors)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Coordinates (LeafModels LeafRefinements)
open Purelib.Curves.Superelliptic.Charts.Infinity
open RootProducts
open RootProducts.ComponentCoordinates
open ReciprocalPreparation
open BoundaryGrid
open BoundaryGrid.SourcePayments

attribute [local irreducible]
  SourceWedgeSmallAt
  basisCapDepthClock
  basisCapSampleClock
  basisDiskModelClock
  basisDiskObsClock

set_option genInjectivity false in
/-- Natural cell-count dimensions of the closed cap-and-disk surface triangulation. -/
public structure SurfaceCounts where
  /-- Ordinary mesh vertex count. -/
  vertices : Nat
  /-- Finite cap-attached vertex count. -/
  finiteVertices : Nat
  /-- Ordinary face count. -/
  sourceCount : Nat
  /-- Branch cap family count. -/
  capCount : Nat
  /-- Infinity disk count. -/
  diskCount : Nat

set_option genInjectivity false in
/-- Spanning sewing forest, single cut polygon, and normalized handle cycles of a closed triangulation. -/
public structure SurfaceCutData {vertices faces : Nat} (tri : Triangulation vertices faces) (g : Nat) where
  /-- Spanning sewing forest on the closed surface. -/
  forest : SewingForest tri.faces
  /-- Single cut polygon on the closed surface. -/
  polygon : SinglePolygon forest
  /-- Normalized handle cycle preparation. -/
  cycles : ClosedCutWord.CyclePreparation
    polygon.patch.cut.vertexLabels polygon.patch.cut.boundary polygon.patch.cut.anchor
  /-- Handle count equals the holomorphic differential dimension `g`. -/
  count : cycles.2.1.2.pivots.length = g

set_option genInjectivity false in
/-- Pure `Type 0` closed-surface triangulation, cap/disk closure, spanning cut, and handle cycles. -/
public structure PureSurfaceData (g : Nat) where
  /-- Natural vertex, face, cap, and disk counts of the closed surface. -/
  counts : SurfaceCounts
  /-- Ordinary surface triangulation. -/
  surface : Triangulation counts.vertices counts.sourceCount
  /-- Vertex embedding into the cap-attached surface. -/
  embed : Fin counts.vertices → Fin counts.finiteVertices
  /-- Selected boundary edge loops. -/
  selected : List (List (OrientedEdge counts.vertices))
  /-- Remaining boundary edge loops. -/
  remaining : List (List (OrientedEdge counts.vertices))
  /-- Cap triangles per branch hole. -/
  triangles : Fin counts.capCount → List (OrientedTriangle counts.finiteVertices)
  /-- Attached finite family preparation. -/
  finite : FamilyPreparation surface embed selected remaining counts.capCount triangles
  /-- Signed disk boundary words. -/
  words : Fin counts.diskCount → List (OrientedEdge counts.finiteVertices)
  /-- Infinity disk closure. -/
  closed : DiskClosure finite.attachment.indexed.triangulation words
  /-- Spanning sewing forest, single cut polygon, and normalized handle cycles. -/
  cut : SurfaceCutData closed.2.val.attachment.indexed.triangulation g

/-- Ordinary mesh vertex count. -/
@[expose] public def PureSurfaceData.vertices {g : Nat} (S : PureSurfaceData g) : Nat := S.counts.vertices
/-- Finite cap-attached vertex count. -/
@[expose] public def PureSurfaceData.finiteVertices {g : Nat} (S : PureSurfaceData g) : Nat := S.counts.finiteVertices
/-- Ordinary face count. -/
@[expose] public def PureSurfaceData.sourceCount {g : Nat} (S : PureSurfaceData g) : Nat := S.counts.sourceCount
/-- Branch cap family count. -/
@[expose] public def PureSurfaceData.capCount {g : Nat} (S : PureSurfaceData g) : Nat := S.counts.capCount
/-- Infinity disk count. -/
@[expose] public def PureSurfaceData.diskCount {g : Nat} (S : PureSurfaceData g) : Nat := S.counts.diskCount
/-- Spanning sewing forest on the closed surface. -/
@[expose] public def PureSurfaceData.forest {g : Nat} (S : PureSurfaceData g) :
    SewingForest S.closed.2.val.attachment.indexed.triangulation.faces := S.cut.forest
/-- Single cut polygon on the closed surface. -/
@[expose] public def PureSurfaceData.polygon {g : Nat} (S : PureSurfaceData g) :
    SinglePolygon S.forest := S.cut.polygon
/-- Normalized handle cycle preparation. -/
@[expose] public def PureSurfaceData.cycles {g : Nat} (S : PureSurfaceData g) :
    ClosedCutWord.CyclePreparation
      S.polygon.patch.cut.vertexLabels S.polygon.patch.cut.boundary S.polygon.patch.cut.anchor := S.cut.cycles
/-- Handle count equals the holomorphic differential dimension `g`. -/
public theorem PureSurfaceData.count {g : Nat} (S : PureSurfaceData g) :
    S.cycles.2.1.2.pivots.length = g := S.cut.count

set_option genInjectivity false in
/-- Ordinary energy floor and per-cap/per-disk energy loss budgets for `PureAssemblyData`. -/
public structure PureEnergyBudgets {g : Nat} (geom : PureSurfaceData g) where
  /-- Uniform ordinary energy floor. -/
  ordFloor : Rational
  /-- Positivity of `ordFloor`. -/
  ordFloorPos : 0 < ordFloor
  /-- Per-cap energy loss budget. -/
  capLoss : Fin geom.capCount → Rational
  /-- Per-disk energy loss budget. -/
  diskLoss : Nat → GaussianVector g → Fin geom.diskCount → Rational

set_option genInjectivity false in
/-- Ordinary, cap, and infinity-disk chart source families for each basis differential. -/
public structure PureRegionSources {g : Nat} (geom : PureSurfaceData g) where
  /-- Ordinary chart source families for each basis differential. -/
  ordSources : Fin g → ChartSourceFamily geom.sourceCount
  /-- Cap chart source families for each basis differential. -/
  capSources : Fin g → (row : Fin geom.capCount) → ChartSourceFamily (geom.triangles row).length
  /-- Infinity disk chart source families for each basis differential. -/
  diskSources : Fin g → (row : Fin geom.diskCount) → ChartSourceFamily (geom.closed.1.get row).1.length

set_option genInjectivity false in
/-- Linear combination primitive values across ordinary, cap, and infinity-disk faces. -/
public structure PureRegionCombinations {g : Nat} (geom : PureSurfaceData g) where
  /-- Linear combination primitive values on ordinary faces. -/
  ordComb : Nat → GaussianVector g → Fin geom.sourceCount → PrimitiveValues 3
  /-- Linear combination primitive values on cap faces. -/
  capComb : Nat → GaussianVector g → (row : Fin geom.capCount) → Fin (geom.triangles row).length → PrimitiveValues 3
  /-- Linear combination primitive values on disk faces. -/
  diskComb : Nat → GaussianVector g → (row : Fin geom.diskCount) → Fin (geom.closed.1.get row).1.length →
    PrimitiveValues 3

set_option genInjectivity false in
/-- Pure `Type 0` topological assembly data decoupled from `ClosedSurfacePeriodProofs`. -/
public structure PureAssemblyData (g : Nat) where
  /-- Closed surface triangulation, cut polygon, and handle cycles. -/
  geom : PureSurfaceData g
  /-- Ordinary, cap, and infinity-disk chart source families for each basis differential. -/
  sources : PureRegionSources geom
  /-- Internal contact bank of the cut polygon. -/
  bank : ContactBank geom.polygon.patch.assembly
  /-- Exposed boundary contact bank of the cut polygon. -/
  contacts : BoundaryContactBank geom.polygon.patch.cut geom.cycles.1.pairing
  /-- Ordinary energy floor and per-cap/per-disk energy loss budgets. -/
  energy : PureEnergyBudgets geom
  /-- Linear combination primitive values across ordinary, cap, and infinity-disk faces. -/
  combinations : PureRegionCombinations geom
  /-- Stage clock certifying source-wedge smallness. -/
  wedgeStage : Fin g → Fin g → (target : Rational) → 0 < target → Nat → Nat

/-- Ordinary chart source families for each basis differential. -/
public abbrev PureAssemblyData.ordSources {g : Nat} (D : PureAssemblyData g) :
    Fin g → ChartSourceFamily D.geom.sourceCount :=
  D.sources.ordSources

/-- Cap chart source families for each basis differential. -/
public abbrev PureAssemblyData.capSources {g : Nat} (D : PureAssemblyData g) :
    Fin g → (row : Fin D.geom.capCount) → ChartSourceFamily (D.geom.triangles row).length :=
  D.sources.capSources

/-- Infinity disk chart source families for each basis differential. -/
public abbrev PureAssemblyData.diskSources {g : Nat} (D : PureAssemblyData g) :
    Fin g → (row : Fin D.geom.diskCount) → ChartSourceFamily (D.geom.closed.1.get row).1.length :=
  D.sources.diskSources

/-- Linear combination primitive values on ordinary faces. -/
public abbrev PureAssemblyData.ordComb {g : Nat} (D : PureAssemblyData g) :
    Nat → GaussianVector g → Fin D.geom.sourceCount → PrimitiveValues 3 :=
  D.combinations.ordComb

/-- Linear combination primitive values on cap faces. -/
public abbrev PureAssemblyData.capComb {g : Nat} (D : PureAssemblyData g) :
    Nat → GaussianVector g → (row : Fin D.geom.capCount) → Fin (D.geom.triangles row).length → PrimitiveValues 3 :=
  D.combinations.capComb

/-- Linear combination primitive values on disk faces. -/
public abbrev PureAssemblyData.diskComb {g : Nat} (D : PureAssemblyData g) :
    Nat → GaussianVector g → (row : Fin D.geom.diskCount) → Fin (D.geom.closed.1.get row).1.length →
      PrimitiveValues 3 :=
  D.combinations.diskComb

/-- Uniform ordinary energy floor. -/
@[expose] public def PureAssemblyData.ordFloor {g : Nat} (D : PureAssemblyData g) : Rational := D.energy.ordFloor
/-- Positivity of `ordFloor`. -/
public theorem PureAssemblyData.ordFloorPos {g : Nat} (D : PureAssemblyData g) : 0 < D.ordFloor :=
  D.energy.ordFloorPos
/-- Per-cap energy loss budget. -/
@[expose] public def PureAssemblyData.capLoss {g : Nat} (D : PureAssemblyData g) : Fin D.geom.capCount → Rational :=
  D.energy.capLoss
/-- Per-disk energy loss budget. -/
@[expose] public def PureAssemblyData.diskLoss {g : Nat} (D : PureAssemblyData g) :
    Nat → GaussianVector g → Fin D.geom.diskCount → Rational := D.energy.diskLoss

/-- Construct `PureAssemblyData` inferring all index fields from `finite`, `closed`, and `polygon`. -/
@[expose] public def PureAssemblyData.of
    {vertices finiteVertices sourceCount capCount diskCount g : Nat}
    {surface : Triangulation vertices sourceCount} {embed : Fin vertices → Fin finiteVertices}
    {selected remaining : List (List (OrientedEdge vertices))}
    {triangles : Fin capCount → List (OrientedTriangle finiteVertices)}
    (finite : FamilyPreparation surface embed selected remaining capCount triangles)
    {words : Fin diskCount → List (OrientedEdge finiteVertices)}
    (closed : DiskClosure finite.attachment.indexed.triangulation words)
    {forest : SewingForest closed.2.val.attachment.indexed.triangulation.faces}
    (polygon : SinglePolygon forest)
    (cycles : ClosedCutWord.CyclePreparation
      polygon.patch.cut.vertexLabels polygon.patch.cut.boundary polygon.patch.cut.anchor)
    (count : cycles.2.1.2.pivots.length = g)
    (ordSources : Fin g → ChartSourceFamily sourceCount)
    (capSources : Fin g → (row : Fin capCount) → ChartSourceFamily (triangles row).length)
    (diskSources : Fin g → (row : Fin diskCount) → ChartSourceFamily (closed.1.get row).1.length)
    (bank : ContactBank polygon.patch.assembly)
    (contacts : BoundaryContactBank polygon.patch.cut cycles.1.pairing)
    (ordFloor : Rational) (ordFloorPos : 0 < ordFloor)
    (ordComb : Nat → GaussianVector g → Fin sourceCount → PrimitiveValues 3)
    (capComb : Nat → GaussianVector g → (row : Fin capCount) → Fin (triangles row).length → PrimitiveValues 3)
    (diskComb : Nat → GaussianVector g → (row : Fin diskCount) → Fin (closed.1.get row).1.length → PrimitiveValues 3)
    (capLoss : Fin capCount → Rational)
    (diskLoss : Nat → GaussianVector g → Fin diskCount → Rational)
    (wedgeStage : Fin g → Fin g → (target : Rational) → 0 < target → Nat → Nat) :
    PureAssemblyData g :=
  {
    geom := {
      counts := { vertices, finiteVertices, sourceCount, capCount, diskCount }
      surface, embed, selected, remaining, triangles,
      finite, words, closed,
      cut := { forest, polygon, cycles, count }
    }
    sources := { ordSources, capSources, diskSources }
    bank, contacts,
    energy := { ordFloor, ordFloorPos, capLoss, diskLoss }
    combinations := { ordComb, capComb, diskComb }
    wedgeStage
  }

/-- Validity predicate asserting `ClosedSurfacePeriodProofs` for a `PureAssemblyData` record. -/
@[expose] public def PureAssemblyData.Valid {g : Nat} (D : PureAssemblyData g) : Prop :=
  ClosedSurfacePeriodProofs D.geom.finite D.geom.closed D.geom.polygon D.ordSources D.capSources D.diskSources
    D.bank D.contacts D.ordFloor D.ordComb D.capComb D.diskComb D.capLoss D.diskLoss D.wedgeStage

/-- Assemble `PurePeriods g` from `PureAssemblyData g` and its separated validity proof. -/
public def PureAssemblyData.toPurePeriods {g : Nat} (D : PureAssemblyData g) (hValid : D.Valid) :
    PurePeriods g :=
  preparePeriodsFromAllProofs D.geom.finite D.geom.closed D.geom.polygon D.geom.cycles D.geom.count D.bank D.contacts
    D.ordFloor D.ordFloorPos hValid

set_option genInjectivity false in
/-- Pure `Type 0`/`Type 1` bundle of the six basis clocks and their monotonicity/floor pack. -/
public structure PureClocks (Paid : Rational → Type _) (uniformTol : Rational)
    (annularStage rimMoveStage : Nat) where
  /-- Ordinary tolerance clock. -/
  ordTol : Nat → Rational
  /-- Paid ordinary leaf refinements at `ordTol`. -/
  ordPaid : ∀ s, Paid (ordTol s)
  /-- Cap depth clock. -/
  capDepth : Nat → Nat
  /-- Cap sample clock. -/
  capSample : Nat → Nat
  /-- Infinity disk model clock. -/
  diskModel : Nat → Nat
  /-- Infinity disk observation clock. -/
  diskObs : Nat → Nat
  /-- Monotonicity and floor pack on the six clocks. -/
  cb : ClockBoundsPack uniformTol annularStage rimMoveStage ordTol capSample capDepth diskObs diskModel

set_option cleanup.letToHave false in
/-- Build the six basis clocks and their `ClockBoundsPack` outside `assemblyDataAfterGeometry`. -/
public def buildClocks {sheets : Nat} {curve : Curve sheets}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    {products : RootProducts curve} (charts : ComponentCoordinates products)
    {refRows : curve.RowPolynomials (referenceCoefficients curve)}
    (saved : BoundaryGrid (prepareReciprocals charts refRows 3) neighborhoods higher 7)
    (frame : FixedSlopeFrame saved.source)
    {prepared : LiftedMeshes frame.domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
    {realized : prepared.VertexPreparation}
    {scalars : ModelScalars prepared}
    (uniformOrdinary : UniformOrdinaryFloor prepared scalars)
    (energyCollars : EnergyCollars (domains := frame.domains) realized frame.paidAt 3 1
      (uniformCapSlope frame) (branchEnergyReserve uniformOrdinary.ordinaryFloor curve.polynomial.natDegree))
    (radiusBound : FixedSlopeSupportRadii frame energyCollars.val)
    {fine : energyCollars.val.Refinement}
    (fineOrdered : scalars.2.2.depth ≤ prepared.cells.depth + fine.1)
    {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
    {caps : Caps energyCollars.val fine fineRealized}
    {fineCoords : Coordinates fine.2.val}
    (models : LeafModels (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) fineCoords scalars.2.2 0 0)
    (attached : FrameAttachment fineRealized caps)
    (perimeter : attached.Perimeter)
    (payments : SourcePayments.{0} saved (Nat.max 7 fine.1) 11)
    (sameOrdinary : SameOrdinary saved saved.source frame.domains ⟨prepared, realized⟩)
    (sameMesh :
      let Mesh := fun f : (base : BoundaryGrid.Source neighborhoods higher) × BoundaryGrid.Framing base =>
        BoundaryGrid.Meshes f.2
      (⟨⟨saved.source, saved.framed⟩, saved.meshes⟩ : Sigma Mesh) = ⟨⟨saved.source, frame.domains.val⟩, prepared⟩)
    (fineInternal : fineCoords.InternalContacts)
    {fineLocations : Exteriors.Sewing.Coordinates fineRealized.sewn.2 fineCoords}
    (fineContacts : Exteriors.Sewing.Contacts fineRealized.sewn.2 fineCoords fineLocations)
    (banks : caps.CornerBanks)
    (al : Nat → Rational) (alPos : ∀ k, 0 < al k)
    (annularStage rimMoveStage : Nat) :
    PureClocks (LeafRefinements (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) models)
      uniformOrdinary.tolerance annularStage rimMoveStage :=
  let ordTol := basisOrdTol charts saved frame energyCollars.val models
    fineInternal fineContacts al alPos uniformOrdinary.tolerance
  let ordTolPos := basisOrdTol_pos charts saved frame energyCollars.val models
    fineInternal fineContacts al alPos uniformOrdinary.tolerance uniformOrdinary.tolerance_pos
  let ordPaid := basisOrdPaid charts saved frame energyCollars.val models
    fineInternal fineContacts al alPos uniformOrdinary.tolerance uniformOrdinary.tolerance_pos
  let capDepth := basisCapDepthClock frame energyCollars.val models al alPos
  let capSample := basisCapSampleClock radiusBound attached models fineOrdered banks al alPos
    ordTol ordTolPos ordPaid capDepth annularStage
  let diskModel := basisDiskModelClock charts saved frame energyCollars.val models al alPos
  let diskObs := basisDiskObsClock (sourceFloor := 7) charts refRows saved attached
    payments sameOrdinary sameMesh perimeter al alPos diskModel rimMoveStage
  let cb := @freeCut_clockBounds sheets curve neighborhoods higher products charts refRows
    saved frame prepared realized scalars uniformOrdinary _ _ energyCollars fine
    fineOrdered fineRealized caps fineCoords models
    attached perimeter payments sameOrdinary fineInternal fineLocations fineContacts banks
    al alPos annularStage rimMoveStage
  { ordTol, ordPaid, capDepth, capSample, diskModel, diskObs, cb }

set_option cleanup.letToHave false in
/-- Top-level reflexivity witness for `ClockEqs` on free collar, surface, and cut owners. -/
public theorem freeCut_clockEqs {sheets : Nat} {curve : Curve sheets}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    {products : RootProducts curve} (charts : ComponentCoordinates products)
    {refRows : curve.RowPolynomials (referenceCoefficients curve)}
    (saved : BoundaryGrid (prepareReciprocals charts refRows 3) neighborhoods higher 7)
    (frame : FixedSlopeFrame saved.source)
    {prepared : LiftedMeshes frame.domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
    {realized : prepared.VertexPreparation}
    {squareAt : Fin prepared.faces.holes.length → Geometry.Rational.Box}
    (collars : Collars (domains := frame.domains) realized 3 1 squareAt)
    (radiusBound : FixedSlopeSupportRadii frame collars)
    {fine : collars.Refinement}
    {poly : Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial}
    {consts : Riemann.Normalization.InverseRootComparison.Power.MismatchConstants
      ⟨sheets, neighborhoods.sheetsPositive⟩}
    {ceil : {v : Rational //
      v = Riemann.Normalization.InverseRootPolynomial.Power.threshold
        ⟨sheets, neighborhoods.sheetsPositive⟩ ∧ 0 < v}}
    {sources : InverseSources prepared.cells poly consts ceil}
    (fineOrdered : sources.depth ≤ prepared.cells.depth + fine.1)
    {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
    {caps : Caps collars fine fineRealized}
    {fineCoords : Coordinates fine.2.val}
    (models : LeafModels (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) fineCoords sources 0 0)
    (attached : FrameAttachment fineRealized caps)
    (perimeter : attached.Perimeter)
    (payments : SourcePayments.{0} saved (Nat.max 7 fine.1) 11)
    (sameOrdinary : SameOrdinary saved saved.source frame.domains ⟨prepared, realized⟩)
    (sameMesh :
      let Mesh := fun f : (base : BoundaryGrid.Source neighborhoods higher) × BoundaryGrid.Framing base =>
        BoundaryGrid.Meshes f.2
      (⟨⟨saved.source, saved.framed⟩, saved.meshes⟩ : Sigma Mesh) = ⟨⟨saved.source, frame.domains.val⟩, prepared⟩)
    (fineInternal : fineCoords.InternalContacts)
    {fineLocations : Exteriors.Sewing.Coordinates fineRealized.sewn.2 fineCoords}
    (fineContacts : Exteriors.Sewing.Contacts fineRealized.sewn.2 fineCoords fineLocations)
    (banks : caps.CornerBanks)
    (al : Nat → Rational) (alPos : ∀ k, 0 < al k)
    (annularStage rimMoveStage : Nat)
    (uniformTol : Rational) (uniformTolPos : 0 < uniformTol) :
    let ordTol := basisOrdTol charts saved frame collars models fineInternal fineContacts al alPos uniformTol
    let ordTolPos := basisOrdTol_pos charts saved frame collars models
      fineInternal fineContacts al alPos uniformTol uniformTolPos
    let ordPaid := basisOrdPaid charts saved frame collars models
      fineInternal fineContacts al alPos uniformTol uniformTolPos
    let capDepth := basisCapDepthClock frame collars models al alPos
    let capSample := basisCapSampleClock radiusBound attached models fineOrdered banks al alPos
      ordTol ordTolPos ordPaid capDepth annularStage
    let diskModel := basisDiskModelClock charts saved frame collars models al alPos
    let diskObs := basisDiskObsClock (sourceFloor := 7) charts refRows saved attached
      payments sameOrdinary sameMesh perimeter al alPos diskModel rimMoveStage
    ClockEqs charts saved frame collars radiusBound fineOrdered models attached perimeter
      payments sameOrdinary sameMesh fineInternal fineContacts banks al alPos
      annularStage rimMoveStage uniformTol uniformTolPos
      ordTol ordTolPos ordPaid capDepth capSample diskModel diskObs :=
  ⟨rfl, HEq.rfl, rfl, rfl, rfl, rfl⟩

/-- Peel `buildClocks` without beta-reduction while providing `ClockEqs` for its six clocks. -/
public theorem valid_of_clocks {sheets : Nat} {curve : Curve sheets}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    {products : RootProducts curve} (charts : ComponentCoordinates products)
    {refRows : curve.RowPolynomials (referenceCoefficients curve)}
    (saved : BoundaryGrid (prepareReciprocals charts refRows 3) neighborhoods higher 7)
    (frame : FixedSlopeFrame saved.source)
    {prepared : LiftedMeshes frame.domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
    {realized : prepared.VertexPreparation}
    {scalars : ModelScalars prepared}
    (uniformOrdinary : UniformOrdinaryFloor prepared scalars)
    (energyCollars : EnergyCollars (domains := frame.domains) realized frame.paidAt 3 1
      (uniformCapSlope frame) (branchEnergyReserve uniformOrdinary.ordinaryFloor curve.polynomial.natDegree))
    (radiusBound : FixedSlopeSupportRadii frame energyCollars.val)
    {fine : energyCollars.val.Refinement}
    (fineOrdered : scalars.2.2.depth ≤ prepared.cells.depth + fine.1)
    {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
    {caps : Caps energyCollars.val fine fineRealized}
    {fineCoords : Coordinates fine.2.val}
    (models : LeafModels (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) fineCoords scalars.2.2 0 0)
    (attached : FrameAttachment fineRealized caps)
    (perimeter : attached.Perimeter)
    (payments : SourcePayments.{0} saved (Nat.max 7 fine.1) 11)
    (sameOrdinary : SameOrdinary saved saved.source frame.domains ⟨prepared, realized⟩)
    (sameMesh :
      let Mesh := fun f : (base : BoundaryGrid.Source neighborhoods higher) × BoundaryGrid.Framing base =>
        BoundaryGrid.Meshes f.2
      (⟨⟨saved.source, saved.framed⟩, saved.meshes⟩ : Sigma Mesh) = ⟨⟨saved.source, frame.domains.val⟩, prepared⟩)
    (fineInternal : fineCoords.InternalContacts)
    {fineLocations : Exteriors.Sewing.Coordinates fineRealized.sewn.2 fineCoords}
    (fineContacts : Exteriors.Sewing.Contacts fineRealized.sewn.2 fineCoords fineLocations)
    (banks : caps.CornerBanks)
    (al : Nat → Rational) (alPos : ∀ k, 0 < al k)
    (annularStage rimMoveStage : Nat)
    {g : Nat}
    (f : PureClocks (LeafRefinements (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) models)
      uniformOrdinary.tolerance annularStage rimMoveStage → PureAssemblyData g)
    (h : ∀ (cl : PureClocks (LeafRefinements (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) models)
        uniformOrdinary.tolerance annularStage rimMoveStage)
        (hPos : ∀ s, 0 < cl.ordTol s),
      ClockEqs charts saved frame energyCollars.val radiusBound fineOrdered models attached perimeter
        payments sameOrdinary sameMesh fineInternal fineContacts banks al alPos
        annularStage rimMoveStage uniformOrdinary.tolerance uniformOrdinary.tolerance_pos
        cl.ordTol hPos cl.ordPaid cl.capDepth cl.capSample cl.diskModel cl.diskObs →
      (f cl).Valid) :
    (f (@buildClocks sheets curve neighborhoods higher products charts refRows saved frame prepared realized
      scalars uniformOrdinary energyCollars radiusBound fine fineOrdered fineRealized caps fineCoords models
      attached perimeter payments sameOrdinary sameMesh fineInternal fineLocations fineContacts banks
      al alPos annularStage rimMoveStage)).Valid :=
  h _ _ (@freeCut_clockEqs sheets curve neighborhoods higher products charts refRows
    saved frame prepared realized _ energyCollars.val radiusBound fine
    _ _ _ scalars.2.2 fineOrdered fineRealized caps fineCoords models
    attached perimeter payments sameOrdinary sameMesh fineInternal fineLocations fineContacts banks
    al alPos annularStage rimMoveStage uniformOrdinary.tolerance uniformOrdinary.tolerance_pos)

/-- Top-level positivity witness for `bank.perContactAllowance (quarterRadius 1 k)`. -/
public theorem freeCut_alPos {v f : Nat} {t : Triangulation v f}
    {forest : SewingForest t.faces} {polygon : SinglePolygon forest}
    (bank : ContactBank polygon.patch.assembly) :
    ∀ k, 0 < bank.perContactAllowance (quarterRadius 1 k) :=
  fun k => bank.perContactAllowance_positive (quarterRadius_pos (by decide : (0 : Rational) < 1) k)

end Purelib.Curves.Superelliptic.Periods.HigherDegree
