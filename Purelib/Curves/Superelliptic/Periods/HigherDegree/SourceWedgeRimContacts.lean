module

import Purelib.Curves.Superelliptic.Branches.Closure.CutExtend.ContactsRim.Host
import Purelib.Curves.Superelliptic.Branches.Closure.CutExtend.ContactsRim.Cyclic
import Purelib.Curves.Superelliptic.Periods.HigherDegree.DiskWedge
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.RimWedge
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.SourceWedgeFaces
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Topology.Surface.Sewing.SewnPrimitiveFaces

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! # Per-boundary dyadic wedge contact bounds for infinity disks and rim contacts -/

namespace Purelib.Curves.Superelliptic.Periods.HigherDegree

open Purelib
open Purelib.Data
open Purelib.Data.Fin.Cyclic.Successor (cyclicSuccessor)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Integration.InverseModel
open Purelib.Roots
open Purelib.Roots.Power.Frame.Preparation.Region.Budget.Mesh.EdgeBank.Exterior (LiftedWord)
open Purelib.Topology.Polygon.Stokes (OrientedEdge PrimitivePoint)
open Purelib.Topology.Surface.Boundary.BoundaryCaps (Disk)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (SourceContact SourceEdge)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveFaces (corner)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid (LiftedMeshes)
open BranchGrid.Framed (ChartDomains)
open BranchGrid.LiftedMeshes.VertexPreparation (Collars)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars (Caps)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars.Caps (FrameAttachment)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter
  (componentOrdinaryHost)
open BranchGrid.PuncturedFaces.CellMeshes (InverseSources Refinement)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement (Coordinates Exteriors VertexBank)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Coordinates (LeafModels LeafPrimitives)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes (Incidence)
open Purelib.Curves.Superelliptic.Charts.Infinity
open RootProducts
open RootProducts.ComponentCoordinates
open ReciprocalPreparation
open BoundaryGrid.ComponentPoint (ChartParameter)

section DiskAndRimContacts

/-- Every radial disk–disk contact has zero dyadic wedge defect (zero `Caps`/`Collars`/`Perimeter` binders). -/
public theorem disk_radialContact_defect_le {sheets : Nat} {curve : Curve sheets}
    {products : RootProducts curve} (charts : ComponentCoordinates products)
    {firstCoeffs lastCoeffs : GaussianVector curve.differentialDimension}
    (firstRows : curve.RowPolynomials firstCoeffs) (lastRows : curve.RowPolynomials lastCoeffs)
    {original count : Nat} {component : Fin count} {word : List (OrientedEdge original)}
    (disk : Disk component word)
    (orderedWord : ∀ index : Fin word.length, (word.get index).finish =
      (word.get (cyclicSuccessor ((Nat.zero_le index.val).trans_lt index.isLt) index)).start)
    (uniqueWord : Function.Injective (fun index : Fin word.length => (word.get index).start))
    {chart : Fin products.components.components.length}
    {firstRim : Fin word.length → ChartParameter (prepareReciprocals charts firstRows 3) chart}
    {lastRim : Fin word.length → ChartParameter (prepareReciprocals charts lastRows 3) chart}
    {diskObsStage diskModelStage : Nat}
    (leftDisk : (prepareReciprocals charts firstRows 3).DiskRimPreparation chart disk firstRim
      diskObsStage diskModelStage)
    (rightDisk : (prepareReciprocals charts lastRows 3).DiskRimPreparation chart disk lastRim
      diskObsStage diskModelStage)
    (contact : SourceContact disk.2.val.triangulation.faces)
    (d : Nat) (target : Rational) (targetPos : 0 < target) :
    let diskRead (_ : Fin disk.1.length) (w : Canonical) : PrimitivePoint :=
      ⟨leftDisk.2.2.1.1.val.primitive.value.eval w, rightDisk.2.2.1.1.val.primitive.value.eval w⟩
    let diskPt (face : Fin disk.1.length) : Fin 3 → Canonical :=
      let pos := Fin.cast disk.word_length face
      let next := Fin.cast disk.word_length.symm (cyclicSuccessor ((Nat.zero_le pos.val).trans_lt pos.isLt) pos)
      tripleCorner charts.site.val.center (leftDisk.2.1.val next).val (leftDisk.2.1.val face).val
    let defect := dyadicDefectOf diskRead diskPt d
    normSq (defect contact.left + defect contact.right) ≤ target := by
  intro diskRead diskPt defect
  let pair (w : Canonical) : PrimitivePoint :=
    ⟨leftDisk.2.2.1.1.val.primitive.value.eval w, rightDisk.2.2.1.1.val.primitive.value.eval w⟩
  let rimPt (pos : Fin word.length) : Canonical :=
    (leftDisk.2.1.val (Fin.cast disk.word_length.symm pos)).val
  have hZero : defect contact.left + defect contact.right = 0 :=
    (congrArg₂ (· + ·) (dyadicDefectOf_eq diskRead diskPt d contact.left)
      (dyadicDefectOf_eq diskRead diskPt d contact.right)).trans
      (diskContact_defect_zero disk orderedWord uniqueWord charts.site.val.center rimPt pair contact d)
  exact normSq_le_of_eq_zero hZero targetPos

set_option cleanup.letToHave false in
/-- Pure-geometry extraction of the native ordinary host and rim source of a mixed rim contact
(zero analytic binders). -/
public theorem mixed_rim_native_sources
    {sheets : Nat} {curve : Curve sheets}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    {original : BranchGrid neighborhoods higher} {domains : ChartDomains original}
    {preparedMeshes : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
    {realized : preparedMeshes.VertexPreparation}
    {collarStart : Nat} {collarRequest : Rational}
    {squareAt : Fin preparedMeshes.faces.holes.length → Box}
    {collars : Collars (domains := domains) realized collarStart collarRequest squareAt}
    {fine : collars.Refinement}
    {fineRealized : preparedMeshes.VertexPreparation ⟨preparedMeshes.cells.depth + fine.1, fine.2.val⟩}
    {caps : Caps collars fine fineRealized}
    {attached : FrameAttachment fineRealized caps}
    (perimeter : attached.Perimeter) (closed : perimeter.Closure)
    (ordinaryCoordinates : Coordinates fine.2.val)
    (contact : SourceContact closed.2.val.attachment.indexed.triangulation.faces)
    (cyclic : contact.left.last = cyclicSuccessor (by decide) contact.left.first ∧
      contact.right.last = cyclicSuccessor (by decide) contact.right.first)
    (finiteSide diskSide : SourceEdge closed.2.val.attachment.triangles.length)
    (orientation : (finiteSide = contact.left ∧ diskSide = contact.right) ∨
      (finiteSide = contact.right ∧ diskSide = contact.left))
    (inFinite : finiteSide.source.val < attached.1.val.family.attachment.triangles.length)
    (inDisk : attached.1.val.family.attachment.triangles.length ≤ diskSide.source.val) :
    ∃ (c : Fin perimeter.decomposition.components.length) (p : Fin (perimeter.componentWordAt c).length),
      let packet := perimeter.decomposition.components.get c
      let address := perimeter.componentSourceAt packet p
      let occurrence := attached.2.2.get address.val.2
      let host := componentOrdinaryHost (attached := attached) perimeter c p
      finiteSide = closed.2.val.attachSource
        (attached.1.val.family.attachSource
          (Coordinates.sourceOfHost fine.2.val attached.1.val.assembly occurrence.face host)) ∧
      diskSide = closed.2.val.embedSource
        (.inr ⟨c, ⟨Fin.cast (closed.1.get c).word_length.symm p, 1, 2⟩⟩) :=
  let appended := (closed.2.val.readAppendedSource diskSide inDisk).val
  let position := Fin.cast (closed.1.get appended.1).word_length appended.2.source
  let host := componentOrdinaryHost (attached := attached) perimeter appended.1 position
  ⟨appended.1, position,
    perimeter.mixed_rim_host_of_cyclic closed ordinaryCoordinates contact cyclic finiteSide diskSide orientation
      inFinite inDisk host,
    ((perimeter.mixed_rim_sources_of_cyclic closed contact cyclic finiteSide diskSide orientation
      inFinite inDisk).2.2).trans (rimSource_eq_embedSource closed appended.1 position)⟩

set_option cleanup.letToHave false in
/-- Native-chart rim dyadic wedge bound at a single `(occurrence, host, disk, p)`
(zero `Collars`/`Caps`/`Perimeter` binders). -/
public theorem rimNative_defect_le
    {chosenDepth : Nat} {sheets : Nat} {curve : Curve sheets}
    {prepared : RootProducts curve} (charts : ComponentCoordinates prepared)
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    {bank : BranchGrid neighborhoods higher}
    {faces : BranchGrid.PuncturedFaces bank}
    {frames : Power.Grid.FrameBank bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
    {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
    {refined : Refinement cells chosenDepth}
    {exteriors : Exteriors refined}
    {sewing : exteriors.Sewing}
    {vertices : VertexBank refined}
    {identified : sewing.Vertices vertices} {meshes : identified.Meshes}
    {ordinaryCoordinates : Coordinates refined}
    {ordinaryPolynomial : CoefficientPolynomial}
    {constants : InverseRootComparison.Power.MismatchConstants ⟨sheets, neighborhoods.sheetsPositive⟩}
    {ceiling : {value : Rational //
      value = InverseRootPolynomial.Power.threshold ⟨sheets, neighborhoods.sheetsPositive⟩ ∧ 0 < value}}
    {sources : InverseSources cells ordinaryPolynomial constants ceiling}
    {current modelStart ordStage diskObsStage diskModelStage : Nat}
    (models : LeafModels (curve := curve) (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      ordinaryCoordinates sources current modelStart)
    {firstCoeffs lastCoeffs : GaussianVector curve.differentialDimension}
    (firstRows : curve.RowPolynomials firstCoeffs) (lastRows : curve.RowPolynomials lastCoeffs)
    (firstOrd : LeafPrimitives (curve := curve) (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      (refined := refined) (coordinates := ordinaryCoordinates) (sources := sources) firstRows models ordStage)
    (lastOrd : LeafPrimitives (curve := curve) (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      (refined := refined) (coordinates := ordinaryCoordinates) (sources := sources) lastRows models ordStage)
    (assembly : Incidence meshes)
    (occurrence : exteriors.Occurrence) (sheet : Fin sheets)
    (host : Roots.Power.Frame.Preparation.Region.Budget.Mesh.EdgeBank.Exterior.LiftedWord.HostEntry
      (refined.mesh occurrence.face) (occurrence.entry.1.indexedEdge occurrence.entry.2 sheet))
    {origVert count : Nat} {diskComp : Fin count} {rimWord : List (OrientedEdge origVert)}
    (disk : Disk diskComp rimWord)
    {chart : Fin prepared.components.components.length}
    {firstRim : Fin rimWord.length → ChartParameter (prepareReciprocals charts firstRows 3) chart}
    {lastRim : Fin rimWord.length → ChartParameter (prepareReciprocals charts lastRows 3) chart}
    (leftDisk : (prepareReciprocals charts firstRows 3).DiskRimPreparation chart disk firstRim
      diskObsStage diskModelStage)
    (rightDisk : (prepareReciprocals charts lastRows 3).DiskRimPreparation chart disk lastRim
      diskObsStage diskModelStage)
    (p : Fin rimWord.length) (d : Nat) (target : Rational)
    (hRimAt : RimEdgeWedgeDefect charts refined exteriors firstOrd lastOrd occurrence sheet host
      disk leftDisk rightDisk p d target) :
    let ordRead (face : Fin assembly.count) (w : Canonical) : PrimitivePoint :=
      ⟨(firstOrd.facePolynomial assembly face).eval w, (lastOrd.facePolynomial assembly face).eval w⟩
    let diskRead (_ : Fin disk.1.length) (w : Canonical) : PrimitivePoint :=
      ⟨leftDisk.2.2.1.1.val.primitive.value.eval w, rightDisk.2.2.1.1.val.primitive.value.eval w⟩
    let ordPt (face : Fin assembly.count) (s : Fin 3) : Canonical :=
      vertices.coordinate (corner (assembly.triangulation.faces face) s)
    let diskPt (face : Fin disk.1.length) : Fin 3 → Canonical :=
      let pos := Fin.cast disk.word_length face
      let next := Fin.cast disk.word_length.symm
        (cyclicSuccessor ((Nat.zero_le pos.val).trans_lt pos.isLt) pos)
      tripleCorner charts.site.val.center (leftDisk.2.1.val next).val (leftDisk.2.1.val face).val
    normSq (dyadicDefectOf ordRead ordPt d (Coordinates.sourceOfHost refined assembly occurrence.face host) +
      dyadicDefectOf diskRead diskPt d ⟨Fin.cast disk.word_length.symm p, 1, 2⟩) ≤ target :=
  normSq_add_le_of_eq_swap
    (diskDefect_rim_eq disk charts.site.val.center (fun f => (leftDisk.2.1.val f).val)
      (fun w => ⟨leftDisk.2.2.1.1.val.primitive.value.eval w,
                 rightDisk.2.2.1.1.val.primitive.value.eval w⟩) p d)
    (ordDefect_sourceOfHost firstOrd lastOrd assembly occurrence.face host d)
    (RimEdgeWedgeDefect.unpack hRimAt)

set_option cleanup.letToHave false in
/-- Convert an existential `RimEdgeWedgeDefect` depth into the native-source `dyadicDefectOf` bound
needed by `closedSurface_exists_depth_lt` (bare mesh binders only: zero `Collars`/`Caps`/`Perimeter`/`Closure`). -/
public theorem rim_bound_of_depth
    {chosenDepth sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
    (charts : ComponentCoordinates prepared)
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    {bank : BranchGrid neighborhoods higher} {faces : BranchGrid.PuncturedFaces bank}
    {frames : Power.Grid.FrameBank bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
    {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
    {refined : Refinement cells chosenDepth}
    {exteriors : Exteriors refined}
    {sewing : exteriors.Sewing}
    {vertices : VertexBank refined}
    {identified : sewing.Vertices vertices} {meshes : identified.Meshes}
    {ordinaryCoordinates : Coordinates refined}
    {ordinaryPolynomial : CoefficientPolynomial}
    {constants : InverseRootComparison.Power.MismatchConstants ⟨sheets, neighborhoods.sheetsPositive⟩}
    {ceiling : {value : Rational //
      value = InverseRootPolynomial.Power.threshold ⟨sheets, neighborhoods.sheetsPositive⟩ ∧ 0 < value}}
    {sources : InverseSources cells ordinaryPolynomial constants ceiling}
    {current modelStart ordStage diskObs diskModel : Nat}
    (models : LeafModels (curve := curve) (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      ordinaryCoordinates sources current modelStart)
    {firstCoeffs lastCoeffs : GaussianVector curve.differentialDimension}
    (firstRows : curve.RowPolynomials firstCoeffs) (lastRows : curve.RowPolynomials lastCoeffs)
    (firstOrd : LeafPrimitives (curve := curve) (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      (refined := refined) (coordinates := ordinaryCoordinates) (sources := sources) firstRows models ordStage)
    (lastOrd : LeafPrimitives (curve := curve) (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      (refined := refined) (coordinates := ordinaryCoordinates) (sources := sources) lastRows models ordStage)
    (assembly : Incidence meshes)
    {origVert diskCount : Nat}
    (rimWord : Fin diskCount → List (OrientedEdge origVert))
    (disks : (c : Fin diskCount) → Disk c (rimWord c))
    (occAt : (c : Fin diskCount) → Fin (rimWord c).length → exteriors.Occurrence)
    (sheetAt : (c : Fin diskCount) → Fin (rimWord c).length → Fin sheets)
    (hostAt : (c : Fin diskCount) → (p : Fin (rimWord c).length) →
      LiftedWord.HostEntry (refined.mesh (occAt c p).face)
        ((occAt c p).entry.1.indexedEdge (occAt c p).entry.2 (sheetAt c p)))
    (chart : Fin diskCount → Fin prepared.components.components.length)
    (firstRim : (c : Fin diskCount) → Fin (rimWord c).length →
      ChartParameter (prepareReciprocals charts firstRows 3) (chart c))
    (lastRim : (c : Fin diskCount) → Fin (rimWord c).length →
      ChartParameter (prepareReciprocals charts lastRows 3) (chart c))
    (leftDisks : ∀ c : Fin diskCount,
      (prepareReciprocals charts firstRows 3).DiskRimPreparation (chart c) (disks c) (firstRim c) diskObs diskModel)
    (rightDisks : ∀ c : Fin diskCount,
      (prepareReciprocals charts lastRows 3).DiskRimPreparation (chart c) (disks c) (lastRim c) diskObs diskModel)
    (t : Rational)
    (hRimDepth : ∃ d0 : Nat, ∀ d, d0 ≤ d →
      ∀ (c : Fin diskCount) (p : Fin (rimWord c).length),
        RimEdgeWedgeDefect charts refined exteriors firstOrd lastOrd (occAt c p) (sheetAt c p) (hostAt c p)
          (disks c) (leftDisks c) (rightDisks c) p d t) :
    let ordRead (f : Fin assembly.count) (w : Canonical) : PrimitivePoint :=
      ⟨(firstOrd.facePolynomial assembly f).eval w, (lastOrd.facePolynomial assembly f).eval w⟩
    let diskRead (c : Fin diskCount) (_ : Fin (disks c).1.length) (w : Canonical) : PrimitivePoint :=
      ⟨(leftDisks c).2.2.1.1.val.primitive.value.eval w, (rightDisks c).2.2.1.1.val.primitive.value.eval w⟩
    let ordPt (f : Fin assembly.count) (s : Fin 3) : Canonical :=
      vertices.coordinate (corner (assembly.triangulation.faces f) s)
    let diskPt (c : Fin diskCount) (face : Fin (disks c).1.length) : Fin 3 → Canonical :=
      let pos := Fin.cast (disks c).word_length face
      let next := Fin.cast (disks c).word_length.symm
        (cyclicSuccessor ((Nat.zero_le pos.val).trans_lt pos.isLt) pos)
      tripleCorner charts.site.val.center ((leftDisks c).2.1.val next).val ((leftDisks c).2.1.val face).val
    ∃ dRim : Nat, ∀ d, dRim ≤ d →
      ∀ (c : Fin diskCount) (p : Fin (rimWord c).length),
        normSq (dyadicDefectOf ordRead ordPt d
            (Coordinates.sourceOfHost refined assembly (occAt c p).face (hostAt c p)) +
          dyadicDefectOf (diskRead c) (diskPt c) d ⟨Fin.cast (disks c).word_length.symm p, 1, 2⟩) ≤ t :=
  hRimDepth.elim fun dRim hdRim => ⟨dRim, fun d hD c p =>
    rimNative_defect_le charts models firstRows lastRows firstOrd lastOrd assembly
      (occAt c p) (sheetAt c p) (hostAt c p) (disks c) (leftDisks c) (rightDisks c) p d t (hdRim d hD c p)⟩

end DiskAndRimContacts

end Purelib.Curves.Superelliptic.Periods.HigherDegree
