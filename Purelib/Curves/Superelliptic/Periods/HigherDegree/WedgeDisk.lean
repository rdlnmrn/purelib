module

public import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.SourceRefinement.Periods.Closure
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.Assemble
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.ClockHelpers
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.FreeCutStage
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.RimVal
import Purelib.Curves.Superelliptic.Periods.HigherDegree.SourceWedgeRimContacts
import Purelib.Curves.Superelliptic.Branches.Perimeter.Components.Vertices.Rim
import Purelib.Data.Fin.Cyclic.Successor

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! # Infinity-disk wedge validity at `selectWedgeStage` -/

namespace Purelib.Curves.Superelliptic.Periods.HigherDegree

open Purelib
open Purelib.Data.Fin.Cyclic.Successor (cyclicSuccessor)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.ClearSheetContinuation (Subdivision)
open Purelib.Integration.InverseModel
open Purelib.Roots
open Purelib.Topology.Polygon.Stokes (OrientedEdge)
open Purelib.Topology.Surface.Boundary.BoundaryCaps (Disk)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid (LiftedMeshes)
open BranchGrid.Framed (FixedSlopeFrame)
open BranchGrid.LiftedMeshes.VertexPreparation (Collars)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars (Caps)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars.Caps (FrameAttachment)
open BranchGrid.PuncturedFaces.CellMeshes (InverseSources)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement (Coordinates Exteriors)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Coordinates (LeafModels)
open Purelib.Curves.Superelliptic.Charts.Infinity
open RootProducts
open RootProducts.ComponentCoordinates
open ReciprocalPreparation
open BoundaryGrid
open BoundaryGrid.ComponentPoint (ChartParameter)
open BoundaryGrid.SourcePayments

set_option cleanup.letToHave false in
/-- Decoupled infinity-disk wedge validity at a free `stage` (zero `BranchGrid`/`Collars`/`Perimeter` binders). -/
private theorem diskWedgeValid_at {sheets : Nat} {curve : Curve sheets}
    {products : RootProducts curve} (charts : ComponentCoordinates products)
    {finiteVertices diskCount : Nat} {words : Fin diskCount → List (OrientedEdge finiteVertices)}
    (diskAt : (c : Fin diskCount) → Disk c (words c))
    (wordCyclic : ∀ (c : Fin diskCount) (index : Fin (words c).length),
      ((words c).get index).finish =
        ((words c).get (cyclicSuccessor ((Nat.zero_le index.val).trans_lt index.isLt) index)).start)
    (wordInj : ∀ (c : Fin diskCount),
      Function.Injective (fun index : Fin (words c).length => ((words c).get index).start))
    (diskObs diskModel : Nat → Nat)
    (chartAt : Fin diskCount → Fin products.components.components.length)
    (rimAt : (j : Fin curve.differentialDimension) →
      (c : Fin diskCount) → Fin (words c).length →
      ChartParameter (prepareReciprocals charts (basisRows curve j) 3) (chartAt c))
    (hRimSame : ∀ j k c p, (rimAt j c p).val = (rimAt k c p).val)
    (diskBankAt : (j : Fin curve.differentialDimension) → (s : Nat) →
      DependentVector fun c =>
        (prepareReciprocals charts (basisRows curve j) 3).DiskRimPreparation (chartAt c) (diskAt c)
          (rimAt j c) (diskObs s) (diskModel s))
    (first last : Fin curve.differentialDimension) (t : Rational) (htPos : 0 < t) (stage : Nat) :
    let firstRows := basisRows curve first
    let lastRows := basisRows curve last
    let leftDisks := diskBankAt first stage
    let rightDisks := diskBankAt last stage
    DiskWedgeValid diskAt
      (fun s j c f => ((diskBankAt j s).get c).2.2.2.val f)
      first last t stage
      (fun c _ w => ⟨(leftDisks.get c).2.2.1.1.val.primitive.value.eval w,
        (rightDisks.get c).2.2.1.1.val.primitive.value.eval w⟩)
      (fun c face =>
        let pos := Fin.cast (diskAt c).word_length face
        let next := Fin.cast (diskAt c).word_length.symm
          (cyclicSuccessor ((Nat.zero_le pos.val).trans_lt pos.isLt) pos)
        tripleCorner charts.site.val.center ((leftDisks.get c).2.1.val next).val
          ((leftDisks.get c).2.1.val face).val)
      (diskFaceDepth charts firstRows lastRows (diskModel stage) t htPos) :=
  ⟨fun d hD c i => diskFace_dyadicBoundary_stored charts (basisRows curve first) (basisRows curve last)
      (diskModel stage) t htPos (chartAt c) (diskAt c)
      ((diskBankAt first stage).get c) ((diskBankAt last stage).get c)
      (fun p => hRimSame last first c p) d hD i,
   fun d c contact => disk_radialContact_defect_le charts (basisRows curve first) (basisRows curve last)
      (diskAt c) (wordCyclic c) (wordInj c)
      ((diskBankAt first stage).get c) ((diskBankAt last stage).get c) contact d t htPos⟩

set_option cleanup.letToHave false in
/-- Infinity-disk wedge validity at `selectWedgeStage`. -/
public theorem freeCut_wedgeDisk {sheets : Nat} {curve : Curve sheets}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    {products : RootProducts curve} (charts : ComponentCoordinates products)
    {refRows : curve.RowPolynomials (referenceCoefficients curve)}
    (saved : BoundaryGrid (prepareReciprocals charts refRows 3) neighborhoods higher 7)
    (frame : FixedSlopeFrame saved.source)
    {prepared : LiftedMeshes frame.domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
    {realized : prepared.VertexPreparation}
    {squareAt : Fin prepared.faces.holes.length → Geometry.Rational.Box}
    (collars : Collars (domains := frame.domains) realized 3 1 squareAt)
    {fine : collars.Refinement}
    {ordinaryPolynomial : CoefficientPolynomial}
    {constants : InverseRootComparison.Power.MismatchConstants ⟨sheets, neighborhoods.sheetsPositive⟩}
    {ceiling : {value : Rational //
      value = InverseRootPolynomial.Power.threshold ⟨sheets, neighborhoods.sheetsPositive⟩ ∧ 0 < value}}
    {sources : InverseSources prepared.cells ordinaryPolynomial constants ceiling}
    {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
    {caps : Caps collars fine fineRealized}
    {fineCoords : Coordinates fine.2.val}
    (models : LeafModels (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) fineCoords sources 0 0)
    (attached : FrameAttachment fineRealized caps)
    (perimeter : attached.Perimeter) (closed : perimeter.Closure)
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
    (diskObs diskModel : Nat → Nat)
    (first last : Fin curve.differentialDimension) (t : Rational) (ht : 0 < t) (floor : Nat) :
    let chartAt := (attachedComponentBijection payments sameMesh perimeter).val.forward
    let refRim := fun row pos => cappedRimParameters (sourceFloor := 7) payments sameOrdinary sameMesh
      perimeter row pos (Subdivision.dyadicEdges fine.1 .first .last) rfl
    let rimAt (j : Fin curve.differentialDimension)
        (row : Fin perimeter.decomposition.components.length)
        (pos : Fin (perimeter.componentWordAt row).length) :
        CappedRimParameters (prepareReciprocals charts (basisRows curve j) 3) perimeter row pos (chartAt row) :=
      let orig := refRim row pos
      ⟨orig.1, orig.2.1, transportChildRim refRows (basisRows curve j) orig.2.2⟩
    let diskBankAt (j : Fin curve.differentialDimension) (s : Nat) :=
      (prepareCappedDiskPrimitiveBank charts (prepareReciprocals charts (basisRows curve j) 3)
        perimeter closed chartAt (rimAt j) (diskObs s) (diskModel s)).val
    let s := selectWedgeStage charts saved frame collars models attached perimeter
      fineInternal fineContacts banks chartAt (fun j c p => (rimAt j c p).2.2.2.1.val) first last t ht floor
    DiskWedgeValid (fun row => closed.1.get row) (fun st j c f => ((diskBankAt j st).get c).2.2.2.val f)
      first last t s
      (fun c _ w =>
        ⟨((diskBankAt first s).get c).2.2.1.1.val.primitive.value.eval w,
         ((diskBankAt last s).get c).2.2.1.1.val.primitive.value.eval w⟩)
      (fun c face =>
        let pos := Fin.cast (closed.1.get c).word_length face
        let next := Fin.cast (closed.1.get c).word_length.symm
          (cyclicSuccessor ((Nat.zero_le pos.val).trans_lt pos.isLt) pos)
        tripleCorner charts.site.val.center
          (((diskBankAt first s).get c).2.1.val next).val
          (((diskBankAt first s).get c).2.1.val face).val)
      (diskFaceDepth charts (basisRows curve first) (basisRows curve last) (diskModel s) t ht) := by
  intro chartAt refRim rimAt diskBankAt s
  exact diskWedgeValid_at charts (fun row => closed.1.get row)
    perimeter.componentWordAt_cyclic perimeter.componentWordAt_start_injective
    diskObs diskModel chartAt (fun j c p => (rimAt j c p).2.2.2.1)
    (fun j k c p => transportChildRim_first_val_eq refRows (basisRows curve j)
      (basisRows curve k) (refRim c p).2.2)
    diskBankAt first last t ht s

set_option cleanup.letToHave false in
/-- Convert `freeCut_wedgeDisk` to the `ChartSourceFamily` readback used by `preparePeriodsFromSplitWedges`. -/
public theorem freeCut_wedgeDisk_sources {sheets : Nat} {curve : Curve sheets}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    {products : RootProducts curve} (charts : ComponentCoordinates products)
    {refRows : curve.RowPolynomials (referenceCoefficients curve)}
    (saved : BoundaryGrid (prepareReciprocals charts refRows 3) neighborhoods higher 7)
    (frame : FixedSlopeFrame saved.source)
    {prepared : LiftedMeshes frame.domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
    {realized : prepared.VertexPreparation}
    {squareAt : Fin prepared.faces.holes.length → Geometry.Rational.Box}
    (collars : Collars (domains := frame.domains) realized 3 1 squareAt)
    {fine : collars.Refinement}
    {ordinaryPolynomial : CoefficientPolynomial}
    {constants : InverseRootComparison.Power.MismatchConstants ⟨sheets, neighborhoods.sheetsPositive⟩}
    {ceiling : {value : Rational //
      value = InverseRootPolynomial.Power.threshold ⟨sheets, neighborhoods.sheetsPositive⟩ ∧ 0 < value}}
    {sources : InverseSources prepared.cells ordinaryPolynomial constants ceiling}
    {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
    {caps : Caps collars fine fineRealized}
    {fineCoords : Coordinates fine.2.val}
    (models : LeafModels (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) fineCoords sources 0 0)
    (attached : FrameAttachment fineRealized caps)
    (perimeter : attached.Perimeter) (closed : perimeter.Closure)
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
    (diskObs diskModel : Nat → Nat)
    (hDiskObsGe : ∀ s, s ≤ diskObs s) (hDiskModelGe : ∀ s, s ≤ diskModel s)
    (hDiskObsMono : ∀ {a b}, a ≤ b → diskObs a ≤ diskObs b)
    (first last : Fin curve.differentialDimension) (t : Rational) (ht : 0 < t) (floor : Nat) :
    let chartAt := (attachedComponentBijection payments sameMesh perimeter).val.forward
    let refRim := fun row pos => cappedRimParameters (sourceFloor := 7) payments sameOrdinary sameMesh
      perimeter row pos (Subdivision.dyadicEdges fine.1 .first .last) rfl
    let rimAt (j : Fin curve.differentialDimension)
        (row : Fin perimeter.decomposition.components.length)
        (pos : Fin (perimeter.componentWordAt row).length) :
        CappedRimParameters (prepareReciprocals charts (basisRows curve j) 3) perimeter row pos (chartAt row) :=
      let orig := refRim row pos
      ⟨orig.1, orig.2.1, transportChildRim refRows (basisRows curve j) orig.2.2⟩
    let diskBankAt (j : Fin curve.differentialDimension) (s : Nat) :=
      (prepareCappedDiskPrimitiveBank charts (prepareReciprocals charts (basisRows curve j) 3)
        perimeter closed chartAt (rimAt j) (diskObs s) (diskModel s)).val
    let s := selectWedgeStage charts saved frame collars models attached perimeter
      fineInternal fineContacts banks chartAt (fun j c p => (rimAt j c p).2.2.2.1.val) first last t ht floor
    DiskWedgeValid (fun row => closed.1.get row)
      (fun st j c => (DiskRimPreparation.prepareClosureChartSources
        (saved := fun r k => (diskBankAt j k).get r)
        (zero := fun r => (prepareReciprocals charts (basisRows curve j) 3).prepareMixed (chartAt r) 0)
        hDiskObsGe hDiskModelGe hDiskObsMono c).1 st)
      first last t s
      (fun c _ w =>
        ⟨((diskBankAt first s).get c).2.2.1.1.val.primitive.value.eval w,
         ((diskBankAt last s).get c).2.2.1.1.val.primitive.value.eval w⟩)
      (fun c face =>
        let pos := Fin.cast (closed.1.get c).word_length face
        let next := Fin.cast (closed.1.get c).word_length.symm
          (cyclicSuccessor ((Nat.zero_le pos.val).trans_lt pos.isLt) pos)
        tripleCorner charts.site.val.center
          (((diskBankAt first s).get c).2.1.val next).val
          (((diskBankAt first s).get c).2.1.val face).val)
      (diskFaceDepth charts (basisRows curve first) (basisRows curve last) (diskModel s) t ht) :=
  freeCut_wedgeDisk charts saved frame collars models attached perimeter closed payments
    sameOrdinary sameMesh fineInternal fineContacts banks diskObs diskModel first last t ht floor

end Purelib.Curves.Superelliptic.Periods.HigherDegree
