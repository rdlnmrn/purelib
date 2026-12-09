module

public import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter.PaidDepth

public import Purelib.Approximation.Gaussian.Equivalence
public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Refinement.Images
public import Purelib.Curves.Superelliptic.Infinity.PaidVertices.Refinement
public import Purelib.Curves.Superelliptic.Infinity.PaidVertices.Points
public import Purelib.Curves.Superelliptic.Infinity.OrbitAnchor.Collars
import Purelib.Curves.Superelliptic.Infinity.PaidVertices.RefinedImages
import Purelib.Curves.Superelliptic.Infinity.VertexPayments
import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.Curves.Superelliptic.Branches.Mesh.Refinement.Occurrences.Coordinates
import Purelib.Data.Nat.Order
import Purelib.Data.Nat.Subtraction
import Purelib.RootIsolation.Power.Mesh.Edges.Coordinates
import Purelib.Topology.Surface.Sewing.VertexSewing
public import Purelib.Curves.Superelliptic.Branches.Attachment.Frame
import Purelib.Curves.Superelliptic.Branches.Attachment.Frame.ChildEdge

import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Frame.Refinement.Children
import Purelib.Curves.Superelliptic.Branches.Mesh.Refinement.Occurrences.Children

/-! # Named child image comparison on an original attached refinement -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.SourcePayments.Radial.ChartOrbitCapFrame

open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open Purelib.Curves.Superelliptic.Charts.Infinity.Attachment (OwnerCorrespondence)
open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.RootIsolation.Power.Frame.Preparation renaming Budget -> ParameterBudget
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh (EdgeBank)
open Purelib.Topology.Polygon.Stokes (OrientedEdge)
open Purelib.Topology.Surface.Sewing
open BranchGrid (Framed)
open BranchGrid.LiftedMeshes.VertexPreparation (Collars)
open BranchGrid.PuncturedFaces.CellMeshes (Refinement)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement (Exteriors Retains)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes.Incidence
open BoundaryPreparation
open ComponentSampling (PaidVertices)

section OrdinaryOwner

variable {sheets : Nat} {curve : Curve sheets} {neighborhoodBank : Neighborhoods curve}
  {higherDegree : 1 < curve.polynomial.natDegree}

/-- The framed owner, its ordinary mesh and its original realized vertices. -/
private abbrev Ordinary (neighborhoods : Neighborhoods curve)
    (higher : 1 < curve.polynomial.natDegree) :=
  (owner : (base : BoundaryGrid.Source neighborhoods higher) × BoundaryGrid.Framing base) ×
    (meshes : BoundaryGrid.Meshes owner.2) × BoundaryGrid.Realized meshes

set_option genInjectivity false in
/-- The same original signed occurrence and its bounded index in an ordinary realization. -/
private structure SourceOccurrence (ordinary : Ordinary neighborhoodBank higherDegree) where
  /-- The side classifications on the ordinary vertex realization. -/
  sides : BoundaryGrid.Sides ordinary.2.2
  /-- The incidence assembly on the ordinary vertex realization. -/
  assembly : BoundaryGrid.Assembly ordinary.2.2
  /-- The boundary preparation built from the retained sides and assembly. -/
  boundary : BoundaryGrid.Boundary sides assembly
  /-- The signed source word built on the retained boundary and frame. -/
  sources : BoundaryGrid.Sources ordinary.1.2 boundary
  /-- The ordered source occurrences of the retained signed source word. -/
  occurrences : BoundaryGrid.Occurrences sources
  /-- The bounded position selecting one signed occurrence in the word. -/
  index : Fin sources.positions.length

namespace SourceOccurrence

variable {ordinary : Ordinary neighborhoodBank higherDegree}

/-- The selected signed occurrence in its actual ordinary exterior. -/
private abbrev get (coarse : SourceOccurrence ordinary) :=
  coarse.occurrences.get coarse.index

end SourceOccurrence

section Samples

variable {ordinary : Ordinary neighborhoodBank higherDegree}
  (coarse : SourceOccurrence ordinary) (extra : Nat) (sheet : Fin sheets) (child : Fin (2 ^ extra))
  {fine : Refinement ordinary.2.1.cells (ordinary.2.1.cells.depth + extra)} {exteriors : Exteriors fine}
  {intervals : List Subdivision.ParameterEdge}

/-- The selected fine child's original inverse bank and its signed programs at the displayed clock. -/
private def Samples (word : Occurrence.Subdivision exteriors coarse.get extra sheet intervals)
    (clock : Subdivision.Endpoint) : Type _ :=
  let index := Fin.cast word.edges_length.symm child
  let face := coarse.get.face
  let coarseCell := ordinary.2.1.cells.get face
  let budget := coarseCell.budget.withDepthFloor coarseCell.comparison.floor
    |>.withDepthFloor (ordinary.2.1.cells.depth + extra)
  (coordinates : EdgeBank.Entry.Coordinates (fine.mesh face) (word.selected index).1) ×
    EdgeBank.Entry.SignedSamples budget (fine.mesh face) (fine.moves face) (word.selected index).1
      (word.selected_member index) coordinates (word.selected index).2 (word.incoming index)
      clock.parameter clock.inside

/-- Both named channels of the same signed fine sample. -/
private def names (word : Occurrence.Subdivision exteriors coarse.get extra sheet intervals)
    (clock : Subdivision.Endpoint) (samples : Samples coarse extra sheet child word clock) : Named × Named :=
  let index := Fin.cast word.edges_length.symm child
  let inside := EdgeBank.Entry.orientedTime_inside (word.selected index).2 clock.inside
  ⟨(EdgeBank.Entry.Samples.input (inside := inside) samples.2).toApproximation.toNamed,
    (EdgeBank.Entry.Samples.value (inside := inside) samples.2).name⟩

/-- Prepare one signed fine sample through the original selected move and source inverse bank. -/
private def prepareSamples
    (word : Occurrence.Subdivision exteriors coarse.get extra sheet intervals)
    (clock : Subdivision.Endpoint) (atLeastTwo : 2 ≤ sheets) :
    Samples coarse extra sheet child word clock := by
  let index := Fin.cast word.edges_length.symm child
  let face := coarse.get.face
  let coarseCell := ordinary.2.1.cells.get face
  let budget := coarseCell.budget.withDepthFloor coarseCell.comparison.floor
    |>.withDepthFloor (ordinary.2.1.cells.depth + extra)
  let entry := word.selected index
  let mesh := fine.mesh face
  let moves := fine.moves face
  let coordinates : EdgeBank.Entry.Coordinates mesh entry.1 :=
    EdgeBank.Entry.Coordinates.ofEntry budget mesh entry.1 atLeastTwo
  let readings : EdgeBank.Entry.SignedSamples budget mesh moves entry.1 (word.selected_member index)
      coordinates entry.2 (word.incoming index) clock.parameter clock.inside :=
    EdgeBank.Entry.signedSamples budget mesh moves entry.1 (word.selected_member index) coordinates
      entry.2 (word.incoming index) clock.parameter clock.inside
  exact ⟨coordinates, readings⟩

end Samples

/-- The paid comparison as a function of the actual fine realization and its one original signed child. -/
private def CompareAt (ordinary : Ordinary neighborhoodBank higherDegree)
    (coarse : SourceOccurrence ordinary) (extra : Nat) (sheet : Fin sheets) (child : Fin (2 ^ extra))
    (intervals : List Subdivision.ParameterEdge) (clock : Subdivision.Endpoint) (paid : Named × Named) : Type _ :=
  (fine : Refinement ordinary.2.1.cells (ordinary.2.1.cells.depth + extra)) →
  (exteriors : Exteriors fine) →
  Retains ordinary.2.1.refined fine →
  (word : Occurrence.Subdivision exteriors coarse.get extra sheet intervals) →
  (samples : Samples coarse extra sheet child word clock) →
  let actual := names coarse extra sheet child word clock samples
  NamedEquivalent paid.1 actual.1 × NamedEquivalent paid.2 actual.2

/-- A signed coarse source and its fine-child comparison over that same ordinary owner. -/
private def ComparedSource (ordinary : Ordinary neighborhoodBank higherDegree)
    (extra : Nat) (sheet : Fin sheets) (child : Fin (2 ^ extra))
    (intervals : List Subdivision.ParameterEdge) (clock : Subdivision.Endpoint) (paid : Named × Named) : Type _ :=
  (coarse : SourceOccurrence ordinary) × CompareAt ordinary coarse extra sheet child intervals clock paid

/-- Move the paid child comparison along the exact framed ordinary realization.

The selected sheet, bounded child, fine clock and paid names stay fixed.
The same dependent signed occurrence is carried with the ordinary owner.
-/
private def transportComparison {original chart : Ordinary neighborhoodBank higherDegree}
    (same : original = chart) (coarse : SourceOccurrence original)
    (extra : Nat) (sheet : Fin sheets) (child : Fin (2 ^ extra))
    (intervals : List Subdivision.ParameterEdge) (clock : Subdivision.Endpoint) (paid : Named × Named)
    (compare : CompareAt original coarse extra sheet child intervals clock paid) :
    ComparedSource chart extra sheet child intervals clock paid :=
  Eq.ndrec (motive := fun ordinary => ComparedSource ordinary extra sheet child intervals clock paid)
    ⟨coarse, compare⟩ same

universe u v w

/-- A transported dependent pair keeps its exact first projection. -/
private theorem fst_ndrec {α : Sort u} {F : α → Type v} {G : (owner : α) → F owner → Type w}
    {first last : α} (same : first = last) (value : Sigma (G first)) :
    (Eq.ndrec (motive := fun owner => Sigma (G owner)) value same).1 =
      Eq.ndrec (motive := F) value.1 same := by
  cases same
  rfl

/-- The transported comparison retains its original signed occurrence independently of the fine clock and names. -/
private theorem transportComparison_occurrence {original chart : Ordinary neighborhoodBank higherDegree}
    (same : original = chart) (coarse : SourceOccurrence original)
    (extra : Nat) (sheet : Fin sheets) (child : Fin (2 ^ extra))
    (intervals : List Subdivision.ParameterEdge) (clock : Subdivision.Endpoint) (paid : Named × Named)
    (compare : CompareAt original coarse extra sheet child intervals clock paid) :
    (transportComparison same coarse extra sheet child intervals clock paid compare).1 =
      Eq.ndrec (motive := SourceOccurrence) coarse same :=
  fst_ndrec same (G := fun owner actual => CompareAt owner actual extra sheet child intervals clock paid)
    ⟨coarse, compare⟩

end OrdinaryOwner

section PaidChild

variable {sheets : Nat} {curve : Curve sheets} {products : RootProducts curve}
  {charts : ComponentCoordinates products} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  (grid : BoundaryGrid retained neighborhoods higher movementStart)
  (position : Fin grid.sources.positions.length)
  (coordinates : Occurrence.Coordinates (grid.occurrences.get position)) (sheet : Fin sheets)
  {initial requested : Nat}
  (branch : SourceComponentSampling.BranchPayments retained grid.radius)
  {degree : Nat.Positive.RootDegree}
  {budget : ParameterBudget grid.framed.bank.ambient.normSqBound⁻¹ (grid.framed.bank.radius ^ 2)⁻¹ degree}
  (vertices : PaidVertices (saved := grid) (source := position) (coordinates := coordinates)
    (sheet := sheet) grid.radius branch initial requested degree budget)
  (extra : Nat) (intervals : List Subdivision.ParameterEdge)
  (intervalsRead : intervals = Subdivision.dyadicEdges extra .first .last)
  (additional : Nat) (depthRead : PaidVertices.depth grid.radius branch vertices = extra + additional)
  (child : Fin (2 ^ extra)) (clock : Fin (Subdivision.dyadicTargets additional .first .last).length)

/-- Read the framed owner and ordinary realization directly from the paid grid. -/
private def originalOrdinary : Ordinary neighborhoods higher :=
  ⟨⟨grid.source, grid.framed⟩, grid.meshes, grid.realized⟩

/-- Read the signed source occurrence and bounded position from that same paid grid. -/
private def originalOccurrence : SourceOccurrence (originalOrdinary grid) :=
  ⟨grid.sides, grid.assembly, grid.boundary, grid.sources, grid.occurrences, position⟩

/-- Compare an original paid target with the same signed child after recovering its original endpoint anchor. -/
private def comparePaidChild :
    let ordinary := originalOrdinary grid
    let coarse := originalOccurrence grid position
    let unitClock := (Subdivision.dyadicTargets additional .first .last).get clock
    let lengthRead := (congrArg List.length intervalsRead).trans (Subdivision.dyadicEdges_length extra .first .last)
    let childIndex := Fin.cast lengthRead.symm child
    let target := PaidVertices.refinedTargetIndex grid.radius branch vertices
      intervals intervalsRead additional depthRead childIndex clock
    let selected := PaidVertices.targetPoint grid.radius branch vertices target
    CompareAt ordinary coarse extra sheet child intervals unitClock ⟨selected.image.1.name, selected.image.2.name⟩ :=
  fun refined exteriors retains word samples => by
    let unitClock := (Subdivision.dyadicTargets additional .first .last).get clock
    let index := Fin.cast word.edges_length.symm child
    let lengthRead := (congrArg List.length intervalsRead).trans (Subdivision.dyadicEdges_length extra .first .last)
    let childIndex := Fin.cast lengthRead.symm child
    let interval := intervals[index.val]'(index.isLt.trans_eq word.intervals_length)
    let endpoint := if (word.selected index).2 then interval.right else interval.left
    let anchorSamples := Occurrence.samples grid.meshes.cells grid.meshes.refined
      (exteriors := grid.realized.sewn.1) (grid.occurrences.get position) coordinates
      sheet endpoint.parameter endpoint.inside
    let coarse := originalOccurrence grid position
    let fineNames := names coarse extra sheet child word unitClock samples
    let relation (paidIndex : Fin intervals.length) :=
      let target := PaidVertices.refinedTargetIndex grid.radius branch vertices
        intervals intervalsRead additional depthRead paidIndex clock
      let selected := PaidVertices.targetPoint grid.radius branch vertices target
      NamedEquivalent selected.image.1.name fineNames.1 × NamedEquivalent selected.image.2.name fineNames.2
    have compared : relation (Fin.cast word.intervals_length index) :=
      PaidVertices.refinedTargetImages (saved := grid) (source := position) (coordinates := coordinates)
        (sheet := sheet) (fine := refined) (fineExteriors := exteriors) (intervals := intervals)
        (spatialDepth := extra) grid.radius branch vertices intervalsRead additional depthRead
        word index clock retains anchorSamples samples.1 samples.2
    have sameChild : Fin.cast word.intervals_length index = childIndex := Fin.ext rfl
    exact Eq.mp (congrArg relation sameChild) compared

end PaidChild

set_option genInjectivity false in
/-- The original directed edge in the attached cap frame and both names at its signed fine clock.

The comparisons are indexed by the named images of the original paid
target. The edge lies in the actual capped realization and the two
comparisons retain the same fine signed sample.
-/
public structure RefinedChildImages
    {vertices : Nat} (boundary : List (OrientedEdge vertices)) (paid : Named × Named) where
  /-- The oriented edge in the attached cap boundary. -/
  edge : {edge : OrientedEdge vertices // edge ∈ boundary}
  /-- The pair of named affine channels sampled at the signed fine clock. -/
  fine : Named × Named
  /-- The named equivalence comparing the paid base image with the fine base channel. -/
  baseEquivalent : NamedEquivalent paid.1 fine.1
  /-- The named equivalence comparing the paid value image with the fine value channel. -/
  valueEquivalent : NamedEquivalent paid.2 fine.2

section AttachedChild

variable {sheets : Nat} {curve : Curve sheets} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {source : BoundaryGrid.Source neighborhoods higher}
  (domains : Framed.ChartDomains source)
  (prepared : BoundaryGrid.Meshes domains.val) (realized : BoundaryGrid.Realized prepared)
  {start : Nat} {request : Rational}
  (collars : Collars (domains := domains) realized start request) (fine : collars.Refinement)
  (fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩)
  (caps : Collars.Caps collars fine fineRealized)
  (attached : Collars.Caps.FrameAttachment fineRealized caps)

/-- Read the framed owner and supplied ordinary realization of this attachment. -/
private abbrev attachmentOrdinary : Ordinary neighborhoods higher :=
  ⟨⟨source, domains.val⟩, prepared, realized⟩

/-- Read the exact prepared signed word through the supplied transported coarse occurrence. -/
@[inline] private def attachedChildWord
    (coarse : SourceOccurrence (attachmentOrdinary domains prepared realized))
    (sheet : Fin sheets) (intervals : List Subdivision.ParameterEdge)
    (intervalsRead : intervals = Subdivision.dyadicEdges fine.1 .first .last) :
    Occurrence.Subdivision fineRealized.sewn.1 coarse.get fine.1 sheet intervals :=
  Occurrence.prepareSubdivision (source := prepared.refined) (fine := fine.2.val)
    (exteriors := realized.sewn.1) fineRealized.sewn.1 fine.2.property.2.1 coarse.get fine.1
    (Purelib.Data.Nat.Subtraction.add_sub_cancel_left _ _).symm sheet .first .last rfl rfl intervals intervalsRead

/-- The mapped signed edge reads one retained word position in the cap's vertex bank. -/
@[inline] private def mappedAttachedChildEdge
    (coarse : SourceOccurrence (attachmentOrdinary domains prepared realized))
    {sheet : Fin sheets} {intervals : List Subdivision.ParameterEdge}
    (word : Occurrence.Subdivision fineRealized.sewn.1 coarse.get fine.1 sheet intervals)
    (index : Fin word.edges.length) :
    OrientedEdge (fineRealized.vertices.count + caps.counts.total) :=
  let localEdge : OrientedEdge (fine.2.val.mesh coarse.get.face).vertices.count := word.edges.get index
  VertexSewing.OrientedEdge.map (Fin.castAdd caps.counts.total)
    (VertexSewing.OrientedEdge.map (fineRealized.identified.cellMap coarse.get.face) localEdge)

/-- Compare the one supplied prepared child and retain the exact mapped edge readback. -/
@[inline] private def comparePreparedChild (sheet : Fin sheets)
    (child : Fin (2 ^ fine.1))
    (intervals : List Subdivision.ParameterEdge)
    (clock : Subdivision.Endpoint) (atLeastTwo : 2 ≤ sheets) (paid : Named × Named)
    (charted : ComparedSource (attachmentOrdinary domains prepared realized) fine.1 sheet child
      intervals clock paid)
    (word : Occurrence.Subdivision fineRealized.sewn.1 charted.1.get fine.1 sheet intervals) :
    {outcome : RefinedChildImages attached.1.val.family.attachment.indexed.triangulation.boundary paid //
      outcome.edge.val = attached.childEdge charted.1.occurrences charted.1.index child sheet} := by
  let coarse := charted.1
  let index := Fin.cast word.edges_length.symm child
  let samples := prepareSamples (fine := fine.2.val) (exteriors := fineRealized.sewn.1)
    coarse fine.1 sheet child word clock atLeastTwo
  let actual := names coarse fine.1 sheet child word clock samples
  let edge := mappedAttachedChildEdge domains prepared realized collars fine fineRealized caps coarse word index
  have member := attached.subdivision_child_mem coarse.occurrences coarse.index word child
  have identified := attached.subdivision_child_eq coarse.occurrences coarse.index word child
  let compared := charted.2 fine.2.val fineRealized.sewn.1 fine.2.property.1 word samples
  exact ⟨⟨⟨edge, member⟩, actual, compared.1, compared.2⟩, identified⟩

/-- Compare the actual child in the attached boundary using its stored fine realization and signed sample. -/
private def compareAttachedChild (sheet : Fin sheets)
    (child : Fin (2 ^ fine.1))
    (intervals : List Subdivision.ParameterEdge)
    (intervalsRead : intervals = Subdivision.dyadicEdges fine.1 .first .last)
    (clock : Subdivision.Endpoint) (atLeastTwo : 2 ≤ sheets) (paid : Named × Named)
    (charted : ComparedSource (attachmentOrdinary domains prepared realized) fine.1 sheet child
      intervals clock paid) :=
  let word := attachedChildWord domains prepared realized collars fine fineRealized charted.1
    sheet intervals intervalsRead
  comparePreparedChild (curve := curve) (neighborhoods := neighborhoods) (higher := higher) (source := source)
    (start := start) (request := request) domains prepared realized collars fine fineRealized caps attached
    sheet child intervals clock atLeastTwo paid charted word

end AttachedChild

section RetainedChild

variable {sheets : Nat} {curve : Curve sheets} {products : RootProducts curve}
  {charts : ComponentCoordinates products} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  (grid : BoundaryGrid retained neighborhoods higher movementStart)
  {source : BoundaryGrid.Source neighborhoods higher} (domains : Framed.ChartDomains source)
  (prepared : BoundaryGrid.Meshes domains.val) (realized : BoundaryGrid.Realized prepared)
  (sameOrdinary :
    let Ordinary := fun owner : (base : BoundaryGrid.Source neighborhoods higher) × BoundaryGrid.Framing base =>
      (meshes : BoundaryGrid.Meshes owner.2) × BoundaryGrid.Realized meshes
    (⟨⟨grid.source, grid.framed⟩, ⟨grid.meshes, grid.realized⟩⟩ : Sigma Ordinary) =
      ⟨⟨source, domains.val⟩, ⟨prepared, realized⟩⟩)
  {collarStart : Nat} {collarRequest : Rational}
  (collars : Collars (domains := domains) realized collarStart collarRequest)
  (fine : collars.Refinement)
  (fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩)
  (caps : Collars.Caps collars fine fineRealized)
  (attached : Collars.Caps.FrameAttachment fineRealized caps)
  {sourceFloor frameRequest : Nat}
  (payments : SourcePayments grid (Nat.max sourceFloor fine.1) frameRequest)

/-- The original occurrence and its retained incoming sheet in the supplied chart realization. -/
private def retainedChildHost (sheet : Fin sheets) (position : Fin grid.sources.positions.length) :
    SourceOccurrence (attachmentOrdinary domains prepared realized) × Fin sheets :=
  let coarse : SourceOccurrence (attachmentOrdinary domains prepared realized) :=
    Eq.ndrec (motive := fun owner : Ordinary neighborhoods higher => SourceOccurrence owner)
      (originalOccurrence grid position) sameOrdinary
  ⟨coarse, (FrameSources.Incoming.values payments.incoming position).forward sheet⟩

/-- The actual fine residual source and its propagated physical incoming sheet. -/
public def retainedChildSource
    (sheet : Fin sheets) (position : Fin grid.sources.positions.length) (child : Fin (2 ^ fine.1)) :
    Fin attached.2.1.positions.length × Fin sheets :=
  let host := retainedChildHost grid domains prepared realized sameOrdinary collars fine
    payments sheet position
  let coarse := host.1.sources
  let occurrences := host.1.occurrences
  let index := host.1.index
  ⟨FrameSources.refinementSource coarse attached.2.1 index child,
    ((occurrences.get index).childSheetTransport fine.2.val child).forward host.2⟩

/-- A returned comparison retains the exact signed edge of its original paid source and child. -/
@[expose] public def RetainedChildEdgeReadback
    (sheet : Fin sheets) (position : Fin grid.sources.positions.length) (child : Fin (2 ^ fine.1))
    {paid : Named × Named}
    (outcome : RefinedChildImages attached.1.val.family.attachment.indexed.triangulation.boundary paid) : Prop :=
  let address := retainedChildSource grid domains prepared realized sameOrdinary collars fine fineRealized caps
    attached payments sheet position child
  outcome.edge.val = VertexSewing.OrientedEdge.map (Fin.castAdd caps.counts.total)
    (fineRealized.identified.occurrenceEdge (attached.2.2.get address.1) address.2)

/-- Compare a paid child on the supplied original grid and its retained attached refinement.

The ordinary-owner equality carries the single source and its comparison
to the frame consumed by the actual capped attachment.
-/
@[inline] public def compareRetainedChildWithEdge (atLeastTwo : 2 ≤ sheets)
    (sheet : Fin sheets) (position : Fin grid.sources.positions.length)
    (child : Fin (2 ^ fine.1))
    (clock :
      let row := SourcePayments.get payments position
      let localSheet := (FrameSources.Incoming.values payments.incoming position).forward sheet
      let vertices := (row.2.get localSheet).values
      let additional := PaidVertices.depth grid.radius payments.branch vertices - fine.1
      Fin (Subdivision.dyadicTargets additional .first .last).length) :=
  let row := SourcePayments.get payments position
  let localSheet : Fin sheets := (FrameSources.Incoming.values payments.incoming position).forward sheet
  let vertices := (row.2.get localSheet).values
  let extra := fine.1
  let intervals := Subdivision.dyadicEdges extra .first .last
  let additional := PaidVertices.depth grid.radius payments.branch vertices - extra
  let depthRead : PaidVertices.depth grid.radius payments.branch vertices = extra + additional :=
    atIncoming_spatialDepth payments sheet position (Purelib.Data.Nat.Order.le_max_right sourceFloor extra)
  let childIndex := Fin.cast (Subdivision.dyadicEdges_length extra .first .last).symm child
  let target := PaidVertices.refinedTargetIndex grid.radius payments.branch vertices
    intervals rfl additional depthRead childIndex clock
  let selected := PaidVertices.targetPoint grid.radius payments.branch vertices target
  let unitClock := (Subdivision.dyadicTargets additional .first .last).get clock
  let original := originalOrdinary grid
  let chart := attachmentOrdinary domains prepared realized
  let coarse := originalOccurrence grid position
  let compare := comparePaidChild (sheets := sheets) (curve := curve) (products := products)
    (charts := charts) (coefficients := coefficients) (rows := rows) (start := start)
    (retained := retained) (neighborhoods := neighborhoods) (higher := higher)
    (movementStart := movementStart) (initial := Nat.max sourceFloor extra) (requested := frameRequest)
    (degree := payments.bank.degree.val) (budget := payments.bank.budget)
    grid position row.1 localSheet payments.branch vertices extra intervals rfl additional depthRead child clock
  let charted := transportComparison (curve := curve) (neighborhoodBank := neighborhoods)
    (higherDegree := higher) (original := original) (chart := chart)
    sameOrdinary coarse extra localSheet child intervals unitClock
    ⟨selected.image.1.name, selected.image.2.name⟩ compare
  let compared := compareAttachedChild (curve := curve) (neighborhoods := neighborhoods)
    (higher := higher) (source := source) (start := collarStart) (request := collarRequest)
    domains prepared realized collars fine fineRealized caps attached localSheet child intervals rfl unitClock
    atLeastTwo ⟨selected.image.1.name, selected.image.2.name⟩ charted
  let edgeOf (occurrence : SourceOccurrence chart) :=
    attached.childEdge occurrence.occurrences occurrence.index child localSheet
  let signedEdge : compared.val.edge.val = edgeOf charted.1 := compared.property
  let host := retainedChildHost grid domains prepared realized sameOrdinary collars fine
    payments sheet position
  let fineEdge := attached.childEdge_occurrence host.1.occurrences host.1.index child host.2
  let sourceRead := transportComparison_occurrence sameOrdinary coarse extra localSheet child intervals unitClock
    ⟨selected.image.1.name, selected.image.2.name⟩ compare
  let read : RetainedChildEdgeReadback grid domains prepared realized sameOrdinary collars fine fineRealized caps
      attached payments sheet position child compared.val :=
    (signedEdge.trans (congrArg edgeOf sourceRead)).trans fineEdge
  Subtype.mk compared.val read

/-- Compare a paid child on the supplied original grid and its retained attached refinement.

The ordinary-owner equality carries the single source and its comparison
to the frame consumed by the actual capped attachment.
-/
public def compareRetainedChild (atLeastTwo : 2 ≤ sheets)
    (sheet : Fin sheets) (position : Fin grid.sources.positions.length)
    (child : Fin (2 ^ fine.1))
    (clock :
      let row := SourcePayments.get payments position
      let localSheet := (FrameSources.Incoming.values payments.incoming position).forward sheet
      let vertices := (row.2.get localSheet).values
      let additional := PaidVertices.depth grid.radius payments.branch vertices - fine.1
      Fin (Subdivision.dyadicTargets additional .first .last).length) :=
  (compareRetainedChildWithEdge (sheets := sheets) (curve := curve) (products := products)
    (charts := charts) (coefficients := coefficients) (rows := rows) (start := start) (retained := retained)
    (neighborhoods := neighborhoods) (higher := higher) (movementStart := movementStart)
    (grid := grid) (source := source) (domains := domains) (prepared := prepared) (realized := realized)
    (sameOrdinary := sameOrdinary) (collarStart := collarStart) (collarRequest := collarRequest)
    (collars := collars) (fine := fine) (fineRealized := fineRealized) (caps := caps) (attached := attached)
    (sourceFloor := sourceFloor) (frameRequest := frameRequest) (payments := payments)
    atLeastTwo sheet position child clock).val

end RetainedChild

end BoundaryGrid.SourcePayments.Radial.ChartOrbitCapFrame
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
