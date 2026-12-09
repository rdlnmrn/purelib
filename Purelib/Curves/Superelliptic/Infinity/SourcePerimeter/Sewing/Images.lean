module

public import Purelib.Curves.Superelliptic.Infinity.PaidVertices.Terminal
public import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter.Incoming
public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Refinement.Images
import Purelib.Curves.Superelliptic.Infinity.FibreMatching.AffineSelection
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Matching
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Readings
import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter
import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Frame
import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.Curves.Superelliptic.Branches.Mesh.Vertices
import Purelib.RootIsolation.Power.Mesh.Edges.Coordinates
import Purelib.RootIsolation.Power.Mesh.Exterior
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Name.Basic
import Purelib.Data.Fin.Bijection.Orbit
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Geometry.Rational.Affine
import Purelib.Topology.Chain.PathBoundary.Cyclic

/-! Read both original image channels at successive edges of the retained perimeter orbit. -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open Purelib
open Purelib.Data
open Purelib.Data.Fin.Cyclic.Successor (cyclicSuccessor)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes.Incidence
open BoundaryPreparation
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.EdgeBank (Entry)
open Purelib.Topology.Polygon.Stokes (OrientedEdge)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart}

namespace ComponentPoint

/-- Compare both saved endpoint programs at a common original mapped boundary vertex.

The supplied equality identifies the literal signed finish and start.
The original endpoint inverse comparisons keep their selected sheets,
and the common vertex map compares the two retained root programs.
-/
private def sewn_endpoint_images {extra : Option (List Rational)} {payment : OuterRadius retained extra}
    {first last : Fin saved.sources.positions.length}
    {firstCoordinates : Occurrence.Coordinates (saved.occurrences.get first)}
    {lastCoordinates : Occurrence.Coordinates (saved.occurrences.get last)}
    {firstSheet lastSheet : Fin sheets} {requested : Nat}
    (ending : ComponentPoint saved payment first firstCoordinates firstSheet requested Subdivision.Endpoint.last)
    (beginning : ComponentPoint saved payment last lastCoordinates lastSheet requested Subdivision.Endpoint.first)
    (sewn : (saved.realized.identified.occurrenceEdge (saved.occurrences.get first) firstSheet).finish =
      (saved.realized.identified.occurrenceEdge (saved.occurrences.get last) lastSheet).start) :
    NamedEquivalent ending.image.1.name beginning.image.1.name ×
      NamedEquivalent ending.image.2.name beginning.image.2.name := by
  let identified := saved.realized.identified
  let firstOccurrence := saved.occurrences.get first
  let lastOccurrence := saved.occurrences.get last
  let firstMove := firstOccurrence.entry
  let lastMove := lastOccurrence.entry
  let firstEdge := firstMove.1.indexedEdge firstMove.2 firstSheet
  let lastEdge := lastMove.1.indexedEdge lastMove.2 lastSheet
  have firstPoint : ending.point.val = firstOccurrence.key.2 :=
    ending.point.property.1.trans ((firstOccurrence.point_eq 1).trans (Affine.line_one _ _))
  have lastPoint : beginning.point.val = lastOccurrence.key.1 :=
    beginning.point.property.1.trans ((lastOccurrence.point_eq 0).trans (Affine.line_zero _ _))
  have firstCoordinate := congrArg Prod.snd (identified.occurrenceEdge_coordinates firstOccurrence firstSheet)
  have lastCoordinate := congrArg Prod.fst (identified.occurrenceEdge_coordinates lastOccurrence lastSheet)
  have points : ending.point.val = beginning.point.val :=
    firstPoint.trans (firstCoordinate.symm.trans
      ((congrArg saved.realized.vertices.coordinate sewn).trans (lastCoordinate.trans lastPoint.symm)))
  let firstReading := Matching.get ending.matched ending.label
  let lastReading := Matching.get beginning.matched beginning.label
  let base := (NamedEquivalent.refl (Named.exact ending.point.val)).transport
    (Eq.refl _) (congrArg Named.exact points)
  let firstValue := Entry.SignedSamples.target_equivalent _
    (saved.meshes.refined.mesh firstOccurrence.face) (saved.meshes.refined.moves firstOccurrence.face)
    firstMove.1 firstOccurrence.bank_member firstCoordinates firstMove.2 firstSheet ending.readings
  let lastValue := Entry.SignedSamples.source_equivalent _
    (saved.meshes.refined.mesh lastOccurrence.face) (saved.meshes.refined.moves lastOccurrence.face)
    lastMove.1 lastOccurrence.bank_member lastCoordinates lastMove.2 lastSheet beginning.readings
  have finishValue := congrArg (fun values : CoherentNamed × CoherentNamed => values.2.name)
    (firstMove.1.indexedEdge_values firstMove.2 firstSheet)
  have startValue := congrArg (fun values : CoherentNamed × CoherentNamed => values.1.name)
    (lastMove.1.indexedEdge_values lastMove.2 lastSheet)
  let firstMapped := (firstValue.transport (Eq.refl _) finishValue.symm).trans
    (identified.cellMap_value firstOccurrence.face firstEdge.finish)
  let lastMapped := (lastValue.transport (Eq.refl _) startValue.symm).trans
    (identified.cellMap_value lastOccurrence.face lastEdge.start)
  have commonName := congrArg (fun index => (saved.realized.vertices.value index).name) sewn
  let common := (NamedEquivalent.refl _).transport (Eq.refl _) commonName
  let actual := (ending.valueAgreement.trans firstMapped).trans
    (common.trans (beginning.valueAgreement.trans lastMapped).symm)
  exact ⟨firstReading.baseEquivalent.trans (base.trans lastReading.baseEquivalent.symm), actual⟩

end ComponentPoint

namespace SourcePayments

variable {initial requested : Nat}

/-- Advance in the original source word, then pass to the next stored orbit label at its end. -/
@[expose] public def orbitSuccessor (payments : SourcePayments saved initial requested)
    {base : Fin sheets} (orbit : (FrameSources.Prefixes.returned payments.coarse).Orbit base)
    (round : Fin orbit.labels.length) (source : Fin saved.sources.positions.length) :
    Fin orbit.labels.length × Fin saved.sources.positions.length :=
  if later : source.val + 1 < saved.sources.positions.length then ⟨round, ⟨source.val + 1, later⟩⟩
  else ⟨cyclicSuccessor orbit.labels_positive round, firstSource⟩

/-- The exact successor joins the two original mapped vertices in directed order. -/
private theorem orbitSuccessor_vertex (payments : SourcePayments saved initial requested)
    {base : Fin sheets} (orbit : (FrameSources.Prefixes.returned payments.coarse).Orbit base)
    (round : Fin orbit.labels.length) (source : Fin saved.sources.positions.length) :
    let next := orbitSuccessor payments orbit round source
    (saved.realized.identified.occurrenceEdge (saved.occurrences.get source)
      ((payments.incoming.values source).forward (orbit.get round))).finish =
      (saved.realized.identified.occurrenceEdge (saved.occurrences.get next.2)
        ((payments.incoming.values next.2).forward (orbit.get next.1))).start := by
  let sheet := orbit.get round
  let stored := payments.sheetWords
  let before := FrameSources.SheetWords.endpoints payments.incoming stored sheet
  have sourceBound : source.val < (stored.get sheet).length :=
    source.isLt.trans_eq (stored.length sheet).symm
  have firstRead := stored.get_source sheet source sourceBound
  dsimp only [orbitSuccessor]
  split
  · rename_i later
    let target : Fin saved.sources.positions.length := ⟨source.val + 1, later⟩
    have targetBound : target.val < (stored.get sheet).length :=
      later.trans_eq (stored.length sheet).symm
    have lastRead := stored.get_source sheet target targetBound
    have joined := before.get_adjacent source.val targetBound
    exact (congrArg OrientedEdge.finish firstRead).symm.trans
      (joined.trans (congrArg OrientedEdge.start lastRead))
  · rename_i terminal
    let nextRound := cyclicSuccessor orbit.labels_positive round
    let nextSheet := orbit.get nextRound
    let target : Fin saved.sources.positions.length := firstSource
    have targetBound : target.val < (stored.get nextSheet).length :=
      target.isLt.trans_eq (stored.length nextSheet).symm
    have lastSource : source.val + 1 = saved.sources.positions.length :=
      Nat.le_antisymm source.isLt (Nat.le_of_not_gt terminal)
    have firstEnd := before.get_last ⟨source.val, sourceBound⟩
      (lastSource.trans (stored.length sheet).symm)
    let after := FrameSources.SheetWords.endpoints payments.incoming stored nextSheet
    have lastStart := after.get_first ⟨target.val, targetBound⟩ (Eq.refl 0)
    let anchor := saved.sources.anchorCorner payments.regulars
    have anchorRead := congrArg
      (fun label => saved.realized.identified.cellMap anchor.face (anchor.index label))
      (orbit.successor round)
    have lastRead := stored.get_source nextSheet target targetBound
    exact (congrArg OrientedEdge.finish firstRead).symm.trans
      (firstEnd.trans (anchorRead.trans (lastStart.symm.trans (congrArg OrientedEdge.start lastRead))))

/-- Compare both original paid names across every ordered join of this retained perimeter orbit.

The two endpoints belong to their same paid incoming words. Across the
closing source, the published orbit successor uses the stored returned
physical label, including the last-to-first join of the full orbit.
-/
public def orbit_successor_images (payments : SourcePayments saved initial requested)
    {base : Fin sheets} (orbit : (FrameSources.Prefixes.returned payments.coarse).Orbit base)
    (round : Fin orbit.labels.length) (source : Fin saved.sources.positions.length) :
    let next := orbitSuccessor payments orbit round source
    let ending := (atIncoming payments payments.incoming (orbit.get round) source).values.endpoints.val.2
    let beginning := (atIncoming payments payments.incoming (orbit.get next.1) next.2).values.endpoints.val.1
    NamedEquivalent ending.image.1.name beginning.image.1.name ×
      NamedEquivalent ending.image.2.name beginning.image.2.name := by
  let next := orbitSuccessor payments orbit round source
  let ending := (atIncoming payments payments.incoming (orbit.get round) source).values.endpoints.val.2
  let beginning := (atIncoming payments payments.incoming (orbit.get next.1) next.2).values.endpoints.val.1
  exact ComponentPoint.sewn_endpoint_images ending beginning (orbitSuccessor_vertex payments orbit round source)

/-- Compare the last actual paid target with the next saved incoming endpoint in both image channels.

The terminal index reads the original paid point bank at its selected
depth. Its comparison at the same signed endpoint composes with the
original perimeter join, including the closing source and orbit wrap.
-/
public def orbit_terminal_successor_images (payments : SourcePayments saved initial requested)
    {base : Fin sheets} (orbit : (FrameSources.Prefixes.returned payments.coarse).Orbit base)
    (round : Fin orbit.labels.length) (source : Fin saved.sources.positions.length) :
    let next := orbitSuccessor payments orbit round source
    let ending := (atIncoming payments payments.incoming (orbit.get round) source).values
    let terminal := ComponentSampling.PaidVertices.targetPoint saved.radius payments.branch ending
      (ComponentSampling.PaidVertices.terminalTargetIndex saved.radius payments.branch ending)
    let beginning := (atIncoming payments payments.incoming (orbit.get next.1) next.2).values.endpoints.val.1
    NamedEquivalent terminal.image.1.name beginning.image.1.name ×
      NamedEquivalent terminal.image.2.name beginning.image.2.name := by
  let ending := (atIncoming payments payments.incoming (orbit.get round) source).values
  let terminal := ComponentSampling.PaidVertices.terminalTarget_images saved.radius payments.branch ending
  let joined := orbit_successor_images payments orbit round source
  exact ⟨terminal.1.trans joined.1, terminal.2.trans joined.2⟩

end SourcePayments
end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
