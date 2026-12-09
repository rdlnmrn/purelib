module

import Purelib.Curves.Superelliptic.Branches.OrdinarySeams.SourceContacts.Cut
public import Purelib.Curves.Superelliptic.Branches.OrdinarySeams.SourceContacts
import Purelib.Curves.Superelliptic.Branches.OrdinarySeams.SourceContacts.Native
import Purelib.Curves.Superelliptic.Branches.Mesh.Incidence.DirectedSides
import Purelib.Curves.Superelliptic.Branches.Mesh.Incidence.ExteriorSides
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Curves.Superelliptic.Branches.Mesh.Vertices
import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts.SourceSides

/-! # Original paid exterior contacts cover the cross-cell cut sides -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Fin.Cyclic.Successor (cyclicSuccessor)
open Purelib.Polynomial
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Purelib.RootIsolation.Power.Frame.Preparation
open Region.Budget
open Mesh.EdgeBank (Entry)
open Purelib.Topology.Polygon.Stokes (OrientedEdge)
open Purelib.Topology.Surface.Sewing
open PrimitiveSewing (PrimitiveValues)
open SewnPrimitiveContacts (SourceContact)
open Purelib.Topology.Surface.Cut.Patch (CutPatch)
open Purelib.Topology.Surface.Sewing.PolygonSewing.PolygonStokes (BoundarySplit)

variable {chosenDepth sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}
  {faces : PuncturedFaces bank} {degree : Nat.Positive.RootDegree}
  {frames : RootIsolation.Power.Grid.FrameBank bank.grid degree}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : PuncturedFaces.CellMeshes.Refinement cells chosenDepth}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing

open Vertices.Meshes (Incidence)

variable {exteriors : Exteriors refined} {sewing : exteriors.Sewing}
  {vertices : VertexBank refined} {identified : sewing.Vertices vertices} {meshes : identified.Meshes}
  {leafCoordinates : Refinement.Coordinates refined} {retained : Coordinates sewing leafCoordinates}
  {candidateIndex : Fin sewing.candidates.length}

namespace Contacts

/-- Every opposite directed side across distinct ordinary cells comes from a retained paid exterior contact.

The two original exteriors recover their actual bounded entries and
incoming sheets. The retained candidate order decides which supplied
direction is the paid first side.
-/
public theorem crossCell_sourceContact (contacts : Contacts sewing leafCoordinates retained)
    (assembly : Incidence meshes) (first last : Fin assembly.count) (firstSide lastSide : Fin 3)
    (distinct : (assembly.decode first).1 ≠ (assembly.decode last).1)
    (opposite : (assembly.triangulation.faces last).edge lastSide =
      ((assembly.triangulation.faces first).edge firstSide).reverse) :
    ∃ (index : Fin contacts.count) (sheet : Fin degree.value),
      let contact := (contacts.get index).sourceContact assembly sheet
      let edge := (assembly.triangulation.faces first).edge firstSide
      edge = contact.left.project assembly.triangulation.faces ∨
        edge = contact.right.project assembly.triangulation.faces := by
  let edge := (assembly.triangulation.faces first).edge firstSide
  let other := (assembly.triangulation.faces last).edge lastSide
  have backwards : edge = other.reverse :=
    ((congrArg OrientedEdge.reverse opposite).trans edge.reverse_reverse).symm
  have firstBoundary := assembly.exterior_mem_of_opposite leafCoordinates first last firstSide lastSide
    distinct opposite
  have lastBoundary := assembly.exterior_mem_of_opposite leafCoordinates last first lastSide firstSide
    (fun same => distinct same.symm) backwards
  obtain ⟨firstOccurrence, firstSheet, _, firstRead⟩ :=
    Incidence.exterior_origin (assembly.decode first).1 edge firstBoundary
  obtain ⟨lastOccurrence, lastSheet, _, lastRead⟩ :=
    Incidence.exterior_origin (assembly.decode last).1 other lastBoundary
  let key (side : OrientedEdge vertices.count) := (vertices.coordinate side.start, vertices.coordinate side.finish)
  have lastKey := (identified.occurrenceEdge_coordinates lastOccurrence lastSheet).symm.trans
    (congrArg key (lastRead.trans opposite))
  have firstKey := (congrArg key firstRead).symm.trans
    (identified.occurrenceEdge_coordinates firstOccurrence firstSheet)
  have keys : lastOccurrence.key = firstOccurrence.key.swap :=
    lastKey.trans (congrArg Prod.swap firstKey)
  let paired := Exteriors.Candidate.ofOpposite firstOccurrence lastOccurrence keys
  let location := sewing.locate paired.val
  let index := Fin.cast contacts.count_eq.symm location.val
  have position : Fin.cast contacts.count_eq index = location.val := Fin.ext rfl
  have candidate := (congrArg sewing.candidateAt position).trans location.property
  have firstEq := congrArg Exteriors.Candidate.first candidate
  rcases paired.property with ⟨forward, _⟩ | ⟨backward, _⟩
  · let paid := contacts.get index
    have retained := congrArg (fun occurrence => identified.occurrenceEdge occurrence firstSheet)
      (firstEq.trans forward)
    have source := (paid.firstSource_occurrenceEdge assembly firstSheet).trans (retained.trans firstRead)
    exact ⟨index, firstSheet, .inl source.symm⟩
  · let paid := contacts.get index
    let contact := paid.sourceContact assembly lastSheet
    have retained := congrArg (fun occurrence => identified.occurrenceEdge occurrence lastSheet)
      (firstEq.trans backward)
    have source := (paid.firstSource_occurrenceEdge assembly lastSheet).trans (retained.trans lastRead)
    have reversed := contact.opposite.trans (congrArg OrientedEdge.reverse source)
    exact ⟨index, lastSheet, .inr (reversed.trans backwards.symm).symm⟩

/-- Two positive sources in different ordinary cells read their actual paid exterior mismatch.

The original directed sides identify the saved candidate and incoming
sheet. The same primitive table is used in the supplied orientation.
-/
public theorem crossCell_contact_mismatch (contacts : Contacts sewing leafCoordinates retained)
    (assembly : Incidence meshes)
    (actual : SourceContact assembly.triangulation.faces)
    (actualOrder : actual.left.last = cyclicSuccessor (by decide) actual.left.first ∧
      actual.right.last = cyclicSuccessor (by decide) actual.right.first)
    (values : Fin assembly.count → PrimitiveValues 3) :
    (assembly.decode actual.left.source).1 ≠ (assembly.decode actual.right.source).1 →
    ∃ (index : Fin contacts.count) (sheet : Fin degree.value),
      actual.mismatch values = ((contacts.get index).sourceContact assembly sheet).mismatch values := by
  intro distinct
  have left := actual.left.project_eq_edge (faces := assembly.triangulation.faces) actualOrder.1
  have right := actual.right.project_eq_edge (faces := assembly.triangulation.faces) actualOrder.2
  have shared := right.symm.trans (actual.opposite.trans (congrArg OrientedEdge.reverse left))
  obtain ⟨index, sheet, matchSide⟩ := contacts.crossCell_sourceContact assembly actual.left.source actual.right.source
    actual.left.first actual.right.first distinct shared
  let paid := (contacts.get index).sourceContact assembly sheet
  have order := (contacts.get index).sourceContact_cyclic assembly sheet
  refine ⟨index, sheet, actual.mismatch_eq_of_projected_side paid actualOrder.1 actualOrder.2 order.1 order.2
    (assembly.face_edge_injective leafCoordinates) values ?_⟩
  exact matchSide.elim (fun first => Or.inl (left.trans first)) (fun last => Or.inr (left.trans last))

/-- A sewn cross-cell seam has the squared mismatch of its actual retained paid contact.

The chosen pair uses the original directed face indices and corner
readbacks from the cut. The match transfers the same primitive values
in either order.
-/
public theorem crossCell_cut_mismatch (contacts : Contacts sewing leafCoordinates retained)
    (assembly : Incidence meshes)
    {firstIndices lastIndices : List (Fin assembly.count)}
    {firstBoundary lastBoundary : List (OrientedEdge vertices.count)}
    {first : CutPatch assembly.triangulation.faces firstIndices firstBoundary}
    {last : CutPatch assembly.triangulation.faces lastIndices lastBoundary}
    {firstBase : BoundarySplit firstBoundary} {lastBase : BoundarySplit lastBoundary}
    (seam : CutPatch.Seam first last firstBase lastBase)
    (opposite : lastBase.edge = firstBase.edge.reverse) (values : Fin assembly.count → PrimitiveValues 3) :
    let actual := SourceContact.ofSeam seam opposite
    (assembly.decode actual.left.source).1 ≠ (assembly.decode actual.right.source).1 →
    ∃ (index : Fin contacts.count) (sheet : Fin degree.value),
      actual.mismatch values = ((contacts.get index).sourceContact assembly sheet).mismatch values :=
  contacts.crossCell_contact_mismatch assembly (SourceContact.ofSeam seam opposite)
    (SourceContact.ofSeam_cyclic seam opposite) values

end Contacts

end PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
