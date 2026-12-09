module

public import Purelib.Curves.Superelliptic.Branches.ParameterPath.Refinement.Occurrences
import Purelib.Curves.Superelliptic.Branches.Mesh.Occurrences
import Purelib.Curves.Superelliptic.Branches.Holes
import Purelib.Curves.Superelliptic.Branches.Mesh.Sewing
import Purelib.Curves.Superelliptic.Branches.Mesh.Vertices
import Purelib.Curves.Superelliptic.Branches.Mesh.Refinement.Occurrences
import Purelib.RootIsolation.Power.Mesh.Exterior.Words.Prefix
import Purelib.RootIsolation.Power.Mesh.Exterior.Hosts
import Purelib.RootIsolation.Power.Mesh.Exterior
import Purelib.RootIsolation.Power.Frame.Preparation.Region.Vertices
import Purelib.Geometry.Rectangle.Partition.PreparedBoxBoundary.Walk.Subdivision
import Purelib.Data.Fin.Bijection.Path
import Purelib.Data.List.Map
import Purelib.Data.List.OfFn.Basic
import Purelib.Topology.Surface.Sewing.VertexSewing

/-! Saved fine source hosts are original chosen-depth hole-boundary
occurrences at their exact propagated sheets. Full signed keys and the
same cached exterior locations identify the retained occurrences; no
host, source word, boundary, vertex map or sheet transport is rebuilt. -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.List
open Purelib.Data.Vector (DependentVector)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Purelib.Geometry.Rational
open Purelib.Riemann.Branches.ClearSheetContinuation
open Framed (ChartDomains)
open Purelib.Geometry.Rectangle.Partition
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh (EdgeBank)
open PuncturedFaces.CellMeshes.Refinement (Exteriors)
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.EdgeBank.Exterior (LiftedWord)

variable {sheets : Nat}
  {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original} {faces : PuncturedFaces domains.val.bank}
  {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : PuncturedFaces.CellMeshes.Refinement cells}
  {exteriors : PuncturedFaces.CellMeshes.Refinement.Exteriors refined}
  {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
  {sewing : exteriors.Sewing} {vertices : PuncturedFaces.CellMeshes.Refinement.VertexBank refined}
  {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
  {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {base : Fin sheets}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

variable {cycle : lifted.Cycle base} {start : Nat} {requested : Fraction.Rational}

namespace ParameterPath

variable {square : Geometry.Rational.Box} {overlaps : BranchOverlaps cycle start square}

namespace SpatialRefinement

namespace SourceWord

variable {common : Nat}
  {fine : PuncturedFaces.CellMeshes.Refinement cells (cells.depth + common)}
  {fineExteriors : PuncturedFaces.CellMeshes.Refinement.Exteriors fine}
  {intervals : List Subdivision.ParameterEdge} {count : Nat} {index : Fin cycle.edges.length}

/-- Equal original perimeter positions give identical saved directed descendant words at every source sheet.

Each actual word retains its own source sheet and selected move cache.
Only the original perimeter position is shared; the stored key equations
identify both words with the same signed descendants of that occurrence.
-/
public theorem keys_eq_of_position
    {firstIntervals lastIntervals : List Subdivision.ParameterEdge} {firstCount lastCount : Nat}
    {firstIndex lastIndex : Fin cycle.edges.length}
    (first : SourceWord common fine fineExteriors firstIntervals firstCount firstIndex)
    (last : SourceWord common fine fineExteriors lastIntervals lastCount lastIndex)
    (position : first.source.position = last.source.position) :
    first.subdivision.keys = last.subdivision.keys :=
  first.subdivision.keys_eq.trans
    ((congrArg (PreparedBoxBoundary.descendants common)
      (congrArg (fun index => (boundary.occurrence index).key) position)).trans last.subdivision.keys_eq.symm)

/-- The same original perimeter position gives the same fine prefix action at any supplied sheet.

The two actual word preparations may have different input sheets. Equal
key-word and original face readings transport a fixed scalar forward
reading, without identifying whole functions or reconstructing a word.
-/
public theorem prefix_forward_eq
    {firstIntervals lastIntervals : List Subdivision.ParameterEdge} {firstCount lastCount : Nat}
    {firstIndex lastIndex : Fin cycle.edges.length}
    (first : SourceWord common fine fineExteriors firstIntervals firstCount firstIndex)
    (last : SourceWord common fine fineExteriors lastIntervals lastCount lastIndex)
    (position : first.source.position = last.source.position) (native : Nat) (sheet : Fin sheets) :
    (Fin.Bijection.along (fun key => EdgeBank.lookup key.1 key.2
      (fine.moves (boundary.occurrence first.source.position).face).entries)
      (first.subdivision.keys.take native)).forward sheet =
      (Fin.Bijection.along (fun key => EdgeBank.lookup key.1 key.2
        (fine.moves (boundary.occurrence last.source.position).face).entries)
        (last.subdivision.keys.take native)).forward sheet :=
  congrArg₂ (fun (face : Fin faces.regulars.length) (keys : List PreparedBoxBoundary.Edge) =>
    (Fin.Bijection.along (fun key => EdgeBank.lookup key.1 key.2 (fine.moves face).entries)
      (keys.take native)).forward sheet)
    (congrArg (fun index => (boundary.occurrence index).face) position)
    (first.keys_eq_of_position last position)

/-- Equal actual prefix outputs at one original position recover the two retained original source sheets.

The shared prefix acts by the original finite bijection. Its injectivity
therefore compares the actual input sheets after the scalar agreement
law transports the second word's reading to that same prefix.
-/
public theorem source_sheet_eq_of_prefix
    {firstIntervals lastIntervals : List Subdivision.ParameterEdge} {firstCount lastCount : Nat}
    {firstIndex lastIndex : Fin cycle.edges.length}
    (first : SourceWord common fine fineExteriors firstIntervals firstCount firstIndex)
    (last : SourceWord common fine fineExteriors lastIntervals lastCount lastIndex)
    (position : first.source.position = last.source.position) (native : Nat)
    (same : (Fin.Bijection.along (fun key => EdgeBank.lookup key.1 key.2
      (fine.moves (boundary.occurrence first.source.position).face).entries)
      (first.subdivision.keys.take native)).forward first.source.sheet =
      (Fin.Bijection.along (fun key => EdgeBank.lookup key.1 key.2
        (fine.moves (boundary.occurrence last.source.position).face).entries)
        (last.subdivision.keys.take native)).forward last.source.sheet) :
    first.source.sheet = last.source.sheet :=
  (Fin.Bijection.along (fun key => EdgeBank.lookup key.1 key.2
    (fine.moves (boundary.occurrence first.source.position).face).entries)
    (first.subdivision.keys.take native)).forward_injective
      (same.trans (first.prefix_forward_eq last position native last.source.sheet).symm)

/-- Every saved fine key reverses to an occurrence of the same actual finer hole perimeter.

The complete directed key belongs to the original signed descendant word.
Reversing that whole descendant word retains the original inward-hole
orientation; membership is never inferred from its two endpoints alone.
-/
public theorem key_hole_member (prepared : SourceWord common fine fineExteriors intervals count index)
    (key : PreparedBoxBoundary.Edge) (member : key ∈ prepared.subdivision.keys) :
    key.swap ∈ PreparedBoxBoundary.boundaryEdges (cells.depth + common)
      (faces.holes[hole.val]'hole.isLt).cell.box := by
  let original := boundary.occurrence prepared.source.position
  have descendant : key ∈ PreparedBoxBoundary.descendants common original.key :=
    prepared.subdivision.keys_eq ▸ member
  have axis := PreparedBoxBoundary.boundaryEdges_axis cells.depth
    (faces.regularAt original.face).cell.box original.boundary_member
  have signed : key.swap ∈ PreparedBoxBoundary.reverseEdges
      (PreparedBoxBoundary.descendants common original.key) :=
    (PreparedBoxBoundary.mem_reverseEdges _ key).mpr descendant
  have reversed : key.swap ∈ PreparedBoxBoundary.descendants common original.key.swap :=
    (PreparedBoxBoundary.descendants_swap common original.key axis).symm ▸ signed
  exact PreparedBoxBoundary.descendants_boundary_mem cells.depth common
    (faces.holes[hole.val]'hole.isLt).cell.box (faces.holes[hole.val]'hole.isLt).cell.box_proper
    (boundary.key_hole_member prepared.source.position) reversed

/-- Each same saved host maps to its actual finer hole occurrence at its original propagated source sheet.

The bounded fine perimeter position is derived from the complete directed
key. The same cached fine exterior location identifies the exact original
occurrence and coarse-neighbor face. The source sheet is both the actual
host vertex's retained sheet and the original lookup fold over its strict
coordinate prefix; neither a final-sheet equality nor endpoint program
agreement substitutes for that indexed occurrence identity.
-/
public theorem host_occurrence (prepared : SourceWord common fine fineExteriors intervals count index)
    (fineBoundary : fineExteriors.HoleBoundary neighbors hole)
    {fineSewing : fineExteriors.Sewing}
    {fineVertices : PuncturedFaces.CellMeshes.Refinement.VertexBank fine}
    (fineIdentified : fineSewing.Vertices fineVertices) (native : Fin prepared.hosts.count) :
    let original := boundary.occurrence prepared.source.position
    let host := prepared.hosts.get native
    let keyIndex := Fin.cast (prepared.hosts.count_eq.trans (LiftedWord.length prepared.subdivision.2.val)) native
    let key := prepared.subdivision.keys[keyIndex.val]'keyIndex.isLt
    let sourceSheet := (fine.mesh original.face).vertices.sheet host.edge.start
    let propagated := (Fin.Bijection.along (fun key =>
      EdgeBank.lookup key.1 key.2 (fine.moves original.face).entries)
      (prepared.subdivision.keys.take native.val)).forward prepared.source.sheet
    ∃ position : Fin fineBoundary.keys.length,
      (fineBoundary.occurrence position).face = original.face ∧
      (fineBoundary.occurrence position).key = key ∧
      sourceSheet = propagated ∧
      VertexSewing.OrientedEdge.map (fineIdentified.cellMap original.face) host.edge =
        fineIdentified.occurrenceEdge (fineBoundary.occurrence position) sourceSheet := by
  intro original host keyIndex key sourceSheet propagated
  let word := prepared.subdivision.2.val
  let edgeIndex := Fin.cast prepared.hosts.count_eq native
  let selected := word.1.entries[edgeIndex.val]'(edgeIndex.isLt.trans_eq word.entries_length)
  have hostRead : host.edge = selected.1.indexedEdge selected.2 propagated :=
    (prepared.hosts.get_edge native).trans (word.getElem edgeIndex)
  have sheetRead : sourceSheet = propagated :=
    (congrArg (fun edge : Stokes.OrientedEdge (fine.mesh original.face).vertices.count =>
      (fine.mesh original.face).vertices.sheet edge.start) hostRead).trans
        (selected.1.indexedEdge_sheets selected.2 propagated).1
  have selectedMember : selected ∈ word.1.entries :=
    List.getElem_mem (edgeIndex.isLt.trans_eq word.entries_length)
  have inSavedPositions : selected ∈ word.1.1.map (fineExteriors.get original.face).entryAt :=
    word.1.2.property.1 ▸ selectedMember
  obtain ⟨savedPosition, _positionMember, entryRead⟩ := Map.mem_map.mp inSavedPositions
  let actual := Exteriors.Occurrence.ofIndex fineExteriors original.face savedPosition
  have actualKey : actual.key = key :=
    (congrArg (fun entry : EdgeBank.Entry (fine.mesh original.face).vertices × Bool =>
      EdgeBank.signedKey entry.1 entry.2) entryRead).trans (word.getElem_key edgeIndex)
  have keyMember : key ∈ prepared.subdivision.keys := List.getElem_mem keyIndex.isLt
  have holeMember := prepared.key_hole_member key keyMember
  have inwardMember : key ∈ PreparedBoxBoundary.reverseEdges
      (PreparedBoxBoundary.boundaryEdges (cells.depth + common)
        (faces.holes[hole.val]'hole.isLt).cell.box) :=
    (PreparedBoxBoundary.mem_reverseEdges _ key.swap).mpr holeMember
  have fineMember : key ∈ fineBoundary.keys := fineBoundary.keys_eq.symm ▸ inwardMember
  have inTable : key ∈ List.ofFn (fun position : Fin fineBoundary.keys.length =>
      fineBoundary.keys[position.val]'position.isLt) :=
    (List.OfFn.Basic.ofFn_getElem fineBoundary.keys).symm ▸ fineMember
  obtain ⟨position, keyRead⟩ := List.OfFn.Basic.mem_ofFn.mp inTable
  have fineKey : (fineBoundary.occurrence position).key = key :=
    (fineBoundary.key_eq position).trans keyRead
  have sameOccurrence : actual = fineBoundary.occurrence position :=
    actual.eq_of_key (fineBoundary.occurrence position) (actualKey.trans fineKey.symm)
  have faceRead : (fineBoundary.occurrence position).face = original.face :=
    congrArg Exteriors.Occurrence.face sameOccurrence.symm
  have actualRead : actual.entry.1.indexedEdge actual.entry.2 propagated = host.edge :=
    (congrArg (fun entry : EdgeBank.Entry (fine.mesh original.face).vertices × Bool =>
      entry.1.indexedEdge entry.2 propagated) entryRead).trans hostRead.symm
  have mapped : VertexSewing.OrientedEdge.map (fineIdentified.cellMap original.face) host.edge =
      fineIdentified.occurrenceEdge actual propagated :=
    congrArg (VertexSewing.OrientedEdge.map (fineIdentified.cellMap original.face)) actualRead.symm
  have target : fineIdentified.occurrenceEdge actual propagated =
      fineIdentified.occurrenceEdge (fineBoundary.occurrence position) sourceSheet :=
    (congrArg (fun occurrence => fineIdentified.occurrenceEdge occurrence propagated) sameOccurrence).trans
      (congrArg (fineIdentified.occurrenceEdge (fineBoundary.occurrence position)) sheetRead).symm
  exact ⟨position, faceRead, fineKey, sheetRead, mapped.trans target⟩

end SourceWord

end SpatialRefinement

end ParameterPath

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
