module

import Purelib.Curves.Superelliptic.Branches.MeshBoundary
public import Purelib.Curves.Superelliptic.Branches.Mesh.Incidence
import Purelib.Curves.Superelliptic.Branches.Punctures.Neighbors
import Purelib.Curves.Superelliptic.Branches.Mesh.Sewing
import Purelib.Geometry.Rectangle.Partition.PreparedBoxBoundary.Walk
import Purelib.Geometry.Rectangle.Partition.PreparedBoxBoundary.Vertices
import Purelib.Geometry.Rational.Box.Separation
import Purelib.Polynomial.Geometry.Grid.CellBoundary.Sides
import Purelib.Data.Vector.Dependent
import Purelib.Data.List.Map
import Purelib.Data.List.Reverse
import Purelib.Topology.Chain.PathBoundary
import Purelib.Topology.Chain.PathBoundary.Vertices
import Purelib.Data.List.Nodup

/-! Original branch holes retain their inward dyadic boundary order and the
actual signed ordinary-cell occurrence at each position. The same neighbor
and exterior caches supply every move. Every source-sheet lift belongs to
the remaining incidence boundary; coherent lifted closing is separate.
-/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.List
open Purelib.Data.Vector (DependentVector)
open Purelib.Polynomial
open Purelib.Geometry.Rectangle.Partition
open Purelib.Topology.Polygon
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)
open Purelib.Riemann.Meshes.GridLiftedDualSteps (GridSide)

variable {sheets : Nat}
  {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors

variable {faces : PuncturedFaces bank} {degree : Nat.Positive.RootDegree}
  {frames : RootIsolation.Power.Grid.FrameBank bank.grid degree}
  {edges : RootIsolation.Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {chosenDepth : Nat} {refined : Refinement cells chosenDepth} {exteriors : Exteriors refined}

/-- One original signed occurrence on the actual ordinary neighbor of the same directed hole subedge. -/
@[expose] def HoleEntry (exteriors : Exteriors refined) (neighbors : faces.HoleNeighborBank)
    (hole : Fin faces.holes.length) (edge : PreparedBoxBoundary.Edge) : Type 1 :=
  {occurrence : exteriors.Occurrence //
    occurrence.face = ((neighbors.get hole).get (GridSide.edgeSide edge.swap)).val ∧ occurrence.key = edge}

/-- An inward branch-hole word with the same original signed ordinary-cell source retained at every position.

The coordinate word is materialized once and identified with the original
hole's reversed dyadic perimeter. Each stored source keeps its bounded face,
original signed move and exact key, together with the actual cached neighbor
index. The word does not yet choose coherent sheet labels around the hole.
-/
@[expose] def HoleBoundary (exteriors : Exteriors refined) (neighbors : faces.HoleNeighborBank)
    (hole : Fin faces.holes.length) : Type 2 :=
  (keys : List PreparedBoxBoundary.Edge) ×
    {_entries : DependentVector fun index => exteriors.HoleEntry neighbors hole (keys[index.val]'index.isLt) //
      keys = PreparedBoxBoundary.reverseEdges
        (PreparedBoxBoundary.boundaryEdges chosenDepth (faces.holes[hole.val]'hole.isLt).cell.box)}

namespace HoleBoundary

/-- Construct an inward hole word using the same cached ordinary neighbors and original exterior entries.

Each reversed hole subedge selects its original side by coordinate direction.
The retained side matching proves membership in that neighbor's exterior,
where exact lookup returns the original signed entry without a new move,
root transport or comparison.
-/
def ofNeighbors (exteriors : Exteriors refined) (neighbors : faces.HoleNeighborBank)
    (hole : Fin faces.holes.length) : exteriors.HoleBoundary neighbors hole :=
  let original := faces.holes[hole.val]'hole.isLt
  let keys := PreparedBoxBoundary.reverseEdges (PreparedBoxBoundary.boundaryEdges chosenDepth original.cell.box)
  let entries := DependentVector.ofFn fun index : Fin keys.length =>
    let edge := keys[index.val]'index.isLt
    let member := (PreparedBoxBoundary.mem_reverseEdges _ edge.swap).mp (List.getElem_mem index.isLt)
    let side := GridSide.edgeSide edge.swap
    let neighbor := (neighbors.get hole).get side
    let selected := side.opposite_mem_boundary chosenDepth neighbor.property
      (GridSide.edgeSide_mem chosenDepth original.cell.box original.cell.box_proper member)
    let source := Occurrence.atKey exteriors neighbor.val edge selected
    (⟨source.val, source.property⟩ : exteriors.HoleEntry neighbors hole edge)
  ⟨keys, entries, rfl⟩

variable {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}

/-- Read the same retained inward coordinate word without reconstructing a dyadic perimeter. -/
@[expose] def keys (boundary : exteriors.HoleBoundary neighbors hole) : List PreparedBoxBoundary.Edge := boundary.1

/-- The retained coordinate word is the exact original hole perimeter with order and orientation reversed. -/
theorem keys_eq (boundary : exteriors.HoleBoundary neighbors hole) :
    boundary.keys = PreparedBoxBoundary.reverseEdges
      (PreparedBoxBoundary.boundaryEdges chosenDepth (faces.holes[hole.val]'hole.isLt).cell.box) :=
  boundary.2.property

/-- Read the same stored original signed source and neighbor identity at one bounded inward-word position. -/
@[expose] def get (boundary : exteriors.HoleBoundary neighbors hole) (index : Fin boundary.keys.length) :
    exteriors.HoleEntry neighbors hole (boundary.keys[index.val]'index.isLt) := boundary.2.val.get index

/-- Read the same original bounded face and signed exterior occurrence at one inward-word position. -/
@[expose] def occurrence (boundary : exteriors.HoleBoundary neighbors hole) (index : Fin boundary.keys.length) :
    exteriors.Occurrence := (boundary.get index).val

/-- Each original source belongs to the same stored ordinary neighbor selected by the reversed hole-side direction. -/
theorem face_eq (boundary : exteriors.HoleBoundary neighbors hole) (index : Fin boundary.keys.length) :
    (boundary.occurrence index).face =
      ((neighbors.get hole).get (GridSide.edgeSide (boundary.keys[index.val]'index.isLt).swap)).val :=
  (boundary.get index).property.1

/-- Every retained original signed source has exactly its corresponding inward hole coordinate subedge. -/
theorem key_eq (boundary : exteriors.HoleBoundary neighbors hole) (index : Fin boundary.keys.length) :
    (boundary.occurrence index).key = boundary.keys[index.val]'index.isLt := (boundary.get index).property.2

/-- The inward source word has the original hole's exact closed base-coordinate path at its lower-left corner. -/
theorem keys_closed (boundary : exteriors.HoleBoundary neighbors hole) :
    PathEndpoints Prod.fst Prod.snd boundary.keys
      ⟨(faces.holes[hole.val]'hole.isLt).cell.box.xLower, (faces.holes[hole.val]'hole.isLt).cell.box.yLower⟩
      ⟨(faces.holes[hole.val]'hole.isLt).cell.box.xLower, (faces.holes[hole.val]'hole.isLt).cell.box.yLower⟩ :=
  boundary.keys_eq.symm ▸ (PreparedBoxBoundary.boundaryEdges_closed chosenDepth
    (faces.holes[hole.val]'hole.isLt).cell.box).reverse Prod.swap (fun _ => rfl) (fun _ => rfl)

/-- The inward source word retains each original directed hole subedge exactly once. -/
theorem keys_nodup (boundary : exteriors.HoleBoundary neighbors hole) : boundary.keys.Nodup :=
  boundary.keys_eq.symm ▸ PreparedBoxBoundary.reverseEdges_nodup
    (PreparedBoxBoundary.boundaryEdges_nodup chosenDepth _ (faces.holes[hole.val]'hole.isLt).cell.box_proper)

/-- Every original inward hole source coordinate occurs exactly once in the retained boundary word. -/
theorem keys_sources_nodup (boundary : exteriors.HoleBoundary neighbors hole) :
    (boundary.keys.map Prod.fst).Nodup :=
  boundary.keys_eq.symm ▸ PreparedBoxBoundary.reverseBoundaryEdges_sources_nodup
    chosenDepth _ (faces.holes[hole.val]'hole.isLt).cell.box_proper

/-- Equal original target coordinates identify their same bounded inward boundary positions.

Closure rotates the same duplicate-free source word into its target word.
The retained key identities then identify both original indexed readings
without selecting another occurrence.
-/
theorem target_index_eq (boundary : exteriors.HoleBoundary neighbors hole) (first last : Fin boundary.keys.length)
    (same : (boundary.occurrence first).key.2 = (boundary.occurrence last).key.2) : first = last := by
  have unique := boundary.keys_closed.targets_nodup boundary.keys_sources_nodup
  have keys := Nodup.eq_of_map_eq_of_mem Prod.snd unique
    (List.getElem_mem first.isLt) (List.getElem_mem last.isLt)
    ((congrArg Prod.snd (boundary.key_eq first)).symm.trans
      (same.trans (congrArg Prod.snd (boundary.key_eq last))))
  exact Fin.ext (Nodup.getElem_index_injective boundary.keys_nodup first.isLt last.isLt keys)

/-- The inward source word has exactly four times the original common dyadic side length. -/
theorem keys_length (boundary : exteriors.HoleBoundary neighbors hole) :
    boundary.keys.length = 4 * 2 ^ chosenDepth := by
  rewrite [boundary.keys_eq, PreparedBoxBoundary.reverseEdges, Map.length_map, Reverse.length_reverse]
  exact PreparedBoxBoundary.boundaryEdges_length chosenDepth _

/-- Reversing any retained source key gives an occurrence on the same original branch-hole perimeter. -/
theorem key_hole_member (boundary : exteriors.HoleBoundary neighbors hole) (index : Fin boundary.keys.length) :
    (boundary.occurrence index).key.swap ∈
      PreparedBoxBoundary.boundaryEdges chosenDepth (faces.holes[hole.val]'hole.isLt).cell.box :=
  (PreparedBoxBoundary.mem_reverseEdges _ (boundary.occurrence index).key.swap).mp
    (boundary.keys_eq ▸ (boundary.key_eq index).symm ▸ (List.getElem_mem index.isLt))

/-- Every original source-sheet lift of the ordered hole word is an actual remaining incidence-boundary edge.

An opposite combined edge would retain an ordinary-cell source containing
the same directed hole subedge. The original regular/hole separation excludes
that possibility, so exact cancellation retains the indexed source edge.
-/
theorem edge_mem {sewing : exteriors.Sewing} {vertices : VertexBank refined}
    {identified : sewing.Vertices vertices} {meshes : identified.Meshes}
    (boundary : exteriors.HoleBoundary neighbors hole) (assembly : Sewing.Vertices.Meshes.Incidence meshes)
    (index : Fin boundary.keys.length) (sheet : Fin degree.value) :
    identified.occurrenceEdge (boundary.occurrence index) sheet ∈ assembly.triangulation.boundary := by
  let occurrence := boundary.occurrence index
  apply (assembly.boundary_mem_iff (identified.occurrenceEdge occurrence sheet)).mpr
  refine ⟨assembly.combined_boundary_member occurrence.face
    (occurrence.entry.1.indexedEdge occurrence.entry.2 sheet) (occurrence.indexedEdge_mem sheet), ?_⟩
  intro reversed
  let other := assembly.origin (identified.occurrenceEdge occurrence sheet).reverse reversed
  have sameKey : other.occurrence.key = occurrence.key.swap :=
    other.key_eq.trans (congrArg Prod.swap (identified.occurrenceEdge_coordinates occurrence sheet))
  have otherMember : occurrence.key.swap ∈ PreparedBoxBoundary.boundaryEdges
      chosenDepth (faces.regularAt other.occurrence.face).cell.box := sameKey ▸ other.occurrence.boundary_member
  have separated := faces.regular_hole_separated (faces.regularAt other.occurrence.face)
    (List.getElem_mem other.occurrence.face.isLt) (faces.holes[hole.val]'hole.isLt) (List.getElem_mem hole.isLt)
  exact GridSide.boundaryEdges_disjoint chosenDepth chosenDepth
    (faces.holes[hole.val]'hole.isLt).cell.box_proper (faces.regularAt other.occurrence.face).cell.box_proper
    (Geometry.Rational.Box.interiorSeparated_symm separated) (boundary.key_hole_member index) otherMember

end HoleBoundary

/-- Each original branch-hole occurrence's retained ordered inward word on the same shared ordinary-neighbor bank. -/
@[expose] def HoleBoundaries (exteriors : Exteriors refined) (neighbors : faces.HoleNeighborBank) : Type 3 :=
  DependentVector fun hole => exteriors.HoleBoundary neighbors hole

namespace HoleBoundaries

/-- Materialize every original branch hole's inward source word once while sharing the same neighbor preparation. -/
def ofNeighbors (exteriors : Exteriors refined) (neighbors : faces.HoleNeighborBank) :
    exteriors.HoleBoundaries neighbors :=
  DependentVector.ofFn fun hole => HoleBoundary.ofNeighbors exteriors neighbors hole

/-- Read the same stored inward source word at its original bounded branch-hole position. -/
@[expose] def get {neighbors : faces.HoleNeighborBank} (boundaries : exteriors.HoleBoundaries neighbors)
    (hole : Fin faces.holes.length) : exteriors.HoleBoundary neighbors hole := DependentVector.get boundaries hole

end HoleBoundaries

end PuncturedFaces.CellMeshes.Refinement.Exteriors

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
