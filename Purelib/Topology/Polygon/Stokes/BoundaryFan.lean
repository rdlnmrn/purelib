module

public import Purelib.Data.Fin.Cyclic.Predecessor
public import Purelib.Topology.Polygon.Stokes
public import Purelib.Topology.Chain.PathBoundary
import Purelib.Topology.Chain.PathBoundary.Cyclic
import Purelib.Topology.Polygon.Stokes.Relabeling
import Purelib.Data.Fin.Bijection.Enumeration
import Purelib.Data.List.Permutation
import Purelib.Data.List.Flatten
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Map
import Purelib.Data.List.Append

/-! # Indexed fans of closed boundary walks -/

public section

namespace Purelib.Topology.Polygon.Stokes

open Purelib.Data.Fin.Cyclic.Predecessor (cyclicSuccessor cyclicBijection cyclicBijection_forward)
open Purelib.Data.List
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)
open OfFn.Basic (ofFn_getElem map_ofFn ofFn_congr)

variable {vertexCount : Nat}

/-- The oriented radial edge from the supplied fan center to an actual boundary vertex. -/
private def ray (center target : Fin vertexCount) : OrientedEdge vertexCount := ⟨center, target⟩

/-- The triangle on one original indexed boundary edge, with its two oriented rays. -/
private def fanFace (center : Fin vertexCount) (edge : OrientedEdge vertexCount) : OrientedTriangle vertexCount :=
  ⟨center, edge.start, edge.finish⟩

/-- Separate the original boundary edges, outgoing rays and returning rays in the fan occurrences. -/
private theorem separate_fan (center : Fin vertexCount) (boundary : List (OrientedEdge vertexCount)) :
    List.Perm (boundary.flatMap (fun edge => (fanFace center edge).boundary))
      (boundary ++ ((boundary.map (fun edge => ray center edge.start)) ++
        (boundary.map (fun edge => (ray center edge.finish).reverse)))) := by
  induction boundary with
  | nil => exact .nil
  | cons edge remaining retained =>
      let f := ray center edge.start
      let g := (ray center edge.finish).reverse
      let fs := remaining.map (fun edge => ray center edge.start)
      let gs := remaining.map (fun edge => (ray center edge.finish).reverse)
      change List.Perm (f :: edge :: g :: remaining.flatMap (fun edge => (fanFace center edge).boundary))
        (edge :: (remaining ++ ((f :: fs) ++ g :: gs)))
      have moved : List.Perm (f :: g :: (remaining ++ (fs ++ gs)))
          (remaining ++ f :: g :: (fs ++ gs)) := by
        simpa only [List.cons_append, List.nil_append, Append.append_assoc] using
          Permutation.append_swap [f, g] remaining (fs ++ gs)
      have adjacent : List.Perm (remaining ++ f :: g :: (fs ++ gs))
          (remaining ++ ((f :: fs) ++ g :: gs)) :=
        Permutation.append_left remaining (.cons f (Permutation.move_head g fs gs))
      exact (List.Perm.cons f (.cons edge (.cons g retained))).trans
        ((List.Perm.swap edge f _).trans (.cons edge (moved.trans adjacent)))

/-- The complete paired list reorders to one original ray word followed by its oriented reverses. -/
private theorem separate_pairs (edges : List (OrientedEdge vertexCount)) :
    List.Perm (pairedEdgeOccurrences edges) (edges ++ edges.map OrientedEdge.reverse) := by
  induction edges with
  | nil => exact .nil
  | cons edge remaining retained =>
      exact .cons edge ((List.Perm.cons edge.reverse retained).trans
        (Permutation.move_head edge.reverse remaining (remaining.map OrientedEdge.reverse)))

/-- Mapping the exact bounded reads of a list recovers the mapped original word. -/
private theorem mapped_gets {α β : Type} (entries : List α) (map : α → β) :
    List.ofFn (fun index : Fin entries.length => map (entries.get index)) = entries.map map := by
  exact (map_ofFn (function := fun index : Fin entries.length => entries[index.val]'index.isLt)
    (transform := map)).symm.trans (congrArg (List.map map) (ofFn_getElem entries))

/-- Every returning ray is opposite the outgoing ray of the actual next boundary occurrence. -/
private theorem returning_rays (center : Fin vertexCount) (boundary : List (OrientedEdge vertexCount))
    (nonempty : 0 < boundary.length)
    (joined : ∀ index : Fin boundary.length,
      (boundary.get index).finish = (boundary.get (cyclicSuccessor nonempty index)).start) :
    List.Perm (boundary.map (fun edge => (ray center edge.finish).reverse))
      ((boundary.map (fun edge => ray center edge.start)).map OrientedEdge.reverse) := by
  let next := cyclicBijection nonempty
  let target (index : Fin boundary.length) := (ray center (boundary.get index).start).reverse
  have observed : boundary.map (fun edge => (ray center edge.finish).reverse) =
      List.ofFn (fun index => target (next.forward index)) := by
    apply (mapped_gets boundary (fun edge => (ray center edge.finish).reverse)).symm.trans
    apply ofFn_congr
    intro index
    change (ray center (boundary.get index).finish).reverse =
      (ray center (boundary.get (next.forward index)).start).reverse
    exact congrArg (fun point => (ray center point).reverse)
      ((joined index).trans (congrArg (fun position => (boundary.get position).start)
        (cyclicBijection_forward nonempty index).symm))
  have original : (boundary.map (fun edge => ray center edge.start)).map OrientedEdge.reverse = List.ofFn target := by
    rewrite [Map.map_map]
    exact (mapped_gets boundary (fun edge => (ray center edge.start).reverse)).symm
  rewrite [observed, original]
  exact next.ofFn_perm target

/-- The complete indexed face list reads its matching original boundary edge in each position. -/
private theorem fan_occurrences (center : Fin vertexCount) (boundary : List (OrientedEdge vertexCount)) :
    triangleEdgeOccurrences (fun index => fanFace center (boundary.get index)) =
      boundary.flatMap (fun edge => (fanFace center edge).boundary) := by
  unfold triangleEdgeOccurrences
  rewrite [mapped_gets, Flatten.flatMap_map]
  rfl

namespace Triangulation

/-- Construct an indexed fan of an original closed boundary walk.

Each original boundary occurrence indexes one face and one radial seam. The
finite cyclic meetings pair both orientations of each original spoke. Repeated
boundary labels keep their separate list positions. Geometry and coverage can
be supplied independently for the resulting incident faces.
-/
def ofBoundaryFan (center : Fin vertexCount) (boundary : List (OrientedEdge vertexCount))
    (nonempty : 0 < boundary.length)
    (joined : ∀ index : Fin boundary.length,
      (boundary.get index).finish = (boundary.get (cyclicSuccessor nonempty index)).start) :
    Triangulation vertexCount boundary.length where
  faces := fun index => fanFace center (boundary.get index)
  boundary := boundary
  internalEdges := boundary.map (fun edge => ray center edge.start)
  incidence := by
    let radial := boundary.map (fun edge => ray center edge.start)
    rewrite [fan_occurrences]
    apply EdgeReordering.ofPerm
    exact (separate_fan center boundary).trans
      ((Permutation.append_left boundary (Permutation.append_left radial
        (returning_rays center boundary nonempty joined))).trans
        (Permutation.append_left boundary (Permutation.symm (separate_pairs radial))))

/-- The fan boundary is the same original ordered edge occurrence list. -/
theorem ofBoundaryFan_boundary (center : Fin vertexCount) (boundary : List (OrientedEdge vertexCount))
    (nonempty : 0 < boundary.length)
    (joined : ∀ index : Fin boundary.length,
      (boundary.get index).finish = (boundary.get (cyclicSuccessor nonempty index)).start) :
    (ofBoundaryFan center boundary nonempty joined).boundary = boundary := (rfl)

/-- The fan face uses the center and both original endpoint indices of the selected boundary occurrence. -/
theorem ofBoundaryFan_face (center : Fin vertexCount) (boundary : List (OrientedEdge vertexCount))
    (nonempty : 0 < boundary.length)
    (joined : ∀ index : Fin boundary.length,
      (boundary.get index).finish = (boundary.get (cyclicSuccessor nonempty index)).start)
    (index : Fin boundary.length) :
    (ofBoundaryFan center boundary nonempty joined).faces index =
      ⟨center, (boundary.get index).start, (boundary.get index).finish⟩ := (rfl)

/-- The seam word has the spoke to each original starting vertex, in boundary order. -/
theorem ofBoundaryFan_internalEdges (center : Fin vertexCount) (boundary : List (OrientedEdge vertexCount))
    (nonempty : 0 < boundary.length)
    (joined : ∀ index : Fin boundary.length,
      (boundary.get index).finish = (boundary.get (cyclicSuccessor nonempty index)).start) :
    (ofBoundaryFan center boundary nonempty joined).internalEdges =
      boundary.map (fun edge => (⟨center, edge.start⟩ : OrientedEdge vertexCount)) := (rfl)

/-- The edge opposite the center is the exact original boundary edge at the same index. -/
theorem ofBoundaryFan_originalEdge (center : Fin vertexCount) (boundary : List (OrientedEdge vertexCount))
    (nonempty : 0 < boundary.length)
    (joined : ∀ index : Fin boundary.length,
      (boundary.get index).finish = (boundary.get (cyclicSuccessor nonempty index)).start)
    (index : Fin boundary.length) :
    let face := (ofBoundaryFan center boundary nonempty joined).faces index
    (⟨face.second, face.third⟩ : OrientedEdge vertexCount) = boundary.get index := by
  dsimp only
  rw [ofBoundaryFan_face]

/-- The returning edge of a face reverses the outward edge of its actual cyclic successor.

The law compares supplied occurrence indices directly and remains valid
when different boundary occurrences share an endpoint label.
-/
theorem ofBoundaryFan_nextRay (center : Fin vertexCount) (boundary : List (OrientedEdge vertexCount))
    (nonempty : 0 < boundary.length)
    (joined : ∀ index : Fin boundary.length,
      (boundary.get index).finish = (boundary.get (cyclicSuccessor nonempty index)).start)
    (index : Fin boundary.length) :
    let owner := ofBoundaryFan center boundary nonempty joined
    let first := owner.faces index
    let last := owner.faces (cyclicSuccessor nonempty index)
    (⟨first.third, first.first⟩ : OrientedEdge vertexCount) =
      (⟨last.first, last.second⟩ : OrientedEdge vertexCount).reverse := by
  dsimp only
  rw [ofBoundaryFan_face, ofBoundaryFan_face]
  exact congrArg (fun vertex => (⟨vertex, center⟩ : OrientedEdge vertexCount)) (joined index)

/-- Construct the indexed fan from the same original closed path and its endpoint readbacks.

The original finite word of labels supplies the original ordered edges.
Distinct occurrences remain distinct even when they share a label.
-/
def ofClosedPath {Label : Type} {start finish : Label → Fin vertexCount} {word : List Label} {base : Fin vertexCount}
    (path : PathEndpoints start finish word base base) (nonempty : 0 < word.length)
    (center : Fin vertexCount) : Triangulation vertexCount word.length :=
  let edge (label : Label) : OrientedEdge vertexCount := ⟨start label, finish label⟩
  let boundary := word.map edge
  have length : boundary.length = word.length := Map.length_map _ _
  have boundaryNonempty : 0 < boundary.length := length.symm ▸ nonempty
  let lifted := path.map edge (fun _ => rfl) (fun _ => rfl)
  length ▸ ofBoundaryFan center boundary boundaryNonempty (lifted.closed_successor boundaryNonempty)

/-- Transporting only the face count preserves the same original boundary bank. -/
private theorem boundary_cast {first last : Nat} (equal : first = last) (owner : Triangulation vertexCount first) :
    (show Triangulation vertexCount last from equal ▸ owner).boundary = owner.boundary := by
  cases equal
  rfl

/-- The closed-path fan retains the original mapped edge occurrences, in their original order. -/
theorem ofClosedPath_boundary {Label : Type} {start finish : Label → Fin vertexCount} {word : List Label}
    {base : Fin vertexCount}
    (path : PathEndpoints start finish word base base) (nonempty : 0 < word.length) (center : Fin vertexCount) :
    (ofClosedPath path nonempty center).boundary =
      word.map (fun label => (⟨start label, finish label⟩ : OrientedEdge vertexCount)) := by
  unfold ofClosedPath
  dsimp only
  rw [boundary_cast]
  exact ofBoundaryFan_boundary _ _ _ _

/-- The actual indexed fan boundary inherits the same closed path certificate.

The mapped edges are the exact retained boundary word. Its certified start
and finish allow the original order to be read as a dependent incidence
path without deriving endpoint equalities from a new occurrence lookup.
-/
theorem ofClosedPath_endpoints {Label : Type} {start finish : Label → Fin vertexCount} {word : List Label}
    {base : Fin vertexCount}
    (path : PathEndpoints start finish word base base) (nonempty : 0 < word.length) (center : Fin vertexCount) :
    PathEndpoints OrientedEdge.start OrientedEdge.finish (ofClosedPath path nonempty center).boundary base base := by
  rw [ofClosedPath_boundary]
  exact path.map (fun label => (⟨start label, finish label⟩ : OrientedEdge vertexCount)) (fun _ => rfl) (fun _ => rfl)

/-- Transporting only the face count preserves the original face at its corresponding index. -/
private theorem faces_cast {first last : Nat} (equal : first = last) (owner : Triangulation vertexCount first)
    (index : Fin last) :
    (show Triangulation vertexCount last from equal ▸ owner).faces index =
      owner.faces (Fin.cast equal.symm index) := by
  cases equal
  rfl

/-- Each closed-path fan face uses the center and the two original labels at its supplied word index. -/
theorem ofClosedPath_face {Label : Type} {start finish : Label → Fin vertexCount} {word : List Label}
    {base : Fin vertexCount}
    (path : PathEndpoints start finish word base base) (nonempty : 0 < word.length) (center : Fin vertexCount)
    (index : Fin word.length) :
    (ofClosedPath path nonempty center).faces index =
      ⟨center, start (word.get index), finish (word.get index)⟩ := by
  unfold ofClosedPath
  dsimp only
  rewrite [faces_cast, ofBoundaryFan_face]
  let map (label : Label) : OrientedEdge vertexCount := ⟨start label, finish label⟩
  let mapped := word.map map
  let mappedIndex := Fin.cast (Map.length_map map word).symm index
  have edgeRead : mapped.get mappedIndex = map (word.get index) :=
    Map.getElem_map map word index.val index.isLt mappedIndex.isLt
  let triangle (edge : OrientedEdge vertexCount) : OrientedTriangle vertexCount :=
    ⟨center, edge.start, edge.finish⟩
  exact congrArg triangle edgeRead

end Triangulation

end Purelib.Topology.Polygon.Stokes

end
