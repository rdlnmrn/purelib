module

public import Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment
public import Purelib.Topology.Polygon.Stokes.Family
import Purelib.Topology.Polygon.Stokes.Attachment
import Purelib.Topology.Polygon.Stokes.EdgeReordering.Reverse
import Purelib.Data.Fin.Family
import Purelib.Data.Fin
import Purelib.Data.Vector.Basic
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Flatten
import Purelib.Data.List.Append
import Purelib.Data.List.Map
import Purelib.Data.List.Pairwise
import Purelib.Topology.Polygon.Stokes.Map

/-! A retained cap family closes the same mapped source mesh.
One complete structural face vector contains the source followed by every
original cap block. Its same joined mesh, declared boundary pairing and
Indexed realization retain that vector without another global assembly. -/

public section

namespace Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment

open Purelib.Data
open Purelib.Data.List
open Purelib.Data.Fin (casesDependent addCases addCases_left addCases_right)
open Purelib.Topology.Polygon
open Purelib.Topology.Mesh
open Purelib.Topology.Surface.Sewing

/-- Assemble the same mapped source and retained cap family, then close their declared opposite words.

The original source precedes every supplied cap in its original family
order. One global face vector feeds the family mesh, known-word closure
and original Indexed owner. The cap-only incidence calculation is a
proposition-local assembly and contributes no executable aggregate mesh.
-/
def ofFamily {original target : Nat} (sourceFaceCount : Nat)
    (source : Stokes.Triangulation original sourceFaceCount)
    (vertex : Fin original → Fin target)
    (selected remaining : List (List (Stokes.OrientedEdge original)))
    (mapped : Stokes.Triangulation target sourceFaceCount)
    (mapped_faces : ∀ face,
      mapped.faces face = VertexSewing.OrientedTriangle.map vertex (source.faces face))
    (count : Nat) (sizes : Nat → Nat) (total : Nat)
    (total_eq : total = Fin.Family.total count sizes)
    (capTriangles : Fin count → List (Stokes.OrientedTriangle target))
    (capIndexed : (family : Fin count) → BoundaryCaps.Indexed (capTriangles family))
    (size_eq : ∀ family : Fin count, sizes family.val = (capTriangles family).length)
    (words : Fin count → List (Stokes.OrientedEdge target))
    (outer inner : List (Stokes.OrientedEdge target))
    (inner_eq : inner = (List.ofFn words).flatten)
    (selected_eq : inner = selected.flatten.map (VertexSewing.OrientedEdge.map vertex))
    (outer_eq : outer = remaining.flatten.map (VertexSewing.OrientedEdge.map vertex))
    (source_order : Stokes.EdgeReordering mapped.boundary (outer ++ inner))
    (cap_order : ∀ family, Stokes.EdgeReordering (capIndexed family).triangulation.boundary
      ((words family).reverse.map Stokes.OrientedEdge.reverse))
    (reduced : outer.Pairwise (fun first last => first ≠ last.reverse)) :
    BoundaryCaps.Attachment source (fun _ => target) (fun _ => vertex) selected remaining := by
  let caps := (List.ofFn capTriangles).flatten
  let capMeshes := fun family : Fin count =>
    Eq.ndrec (motive := fun size => Stokes.Triangulation target size)
      (capIndexed family).triangulation (size_eq family).symm
  have capFaces (family : Fin count) : List.ofFn (capMeshes family).faces = capTriangles family := by
    apply Eq.trans _ (capIndexed family).faces_eq
    apply OfFn.Basic.ofFn_congr_size (size_eq family)
    intro first last same
    exact (Stokes.Triangulation.cast_faces (size_eq family).symm
      (capIndexed family).triangulation first).trans
      ((congrArg (capIndexed family).triangulation.faces (Fin.ext same)).trans
        ((capIndexed family).triangulation_faces last))
  have capOrdering (family : Fin count) :
      Stokes.EdgeReordering (capMeshes family).boundary
        ((words family).reverse.map Stokes.OrientedEdge.reverse) :=
    Eq.mp (congrArg
      (fun boundary => Stokes.EdgeReordering boundary
        ((words family).reverse.map Stokes.OrientedEdge.reverse))
      (Stokes.Triangulation.cast_boundary (size_eq family).symm
        (capIndexed family).triangulation).symm) (cap_order family)
  have allCaps : Stokes.EdgeReordering
      (List.ofFn (fun family => (capMeshes family).boundary)).flatten
      (inner.reverse.map Stokes.OrientedEdge.reverse) :=
    Eq.mp (congrArg
      (fun boundary => Stokes.EdgeReordering
        (List.ofFn (fun family => (capMeshes family).boundary)).flatten boundary)
      (congrArg (fun edges => edges.reverse.map Stokes.OrientedEdge.reverse) inner_eq).symm)
      ((Stokes.EdgeReordering.family
        (fun family => (capMeshes family).boundary)
        (fun family => (words family).reverse.map Stokes.OrientedEdge.reverse) capOrdering).trans
          (Stokes.EdgeReordering.opposite_family words))
  let wholeCount := count + 1
  let wholeSizes : Nat → Nat
    | 0 => sourceFaceCount
    | index + 1 => sizes index
  let blocks : (family : Fin wholeCount) → Stokes.Triangulation target (wholeSizes family.val) :=
    casesDependent mapped (fun family => capMeshes family)
  let wholeTotal := sourceFaceCount + total
  have wholeTotal_eq : wholeTotal = Fin.Family.total wholeCount wholeSizes :=
    congrArg (Nat.add sourceFaceCount) total_eq
  let originalFaces := fun index : Fin wholeTotal =>
    let decoded := Fin.Family.decode wholeCount wholeSizes (Fin.cast wholeTotal_eq index)
    (blocks decoded.1).faces decoded.2
  let faces := Data.Vector.Basic.vectorOfFn originalFaces
  have faces_read : ∀ index, faces index =
      (blocks (Fin.Family.decode wholeCount wholeSizes (Fin.cast wholeTotal_eq index)).1).faces
        (Fin.Family.decode wholeCount wholeSizes (Fin.cast wholeTotal_eq index)).2 :=
    fun index => Data.Vector.Basic.vectorOfFn_apply originalFaces index
  let joined := Stokes.Triangulation.assembleWithFaces wholeCount wholeSizes wholeTotal wholeTotal_eq
    blocks faces faces_read
  have familyFaces :
      (List.ofFn (fun family : Fin wholeCount => List.ofFn (blocks family).faces)).flatten =
        List.ofFn mapped.faces ++ caps := by
    rewrite [OfFn.Basic.ofFn_succ, List.flatten_cons]
    change List.ofFn mapped.faces ++
      (List.ofFn (fun family => List.ofFn (capMeshes family).faces)).flatten =
        List.ofFn mapped.faces ++ caps
    exact congrArg (List.append (List.ofFn mapped.faces))
      (congrArg List.flatten (OfFn.Basic.ofFn_congr capFaces))
  have decodedFaces : List.ofFn originalFaces =
      (List.ofFn (fun family : Fin wholeCount => List.ofFn (blocks family).faces)).flatten :=
    (OfFn.Basic.ofFn_congr_size wholeTotal_eq originalFaces
      (fun index => (blocks (Fin.Family.decode wholeCount wholeSizes index).1).faces
        (Fin.Family.decode wholeCount wholeSizes index).2)
      (fun first last same => congrArg
        (fun coordinate : Fin.Family.Coordinate wholeCount wholeSizes =>
          (blocks coordinate.1).faces coordinate.2)
        (congrArg (Fin.Family.decode wholeCount wholeSizes) (Fin.ext same)))).trans
      (Fin.Family.ofFn_decode wholeCount wholeSizes (fun family => (blocks family).faces))
  have sourceFaces : List.ofFn mapped.faces =
      (List.ofFn source.faces).map (VertexSewing.OrientedTriangle.map vertex) :=
    (OfFn.Basic.ofFn_congr mapped_faces).trans
      (OfFn.Basic.map_ofFn (function := source.faces)
        (transform := VertexSewing.OrientedTriangle.map vertex)).symm
  have fullFaces : List.ofFn (fun index => faces index) =
      (List.ofFn source.faces).map (VertexSewing.OrientedTriangle.map vertex) ++ caps :=
    (OfFn.Basic.ofFn_congr (fun index => Data.Vector.Basic.vectorOfFn_apply originalFaces index)).trans
      (decodedFaces.trans (familyFaces.trans (congrArg (fun entries => entries ++ caps) sourceFaces)))
  have joinedBoundary : joined.boundary =
      mapped.boundary ++ (List.ofFn (fun family => (capMeshes family).boundary)).flatten := by
    apply Eq.trans
      (Stokes.Triangulation.assembleWithFaces_boundary wholeCount wholeSizes wholeTotal wholeTotal_eq
        blocks faces faces_read)
    rewrite [OfFn.Basic.ofFn_succ, List.flatten_cons]
    rfl
  have ordering : Stokes.EdgeReordering joined.boundary
      (outer ++ inner ++ inner.reverse.map Stokes.OrientedEdge.reverse) := by
    have combined :
        Stokes.EdgeReordering
          (mapped.boundary ++ (List.ofFn (fun family => (capMeshes family).boundary)).flatten)
          ((outer ++ inner) ++ inner.reverse.map Stokes.OrientedEdge.reverse) :=
      (EdgeCancellation.EdgeReordering.append_right source_order _).trans
        (EdgeCancellation.EdgeReordering.append_left (outer ++ inner) allCaps)
    have retained : Stokes.EdgeReordering joined.boundary
        ((outer ++ inner) ++ inner.reverse.map Stokes.OrientedEdge.reverse) :=
      Eq.mp (congrArg
        (fun boundary => Stokes.EdgeReordering boundary
          ((outer ++ inner) ++ inner.reverse.map Stokes.OrientedEdge.reverse)) joinedBoundary.symm) combined
    exact retained
  let closed := Stokes.Triangulation.attach joined outer inner ordering reduced
  have closed_faces : ∀ index, closed.faces index = faces index := fun index =>
    (Stokes.Triangulation.attach_faces joined outer inner ordering reduced index).trans
      (Stokes.Triangulation.assembleWithFaces_faces wholeCount wholeSizes wholeTotal wholeTotal_eq
        blocks faces faces_read index)
  let triangles := List.ofFn (fun index => faces index)
  have triangles_length : wholeTotal = triangles.length :=
    (OfFn.Basic.length_ofFn (function := fun index => faces index)).symm
  let indexed := BoundaryCaps.Indexed.ofTriangulation triangles triangles_length faces rfl closed closed_faces
  have capsIncidence : ∃ internal : List (Stokes.OrientedEdge target),
      Stokes.EdgeReordering (caps.flatMap Stokes.OrientedTriangle.boundary)
        (((selected.flatten.map (VertexSewing.OrientedEdge.map vertex)).reverse.map
          Stokes.OrientedEdge.reverse) ++ Stokes.pairedEdgeOccurrences internal) := by
    let capFamily := Stokes.Triangulation.assemble count sizes total total_eq capMeshes
    have capList : List.ofFn capFamily.faces = caps :=
      (OfFn.Basic.ofFn_congr_size total_eq capFamily.faces
        (fun index => (capMeshes (Fin.Family.decode count sizes index).1).faces
          (Fin.Family.decode count sizes index).2)
        (fun first last same =>
          (Stokes.Triangulation.assemble_faces count sizes total total_eq capMeshes first).trans
            (congrArg
              (fun coordinate : Fin.Family.Coordinate count sizes =>
                (capMeshes coordinate.1).faces coordinate.2)
              (congrArg (Fin.Family.decode count sizes) (Fin.ext same))))).trans
        ((Fin.Family.ofFn_decode count sizes (fun family => (capMeshes family).faces)).trans
          (congrArg List.flatten (OfFn.Basic.ofFn_congr capFaces)))
    have capBoundary : Stokes.EdgeReordering capFamily.boundary
        (inner.reverse.map Stokes.OrientedEdge.reverse) :=
      Eq.mp (congrArg
        (fun boundary => Stokes.EdgeReordering boundary
          (inner.reverse.map Stokes.OrientedEdge.reverse))
        (Stokes.Triangulation.assemble_boundary count sizes total total_eq capMeshes).symm) allCaps
    have incidence := capFamily.incidence.trans
      (EdgeCancellation.EdgeReordering.append_right capBoundary _)
    have leftRead : Stokes.triangleEdgeOccurrences capFamily.faces =
        caps.flatMap Stokes.OrientedTriangle.boundary :=
      congrArg (fun entries => entries.flatMap Stokes.OrientedTriangle.boundary) capList
    have rightRead :
        inner.reverse.map Stokes.OrientedEdge.reverse ++ Stokes.pairedEdgeOccurrences capFamily.internalEdges =
          ((selected.flatten.map (VertexSewing.OrientedEdge.map vertex)).reverse.map
            Stokes.OrientedEdge.reverse) ++ Stokes.pairedEdgeOccurrences capFamily.internalEdges :=
      congrArg (fun entries => entries.reverse.map Stokes.OrientedEdge.reverse ++
        Stokes.pairedEdgeOccurrences capFamily.internalEdges) selected_eq
    exact ⟨capFamily.internalEdges,
      Eq.mp (congrArg₂ Stokes.EdgeReordering leftRead rightRead) incidence⟩
  exact ⟨selected, rfl, caps, capsIncidence, triangles, fullFaces, outer, outer_eq, indexed⟩

section

variable {original target : Nat} (sourceFaceCount : Nat)
    (source : Stokes.Triangulation original sourceFaceCount)
    (vertex : Fin original → Fin target)
    (selected remaining : List (List (Stokes.OrientedEdge original)))
    (mapped : Stokes.Triangulation target sourceFaceCount)
    (mapped_faces : ∀ face,
      mapped.faces face = VertexSewing.OrientedTriangle.map vertex (source.faces face))
    (count : Nat) (sizes : Nat → Nat) (total : Nat)
    (total_eq : total = Fin.Family.total count sizes)
    (capTriangles : Fin count → List (Stokes.OrientedTriangle target))
    (capIndexed : (family : Fin count) → BoundaryCaps.Indexed (capTriangles family))
    (size_eq : ∀ family : Fin count, sizes family.val = (capTriangles family).length)
    (words : Fin count → List (Stokes.OrientedEdge target))
    (outer inner : List (Stokes.OrientedEdge target))
    (inner_eq : inner = (List.ofFn words).flatten)
    (selected_eq : inner = selected.flatten.map (VertexSewing.OrientedEdge.map vertex))
    (outer_eq : outer = remaining.flatten.map (VertexSewing.OrientedEdge.map vertex))
    (source_order : Stokes.EdgeReordering mapped.boundary (outer ++ inner))
    (cap_order : ∀ family, Stokes.EdgeReordering (capIndexed family).triangulation.boundary
      ((words family).reverse.map Stokes.OrientedEdge.reverse))
    (reduced : outer.Pairwise (fun first last => first ≠ last.reverse))

/-- The complete family vector has the retained source count followed by the retained cap total. -/
theorem ofFamily_length :
    sourceFaceCount + total =
      (ofFamily sourceFaceCount source vertex selected remaining mapped mapped_faces count sizes total total_eq
        capTriangles capIndexed size_eq words outer inner inner_eq selected_eq outer_eq source_order cap_order
        reduced).triangles.length := by
  unfold ofFamily
  exact (OfFn.Basic.length_ofFn).symm

/-- The family attachment retains the same original cap triangle lists in their displayed family order. -/
theorem ofFamily_caps :
    (ofFamily sourceFaceCount source vertex selected remaining mapped mapped_faces count sizes total total_eq
      capTriangles capIndexed size_eq words outer inner inner_eq selected_eq outer_eq source_order cap_order
      reduced).caps =
      (List.ofFn capTriangles).flatten := by
  unfold ofFamily
  rfl

/-- The family attachment retains precisely the supplied residual occurrence word. -/
theorem ofFamily_holes :
    (ofFamily sourceFaceCount source vertex selected remaining mapped mapped_faces count sizes total total_eq
      capTriangles capIndexed size_eq words outer inner inner_eq selected_eq outer_eq source_order cap_order
      reduced).holes = outer := by
  unfold ofFamily
  rfl

/-- The original Indexed result stores the supplied residual as its actual triangulation boundary. -/
theorem ofFamily_boundary :
    (ofFamily sourceFaceCount source vertex selected remaining mapped mapped_faces count sizes total total_eq
      capTriangles capIndexed size_eq words outer inner inner_eq selected_eq outer_eq source_order cap_order
      reduced).indexed.triangulation.boundary = outer := by
  unfold ofFamily
  exact (congrArg Stokes.Triangulation.boundary
    (BoundaryCaps.Indexed.ofTriangulation_mesh _ _ _ _ _ _)).trans
      ((Stokes.Triangulation.cast_boundary _ _).trans
        (Stokes.Triangulation.attach_boundary _ _ _ _ _))

end

set_option genInjectivity false in
/-- The actual face-count table, saved decoder values and same family attachment.

The supplied triangle reader remains the parent of every stored count.
The table, natural-indexed reader and family total are the values computed
by the original preparation, and the final Indexed bank remains inside
the same Attachment rather than being materialized a second time.
-/
structure FamilyPreparation {original target sourceFaceCount : Nat}
    (source : Stokes.Triangulation original sourceFaceCount)
    (vertex : Fin original → Fin target)
    (selected remaining : List (List (Stokes.OrientedEdge original)))
    (count : Nat) (triangles : Fin count → List (Stokes.OrientedTriangle target)) : Type where
  /-- Materialized original cap face-count table. -/
  faceCounts : Data.Vector Nat count
  /-- Each stored cap face count matches the length of its original triangle list. -/
  faceCounts_eq : ∀ family, faceCounts family = (triangles family).length
  /-- Saved natural-indexed face-size function for family decoding. -/
  sizes : Nat → Nat
  /-- Each bounded family size agrees with its stored face-count entry. -/
  sizes_eq : ∀ family : Fin count, sizes family.val = faceCounts family
  /-- Original cap-family face total computed before assembly. -/
  total : Nat
  /-- The saved total is the consecutive total of the stored size reader. -/
  total_eq : total = Fin.Family.total count sizes
  /-- Original cap-family attachment and its retained final face vector. -/
  attachment : BoundaryCaps.Attachment source (fun _ => target) (fun _ => vertex) selected remaining
  /-- The cap list retains every original family in its original order. -/
  caps_eq : attachment.caps = (List.ofFn triangles).flatten
  /-- The final vector has the original source count followed by the saved cap total. -/
  length_eq : sourceFaceCount + total = attachment.triangles.length

namespace FamilyPreparation

variable {original target sourceFaceCount count : Nat}
  {source : Stokes.Triangulation original sourceFaceCount} {vertex : Fin original → Fin target}
  {selected remaining : List (List (Stokes.OrientedEdge original))}
  {triangles : Fin count → List (Stokes.OrientedTriangle target)}

/-- Each saved decoder size is the length of that same original cap triangle list. -/
theorem size_eq (prepared : FamilyPreparation source vertex selected remaining count triangles)
    (family : Fin count) : prepared.sizes family.val = (triangles family).length :=
  (prepared.sizes_eq family).trans (prepared.faceCounts_eq family)

section

variable (sourceFaceCount count)

/-- Embed an original source occurrence before all retained cap families. -/
@[expose] def sourceIndex (prepared : FamilyPreparation source vertex selected remaining count triangles)
    (index : Fin sourceFaceCount) : Fin prepared.attachment.triangles.length :=
  Fin.cast prepared.length_eq (Fin.castAdd prepared.total index)

/-- Embed a cap occurrence using the same saved family-size reader and total. -/
@[expose] def capIndex (prepared : FamilyPreparation source vertex selected remaining count triangles)
    (family : Fin count) (index : Fin (prepared.sizes family.val)) :
    Fin prepared.attachment.triangles.length :=
  let reading := prepared.sizes
  Fin.cast prepared.length_eq (Fin.natAdd sourceFaceCount
    (Fin.cast prepared.total_eq.symm (Fin.Family.encode count reading ⟨family, index⟩)))

/-- Decode a final occurrence to its original source index or original cap family and local index.

Both natural counts are actual supplied values. The cap branch consumes
the retained size function and total equality; neither a count table,
a family sum nor a triangle search is recomputed by this operation.
-/
@[expose] def decode (prepared : FamilyPreparation source vertex selected remaining count triangles)
    (index : Fin prepared.attachment.triangles.length) :
    Sum (Fin sourceFaceCount) (Fin.Family.Coordinate count prepared.sizes) :=
  let reading := prepared.sizes
  addCases Sum.inl
    (fun index => Sum.inr (Fin.Family.decode count reading (Fin.cast prepared.total_eq index)))
    (Fin.cast prepared.length_eq.symm index)

/-- Decoding the original source embedding recovers that same bounded source occurrence. -/
theorem decode_sourceIndex (prepared : FamilyPreparation source vertex selected remaining count triangles)
    (index : Fin sourceFaceCount) :
    decode sourceFaceCount count prepared (sourceIndex sourceFaceCount count prepared index) = Sum.inl index := by
  let right : Fin prepared.total → Sum (Fin sourceFaceCount) (Fin.Family.Coordinate count prepared.sizes) :=
    fun index => Sum.inr (Fin.Family.decode count prepared.sizes (Fin.cast prepared.total_eq index))
  have restored : Fin.cast prepared.length_eq.symm
      (Fin.cast prepared.length_eq (Fin.castAdd prepared.total index)) =
      Fin.castAdd prepared.total index := Fin.ext rfl
  exact (congrArg (addCases Sum.inl right) restored).trans (addCases_left Sum.inl right index)

/-- Decoding a cap embedding recovers its identical family and bounded local occurrence. -/
theorem decode_capIndex (prepared : FamilyPreparation source vertex selected remaining count triangles)
    (family : Fin count) (index : Fin (prepared.sizes family.val)) :
    decode sourceFaceCount count prepared (capIndex sourceFaceCount count prepared family index) =
      Sum.inr ⟨family, index⟩ := by
  let encoded := Fin.Family.encode count prepared.sizes ⟨family, index⟩
  let right : Fin prepared.total → Sum (Fin sourceFaceCount) (Fin.Family.Coordinate count prepared.sizes) :=
    fun index => Sum.inr (Fin.Family.decode count prepared.sizes (Fin.cast prepared.total_eq index))
  have restored : Fin.cast prepared.length_eq.symm
      (Fin.cast prepared.length_eq (Fin.natAdd sourceFaceCount (Fin.cast prepared.total_eq.symm encoded))) =
      Fin.natAdd sourceFaceCount (Fin.cast prepared.total_eq.symm encoded) := Fin.ext rfl
  have original : Fin.cast prepared.total_eq (Fin.cast prepared.total_eq.symm encoded) = encoded := Fin.ext rfl
  exact (congrArg (addCases Sum.inl right) restored).trans
    ((addCases_right Sum.inl right (Fin.cast prepared.total_eq.symm encoded)).trans
      (congrArg Sum.inr ((congrArg (Fin.Family.decode count prepared.sizes) original).trans
        (Fin.Family.decode_encode count prepared.sizes ⟨family, index⟩))))

/-- The saved final vector reads the same decoded source or original cap face.

The proof uses complete ordered finite tables and scalar index transports.
It retains repeated equal-valued triangles as distinct occurrences and
requires no equality between indexing functions.
-/
theorem face_read (prepared : FamilyPreparation source vertex selected remaining count triangles)
    (indexed : (family : Fin count) → BoundaryCaps.Indexed (triangles family))
    (index : Fin (sourceFaceCount + prepared.total)) :
    prepared.attachment.indexed.faces (Fin.cast prepared.length_eq index) =
      addCases
        (fun sourceIndex => VertexSewing.OrientedTriangle.map vertex (source.faces sourceIndex))
        (fun capIndex =>
          let coordinate := Fin.Family.decode count prepared.sizes (Fin.cast prepared.total_eq capIndex)
          (indexed coordinate.1).faces (Fin.cast (prepared.size_eq coordinate.1) coordinate.2)) index := by
  let readSource := fun index : Fin sourceFaceCount =>
    VertexSewing.OrientedTriangle.map vertex (source.faces index)
  let readCap := fun index : Fin prepared.total =>
    let coordinate := Fin.Family.decode count prepared.sizes (Fin.cast prepared.total_eq index)
    (indexed coordinate.1).faces (Fin.cast (prepared.size_eq coordinate.1) coordinate.2)
  let read : Fin (sourceFaceCount + prepared.total) → Stokes.OrientedTriangle target :=
    addCases readSource readCap
  have capFaces (family : Fin count) :
      List.ofFn (fun index : Fin (prepared.sizes family.val) =>
        (indexed family).faces (Fin.cast (prepared.size_eq family) index)) = triangles family :=
    (OfFn.Basic.ofFn_congr_size (prepared.size_eq family)
      (fun index => (indexed family).faces (Fin.cast (prepared.size_eq family) index))
      (indexed family).faces (fun first last same => congrArg (indexed family).faces (Fin.ext same))).trans
        (indexed family).faces_eq
  have decoded : List.ofFn readCap = (List.ofFn triangles).flatten :=
    ((OfFn.Basic.ofFn_congr_size prepared.total_eq readCap
      (fun index =>
        let coordinate := Fin.Family.decode count prepared.sizes index
        (indexed coordinate.1).faces (Fin.cast (prepared.size_eq coordinate.1) coordinate.2))
      (fun first last same => congrArg
        (fun coordinate : Fin.Family.Coordinate count prepared.sizes =>
          (indexed coordinate.1).faces (Fin.cast (prepared.size_eq coordinate.1) coordinate.2))
        (congrArg (Fin.Family.decode count prepared.sizes) (Fin.ext same)))).trans
      (Fin.Family.ofFn_decode count prepared.sizes (fun family index =>
        (indexed family).faces (Fin.cast (prepared.size_eq family) index)))).trans
      (congrArg List.flatten (OfFn.Basic.ofFn_congr capFaces))
  have first (entry : Fin sourceFaceCount) :
      read (entry.castLE (Nat.le_add_right sourceFaceCount prepared.total)) = readSource entry :=
    (congrArg read (show entry.castLE (Nat.le_add_right sourceFaceCount prepared.total) =
      Fin.castAdd prepared.total entry from Fin.ext rfl)).trans (addCases_left readSource readCap entry)
  have last (entry : Fin prepared.total) : read (Fin.natAdd sourceFaceCount entry) = readCap entry :=
    addCases_right readSource readCap entry
  have readList : List.ofFn read =
      (List.ofFn source.faces).map (VertexSewing.OrientedTriangle.map vertex) ++
        (List.ofFn triangles).flatten :=
    (OfFn.Basic.ofFn_add (function := read)).trans
      ((congrArg₂ List.append (OfFn.Basic.ofFn_congr first) (OfFn.Basic.ofFn_congr last)).trans
        (congrArg₂ List.append
          (OfFn.Basic.map_ofFn (function := source.faces)
            (transform := VertexSewing.OrientedTriangle.map vertex)).symm decoded))
  let retained := fun entry : Fin (sourceFaceCount + prepared.total) =>
    prepared.attachment.indexed.faces (Fin.cast prepared.length_eq entry)
  have retainedList : List.ofFn retained = List.ofFn prepared.attachment.indexed.faces :=
    OfFn.Basic.ofFn_congr_size prepared.length_eq retained prepared.attachment.indexed.faces
      (fun first last same => congrArg prepared.attachment.indexed.faces (Fin.ext same))
  have lists : List.ofFn retained = List.ofFn read :=
    (retainedList.trans prepared.attachment.indexed.faces_eq).trans
      ((prepared.attachment.triangles_eq.trans
        (congrArg (List.append ((List.ofFn source.faces).map
          (VertexSewing.OrientedTriangle.map vertex))) prepared.caps_eq)).trans readList.symm)
  have retainedBound : index.val < (List.ofFn retained).length := by
    rewrite [OfFn.Basic.length_ofFn]
    exact index.isLt
  have readBound : index.val < (List.ofFn read).length := by
    rewrite [OfFn.Basic.length_ofFn]
    exact index.isLt
  have entry : (List.ofFn retained)[index.val]'retainedBound =
      (List.ofFn read)[index.val]'readBound := getElem_congr lists rfl retainedBound
  exact (OfFn.Basic.getElem_ofFn retained index retainedBound).symm.trans
    (entry.trans (OfFn.Basic.getElem_ofFn read index readBound))

/-- An embedded source occurrence reads the unchanged mapped original source face. -/
theorem source_face (prepared : FamilyPreparation source vertex selected remaining count triangles)
    (indexed : (family : Fin count) → BoundaryCaps.Indexed (triangles family))
    (index : Fin sourceFaceCount) :
    prepared.attachment.indexed.faces (sourceIndex sourceFaceCount count prepared index) =
      VertexSewing.OrientedTriangle.map vertex (source.faces index) :=
  (face_read sourceFaceCount count prepared indexed (Fin.castAdd prepared.total index)).trans
    (addCases_left _ _ index)

/-- An embedded cap occurrence reads that same original saved cap's indexed local face. -/
theorem cap_face (prepared : FamilyPreparation source vertex selected remaining count triangles)
    (indexed : (family : Fin count) → BoundaryCaps.Indexed (triangles family))
    (family : Fin count) (index : Fin (prepared.sizes family.val)) :
    prepared.attachment.indexed.faces (capIndex sourceFaceCount count prepared family index) =
      (indexed family).faces (Fin.cast (prepared.size_eq family) index) := by
  let original := Fin.Family.encode count prepared.sizes ⟨family, index⟩
  have restored : Fin.cast prepared.total_eq (Fin.cast prepared.total_eq.symm original) = original := Fin.ext rfl
  have decoded := (congrArg (Fin.Family.decode count prepared.sizes) restored).trans
    (Fin.Family.decode_encode count prepared.sizes ⟨family, index⟩)
  exact (face_read sourceFaceCount count prepared indexed
    (Fin.natAdd sourceFaceCount (Fin.cast prepared.total_eq.symm original))).trans
      ((addCases_right _ _ (Fin.cast prepared.total_eq.symm original)).trans
        (congrArg (fun coordinate : Fin.Family.Coordinate count prepared.sizes =>
          (indexed coordinate.1).faces (Fin.cast (prepared.size_eq coordinate.1) coordinate.2)) decoded))

/-- Every supplied final index reads its actual decoded original owner and local face. -/
theorem face_decode (prepared : FamilyPreparation source vertex selected remaining count triangles)
    (indexed : (family : Fin count) → BoundaryCaps.Indexed (triangles family))
    (index : Fin prepared.attachment.triangles.length) :
    prepared.attachment.indexed.faces index =
      Sum.elim (α := Fin sourceFaceCount) (β := Fin.Family.Coordinate count prepared.sizes)
        (γ := Stokes.OrientedTriangle target)
        (fun (original : Fin sourceFaceCount) =>
          VertexSewing.OrientedTriangle.map vertex (source.faces original))
        (fun (coordinate : Fin.Family.Coordinate count prepared.sizes) =>
          (indexed coordinate.1).faces (Fin.cast (prepared.size_eq coordinate.1) coordinate.2))
        (decode sourceFaceCount count prepared index) := by
  let original := Fin.cast prepared.length_eq.symm index
  have restored : Fin.cast prepared.length_eq original = index := Fin.ext rfl
  have reading := face_read sourceFaceCount count prepared indexed original
  apply (congrArg prepared.attachment.indexed.faces restored).symm.trans
  apply reading.trans
  unfold decode addCases
  dsimp only
  split <;> rfl

end

end FamilyPreparation

section Preparation

variable {original originalCount : Nat}
variable (sourceCount : Nat) (source : Stokes.Triangulation original sourceCount)
    (vertexTotal count : Nat) (count_eq : count = originalCount)
    (triangles : Fin count → List (Stokes.OrientedTriangle (original + vertexTotal)))
    (indexed : (family : Fin count) → BoundaryCaps.Indexed (triangles family))
    (holeRead : Fin originalCount → List (Stokes.OrientedEdge original))
    (readFrame : Unit → List (Stokes.OrientedEdge original))
    (source_ordering : Stokes.EdgeReordering source.boundary ((List.ofFn holeRead).flatten ++ readFrame ()))
    (cap_ordering : ∀ family, Stokes.EdgeReordering (indexed family).triangulation.boundary
      (((holeRead (Fin.cast count_eq family)).map
        (VertexSewing.OrientedEdge.map (Fin.castAdd vertexTotal))).reverse.map Stokes.OrientedEdge.reverse))
    (frame_reduced : (readFrame ()).Pairwise (fun first last => first ≠ last.reverse))

/-- Keep the complete family result and its exact actual residual boundary. -/
private def prepareFamilyWithBoundary :
    {prepared :
      FamilyPreparation source (Fin.castAdd vertexTotal)
        (List.ofFn fun family : Fin count => holeRead (Fin.cast count_eq family)) [readFrame ()]
        count triangles //
      prepared.attachment.indexed.triangulation.boundary =
        (readFrame ()).map (VertexSewing.OrientedEdge.map (Fin.castAdd vertexTotal))} := by
  let vertexCount := original
  let vertex : Fin vertexCount → Fin (vertexCount + vertexTotal) := Fin.castAdd vertexTotal
  let edgeMap := VertexSewing.OrientedEdge.map vertex
  let faceRead := fun family : Fin count => (triangles family).length
  let faceCounts := Data.Vector.Basic.vectorOfFn (n := count) faceRead
  let sizes := fun index : Nat => if below : index < count then faceCounts ⟨index, below⟩ else 0
  have size_eq : ∀ family : Fin count, sizes family.val = (triangles family).length := fun family =>
    (show sizes family.val = faceCounts family from dite_eq_left family.isLt).trans
      (Data.Vector.Basic.vectorOfFn_apply faceRead family)
  let total := Fin.Family.total count sizes
  let originalRead := fun family : Fin count => holeRead (Fin.cast count_eq family)
  let originalValues := Data.Vector.Basic.vectorOfFn (n := count) originalRead
  let selected := List.ofFn (fun family : Fin count => originalValues family)
  let liftedValues := Data.Vector.map (List.map edgeMap) originalValues
  let words := fun family : Fin count => liftedValues family
  let inner := (List.ofFn words).flatten
  let frame := readFrame ()
  let remaining := [frame]
  let outer := frame.map edgeMap
  let sourceFaces := source.faces
  let mappedRead := fun face : Fin sourceCount =>
    VertexSewing.OrientedTriangle.map vertex (sourceFaces face)
  let mappedFaces := Data.Vector.Basic.vectorOfFn (n := sourceCount) mappedRead
  have mappedFaces_read : ∀ face, mappedFaces face =
      VertexSewing.OrientedTriangle.map vertex (source.faces face) :=
    fun face => Data.Vector.Basic.vectorOfFn_apply mappedRead face
  let mapped := source.mapWithFaces vertex mappedFaces mappedFaces_read
  have mapped_faces : ∀ face, mapped.faces face =
      VertexSewing.OrientedTriangle.map vertex (source.faces face) := fun face =>
    (source.mapWithFaces_faces vertex mappedFaces mappedFaces_read face).trans (mappedFaces_read face)
  have selectedRead : selected = List.ofFn originalRead :=
    OfFn.Basic.ofFn_congr (fun family => Data.Vector.Basic.vectorOfFn_apply originalRead family)
  have selectedHoleRead : selected.flatten = (List.ofFn holeRead).flatten := by
    apply Eq.trans (congrArg List.flatten selectedRead)
    apply congrArg List.flatten
    apply OfFn.Basic.ofFn_congr_size count_eq originalRead holeRead
    intro family hole same
    exact congrArg holeRead (Fin.ext same)
  have wordRead (family : Fin count) : words family = (originalRead family).map edgeMap :=
    (Data.Vector.Basic.map_apply (List.map edgeMap) originalValues family).trans
      (congrArg (List.map edgeMap) (Data.Vector.Basic.vectorOfFn_apply originalRead family))
  have innerSelected : inner = selected.flatten.map edgeMap :=
    (congrArg List.flatten (OfFn.Basic.ofFn_congr
      (fun family => Data.Vector.Basic.map_apply (List.map edgeMap) originalValues family))).trans
      ((congrArg List.flatten (OfFn.Basic.map_ofFn
        (function := fun family : Fin count => originalValues family)
        (transform := List.map edgeMap))).symm.trans (Flatten.map_flatten edgeMap selected).symm)
  have outerRemaining : outer = remaining.flatten.map edgeMap :=
    (congrArg (List.map edgeMap) (Append.append_nil frame)).symm
  have holeOrdering : Stokes.EdgeReordering source.boundary (selected.flatten ++ frame) :=
    Eq.mp (congrArg
      (fun holes => Stokes.EdgeReordering source.boundary (holes ++ frame)) selectedHoleRead.symm)
      source_ordering
  have mappedOrdering :
      Stokes.EdgeReordering mapped.boundary (inner ++ outer) := by
    have ordering := VertexSewing.EdgeReordering.map vertex holeOrdering
    have sourceRead := source.mapWithFaces_boundary vertex mappedFaces mappedFaces_read
    have targetRead : (selected.flatten ++ frame).map edgeMap = inner ++ outer :=
      (Map.map_append edgeMap selected.flatten frame).trans
        (congrArg (fun current => current ++ outer) innerSelected.symm)
    exact Eq.mp (congrArg₂ Stokes.EdgeReordering sourceRead.symm targetRead) ordering
  have swapped : Stokes.EdgeReordering (inner ++ outer) (outer ++ inner) :=
    Eq.mp (congrArg₂ Stokes.EdgeReordering (Append.append_nil (inner ++ outer))
      (Append.append_nil (outer ++ inner)))
      (EdgeCancellation.EdgeReordering.append_swap inner outer [])
  have source_order : Stokes.EdgeReordering mapped.boundary (outer ++ inner) :=
    mappedOrdering.trans swapped
  have cap_order (family : Fin count) : Stokes.EdgeReordering (indexed family).triangulation.boundary
      ((words family).reverse.map Stokes.OrientedEdge.reverse) :=
    Eq.mp (congrArg
      (fun current => Stokes.EdgeReordering (indexed family).triangulation.boundary
        (current.reverse.map Stokes.OrientedEdge.reverse)) (wordRead family).symm) (cap_ordering family)
  have reduced : outer.Pairwise (fun first last => first ≠ last.reverse) := by
    apply Pairwise.pairwise_map.mpr
    apply List.Pairwise.imp _ frame_reduced
    intro first last apart same
    have sameMapped : edgeMap first = edgeMap last.reverse :=
      same.trans (VertexSewing.OrientedEdge.map_reverse vertex last).symm
    apply apart
    exact VertexSewing.OrientedEdge.map_injective vertex
      (fun left right equal => Fin.ext (congrArg (fun current : Fin (vertexCount + vertexTotal) =>
        current.val) equal)) sameMapped
  let attached := ofFamily sourceCount source vertex selected remaining mapped mapped_faces
    count sizes total rfl triangles indexed size_eq words outer inner rfl innerSelected
    outerRemaining source_order cap_order reduced
  have faceCounts_read : ∀ family : Fin count, faceCounts family = (triangles family).length :=
    fun family => Data.Vector.Basic.vectorOfFn_apply faceRead family
  have sizes_read : ∀ family : Fin count, sizes family.val = faceCounts family :=
    fun family => dite_eq_left family.isLt
  have caps_read : attached.caps = (List.ofFn triangles).flatten :=
    ofFamily_caps sourceCount source vertex selected remaining mapped mapped_faces
      count sizes total rfl triangles indexed size_eq words outer inner rfl innerSelected
      outerRemaining source_order cap_order reduced
  have length_read : sourceCount + total = attached.triangles.length :=
    ofFamily_length sourceCount source vertex selected remaining mapped mapped_faces
      count sizes total rfl triangles indexed size_eq words outer inner rfl innerSelected
      outerRemaining source_order cap_order reduced
  let complete : FamilyPreparation source vertex selected remaining count triangles :=
    ⟨faceCounts, faceCounts_read, sizes, sizes_read, total, rfl, attached, caps_read, length_read⟩
  have boundary_read : complete.attachment.indexed.triangulation.boundary = outer :=
    ofFamily_boundary sourceCount source vertex selected remaining mapped mapped_faces
      count sizes total rfl triangles indexed size_eq words outer inner rfl innerSelected
      outerRemaining source_order cap_order reduced
  let result := fun actual =>
    {prepared : FamilyPreparation source vertex actual remaining count triangles //
      prepared.attachment.indexed.triangulation.boundary = outer}
  exact Eq.mp (congrArg result selectedRead) (⟨complete, boundary_read⟩ : result selected)

/-- Prepare and retain the same family face counts, original words and actual attachment.

The supplied triangle and Indexed readers return already saved values.
One face-count vector, lookup and total precede one original-word vector
and its structural lift. Those exact numerical values remain beside the
same attachment. The frame getter runs once, and the same source lookup
feeds only the new mapped vector before the original family constructor.
-/
def prepareFamily :
    FamilyPreparation source (Fin.castAdd vertexTotal)
      (List.ofFn fun family : Fin count => holeRead (Fin.cast count_eq family)) [readFrame ()]
      count triangles :=
  (prepareFamilyWithBoundary sourceCount source vertexTotal count count_eq triangles indexed holeRead readFrame
    source_ordering cap_ordering frame_reduced).val

/-- The exact constructed family boundary is the original residual frame under the vertex injection. -/
theorem prepareFamily_boundary :
    (prepareFamily sourceCount source vertexTotal count count_eq triangles indexed holeRead readFrame
      source_ordering cap_ordering frame_reduced).attachment.indexed.triangulation.boundary =
      (readFrame ()).map (VertexSewing.OrientedEdge.map (Fin.castAdd vertexTotal)) :=
  (prepareFamilyWithBoundary sourceCount source vertexTotal count count_eq triangles indexed holeRead readFrame
    source_ordering cap_ordering frame_reduced).property

end Preparation

end Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment

end
