module

public import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Flatten
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Sheet-labelled finite cover attachments

The base polygon and arbitrary finite sheet set label lifted edges and faces.
A cyclic face boundary retains its actual edge family and endpoint incidence.
No numerical cell count substitutes for those retained attachment equations.
-/

public section

namespace Purelib.Topology.BranchedCover.Attachment

open Purelib.Data.Fin.Cyclic
open Purelib.Data.List

set_option genInjectivity false in
/-- A lifted edge with its original base index and finite sheet label. -/
structure Edge (sheets baseCount : Nat) where
  /-- The bounded index of the original base edge. -/
  base : Fin baseCount
  /-- The bounded label of the selected sheet. -/
  sheet : Fin sheets

constructive_injectivity Edge

set_option genInjectivity false in
/-- The upper or lower hemisphere of the base sphere. -/
inductive Hemisphere : Type
  /-- The upper hemisphere. -/
  | upper
  /-- The lower hemisphere. -/
  | lower

constructive_injectivity Hemisphere

set_option genInjectivity false in
/-- A lifted hemisphere face with its original sheet label. -/
structure Face (sheets : Nat) where
  /-- The original hemisphere supporting the face. -/
  hemisphere : Hemisphere
  /-- The bounded label of the selected hemisphere lift. -/
  lift : Fin sheets

constructive_injectivity Face

set_option genInjectivity false in
/-- A sheet-labelled finite cyclic edge walk with exact endpoint incidence.

The retained edge family projects to every base index. The finish of each
edge is exactly the start of the next edge, including the final wraparound. -/
structure CyclicAttachment (sheets baseCount : Nat) (Vertex : Type)
    (edgeStart edgeFinish : Edge sheets baseCount → Vertex) where
  /-- The nonempty base range permits cyclic succession. -/
  basePositive : 0 < baseCount
  /-- The retained original lifted edge at each base index. -/
  edgeAt : Fin baseCount → Edge sheets baseCount
  /-- Each retained lifted edge projects to its original base index. -/
  followsBase : ∀ index, (edgeAt index).base = index
  /-- Successive retained lifted edges have the same joining vertex. -/
  continuous : ∀ index, edgeFinish (edgeAt index) =
    edgeStart (edgeAt (Successor.cyclicSuccessor basePositive index))

constructive_injectivity CyclicAttachment

/-- Materialize the retained cyclic edge family as its original finite edge word. -/
@[expose] def CyclicAttachment.edges {sheets baseCount : Nat} {Vertex : Type}
    {edgeStart edgeFinish : Edge sheets baseCount → Vertex}
    (attachment : CyclicAttachment sheets baseCount Vertex edgeStart edgeFinish) : List (Edge sheets baseCount) :=
  List.ofFn attachment.edgeAt

/-- The cyclic attaching word contains exactly one retained edge per base index. -/
@[simp] theorem CyclicAttachment.edges_length {sheets baseCount : Nat} {Vertex : Type}
    {edgeStart edgeFinish : Edge sheets baseCount → Vertex}
    (attachment : CyclicAttachment sheets baseCount Vertex edgeStart edgeFinish) :
    attachment.edges.length = baseCount :=
  Purelib.Data.List.OfFn.Basic.length_ofFn

set_option genInjectivity false in
/-- Enumerated lifted cells with a retained cyclic boundary for every face.

The original vertex type and endpoint maps index the record. Enumeration and
attachment data alone do not assert that the vertex links form a surface. -/
structure CellComplex (sheets baseCount : Nat) (Vertex : Type)
    (edgeStart edgeFinish : Edge sheets baseCount → Vertex) where
  /-- The original finite vertex enumeration. -/
  vertices : List Vertex
  /-- The original finite lifted-edge enumeration. -/
  edges : List (Edge sheets baseCount)
  /-- The original finite hemisphere-face enumeration. -/
  faces : List (Face sheets)
  /-- The exact cyclic edge attachment of each retained face. -/
  faceBoundary : Face sheets → CyclicAttachment sheets baseCount Vertex edgeStart edgeFinish

constructive_injectivity CellComplex

/-- Enumerate every original base edge with all its sheet labels. -/
@[expose] def liftedEdges (sheets baseCount : Nat) : List (Edge sheets baseCount) :=
  (List.ofFn fun base : Fin baseCount =>
    List.ofFn fun sheet : Fin sheets => Edge.mk base sheet).flatten

/-- Every original base edge contributes exactly one edge per sheet label. -/
theorem liftedEdges_length (sheets baseCount : Nat) :
    (liftedEdges sheets baseCount).length = baseCount * sheets :=
  Flatten.length_flatten_ofFn _

/-- Enumerate both hemisphere faces with every retained sheet label. -/
@[expose] def liftedFaces (sheets : Nat) : List (Face sheets) :=
  (List.ofFn fun hemisphere : Fin 2 =>
    List.ofFn fun lift : Fin sheets =>
      { hemisphere := if hemisphere.val = 0 then .upper else .lower
        lift := lift }).flatten

/-- Both hemispheres contribute exactly one face per retained sheet label. -/
theorem liftedFaces_length (sheets : Nat) :
    (liftedFaces sheets).length = 2 * sheets :=
  Flatten.length_flatten_ofFn _

end Purelib.Topology.BranchedCover.Attachment
