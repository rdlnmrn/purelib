module

public import Purelib.Topology.BranchedCover.Attachment
public import Purelib.Data.Fin.Bijection.Basic
import Purelib.Data.List.OfFn.Basic

/-!
# Polygon attachments with one vertex in every branch fibre

Every lifted base vertex has one common fibre vertex. The lower hemisphere
retains a bijection from its face lifts to the sheets above each base edge.
These same bijections pair upper and lower occurrences of the original edges.
The incidence and pairing laws are independent of the number of sheets.
-/

public section

namespace Purelib.Topology.BranchedCover.Ramified.Polygon

open Purelib.Data.Fin
open Purelib.Data.Fin.Cyclic

/-- The common fibre vertex above a fully ramified base vertex. -/
@[expose] def vertexAbove {sheets baseCount : Nat}
    (base : Fin baseCount) (_sheet : Fin sheets) : Fin baseCount := base

/-- The initial ramified vertex of the original lifted base edge. -/
@[expose] def edgeStart {sheets baseCount : Nat}
    (edge : Attachment.Edge sheets baseCount) : Fin baseCount :=
  vertexAbove edge.base edge.sheet

/-- The final ramified vertex of the original lifted base edge.

The final base edge wraps to the first retained base vertex. All sheet labels
have the same vertex in each of the fully ramified fibres. -/
@[expose] def edgeFinish {sheets baseCount : Nat} (positive : 0 < baseCount)
    (edge : Attachment.Edge sheets baseCount) : Fin baseCount :=
  vertexAbove (Successor.cyclicSuccessor positive edge.base) edge.sheet

/-- Select the edge sheet from a hemisphere lift and its retained lower bijection. -/
@[expose] def faceSheet {sheets baseCount : Nat}
    (lower : Fin baseCount → Bijection sheets sheets)
    (face : Attachment.Face sheets) (base : Fin baseCount) : Fin sheets :=
  match face.hemisphere with
  | .upper => face.lift
  | .lower => (lower base).forward face.lift

/-- Attach a lifted hemisphere using its original lower sheet bijections.

Each retained edge projects to the original base index. Adjacent endpoints
agree because both sheet labels belong to the same ramified vertex. -/
@[expose] def faceAttachment {sheets baseCount : Nat} (positive : 0 < baseCount)
    (lower : Fin baseCount → Bijection sheets sheets) (face : Attachment.Face sheets) :
    Attachment.CyclicAttachment sheets baseCount (Fin baseCount) edgeStart (edgeFinish positive) where
  basePositive := positive
  edgeAt := fun base => ⟨base, faceSheet lower face base⟩
  followsBase := fun _ => rfl
  continuous := fun _ => rfl

/-- The upper face labelled by an edge sheet contains that same original edge. -/
theorem upper_edgeAt {sheets baseCount : Nat} (positive : 0 < baseCount)
    (lower : Fin baseCount → Bijection sheets sheets)
    (base : Fin baseCount) (sheet : Fin sheets) :
    (faceAttachment positive lower { hemisphere := .upper, lift := sheet }).edgeAt base =
      { base := base, sheet := sheet } := rfl

/-- The inverse lower bijection selects the matching original lifted edge.

The matching face lift is computed from the original sheet by the retained
backward map. Its forward-map identity certifies the exact edge occurrence. -/
theorem matchingLower_edgeAt {sheets baseCount : Nat} (positive : 0 < baseCount)
    (lower : Fin baseCount → Bijection sheets sheets)
    (base : Fin baseCount) (sheet : Fin sheets) :
    (faceAttachment positive lower
      { hemisphere := .lower, lift := (lower base).backward sheet }).edgeAt base =
        { base := base, sheet := sheet } := by
  change Attachment.Edge.mk base ((lower base).forward ((lower base).backward sheet)) =
    Attachment.Edge.mk base sheet
  rw [(lower base).forward_backward]

/-- Upper and lower hemisphere occurrences retain the very same lifted edge.

The two hemisphere orientations are opposite. This equation identifies the
underlying edge that their oriented boundary terms will cancel against. -/
theorem pairedFaceOccurrences {sheets baseCount : Nat} (positive : 0 < baseCount)
    (lower : Fin baseCount → Bijection sheets sheets)
    (base : Fin baseCount) (sheet : Fin sheets) :
    (faceAttachment positive lower { hemisphere := .upper, lift := sheet }).edgeAt base =
      (faceAttachment positive lower
        { hemisphere := .lower, lift := (lower base).backward sheet }).edgeAt base :=
  (upper_edgeAt positive lower base sheet).trans
    (matchingLower_edgeAt positive lower base sheet).symm

/-- Enumerate the ramified polygon vertices, lifted edges and hemisphere faces.

The face boundaries retain the supplied lower bijections. This is explicit
attaching data; a manifold or chart-gluing claim requires additional evidence
about the vertex links and the geometric meaning of those bijections. -/
@[expose] def cellComplex {sheets baseCount : Nat} (positive : 0 < baseCount)
    (lower : Fin baseCount → Bijection sheets sheets) :
    Attachment.CellComplex sheets baseCount (Fin baseCount) edgeStart (edgeFinish positive) where
  vertices := List.ofFn fun base => base
  edges := Attachment.liftedEdges sheets baseCount
  faces := Attachment.liftedFaces sheets
  faceBoundary := faceAttachment positive lower

/-- The ramified polygon has one enumerated vertex above every base vertex. -/
theorem cellComplex_vertexCount {sheets baseCount : Nat} (positive : 0 < baseCount)
    (lower : Fin baseCount → Bijection sheets sheets) :
    (cellComplex positive lower).vertices.length = baseCount :=
  Purelib.Data.List.OfFn.Basic.length_ofFn

/-- The ramified polygon enumerates every sheet above each original base edge. -/
theorem cellComplex_edgeCount {sheets baseCount : Nat} (positive : 0 < baseCount)
    (lower : Fin baseCount → Bijection sheets sheets) :
    (cellComplex positive lower).edges.length = baseCount * sheets :=
  Attachment.liftedEdges_length sheets baseCount

/-- The ramified polygon enumerates two hemisphere faces for each sheet. -/
theorem cellComplex_faceCount {sheets baseCount : Nat} (positive : 0 < baseCount)
    (lower : Fin baseCount → Bijection sheets sheets) :
    (cellComplex positive lower).faces.length = 2 * sheets :=
  Attachment.liftedFaces_length sheets

end Purelib.Topology.BranchedCover.Ramified.Polygon
