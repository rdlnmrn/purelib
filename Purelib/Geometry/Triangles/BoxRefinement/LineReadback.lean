module

public import Purelib.Geometry.Triangles.BoxRefinement.LineCuts
import Purelib.Data.List.Membership
import Purelib.Data.List.Append

/-! # Ordered line-cut readback

These laws read the original cut banks in occurrence order and retain the
classification and crossing cache used by the local refinement.
-/

public section

namespace Purelib.Geometry.Triangles.BoxRefinement

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

/-- Read a built cut bank as its actual first cut followed by the original tail. -/
theorem LineCuts.build_leaves_cons (first last : Canonical) (face : CoordinateTriangle)
    (rest : List CoordinateTriangle) :
    (LineCuts.build first last (face :: rest)).leaves =
      (cutFace (AffineCut.build first last face)).1 ++ (LineCuts.build first last rest).leaves := by
  rw [LineCuts.build_cons, LineCuts.leaves_cons]

/-- The first cut's bounded occurrence has the same index and face in the whole bank. -/
theorem LineCuts.build_getElem_head (first last : Canonical) (face : CoordinateTriangle)
    (rest : List CoordinateTriangle) (index : Nat)
    (localBound : index < (cutFace (AffineCut.build first last face)).1.length)
    (bound : index < (LineCuts.build first last (face :: rest)).leaves.length) :
    (LineCuts.build first last (face :: rest)).leaves[index]'bound =
      (cutFace (AffineCut.build first last face)).1[index]'localBound := by
  have same := LineCuts.build_leaves_cons first last face rest
  have combinedBound : index < ((cutFace (AffineCut.build first last face)).1 ++
      (LineCuts.build first last rest).leaves).length :=
    Eq.mp (congrArg (fun faces : List CoordinateTriangle => index < faces.length) same) bound
  exact (getElem_congr same rfl bound).trans
    (Append.getElem_append_left _ _ index localBound combinedBound)

/-- A tail occurrence follows the first cut's actual number of cached children. -/
theorem LineCuts.build_getElem_tail (first last : Canonical) (face : CoordinateTriangle)
    (rest : List CoordinateTriangle) (index : Nat)
    (tailBound : index < (LineCuts.build first last rest).leaves.length)
    (bound : (cutFace (AffineCut.build first last face)).1.length + index <
      (LineCuts.build first last (face :: rest)).leaves.length) :
    (LineCuts.build first last (face :: rest)).leaves[(cutFace
        (AffineCut.build first last face)).1.length + index]'bound =
      (LineCuts.build first last rest).leaves[index]'tailBound := by
  have same := LineCuts.build_leaves_cons first last face rest
  have combinedBound : (cutFace (AffineCut.build first last face)).1.length + index <
      ((cutFace (AffineCut.build first last face)).1 ++ (LineCuts.build first last rest).leaves).length :=
    Eq.mp (congrArg (fun faces : List CoordinateTriangle =>
      (cutFace (AffineCut.build first last face)).1.length + index < faces.length) same) bound
  exact (getElem_congr same rfl bound).trans
    (Append.getElem_append_right _ _ index tailBound combinedBound)

/-- A local child of an input occurrence remains an occurrence in the built cut bank.

The local child is read from the original built cut for that input face;
the surrounding input occurrences are processed in their original order.
-/
theorem LineCuts.build_mem_of_local {first last : Canonical} {faces : List CoordinateTriangle}
    {face child : CoordinateTriangle} (member : face ∈ faces)
    (localMember : child ∈ (cutFace (AffineCut.build first last face)).1) :
    child ∈ (LineCuts.build first last faces).leaves := by
  induction faces with
  | nil => nomatch member
  | cons head tail ih =>
      rw [LineCuts.build_leaves_cons]
      cases member with
      | head => exact Membership.mem_append.mpr (.inl localMember)
      | tail _ member => exact Membership.mem_append.mpr (.inr (ih member))

/-- A retained local crossing contributes its cached children before the unchanged tail. -/
theorem LineCuts.leaves_cons_crossing {first last : Canonical} {face : CoordinateTriangle}
    {rest : List CoordinateTriangle} (cut : AffineCut.Cut first last face)
    (localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut})
    (tail : LineCuts first last rest) (apex : AffineCut.Apex first last cut.original)
    (branch : cut.classification = .inr (.inr apex)) :
    (LineCuts.cons cut localWork tail).leaves =
      [(cutCrossingCache cut apex branch).children.2.2, (cutCrossingCache cut apex branch).children.1,
        (cutCrossingCache cut apex branch).children.2.1] ++ tail.leaves := by
  rw [LineCuts.leaves_cons]
  exact congrArg (fun leaves => leaves ++ tail.leaves)
    ((congrArg (fun value : Σ leaves, Refinement face leaves => value.1) localWork.property).trans
      (cutFace_crossing_leaves cut apex branch))

/-- A built bank starts with the actual crossing children, in their retained order. -/
theorem LineCuts.build_leaves_crossing {first last : Canonical} {face : CoordinateTriangle}
    (rest : List CoordinateTriangle)
    (apex : AffineCut.Apex first last (AffineCut.build first last face).original)
    (branch : (AffineCut.build first last face).classification = .inr (.inr apex)) :
    (LineCuts.build first last (face :: rest)).leaves =
      [(cutCrossingCache (AffineCut.build first last face) apex branch).children.2.2,
       (cutCrossingCache (AffineCut.build first last face) apex branch).children.1,
       (cutCrossingCache (AffineCut.build first last face) apex branch).children.2.1] ++
        (LineCuts.build first last rest).leaves := by
  rw [LineCuts.build_leaves_cons, cutFace_crossing_leaves _ apex branch]

/-- A built bank retains its original face before the tail when that cut is on the line. -/
theorem LineCuts.build_leaves_onLine {first last : Canonical} {face : CoordinateTriangle}
    (rest : List CoordinateTriangle)
    (onLine : {_value : Unit // AffineCut.OnLine first last (AffineCut.build first last face).original})
    (branch : (AffineCut.build first last face).classification = .inl onLine) :
    (LineCuts.build first last (face :: rest)).leaves =
      face :: (LineCuts.build first last rest).leaves := by
  rw [LineCuts.build_leaves_cons, cutFace_onLine_leaves _ onLine branch]
  rfl

/-- A built bank retains its original face before the tail when that cut is one-sided. -/
theorem LineCuts.build_leaves_oneSide {first last : Canonical} {face : CoordinateTriangle}
    (rest : List CoordinateTriangle)
    (side : {positive : Bool //
      AffineCut.InHalf positive first last (AffineCut.build first last face).original ∧
        ¬ AffineCut.OnLine first last (AffineCut.build first last face).original})
    (branch : (AffineCut.build first last face).classification = .inr (.inl side)) :
    (LineCuts.build first last (face :: rest)).leaves =
      face :: (LineCuts.build first last rest).leaves := by
  rw [LineCuts.build_leaves_cons, cutFace_oneSide_leaves _ side branch]
  rfl

/-- A built sequence reads its final occurrences from its original tail. -/
theorem LineSequence.build_leaves_cons (first last : Canonical)
    (lines : List (Canonical × Canonical)) (faces : List CoordinateTriangle) :
    (LineSequence.build ((first, last) :: lines) faces).leaves =
      (LineSequence.build lines (LineCuts.build first last faces).leaves).leaves := by
  rw [LineSequence.build_cons, LineSequence.leaves_cons]

/-- Concatenating face banks preserves the exact cut-leaf order and multiplicity. -/
theorem LineCuts.build_leaves_append (first last : Canonical) (left right : List CoordinateTriangle) :
    (LineCuts.build first last (left ++ right)).leaves =
      (LineCuts.build first last left).leaves ++ (LineCuts.build first last right).leaves := by
  induction left with
  | nil => rw [List.nil_append, LineCuts.build_nil, LineCuts.leaves_nil, List.nil_append]
  | cons face rest ih =>
      change (LineCuts.build first last (face :: (rest ++ right))).leaves =
        (LineCuts.build first last (face :: rest)).leaves ++ (LineCuts.build first last right).leaves
      rw [LineCuts.build_leaves_cons, LineCuts.build_leaves_cons, ih, Append.append_assoc]

/-- The original ordered cut sequence acts independently on concatenated banks. -/
theorem LineSequence.build_leaves_append (lines : List (Canonical × Canonical))
    (left right : List CoordinateTriangle) :
    (LineSequence.build lines (left ++ right)).leaves =
      (LineSequence.build lines left).leaves ++ (LineSequence.build lines right).leaves := by
  induction lines generalizing left right with
  | nil => rw [LineSequence.build_nil, LineSequence.build_nil, LineSequence.build_nil,
        LineSequence.leaves_nil, LineSequence.leaves_nil, LineSequence.leaves_nil]
  | cons line rest ih =>
      obtain ⟨first, last⟩ := line
      rw [LineSequence.build_leaves_cons, LineSequence.build_leaves_cons, LineSequence.build_leaves_cons,
        LineCuts.build_leaves_append]
      exact ih _ _

/-- The global cut leaves are exactly the concatenation of all original singleton refinements.

Each face occurrence retains its independent ordered leaf block. Equal
input faces still contribute separate blocks.
-/
theorem LineSequence.build_leaves_flatMap (lines : List (Canonical × Canonical))
    (faces : List CoordinateTriangle) :
    (LineSequence.build lines faces).leaves =
      faces.flatMap (fun face => (LineSequence.build lines [face]).leaves) := by
  induction faces with
  | nil =>
      change (LineSequence.build lines []).leaves = []
      induction lines with
      | nil =>
          rw [LineSequence.build_nil, LineSequence.leaves_nil]
      | cons line rest ih =>
          obtain ⟨first, last⟩ := line
          rw [LineSequence.build_leaves_cons, LineCuts.build_nil, LineCuts.leaves_nil]
          exact ih
  | cons head rest ih =>
      change (LineSequence.build lines ([head] ++ rest)).leaves =
        (LineSequence.build lines [head]).leaves ++ rest.flatMap (fun face => (LineSequence.build lines [face]).leaves)
      rw [LineSequence.build_leaves_append, ih]

end Purelib.Geometry.Triangles.BoxRefinement
