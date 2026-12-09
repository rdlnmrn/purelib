module
import Purelib.Topology.Chain.PathBoundary

public import Purelib.Data.Vector.Remove
public import Purelib.Topology.Polygon.Stokes.Family
public import Purelib.Data.Fin.Cyclic.Predecessor
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Data.Vector.Basic
import Purelib.Data.List.Append
import Purelib.Topology.Surface.Sewing.PolygonSewing
import Purelib.Topology.Mesh.EdgeCancellation
import Purelib.Tactic.QuotientFreeOmega

/-!
# Original vertex words and boundary-corner deletion

The structural vertex word keeps its original finite labels. Deleting one
occurrence selects the resulting chord in the clipped boundary. Reinserting
that same corner recovers all original directed boundary occurrences, with
an explicit cyclic reordering when the deleted occurrence was the anchor.
-/

public section

namespace Purelib.Topology.Polygon.Stokes.VertexWord

open Purelib.Data renaming Vector → Vec
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)
open Purelib.Data.Vector
open Purelib.Data.List
open Purelib.Data.Fin.Cyclic
open Purelib.Topology.Surface.Sewing.PolygonSewing.PolygonStokes (BoundarySplit)
open Purelib.Topology.Mesh

variable {vertexCount : Nat}

/-- Follow the retained target vertices in order, then close to the original displayed terminal vertex. -/
@[expose] def pathEdges (terminal start : Fin vertexCount) : {size : Nat} → Vec (Fin vertexCount) size →
    List (OrientedEdge vertexCount)
  | _, .nil => [⟨start, terminal⟩]
  | _, .cons next remaining => ⟨start, next⟩ :: pathEdges terminal next remaining

/-- The anchored directed boundary follows the same original nonempty structural vertex word. -/
@[expose] def boundary : {size : Nat} → Vec (Fin vertexCount) (size + 1) → List (OrientedEdge vertexCount)
  | _, .cons anchor remaining => pathEdges anchor anchor remaining

/-- The original structural edge word follows its retained source and terminal labels exactly.

Each original target is consumed once. The final original closing edge
ends at the supplied terminal, even for an empty target tail or repeated
vertex labels.
-/
theorem pathEdges_path (terminal start : Fin vertexCount) {size : Nat} (values : Vec (Fin vertexCount) size) :
    PathEndpoints OrientedEdge.start OrientedEdge.finish (pathEdges terminal start values) start terminal := by
  induction values generalizing start with
  | nil => exact .cons (.nil terminal)
  | cons next remaining previous => exact .cons (previous next)

/-- The same original anchored boundary is a closed exact endpoint path.

The anchor is its original first bounded occurrence. No vertex bank,
cyclic reordering or independent edge list is constructed.
-/
theorem boundary_path {size : Nat} (values : Vec (Fin vertexCount) (size + 1)) :
    PathEndpoints OrientedEdge.start OrientedEdge.finish (boundary values)
      (values ⟨0, Nat.zero_lt_succ size⟩) (values ⟨0, Nat.zero_lt_succ size⟩) := by
  cases values with
  | cons anchor remaining => exact pathEdges_path anchor anchor remaining

/-- The closed path has exactly one edge per retained target and its final closing occurrence. -/
theorem pathEdges_length (terminal start : Fin vertexCount) {size : Nat} (values : Vec (Fin vertexCount) size) :
    (pathEdges terminal start values).length = size + 1 := by
  induction values generalizing start with
  | nil => rfl
  | cons next remaining previous => exact congrArg Nat.succ (previous next)

/-- Every original vertex occurrence contributes one edge to its same anchored cycle. -/
theorem boundary_length {size : Nat} (values : Vec (Fin vertexCount) (size + 1)) :
    (boundary values).length = size + 1 := by
  cases values with
  | cons anchor remaining => exact pathEdges_length anchor anchor remaining

/-- Select the new chord after deleting one original target occurrence from the retained path.

The prefix and suffix come from the same structural word. Their exact
boundary equation is retained even when labels or coordinates coincide.
-/
@[expose] def pathSplit (terminal start : Fin vertexCount) : {size : Nat} →
    (values : Vec (Fin vertexCount) (size + 1)) → (removed : Fin (size + 1)) →
      BoundarySplit (pathEdges terminal start (Remove.erase values removed))
  | 0, .cons _ tail, _ => ⟨[], ⟨start, terminal⟩, [], by cases tail; rfl⟩
  | _ + 1, .cons head tail, index =>
      match index with
      | ⟨0, _⟩ =>
          match tail with
          | .cons next remaining => ⟨[], ⟨start, next⟩, pathEdges terminal next remaining, rfl⟩
      | ⟨position + 1, bound⟩ =>
          let split := pathSplit terminal head tail ⟨position, Nat.lt_of_succ_lt_succ bound⟩
          ⟨⟨start, head⟩ :: split.before, split.edge, split.after, by
            have erased : Remove.erase (.cons head tail) ⟨position + 1, bound⟩ =
                .cons head (Remove.erase tail ⟨position, Nat.lt_of_succ_lt_succ bound⟩) :=
              Remove.erase_succ head tail ⟨position, Nat.lt_of_succ_lt_succ bound⟩
            rewrite [erased]
            simpa only [-eq_self, -iff_self, pathEdges, List.cons_append] using
              congrArg (List.cons ⟨start, head⟩) split.equation⟩

termination_by structural size _ _ => size

/-- Replacing the computed chord by its two original sides recovers the complete original path in order. -/
theorem pathSplit_reinsert (terminal start : Fin vertexCount) {size : Nat}
    (values : Vec (Fin vertexCount) (size + 1)) (removed : Fin (size + 1)) :
    let split := pathSplit terminal start values removed
    pathEdges terminal start values =
      split.before ++ ⟨split.edge.start, values removed⟩ :: ⟨values removed, split.edge.finish⟩ :: split.after := by
  induction size generalizing start with
  | zero =>
      cases values with
      | cons head tail =>
          cases tail
          have zero : removed = 0 := Fin.ext (by have := removed.isLt; omega0)
          cases zero
          rfl
  | succ size previous =>
      cases values with
      | cons head tail =>
          refine Fin.cases ?_ (fun removed => ?_) removed
          · cases tail with
            | cons next remaining => rfl
          · cases tail with
            | cons next remaining =>
                cases removed with
                | mk position bound =>
                    simpa only [-eq_self, -iff_self, Fin.succ, pathSplit, pathEdges,
                      Data.Vector.get, List.cons_append] using
                      congrArg (List.cons ⟨start, head⟩)
                        (previous head (.cons next remaining) ⟨position, bound⟩)

/-- Select the same final closing occurrence of a retained path without searching for equal endpoint values. -/
@[expose] def lastSplit (terminal start : Fin vertexCount) : {size : Nat} →
    (values : Vec (Fin vertexCount) size) → BoundarySplit (pathEdges terminal start values)
  | _, .nil => ⟨[], ⟨start, terminal⟩, [], rfl⟩
  | _, .cons next remaining =>
      let split := lastSplit terminal next remaining
      ⟨⟨start, next⟩ :: split.before, split.edge, split.after,
        by simpa only [-eq_self, -iff_self, pathEdges, List.cons_append] using
          congrArg (List.cons ⟨start, next⟩) split.equation⟩

/-- Inserting a displayed corner at the same closing occurrence retargets the path before its original terminal. -/
theorem lastSplit_reinsert (terminal start corner : Fin vertexCount) {size : Nat}
    (values : Vec (Fin vertexCount) size) :
    let split := lastSplit terminal start values
    split.before ++ ⟨split.edge.start, corner⟩ :: ⟨corner, split.edge.finish⟩ :: split.after =
      pathEdges corner start values ++ [⟨corner, terminal⟩] := by
  induction values generalizing start with
  | nil => rfl
  | cons next remaining previous =>
      simpa only [-eq_self, -iff_self, lastSplit, pathEdges, List.cons_append] using
        congrArg (List.cons ⟨start, next⟩) (previous next)

/-- Select the actual predecessor-to-successor chord in the same clipped original vertex cycle.

Deleting the anchor selects the final closing occurrence of the clipped
cycle. Other positions retain their original anchored prefix and suffix.
-/
@[expose] def eraseSplit : {size : Nat} → (values : Vec (Fin vertexCount) (size + 2)) →
    (removed : Fin (size + 2)) → BoundarySplit (boundary (Remove.erase values removed))
  | _, .cons anchor remaining, index =>
      match index with
      | ⟨0, _⟩ =>
          match remaining with
          | .cons next tail => lastSplit next next tail
      | ⟨position + 1, bound⟩ =>
          pathSplit anchor anchor remaining ⟨position, Nat.lt_of_succ_lt_succ bound⟩

/-- Reinserting the deleted original occurrence restores every original cyclic boundary edge.

Only deletion of the original anchor needs a cyclic adjacent-swap
certificate. All other occurrences recover the exact original list order.
-/
theorem eraseSplit_reinsert {size : Nat} (values : Vec (Fin vertexCount) (size + 2))
    (removed : Fin (size + 2)) :
    let split := eraseSplit values removed
    EdgeReordering
      (split.before ++ ⟨split.edge.start, values removed⟩ :: ⟨values removed, split.edge.finish⟩ :: split.after)
      (boundary values) := by
  cases values with
  | cons anchor remaining =>
      cases remaining with
      | cons next tail =>
          refine Fin.cases ?_ (fun removed => ?_) removed
          · have reinserted := lastSplit_reinsert next next anchor tail
            change EdgeReordering
              ((lastSplit next next tail).before ++
                ⟨(lastSplit next next tail).edge.start, anchor⟩ ::
                ⟨anchor, (lastSplit next next tail).edge.finish⟩ :: (lastSplit next next tail).after)
              (⟨anchor, next⟩ :: pathEdges anchor next tail)
            rewrite [reinserted]
            simpa only [-eq_self, -iff_self, Append.append_nil, List.cons_append, List.nil_append] using
              EdgeCancellation.EdgeReordering.append_swap (pathEdges anchor next tail) [⟨anchor, next⟩] []
          · have reinserted := pathSplit_reinsert anchor anchor (.cons next tail) removed
            change EdgeReordering
              ((pathSplit anchor anchor (.cons next tail) removed).before ++
                ⟨(pathSplit anchor anchor (.cons next tail) removed).edge.start, (.cons next tail :
                  Vec (Fin vertexCount) (size + 1)) removed⟩ ::
                ⟨(.cons next tail : Vec (Fin vertexCount) (size + 1)) removed,
                  (pathSplit anchor anchor (.cons next tail) removed).edge.finish⟩ ::
                (pathSplit anchor anchor (.cons next tail) removed).after)
              (pathEdges anchor anchor (.cons next tail))
            rewrite [reinserted]
            exact EdgeCancellation.EdgeReordering.refl _

/-- Three retained vertex occurrences have exactly the boundary of their original ordered triangle. -/
theorem boundary_three (values : Vec (Fin vertexCount) 3) :
    (⟨values 0, values 1, values 2⟩ : OrientedTriangle vertexCount).boundary = boundary values := by
  cases values with
  | cons first remaining =>
      cases remaining with
      | cons second remaining =>
          cases remaining with
          | cons third remaining =>
              cases remaining
              rfl

/-- Exact boundary transport preserves the same retained split fields. -/
private theorem split_transport {first last : List (OrientedEdge vertexCount)}
    (split : BoundarySplit first) (same : first = last) :
    (Eq.ndrec (motive := fun edges => BoundarySplit edges) split same).before = split.before ∧
      (Eq.ndrec (motive := fun edges => BoundarySplit edges) split same).edge = split.edge ∧
        (Eq.ndrec (motive := fun edges => BoundarySplit edges) split same).after = split.after := by
  cases same
  exact ⟨rfl, rfl, rfl⟩

/-- A filled clipped word regains the original boundary by inserting its same deleted corner and computed chord. -/
theorem reinsert_ordering {size faceCount : Nat} (values : Vec (Fin vertexCount) (size + 2))
    (removed : Fin (size + 2)) (mesh : Triangulation vertexCount faceCount)
    (boundary_eq : mesh.boundary = boundary (Remove.erase values removed)) :
    let split := Eq.ndrec (motive := fun edges => BoundarySplit edges) (eraseSplit values removed) boundary_eq.symm
    EdgeReordering (mesh.insertCorner split (values removed)).boundary (boundary values) := by
  have fields := split_transport (eraseSplit values removed) boundary_eq.symm
  change EdgeReordering
    ((Eq.ndrec (motive := fun edges => BoundarySplit edges) (eraseSplit values removed) boundary_eq.symm).before ++
      ⟨(Eq.ndrec (motive := fun edges => BoundarySplit edges) (eraseSplit values removed) boundary_eq.symm).edge.start,
        values removed⟩ ::
      ⟨values removed,
        (Eq.ndrec (motive := fun edges => BoundarySplit edges)
          (eraseSplit values removed) boundary_eq.symm).edge.finish⟩ ::
      (Eq.ndrec (motive := fun edges => BoundarySplit edges) (eraseSplit values removed) boundary_eq.symm).after)
    (boundary values)
  rewrite [fields.1, fields.2.1, fields.2.2]
  exact eraseSplit_reinsert values removed

/-- Restore one deleted original vertex to a triangulation of its retained clipped word.

The computed chord is transported to the supplied mesh's exact boundary.
The old face function and internal-edge tail are retained by insertion;
the final reordering restores the original anchored boundary without
rerunning deletion, cancellation or any geometric candidate scan.
-/
@[expose] def reinsert {size faceCount : Nat} (values : Vec (Fin vertexCount) (size + 2))
    (removed : Fin (size + 2)) (mesh : Triangulation vertexCount faceCount)
    (boundary_eq : mesh.boundary = boundary (Remove.erase values removed)) :
    Triangulation vertexCount (faceCount + 1) :=
  let split := Eq.ndrec (motive := fun edges => BoundarySplit edges) (eraseSplit values removed) boundary_eq.symm
  let first := split.edge.finish
  let second := split.edge.start
  let corner := values removed
  { faces := Fin.cases ⟨first, second, corner⟩ mesh.faces
    boundary := boundary values
    internalEdges := split.edge :: mesh.internalEdges
    incidence := (mesh.insertCorner split (values removed)).incidence.trans
      (EdgeCancellation.EdgeReordering.append_right (reinsert_ordering values removed mesh boundary_eq) _) }

/-- Reconstructing the corner stores exactly the same original anchored cyclic boundary. -/
theorem reinsert_boundary {size faceCount : Nat} (values : Vec (Fin vertexCount) (size + 2))
    (removed : Fin (size + 2)) (mesh : Triangulation vertexCount faceCount)
    (boundary_eq : mesh.boundary = boundary (Remove.erase values removed)) :
    (reinsert values removed mesh boundary_eq).boundary = boundary values := rfl

/-- The new first face uses the computed reversed original chord and the same deleted vertex label. -/
theorem reinsert_zero {size faceCount : Nat} (values : Vec (Fin vertexCount) (size + 2))
    (removed : Fin (size + 2)) (mesh : Triangulation vertexCount faceCount)
    (boundary_eq : mesh.boundary = boundary (Remove.erase values removed)) :
    (reinsert values removed mesh boundary_eq).faces 0 =
      ⟨(eraseSplit values removed).edge.finish, (eraseSplit values removed).edge.start, values removed⟩ := by
  change (⟨(Eq.ndrec (motive := fun edges => BoundarySplit edges)
      (eraseSplit values removed) boundary_eq.symm).edge.finish,
    (Eq.ndrec (motive := fun edges => BoundarySplit edges)
      (eraseSplit values removed) boundary_eq.symm).edge.start, values removed⟩ :
      OrientedTriangle vertexCount) = _
  have fields := split_transport (eraseSplit values removed) boundary_eq.symm
  rewrite [fields.2.1]
  rfl

/-- Every old bounded face remains the exact original successor face after corner reconstruction. -/
theorem reinsert_succ {size faceCount : Nat} (values : Vec (Fin vertexCount) (size + 2))
    (removed : Fin (size + 2)) (mesh : Triangulation vertexCount faceCount)
    (boundary_eq : mesh.boundary = boundary (Remove.erase values removed)) (index : Fin faceCount) :
    (reinsert values removed mesh boundary_eq).faces index.succ = mesh.faces index := rfl

/-- The original computed chord precedes the unchanged old internal-edge tail after reconstruction. -/
theorem reinsert_internalEdges {size faceCount : Nat} (values : Vec (Fin vertexCount) (size + 2))
    (removed : Fin (size + 2)) (mesh : Triangulation vertexCount faceCount)
    (boundary_eq : mesh.boundary = boundary (Remove.erase values removed)) :
    (reinsert values removed mesh boundary_eq).internalEdges =
      (eraseSplit values removed).edge :: mesh.internalEdges := by
  change (Eq.ndrec (motive := fun edges => BoundarySplit edges)
    (eraseSplit values removed) boundary_eq.symm).edge :: mesh.internalEdges = _
  have fields := split_transport (eraseSplit values removed) boundary_eq.symm
  rewrite [fields.2.1]
  rfl

/-- The computed path chord starts at the same original preceding target, or the displayed start at position zero. -/
theorem pathSplit_start (terminal start : Fin vertexCount) {size : Nat}
    (values : Vec (Fin vertexCount) (size + 1)) (removed : Fin (size + 1)) :
    (pathSplit terminal start values removed).edge.start =
      if removed.val = 0 then start else
        values ⟨removed.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) removed.isLt⟩ := by
  induction size generalizing start with
  | zero =>
      cases values with
      | cons head tail =>
          cases tail
          have zero : removed = 0 := Fin.ext (by have := removed.isLt; omega0)
          cases zero
          rfl
  | succ size previous =>
      cases values with
      | cons head tail =>
          refine Fin.cases ?_ (fun removed => ?_) removed
          · cases tail with
            | cons next remaining => rfl
          · cases removed with
            | mk position bound =>
                have inherited := previous head tail ⟨position, bound⟩
                cases position with
                | zero =>
                    simpa only [-eq_self, -iff_self, Fin.succ, pathSplit, Data.Vector.get,
                      Nat.add_sub_cancel, ite_eq_left (rfl : (0 : Nat) = 0),
                      ite_eq_right (Nat.succ_ne_zero 0)] using inherited
                | succ position =>
                    simpa only [-eq_self, -iff_self, Fin.succ, pathSplit, Data.Vector.get,
                      Nat.add_sub_cancel, ite_eq_right (Nat.succ_ne_zero position),
                      ite_eq_right (Nat.succ_ne_zero (position + 1))] using inherited

/-- The computed path chord ends at the original following target, or its retained terminal after the last target. -/
theorem pathSplit_finish (terminal start : Fin vertexCount) {size : Nat}
    (values : Vec (Fin vertexCount) (size + 1)) (removed : Fin (size + 1)) :
    (pathSplit terminal start values removed).edge.finish =
      if below : removed.val + 1 < size + 1 then values ⟨removed.val + 1, below⟩ else terminal := by
  induction size generalizing start with
  | zero =>
      cases values with
      | cons head tail =>
          cases tail
          have zero : removed = 0 := Fin.ext (by have := removed.isLt; omega0)
          cases zero
          rfl
  | succ size previous =>
      cases values with
      | cons head tail =>
          refine Fin.cases ?_ (fun removed => ?_) removed
          · cases tail with
            | cons next remaining => rfl
          · cases removed with
            | mk position bound =>
                simp only [-eq_self, -iff_self, Fin.succ, pathSplit]
                rewrite [previous head tail ⟨position, bound⟩]
                by_cases below : position + 1 < size + 1
                · have shifted : position + 1 + 1 < size + 1 + 1 := Nat.succ_lt_succ below
                  rewrite [dite_eq_left below, dite_eq_left shifted]
                  rfl
                · have shifted : ¬position + 1 + 1 < size + 1 + 1 := by omega0
                  rewrite [dite_eq_right below, dite_eq_right shifted]
                  rfl

/-- The final closing occurrence always ends at the same original displayed terminal. -/
theorem lastSplit_finish (terminal start : Fin vertexCount) {size : Nat} (values : Vec (Fin vertexCount) size) :
    (lastSplit terminal start values).edge.finish = terminal := by
  induction values generalizing start with
  | nil => rfl
  | cons next remaining previous => exact previous next

/-- The final closing occurrence starts at the last label of the same nonempty original word. -/
theorem lastSplit_start (terminal start : Fin vertexCount) {size : Nat} (values : Vec (Fin vertexCount) size) :
    (lastSplit terminal start values).edge.start = (.cons start values : Vec (Fin vertexCount) (size + 1))
      (Fin.last size) := by
  induction values generalizing start with
  | nil => rfl
  | cons next remaining previous => exact previous next

/-- The clipped cycle's computed chord starts at the original cyclic predecessor of the deleted occurrence.

The anchor case follows the actual final closing edge. Every successor
case follows the original path prefix, without relabelling its vertex bank.
-/
theorem eraseSplit_start {size : Nat} (values : Vec (Fin vertexCount) (size + 2))
    (removed : Fin (size + 2)) (positive : 0 < size + 2) :
    (eraseSplit values removed).edge.start = values (Predecessor.cyclicPredecessor positive removed) := by
  cases values with
  | cons anchor remaining =>
      refine Fin.cases ?_ (fun removed => ?_) removed
      · cases remaining with
        | cons next tail =>
            have previous : Predecessor.cyclicPredecessor positive (0 : Fin (size + 2)) = Fin.last (size + 1) := by
              apply Fin.ext
              unfold Predecessor.cyclicPredecessor
              rewrite [dite_eq_left (show (0 : Fin (size + 2)).val = 0 from Fin.val_zero (size + 2))]
              change size + 2 - 1 = size + 1
              omega0
            rewrite [previous]
            exact lastSplit_start next next tail
      · have previous : Predecessor.cyclicPredecessor positive removed.succ = removed.castSucc := by
          apply Fin.ext
          unfold Predecessor.cyclicPredecessor
          rewrite [dite_eq_right (show removed.succ.val ≠ 0 by change removed.val + 1 ≠ 0; omega0)]
          change removed.val + 1 - 1 = removed.val
          omega0
        change (pathSplit anchor anchor remaining removed).edge.start =
          (.cons anchor remaining : Vec (Fin vertexCount) (size + 2))
            (Predecessor.cyclicPredecessor positive removed.succ)
        rewrite [previous, pathSplit_start]
        cases removed with
        | mk position bound => cases position <;> rfl

/-- The clipped cycle's computed chord ends at the original cyclic successor of the deleted occurrence.

Deleting the final occurrence recovers the original anchor. Other positions
read the same next stored label with its original finite bound.
-/
theorem eraseSplit_finish {size : Nat} (values : Vec (Fin vertexCount) (size + 2))
    (removed : Fin (size + 2)) (positive : 0 < size + 2) :
    (eraseSplit values removed).edge.finish = values (Successor.cyclicSuccessor positive removed) := by
  cases values with
  | cons anchor remaining =>
      refine Fin.cases ?_ (fun removed => ?_) removed
      · cases remaining with
        | cons next tail =>
            have following : Successor.cyclicSuccessor positive (0 : Fin (size + 2)) =
                (⟨1, by omega0⟩ : Fin (size + 2)) := by
              unfold Successor.cyclicSuccessor
              rewrite [dite_eq_left (show (0 : Fin (size + 2)).val + 1 < size + 2 by change 0 + 1 < size + 2; omega0)]
              rfl
            rewrite [following]
            exact lastSplit_finish next next tail
      · change (pathSplit anchor anchor remaining removed).edge.finish =
          (.cons anchor remaining : Vec (Fin vertexCount) (size + 2))
            (Successor.cyclicSuccessor positive removed.succ)
        rewrite [pathSplit_finish]
        unfold Successor.cyclicSuccessor
        by_cases below : removed.val + 1 < size + 1
        · have shifted : removed.succ.val + 1 < size + 2 := by change removed.val + 1 + 1 < size + 2; omega0
          rewrite [dite_eq_left below, dite_eq_left shifted]
          rfl
        · have shifted : ¬removed.succ.val + 1 < size + 2 := by change ¬removed.val + 1 + 1 < size + 2; omega0
          rewrite [dite_eq_right below, dite_eq_right shifted]
          rfl

/-- The computed clipping chord retains exactly the original cyclic predecessor and successor labels. -/
theorem eraseSplit_edge {size : Nat} (values : Vec (Fin vertexCount) (size + 2))
    (removed : Fin (size + 2)) (positive : 0 < size + 2) :
    (eraseSplit values removed).edge =
      ⟨values (Predecessor.cyclicPredecessor positive removed),
        values (Successor.cyclicSuccessor positive removed)⟩ :=
  EdgeCancellation.edge_eq_of_endpoints (eraseSplit_start values removed positive)
    (eraseSplit_finish values removed positive)

end Purelib.Topology.Polygon.Stokes.VertexWord
