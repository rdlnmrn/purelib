module

public import Purelib.Riemann.Paths.OwnerTracePath
import Purelib.Data.Gaussian.Basic
import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Riemann.Topology.SquareRootContinuationChain
import Purelib.Riemann.RootContinuation.RootPathTransport
import Purelib.Polynomial.Winding.Polygon.Basic
import Purelib.Tactic.QuotientFreeOmega

/-! # Ordered concatenation of retained open Owner paths

A nonempty finite family retains its separate starting and finishing
Owners. The structural fold inserts only the supplied interior links,
leaving the final/first closing join to the original closing operation.
-/

public section

namespace Purelib.Riemann.Paths.OwnerTracePath.OwnerPath

open Purelib
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Riemann.Topology.SquareRootContinuationChain (Owner)

variable {polynomial : CoefficientPolynomial}

/-- The ordered given path vertices with one supplied handoff point between consecutive paths.

The final path contributes its own vertices only. In particular this list
contains no separately constructed final/first closing arc.
-/
def interleaveVertices : (size : Nat) → (Fin (size + 1) → List Canonical) →
    (Fin size → Canonical) → List Canonical
  | 0, vertices, _handoffs => vertices 0
  | size + 1, vertices, handoffs =>
      vertices 0 ++ handoffs 0 ::
        interleaveVertices size (fun index => vertices index.succ) (fun index => handoffs index.succ)

/-- Concatenate the SAME nonempty path family using its supplied interior Owner links.

Every supplied path is consumed in literal occurrence order. Each of the
exactly `size` interior links is inserted once; no endpoint comparison,
root tail, join or closing link is produced by this structural fold.
-/
def concatenate : (size : Nat) → (starts finishes : Fin (size + 1) → Canonical) →
    (firsts : (index : Fin (size + 1)) → Owner (polynomial.eval (starts index))) →
    (lasts : (index : Fin (size + 1)) → Owner (polynomial.eval (finishes index))) →
    ((index : Fin (size + 1)) → OwnerPath polynomial (starts index) (firsts index)
      (finishes index) (lasts index)) →
    ((index : Fin size) → OwnerLink polynomial (finishes index.castSucc) (starts index.succ)
      (lasts index.castSucc) (firsts index.succ)) →
    OwnerPath polynomial (starts 0) (firsts 0) (finishes (Fin.last size)) (lasts (Fin.last size))
  | 0, _starts, _finishes, _firsts, _lasts, paths, _links => paths 0
  | size + 1, starts, finishes, firsts, lasts, paths, links =>
      (paths 0).append (.cons (links 0)
        (concatenate size (fun index => starts index.succ) (fun index => finishes index.succ)
          (fun index => firsts index.succ) (fun index => lasts index.succ)
          (fun index => paths index.succ) (fun index => links index.succ)))

/-- A singleton concatenation retains the SAME supplied open path without adding a link. -/
theorem concatenate_zero (starts finishes : Fin 1 → Canonical)
    (firsts : (index : Fin 1) → Owner (polynomial.eval (starts index)))
    (lasts : (index : Fin 1) → Owner (polynomial.eval (finishes index)))
    (paths : (index : Fin 1) → OwnerPath polynomial (starts index) (firsts index)
      (finishes index) (lasts index))
    (links : (index : Fin 0) → OwnerLink polynomial (finishes index.castSucc) (starts index.succ)
      (lasts index.castSucc) (firsts index.succ)) :
    concatenate 0 starts finishes firsts lasts paths links = paths 0 := by rfl

/-- The original successor concatenation appends its SAME first path, supplied link and exact original tail. -/
theorem concatenate_succ (size : Nat) (starts finishes : Fin (size + 1 + 1) → Canonical)
    (firsts : (index : Fin (size + 1 + 1)) → Owner (polynomial.eval (starts index)))
    (lasts : (index : Fin (size + 1 + 1)) → Owner (polynomial.eval (finishes index)))
    (paths : (index : Fin (size + 1 + 1)) → OwnerPath polynomial (starts index) (firsts index)
      (finishes index) (lasts index))
    (links : (index : Fin (size + 1)) → OwnerLink polynomial (finishes index.castSucc) (starts index.succ)
      (lasts index.castSucc) (firsts index.succ)) :
    concatenate (size + 1) starts finishes firsts lasts paths links =
      (paths 0).append (.cons (links 0)
        (concatenate size (fun index => starts index.succ) (fun index => finishes index.succ)
          (fun index => firsts index.succ) (fun index => lasts index.succ)
          (fun index => paths index.succ) (fun index => links index.succ))) := by rfl

/-- Pointwise block-vertex readbacks preserve the exact ordered concatenation vertex word. -/
theorem interleaveVertices_congr : (size : Nat) → (first last : Fin (size + 1) → List Canonical) →
    (handoffs : Fin size → Canonical) → (∀ index, first index = last index) →
    interleaveVertices size first handoffs = interleaveVertices size last handoffs
  | 0, _first, _last, _handoffs, same => same 0
  | size + 1, first, last, handoffs, same =>
      congrArg₂ List.append (same 0) (congrArg (List.cons (handoffs 0))
        (interleaveVertices_congr size (fun index => first index.succ) (fun index => last index.succ)
          (fun index => handoffs index.succ) (fun index => same index.succ)))

/-- Concatenation preserves every path vertex and every supplied interior-link contribution in order. -/
theorem concatenate_vertices : (size : Nat) → (starts finishes : Fin (size + 1) → Canonical) →
    (firsts : (index : Fin (size + 1)) → Owner (polynomial.eval (starts index))) →
    (lasts : (index : Fin (size + 1)) → Owner (polynomial.eval (finishes index))) →
    (paths : (index : Fin (size + 1)) → OwnerPath polynomial (starts index) (firsts index)
      (finishes index) (lasts index)) →
    (links : (index : Fin size) → OwnerLink polynomial (finishes index.castSucc) (starts index.succ)
      (lasts index.castSucc) (firsts index.succ)) →
    (concatenate size starts finishes firsts lasts paths links).vertices =
      interleaveVertices size (fun index => (paths index).vertices) (fun index => starts index.succ)
  | 0, _, _, _, _, _, _ => rfl
  | size + 1, starts, finishes, firsts, lasts, paths, links => by
      change ((paths 0).append (.cons (links 0)
        (concatenate size (fun index => starts index.succ) (fun index => finishes index.succ)
          (fun index => firsts index.succ) (fun index => lasts index.succ)
          (fun index => paths index.succ) (fun index => links index.succ)))).vertices = _
      rewrite [append_vertices]
      change (paths 0).vertices ++ starts (Fin.succ 0) :: _ = _
      rewrite [concatenate_vertices size (fun index => starts index.succ) (fun index => finishes index.succ)
        (fun index => firsts index.succ) (fun index => lasts index.succ)
        (fun index => paths index.succ) (fun index => links index.succ)]
      rfl

section Transitions

open Purelib.Polynomial.Winding.Polygon.Basic (chainRaw)
open Purelib.Riemann.RootContinuation

variable {size : Nat}
variable (points : Fin size → Canonical) (owners : (index : Fin size) → Owner (polynomial.eval (points index)))
variable (parts : (index : Fin (size - 1)) →
  OwnerPath polynomial
    (points ⟨index.val, Nat.lt_of_lt_of_le index.isLt (Nat.sub_le _ _)⟩)
    (owners ⟨index.val, Nat.lt_of_lt_of_le index.isLt (Nat.sub_le _ _)⟩)
    (points ⟨index.val + 1, Nat.add_lt_of_lt_sub index.isLt⟩)
    (owners ⟨index.val + 1, Nat.add_lt_of_lt_sub index.isLt⟩))

/-- Transport the complete terminal point and Owner through equality of the same original finite index. -/
def castFinishIndex {first left right : Fin size} (same : left = right)
    (path : OwnerPath polynomial (points first) (owners first) (points left) (owners left)) :
    OwnerPath polynomial (points first) (owners first) (points right) (owners right) := by
  cases same
  exact path

/-- Exact terminal-index transport leaves the entire ordered vertex list unchanged. -/
theorem castFinishIndex_vertices {first left right : Fin size} (same : left = right)
    (path : OwnerPath polynomial (points first) (owners first) (points left) (owners left)) :
    (castFinishIndex (polynomial := polynomial) (points := points) (owners := owners) same path).vertices =
      path.vertices := by
  cases same
  rfl

/-- Concatenate a given consecutive block of actual owner paths in its original order.

The finite source index and block length retain their original bounds.
Each part callback is consumed once; actual clients read their already
materialized comparison/bridge caches through that callback.
-/
def concatenateTransitions (first : Fin size) :
    (length : Nat) → (bounded : first.val + length < size) →
    OwnerPath polynomial (points first) (owners first)
      (points ⟨first.val + length, bounded⟩) (owners ⟨first.val + length, bounded⟩)
  | 0, _ => OwnerPath.nil (points first) (owners first)
  | length + 1, bounded =>
      let index : Fin (size - 1) := ⟨first.val, by
        have _sourceBound := first.isLt
        omega0⟩
      let next : Fin size := ⟨first.val + 1, by
        have _sourceBound := first.isLt
        omega0⟩
      have afterBound : next.val + length < size := by
        change first.val + 1 + length < size
        omega0
      let following := concatenateTransitions next length afterBound
      let joined := (parts index).append following
      have lastEq : (⟨next.val + length, afterBound⟩ : Fin size) = ⟨first.val + (length + 1), bounded⟩ := by
        apply Fin.ext
        change first.val + 1 + length = first.val + (length + 1)
        omega0
      castFinishIndex (polynomial := polynomial) (points := points) (owners := owners) lastEq joined

/-- A length-zero concatenation is the same original empty path, with the given source Owner unchanged. -/
theorem concatenateTransitions_zero (first : Fin size) (bounded : first.val + 0 < size) :
    concatenateTransitions (polynomial := polynomial) (points := points) (owners := owners) (parts := parts) first 0
      bounded =
      OwnerPath.nil (points first) (owners first) := by
  rfl

/-- One actual concatenation step retains its original first-part winding and unchanged following block.

The scalar equality follows the original append and exact endpoint-index
readbacks. It does not prepare, evaluate or replace any part callback.
-/
theorem concatenateTransitions_succ_winding (first : Fin size) (length : Nat)
    (bounded : first.val + (length + 1) < size) :
    let nextBound : first.val + 1 < size :=
      Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le length)) first.val) bounded
    let afterBound : first.val + 1 + length < size :=
      Eq.mpr (congrArg (fun value : Nat => value < size) (Nat.add_right_comm first.val 1 length)) bounded
    chainRaw polynomial (points first) (concatenateTransitions (polynomial := polynomial) (points := points) (owners
      := owners)
      (parts := parts) first (length + 1) bounded).vertices =
      chainRaw polynomial (points first)
        (parts ⟨first.val, Nat.lt_sub_of_add_lt nextBound⟩).vertices +
      chainRaw polynomial (points ⟨first.val + 1, nextBound⟩)
        (concatenateTransitions (polynomial := polynomial) (points := points) (owners := owners) (parts := parts)
          ⟨first.val +
          1, nextBound⟩ length
          afterBound).vertices := by
  change chainRaw polynomial (points first)
    (castFinishIndex (polynomial := polynomial) (points := points) (owners := owners)
      (show (⟨first.val + 1 + length, by omega0⟩ : Fin size) =
          ⟨first.val + (length + 1), bounded⟩ from by
            apply Fin.ext
            change first.val + 1 + length = first.val + (length + 1)
            omega0)
      ((parts ⟨first.val, by omega0⟩).append
        (concatenateTransitions (polynomial := polynomial) (points := points) (owners := owners) (parts := parts)
          ⟨first.val +
          1, by omega0⟩ length (by change first.val + 1 + length < size; omega0)))).vertices = _
  rewrite [castFinishIndex_vertices, RootPathTransport.OwnerPath.append_winding]
  rfl

/-- Pointwise integer-potential differences telescope along the SAME retained path concatenation.

The supplied pointwise certificates concern the actual cached part paths.
Only their scalar windings enter the proof; no path, Owner, observation or
part callback is reconstructed or executed by this readback theorem.
-/
theorem concatenateTransitions_difference (values : Fin size → Int)
    (differences : ∀ index : Fin (size - 1),
      chainRaw polynomial
          (points ⟨index.val, Nat.lt_of_lt_of_le index.isLt (Nat.sub_le _ _)⟩) (parts index).vertices =
        values ⟨index.val, Nat.lt_of_lt_of_le index.isLt (Nat.sub_le _ _)⟩ -
          values ⟨index.val + 1, Nat.add_lt_of_lt_sub index.isLt⟩)
    (first : Fin size) (length : Nat) (bounded : first.val + length < size) :
    chainRaw polynomial (points first) (concatenateTransitions (polynomial := polynomial) (points := points) (owners
      := owners)
      (parts := parts) first length bounded).vertices =
      values first - values ⟨first.val + length, bounded⟩ := by
  induction length generalizing first with
  | zero =>
      change 0 = values first - values first
      omega0
  | succ length following =>
      let index : Fin (size - 1) := ⟨first.val, by have _sourceBound := first.isLt; omega0⟩
      let next : Fin size := ⟨first.val + 1, by have _sourceBound := first.isLt; omega0⟩
      have afterBound : next.val + length < size := by
        change first.val + 1 + length < size
        omega0
      have head := differences index
      have tail := following next afterBound
      have joined := concatenateTransitions_succ_winding (polynomial := polynomial) (points := points) (owners :=
        owners)
        (parts := parts) first length bounded
      have lastEq : (⟨next.val + length, afterBound⟩ : Fin size) =
          ⟨first.val + (length + 1), bounded⟩ := by
        apply Fin.ext
        change first.val + 1 + length = first.val + (length + 1)
        omega0
      have final := congrArg values lastEq
      change chainRaw polynomial (points first) (parts index).vertices = values first - values next at head
      change chainRaw polynomial (points first)
          (concatenateTransitions (polynomial := polynomial) (points := points) (owners := owners) (parts := parts)
            first
            (length + 1) bounded).vertices =
        chainRaw polynomial (points first) (parts index).vertices +
          chainRaw polynomial (points next)
            (concatenateTransitions (polynomial := polynomial) (points := points) (owners := owners) (parts :=
              parts) next
              length afterBound).vertices at joined
      clear differences
      omega0

end Transitions

end Purelib.Riemann.Paths.OwnerTracePath.OwnerPath

end
