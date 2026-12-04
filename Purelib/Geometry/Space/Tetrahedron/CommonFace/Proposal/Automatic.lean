module

public import Purelib.Geometry.Space.Tetrahedron.CommonFace.Proposal
public import Purelib.Geometry.Space.Tetrahedron.SeparatingPlane.Search
public import Purelib.Data.Fin.Bijection.Transposition
public import Purelib.Data.Vector.Basic

/-! # Bounded common-face proposals from original tetrahedron vertices -/

namespace Purelib.Geometry.Space.Tetrahedron.CommonFace.Proposal

open Purelib.Data.Fin (Bijection)
open Purelib.Data.Fin.Bijection.Transposition (transposition)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector.Basic (vectorOfFn)
open Purelib.Geometry.Space.Metric (Plane3)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3

/-- Enumerate the orders by selecting each target from the remaining suffix of original vertices. -/
@[expose] public def orders : List (Bijection 4 4) :=
  (List.ofFn (fun index : Fin 4 => index)).flatMap fun first =>
    (List.ofFn (fun index : Fin 3 => index.succ)).flatMap fun second =>
      (List.ofFn (fun index : Fin 2 => index.succ.succ)).map fun third =>
        (transposition 0 first).comp ((transposition 1 second).comp (transposition 2 third))

/-- Determine whether the two vertices matched by an actual order have equal positions. -/
@[expose] public def samePosition (first last : Fin 4 → Vector3 Rational)
    (order : Bijection 4 4) (index : Fin 4) : Bool :=
  decide (first index = last (order.forward index))

/-- Count the exact matches for a displayed order. -/
@[expose] public def matchCount (first last : Fin 4 → Vector3 Rational) (order : Bijection 4 4) : Nat :=
  (List.ofFn (samePosition first last order)).count true

/-- Retain the earliest order attaining the largest number of found exact matches. -/
@[expose] public def bestOrder (first last : Fin 4 → Vector3 Rational) : Bijection 4 4 × Nat :=
  let score := matchCount first last
  let identity := Bijection.identity 4
  let initial := score identity
  if initial = 4 then
    (identity, initial)
  else
    orders.foldl (fun best candidate =>
      let matched := score candidate
      if best.2 < matched then (candidate, matched) else best)
      (identity, initial)

/-- Build a proposal with the displayed order, computing shared labels by exact position comparison. -/
private def ofPlanes (first last : Fin 4 → Vector3 Rational) (order : Bijection 4 4)
    (planes : List (Plane3 Rational)) : Proposal first last :=
  ⟨order, samePosition first last order, planes.length, fun index => planes[index.val]'index.isLt⟩

/-- Build an original common-face proposal using the supplied retained candidate checks.

The complete candidate attempts remain available to the caller. The
submitted subset contains only planes accepted on both vertex families.
-/
public def ofCandidates {first last : Fin 4 → Vector3 Rational}
    (attempt : List (Separation.Candidate first last)) : Proposal first last :=
  ofPlanes first last (bestOrder first last).1 (Separation.acceptedPlanes attempt)

/-- Propose an empty face using a displayed strictly separating plane.

The original verifier still checks both original vertex families and all
strict separation obligations against the supplied plane.
-/
public def separatedBy {first last : Fin 4 → Vector3 Rational} (plane : Plane3 Rational) : Proposal first last :=
  ⟨Bijection.identity 4, fun _ => false, 1, fun _ => plane⟩

/-- Decide whether the retained checked planes pay all original vertex obligations. -/
@[expose] public def completes {first last : Fin 4 → Vector3 Rational}
    (order : Bijection 4 4) (shared : Fin 4 → Bool) (planes : List (Separation first last)) : Bool :=
  let bank := fun i : Fin planes.length => planes[i.val]'i.isLt
  match CommonFace.check order shared bank with
  | .valid _ => true
  | .invalid _ _ => false

/-- Recheck the sum of the retained half-space witnesses as a single supporting plane.

All existing planes have the same weak orientation on both original
vertex families. In a complete bank a strict summand at an unshared
vertex remains strict in the sum. Recheck the result and its vertex
obligations before selecting it.
-/
@[expose] public def completePlane? {first last : Fin 4 → Vector3 Rational}
    (order : Bijection 4 4) (shared : Fin 4 → Bool) (planes : List (Separation first last)) :
    Option (Plane3 Rational) :=
  match planes with
  | [] => none
  | [only] => if completes order shared [only] then some only.plane else none
  | head :: remaining =>
    let combined := remaining.foldl (fun (current : Plane3 Rational) next =>
      ⟨current.normal.add next.plane.normal, current.constant + next.plane.constant⟩) head.plane
    match Separation.check first last combined with
    | .certified checked _ => if completes order shared [checked] then some combined else none
    | .firstVertex _ _ | .lastVertex _ _ => none

/-- Propose a common face by finite exact matching and separating-plane search.

Try the coordinate directions, then the face normals, and reuse each
checked bank to test the original vertex obligations. The full candidate
scan remains the fallback. The original verifier checks the submitted
proposal and retains any unmet vertex condition.
-/
@[expose] public def automatic (first last : Fin 4 → Vector3 Rational) : Proposal first last :=
  let firstBank := vectorOfFn first
  let lastBank := vectorOfFn last
  let left := firstBank.get
  let right := lastBank.get
  let selected := bestOrder left right
  let order := selected.1
  let shared := samePosition left right order
  let planes :=
    if selected.2 = 4 then []
    else
      let axes := Separation.acceptedSeparations (Separation.inspectCoordinateCandidates left right)
      match completePlane? order shared axes with
      | some plane => [plane]
      | none =>
        let faces := axes ++ Separation.acceptedSeparations (Separation.inspectFaceCandidates left right)
        match completePlane? order shared faces with
        | some plane => [plane]
        | none => Separation.acceptedPlanes (Separation.inspectCandidates left right)
  ⟨order, shared, planes.length, fun index => planes[index.val]'index.isLt⟩

/-- The actual automatic order uses the exact original equality test at each proposed shared vertex. -/
public theorem automatic_shared (first last : Fin 4 → Vector3 Rational) (index : Fin 4) :
    (automatic first last).shared index =
      decide (first index = last ((automatic first last).order.forward index)) := by
  dsimp only [automatic, samePosition]
  rw [Purelib.Data.Vector.Basic.vectorOfFn_apply, Purelib.Data.Vector.Basic.vectorOfFn_apply]
  rfl

end Purelib.Geometry.Space.Tetrahedron.CommonFace.Proposal
