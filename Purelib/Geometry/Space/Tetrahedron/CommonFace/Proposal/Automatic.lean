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

/-- Find the earliest unused vertex index in `last` matching `target`. -/
@[expose] public def findUnusedMatch (target : Vector3 Rational) (last : Fin 4 → Vector3 Rational)
    (used : Fin 4 → Bool) : Option (Fin 4) :=
  if !used 0 && decide (target = last 0) then some 0
  else if !used 1 && decide (target = last 1) then some 1
  else if !used 2 && decide (target = last 2) then some 2
  else if !used 3 && decide (target = last 3) then some 3
  else none

/-- Extend a partial vertex matching at slot `index` using at most one transposition. -/
@[expose] public def matchSlot (first last : Fin 4 → Vector3 Rational) (index : Fin 4)
    (state : Bijection 4 4 × (Fin 4 → Bool) × Nat) : Bijection 4 4 × (Fin 4 → Bool) × Nat :=
  let (ord, used, matched) := state
  match findUnusedMatch (first index) last used with
  | none => state
  | some target =>
      let current := ord.forward index
      let nextOrd :=
        if decide (current = target) then ord
        else (transposition current target).comp ord
      let nextUsed (j : Fin 4) : Bool := if decide (j = target) then true else used j
      (nextOrd, nextUsed, matched + 1)

/-- Retain an order maximizing exact vertex matches without enumerating all 24 permutations. -/
@[expose] public def bestOrder (first last : Fin 4 → Vector3 Rational) : Bijection 4 4 × Nat :=
  let s0 := (Bijection.identity 4, (fun _ : Fin 4 => false), 0)
  let s1 := matchSlot first last 0 s0
  let s2 := matchSlot first last 1 s1
  let s3 := matchSlot first last 2 s2
  let s4 := matchSlot first last 3 s3
  (s4.1, s4.2.2)

/-- Compute the minimum and maximum of four rationals without re-evaluating winners. -/
@[expose] public def minMax4 (a b c d : Rational) : Rational × Rational :=
  let (lo1, hi1) := if decide (a ≤ b) then (a, b) else (b, a)
  let (lo2, hi2) := if decide (c ≤ d) then (c, d) else (d, c)
  (if decide (lo1 ≤ lo2) then lo1 else lo2, if decide (hi1 ≤ hi2) then hi2 else hi1)

/-- Return a separating support plane for either orientation of a single normal direction. -/
@[expose] public def acceptedPlaneFromValues (normal : Vector3 Rational)
    (d0 d1 d2 d3 e0 e1 e2 e3 : Rational) : Option (Plane3 Rational) :=
  let (minD, maxD) := minMax4 d0 d1 d2 d3
  let (minE, maxE) := minMax4 e0 e1 e2 e3
  if decide (maxD ≤ minE) then some ⟨normal, -((maxD + minE) / 2)⟩
  else if decide (maxE ≤ minD) then some ⟨normal.neg, (minD + maxE) / 2⟩
  else none

/-- Return a separating support plane for either orientation of a candidate normal vector. -/
@[expose] public def acceptedPlaneForNormal (first last : Fin 4 → Vector3 Rational)
    (normal : Vector3 Rational) : Option (Plane3 Rational) :=
  if decide (normal = Vector3.zero) then none
  else
    acceptedPlaneFromValues normal
      (normal.dot (first 0)) (normal.dot (first 1)) (normal.dot (first 2)) (normal.dot (first 3))
      (normal.dot (last 0)) (normal.dot (last 1)) (normal.dot (last 2)) (normal.dot (last 3))

/-- Add an optional plane into a running summed separating plane. -/
@[expose] public def addPlaneOpt (acc : Option (Plane3 Rational)) (next : Option (Plane3 Rational)) :
    Option (Plane3 Rational) :=
  match acc, next with
  | none, p => p
  | some p, none => some p
  | some p, some q => some ⟨p.normal.add q.normal, p.constant + q.constant⟩

/-- Sum separating support planes along the three coordinate axes without dot products. -/
@[expose] public def coordinatePlaneSum (first last : Fin 4 → Vector3 Rational) :
    Option (Plane3 Rational) :=
  let f0 := first 0; let f1 := first 1; let f2 := first 2; let f3 := first 3
  let l0 := last 0; let l1 := last 1; let l2 := last 2; let l3 := last 3
  let p0 := acceptedPlaneFromValues ⟨1, 0, 0⟩ f0.t f1.t f2.t f3.t l0.t l1.t l2.t l3.t
  let p1 := addPlaneOpt p0 (acceptedPlaneFromValues ⟨0, 1, 0⟩ f0.r f1.r f2.r f3.r l0.r l1.r l2.r l3.r)
  addPlaneOpt p1 (acceptedPlaneFromValues ⟨0, 0, 1⟩ f0.s f1.s f2.s f3.s l0.s l1.s l2.s l3.s)

/-- Decide whether one separating plane strictly separates every unshared matched vertex pair. -/
@[expose] public def planeSeparatesUnshared (first last : Fin 4 → Vector3 Rational)
    (order : Bijection 4 4) (shared : Fin 4 → Bool) (plane : Plane3 Rational) : Bool :=
  let checkSlot (slot : Fin 4) : Bool :=
    if shared slot then true
    else
      decide (plane.normal.dot (first slot) + plane.constant < 0) &&
      decide (0 < plane.normal.dot (last (order.forward slot)) + plane.constant)
  checkSlot 0 && checkSlot 1 && checkSlot 2 && checkSlot 3

/-- Accumulate separating planes from candidate normals, stopping as soon as all unshared vertices separate. -/
@[expose] public def searchNormals (first last : Fin 4 → Vector3 Rational)
    (order : Bijection 4 4) (shared : Fin 4 → Bool)
    (acc : Option (Plane3 Rational)) : List (Vector3 Rational) → Option (Plane3 Rational) × Bool
  | [] => (acc, false)
  | normal :: rest =>
      match acceptedPlaneForNormal first last normal with
      | none => searchNormals first last order shared acc rest
      | some plane =>
          let next := match acc with
            | none => plane
            | some current => ⟨current.normal.add plane.normal, current.constant + plane.constant⟩
          if planeSeparatesUnshared first last order shared next then (some next, true)
          else searchNormals first last order shared (some next) rest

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

Try the coordinate directions, then the face normals, and finally crossed edge
directions, returning a single summed plane as soon as all unshared vertices
are strictly separated. The original verifier checks the submitted proposal and
retains any unmet vertex condition.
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
      let coordAcc := coordinatePlaneSum left right
      match coordAcc with
      | some plane =>
          if planeSeparatesUnshared left right order shared plane then [plane]
          else
            let (faceAcc, faceDone) := searchNormals left right order shared coordAcc
              (Separation.faceNormals left right)
            if faceDone then
              match faceAcc with | some p => [p] | none => []
            else
              let lastEdges := Separation.edgeDirections right
              let crossedNormals := (Separation.edgeDirections left).flatMap fun l => lastEdges.map l.cross
              match (searchNormals left right order shared faceAcc crossedNormals).1 with
              | some p => [p]
              | none => []
      | none =>
          let (faceAcc, faceDone) := searchNormals left right order shared none
            (Separation.faceNormals left right)
          if faceDone then
            match faceAcc with | some p => [p] | none => []
          else
            let lastEdges := Separation.edgeDirections right
            let crossedNormals := (Separation.edgeDirections left).flatMap fun l => lastEdges.map l.cross
            match (searchNormals left right order shared faceAcc crossedNormals).1 with
            | some p => [p]
            | none => []
  ⟨order, shared, planes.length, fun index => planes[index.val]'index.isLt⟩

/-- The actual automatic order uses the exact original equality test at each proposed shared vertex. -/
public theorem automatic_shared (first last : Fin 4 → Vector3 Rational) (index : Fin 4) :
    (automatic first last).shared index =
      decide (first index = last ((automatic first last).order.forward index)) := by
  dsimp only [automatic, samePosition]
  rw [Purelib.Data.Vector.Basic.vectorOfFn_apply, Purelib.Data.Vector.Basic.vectorOfFn_apply]
  rfl

end Purelib.Geometry.Space.Tetrahedron.CommonFace.Proposal
