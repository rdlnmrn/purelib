module

public import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.List.Rat.Linear
import Purelib.Data.List.Flatten
import Purelib.Data.List.Membership
import Purelib.Tactic.Ring

/-! # Directed interval flux

The list contains the original directed occurrences, including repetitions and
zero-length intervals. Endpoint divergence and crossing counts are computed by
finite folds; the boundary law below is conditional on the stated divergence.
-/

public section

namespace Purelib.Geometry.Polygons.SignedArea.IntervalFlux

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.List
open Purelib.Data.List.Rat

/-- The signed source-minus-target multiplicity at one endpoint. -/
@[expose] def divergence (edges : List (Rational × Rational)) (x : Rational) : Rational :=
  (edges.map (fun edge => (if edge.1 = x then 1 else 0) -
    (if edge.2 = x then 1 else 0))).sum

/-- Signed crossings at a cut, with an occurrence counted forward on `[start, finish)`.

A reversed occurrence contributes minus one on `[finish, start)`, while a
zero-length occurrence contributes zero. -/
@[expose] def crossings (edges : List (Rational × Rational)) (cut : Rational) : Rational :=
  (edges.map (fun edge => (if edge.1 ≤ cut then 1 else 0) -
    (if edge.2 ≤ cut then 1 else 0))).sum

/-- The sum of signed endpoint displacements in the original occurrence order. -/
@[expose] def displacement (edges : List (Rational × Rational)) : Rational :=
  (edges.map (fun edge => edge.2 - edge.1)).sum

/-- A test of the endpoint divergence at the interval boundaries and all actual endpoints. -/
@[expose] def Boundary (edges : List (Rational × Rational)) (a b : Rational) : Prop :=
  divergence edges a = 1 ∧ divergence edges b = -1 ∧
    ∀ edge ∈ edges, ∀ x, (x = edge.1 ∨ x = edge.2) → x ≠ a → x ≠ b →
      divergence edges x = 0

-- Decide membership of original rational endpoints by their canonical equality.
@[instance_reducible] private def endpointMembership (endpoint : Rational) (values : List Rational) :
    Decidable (endpoint ∈ values) := Purelib.Data.List.Membership.decideEq endpoint values

attribute [local instance 1002] endpointMembership

/-- Retain the last occurrence of each distinct original endpoint. -/
private def support : List Rational → List Rational
  | [] => []
  | x :: xs => if x ∈ xs then support xs else x :: support xs

private theorem mem_support (x : Rational) : ∀ xs : List Rational, x ∈ support xs ↔ x ∈ xs
  | [] => by
    constructor <;> intro impossible <;> nomatch impossible
  | y :: ys => by
    rw [support]
    split
    · rename_i h
      constructor
      · intro member
        exact List.Mem.tail y ((mem_support x ys).mp member)
      · intro member
        cases member with
        | head => exact (mem_support x ys).mpr h
        | tail _ member => exact (mem_support x ys).mpr member
    · constructor
      · intro member
        cases member with
        | head => exact List.Mem.head ys
        | tail _ member => exact List.Mem.tail y ((mem_support x ys).mp member)
      · intro member
        cases member with
        | head => exact List.Mem.head _
        | tail _ member => exact List.Mem.tail y ((mem_support x ys).mpr member)

private theorem support_nodup (xs : List Rational) : (support xs).Nodup := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    by_cases h : x ∈ xs
    · simpa only [support, ite_eq_left h] using ih
    · rw [support, ite_eq_right h]
      apply List.pairwise_cons.mpr
      constructor
      · intro y hy equal
        subst y
        exact h ((mem_support x xs).mp hy)
      · exact ih

private theorem indicator_sum (points : List Rational) (nodup : points.Nodup)
    (target : Rational) (f : Rational → Rational) (member : target ∈ points) :
    (points.map (fun x => if x = target then f x else 0)).sum = f target := by
  induction points with
  | nil => nomatch member
  | cons x xs ih =>
    have tailNodup := (List.pairwise_cons.mp nodup).2
    have distinct := (List.pairwise_cons.mp nodup).1
    cases member with
    | head =>
      have zero : (xs.map (fun x => if x = target then f x else 0)).sum = 0 := by
        calc
          _ = (xs.map (fun _ => (0 : Rational))).sum := by
            apply Linear.sum_congr
            intro y hy
            have ne : y ≠ target := by
              intro same
              subst y
              exact distinct target hy rfl
            rw [ite_eq_right ne]
          _ = 0 := Linear.sum_zero xs
      change (if target = target then f target else 0) +
        (xs.map (fun y => if y = target then f y else 0)).sum = f target
      rw [ite_eq_left rfl, zero]
      ring1
    | tail _ member =>
      have ne : x ≠ target := by
        intro same
        subst x
        exact distinct target member rfl
      change (if x = target then f x else 0) +
        (xs.map (fun y => if y = target then f y else 0)).sum = f target
      rw [ite_eq_right ne, ih tailNodup member]
      ring1

private theorem sum_sub {α : Type} (f g : α → Rational) (xs : List α) :
    (xs.map (fun x => f x - g x)).sum = (xs.map f).sum - (xs.map g).sum := by
  induction xs with
  | nil => change (0 : Rational) = 0 - 0; ring1
  | cons x xs ih =>
    change (f x - g x) + (xs.map (fun x => f x - g x)).sum =
      (f x + (xs.map f).sum) - (g x + (xs.map g).sum)
    rw [ih]
    ring1

private theorem weighted (edges : List (Rational × Rational)) (points : List Rational)
    (nodup : points.Nodup)
    (cover : ∀ edge ∈ edges, edge.1 ∈ points ∧ edge.2 ∈ points)
    (f : Rational → Rational) :
    (edges.map (fun edge => f edge.1 - f edge.2)).sum =
      (points.map (fun x => divergence edges x * f x)).sum := by
  let term (edge : Rational × Rational) (x : Rational) : Rational :=
    ((if edge.1 = x then 1 else 0) - (if edge.2 = x then 1 else 0)) * f x
  have row (edge : Rational × Rational) (member : edge ∈ edges) :
      (points.map (term edge)).sum = f edge.1 - f edge.2 := by
    have equal : ∀ x ∈ points, term edge x =
        (if x = edge.1 then f x else 0) - (if x = edge.2 then f x else 0) := by
      intro x _
      by_cases hs : edge.1 = x
      · by_cases ht : edge.2 = x
        · dsimp only [term]
          rw [ite_eq_left hs, ite_eq_left hs.symm, ite_eq_left ht, ite_eq_left ht.symm]
          ring1
        · dsimp only [term]
          rw [ite_eq_left hs, ite_eq_left hs.symm, ite_eq_right ht, ite_eq_right (Ne.symm ht)]
          ring1
      · by_cases ht : edge.2 = x
        · dsimp only [term]
          rw [ite_eq_right hs, ite_eq_right (Ne.symm hs), ite_eq_left ht, ite_eq_left ht.symm]
          ring1
        · dsimp only [term]
          rw [ite_eq_right hs, ite_eq_right (Ne.symm hs), ite_eq_right ht, ite_eq_right (Ne.symm ht)]
          ring1
    rw [Linear.sum_congr _ _ points equal, sum_sub,
      indicator_sum points nodup edge.1 f (cover edge member).1,
      indicator_sum points nodup edge.2 f (cover edge member).2]
  calc
    _ = (edges.map (fun edge => (points.map (term edge)).sum)).sum := by
      apply Linear.sum_congr
      intro edge member
      exact (row edge member).symm
    _ = (points.map (fun x => (edges.map (fun edge => term edge x)).sum)).sum :=
      (Linear.sum_swap term edges points).symm
    _ = _ := by
      apply Linear.sum_congr
      intro x _
      exact Linear.sum_mul_right _ _ edges

/-- Endpoint divergence determines the sum of every scalar endpoint coboundary.

Only the actual endpoint values are inspected, with the two boundary values
included in the finite support. Repetitions and reversed occurrences remain in
the original edge fold. -/
theorem boundary_coboundary (edges : List (Rational × Rational)) (a b : Rational)
    (different : a ≠ b) (boundary : Boundary edges a b) (f : Rational → Rational) :
    (edges.map (fun edge => f edge.1 - f edge.2)).sum = f a - f b := by
  let raw := a :: b :: edges.flatMap (fun edge => [edge.1, edge.2])
  let points := support raw
  have nodup : points.Nodup := support_nodup raw
  have a_mem : a ∈ points := (mem_support a raw).mpr (List.Mem.head _)
  have b_mem : b ∈ points := (mem_support b raw).mpr (List.Mem.tail _ (List.Mem.head _))
  have cover : ∀ edge ∈ edges, edge.1 ∈ points ∧ edge.2 ∈ points := by
    intro edge member
    constructor
    · apply (mem_support _ raw).mpr
      apply List.Mem.tail a
      apply List.Mem.tail b
      exact Flatten.mem_flatMap.mpr ⟨edge, member, List.Mem.head _⟩
    · apply (mem_support _ raw).mpr
      apply List.Mem.tail a
      apply List.Mem.tail b
      exact Flatten.mem_flatMap.mpr ⟨edge, member, List.Mem.tail _ (List.Mem.head _)⟩
  have zero : ∀ x ∈ points, x ≠ a → x ≠ b → divergence edges x = 0 := by
    intro x member notA notB
    have original := (mem_support x raw).mp member
    change x ∈ a :: b :: edges.flatMap (fun edge => [edge.1, edge.2]) at original
    cases original with
    | head => exact False.elim (notA rfl)
    | tail _ original =>
      cases original with
      | head => exact False.elim (notB rfl)
      | tail _ original =>
        obtain ⟨edge, edgeMember, endpoint⟩ := Flatten.mem_flatMap.mp original
        cases endpoint with
        | head => exact boundary.2.2 edge edgeMember edge.1 (Or.inl rfl) notA notB
        | tail _ endpoint =>
          cases endpoint with
          | head => exact boundary.2.2 edge edgeMember edge.2 (Or.inr rfl) notA notB
          | tail _ impossible => nomatch impossible
  have pointwise : ∀ x ∈ points, divergence edges x * f x =
      (if x = a then f x else 0) - (if x = b then f x else 0) := by
    intro x member
    by_cases ha : x = a
    · subst x
      rw [boundary.1, ite_eq_left rfl, ite_eq_right different]
      ring1
    · by_cases hb : x = b
      · subst x
        rw [boundary.2.1, ite_eq_right (Ne.symm different), ite_eq_left rfl]
        ring1
      · rw [zero x member ha hb, ite_eq_right ha, ite_eq_right hb]
        ring1
  calc
    _ = (points.map (fun x => divergence edges x * f x)).sum := weighted edges points nodup cover f
    _ = (points.map (fun x => (if x = a then f x else 0) -
          (if x = b then f x else 0))).sum :=
      Linear.sum_congr _ _ points pointwise
    _ = f a - f b := by
      rw [sum_sub, indicator_sum points nodup a f a_mem, indicator_sum points nodup b f b_mem]

/-- Endpoint-supported divergence evaluates every scalar endpoint coboundary.

All occurrences remain in the input list. The interior hypothesis concerns only
actual endpoint values, and endpoint bounds identify the remaining support. -/
theorem coboundary_eq_endpoint_divergence
    (edges : List (Rational × Rational)) (a b : Rational)
    (different : a ≠ b)
    (bounds : ∀ edge ∈ edges, a ≤ edge.1 ∧ edge.1 ≤ b ∧ a ≤ edge.2 ∧ edge.2 ≤ b)
    (interior : ∀ edge ∈ edges, ∀ x, (x = edge.1 ∨ x = edge.2) →
      a < x → x < b → divergence edges x = 0) (f : Rational → Rational) :
    (edges.map (fun edge => f edge.1 - f edge.2)).sum =
      divergence edges a * f a + divergence edges b * f b := by
  let raw := a :: b :: edges.flatMap (fun edge => [edge.1, edge.2])
  let points := support raw
  have nodup : points.Nodup := support_nodup raw
  have a_mem : a ∈ points := (mem_support a raw).mpr (List.Mem.head _)
  have b_mem : b ∈ points := (mem_support b raw).mpr (List.Mem.tail _ (List.Mem.head _))
  have cover : ∀ edge ∈ edges, edge.1 ∈ points ∧ edge.2 ∈ points := by
    intro edge member
    constructor
    · apply (mem_support _ raw).mpr
      apply List.Mem.tail a
      apply List.Mem.tail b
      exact Flatten.mem_flatMap.mpr ⟨edge, member, List.Mem.head _⟩
    · apply (mem_support _ raw).mpr
      apply List.Mem.tail a
      apply List.Mem.tail b
      exact Flatten.mem_flatMap.mpr ⟨edge, member, List.Mem.tail _ (List.Mem.head _)⟩
  have zero : ∀ x ∈ points, x ≠ a → x ≠ b → divergence edges x = 0 := by
    intro x member notA notB
    have original := (mem_support x raw).mp member
    change x ∈ a :: b :: edges.flatMap (fun edge => [edge.1, edge.2]) at original
    cases original with
    | head => exact False.elim (notA rfl)
    | tail _ original =>
      cases original with
      | head => exact False.elim (notB rfl)
      | tail _ original =>
        obtain ⟨edge, edgeMember, endpoint⟩ := Flatten.mem_flatMap.mp original
        have inBounds := bounds edge edgeMember
        cases endpoint with
        | head =>
          exact interior edge edgeMember edge.1 (Or.inl rfl)
            (lt_of_le_of_ne inBounds.1 (Ne.symm notA))
            (lt_of_le_of_ne inBounds.2.1 notB)
        | tail _ endpoint =>
          cases endpoint with
          | head =>
            exact interior edge edgeMember edge.2 (Or.inr rfl)
              (lt_of_le_of_ne inBounds.2.2.1 (Ne.symm notA))
              (lt_of_le_of_ne inBounds.2.2.2 notB)
          | tail _ impossible => nomatch impossible
  have pointwise : ∀ x ∈ points, divergence edges x * f x =
      (if x = a then divergence edges x * f x else 0) +
      (if x = b then divergence edges x * f x else 0) := by
    intro x member
    by_cases ha : x = a
    · subst x
      rw [ite_eq_left rfl, ite_eq_right different]
      ring1
    · by_cases hb : x = b
      · subst x
        rw [ite_eq_right (Ne.symm different), ite_eq_left rfl]
        ring1
      · rw [zero x member ha hb, ite_eq_right ha, ite_eq_right hb]
        ring1
  calc
    _ = (points.map (fun x => divergence edges x * f x)).sum := weighted edges points nodup cover f
    _ = (points.map (fun x => (if x = a then divergence edges x * f x else 0) +
          (if x = b then divergence edges x * f x else 0))).sum :=
      Linear.sum_congr _ _ points pointwise
    _ = divergence edges a * f a + divergence edges b * f b := by
      rw [Linear.sum_add, indicator_sum points nodup a _ a_mem,
        indicator_sum points nodup b _ b_mem]

/-- The endpoint divergences equal the actual signed crossing and its negation.

The bounds and vanishing hypothesis refer to actual endpoints of the original
ordered list. No geometric crossing count is assumed. -/
theorem endpoint_divergence_eq_crossings
    (edges : List (Rational × Rational)) (a b cut : Rational)
    (lower : a < cut) (upper : cut < b)
    (bounds : ∀ edge ∈ edges, a ≤ edge.1 ∧ edge.1 ≤ b ∧ a ≤ edge.2 ∧ edge.2 ≤ b)
    (interior : ∀ edge ∈ edges, ∀ x, (x = edge.1 ∨ x = edge.2) →
      a < x → x < b → divergence edges x = 0) :
    divergence edges a = crossings edges cut ∧
      divergence edges b = -(crossings edges cut) := by
  have different : a ≠ b := by
    intro same
    subst b
    exact upper.2 lower.1
  have cutResult := coboundary_eq_endpoint_divergence edges a b different bounds interior
    (fun x => if x ≤ cut then 1 else 0)
  change crossings edges cut = _ at cutResult
  rw [ite_eq_left lower.1, ite_eq_right upper.2] at cutResult
  have total := coboundary_eq_endpoint_divergence edges a b different bounds interior (fun _ => 1)
  have sumZero : ((edges.map (fun _ => (0 : Rational))).sum) = 0 := Linear.sum_zero edges
  change (edges.map (fun _ => (1 : Rational) - 1)).sum = _ at total
  have sumSame : (edges.map (fun _ => (1 : Rational) - 1)).sum = 0 := by
    calc
      _ = (edges.map (fun _ => (0 : Rational))).sum := by
        apply Linear.sum_congr
        intro _ _
        ring1
      _ = 0 := sumZero
  rw [sumSame] at total
  have first : crossings edges cut = divergence edges a := by
    calc
      crossings edges cut = divergence edges a * 1 + divergence edges b * 0 := cutResult
      _ = divergence edges a := by ring1
  constructor
  · exact first.symm
  · rw [first]
    calc
      divergence edges b = divergence edges b - 0 := by ring1
      _ = divergence edges b - (divergence edges a * 1 + divergence edges b * 1) :=
        congrArg (fun t : Rational => divergence edges b - t) total
      _ = -(divergence edges a) := by ring1

/-- A unit cut crossing constructs the forward endpoint boundary law. -/
theorem boundary_of_crossings_one
    (edges : List (Rational × Rational)) (a b cut : Rational)
    (lower : a < cut) (upper : cut < b)
    (bounds : ∀ edge ∈ edges, a ≤ edge.1 ∧ edge.1 ≤ b ∧ a ≤ edge.2 ∧ edge.2 ≤ b)
    (interior : ∀ edge ∈ edges, ∀ x, (x = edge.1 ∨ x = edge.2) →
      a < x → x < b → divergence edges x = 0)
    (crossing : crossings edges cut = 1) : Boundary edges a b := by
  obtain ⟨first, second⟩ := endpoint_divergence_eq_crossings edges a b cut lower upper bounds interior
  constructor
  · rw [first, crossing]
  constructor
  · rw [second, crossing]
  intro edge member x endpoint notA notB
  have h := bounds edge member
  cases endpoint with
  | inl equal =>
    subst x
    exact interior edge member _ (Or.inl rfl)
      (lt_of_le_of_ne h.1 (Ne.symm notA)) (lt_of_le_of_ne h.2.1 notB)
  | inr equal =>
    subst x
    exact interior edge member _ (Or.inr rfl)
      (lt_of_le_of_ne h.2.2.1 (Ne.symm notA)) (lt_of_le_of_ne h.2.2.2 notB)

/-- A minus-one cut crossing constructs the reversed endpoint boundary law. -/
theorem boundary_of_crossings_neg_one
    (edges : List (Rational × Rational)) (a b cut : Rational)
    (lower : a < cut) (upper : cut < b)
    (bounds : ∀ edge ∈ edges, a ≤ edge.1 ∧ edge.1 ≤ b ∧ a ≤ edge.2 ∧ edge.2 ≤ b)
    (interior : ∀ edge ∈ edges, ∀ x, (x = edge.1 ∨ x = edge.2) →
      a < x → x < b → divergence edges x = 0)
    (crossing : crossings edges cut = -1) : Boundary edges b a := by
  obtain ⟨first, second⟩ := endpoint_divergence_eq_crossings edges a b cut lower upper bounds interior
  constructor
  · rw [second, crossing]
    ring1
  constructor
  · rw [first, crossing]
  intro edge member x endpoint notB notA
  have h := bounds edge member
  cases endpoint with
  | inl equal =>
    subst x
    exact interior edge member _ (Or.inl rfl)
      (lt_of_le_of_ne h.1 (Ne.symm notA)) (lt_of_le_of_ne h.2.1 notB)
  | inr equal =>
    subst x
    exact interior edge member _ (Or.inr rfl)
      (lt_of_le_of_ne h.2.2.1 (Ne.symm notA)) (lt_of_le_of_ne h.2.2.2 notB)

/-- Interior cuts have signed crossing count one under the endpoint divergence law. -/
theorem crossings_eq_one (edges : List (Rational × Rational)) (a b cut : Rational)
    (lower : a < cut) (upper : cut < b) (boundary : Boundary edges a b) :
    crossings edges cut = 1 := by
  have different : a ≠ b := by
    intro same
    subst b
    exact upper.2 lower.1
  have result := boundary_coboundary edges a b different boundary
    (fun x => if x ≤ cut then 1 else 0)
  change crossings edges cut = _ at result
  rw [ite_eq_left lower.1, ite_eq_right upper.2] at result
  calc
    crossings edges cut = 1 - 0 := result
    _ = 1 := by ring1

/-- The actual signed displacement fold equals the interval length. -/
theorem displacement_eq (edges : List (Rational × Rational)) (a b : Rational)
    (different : a ≠ b) (boundary : Boundary edges a b) :
    displacement edges = b - a := by
  have result := boundary_coboundary edges a b different boundary (fun x => -x)
  have equal : ∀ edge ∈ edges, -edge.1 - -edge.2 = edge.2 - edge.1 := by
    intro edge _
    ring1
  rw [Linear.sum_congr _ _ edges equal] at result
  change displacement edges = _ at result
  calc
    displacement edges = -a - -b := result
    _ = b - a := by ring1

/-- Reversing the boundary divergence makes every interior cut have count minus one. -/
theorem crossings_eq_neg_one (edges : List (Rational × Rational)) (a b cut : Rational)
    (lower : a < cut) (upper : cut < b) (boundary : Boundary edges b a) :
    crossings edges cut = -1 := by
  have different : b ≠ a := by
    intro same
    subst b
    exact upper.2 lower.1
  have result := boundary_coboundary edges b a different boundary
    (fun x => if x ≤ cut then 1 else 0)
  change crossings edges cut = _ at result
  rw [ite_eq_right upper.2, ite_eq_left lower.1] at result
  calc
    crossings edges cut = 0 - 1 := result
    _ = -1 := by ring1

/-- Reversing the boundary divergence reverses the signed displacement. -/
theorem displacement_eq_reverse (edges : List (Rational × Rational)) (a b : Rational)
    (different : a ≠ b) (boundary : Boundary edges b a) :
    displacement edges = a - b :=
  displacement_eq edges b a (Ne.symm different) boundary

end Purelib.Geometry.Polygons.SignedArea.IntervalFlux

end
