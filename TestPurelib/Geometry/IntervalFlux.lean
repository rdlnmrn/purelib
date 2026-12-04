module

import Purelib.Geometry.Polygons.SignedArea.IntervalFlux
import Purelib.Tactic.Ring

/-! # Directed interval flux with repeated occurrences -/

namespace TestPurelib.Geometry.IntervalFlux

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Polygons.SignedArea.IntervalFlux

/-- The first directed edge is repeated, then canceled once; the last is degenerate. -/
private def edges : List (Rational × Rational) := [(0, 1), (0, 1), (1, 0), (1, 2), (1, 1)]

private theorem boundary : Boundary edges 0 2 := by
  constructor
  · decide
  constructor
  · decide
  intro _ _ x _ notZero notTwo
  have zero : (0 : Rational) ≠ x := Ne.symm notZero
  have two : (2 : Rational) ≠ x := Ne.symm notTwo
  simp only [divergence, edges, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    ite_eq_right zero, ite_eq_right two]
  ring1

/-- Every interior cut has the unit signed count for these actual occurrences. -/
private theorem all_cuts (cut : Rational) (lower : 0 < cut) (upper : cut < 2) :
    crossings edges cut = 1 :=
  crossings_eq_one edges 0 2 cut lower upper boundary

/-- The actual displacement fold retains its zero-length and reversed entries. -/
private theorem actual_displacement : displacement edges = 2 := by
  have result := displacement_eq edges 0 2 (by decide) boundary
  exact result

/-- The half-open convention counts a cut at the shared interior endpoint. -/
private theorem shared_endpoint : crossings edges 1 = 1 := by decide

/-- All endpoints of the repeated forward list lie in the closed interval. -/
private theorem bounds : ∀ edge ∈ edges,
    (0 : Rational) ≤ edge.1 ∧ edge.1 ≤ 2 ∧ 0 ≤ edge.2 ∧ edge.2 ≤ 2 := by
  intro edge member
  change edge ∈ [(0, 1), (0, 1), (1, 0), (1, 2), (1, 1)] at member
  cases member with
  | head => decide
  | tail _ member =>
    cases member with
    | head => decide
    | tail _ member =>
      cases member with
      | head => decide
      | tail _ member =>
        cases member with
        | head => decide
        | tail _ member =>
          cases member with
          | head => decide
          | tail _ impossible => nomatch impossible

/-- The actual strict interior endpoints have zero divergence. -/
private theorem interior : ∀ edge ∈ edges, ∀ x, (x = edge.1 ∨ x = edge.2) →
    (0 : Rational) < x → x < 2 → divergence edges x = 0 := by
  intro edge member x endpoint lower upper
  apply boundary.2.2 edge member x endpoint
  · intro same
    subst x
    exact lower.2 lower.1
  · intro same
    subst x
    exact upper.2 upper.1

/-- The forward boundary is constructed from the original list's cut fold. -/
private theorem boundary_from_cut : Boundary edges 0 2 :=
  boundary_of_crossings_one edges 0 2 1 (by decide) (by decide) bounds interior (by decide)

/-- The backward list includes repetitions, cancellation and a collapsed occurrence. -/
private def reverseEdges : List (Rational × Rational) := [(2, 1), (1, 0), (0, 1), (1, 0), (1, 1)]

/-- Every endpoint in the backward list lies in the interval. -/
private theorem reverseBounds : ∀ edge ∈ reverseEdges,
    (0 : Rational) ≤ edge.1 ∧ edge.1 ≤ 2 ∧ 0 ≤ edge.2 ∧ edge.2 ≤ 2 := by
  intro edge member
  change edge ∈ [(2, 1), (1, 0), (0, 1), (1, 0), (1, 1)] at member
  cases member with
  | head => decide
  | tail _ member =>
    cases member with
    | head => decide
    | tail _ member =>
      cases member with
      | head => decide
      | tail _ member =>
        cases member with
        | head => decide
        | tail _ member =>
          cases member with
          | head => decide
          | tail _ impossible => nomatch impossible

/-- The backward list has zero divergence at strict interior endpoints. -/
private theorem reverseInterior : ∀ edge ∈ reverseEdges, ∀ x,
    (x = edge.1 ∨ x = edge.2) → (0 : Rational) < x → x < 2 →
      divergence reverseEdges x = 0 := by
  intro _ _ x _ lower upper
  have zero : (0 : Rational) ≠ x := by
    intro same
    subst x
    exact lower.2 lower.1
  have two : (2 : Rational) ≠ x := by
    intro same
    subst x
    exact upper.2 upper.1
  simp only [divergence, reverseEdges, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    ite_eq_right zero, ite_eq_right two]
  ring1

/-- The backward boundary is constructed from the actual minus-one cut fold. -/
private theorem reverse_boundary_from_cut : Boundary reverseEdges 2 0 :=
  boundary_of_crossings_neg_one reverseEdges 0 2 1 (by decide) (by decide)
    reverseBounds reverseInterior (by decide)

/-- An empty list has zero endpoint divergence and cut flux. -/
private theorem empty_converse : divergence [] 0 = crossings [] 1 ∧
    divergence [] 2 = -(crossings [] 1) :=
  endpoint_divergence_eq_crossings [] 0 2 1 (by decide) (by decide)
    (by intro edge member; nomatch member) (by intro edge member; nomatch member)

/-- A collapsed occurrence contributes no divergence or crossing. -/
private theorem collapsed_converse : divergence [(1, 1)] 0 = crossings [(1, 1)] 1 ∧
    divergence [(1, 1)] 2 = -(crossings [(1, 1)] 1) :=
  endpoint_divergence_eq_crossings [(1, 1)] 0 2 1 (by decide) (by decide)
    (by
      intro edge member
      cases member with
      | head => decide
      | tail _ impossible => nomatch impossible)
    (by intro edge member x endpoint lower upper
        simp only [divergence, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
        ring1)

end TestPurelib.Geometry.IntervalFlux
