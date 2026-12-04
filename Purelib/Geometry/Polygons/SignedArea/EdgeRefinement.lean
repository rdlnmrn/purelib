module

public import Purelib.Geometry.Polygons.SignedArea.BoxChains
public import Purelib.Geometry.Triangles.Crossing
import Purelib.Data.List.Map
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Reverse
import Purelib.Tactic.Ring

/-! # Directed indexed edge subdivision

An original indexed occurrence and an ordered list of intermediate indices
produce a nonempty chain in the same coordinate bank. Repetitions, including
collapsed edges, are retained in the original occurrence order.
-/

public section

namespace Purelib.Geometry.Polygons.SignedArea.EdgeRefinement

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point)
open Purelib.Topology.Polygon.Stokes (OrientedEdge)
open Purelib.Geometry.Triangles
open Purelib.Geometry.Plane.Point
open Purelib.Geometry.Plane.Point.Vector (displacement)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)

/-- The directed fine occurrences through the supplied intermediate indices. -/
@[expose] def edges {n : Nat} (first : Fin n) : List (Fin n) → Fin n → List (OrientedEdge n)
  | [], last => [⟨first, last⟩]
  | middle :: rest, last => ⟨first, middle⟩ :: edges middle rest last

/-- Refining an actual original occurrence keeps its endpoints and intermediate positions. -/
@[expose] def refine {n : Nat} (original : OrientedEdge n) (middle : List (Fin n)) :
    List (OrientedEdge n) := edges original.start middle original.finish

/-- The final occurrence is present even when there are no intermediate indices. -/
theorem edges_nonempty {n : Nat} (first last : Fin n) (middle : List (Fin n)) :
    edges first middle last ≠ [] := by
  cases middle <;> intro impossible <;> cases impossible

/-- Consecutive fine occurrences meet at the actual retained vertex indices. -/
theorem edges_chain {n : Nat} (coordinates : Fin n → Canonical) (first last : Fin n)
    (middle : List (Fin n)) :
    BoxChains.Chain coordinates (fun _ => True) first (edges first middle last) last := by
  induction middle generalizing first with
  | nil => exact .cons ⟨first, last⟩ trivial trivial (.nil last trivial)
  | cons next rest ih => exact .cons ⟨first, next⟩ trivial trivial (ih next)

/-- The fine chain retains the exact endpoints of the supplied original occurrence. -/
theorem refine_chain {n : Nat} (coordinates : Fin n → Canonical)
    (original : OrientedEdge n) (middle : List (Fin n)) :
    BoxChains.Chain coordinates (fun _ => True) original.start (refine original middle)
      original.finish := edges_chain coordinates original.start original.finish middle

/-- Splitting the intermediate word at a join preserves both ordered subchains. -/
theorem edges_append {n : Nat} (first join last : Fin n)
    (before after : List (Fin n)) :
    edges first (before ++ join :: after) last =
      edges first before join ++ edges join after last := by
  induction before generalizing first with
  | nil => rfl
  | cons next rest ih =>
    change _ :: edges next (rest ++ join :: after) last =
      _ :: (edges next rest join ++ edges join after last)
    rw [ih]

/-- Reversal reverses both the occurrence order and each directed edge. -/
theorem edges_reverse {n : Nat} (first last : Fin n) (middle : List (Fin n)) :
    edges last middle.reverse first = (edges first middle last).reverse.map OrientedEdge.reverse := by
  induction middle generalizing first with
  | nil => rfl
  | cons next rest ih =>
    change edges last (next :: rest).reverse first =
      (⟨first, next⟩ :: edges next rest last).reverse.map OrientedEdge.reverse
    rw [Purelib.Data.List.Reverse.reverse_cons, edges_append, ih,
      Purelib.Data.List.Reverse.reverse_cons, Purelib.Data.List.Map.map_append]
    rfl

/-- Read one retained coordinate as the rational point used by ray crossings. -/
@[expose] def point (value : Canonical) : Point Rational := ⟨value.re, value.im⟩

/-- The indexed edge occurrences read back as the crossing owner's ordered chain. -/
theorem crossings_readback {n : Nat} (coordinates : Fin n → Canonical)
    (query : Point Rational) (first last : Fin n) (middle : List (Fin n)) :
    (edges first middle last).map (fun edge =>
      Crossing.edge query (point (coordinates edge.start)) (point (coordinates edge.finish))) =
      Crossing.chainEdges query (point (coordinates first)) (middle.map (fun i => point (coordinates i)))
        (point (coordinates last)) := by
  induction middle generalizing first with
  | nil => rfl
  | cons next rest ih =>
    change _ :: _ = _ :: _
    rw [ih]

/-- The interval cut flux of a fine chain equals the original directed occurrence.

The endpoint indicator fold telescopes even for repeated vertices, reversals
and collapsed edges. This scalar law is distinct from geometric ray crossing.
-/
theorem interval_crossings {n : Nat} (coordinate : Fin n → Rational) (cut : Rational)
    (first last : Fin n) (middle : List (Fin n)) :
    IntervalFlux.crossings ((edges first middle last).map
      (fun edge => (coordinate edge.start, coordinate edge.finish))) cut =
      IntervalFlux.crossings [(coordinate first, coordinate last)] cut := by
  induction middle generalizing first with
  | nil => rfl
  | cons next rest ih =>
    change ((if coordinate first ≤ cut then 1 else 0) -
        (if coordinate next ≤ cut then 1 else 0)) +
      IntervalFlux.crossings ((edges next rest last).map
        (fun edge => (coordinate edge.start, coordinate edge.finish))) cut = _
    rw [ih]
    change ((if coordinate first ≤ cut then 1 else 0) -
        (if coordinate next ≤ cut then 1 else 0)) +
      ((if coordinate next ≤ cut then 1 else 0) -
        (if coordinate last ≤ cut then 1 else 0) + 0) =
      (if coordinate first ≤ cut then 1 else 0) -
        (if coordinate last ≤ cut then 1 else 0) + 0
    ring1

section

-- Retain the direct integer zero for the finite crossing sums.
local instance : Zero Int := ⟨0⟩

/-- The fine ray-crossing sum equals the original crossing plus its ordered residuals.

The residual list belongs to the actual intermediate occurrences. No
collinearity, vanishing or geometric coverage is assumed.
-/
theorem crossings_sum {n : Nat} (coordinates : Fin n → Canonical)
    (query : Point Rational) (first last : Fin n) (middle : List (Fin n)) :
    ((edges first middle last).map (fun edge =>
      Crossing.edge query (point (coordinates edge.start)) (point (coordinates edge.finish)))).sum =
      Crossing.edge query (point (coordinates first)) (point (coordinates last)) +
        (Crossing.chainResiduals query (point (coordinates first))
          (middle.map (fun i => point (coordinates i))) (point (coordinates last))).sum := by
  rw [crossings_readback]
  exact Crossing.chainEdges_sum _ _ _ _

private theorem affine_chain_sum {n : Nat} (coordinates : Fin n → Canonical)
    (query : Point Rational) (origin last first : Fin n) (middle : List (Fin n))
    (firstTime : Rational)
    (firstAffine : point (coordinates first) = Affine.affineCombination (1 - firstTime)
      (point (coordinates origin)) firstTime (point (coordinates last)))
    (affine : ∀ i ∈ middle, ∃ t : Rational, point (coordinates i) =
      Affine.affineCombination (1 - t) (point (coordinates origin)) t (point (coordinates last))) :
    ((edges first middle last).map (fun edge =>
      Crossing.edge query (point (coordinates edge.start)) (point (coordinates edge.finish)))).sum =
      Crossing.edge query (point (coordinates first)) (point (coordinates last)) := by
  induction middle generalizing first firstTime with
  | nil => change _ + 0 = _; ring1
  | cons next rest ih =>
    obtain ⟨nextTime, nextAffine⟩ := affine next (List.mem_cons_self ..)
    have tailAffine : ∀ i ∈ rest, ∃ t : Rational, point (coordinates i) =
        Affine.affineCombination (1 - t) (point (coordinates origin)) t (point (coordinates last)) :=
      fun i member => affine i (List.mem_cons_of_mem _ member)
    have zero : Crossing.triangle query (point (coordinates first))
        (point (coordinates next)) (point (coordinates last)) = 0 := by
      apply Crossing.triangle_of_area_zero
      rw [firstAffine, nextAffine]
      dsimp only [Crossing.side, positionDeterminant, displacement, Affine.affineCombination]
      ring1
    change Crossing.edge query (point (coordinates first)) (point (coordinates next)) +
      ((edges next rest last).map (fun edge =>
        Crossing.edge query (point (coordinates edge.start)) (point (coordinates edge.finish)))).sum = _
    rw [ih next nextTime nextAffine tailAffine]
    rw [Crossing.edge_subdivision, zero]
    ring1

/-- An ordered chain of affine points on the original chord preserves its ray crossing.

Every witness refers to the same original endpoints. The parameters need not be
distinct or ordered; repeated vertices, collapsed chords and query ties are included.
-/
theorem crossings_affine {n : Nat} (coordinates : Fin n → Canonical)
    (query : Point Rational) (first last : Fin n) (middle : List (Fin n))
    (affine : ∀ i ∈ middle, ∃ t : Rational, point (coordinates i) =
      Affine.affineCombination (1 - t) (point (coordinates first)) t (point (coordinates last))) :
    ((edges first middle last).map (fun edge =>
      Crossing.edge query (point (coordinates edge.start)) (point (coordinates edge.finish)))).sum =
      Crossing.edge query (point (coordinates first)) (point (coordinates last)) := by
  apply affine_chain_sum coordinates query first last first middle 0
  · apply Point.ext <;> dsimp only [Affine.affineCombination] <;> ring1
  · exact affine

end

/-- Flatten the fine chains while retaining the order of original occurrences. -/
@[expose] def flatten {n : Nat} (subdivisions : List (OrientedEdge n × List (Fin n))) :
    List (OrientedEdge n) := subdivisions.flatMap (fun item => refine item.1 item.2)

/-- Flattening an appended collection retains both ordered blocks. -/
theorem flatten_append {n : Nat} (left right : List (OrientedEdge n × List (Fin n))) :
    flatten (left ++ right) = flatten left ++ flatten right := by
  induction left with
  | nil => rfl
  | cons head rest ih =>
    change refine head.1 head.2 ++ flatten (rest ++ right) =
      (refine head.1 head.2 ++ flatten rest) ++ flatten right
    rw [ih, List.append_assoc]

/-- Finite intermediate positions can be read directly from the supplied indexed bank. -/
@[expose] def indexed {n count : Nat} (original : OrientedEdge n) (middle : Fin count → Fin n) :
    List (OrientedEdge n) := refine original (List.ofFn middle)

/-- The finite indexed constructor preserves the original occurrence's endpoint chain. -/
theorem indexed_chain {n count : Nat} (coordinates : Fin n → Canonical)
    (original : OrientedEdge n) (middle : Fin count → Fin n) :
    BoxChains.Chain coordinates (fun _ => True) original.start (indexed original middle)
      original.finish := refine_chain coordinates original (List.ofFn middle)

section

local instance : Zero Int := ⟨0⟩

/-- An indexed affine subdivision preserves the original occurrence's ray crossing.

The supplied witness for each finite position refers to the original endpoints;
the construction retains the input order and every repeated occurrence.
-/
theorem indexed_crossings_affine {n count : Nat} (coordinates : Fin n → Canonical)
    (query : Point Rational) (original : OrientedEdge n) (middle : Fin count → Fin n)
    (affine : ∀ i, ∃ t : Rational, point (coordinates (middle i)) =
      Affine.affineCombination (1 - t) (point (coordinates original.start)) t
        (point (coordinates original.finish))) :
    ((indexed original middle).map (fun edge =>
      Crossing.edge query (point (coordinates edge.start)) (point (coordinates edge.finish)))).sum =
      Crossing.edge query (point (coordinates original.start)) (point (coordinates original.finish)) := by
  apply crossings_affine coordinates query original.start original.finish (List.ofFn middle)
  intro vertex member
  obtain ⟨i, same⟩ := Purelib.Data.List.OfFn.Basic.mem_ofFn.mp member
  rw [← same]
  exact affine i

end

end Purelib.Geometry.Polygons.SignedArea.EdgeRefinement
