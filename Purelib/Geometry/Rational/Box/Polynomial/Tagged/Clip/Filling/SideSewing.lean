module

public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Filling.SideRefinement
import Purelib.Data.List.Permutation
import Purelib.Data.List.Membership
import Purelib.Data.List.Rat.Linear
import Purelib.Tactic.QuotientFreeOmega

/-! # Reciprocally pair original face fragments and read the exact uncancelled support -/

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.FillingSide

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List
open Purelib.Data.List.Rat.Linear (sum_permutation)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Purelib.Geometry.Rational.Box.Boundary.Curve (Axis)

/-- Two selected original pieces occupy the same positive Cartesian cut with opposite boundary directions. -/
@[expose] public def Compatible (source mate : Occurrence) : Prop :=
  source.2.line = mate.2.line ∧ source.2.span.lower = mate.2.span.lower ∧ source.2.span.upper = mate.2.span.upper ∧
    mate.2.upper = !source.2.upper ∧ source.2.span.lower < source.2.span.upper

/-- Same-line fragment matching compares the exact retained rational coordinates. -/
private instance (source mate : Occurrence) : Decidable (Compatible source mate) := by
  unfold Compatible
  infer_instance

/-- Equality of two original axis keys identifies their physical directions. -/
private theorem axis_eq {first last : Axis} (equal : axisIndex first = axisIndex last) : first = last := by
  cases first <;> cases last
  · rfl
  · exact False.elim ((by decide +kernel : (0 : Fin 2) ≠ 1) equal)
  · exact False.elim ((by decide +kernel : (1 : Fin 2) ≠ 0) equal)
  · rfl

/-- The two exact original endpoints determine the complete closed side support. -/
private theorem span_eq {first last : Bounds} (lower : first.lower = last.lower) (upper : first.upper = last.upper) :
    first = last := by
  cases first
  cases last
  cases lower
  cases upper
  rfl

/-- Read the exact directed endpoint tags of the original Cartesian face fragment. -/
@[expose] public def endpoints {box} (side : FillingSide box) : Canonical × Canonical :=
  let first := side.point side.span.lower
  let last := side.point side.span.upper
  if side.increasing then (first, last) else (last, first)

/-- Both oriented ends remain on the actual retained physical face. -/
public theorem endpoints_inside {box} (side : FillingSide box) :
    box.Contains side.endpoints.1 ∧ box.Contains side.endpoints.2 := by
  have lower := side.point_inside ⟨le_rfl, side.span.valid⟩
  have upper := side.point_inside ⟨side.span.valid, le_rfl⟩
  unfold endpoints
  cases side.increasing
  · exact ⟨upper, lower⟩
  · exact ⟨lower, upper⟩

/-- The two directed endpoints of a matched face are exactly reversed. -/
private theorem endpoints_eq_swap {first last : Occurrence} (same : Compatible first last) :
    first.2.endpoints = last.2.endpoints.swap := by
  have axis := axis_eq (congrArg Prod.fst same.1)
  have fixed : first.2.clock = last.2.clock := congrArg Prod.snd same.1
  have span := span_eq same.2.1 same.2.2.1
  have upper := same.2.2.2.1
  unfold endpoints point
  rw [← axis, ← fixed, ← span]
  unfold increasing
  rw [← axis, upper]
  cases first.2.axis <;> cases first.2.upper <;> rfl

set_option genInjectivity false in
/-- A reciprocal pairing consumes two exact original face occurrences on the same physical tags. -/
public structure Pair where
  /-- The first retained original face fragment. -/
  first : Occurrence
  /-- The opposite retained original face fragment. -/
  last : Occurrence
  /-- The two retained original fragments have the same interval and opposed orientations. -/
  compatible : Compatible first last

namespace Pair

/-- Retain both original occurrences of the same certified cut in their selection order. -/
public def occurrences (pair : Pair) : List Occurrence := [pair.first, pair.last]

/-- The two original directed endpoint pairs of a reciprocal seam are exact reverses. -/
public theorem endpoints_reverse (pair : Pair) : pair.first.2.endpoints = pair.last.2.endpoints.swap :=
  endpoints_eq_swap pair.compatible

/-- The symmetric read of the two original faces at the same support has exactly zero signed flux. -/
public theorem cancel (pair : Pair) (depth : Nat) (coefficient : Axis → Canonical → Rational) :
    pair.first.2.flux depth coefficient + pair.last.2.flux depth coefficient = 0 :=
  pair.first.2.flux_cancel pair.last.2 (axis_eq (congrArg Prod.fst pair.compatible.1))
    (congrArg Prod.snd pair.compatible.1) pair.compatible.2.2.2.1
    (span_eq pair.compatible.2.1 pair.compatible.2.2.1) depth coefficient

end Pair

set_option genInjectivity false in
/-- Each original fragment is retained exactly once, either in a reciprocal pair or on the exposed boundary. -/
public structure Sewing (original : List Occurrence) where
  /-- Each selected matched cut appears as its two original oriented occurrences. -/
  pairs : List Pair
  /-- All unmatched or zero-width original fragments remain explicit in their original order. -/
  exposed : List Occurrence
  /-- The paired and exposed words are a permutation of every original occurrence. -/
  complete : original.Perm (pairs.flatMap Pair.occurrences ++ exposed)
  /-- No two remaining positive fragments form another compatible pair. -/
  unpaired : exposed.Pairwise (fun first last => ¬ Compatible first last)

set_option genInjectivity false in
/-- Retrieve an actual matching occurrence from an original tail while keeping every other item. -/
private inductive Extraction (first : Occurrence) (tail : List Occurrence)
  | absent (none : ∀ other ∈ tail, ¬ Compatible first other)
  | present (mate : Occurrence) (compatible : Compatible first mate) (remaining : List Occurrence)
      (preserved : tail.Perm (mate :: remaining))

/-- Scan once for a compatible actual mate and leave every other original occurrence in order. -/
private def extract (first : Occurrence) : (tail : List Occurrence) → Extraction first tail
  | [] => .absent (fun _ missing => by cases missing)
  | other :: tail =>
    if same : Compatible first other then .present other same tail (Permutation.refl _)
    else
      match extract first tail with
      | .absent noMatch => .absent (fun candidate occurs => by
          cases occurs
          case head => exact same
          case tail member => exact noMatch candidate member)
      | .present mate same remaining preserved =>
        .present mate same (other :: remaining) (.trans (.cons other preserved) (.swap mate other _))

/-- Pair a finite refined word without dropping repeated occurrences or silently accepting unmatched sides. -/
private def sewAux : (fuel : Nat) → (rows : List Occurrence) → rows.length ≤ fuel → Sewing rows
  | _, [], _ => ⟨[], [], .nil, .nil⟩
  | 0, _ :: _, impossible => nomatch impossible
  | fuel + 1, first :: tail, bound =>
    have shorter : tail.length ≤ fuel := Nat.le_of_succ_le_succ bound
    match extract first tail with
    | .absent noMatch =>
      let saved := sewAux fuel tail shorter
      have outside (mate : Occurrence) (found : mate ∈ saved.exposed) : ¬ Compatible first mate :=
        noMatch mate ((Permutation.mem_iff saved.complete mate).mpr (Membership.mem_append.mpr (.inr found)))
      ⟨saved.pairs, first :: saved.exposed,
        .trans (.cons first saved.complete)
          (Permutation.move_head first (saved.pairs.flatMap Pair.occurrences) saved.exposed),
        .cons outside saved.unpaired⟩
    | .present mate same remaining preserved =>
      have length := Permutation.length_eq preserved
      have inside : remaining.length ≤ fuel := by
        change tail.length = remaining.length + 1 at length
        omega0
      let saved := sewAux fuel remaining inside
      ⟨⟨first, mate, same⟩ :: saved.pairs, saved.exposed,
        .trans (.cons first preserved) (.cons first (.cons mate saved.complete)), saved.unpaired⟩

/-- Match the actual already aligned original fragments, retaining their uncovered occurrences. -/
public def matchFragments (rows : List Occurrence) : Sewing rows :=
  sewAux rows.length rows (Nat.le_refl _)

/-- Refine on exact same-line endpoints and match both directed occurrences of each actual shared atom. -/
public def sew (sides : List Occurrence) : Sewing (refineAll sides) :=
  matchFragments (refineAll sides)

/-- Read the exact finite signed boundary coefficient on an ordered retained physical word. -/
@[expose] public def fluxSum (rows : List Occurrence) (depth : Nat)
    (coefficient : Axis → Canonical → Rational) : Rational :=
  (rows.map fun row => row.2.flux depth coefficient).sum

/-- Each opposite pair vanishes for any reading that respects the actual selected pairs. -/
private theorem pairs_cancel (read : Occurrence → Rational) (exposed : List Occurrence) :
    ∀ pairs : List Pair, (∀ pair ∈ pairs, read pair.first + read pair.last = 0) →
      (((pairs.flatMap Pair.occurrences ++ exposed).map read).sum) = (exposed.map read).sum
  | [], _ => rfl
  | pair :: rest, opposite => by
    change read pair.first + (read pair.last + (((rest.flatMap Pair.occurrences ++ exposed).map read).sum)) = _
    rw [← Fraction.Field.add_assoc, opposite pair List.mem_cons_self, Fraction.Field.zero_add,
      pairs_cancel read exposed rest (fun pair member => opposite pair (List.mem_cons_of_mem _ member))]

/-- Any reading that cancels on the actual checked pairs equals its reading on the exposed word. -/
public theorem Sewing.sum_eq_exposed {sides : List Occurrence} (saved : Sewing sides)
    (read : Occurrence → Rational) (opposite : ∀ pair ∈ saved.pairs, read pair.first + read pair.last = 0) :
    (sides.map read).sum = (saved.exposed.map read).sum :=
  (sum_permutation read saved.complete).trans (pairs_cancel read saved.exposed saved.pairs opposite)

/-- Any antisymmetric endpoint reading cancels on the actual sewn fragments. -/
public theorem Sewing.endpointSum_eq_exposed {sides : List Occurrence} (saved : Sewing sides)
    (read : Canonical × Canonical → Rational) (opposed : ∀ edge, read edge.swap + read edge = 0) :
    (sides.map fun row => read row.2.endpoints).sum = (saved.exposed.map fun row => read row.2.endpoints).sum :=
  saved.sum_eq_exposed _ (fun pair _ => by rw [pair.endpoints_reverse]; exact opposed _)

/-- The refined boundary's entire exact signed flux equals only the retained exposed original pieces. -/
public theorem Sewing.flux_eq_exposed {sides : List Occurrence} (saved : Sewing sides)
    (depth : Nat) (coefficient : Axis → Canonical → Rational) :
    fluxSum sides depth coefficient = fluxSum saved.exposed depth coefficient :=
  saved.sum_eq_exposed _ (fun pair _ => pair.cancel depth coefficient)

end Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.FillingSide
