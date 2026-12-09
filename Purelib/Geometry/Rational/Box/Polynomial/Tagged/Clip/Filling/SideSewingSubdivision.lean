module
import Purelib.Data.List.Membership

public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Filling.SideSewing
-- Read back the established source refinement without replacing its physical intervals.
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Filling.SideRefinement
import Purelib.Data.List.Flatten
import Purelib.Data.List.Fold
import Purelib.Data.List.Map
import Purelib.Data.List.Permutation
import Purelib.Data.List.Rat.Sum
import Purelib.Tactic.Ring

/-! # Cached common edge refinement and independent endpoint retag allowance -/

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.FillingSide

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List
open Purelib.Data.List.Rat (sum_sub_le)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order

/-- Retain the original source occurrence alongside its exact collinear refinement word. -/
public def groupedRefinement (sides : List Occurrence) : List (Occurrence × List Occurrence) :=
  sides.map fun side => (side, (side.2.refined sides).map fun fragment => ⟨side.1, fragment⟩)

/-- Flatten a common refinement without altering the fixed source family of cuts. -/
private theorem flatten_groups (pieces : Occurrence → List Occurrence) :
    ∀ word : List Occurrence, (word.map (fun side => (side, pieces side))).flatMap Prod.snd = word.flatMap pieces
  | [] => rfl
  | head :: tail => by
    rw [List.map_cons, Flatten.flatMap_cons, Flatten.flatMap_cons]
    exact congrArg (fun rest => pieces head ++ rest) (flatten_groups pieces tail)

/-- The groups read back to the established common physical refinement in its original order. -/
public theorem groupedRefinement_flatMap (sides : List Occurrence) :
    (groupedRefinement sides).flatMap Prod.snd = refineAll sides :=
  flatten_groups _ sides

set_option genInjectivity false in
/-- A common refinement retains each original side, its actual subedges, and their reciprocal matches.

Each source side is partitioned by exact same-line cuts. The retained
groups are used both for the mating pass and for the separately
computed original-to-refined reading allowance.
-/
public structure SewnSubdivision (sides : List Occurrence) where
  /-- The original sides and their actual common subdivision. -/
  groups : List (Occurrence × List Occurrence)
  /-- The finite grouping uses the established exact side refinement. -/
  groups_eq : groups = groupedRefinement sides
  /-- The reciprocal pairing consumes those very same cached fragments. -/
  sewing : Sewing (groups.flatMap Prod.snd)

/-- Compute the existing common edge subdivision once before pairing its actual fragments. -/
public def subdivideAndSew (sides : List Occurrence) : SewnSubdivision sides :=
  let groups := groupedRefinement sides
  ⟨groups, rfl, matchFragments (groups.flatMap Prod.snd)⟩

namespace SewnSubdivision

variable {sides : List Occurrence}

/-- Read the original directed exposed fragments after their exact same-line sewing. -/
@[expose] public def exterior (saved : SewnSubdivision sides) : List (Canonical × Canonical) :=
  saved.sewing.exposed.map fun row => row.2.endpoints

/-- Every exposed subedge retains a genuine original source box. -/
public theorem exposed_owner (saved : SewnSubdivision sides) {side : Occurrence} (found : side ∈ saved.sewing.exposed) :
    ∃ source ∈ sides, side.1 = source.1 := by
  have original := (Permutation.mem_iff saved.sewing.complete side).mpr (Membership.mem_append.mpr (.inr found))
  rw [saved.groups_eq, groupedRefinement_flatMap] at original
  unfold refineAll at original
  obtain ⟨source, present, fragments⟩ := Flatten.mem_flatMap.mp original
  obtain ⟨fragment, _, same⟩ := Map.mem_map.mp fragments
  have owner := congrArg (fun occurrence : Occurrence => occurrence.1) same.symm
  exact ⟨source, present, owner⟩

/-- Charge only the actual difference made by subdividing each original directed side.

The original endpoint read and the sum of the same source side's
retained fragment reads use one edge reader. Repeated source
occurrences retain independent contributions to the fee.
-/
public def endpointAllowance (saved : SewnSubdivision sides) (read : Canonical × Canonical → Rational) : Rational :=
  (saved.groups.map fun group => Fraction.abs (read group.1.2.endpoints -
    (group.2.map fun fragment => read fragment.2.endpoints).sum)).sum

/-- The subdivision coefficient fold is the sum of the individual retained fragment groups. -/
private theorem flatMap_sum (groups : List (Occurrence × List Occurrence)) (read : Occurrence → Rational) :
    ((groups.flatMap Prod.snd).map read).sum = (groups.map fun group => (group.2.map read).sum).sum := by
  induction groups with
  | nil => rfl
  | cons group rest ih =>
    rw [Flatten.flatMap_cons, Map.map_append, Fold.sum_append Fraction.Field.zero_add Fraction.Field.add_assoc, ih]
    rfl

/-- The unrefined side read differs from the exposed refined word by exactly the paid subdivision errors.

Only exact opposite endpoints cancel. The remaining rational fee is
the sum of each original side's measured retagging error, and leaves
every unmatched exposed occurrence in the output.
-/
public theorem endpointSum_sub_exterior_le (saved : SewnSubdivision sides)
    (read : Canonical × Canonical → Rational) (opposed : ∀ edge, read edge.swap + read edge = 0) :
    Fraction.abs ((sides.map fun row => read row.2.endpoints).sum - (saved.exterior.map read).sum) ≤
      saved.endpointAllowance read := by
  let edgeRead := fun row : Occurrence => read row.2.endpoints
  let whole := fun group : Occurrence × List Occurrence => edgeRead group.1
  let part := fun group : Occurrence × List Occurrence => (group.2.map edgeRead).sum
  have source : (saved.groups.map whole).sum = (sides.map edgeRead).sum := by
    rw [saved.groups_eq]
    unfold groupedRefinement
    rw [Map.map_map]
    rfl
  have exterior : (saved.groups.map part).sum = (saved.exterior.map read).sum := by
    unfold exterior
    rw [Map.map_map]
    exact (flatMap_sum saved.groups edgeRead).symm.trans (saved.sewing.endpointSum_eq_exposed read opposed)
  rw [← source, ← exterior]
  exact sum_sub_le whole part (fun group => Fraction.abs (whole group - part group)) saved.groups
    (fun _ _ => le_rfl)

end SewnSubdivision
end Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.FillingSide
