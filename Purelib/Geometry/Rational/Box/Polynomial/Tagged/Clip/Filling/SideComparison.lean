module

public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Filling.SideRefinement
-- Read the original side's directed fold while comparing the two actual tag words.
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Filling.Side
import Purelib.Data.List.Flatten
import Purelib.Data.List.Fold
import Purelib.Data.List.Map
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Tactic.Ring

/-! # Compare the old physical tags and the shared refined tags on one original Cartesian side -/

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.FillingSide

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs (abs_neg_direct)
open Purelib.Geometry.Rational.Box.Boundary.Curve (Axis)
open Purelib.Integration.Partition renaming Interval → ClockCell

variable {box : Box} (side : FillingSide box) (bank : List Occurrence)

/-- Use the same ordered tag word that each retained refined physical side uses when it is paired. -/
public def refinedCells (depth : Nat) : List ClockCell :=
  (side.refined bank).flatMap fun fragment => ClockCell.dyadic fragment.span depth

/-- Independently subdividing the adjacent physical fragments retains the exact original side endpoints. -/
private theorem fragmentCells_chain (depth : Nat) {first last : Rational} :
    ∀ rows : List (FillingSide box),
      ClockCell.Chain first last (rows.map fun row => ⟨row.span.lower, row.span.upper⟩) →
      ClockCell.Chain first last (rows.flatMap fun fragment => ClockCell.dyadic fragment.span depth) := by
  intro rows
  induction rows generalizing first with
  | nil =>
    intro path
    exact path
  | cons head remaining extend =>
    intro path
    cases path with
    | cons tail =>
      exact (ClockCell.dyadic_chain head.span depth).append (extend tail)

/-- The actual tagged refined word retains the complete original increasing side. -/
public theorem refinedCells_chain (depth : Nat) :
    ClockCell.Chain side.span.lower side.span.upper (side.refinedCells bank depth) :=
  fragmentCells_chain depth _ (side.refined_chain bank)

/-- Every refined tag and both its endpoints belong to the original physical side interval. -/
public theorem refinedCells_inside (depth : Nat) {interval : ClockCell}
    (found : interval ∈ side.refinedCells bank depth) :
    side.span.lower ≤ interval.start ∧ interval.start ≤ interval.finish ∧ interval.finish ≤ side.span.upper := by
  obtain ⟨fragment, retained, contained⟩ := Flatten.mem_flatMap.mp found
  have recent := ClockCell.dyadic_contained fragment.span depth contained
  have whole := (side.refined_support bank retained).2.2
  exact ⟨whole.1.trans recent.1.1, ClockCell.dyadic_ordered fragment.span depth interval contained,
    recent.2.2.trans whole.2⟩

/-- The common-tag partition and the independently tagged original side admit their exact overlap comparison.

The two original tag positions within each positive overlap are retained
in the hypothesis. A uniform bound on those observed differences is
charged by the original physical side length.
-/
public theorem taggedReading_sub_refined_le (depth refinedDepth : Nat) (coefficient : Axis → Canonical → Rational)
    (error : Rational) (paid : ∀ first ∈ ClockCell.dyadic side.span depth,
      ∀ last ∈ side.refinedCells bank refinedDepth, 0 < first.overlap last →
      Fraction.abs (coefficient side.axis (side.point first.start) -
        coefficient side.axis (side.point last.start)) ≤ error) :
    Fraction.abs (ClockCell.taggedReading (ClockCell.dyadic side.span depth)
        (fun time => coefficient side.axis (side.point time)) -
      ClockCell.taggedReading (side.refinedCells bank refinedDepth)
        (fun time => coefficient side.axis (side.point time))) ≤ side.span.width * error := by
  let region : ClockCell := ⟨side.span.lower, side.span.upper⟩
  apply ClockCell.Chain.taggedReading_sub_le (region := region) (ClockCell.dyadic_chain side.span depth)
    (side.refinedCells_chain bank refinedDepth) side.span.valid
  · intro interval member
    have inside := ClockCell.dyadic_contained side.span depth member
    exact ⟨inside.1.1, ClockCell.dyadic_ordered side.span depth interval member, inside.2.2⟩
  · exact fun _ member => side.refinedCells_inside bank refinedDepth member
  · exact paid

/-- Concatenating tag intervals adds their directed readings with the same retained orientation. -/
private theorem orientedTagged_append (forward : Bool) (read : Rational → Rational) (first last : List ClockCell) :
    orientedValue forward (ClockCell.taggedReading (first ++ last) read) =
      orientedValue forward (ClockCell.taggedReading first read) +
        orientedValue forward (ClockCell.taggedReading last read) := by
  unfold ClockCell.taggedReading
  rw [Map.map_append, Fold.sum_append Fraction.Field.zero_add Fraction.Field.add_assoc]
  cases forward <;>
    simp only [-eq_self, orientedValue, ite_eq_left (rfl : true = true),
      ite_eq_right (by decide +kernel : ¬ (false : Bool) = true)] <;> ring1

/-- The exact expanded tagged chain reads the same signed sum as its individual retained face fragments. -/
private theorem fragmentFlux_eq (coefficient : Axis → Canonical → Rational) (depth : Nat) :
    ∀ rows : List (FillingSide box),
      (∀ fragment ∈ rows, fragment.axis = side.axis ∧ fragment.upper = side.upper) →
      (rows.map fun fragment => fragment.flux depth coefficient).sum =
        orientedValue side.increasing (ClockCell.taggedReading
          (rows.flatMap fun fragment => ClockCell.dyadic fragment.span depth)
          (fun time => coefficient side.axis (side.point time))) := by
  intro rows
  induction rows with
  | nil =>
    intro _
    change (0 : Rational) = orientedValue side.increasing 0
    cases side.increasing <;> decide +kernel
  | cons first rest later =>
    intro same
    obtain ⟨axis, face⟩ := same first List.mem_cons_self
    have saved := later (fun fragment member => same fragment (List.mem_cons_of_mem first member))
    have readback : first.flux depth coefficient =
        orientedValue side.increasing (ClockCell.taggedReading (ClockCell.dyadic first.span depth)
          (fun time => coefficient side.axis (side.point time))) := by
      unfold flux increasing point clock
      rw [axis, face]
    change first.flux depth coefficient + (rest.map fun part => part.flux depth coefficient).sum = _
    rw [readback, saved, Flatten.flatMap_cons, orientedTagged_append]

/-- The exact Cartesian flux terms used in sewing read the same original physical side on its refined word. -/
public theorem refinedFlux_eq (depth : Nat) (coefficient : Axis → Canonical → Rational) :
    ((side.refined bank).map fun fragment => fragment.flux depth coefficient).sum =
      orientedValue side.increasing (ClockCell.taggedReading (side.refinedCells bank depth)
        (fun time => coefficient side.axis (side.point time))) :=
  fragmentFlux_eq side coefficient depth _ (fun _ found =>
    let same := side.refined_support bank found
    ⟨same.1, same.2.1⟩)

/-- Pay the difference between the original side's signed fold and the exact refined terms used in sewing. -/
public theorem flux_sub_refined_le (depth refinedDepth : Nat) (coefficient : Axis → Canonical → Rational)
    (error : Rational) (paid : ∀ first ∈ ClockCell.dyadic side.span depth,
      ∀ last ∈ side.refinedCells bank refinedDepth, 0 < first.overlap last →
      Fraction.abs (coefficient side.axis (side.point first.start) -
        coefficient side.axis (side.point last.start)) ≤ error) :
    Fraction.abs (side.flux depth coefficient -
      ((side.refined bank).map fun fragment => fragment.flux refinedDepth coefficient).sum) ≤
      side.span.width * error := by
  rw [refinedFlux_eq, flux]
  let first := ClockCell.taggedReading (ClockCell.dyadic side.span depth)
    (fun time => coefficient side.axis (side.point time))
  let last := ClockCell.taggedReading (side.refinedCells bank refinedDepth)
    (fun time => coefficient side.axis (side.point time))
  have raw : Fraction.abs (first - last) ≤ side.span.width * error :=
    taggedReading_sub_refined_le side bank depth refinedDepth coefficient error paid
  change Fraction.abs (orientedValue side.increasing first - orientedValue side.increasing last) ≤ _
  cases side.increasing
  · change Fraction.abs (-first - -last) ≤ _
    rw [show -first - -last = -(first - last) by ring1, abs_neg_direct]
    exact raw
  · exact raw

end Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.FillingSide
