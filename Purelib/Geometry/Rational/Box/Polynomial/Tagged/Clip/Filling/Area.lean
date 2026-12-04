module

public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Filling
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Refinement
import Purelib.Data.List.Filter
import Purelib.Data.List.Rat.Sum
import Purelib.Tactic.Ring

/-! # Original signed area and independent local meshes on the same clipping leaves -/

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Polynomial.Multivariate (Sparse)

variable {model : Sparse Rational 2} {source : Canonical → Rational}

namespace ClipCell

/-- The original cached area on strictly retained leaves. -/
@[expose] public def strictWeight (cell : ClipCell model source) : Rational :=
  if cell.unresolved then 0 else cell.interior

/-- The original cached weak mask splits between strict interior and the selected contact occurrences. -/
private theorem maskedWeight_split (cell : ClipCell model source) :
    maskedWeight model cell.sample =
      cell.strictWeight + (if cell.unresolved then maskedWeight model cell.sample else 0) := by
  have range := cell.contains_value cell.sample.tag.inside
  unfold strictWeight interior unresolved maskedWeight
  cases cell.side with
  | inside negative =>
    rw [ite_eq_left (range.2.trans negative.le)]
    change cell.sample.value * cell.sample.weight = cell.sample.weighted + 0
    rw [Sample.weighted]
    ring1
  | outside positive =>
    rw [ite_eq_right (fun kept => (positive.trans_le (range.1.trans kept)).false)]
    change (0 : Rational) * cell.sample.weight = 0 + 0
    rw [Fraction.Field.zero_mul_direct, Fraction.Field.zero_add]
  | contact _ =>
    change _ = (0 : Rational) + (if clipValue model cell.sample.tag.point ≤ 0 then cell.sample.value else 0) *
      cell.sample.weight
    rw [Fraction.Field.zero_add]

/-- The retained kept chart contributes its cached signed leaf value. -/
public def Filling.keptWeight {cell : ClipCell model source} : cell.Filling → Rational
  | .kept _ => cell.sample.weighted
  | .degenerate .. | .outside .. | .contact .. => 0

/-- The strict leaf account is exactly the kept chart account.

An inside leaf with a collapsed width has zero original content, so it
does not alter the chart sum. The original checked case remains retained.
-/
public theorem Filling.keptWeight_eq_strict {cell : ClipCell model source} (checked : cell.Filling) :
    checked.keptWeight = cell.strictWeight := by
  cases checked with
  | kept kept =>
    unfold strictWeight unresolved interior
    rw [kept.original]
    rfl
  | degenerate _ identical failed =>
    unfold strictWeight unresolved interior
    rw [identical]
    change (0 : Rational) = cell.sample.weighted
    let box := cell.sample.box
    have collapsed : Box.Content.boxContent box = 0 := by
      by_cases x : box.xLower < box.xUpper
      · have notY : ¬ box.yLower < box.yUpper := fun positive => failed ⟨x, positive⟩
        have y := Basic.le_antisymm _ _ (Arithmetic.le_of_not_gt_direct notY) box.y_valid
        unfold Box.Content.boxContent Box.widthY
        rw [y]
        ring1
      · have equal := Basic.le_antisymm _ _ (Arithmetic.le_of_not_gt_direct x) box.x_valid
        unfold Box.Content.boxContent Box.widthX
        rw [equal]
        ring1
    rw [Sample.weighted, cell.sample.weight_eq, collapsed]
    ring1
  | outside _ identical =>
    unfold strictWeight unresolved interior
    rw [identical]
    rfl
  | contact _ identical =>
    unfold strictWeight unresolved
    rw [identical]
    rfl

/-- Read the same original inequality and area source on a supplied mesh of this exact leaf. -/
public def maskedReading (cell : ClipCell model source) (refinement : Mesh cell.sample.box) : Rational :=
  refinement.reading (fun tag => if clipValue model tag ≤ 0 then source tag else 0)

/-- Any local refinement of an original outside leaf has zero signed masked area. -/
public theorem maskedReading_eq_zero (cell : ClipCell model source) (refinement : Mesh cell.sample.box)
    (outside : 0 < cell.range.lower) : cell.maskedReading refinement = 0 := by
  let zero : Canonical → Rational := fun _ => 0
  have identical := refinement.reading_congr (fun tag => if clipValue model tag ≤ 0 then source tag else 0)
    zero (fun point inside =>
    ite_eq_right (fun kept => (outside.trans_le ((cell.contains_value inside).1.trans kept)).false))
  have bounds := refinement.reading_between zero 0 0 (fun _ _ => ⟨le_rfl, le_rfl⟩)
  rw [Fraction.Field.zero_mul_direct] at bounds
  exact identical.trans (Basic.le_antisymm _ _ bounds.2 bounds.1)

/-- Any local refinement of a retained leaf reads the entire original source on that leaf. -/
public theorem Kept.maskedReading_eq (cell : ClipCell model source) (kept : cell.Kept)
    (refinement : Mesh cell.sample.box) : cell.maskedReading refinement = refinement.reading source :=
  refinement.reading_congr _ source (fun _ inside => ite_eq_left (kept.negativeAt cell inside).le)

/-- Compare an independent local mesh to the exact original cached tag of the same leaf.

The allowed discrepancy is measured on points of the original leaf.
The original tag, its cached value and its physical weight are preserved.
-/
public theorem maskedReading_sub_weight_le (cell : ClipCell model source) (refinement : Mesh cell.sample.box)
    (oscillation : Rational)
    (paid : ∀ point, cell.sample.box.Contains point →
      Fraction.abs ((if clipValue model point ≤ 0 then source point else 0) -
        (if clipValue model cell.sample.tag.point ≤ 0 then source cell.sample.tag.point else 0)) ≤ oscillation) :
    Fraction.abs (cell.maskedReading refinement - maskedWeight model cell.sample) ≤
      cell.sample.weight * oscillation := by
  let cached := if clipValue model cell.sample.tag.point ≤ 0 then cell.sample.value else 0
  let constant : Canonical → Rational := fun _ => cached
  have same : (if clipValue model cell.sample.tag.point ≤ 0 then source cell.sample.tag.point else 0) = cached := by
    dsimp only [cached]
    rw [cell.sample.value_eq]
  have bounds := refinement.reading_between constant cached cached (fun _ _ => ⟨le_rfl, le_rfl⟩)
  have readConstant : refinement.reading constant = maskedWeight model cell.sample := by
    change refinement.reading constant = cached * cell.sample.weight
    rw [cell.sample.weight_eq]
    exact Basic.le_antisymm _ _ bounds.2 bounds.1
  have comparison := refinement.reading_sub_le _ constant (fun point inside => by
    change Fraction.abs ((if clipValue model point ≤ 0 then source point else 0) - cached) ≤ oscillation
    rw [← same]
    exact paid point inside)
  rw [readConstant, ← cell.sample.weight_eq] at comparison
  exact comparison

end ClipCell

namespace ClipObservation

variable {root : Box} {mesh : Mesh root} {original : Observation mesh source}
variable (clip : ClipObservation original model)

/-- Sum the original cached readings of the strictly retained area leaves. -/
@[expose] public def strictTotal : Rational := (clip.cells.map ClipCell.strictWeight).sum

/-- Sum the original cached weak-mask readings on the unresolved contact occurrences. -/
@[expose] public def contactTotal : Rational :=
  (clip.unresolvedCells.map fun cell => ClipCell.maskedWeight model cell.sample).sum

/-- The original weak mask equals strict area plus the actual contact readings in original order. -/
public theorem originalMask_eq_strict_add_contact :
    (original.mask (fun tag => clipValue model tag ≤ 0)).total = clip.strictTotal + clip.contactTotal := by
  rw [clip.originalMask_eq_cells]
  unfold strictTotal contactTotal unresolvedCells
  induction clip.cells with
  | nil =>
    change (0 : Rational) = 0 + 0
    rw [Fraction.Field.zero_add]
  | cons cell tail ih =>
    let weight := fun cell : ClipCell model source => ClipCell.maskedWeight model cell.sample
    let old := (tail.map weight).sum
    let inside := (tail.map ClipCell.strictWeight).sum
    let onBoundary := ((tail.filter ClipCell.unresolved).map weight).sum
    have tailSum : old = inside + onBoundary := ih
    rw [Filter.filter_cons]
    cases contact : cell.unresolved with
    | false =>
      change weight cell + old = cell.strictWeight + inside + onBoundary
      rw [tailSum, show weight cell = cell.strictWeight + 0 from
        cell.maskedWeight_split.trans (by rw [contact]; rfl)]
      ring1
    | true =>
      change weight cell + old = cell.strictWeight + inside + (weight cell + onBoundary)
      rw [tailSum]
      have split : weight cell = cell.strictWeight + weight cell :=
        cell.maskedWeight_split.trans (by rw [contact]; rfl)
      calc
        _ = (cell.strictWeight + weight cell) + (inside + onBoundary) :=
          congrArg (· + (inside + onBoundary)) split
        _ = _ := by ring1

/-- Read an independent clipping mesh on every retained original leaf, in its original order. -/
public def refinedMask (refinement : (cell : ClipCell model source) → Mesh cell.sample.box) : Rational :=
  (clip.cells.map fun cell => cell.maskedReading (refinement cell)).sum

/-- The independent mesh is compared to the original mask with original leaf weights.

This comparison accepts the exact local retagging error for each source
occurrence. It applies to an arbitrary independent partition of each
original box, including contact clipping rectangles and terminal ribbons.
-/
public theorem refinedMask_sub_original_le
    (refinement : (cell : ClipCell model source) → Mesh cell.sample.box)
    (oscillation : ClipCell model source → Rational)
    (paid : ∀ cell ∈ clip.cells, ∀ point, cell.sample.box.Contains point →
      Fraction.abs ((if clipValue model point ≤ 0 then source point else 0) -
        (if clipValue model cell.sample.tag.point ≤ 0 then source cell.sample.tag.point else 0)) ≤ oscillation cell) :
    Fraction.abs (clip.refinedMask refinement - (original.mask fun tag => clipValue model tag ≤ 0).total) ≤
      (clip.cells.map fun cell => cell.sample.weight * oscillation cell).sum := by
  rw [clip.originalMask_eq_cells, refinedMask]
  exact Rat.sum_sub_le _ _ _ clip.cells (fun cell member =>
    cell.maskedReading_sub_weight_le (refinement cell) (oscillation cell) (paid cell member))

end ClipObservation

end Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh
