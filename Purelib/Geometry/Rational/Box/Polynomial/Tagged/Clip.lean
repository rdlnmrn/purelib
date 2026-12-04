module

public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Mask
public import Purelib.Polynomial.Multivariate.Rational.Enclosure
public import Purelib.Geometry.Plane.Point.Basic
-- The comparison consumes the original masked samples at their original weights.
import Purelib.Data.List.Filter
import Purelib.Data.List.Map
import Purelib.Data.List.Rat.Linear
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Tactic.Ring

/-! # Certified polynomial clips of an original tagged rectangle -/

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs
open Interval (Bounds)
open Purelib.Data.List
open Purelib.Geometry.Plane (Point)
open Purelib.Polynomial.Multivariate (Sparse)

/-- Evaluate the original planar clipping polynomial at a mesh coordinate. -/
@[expose] public def clipValue (model : Sparse Rational 2) (tag : Canonical) : Rational :=
  model.eval (⟨tag.re, tag.im⟩ : Point Rational).environment

/-- The planar coordinate box used for each sparse coefficient enclosure. -/
@[expose] public def clipCoordinates (box : Box) (index : Fin 2) : Bounds :=
  if index.val = 0 then ⟨box.xLower, box.xUpper, box.x_valid⟩ else ⟨box.yLower, box.yUpper, box.y_valid⟩

/-- The conservative exact rational range on the original leaf. -/
@[expose] public def clipRange (model : Sparse Rational 2) (box : Box) : Bounds := model.enclose (clipCoordinates box)

/-- Every admitted leaf point reads inside each exact retained coordinate interval. -/
public theorem clipCoordinates_mem {box : Box} {tag : Canonical} (inside : box.Contains tag) (index : Fin 2) :
    (clipCoordinates box index).Contains ((⟨tag.re, tag.im⟩ : Point Rational).environment index) := by
  refine Fin.cases ?_ (Fin.cases ?_ (fun impossible => Fin.elim0 impossible)) index
  · exact ⟨inside.1, inside.2.1⟩
  · exact ⟨inside.2.2.1, inside.2.2.2⟩

/-- The original clip reading at every point in the leaf belongs to the computed range. -/
private theorem clipValue_mem_range (model : Sparse Rational 2) {box : Box} {tag : Canonical}
    (inside : box.Contains tag) : (clipRange model box).Contains (clipValue model tag) :=
  model.eval_mem_enclose _ _ (clipCoordinates_mem inside)

set_option genInjectivity false in
/-- A certified strict side, or an interval that still contains the clipping level. -/
public inductive ClipSide (range : Bounds)
  | inside (negative : range.upper < 0)
  | outside (positive : 0 < range.lower)
  | contact (possible : range.Contains 0)

/-- Classify a conservative range using only its two cut endpoints. -/
private def classifyClip (range : Bounds) : ClipSide range :=
  if negative : range.upper < 0 then .inside negative
  else if positive : 0 < range.lower then .outside positive
  else .contact ⟨Arithmetic.le_of_not_gt_direct positive, Arithmetic.le_of_not_gt_direct negative⟩

set_option genInjectivity false in
/-- One original tagged sample with its certified planar clipping range retained.

The clipping range concerns every original point of the same leaf, while
the cached signed area value and weight remain those of its original tag.
-/
public structure ClipCell (model : Sparse Rational 2) (source : Canonical → Rational) where
  /-- The original weighted leaf occurrence, including its retained source value. -/
  sample : Sample source
  /-- The rational range computed on that very leaf. -/
  range : Bounds
  /-- The range is the sparse coefficient evaluation of the original clipping polynomial. -/
  range_eq : range = clipRange model sample.box
  /-- The certified side or ambiguous contact of the original level on this range. -/
  side : ClipSide range

namespace ClipCell

variable {model : Sparse Rational 2} {source : Canonical → Rational}

/-- Compute the span once and retain the corresponding side in the same original leaf. -/
public def ofSample (model : Sparse Rational 2) (sample : Sample source) : ClipCell model source :=
  let range := clipRange model sample.box
  ⟨sample, range, rfl, classifyClip range⟩

/-- Every point on the same original leaf reads inside the retained classification interval. -/
public theorem contains_value (cell : ClipCell model source) {tag : Canonical}
    (inside : cell.sample.box.Contains tag) : cell.range.Contains (clipValue model tag) :=
  cell.range_eq.symm ▸ clipValue_mem_range model inside

/-- Flag precisely the cells whose certified interval may still touch the level. -/
@[expose] public def unresolved (cell : ClipCell model source) : Bool :=
  match cell.side with
  | .contact _ => true
  | .inside _ | .outside _ => false

/-- Every true contact point belongs to an unresolved leaf. -/
public theorem unresolved_of_zero (cell : ClipCell model source) {tag : Canonical}
    (inside : cell.sample.box.Contains tag) (zero : clipValue model tag = 0) : cell.unresolved = true := by
  have contact := zero ▸ cell.contains_value inside
  unfold unresolved
  cases cell.side with
  | contact _ => rfl
  | inside negative => exact False.elim ((negative.trans_le contact.2).false)
  | outside positive => exact False.elim ((positive.trans_le contact.1).false)

/-- Count the actual signed source on every leaf certified entirely in the weak clip. -/
@[expose] public def interior (cell : ClipCell model source) : Rational :=
  match cell.side with
  | .inside _ => cell.sample.weighted
  | .outside _ => 0
  | .contact _ => if cell.range.upper ≤ 0 then cell.sample.weighted else 0

/-- A discarded ambiguous contribution keeps its actual original value and weight. -/
@[expose] public def omission (cell : ClipCell model source) : Rational :=
  if cell.unresolved then
    if cell.range.upper ≤ 0 then 0 else Fraction.abs cell.sample.weighted
  else 0

/-- Read the exact original source at the same tag if its true weak clip holds. -/
@[expose] public def maskedWeight (model : Sparse Rational 2) (sample : Sample source) : Rational :=
  (if clipValue model sample.tag.point ≤ 0 then sample.value else 0) * sample.weight

/-- Only the genuine original ambiguous cells can change the signed clipped reading. -/
private theorem omission_paid (cell : ClipCell model source) :
    Fraction.abs (maskedWeight model cell.sample - cell.interior) ≤ cell.omission := by
  have range := cell.contains_value cell.sample.tag.inside
  have exactKept : cell.sample.value * cell.sample.weight - cell.sample.weighted = 0 := by
    unfold Sample.weighted
    ring1
  unfold maskedWeight interior omission unresolved
  cases cell.side with
  | inside negative =>
    rw [ite_eq_left (range.2.trans negative.le)]
    change Fraction.abs (cell.sample.value * cell.sample.weight - cell.sample.weighted) ≤ 0
    rw [exactKept]
    decide +kernel
  | outside positive =>
    rw [ite_eq_right (fun kept => (positive.trans_le (range.1.trans kept)).false),
      Fraction.Field.zero_mul_direct]
    change Fraction.abs ((0 : Rational) - 0) ≤ 0
    decide +kernel
  | contact _ =>
    change Fraction.abs (((if clipValue model cell.sample.tag.point ≤ 0 then cell.sample.value else 0) *
      cell.sample.weight) - (if cell.range.upper ≤ 0 then cell.sample.weighted else 0)) ≤
        (if cell.range.upper ≤ 0 then 0 else Fraction.abs cell.sample.weighted)
    by_cases inside : cell.range.upper ≤ 0
    · rw [ite_eq_left (range.2.trans inside), ite_eq_left inside, ite_eq_left inside, exactKept]
      decide +kernel
    · rw [ite_eq_right inside, ite_eq_right inside]
      by_cases kept : clipValue model cell.sample.tag.point ≤ 0
      · rw [ite_eq_left kept]
        exact (show cell.sample.value * cell.sample.weight - 0 = cell.sample.weighted by
          unfold Sample.weighted
          ring1) ▸ (le_refl (Fraction.abs (cell.sample.value * cell.sample.weight - 0)))
      · rw [ite_eq_right kept, Fraction.Field.zero_mul_direct, show (0 : Rational) - 0 = 0 by decide +kernel,
          show Fraction.abs (0 : Rational) = 0 by decide +kernel]
        exact Arithmetic.abs_nonneg_direct _

end ClipCell

set_option genInjectivity false in
/-- The exact sign observation of an original mesh and signed source.

The ordered cells wrap the same retained mesh occurrences. They own the
new interval evidence without changing the original mesh, tags or values.
-/
public structure ClipObservation {root : Box} {mesh : Mesh root} {source : Canonical → Rational}
    (original : Observation mesh source) (model : Sparse Rational 2) where
  /-- The same original leaf occurrences with the computed classification. -/
  cells : List (ClipCell model source)
  /-- Every original observation occurrence supplies exactly one cell in the same order. -/
  cells_eq : cells = original.samples.map (ClipCell.ofSample model)

/-- Classify every retained box of the exact original signed observation. -/
public def Observation.clip {root : Box} {mesh : Mesh root} {source : Canonical → Rational}
    (original : Observation mesh source) (model : Sparse Rational 2) : ClipObservation original model :=
  ⟨original.samples.map (ClipCell.ofSample model), rfl⟩

namespace ClipObservation

variable {root : Box} {mesh : Mesh root} {source : Canonical → Rational}
variable {original : Observation mesh source} {model : Sparse Rational 2}
variable (saved : ClipObservation original model)

/-- The certified inside leaves contribute their original signed weighted values. -/
public def interiorTotal : Rational := (saved.cells.map ClipCell.interior).sum

/-- The unresolved original occurrences keep their original boxes, tags, signed values and ranges. -/
@[expose] public def unresolvedCells : List (ClipCell model source) := saved.cells.filter ClipCell.unresolved

/-- The original content of the unresolved leaves, counted once per retained occurrence. -/
public def unresolvedContent : Rational :=
  (saved.unresolvedCells.map fun cell => cell.sample.weight).sum

/-- A symmetric remainder radius on the actual original signed contributions. -/
public def omissionBound : Rational := (saved.cells.map ClipCell.omission).sum

/-- The original omitted weights use only the retained unresolved cell word. -/
private theorem sum_omission_le (cells : List (ClipCell model source)) (ceiling : Rational)
    (bounded : ∀ cell ∈ cells.filter ClipCell.unresolved, Fraction.abs cell.sample.value ≤ ceiling) :
    (cells.map ClipCell.omission).sum ≤
      ((cells.filter ClipCell.unresolved).map fun cell => cell.sample.weight).sum * ceiling := by
  induction cells with
  | nil =>
    change (0 : Rational) ≤ 0 * ceiling
    rw [Fraction.Field.zero_mul_direct]
  | cons cell tail ih =>
    have tailBound := ih (fun entry member =>
      bounded entry (Filter.mem_filter.mpr
        ⟨List.mem_cons_of_mem cell (Filter.mem_filter.mp member).1, (Filter.mem_filter.mp member).2⟩))
    rw [Filter.filter_cons]
    cases resolved : cell.unresolved with
    | false =>
      change cell.omission + (tail.map ClipCell.omission).sum ≤ _
      rw [ClipCell.omission, resolved, ite_eq_right (by decide +kernel : ¬ false = true), Fraction.Field.zero_add]
      exact tailBound
    | true =>
      have member : cell ∈ (cell :: tail).filter ClipCell.unresolved :=
        Filter.mem_filter.mpr ⟨List.mem_cons_self, resolved⟩
      have weight : 0 ≤ cell.sample.weight := cell.sample.weight_eq.symm ▸ Box.Content.boxContent_nonneg _
      have entryBound : Fraction.abs cell.sample.weighted ≤ cell.sample.weight * ceiling := by
        rw [Sample.weighted, abs_mul_direct, abs_of_nonnegative weight]
        exact (Arithmetic.mul_le_mul_of_nonneg_right_direct (bounded cell member) weight).trans_eq (by ring1)
      change cell.omission + (tail.map ClipCell.omission).sum ≤
        (cell.sample.weight + ((tail.filter ClipCell.unresolved).map fun entry => entry.sample.weight).sum) * ceiling
      have entry : cell.omission ≤ cell.sample.weight * ceiling := by
        rw [ClipCell.omission, resolved, ite_eq_left rfl]
        by_cases inside : cell.range.upper ≤ 0
        · rw [ite_eq_left inside]
          exact (Arithmetic.abs_nonneg_direct _).trans entryBound
        · rw [ite_eq_right inside]
          exact entryBound
      exact (Arithmetic.add_le_add_direct entry tailBound).trans_eq (by ring1)

/-- A uniform ceiling pays the actual original omitted mass of the unresolved leaves. -/
public theorem omissionBound_le_content (ceiling : Rational)
    (bounded : ∀ cell ∈ saved.unresolvedCells, Fraction.abs cell.sample.value ≤ ceiling) :
    saved.omissionBound ≤ saved.unresolvedContent * ceiling :=
  sum_omission_le saved.cells ceiling bounded

/-- All actual zeros in the original rectangle lie on the retained unresolved support. -/
public theorem zero_covered {tag : Canonical} (inside : root.Contains tag) (zero : clipValue model tag = 0) :
    ∃ cell ∈ saved.unresolvedCells, cell.sample.box.Contains tag := by
  obtain ⟨sample, member, contained⟩ := mesh.coveringSample source inside
  let cell := ClipCell.ofSample model sample
  have old : cell ∈ saved.cells := by
    rw [saved.cells_eq]
    exact Map.mem_map.mpr ⟨sample, original.samples_eq.symm ▸ member, rfl⟩
  exact ⟨cell, Filter.mem_filter.mpr ⟨old, cell.unresolved_of_zero contained zero⟩, contained⟩

/-- The original clipped total reads each retained leaf at its original cached tag. -/
public theorem originalMask_eq_cells :
    (original.mask (fun tag => clipValue model tag ≤ 0)).total =
      (saved.cells.map fun cell => ClipCell.maskedWeight model cell.sample).sum := by
  unfold Observation.mask
  rw [saved.cells_eq]
  change ((original.samples.map _).map Sample.weighted).sum = ((original.samples.map _).map _).sum
  rw [Map.map_map, Map.map_map]
  exact Rat.Linear.sum_congr _ _ _ (fun _ _ => rfl)

/-- The retained original tag mask differs from the certified interior only by the actual uncertain contributions. -/
public theorem originalMask_sub_interior_le :
    Fraction.abs ((original.mask (fun tag => clipValue model tag ≤ 0)).total - saved.interiorTotal) ≤
      saved.omissionBound := by
  rw [saved.originalMask_eq_cells]
  unfold interiorTotal omissionBound
  induction saved.cells with
  | nil =>
    change Fraction.abs (0 - 0 : Rational) ≤ 0
    decide +kernel
  | cons cell rest ih =>
    change Fraction.abs ((ClipCell.maskedWeight model cell.sample +
      (rest.map fun entry => ClipCell.maskedWeight model entry.sample).sum) -
      (cell.interior + (rest.map ClipCell.interior).sum)) ≤ cell.omission + (rest.map ClipCell.omission).sum
    rw [show ∀ a b c d : Rational, (a + b) - (c + d) = (a - c) + (b - d) from fun a b c d => by ring1]
    exact (abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct cell.omission_paid ih)

set_option genInjectivity false in
/-- The original finite clip request is paid or needs further sign refinement. -/
public inductive Outcome (budget : Rational)
  | paid (within : saved.omissionBound ≤ budget)
  | unresolved (exceeds : budget < saved.omissionBound)

/-- Check the omission radius on the exact retained attempt against a supplied positive budget. -/
public def request (budget : Rational) (_positive : 0 < budget) : Outcome saved budget :=
  if within : saved.omissionBound ≤ budget then .paid within
  else .unresolved (Arithmetic.lt_of_not_ge_direct within)

end ClipObservation

end Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh
