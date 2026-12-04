module

public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Refinement
public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Observation
public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Boundary
import Purelib.Data.List.Filter
import Purelib.Data.List.Rat.Linear
import Purelib.Geometry.Rational.Box.Subdivision
import Purelib.Data.List.Map
import Purelib.Data.List.Fold
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Tactic.Ring

/-! # Refine uniform mesh readings with the actual original parent-local oscillation -/

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List
open Purelib.Data.List.Rat.Linear (sum_congr sum_le sum_add sum_mul_right)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs

/-- Compare an original tree's reading with its root tag under its original root's oscillation. -/
private theorem reading_sub_anchor_le {box : Box} (mesh : Mesh box) (source : Canonical → Rational)
    (radius : Rational)
    (paid : ∀ point, box.Contains point → Fraction.abs (source point - source box.anchor) ≤ radius) :
    Fraction.abs (mesh.reading source - source box.anchor * Box.Content.boxContent box) ≤
      Box.Content.boxContent box * radius := by
  let constant : Canonical → Rational := fun _ => source box.anchor
  have range := mesh.reading_between constant (source box.anchor) (source box.anchor)
    (fun _ _ => ⟨le_rfl, le_rfl⟩)
  have exactValue : mesh.reading constant = source box.anchor * Box.Content.boxContent box :=
    Basic.le_antisymm _ _ range.2 range.1
  have compared := mesh.reading_sub_le source constant paid
  rw [exactValue] at compared
  exact compared

/-- Add the signed discrepancies of the same two original children. -/
private theorem abs_add_sub_add_le {a b c d first last : Rational}
    (left : Fraction.abs (a - c) ≤ first) (right : Fraction.abs (b - d) ≤ last) :
    Fraction.abs (a + b - (c + d)) ≤ first + last := by
  rw [show a + b - (c + d) = (a - c) + (b - d) by ring1]
  exact (abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct left right)

/-- An arbitrarily fine original midpoint reading is paid by the coarse leaf's own oscillation.

Each finer box has an original coarse parent, with no moved tag. A
charge applies only on its original parent box and is multiplied by
that parent's exact content. No globally continuous bound is required.
-/
public theorem uniform_local_sub_le {root : Box} (source : Canonical → Rational) (oscillation : Box → Rational)
    (localBound : ∀ leaf, leaf.Refines root → ∀ old new, leaf.Contains old → leaf.Contains new →
      Fraction.abs (source new - source old) ≤ oscillation leaf)
    (extra coarse : Nat) {box : Box} (within : box.Refines root) :
    Fraction.abs ((uniform box (extra + coarse)).reading source - (uniform box coarse).reading source) ≤
      (((uniform box coarse).samples source).map (fun sample => sample.weight * oscillation sample.box)).sum := by
  induction coarse generalizing box with
  | zero =>
      change Fraction.abs ((uniform box extra).reading source - source box.anchor * Box.Content.boxContent box) ≤
        Box.Content.boxContent box * oscillation box + 0
      rw [show Box.Content.boxContent box * oscillation box + 0 =
        Box.Content.boxContent box * oscillation box by ring1]
      exact (uniform box extra).reading_sub_anchor_le source (oscillation box) (fun point inside =>
        localBound box within box.anchor point box.contains_anchor inside)
  | succ coarse induction =>
      let x := xMidpoint box
      let y := yMidpoint box
      let hx := xMidpoint_inside box
      let hy := yMidpoint_inside box
      let left := box.verticalLeft x hx
      let right := box.verticalRight x hx
      let ll := left.horizontalLower y hy
      let lu := left.horizontalUpper y hy
      let rl := right.horizontalLower y hy
      let ru := right.horizontalUpper y hy
      have leftIn : left.Refines root := (box.verticalLeft_refines x hx).trans within
      have rightIn : right.Refines root := (box.verticalRight_refines x hx).trans within
      have llIn : ll.Refines root := (left.horizontalLower_refines y hy).trans leftIn
      have luIn : lu.Refines root := (left.horizontalUpper_refines y hy).trans leftIn
      have rlIn : rl.Refines root := (right.horizontalLower_refines y hy).trans rightIn
      have ruIn : ru.Refines root := (right.horizontalUpper_refines y hy).trans rightIn
      let cost (sample : Sample source) := sample.weight * oscillation sample.box
      let old (child : Box) := (uniform child coarse).reading source
      let new (child : Box) := (uniform child (extra + coarse)).reading source
      let word (child : Box) := (uniform child coarse).samples source
      change Fraction.abs ((new ll + new lu + (new rl + new ru)) - (old ll + old lu + (old rl + old ru))) ≤
        ((((word ll ++ word lu) ++ (word rl ++ word ru)).map cost).sum)
      rw [Map.map_append, Map.map_append, Map.map_append,
        Fold.sum_append Fraction.Field.zero_add Fraction.Field.add_assoc,
        Fold.sum_append Fraction.Field.zero_add Fraction.Field.add_assoc,
        Fold.sum_append Fraction.Field.zero_add Fraction.Field.add_assoc]
      exact abs_add_sub_add_le
        (abs_add_sub_add_le (induction llIn) (induction luIn))
        (abs_add_sub_add_le (induction rlIn) (induction ruIn))

/-- The retained coarse and fine observations use their unchanged values and original parent-local charges. -/
public theorem Observation.uniform_local_sub_le {box : Box} {source : Canonical → Rational}
    {coarse fine : Nat} (earlier : Observation (uniform box coarse) source)
    (later : Observation (uniform box fine) source) (ordered : coarse ≤ fine)
    (oscillation : Box → Rational)
    (localBound : ∀ leaf, leaf.Refines box → ∀ old new, leaf.Contains old → leaf.Contains new →
      Fraction.abs (source new - source old) ≤ oscillation leaf) :
    Fraction.abs (later.total - earlier.total) ≤
      (earlier.samples.map fun sample => sample.weight * oscillation sample.box).sum := by
  obtain ⟨extra, actual⟩ := Nat.exists_eq_add_of_le ordered
  rw [earlier.total_reading, later.total_reading, earlier.samples_eq, actual, Nat.add_comm coarse extra]
  exact Mesh.uniform_local_sub_le source oscillation localBound extra coarse box.refines_refl

/-- The original retained leaf weights sum to the exact content of their common source box. -/
private theorem sampleWeights (mesh : Mesh box) (source : Canonical → Rational) :
    ((mesh.samples source).map Sample.weight).sum = Box.Content.boxContent box := by
  induction mesh with
  | leaf tag =>
      change Box.Content.boxContent _ + 0 = _
      ring1
  | @vertical parent coordinate inside left right leftIH rightIH =>
      change (((left.samples source ++ right.samples source).map Sample.weight).sum) = _
      rw [Map.map_append, Fold.sum_append Fraction.Field.zero_add Fraction.Field.add_assoc, leftIH, rightIH]
      exact Box.Content.vertical_content_add parent coordinate inside
  | @horizontal parent coordinate inside lower upper lowerIH upperIH =>
      change (((lower.samples source ++ upper.samples source).map Sample.weight).sum) = _
      rw [Map.map_append, Fold.sum_append Fraction.Field.zero_add Fraction.Field.add_assoc, lowerIH, upperIH]
      exact Box.Content.horizontal_content_add parent coordinate inside

/-- A Boolean selection charges the same original positive or zero weights as its filtered list. -/
private theorem selected_weighted {α : Type} (word : List α) (test : α → Bool)
    (weight : α → Rational) (charge : Rational) :
    (word.map (fun item => if test item then weight item * charge else 0)).sum =
      ((word.filter test).map weight).sum * charge := by
  induction word with
  | nil =>
      change (0 : Rational) = 0 * charge
      ring1
  | cons item remaining ih =>
      cases selected : test item with
      | false =>
          have rejected : ¬test item = true := by
            rw [selected]
            intro impossible
            nomatch impossible
          rw [Filter.filter_cons_of_neg (predicate := test) (head := item) (tail := remaining) rejected]
          change (if test item then weight item * charge else 0) +
            (remaining.map fun current => if test current then weight current * charge else 0).sum = _
          rw [selected, ite_eq_right (by decide +kernel : ¬false = true), ih]
          ring1
      | true =>
          rw [Filter.filter_cons_of_pos (predicate := test) (head := item) (tail := remaining) selected]
          change (if test item then weight item * charge else 0) +
            (remaining.map fun current => if test current then weight current * charge else 0).sum =
            (weight item + ((remaining.filter test).map weight).sum) * charge
          rw [selected, ite_eq_left rfl, ih]
          ring1

/-- Collect the original local charges into a smooth part and the actual once-selected boundary weight.

The original weighted leaf list supplies all charges. Only leaves
meeting the displayed cover consume the additional contact contribution.
-/
public theorem Observation.localBudget_le {box : Box} {mesh : Mesh box} {source : Canonical → Rational}
    (observed : Observation mesh source) (cover : List Box)
    (oscillation : Box → Rational) (smooth jump : Rational)
    (bound : ∀ sample ∈ observed.samples, oscillation sample.box ≤ smooth +
      (if meetsCover sample.box cover then jump else 0)) :
    (observed.samples.map fun sample => sample.weight * oscillation sample.box).sum ≤
      Box.Content.boxContent box * smooth + ((observed.boundarySamples cover).map Sample.weight).sum * jump := by
  let word := observed.samples
  let selected (sample : Sample source) := meetsCover sample.box cover
  let extra (sample : Sample source) := if selected sample then sample.weight * jump else 0
  let weighted (sample : Sample source) := sample.weight * (smooth + (if selected sample then jump else 0))
  have weight (sample : Sample source) : 0 ≤ sample.weight :=
    sample.weight_eq.symm ▸ Box.Content.boxContent_nonneg sample.box
  have paid := sum_le (fun sample => sample.weight * oscillation sample.box) weighted word
    (fun sample member => Arithmetic.mul_le_mul_of_nonneg_left_direct (bound sample member) (weight sample))
  have regroup : (word.map weighted).sum =
      (word.map fun sample => sample.weight * smooth + extra sample).sum := by
    apply sum_congr
    intro item _
    unfold weighted extra
    cases chosen : selected item with
    | false =>
      rw [ite_eq_right (by decide +kernel : ¬false = true), ite_eq_right (by decide +kernel : ¬false = true)]
      ring1
    | true =>
      rw [ite_eq_left rfl, ite_eq_left rfl]
      ring1
  have mass : (word.map Sample.weight).sum = Box.Content.boxContent box := by
    unfold word
    rw [observed.samples_eq]
    exact sampleWeights mesh source
  rw [regroup, sum_add _ _ word, sum_mul_right, mass, selected_weighted word selected Sample.weight jump] at paid
  exact paid

end Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh
