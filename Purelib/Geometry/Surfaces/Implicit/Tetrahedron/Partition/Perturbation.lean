module

public import Purelib.Polynomial.Multivariate.Rational.Dense
public import Purelib.Geometry.Surfaces.Implicit.Boundary
import Purelib.Polynomial.Multivariate.Rational.Dense.Kronecker
import Purelib.Data.Fin.Check
import Purelib.Data.List.Filter
import Purelib.Data.List.Flatten
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Rat.List.Minimum
import Purelib.Tactic.Ring
import Purelib.Data.Rat.Fraction.Order.Arithmetic

/-! # Rational grid vertices with fixed original boundary coordinates -/

namespace Purelib.Geometry.Surfaces.Implicit.GridPerturbation

open Purelib.Data.Fin (Check)
open Purelib.Data.List.Filter (mem_filter)
open Purelib.Data.List.Flatten (mem_flatMap)
open Purelib.Data.List.OfFn.Basic (mem_ofFn)
open Purelib.Data.Rat.List.Minimum (positiveMinimum positiveMinimum_le_of_mem positiveMinimum_pos)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate
open Sparse

/-- A coordinate at an original outer endpoint is kept fixed by the perturbation. -/
@[expose] public def fixed (box : Box) (point : Fin 3 → Rational) (axis : Fin 3) : Prop :=
  point axis = box.endpoint axis false ∨ point axis = box.endpoint axis true

/-- The two fixed endpoint comparisons are decidable on the original rational grid. -/
public instance fixedDecidable (box : Box) (point : Fin 3 → Rational) (axis : Fin 3) :
    Decidable (fixed box point axis) := by
  unfold fixed
  infer_instance

/-- The single axis map fixes the original outer endpoints and translates each movable knot. -/
public def coordinate (box : Box) (equation : Sparse Rational 3) (parameter : Rational)
    (axis : Fin 3) (value : Rational) : Rational :=
  if fixed box (fun _ => value) axis then value else value + Kronecker.displacement equation parameter axis

/-- Shift one original grid point while fixing each original box endpoint coordinate. -/
public def point (box : Box) (equation : Sparse Rational 3) (parameter : Rational)
    (original : Fin 3 → Rational) (axis : Fin 3) : Rational :=
  coordinate box equation parameter axis (original axis)

/-- The original point and its axis coordinate use exactly the same map. -/
public theorem point_coordinate (box : Box) (equation : Sparse Rational 3) (parameter : Rational)
    (original : Fin 3 → Rational) (axis : Fin 3) :
    point box equation parameter original axis = coordinate box equation parameter axis (original axis) := (rfl)

/-- The shifted point retains the same original fixed coordinate. -/
public theorem point_fixed (box : Box) (equation : Sparse Rational 3) (parameter : Rational)
    (original : Fin 3 → Rational) {axis : Fin 3} (endpoint : fixed box original axis) :
    point box equation parameter original axis = original axis := by
  have stationary : fixed box (fun _ => original axis) axis := endpoint
  unfold point coordinate
  rw [ite_eq_left stationary]

/-- A movable coordinate shifts by the same displacement for every original grid vertex. -/
public theorem point_moved (box : Box) (equation : Sparse Rational 3) (parameter : Rational)
    (original : Fin 3 → Rational) {axis : Fin 3} (movable : ¬ fixed box original axis) :
    point box equation parameter original axis = original axis + Kronecker.displacement equation parameter axis := by
  have moving : ¬ fixed box (fun _ => original axis) axis := movable
  unfold point coordinate
  rw [ite_eq_right moving]

/-- Pick a bounded common rational perturbation avoiding zeros at every original grid vertex.

The tolerance is within the upper headroom of every movable original
coordinate. The retained boundary check excludes zeros at moved vertices
that still lie on an original face. All other vertices use the same exact
simultaneous translation certificate.
-/
private def selectWithin {equation : Sparse Rational 3} {box : Box} {partition : BoundaryPartition box}
    (boundary : BoundaryInspection equation partition) (ready : boundary.Ready)
    (nonempty : equation.terms ≠ []) (original : List (Fin 3 → Rational))
    (contained : ∀ entry ∈ original, box.Contains entry) (tolerance : Rational) (positive : 0 < tolerance)
    (room : ∀ entry ∈ original, ∀ axis, ¬ fixed box entry axis →
      entry axis + tolerance ≤ (box.axis axis).upper) :
    {parameter : Rational // 0 < parameter ∧ parameter < tolerance ∧
      ∀ entry ∈ original, box.Contains (point box equation parameter entry) ∧
        equation.eval (point box equation parameter entry) ≠ 0 ∧
          ∀ axis, ¬ fixed box entry axis → point box equation parameter entry axis < (box.axis axis).upper} := by
  let movable := fun entry : Fin 3 → Rational => decide (∀ axis, ¬ fixed box entry axis)
  let interior := original.filter movable
  let saved := Kronecker.select equation nonempty interior tolerance positive
  refine ⟨saved.val, saved.property.1, saved.property.2.1, ?_⟩
  intro entry member
  let shifted := point box equation saved.val entry
  have inside : box.Contains shifted := by
    intro axis
    have actual := contained entry member axis
    by_cases endpoint : fixed box entry axis
    · change (box.axis axis).Contains (point box equation saved.val entry axis)
      rw [point_fixed box equation saved.val entry endpoint]
      exact actual
    · have displacement := saved.property.2.2.1 axis
      have lower := Arithmetic.add_le_add_direct (show entry axis ≤ entry axis from le_rfl) displacement.1.le
      rw [add_zero] at lower
      have upper := Arithmetic.add_le_add_direct (show entry axis ≤ entry axis from le_rfl) displacement.2.le
      have allowed := room entry member axis endpoint
      change (box.axis axis).Contains (point box equation saved.val entry axis)
      rw [point_moved box equation saved.val entry endpoint]
      exact ⟨actual.1.trans lower, upper.trans allowed⟩
  have inset (axis : Fin 3) (movable : ¬ fixed box entry axis) :
      point box equation saved.val entry axis < (box.axis axis).upper := by
    rw [point_moved box equation saved.val entry movable]
    exact (Arithmetic.add_lt_add_left_direct (saved.property.2.2.1 axis).2 _).trans_le
      (room entry member axis movable)
  refine ⟨inside, ?_, inset⟩
  cases Check.check (fun axis => ¬ fixed box entry axis) with
  | valid all =>
    have occurrence : entry ∈ interior := mem_filter.mpr ⟨member, decide_eq_true all⟩
    have same := equation.eval_congr shifted (fun axis => entry axis + Kronecker.displacement equation saved.val axis)
      (fun axis => point_moved box equation saved.val entry (all axis))
    intro zero
    exact saved.property.2.2.2 entry occurrence (same.symm.trans zero)
  | invalid axis hit =>
    if endpoint : fixed box entry axis then
      cases endpoint with
      | inl below =>
        have same := (point_fixed box equation saved.val entry (Or.inl below)).trans below
        exact boundary.eval_ne_zero ready axis false ((box.face_contains_iff axis false shifted).mpr ⟨inside, same⟩)
      | inr above =>
        have same := (point_fixed box equation saved.val entry (Or.inr above)).trans above
        exact boundary.eval_ne_zero ready axis true ((box.face_contains_iff axis true shifted).mpr ⟨inside, same⟩)
    else exact (hit endpoint).elim

/-- Exclusion of an original boundary face forces a nonempty original coefficient bank. -/
private theorem equation_nonempty {equation : Sparse Rational 3} {box : Box} {partition : BoundaryPartition box}
    (boundary : BoundaryInspection equation partition) (ready : boundary.Ready) : equation.terms ≠ [] := by
  let face := box.face 0 false
  let corner := fun axis => (face.axis axis).lower
  have inside : face.Contains corner := fun axis => ⟨le_rfl, (face.axis axis).valid⟩
  intro empty
  apply boundary.eval_ne_zero ready 0 false inside
  change Terms.eval corner equation.terms = 0
  rw [empty]
  rfl

/-- The available positive room of a movable coordinate up to its original upper endpoint. -/
private def headroom (box : Box) (entry : Fin 3 → Rational) (axis : Fin 3) : Rational :=
  if fixed box entry axis then 1 else (box.axis axis).upper - entry axis

/-- Every original movable coordinate of an in-box vertex has positive room. -/
private theorem headroom_pos (box : Box) (entry : Fin 3 → Rational) (inside : box.Contains entry) (axis : Fin 3) :
    0 < headroom box entry axis := by
  unfold headroom
  by_cases endpoint : fixed box entry axis
  · rw [ite_eq_left endpoint]
    decide +kernel
  · rw [ite_eq_right endpoint]
    apply Arithmetic.sub_pos_direct
    refine ⟨(inside axis).2, ?_⟩
    intro reverse
    exact endpoint (Or.inr
      ((Basic.le_antisymm _ _ (inside axis).2 reverse).trans (box.endpoint_upper axis).symm))

/-- A common positive rational perturbation avoids exact zeros throughout the original vertex bank.

The retained outer boundary exclusion is reused. The original finite
vertex coordinates determine their own available room. Each movable
coordinate is strictly below its original upper endpoint after the shift.
-/
public def selectWithInterior {equation : Sparse Rational 3} {box : Box} {partition : BoundaryPartition box}
    (boundary : BoundaryInspection equation partition) (ready : boundary.Ready)
    (original : List (Fin 3 → Rational)) (contained : ∀ entry ∈ original, box.Contains entry)
    (tolerance : Rational) (positive : 0 < tolerance) :
    {parameter : Rational // 0 < parameter ∧ parameter < tolerance ∧
      ∀ entry ∈ original, box.Contains (point box equation parameter entry) ∧
        equation.eval (point box equation parameter entry) ≠ 0 ∧
          ∀ axis, ¬ fixed box entry axis → point box equation parameter entry axis < (box.axis axis).upper} := by
  let amounts := fun entry => List.ofFn (headroom box entry)
  let costs := tolerance :: original.flatMap amounts
  let usable := positiveMinimum costs
  have usablePositive : 0 < usable := positiveMinimum_pos costs (fun cost member => by
    change cost ∈ tolerance :: original.flatMap amounts at member
    cases member with
    | head => exact positive
    | tail _ other =>
      obtain ⟨entry, occurrence, coordinate⟩ := mem_flatMap.mp other
      obtain ⟨axis, same⟩ := mem_ofFn.mp coordinate
      exact same ▸ headroom_pos box entry (contained entry occurrence) axis)
  have usableBelow : usable ≤ tolerance := positiveMinimum_le_of_mem (.head _)
  have fits (entry : Fin 3 → Rational) (member : entry ∈ original) (axis : Fin 3)
      (movable : ¬ fixed box entry axis) : entry axis + usable ≤ (box.axis axis).upper := by
    have available : headroom box entry axis ∈ costs :=
      .tail _ (mem_flatMap.mpr ⟨entry, member, mem_ofFn.mpr ⟨axis, rfl⟩⟩)
    have paid : usable ≤ headroom box entry axis := positiveMinimum_le_of_mem available
    unfold headroom at paid
    rw [ite_eq_right movable] at paid
    exact (Arithmetic.add_le_add_direct le_rfl paid).trans_eq (by ring1)
  let saved := selectWithin boundary ready (equation_nonempty boundary ready) original contained
    usable usablePositive fits
  exact ⟨saved.val, saved.property.1, saved.property.2.1.trans_le usableBelow, saved.property.2.2⟩

/-- Select the same positive perturbation with its original contained nonzero vertex guarantees. -/
public def select {equation : Sparse Rational 3} {box : Box} {partition : BoundaryPartition box}
    (boundary : BoundaryInspection equation partition) (ready : boundary.Ready)
    (original : List (Fin 3 → Rational)) (contained : ∀ entry ∈ original, box.Contains entry)
    (tolerance : Rational) (positive : 0 < tolerance) :
    {parameter : Rational // 0 < parameter ∧ parameter < tolerance ∧
      ∀ entry ∈ original, box.Contains (point box equation parameter entry) ∧
        equation.eval (point box equation parameter entry) ≠ 0} :=
  let saved := selectWithInterior boundary ready original contained tolerance positive
  ⟨saved.val, saved.property.1, saved.property.2.1, fun entry member =>
    let read := saved.property.2.2 entry member
    ⟨read.1, read.2.1⟩⟩

end Purelib.Geometry.Surfaces.Implicit.GridPerturbation
