module

public import Purelib.LinearAlgebra.Coordinates3.Vector.Rational
import Purelib.Data.List.Map
import Purelib.Data.List.Search
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.List.Maximum
import Purelib.Data.Rat.List.Minimum
import Purelib.Tactic.Ring

/-! # Rational directions transverse to finite normal inventories -/

namespace Purelib.LinearAlgebra.Coordinates3.Vector.Rational

open Purelib.Data.List
open Purelib.Data.Rat.Bounds.Abs (abs_mul_direct abs_pos_direct abs_of_nonnegative abs_of_nonpositive)
open Purelib.Data.Rat.Fraction renaming Rational → Scalar, abs → ratAbs
open Purelib.Data.Rat.Fraction.Field (div_mul_cancel_of_ne mul_right_cancel_of_ne mul_one_direct
  zero_mul_direct mul_ne_zero_direct)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.List.Maximum (nonnegativeMaximum le_nonnegativeMaximum_of_mem)
open Purelib.Data.Rat.List.Minimum (positiveMinimum positiveMinimum_pos positiveMinimum_le_of_mem)

/-- The direction crosses every nonzero normal in this exact finite inventory. -/
public abbrev TransverseTo (normals : List (Vector Scalar)) (ray : Vector Scalar) : Prop :=
  ∀ normal ∈ normals, normal ≠ ⟨0, 0, 0⟩ → normal.dot ray ≠ 0

/-- One above the nonnegative maximum lies strictly above every retained value. -/
private theorem lt_above {values : List Scalar} {point : Scalar} (member : point ∈ values) :
    point < nonnegativeMaximum values + 1 := by
  have translated := Arithmetic.add_lt_add_left_direct (by decide : (0 : Scalar) < 1) (nonnegativeMaximum values)
  have wider : nonnegativeMaximum values < nonnegativeMaximum values + 1 := by
    rw [_root_.add_zero] at translated
    exact translated
  exact (le_nonnegativeMaximum_of_mem member).trans_lt wider

/-- A nonconstant affine function cannot vanish above its sole rational root. -/
private theorem affine_ne_zero {term coefficient time : Scalar} (nonzero : coefficient ≠ 0)
    (above : -(term / coefficient) < time) : term + coefficient * time ≠ 0 := by
  intro zero
  have exactTerm : time * coefficient = -term := by
    calc
      time * coefficient = (term + coefficient * time) - term := by ring1
      _ = -term := by rw [zero]; ring1
  have root : (-(term / coefficient)) * coefficient = -term := by
    calc
      (-(term / coefficient)) * coefficient = -((term / coefficient) * coefficient) := by ring1
      _ = -term := by rw [div_mul_cancel_of_ne _ _ nonzero]
  exact above.ne (mul_right_cancel_of_ne nonzero (root.trans exactTerm.symm))

/-- The second direction coordinate avoids the root from the first two normal coordinates. -/
private def transverseSecond (normals : List (Vector Scalar)) : Scalar :=
  nonnegativeMaximum (normals.map fun normal => -(normal.t / normal.r)) + 1

/-- The third direction coordinate avoids the remaining affine roots. -/
private def transverseThird (normals : List (Vector Scalar)) (second : Scalar) : Scalar :=
  nonnegativeMaximum (normals.map fun normal => -((normal.t + normal.r * second) / normal.s)) + 1

/-- Select one exact rational direction transverse to every nonzero listed normal.

The first component is one. Two bounded maxima choose the remaining
components above all relevant roots. Zero normals impose no constraint.
-/
public def transverseDirection (normals : List (Vector Scalar)) :
    {ray : Vector Scalar // TransverseTo normals ray} := by
  let second := transverseSecond normals
  let third := transverseThird normals second
  refine ⟨⟨1, second, third⟩, ?_⟩
  intro normal member nonzero
  change normal.t * 1 + normal.r * second + normal.s * third ≠ 0
  rw [mul_one_direct]
  by_cases last : normal.s = 0
  · rw [last, zero_mul_direct, _root_.add_zero]
    by_cases middle : normal.r = 0
    · rw [middle, zero_mul_direct, _root_.add_zero]
      exact fun first => nonzero (Vector.ext first middle last)
    · exact affine_ne_zero middle (lt_above (Map.mem_map_of_mem member))
  · exact affine_ne_zero last (lt_above (Map.mem_map_of_mem member))

/-- A positive step allowance for one retained slope and its actual perturbation rate. -/
private def stepAllowance (slope rate : Scalar) : Scalar :=
  if slope = 0 then 1 else min 1 (ratAbs slope / (ratAbs rate + 1))

/-- Every listed allowance is positive, including an exactly parallel base direction. -/
private theorem stepAllowance_pos (slope rate : Scalar) : 0 < stepAllowance slope rate := by
  unfold stepAllowance
  by_cases zero : slope = 0
  · rw [ite_eq_left zero]
    decide
  · rw [ite_eq_right zero]
    exact Basic.lt_min (by decide) (Field.div_pos_direct (abs_pos_direct zero)
      (Arithmetic.add_pos_of_nonneg_of_pos_direct (Arithmetic.abs_nonneg_direct _) (by decide)))

/-- A common positive step fits all the actual original slope allowances. -/
private def commonStep (normals : List (Vector Scalar)) (base ray : Vector Scalar) : Scalar :=
  positiveMinimum (normals.map fun normal => stepAllowance (normal.dot base) (normal.dot ray))

/-- The common step is positive because all retained original allowances are positive. -/
private theorem commonStep_pos (normals : List (Vector Scalar)) (base ray : Vector Scalar) :
    0 < commonStep normals base ray := by
  apply positiveMinimum_pos
  intro allowance occurrence
  obtain ⟨normal, _, read⟩ := Map.mem_map.mp occurrence
  exact read ▸ stepAllowance_pos (normal.dot base) (normal.dot ray)

/-- The retained positive step displaces a nonzero slope by less than its magnitude. -/
private theorem commonStep_error {normals : List (Vector Scalar)} {normal : Vector Scalar} (member : normal ∈ normals)
    (base ray : Vector Scalar) (nonzero : normal.dot base ≠ 0) :
    ratAbs (commonStep normals base ray * normal.dot ray) < ratAbs (normal.dot base) := by
  have capped := positiveMinimum_le_of_mem
    (Map.mem_map_of_mem (f := fun normal => stepAllowance (normal.dot base) (normal.dot ray)) member)
  change commonStep normals base ray ≤ stepAllowance (normal.dot base) (normal.dot ray) at capped
  rw [stepAllowance, ite_eq_right nonzero] at capped
  rw [abs_mul_direct, abs_of_nonnegative (commonStep_pos normals base ray).le, _root_.mul_comm]
  exact (Arithmetic.mul_le_mul_of_nonneg_left_direct capped (Arithmetic.abs_nonneg_direct _)).trans_lt
    (Field.mul_min_one_div_lt (Arithmetic.abs_nonneg_direct _) (abs_pos_direct nonzero))

/-- A small signed displacement keeps the sign of the original positive scalar. -/
private theorem positive_after {value delta : Scalar} (positive : 0 < value)
    (small : ratAbs delta < ratAbs value) : 0 < value + delta := by
  rw [abs_of_nonnegative positive.le] at small
  have lower : -delta < value := (Basic.le_max_right delta (-delta)).trans_lt small
  exact (show (0 : Scalar) = -delta + delta by ring1).trans_lt (Arithmetic.add_lt_add_right_direct lower delta)

/-- A small signed displacement keeps the sign of the original negative scalar. -/
private theorem negative_after {value delta : Scalar} (negative : value < 0)
    (small : ratAbs delta < ratAbs value) : value + delta < 0 := by
  rw [abs_of_nonpositive negative.le] at small
  have upper : delta < -value := (Basic.le_max_left delta (-delta)).trans_lt small
  exact (Arithmetic.add_lt_add_left_direct upper value).trans_eq (by ring1)

/-- Test a normal for which the original direction has a removable parallelism. -/
private def parallel (base normal : Vector Scalar) : Bool := decide (normal ≠ ⟨0, 0, 0⟩ ∧ normal.dot base = 0)

/-- A finite transverse perturbation preserves all already strict original slope signs. -/
public abbrev PreservesSlopeSigns (normals : List (Vector Scalar)) (base direction : Vector Scalar) : Prop :=
  ∀ normal ∈ normals, (0 < normal.dot base → 0 < normal.dot direction) ∧
    (normal.dot base < 0 → normal.dot direction < 0)

/-- Keep a transverse base direction, or perturb it along a common certified ray.

The bounded positive step keeps every existing nonzero slope's sign.
Each original zero slope against a nonzero normal becomes nonzero.
-/
public def perturbTransverse (normals : List (Vector Scalar)) (ray : {ray : Vector Scalar // TransverseTo normals ray})
    (base : Vector Scalar) : {direction : Vector Scalar //
      TransverseTo normals direction ∧ PreservesSlopeSigns normals base direction} :=
  match checked : normals.find? (parallel base) with
  | none =>
    have clear : TransverseTo normals base := fun normal member nonzero zero => by
      have failed := Search.find?_eq_none.mp checked normal member
      rw [parallel, decide_eq_true ⟨nonzero, zero⟩] at failed
      nomatch failed
    ⟨base, clear, fun _ _ => ⟨id, id⟩⟩
  | some _ =>
    let step := commonStep normals base ray.val
    let next := base.add (ray.val.scale step)
    have changed (normal : Vector Scalar) : normal.dot next = normal.dot base + step * normal.dot ray.val := by
      unfold next
      rw [Vector.dot_add_right, Vector.dot_scale_right]
    have stable : PreservesSlopeSigns normals base next := fun normal member =>
      ⟨fun positive => (changed normal).symm ▸ positive_after positive
        (commonStep_error member base ray.val positive.ne.symm),
       fun negative => (changed normal).symm ▸ negative_after negative
        (commonStep_error member base ray.val negative.ne)⟩
    ⟨next, fun normal member nonzero => by
      rcases lt_trichotomy (normal.dot base) 0 with negative | zero | positive
      · exact ((stable normal member).2 negative).ne
      · rw [changed, zero, _root_.zero_add]
        exact mul_ne_zero_direct (commonStep_pos normals base ray.val).ne.symm
          (ray.property normal member nonzero)
      · exact ((stable normal member).1 positive).ne.symm, stable⟩

/-- A base already transverse on the whole original inventory is returned unchanged. -/
public theorem perturbTransverse_eq_base (normals : List (Vector Scalar))
    (ray : {ray : Vector Scalar // TransverseTo normals ray}) (base : Vector Scalar)
    (transverse : TransverseTo normals base) :
    (perturbTransverse normals ray base).val = base := by
  unfold perturbTransverse
  split
  · rfl
  · rename_i normal found
    have accepts := Search.find?_eq_some_accepts_certificate found
    have inside := Search.find?_eq_some_mem_certificate found
    unfold parallel at accepts
    have read := of_decide_eq_true accepts
    exact (transverse normal inside read.1 read.2).elim

end Purelib.LinearAlgebra.Coordinates3.Vector.Rational
