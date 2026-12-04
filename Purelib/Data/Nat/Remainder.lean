module

public import Init.Data.Nat.Div.Basic
import Purelib.Data.Nat.Subtraction

namespace Purelib.Data.Nat.Remainder

/-- Sufficient fuel does not change the core remainder computation.

The positive divisor and retained strict fuel bounds certify both runs of
the same subtraction procedure. -/
private theorem fuel_congr (value divisor firstFuel secondFuel : Nat)
    (positive : 0 < divisor) (firstBound : value < firstFuel)
    (secondBound : value < secondFuel) :
    Nat.modCore.go divisor positive firstFuel value firstBound =
      Nat.modCore.go divisor positive secondFuel value secondBound :=
  match firstFuel, secondFuel with
  | .zero, _ => False.elim (Nat.not_lt_zero value firstBound)
  | _, .zero => False.elim (Nat.not_lt_zero value secondBound)
  | .succ firstFuel, .succ secondFuel =>
    if retained : divisor ≤ value then
      have step (fuel : Nat) (bound : value < fuel.succ) :
          Nat.modCore.go divisor positive fuel.succ value bound =
            Nat.modCore.go divisor positive fuel (value - divisor)
              (Nat.div_rec_fuel_lemma positive retained bound) :=
        dite_eq_left retained
      (step firstFuel firstBound).trans
        ((fuel_congr (value - divisor) divisor firstFuel secondFuel positive
          (Nat.div_rec_fuel_lemma positive retained firstBound)
          (Nat.div_rec_fuel_lemma positive retained secondBound)).trans
          (step secondFuel secondBound).symm)
    else
      have keep (fuel : Nat) (bound : value < fuel.succ) :
          Nat.modCore.go divisor positive fuel.succ value bound = value :=
        dite_eq_right retained
      (keep firstFuel firstBound).trans (keep secondFuel secondBound).symm
termination_by structural firstFuel

/-- The core remainder procedure subtracts a positive divisor when it fits. -/
private theorem core_step (value divisor : Nat) : Nat.modCore value divisor =
    if 0 < divisor ∧ divisor ≤ value then Nat.modCore (value - divisor) divisor
    else value :=
  if positive : 0 < divisor then
    have start (x : Nat) : Nat.modCore x divisor =
        Nat.modCore.go divisor positive x.succ x (Nat.lt_succ_self x) := by
      delta Nat.modCore
      exact dite_eq_left positive
    if retained : divisor ≤ value then
      have take :
          Nat.modCore.go divisor positive value.succ value (Nat.lt_succ_self value) =
            Nat.modCore.go divisor positive value (value - divisor)
              (Nat.div_rec_fuel_lemma positive retained (Nat.lt_succ_self value)) :=
        dite_eq_left retained
      (start value).trans <| take.trans <|
        (fuel_congr (value - divisor) divisor value (value - divisor).succ positive
          (Nat.div_rec_fuel_lemma positive retained (Nat.lt_succ_self value))
          (Nat.lt_succ_self (value - divisor))).trans <|
          (start (value - divisor)).symm.trans (ite_eq_left ⟨positive, retained⟩).symm
    else
      have keep : Nat.modCore.go divisor positive value.succ value (Nat.lt_succ_self value) = value :=
        dite_eq_right retained
      (start value).trans <| keep.trans <| (ite_eq_right (fun condition => retained condition.2)).symm
  else
    have keep : Nat.modCore value divisor = value := by
      delta Nat.modCore
      exact dite_eq_right positive
    keep.trans (ite_eq_right (fun condition => positive condition.1)).symm

/-- The core subtraction procedure agrees with ordinary natural remainder. -/
public theorem core_eq (value divisor : Nat) : Nat.modCore value divisor = value % divisor :=
  match value with
  | .zero =>
      (core_step 0 divisor).trans
        (ite_eq_right (fun condition => Nat.lt_irrefl 0
          (Nat.lt_of_lt_of_le condition.1 condition.2)))
  | .succ value =>
      if retained : divisor ≤ value.succ then
        (ite_eq_left (t := Nat.modCore value.succ divisor) (e := value.succ) retained).symm
      else
        ((core_step value.succ divisor).trans
          (ite_eq_right (fun condition => retained condition.2))).trans
          (ite_eq_right (t := Nat.modCore value.succ divisor) (e := value.succ) retained).symm

/-- Natural remainder takes one subtraction step exactly when the divisor fits.

A positive divisor bounded by the dividend is subtracted once. Otherwise the
remainder equals the dividend, including division by zero. -/
public theorem mod_eq (value divisor : Nat) : value % divisor =
    if 0 < divisor ∧ divisor ≤ value then (value - divisor) % divisor else value := by
  rw [← core_eq value divisor, ← core_eq (value - divisor) divisor]
  exact core_step value divisor

/-- A bounded natural dividend is its own original remainder.

The original subtraction procedure takes no step when its divisor is greater
than the supplied dividend. The equation uses the original total remainder. -/
public theorem mod_eq_of_lt {value divisor : Nat} (bound : value < divisor) :
    value % divisor = value := by
  rw [mod_eq, ite_eq_right (fun condition => Nat.not_le_of_gt bound condition.2)]

/-- Subtracting a bounded divisor preserves the natural remainder. -/
public theorem mod_eq_sub_mod {value divisor : Nat} (retained : divisor ≤ value) :
    value % divisor = (value - divisor) % divisor := by
  cases divisor with
  | zero => rw [Nat.sub_zero]
  | succ divisor => rw [mod_eq, ite_eq_left ⟨Nat.zero_lt_succ divisor, retained⟩]

/-- Adding a displayed divisor multiple preserves the natural remainder.

Each retained multiple contributes one subtraction step to the original
remainder procedure. The tail dividend and its remainder stay unchanged,
including when the divisor is zero. -/
public theorem mul_add_mod (divisor factor tail : Nat) :
    (divisor * factor + tail) % divisor = tail % divisor := by
  induction factor with
  | zero => rw [Nat.mul_zero, Nat.zero_add]
  | succ factor ih =>
      rw [Nat.mul_succ, Nat.add_assoc, Nat.add_comm divisor tail,
        ← Nat.add_assoc, Nat.add_comm (divisor * factor + tail) divisor,
        mod_eq_sub_mod (Nat.le_add_right divisor _), Subtraction.add_sub_cancel_left, ih]

end Purelib.Data.Nat.Remainder
