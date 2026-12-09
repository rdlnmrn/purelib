module

public import Purelib.Calculus.Analytic.ComplexVal.Channel
import Purelib.Calculus.Analytic.ComplexVal.Cursor
public import Purelib.Calculus.Analytic.ComplexVal.Reading
import Purelib.Calculus.Analytic.ComplexVal.CCL
public import Purelib.Approximation.Gaussian.Division.Prepared.Quotient
import Purelib.Approximation.Gaussian.Division.Cancellation
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence
public import Purelib.Approximation.Gaussian.Division.Prepared.Basic
import Purelib.Approximation.Gaussian.Division.Prepared.FromEvidence
import Purelib.Approximation.Gaussian.Enclosure.Ball.Apart.Witness
import Purelib.Data.Rat.Bounds.Quarter
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! Dividing by an analytic scalar with a positive sharp lower modulus. -/

public section
namespace Purelib.Calculus.Analytic.ComplexVal

open Purelib.Approximation.Gaussian
open Purelib.Data.Gaussian
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order

/-- A quarter-radius sharp reading leaves sufficient room to separate its entire process ball. -/
private theorem quarterBall_lt_floor {radius : Rational} (positive : 0 < radius) :
    (radius / 4) ^ 2 / 4 < (radius - radius / 4) ^ 2 / 12 := by
  let u := radius / 4
  have hu : 0 < u := Field.div_pos_direct positive (by decide)
  have scale : radius - u = 3 * u := by
    calc
      _ = u * 4 - u := congrArg (· - u) (Fraction.Field.div_mul_cancel_of_ne radius 4 (by decide)).symm
      _ = _ := by ring1
  apply (Field.lt_div_iff_pos (by decide : (0 : Rational) < 12)).mpr
  change u ^ 2 / 4 * 12 < (radius - u) ^ 2
  rw [scale]
  calc
    _ = (u ^ 2 / 4 * 4) * 3 := by ring1
    _ = u ^ 2 * 3 := congrArg (· * 3) (Fraction.Field.div_mul_cancel_of_ne _ _ (by decide))
    _ < u ^ 2 * 9 := Arithmetic.mul_lt_mul_of_pos_left_direct (Arithmetic.pow_pos_direct hu 2) (by decide)
    _ = _ := by ring1

/-- A positive sharp norm floor separates the entire native ball at one quarter of its radius. -/
def apartBall (x : ComplexVal) {radius : Rational} (positive : 0 < radius) (lower : NormGe x radius) :
    Enclosure.Ball.Apart (x.toChannel.name.process.ball
      (cursorState x.toChannel (radius / 4) (Field.div_pos_direct positive (by decide))).val) := by
  let u := radius / 4
  have hu : 0 < u := Field.div_pos_direct positive (by decide)
  let channel := x.toChannel
  let selected := cursorState channel u hu
  let witness := cursorReading channel u hu 0
  have small := Bounds.Quarter.quarter_lt_self positive
  have floor := ((normGe_ofChannel_toChannel_iff x 0 radius).mpr lower).2 u hu small.le
  have fine := (channel.coherent.ball_radius_le selected.val).trans_lt selected.property
  exact Enclosure.Ball.Apart.Witness.apartBallOfPossibleLower _
    ((radius - u) ^ 2) (Arithmetic.pow_pos_direct (Arithmetic.sub_pos_direct small) 2) witness.val
    (channel.name.process.possible_inside witness.property) floor (fine.trans (quarterBall_lt_floor positive))

/-- Prepare division from the original channel's retained ball and nonzero witness. -/
def prepareDivision (x : ComplexVal) {radius : Rational} (positive : 0 < radius) (lower : NormGe x radius) :
    Division.Prepared x.toChannel := by
  let selected := cursorState x.toChannel (radius / 4) (Field.div_pos_direct positive (by decide))
  let state : Name.Coherent.Refinement.State x.toChannel :=
    ⟨selected.val, 0, fun {_} p => cursorState_persists x.toChannel _ _ p⟩
  exact Division.Prepared.ofBall state _ rfl (apartBall x positive lower)

open Name.Coherent.Arithmetic.Product.Congruence (coherentMul_respects)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Division.Cancellation

/-- Read the native quotient of the numerator and the retained denominator at the requested bit count. -/
def preparedQuotient (numerator : ComplexVal) {denominator : ComplexVal}
    (prepared : Division.Prepared denominator.toChannel) (bits : Nat) : ComplexVal :=
  ofChannel (prepared.quotient numerator.toChannel) bits

/-- The sharp approximation reads the retained quotient cursor at exactly the supplied tolerance and prefix length. -/
theorem preparedQuotient_approx (numerator : ComplexVal) {denominator : ComplexVal}
    (prepared : Division.Prepared denominator.toChannel) (bits : Nat) (eps : Rational) (positive : 0 < eps) :
    (preparedQuotient numerator prepared bits).approx eps positive =
      (cursorReading (prepared.quotient numerator.toChannel) eps positive bits).val := (rfl)

/-- A sharp value is the prepared quotient precisely when its product with the original denominator
recovers the numerator. The same prepared denominator works at every bit count. -/
theorem preparedQuotient_eqv_iff (numerator denominator candidate : ComplexVal)
    (prepared : Division.Prepared denominator.toChannel) (bits : Nat) :
    Eqv (preparedQuotient numerator prepared bits) candidate ↔ Eqv (mul candidate denominator) numerator := by
  let quotient := prepared.quotient numerator.toChannel
  have cancel := coherentDiv_mul_cancel_ofOutput numerator.toChannel prepared.denominator prepared.apart quotient rfl
  have product := (coherentMul_respects candidate.toChannel candidate.toChannel denominator.toChannel
    prepared.denominator (NamedEquivalent.refl _) prepared.equivalent)
  have compared := (toChannel_mul candidate denominator).trans product
  constructor
  · intro same
    have toQuotient := (toChannel_congr same).symm
    have replace := coherentMul_respects candidate.toChannel quotient prepared.denominator prepared.denominator
      toQuotient (NamedEquivalent.refl _)
    exact eqv_trans (eqv_symm (ofChannel_toChannel _ 0)) (ofChannel_eqv (compared.trans (replace.trans cancel)) 0)
  · intro same
    exact ofChannel_eqv (coherentMul_cancel_right prepared.denominator quotient candidate.toChannel prepared.apart
      (cancel.trans ((toChannel_congr same).symm.trans compared))) bits

/-- Equivalent sharp inputs give equivalent quotient readings for independently prepared denominators and bit counts. -/
theorem preparedQuotient_congr {x y d e : ComplexVal} (left : Division.Prepared d.toChannel)
    (right : Division.Prepared e.toChannel) (i j : Nat) (numerators : Eqv x y) (denominators : Eqv d e) :
    Eqv (preparedQuotient x left i) (preparedQuotient y right j) :=
  ofChannel_congr (left.quotient_respects_equivalent right (toChannel_congr denominators)
    (toChannel_congr numerators)) i j

/-- Cancel a common sharp factor using the retained preparation of its original CCL denominator. -/
theorem cancelPreparedLeft {factor x y : ComplexVal} (prepared : Division.Prepared factor.toChannel)
    (same : Eqv (mul factor x) (mul factor y)) : Eqv x y := by
  let numerator := mul factor x
  have first := (preparedQuotient_eqv_iff numerator factor x prepared 0).mpr (mul_comm _ _)
  have second := (preparedQuotient_eqv_iff numerator factor y prepared 0).mpr
    (eqv_trans (mul_comm _ _) (eqv_symm same))
  exact eqv_trans (eqv_symm first) second

end Purelib.Calculus.Analytic.ComplexVal
