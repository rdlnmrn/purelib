module

public import Purelib.Polynomial.Ascending.Rational.Reciprocal
import Purelib.Polynomial.Ascending.Integer.Packing
import Init.Data.Nat.Bitwise.Basic
import Purelib.Data.Nat.BitWidth
import Purelib.Data.Nat.Multiplication
import Purelib.Data.Int.Arithmetic
import Purelib.Data.Int.Division
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Data.Nat.LCM
import Purelib.Data.Nat.Division
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Cast
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-! # Exact finite reciprocal prefixes with a shared integer denominator -/

namespace Purelib.Polynomial.Ascending.Rational.Reciprocal

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Nat
open Purelib.Polynomial.Ascending.Integer.Basic
open Purelib.Polynomial.Ascending.Rational.Basic (CoefficientPolynomial)

/-- Read one integer numerator by its common positive denominator. -/
private def fraction (denominator : Nat) (numerator : Int) : Rational :=
  Fraction.Cast.fromInt numerator / Fraction.Cast.fromInt (denominator : Int)

/-- The executable integer casts are the original finite rational casts. -/
private theorem fraction_eq (denominator : Nat) (numerator : Int) :
    fraction denominator numerator = (numerator : Rational) / (denominator : Rational) := by
  unfold fraction
  rewrite [← Fraction.Cast.intCast_eq_fromInt, ← Fraction.Cast.natCast_eq_fromInt]
  rfl

/-- Decode the exact complete ascending table, preserving its length and zeros. -/
private def decode (denominator : Nat) (numerators : List Int) : List Rational :=
  numerators.map (fraction denominator)

/-- Producing an integer zero coefficient gives the exact rational zero. -/
private theorem fraction_zero (denominator : Nat) : fraction denominator 0 = 0 := by
  rewrite [fraction_eq, Fraction.Field.div_eq_mul_inv_direct]
  exact Fraction.Field.zero_mul_direct _

/-- A common denominator may be multiplied by any positive factor and still read the same coefficient. -/
private theorem fraction_scale (factor denominator : Nat) (positive : 0 < factor) (numerator : Int) :
    fraction (factor * denominator) ((factor : Int) * numerator) = fraction denominator numerator := by
  rewrite [fraction_eq, fraction_eq, Fraction.Cast.intCast_mul_direct, Fraction.Cast.natCast_mul_direct]
  have factorCast : (((factor : Int) : Rational)) = (factor : Rational) :=
    (Fraction.Cast.intCast_eq_fromInt _).trans (Fraction.Cast.natCast_eq_fromInt _).symm
  rewrite [factorCast, ← Fraction.Field.div_mul_div_direct]
  have same : (factor : Rational) / (factor : Rational) = 1 :=
    (Fraction.Field.div_eq_mul_inv_direct _ _).trans
      (Fraction.Field.mul_inv_cancel _ (Fraction.Cast.Order.natCast_pos_direct positive).ne')
  rewrite [same, Fraction.Field.one_mul]
  rfl

/-- Scaling the exact integer table and its denominator preserves all original coefficient readings. -/
private theorem decode_scale (factor denominator : Nat) (positive : 0 < factor) :
    ∀ numerators : List Int,
      decode (factor * denominator) (Certificate.scale (factor : Int) numerators) = decode denominator numerators
  | [] => rfl
  | head :: tail => by
    change fraction (factor * denominator) ((factor : Int) * head) :: _ = fraction denominator head :: _
    exact congrArg₂ List.cons (fraction_scale factor denominator positive head)
      (decode_scale factor denominator positive tail)

/-- The raw common-denominator integer addition reads the same original pair of rational heads. -/
private theorem fraction_add (denominator : Nat) (first last : Int) :
    fraction denominator (first + last) = fraction denominator first + fraction denominator last := by
  rewrite [fraction_eq, fraction_eq, fraction_eq, Fraction.Cast.intCast_add_direct,
    Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- Padded integer addition reads the same original rational table, including unmatched tails. -/
private theorem decode_add (denominator : Nat) (first last : List Int) :
    decode denominator (Certificate.add first last) =
      Basic.addCoefficients (decode denominator first) (decode denominator last) := by
  induction first generalizing last with
  | nil => rfl
  | cons head tail ih =>
    cases last with
    | nil => rfl
    | cons other rest =>
      change fraction denominator (head + other) :: _ =
        (fraction denominator head + fraction denominator other) :: _
      exact congrArg₂ List.cons (fraction_add denominator head other) (ih rest)

/-- An original coefficient product reads the exact scaled integer product. -/
private theorem fraction_mul (firstDen lastDen : Nat) (first last : Int) :
    fraction (firstDen * lastDen) (first * last) = fraction firstDen first * fraction lastDen last := by
  rewrite [fraction_eq, fraction_eq, fraction_eq, Fraction.Cast.intCast_mul_direct, Fraction.Cast.natCast_mul_direct]
  exact (Fraction.Field.div_mul_div_direct _ _ _ _).symm

/-- Scaling each integer table entry reads the same rational convolution summand. -/
private theorem decode_times (firstDen lastDen : Nat) (head : Int) : ∀ last : List Int,
    decode (firstDen * lastDen) (Certificate.scale head last) =
      (decode lastDen last).map (fraction firstDen head * ·)
  | [] => rfl
  | coefficient :: tail => by
    change fraction (firstDen * lastDen) (head * coefficient) :: _ =
      (fraction firstDen head * fraction lastDen coefficient) :: _
    exact congrArg₂ List.cons (fraction_mul firstDen lastDen head coefficient) (decode_times firstDen lastDen head tail)

/-- Integer convolution over a common denominator reads the literal original rational convolution. -/
private theorem decode_mul (firstDen lastDen : Nat) (first last : List Int) :
    decode (firstDen * lastDen) (Certificate.mul first last) =
      Basic.mulCoefficients (decode firstDen first) (decode lastDen last) := by
  induction first with
  | nil => rfl
  | cons head tail ih =>
    change decode (firstDen * lastDen) (Certificate.add (Certificate.scale head last)
      (0 :: Certificate.mul tail last)) = Basic.addCoefficients
        ((decode lastDen last).map (fraction firstDen head * ·))
        (0 :: Basic.mulCoefficients (decode firstDen tail) (decode lastDen last))
    have shifted : decode (firstDen * lastDen) (0 :: Certificate.mul tail last) =
        0 :: Basic.mulCoefficients (decode firstDen tail) (decode lastDen last) :=
      congrArg₂ List.cons (fraction_zero _) ih
    rewrite [decode_add, decode_times, shifted]
    rfl

/-- Take the shared positive least common denominator of the original rational entries. -/
private def commonDenominator : List Rational → Nat
  | [] => 1
  | head :: tail => LCM.lcm (Fraction.Basic.representative head).den (commonDenominator tail)

/-- Every original entry divides the retained common denominator. -/
private theorem denominator_dvd : ∀ coefficients : List Rational, ∀ value ∈ coefficients,
    (Fraction.Basic.representative value).den ∣ commonDenominator coefficients
  | [], _, membership => nomatch membership
  | head :: tail, value, membership => by
    cases membership with
    | head => exact LCM.left_dvd_lcm _ _
    | tail _ retained =>
      obtain ⟨first, firstOriginal⟩ := denominator_dvd tail value retained
      obtain ⟨last, lastOriginal⟩ := LCM.right_dvd_lcm (Fraction.Basic.representative head).den (commonDenominator tail)
      refine ⟨first * last, ?_⟩
      change LCM.lcm (Fraction.Basic.representative head).den (commonDenominator tail) = _
      rw [lastOriginal, firstOriginal]
      ring1

/-- All stored rational denominator tables have positive common denominator. -/
private theorem common_positive : ∀ coefficients, 0 < commonDenominator coefficients
  | [] => Nat.zero_lt_succ 0
  | head :: tail => LCM.lcm_pos (Fraction.Basic.representative head).den_pos (common_positive tail)

/-- Scale the original numerator by its actual integral share of the common denominator. -/
private def numeratorAt (denominator : Nat) (value : Rational) : Int :=
  let original := Fraction.Basic.representative value
  (denominator / original.den : Nat) * original.num

/-- Each packed coefficient decodes to the exact original canonical rational. -/
private theorem numeratorAt_eq (denominator : Nat) (positive : 0 < denominator) (value : Rational)
    (divides : (Fraction.Basic.representative value).den ∣ denominator) :
    fraction denominator (numeratorAt denominator value) = value := by
  let original := Fraction.Basic.representative value
  let factor := denominator / original.den
  have factored : factor * original.den = denominator := Division.div_mul_cancel divides
  have factorPositive : 0 < factor := by
    apply Nat.pos_of_ne_zero
    intro zero
    have impossible := factored
    rewrite [zero, Nat.zero_mul] at impossible
    exact (Nat.ne_of_gt positive) impossible.symm
  change fraction denominator ((factor : Int) * original.num) = value
  rewrite [← factored, fraction_scale factor original.den factorPositive, fraction_eq]
  exact (Fraction.Cast.representative_eq_num_div_den value).symm

/-- The exact common-multiple packing leaves every original table coefficient unchanged. -/
private theorem decode_numerators (denominator : Nat) (positive : 0 < denominator) :
    ∀ coefficients : List Rational, (∀ value ∈ coefficients, (Fraction.Basic.representative value).den ∣ denominator) →
      decode denominator (coefficients.map (numeratorAt denominator)) = coefficients
  | [], _ => rfl
  | head :: tail, divides =>
    congrArg₂ List.cons (numeratorAt_eq denominator positive head (divides head (.head tail)))
      (decode_numerators denominator positive tail (fun value mem => divides value (.tail head mem)))

/-- Retain the original exact power and prefix numerators over one common power of the original denominator. -/
private def integerPrefixes (denominator : Nat) (numerators : List Int) :
    Nat → Nat × List Int × List Int
  | 0 => (1, [1], [])
  | next + 1 =>
    let retained := integerPrefixes denominator numerators next
    (retained.1 * denominator, Certificate.mul retained.2.1 numerators,
      Certificate.scale (denominator : Int) (Certificate.add retained.2.2 retained.2.1))

attribute [local instance 1100] Purelib.Algebra.Ring.Int.commRing

/-- Sum the absolute values of all original integer coefficients. -/
private def weight : List Int → Nat
  | [] => 0
  | head :: tail => head.natAbs + weight tail

/-- Every retained coefficient fits inside the summed integer weight. -/
private theorem coefficient_le_weight : ∀ (entries : List Int) (entry : Int),
    entry ∈ entries → entry.natAbs ≤ weight entries
  | [], _, mem => nomatch mem
  | head :: tail, entry, mem => by
    cases mem with
    | head => exact Nat.le_add_right _ _
    | tail _ mem => exact (coefficient_le_weight tail entry mem).trans (Nat.le_add_left _ _)

/-- Padded integer addition adds at most the summed weights of its input tables. -/
private theorem weight_add : ∀ first last : List Int,
    weight (Certificate.add first last) ≤ weight first + weight last
  | [], last => by exact (Nat.zero_add _).symm.le
  | head :: tail, [] => by exact (Nat.add_zero _).symm.le
  | head :: tail, other :: rest => by
    change (head + other).natAbs + weight (Certificate.add tail rest) ≤
      (head.natAbs + weight tail) + (other.natAbs + weight rest)
    exact (Nat.add_le_add (Data.Int.Arithmetic.natAbs_add_le _ _) (weight_add tail rest)).trans_eq (by ring1)

/-- Integer scaling multiplies the table weight by the factor's absolute value. -/
private theorem weight_scale (factor : Int) : ∀ entries : List Int,
    weight (Certificate.scale factor entries) = factor.natAbs * weight entries
  | [] => by exact (Nat.mul_zero _).symm
  | head :: tail => by
    change (factor * head).natAbs + weight (Certificate.scale factor tail) =
      factor.natAbs * (head.natAbs + weight tail)
    rw [Data.Int.Arithmetic.natAbs_mul, weight_scale factor tail, Nat.mul_add]

/-- Integer convolution bounds the output weight by the product of the actual table weights. -/
private theorem weight_mul : ∀ first last : List Int,
    weight (Certificate.mul first last) ≤ weight first * weight last
  | [], _ => by exact Nat.zero_le _
  | head :: tail, last => by
    have step := weight_add (Certificate.scale head last) (0 :: Certificate.mul tail last)
    rw [weight_scale] at step
    change weight (Certificate.mul (head :: tail) last) ≤
      head.natAbs * weight last + (0 + weight (Certificate.mul tail last)) at step
    rw [Nat.zero_add] at step
    exact step.trans ((Nat.add_le_add_left (weight_mul tail last) _).trans_eq (Multiplication.right_distrib _ _ _).symm)

/-- A nonempty left table gives the exact displayed size of the convolution, including zero tails. -/
private theorem product_length : ∀ (first last : List Int), 0 < first.length →
    (Certificate.mul first last).length = first.length + (last.length - 1)
  | [], _, positive => nomatch positive
  | [head], last, _ => by
    change (Certificate.add (Certificate.scale head last) [0]).length = 1 + (last.length - 1)
    rw [length_add, length_scale]
    cases last with
    | nil => rfl
    | cons first rest =>
      have positive : 1 ≤ (first :: rest).length := Nat.succ_le_succ (Nat.zero_le _)
      change max (first :: rest).length 1 = _
      change Nat.max (first :: rest).length 1 = _
      have maximum : Nat.max (first :: rest).length 1 = (first :: rest).length :=
        Nat.le_antisymm (Purelib.Data.Nat.Order.max_le (Nat.le_refl _) positive)
          (Purelib.Data.Nat.Order.le_max_left _ _)
      rw [maximum]
      change rest.length + 1 = 1 + rest.length
      exact Nat.add_comm _ _
  | head :: next :: tail, last, _ => by
    change (Certificate.add (Certificate.scale head last) (0 :: Certificate.mul (next :: tail) last)).length =
      tail.length + 2 + (last.length - 1)
    rw [length_add, length_scale, List.length_cons, product_length (next :: tail) last (Nat.zero_lt_succ _)]
    change max last.length (tail.length + 1 + (last.length - 1) + 1) = _
    have fits : last.length ≤ tail.length + 1 + (last.length - 1) + 1 := by omega0
    rw [Nat.max_eq_right fits]
    omega0

/-- Retain the exact common denominator and both original integer table lengths without computing their entries. -/
private theorem prefix_shape (denominator : Nat) (entries : List Int) (stride : Nat)
    (stride_eq : stride = entries.length - 1) :
    ∀ count,
      let retained := integerPrefixes denominator entries count
      retained.1 = denominator ^ count ∧ retained.2.1.length = 1 + count * stride ∧
        retained.2.2.length = if count = 0 then 0 else 1 + (count - 1) * stride
  | 0 => ⟨rfl, by rw [Nat.zero_mul]; rfl, rfl⟩
  | count + 1 => by
    let earlier := integerPrefixes denominator entries count
    obtain ⟨scale, power, sum⟩ := prefix_shape denominator entries stride stride_eq count
    have powerPositive : 0 < earlier.2.1.length := by
      change earlier.2.1.length = _ at power
      rw [power]
      omega0
    have sumShort : earlier.2.2.length ≤ earlier.2.1.length := by
      change earlier.2.2.length = _ at sum
      change earlier.2.1.length = _ at power
      rw [sum, power]
      split
      · exact Nat.zero_le _
      · exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _
    refine ⟨?_, ?_, ?_⟩
    · change earlier.1 * denominator = _
      rw [scale, Nat.pow_succ]
    · change (Certificate.mul earlier.2.1 entries).length = _
      rw [product_length _ _ powerPositive, power, ← stride_eq, Nat.succ_mul, Nat.add_assoc]
    · change (Certificate.scale (denominator : Int) (Certificate.add earlier.2.2 earlier.2.1)).length = _
      rw [length_scale, length_add, Nat.max_eq_right sumShort, power, ite_eq_right (Nat.succ_ne_zero _)]
      rfl

/-- Bound the actual power and prefix tables by their common base and the prefix count. -/
private theorem prefix_weight (denominator : Nat) (entries : List Int) (budget : Nat)
    (denominator_le : denominator ≤ budget) (weight_le : weight entries ≤ budget) :
    ∀ count,
      let retained := integerPrefixes denominator entries count
      weight retained.2.1 ≤ budget ^ count ∧ weight retained.2.2 ≤ count * budget ^ count
  | 0 => ⟨Nat.le_refl _, Nat.zero_le _⟩
  | count + 1 => by
    let earlier := integerPrefixes denominator entries count
    obtain ⟨power, sum⟩ := prefix_weight denominator entries budget denominator_le weight_le count
    constructor
    · change weight (Certificate.mul earlier.2.1 entries) ≤ _
      exact (weight_mul _ _).trans ((Nat.mul_le_mul power weight_le).trans_eq (Nat.pow_succ _ _).symm)
    · change weight (Certificate.scale (denominator : Int) (Certificate.add earlier.2.2 earlier.2.1)) ≤ _
      rw [weight_scale]
      change denominator * weight (Certificate.add earlier.2.2 earlier.2.1) ≤ _
      calc
        _ ≤ denominator * (weight earlier.2.2 + weight earlier.2.1) := Nat.mul_le_mul_left _ (weight_add _ _)
        _ ≤ denominator * (count * budget ^ count + budget ^ count) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add sum power)
        _ = (count + 1) * (budget ^ count * denominator) := by ring1
        _ ≤ (count + 1) * (budget ^ count * budget) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ denominator_le)
        _ = _ := congrArg (fun scale => (count + 1) * scale) (Nat.pow_succ _ _).symm

/-- Use successive squaring for an integer power at the proposed bit budget. -/
private def binaryPower (value : Int) : Nat → Nat → Int
  | 0, count => if count = 0 then 1 else value
  | depth + 1, count =>
    let root := binaryPower value depth (count / 2)
    let squared := root * root
    if count % 2 = 0 then squared else squared * value

/-- At a sufficient bit budget the scalar power is the original integer power. -/
private theorem binaryPower_eq (value : Int) : ∀ depth count, count ≤ 2 ^ depth →
    binaryPower value depth count = value ^ count
  | 0, count, size => by
    change count ≤ 1 at size
    have options : count = 0 ∨ count = 1 := by omega0
    cases options with
    | inl zero => rw [zero]; exact (pow_zero _).symm
    | inr one => rw [one]; exact (pow_one _).symm
  | depth + 1, count, size => by
    have half : count / 2 ≤ 2 ^ depth := by
      rw [Nat.pow_succ] at size
      omega0
    unfold binaryPower
    rw [binaryPower_eq value depth (count / 2) half]
    split
    · rename_i even
      change value ^ (count / 2) * value ^ (count / 2) = _
      rw [← pow_add, show count / 2 + count / 2 = count by omega0]
    · rename_i odd
      change value ^ (count / 2) * value ^ (count / 2) * value = _
      rw [← pow_add, ← pow_succ, show count / 2 + count / 2 + 1 = count by omega0]

/-- The shared binary power gives the original natural power at a sufficient bit width. -/
private theorem naturalPower_eq (value depth count : Nat) (sufficient : count ≤ 2 ^ depth) :
    (binaryPower (Int.ofNat value) depth count).natAbs = value ^ count :=
  (congrArg Int.natAbs (binaryPower_eq (Int.ofNat value) depth count sufficient)).trans
    (Data.Int.Arithmetic.natAbs_pow (Int.ofNat value) count)

/-- Read the actual scalar evaluation of the original integer recurrence's power. -/
private theorem prefix_power_eval (denominator : Nat) (entries : List Int) (radix : Int) :
    ∀ count, eval (integerPrefixes denominator entries count).2.1 radix = eval entries radix ^ count
  | 0 => by
    rw [pow_zero]
    change 1 + radix * 0 = 1
    rw [Int.mul_zero, Int.add_zero]
  | count + 1 => by
    change eval (Certificate.mul (integerPrefixes denominator entries count).2.1 entries) radix = _
    rw [eval_mul, prefix_power_eval denominator entries radix count, pow_succ]

/-- The original geometric recurrence evaluates to its scalar telescoping identity at the same radix. -/
private theorem prefix_eval_product (denominator : Nat) (entries : List Int) (radix : Int) :
    ∀ count, ((denominator : Int) - eval entries radix) *
        eval (integerPrefixes denominator entries count).2.2 radix =
      (denominator : Int) * ((denominator : Int) ^ count - eval entries radix ^ count)
  | 0 => by
    rw [pow_zero, pow_zero]
    change ((denominator : Int) - eval entries radix) * 0 = (denominator : Int) * (1 - 1)
    ring1
  | count + 1 => by
    let earlier := integerPrefixes denominator entries count
    let scale : Int := denominator
    let step := eval entries radix
    change (scale - step) * eval (Certificate.scale scale (Certificate.add earlier.2.2 earlier.2.1)) radix =
      scale * (scale ^ (count + 1) - step ^ (count + 1))
    rw [eval_scale, eval_add, prefix_power_eval denominator entries radix count]
    change (scale - step) * (scale * (eval earlier.2.2 radix + step ^ count)) = _
    calc
      _ = scale * ((scale - step) * eval earlier.2.2 radix + (scale - step) * step ^ count) := by ring1
      _ = scale * (scale ^ (count + 1) - step ^ (count + 1)) := by
        rw [prefix_eval_product denominator entries radix count, pow_succ, pow_succ]
        ring1

/-- When the evaluated step equals the original common scale, the same sum is the repeated constant term. -/
private theorem prefix_eval_equal (denominator : Nat) (entries : List Int) (radix : Int)
    (same : eval entries radix = (denominator : Int)) :
    ∀ count, eval (integerPrefixes denominator entries count).2.2 radix = (count : Int) * (denominator : Int) ^ count
  | 0 => by change (0 : Int) = 0 * 1; exact (Data.Int.Arithmetic.zero_mul _).symm
  | count + 1 => by
    let earlier := integerPrefixes denominator entries count
    let scale : Int := denominator
    change eval (Certificate.scale scale (Certificate.add earlier.2.2 earlier.2.1)) radix =
      ((count + 1 : Nat) : Int) * scale ^ (count + 1)
    rw [eval_scale, eval_add, prefix_power_eval denominator entries radix count, same,
      prefix_eval_equal denominator entries radix same count, Int.natCast_add, Int.natCast_one, pow_succ]
    change scale * ((count : Int) * scale ^ count + scale ^ count) = ((count : Int) + 1) * (scale ^ count * scale)
    ring1

/-- Evaluate the original finite reciprocal sum by exact scalar arithmetic on the packed coefficients. -/
private def packedPrefix (denominator : Nat) (entries : List Int) (radix scalePower : Int)
    (depth count : Nat) : Int :=
  let scale : Int := denominator
  let step := eval entries radix
  if step = scale then (count : Int) * scalePower
  else (scale * (scalePower - binaryPower step depth count)) / (scale - step)

/-- The packed scalar calculation is exactly the evaluation of the original integer coefficient sum. -/
private theorem packedPrefix_eq (denominator : Nat) (entries : List Int) (radix scalePower : Int)
    (depth count : Nat) (sufficient : count ≤ 2 ^ depth) (power_eq : scalePower = (denominator : Int) ^ count) :
    packedPrefix denominator entries radix scalePower depth count =
      eval (integerPrefixes denominator entries count).2.2 radix := by
  unfold packedPrefix
  simp only [power_eq, binaryPower_eq _ _ _ sufficient]
  split
  · rename_i same
    exact (prefix_eval_equal denominator entries radix same count).symm
  · rename_i different
    have nonzero : (denominator : Int) - eval entries radix ≠ 0 :=
      fun same => different (Int.sub_eq_zero.mp same).symm
    rw [← prefix_eval_product denominator entries radix count]
    exact Data.Int.Division.mul_ediv_cancel_left _ nonzero

/-- Compute the original signed reciprocal sum by scalar packing and exact coefficient readback. -/
private def packedSum (denominator : Nat) (entries : List Int) (scalePower : Int)
    (depth count : Nat) : List Int :=
  let length := if count = 0 then 0 else 1 + (count - 1) * (entries.length - 1)
  let budget := Nat.max denominator (weight entries)
  let mass := count * (binaryPower (Int.ofNat budget) depth count).natAbs
  let width := BitWidth.natWidth mass + 1
  let radix : Int := ((1 : Nat) <<< width : Nat)
  Packing.decode width (packedPrefix denominator entries radix scalePower depth count) length

/-- The packed reciprocal sum has every original integer coefficient in its exact original position. -/
private theorem packedSum_eq (denominator : Nat) (entries : List Int) (scalePower : Int)
    (depth count : Nat) (sufficient : count ≤ 2 ^ depth) (power_eq : scalePower = (denominator : Int) ^ count) :
    packedSum denominator entries scalePower depth count = (integerPrefixes denominator entries count).2.2 := by
  let retained := integerPrefixes denominator entries count
  let stride := entries.length - 1
  let budget := Nat.max denominator (weight entries)
  let mass := count * (binaryPower (Int.ofNat budget) depth count).natAbs
  let width := BitWidth.natWidth mass + 1
  have weightBound : weight retained.2.2 ≤ mass := by
    change weight retained.2.2 ≤ count * (binaryPower (Int.ofNat budget) depth count).natAbs
    rw [naturalPower_eq _ _ _ sufficient]
    exact (prefix_weight denominator entries budget
      (Purelib.Data.Nat.Order.le_max_left _ _) (Purelib.Data.Nat.Order.le_max_right _ _) count).2
  have positive : 0 < width := Nat.succ_pos _
  have fit : 2 * mass < 2 ^ width := by
    have inside := Nat.mul_lt_mul_of_pos_left (BitWidth.lt_two_pow_natWidth mass) (by decide : 0 < 2)
    exact inside.trans_eq (by
      dsimp only [width]
      rw [Nat.pow_succ, Nat.mul_comm 2])
  have coeffBound (entry : Int) (mem : entry ∈ retained.2.2) : 2 * entry.natAbs < 2 ^ width :=
    (Nat.mul_le_mul_left 2 ((coefficient_le_weight _ _ mem).trans weightBound)).trans_lt fit
  have length := (prefix_shape denominator entries stride rfl count).2.2
  change Packing.decode width
    (packedPrefix denominator entries (((1 : Nat) <<< width : Nat) : Int) scalePower depth count)
    (if count = 0 then 0 else 1 + (count - 1) * stride) = retained.2.2
  rw [Nat.shiftLeft_eq, Nat.one_mul, packedPrefix_eq _ _ _ _ _ _ sufficient power_eq, ← length]
  exact Packing.decode_eval width positive retained.2.2 coeffBound

/-- Each structural step decodes to the literal original power and prefix table operations. -/
private theorem prefixes_original (denominator : Nat) (positive : 0 < denominator) (numerators : List Int) :
    ∀ count,
      let retained := integerPrefixes denominator numerators count
      let original := powerAndSum ⟨decode denominator numerators⟩ count
      decode retained.1 retained.2.1 = original.1.coefficients ∧
        decode retained.1 retained.2.2 = original.2.coefficients
  | 0 => ⟨rfl, rfl⟩
  | next + 1 => by
    let retained := integerPrefixes denominator numerators next
    have earlier := prefixes_original denominator positive numerators next
    refine ⟨?_, ?_⟩
    · change decode (retained.1 * denominator) (Certificate.mul retained.2.1 numerators) = _
      rewrite [decode_mul, earlier.1]
      rfl
    · change decode (retained.1 * denominator)
        (Certificate.scale (denominator : Int) (Certificate.add retained.2.2 retained.2.1)) = _
      rewrite [Nat.mul_comm retained.1 denominator, decode_scale denominator retained.1 positive,
        decode_add, earlier.1, earlier.2]
      rfl

/-- Compute the literal original quotient prefix with integer convolution before the final coefficient decoding. -/
public def quotientPrefixInteger (scaledNumerator residual : CoefficientPolynomial) (count : Nat) :
    CoefficientPolynomial :=
  let depth := BitWidth.natWidth count
  let residualDenominator := commonDenominator residual.coefficients
  let scalePower := binaryPower (Int.ofNat residualDenominator) depth count
  let retained := packedSum residualDenominator
    (residual.coefficients.map (numeratorAt residualDenominator)) scalePower depth count
  let numeratorDenominator := commonDenominator scaledNumerator.coefficients
  let numerators := scaledNumerator.coefficients.map (numeratorAt numeratorDenominator)
  ⟨decode (numeratorDenominator * scalePower.natAbs) (Certificate.mul numerators retained)⟩

/-- The integer quotient construction preserves the complete original ascending coefficient list. -/
public theorem quotientPrefixInteger_eq (scaledNumerator residual : CoefficientPolynomial) (count : Nat) :
    quotientPrefixInteger scaledNumerator residual count =
      quotientPrefix scaledNumerator (powerAndSum residual count) := by
  let depth := BitWidth.natWidth count
  have sufficient : count ≤ 2 ^ depth := Nat.le_of_lt (BitWidth.lt_two_pow_natWidth count)
  let residualDenominator := commonDenominator residual.coefficients
  let scalePower := binaryPower (Int.ofNat residualDenominator) depth count
  have power_eq : scalePower = (residualDenominator : Int) ^ count :=
    binaryPower_eq _ _ _ sufficient
  have magnitude_eq : scalePower.natAbs = residualDenominator ^ count :=
    naturalPower_eq residualDenominator depth count sufficient
  let retained := integerPrefixes residualDenominator
    (residual.coefficients.map (numeratorAt residualDenominator)) count
  let numeratorDenominator := commonDenominator scaledNumerator.coefficients
  let numerators := scaledNumerator.coefficients.map (numeratorAt numeratorDenominator)
  have original := decode_numerators numeratorDenominator (common_positive _) _ (denominator_dvd _)
  have prefixEq : decode retained.1 retained.2.2 = (powerAndSum residual count).2.coefficients := by
    let entries := residual.coefficients.map (numeratorAt residualDenominator)
    have same : decode residualDenominator entries = residual.coefficients :=
      decode_numerators residualDenominator (common_positive _) _ (denominator_dvd _)
    have comparison := (prefixes_original residualDenominator (common_positive _) entries count).2
    rw [same] at comparison
    exact comparison
  apply congrArg CoefficientPolynomial.mk
  have scale := (prefix_shape residualDenominator
    (residual.coefficients.map (numeratorAt residualDenominator)) _ rfl count).1
  rw [packedSum_eq _ _ _ _ _ sufficient power_eq, magnitude_eq, ← scale]
  change decode (numeratorDenominator * retained.1) (Certificate.mul numerators retained.2.2) = _
  rewrite [decode_mul, original, prefixEq]
  rfl

end Purelib.Polynomial.Ascending.Rational.Reciprocal
