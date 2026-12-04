module
import Purelib.Approximation.Gaussian.Name.Coherent
public import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
public import Purelib.Approximation.Gaussian.Coherent.Additive
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Arithmetic.Add
import Init.Data.Int.Basic
import Init.Data.Int.Lemmas
import Init.Prelude
import Purelib.Data.Gaussian.Basic
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Approximation.Gaussian.Arithmetic.Exact
import Purelib.Approximation.Gaussian.Arithmetic.Neg
import Purelib.Algebra.NatCast
import Purelib.Algebra.Ring.IntCast
import Purelib.Approximation.Gaussian.Arithmetic.Distributive
import Purelib.Approximation.Gaussian.Arithmetic.Mul
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Laws
import Purelib.Approximation.Gaussian.Name.Coherent.Exact.Arithmetic
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence
import Purelib.Tactic.Ring
import Purelib.Approximation.Gaussian.Division.Cancellation
import Purelib.Approximation.Gaussian.Name.Apart.Exact

open Purelib
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum

open Purelib.Approximation.Gaussian.Name

open Purelib.Approximation.Gaussian.Name.Coherent

section
@[expose] public section

/-!
# Operational linearity of finite period programs

This module records orientation reversal and path concatenation at the actual
finite `PeriodProgram` layer.  It also exposes the already constructive
cellular-boundary and exact-primitive cancellation theorems through one small
interface used by family transport.

The stronger `CertifiedPeriodProgram` contains local algebraic observations.
Reversing those observations requires a new parameter-reversal certificate;
it is intentionally not inferred merely from reversal of the geometric path.
-/

namespace Purelib.Approximation.Gaussian.Coherent.Additive.Multiple

/-! ## Explicit integral combinations -/

/-- Repeated operational addition by an explicitly supplied natural multiplicity. -/
def natMultiple : Nat ->
  Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed ->
  Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed
  | 0, _ => Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed.Coherence.exact 0
  | count + 1, value => Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed.add value
      (natMultiple count value)

/-- Integer multiplication represented constructively by a finite number of additions and, for a negative coefficient,
one stateful negation. -/
def intMultiple : Int -> Coherent.CoherentNamed ->
  Coherent.CoherentNamed
  | .ofNat count, value => natMultiple count value
  | .negSucc count, value =>
      CoherentNamed.neg
        (natMultiple (count + 1) value)

/-- Multiplication by minus one is operationally the original stateful negation. -/
def intMultiple_neg_one (value : CoherentNamed) :
    NamedEquivalent (intMultiple (-1) value).name (CoherentNamed.neg value).name :=
  Coherent.Additive.coherentNeg_respects _ _ (Arithmetic.Add.coherentAdd_zero_right value)

/-- Repeated operational addition preserves a supplied comparison of the original two coherent names. -/
def natMultiple_respects (left right : CoherentNamed)
    (equivalent : NamedEquivalent left.name right.name) : ∀ count,
    NamedEquivalent (natMultiple count left).name (natMultiple count right).name
  | 0 => NamedEquivalent.refl _
  | count + 1 => Congruence.coherentAdd_respects _ _ _ _ equivalent
      (natMultiple_respects left right equivalent count)

/-- Finite repeated addition of an actual negated name agrees with negating the original repeated sum. -/
def natMultiple_neg (value : CoherentNamed) : ∀ count,
    NamedEquivalent (natMultiple count (CoherentNamed.neg value)).name
      (CoherentNamed.neg (natMultiple count value)).name
  | 0 => Coherent.Additive.zero_equivalent_neg_zero
  | count + 1 =>
    (Congruence.coherentAdd_respects _ _ _ _ (NamedEquivalent.refl _) (natMultiple_neg value count)).trans
      (Coherent.Additive.coherentNeg_add _ _)

end Purelib.Approximation.Gaussian.Coherent.Additive.Multiple

end

public section

namespace Purelib.Approximation.Gaussian.Coherent.Additive.Multiple

/-- Adding natural multiplicities combines the original finite repeated additions. -/
private def natMultiple_add (value : CoherentNamed) : (first second : Nat) →
    NamedEquivalent (natMultiple (first + second) value).name
      (CoherentNamed.add (natMultiple first value) (natMultiple second value)).name
  | 0, second => by
      rewrite [Nat.zero_add]
      exact (Arithmetic.Add.coherentAdd_zero_left (natMultiple second value)).symm
  | first + 1, second => by
      rewrite [Nat.succ_add]
      exact (Congruence.coherentAdd_respects _ _ _ _ (NamedEquivalent.refl _)
        (natMultiple_add value first second)).trans
          (Arithmetic.Add.coherentAdd_assoc value (natMultiple first value) (natMultiple second value)).symm

/-- A difference of natural counts gives the same original positive sum minus the original negative sum.

The finite recursion cancels one shared occurrence at a time. Both signed
parts use the same supplied coherent value; no scalar sampling or quotient
of operational names supplies the comparison.
-/
private def intMultiple_difference (value : CoherentNamed) : (positive negative : Nat) →
    NamedEquivalent (intMultiple (Int.ofNat positive - Int.ofNat negative) value).name
      (CoherentNamed.add (natMultiple positive value) (CoherentNamed.neg (natMultiple negative value))).name
  | 0, 0 => zero_equivalent_neg_zero.trans
      (Arithmetic.Add.coherentAdd_zero_left (CoherentNamed.neg (CoherentNamed.Coherence.exact 0))).symm
  | 0, negative + 1 => by
      have count : Int.ofNat 0 - Int.ofNat (negative + 1) = Int.negSucc negative := by
        simp only [Int.ofNat_eq_natCast, -eq_self, -iff_self]
        omega0
      rewrite [count]
      exact (Arithmetic.Add.coherentAdd_zero_left
        (CoherentNamed.neg (natMultiple (negative + 1) value))).symm
  | positive + 1, 0 => by
      have count : Int.ofNat (positive + 1) - Int.ofNat 0 = Int.ofNat (positive + 1) := by
        simp only [Int.ofNat_eq_natCast, -eq_self, -iff_self]
        omega0
      rewrite [count]
      exact (Arithmetic.Add.coherentAdd_zero_right (natMultiple (positive + 1) value)).symm.trans
        (Congruence.coherentAdd_respects _ _ _ _ (NamedEquivalent.refl _) zero_equivalent_neg_zero)
  | positive + 1, negative + 1 => by
      have count : Int.ofNat (positive + 1) - Int.ofNat (negative + 1) =
          Int.ofNat positive - Int.ofNat negative := by
        simp only [Int.ofNat_eq_natCast, -eq_self, -iff_self]
        omega0
      rewrite [count]
      let first := natMultiple positive value
      let last := natMultiple negative value
      have split : NamedEquivalent
          (CoherentNamed.add (CoherentNamed.add value first)
            (CoherentNamed.neg (CoherentNamed.add value last))).name
          (CoherentNamed.add (CoherentNamed.add value first)
            (CoherentNamed.add (CoherentNamed.neg value) (CoherentNamed.neg last))).name :=
        Congruence.coherentAdd_respects _ _ _ _ (NamedEquivalent.refl _) (coherentNeg_add value last).symm
      have reorder := coherentAdd_interchange value first (CoherentNamed.neg value) (CoherentNamed.neg last)
      have cancel : NamedEquivalent
          (CoherentNamed.add (CoherentNamed.add value (CoherentNamed.neg value))
            (CoherentNamed.add first (CoherentNamed.neg last))).name
          (CoherentNamed.add (CoherentNamed.Coherence.exact 0)
            (CoherentNamed.add first (CoherentNamed.neg last))).name :=
        Congruence.coherentAdd_respects _ _ _ _ (Arithmetic.Neg.coherentAdd_neg_right value)
          (NamedEquivalent.refl _)
      exact (intMultiple_difference value positive negative).trans
        (split.trans (reorder.trans (cancel.trans
          (Arithmetic.Add.coherentAdd_zero_left (CoherentNamed.add first (CoherentNamed.neg last)))))).symm

/-- Adding signed multiplicities combines their original operational period sums.

The comparison preserves the supplied value and both signed integer counts.
Opposite signs cancel actual repeated occurrences before the remaining
finite sum is identified; no unit-exponential statement determines a count.
-/
def intMultiple_add (value : CoherentNamed) : (first second : Int) →
    NamedEquivalent (intMultiple (first + second) value).name
      (CoherentNamed.add (intMultiple first value) (intMultiple second value)).name
  | .ofNat first, .ofNat second => natMultiple_add value first second
  | .ofNat first, .negSucc second => by
      have count : Int.ofNat first + Int.negSucc second = Int.ofNat first - Int.ofNat (second + 1) := by
        simp only [Int.ofNat_eq_natCast, -eq_self, -iff_self]
        omega0
      rewrite [count]
      exact intMultiple_difference value first (second + 1)
  | .negSucc first, .ofNat second => by
      have count : Int.negSucc first + Int.ofNat second = Int.ofNat second - Int.ofNat (first + 1) := by
        simp only [Int.ofNat_eq_natCast, -eq_self, -iff_self]
        omega0
      rewrite [count]
      exact (intMultiple_difference value second (first + 1)).trans
        (Arithmetic.Add.coherentAdd_comm _ _)
  | .negSucc first, .negSucc second => by
      have count : Int.negSucc first + Int.negSucc second = Int.negSucc (first + second + 1) := by omega0
      rewrite [count]
      change NamedEquivalent (CoherentNamed.neg (natMultiple (first + second + 1 + 1) value)).name _
      have positive : first + second + 1 + 1 = (first + 1) + (second + 1) := by omega0
      rewrite [positive]
      exact (coherentNeg_respects _ _ (natMultiple_add value (first + 1) (second + 1))).trans
        (coherentNeg_add (natMultiple (first + 1) value) (natMultiple (second + 1) value)).symm

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra

/-- Repeated actual additions preserve a supplied genuine exact reading.

The same retained productive head is used at every step. Original exact
addition identifies each resulting finite sum without choosing a value
from a completed process or introducing a new source observation.
-/
private def natExactReading (actual : CoherentNamed) (value : Canonical)
    (meaning : NamedEquivalent actual.name (CoherentNamed.Coherence.exact value).name) : (count : Nat) →
    NamedEquivalent (natMultiple count actual).name
      (CoherentNamed.Coherence.exact ((count : Canonical) * value)).name
  | 0 => by
      change NamedEquivalent (CoherentNamed.Coherence.exact 0).name
        (CoherentNamed.Coherence.exact (((0 : Nat) : Canonical) * value)).name
      rewrite [Nat.cast_zero, Purelib.Data.Gaussian.Basic.zero_mul]
      exact NamedEquivalent.refl _
  | count + 1 => by
      have previous := natExactReading actual value meaning count
      have joined := Congruence.coherentAdd_respects _ _ _ _ meaning previous
      have exactSum := Arithmetic.Exact.exactAdd_named_equivalent value ((count : Canonical) * value)
      have scalar : value + (count : Canonical) * value = ((count + 1 : Nat) : Canonical) * value := by
        rewrite [NatCast.add, Nat.cast_one]
        ring1
      exact Eq.ndrec (motive := fun target => NamedEquivalent (natMultiple (count + 1) actual).name
        (CoherentNamed.Coherence.exact target).name) (joined.trans exactSum) scalar

/-- Signed actual multiplicities preserve the original head's genuinely derived exact reading.

The supplied integer controls finite repeated addition and the original
stateful negation. The same productive head and its original comparison
remain inputs throughout; the scalar unit is not inferred from a quotient,
scanner count or a unit exponential.
-/
def exact_reading (actual : CoherentNamed) (value : Canonical)
    (meaning : NamedEquivalent actual.name (CoherentNamed.Coherence.exact value).name) : (count : Int) →
    NamedEquivalent (intMultiple count actual).name
      (CoherentNamed.Coherence.exact ((count : Canonical) * value)).name
  | .ofNat count => natExactReading actual value meaning count
  | .negSucc count => by
      have positive := natExactReading actual value meaning (count + 1)
      have negative := coherentNeg_respects _ _ positive
      have exactNegative := Arithmetic.Neg.exactNeg (((count + 1 : Nat) : Canonical) * value)
      have scalar : -(((count + 1 : Nat) : Canonical) * value) =
          ((Int.negSucc count : Int) : Canonical) * value := by
        rewrite [Ring.IntCast.cast_negSucc]
        ring1
      exact Eq.ndrec (motive := fun target => NamedEquivalent (intMultiple (.negSucc count) actual).name
        (CoherentNamed.Coherence.exact target).name) (negative.trans exactNegative) scalar

/-- Signed repeated addition preserves a supplied comparison of the two original coherent inputs.

Each natural branch uses the original finite addition comparison. The
negative branch applies the original stateful negation to that same saved
comparison; neither input process is replaced or observed again.
-/
def intMultiple_respects (left right : CoherentNamed)
    (equivalent : NamedEquivalent left.name right.name) : (count : Int) →
    NamedEquivalent (intMultiple count left).name (intMultiple count right).name
  | .ofNat count => natMultiple_respects left right equivalent count
  | .negSucc count => coherentNeg_respects _ _ (natMultiple_respects left right equivalent (count + 1))

/-- Natural repeated addition agrees operationally with multiplication by its actual exact Gaussian scalar. -/
private def natMultiple_mul (value : CoherentNamed) : (count : Nat) →
    NamedEquivalent (natMultiple count value).name
      (CoherentNamed.mul (CoherentNamed.Coherence.exact (count : Canonical)) value).name
  | 0 => by
      change NamedEquivalent (CoherentNamed.Coherence.exact 0).name
        (CoherentNamed.mul (CoherentNamed.Coherence.exact (0 : Canonical)) value).name
      exact (Arithmetic.Mul.coherentMul_zero_left value).symm
  | count + 1 => by
      let one := CoherentNamed.Coherence.exact 1
      let scalar := CoherentNamed.Coherence.exact (count : Canonical)
      have previous := natMultiple_mul value count
      have terms := Congruence.coherentAdd_respects value (CoherentNamed.mul one value)
        (natMultiple count value) (CoherentNamed.mul scalar value)
        (Arithmetic.Mul.coherentMul_one_left value).symm previous
      have scalarIdentity : (1 : Canonical) + (count : Canonical) = ((count + 1 : Nat) : Canonical) := by
        rewrite [NatCast.add, Nat.cast_one]
        ring1
      have exactSum : NamedEquivalent (CoherentNamed.add one scalar).name
          (CoherentNamed.Coherence.exact ((count + 1 : Nat) : Canonical)).name :=
        Eq.ndrec (motive := fun target : Canonical => NamedEquivalent (CoherentNamed.add one scalar).name
          (CoherentNamed.Coherence.exact target).name)
          (Coherent.Exact.Arithmetic.exact_add 1 (count : Canonical)) scalarIdentity
      have product := Coherent.Arithmetic.Product.Congruence.coherentMul_respects
        (CoherentNamed.add one scalar) (CoherentNamed.Coherence.exact ((count + 1 : Nat) : Canonical))
        value value exactSum (NamedEquivalent.refl _)
      exact terms.trans ((Arithmetic.Distributive.coherentAdd_mul_right one scalar value).symm.trans product)

/-- Signed repeated addition agrees with the actual exact-integer scalar product on the same coherent input.

Finite distributivity supplies the natural branch. The negative branch
retains original stateful negation and uses the owned integer-cast law.
The integer is supplied data for the operation; no source value, scanner
count, quotient or exponential is assigned by this comparison.
-/
def intMultiple_mul (value : CoherentNamed) : (count : Int) →
    NamedEquivalent (intMultiple count value).name
      (CoherentNamed.mul (CoherentNamed.Coherence.exact (count : Canonical)) value).name
  | .ofNat count => natMultiple_mul value count
  | .negSucc count => by
      let scalar := CoherentNamed.Coherence.exact ((count + 1 : Nat) : Canonical)
      have previous := coherentNeg_respects _ _ (natMultiple_mul value (count + 1))
      have exactNegative := Arithmetic.Neg.exactNeg ((count + 1 : Nat) : Canonical)
      have scalarIdentity : -((count + 1 : Nat) : Canonical) = ((Int.negSucc count : Int) : Canonical) :=
        (Ring.IntCast.cast_negSucc count).symm
      have negative : NamedEquivalent (CoherentNamed.neg scalar).name
          (CoherentNamed.Coherence.exact ((Int.negSucc count : Int) : Canonical)).name :=
        Eq.ndrec (motive := fun target : Canonical => NamedEquivalent (CoherentNamed.neg scalar).name
          (CoherentNamed.Coherence.exact target).name) exactNegative scalarIdentity
      have product := Coherent.Arithmetic.Product.Congruence.coherentMul_respects
        (CoherentNamed.neg scalar) (CoherentNamed.Coherence.exact ((Int.negSucc count : Int) : Canonical))
        value value negative (NamedEquivalent.refl _)
      exact previous.trans ((Arithmetic.Mul.coherentNeg_mul scalar value).symm.trans product)

end Purelib.Approximation.Gaussian.Coherent.Additive.Multiple

namespace Purelib.Approximation.Gaussian.Coherent.Additive.Multiple

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence (coherentAdd_respects)
open Purelib.Approximation.Gaussian.Arithmetic

/-- A genuine twice-unit comparison normalizes any signed even multiplicity to the same retained period.

The original half-unit, period and twice-unit controller remain operands.
Owned integer-cast laws and finite operational multiplication preserve the
supplied signed count and all comparison factors; no unit value is inferred
from source, winding or exponential data.
-/
def intMultiple_twice (halfUnit period : CoherentNamed)
    (twiceHalf : NamedEquivalent (CoherentNamed.add halfUnit halfUnit).name period.name) (count : Int) :
    NamedEquivalent (intMultiple (2 * count) halfUnit).name (intMultiple count period).name := by
  let scalar := CoherentNamed.Coherence.exact (count : Canonical)
  let two := CoherentNamed.Coherence.exact (2 : Canonical)
  have scalarIdentity : ((2 * count : Int) : Canonical) = (count : Canonical) * 2 := by
    rewrite [Ring.IntCast.intCast_mul]
    ring1
  have scalarProduct : NamedEquivalent (CoherentNamed.Coherence.exact ((2 * count : Int) : Canonical)).name
      (CoherentNamed.mul scalar two).name :=
    Eq.ndrec (motive := fun value : Canonical => NamedEquivalent (CoherentNamed.Coherence.exact value).name
      (CoherentNamed.mul scalar two).name)
      (Coherent.Exact.Arithmetic.exact_mul
        (count : Canonical) 2).symm scalarIdentity.symm
  let terms := Product.Congruence.coherentMul_respects
    (CoherentNamed.Coherence.exact ((2 * count : Int) : Canonical)) (CoherentNamed.mul scalar two)
    halfUnit halfUnit scalarProduct (NamedEquivalent.refl _)
  let halfNormalized : NamedEquivalent (intMultiple 2 halfUnit).name
      (CoherentNamed.add halfUnit halfUnit).name :=
    coherentAdd_respects halfUnit halfUnit (CoherentNamed.add halfUnit (CoherentNamed.Coherence.exact 0))
      halfUnit (NamedEquivalent.refl _) (Add.coherentAdd_zero_right halfUnit)
  let actualHalf := (intMultiple_mul halfUnit 2).symm.trans
    (halfNormalized.trans twiceHalf)
  let changeUnit := Product.Congruence.coherentMul_respects scalar scalar
    (CoherentNamed.mul two halfUnit) period (NamedEquivalent.refl _) actualHalf
  exact (intMultiple_mul halfUnit (2 * count)).trans
    (terms.trans ((Product.Laws.coherentMul_assoc scalar two halfUnit).trans
      (changeUnit.trans (intMultiple_mul period count).symm)))

open Purelib.Approximation.Gaussian.Name.Coherent.Exact
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product
open Purelib.Approximation.Gaussian.Name.Apart.Exact (exactApart)

/-- A genuine twice-half controller reads the original half-unit in the same retained period units.

Both original heads and their complete comparison remain operands. Exact
scalar multiplication and cancellation by the apart scalar two derive
the half factor without constructing a replacement unit or source.
-/
def half_of_twice (half period : CoherentNamed)
    (twiceHalf : NamedEquivalent (CoherentNamed.add half half).name period.name) :
    NamedEquivalent half.name (CoherentNamed.mul period (CoherentNamed.Coherence.exact (1 / 2))).name := by
  let two := CoherentNamed.Coherence.exact (2 : Canonical)
  let scalar := CoherentNamed.Coherence.exact (1 / 2 : Canonical)
  let result := CoherentNamed.mul period scalar
  have left : NamedEquivalent (CoherentNamed.mul two half).name period.name :=
    (Mul.coherentMul_two_left half).trans twiceHalf
  have product : NamedEquivalent (CoherentNamed.mul scalar two).name (CoherentNamed.Coherence.exact 1).name :=
    (Arithmetic.exact_mul _ _).trans (Eq.ndrec (motive := fun value : Canonical =>
      NamedEquivalent (CoherentNamed.Coherence.exact ((1 / 2 : Canonical) * 2)).name
        (CoherentNamed.Coherence.exact value).name) (NamedEquivalent.refl _) (by decide))
  have right : NamedEquivalent (CoherentNamed.mul two result).name period.name :=
    (Laws.coherentMul_comm two result).trans ((Laws.coherentMul_assoc period scalar two).trans
      ((Congruence.coherentMul_respects period period (CoherentNamed.mul scalar two)
        (CoherentNamed.Coherence.exact 1) (NamedEquivalent.refl _) product).trans (Mul.coherentMul_one_right period)))
  exact Division.Cancellation.coherentMul_cancel_left two half result (exactApart 2 (by decide))
    (left.trans right.symm)

end Purelib.Approximation.Gaussian.Coherent.Additive.Multiple
