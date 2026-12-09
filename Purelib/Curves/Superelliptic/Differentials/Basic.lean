module

import Purelib.Curves.Superelliptic.Ramification
public import Purelib.Curves.Superelliptic.Topology.Profile
public import Purelib.Data.Fin.Family
import Purelib.Data.Fin.Family.Sums
import Purelib.Data.Fin.Multiples
import Purelib.Data.Nat.Divisibility
import Purelib.Data.Nat.Subtraction
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.OfFn.Nodup
import Purelib.Data.List.OfFn.Pairwise
import Purelib.Data.Nat.Division.Bounds
import Purelib.Tactic.QuotientFreeOmega

/-!
# Indexed monomial differentials on power curves

For `y^m = f(x)` of degree `n`, the denominator powers are `1,...,m-1`.
The family with denominator power `j` has `(j*n - gcd(m,n))/m` indices.
These arithmetic ranges retain the original curve and computed ramification
powers. Chart regularity and independence require separate geometric proofs.
-/

public section

namespace Purelib.Curves.Superelliptic

open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Data.Nat
open Purelib.Data.Fin
open Purelib.Data.List

/-- The finite number of monomial indices with the displayed denominator power. -/
@[expose] def Curve.differentialCount {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) (power : Nat) : Nat :=
  (power * curve.polynomial.natDegree - curve.ramificationDivisor) / sheets

/-- The number of indices through a displayed initial segment of denominator powers. -/
@[expose] def Curve.differentialPrefixDimension {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) (count : Nat) : Nat :=
  Family.total count (fun family => curve.differentialCount (family + 1))

/-- The total size of the finite denominator index families of the power curve. -/
@[expose] def Curve.differentialDimension {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) : Nat := curve.differentialPrefixDimension (sheets - 1)

/-- A consecutive monomial differential index on the original power curve.

Decoding retains the original denominator family and its bounded local
numerator index. The original curve remains the nominal parent, so equal
family dimensions alone cannot identify differently owned differentials. -/
abbrev Differential {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) :=
  Family.Index curve (sheets - 1) (fun family => curve.differentialCount (family + 1))

/-- Recover the original denominator family of a retained differential index. -/
@[expose] def Differential.denominator {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} (differential : Differential curve) : Fin (sheets - 1) :=
  differential.family

/-- Recover the bounded numerator index in the same original denominator family. -/
@[expose] def Differential.localIndex {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} (differential : Differential curve) :
    Fin (curve.differentialCount (differential.denominator.val + 1)) := differential.entry

/-- Retain an original denominator and numerator coordinate as one consecutive monomial index. -/
@[expose] def Differential.ofFamily {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) (denominator : Fin (sheets - 1))
    (index : Fin (curve.differentialCount (denominator.val + 1))) : Differential curve :=
  Family.Index.ofCoordinate ⟨denominator, index⟩

/-- A family constructor recovers the same original denominator index. -/
theorem Differential.ofFamily_denominator {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) (denominator : Fin (sheets - 1))
    (index : Fin (curve.differentialCount (denominator.val + 1))) :
    (ofFamily curve denominator index).denominator = denominator :=
  Family.Index.family_ofCoordinate (parent := curve)
    (sizes := fun family => curve.differentialCount (family + 1)) ⟨denominator, index⟩

/-- The positive denominator exponent of the indexed monomial differential. -/
@[expose] def Differential.denominatorPower {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} (differential : Differential curve) : Nat :=
  differential.denominator.val + 1

/-- The x exponent of the indexed monomial differential. -/
@[expose] def Differential.exponent {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} (differential : Differential curve) : Nat :=
  differential.localIndex.val

/-- A family constructor retains the original x exponent within that same family. -/
theorem Differential.ofFamily_exponent {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) (denominator : Fin (sheets - 1))
    (index : Fin (curve.differentialCount (denominator.val + 1))) :
    (ofFamily curve denominator index).exponent = index.val :=
  Family.Index.entry_ofCoordinate_val (parent := curve)
    (sizes := fun family => curve.differentialCount (family + 1)) ⟨denominator, index⟩

/-- A family constructor retains the positive power of its original denominator. -/
theorem Differential.ofFamily_denominatorPower {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) (denominator : Fin (sheets - 1))
    (index : Fin (curve.differentialCount (denominator.val + 1))) :
    (ofFamily curve denominator index).denominatorPower = denominator.val + 1 :=
  congrArg (fun family : Fin (sheets - 1) => family.val + 1)
    (ofFamily_denominator curve denominator index)

/-- Construct the original curve's differential at one consecutive monomial index. -/
@[expose] def Differential.ofIndex {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) (index : Fin curve.differentialDimension) : Differential curve :=
  ⟨index⟩

/-- A consecutive index constructor retains the same original bounded index. -/
theorem Differential.ofIndex_index {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) (index : Fin curve.differentialDimension) :
    (ofIndex curve index).index = index := rfl

/-- Reconstructing a differential from its original consecutive index preserves it exactly. -/
theorem Differential.ofIndex_eq {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} (differential : Differential curve) :
    ofIndex curve differential.index = differential := by
  cases differential
  rfl

/-- Distinct consecutive indices select distinct retained differential indices. -/
theorem Differential.ofIndex_injective {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) : Function.Injective (ofIndex curve) := by
  intro first second same
  exact congrArg (fun differential : Differential curve => differential.index) same

/-- Enumerate the complete indexed monomial family on its original curve. -/
@[expose] def Curve.differentials {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) : List (Differential curve) :=
  List.ofFn (Differential.ofIndex curve)

/-- The complete differential enumeration has its original finite family dimension. -/
theorem Curve.differentials_length {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) : curve.differentials.length = curve.differentialDimension :=
  OfFn.Basic.length_ofFn

/-- Every original differential appears in the same curve's consecutive enumeration. -/
theorem Curve.differentials_complete {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) (differential : Differential curve) :
    differential ∈ curve.differentials :=
  OfFn.Basic.mem_ofFn.mpr ⟨differential.index, differential.ofIndex_eq⟩

/-- Every indexed denominator power is positive and strictly below the original sheet count. -/
theorem Differential.denominatorPower_bounds {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} (differential : Differential curve) :
    1 ≤ differential.denominatorPower ∧ differential.denominatorPower < sheets := by
  have bound := differential.denominator.isLt
  unfold denominatorPower
  constructor <;> omega0

/-- In three sheets the generic index family has precisely the two denominator powers. -/
theorem Differential.denominatorPower_cases {DegreeShape : CoefficientPolynomial → Type}
    {curve : Curve 3 DegreeShape} (differential : Differential curve) :
    differential.denominatorPower = 1 ∨ differential.denominatorPower = 2 := by
  have bounds := differential.denominatorPower_bounds
  omega0

/-- A finite monomial range is exactly its denominator-cleared infinity exponent bound.

The computed common divisor remains in the bound, so the characterization
also applies to non-coprime sheet counts and degrees. -/
theorem Curve.lt_differentialCount_iff {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) (sheetsPositive : 0 < sheets) (power exponent : Nat) :
    exponent < curve.differentialCount power ↔
      sheets * (exponent + 1) + curve.ramificationDivisor ≤ power * curve.polynomial.natDegree :=
  Division.lt_sub_div_iff_mul_succ_add_le _ _ _ _ sheetsPositive

/-- Every indexed monomial satisfies its denominator-cleared infinity exponent bound. -/
theorem Differential.infinity_bound {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} (differential : Differential curve) :
    sheets * (differential.exponent + 1) + curve.ramificationDivisor ≤
      differential.denominatorPower * curve.polynomial.natDegree := by
  have sheetsPositive : 0 < sheets := by
    have bound := differential.denominator.isLt
    omega0
  exact (curve.lt_differentialCount_iff sheetsPositive differential.denominatorPower differential.exponent).mp
    differential.localIndex.isLt

/-- Retain a monomial satisfying the bound in its original denominator family. -/
@[expose] def Differential.ofBound {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) (denominator : Fin (sheets - 1)) (exponent : Nat)
    (bound : sheets * (exponent + 1) + curve.ramificationDivisor ≤
      (denominator.val + 1) * curve.polynomial.natDegree) : Differential curve :=
  ofFamily curve denominator ⟨exponent, (curve.lt_differentialCount_iff
    (by have bounded := denominator.isLt; omega0) (denominator.val + 1) exponent).mpr bound⟩

/-- Complementary proper denominator families retain the exact zero-remainder deficit.

Subtracting the original common divisor gives the same quotient as
subtracting one from each degree multiple. The exceptional pair loses
one further index exactly when its product has zero sheet remainder.
-/
theorem Curve.differentialCount_add_complement {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) [Curve.Bounds curve]
    {power : Nat} (powerPositive : 0 < power) (powerBelow : power < sheets) :
    curve.differentialCount power + curve.differentialCount (sheets - power) +
      (if power * curve.polynomial.natDegree % sheets = 0 then 1 else 0) =
        curve.polynomial.natDegree - 1 := by
  have sheetsPositive : 0 < sheets := Nat.lt_trans powerPositive powerBelow
  have common (position : Nat) : curve.ramificationDivisor ∣ position * curve.polynomial.natDegree := by
    have divides := Divisibility.mul_right curve.ramificationDivisor_dvd_degree position
    exact (Nat.mul_comm curve.polynomial.natDegree position) ▸ divides
  have first := Division.sub_common_divisor_div (Nat.mul_pos powerPositive curve.degreePositive)
    sheetsPositive curve.ramificationDivisor_pos (common power) curve.ramificationDivisor_dvd_sheets
  have last := Division.sub_common_divisor_div
    (Nat.mul_pos (Subtraction.sub_pos_of_lt powerBelow) curve.degreePositive)
    sheetsPositive curve.ramificationDivisor_pos (common (sheets - power)) curve.ramificationDivisor_dvd_sheets
  unfold differentialCount
  rewrite [first, last]
  exact Division.complementary_sub_one_quotients curve.degreePositive powerPositive powerBelow

/-- The original proper denominator range has exactly divisor minus one zero remainders.

The computed quotient Bézout certificate identifies these indices with
multiples of the same divided sheet power. The indicator total uses the
unchanged original positive-index order and ordinary quotient increments.
-/
theorem Curve.zero_remainder_total {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) [Curve.Bounds curve] :
    Family.total (sheets - 1) (fun index =>
      if (index + 1) * curve.polynomial.natDegree % sheets = 0 then 1 else 0) =
        curve.ramificationDivisor - 1 := by
  have indicators (index : Nat) (_below : index < sheets - 1) :
      (if (index + 1) * curve.polynomial.natDegree % sheets = 0 then 1 else 0) =
        (if (index + 1) % curve.infinityBasePower = 0 then 1 else 0) := by
    have same := curve.power_degree_mod_eq_zero_iff (index + 1)
    by_cases zero : (index + 1) * curve.polynomial.natDegree % sheets = 0
    · rewrite [ite_eq_left zero, ite_eq_left (same.mp zero)]
      rfl
    · rewrite [ite_eq_right zero, ite_eq_right (fun reduced => zero (same.mpr reduced))]
      rfl
  have compared := Family.total_congr (sheets - 1) _ _ indicators
  have counted := Family.total_mod_zero (sheets - 1) curve.infinityBasePower_pos
  have factorization : curve.infinityBasePower * curve.ramificationDivisor = sheets :=
    Division.div_mul_cancel curve.ramificationDivisor_dvd_sheets
  have properCount : sheets - 1 = curve.infinityBasePower * curve.ramificationDivisor - 1 :=
    congrArg (· - 1) factorization.symm
  exact compared.trans (counted.trans
    ((congrArg (· / curve.infinityBasePower) properCount).trans
      (Division.mul_sub_one_div curve.ramificationDivisor curve.infinityBasePower_pos)))

/-- The exceptional original denominator positions have an exact ordered occurrence word.

A rank selects the positive multiple of the retained divided sheet power.
The same bounded quotient supplies the inverse at every zero remainder.
Strict increase preserves order and multiplicity, including degree one
and composite sheet counts; the word is not a replacement index family.
-/
theorem Curve.zero_remainder_indices {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) [Curve.Bounds curve] :
    ∃ entries : Fin (curve.ramificationDivisor - 1) → Fin (sheets - 1),
      (∀ rank, (entries rank).val + 1 = curve.infinityBasePower * (rank.val + 1)) ∧
      (List.ofFn entries).Nodup ∧
      (List.ofFn entries).Pairwise (fun first last => first.val < last.val) ∧
      (∀ index : Fin (sheets - 1), (index.val + 1) * curve.polynomial.natDegree % sheets = 0 ↔
        index ∈ List.ofFn entries) ∧
      (List.ofFn entries).length = curve.ramificationDivisor - 1 := by
  have factorization : curve.infinityBasePower * curve.ramificationDivisor = sheets :=
    Division.div_mul_cancel curve.ramificationDivisor_dvd_sheets
  let transported := congrArg (· - 1) factorization
  let entries : Fin (curve.ramificationDivisor - 1) → Fin (sheets - 1) := fun rank =>
    Fin.cast transported (properMultiple curve.infinityBasePower curve.ramificationDivisor
      curve.infinityBasePower_pos rank)
  have powerRead (rank : Fin (curve.ramificationDivisor - 1)) :
      (entries rank).val + 1 = curve.infinityBasePower * (rank.val + 1) :=
    properMultiple_power curve.infinityBasePower curve.ramificationDivisor curve.infinityBasePower_pos rank
  have injective : Function.Injective entries := by
    intro first last same
    apply properMultiple_injective curve.infinityBasePower curve.ramificationDivisor curve.infinityBasePower_pos
    apply Fin.ext
    exact congrArg (fun entry : Fin (sheets - 1) => entry.val) same
  refine ⟨entries, powerRead, OfFn.Nodup.nodup_ofFn_of_injective injective, ?_, ?_, OfFn.Basic.length_ofFn⟩
  · apply OfFn.Pairwise.pairwise_ofFn_direct entries
    intro first last before
    exact properMultiple_lt curve.infinityBasePower curve.ramificationDivisor curve.infinityBasePower_pos before
  · intro index
    constructor
    · intro zero
      have reduced := (curve.power_degree_mod_eq_zero_iff (index.val + 1)).mp zero
      let original := Fin.cast transported.symm index
      have divides : curve.infinityBasePower ∣ original.val + 1 := Divisibility.of_mod_eq_zero reduced
      obtain ⟨rank, same⟩ := properMultiple_complete curve.infinityBasePower curve.ramificationDivisor
        curve.infinityBasePower_pos original divides
      apply OfFn.Basic.mem_ofFn.mpr
      refine ⟨rank, ?_⟩
      apply Fin.ext
      exact congrArg
        (fun entry : Fin (curve.infinityBasePower * curve.ramificationDivisor - 1) => entry.val) same
    · intro member
      obtain ⟨rank, same⟩ := OfFn.Basic.mem_ofFn.mp member
      have original : curve.infinityBasePower ∣ (entries rank).val + 1 :=
        properMultiple_divides curve.infinityBasePower curve.ramificationDivisor curve.infinityBasePower_pos rank
      have divides : curve.infinityBasePower ∣ index.val + 1 := same ▸ original
      exact (curve.power_degree_mod_eq_zero_iff (index.val + 1)).mpr
        (Divisibility.mod_eq_zero_of_dvd divides)

/-- Twice the original differential dimension has exactly the computed gcd correction.

The same proper-power families are paired in reverse order. Their exact
zero-remainder deficits have the ordered multiplicity divisor minus one.
This evaluates the finite index owner and makes no analytic basis or
geometric genus assertion.
-/
theorem Curve.two_mul_differentialDimension {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) [Curve.Bounds curve] :
    2 * curve.differentialDimension + (curve.ramificationDivisor - 1) =
      (sheets - 1) * (curve.polynomial.natDegree - 1) := by
  have paired (index : Nat) (below : index < sheets - 1) :
      curve.differentialCount (index + 1) +
        curve.differentialCount ((sheets - 1 - 1 - index) + 1) +
          (if (index + 1) * curve.polynomial.natDegree % sheets = 0 then 1 else 0) =
            curve.polynomial.natDegree - 1 := by
    have powerBelow : index + 1 < sheets := by omega0
    have complement : sheets - 1 - 1 - index + 1 = sheets - (index + 1) := by omega0
    rewrite [complement]
    exact curve.differentialCount_add_complement (Nat.zero_lt_succ index) powerBelow
  have counted := Family.twice_total_add_of_reflection (sheets - 1)
    (fun family => curve.differentialCount (family + 1))
    (fun index => if (index + 1) * curve.polynomial.natDegree % sheets = 0 then 1 else 0)
    (curve.polynomial.natDegree - 1) paired
  exact (congrArg (2 * curve.differentialDimension + ·) curve.zero_remainder_total).symm.trans counted

/-- The original full differential index dimension is half the gcd-corrected predecessor product. -/
theorem Curve.differentialDimension_eq_half {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) [Curve.Bounds curve] :
    curve.differentialDimension =
      ((sheets - 1) * (curve.polynomial.natDegree - 1) - (curve.ramificationDivisor - 1)) / 2 := by
  have doubled : 2 * curve.differentialDimension =
      (sheets - 1) * (curve.polynomial.natDegree - 1) - (curve.ramificationDivisor - 1) := by
    have balanced := curve.two_mul_differentialDimension
    omega0
  exact (Division.mul_div_cancel_left curve.differentialDimension (show 0 < (2 : Nat) by decide)).symm.trans
    (congrArg (· / 2) doubled)

/-- The original full differential index dimension equals the same curve's gcd-corrected profile genus.

Both retained arithmetic owners have the same corrected predecessor-product
formula. This equality applies to every positive degree and sheet count,
including non-coprime inputs; it asserts no geometric basis identification.
-/
theorem Curve.differentialDimension_eq_genus {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) [Curve.Bounds curve] :
    curve.differentialDimension = curve.genusCertificate.genus :=
  curve.differentialDimension_eq_half.trans curve.genusCertificate_genus.symm

/-- Twice the original coprime differential index count equals the predecessor product.

Each denominator family is paired with its complementary original
power. The retained Bézout identity excludes zero remainders in each
proper pair, including even sheet counts and the central fixed power.
This counts the existing index families; it asserts no analytic basis.
-/
theorem CoprimeCurve.two_mul_differentialDimension {sheets : Nat} (curve : CoprimeCurve sheets) :
    2 * curve.toCurve.differentialDimension = (sheets - 1) * (curve.polynomial.natDegree - 1) := by
  have paired (index : Nat) (below : index < sheets - 1) :
      curve.toCurve.differentialCount (index + 1) +
        curve.toCurve.differentialCount ((sheets - 1 - 1 - index) + 1) =
          curve.polynomial.natDegree - 1 := by
    have powerBelow : index + 1 < sheets := by omega0
    have complement : sheets - 1 - 1 - index + 1 = sheets - (index + 1) := by omega0
    unfold Curve.differentialCount
    rewrite [curve.ramificationDivisor_eq_one, complement]
    exact curve.coprime.complementary_quotients (Nat.zero_lt_succ index) powerBelow
  exact Family.twice_total_of_reflection (sheets - 1)
    (fun family => curve.toCurve.differentialCount (family + 1))
    (curve.polynomial.natDegree - 1) paired

/-- The original coprime differential index dimension is half the predecessor product. -/
theorem CoprimeCurve.differentialDimension_eq_half {sheets : Nat} (curve : CoprimeCurve sheets) :
    curve.toCurve.differentialDimension = (sheets - 1) * (curve.polynomial.natDegree - 1) / 2 :=
  (Division.mul_div_cancel_left curve.toCurve.differentialDimension (show 0 < (2 : Nat) by decide)).symm.trans
    (congrArg (· / 2) curve.two_mul_differentialDimension)

/-- The generic family has degree minus one indices for three coprime sheets.

This is the three-sheet specialization of the original uniform family
count. Geometric genus and independence require their own proofs.
-/
theorem CoprimeCurve.differentialDimension_eq (curve : CoprimeCurve 3) :
    curve.toCurve.differentialDimension = curve.polynomial.natDegree - 1 := by
  have doubled := curve.two_mul_differentialDimension
  change 2 * curve.toCurve.differentialDimension = 2 * (curve.polynomial.natDegree - 1) at doubled
  omega0

/-- A degree-one power curve has no indexed monomial differential. -/
theorem Differential.degree_one_elim {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} (degreeOne : curve.polynomial.natDegree = 1)
    (differential : Differential curve) : False := by
  have bound := differential.infinity_bound
  have powers := differential.denominatorPower_bounds.2
  rw [degreeOne, Nat.mul_one, Nat.mul_succ] at bound
  omega0

/-- The original differential index family of a degree-one curve has dimension zero. -/
theorem Curve.differentialDimension_eq_zero_of_degree_one {sheets : Nat}
    {DegreeShape : CoefficientPolynomial → Type} (curve : Curve sheets DegreeShape)
    (degree : curve.polynomial.natDegree = 1) : curve.differentialDimension = 0 := by
  cases count : curve.differentialDimension with
  | zero => rfl
  | succ size =>
      let index : Fin curve.differentialDimension := ⟨0, count.symm ▸ Nat.zero_lt_succ size⟩
      exact ((Differential.ofIndex curve index).degree_one_elim degree).elim

/-- The complete differential enumeration of a degree-one curve is empty. -/
theorem Curve.differentials_eq_nil_of_degree_one {sheets : Nat}
    {DegreeShape : CoefficientPolynomial → Type} (curve : Curve sheets DegreeShape)
    (degree : curve.polynomial.natDegree = 1) : curve.differentials = [] :=
  List.eq_nil_of_length_eq_zero (curve.differentials_length.trans
    (curve.differentialDimension_eq_zero_of_degree_one degree))

end Purelib.Curves.Superelliptic
