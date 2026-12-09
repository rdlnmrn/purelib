module

public import Purelib.Curves.Hyperelliptic.Differentials.Basis.Parameter.Exact
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.Primitives.Laurent.OddPower.Residue
import Purelib.Curves.Hyperelliptic.Differentials.Basis.Parameter.Residue
import Purelib.Algebra.Field.ExplicitField
import Purelib.Data.Gaussian.Power
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-! # The signed cap residue test on the same retained even reduction -/

public section

namespace Purelib.Curves.Hyperelliptic.Differentials.Basis.Parameter

open Purelib.Algebra.Field (ExplicitField)
open Purelib.Algebra.Quadratic.Pair.Polynomial (Expression)
open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.Primitives
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.InfinityCoefficients (Jet JetAtOrder)
open Purelib.Curves.Hyperelliptic.Differentials.OddPower.Basic (OddPowerDifferential)
open Purelib.Curves.Hyperelliptic.Differentials.OddPower.Reduction (Preparation Chain)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial.Dense.Basic.DensePolynomial
open Purelib.Polynomial.Ascending.Gaussian
open Purelib.Polynomial.Ascending.Gaussian.Coefficient (coefficient EqualBelow)

variable {genus : Nat} {curve : HyperellipticCurve genus} {jet : Jet curve}
  {preparation : Preparation curve.polynomial curve.squarefree} {input : OddPowerDifferential curve.polynomial}

/-- The scaled remainder retains the original even affine coefficient bound. -/
private theorem even_remainder_scaled_small (reduced : Reduced curve jet preparation input)
    (even : curve.polynomial.natDegree = 2 * genus + 2) :
    let remainder := reduced.degree.remainder
    (remainder.numerator.scale remainder.scale).degreeCount ≤ 2 * genus + 1 := by
  let degree := reduced.degree
  have original := degree.remainder_small
  rewrite [even] at original
  exact (degreeCount_le_coeffs_length _).trans ((coeffs_length_scale_le _ _).trans
    ((degreeCount_le_coeffs_length _).trans (original.trans (by omega0))))

/-- The signed residue of the original even remainder vanishes exactly on its computed infinity kernel.

The bound and the zero-pair equation come from the same retained degree
reduction. The original supplied jet and its scaled remainder are reused
by the coordinate decomposition.
-/
theorem Reduced.even_cap_residue_zero_iff (reduced : Reduced curve jet preparation input)
    (even : curve.polynomial.natDegree = 2 * genus + 2) (origin : Canonical) (originNonzero : origin ≠ 0) :
    let remainder := reduced.degree.remainder
    OddPower.signedResidue remainder genus jet.val origin = 0 ↔
      infinityCoefficient curve jet (remainder.numerator.scale remainder.scale) = 0 := by
  let degree := reduced.degree
  exact OddPower.signedResidue_even_reduced_zero_iff degree.remainder even degree.remainder_pairs jet
    (even_remainder_scaled_small reduced even) origin originNonzero

/-- The signed residue of the retained even remainder detects representability of the original differential.

The original computed remainder and its signed cap factor determine the
test. Any successful representation uses a rational primitive admitted on
the original fibre, and vanishing yields the originally computed coordinates
and their retained primitive.
-/
theorem Reduced.even_cap_residue_zero_iff_representable (reduced : Reduced curve jet preparation input)
    (even : curve.polynomial.natDegree = 2 * genus + 2) (origin : Canonical) (originNonzero : origin ≠ 0) :
    OddPower.signedResidue reduced.degree.remainder genus jet.val origin = 0 ↔
      ∃ coordinates : Purelib.Data.Vector Canonical (2 * genus),
        ∃ primitive : Expression curve.polynomial, primitive.denominator.isZero = false ∧
          input.coefficient.Equal ((differential curve jet coordinates).coefficient.add primitive.derivative) :=
  (reduced.even_cap_residue_zero_iff even origin originNonzero).trans reduced.infinity_zero_iff_representable

/-- Successful coordinates are recovered from the same retained remainder with zero signed even cap residue. -/
def CoordinateReduction.ofEvenCapResidueZero (reduced : Reduced curve jet preparation input)
    (even : curve.polynomial.natDegree = 2 * genus + 2) (origin : Canonical) (originNonzero : origin ≠ 0)
    (zero : OddPower.signedResidue reduced.degree.remainder genus jet.val origin = 0) :
    CoordinateReduction curve jet preparation input :=
  ofInfinityZero reduced ((reduced.even_cap_residue_zero_iff even origin originNonzero).mp zero)

/-- Accumulate a common cap order from every actual member of the retained lowering chain. -/
private def chainCapOrder :
    {original : OddPowerDifferential curve.polynomial} → {pairs : Nat} →
      Chain curve.polynomial original pairs → Nat
  | original, 0, _ => original.numerator.natDegree
  | original, _ + 1, chain =>
      original.numerator.natDegree + chain.1.primitive.numerator.natDegree +
        chain.1.specification.differential.numerator.natDegree + chainCapOrder chain.2

/-- The accumulated cap order pays the original numerator of the current lowering chain. -/
private theorem chainCapOrder_input_le :
    {original : OddPowerDifferential curve.polynomial} → {pairs : Nat} →
      (chain : Chain curve.polynomial original pairs) → original.numerator.natDegree ≤ chainCapOrder chain
  | _, 0, _ => Nat.le_refl _
  | original, _ + 1, chain => by
      change original.numerator.natDegree ≤
        original.numerator.natDegree + chain.1.primitive.numerator.natDegree +
          chain.1.specification.differential.numerator.natDegree + chainCapOrder chain.2
      omega0

/-- A numerator covered by the cap order is covered by the original reciprocal padding. -/
private theorem clearingDegree_ge_order (original : OddPowerDifferential curve.polynomial) (order : Nat) :
    order ≤ OddPower.clearingDegree original order :=
  Nat.le_add_left _ _

/-- Compose the exact even cap identities along the original stored lowering chain. -/
private theorem chain_logarithmicCoefficient_even (even : curve.polynomial.natDegree = 2 * genus + 2)
    {order : Nat} {table : CoefficientPolynomial}
    (specification : InverseSquareRoot.Specification (InfinityCoefficients.radicand curve) order table) :
    {original : OddPowerDifferential curve.polynomial} → {pairs : Nat} →
      (chain : Chain curve.polynomial original pairs) → chainCapOrder chain ≤ order →
      OddPower.logarithmicCoefficient original order table =
        coefficient (InfinityCoefficients.radicand curve) 0 ^ pairs *
          OddPower.logarithmicCoefficient chain.remainder order table
  | original, 0, chain, _ => by
      change OddPower.logarithmicCoefficient original order table =
        coefficient (InfinityCoefficients.radicand curve) 0 ^ 0 *
          OddPower.logarithmicCoefficient chain.val order table
      rewrite [chain.property.1, pow_zero, one_mul]
      rfl
  | original, pairs + 1, chain, enough => by
      have components : original.numerator.natDegree + chain.1.primitive.numerator.natDegree +
          chain.1.specification.differential.numerator.natDegree + chainCapOrder chain.2 ≤ order := enough
      have lower : chainCapOrder chain.2 ≤ order := by omega0
      have first := OddPower.logarithmicCoefficient_even_step even chain.1 specification
        ((chainCapOrder_input_le chain).trans (enough.trans (clearingDegree_ge_order original order)))
        ((chainCapOrder_input_le chain.2).trans
          (lower.trans (clearingDegree_ge_order chain.1.remainder order)))
        ((show chain.1.primitive.numerator.natDegree ≤ order by omega0).trans (Nat.le_add_left _ _))
        ((show chain.1.specification.differential.numerator.natDegree ≤ order by omega0).trans
          (clearingDegree_ge_order chain.1.specification.differential order))
      have remaining := chain_logarithmicCoefficient_even even specification chain.2 lower
      change OddPower.logarithmicCoefficient original order table =
        coefficient (InfinityCoefficients.radicand curve) 0 ^ (pairs + 1) *
          OddPower.logarithmicCoefficient chain.2.remainder order table
      rewrite [first, remaining, pow_succ]
      ring1

/-- A common even-cap order covering every retained numerator and both exact reduction stages.

The genus-order jet is included along with the actual sizes of each retained
primitive, derivative, intermediate input and final remainder.
-/
def Reduced.capResidueOrder (reduced : Reduced curve jet preparation input) : Nat :=
  let degree := reduced.degree
  genus + chainCapOrder reduced.chain + reduced.chain.remainder.numerator.natDegree +
    degree.remainder.numerator.natDegree + degree.primitive.numerator.natDegree +
    degree.specification.differential.numerator.natDegree

/-- The reduction's cap order contains the original genus-order prefix. -/
theorem Reduced.genus_le_capResidueOrder (reduced : Reduced curve jet preparation input) :
    genus ≤ reduced.capResidueOrder := by
  let degree := reduced.degree
  change genus ≤ genus + chainCapOrder reduced.chain + reduced.chain.remainder.numerator.natDegree +
    degree.remainder.numerator.natDegree + degree.primitive.numerator.natDegree +
    degree.specification.differential.numerator.natDegree
  omega0

/-- Build one finite inverse-root table at the same original reduction's cap order. -/
def Reduced.capResidueJet (reduced : Reduced curve jet preparation input) :
    JetAtOrder curve reduced.capResidueOrder :=
  InfinityCoefficients.prepareAtOrder curve reduced.capResidueOrder

/-- The original even differential's cap pivot is its computed finite obstruction times the exact leading factor.

The proof transports the original cap polynomial through each stored
lowering step and the stored degree reduction. The extended jet reads
back onto the original genus jet used by the actual coordinate decision.
-/
theorem Reduced.logarithmicCoefficient_even_source (reduced : Reduced curve jet preparation input)
    (even : curve.polynomial.natDegree = 2 * genus + 2) :
    OddPower.logarithmicCoefficient input reduced.capResidueOrder reduced.capResidueJet.val =
      coefficient (InfinityCoefficients.radicand curve) 0 ^ input.denominatorPairs *
        (-infinityCoefficient curve jet
          (reduced.degree.remainder.numerator.scale reduced.degree.remainder.scale)) := by
  let chain := reduced.chain
  let degree := reduced.degree
  let order := reduced.capResidueOrder
  let table := reduced.capResidueJet
  have orderExact : order = genus + chainCapOrder chain + chain.remainder.numerator.natDegree +
      degree.remainder.numerator.natDegree + degree.primitive.numerator.natDegree +
      degree.specification.differential.numerator.natDegree := rfl
  have genusBound : genus ≤ order := by omega0
  have chainBound : chainCapOrder chain ≤ order := by omega0
  have lowered := chain_logarithmicCoefficient_even even table.property chain chainBound
  have common := OddPower.logarithmicCoefficient_even_numerator even degree table.property
    ((show chain.remainder.numerator.natDegree ≤ order by omega0).trans
      (clearingDegree_ge_order chain.remainder order))
    ((show degree.remainder.numerator.natDegree ≤ order by omega0).trans
      (clearingDegree_ge_order degree.remainder order))
    ((show degree.primitive.numerator.natDegree ≤ order by omega0).trans (Nat.le_add_left _ _))
    ((show degree.specification.differential.numerator.natDegree ≤ order by omega0).trans
      (clearingDegree_ge_order degree.specification.differential order))
  have agreement : EqualBelow (genus + 1) table.val jet.val := built_prefix curve jet order genusBound
  have readback := OddPower.logarithmicCoefficient_even_reduced_extended degree.remainder even
    degree.remainder_pairs jet genusBound agreement (even_remainder_scaled_small reduced even)
  change OddPower.logarithmicCoefficient input order table.val = _
  rewrite [lowered, common, readback]
  rfl

/-- Recover the literal coordinates of an even reduction when its source logarithmic coefficient vanishes.

The genus-order numerator bound allows the source zero to transport to the
order selected by this same lowering chain. Its nonzero leading factor
cancels, so the retained degree decomposition supplies its successful branch.
-/
def CoordinateReduction.ofEvenSourceResidueZero (reduced : Reduced curve jet preparation input)
    (even : curve.polynomial.natDegree = 2 * genus + 2)
    (bound : (input.numerator.scale input.scale).natDegree ≤ OddPower.clearingDegree input genus)
    (zero : OddPower.logarithmicCoefficient input genus jet.val = 0) :
    CoordinateReduction curve jet preparation input :=
  ofInfinityZero reduced (by
    have order := reduced.genus_le_capResidueOrder
    have agreement : EqualBelow (genus + 1) reduced.capResidueJet.val jet.val :=
      built_prefix curve jet reduced.capResidueOrder order
    have sourceZero : OddPower.logarithmicCoefficient input reduced.capResidueOrder reduced.capResidueJet.val = 0 :=
      (OddPower.logarithmicCoefficient_even_prefix input even order agreement bound).trans zero
    let obstruction := infinityCoefficient curve jet
      (reduced.degree.remainder.numerator.scale reduced.degree.remainder.scale)
    let leading := coefficient (InfinityCoefficients.radicand curve) 0 ^ input.denominatorPairs
    have leadingNonzero := ExplicitField.pow_ne_zero_of_ne_zero
      (InfinityCoefficients.radicand_zero_nonzero curve) input.denominatorPairs
    have scaled : leading * (-obstruction) = 0 :=
      (reduced.logarithmicCoefficient_even_source even).symm.trans sourceZero
    have negated : -obstruction = 0 := by
      apply ExplicitField.eq_of_mul_eq_mul_left leadingNonzero
      rewrite [mul_zero]
      exact scaled
    change obstruction = 0
    calc
      obstruction = -(-obstruction) := by ring1
      _ = 0 := by rewrite [negated]; ring1)

/-- The even source pivot differs from its retained remainder pivot by the exact leading coefficient power. -/
theorem Reduced.logarithmicCoefficient_even_source_eq_remainder (reduced : Reduced curve jet preparation input)
    (even : curve.polynomial.natDegree = 2 * genus + 2) :
    OddPower.logarithmicCoefficient input reduced.capResidueOrder reduced.capResidueJet.val =
      coefficient (InfinityCoefficients.radicand curve) 0 ^ input.denominatorPairs *
        OddPower.logarithmicCoefficient reduced.degree.remainder genus jet.val := by
  let degree := reduced.degree
  have readback := OddPower.logarithmicCoefficient_even_reduced degree.remainder even degree.remainder_pairs jet
    (even_remainder_scaled_small reduced even)
  rewrite [reduced.logarithmicCoefficient_even_source even]
  exact congrArg (fun value : Canonical =>
    coefficient (InfinityCoefficients.radicand curve) 0 ^ input.denominatorPairs * value) readback.symm

/-- The exact origin square cancels the leading–factor powers from the denominator reductions. -/
private theorem signedFactor_of_square (origin : Canonical) (originNonzero : origin ≠ 0) (pairs : Nat) :
    (origin ^ 2) ^ pairs * origin⁻¹ ^ (2 * pairs + 1) = origin⁻¹ := by
  have inverseSquare : origin ^ 2 * origin⁻¹ ^ 2 = 1 := by
    rewrite [← Purelib.Data.Gaussian.Power.mul_pow, ExplicitField.mul_inv_cancel _ originNonzero, one_pow]
    rfl
  rewrite [pow_add, pow_mul, pow_one]
  calc
    _ = ((origin ^ 2) ^ pairs * (origin⁻¹ ^ 2) ^ pairs) * origin⁻¹ := by ring1
    _ = _ := by
      rewrite [← Purelib.Data.Gaussian.Power.mul_pow, inverseSquare, one_pow, one_mul]
      rfl

/-- The original even differential and its retained remainder have the same signed cap residue.

Both readings use the same signed origin root of the actual reversed
radicand. The original arbitrary-power differential uses its computed
extended jet, and the reduced differential uses its retained genus jet.
-/
theorem Reduced.signedResidue_even_source_eq_remainder (reduced : Reduced curve jet preparation input)
    (even : curve.polynomial.natDegree = 2 * genus + 2)
    (origin : Canonical) (originNonzero : origin ≠ 0)
    (originSquare : origin ^ 2 = coefficient (InfinityCoefficients.radicand curve) 0) :
    OddPower.signedResidue input reduced.capResidueOrder reduced.capResidueJet.val origin =
      OddPower.signedResidue reduced.degree.remainder genus jet.val origin := by
  let degree := reduced.degree
  have exponent : degree.remainder.denominatorExponent = 1 := by
    change reduced.degree.remainder.denominatorExponent = 1
    rewrite [OddPowerDifferential.denominatorExponent, degree.remainder_pairs]
    rfl
  rewrite [OddPower.signedResidue, OddPower.signedResidue, reduced.logarithmicCoefficient_even_source_eq_remainder even,
    exponent, pow_one, ← originSquare]
  let coefficientValue := OddPower.logarithmicCoefficient degree.remainder genus jet.val
  change (((origin ^ 2) ^ input.denominatorPairs) * coefficientValue) * origin⁻¹ ^ (2 * input.denominatorPairs + 1) =
    coefficientValue * origin⁻¹
  calc
    _ = coefficientValue * ((origin ^ 2) ^ input.denominatorPairs * origin⁻¹ ^ (2 * input.denominatorPairs + 1)) := by
      ring1
    _ = _ := by
      rewrite [signedFactor_of_square origin originNonzero input.denominatorPairs]
      rfl

/-- The original arbitrary-power even cap residue detects representability modulo an admitted exact differential.

For vanishing, any nonzero displayed origin value pays the sign factor.
The literal original normalized cap pivot and the computed coordinate
obstruction differ by a nonzero leading coefficient power.
-/
theorem Reduced.signedResidue_even_source_zero_iff_representable (reduced : Reduced curve jet preparation input)
    (even : curve.polynomial.natDegree = 2 * genus + 2) (origin : Canonical) (originNonzero : origin ≠ 0) :
    OddPower.signedResidue input reduced.capResidueOrder reduced.capResidueJet.val origin = 0 ↔
      ∃ coordinates : Purelib.Data.Vector Canonical (2 * genus),
        ∃ primitive : Expression curve.polynomial, primitive.denominator.isZero = false ∧
          input.coefficient.Equal ((differential curve jet coordinates).coefficient.add primitive.derivative) := by
  let degree := reduced.degree
  let value := infinityCoefficient curve jet (degree.remainder.numerator.scale degree.remainder.scale)
  let leading := coefficient (InfinityCoefficients.radicand curve) 0 ^ input.denominatorPairs
  let signed := origin⁻¹ ^ input.denominatorExponent
  have leadingNonzero : leading ≠ 0 :=
    ExplicitField.pow_ne_zero_of_ne_zero (InfinityCoefficients.radicand_zero_nonzero curve) _
  have signedNonzero : signed ≠ 0 := ExplicitField.pow_ne_zero_of_ne_zero (ExplicitField.inv_ne_zero originNonzero) _
  rewrite [OddPower.signedResidue, reduced.logarithmicCoefficient_even_source even]
  refine Iff.trans ?_ reduced.infinity_zero_iff_representable
  change leading * (-value) * signed = 0 ↔ value = 0
  constructor
  · intro zero
    have unscaled : leading * (-value) = 0 := by
      apply ExplicitField.eq_of_mul_eq_mul_right signedNonzero
      rewrite [zero_mul]
      exact zero
    have negated : -value = 0 := by
      apply ExplicitField.eq_of_mul_eq_mul_left leadingNonzero
      rewrite [mul_zero]
      exact unscaled
    calc
      value = -(-value) := by ring1
      _ = 0 := by rewrite [negated]; ring1
  · intro zero
    rewrite [zero]
    ring1

end Purelib.Curves.Hyperelliptic.Differentials.Basis.Parameter

end
