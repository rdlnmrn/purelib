module

public import Purelib.Data.Sign.Pair.Cut
public import Purelib.Data.Sign.CauchyIndex.Product
public import Purelib.Data.Rat.Sign.Typed
import Purelib.Data.Rat.Sign.ComplexProduct
import Purelib.Data.Rat.Sign.Typed.Compatibility
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

public import Purelib.Geometry.Rational.Plane.Turn.Direction.Cyclic
import Purelib.Tactic.QuotientFreeOmega

/-!
# Integer branch carries at the positive-real cut

The original left direction and actual projected product decide whether a
positive turn crosses the cut. Its zero-or-one carry is linked to the derived
cyclic orientation index. The integer carry cocycle follows from orientation
invariance and the four-ray telescoping identity.
-/

public section

namespace Purelib.Geometry.Rational.Plane.Turn.Direction

open Purelib.Data.Rat.Fraction (Rational)

variable {parameter : Rational}

/-- Compute the branch carry from the original left ray and an already retained product ray. -/
@[expose] def branchCarry (left product : Direction parameter) : Int :=
  if Before product left then 1 else 0

/-- Compute the projected product once and its integer crossing at the original cut. -/
@[expose] def carry (positive : 0 < parameter) (left right : Direction parameter) : Int :=
  let product := multiply positive left right
  branchCarry left product

/-- The retained branch count is one precisely when the product strictly precedes its original left ray. -/
theorem branchCarry_of_before (left product : Direction parameter) (before : Before product left) :
    branchCarry left product = 1 := by
  unfold branchCarry
  rewrite [ite_eq_left before]
  rfl

/-- A product that does not strictly precede the original left ray has branch count zero. -/
theorem branchCarry_of_not_before (left product : Direction parameter) (before : ¬ Before product left) :
    branchCarry left product = 0 := by
  unfold branchCarry
  rewrite [ite_eq_right before]
  rfl

/-- Branch count one is equivalent to the original strict crossing of the fixed cut. -/
theorem branchCarry_eq_one_iff (left product : Direction parameter) :
    branchCarry left product = 1 ↔ Before product left := by
  constructor
  · intro count
    by_cases crossing : Before product left
    · exact crossing
    · rewrite [branchCarry_of_not_before left product crossing] at count
      exact False.elim ((by decide : (0 : Int) ≠ 1) count)
  · exact branchCarry_of_before left product

/-- Branch count zero is equivalent to absence of the original strict cut crossing. -/
theorem branchCarry_eq_zero_iff (left product : Direction parameter) :
    branchCarry left product = 0 ↔ ¬ Before product left := by
  constructor
  · intro count crossing
    rewrite [branchCarry_of_before left product crossing] at count
    exact (by decide : (1 : Int) ≠ 0) count
  · exact branchCarry_of_not_before left product

/-- A supplied actual-product equation lets composition reuse that exact retained product for its carry. -/
theorem carry_of_product (positive : 0 < parameter) (left right product : Direction parameter)
    (product_eq : product = multiply positive left right) : carry positive left right = branchCarry left product :=
  congrArg (branchCarry left) product_eq.symm

/-- The initial positive real direction has no branch crossing when composed on the left. -/
theorem carry_one_left (positive : 0 < parameter) (direction : Direction parameter) :
    carry positive one direction = 0 := by
  unfold carry
  rewrite [one_multiply]
  exact branchCarry_of_not_before one direction (not_before_one direction)

/-- Composing with the initial direction on the right creates no additional branch crossing. -/
theorem carry_one_right (positive : 0 < parameter) (direction : Direction parameter) :
    carry positive direction one = 0 := by
  unfold carry
  rewrite [multiply_one]
  exact branchCarry_of_not_before direction direction (before_irrefl direction)

/-- Two positive half turns cross the original cut once, including its terminal positive-real ray. -/
theorem carry_halfTurns (positive : 0 < parameter) :
    carry positive (one : Direction parameter).opposite one.opposite = 1 := by
  have different : (one : Direction parameter).opposite ≠ one := by
    intro same
    exact not_upper_opposite_one (same.symm ▸ upper_one)
  unfold carry
  rewrite [opposite_one_multiply]
  exact branchCarry_of_before one.opposite one ((one_before_iff one.opposite).mpr different)

/-- The original ray is the initial ray exactly when this integer indicator is one. -/
private def originIndicator (direction : Direction parameter) : Int :=
  if Before one direction then 0 else 1

/-- The initial ray has indicator one under the half-open convention. -/
private theorem originIndicator_one : originIndicator (one : Direction parameter) = 1 := by
  unfold originIndicator
  rewrite [ite_eq_right (before_irrefl one)]
  rfl

/-- Every other original ray has initial-ray indicator zero. -/
private theorem originIndicator_of_ne (direction : Direction parameter) (different : direction ≠ one) :
    originIndicator direction = 0 := by
  unfold originIndicator
  rewrite [ite_eq_left ((one_before_iff direction).mpr different)]
  rfl

/-- The computed branch carry has the derived cyclic-orientation expression, including all repeated-ray cases. -/
private theorem carry_orientation (positive : 0 < parameter) (left right : Direction parameter) :
    2 * carry positive left right = 1 - originIndicator left - originIndicator right +
      originIndicator (multiply positive left right) - orientationIndex one left (multiply positive left right) := by
  let product := multiply positive left right
  change 2 * branchCarry left product = 1 - originIndicator left - originIndicator right +
    originIndicator product - orientationIndex one left product
  rcases before_trichotomy left product with forward | same | reverse
  · have productDifferent : product ≠ left := fun equal => before_irrefl left (equal ▸ forward)
    have rightDifferent : right ≠ one := fun equal => productDifferent
      ((congrArg (multiply positive left) equal).trans (multiply_one positive left))
    have productDifferentOne : product ≠ one := fun equal => not_before_one left (equal ▸ forward)
    rewrite [branchCarry_of_not_before left product (before_asymm left product forward),
      originIndicator_of_ne right rightDifferent, originIndicator_of_ne product productDifferentOne]
    by_cases leftOne : left = one
    · rewrite [leftOne, originIndicator_one, orientationIndex_repeat_first]
      rfl
    · have orientation := cyclic_of_before one left product ((one_before_iff left).mpr leftOne) forward
      rewrite [originIndicator_of_ne left leftOne, orientationIndex_of_cyclic one left product orientation]
      rfl
  · have rightOne : right = one := multiply_left_cancel positive left right one
      (same.symm.trans (multiply_one positive left).symm)
    rewrite [← same, rightOne, branchCarry_of_not_before left left (before_irrefl left),
      originIndicator_one, orientationIndex_repeat_last]
    omega0
  · have leftDifferent : left ≠ one := fun equal => not_before_one product (equal ▸ reverse)
    have productDifferent : product ≠ left := fun equal => before_irrefl left (equal ▸ reverse)
    have rightDifferent : right ≠ one := fun equal => productDifferent
      ((congrArg (multiply positive left) equal).trans (multiply_one positive left))
    rewrite [branchCarry_of_before left product reverse, originIndicator_of_ne left leftDifferent,
      originIndicator_of_ne right rightDifferent]
    by_cases productOne : product = one
    · rewrite [productOne, originIndicator_one, orientationIndex_repeat_ends]
      rfl
    · have orientation := cyclic_of_before one product left ((one_before_iff product).mpr productOne) reverse
      rewrite [originIndicator_of_ne product productOne, orientationIndex_reverse one left product,
        orientationIndex_of_cyclic one product left orientation]
      rfl

/-- Integer branch carries satisfy the cocycle on the same original positive parameter.

The four original rays are the initial ray, the first input, the first
product and the complete product. Their derived orientation indices telescope;
composition invariance transports the remaining triangle to the second pair.
-/
theorem carry_cocycle (positive : 0 < parameter) (first middle last : Direction parameter) :
    carry positive first middle + carry positive (multiply positive first middle) last =
      carry positive middle last + carry positive first (multiply positive middle last) := by
  let firstProduct := multiply positive first middle
  let lastProduct := multiply positive middle last
  let complete := multiply positive firstProduct last
  have associated : complete = multiply positive first lastProduct := multiply_assoc positive first middle last
  have orientation := orientationIndex_cocycle one first firstProduct complete
  have transported := orientationIndex_multiply positive first one middle lastProduct
  rewrite [multiply_one positive first] at transported
  change orientationIndex first firstProduct (multiply positive first lastProduct) =
    orientationIndex one middle lastProduct at transported
  rewrite [← associated] at transported
  have firstEquation := carry_orientation positive first middle
  have secondEquation := carry_orientation positive firstProduct last
  have thirdEquation := carry_orientation positive middle last
  have fourthEquation := carry_orientation positive first lastProduct
  change 2 * carry positive first middle = 1 - originIndicator first - originIndicator middle +
    originIndicator firstProduct - orientationIndex one first firstProduct at firstEquation
  change 2 * carry positive firstProduct last = 1 - originIndicator firstProduct - originIndicator last +
    originIndicator complete - orientationIndex one firstProduct complete at secondEquation
  change 2 * carry positive middle last = 1 - originIndicator middle - originIndicator last +
    originIndicator lastProduct - orientationIndex one middle lastProduct at thirdEquation
  rewrite [← associated] at fourthEquation
  change carry positive first middle + carry positive firstProduct last =
    carry positive middle last + carry positive first lastProduct
  omega0

/-- Every retained branch crossing is an integer between zero and one. -/
theorem branchCarry_bounds (left product : Direction parameter) :
    0 ≤ branchCarry left product ∧ branchCarry left product ≤ 1 := by
  constructor
  · unfold branchCarry
    split <;> decide
  · unfold branchCarry
    split <;> decide

/-- The actual same-parameter product carry has the exact zero-or-one integer bounds. -/
theorem carry_bounds (positive : 0 < parameter) (left right : Direction parameter) :
    0 ≤ carry positive left right ∧ carry positive left right ≤ 1 :=
  branchCarry_bounds left (multiply positive left right)

/-- The antisymmetric carry difference is additive in the original first argument. -/
private theorem carry_difference_add (positive : 0 < parameter) (first second third : Direction parameter) :
    carry positive (multiply positive first second) third - carry positive third (multiply positive first second) =
      (carry positive first third - carry positive third first) +
        (carry positive second third - carry positive third second) := by
  have firstEquation := carry_cocycle positive first second third
  have secondEquation := carry_cocycle positive third first second
  have thirdEquation := carry_cocycle positive first third second
  rewrite [multiply_comm positive third first] at secondEquation
  rewrite [multiply_comm positive third second] at thirdEquation
  omega0

/-- Integer branch carries are symmetric in the two original directions.

The cocycle makes their antisymmetric difference additive. Applying this to
one squared input doubles that difference, while both computed carries remain
between zero and one. Integer bounds force the original difference to vanish.
-/
theorem carry_comm (positive : 0 < parameter) (left right : Direction parameter) :
    carry positive left right = carry positive right left := by
  have doubled := carry_difference_add positive left left right
  have forwardBounds := carry_bounds positive (multiply positive left left) right
  have reverseBounds := carry_bounds positive right (multiply positive left left)
  have forwardNonnegative := forwardBounds.1
  have forwardUpper := forwardBounds.2
  have reverseNonnegative := reverseBounds.1
  have reverseUpper := reverseBounds.2
  clear forwardBounds reverseBounds
  omega0

/-- Rotation preserves strict direction order after including its actual zero-or-one branch counts.

When both original rays cross the cut equally, their projected products remain
strictly ordered. Otherwise the later original ray acquires the larger branch
count. The proof transports the original cyclic orientation and treats the
included initial ray separately.
-/
theorem carry_before (positive : 0 < parameter) (base left right : Direction parameter)
    (ordered : Before left right) :
    carry positive base left < carry positive base right ∨
      (carry positive base left = carry positive base right ∧
        Before (multiply positive base left) (multiply positive base right)) := by
  by_cases initial : left = one
  · cases initial
    rewrite [carry_one_right, multiply_one]
    let product := multiply positive base right
    by_cases crossing : Before product base
    · have count := branchCarry_of_before base product crossing
      change branchCarry base (multiply positive base right) = 1 at count
      change (0 : Int) < branchCarry base product ∨
        (0 = branchCarry base product ∧ Before base product)
      exact .inl (count ▸ (by decide : (0 : Int) < 1))
    · have distinct : base ≠ product := by
        intro same
        have rightOne := multiply_left_cancel positive base right one
          (same.symm.trans (multiply_one positive base).symm)
        exact not_before_one one (rightOne ▸ ordered)
      have forward : Before base product := by
        rcases before_trichotomy base product with forward | same | reverse
        · exact forward
        · exact False.elim (distinct same)
        · exact False.elim (crossing reverse)
      exact .inr ⟨(branchCarry_of_not_before base product crossing).symm, forward⟩
  · have orientation := cyclic_of_before one left right ((one_before_iff left).mpr initial) ordered
    have rotated := (cyclic_multiply_iff positive base one left right).mpr orientation
    rewrite [multiply_one positive base] at rotated
    rcases (cyclic_iff_before base (multiply positive base left) (multiply positive base right)).mp rotated with
      firstCase | secondCase | thirdCase
    · have firstCount := branchCarry_of_not_before base (multiply positive base left)
        (before_asymm _ _ firstCase.1)
      have secondCount := branchCarry_of_not_before base (multiply positive base right)
        (before_asymm _ _ (before_trans _ _ _ firstCase.1 firstCase.2))
      exact .inr ⟨firstCount.trans secondCount.symm, firstCase.2⟩
    · have firstCount := branchCarry_of_before base (multiply positive base left)
        (before_trans _ _ _ secondCase.1 secondCase.2)
      have secondCount := branchCarry_of_before base (multiply positive base right) secondCase.2
      exact .inr ⟨firstCount.trans secondCount.symm, secondCase.1⟩
    · have firstCount := branchCarry_of_not_before base (multiply positive base left)
        (before_asymm _ _ thirdCase.2)
      have secondCount := branchCarry_of_before base (multiply positive base right) thirdCase.1
      change branchCarry base (multiply positive base left) < branchCarry base (multiply positive base right) ∨ _
      rewrite [firstCount, secondCount]
      exact .inl (by decide)

/-- Successive rays in one original positive cyclic sector telescope their actual cut crossings.

The included base ray remains the same reference for both endpoint counts.
The three possible cut orders determine the local crossing without an input
winding integer or a choice of an angular representative.
-/
theorem branchCarry_telescope (base left right : Direction parameter) (oriented : Cyclic base left right) :
    branchCarry left right = branchCarry base right - branchCarry base left := by
  rcases (cyclic_iff_before base left right).mp oriented with first | second | third
  · have leftCount := branchCarry_of_not_before base left (before_asymm _ _ first.1)
    have rightCount := branchCarry_of_not_before base right
      (before_asymm _ _ (before_trans _ _ _ first.1 first.2))
    have stepCount := branchCarry_of_not_before left right (before_asymm _ _ first.2)
    rewrite [leftCount, rightCount, stepCount]
    rfl
  · have leftCount := branchCarry_of_before base left (before_trans _ _ _ second.1 second.2)
    have rightCount := branchCarry_of_before base right second.2
    have stepCount := branchCarry_of_not_before left right (before_asymm _ _ second.1)
    rewrite [leftCount, rightCount, stepCount]
    rfl
  · have leftCount := branchCarry_of_not_before base left (before_asymm _ _ third.2)
    have rightCount := branchCarry_of_before base right third.1
    have stepCount := branchCarry_of_before left right (before_trans _ _ _ third.1 third.2)
    rewrite [leftCount, rightCount, stepCount]
    rfl

section

open Purelib.Data (Sign)
open Purelib.Data.Sign.Pair
open Purelib.Data.Rat.Fraction.Order
open Purelib.Algebra.Quadratic (Pair)

/-- The finite product signs read the same quarter-phase defect and positive-cut carry, including every axis. -/
private theorem product_phase_table (a b c d e h : Sign)
    (leftNonzero : a ≠ .zero ∨ b ≠ .zero)
    (rightNonzero : c ≠ .zero ∨ d ≠ .zero)
    (productNonzero : e ≠ .zero ∨ h ≠ .zero)
    (compatible : Sign.ComplexProductCompatible a b c d e h) :
    Cut.quarterPhase a b + Cut.quarterPhase c d - Cut.quarterPhase e h +
      (Sign.productCorrection2 h b d : Int) =
      1 + 4 * (if ((h = .positive ∨ h = .zero ∧ e = .positive) ∧
          ¬ (b = .positive ∨ b = .zero ∧ a = .positive)) ∨
        (((h = .positive ∨ h = .zero ∧ e = .positive) ↔
          (b = .positive ∨ b = .zero ∧ a = .positive)) ∧ d = .negative) then 1 else 0) := by
  revert leftNonzero rightNonzero productNonzero compatible
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases h <;> decide

/-- A rational positive sign is exactly its strict positive coordinate inequality. -/
private theorem positive_sign (value : Rational) :
    0 < value ↔ Sign.ofCoordinate value = .positive := by
  constructor
  · exact Sign.ofCoordinate_of_pos
  · intro actual
    rcases lt_trichotomy value 0 with negative | zero | positive
    · rewrite [Sign.ofCoordinate_of_neg negative] at actual
      cases actual
    · rewrite [zero, Sign.ofCoordinate_zero] at actual
      cases actual
    · exact positive

/-- A rational negative sign is exactly its strict negative coordinate inequality. -/
private theorem negative_sign (value : Rational) :
    value < 0 ↔ Sign.ofCoordinate value = .negative := by
  constructor
  · exact Sign.ofCoordinate_of_neg
  · intro actual
    rcases lt_trichotomy value 0 with negative | zero | positive
    · exact negative
    · rewrite [zero, Sign.ofCoordinate_zero] at actual
      cases actual
    · rewrite [Sign.ofCoordinate_of_pos positive] at actual
      cases actual

/-- The same retained ray's original included upper half is read by its two finite coordinate signs. -/
private theorem upper_signs (ray : Direction (1 : Rational)) :
    ray.Upper ↔ Sign.ofCoordinate ray.value.im = .positive ∨
      Sign.ofCoordinate ray.value.im = .zero ∧ Sign.ofCoordinate ray.value.re = .positive := by
  constructor
  · rintro (positive | ⟨zero, positive⟩)
    · exact .inl ((positive_sign _).mp positive)
    · exact .inr ⟨Sign.ofCoordinate_eq_zero_iff.mpr zero, (positive_sign _).mp positive⟩
  · rintro (positive | ⟨zero, positive⟩)
    · exact .inl ((positive_sign _).mpr positive)
    · exact .inr ⟨Sign.ofCoordinate_eq_zero_iff.mp zero, (positive_sign _).mpr positive⟩

/-- Genuine nonzero ray coordinates retain at least one nonzero finite sign. -/
private theorem nonzero_signs (ray : Direction (1 : Rational)) :
    Sign.ofCoordinate ray.value.re ≠ .zero ∨ Sign.ofCoordinate ray.value.im ≠ .zero := by
  by_cases realZero : ray.value.re = 0
  · apply Or.inr
    apply Sign.ofCoordinate_ne_zero_iff.mpr
    intro imaginaryZero
    apply ray.nonzero
    exact Pair.ext realZero imaginaryZero
  · exact .inl (Sign.ofCoordinate_ne_zero_iff.mpr realZero)

/-- The true projected product's reverse determinant reads the negative second-factor imaginary coordinate. -/
private theorem product_reverse_cross (left right : Direction (1 : Rational)) :
    0 < cross (multiply (by decide) left right) left ↔ right.value.im < 0 := by
  have actual := cross_multiply_pos_iff (by decide : (0 : Rational) < 1) left right one
  rewrite [multiply_one] at actual
  have scalar : cross right one = -right.value.im := by
    dsimp only [cross, one]
    rewrite [Pair.one_re, Pair.one_im]
    ring1
  rewrite [scalar] at actual
  constructor
  · intro positive
    have negative := Arithmetic.neg_lt_neg_direct (actual.mp positive)
    rewrite [show -(-right.value.im) = right.value.im by ring1,
      show -(0 : Rational) = 0 by decide] at negative
    exact negative
  · intro negative
    apply actual.mpr
    have positive := Arithmetic.neg_lt_neg_direct negative
    exact (show (0 : Rational) = -0 by decide).trans_lt positive

/-- Normalize the actual factor product without changing its finite coordinate compatibility. -/
private theorem product_signs (left right product : Direction (1 : Rational))
    (actual : product = multiply (by decide) left right) :
    Sign.ComplexProductCompatible
      (Sign.ofCoordinate left.value.re) (Sign.ofCoordinate left.value.im)
      (Sign.ofCoordinate right.value.re) (Sign.ofCoordinate right.value.im)
      (Sign.ofCoordinate product.value.re) (Sign.ofCoordinate product.value.im) := by
  let pair := left.value * right.value
  have nonzero : pair ≠ 0 := Pair.mul_ne_zero_of_pos_parameter (by decide)
    left.value right.value left.nonzero right.nonzero
  have positive : 0 < pair.l1Norm := pair.l1Norm_pos nonzero
  have rescale : pair = Pair.scale pair.l1Norm product.value := by
    rewrite [actual]
    exact ofPair_rescale pair nonzero
  have real := congrArg Pair.re rescale
  have imaginary := congrArg Pair.im rescale
  change pair.re = pair.l1Norm * product.value.re at real
  change pair.im = pair.l1Norm * product.value.im at imaginary
  have realSign : Sign.ofCoordinate pair.re = Sign.ofCoordinate product.value.re :=
    (congrArg Sign.ofCoordinate real).trans
      (Purelib.Data.Rat.Sign.Typed.Compatibility.ofCoordinate_mul_pos_left _ _ positive)
  have imaginarySign : Sign.ofCoordinate pair.im = Sign.ofCoordinate product.value.im :=
    (congrArg Sign.ofCoordinate imaginary).trans
      (Purelib.Data.Rat.Sign.Typed.Compatibility.ofCoordinate_mul_pos_left _ _ positive)
  have compatible := Purelib.Data.Rat.Sign.ComplexProduct.sign_complexProductCompatible
    left.value.re left.value.im right.value.re right.value.im
  have realPair : pair.re = left.value.re * right.value.re - left.value.im * right.value.im := by
    change left.value.re * right.value.re - 1 * left.value.im * right.value.im = _
    ring1
  have imaginaryPair : pair.im = left.value.re * right.value.im + left.value.im * right.value.re := rfl
  rewrite [← realPair, ← imaginaryPair, realSign, imaginarySign] at compatible
  exact compatible

/-- Actual product rays derive the original Cauchy endpoint correction from their included-cut carry.

The three directions retain their own normalized coordinates. The genuine
product equation supplies the finite compatibility and actual determinant
order; no count or winding relation is assumed. All real/imaginary axes and
the included positive-real endpoint remain part of the finite calculation.
-/
theorem carry_phase_correction (left right product : Direction (1 : Rational))
    (actual : product = multiply (by decide) left right) :
    Cut.quarterPhase (Sign.ofCoordinate left.value.re) (Sign.ofCoordinate left.value.im) +
      Cut.quarterPhase (Sign.ofCoordinate right.value.re) (Sign.ofCoordinate right.value.im) -
      Cut.quarterPhase (Sign.ofCoordinate product.value.re) (Sign.ofCoordinate product.value.im) +
      (Sign.productCorrection2 (Sign.ofCoordinate product.value.im)
        (Sign.ofCoordinate left.value.im) (Sign.ofCoordinate right.value.im) : Int) =
      1 + 4 * carry (by decide) left right := by
  have finite := product_phase_table
    (Sign.ofCoordinate left.value.re) (Sign.ofCoordinate left.value.im)
    (Sign.ofCoordinate right.value.re) (Sign.ofCoordinate right.value.im)
    (Sign.ofCoordinate product.value.re) (Sign.ofCoordinate product.value.im)
    (nonzero_signs left) (nonzero_signs right) (nonzero_signs product) (product_signs left right product actual)
  have crossSign : 0 < cross product left ↔ Sign.ofCoordinate right.value.im = .negative := by
    rewrite [actual]
    exact (product_reverse_cross left right).trans (negative_sign right.value.im)
  let condition := ((Sign.ofCoordinate product.value.im = .positive ∨
      Sign.ofCoordinate product.value.im = .zero ∧ Sign.ofCoordinate product.value.re = .positive) ∧
      ¬ (Sign.ofCoordinate left.value.im = .positive ∨
        Sign.ofCoordinate left.value.im = .zero ∧ Sign.ofCoordinate left.value.re = .positive)) ∨
    (((Sign.ofCoordinate product.value.im = .positive ∨
      Sign.ofCoordinate product.value.im = .zero ∧ Sign.ofCoordinate product.value.re = .positive) ↔
      (Sign.ofCoordinate left.value.im = .positive ∨
        Sign.ofCoordinate left.value.im = .zero ∧ Sign.ofCoordinate left.value.re = .positive)) ∧
      Sign.ofCoordinate right.value.im = .negative)
  have before : Before product left ↔ condition := by
    constructor
    · rintro (⟨productUpper, leftLower⟩ | ⟨halves, positive⟩)
      · exact .inl ⟨(upper_signs product).mp productUpper,
          fun upper => leftLower ((upper_signs left).mpr upper)⟩
      · exact .inr ⟨⟨fun upper => (upper_signs left).mp (halves.mp ((upper_signs product).mpr upper)),
          fun upper => (upper_signs product).mp (halves.mpr ((upper_signs left).mpr upper))⟩,
          crossSign.mp positive⟩
    · rintro (⟨productUpper, leftLower⟩ | ⟨halves, negative⟩)
      · exact .inl ⟨(upper_signs product).mpr productUpper,
          fun upper => leftLower ((upper_signs left).mp upper)⟩
      · exact .inr ⟨⟨fun upper => (upper_signs left).mpr (halves.mp ((upper_signs product).mp upper)),
          fun upper => (upper_signs product).mpr (halves.mpr ((upper_signs left).mp upper))⟩,
          crossSign.mpr negative⟩
  have retained := carry_of_product (by decide) left right product actual
  by_cases crossed : Before product left
  · rewrite [retained, branchCarry_of_before left product crossed]
    exact finite.trans (by rewrite [ite_eq_left (before.mp crossed)]; rfl)
  · rewrite [retained, branchCarry_of_not_before left product crossed]
    exact finite.trans (by rewrite [ite_eq_right (fun h => crossed (before.mpr h))]; rfl)

end

section

open Purelib.Data (Sign)
open Purelib.Data.Sign.Pair
open Purelib.Data.Rat.Fraction.Order
open Purelib.Algebra.Quadratic (Pair)

/-- The same retained ray's original included upper half is read by its two finite coordinate signs. -/
private theorem parameter_upper_signs (ray : Direction parameter) :
    ray.Upper ↔ Sign.ofCoordinate ray.value.im = .positive ∨
      Sign.ofCoordinate ray.value.im = .zero ∧ Sign.ofCoordinate ray.value.re = .positive := by
  constructor
  · rintro (positive | ⟨zero, positive⟩)
    · exact .inl ((positive_sign _).mp positive)
    · exact .inr ⟨Sign.ofCoordinate_eq_zero_iff.mpr zero, (positive_sign _).mp positive⟩
  · rintro (positive | ⟨zero, positive⟩)
    · exact .inl ((positive_sign _).mpr positive)
    · exact .inr ⟨Sign.ofCoordinate_eq_zero_iff.mp zero, (positive_sign _).mpr positive⟩

/-- Genuine nonzero ray coordinates retain at least one nonzero finite sign. -/
private theorem parameter_nonzero_signs (ray : Direction parameter) :
    Sign.ofCoordinate ray.value.re ≠ .zero ∨ Sign.ofCoordinate ray.value.im ≠ .zero := by
  by_cases realZero : ray.value.re = 0
  · apply Or.inr
    apply Sign.ofCoordinate_ne_zero_iff.mpr
    intro imaginaryZero
    apply ray.nonzero
    exact Pair.ext realZero imaginaryZero
  · exact .inl (Sign.ofCoordinate_ne_zero_iff.mpr realZero)

/-- The true projected product's reverse determinant reads the negative second-factor imaginary coordinate. -/
private theorem parameter_product_reverse_cross (parameterPositive : 0 < parameter) (left right : Direction parameter) :
    0 < cross (multiply parameterPositive left right) left ↔ right.value.im < 0 := by
  have actual := cross_multiply_pos_iff parameterPositive left right one
  rewrite [multiply_one] at actual
  have scalar : cross right one = -right.value.im := by
    dsimp only [cross, one]
    rewrite [Pair.one_re, Pair.one_im]
    ring1
  rewrite [scalar] at actual
  constructor
  · intro positive
    have negative := Arithmetic.neg_lt_neg_direct (actual.mp positive)
    rewrite [show -(-right.value.im) = right.value.im by ring1,
      show -(0 : Rational) = 0 by decide] at negative
    exact negative
  · intro negative
    apply actual.mpr
    have positive := Arithmetic.neg_lt_neg_direct negative
    exact (show (0 : Rational) = -0 by decide).trans_lt positive

/-- Normalize the actual factor product without changing its finite coordinate compatibility. -/
private theorem parameter_product_signs (parameterPositive : 0 < parameter) (left right product : Direction parameter)
    (actual : product = multiply parameterPositive left right) :
    Sign.ComplexProductCompatible
      (Sign.ofCoordinate left.value.re) (Sign.ofCoordinate left.value.im)
      (Sign.ofCoordinate right.value.re) (Sign.ofCoordinate right.value.im)
      (Sign.ofCoordinate product.value.re) (Sign.ofCoordinate product.value.im) := by
  let pair := left.value * right.value
  have nonzero : pair ≠ 0 := Pair.mul_ne_zero_of_pos_parameter parameterPositive
    left.value right.value left.nonzero right.nonzero
  have positive : 0 < pair.l1Norm := pair.l1Norm_pos nonzero
  have rescale : pair = Pair.scale pair.l1Norm product.value := by
    rewrite [actual]
    exact ofPair_rescale pair nonzero
  have real := congrArg Pair.re rescale
  have imaginary := congrArg Pair.im rescale
  change pair.re = pair.l1Norm * product.value.re at real
  change pair.im = pair.l1Norm * product.value.im at imaginary
  have realSign : Sign.ofCoordinate pair.re = Sign.ofCoordinate product.value.re :=
    (congrArg Sign.ofCoordinate real).trans
      (Purelib.Data.Rat.Sign.Typed.Compatibility.ofCoordinate_mul_pos_left _ _ positive)
  have imaginarySign : Sign.ofCoordinate pair.im = Sign.ofCoordinate product.value.im :=
    (congrArg Sign.ofCoordinate imaginary).trans
      (Purelib.Data.Rat.Sign.Typed.Compatibility.ofCoordinate_mul_pos_left _ _ positive)
  have compatible := Purelib.Data.Rat.Sign.ComplexProduct.sign_quadraticProductCompatible parameter parameterPositive
    left.value.re left.value.im right.value.re right.value.im
  have realPair : pair.re = left.value.re * right.value.re - parameter * left.value.im * right.value.im := by
    change left.value.re * right.value.re - parameter * left.value.im * right.value.im = _
    ring1
  have imaginaryPair : pair.im = left.value.re * right.value.im + left.value.im * right.value.re := rfl
  rewrite [← realPair, ← imaginaryPair, realSign, imaginarySign] at compatible
  exact compatible

/-- Actual product rays derive the original Cauchy endpoint correction from their included-cut carry.

The three directions retain their own normalized coordinates. The genuine
product equation supplies the finite compatibility and actual determinant
order; no count or winding relation is assumed. All real/imaginary axes and
the included positive-real endpoint remain part of the finite calculation.
-/
theorem carry_phase_correction_of_positive_parameter (parameterPositive : 0 < parameter) (left right product
  : Direction parameter)
    (actual : product = multiply parameterPositive left right) :
    Cut.quarterPhase (Sign.ofCoordinate left.value.re) (Sign.ofCoordinate left.value.im) +
      Cut.quarterPhase (Sign.ofCoordinate right.value.re) (Sign.ofCoordinate right.value.im) -
      Cut.quarterPhase (Sign.ofCoordinate product.value.re) (Sign.ofCoordinate product.value.im) +
      (Sign.productCorrection2 (Sign.ofCoordinate product.value.im)
        (Sign.ofCoordinate left.value.im) (Sign.ofCoordinate right.value.im) : Int) =
      1 + 4 * carry parameterPositive left right := by
  have finite := product_phase_table
    (Sign.ofCoordinate left.value.re) (Sign.ofCoordinate left.value.im)
    (Sign.ofCoordinate right.value.re) (Sign.ofCoordinate right.value.im)
    (Sign.ofCoordinate product.value.re) (Sign.ofCoordinate product.value.im)
    (parameter_nonzero_signs left) (parameter_nonzero_signs right) (parameter_nonzero_signs product)
      (parameter_product_signs parameterPositive left right product actual)
  have crossSign : 0 < cross product left ↔ Sign.ofCoordinate right.value.im = .negative := by
    rewrite [actual]
    exact (parameter_product_reverse_cross parameterPositive left right).trans (negative_sign right.value.im)
  let condition := ((Sign.ofCoordinate product.value.im = .positive ∨
      Sign.ofCoordinate product.value.im = .zero ∧ Sign.ofCoordinate product.value.re = .positive) ∧
      ¬ (Sign.ofCoordinate left.value.im = .positive ∨
        Sign.ofCoordinate left.value.im = .zero ∧ Sign.ofCoordinate left.value.re = .positive)) ∨
    (((Sign.ofCoordinate product.value.im = .positive ∨
      Sign.ofCoordinate product.value.im = .zero ∧ Sign.ofCoordinate product.value.re = .positive) ↔
      (Sign.ofCoordinate left.value.im = .positive ∨
        Sign.ofCoordinate left.value.im = .zero ∧ Sign.ofCoordinate left.value.re = .positive)) ∧
      Sign.ofCoordinate right.value.im = .negative)
  have before : Before product left ↔ condition := by
    constructor
    · rintro (⟨productUpper, leftLower⟩ | ⟨halves, positive⟩)
      · exact .inl ⟨(parameter_upper_signs product).mp productUpper,
          fun upper => leftLower ((parameter_upper_signs left).mpr upper)⟩
      · exact .inr ⟨⟨fun upper => (parameter_upper_signs left).mp (halves.mp ((parameter_upper_signs
        product).mpr upper)),
          fun upper => (parameter_upper_signs product).mp (halves.mpr ((parameter_upper_signs left).mpr upper))⟩,
          crossSign.mp positive⟩
    · rintro (⟨productUpper, leftLower⟩ | ⟨halves, negative⟩)
      · exact .inl ⟨(parameter_upper_signs product).mpr productUpper,
          fun upper => leftLower ((parameter_upper_signs left).mp upper)⟩
      · exact .inr ⟨⟨fun upper => (parameter_upper_signs left).mpr (halves.mp ((parameter_upper_signs
        product).mp upper)),
          fun upper => (parameter_upper_signs product).mpr (halves.mpr ((parameter_upper_signs left).mp upper))⟩,
          crossSign.mpr negative⟩
  have retained := carry_of_product parameterPositive left right product actual
  by_cases crossed : Before product left
  · rewrite [retained, branchCarry_of_before left product crossed]
    exact finite.trans (by rewrite [ite_eq_left (before.mp crossed)]; rfl)
  · rewrite [retained, branchCarry_of_not_before left product crossed]
    exact finite.trans (by rewrite [ite_eq_right (fun h => crossed (before.mpr h))]; rfl)

end

end Purelib.Geometry.Rational.Plane.Turn.Direction

public section

namespace Purelib.Geometry.Rational.Plane.Turn.Direction

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order

variable {parameter : Rational}

/-- The branch count and both original endpoint indicators read the actual half-open positive-cut sector.

The initial cut ray contributes one and the terminal cut ray contributes
zero after the two endpoint corrections. Proper orientation excludes equal
or antipodal endpoint directions. The same original quadratic parameter,
normalized pairs and strict Before convention remain operands throughout.
-/
theorem branchCarry_cut (left right : Direction parameter) (proper : 0 < cross left right) :
    branchCarry left right + (if Before one left then 0 else 1) - (if Before one right then 0 else 1) =
      if 0 ≤ cross left one ∧ 0 < cross one right then 1 else 0 := by
  change branchCarry left right + originIndicator left - originIndicator right = _
  have gates (direction : Direction parameter) :
      cross direction one = -direction.value.im ∧ cross one direction = direction.value.im := by
    constructor
    · change direction.value.re * 0 - direction.value.im * 1 = -direction.value.im
      ring1
    · change 1 * direction.value.im - 0 * direction.value.re = direction.value.im
      ring1
  have upperZero (direction : Direction parameter) (upper : direction.Upper)
      (zero : direction.value.im = 0) : direction = one := by
    have onLine : cross direction one = 0 := by rewrite [(gates direction).1, zero]; ring1
    rcases (cross_zero_iff direction one).mp onLine with same | opposite
    · exact same
    · exact (not_upper_opposite_one (opposite ▸ upper)).elim
  have upperPositive (direction : Direction parameter) (upper : direction.Upper) (different : direction ≠ one) :
      0 < direction.value.im := by
    rcases upper with positive | onAxis
    · exact positive
    · exact (different (upperZero direction (.inr onAxis) onAxis.1)).elim
  have distinct : left ≠ right := by
    intro same
    rewrite [same, cross_self] at proper
    exact proper.false
  by_cases leftOne : left = one
  · have rightDifferent : right ≠ one := fun same => distinct (leftOne.trans same.symm)
    have before : ¬ Before right left := by rewrite [leftOne]; exact not_before_one right
    have rightPositive : 0 < right.value.im := by
      have original := proper
      rewrite [leftOne, (gates right).2] at original
      exact original
    have inside : 0 ≤ cross left one ∧ 0 < cross one right := by
      rewrite [leftOne, cross_self, (gates right).2]
      exact ⟨Basic.le_refl 0, rightPositive⟩
    rewrite [branchCarry_of_not_before left right before, ite_eq_left inside, leftOne, originIndicator_one,
      originIndicator_of_ne right rightDifferent]
    rfl
  · by_cases rightOne : right = one
    · have before : Before right left := rightOne.symm ▸ (one_before_iff left).mpr leftOne
      have outside : ¬ (0 ≤ cross left one ∧ 0 < cross one right) := by
        intro inside
        have impossible := inside.2
        rewrite [rightOne, cross_self] at impossible
        exact impossible.false
      rewrite [branchCarry_of_before left right before, ite_eq_right outside, originIndicator_of_ne left leftOne,
        rightOne, originIndicator_one]
      rfl
    · rewrite [originIndicator_of_ne left leftOne, originIndicator_of_ne right rightOne]
      by_cases leftUpper : left.Upper
      · have leftPositive := upperPositive left leftUpper leftOne
        have outside : ¬ (0 ≤ cross left one ∧ 0 < cross one right) := by
          intro inside
          have nonpositive := Arithmetic.neg_le_neg_direct inside.1
          rewrite [(gates left).1, neg_neg, neg_zero] at nonpositive
          exact leftPositive.not_ge nonpositive
        have forward : Before left right := by
          by_cases rightUpper : right.Upper
          · exact .inr ⟨⟨fun _ => rightUpper, fun _ => leftUpper⟩, proper⟩
          · exact .inl ⟨leftUpper, rightUpper⟩
        rewrite [branchCarry_of_not_before left right (before_asymm left right forward), ite_eq_right outside]
        rfl
      · by_cases rightUpper : right.Upper
        · have rightPositive := upperPositive right rightUpper rightOne
          have before : Before right left := .inl ⟨rightUpper, leftUpper⟩
          have inside : 0 ≤ cross left one ∧ 0 < cross one right := by
            rewrite [(gates left).1, (gates right).2]
            have bound := Arithmetic.neg_le_neg_direct (im_nonpos_of_lower left leftUpper)
            rewrite [neg_zero] at bound
            exact ⟨bound, rightPositive⟩
          rewrite [branchCarry_of_before left right before, ite_eq_left inside]
          rfl
        · have forward : Before left right := .inr
            ⟨⟨fun upper => (leftUpper upper).elim, fun upper => (rightUpper upper).elim⟩, proper⟩
          have outside : ¬ (0 ≤ cross left one ∧ 0 < cross one right) := by
            intro inside
            have positive := inside.2
            rewrite [(gates right).2] at positive
            exact positive.not_ge (im_nonpos_of_lower right rightUpper)
          rewrite [branchCarry_of_not_before left right (before_asymm left right forward), ite_eq_right outside]
          rfl

end Purelib.Geometry.Rational.Plane.Turn.Direction
