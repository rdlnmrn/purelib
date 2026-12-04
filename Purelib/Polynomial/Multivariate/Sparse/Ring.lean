module

public import Purelib.Polynomial.Multivariate.Sparse.Coefficients
public import Purelib.Algebra.Ring.Basic
import Purelib.Polynomial.Multivariate.Sparse.WeightedSum
import Purelib.Tactic.Ring

/-!
# The original canonical finite sparse polynomial ring

The original coefficient insertion and finite convolution are the ring
operations. Finite indicator-weighted extensionality proves their laws from
the same retained ordered coefficient lists, rather than identifying scalar
evaluation functions or introducing a polynomial quotient owner.
-/

public section

namespace Purelib.Polynomial.Multivariate.Sparse

variable {R : Type} [CommRing R] [DecidableEq R] {arity : Nat}

/-- Original sparse addition uses the same canonical coefficient insertion procedure. -/
instance : Add (Sparse R arity) := ⟨add⟩

/-- Original sparse negation keeps its same finite normalized coefficient procedure. -/
instance : Neg (Sparse R arity) := ⟨neg⟩

/-- Original sparse multiplication uses its same complete finite convolution. -/
instance : Mul (Sparse R arity) := ⟨mul⟩

/-- The sparse zero instance retains the original empty canonical coefficient list. -/
instance : Zero (Sparse R arity) := ⟨zero⟩

/-- The sparse unit instance retains the same original canonical constant-one coefficient. -/
instance : One (Sparse R arity) := ⟨constant 1⟩

/-- The same original finite coefficient addition is associative. -/
private theorem add_assoc (first second third : Sparse R arity) :
    first + second + third = first + (second + third) := by
  apply ext_weightedSum
  intro weight
  change weightedSum weight (add (add first second) third) = weightedSum weight (add first (add second third))
  rewrite [weightedSum_add, weightedSum_add, weightedSum_add, weightedSum_add]
  exact _root_.add_assoc _ _ _

/-- The original empty canonical list is a left identity of original coefficient addition. -/
private theorem zero_add (polynomial : Sparse R arity) : 0 + polynomial = polynomial := by
  apply ext_weightedSum
  intro weight
  change weightedSum weight (add zero polynomial) = polynomial.weightedSum weight
  rewrite [weightedSum_add]
  exact _root_.zero_add _

/-- Original coefficient negation cancels the same retained finite canonical list. -/
private theorem neg_add_cancel (polynomial : Sparse R arity) : -polynomial + polynomial = 0 := by
  apply ext_weightedSum
  intro weight
  change weightedSum weight (add (neg polynomial) polynomial) = 0
  rewrite [weightedSum_add, weightedSum_neg]
  exact _root_.neg_add_cancel _

/-- The original finite convolution is associative in its actual canonical coefficient data. -/
private theorem mul_assoc (first second third : Sparse R arity) :
    first * second * third = first * (second * third) := by
  apply ext_weightedSum
  intro weight
  change weightedSum weight (mul (mul first second) third) = weightedSum weight (mul first (mul second third))
  rewrite [weightedSum_mul]
  rewrite [weightedSum_mul]
  rewrite [weightedSum_mul]
  apply first.weightedSum_congr
  intro firstMonomial
  have original := weightedSum_mul (fun monomial => weight (Monomial.add firstMonomial monomial)) second third
  apply Eq.trans _ original.symm
  apply second.weightedSum_congr
  intro secondMonomial
  apply third.weightedSum_congr
  intro thirdMonomial
  exact congrArg weight (Monomial.add_assoc firstMonomial secondMonomial thirdMonomial)

/-- Swapping the two actual finite convolution scans preserves the same original canonical product. -/
private theorem mul_comm (left right : Sparse R arity) : left * right = right * left := by
  apply ext_weightedSum
  intro weight
  change weightedSum weight (mul left right) = weightedSum weight (mul right left)
  rewrite [weightedSum_mul, weightedSum_mul]
  apply Eq.trans (Terms.weightedSum_swap (fun first second => weight (Monomial.add first second))
    left.terms right.terms)
  apply right.weightedSum_congr
  intro second
  apply left.weightedSum_congr
  intro first
  exact congrArg weight (Monomial.add_comm first second)

/-- The actual original constant-one polynomial is a left identity of finite convolution. -/
private theorem one_mul (polynomial : Sparse R arity) : 1 * polynomial = polynomial := by
  apply ext_weightedSum
  intro weight
  change weightedSum weight (mul (constant 1) polynomial) = polynomial.weightedSum weight
  rewrite [weightedSum_mul, weightedSum_constant, _root_.one_mul]
  apply polynomial.weightedSum_congr
  intro monomial
  exact congrArg weight (Monomial.zero_add monomial)

/-- Original finite convolution distributes over the same original canonical coefficient addition. -/
private theorem left_distrib (factor left right : Sparse R arity) :
    factor * (left + right) = factor * left + factor * right := by
  apply ext_weightedSum
  intro weight
  change weightedSum weight (mul factor (add left right)) =
    weightedSum weight (add (mul factor left) (mul factor right))
  calc
    _ = factor.weightedSum (fun first => (add left right).weightedSum
        (fun second => weight (Monomial.add first second))) := weightedSum_mul _ _ _
    _ = factor.weightedSum (fun first => left.weightedSum (fun second => weight (Monomial.add first second)) +
        right.weightedSum (fun second => weight (Monomial.add first second))) :=
      factor.weightedSum_congr _ _ (fun monomial => weightedSum_add _ left right)
    _ = factor.weightedSum (fun first => left.weightedSum (fun second => weight (Monomial.add first second))) +
        factor.weightedSum (fun first => right.weightedSum (fun second => weight (Monomial.add first second))) :=
      factor.weightedSum_add_weights _ _
    _ = weightedSum weight (mul factor left) + weightedSum weight (mul factor right) :=
      congrArg₂ (fun first second : R => first + second)
        (weightedSum_mul _ _ _).symm (weightedSum_mul _ _ _).symm
    _ = _ := (weightedSum_add _ _ _).symm

/-- The original canonical finite coefficient operations form a commutative ring.

All operations are the original executable sparse constructors. Their laws
follow from the finite weighted scans and actual coefficient-list
extensionality, with no function-space equality or quotient construction.
-/
instance instCommRing : CommRing (Sparse R arity) :=
  Purelib.Algebra.Ring.commRingOfAxioms
    (by exact Sparse.add_assoc) (by exact Sparse.zero_add) (by exact Sparse.neg_add_cancel)
    (by exact Sparse.mul_assoc) (by exact Sparse.mul_comm) (by exact Sparse.one_mul)
    (by exact Sparse.left_distrib) (fun left right => Sparse.sub left right) (fun _ _ => rfl)

/-- Ring powers use the original sparse finite power constructor without changing its multiplication. -/
theorem pow_eq (polynomial : Sparse R arity) (exponent : Nat) : polynomial ^ exponent = pow polynomial exponent := by
  induction exponent with
  | zero => rfl
  | succ exponent ih =>
      rewrite [pow_succ, ih]
      exact mul_comm _ _

/-- Powers distribute over the same two original sparse factors by finite repeated convolution. -/
theorem mul_pow (first second : Sparse R arity) :
    ∀ exponent : Nat, (first * second) ^ exponent = first ^ exponent * second ^ exponent
  | 0 => by
      rewrite [pow_zero, pow_zero, pow_zero]
      exact (_root_.one_mul _).symm
  | exponent + 1 => by
      rewrite [pow_succ, pow_succ, pow_succ, mul_pow first second exponent]
      ring1

/-- The original sparse constant constructor preserves addition in its exact finite coefficient owner. -/
theorem constant_add (left right : R) :
    (constant (left + right) : Sparse R arity) = constant left + constant right := by
  apply ext_weightedSum
  intro weight
  change weightedSum weight (constant (left + right)) = weightedSum weight (add (constant left) (constant right))
  rewrite [weightedSum_constant, weightedSum_add, weightedSum_constant, weightedSum_constant]
  exact add_mul _ _ _

/-- The original sparse constant constructor preserves multiplication in its exact finite coefficient owner. -/
theorem constant_mul (left right : R) :
    (constant (left * right) : Sparse R arity) = constant left * constant right := by
  apply ext_weightedSum
  intro weight
  change weightedSum weight (constant (left * right)) = weightedSum weight (mul (constant left) (constant right))
  rewrite [weightedSum_constant, weightedSum_mul, weightedSum_constant, weightedSum_constant,
    Monomial.zero_add]
  exact _root_.mul_assoc _ _ _

/-- The original sparse constant-zero constructor retains the same empty canonical list. -/
theorem constant_zero : (constant (0 : R) : Sparse R arity) = 0 := by
  apply ext_weightedSum
  intro weight
  rewrite [weightedSum_constant]
  change (0 : R) * weight (Monomial.zero arity) = 0
  exact zero_mul _

/-- The original sparse constant-one constructor is the same retained ring unit. -/
theorem constant_one : (constant (1 : R) : Sparse R arity) = 1 := rfl

end Purelib.Polynomial.Multivariate.Sparse

namespace Purelib.Polynomial.Multivariate

variable {R : Type} [CommRing R] [DecidableEq R] {arity : Nat}

namespace Terms

/-- A retained term above a finite canonical lower bound keeps that same strict monomial inequality. -/
private theorem above_member {R : Type} {arity : Nat} {lower : Monomial arity}
    {terms : List (Term R arity)} (above : Terms.Above lower terms) (term : Term R arity)
    (member : term ∈ terms) : Monomial.Less lower term.monomial := by
  induction terms with
  | nil => nomatch member
  | cons first remaining ih =>
      cases member with
      | head => exact above.1
      | tail _ member => exact ih above.2 member

/-- Every original occurrence in a head-bounded list retains its equal-or-greater monomial witness. -/
private theorem head_member {R : Type} {arity : Nat} (first : Term R arity)
    (remaining : List (Term R arity)) (above : Terms.Above first.monomial remaining)
    (term : Term R arity) (member : term ∈ first :: remaining) :
    first.monomial = term.monomial ∨ Monomial.Less first.monomial term.monomial := by
  cases member with
  | head => exact Or.inl rfl
  | tail _ member => exact Or.inr (Terms.above_member above term member)

/-- Zero weights on every actual listed occurrence give the same zero finite reading. -/
private theorem weightedSum_zero_on {R : Type} [CommRing R] {arity : Nat}
    (terms : List (Term R arity)) (weight : Monomial arity → R)
    (zero : ∀ term, term ∈ terms → weight term.monomial = 0) :
    Terms.weightedSum weight terms = 0 := by
  induction terms with
  | nil => rfl
  | cons first remaining ih =>
      change first.coefficient * weight first.monomial + Terms.weightedSum weight remaining = 0
      rewrite [zero first (List.Mem.head _), ih (fun term member => zero term (List.Mem.tail _ member)),
        mul_zero, add_zero]
      rfl

end Terms

namespace Sparse

/-- The least two retained monomials give their exact coefficient product in the actual finite convolution.

Strict canonical order excludes every other original occurrence pair from
that same sum monomial. The proof reads the existing normalized product
through its finite weighted-sum law; it constructs no new polynomial owner.
-/
theorem mul_first_coefficient (left right : Sparse R arity)
    (first second : Term R arity) (leftTail rightTail : List (Term R arity))
    (leftOriginal : left.terms = first :: leftTail) (rightOriginal : right.terms = second :: rightTail) :
    (left * right).coefficient (first.monomial.add second.monomial) =
      first.coefficient * second.coefficient := by
  have leftAbove : Terms.Above first.monomial leftTail := by
    have canonical := left.canonical
    rewrite [leftOriginal] at canonical
    exact canonical.2.1
  have rightAbove : Terms.Above second.monomial rightTail := by
    have canonical := right.canonical
    rewrite [rightOriginal] at canonical
    exact canonical.2.1
  let weight := fun monomial => if first.monomial.add second.monomial = monomial then (1 : R) else 0
  have rightTailZero : Terms.weightedSum
      (fun monomial => weight (first.monomial.add monomial)) rightTail = 0 := by
    apply Terms.weightedSum_zero_on
    intro term member
    apply ite_eq_right
    intro same
    have smaller := Monomial.add_less_add_left first.monomial (Terms.above_member rightAbove term member)
    exact Monomial.less_irrefl _ (same ▸ smaller)
  have rightHead : Terms.weightedSum
      (fun monomial => weight (first.monomial.add monomial)) (second :: rightTail) = second.coefficient := by
    change second.coefficient * (if first.monomial.add second.monomial =
      first.monomial.add second.monomial then 1 else 0) + _ = second.coefficient
    rewrite [ite_eq_left rfl, mul_one, rightTailZero, add_zero]
    rfl
  have leftTailZero : Terms.weightedSum
      (fun leftMonomial => Terms.weightedSum (fun rightMonomial => weight (leftMonomial.add rightMonomial))
        (second :: rightTail)) leftTail = 0 := by
    apply Terms.weightedSum_zero_on
    intro term member
    apply Terms.weightedSum_zero_on
    intro other otherMember
    apply ite_eq_right
    intro same
    have firstStep := Monomial.add_less_add_right (Terms.above_member leftAbove term member) second.monomial
    have smaller : Monomial.Less (first.monomial.add second.monomial)
        (term.monomial.add other.monomial) := by
      cases Terms.head_member second rightTail rightAbove other otherMember with
      | inl equal => exact equal ▸ firstStep
      | inr later => exact Monomial.less_trans firstStep (Monomial.add_less_add_left term.monomial later)
    exact Monomial.less_irrefl _ (same ▸ smaller)
  rewrite [coefficient_eq_weightedSum]
  change (Sparse.mul left right).weightedSum weight = _
  rewrite [weightedSum_mul]
  change Terms.weightedSum (fun leftMonomial => Terms.weightedSum
    (fun rightMonomial => weight (leftMonomial.add rightMonomial)) right.terms) left.terms = _
  rewrite [leftOriginal, rightOriginal]
  change first.coefficient * Terms.weightedSum
    (fun monomial => weight (first.monomial.add monomial)) (second :: rightTail) + _ = _
  rewrite [rightHead, leftTailZero, add_zero]
  rfl

/-- A genuine scalar zero-product law makes the original finite sparse convolution preserve nonzero inputs.

The two original canonical head terms supply executable least-monomial
witnesses. Their nonzero coefficient product is read from the same product
cache; no generic domain instance or evaluation extensionality is used.
-/
theorem mul_ne_zero (scalarProduct : ∀ left right : R, left ≠ 0 → right ≠ 0 → left * right ≠ 0)
    {left right : Sparse R arity} (leftNonzero : left ≠ 0) (rightNonzero : right ≠ 0) : left * right ≠ 0 := by
  cases leftTerms : left.terms with
  | nil =>
      have zero : left = 0 := by
        apply ext
        intro index
        change Terms.coefficient index left.terms = 0
        rewrite [leftTerms]
        rfl
      exact False.elim (leftNonzero zero)
  | cons first leftTail =>
      cases rightTerms : right.terms with
      | nil =>
          have zero : right = 0 := by
            apply ext
            intro index
            change Terms.coefficient index right.terms = 0
            rewrite [rightTerms]
            rfl
          exact False.elim (rightNonzero zero)
      | cons second rightTail =>
          have firstNonzero : first.coefficient ≠ 0 := by
            have original := left.canonical
            rewrite [leftTerms] at original
            exact original.1
          have secondNonzero : second.coefficient ≠ 0 := by
            have original := right.canonical
            rewrite [rightTerms] at original
            exact original.1
          have original := mul_first_coefficient left right first second leftTail rightTail leftTerms rightTerms
          intro zero
          rewrite [zero] at original
          exact scalarProduct _ _ firstNonzero secondNonzero original.symm

/-- Cancel a retained nonzero sparse factor using the actual scalar zero-product law.

The original difference's finite term list decides the zero case. A stored
nonempty leading term otherwise contradicts its zero product, using the
same canonical convolution certificate without a generic domain instance.
-/
theorem mul_right_cancel_of_ne_zero
    (scalarProduct : ∀ left right : R, left ≠ 0 → right ≠ 0 → left * right ≠ 0)
    {left right factor : Sparse R arity} (factorNonzero : factor ≠ 0)
    (same : left * factor = right * factor) : left = right := by
  have productZero : (left - right) * factor = 0 := by
    calc
      _ = left * factor - right * factor := by ring1
      _ = 0 := by rewrite [same, sub_self]; rfl
  have differenceZero : left - right = 0 := by
    cases terms : (left - right).terms with
    | nil =>
        apply ext
        intro index
        change Terms.coefficient index (left - right).terms = 0
        rewrite [terms]
        rfl
    | cons first remaining =>
        have nonzero : left - right ≠ 0 := by
          intro zero
          have empty := congrArg Sparse.terms zero
          rewrite [terms] at empty
          change first :: remaining = [] at empty
          cases empty
        exact False.elim (mul_ne_zero scalarProduct nonzero factorNonzero productZero)
  calc
    left = (left - right) + right := by ring1
    _ = right := by rewrite [differenceZero, zero_add]; rfl

end Sparse

end Purelib.Polynomial.Multivariate
