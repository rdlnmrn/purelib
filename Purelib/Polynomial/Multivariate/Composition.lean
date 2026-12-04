module

public import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Polynomial.Multivariate.Monomial
import Purelib.Polynomial.Multivariate.Sparse
import Purelib.Polynomial.Multivariate.Sparse.Ring
import Purelib.Tactic.Ring

/-!
# Composition in the original sparse polynomial owner

Each original finite monomial exponent constructs a power of the supplied
original polynomial coordinate. The original term coefficient and ordered
term list then construct the result through the existing canonical sparse
operations. No rational-function or replacement coefficient owner is used.
-/

public section

namespace Purelib.Polynomial.Multivariate

variable {R : Type} [CommRing R] [DecidableEq R] {targetArity : Nat}

namespace Monomial

/-- Compose an original finite exponent vector with its supplied original polynomial coordinate tables. -/
@[expose] def compose : {arity : Nat} → Monomial arity →
    (Fin arity → Sparse R targetArity) → Sparse R targetArity
  | 0, .nil, _ => Sparse.constant 1
  | _ + 1, .cons exponent tail, coordinates =>
      Sparse.mul (Sparse.pow (coordinates 0) exponent)
        (compose tail (fun index => coordinates index.succ))

/-- The actual composed monomial reads its original exponents at the same supplied coordinate readings. -/
theorem eval_compose {arity : Nat} (monomial : Monomial arity)
    (coordinates : Fin arity → Sparse R targetArity) (environment : Fin targetArity → R) :
    (compose monomial coordinates).eval environment =
      monomial.eval (fun index => (coordinates index).eval environment) := by
  induction monomial with
  | nil => exact Sparse.eval_constant environment 1
  | cons exponent tail induction =>
      change (Sparse.mul (Sparse.pow (coordinates 0) exponent)
        (compose tail (fun index => coordinates index.succ))).eval environment =
          (coordinates 0).eval environment ^ exponent *
            tail.eval (fun index => (coordinates index.succ).eval environment)
      rewrite [Sparse.eval_mul, Sparse.eval_pow, induction]
      rfl

end Monomial

namespace Term

/-- Compose the original monomial and retain its same original scalar coefficient. -/
@[expose] def compose {arity : Nat} (term : Term R arity)
    (coordinates : Fin arity → Sparse R targetArity) : Sparse R targetArity :=
  Sparse.mul (Sparse.constant term.coefficient) (term.monomial.compose coordinates)

/-- The actual composed term reads its same retained coefficient and monomial at the supplied coordinate readings. -/
theorem eval_compose {arity : Nat} (term : Term R arity)
    (coordinates : Fin arity → Sparse R targetArity) (environment : Fin targetArity → R) :
    (compose term coordinates).eval environment =
      term.eval (fun index => (coordinates index).eval environment) := by
  dsimp only [compose, eval]
  rewrite [Sparse.eval_mul, Sparse.eval_constant, Monomial.eval_compose]
  rfl

end Term

namespace Terms

/-- Compose and add the same original finite ordered list of coefficient occurrences. -/
@[expose] def compose {arity : Nat} (coordinates : Fin arity → Sparse R targetArity) :
    List (Term R arity) → Sparse R targetArity
  | [] => Sparse.constant 0
  | term :: remaining => Sparse.add (term.compose coordinates) (compose coordinates remaining)

/-- The actual original term-list composition reads the same finite ordered scalar sum. -/
theorem eval_compose {arity : Nat} (terms : List (Term R arity))
    (coordinates : Fin arity → Sparse R targetArity) (environment : Fin targetArity → R) :
    (compose coordinates terms).eval environment =
      eval (fun index => (coordinates index).eval environment) terms := by
  induction terms with
  | nil => exact Sparse.eval_constant environment 0
  | cons term remaining induction =>
      dsimp only [compose]
      rewrite [Sparse.eval_add, Term.eval_compose, induction]
      rfl

end Terms

namespace Sparse

/-- Compose the original canonical coefficient list with the supplied original polynomial coordinates. -/
@[expose] def compose {arity : Nat} (input : Sparse R arity)
    (coordinates : Fin arity → Sparse R targetArity) : Sparse R targetArity :=
  Terms.compose coordinates input.terms

/-- The actual composed polynomial reads the original coefficient owner at its supplied coordinate readings. -/
theorem eval_compose {arity : Nat} (input : Sparse R arity)
    (coordinates : Fin arity → Sparse R targetArity) (environment : Fin targetArity → R) :
    (compose input coordinates).eval environment =
      input.eval (fun index => (coordinates index).eval environment) :=
  Terms.eval_compose input.terms coordinates environment

end Sparse

namespace Monomial

/-- Original polynomial-coordinate composition preserves the product represented by exponent addition. -/
private theorem compose_add {arity : Nat} (left right : Monomial arity)
    (coordinates : Fin arity → Sparse R targetArity) :
    (left.add right).compose coordinates =
      Sparse.mul (left.compose coordinates) (right.compose coordinates) := by
  induction left with
  | nil =>
      cases right
      change (1 : Sparse R targetArity) = 1 * 1
      exact (one_mul _).symm
  | cons first tail ih =>
      cases right with
      | cons second remaining =>
          change Sparse.mul (Sparse.pow (coordinates 0) (first + second))
              ((tail.add remaining).compose (fun index => coordinates index.succ)) =
            Sparse.mul (Sparse.mul (Sparse.pow (coordinates 0) first)
              (tail.compose (fun index => coordinates index.succ)))
              (Sparse.mul (Sparse.pow (coordinates 0) second)
                (remaining.compose (fun index => coordinates index.succ)))
          rewrite [ih]
          have powers : Sparse.pow (coordinates 0) (first + second) =
              Sparse.mul (Sparse.pow (coordinates 0) first) (Sparse.pow (coordinates 0) second) := by
            rewrite [← Sparse.pow_eq, ← Sparse.pow_eq, ← Sparse.pow_eq, pow_add]
            rfl
          rewrite [powers]
          have scalar (a b c d : Sparse R targetArity) : (a * b) * (c * d) = (a * c) * (b * d) := by ring1
          exact scalar _ _ _ _

end Monomial

namespace Terms

omit [DecidableEq R] in
/-- Finite scalar readings of two original coefficient lists commute even when their arities differ. -/
private theorem weightedSum_swap_arities {leftArity rightArity : Nat}
    (weight : Monomial leftArity → Monomial rightArity → R)
    (left : List (Term R leftArity)) (right : List (Term R rightArity)) :
    weightedSum (fun first => weightedSum (fun second => weight first second) right) left =
      weightedSum (fun second => weightedSum (fun first => weight first second) left) right := by
  induction left with
  | nil => exact (weightedSum_zero right).symm
  | cons head tail ih =>
      change head.coefficient * weightedSum (fun second => weight head.monomial second) right +
          weightedSum (fun first => weightedSum (fun second => weight first second) right) tail =
        weightedSum (fun second => head.coefficient * weight head.monomial second +
          weightedSum (fun first => weight first second) tail) right
      rewrite [weightedSum_add_weights, weightedSum_scale, ih]
      rfl

/-- Reading an original composed coefficient list is its original finite reading with composed monomial weights. -/
private theorem compose_weightedSum {arity : Nat} (terms : List (Term R arity))
    (coordinates : Fin arity → Sparse R targetArity) (weight : Monomial targetArity → R) :
    (compose coordinates terms).weightedSum weight =
      weightedSum (fun monomial => (monomial.compose coordinates).weightedSum weight) terms := by
  induction terms with
  | nil =>
      change (Sparse.constant (arity := targetArity) (0 : R)).weightedSum weight = 0
      rewrite [Sparse.weightedSum_constant]
      exact zero_mul _
  | cons term remaining ih =>
      change (Sparse.add (term.compose coordinates) (compose coordinates remaining)).weightedSum weight =
        term.coefficient * (term.monomial.compose coordinates).weightedSum weight +
          weightedSum (fun monomial => (monomial.compose coordinates).weightedSum weight) remaining
      rewrite [Sparse.weightedSum_add, ih]
      apply congrArg (fun first : R => first +
        weightedSum (fun monomial => (monomial.compose coordinates).weightedSum weight) remaining)
      change (Sparse.mul (Sparse.constant term.coefficient) (term.monomial.compose coordinates)).weightedSum weight = _
      rewrite [Sparse.weightedSum_mul, Sparse.weightedSum_constant]
      apply congrArg (fun value : R => term.coefficient * value)
      exact (term.monomial.compose coordinates).weightedSum_congr _ _
        (fun monomial => congrArg weight (Monomial.zero_add monomial))

end Terms

namespace Sparse

/-- The original sparse composition preserves its actual finite weighted coefficient readings. -/
private theorem compose_weightedSum {arity : Nat} (input : Sparse R arity)
    (coordinates : Fin arity → Sparse R targetArity) (weight : Monomial targetArity → R) :
    (input.compose coordinates).weightedSum weight =
      input.weightedSum (fun monomial => (monomial.compose coordinates).weightedSum weight) :=
  Terms.compose_weightedSum input.terms coordinates weight

/-- Composing an original scalar polynomial retains that same scalar polynomial in the target arity. -/
theorem compose_constant {arity : Nat} (value : R) (coordinates : Fin arity → Sparse R targetArity) :
    (constant value).compose coordinates = constant value := by
  apply ext_weightedSum
  intro weight
  rewrite [compose_weightedSum, weightedSum_constant, weightedSum_constant]
  have zero (size : Nat) (coordinates : Fin size → Sparse R targetArity) :
      (Monomial.zero size).compose coordinates = (1 : Sparse R targetArity) := by
    induction size with
    | zero => rfl
    | succ size ih =>
        change Sparse.mul (Sparse.pow (coordinates 0) 0)
          ((Monomial.zero size).compose (fun index => coordinates index.succ)) = _
        rewrite [ih]
        exact one_mul _
  rewrite [zero]
  change value * weightedSum weight (constant (1 : R)) = _
  rewrite [weightedSum_constant, one_mul]
  rfl

/-- Polynomial-coordinate composition preserves the same canonical finite addition procedure. -/
theorem compose_add {arity : Nat} (left right : Sparse R arity)
    (coordinates : Fin arity → Sparse R targetArity) :
    (add left right).compose coordinates = add (left.compose coordinates) (right.compose coordinates) := by
  apply ext_weightedSum
  intro weight
  rewrite [compose_weightedSum, weightedSum_add, weightedSum_add, compose_weightedSum, compose_weightedSum]
  rfl

/-- Polynomial-coordinate composition preserves the same canonical finite convolution procedure. -/
theorem compose_mul {arity : Nat} (left right : Sparse R arity)
    (coordinates : Fin arity → Sparse R targetArity) :
    (mul left right).compose coordinates = mul (left.compose coordinates) (right.compose coordinates) := by
  apply ext_weightedSum
  intro weight
  rewrite [compose_weightedSum, weightedSum_mul, weightedSum_mul, compose_weightedSum]
  apply left.weightedSum_congr
  intro first
  have rightReading (outer : Monomial targetArity) :=
    compose_weightedSum right coordinates (fun inner => weight (outer.add inner))
  have transported := (first.compose coordinates).weightedSum_congr _ _ rightReading
  have swapped := Terms.weightedSum_swap_arities
    (fun outer inner => (inner.compose coordinates).weightedSum (fun last => weight (outer.add last)))
    (first.compose coordinates).terms right.terms
  apply Eq.trans ?_ (transported.trans swapped).symm
  apply right.weightedSum_congr
  intro second
  rewrite [Monomial.compose_add, weightedSum_mul]
  rfl

/-- Polynomial-coordinate composition preserves the original finite coefficient negation procedure. -/
theorem compose_neg {arity : Nat} (input : Sparse R arity)
    (coordinates : Fin arity → Sparse R targetArity) :
    (neg input).compose coordinates = neg (input.compose coordinates) := by
  apply ext_weightedSum
  intro weight
  rewrite [compose_weightedSum, weightedSum_neg, weightedSum_neg, compose_weightedSum]
  rfl

end Sparse

end Purelib.Polynomial.Multivariate
