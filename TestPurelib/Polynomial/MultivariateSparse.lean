module

import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Polynomial.Multivariate.Sparse.Ring
import Purelib.Tactic.Ring
import Purelib.Data.Gaussian.Basic

/-!
# Finite sparse normalization regressions

Closed coefficient checks exercise cancellation, complete convolution, arity
zero and non-real Gaussian coefficients. The scalar evaluation laws quantify
over arbitrary environments rather than sampled numerical values.
-/

namespace TestPurelib.Polynomial.MultivariateSparse

open Purelib.Polynomial.Multivariate
open Purelib.Data.Gaussian.Basic (Canonical)

/-- The first original variable in the two-variable coefficient tests. -/
private def x : Sparse Canonical 2 := Sparse.atom ⟨0, by decide⟩

/-- The second original variable in the two-variable coefficient tests. -/
private def y : Sparse Canonical 2 := Sparse.atom ⟨1, by decide⟩

/-- The retained canonical constant polynomial with coefficient one. -/
private def one : Sparse Canonical 2 := Sparse.constant 1

/-- The expanded polynomial identity whose cancellation leaves the constant one. -/
private def expanded : Sparse Canonical 2 :=
  Sparse.sub (Sparse.sub (Sparse.mul (Sparse.add x one) (Sparse.add x one)) (Sparse.mul x x))
    (Sparse.mul (Sparse.constant 2) x)

example : expanded.terms = one.terms := by decide

example : (Sparse.sub (Sparse.add x y) (Sparse.add y x)).terms = [] := by decide

example : (Sparse.sub (Sparse.mul x (Sparse.add x y))
    (Sparse.add (Sparse.mul x x) (Sparse.mul x y))).terms = [] := by decide

example : (Sparse.mul (Sparse.constant (⟨0, 1⟩ : Canonical) : Sparse Canonical 0)
    (Sparse.constant ⟨0, 1⟩)).terms = (Sparse.constant (-1 : Canonical) : Sparse Canonical 0).terms := by decide

example : (Sparse.constant (0 : Canonical) : Sparse Canonical 0).terms = [] := by decide

example (environment : Fin 2 → Canonical) :
    Sparse.eval environment (Sparse.sub (Sparse.add x y) (Sparse.add y x)) = 0 := by
  rewrite [Sparse.eval_sub, Sparse.eval_add, Sparse.eval_add, add_comm (Sparse.eval environment x)]
  exact sub_self _

example (environment : Fin 2 → Canonical) : Sparse.eval environment expanded = 1 := by
  have normalized : expanded.terms = one.terms := by decide
  change Terms.eval environment expanded.terms = _
  rewrite [normalized]
  exact Sparse.eval_constant environment 1

/-- Finite original canonical coefficients support symbolic polynomial rearrangement for every supplied bank. -/
example (first second denominator : Sparse Canonical 2) :
    Sparse.mul (Sparse.add (Sparse.mul first denominator) (Sparse.mul second denominator)) denominator =
      Sparse.mul (Sparse.add first second) (Sparse.mul denominator denominator) := by
  change (first * denominator + second * denominator) * denominator =
    (first + second) * (denominator * denominator)
  ring1

/-- The same symbolic law identifies actual canonical coefficient lists at arbitrary finite arity. -/
example {R : Type} [CommRing R] [DecidableEq R] {arity : Nat}
    (first second third : Sparse R arity) :
    ((first + second) * (third + 1)).terms =
      (first * third + second * third + first + second).terms := by
  have original : (first + second) * (third + 1) = first * third + second * third + first + second := by ring1
  exact congrArg Sparse.terms original

/-- The actual original first-coordinate monomial retains its exact coefficient reading. -/
example : x.coefficient (.cons 1 (.cons 0 .nil)) = 1 := by decide

end TestPurelib.Polynomial.MultivariateSparse
