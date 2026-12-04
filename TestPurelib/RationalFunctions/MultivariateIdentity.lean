module

import Purelib.RationalFunctions.Multivariate.Identity
import Purelib.RationalFunctions.Multivariate.Differential
import Purelib.Polynomial.Multivariate.Sparse

/-!
# Exact identity preserves the original rational denominator domains

A displayed canceled quotient has the same actual coefficient certificate as
one, while its original denominator still excludes its original pole. The
certificate transports constructed coordinate partials on the retained domain.
-/

namespace TestPurelib.RationalFunctions.MultivariateIdentity

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Multivariate (RationalFunction)

/-- The original displayed polynomial factor. -/
private def polynomial : Sparse Rational 2 := Sparse.ofTerms
  [⟨.cons 0 (.cons 0 .nil), 1⟩, ⟨.cons 1 (.cons 0 .nil), 1⟩]

/-- The displayed canceled quotient retains the original factor as both numerator and denominator. -/
private def canceled : RationalFunction 2 := ⟨polynomial, polynomial⟩

/-- Its exact finite coefficient identity with the displayed constant one. -/
private theorem identity : canceled.Identity (RationalFunction.constant 1) := by decide

/-- The original finite coordinate environment lies within the canceled quotient's domain. -/
private def environment (index : Fin 2) : Rational := if index.val = 0 then 2 else 3

/-- The coefficient certificate gives the same actual reading on the original nonzero domain. -/
example : canceled.eval environment = 1 :=
  (identity.eval environment (by decide) (RationalFunction.defined_constant _ _)).trans
    (RationalFunction.eval_constant _ _)

/-- Its actual retained coordinate derivative is zero by differentiating that exact coefficient certificate. -/
example (index : Fin 2) : (canceled.derivative index).eval environment = 0 :=
  (identity.derivative_eval index environment (by decide) (RationalFunction.defined_constant _ _)).trans
    (RationalFunction.derivative_eval_constant _ _ _)

/-- The exact identity keeps the original canceled quotient's pole excluded. -/
example : ¬canceled.Defined (fun _ => (-1 : Rational)) := by decide

end TestPurelib.RationalFunctions.MultivariateIdentity
