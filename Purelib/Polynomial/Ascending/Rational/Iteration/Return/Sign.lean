module

public import Purelib.Polynomial.Ascending.Rational.Iteration.Return
public import Purelib.Approximation.Gaussian.Name.Coherent.RealOrder.Difference

/-!
# Weak signs of a finite return polynomial

The original weak comparison between an input and its actual finite iterate
supplies a weak sign of the same coherent return-polynomial evaluation. The
strict branch retains the paid transport of its original difference gap.
-/

public section
namespace Purelib.Polynomial.Ascending.Rational.Iteration

open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Polynomial.Approximation.Gaussian.Evaluation

/-- The actual finite coherent polynomial iterate on the original input channel. -/
@[expose] def iterateChannel (polynomial : Basic.CoefficientPolynomial) (count : Nat) (input : CoherentNamed) :=
  Purelib.Data.Function.iterateMap (Horner.polynomialEval (gaussianTable polynomial)) count input

/-- The actual coherent evaluation of the original ascending return table. -/
@[expose] def returnChannel (polynomial : Basic.CoefficientPolynomial) (count : Nat) (input : CoherentNamed) :=
  Horner.polynomialEval (gaussianTable (returnAscending polynomial count)) input

/-- A weak input-to-iterate comparison supplies the retained nonnegative return sign. -/
def returnNonnegative (polynomial : Basic.CoefficientPolynomial) (count : Nat) (input : CoherentNamed)
    (compared : RealOrder.Strict input (iterateChannel polynomial count input) ⊕
      NamedEquivalent input.name (iterateChannel polynomial count input).name) :
    (agreement : { value : NamedEquivalent (returnChannel polynomial count input).name
        (Difference.difference input (iterateChannel polynomial count input)).name //
      value = returnAscending_agrees polynomial count input }) ×
        RealOrder.Difference.Nonnegative agreement.val compared := by
  let agreement := returnAscending_agrees polynomial count input
  exact ⟨⟨agreement, rfl⟩, RealOrder.Difference.nonnegative agreement compared⟩

/-- A weak iterate-to-input comparison supplies the retained nonpositive return sign. -/
def returnNonpositive (polynomial : Basic.CoefficientPolynomial) (count : Nat) (input : CoherentNamed)
    (compared : RealOrder.Strict (iterateChannel polynomial count input) input ⊕
      NamedEquivalent (iterateChannel polynomial count input).name input.name) :
    (agreement : { value : NamedEquivalent (returnChannel polynomial count input).name
        (Difference.difference input (iterateChannel polynomial count input)).name //
      value = returnAscending_agrees polynomial count input }) ×
        RealOrder.Difference.Nonpositive agreement.val compared := by
  let agreement := returnAscending_agrees polynomial count input
  exact ⟨⟨agreement, rfl⟩, RealOrder.Difference.nonpositive agreement compared⟩

end Purelib.Polynomial.Ascending.Rational.Iteration
end
