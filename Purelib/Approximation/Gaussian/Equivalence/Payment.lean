module

public import Purelib.Approximation.Gaussian.Equivalence

/-!
# Retaining a named equivalence and its finite payment

The selected comparison is paid by the same retained relation value.
-/

namespace Purelib.Approximation.Gaussian.Equivalence

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Approximation.Gaussian.Name.Basic (Named)

/-- Retain the supplied named relation with its payment at the requested starts and tolerance. -/
@[noinline] public def NamedEquivalent.pay {left right : Named}
    (relation : NamedEquivalent left right) (leftStart rightStart : Nat)
    (tolerance : Rational) (positive : 0 < tolerance) :
    (retained : NamedEquivalent left right) ×
      {payment : Comparison (Name.Sampling.approximation left)
          (Name.Sampling.approximation right) leftStart rightStart tolerance //
        payment = retained.compare leftStart rightStart tolerance positive} :=
  ⟨relation, ⟨relation.compare leftStart rightStart tolerance positive, rfl⟩⟩

end Purelib.Approximation.Gaussian.Equivalence
