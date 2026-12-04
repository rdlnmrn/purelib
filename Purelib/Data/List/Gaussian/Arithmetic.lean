module
import Purelib.Data.Gaussian.Basic
public import Purelib.Data.Gaussian.Field

open Purelib.Data.Gaussian.Basic

@[expose] public section

/-!
# Coefficient algebra for finite Gaussian polynomial integration

All equalities are proved from finite coefficient lists.  In particular,
coefficient equality is not obtained by testing a polynomial on an infinite
carrier.  This small layer supplies the algebraic FTC used by generated path
subdivisions; it adds no analytic or antiderivative certificate assumptions.
-/

namespace Purelib.Data.List.Gaussian.Arithmetic

/-- Add two finite Gaussian-rational lists entrywise, retaining the longer remainder.

The recursion adds paired heads. Once either input is empty it returns the other tail
unchanged, as addition of zero-padded coefficient lists. -/
def addCoefficients : List Canonical → List Canonical → List Canonical
  | [], right => right
  | left, [] => left
  | left :: leftTail, right :: rightTail =>
      (left + right) :: addCoefficients leftTail rightTail
end Purelib.Data.List.Gaussian.Arithmetic

end

section
@[expose] public section

namespace Purelib.Data.List.Gaussian.Arithmetic

/-- Multiply every entry of a retained Gaussian-rational list by one displayed factor. -/
def scalePartials (factor : Canonical) (partials : List Canonical) :
    List Canonical :=
  partials.map (factor * ·)

end Purelib.Data.List.Gaussian.Arithmetic

end
