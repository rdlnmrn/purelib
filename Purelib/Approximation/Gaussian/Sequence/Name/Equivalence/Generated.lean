module

public import Purelib.Approximation.Gaussian.Sequence.Name.Equivalence
import Purelib.Approximation.Gaussian.Sequence.Name

/-! # Comparison of approximations through their generated names

The original sampler readbacks transport a supplied name comparison back to
the same two retained approximation programs.
-/

public section

namespace Purelib.Approximation.Gaussian.Sequence.Name.Equivalence

open Purelib.Approximation
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Approximation.Gaussian.Sequence

/-- Recover the original approximations from a comparison of their generated names.

The supplied relation compares the same two generated names. The original
sampler readbacks transport that relation to both retained approximations
without replacing either approximation owner.
-/
@[expose] def toApproximation {left right : ApproximationData}
    (equivalent : Gaussian.Equivalence.NamedEquivalent left.toNamed right.toNamed) :
    Gaussian.Equivalence.Equivalent left right :=
  Equivalent.trans (Equivalent.symm (Equivalent.toNamed_sampling left))
    (Equivalent.trans equivalent (Equivalent.toNamed_sampling right))

end Purelib.Approximation.Gaussian.Sequence.Name.Equivalence

end
