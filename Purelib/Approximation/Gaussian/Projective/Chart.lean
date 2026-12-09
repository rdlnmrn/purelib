module
import Purelib.Approximation.Gaussian.Expression.Basic
import Purelib.Approximation.Gaussian.Name.Apart
public import Purelib.Geometry.Projective.Line.Basic
public import Purelib.Approximation.Gaussian.Projective.Basic
import Purelib.Approximation.Gaussian.Name.Coherent

open Purelib.Approximation

open Purelib.Approximation.Gaussian

open Purelib.Approximation.Gaussian.Name.Basic

section
public section

/-!
# Projective rational-function evaluation on CCL names

Numerator and denominator are evaluated as a pair of coherent progressive CCL
processes.  This pair remains meaningful at a pole; affine division is exposed
only after the caller supplies finite denominator apartness.  No completed
input or root is selected.
-/

namespace Purelib.Approximation.Gaussian.Projective.Basic.Pair
section ProjectiveEvaluation

/-- Embed one certified expression in the chart with denominator one. -/
@[expose] def ofAffine (value : Expression) : Pair := ⟨value, Expression.exact 1⟩

/-- Exchange the retained numerator and denominator without an affine division. -/
@[expose] def reciprocal (value : Pair) : Pair := ⟨value.denominator, value.numerator⟩

/-- Read homogeneous coordinates from the centers at the two supplied process states. -/
@[expose] def readAt (value : Pair) (p : value.numerator.output.name.process.State)
    (q : value.denominator.output.name.process.State) : Geometry.Projective.Line.GaussianLine :=
  ⟨(value.numerator.output.name.process.ball p).center, (value.denominator.output.name.process.ball q).center⟩

/-- Two chart exchanges restore the original expressions and their certificates. -/
theorem reciprocal_reciprocal (value : Pair) : value.reciprocal.reciprocal = value := rfl

/-- Enter the ordinary affine chart only from finite denominator apartness. -/
@[expose] def affine (evaluation : Gaussian.Projective.Basic.Pair)
    (apart : Named.Apart
      evaluation.denominator.output.name) : Approximation.Gaussian.Expression :=
  Approximation.Gaussian.Expression.div
    evaluation.numerator evaluation.denominator apart

/-- Enter the reciprocal affine chart around a pole only from finite numerator apartness. A pole is represented there by
an output near zero, rather than by constructing an affine infinity. -/
@[expose] def reciprocalAffine (evaluation :
  Gaussian.Projective.Basic.Pair)
    (apart : Named.Apart
      evaluation.numerator.output.name) : Approximation.Gaussian.Expression :=
  evaluation.reciprocal.affine apart
end ProjectiveEvaluation

end Purelib.Approximation.Gaussian.Projective.Basic.Pair

end
