module

public import Purelib.Curves.Hyperelliptic.Differentials.Basis.Parameter.EvenColumn
public import Purelib.Curves.Hyperelliptic.Differentials.OddPower.Observation.OwnerPath
public import Purelib.Riemann.Paths.OwnerTracePath.Primitive.Integration
import Purelib.Approximation.Gaussian.Arithmetic.Add
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence

open Purelib.Data.Rat (AccuracyRequest)
/-! # The exact primitive contributions of the original parameter reduction on a lifted cycle -/

public section

namespace Purelib.Curves.Hyperelliptic.Differentials.Basis.Parameter.Reduced

open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum
open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.InfinityCoefficients (Jet)
open Purelib.Curves.Hyperelliptic.Differentials.OddPower.Basic (OddPowerDifferential)
open Purelib.Curves.Hyperelliptic.Differentials.OddPower.Reduction (Preparation)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Integration.Path.Primitive (ClosedPrimitiveBoundary)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Riemann.Paths
open Purelib.Riemann.Paths.OwnerTraceReadings (Owner OwnerJoin)

variable {genus : Nat} {curve : HyperellipticCurve genus} {jet : Jet curve}
variable {preparation : Preparation curve.polynomial curve.squarefree}
variable {numerator : DensePolynomial Canonical} {scale : Canonical}
variable (reduced : Reduced curve jet preparation
  (OddPowerDifferential.ofCoefficients curve.polynomial numerator 1 scale))

/-- Both retained exact primitives use one ordinate in the denominator and have their original formal derivatives. -/
theorem exactPrimitive_certificates :
    reduced.1.1.primitive.denominatorPairs = 0 ∧ reduced.2.1.val.primitive.denominatorPairs = 0 ∧
      reduced.1.1.primitive.coefficient.derivative.Equal reduced.1.1.specification.differential.coefficient ∧
      reduced.2.1.val.primitive.coefficient.derivative.Equal reduced.2.1.val.specification.differential.coefficient :=
  ⟨reduced.1.1.primitive_pairs, congrArg OddPowerDifferential.denominatorPairs reduced.2.1.val.primitive_eq,
    reduced.1.1.specification.coefficient_derivative_equal,
    reduced.2.1.val.specification.coefficient_derivative_equal⟩

variable {base : Canonical} {start finish : Owner (curve.polynomial.eval base)}
variable (path : OwnerTracePath.OwnerPath curve.polynomial base start base finish)
variable (join : OwnerJoin finish start) (request : AccuracyRequest)

/-- The two literal primitive observation banks on the same returning owner path.

The first observations evaluate the primitive from the denominator step.
The second evaluate the primitive from its numerator reduction. Both use
the same original returning path and the same original selected-sheet join.
-/
abbrev PrimitiveObservations :=
  OddPower.Observation.OwnerPath.Closed reduced.1.1.primitive path join request ×
    OddPower.Observation.OwnerPath.Closed reduced.2.1.val.primitive path join request

/-- Acquire both exact primitive observation banks from the already retained parameter reduction. -/
def observePrimitives : PrimitiveObservations reduced path join request :=
  ⟨OddPower.Observation.OwnerPath.Closed.build reduced.1.1.primitive path join request,
    OddPower.Observation.OwnerPath.Closed.build reduced.2.1.val.primitive path join request⟩

namespace PrimitiveObservations

variable {reduced path join request}
variable (observations : PrimitiveObservations reduced path join request)

/-- Close the two actual integral paths using the literal closing comparisons of their original primitive banks. -/
def integralBoundaries
    (lowering : observations.1.observations.observed.EdgePrograms)
    (degree : observations.2.observations.observed.EdgePrograms) :
    ClosedPrimitiveBoundary × ClosedPrimitiveBoundary :=
  ⟨observations.1.closing.integralBoundary lowering, observations.2.closing.integralBoundary degree⟩

/-- The sum of both actual retained exact-primitive integral contributions is equivalent to zero. -/
def integralSum_zero
    (lowering : observations.1.observations.observed.EdgePrograms)
    (degree : observations.2.observations.observed.EdgePrograms) :
    let original := observations.integralBoundaries lowering degree
    NamedEquivalent (CoherentNamed.add original.1.integralSum original.2.integralSum).name
      (CoherentNamed.Coherence.exact 0).name := by
  let original := observations.integralBoundaries lowering degree
  let zero := CoherentNamed.Coherence.exact 0
  have first : NamedEquivalent original.1.integralSum.name zero.name := original.1.integralSum_zero
  have second : NamedEquivalent original.2.integralSum.name zero.name := original.2.integralSum_zero
  exact (Congruence.coherentAdd_respects original.1.integralSum zero original.2.integralSum zero first second).trans
    (Approximation.Gaussian.Arithmetic.Add.coherentAdd_zero_right zero)

end PrimitiveObservations

end Purelib.Curves.Hyperelliptic.Differentials.Basis.Parameter.Reduced

end
