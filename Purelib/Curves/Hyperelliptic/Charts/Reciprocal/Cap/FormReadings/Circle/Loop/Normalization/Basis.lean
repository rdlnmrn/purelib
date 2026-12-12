module

public import Purelib.Curves.Hyperelliptic.Differentials.Basis
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.FormReadings.Circle.Loop.Normalization.Program
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.Primitives.Laurent.Basis
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.Primitives.Laurent.Integral
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.Primitives.Laurent.Program
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.FormReadings.Circle.Loop.Normalization.Transport
import Purelib.Approximation.Gaussian.Arithmetic.Mul
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.HyperellipticReciprocal
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.InfinityCoefficients
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Vector.Basic
import Purelib.Integration.InverseModel.InverseModelDerivativeBounds
import Purelib.Integration.InverseModel.InverseModelPrimitiveBounds
import Purelib.Polynomial.ClearSheetContinuation.Subdivision.Bounds
import Purelib.Tactic.Ring

open Purelib.Integration.InverseModel

/-!
# Basis combinations on the original fixed-model normalized cap

The original scaled basis differential and the same infinity jet determine the
coefficient channel. Its finite kernel condition is transported through the
actual radius-paid four-quarter programme and prepared logarithmic integral.
These operational identities concern the supplied fixed model; arbitrary
external charts, the opposite sheet and a global meromorphic quotient retain
their separate geometric obligations.
-/

public section

namespace Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.FormReadings.Circle.Loop.Programs.Normalization.Basis

open Purelib
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed
open Purelib.Curves.Hyperelliptic
open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.Primitives
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial
open Purelib.Polynomial.Ascending.Gaussian
open Purelib.Integration
open Purelib.Curves.Hyperelliptic.Normalization
open Purelib.RationalFunctions.Curve.Canonical.Circle
open Purelib.Polynomial.ClearSheetContinuation.Subdivision

variable {genus : Nat} {curve : HyperellipticCurve genus} {jet : InfinityCoefficients.Jet curve}
    {coordinates : Data.Vector Canonical (2 * genus)} {scale : Canonical}
    {collar : ReciprocalExteriorCollar.Data curve} {cap : ReciprocalInnerInverse.Data curve collar}
    {data : Polynomials (Differentials.Basis.differential curve jet coordinates scale)}
    {principal : jet.Principal data.padded.val (Differentials.Basis.differential curve jet coordinates scale).scale}

/-- The original coefficient channel of every basis combination is operationally zero in either degree shape.

The even case reads the same normalized numerator vector through its actual
infinity functional and retained jet. The origin reciprocal is unchanged;
only multiplication by its proved zero scalar is cancelled.
-/
def coefficient_zero (origin : Owners.Point cap 0)
    (table : { value : CoefficientPolynomial // value = parameterPolynomial principal }) :
    Equivalence.NamedEquivalent (coefficientChannel (origin := origin) table).name (Coherence.exact 0).name := by
  let reciprocal := div (Coherence.exact 1) origin.certificate.value origin.certificate.apart
  have pivotZero := basis_parameterPivot_zero table
  have names := congrArg (fun value : Canonical => (reciprocal.mul (Coherence.exact value)).name) pivotZero
  exact Equivalence.NamedEquivalent.transport names.symm rfl
    (Arithmetic.Mul.coherentMul_zero_right reciprocal)

/-- On each original loop mesh, the actual basis sample has only its retained polar and regular contributions.

The same supplied four-quarter primitive banks are consumed at their
original shared depth. The logarithmic sample disappears by the identical
substituted-table pivot used in the normalized signed coefficient channel.
-/
theorem principal_sample_split {base : Canonical} {nonzero : base ≠ 0}
    {circuit : Integral.Circuit base nonzero} (cached : ParameterPrimitives principal circuit) (depth : Nat) :
    (circuit.1.dyadicModel (ParameterPrimitives.Program.coefficient cached) depth).integralSample =
      ((cached.polarEdges.val.concatenate cached.polar_count).model depth).integralSample +
        ((cached.regularEdges.val.concatenate cached.regular_count).model depth).integralSample := by
  have sample := ParameterPrimitives.Program.sample_split cached depth
  rewrite [basis_parameterPivot_zero cached.table, zero_mul, add_zero] at sample
  exact sample

variable {root : InverseModelDerivativeBounds.DerivativeBounds cap.clearance cap.model}
    {remainder : InverseSquareRoot.ResidualFactor (InfinityCoefficients.radicand curve) genus jet.val}
    {primitive : Antiderivative.ReciprocalPrimitive principal.val genus}

/-- The actual normalized four-quarter cap channel of every basis combination is operationally zero.

The same original programme retains its intrinsic radius requests, total-form
sources, coefficients, logarithmic preparation and error bounds. Its proved
comparison with the coefficient channel composes with that channel's zero
certificate, without replacing programme samples by a finite functional.
-/
def channel_zero (origin : Owners.Point cap 0)
    (table : { value : CoefficientPolynomial // value = parameterPolynomial principal })
    (bounds : InverseModelPrimitiveBounds.PrimitiveDerivativeBounds root cap.polynomial)
    (edges : DyadicEdges 0 start finish)
    (jetBounds : jet.Bounds collar.box) (anchor : Division.Prepared (RootCoordinates.originJetFactor origin jet))
    (setup : RootCoordinates.JetFactors.View origin jet root bounds jetBounds anchor)
    (errorBounds : Readings.Jets.ErrorBounds origin jet remainder data.padded) :
    Equivalence.NamedEquivalent
      (channel (primitive := primitive) origin table
        (Differentials.Basis.differential_data curve jet coordinates scale).2.1
        (Differentials.Basis.differential_numerator_degree_le curve jet coordinates scale)
        bounds edges jetBounds anchor setup errorBounds).name
      (Coherence.exact 0).name :=
  (channel_equivalent (primitive := primitive) origin table
    (Differentials.Basis.differential_data curve jet coordinates scale).2.1
    (Differentials.Basis.differential_numerator_degree_le curve jet coordinates scale)
    bounds edges jetBounds anchor setup errorBounds).trans (coefficient_zero origin table)

/-- The actual normalized negative-sheet loop of every scaled basis numerator is operationally zero.

The reference and signed differential have opposite scalars and the same
original numerator. All four signed programmes and their saved logarithmic
normalizer belong to the actual shrinking-loop construction; its coefficient
comparison consumes the same original finite-kernel proof.
-/
def evenNegative_zero (origin : Owners.Point cap 0)
    (table : { value : CoefficientPolynomial // value = parameterPolynomial principal })
    (parity : HyperellipticReciprocal.originOrder curve = 0)
    (bounds : InverseModelPrimitiveBounds.PrimitiveDerivativeBounds root cap.polynomial)
    (edges : DyadicEdges 0 start finish)
    (jetBounds : jet.Bounds collar.box) (anchor : Division.Prepared (RootCoordinates.originJetFactor origin jet))
    (setup : RootCoordinates.JetFactors.View origin jet root bounds jetBounds anchor)
    (errorBounds : Readings.Jets.ErrorBounds origin jet remainder data.padded) :
    Equivalence.NamedEquivalent
      (evenNegativeChannel (differential := Differentials.Basis.differential curve jet coordinates (-scale))
        (primitive := primitive) origin table
        (Differentials.Basis.differential_data curve jet coordinates (-scale)).2.1
        (Differentials.Basis.differential_data curve jet coordinates scale).2.1
        (Differentials.Basis.differential_numerator_degree_le curve jet coordinates scale)
        ((Differentials.Basis.differential_data curve jet coordinates scale).1.trans
          (Differentials.Basis.differential_data curve jet coordinates (-scale)).1.symm)
        (by
          rewrite [(Differentials.Basis.differential_data curve jet coordinates scale).2.2,
            (Differentials.Basis.differential_data curve jet coordinates (-scale)).2.2]
          ring1)
        parity bounds edges jetBounds anchor setup errorBounds).name
      (Coherence.exact 0).name :=
  (evenNegativeChannel_equivalent
    (differential := Differentials.Basis.differential curve jet coordinates (-scale))
    (primitive := primitive) origin table
    (Differentials.Basis.differential_data curve jet coordinates (-scale)).2.1
    (Differentials.Basis.differential_data curve jet coordinates scale).2.1
    (Differentials.Basis.differential_numerator_degree_le curve jet coordinates scale)
    ((Differentials.Basis.differential_data curve jet coordinates scale).1.trans
      (Differentials.Basis.differential_data curve jet coordinates (-scale)).1.symm)
    (by
      rewrite [(Differentials.Basis.differential_data curve jet coordinates scale).2.2,
        (Differentials.Basis.differential_data curve jet coordinates (-scale)).2.2]
      ring1)
    parity bounds edges jetBounds anchor setup errorBounds).trans (coefficient_zero origin table)

end Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.FormReadings.Circle.Loop.Programs.Normalization.Basis

end
