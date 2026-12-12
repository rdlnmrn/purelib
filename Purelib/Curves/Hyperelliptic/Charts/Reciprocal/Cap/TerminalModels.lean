module
import Purelib.Roots.SquareRoot.Continuation.SquareRootTrackEquivalence
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Geometry.Rational.Box.Basic

import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.Primitives
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.RootCoordinates
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.HyperellipticReciprocal
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalCollarTransport
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalExteriorCollar
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalInnerInverse
import Purelib.Curves.Hyperelliptic.Normalization.ContinuedInverseRoot
import Purelib.Integration.InverseModel.InverseModelDifferentialResidual
import Purelib.Approximation.InverseRootPolynomial
import Purelib.Roots.OwnerTraceReadings
import Purelib.Curves.Hyperelliptic.Paths.TracedPrimitiveNeighborhood
import Purelib.Roots.SquareRoot.Continuation.SquareRootContinuationChain
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.PolynomialPullback
import Init.Prelude
import Purelib.Approximation.Gaussian.Division.Prepared.Basic
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalRootNames
import Purelib.Data.Gaussian.Field
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Geometry.Rational.Box.Refinement
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Curves.Hyperelliptic.Normalization.OwnerSeededInverseRoot
import Purelib.Roots.Continuation.ClearBoxPaths
import Purelib.Curves.Hyperelliptic.Paths.PreparedPathTrace
import Purelib.Curves.Hyperelliptic.Readings.PreparedObservationNeighborhoods
import Purelib.Roots.SquareRoot.Continuation.CertifiedSquareRoot
import Purelib.Roots.SquareRoot.Continuation.SquareRootChannelOwnership

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots

open Purelib.Roots.SquareRoot.Continuation

open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib

open Purelib.Approximation

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.PolynomialPullback

open Purelib.Curves.Hyperelliptic.Normalization.ContinuedInverseRoot

@[expose] public section

/-!
# Cap comparison models from retained root neighborhoods

Prepare the local reciprocal model from the supplied retained owner and cache
its differential residual bounds alongside those of the global cap model.
Every later polynomial comparison reuses these initial data and the supplied
cap sample. The retained neighborhood certifies its center and root occurrence.
The collar constructor preserves its actual crossing, and uniform path covers
can supply their already prepared neighborhoods through the same interface.
-/

open Purelib.Roots.SquareRoot.Continuation.SquareRootTrackEquivalence (rootEquivalent_of_initial_refines)

namespace Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.TerminalModels

open Purelib.Curves.Hyperelliptic.Normalization
open Purelib.Curves.Hyperelliptic.Branches
open Purelib.Curves.Hyperelliptic.Paths
open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Integration.InverseModel.InverseModelDifferentialResidual (differentialResidual)
open Purelib.Approximation.InverseRootPolynomial (Gaussian)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.PolynomialPullback (Preparation Sample)
open Purelib.Data.Gaussian.Basic.Canonical

variable {genus : Nat} {curve : HyperellipticCurve genus} {collar :
  ReciprocalExteriorCollar.Data curve}
  {point : Gaussian}

/-- A cap comparison patch retains its source occurrence, including patches prepared by the complete uniform mesh rather
than a single collar fiber. -/
structure Terminal (cap : ReciprocalInnerInverse.Data curve collar)
    (owner : SquareRootContinuationChain.Owner ((HyperellipticReciprocal.polynomial curve).eval point)) (count : Nat)
      where
  /-- The retained primitive neighborhood centered at the original point and operationally attached to its actual owner.
  -/
  neighborhood : TracedPrimitiveNeighborhood.NeighborhoodData
    (HyperellipticReciprocal.polynomial curve) point count (OwnerTraceReadings.ownerName owner)
    (fun patch => OwnerTraceReadings.ownerName patch.base.seed.owner)
  /-- The cached reciprocal and global-cap differential preparations for this exact retained neighborhood. -/
    preparation : Preparation cap neighborhood.patch.base.model

constructive_injectivity Terminal

namespace Terminal

/-- Retain the supplied owner-backed neighborhood and cache the cap polynomial pullback preparation on its original base
model. -/
def ofNeighborhood (cap : ReciprocalInnerInverse.Data curve collar)
    {owner : SquareRootContinuationChain.Owner ((HyperellipticReciprocal.polynomial curve).eval point)} {count : Nat}
    (neighborhood : TracedPrimitiveNeighborhood.NeighborhoodData
      (HyperellipticReciprocal.polynomial curve) point count (OwnerTraceReadings.ownerName owner)
      (fun patch => OwnerTraceReadings.ownerName patch.base.seed.owner)) :
        Terminal cap owner count :=
  ⟨neighborhood, Preparation.build cap neighborhood.patch.base.model⟩

/-- Preserve the actual collar crossing's terminal occurrence. -/
def atBoundary {cap : ReciprocalInnerInverse.Data curve collar} {source : Gaussian}
    {fiber : ReciprocalCollarTransport.Fiber collar source} {original : SquareRootContinuationChain.Owner
      (curve.polynomial.eval source)}
    (overlap : RootCoordinates.BoundaryOverlap cap fiber original) (count : Nat) :
    Terminal cap overlap.collarTrace.finishOwner count :=
  ofNeighborhood cap (fiber.terminalNeighborhood
    overlap.collarTrace count)

variable {cap : ReciprocalInnerInverse.Data curve collar}
  {owner : SquareRootContinuationChain.Owner
    ((HyperellipticReciprocal.polynomial curve).eval point)} {count :
    Nat}
  {differential : Differential genus} {index : Nat} {box :
    Geometry.Rational.Box}

/-- The retained original terminal point belongs to its primitive neighborhood. -/
theorem center_inside (terminal : Terminal cap owner count) :
  terminal.neighborhood.patch.box.Contains point := by
  have inside := terminal.neighborhood.patch.center_inside
  rw [terminal.neighborhood.center_eq] at inside
  exact inside

section
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.TerminalModels.Terminal
/-- A point certificate at the retained neighborhood center represents the original seed owner channel. -/
private def seedPointEquivalent {polynomial : InverseRootPolynomial.Polynomial} {count : Nat}
    (patch : ContinuedNeighborhood polynomial count) {point : Gaussian}
    (equal : patch.base.site.center = point) (sample : ContinuedNeighborhood.Point patch point) :
    Gaussian.Equivalence.NamedEquivalent (OwnerTraceReadings.ownerName patch.base.seed.owner)
      sample.certificate.value.name := by
  cases equal
  exact rootEquivalent_of_initial_refines sample.owner.parameterNonzero
    patch.base.seed.owner.track sample.owner.track sample.refines

/-- A point certificate at the retained neighborhood center represents the original seed owner channel. -/
def seedPointEquivalentForTerminal {polynomial : InverseRootPolynomial.Polynomial} {count : Nat}
    (patch : ContinuedNeighborhood polynomial count) {point : Gaussian}
    (equal : patch.base.site.center = point) (sample : ContinuedNeighborhood.Point patch point) :
    Gaussian.Equivalence.NamedEquivalent (OwnerTraceReadings.ownerName patch.base.seed.owner)
      sample.certificate.value.name := by
  cases equal
  exact rootEquivalent_of_initial_refines sample.owner.parameterNonzero
    patch.base.seed.owner.track sample.owner.track sample.refines

/-- The original terminal owner and its retained center-point certificate are operationally equivalent. -/
def pointEquivalent (terminal : Terminal cap owner count)
    (sample : ContinuedNeighborhood.Point terminal.neighborhood.patch point) :
    Gaussian.Equivalence.NamedEquivalent (OwnerTraceReadings.ownerName owner) sample.certificate.value.name :=
  terminal.neighborhood.seedEquivalent.trans
    (seedPointEquivalentForTerminal
      terminal.neighborhood.patch terminal.neighborhood.center_eq sample)

end

/-- Construct a cap pullback sample from the retained terminal preparation and original cap sample. -/
def sample (terminal : Terminal cap owner count)
    (capSample : Primitives.Sample cap differential index box) : Sample terminal.preparation
      capSample :=
  Sample.build terminal.preparation capSample

/-- The retained reciprocal differential residual at the original terminal point satisfies its geometric stage bound. -/
theorem reciprocal_bound (terminal : Terminal cap owner count)
    (capSample : Primitives.Sample cap differential index box) :
    Data.Gaussian.Norm.Basic.normSq (differentialResidual
      (HyperellipticReciprocal.polynomial curve)
      (terminal.sample capSample).reciprocal.value point) ≤
        quarterRadius terminal.preparation.reciprocal.bound index :=
  (terminal.sample capSample).reciprocal_differential_bound
    (terminal.neighborhood.patch.box_refines.contains terminal.center_inside)

/-- The retained cap-factor differential residual at an original contained point satisfies its geometric stage bound. -/
theorem regular_bound (terminal : Terminal cap owner count)
    (capSample : Primitives.Sample cap differential index box) (inside : collar.box.Contains point) :
    Data.Gaussian.Norm.Basic.normSq (differentialResidual cap.polynomial
      capSample.inverse.value point) ≤
      quarterRadius terminal.preparation.regular.bound index :=
  (terminal.sample capSample).regular_differential_bound inside

end Terminal
end Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.TerminalModels
