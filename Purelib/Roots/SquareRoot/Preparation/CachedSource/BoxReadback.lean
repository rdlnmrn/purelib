module
import Purelib.Data.Gaussian.Basic
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Polynomial.Geometry.ClearPath
import Purelib.Polynomial.ClearSheetContinuation
public import Purelib.Roots.PreparedSheetContinuationCore
import Purelib.Roots.SquareRoot.Continuation.SquareRootContinuationChain
import Purelib.Roots.SquareRoot.Clearance.ExactQuadraticOwnerClearance
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Polynomial.Clearance.Box.Boundary.Basic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Power.Gaussian
import Purelib.Roots.SquareRoot.Continuation.SquareRootDegree
import Purelib.Roots.State.WindingOne.Basic
import Purelib.Roots.Track.Basic

open Purelib.Roots.SquareRoot.Continuation

open Purelib.Data

open Purelib.Geometry.Rational

open Purelib.Polynomial

open Purelib

open Purelib.Roots

section
public section

/-!
# Generated sample certificates for the quartic A-backward connector

This module identifies the 64 canonical centred edges of the explicit
A-backward horizontal path with the independently generated rational root
and sample data.  The reversed stationary prefix is handled separately as a
zero-displacement path.
-/

namespace Purelib.Examples.Curves.Hyperelliptic.ExplicitQuarticABackwardSampleCertificates

/-- A ready canonical cached source has the same box as its selected strengthened owner.

The supplied carrying and box equalities identify the actual prepared source selected by the original constructor. -/
private theorem canonicalCachedSource_box_eq
    {polynomial : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial}
    {ambient : Box}
    {start finish : Gaussian.Basic.Canonical}
    (segment : Geometry.ClearPath.ClearSegment polynomial ambient
      start finish)
    (left : ClearSheetContinuation.Subdivision.Endpoint)
    (owner : SquareRootContinuationChain.Owner
      (polynomial.eval (segment.pointAt left.parameter)))
    (request : PreparedSheetContinuation.StepRequest)
    (box : Box)
    (ready : PreparedSheetContinuation.AlreadyPrepared
      segment left owner request)
    (strengthenedCarries :
      ClearSheetContinuation.variationBound segment left.parameter
          request.endpoint.parameter <
        (SquareRoot.Clearance.ExactQuadraticOwnerClearance.strengthenQuadraticOwner
          owner).track.initial.clearance.bound)
    (boxEq : owner.track.initial.box = box) :
    (PreparedSheetContinuation.CachedSource.canonical
      segment left owner request).preparedOwner.track.initial.box = box := by
  exact
    (PreparedSheetContinuation.prepared_initial_box_eq_of_ready_of_strengthenedCarries
      segment left owner request ready strengthenedCarries).trans boxEq
end Purelib.Examples.Curves.Hyperelliptic.ExplicitQuarticABackwardSampleCertificates

end

section
public section

namespace Purelib.Examples.Curves.Hyperelliptic.ExplicitQuarticHorizontalSampleCertificates

/-- A ready canonical cached source has the same box as its selected strengthened owner.

The supplied carrying and box equalities identify the actual prepared source selected by the original constructor. -/
private theorem canonicalCachedSource_box_eq
    {polynomial : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial} {ambient : Box}
    {start finish : Gaussian.Basic.Canonical}
    (segment : Geometry.ClearPath.ClearSegment polynomial ambient
      start finish)
    (left : ClearSheetContinuation.Subdivision.Endpoint)
    (owner : SquareRootContinuationChain.Owner
      (polynomial.eval (segment.pointAt left.parameter)))
    (request : PreparedSheetContinuation.StepRequest)
    (box : Box)
    (ready : PreparedSheetContinuation.AlreadyPrepared
      segment left owner request)
    (strengthenedCarries :
      ClearSheetContinuation.variationBound segment left.parameter
          request.endpoint.parameter <
        (SquareRoot.Clearance.ExactQuadraticOwnerClearance.strengthenQuadraticOwner
          owner).track.initial.clearance.bound)
    (boxEq : owner.track.initial.box = box) :
    (PreparedSheetContinuation.CachedSource.canonical
      segment left owner request).preparedOwner.track.initial.box = box := by
  exact
    (PreparedSheetContinuation.prepared_initial_box_eq_of_ready_of_strengthenedCarries
      segment left owner request ready strengthenedCarries).trans boxEq
end Purelib.Examples.Curves.Hyperelliptic.ExplicitQuarticHorizontalSampleCertificates

end

section
public section

namespace Purelib.Roots.SquareRoot.Preparation.CachedSource.BoxReadback

/-- A canonical cached source retains the prepared owner's original box.

Readiness and the strengthened variation bound identify the cached owner; the
input equality then transports that box to the requested retained box. -/
theorem canonicalCachedSource_box_eq
    {polynomial : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial}
    {ambient : Box}
    {start finish : Gaussian.Basic.Canonical}
    (segment : Geometry.ClearPath.ClearSegment polynomial ambient
      start finish)
    (left : ClearSheetContinuation.Subdivision.Endpoint)
    (owner : SquareRootContinuationChain.Owner
      (polynomial.eval (segment.pointAt left.parameter)))
    (request : PreparedSheetContinuation.StepRequest)
    (box : Box)
    (ready : PreparedSheetContinuation.AlreadyPrepared
      segment left owner request)
    (strengthenedCarries :
      ClearSheetContinuation.variationBound segment left.parameter
          request.endpoint.parameter <
        (Clearance.ExactQuadraticOwnerClearance.strengthenQuadraticOwner
          owner).track.initial.clearance.bound)
    (boxEq : owner.track.initial.box = box) :
    (PreparedSheetContinuation.CachedSource.canonical
      segment left owner request).preparedOwner.track.initial.box = box :=
  (PreparedSheetContinuation.prepared_initial_box_eq_of_ready_of_strengthenedCarries
    segment left owner request ready strengthenedCarries).trans boxEq

end Purelib.Roots.SquareRoot.Preparation.CachedSource.BoxReadback

end
