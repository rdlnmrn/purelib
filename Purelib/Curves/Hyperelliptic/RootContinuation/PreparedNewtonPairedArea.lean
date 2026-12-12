module
import Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore
import Purelib.Integration.Readings.PreparedPrimitiveRequests
import Purelib.Roots.Newton.NewtonBandBounds
import Purelib.Curves.Hyperelliptic.RootContinuation.PreparedNewtonPairedParent
import Purelib.Topology.Polygon.Stokes
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Roots.State.Raw

public import Purelib.Curves.Hyperelliptic.RootContinuation.PreparedNewtonPairedIncrements
public import Purelib.Geometry.Path.Gaussian.PairedIncrementArea
import Purelib.Roots.Newton.NewtonBandDifferentials
import Purelib.Curves.Hyperelliptic.RootContinuation.PreparedNewtonBandSamples
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Mathlib.Order.Basic

@[expose] public section

/-! Full paired area on the actual common Newton-parent child mesh. -/
open Purelib.Roots.Newton.NewtonBandBounds (Profile)
namespace Purelib.Curves.Hyperelliptic.RootContinuation.PreparedNewtonPairedArea

open Purelib.Roots.Newton.Band
open _root_.Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Roots.Newton.NewtonBandDifferentials (DifferentialProfile)
open Purelib.Curves.Hyperelliptic.RootContinuation.PreparedNewtonBandSamples (PreparedBandRequest)
open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore (CenteredEdge)
open Purelib.Curves.Hyperelliptic.Paths.PreparedBoundarySegments (ParentOnBoundary)
open Purelib.Integration.Polynomial.Gaussian.Path.Basic (PathModel)

variable {genus : Nat} {curve : HyperellipticCurve genus} {differential :
  Differential genus}
  {ambient : Geometry.Rational.Box} {current : Roots.State.Raw.RawWindingState
    curve.polynomial ambient}
  {profile : Profile curve.squarefree current.box} {fixed : DifferentialProfile profile differential.exponent}
  {target : Data.Rat.Fraction.Rational}

open Purelib.Curves.Hyperelliptic.Integration.PreparedEdgeRecasting (recastCenteredEdge)

open Purelib.Topology.Polygon.Stokes (PrimitivePoint)
open _root_.Purelib.Data.Gaussian.Norm.Sum.Basic (gaussianSum)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)

open Purelib.Integration.Readings.PreparedPrimitiveRequests (movement movement_nonnegative)
open Purelib.Roots.Newton.NewtonBandDifferentials (DifferentialProfile)
open Purelib.Curves.Hyperelliptic.RootContinuation.PreparedNewtonBandSamples (PreparedBandRequest)
open Purelib.Curves.Hyperelliptic.RootContinuation.PreparedNewtonPairedParent (PairedBoundaryParent)

namespace PairedBoundaryParent
variable {request : PreparedBandRequest fixed target} {parent : CenteredEdge curve differential}
  {other : Differential genus}

section
open Purelib.Data.Gaussian
open Purelib.Integration.Path
open Purelib.Curves.Hyperelliptic.RootContinuation
/-- Bound the original paired increment area by both retained differential densities.

The exact shared dyadic depth and parent movement give four times the square of their density sum times movement. -/
theorem paired_area_density_bound (paired : PairedBoundaryParent request parent other)
    (otherProfile : DifferentialProfile profile other.exponent) :
    normSq (PairedIncrementArea.area
      (PreparedNewtonPairedIncrements.PairedBoundaryParent.increments
      paired)) ≤
      4 * ((PreparedNewtonBandSamples.Sample.preparedDensity request.sample fixed request.error +
        PreparedNewtonBandSamples.Sample.preparedDensity request.sample otherProfile request.error) *
        movement parent)^2 :=
  PairedIncrementArea.dyadic_area_bound (PreparedNewtonPairedIncrements.PairedBoundaryParent.increments paired)
    paired.refinement.first.block.depth
    (PreparedNewtonPairedIncrements.PairedBoundaryParent.increments_length paired)
    (add_nonneg (PreparedNewtonBandSamples.Sample.preparedDensity_nonnegative request.sample fixed
      request.errorPositive.le)
      (PreparedNewtonBandSamples.Sample.preparedDensity_nonnegative request.sample otherProfile
        request.errorPositive.le))
    (movement_nonnegative parent)
    (PreparedNewtonPairedIncrements.PairedBoundaryParent.increments_bounded paired otherProfile)

/-- The original zero-anchored paired trace satisfies the same retained density-area bound. -/
theorem paired_trace_density_bound (paired : PairedBoundaryParent request parent other)
    (otherProfile : DifferentialProfile profile other.exponent) :
    normSq (PairedIncrementArea.traceArea PrimitivePoint.zero
      (PreparedNewtonPairedIncrements.PairedBoundaryParent.increments paired)) ≤
      4 * ((PreparedNewtonBandSamples.Sample.preparedDensity request.sample fixed request.error +
        PreparedNewtonBandSamples.Sample.preparedDensity request.sample otherProfile request.error) *
        movement parent)^2 := by
  rw [← PairedIncrementArea.area_eq_trace]
  exact paired_area_density_bound paired otherProfile

end

open Purelib.Integration.Path in
open Purelib.Curves.Hyperelliptic.RootContinuation in
/-- Cache the paired-area summary of the exact original increment list. -/
def areaSample (paired : PairedBoundaryParent request parent other) :
    PairedIncrementArea.Summary (PreparedNewtonPairedIncrements.PairedBoundaryParent.increments paired) :=
  PairedIncrementArea.Summary.build (PreparedNewtonPairedIncrements.PairedBoundaryParent.increments paired)

open Purelib.Data.Gaussian in
open Purelib.Integration.Path in
open Purelib.Curves.Hyperelliptic.RootContinuation in
/-- The cached original area value satisfies the retained paired density bound. -/
theorem areaSample_bound (paired : PairedBoundaryParent request parent other)
    (otherProfile : DifferentialProfile profile other.exponent) :
    normSq (areaSample paired).areaValue ≤
      4 * ((PreparedNewtonBandSamples.Sample.preparedDensity request.sample fixed request.error +
        PreparedNewtonBandSamples.Sample.preparedDensity request.sample otherProfile request.error) *
        movement parent)^2 := by
  calc
    normSq (areaSample paired).areaValue = normSq
      (PairedIncrementArea.area
      (PreparedNewtonPairedIncrements.PairedBoundaryParent.increments paired)) :=
      congrArg normSq (areaSample paired).area_eq
    _ ≤ 4 * ((PreparedNewtonBandSamples.Sample.preparedDensity request.sample fixed request.error +
      PreparedNewtonBandSamples.Sample.preparedDensity request.sample otherProfile request.error) *
      movement parent)^2 := paired_area_density_bound paired otherProfile

end PairedBoundaryParent
end Purelib.Curves.Hyperelliptic.RootContinuation.PreparedNewtonPairedArea
