module
import Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore
import Purelib.Roots.Newton.NewtonBandBounds
import Purelib.Roots.Newton.NewtonBandDifferentials
import Purelib.Curves.Hyperelliptic.RootContinuation.PreparedNewtonBandSamples
import Purelib.Topology.Polygon.Stokes
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Curves.Hyperelliptic.RootContinuation.PreparedNewtonPairedIncrements
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Topology.Surface.Boundary.PrimitiveAreaBounds
import Purelib.Roots.State.Raw

import Purelib.Geometry.Path.Gaussian.PairedIncrementArea
public import Purelib.Curves.Hyperelliptic.RootContinuation.RequestedNewtonPrimitiveParent
import Purelib.Curves.Hyperelliptic.Integration.PreparedEdgeRecasting
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Integration.Readings.PreparedPrimitiveRequests
import Purelib.Data.Gaussian.Basic
import Purelib.Curves.Hyperelliptic.Normalization.InverseRootPrimitive
import Purelib.Curves.Hyperelliptic.Branches.UniformPrimitiveSheetCompatibility
import Purelib.Data.Rat.Fraction.Field
import Purelib.Curves.Hyperelliptic.Integration.PreparedPairedModelAccuracy
import Purelib.Curves.Hyperelliptic.Readings.PreparedPrimitiveSamples
import Purelib.Integration.Polynomial.Gaussian.Cell.Basic
import Purelib.Curves.Hyperelliptic.RootContinuation.PreparedNewtonPairedParent
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box
import Purelib.Curves.Hyperelliptic.Integration.PreparedConstantModels
import Purelib.Integration.Polynomial.Gaussian.Path.Basic
import Purelib.Curves.Hyperelliptic.Normalization.ContinuedInverseRoot
import Purelib.Curves.Hyperelliptic.RootContinuation.PreparedNewtonPairedPrimitives
import Purelib.Curves.Hyperelliptic.Integration.PreparedModelAccuracy
import Mathlib.Order.Basic

@[expose] public section

/-! Requested parent endpoint errors refer to the actual paired numerical totals. -/
namespace Purelib.Curves.Hyperelliptic.RootContinuation.RequestedNewtonPrimitiveParent
open Purelib.Roots.Newton.Band
open Purelib.Roots.Newton.NewtonBandBounds (Profile)
open Purelib.Roots.Newton.NewtonBandDifferentials (DifferentialProfile)
open Purelib.Curves.Hyperelliptic.RootContinuation.PreparedNewtonBandSamples (PreparedBandRequest)
open _root_.Purelib.Data.Gaussian.Norm.Basic (normSq)
open _root_.Purelib.Data.Gaussian.Norm.Sum.Basic (gaussianSum)
open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore (CenteredEdge)
open Purelib.Topology.Polygon.Stokes (PrimitivePoint)
variable {genus count : Nat} {curve : HyperellipticCurve genus} {differential other :
  Differential genus}
  {ambient : Purelib.Geometry.Rational.Box} {current : Purelib.Roots.State.Raw.RawWindingState
    curve.polynomial ambient}
  {profile : Profile curve.squarefree current.box} {fixed : DifferentialProfile profile differential.exponent}
  {target : Purelib.Data.Rat.Fraction.Rational} {request : PreparedBandRequest fixed target} {areaTarget :
    Purelib.Data.Rat.Fraction.Rational}

open Purelib.Integration.Path in
open Purelib.Curves.Hyperelliptic.Readings in
open Purelib.Topology.Surface.Boundary in
open Purelib.Curves.Hyperelliptic.RootContinuation in
/-- The original paired primitive totals are within the retained endpoint target of their numerical total.

The two stored comparison increments and exact paired increment list determine the componentwise bound. -/
def RequestedPrimitiveParent.EndpointBounded {parent : CenteredEdge curve differential}
    (prepared : RequestedPrimitiveParent request parent other count areaTarget) : Prop :=
    PrimitiveAreaBounds.PrimitivePoint.Bounded
      ((⟨prepared.first.comparison.increment, prepared.second.comparison.increment⟩ : PrimitivePoint).sub
      (PairedIncrementArea.total
        (PreparedNewtonPairedIncrements.PairedBoundaryParent.increments prepared.paired))) areaTarget
open Purelib.Data.Gaussian in
open Purelib.Curves.Hyperelliptic.RootContinuation in
/-- Every original requested primitive parent retains its paid paired endpoint comparison. -/
theorem RequestedPrimitiveParent.endpoint_bounded {parent : CenteredEdge curve differential}
    (prepared : RequestedPrimitiveParent request parent other count areaTarget) : prepared.EndpointBounded := by
  constructor
  · rw [← Norm.Basic.normSq_eq_canonical]
    exact Eq.mpr (congrArg (fun total => Data.Gaussian.Norm.Basic.normSq
      (prepared.first.comparison.increment - total) ≤ areaTarget)
      (PreparedNewtonPairedIncrements.PairedBoundaryParent.total_left prepared.paired))
        (prepared.first.comparison.bounded.trans prepared.first_bound_le)
  · rw [← Norm.Basic.normSq_eq_canonical]
    exact Eq.mpr (congrArg (fun total => Data.Gaussian.Norm.Basic.normSq
      (prepared.second.comparison.increment - total) ≤ areaTarget)
      (PreparedNewtonPairedIncrements.PairedBoundaryParent.total_right prepared.paired))
        (prepared.second.comparison.bounded.trans prepared.second_bound_le)
end Purelib.Curves.Hyperelliptic.RootContinuation.RequestedNewtonPrimitiveParent
