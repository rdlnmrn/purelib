module
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic

import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.EnergyBounds
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.CommonChartBank
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.CommonChartConnections
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.RegularBounds
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.HyperellipticReciprocal
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalExteriorCollar
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalInnerInverse
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalCommonCover
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalCover
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalModels
import Purelib.Integration.Path.Dyadic.RadialTriangles
import Purelib.Curves.Hyperelliptic.Branches.UniformPrimitiveSheetCompatibility
import Purelib.Curves.Hyperelliptic.Integration.PreparedEdgeRecasting
import Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore
import Purelib.Approximation.InverseRootPolynomial
import Purelib.Curves.Hyperelliptic.Periods.ReciprocalCapBilinearBounds
import Purelib.Integration.Rectangular.RootRadialGeometry
import Purelib.Curves.Hyperelliptic.RootContinuation.RootRadialPairedBoundary
import Purelib.Integration.Rectangular.RootRadialRefinement
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.CommonChartRadialJunctions
public import Purelib.Curves.Hyperelliptic.RootContinuation.RootRadialPairedArcs
import Init.Prelude
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Order.Defs.PartialOrder
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.CommonChartPaths
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.CommonChartPreparation
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Vector.Dependent

open Purelib.Integration.Rectangular

open Purelib.Data.Rat.Fraction.Order

public section

/-! Requested paired fan boundaries for the original retained chart edges. -/
namespace Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.CommonChartFans

open Purelib
open Purelib.Approximation.Rational
open Purelib.Approximation.Rational.Geometric
open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.EnergyBounds
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.CommonChartConnections
open Purelib.Data.Rat
open Purelib.Integration.Path.Dyadic
open Purelib.Integration.Path.Dyadic.RadialTriangles
open Purelib.Curves.Hyperelliptic.Normalization
open Purelib.Curves.Hyperelliptic.Periods
open Purelib.Curves.Hyperelliptic.RootContinuation.RootRadialPairedArcs
open Purelib.Curves.Hyperelliptic.RootContinuation.RootRadialPairedBoundary
open Purelib.Integration.Rectangular.RootRadialRefinement
open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Approximation.InverseRootPolynomial (Coordinate)
open Purelib.Curves.Hyperelliptic.Integration.PreparedEdgeRecasting (recastCenteredEdge)
open _root_.Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction.Compatibility
open Purelib.Curves.Hyperelliptic.Branches.UniformPrimitiveSheetCompatibility (PreparedPatch)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalModels (Data)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalCover (Cover)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalCommonCover (CommonCover)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.CommonChartBank (ChartRequest)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.CommonChartBank.ChartRequest (Evaluation)
open Purelib.Curves.Hyperelliptic.RootContinuation
open Purelib.Integration.Path.Dyadic.RadialTriangles (Parameters)
open Purelib.Integration.Rectangular.RootRadialRefinement (BoundedRefinement)
open Purelib.Curves.Hyperelliptic.RootContinuation.RootRadialPairedBoundary (PairedPolynomialSample)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
variable {genus count otherCount depth floor index : Nat} {curve : HyperellipticCurve
  genus}
  {differential other : Differential genus}
  {collar : ReciprocalExteriorCollar.Data curve} {cap :
    ReciprocalInnerInverse.Data curve collar}
  {parent : Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore.CenteredEdge curve differential}
  {patch : PreparedPatch parent}
  {otherPatch : PreparedPatch
    (recastCenteredEdge other parent)}
  {data : Data patch count} {otherData :
    Data otherPatch otherCount}
  {cover : Cover data} {otherCover :
    Cover otherData}
  {regular : RegularBounds.Data cap} {common :
    CommonCover cover otherCover}
  {target : Coordinate} {request :
    ChartRequest regular common depth target floor}
  (evaluated : Evaluation request
    index)

/-- Scale, depth-threshold and geometric error laws for a radial fan request. -/
structure FanRequestLaws (fanTarget : Coordinate) (minimum : Nat)
    (firstBounds : EnergyBounds evaluated.samples.firstCap RootRadialGeometry.domain)
    (otherBounds : EnergyBounds evaluated.samples.otherCap RootRadialGeometry.domain)
    (scale : Coordinate) (radialDepth : Nat) (error : Coordinate) : Prop where
  /-- The retained scale is the exact radial geometric factor times the original paired coefficient scale. -/
  scale_eq : scale = 128^2 * 64 * ReciprocalCapBilinearBounds.bilinearScale firstBounds otherBounds
  /-- The retained depth is at least the computed positive-target search threshold. -/
  depth_ge : Search.firstQuarterBelow scale minimum fanTarget ≤ radialDepth
  /-- The retained depth preserves the supplied minimum. -/
  minimum_le : minimum ≤ radialDepth
  /-- The error cache is the quarter-radius expression for the original scale and depth. -/
  error_eq : error = quarterRadius scale radialDepth
  /-- The cached common geometric fan error is strictly below the original positive target. -/
  accurate : error < fanTarget

/-- One retained pair of coefficient bounds and a shared radial mesh paying the original chart-edge fan target.

The computed geometric depth retains the supplied minimum and exact error scale for every actual edge. -/
structure FanRequest (target : Coordinate) (minimum : Nat) where
  /-- The cached first cap-polynomial energy bounds on the original radial domain. -/
  firstBounds : EnergyBounds evaluated.samples.firstCap RootRadialGeometry.domain
  /-- The cached second cap-polynomial energy bounds on that same original radial domain. -/
  otherBounds : EnergyBounds evaluated.samples.otherCap RootRadialGeometry.domain
  /-- The cached common paired fan error scale. -/
  scale : Coordinate
  /-- The cached common radial subdivision depth. -/
  depth : Nat
  /-- The actual radial parameter mesh at that exact retained depth. -/
  parameters : Parameters depth
  /-- The cached geometric fan error at the retained depth. -/
  error : Coordinate
  /-- Scale, depth-threshold and geometric error laws for the fan request. -/
  laws : FanRequestLaws evaluated target minimum firstBounds otherBounds scale depth error

constructive_injectivity FanRequest

namespace FanRequest

/-- One pair of coefficient caches and one radial mesh serve all original chart edges. No orientation or analytic
clearance is supplied by the caller. -/
@[expose] def build (target : Coordinate) (positive : 0 < target) (minimum : Nat) :
  FanRequest evaluated target minimum := by
  let firstBounds := EnergyBounds.build evaluated.samples.firstCap RootRadialGeometry.domain
  let otherBounds := EnergyBounds.build evaluated.samples.otherCap RootRadialGeometry.domain
  let scale : Coordinate := 128^2 * 64 * ReciprocalCapBilinearBounds.bilinearScale firstBounds otherBounds
  have nonnegative : 0 ≤ scale := Arithmetic.mul_nonneg_direct
    (Arithmetic.mul_nonneg_direct (Arithmetic.sq_nonneg_direct _) (by decide +kernel))
      (ReciprocalCapBilinearBounds.bilinearScale_nonnegative firstBounds otherBounds)
  let radialDepth := Search.firstQuarterBelow scale minimum target
  exact
    { firstBounds
      otherBounds
      scale
      depth := radialDepth
      parameters := Parameters.build radialDepth
      error := quarterRadius scale radialDepth
      laws := by
        exact
          { scale_eq := rfl
            depth_ge := Nat.le_refl _
            minimum_le := Search.firstQuarterBelow_ge scale minimum target
            error_eq := rfl
            accurate := Search.firstQuarterBelow_accurate scale nonnegative minimum target positive } }

variable {evaluated} {fanTarget : Coordinate} {minimum : Nat}

/-- The retained scale is the exact radial geometric factor times the original paired coefficient scale. -/
theorem scale_eq (planned : FanRequest evaluated fanTarget minimum) :
    planned.scale =
      128^2 * 64 * ReciprocalCapBilinearBounds.bilinearScale planned.firstBounds planned.otherBounds :=
  planned.laws.scale_eq

/-- The retained depth is at least the computed positive-target search threshold. -/
theorem depth_ge (planned : FanRequest evaluated fanTarget minimum) :
    Search.firstQuarterBelow planned.scale minimum fanTarget ≤ planned.depth :=
  planned.laws.depth_ge

/-- The retained depth preserves the supplied minimum. -/
theorem minimum_le (planned : FanRequest evaluated fanTarget minimum) :
    minimum ≤ planned.depth :=
  planned.laws.minimum_le

/-- The error cache is the quarter-radius expression for the original scale and depth. -/
theorem error_eq (planned : FanRequest evaluated fanTarget minimum) :
    planned.error = quarterRadius planned.scale planned.depth :=
  planned.laws.error_eq

/-- The cached common geometric fan error is strictly below the original positive target. -/
theorem accurate (planned : FanRequest evaluated fanTarget minimum) :
    planned.error < fanTarget :=
  planned.laws.accurate

/-- Synchronize radial meshes before acquiring any fans; coefficient caches and the original requested error budget are
retained. -/
@[expose] def atDepth (planned : FanRequest evaluated
  fanTarget minimum) (radialDepth : Nat)
    (later : planned.depth ≤ radialDepth) : FanRequest evaluated
      fanTarget minimum := by
  have nonnegative : 0 ≤ planned.scale := by
    rw [planned.scale_eq]
    exact Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct
      (Arithmetic.sq_nonneg_direct _) (by decide +kernel))
      (ReciprocalCapBilinearBounds.bilinearScale_nonnegative planned.firstBounds planned.otherBounds)
  exact
    { firstBounds := planned.firstBounds
      otherBounds := planned.otherBounds
      scale := planned.scale
      depth := radialDepth
      parameters := Parameters.build radialDepth
      error := quarterRadius planned.scale radialDepth
      laws := by
        exact
          { scale_eq := planned.scale_eq
            depth_ge := planned.depth_ge.trans later
            minimum_le := planned.minimum_le.trans later
            error_eq := rfl
            accurate := (quarterRadius_antitone nonnegative later).trans_lt
              (planned.error_eq.symm.trans_lt planned.accurate) } }

/-- The original retained starting chart coordinate of this actual edge. -/
@[expose] def FirstCoordinate (i : Fin common.intervals.length) (edge : Fin (request.plans.get i).geometry.tail.length)
  :=
  Evaluation.chartCoordinate evaluated i edge.castSucc

/-- The original retained finishing chart coordinate of this actual edge. -/
@[expose] def LastCoordinate (i : Fin common.intervals.length) (edge : Fin (request.plans.get i).geometry.tail.length)
  :=
  Evaluation.chartCoordinate evaluated i edge.succ

/-- The actual bounded radial fan on one original retained chart edge with its paired polynomial area estimate. -/
structure Fan (planned : FanRequest evaluated fanTarget
  minimum)
    (i : Fin common.intervals.length) (edge : Fin (request.plans.get i).geometry.tail.length) where
  /-- The bounded refinement of the original edge endpoints using the retained common radial parameters. -/ geometry :
    BoundedRefinement
    (FirstCoordinate (evaluated := evaluated) i
    edge)
    (LastCoordinate (evaluated := evaluated) i
      edge) planned.parameters
  /-- The paired polynomial fan sample using the two original cached coefficient bounds. -/ sampled :
    PairedPolynomialSample geometry planned.firstBounds planned.otherBounds
  /-- The actual retained paired fan area satisfies the original requested target. -/ accurate :
    normSq sampled.area < fanTarget

constructive_injectivity Fan

/-- Construct the actual chart-edge radial fan from the retained root bounds, parameters and original coefficient
caches. -/
@[expose] def acquire (planned : FanRequest evaluated
  fanTarget minimum)
    (branch : HyperellipticReciprocal.originOrder curve = 1)
    (i : Fin common.intervals.length) (edge : Fin (request.plans.get i).geometry.tail.length) :
      Fan planned i edge := by
  have firstScalar := regular.padded.root_norm_le (Evaluation.chart_square_inside evaluated branch i edge.castSucc)
  have lastScalar := regular.padded.root_norm_le (Evaluation.chart_square_inside evaluated branch i edge.succ)
  rw [← Data.Gaussian.Norm.Basic.normSq_eq_canonical] at firstScalar lastScalar
  let geometry := BoundedRefinement.build firstScalar lastScalar planned.parameters
  let sampled := PairedPolynomialSample.build geometry planned.firstBounds planned.otherBounds
  have error : sampled.error = planned.error := by
    rw [sampled.error_eq, planned.error_eq, planned.scale_eq]
  exact ⟨geometry, sampled, sampled.bounded.trans_lt (error.trans_lt planned.accurate)⟩

/-- The actual fan area is the first radial potential plus its original arc area minus the last radial potential. -/
theorem Fan.boundary_eq {planned : FanRequest evaluated
  fanTarget minimum}
    {i : Fin common.intervals.length} {edge : Fin (request.plans.get i).geometry.tail.length} (fan :
      Fan planned i edge) :
    fan.sampled.area = CommonChartRadialJunctions.radialPotential evaluated planned.depth i edge.castSucc +
      Bilinear.arcArea (CommonChartRadialJunctions.radialValues evaluated) planned.depth
        (Evaluation.chartCoordinate evaluated i edge.castSucc) (Evaluation.chartCoordinate evaluated i edge.succ) -
      CommonChartRadialJunctions.radialPotential evaluated planned.depth i edge.succ :=
  PairedPolynomialSample.boundary_eq_arcs fan.sampled

end FanRequest
end Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.CommonChartFans
