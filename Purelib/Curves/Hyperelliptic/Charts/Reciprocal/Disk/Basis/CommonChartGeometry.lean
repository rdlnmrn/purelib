module

public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonChartReadings
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonChartSchedule
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonCoordinateRequest
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonAngularRequests
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.Primitives
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonCover
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.IntervalChartGeometry
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.IntervalChartPath
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.SourceLocations
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.CoordinatePolynomial
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.RegularBounds
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.HyperellipticReciprocal
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalExteriorCollar
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalInnerInverse
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalCover
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalModels
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalPrimitives
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.CapBasisEnergy
import Purelib.Curves.Hyperelliptic.Branches.UniformPrimitiveSheetCompatibility
import Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore
import Purelib.Approximation.InverseRootPolynomial
import Mathlib.Algebra.Ring.Defs
import Purelib.Approximation.Gaussian.Division.Prepared.Basic
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ArcOwners
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ArcSamples
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.IntervalChartAcquisition
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.IntervalChartBudget
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.IntervalChartRequest
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ChartReadings
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.VertexPaths
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.VertexRequests
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalPaddedDisk
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalPaddedRootGeometry
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalCommonCover
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalRootChannels
import Purelib.Data.Gaussian.Field
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Curves.Hyperelliptic.Integration.PreparedConstantModels
import Purelib.Integration.InverseModel.InverseModelRootChannels
import Purelib.Integration.InverseModel.InverseModelRootSamples
import Purelib.Roots.SquareRoot.Continuation.CertifiedSquareRoot
import Purelib.Roots.SquareRoot.Continuation.SquareRootChannelOwnership
import Purelib.Roots.SquareRoot.Continuation.SquareRootContinuationChain
import Purelib.Integration.Energy.AffineTriangle
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.IntervalChartOrientation

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian

public section

open Purelib.Data.Rat.Geometric.QuarterRadius

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.IntervalChartGeometry.BasisIntervalChartRequest.Plan

open Purelib.Approximation

open Purelib.Curves

open Purelib.Data

open Purelib.Geometry

open Purelib.Curves.Hyperelliptic

/- The retained common reading bank satisfies the geometry needed for its
physical connectors and local odd-degree root fans. -/
namespace Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonChartGeometry

variable {genus count : Nat} {curve : Basic.HyperellipticCurve genus} {differential :
  Differentials.Basic.Differential genus}
  {collar : ReciprocalExteriorCollar.Data curve} {cap :
    ReciprocalInnerInverse.Data curve collar}
  {parent : Integration.PreparedSubdivisionModelCore.CenteredEdge curve differential}
  {patch : Branches.UniformPrimitiveSheetCompatibility.PreparedPatch parent} {data :
    UniformReciprocalModels.Data patch count}
  {cover : UniformReciprocalCover.Cover data} {covers :
    SourceLocations.BasisSourceCovers parent}
  {regular : RegularBounds.Data cap} {bounds :
    ReciprocalPaddedInverse.UniformBounds regular.padded}
  {depth floor sourceFloor : Nat} {target sourceTarget : InverseRootPolynomial.Coordinate}
  {index minimum stage : Nat} {box : Rational.Box}
  {capSample : Cap.Primitives.Sample cap differential index box}
  {polynomials : Meshes.PuncturedGrid.Exterior.CapBasisEnergy.RegularBasisPolynomials cap index box}
  {anchorBank : UniformReciprocalPrimitives.PrimitiveCells data index cover.mesh.edges}
  {bank : SourceLocations.BasisSourceLocations.SampleBank covers index}
  {basis : ReciprocalPaddedBasisBounds.BasisBounds bounds}
  {joinTarget : InverseRootPolynomial.Coordinate} {joinFloor : Nat}

open Purelib.Data.Rat.Fraction.Compatibility
open Purelib.Data.Gaussian.Basic.Canonical
open CommonChartReadings.BasisCommonChartRequests.Plans (Readings)

/-- Endpoint containment is retained even when an interval has no neighbour.
Every actual path segment carries containment, step and local sheet sign. -/
@[expose] def Geometry : {intervals : List (CommonCover.BasisCommonInterval
  cover covers)} →
    (requests : CommonChartSchedule.BasisCommonChartRequests regular depth
      target sourceTarget floor sourceFloor intervals) →
    (plans : CommonChartSchedule.BasisCommonChartRequests.Plans capSample
      polynomials minimum requests) →
      Readings anchorBank
      bank stage requests plans → Prop
  | _, .nil, _, _ => True
  | _, .cons _ tail, plans, readings =>
      regular.padded.Contains (readings.1.evaluated.first.root.coordinate * readings.1.evaluated.first.root.coordinate)
        ∧
      regular.padded.Contains (readings.1.evaluated.last.root.coordinate * readings.1.evaluated.last.root.coordinate) ∧
      (∀ segment ∈
        (IntervalChartPath.BasisIntervalChartRequest.Plan.Evaluation.path
        readings.1.evaluated).segments,
        Gaussian.Norm.Basic.normSq (segment.last.root.coordinate - segment.first.root.coordinate) <
          collar.coordinateBound / 20 ∧
        0 < segment.first.root.coordinate.re * segment.last.root.coordinate.re +
          segment.first.root.coordinate.im * segment.last.root.coordinate.im ∧
        regular.padded.Contains (segment.first.root.coordinate * segment.first.root.coordinate) ∧
        regular.padded.Contains (segment.last.root.coordinate * segment.last.root.coordinate)) ∧
      CommonChartGeometry.Geometry tail plans.2 readings.2

/-- The original quarter-radius coordinate step bound is monotone in its retained slope bound. -/
private theorem step_mono {first last tolerance : InverseRootPolynomial.Coordinate} (less : first ≤ last)
  (depth : Nat) :
    2 * (quarterRadius first depth + 4 * tolerance) ≤ 2 *
      (quarterRadius last depth + 4 * tolerance) := open Purelib.Data.Rat in by
  have scaled : quarterRadius first depth ≤ quarterRadius last depth
    := by
    rw [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]
    exact Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_right_direct less (Fraction.Order.Arithmetic.pow_nonneg_direct
      (by decide : (0 : InverseRootPolynomial.Coordinate) ≤ 1 / 4) depth)
  exact Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_left_direct (Fraction.Order.Arithmetic.add_le_add_direct scaled
    le_rfl) (by decide)

/-- The retained common readings satisfy endpoint containment, small steps and positive local sheet signs under the paid
coordinate bounds.

Each interval uses its original root readings and slope bound, with the shared tolerance and depth meeting the retained
clearance conditions. -/
theorem geometry (branch : HyperellipticReciprocal.originOrder curve = 1)
    (small : target ≤ 1) (padded : target ≤ regular.padded.squareTolerance)
    (clearance : target ≤ collar.coordinateBound / 4) :
    {intervals : List (CommonCover.BasisCommonInterval cover covers)} →
    (requests : CommonChartSchedule.BasisCommonChartRequests regular depth
      target sourceTarget floor sourceFloor intervals) →
    (plans : CommonChartSchedule.BasisCommonChartRequests.Plans capSample
      polynomials minimum requests) →
    (readings : Readings
      anchorBank bank stage requests plans) →
    (bounds : CommonCoordinateRequest.BasisCommonCoordinateBounds regular
      intervals) →
    2 * (quarterRadius bounds.maximum depth + 4 * target) ≤ collar.coordinateBound / 20 →
    Geometry requests plans readings
  | _, .nil, _, _, .nil, _ => True.intro
  | _, .cons _ tail, plans, readings, .cons head remaining, paid => by
      have headPaid := (step_mono (tolerance := target)
        (Data.Rat.Fraction.Order.Basic.le_max_left head.slope remaining.maximum) depth).trans paid
      have tailPaid := (step_mono (tolerance := target)
        (Data.Rat.Fraction.Order.Basic.le_max_right head.slope remaining.maximum) depth).trans paid
      refine
        ⟨Evaluation.square_inside
        branch padded readings.1.evaluated.first,

          Evaluation.square_inside
          branch padded readings.1.evaluated.last,
        ?_, CommonChartGeometry.geometry branch small padded
          clearance tail plans.2 readings.2 remaining tailPaid⟩
      intro segment member
      let coordinate := CoordinatePolynomial.build
        readings.1.sample
      exact
        ⟨(Evaluation.coordinate_step_bound
        readings.1.evaluated head coordinate branch segment member).trans_le headPaid,

          Evaluation.coordinate_dot_positive
          readings.1.evaluated head coordinate branch small clearance headPaid segment member,

          Evaluation.square_inside
          branch padded segment.first,

          Evaluation.square_inside
          branch padded segment.last⟩

/-- The request is selected before acquisition; arbitrary later spatial
refinement and smaller tolerances use the same geometry certificate. -/
theorem geometry_of_request {intervals : List
  (CommonCover.BasisCommonInterval cover covers)} {spatialFloor : Nat}
    (request : CommonCoordinateRequest.BasisCommonCoordinateRequest regular
      intervals spatialFloor)
    (branch : HyperellipticReciprocal.originOrder curve = 1)
    (later : request.depth ≤ depth) (smaller : target ≤ request.tolerance)
    (requests : CommonChartSchedule.BasisCommonChartRequests regular depth
      target sourceTarget floor sourceFloor intervals)
    (plans : CommonChartSchedule.BasisCommonChartRequests.Plans capSample
      polynomials minimum requests) (readings :
      Readings anchorBank
      bank stage requests plans) :
    Geometry requests plans readings :=
  geometry branch (smaller.trans request.small)
    (smaller.trans request.padded) (smaller.trans request.clearance)
    requests plans readings request.bounds
      (CommonCoordinateRequest.BasisCommonCoordinateRequest.paid_later
      request later smaller)

end Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonChartGeometry

end

public section

open Purelib.Curves

open Purelib.Data

open Purelib.Geometry

open Purelib.Integration

open Purelib.Curves.Hyperelliptic

/- Every common-interval fan has certified root bounds and signed orientation
on the same reading bank used by its primitive paths and physical connectors. -/
namespace Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonChartOrientation

variable {genus count : Nat} {curve : Basic.HyperellipticCurve genus} {differential :
  Differentials.Basic.Differential genus}
  {collar : ReciprocalExteriorCollar.Data curve} {cap :
    ReciprocalInnerInverse.Data curve collar}
  {parent : Integration.PreparedSubdivisionModelCore.CenteredEdge curve differential}
  {patch : Branches.UniformPrimitiveSheetCompatibility.PreparedPatch parent} {data :
    UniformReciprocalModels.Data patch count}
  {cover : UniformReciprocalCover.Cover data} {covers :
    SourceLocations.BasisSourceCovers parent}
  {regular : RegularBounds.Data cap} {bounds :
    ReciprocalPaddedInverse.UniformBounds regular.padded}
  {depth floor sourceFloor : Nat} {target sourceTarget : InverseRootPolynomial.Coordinate}
  {index minimum stage : Nat} {box : Rational.Box}
  {capSample : Cap.Primitives.Sample cap differential index box}
  {polynomials : Meshes.PuncturedGrid.Exterior.CapBasisEnergy.RegularBasisPolynomials cap index box}
  {anchorBank : UniformReciprocalPrimitives.PrimitiveCells data index cover.mesh.edges}
  {bank : SourceLocations.BasisSourceLocations.SampleBank covers index}
  {basis : ReciprocalPaddedBasisBounds.BasisBounds bounds}
  {joinTarget : InverseRootPolynomial.Coordinate} {joinFloor : Nat}

open Purelib.Data.Rat.Fraction.Compatibility
open Purelib.Data.Gaussian.Basic.Canonical
open CommonChartReadings.BasisCommonChartRequests.Plans (Readings)

/-- Every retained common-interval segment has bounded endpoint roots and positive signed root orientation.

The predicate follows the actual acquired interval paths in their original order. -/
@[expose] def Orientation : {intervals : List
  (CommonCover.BasisCommonInterval cover covers)} →
    (requests : CommonChartSchedule.BasisCommonChartRequests regular depth
      target sourceTarget floor sourceFloor intervals) →
    (plans : CommonChartSchedule.BasisCommonChartRequests.Plans capSample
      polynomials minimum requests) →
      Readings anchorBank
      bank stage requests plans → Prop
  | _, .nil, _, _ => True
  | _, .cons _ tail, plans, readings =>
      (∀ segment ∈
        (IntervalChartPath.BasisIntervalChartRequest.Plan.Evaluation.path
        readings.1.evaluated).segments,
        Gaussian.Norm.Basic.normSq segment.last.root.coordinate ≤ 2 ∧ Gaussian.Norm.Basic.normSq
          segment.first.root.coordinate ≤ 2 ∧
        0 < Energy.AffineTriangle.crossEnergy segment.last.root.coordinate segment.first.root.coordinate) ∧
      CommonChartOrientation.Orientation tail plans.2
        readings.2

/-- The original common reading geometry and paid angular requests certify all interval root bounds and signed
orientations.

The same acquired roots are used, with the odd-degree branch condition, positive parent orientation and common tolerance
at most one. -/
theorem orientation (branch : HyperellipticReciprocal.originOrder curve = 1)
    (oriented : 0 < Energy.AffineTriangle.crossEnergy (parent.edge.point 0) (parent.edge.point 1))
    (small : target ≤ 1) :
    {intervals : List (CommonCover.BasisCommonInterval cover covers)} →
    (requests : CommonChartSchedule.BasisCommonChartRequests regular depth
      target sourceTarget floor sourceFloor intervals) →
    (plans : CommonChartSchedule.BasisCommonChartRequests.Plans capSample
      polynomials minimum requests) →
    (readings : Readings
      anchorBank bank stage requests plans) → CommonChartGeometry.Geometry
      requests plans readings →
    (angular : CommonAngularRequests.BasisCommonAngularRequests regular depth
      intervals) → angular.Fits target →
    Orientation requests plans readings
  | _, .nil, _, _, _, .nil, _ => True.intro
  | _, .cons _ tail, plans, readings, certified, .cons head remaining, paid => by
      refine ⟨?_, CommonChartOrientation.orientation branch
        oriented small tail plans.2 readings.2 certified.2.2.2 remaining paid.2⟩
      intro segment member
      exact
        ⟨IntervalChartOrientation.BasisIntervalChartRequest.Plan.Evaluation.root_norm_upper
        branch small segment.last,

          IntervalChartOrientation.BasisIntervalChartRequest.Plan.Evaluation.root_norm_upper
          branch small segment.first,

          IntervalChartOrientation.BasisIntervalChartRequest.Plan.Evaluation.coordinate_area_positive
          readings.1.evaluated head branch oriented small paid.1 segment member
          ((certified.2.2.1 segment member).2.1)⟩

/-- Selecting the minimum of the two positive request tolerances supplies
both conclusions. Angular requests are made at the eventual spatial depth. -/
theorem geometry_and_orientation {intervals : List
  (CommonCover.BasisCommonInterval cover covers)} {spatialFloor : Nat}
    (coordinate : CommonCoordinateRequest.BasisCommonCoordinateRequest
      regular intervals spatialFloor)
    (angular : CommonAngularRequests.BasisCommonAngularRequests regular depth
      intervals)
    (branch : HyperellipticReciprocal.originOrder curve = 1)
    (oriented : 0 < Energy.AffineTriangle.crossEnergy (parent.edge.point 0) (parent.edge.point 1))
    (later : coordinate.depth ≤ depth) (smaller : target ≤ min coordinate.tolerance angular.tolerance)
    (requests : CommonChartSchedule.BasisCommonChartRequests regular depth
      target sourceTarget floor sourceFloor intervals)
    (plans : CommonChartSchedule.BasisCommonChartRequests.Plans capSample
      polynomials minimum requests) (readings :
      Readings anchorBank
      bank stage requests plans) :
    CommonChartGeometry.Geometry requests plans readings ∧
      Orientation requests plans readings := by
  have coordinateLe := smaller.trans (Data.Rat.Fraction.Order.Basic.min_le_left _ _)
  have angularLe := smaller.trans (Data.Rat.Fraction.Order.Basic.min_le_right _ _)
  have geometric := CommonChartGeometry.geometry_of_request coordinate branch
    later coordinateLe requests plans readings
  exact ⟨geometric, orientation branch oriented
    (coordinateLe.trans coordinate.small) requests plans readings
    geometric angular (angular.fits_of_le angularLe)⟩

end Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonChartOrientation

end
