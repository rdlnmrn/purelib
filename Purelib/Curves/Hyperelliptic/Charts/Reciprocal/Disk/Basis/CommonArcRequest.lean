module
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Approximation.Rational.Budget.Weighted
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic

import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonCover
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.SourceLocations
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.RegularBounds
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalExteriorCollar
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalInnerInverse
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalPaddedBasisBounds
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalPaddedInverse
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalCover
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalModels
import Purelib.Riemann.Branches.UniformPrimitiveSheetCompatibility
import Purelib.Riemann.Integration.PreparedSubdivisionModelCore
import Purelib.Riemann.Normalization.InverseRootPolynomial
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonCoordinateRequest
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonAngularRequests
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ChartBasisArcs
import Init.Prelude
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Order.Defs.PartialOrder
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ArcSamples
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.CoordinatePolynomial
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalCommonCover
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic

open Purelib.Data.Rat.Geometric.QuarterRadius

open Purelib.Data.Rat.Fraction.Order

open Purelib

open Purelib.Approximation.Rational

open Purelib.Approximation.Rational.Budget

open Purelib.Approximation.Rational.Geometric

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonAngularRequests

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonCoordinateRequest

open Purelib.Data.Rat

open Purelib.Riemann.Normalization

public section

/-! Prepay the common-interval arc errors before selecting polynomial readings.
The retained coordinate bank and angular requests share the final spatial depth. -/
namespace Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonArcRequest

open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Riemann.Normalization.InverseRootPolynomial (Coordinate)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.SourceLocations (BasisSourceCovers)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonCover (BasisCommonInterval BasisCommonCover)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ArcOwners (Join)
open Purelib.Riemann.Branches.UniformPrimitiveSheetCompatibility (PreparedPatch)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalCover (Cover)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalPaddedInverse (UniformBounds)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalPaddedBasisBounds (BasisBounds)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonCoordinateRequest (BasisCommonCoordinateBounds
  BasisCommonCoordinateRequest)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonAngularRequests (BasisCommonAngularRequests)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ChartBasisArcs (basisArcScale)

variable {genus count : Nat} {curve : HyperellipticCurve genus} {differential :
  Differential genus}
  {collar : ReciprocalExteriorCollar.Data curve} {cap :
    ReciprocalInnerInverse.Data curve collar}
  {parent : Riemann.Integration.PreparedSubdivisionModelCore.CenteredEdge curve differential}
  {patch : PreparedPatch parent} {data :
    UniformReciprocalModels.Data patch count}
  {cover : Cover data} {covers :
    BasisSourceCovers parent}
  {regular : RegularBounds.Data cap} {bounds :
    UniformBounds regular.padded}
  {depth floor sourceFloor : Nat} {target allowance : Coordinate}

open Purelib.Data.Rat.Fraction.Compatibility
open Purelib.Approximation.Rational.Geometric.Search (firstQuarterBelow firstQuarterBelow_ge firstQuarterBelow_accurate)

namespace BasisCommonCoordinateBounds

/-- The dyadic basis-arc error scale is monotone in the nonnegative coordinate slope. -/
private theorem arc_mono (basis : BasisBounds bounds)
    {first last : Coordinate} (nonnegative : 0 ≤ first) (less : first ≤ last) (depth : Nat) :
    quarterRadius (basisArcScale basis first) depth ≤ quarterRadius
      (basisArcScale basis last) depth := by
  have shifted := Arithmetic.add_le_add_direct less (le_refl (4 : Coordinate))
  have shiftedNonnegative : 0 ≤ first + 4 := by
    simpa only [-eq_self, -iff_self, _root_.zero_add] using Arithmetic.add_le_add_direct nonnegative (by
      decide : (0 : Coordinate) ≤ 4)
  have square := Arithmetic.pow_le_pow_direct shiftedNonnegative shifted 2
  have scale := Arithmetic.mul_le_mul_of_nonneg_left_direct square
    (Arithmetic.mul_nonneg_direct (by decide +kernel : (0 : Coordinate) ≤ 64)
      (Arithmetic.sq_nonneg_direct basis.coefficient))
  rw [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]
  exact Arithmetic.mul_le_mul_of_nonneg_right_direct scale (Arithmetic.pow_nonneg_direct
    (by decide : (0 : Coordinate) ≤ 1 / 4) depth)

/-- Every retained interval's coordinate-slope arc estimate fits the squared allowance at the shared depth. -/
@[expose] def ArcPaid (basis : BasisBounds bounds) (depth : Nat) (allowance :
  Coordinate) :
    {intervals : List (BasisCommonInterval cover covers)} →
      BasisCommonCoordinateBounds regular intervals → Prop
  | _, .nil => True
  | _, .cons head tail => quarterRadius (basisArcScale basis head.slope) depth ≤ (4 *
    allowance) ^ 2 ∧
      ArcPaid
        basis depth allowance tail

/-- A bound using the retained maximum coordinate slope pays every interval's arc estimate. -/
theorem arcPaid_of_uniform (basis : BasisBounds bounds)
    (depth : Nat) (allowance : Coordinate) {intervals : List (BasisCommonInterval
      cover covers)}
    (coordinates : BasisCommonCoordinateBounds regular intervals)
    (paid : quarterRadius (basisArcScale basis coordinates.maximum) depth ≤ (4 *
      allowance) ^ 2) :
    ArcPaid basis depth
      allowance coordinates := by
  induction coordinates with
  | nil => exact True.intro
  | cons head tail ih =>
      have headBound :=
        arc_mono basis
        head.slope_nonnegative (Basic.le_max_left head.slope tail.maximum) depth
      have tailBound :=
        arc_mono basis
        (BasisCommonCoordinateBounds.nonnegative tail) (Basic.le_max_right head.slope
        tail.maximum) depth
      exact ⟨headBound.trans paid, ih (tailBound.trans paid)⟩

end BasisCommonCoordinateBounds

set_option genInjectivity false in
/-- Allowance-allocation and common arc-depth laws for `BasisCommonArcRequest`. -/
structure BasisCommonArcLaws {coverFloor spatialFloor : Nat}
    (common : BasisCommonCover cover covers coverFloor)
    (basis : BasisBounds bounds)
    (coordinate : BasisCommonCoordinateRequest regular common.intervals spatialFloor)
    (parentAllowance allowance : Coordinate) (depth : Nat) : Prop where
  /-- The per-interval allowance is the weighted share of the parent allowance. -/
  allowance_eq : allowance = Weighted.allowance parentAllowance (common.intervals.length : Coordinate)
  /-- The retained per-interval arc allowance is strictly positive. -/
  positive : 0 < allowance
  /-- The complete retained interval allowance fits the parent allowance. -/
  sum_paid : (common.intervals.length : Coordinate) * allowance ≤ parentAllowance
  /-- The depth is the deterministic first-quarter search paying the maximum retained basis-arc scale. -/
  depth_eq :
    depth = firstQuarterBelow (basisArcScale basis coordinate.bounds.maximum) coordinate.depth ((4 * allowance) ^ 2)
  /-- The final depth refines the already paid coordinate depth. -/
  coordinate_le : coordinate.depth ≤ depth
  /-- Every retained coordinate slope satisfies the arc bound at the final depth. -/
  arc_paid : BasisCommonCoordinateBounds.ArcPaid basis depth allowance coordinate.bounds

set_option genInjectivity false in
/-- Common root-reading tolerance laws for `BasisCommonArcRequest`. -/
structure BasisCommonArcToleranceLaws {coverFloor spatialFloor : Nat}
    (common : BasisCommonCover cover covers coverFloor)
    (coordinate : BasisCommonCoordinateRequest regular common.intervals spatialFloor)
    (depth : Nat) (angular : BasisCommonAngularRequests regular depth common.intervals)
    (tolerance : Coordinate) : Prop where
  /-- The tolerance is the minimum of the retained coordinate, angular and dyadic mesh tolerances. -/
  tolerance_eq : tolerance = min coordinate.tolerance (min angular.tolerance (quarterRadius 1 depth))
  /-- The common root-reading tolerance is strictly positive. -/
  tolerance_positive : 0 < tolerance
  /-- The common tolerance fits the retained coordinate request. -/
  coordinate_tolerance : tolerance ≤ coordinate.tolerance
  /-- The common tolerance fits the retained angular requests. -/
  angular_tolerance : tolerance ≤ angular.tolerance
  /-- The common tolerance fits the unit dyadic mesh bound. -/
  mesh : tolerance ≤ quarterRadius 1 depth

set_option genInjectivity false in
/-- A shared arc request paying all common intervals before polynomial acquisition.

The coordinate bank and angular requests retain the final spatial depth and a common positive reading tolerance. -/
structure BasisCommonArcRequest {coverFloor spatialFloor : Nat}
    (common : BasisCommonCover cover covers coverFloor)
    (basis : BasisBounds bounds)
    (coordinate : BasisCommonCoordinateRequest regular common.intervals spatialFloor)
    (parentAllowance : Coordinate) where
  /-- The shared linear arc allowance per retained common interval. -/
  allowance : Coordinate
  /-- The selected common arc refinement depth. -/
  depth : Nat
  /-- The retained angular requests on the same interval list and final depth. -/
  angular : BasisCommonAngularRequests regular depth common.intervals
  /-- The common root-reading tolerance for coordinate, angular and mesh constraints. -/
  tolerance : Coordinate
  /-- The allowance-allocation and common arc-depth laws. -/
  arcLaws : BasisCommonArcLaws common basis coordinate parentAllowance allowance depth
  /-- The common root-reading tolerance laws. -/
  toleranceLaws : BasisCommonArcToleranceLaws common coordinate depth angular tolerance

constructive_injectivity BasisCommonArcRequest

namespace BasisCommonArcRequest

/-- The per-interval allowance is the weighted share of the parent allowance. -/
theorem allowance_eq {coverFloor spatialFloor : Nat}
    {common : BasisCommonCover cover covers coverFloor} {basis : BasisBounds bounds}
    {coordinate : BasisCommonCoordinateRequest regular common.intervals spatialFloor}
    {parentAllowance : Coordinate}
    (request : BasisCommonArcRequest common basis coordinate parentAllowance) :
    request.allowance = Weighted.allowance parentAllowance (common.intervals.length : Coordinate) :=
  request.arcLaws.allowance_eq

/-- The retained per-interval arc allowance is strictly positive. -/
theorem positive {coverFloor spatialFloor : Nat}
    {common : BasisCommonCover cover covers coverFloor} {basis : BasisBounds bounds}
    {coordinate : BasisCommonCoordinateRequest regular common.intervals spatialFloor}
    {parentAllowance : Coordinate}
    (request : BasisCommonArcRequest common basis coordinate parentAllowance) :
    0 < request.allowance :=
  request.arcLaws.positive

/-- The complete retained interval allowance fits the parent allowance. -/
theorem sum_paid {coverFloor spatialFloor : Nat}
    {common : BasisCommonCover cover covers coverFloor} {basis : BasisBounds bounds}
    {coordinate : BasisCommonCoordinateRequest regular common.intervals spatialFloor}
    {parentAllowance : Coordinate}
    (request : BasisCommonArcRequest common basis coordinate parentAllowance) :
    (common.intervals.length : Coordinate) * request.allowance ≤ parentAllowance :=
  request.arcLaws.sum_paid

/-- The depth is the deterministic first-quarter search paying the maximum retained basis-arc scale. -/
theorem depth_eq {coverFloor spatialFloor : Nat}
    {common : BasisCommonCover cover covers coverFloor} {basis : BasisBounds bounds}
    {coordinate : BasisCommonCoordinateRequest regular common.intervals spatialFloor}
    {parentAllowance : Coordinate}
    (request : BasisCommonArcRequest common basis coordinate parentAllowance) :
    request.depth =
      firstQuarterBelow (basisArcScale basis coordinate.bounds.maximum) coordinate.depth
        ((4 * request.allowance) ^ 2) :=
  request.arcLaws.depth_eq

/-- The final depth refines the already paid coordinate depth. -/
theorem coordinate_le {coverFloor spatialFloor : Nat}
    {common : BasisCommonCover cover covers coverFloor} {basis : BasisBounds bounds}
    {coordinate : BasisCommonCoordinateRequest regular common.intervals spatialFloor}
    {parentAllowance : Coordinate}
    (request : BasisCommonArcRequest common basis coordinate parentAllowance) :
    coordinate.depth ≤ request.depth :=
  request.arcLaws.coordinate_le

/-- Every retained coordinate slope satisfies the arc bound at the final depth. -/
theorem arc_paid {coverFloor spatialFloor : Nat}
    {common : BasisCommonCover cover covers coverFloor} {basis : BasisBounds bounds}
    {coordinate : BasisCommonCoordinateRequest regular common.intervals spatialFloor}
    {parentAllowance : Coordinate}
    (request : BasisCommonArcRequest common basis coordinate parentAllowance) :
    BasisCommonCoordinateBounds.ArcPaid basis request.depth request.allowance coordinate.bounds :=
  request.arcLaws.arc_paid

/-- The tolerance is the minimum of the retained coordinate, angular and dyadic mesh tolerances. -/
theorem tolerance_eq {coverFloor spatialFloor : Nat}
    {common : BasisCommonCover cover covers coverFloor} {basis : BasisBounds bounds}
    {coordinate : BasisCommonCoordinateRequest regular common.intervals spatialFloor}
    {parentAllowance : Coordinate}
    (request : BasisCommonArcRequest common basis coordinate parentAllowance) :
    request.tolerance =
      min coordinate.tolerance (min request.angular.tolerance (quarterRadius 1 request.depth)) :=
  request.toleranceLaws.tolerance_eq

/-- The common root-reading tolerance is strictly positive. -/
theorem tolerance_positive {coverFloor spatialFloor : Nat}
    {common : BasisCommonCover cover covers coverFloor} {basis : BasisBounds bounds}
    {coordinate : BasisCommonCoordinateRequest regular common.intervals spatialFloor}
    {parentAllowance : Coordinate}
    (request : BasisCommonArcRequest common basis coordinate parentAllowance) :
    0 < request.tolerance :=
  request.toleranceLaws.tolerance_positive

/-- The common tolerance fits the retained coordinate request. -/
theorem coordinate_tolerance {coverFloor spatialFloor : Nat}
    {common : BasisCommonCover cover covers coverFloor} {basis : BasisBounds bounds}
    {coordinate : BasisCommonCoordinateRequest regular common.intervals spatialFloor}
    {parentAllowance : Coordinate}
    (request : BasisCommonArcRequest common basis coordinate parentAllowance) :
    request.tolerance ≤ coordinate.tolerance :=
  request.toleranceLaws.coordinate_tolerance

/-- The common tolerance fits the retained angular requests. -/
theorem angular_tolerance {coverFloor spatialFloor : Nat}
    {common : BasisCommonCover cover covers coverFloor} {basis : BasisBounds bounds}
    {coordinate : BasisCommonCoordinateRequest regular common.intervals spatialFloor}
    {parentAllowance : Coordinate}
    (request : BasisCommonArcRequest common basis coordinate parentAllowance) :
    request.tolerance ≤ request.angular.tolerance :=
  request.toleranceLaws.angular_tolerance

/-- The common tolerance fits the unit dyadic mesh bound. -/
theorem mesh {coverFloor spatialFloor : Nat}
    {common : BasisCommonCover cover covers coverFloor} {basis : BasisBounds bounds}
    {coordinate : BasisCommonCoordinateRequest regular common.intervals spatialFloor}
    {parentAllowance : Coordinate}
    (request : BasisCommonArcRequest common basis coordinate parentAllowance) :
    request.tolerance ≤ quarterRadius 1 request.depth :=
  request.toleranceLaws.mesh

/-- Allocate each interval's arc allowance, refine the common depth and retain a tolerance paying coordinate, angular
and mesh constraints. -/
@[expose] def build {coverFloor spatialFloor : Nat}
    (common : BasisCommonCover cover covers coverFloor)
    (basis : BasisBounds bounds)
    (coordinate : BasisCommonCoordinateRequest regular common.intervals spatialFloor)
    (parentAllowance : Coordinate) (positive : 0 < parentAllowance) :
    BasisCommonArcRequest common basis coordinate
      parentAllowance := by
  let allowance := Weighted.allowance parentAllowance (common.intervals.length : Coordinate)
  have countNonnegative : (0 : Coordinate) ≤ common.intervals.length :=
    Fraction.Cast.Order.natCast_le_direct (Nat.zero_le _)
  have allowancePositive : 0 < allowance := Weighted.allowance_positive positive countNonnegative
  have budgetPositive : 0 < (4 * allowance) ^ 2 := Arithmetic.pow_pos_direct
    (Arithmetic.mul_pos_direct (by decide) allowancePositive) 2
  have scaleNonnegative : 0 ≤ basisArcScale basis coordinate.bounds.maximum :=
    Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct (by decide +kernel)
      (Arithmetic.sq_nonneg_direct _)) (Arithmetic.sq_nonneg_direct _)
  let depth := firstQuarterBelow (basisArcScale basis coordinate.bounds.maximum) coordinate.depth
    ((4 * allowance) ^ 2)
  have paid := (firstQuarterBelow_accurate _ scaleNonnegative coordinate.depth _ budgetPositive).le
  let angular := BasisCommonAngularRequests.ofCommon common regular depth
  let tolerance := min coordinate.tolerance (min angular.tolerance (quarterRadius 1 depth))
  have meshPositive : 0 < quarterRadius 1 depth := quarterRadius_pos (by decide) depth
  exact ⟨allowance, depth, angular, tolerance,
    ⟨rfl, allowancePositive, Weighted.mul_allowance_le positive.le countNonnegative,
      rfl, firstQuarterBelow_ge _ _ _,
      BasisCommonCoordinateBounds.arcPaid_of_uniform basis depth allowance coordinate.bounds paid⟩,
    ⟨rfl, Basic.lt_min coordinate.positive (Basic.lt_min angular.positive meshPositive),
      Basic.min_le_left _ _, (Basic.min_le_right _ _).trans (Basic.min_le_left _ _),
      (Basic.min_le_right _ _).trans (Basic.min_le_right _ _)⟩⟩

end BasisCommonArcRequest
end Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonArcRequest
