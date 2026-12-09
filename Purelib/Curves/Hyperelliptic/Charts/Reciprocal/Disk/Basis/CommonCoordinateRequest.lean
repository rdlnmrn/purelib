module
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field

import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ArcSamples
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonCover
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.SourceLocations
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.CoordinatePolynomial
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.RegularBounds
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalExteriorCollar
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalInnerInverse
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalPaddedInverse -- shake: keep
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalCover
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalModels
import Purelib.Riemann.Branches.UniformPrimitiveSheetCompatibility
import Purelib.Riemann.Integration.PreparedSubdivisionModelCore
import Purelib.Riemann.Normalization.InverseRootPolynomial
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalPaddedRootGeometry
import Init.Prelude
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Order.Defs.PartialOrder
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalCommonCover
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Tactic.Ring

public section

/-! Choose a shared spatial depth and root-reading tolerance from the retained
common-cell coordinate bounds before polynomial acquisition. -/
namespace Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonCoordinateRequest

open Purelib
open Purelib.Approximation.Rational
open Purelib.Approximation.Rational.Geometric
open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.CoordinatePolynomial
open Purelib.Data.Rat
open Purelib.Riemann.Normalization

open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Riemann.Normalization.InverseRootPolynomial (Coordinate)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.SourceLocations (BasisSourceCovers)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonCover (BasisCommonInterval)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ArcOwners (Join)
open Purelib.Riemann.Branches.UniformPrimitiveSheetCompatibility (PreparedPatch)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalCover (Cover)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.CoordinatePolynomial (CoordinateBounds)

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
    ReciprocalPaddedInverse.UniformBounds regular.padded}
  {depth floor sourceFloor : Nat} {target allowance : Coordinate}

open Purelib.Data.Rat.Fraction.Compatibility
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.Approximation.Rational.Geometric.Search (firstQuarterBelow firstQuarterBelow_ge firstQuarterBelow_accurate)

set_option genInjectivity false in
/-- The ordered coordinate-slope bounds for every retained common interval. -/
inductive BasisCommonCoordinateBounds (regular : RegularBounds.Data cap) :
    List (BasisCommonInterval cover covers) → Type 1
  /-- The empty coordinate-bound bank. -/ | nil :
    CommonCoordinateRequest.BasisCommonCoordinateBounds
    regular []
  /-- Retain the first interval's actual coordinate bounds and the bounds for its remaining intervals. -/ | cons
    {interval : BasisCommonInterval cover covers} {remaining : List (BasisCommonInterval cover
    covers)}
      (head : CoordinateBounds (ArcSamples.Data.build regular interval.anchor.cell))
      (tail :
        CommonCoordinateRequest.BasisCommonCoordinateBounds
        regular remaining) :
        CommonCoordinateRequest.BasisCommonCoordinateBounds
        regular (interval :: remaining)

constructive_injectivity BasisCommonCoordinateBounds

namespace BasisCommonCoordinateBounds

/-- Build the coordinate-slope bounds on each retained interval in order.

Each bound retains the arc sample at the original interval anchor, and recursion preserves the remaining interval bank.
-/
@[expose] def build (regular : RegularBounds.Data cap) :
    (intervals : List (BasisCommonInterval cover covers)) →
      BasisCommonCoordinateBounds regular
      intervals
  | [] => .nil
  | interval :: remaining => .cons
      (CoordinateBounds.build (ArcSamples.Data.build regular interval.anchor.cell))

        (build
        regular remaining)

/-- The maximum retained coordinate slope, or zero for an empty bank.

The recursive maximum reads the original bound at each retained interval and keeps the bank order unchanged. -/
@[expose] def maximum : {intervals : List (BasisCommonInterval cover covers)} →
  BasisCommonCoordinateBounds regular
  intervals → Coordinate
  | _, .nil => 0
  | _, .cons head tail => max head.slope tail.maximum

/-- The maximum retained coordinate slope is nonnegative. -/
theorem nonnegative : {intervals : List (BasisCommonInterval cover covers)} →
    (bounds : BasisCommonCoordinateBounds
      regular intervals) → 0 ≤ bounds.maximum
  | _, .nil => le_rfl
  | _, .cons head _ => head.slope_nonnegative.trans (Fraction.Order.Basic.le_max_left _ _)

end BasisCommonCoordinateBounds

set_option genInjectivity false in
/-- Specification equalities and coordinate-clearance bounds for a common coordinate request. -/
structure BasisCommonCoordinateRequestLaws (regular : RegularBounds.Data cap)
    (intervals : List (BasisCommonInterval cover covers)) (minimum : Nat)
    (bounds : BasisCommonCoordinateBounds regular intervals)
    (depth : Nat) (tolerance : Coordinate) : Prop where
  /-- The shared depth is the deterministic first-quarter search for the retained maximum slope and clearance target. -/
  depth_eq : depth = firstQuarterBelow (2 * bounds.maximum) minimum ((collar.coordinateBound / 20) / 2)
  /-- The selected depth respects the requested minimum. -/
  minimum_le : minimum ≤ depth
  /-- The tolerance is the minimum of the unit, padded-square and two collar allowances. -/
  tolerance_eq :
    tolerance = min 1 (min regular.padded.squareTolerance
      (min (collar.coordinateBound / 4) (((collar.coordinateBound / 20) / 2) / 8)))
  /-- The shared reading tolerance is strictly positive. -/
  positive : 0 < tolerance
  /-- The shared reading tolerance is at most one. -/
  small : tolerance ≤ 1
  /-- The tolerance fits the retained padded square allowance. -/
  padded : tolerance ≤ regular.padded.squareTolerance
  /-- The tolerance fits one quarter of the collar coordinate bound. -/
  clearance : tolerance ≤ collar.coordinateBound / 4
  /-- The combined spatial and reading error fits one twentieth of the collar coordinate bound. -/
  paid : 2 * (quarterRadius bounds.maximum depth + 4 * tolerance) ≤ collar.coordinateBound / 20

set_option genInjectivity false in
/-- A common spatial depth and reading tolerance paying coordinate clearance on every retained interval.

The depth respects the supplied floor, and the tolerance fits the padded square, unit and collar constraints before
polynomial acquisition. -/
structure BasisCommonCoordinateRequest (regular : RegularBounds.Data cap)
    (intervals : List (BasisCommonInterval cover covers)) (minimum : Nat) where
  /-- The retained coordinate-bound bank on the actual common intervals. -/
  bounds : BasisCommonCoordinateBounds regular intervals
  /-- The selected shared spatial depth. -/
  depth : Nat
  /-- The shared positive root-reading tolerance. -/
  tolerance : Coordinate
  /-- Specification equalities and coordinate-clearance bounds for the request. -/
  laws : BasisCommonCoordinateRequestLaws regular intervals minimum bounds depth tolerance

constructive_injectivity BasisCommonCoordinateRequest

namespace BasisCommonCoordinateRequest

/-- The shared depth is the deterministic first-quarter search for the retained maximum slope and clearance target. -/
theorem depth_eq {intervals : List (BasisCommonInterval cover covers)} {minimum : Nat}
    (request : BasisCommonCoordinateRequest regular intervals minimum) :
    request.depth =
      firstQuarterBelow (2 * request.bounds.maximum) minimum ((collar.coordinateBound / 20) / 2) :=
  request.laws.depth_eq

/-- The selected depth respects the requested minimum. -/
theorem minimum_le {intervals : List (BasisCommonInterval cover covers)} {minimum : Nat}
    (request : BasisCommonCoordinateRequest regular intervals minimum) :
    minimum ≤ request.depth :=
  request.laws.minimum_le

/-- The tolerance is the minimum of the unit, padded-square and two collar allowances. -/
theorem tolerance_eq {intervals : List (BasisCommonInterval cover covers)} {minimum : Nat}
    (request : BasisCommonCoordinateRequest regular intervals minimum) :
    request.tolerance = min 1 (min regular.padded.squareTolerance
      (min (collar.coordinateBound / 4) (((collar.coordinateBound / 20) / 2) / 8))) :=
  request.laws.tolerance_eq

/-- The shared reading tolerance is strictly positive. -/
theorem positive {intervals : List (BasisCommonInterval cover covers)} {minimum : Nat}
    (request : BasisCommonCoordinateRequest regular intervals minimum) :
    0 < request.tolerance :=
  request.laws.positive

/-- The shared reading tolerance is at most one. -/
theorem small {intervals : List (BasisCommonInterval cover covers)} {minimum : Nat}
    (request : BasisCommonCoordinateRequest regular intervals minimum) :
    request.tolerance ≤ 1 :=
  request.laws.small

/-- The tolerance fits the retained padded square allowance. -/
theorem padded {intervals : List (BasisCommonInterval cover covers)} {minimum : Nat}
    (request : BasisCommonCoordinateRequest regular intervals minimum) :
    request.tolerance ≤ regular.padded.squareTolerance :=
  request.laws.padded

/-- The tolerance fits one quarter of the collar coordinate bound. -/
theorem clearance {intervals : List (BasisCommonInterval cover covers)} {minimum : Nat}
    (request : BasisCommonCoordinateRequest regular intervals minimum) :
    request.tolerance ≤ collar.coordinateBound / 4 :=
  request.laws.clearance

/-- The combined spatial and reading error fits one twentieth of the collar coordinate bound. -/
theorem paid {intervals : List (BasisCommonInterval cover covers)} {minimum : Nat}
    (request : BasisCommonCoordinateRequest regular intervals minimum) :
    2 * (quarterRadius request.bounds.maximum request.depth + 4 * request.tolerance) ≤
      collar.coordinateBound / 20 :=
  request.laws.paid

/-- Search for a shared spatial depth and choose a positive reading tolerance paying all retained coordinate
constraints.

The original first-quarter search respects the supplied floor, and the displayed minimum pays the padded-square and
collar allowances. -/
@[expose] def build (regular : RegularBounds.Data cap)
    (intervals : List (BasisCommonInterval cover covers)) (minimum : Nat) :
    BasisCommonCoordinateRequest regular
      intervals minimum := by
  let bounds :=
    BasisCommonCoordinateBounds.build regular
    intervals
  let half := (collar.coordinateBound / 20) / 2
  have halfPositive : 0 < half := Fraction.Order.Field.div_pos_direct
    (Fraction.Order.Field.div_pos_direct collar.coordinateBound_positive (by decide +kernel)) (by decide)
  let depth := firstQuarterBelow (2 * bounds.maximum) minimum half
  let tolerance := min 1 (min regular.padded.squareTolerance (min (collar.coordinateBound / 4) (half / 8)))
  have positive : 0 < tolerance := Fraction.Order.Basic.lt_min (by decide) (Fraction.Order.Basic.lt_min
    regular.padded.squareTolerance_positive
    (Fraction.Order.Basic.lt_min (Fraction.Order.Field.div_pos_direct collar.coordinateBound_positive (by decide))
      (Fraction.Order.Field.div_pos_direct halfPositive (by decide +kernel))))
  have toleranceLe : tolerance ≤ half / 8 :=
    (Fraction.Order.Basic.min_le_right _ _).trans ((Fraction.Order.Basic.min_le_right _ _).trans
      (Fraction.Order.Basic.min_le_right _ _))
  have numerical : 8 * tolerance ≤ half := by
    have bound := (Fraction.Order.Field.le_div_iff_pos (by
        decide +kernel : (0 : Coordinate) < 8)).mp toleranceLe
    exact (show 8 * tolerance = tolerance * 8 by ring1).trans_le bound
  have spatial := firstQuarterBelow_accurate (2 * bounds.maximum)
    (Fraction.Order.Arithmetic.mul_nonneg_direct (by decide) bounds.nonnegative) minimum half halfPositive
  have spatialEq : quarterRadius (2 * bounds.maximum) depth = 2 * quarterRadius
    bounds.maximum depth := by
    simp only [quarterRadius, Fraction.Field.div_eq_mul_inv_direct]; ring1
  change quarterRadius (2 * bounds.maximum) depth < half at spatial
  rw [spatialEq] at spatial
  have paid :
      2 * (quarterRadius bounds.maximum depth + 4 * tolerance) ≤ collar.coordinateBound / 20 := by
    have halves : half + half = collar.coordinateBound / 20 := by
      change ((collar.coordinateBound / 20) / 2) + ((collar.coordinateBound / 20) / 2) = _
      exact (show _ = ((collar.coordinateBound / 20) / 2) * 2 by ring1).trans
        (Fraction.Field.div_mul_cancel_of_ne _ _ (by decide))
    exact (show 2 * (quarterRadius bounds.maximum depth + 4 * tolerance) =
      2 * quarterRadius bounds.maximum depth + 8 * tolerance by ring1).trans_le
      ((Fraction.Order.Arithmetic.add_le_add_direct spatial.le numerical).trans_eq halves)
  exact
    { bounds
      depth
      tolerance
      laws := by
        exact
          { depth_eq := rfl
            minimum_le := firstQuarterBelow_ge _ _ _
            tolerance_eq := rfl
            positive
            small := Fraction.Order.Basic.min_le_left _ _
            padded := (Fraction.Order.Basic.min_le_right _ _).trans (Fraction.Order.Basic.min_le_left _ _)
            clearance := (Fraction.Order.Basic.min_le_right _ _).trans
              ((Fraction.Order.Basic.min_le_right _ _).trans (Fraction.Order.Basic.min_le_left _ _))
            paid } }

/-- Additional spatial refinement and a smaller angular tolerance preserve the already selected coordinate clearance. -/
theorem paid_later {intervals : List (BasisCommonInterval cover covers)} {minimum laterDepth : Nat}
    (request : BasisCommonCoordinateRequest
      regular intervals minimum) {tolerance : Coordinate}
    (later : request.depth ≤ laterDepth) (smaller : tolerance ≤ request.tolerance) :
    2 * (quarterRadius request.bounds.maximum laterDepth + 4 * tolerance) ≤ collar.coordinateBound / 20
      :=
  (Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Fraction.Order.Arithmetic.add_le_add_direct (quarterRadius_antitone request.bounds.nonnegative later)
      (Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_left_direct smaller (by
          decide : (0 : Coordinate) ≤ 4)))
    (by decide : (0 : Coordinate) ≤ 2)).trans request.paid

end BasisCommonCoordinateRequest
end Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonCoordinateRequest
