module

public import Purelib.Curves.Legendre.Paths.SafePath.Connection.Refinement
public import Purelib.Curves.Legendre.Paths.SafePath.Connection.Context
-- The append law below reads the same structural coarse amplification.
public import Purelib.Data.Rat.AccuracyRequest
public import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Algebra.NatCast
import Purelib.Algebra.Recurrence.Affine.Constant
import Purelib.Calculus.Linear.Euler.Intervals
import Purelib.Calculus.Linear.Euler.Schedule
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Vector.Basic
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib.Data.Rat (AccuracyRequest)
/-! # Strict comparison of independently refined original safe paths -/

public section

namespace Purelib.Curves.Legendre.Paths.SafePath

open Purelib.Algebra
open Purelib.Algebra.Recurrence
open Purelib.Approximation.Rational
open Purelib.Calculus.Linear
open Purelib.Curves.Legendre.Paths.AxisSegment
open Purelib.Curves.Legendre.Paths.SafePath.ConnectionPreparation (refinementCharge refinementCharge_nonnegative)
open Purelib.Data renaming Vector → Vec
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Data.Vector (zipWith)
open Purelib.LinearAlgebra.Gaussian

/-- The original axis growth computed from the same coarse selector as its ordinary Euler cache. -/
private def coarseGrowth (count : Nat) : Rational :=
  Affine.iterate (fun _ => 2) (fun _ => 0) 1 count

/-- The original coarse-count growth is nonnegative. -/
private theorem coarseGrowth_nonnegative (count : Nat) : 0 ≤ coarseGrowth count :=
  Affine.iterate_nonnegative _ _ _ _ (by decide +kernel) (fun _ _ => by decide +kernel) (fun _ _ => by decide +kernel)

/-- Compute the existing ordered path refinement charge before preparing either Euler trace.

Each step reads the original coarse selector and passes the propagated
quadrance bound and the existing single-axis refinement charge to the
original tail. An empty path preserves its supplied incoming charge.
-/
def connectionRefinementScale : {start finish : Canonical} → SafePath start finish → Rational → Rational → Rational
  | _, _, .nil _, _, charge => charge
  | _, _, .cons _ safe rest, bound, charge =>
    let coarse := Euler.intervalCount 2 safe.connectionCoefficientCeiling safe.connectionCoefficientCeiling_nonnegative
    let growth := coarseGrowth coarse
    let nextBound := growth * bound
    rest.connectionRefinementScale nextBound
      (refinementCharge coarse growth safe.connectionRefinementDefectFactor nextBound charge)

/-- The empty path reads exactly the supplied incoming charge. -/
theorem connectionRefinementScale_nil (point : Canonical) (bound charge : Rational) :
    (SafePath.nil point).connectionRefinementScale bound charge = charge := (rfl)

/-- A nonempty path propagates the same original first-axis bound and charge to its tail. -/
theorem connectionRefinementScale_cons {start middle last : Canonical} {segment : AxisSegment start middle}
    (safe : AxisSegment.Safe segment) (remaining : SafePath middle last) (bound charge : Rational) :
    let coarse := Euler.intervalCount 2 safe.connectionCoefficientCeiling safe.connectionCoefficientCeiling_nonnegative
    let growth := Affine.iterate (fun _ => 2) (fun _ => 0) 1 coarse
    let nextBound := growth * bound
    (SafePath.cons segment safe remaining).connectionRefinementScale bound charge =
      remaining.connectionRefinementScale nextBound
        (refinementCharge coarse growth safe.connectionRefinementDefectFactor nextBound charge) := (rfl)

/-- The original path charge composes at the same exact concatenation seam as Euler execution. -/
theorem connectionRefinementScale_append {start junction finish : Canonical} (prefixPath : SafePath start junction)
    (suffix : SafePath junction finish) (bound charge : Rational) :
    (prefixPath.append suffix).connectionRefinementScale bound charge =
      suffix.connectionRefinementScale (prefixPath.connectionAmplification * bound)
        (prefixPath.connectionRefinementScale bound charge) := by
  induction prefixPath generalizing bound charge with
  | nil _ =>
    change suffix.connectionRefinementScale bound charge = suffix.connectionRefinementScale (1 * bound) charge
    rw [Field.one_mul]
  | cons _ safe remaining prior =>
    let coarse := Euler.intervalCount 2 safe.connectionCoefficientCeiling safe.connectionCoefficientCeiling_nonnegative
    let growth := coarseGrowth coarse
    let nextBound := growth * bound
    let nextCharge := refinementCharge coarse growth safe.connectionRefinementDefectFactor nextBound charge
    exact (prior suffix nextBound nextCharge).trans
      (congrArg (fun b => suffix.connectionRefinementScale b (remaining.connectionRefinementScale nextBound nextCharge))
        (Field.mul_assoc remaining.connectionAmplification growth bound).symm)

/-- One retained axis has exactly its original coarse charged update. -/
theorem connectionRefinementScale_single {start finish : Canonical} {segment : AxisSegment start finish}
    (safe : AxisSegment.Safe segment) (bound charge : Rational) :
    let coarse := Euler.intervalCount 2 safe.connectionCoefficientCeiling safe.connectionCoefficientCeiling_nonnegative
    let growth := Affine.iterate (fun _ => 2) (fun _ => 0) 1 coarse
    (SafePath.cons segment safe (.nil finish)).connectionRefinementScale bound charge =
      refinementCharge coarse growth safe.connectionRefinementDefectFactor (growth * bound) charge := (rfl)

/-- Nonnegative incoming bounds give a nonnegative original path refinement charge. -/
theorem connectionRefinementScale_nonnegative {start finish : Canonical} (path : SafePath start finish)
    {bound charge : Rational} (boundNonnegative : 0 ≤ bound) (chargeNonnegative : 0 ≤ charge) :
    0 ≤ path.connectionRefinementScale bound charge := by
  induction path generalizing bound charge with
  | nil _ => exact chargeNonnegative
  | cons _ safe remaining prior =>
    let coarse := Euler.intervalCount 2 safe.connectionCoefficientCeiling safe.connectionCoefficientCeiling_nonnegative
    have growthNonnegative := coarseGrowth_nonnegative coarse
    have next := mul_nonneg_direct growthNonnegative boundNonnegative
    exact prior next (refinementCharge_nonnegative coarse growthNonnegative
      safe.connectionRefinementDefectFactor_nonnegative next chargeNonnegative)

/-- Enlarging the incoming quadrance bound and charge preserves the order of the original path scales. -/
theorem connectionRefinementScale_mono {start finish : Canonical} (path : SafePath start finish)
    {firstBound lastBound firstCharge lastCharge : Rational} (bound : firstBound ≤ lastBound)
    (charge : firstCharge ≤ lastCharge) :
    path.connectionRefinementScale firstBound firstCharge ≤ path.connectionRefinementScale lastBound lastCharge := by
  induction path generalizing firstBound lastBound firstCharge lastCharge with
  | nil _ => exact charge
  | cons _ safe remaining prior =>
    let coarse := Euler.intervalCount 2 safe.connectionCoefficientCeiling safe.connectionCoefficientCeiling_nonnegative
    let growth := coarseGrowth coarse
    let defect := safe.connectionRefinementDefectFactor
    have growthNonnegative : 0 ≤ growth := coarseGrowth_nonnegative coarse
    have movement := mul_le_mul_of_nonneg_left_direct bound growthNonnegative
    have factor := mul_le_mul_of_nonneg_left_direct movement safe.connectionRefinementDefectFactor_nonnegative
    have scaled : Euler.endpointScale coarse (defect * (growth * firstBound)) ≤
        Euler.endpointScale coarse (defect * (growth * lastBound)) :=
      mul_le_mul_of_nonneg_left_direct factor
        (mul_nonneg_direct (by decide +kernel) (Euler.doublingResponse_nonnegative coarse))
    have paid : refinementCharge coarse growth defect (growth * firstBound) firstCharge ≤
        refinementCharge coarse growth defect (growth * lastBound) lastCharge :=
      mul_le_mul_of_nonneg_left_direct
        (add_le_add_direct (mul_le_mul_of_nonneg_left_direct charge growthNonnegative) scaled) (by decide +kernel)
    exact prior movement paid

namespace ConnectionPreparation

/-- Every actual preparation reads the same refinement charge as the original pre-execution coarse selectors. -/
theorem refinementScale_eq_path {start finish : Canonical} {path : SafePath start finish}
    {refinement : Nat} {positive : 0 < refinement} {initial : Vec Canonical 2}
    (prepared : path.ConnectionPreparation refinement positive initial) (bound charge : Rational) :
    prepared.refinementScale bound charge = path.connectionRefinementScale bound charge := by
  induction path generalizing initial bound charge with
  | nil _ => exact refinementScale_nil prepared bound charge
  | cons _ safe remaining prior =>
    let read := fun count : Nat =>
      let growth := coarseGrowth count
      let nextBound := growth * bound
      remaining.connectionRefinementScale nextBound
        (refinementCharge count growth safe.connectionRefinementDefectFactor nextBound charge)
    exact (refinementScale_cons prepared bound charge).trans
      ((prior prepared.tail _ _).trans (congrArg read prepared.head.coarse_eq))

end ConnectionPreparation

/-- The original quarter-radius selection paying two later refinements of one path. -/
abbrev RefinementSelection {start finish : Canonical} (path : SafePath start finish)
    (bound : Rational) (request : AccuracyRequest) :=
  Geometric.Search.Selection (4 * path.connectionRefinementScale bound 0) 0 request.tolerance

/-- Choose one common refinement floor without executing an Euler trace.

The supplied bound may exceed the entering quadrance. The original
finite quarter-power search pays both later independently chosen grids,
using the same ordered path's original coarse selectors.
-/
def selectRefinement {start finish : Canonical} (path : SafePath start finish) (bound : Rational)
    (nonnegative : 0 ≤ bound) (request : AccuracyRequest) : RefinementSelection path bound request :=
  let scale := 4 * path.connectionRefinementScale bound 0
  let scaleNonnegative := mul_nonneg_direct (by decide +kernel : (0 : Rational) ≤ 4)
    (path.connectionRefinementScale_nonnegative nonnegative (Order.Basic.le_refl _))
  Geometric.Search.Selection.build scale scaleNonnegative 0 request.tolerance request.positive

namespace RefinementSelection

variable {start finish : Canonical} {path : SafePath start finish} {bound : Rational} {request : AccuracyRequest}

/-- The actual dyadic refinement floor is the power of four at the retained quarter-radius stage. -/
@[expose] def refinement (chosen : RefinementSelection path bound request) : Nat :=
  4 ^ chosen.stage

/-- The computed floor is the same power of two at twice the chosen stage. -/
theorem refinement_dyadic (chosen : RefinementSelection path bound request) :
    chosen.refinement = 2 ^ (2 * chosen.stage) :=
  (Nat.pow_mul 2 2 chosen.stage).symm

/-- The selected dyadic refinement is positive, including an empty path or zero starting vector. -/
theorem refinement_positive (chosen : RefinementSelection path bound request) : 0 < chosen.refinement :=
  Nat.pow_pos (by decide +kernel)

/-- The exact displayed scale at the selected positive floor strictly pays the original request. -/
theorem scale_lt (chosen : RefinementSelection path bound request) :
    4 * path.connectionRefinementScale bound 0 / (chosen.refinement : Rational) < request.tolerance := by
  have cast : (chosen.refinement : Rational) = (4 : Rational) ^ chosen.stage := NatCast.pow 4 chosen.stage
  rw [cast, ← quarterRadius, ← chosen.allowance_eq]
  exact chosen.accurate

/-- Two independently chosen later original preparations meet the strict request.

The original cache comparison permits any two positive grid refinements.
Each actual grid can independently exceed the selected floor.
-/
theorem value_difference_lt (chosen : RefinementSelection path bound request)
    {firstRefinement lastRefinement : Nat} {firstPositive : 0 < firstRefinement}
    {lastPositive : 0 < lastRefinement} {initial : Vec Canonical 2}
    (first : path.ConnectionPreparation firstRefinement firstPositive initial)
    (last : path.ConnectionPreparation lastRefinement lastPositive initial)
    (bounded : Norm.vector initial ≤ bound) (firstFloor : chosen.refinement ≤ firstRefinement)
    (lastFloor : chosen.refinement ≤ lastRefinement) :
    Norm.vector (zipWith (· - ·) first.value last.value) < request.tolerance := by
  let actual := path.connectionRefinementScale (Norm.vector initial) 0
  let upper := path.connectionRefinementScale bound 0
  let floor : Rational := chosen.refinement
  have floorPositive : 0 < floor := Cast.Order.natCast_pos_direct chosen.refinement_positive
  have actualNonnegative : 0 ≤ actual := path.connectionRefinementScale_nonnegative
    (Norm.vector_nonnegative initial) (Order.Basic.le_refl _)
  have actualLe : actual ≤ upper := path.connectionRefinementScale_mono bounded (Order.Basic.le_refl _)
  have scaleAtFloor : actual / floor ≤ upper / floor :=
    mul_le_mul_of_nonneg_right_direct actualLe (Order.Field.inv_pos_direct floorPositive).le
  have paid {refinement : Nat} (later : chosen.refinement ≤ refinement) :
      actual / (refinement : Rational) ≤ upper / floor :=
    (Order.Field.div_le_div_of_nonneg_left_direct actualNonnegative floorPositive
      (Cast.Order.natCast_le_direct later)).trans scaleAtFloor
  have compared := first.value_difference_le last
  rw [first.refinementScale_eq_path] at compared
  calc
    _ ≤ 2 * (actual / (firstRefinement : Rational) + actual / (lastRefinement : Rational)) := compared
    _ ≤ 2 * (upper / floor + upper / floor) :=
      mul_le_mul_of_nonneg_left_direct (add_le_add_direct (paid firstFloor) (paid lastFloor)) (by decide +kernel)
    _ = 4 * upper / floor := by simp only [Field.div_eq_mul_inv_direct]; ring1
    _ < _ := chosen.scale_lt

/-- The same strict request compares the literal two independent whole-path factory endpoints. -/
theorem prepareConnection_difference_lt (chosen : RefinementSelection path bound request)
    (initial : Vec Canonical 2) (bounded : Norm.vector initial ≤ bound)
    (firstRefinement lastRefinement : Nat) (firstFloor : chosen.refinement ≤ firstRefinement)
    (lastFloor : chosen.refinement ≤ lastRefinement) :
    let first := path.prepareConnection firstRefinement
      (Nat.lt_of_lt_of_le chosen.refinement_positive firstFloor) initial
    let last := path.prepareConnection lastRefinement
      (Nat.lt_of_lt_of_le chosen.refinement_positive lastFloor) initial
    Norm.vector (zipWith (· - ·) first.value last.value) < request.tolerance :=
  chosen.value_difference_lt _ _ bounded firstFloor lastFloor

end RefinementSelection

end Purelib.Curves.Legendre.Paths.SafePath

end
