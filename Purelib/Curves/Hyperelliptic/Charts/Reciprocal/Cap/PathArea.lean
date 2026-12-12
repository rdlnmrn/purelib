module
import Purelib.Data.List.Membership
import Purelib.Data.Nat.Order
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Data.Gaussian.Norm.Sum.Basic
import Purelib.Data.List.Map
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Integration.Polynomial.Gaussian.Path.Basic
import Purelib.Polynomial.Geometry.ClearPath

import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.PathCover
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.Primitives
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.HyperellipticReciprocal
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalExteriorCollar
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalInnerInverse
import Purelib.Data.Rat.Fraction.Compatibility
import Purelib.Geometry.Path.Gaussian.IncrementArea
import Purelib.Integration.Path.IncrementAreaComparison
import Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore
import Purelib.Approximation.InverseRootPolynomial
import Purelib.Integration.Rectangular.PathArea
import Purelib.Roots.SquareRoot.Continuation.SquareRootContinuationChain
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.PathRequests
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.PreparedArea
import Init.Prelude
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Order.Defs.PartialOrder
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.PreparedPrimitives
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.TerminalModels
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.HyperellipticReciprocalCurve
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Integration.Polynomial.Gaussian.Cell.Basic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Roots.PreparedSheetContinuationCore
import Purelib.Curves.Hyperelliptic.Integration.PreparedConstantModels
import Purelib.Curves.Hyperelliptic.Normalization.ContinuedInverseRoot
import Purelib.Curves.Hyperelliptic.Normalization.OwnerSeededInverseRoot
import Purelib.Roots.OwnerTraceReadings
import Purelib.Curves.Hyperelliptic.Paths.PreparedPathParentCaches
import Purelib.Curves.Hyperelliptic.Paths.TracedPrimitiveNeighborhood
import Purelib.Curves.Hyperelliptic.Readings.PreparedObservationNeighborhoods
import Purelib.Integration.Readings.PreparedPrimitiveRequests
import Purelib.Tactic.Ring

open Purelib.Integration.Rectangular

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian

open Purelib.Roots.SquareRoot.Continuation

open Purelib.Data.Gaussian.Norm

open Purelib.Data.Rat.Fraction.Order

public section

/-!
# Requested cap area on a complete prepared side

The same retained samples supply cap endpoint readings, polynomial paths and
actual integration blocks. Concatenation pays internal areas and the polygon
of parent totals. The request controls both integral and full area errors.
-/

namespace Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.PathArea

open Purelib
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.PathRequests
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.PathRequests.Bank
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.PreparedArea
open Purelib.Data.List
open Purelib.Data.Rat
open Purelib.Geometry
open Purelib.Integration.Path
open Purelib.Integration.Polynomial.Gaussian.Path.Basic
open Purelib.Curves.Hyperelliptic.Integration
open Purelib.Curves.Hyperelliptic.Integration.PreparedDirectDyadicRefinements
open Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore
open Purelib.Curves.Hyperelliptic.Normalization
open Purelib.Curves.Hyperelliptic.Paths

open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Approximation.InverseRootPolynomial (Gaussian Coordinate)
open Purelib.Data.Gaussian.Basic.Canonical
open _root_.Purelib.Data.Gaussian.Norm.Sum.Basic (gaussianSum)
open Purelib.Integration.Path.IncrementArea (pathArea Summary)
open Purelib.Integration.Polynomial.Gaussian.Path.Basic (PathModel)
open Purelib.Curves.Hyperelliptic.Integration.PreparedDirectDyadicRefinements (DirectBlockRefinement)
open Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore (CenteredEdge)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.PathCover (Parent Bank Data)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.PathRequests.Bank (Requests Samples)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.PreparedArea.ReciprocalCapPreparedPrimitives (areaSlope
  areaSlope_nonnegative)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.PreparedArea.ReciprocalCapPreparedPrimitives.Sample (areaPairs
  areaPairs_integral area_bounds)

variable {genus : Nat} {curve : HyperellipticCurve genus} {collar :
  ReciprocalExteriorCollar.Data curve}
  {cap : ReciprocalInnerInverse.Data curve collar} {differential :
    Differential genus} {count : Nat}

namespace Bank

/-- Take the finite maximum of the original cap coefficient and movement slopes in the retained parent bank. -/
@[expose] public def areaSlopeMaximum : {parents : List (Parent curve differential)} → Bank cap
  differential count parents → InverseRootPolynomial.Coordinate
  | _, .nil => 0
  | _, .cons data remaining => max (ReciprocalCapPreparedPrimitives.areaSlope data)
    (areaSlopeMaximum remaining)

/-- The maximum original parent area slope is nonnegative. -/
theorem areaSlopeMaximum_nonnegative {parents : List (Parent curve differential)} (bank : Bank cap
  differential count parents) :
    0 ≤ areaSlopeMaximum bank := by
  cases bank with
  | nil => exact le_rfl
  | cons data _ =>
    exact (ReciprocalCapPreparedPrimitives.areaSlope_nonnegative data).trans (Basic.le_max_left _ _)

variable {index : Nat} {box : Rational.Box} {capSample :
  Primitives.Sample cap differential index box}

/-- Materialize each local pair list once before projecting the two paths. -/
@[expose] public def areaBlocks : {parents : List (Parent curve differential)} → {bank : Bank cap
  differential count parents} →
    {target : InverseRootPolynomial.Coordinate} → {floor : Nat} → {requests : Requests bank target floor} →
    Samples requests capSample → List (List InverseRootPolynomial.Gaussian × List InverseRootPolynomial.Gaussian)
  | _, .nil, _, _, _, _ => []
  | _, .cons _ _, _, _, _, samples =>
      let pairs := (ReciprocalCapPreparedPrimitives.Sample.areaPairs samples.1)
      (pairs.map Prod.fst, pairs.map Prod.snd) ::
        areaBlocks samples.2

/-- There is one retained pair of actual increment paths for every original parent. -/
theorem areaBlocks_length : {parents : List (Parent curve differential)} → {bank : Bank cap
  differential count parents} →
    {target : InverseRootPolynomial.Coordinate} → {floor : Nat} → {requests : Requests bank target floor} →
    (samples : Samples requests capSample) → (areaBlocks
      samples).length = parents.length
  | _, .nil, _, _, _, _ => rfl
  | _, .cons _ _, _, _, _, samples => congrArg Nat.succ
    (areaBlocks_length samples.2)

/-- The concatenated right paths are exactly the increments of the original retained integration blocks. -/
theorem areaBlocks_integral : {parents : List (Parent curve differential)} → {bank : Bank cap
  differential count parents} →
    {target : InverseRootPolynomial.Coordinate} → {floor : Nat} → {requests : Requests bank target floor} →
      (samples : Samples requests capSample) →
    ((areaBlocks samples).map Prod.snd).flatten =
      PathArea.increments
      (PathModel.mk ((Samples.blocks samples).children.map CenteredEdge.model))
  | _, .nil, _, _, _, _ => rfl
  | _, .cons _ _, _, _, _, samples => by
      rewrite [areaBlocks, List.map_cons, List.flatten_cons,
        (ReciprocalCapPreparedPrimitives.Sample.areaPairs_integral samples.1),
        areaBlocks_integral samples.2,
        Samples.blocks, DirectBlockRefinement.children, Map.map_append, PathArea.increments]
      dsimp only [PathArea.increments]
      rewrite [Map.map_append]
      exact Eq.refl _

/-- Every retained parent path pair satisfies its full internal-area, total-error and norm bounds at the shared later
stage. -/
theorem areaBlocks_bounds : {parents : List (Parent curve differential)} → {bank : Bank cap
  differential count parents} →
    {target : InverseRootPolynomial.Coordinate} → {floor : Nat} → {requests : Requests bank target floor} →
    (samples : Samples requests capSample) → Requests.index requests ≤ index →
    (slope : InverseRootPolynomial.Coordinate) →
      areaSlopeMaximum bank ≤ slope → ∀ pair ∈
      areaBlocks samples,
    Basic.normSq (pathArea pair.1 - pathArea pair.2) ≤ 256 *
      target * (slope + 3 * target) ∧
    Basic.normSq (gaussianSum pair.1 -
      gaussianSum pair.2) ≤ 4 * target ∧
    Basic.normSq (gaussianSum pair.1) ≤ 4 * (slope + 3 *
      target) ∧
    Basic.normSq (gaussianSum pair.2) ≤ 4 * (slope + 3 *
      target)
  | _, .nil, _, _, _, _, _, _, _, _, member => by cases member
  | _, .cons _ _, target, _, requests, samples, later, slope, upper, pair, member => by
      rcases Purelib.Data.List.Membership.mem_cons.mp member with rfl | member
      · have bounded := ReciprocalCapPreparedPrimitives.Sample.area_bounds samples.1
          ((Data.Nat.Order.le_max_left _ _).trans later)
        have shifted := add_le_add ((Basic.le_max_left _ _).trans upper) (le_rfl (a := 3 * target))
        exact ⟨bounded.1.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct shifted
            (Arithmetic.mul_nonneg_direct (by decide +kernel) requests.1.positive.le)), bounded.2.1,
          bounded.2.2.1.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct shifted (by decide)),
          bounded.2.2.2.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct shifted (by decide))⟩
      · exact areaBlocks_bounds samples.2
          ((Data.Nat.Order.le_max_right _ _).trans later) slope ((Basic.le_max_right _ _).trans
          upper) pair member

end Bank

/-- The cached count scale pays both the square and fourth power arising from the full concatenation formula. -/
structure SideAreaBudget (slope : InverseRootPolynomial.Coordinate) (count : Nat) (totalTarget areaTarget :
  InverseRootPolynomial.Coordinate) where
  /-- The cached finite parent-count cost for complete path concatenation. -/ scale : InverseRootPolynomial.Coordinate
  /-- The count scale is the sum of the square and fourth power of the original parent count. -/ scale_eq : scale =
    (count : InverseRootPolynomial.Coordinate) ^ 2 + (count : InverseRootPolynomial.Coordinate) ^ 4
  /-- The common positive local tolerance paying both original side targets. -/ tolerance :
    InverseRootPolynomial.Coordinate
  /-- The tolerance is capped by one and both original target-to-cost ratios. -/ tolerance_eq : tolerance = min 1 (min
    (totalTarget / (8 * (scale + 1))) (areaTarget / (1024 * (scale + 1) * (slope + 3))))
  /-- The retained local tolerance is strictly positive. -/ positive : 0 < tolerance
  /-- The common local tolerance pays the squared original parent count in the total discrepancy. -/ total_paid : 4 *
    (count : InverseRootPolynomial.Coordinate) ^ 2 * tolerance < totalTarget
  /-- The common local tolerance pays all internal-area and parent-total cross terms. -/ area_paid : 512 * scale *
    tolerance * (slope + 3 * tolerance) < areaTarget

constructive_injectivity SideAreaBudget

namespace SideAreaBudget

/-- Select one positive local tolerance paying the exact original parent-count costs and both complete-side targets. -/
@[expose] public def build (slope : InverseRootPolynomial.Coordinate) (nonnegative : 0 ≤ slope) (count : Nat)
  (totalTarget areaTarget : InverseRootPolynomial.Coordinate)
    (totalPositive : 0 < totalTarget) (areaPositive : 0 < areaTarget) :
      SideAreaBudget slope count totalTarget areaTarget := by
  let scale := (count : InverseRootPolynomial.Coordinate) ^ 2 + (count : InverseRootPolynomial.Coordinate) ^ 4
  have scaleNonnegative : 0 ≤ scale := add_nonneg (Arithmetic.sq_nonneg_direct _)
    (Arithmetic.pow_nonneg_direct (Fraction.Cast.Order.natCast_le_direct (Nat.zero_le count)) 4)
  have shifted : 0 < scale + 1 := Arithmetic.add_pos_of_nonneg_of_pos_direct scaleNonnegative (by decide)
  have slopePositive : 0 < slope + 3 := Arithmetic.add_pos_of_nonneg_of_pos_direct nonnegative (by
    decide)
  have totalDenominator : 0 < 8 * (scale + 1) := Arithmetic.mul_pos_direct (by decide) shifted
  have areaDenominator : 0 < 1024 * (scale + 1) * (slope + 3) :=
    Arithmetic.mul_pos_direct (Arithmetic.mul_pos_direct (by decide +kernel) shifted)
      slopePositive
  let tolerance := min 1 (min (totalTarget / (8 * (scale + 1))) (areaTarget / (1024 * (scale + 1) * (slope + 3))))
  have positive : 0 < tolerance := Basic.lt_min (by decide) (Basic.lt_min
    (Field.div_pos_direct totalPositive totalDenominator)
    (Field.div_pos_direct areaPositive areaDenominator))
  have small : tolerance ≤ 1 := Basic.min_le_left _ _
  have totalLe : tolerance ≤ totalTarget / (8 * (scale + 1)) := (Basic.min_le_right _ _).trans
    (Basic.min_le_left _ _)
  have areaLe : tolerance ≤ areaTarget / (1024 * (scale + 1) * (slope + 3)) := (Basic.min_le_right _
    _).trans (Basic.min_le_right _ _)
  refine ⟨scale, rfl, tolerance, rfl, positive, ?_, ?_⟩
  · have squareLe : (count : InverseRootPolynomial.Coordinate) ^ 2 ≤ scale + 1 :=
      (Fraction.Compatibility.coordinate_le_add_of_nonneg_right _ _ (Arithmetic.pow_nonneg_direct
        (Fraction.Cast.Order.natCast_le_direct (Nat.zero_le count)) 4)).trans
          (Fraction.Compatibility.coordinate_le_add_of_nonneg_right _ _ (by decide))
    calc
      _ ≤ 4 * (scale + 1) * tolerance := Arithmetic.mul_le_mul_of_nonneg_right_direct
        (Arithmetic.mul_le_mul_of_nonneg_left_direct squareLe (by decide)) positive.le
      _ < (8 * (scale + 1)) * tolerance := Arithmetic.mul_lt_mul_of_pos_right_direct
        (Arithmetic.mul_lt_mul_of_pos_right_direct (by
            decide : (4 : InverseRootPolynomial.Coordinate) < 8) shifted) positive
      _ ≤ (8 * (scale + 1)) * (totalTarget / (8 * (scale + 1))) :=
        Arithmetic.mul_le_mul_of_nonneg_left_direct totalLe totalDenominator.le
      _ = totalTarget := by
        rw [Fraction.Field.mul_comm]
        exact Fraction.Field.div_mul_cancel_of_ne _ _ totalDenominator.ne'
  · have slopeLe : slope + 3 * tolerance ≤ slope + 3 := by
      simpa only [Fraction.Field.mul_one_direct] using
        add_le_add le_rfl (Arithmetic.mul_le_mul_of_nonneg_left_direct small (by
            decide : (0 : InverseRootPolynomial.Coordinate) ≤ 3))
    calc
      _ ≤ 512 * scale * tolerance * (slope + 3) := Arithmetic.mul_le_mul_of_nonneg_left_direct slopeLe
        (Arithmetic.mul_nonneg_direct
          (Arithmetic.mul_nonneg_direct (by decide +kernel) scaleNonnegative) positive.le)
      _ ≤ 512 * (scale + 1) * tolerance * (slope + 3) :=
        Arithmetic.mul_le_mul_of_nonneg_right_direct
          (Arithmetic.mul_le_mul_of_nonneg_right_direct
            (Arithmetic.mul_le_mul_of_nonneg_left_direct
              (Fraction.Compatibility.coordinate_le_add_of_nonneg_right _ _ (by decide)) (by decide +kernel))
              positive.le) slopePositive.le
      _ = (512 * (scale + 1) * (slope + 3)) * tolerance := by ring1
      _ < (1024 * (scale + 1) * (slope + 3)) * tolerance :=
        Arithmetic.mul_lt_mul_of_pos_right_direct
          (Arithmetic.mul_lt_mul_of_pos_right_direct
            (Arithmetic.mul_lt_mul_of_pos_right_direct (by
                decide +kernel : (512 : InverseRootPolynomial.Coordinate) < 1024) shifted) slopePositive) positive
      _ ≤ (1024 * (scale + 1) * (slope + 3)) * (areaTarget / (1024 * (scale + 1) * (slope + 3))) :=
        Arithmetic.mul_le_mul_of_nonneg_left_direct areaLe areaDenominator.le
      _ = areaTarget := by
        rw [Fraction.Field.mul_comm]
        exact Fraction.Field.div_mul_cancel_of_ne _ _ areaDenominator.ne'

end SideAreaBudget

variable {first last : InverseRootPolynomial.Gaussian}
  {path : Polynomial.Geometry.ClearPath
    (HyperellipticReciprocal.polynomial curve) collar.box first last}
  {owner : SquareRootContinuationChain.Owner
    ((HyperellipticReciprocal.polynomial curve).eval first)}

/-- A complete cap-side polynomial request retaining the original parent bank and common stage.

The cached maximum slope and exact parent count determine one tolerance paying both total and full-area discrepancies.
-/
structure PolynomialRequest (data : Data cap path owner differential) (totalTarget areaTarget :
  InverseRootPolynomial.Coordinate) (floor : Nat) where
  /-- The cached largest area slope among the original retained parents. -/ slope : InverseRootPolynomial.Coordinate
  /-- The cached slope equals the exact maximum on the original parent bank. -/ slope_eq : slope =
    Bank.areaSlopeMaximum data.bank
  /-- The retained total and area budget for this original parent count and slope. -/ budget :
    SideAreaBudget slope data.parentCount totalTarget areaTarget
  /-- The original parent request bank using the retained common tolerance. -/ requests : Requests data.bank
    budget.tolerance floor
  /-- The common polynomial stage for these exact retained parent requests. -/ index : Nat
  /-- The cached stage is the maximum required by the original request bank. -/ index_eq : index = Requests.index
    requests

constructive_injectivity PolynomialRequest

namespace PolynomialRequest

/-- Retain the original cap parent bank, fixed slope budget and common requested polynomial stage. -/
@[expose] public def build (data : Data cap path owner differential) (totalTarget areaTarget :
  InverseRootPolynomial.Coordinate)
    (totalPositive : 0 < totalTarget) (areaPositive : 0 < areaTarget) (floor : Nat) :
      PolynomialRequest data totalTarget areaTarget floor :=
  let slope := Bank.areaSlopeMaximum data.bank
  let budget := SideAreaBudget.build slope
    (Bank.areaSlopeMaximum_nonnegative data.bank) data.parentCount
    totalTarget areaTarget totalPositive areaPositive
  let requests := Requests.build data.bank budget.tolerance budget.positive floor data.cache.proper
  ⟨slope, rfl, budget, requests, Requests.index requests, rfl⟩

variable {data : Data cap path owner differential}
  {totalTarget areaTarget : InverseRootPolynomial.Coordinate} {floor : Nat}

/-- The retained polynomial request stage respects the original caller floor. -/
theorem floor_le (request : PolynomialRequest data totalTarget
  areaTarget floor) : floor ≤ request.index := by
  rw [request.index_eq]
  exact Requests.floor_le request.requests

/-- The complete retained cap polynomial and integrator paths meet the original full-area target. -/
theorem area_accurate (request : PolynomialRequest data totalTarget
  areaTarget floor) {index : Nat} {box : Rational.Box}
    {capSample : Primitives.Sample cap differential index box} (samples : Samples request.requests capSample)
    (later : request.index ≤ index) :
    Basic.normSq (pathArea
      ((Bank.areaBlocks samples).map Prod.fst).flatten -
      pathArea ((Bank.areaBlocks samples).map
      Prod.snd).flatten) < areaTarget := by
  have slopeNonnegative : 0 ≤ request.slope := request.slope_eq ▸
    Bank.areaSlopeMaximum_nonnegative data.bank
  have bounded := Bank.areaBlocks_bounds samples (request.index_eq ▸
    later) request.slope request.slope_eq.ge
  have estimate := IncrementAreaComparison.blocks_area_difference_bound
    (Bank.areaBlocks samples)
    (Arithmetic.mul_nonneg_direct (by decide) request.budget.positive.le)
    (Arithmetic.mul_nonneg_direct (by decide)
      (add_nonneg slopeNonnegative (Arithmetic.mul_nonneg_direct (by decide)
        request.budget.positive.le)))
    (fun pair member => (bounded pair member).1) (fun pair member => (bounded pair member).2.1)
    (fun pair member => (bounded pair member).2.2.1) (fun pair member => (bounded pair member).2.2.2)
  rw [Bank.areaBlocks_length, data.parents_length] at estimate
  apply estimate.trans_lt
  have equal : 2 * ((data.parentCount : InverseRootPolynomial.Coordinate) ^ 2 * (256 * request.budget.tolerance *
    (request.slope + 3 * request.budget.tolerance)) +
      16 * (data.parentCount : InverseRootPolynomial.Coordinate) ^ 4 * (4 * request.budget.tolerance) * (4 *
        (request.slope + 3 * request.budget.tolerance))) =
      512 * request.budget.scale * request.budget.tolerance * (request.slope + 3 * request.budget.tolerance) := by
    rw [request.budget.scale_eq]
    ring1
  rw [equal]
  exact request.budget.area_paid

/-- The complete retained cap polynomial and integrator totals meet the original integral target. -/
theorem total_accurate (request : PolynomialRequest data totalTarget
  areaTarget floor) {index : Nat} {box : Rational.Box}
    {capSample : Primitives.Sample cap differential index box} (samples : Samples request.requests capSample)
    (later : request.index ≤ index) :
    Basic.normSq (gaussianSum
      (((Bank.areaBlocks samples).map Prod.fst).flatten) -
      gaussianSum
      (((Bank.areaBlocks samples).map Prod.snd).flatten)) <
      totalTarget := by
  have bounded := Bank.areaBlocks_bounds samples (request.index_eq ▸
    later) request.slope request.slope_eq.ge
  have estimate := row_error_le ((Bank.areaBlocks
    samples).map (fun pair => (gaussianSum pair.1,
    gaussianSum pair.2)))
    (4 * request.budget.tolerance) (by
      intro row member
      obtain ⟨pair, inPairs, equal⟩ := Map.mem_map.mp member
      rw [← equal]
      exact (bounded pair inPairs).2.1)
  repeat' rewrite [Map.map_map] at estimate
  dsimp only [Function.comp_def] at estimate
  rewrite [Map.length_map, Bank.areaBlocks_length,
    data.parents_length] at estimate
  rw [IncrementArea.sum_flatten, IncrementArea.sum_flatten]
  repeat' rewrite [Map.map_map]
  dsimp only [Function.comp_def]
  exact estimate.trans_lt ((by ring1 : (data.parentCount : InverseRootPolynomial.Coordinate) ^ 2 * (4 *
    request.budget.tolerance) =
    4 * (data.parentCount : InverseRootPolynomial.Coordinate) ^ 2 * request.budget.tolerance) ▸
      request.budget.total_paid)

/-- Specification equalities and paid total and area bounds for a polynomial evaluation. -/
structure PolynomialEvaluationLaws (request : PolynomialRequest data totalTarget areaTarget floor)
    {index : Nat} {box : Rational.Box}
    (capSample : Primitives.Sample cap differential index box)
    (samples : Samples request.requests capSample)
    (pairs : List (List InverseRootPolynomial.Gaussian × List InverseRootPolynomial.Gaussian))
    (blocks : DirectBlockRefinement data.cache.parents)
    (left : Summary (pairs.map Prod.fst).flatten)
    (right : Summary (pairs.map Prod.snd).flatten) : Prop where
  /-- The paired paths are exactly the original retained sample bank's area blocks. -/
  pairs_eq : pairs = Bank.areaBlocks samples
  /-- There is one paired block for each original cached parent. -/
  count_eq : pairs.length = data.parentCount
  /-- The retained refinement is exactly the block bank extracted from these same samples. -/
  blocks_eq : blocks = Samples.blocks samples
  /-- The cached right path is exactly the increment path of the retained original refinement. -/
  right_path :
    (pairs.map Prod.snd).flatten =
      PathArea.increments (PathModel.mk (blocks.children.map CenteredEdge.model))
  /-- The cached right total equals the actual original integration sample. -/
  right_total :
    right.total = (PathModel.mk (blocks.children.map CenteredEdge.model)).integralSample
  /-- The cached complete totals differ by less than the original integral target. -/
  total_close : Basic.normSq (left.total - right.total) < totalTarget
  /-- The cached complete areas differ by less than the original area target. -/
  area_close : Basic.normSq (left.area - right.area) < areaTarget

/-- The two literal paths, their cached summaries and the complete actual refinement share the same sample bank. Open
total errors remain explicit. -/
structure PolynomialEvaluation (request : PolynomialRequest data
  totalTarget areaTarget floor) {index : Nat} {box : Rational.Box}
    (capSample : Primitives.Sample cap differential index box) where
  /-- The retained parent evaluations on this exact shared cap polynomial. -/
  samples : Samples request.requests capSample
  /-- The cached original paired cap polynomial and integration paths. -/
  pairs : List (List InverseRootPolynomial.Gaussian × List InverseRootPolynomial.Gaussian)
  /-- The complete retained refinement on the original integration parent list. -/
  blocks : DirectBlockRefinement data.cache.parents
  /-- The cached finite total and area summary of the original cap polynomial path. -/
  left : Summary (pairs.map Prod.fst).flatten
  /-- The cached finite total and area summary of the original integration path. -/
  right : Summary (pairs.map Prod.snd).flatten
  /-- Specification equalities and paid total and area bounds for the evaluation. -/
  laws : PolynomialEvaluationLaws request capSample samples pairs blocks left right

constructive_injectivity PolynomialEvaluation

namespace PolynomialEvaluation

/-- The paired paths are exactly the original retained sample bank's area blocks. -/
theorem pairs_eq {request : PolynomialRequest data totalTarget areaTarget floor}
    {index : Nat} {box : Rational.Box}
    {capSample : Primitives.Sample cap differential index box}
    (evaluation : PolynomialEvaluation request capSample) :
    evaluation.pairs = Bank.areaBlocks evaluation.samples :=
  evaluation.laws.pairs_eq

/-- There is one paired block for each original cached parent. -/
theorem count_eq {request : PolynomialRequest data totalTarget areaTarget floor}
    {index : Nat} {box : Rational.Box}
    {capSample : Primitives.Sample cap differential index box}
    (evaluation : PolynomialEvaluation request capSample) :
    evaluation.pairs.length = data.parentCount :=
  evaluation.laws.count_eq

/-- The retained refinement is exactly the block bank extracted from these same samples. -/
theorem blocks_eq {request : PolynomialRequest data totalTarget areaTarget floor}
    {index : Nat} {box : Rational.Box}
    {capSample : Primitives.Sample cap differential index box}
    (evaluation : PolynomialEvaluation request capSample) :
    evaluation.blocks = Samples.blocks evaluation.samples :=
  evaluation.laws.blocks_eq

/-- The cached right path is exactly the increment path of the retained original refinement. -/
theorem right_path {request : PolynomialRequest data totalTarget areaTarget floor}
    {index : Nat} {box : Rational.Box}
    {capSample : Primitives.Sample cap differential index box}
    (evaluation : PolynomialEvaluation request capSample) :
    (evaluation.pairs.map Prod.snd).flatten =
      PathArea.increments (PathModel.mk (evaluation.blocks.children.map CenteredEdge.model)) :=
  evaluation.laws.right_path

/-- The cached right total equals the actual original integration sample. -/
theorem right_total {request : PolynomialRequest data totalTarget areaTarget floor}
    {index : Nat} {box : Rational.Box}
    {capSample : Primitives.Sample cap differential index box}
    (evaluation : PolynomialEvaluation request capSample) :
    evaluation.right.total =
      (PathModel.mk (evaluation.blocks.children.map CenteredEdge.model)).integralSample :=
  evaluation.laws.right_total

/-- The cached complete totals differ by less than the original integral target. -/
theorem total_close {request : PolynomialRequest data totalTarget areaTarget floor}
    {index : Nat} {box : Rational.Box}
    {capSample : Primitives.Sample cap differential index box}
    (evaluation : PolynomialEvaluation request capSample) :
    Basic.normSq (evaluation.left.total - evaluation.right.total) < totalTarget :=
  evaluation.laws.total_close

/-- The cached complete areas differ by less than the original area target. -/
theorem area_close {request : PolynomialRequest data totalTarget areaTarget floor}
    {index : Nat} {box : Rational.Box}
    {capSample : Primitives.Sample cap differential index box}
    (evaluation : PolynomialEvaluation request capSample) :
    Basic.normSq (evaluation.left.area - evaluation.right.area) < areaTarget :=
  evaluation.laws.area_close

end PolynomialEvaluation

/-- Evaluate the original request bank once and cache its exact integration blocks, paired paths and paid total and area
summaries. -/
@[expose] public def evaluatePolynomial (request : PolynomialRequest
  data totalTarget areaTarget floor) {index : Nat} {box : Rational.Box}
    (capSample : Primitives.Sample cap differential index box) (later : request.index ≤ index) :
      PolynomialEvaluation request capSample :=
  let samples := Samples.build request.requests capSample (request.index_eq ▸ later)
  let pairs := Bank.areaBlocks samples
  let blocks := Samples.blocks samples
  let left := Summary.build (pairs.map Prod.fst).flatten
  let right := Summary.build (pairs.map Prod.snd).flatten
  have rightTotal : right.total = (PathModel.mk (blocks.children.map CenteredEdge.model)).integralSample := by
    rw [right.total_eq, Bank.areaBlocks_integral,
      PathArea.increments_sum]
  { samples
    pairs
    blocks
    left
    right
    laws := by
      exact
        { pairs_eq := rfl
          count_eq := (Bank.areaBlocks_length samples).trans data.parents_length
          blocks_eq := rfl
          right_path := Bank.areaBlocks_integral samples
          right_total := rightTotal
          total_close := by rw [left.total_eq, right.total_eq]; exact request.total_accurate samples later
          area_close := by rw [left.area_eq, right.area_eq]; exact request.area_accurate samples later } }

end PolynomialRequest
end Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.PathArea
