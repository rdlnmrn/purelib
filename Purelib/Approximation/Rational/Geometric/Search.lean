module
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Data.Rat.Fraction
public import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring
import Purelib.Data.Rat.Fraction.Order.Field
public import Purelib.Data.Rat.Rounding.Floor

import Purelib.Tactic.QuotientFreeOmega
import Init.Data.Nat.Log2
import Init.Prelude
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Nat.BitWidth
import Purelib.Algebra.NatCast

open Purelib.Data.Rat.Fraction
open Purelib.Data.Rat.Geometric.QuarterRadius
/-!
# Explicit finite geometric refinement

This module turns a positive rational accuracy request into a finite natural
index at which a displayed quarter-power allowance is small enough.  The
search has a coefficient-computed finite fuel certificate.  It stops at the
first successful comparison, and neither its definition nor its proof refers
to a limit, an infinite sequence as an object, or an Archimedean existence
principle.
-/

public section

namespace Purelib.Approximation.Rational.Geometric.Search

open Purelib.Data.Nat
open Purelib.Data.Rat
open Purelib.Data.Rat.Rounding
open Purelib.Algebra

/-- The endpoint computed from a nonnegative scale and positive target has quarter-radius strictly below the target.

The binary width of the rational ceiling bounds the required power of two. Its
comparison with the displayed power of four controls the same terminal stage. -/
public theorem terminal_quarterRadius_lt {scale target : Fraction.Rational}
    (scaleNonnegative : 0 ≤ scale) (targetPositive : 0 < target)
    (current : Nat) :
    quarterRadius scale
        (current +
          (Nat.log2 (Floor.ceilNat (scale / target)) + 1)) <
      target := by
  let quotient : Fraction.Rational := scale / target
  let ceiling : Nat := Floor.ceilNat quotient
  let fuel : Nat := Nat.log2 ceiling + 1
  let exponent : Nat := current + fuel
  have quotientNonnegative : 0 ≤ quotient := by
    exact Fraction.Order.Field.div_nonneg_direct scaleNonnegative
      targetPositive.le
  have quotientLe : quotient ≤ (ceiling : Fraction.Rational) := by
    exact Floor.le_natCast_ceilNat_of_nonneg
      quotientNonnegative
  have ceilingLtTwoPowNat : ceiling < 2 ^ fuel := by
    exact BitWidth.lt_two_pow_natWidth ceiling
  have ceilingLtTwoPow : (ceiling : Fraction.Rational) <
      (2 : Fraction.Rational) ^ fuel := by
    have castBound := Fraction.Cast.Order.natCast_lt_direct
      ceilingLtTwoPowNat
    simpa only [NatCast.pow, Nat.cast_ofNat] using castBound
  have quotientLtTwoPow : quotient < (2 : Fraction.Rational) ^ fuel :=
    quotientLe.trans_lt ceilingLtTwoPow
  have fuelLeExponent : fuel ≤ exponent := by
    dsimp only [exponent]
    omega
  have twoPowMonotone : (2 : Fraction.Rational) ^ fuel ≤
      (2 : Fraction.Rational) ^ exponent :=
    by
      have naturalBound : 2 ^ fuel ≤ 2 ^ exponent :=
        Nat.pow_le_pow_right (by decide) fuelLeExponent
      have castBound := Fraction.Cast.Order.natCast_le_direct naturalBound
      simpa only [NatCast.pow, Nat.cast_ofNat] using castBound
  have twoPowLeFourPow : (2 : Fraction.Rational) ^ exponent ≤
      (4 : Fraction.Rational) ^ exponent :=
    Order.Arithmetic.pow_le_pow_direct (by decide) (by decide) exponent
  have quotientLtPower : quotient < (4 : Fraction.Rational) ^ exponent :=
    quotientLtTwoPow.trans_le (twoPowMonotone.trans twoPowLeFourPow)
  have powerPositive : 0 < (4 : Fraction.Rational) ^ exponent :=
    Order.Arithmetic.pow_pos_direct (by decide) exponent
  have scaled : scale < (4 : Fraction.Rational) ^ exponent * target := by
    exact (Fraction.Order.Field.div_lt_iff_pos targetPositive).mp
      quotientLtPower
  change scale / (4 : Fraction.Rational) ^ exponent < target
  apply (Fraction.Order.Field.div_lt_iff_pos powerPositive).mpr
  simpa only [Fraction.Field.mul_comm] using scaled

/-- Scan the displayed finite stages for the first quarter-radius below the target.

The computation retains the current stage and remaining fuel. It stops at the
first successful rational comparison or at the displayed terminal stage. -/
@[expose] public def scanFirstBelow (scale target : Fraction.Rational) : Nat → Nat → Nat
  | current, 0 => current
  | current, fuel + 1 =>
      if quarterRadius scale current < target then current
      else Search.scanFirstBelow scale target (current + 1) fuel

/-- The quarter-radius scan never returns an index before its starting stage.

Each failed comparison increments the current stage, while a successful
comparison or exhausted fuel returns that same current stage. -/
public theorem scanFirstBelow_ge (scale target : Fraction.Rational) :
    ∀ (current fuel : Nat),
      current ≤ Search.scanFirstBelow scale target current fuel
  | current, 0 => Nat.le_refl current
  | current, fuel + 1 => by
      rw [Search.scanFirstBelow]
      split
      · exact Nat.le_refl current
      · exact (Nat.le_succ current).trans
          (Search.scanFirstBelow_ge scale target (current + 1) fuel)

/-- The bounded scan examines no index beyond its displayed finite fuel.

Every failed comparison spends one unit of fuel on a successor stage. The
returned stage is bounded by the starting stage plus the supplied fuel. -/
public theorem scanFirstBelow_le_add (scale target : Fraction.Rational) :
    ∀ (current fuel : Nat),
      Search.scanFirstBelow scale target current fuel ≤ current + fuel
  | current, 0 => Nat.le_refl current
  | current, fuel + 1 => by
      rw [Search.scanFirstBelow]
      split
      · omega
      · have bound := Search.scanFirstBelow_le_add scale target (current + 1) fuel
        omega

/-- If the terminal stage meets the target, the bounded scan returns a stage that also meets it.

A successful comparison supplies the bound directly. A failed comparison
passes the same terminal-stage certificate to the scan with preceding fuel. -/
public theorem scanFirstBelow_accurate (scale target : Fraction.Rational) :
    ∀ (current fuel : Nat),
      quarterRadius scale (current + fuel) < target →
        quarterRadius scale (Search.scanFirstBelow scale target current fuel) < target
  | current, 0, terminal => by
      simpa only [Nat.add_zero, Search.scanFirstBelow] using terminal
  | current, fuel + 1, terminal => by
      rw [Search.scanFirstBelow]
      split
      · assumption
      · apply Search.scanFirstBelow_accurate scale target (current + 1) fuel
        simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using terminal

/-- Find the first adequate quarter-radius stage in the original bounded scan.

The current stage is tested before the rational quotient for the fuel is
computed. On failure, the remaining scan uses the original binary-width fuel
after spending its first step at the current stage. -/
@[expose] public def firstQuarterBelow (scale : Fraction.Rational) (current : Nat)
    (target : Fraction.Rational) : Nat :=
  if quarterRadius scale current < target then current
  else Search.scanFirstBelow scale target (current + 1) (Nat.log2 (Floor.ceilNat (scale / target)))

/-- The first test and remaining fuel execute exactly the original bounded scan. -/
public theorem firstQuarterBelow_eq_scan (scale : Fraction.Rational) (current : Nat)
    (target : Fraction.Rational) :
    firstQuarterBelow scale current target =
      Search.scanFirstBelow scale target current (Nat.log2 (Floor.ceilNat (scale / target)) + 1) := rfl

/-- An already sufficient original starting stage is the exact result of the same bounded search. -/
public theorem firstQuarterBelow_eq_current (scale : Fraction.Rational) (current : Nat)
    (target : Fraction.Rational) (fine : quarterRadius scale current < target) :
    firstQuarterBelow scale current target = current := by
  change (if quarterRadius scale current < target then current else _) = current
  exact ite_eq_left fine

/-- The computed quarter-radius stage is at least the requested starting stage.

The lower bound applies to the same bounded scan with its computed binary fuel. -/
public theorem firstQuarterBelow_ge (scale : Fraction.Rational) (current : Nat)
    (target : Fraction.Rational) :
    current ≤ Search.firstQuarterBelow scale current target := by
  rw [firstQuarterBelow_eq_scan]
  exact Search.scanFirstBelow_ge scale target current _

/-- The quarter-radius search stage is bounded by the starting stage plus its binary fuel.

The fuel remains one plus the original logarithm of the rational ceiling
computed from the supplied scale and target. -/
public theorem firstQuarterBelow_le (scale : Fraction.Rational) (current : Nat)
    (target : Fraction.Rational) :
    Search.firstQuarterBelow scale current target ≤
      current +
        (Nat.log2 (Floor.ceilNat (scale / target)) + 1) := by
  rw [firstQuarterBelow_eq_scan]
  exact Search.scanFirstBelow_le_add scale target current _

/-- A nonnegative scale and positive target give a computed stage whose quarter-radius is strictly below that target.

The explicit endpoint certificate supplies termination accuracy to the same
bounded scan, preserving its first successful comparison and returned stage. -/
public theorem firstQuarterBelow_accurate (scale : Fraction.Rational)
    (scaleNonnegative : 0 ≤ scale) (current : Nat) (target : Fraction.Rational)
    (targetPositive : 0 < target) :
    quarterRadius scale (Search.firstQuarterBelow scale current target) < target := by
  rw [firstQuarterBelow_eq_scan]
  apply Search.scanFirstBelow_accurate scale target current
  exact Search.terminal_quarterRadius_lt scaleNonnegative targetPositive current

set_option genInjectivity false in
/-- Sign, defining-cache, stage-bound and accuracy laws for a bounded quarter-radius `Selection`. -/
structure SelectionLaws (scale : Fraction.Rational) (current : Nat) (target quotient : Fraction.Rational)
    (ceiling fuel stage : Nat) (allowance : Fraction.Rational) : Prop where
  /-- The retained original scale is nonnegative. -/
  scaleNonnegative : 0 ≤ scale
  /-- The retained positive accuracy request. -/
  targetPositive : 0 < target
  /-- The quotient uses the original retained scale and request. -/
  quotient_eq : quotient = scale / target
  /-- The ceiling was computed on the retained quotient. -/
  ceiling_eq : ceiling = Floor.ceilNat quotient
  /-- The budget is the binary width of the retained ceiling. -/
  fuel_eq : fuel = Nat.log2 ceiling + 1
  /-- The scan consumes the retained scale, request, starting stage and fuel. -/
  stage_eq : stage = Search.scanFirstBelow scale target current fuel
  /-- The returned stage does not precede the requested starting stage. -/
  lower : current ≤ stage
  /-- The returned stage spends no more than the retained finite fuel. -/
  upper : stage ≤ current + fuel
  /-- The allowance uses the retained scale and returned stage. -/
  allowance_eq : allowance = quarterRadius scale stage
  /-- The attained allowance strictly pays the original accuracy request. -/
  accurate : allowance < target

set_option genInjectivity false in
/-- A retained successful bounded quarter-radius search with the original scale, request and starting stage.

The quotient, ceiling, finite fuel, returned stage and attained allowance
carry their exact defining equations. The same scan proves both stage bounds
and payment of the retained positive request. -/
structure Selection (scale : Fraction.Rational) (current : Nat) (target : Fraction.Rational) where
  /-- The cached scale-to-request quotient used to choose finite scan fuel. -/
  quotient : Fraction.Rational
  /-- The cached natural ceiling of that same quotient. -/
  ceiling : Nat
  /-- The cached binary-width scan budget. -/
  fuel : Nat
  /-- The actual returned stage of the original bounded scan. -/
  stage : Nat
  /-- The actual allowance attained at the returned stage. -/
  allowance : Fraction.Rational
  /-- Sign, defining-cache, stage-bound and accuracy laws for this bounded search. -/
  laws : SelectionLaws scale current target quotient ceiling fuel stage allowance

constructive_injectivity Selection

namespace Selection

variable {scale : Fraction.Rational} {current : Nat} {target : Fraction.Rational}

/-- The retained original scale is nonnegative. -/
public theorem scaleNonnegative (selection : Selection scale current target) : 0 ≤ scale :=
  selection.laws.scaleNonnegative

/-- The retained positive accuracy request. -/
public theorem targetPositive (selection : Selection scale current target) : 0 < target :=
  selection.laws.targetPositive

/-- The quotient uses the original retained scale and request. -/
public theorem quotient_eq (selection : Selection scale current target) :
    selection.quotient = scale / target :=
  selection.laws.quotient_eq

/-- The ceiling was computed on the retained quotient. -/
public theorem ceiling_eq (selection : Selection scale current target) :
    selection.ceiling = Floor.ceilNat selection.quotient :=
  selection.laws.ceiling_eq

/-- The budget is the binary width of the retained ceiling. -/
public theorem fuel_eq (selection : Selection scale current target) :
    selection.fuel = Nat.log2 selection.ceiling + 1 :=
  selection.laws.fuel_eq

/-- The scan consumes the retained scale, request, starting stage and fuel. -/
public theorem stage_eq (selection : Selection scale current target) :
    selection.stage = Search.scanFirstBelow scale target current selection.fuel :=
  selection.laws.stage_eq

/-- The returned stage does not precede the requested starting stage. -/
public theorem lower (selection : Selection scale current target) : current ≤ selection.stage :=
  selection.laws.lower

/-- The returned stage spends no more than the retained finite fuel. -/
public theorem upper (selection : Selection scale current target) :
    selection.stage ≤ current + selection.fuel :=
  selection.laws.upper

/-- The allowance uses the retained scale and returned stage. -/
public theorem allowance_eq (selection : Selection scale current target) :
    selection.allowance = quarterRadius scale selection.stage :=
  selection.laws.allowance_eq

/-- The attained allowance strictly pays the original accuracy request. -/
public theorem accurate (selection : Selection scale current target) : selection.allowance < target :=
  selection.laws.accurate

end Selection

/-- Compute and retain one certified quarter-radius search without repeating its fuel or allowance calculations. -/
@[expose] def Selection.build (scale : Fraction.Rational) (scaleNonnegative : 0 ≤ scale) (current : Nat)
    (target : Fraction.Rational) (targetPositive : 0 < target) : Selection scale current target :=
  let quotient := scale / target
  let ceiling := Floor.ceilNat quotient
  let fuel := Nat.log2 ceiling + 1
  let stage := scanFirstBelow scale target current fuel
  let allowance := quarterRadius scale stage
  ⟨quotient, ceiling, fuel, stage, allowance,
    ⟨scaleNonnegative, targetPositive, rfl, rfl, rfl, rfl,
      scanFirstBelow_ge _ _ _ _, scanFirstBelow_le_add _ _ _ _, rfl,
      scanFirstBelow_accurate _ _ _ _ (terminal_quarterRadius_lt scaleNonnegative targetPositive current)⟩⟩

/-- Any retained later stage also strictly pays the same original quarter-radius request. -/
theorem Selection.later_accurate {scale target : Fraction.Rational} {current later : Nat}
    (selection : Selection scale current target) (lower : selection.stage ≤ later) :
    quarterRadius scale later < target := by
  have monotone := quarterRadius_antitone selection.scaleNonnegative lower
  rewrite [← selection.allowance_eq] at monotone
  exact monotone.trans_lt selection.accurate

/-- One retained quarter-radius payment controls a spatial term and two independent reading tails.

The spatial depth and both observation indices may be raised separately.
The original selection and its requested tolerance are retained throughout;
no comparison clock is replaced by a synchronized sample index.
-/
theorem Selection.spatial_pair_bound {spaceScale residualScale target : Fraction.Rational}
    {start : Nat} (selection : Selection (spaceScale + 2 * residualScale) start target)
    (spaceNonnegative : 0 ≤ spaceScale) (residualNonnegative : 0 ≤ residualScale)
    {depth firstIndex lastIndex : Nat} {distanceSquared : Fraction.Rational}
    (depthLater : selection.stage ≤ depth)
    (spatial : distanceSquared ≤ quarterRadius 1 depth)
    (firstLater : selection.stage ≤ firstIndex) (lastLater : selection.stage ≤ lastIndex) :
    spaceScale * distanceSquared + residualScale *
      (quarterRadius 1 firstIndex + quarterRadius 1 lastIndex) < target := by
  let allowance := quarterRadius 1 selection.stage
  have spatialPaid : distanceSquared ≤ allowance :=
    spatial.trans (quarterRadius_antitone (show (0 : Fraction.Rational) ≤ 1 by decide) depthLater)
  have firstPaid : quarterRadius 1 firstIndex ≤ allowance :=
    quarterRadius_antitone (show (0 : Fraction.Rational) ≤ 1 by decide) firstLater
  have lastPaid : quarterRadius 1 lastIndex ≤ allowance :=
    quarterRadius_antitone (show (0 : Fraction.Rational) ≤ 1 by decide) lastLater
  have paid := Order.Arithmetic.add_le_add_direct
    (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct spatialPaid spaceNonnegative)
    (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Order.Arithmetic.add_le_add_direct firstPaid lastPaid) residualNonnegative)
  have scalar : spaceScale * allowance + residualScale * (allowance + allowance) =
      quarterRadius (spaceScale + 2 * residualScale) selection.stage := by
    dsimp only [allowance]
    simp only [quarterRadius_eq_mul_pow]
    ring1
  exact (paid.trans_eq scalar).trans_lt (selection.later_accurate (Nat.le_refl selection.stage))

/-- A finite geometric tail cannot enlarge a fixed rational upper bound.

A putative positive gap supplies one positive request. The original
finite quarter-radius search selects a later index contradicting that
gap; no completed value or limiting argument is used.
-/
theorem le_of_later_add_quarterRadius {value bound scale : Fraction.Rational}
    (nonnegative : 0 ≤ scale) (start : Nat)
    (bounded : ∀ index, start ≤ index → value ≤ bound + quarterRadius scale index) :
    value ≤ bound := by
  apply Order.Arithmetic.le_of_not_gt_direct
  intro smaller
  let gap := value - bound
  have gapPositive : 0 < gap := Order.Arithmetic.sub_pos_direct smaller
  have halfPositive : 0 < gap / 2 := Fraction.Order.Field.div_pos_direct gapPositive (by decide)
  let index := firstQuarterBelow scale start (gap / 2)
  have indexLater : start ≤ index := firstQuarterBelow_ge scale start (gap / 2)
  have small : quarterRadius scale index < gap / 2 :=
    firstQuarterBelow_accurate scale nonnegative start (gap / 2) halfPositive
  have below : bound + quarterRadius scale index < bound + gap :=
    Order.Arithmetic.add_lt_add_left_direct (small.trans (Fraction.Order.Field.half_lt_self gapPositive)) bound
  have exactGap : bound + gap = value :=
    (Fraction.Field.add_comm bound gap).trans (_root_.sub_add_cancel value bound)
  exact lt_irrefl value (((bounded index indexLater).trans_lt below).trans_eq exactGap)

end Purelib.Approximation.Rational.Geometric.Search
