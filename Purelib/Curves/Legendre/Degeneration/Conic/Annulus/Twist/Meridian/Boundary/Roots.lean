module

public import Purelib.Curves.Legendre.Degeneration.Conic.Annulus.Twist.Meridian.Boundary
public import Purelib.Riemann.RootContinuation.FixedRootBoxPath.Preparation.Reading
import Purelib.Curves.Legendre.Degeneration.Conic
import Purelib.Curves.Legendre.Degeneration.Conic.Annulus
import Purelib.Curves.Legendre.Degeneration.Conic.Annulus.Twist.Meridian.Cofactor
import Purelib.Curves.Legendre.Degeneration.Conic.Annulus.Twist.Variation
import Purelib.Curves.Legendre.Degeneration.UnitRoot
import Purelib.RootIsolation.SquareRoot.Owner.Transport
import Purelib.Polynomial.Dense.Gaussian.Linear.Translated
import Purelib.Data.Gaussian.Norm.Product
import Purelib.Data.Gaussian.Norm.Power
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Signed roots along meridian transport fixing the large boundary coordinates

The actual parameter, squared phases and original annulus bounds pay a
finite density for this independently constructed conic map. The existing
fixed-box preparer executes its accepted root moves on the given signed
reference and budget. Each cubic Lift consumes the same actual queried
cofactor Owner, including points with zero normalized ordinate. No matrix,
complement or canonical-cycle agreement is an input.
-/

public section

namespace Purelib.Curves.Legendre.Degeneration.Conic.Annulus.Twist.Meridian.largeTransport

open Purelib
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Riemann.RootContinuation
open Purelib.Riemann.Topology.SquareRootContinuationChain (Owner)

variable {site : Fin 2} {parameter : Canonical} (original : Point site parameter)
    (regular : parameter ≠ criticalValue site)
    (bound : Norm.Basic.normSq (parameter - criticalValue site) ≤ (1 / 64 : Fraction.Rational))
    (inside : Contains site parameter original.plus)

include regular bound inside in
/-- The actual recovered base has squared variation density32 on the rational unit interval.

The large-coordinate normalization assigns the product phase to plus and
the radial phase to minus. Their respective densities24 and6, together
with the unchanged parameter density1, pay the bound by the exact half-sum
identity. The original joined phase estimates require no additive law.
-/
theorem base_distance_le (left right : Fraction.Rational)
    (leftInside : FixedRootBoxPath.Inside left) (rightInside : FixedRootBoxPath.Inside right) :
    Norm.Basic.normSq ((largeTransport left original).base - (largeTransport right original).base) ≤
      32 * (right - left) ^ 2 := by
  have scaleDensity (density ceiling gain width : Fraction.Rational)
      (coefficient : density * ceiling = gain) :
      (density * width ^ 2) * ceiling = gain * width ^ 2 :=
    (show (density * width ^ 2) * ceiling = (density * ceiling) * width ^ 2 by ring1).trans
      (congrArg (fun value : Fraction.Rational => value * width ^ 2) coefficient)
  let alpha := Twist.radialParameter site parameter original.plus
  have alphaInside : 0 ≤ alpha ∧ alpha ≤ 1 := Twist.radialParameter_inside bound inside
  have scaledInside (time : Fraction.Rational) (admitted : FixedRootBoxPath.Inside time) :
      FixedRootBoxPath.Inside (time * alpha) :=
    ⟨Arithmetic.mul_nonneg_direct admitted.1 alphaInside.1,
      ((Arithmetic.mul_le_mul_of_nonneg_right_direct admitted.2 alphaInside.1).trans_eq
        (Fraction.Field.one_mul alpha)).trans alphaInside.2⟩
  have alphaSquare : alpha ^ 2 ≤ 1 :=
    (Arithmetic.pow_le_pow_direct alphaInside.1 alphaInside.2 2).trans_eq (by decide +kernel)
  have squaredWidth : 0 ≤ (right - left) ^ 2 := Arithmetic.sq_nonneg_direct _
  have scaleBound {value : Canonical}
      (actual : Norm.Basic.normSq value ≤ 384 * (right * alpha - left * alpha) ^ 2) :
      Norm.Basic.normSq value ≤ 384 * (right - left) ^ 2 := by
    have coefficient := Arithmetic.mul_le_mul_of_nonneg_left_direct alphaSquare
      (by decide +kernel : (0 : Fraction.Rational) ≤ 384)
    have scaled := Arithmetic.mul_le_mul_of_nonneg_right_direct coefficient squaredWidth
    exact actual.trans ((show 384 * (right * alpha - left * alpha) ^ 2 =
      (384 * alpha ^ 2) * (right - left) ^ 2 by ring1).trans_le (scaled.trans_eq (by ring1)))
  have loopClose := Twist.phase_square_distance_le left right leftInside rightInside
  have radialClose := scaleBound (Twist.phase_square_distance_le (left * alpha) (right * alpha)
    (scaledInside left leftInside) (scaledInside right rightInside))
  have conjugateClose := scaleBound (Twist.phase_conjugate_square_distance_le
    (left * alpha) (right * alpha) (scaledInside left leftInside) (scaledInside right rightInside))
  have plusBound : Norm.Basic.normSq original.plus ≤ (1 / 64 : Fraction.Rational) :=
    inside.2.trans_eq (by decide +kernel)
  have minusBound : Norm.Basic.normSq original.minus ≤ (1 / 64 : Fraction.Rational) :=
    (original_minus_bound original regular inside).trans_eq (by decide +kernel)
  have parameterDifference : parameterAt site parameter left - parameterAt site parameter right =
      ((Twist.phase left).value - (Twist.phase right).value) * (parameter - criticalValue site) := by
    calc
      _ = (parameterAt site parameter left - criticalValue site) -
          (parameterAt site parameter right - criticalValue site) := by ring1
      _ = (Twist.phase left).value * (parameter - criticalValue site) -
          (Twist.phase right).value * (parameter - criticalValue site) :=
        congrArg₂ (fun first last : Canonical => first - last)
          (displacement site parameter left) (displacement site parameter right)
      _ = _ := by ring1
  have parameterClose : Norm.Basic.normSq (parameterAt site parameter left - parameterAt site parameter right) ≤
      (right - left) ^ 2 := by
    rewrite [parameterDifference, Norm.Basic.normSq_mul]
    exact (Arithmetic.mul_le_mul_direct
      (Twist.phase_distance_le left right leftInside rightInside) bound (Norm.Basic.normSq_nonneg _)
      (Arithmetic.mul_nonneg_direct (by decide +kernel) squaredWidth)).trans_eq
        ((scaleDensity 64 (1 / 64) 1 (right - left) (by decide +kernel)).trans (Fraction.Field.one_mul _))
  have minusDifference : (largeTransport left original).minus - (largeTransport right original).minus =
      ((Twist.phase (left * alpha)).value ^ 2 - (Twist.phase (right * alpha)).value ^ 2) * original.minus := by
    rewrite [largeTransport_minus, largeTransport_minus]
    change (Twist.phase (left * alpha)).value ^ 2 * original.minus -
      (Twist.phase (right * alpha)).value ^ 2 * original.minus = _
    ring1
  have minusClose : Norm.Basic.normSq ((largeTransport left original).minus - (largeTransport right original).minus) ≤
      6 * (right - left) ^ 2 := by
    rewrite [minusDifference, Norm.Basic.normSq_mul]
    exact (Arithmetic.mul_le_mul_direct radialClose minusBound (Norm.Basic.normSq_nonneg _)
      (Arithmetic.mul_nonneg_direct (by decide +kernel) squaredWidth)).trans_eq
        (scaleDensity 384 (1 / 64) 6 (right - left) (by decide +kernel))
  have loopNorm (time : Fraction.Rational) : Norm.Basic.normSq ((Twist.phase time).value ^ 2) = 1 := by
    rewrite [Norm.Power.normSq_pow, (Twist.phase time).unit]
    decide +kernel
  have conjugateNorm (time : Fraction.Rational) :
      Norm.Basic.normSq (Basic.conj (Twist.phase time).value ^ 2) = 1 := by
    rewrite [Norm.Power.normSq_pow, Norm.Basic.normSq_conj, (Twist.phase time).unit]
    decide +kernel
  have productClose := Norm.Product.difference_le
    (firstLeft := (Twist.phase left).value ^ 2) (lastLeft := (Twist.phase right).value ^ 2)
    (firstRight := Basic.conj (Twist.phase (left * alpha)).value ^ 2)
    (lastRight := Basic.conj (Twist.phase (right * alpha)).value ^ 2)
    loopClose (conjugateNorm (left * alpha)).le (loopNorm right).le conjugateClose
  have productBound : Norm.Basic.normSq
      ((Twist.phase left).value ^ 2 * Basic.conj (Twist.phase (left * alpha)).value ^ 2 -
        (Twist.phase right).value ^ 2 * Basic.conj (Twist.phase (right * alpha)).value ^ 2) ≤
      1536 * (right - left) ^ 2 := productClose.trans_eq (by ring1)
  have plusDifference : (largeTransport left original).plus - (largeTransport right original).plus =
      ((Twist.phase left).value ^ 2 * Basic.conj (Twist.phase (left * alpha)).value ^ 2 -
        (Twist.phase right).value ^ 2 * Basic.conj (Twist.phase (right * alpha)).value ^ 2) * original.plus := by
    rewrite [largeTransport_plus, largeTransport_plus]
    change (Twist.phase left).value ^ 2 * Basic.conj (Twist.phase (left * alpha)).value ^ 2 * original.plus -
      (Twist.phase right).value ^ 2 * Basic.conj (Twist.phase (right * alpha)).value ^ 2 * original.plus = _
    ring1
  have plusClose : Norm.Basic.normSq ((largeTransport left original).plus - (largeTransport right original).plus) ≤
      24 * (right - left) ^ 2 := by
    rewrite [plusDifference, Norm.Basic.normSq_mul]
    have densityNonnegative : (0 : Fraction.Rational) ≤ 1536 :=
      (Fraction.Cast.Order.natCast_pos_direct (Nat.zero_lt_succ 1535)).le
    have factor : (1536 : Fraction.Rational) * (1 / 64) = 24 := by
      change ((1536 : Nat) : Fraction.Rational) * (1 / 64) = 24
      rw [Fraction.Cast.natCast_eq_fromInt]
      decide +kernel
    exact (Arithmetic.mul_le_mul_direct productBound plusBound (Norm.Basic.normSq_nonneg _)
      (Arithmetic.mul_nonneg_direct densityNonnegative squaredWidth)).trans_eq
        (scaleDensity 1536 (1 / 64) 24 (right - left) factor)
  have pairClose := (Norm.Bounds.normSq_add_le_two
    ((largeTransport left original).minus - (largeTransport right original).minus)
    ((largeTransport left original).plus - (largeTransport right original).plus)).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Arithmetic.add_le_add_direct minusClose plusClose) (by decide +kernel))
  have sumClose := (Norm.Bounds.normSq_add_le_two
    (parameterAt site parameter left - parameterAt site parameter right)
    (((largeTransport left original).minus - (largeTransport right original).minus) +
      ((largeTransport left original).plus - (largeTransport right original).plus))).trans
        (Arithmetic.mul_le_mul_of_nonneg_left_direct
          (Arithmetic.add_le_add_direct parameterClose pairClose) (by decide +kernel))
  have scalarBound : 2 * ((right - left) ^ 2 + 2 *
      (6 * (right - left) ^ 2 + 24 * (right - left) ^ 2)) ≤ 128 * (right - left) ^ 2 := by
    have coefficient := Arithmetic.mul_le_mul_of_nonneg_right_direct
      (by decide +kernel : (122 : Fraction.Rational) ≤ 128) squaredWidth
    exact (show 2 * ((right - left) ^ 2 + 2 *
      (6 * (right - left) ^ 2 + 24 * (right - left) ^ 2)) = 122 * (right - left) ^ 2 by ring1).trans_le coefficient
  have baseDifference : ((largeTransport left original).base - (largeTransport right original).base) * 2 =
      (parameterAt site parameter left - parameterAt site parameter right) +
        (((largeTransport left original).minus - (largeTransport right original).minus) +
          ((largeTransport left original).plus - (largeTransport right original).plus)) := by
    calc
      _ = (largeTransport left original).base * 2 - (largeTransport right original).base * 2 := by ring1
      _ = _ := by
        rewrite [(largeTransport left original).base_mul_two, (largeTransport right original).base_mul_two]
        ring1
  apply Arithmetic.le_of_mul_le_mul_right_direct (c := (4 : Fraction.Rational)) _ (by decide +kernel)
  calc
    Norm.Basic.normSq ((largeTransport left original).base - (largeTransport right original).base) * 4 =
        Norm.Basic.normSq (((largeTransport left original).base - (largeTransport right original).base) * 2) := by
      rewrite [Norm.Basic.normSq_mul, show Norm.Basic.normSq (2 : Canonical) = 4 by decide +kernel]
      rfl
    _ = _ := congrArg Norm.Basic.normSq baseDifference
    _ ≤ 128 * (right - left) ^ 2 := sumClose.trans scalarBound
    _ = (32 * (right - left) ^ 2) * 4 := by ring1

include regular bound inside in
/-- Every recovered base retains the original node chart on the same meridian fibre. -/
theorem base_inside (time : Fraction.Rational) :
    (spatialBox site).Contains (largeTransport time original).base :=
  (largeTransport time original).base_inside (parameter_inside bound time)
    (coordinate_inside ((largeTransport_norms time original).1.trans_le inside.2))
    (coordinate_inside ((largeTransport_norms time original).2.trans_le
      (original_minus_bound original regular inside)))

/-- The original affine cofactor on this actual large-coordinate-preserving meridian image. -/
@[expose] def cofactor (time : Fraction.Rational) : Canonical :=
  (unitPolynomial site).eval (largeTransport time original).base

/-- The cofactor is the recovered base minus the same remaining labelled branch. -/
theorem cofactor_eq (time : Fraction.Rational) :
    cofactor original time = (largeTransport time original).base - remainingValue site := by
  unfold cofactor unitPolynomial
  exact Polynomial.Dense.Gaussian.Linear.Translated.translatedCoordinate_eval _ _

include regular bound inside in
/-- The entire actual cofactor image remains nonzero in its original node chart. -/
theorem cofactor_nonzero (time : Fraction.Rational) : cofactor original time ≠ 0 :=
  unit_ne_zero site (base_inside original regular bound inside time)

include regular bound inside in
/-- One original signed reference square pays the full cofactor image's movement. -/
theorem cofactor_movement (time : Fraction.Rational) :
    Norm.Basic.normSq (UnitRoot.seed site ^ 2 - cofactor original time) ≤ 1 / 2 :=
  UnitRoot.variation_bound site (base_inside original regular bound inside time)

include regular bound inside in
/-- The same affine cofactor has the actual recovered base's finite squared variation density. -/
theorem cofactor_distance_le (left right : Fraction.Rational)
    (leftInside : FixedRootBoxPath.Inside left) (rightInside : FixedRootBoxPath.Inside right) :
    Norm.Basic.normSq (cofactor original left - cofactor original right) ≤ 32 * (right - left) ^ 2 := by
  have difference : cofactor original left - cofactor original right =
      (largeTransport left original).base - (largeTransport right original).base := by
    rewrite [cofactor_eq, cofactor_eq]
    ring1
  rewrite [difference]
  exact base_distance_le original regular bound inside left right leftInside rightInside

variable (source : Owner (UnitRoot.seed site ^ 2)) (budget : FixedRootBoxBudget.Budget source)
    (movement : budget.movement = 1 / 2)

/-- The genuine cofactor path uses the supplied original signed source and its unchanged budget.

Node-chart support pays both movement obligations; the actual phase
variation pays density32. The data are consumed by the existing finite
root preparer, with no supplied root-agreement or matrix conclusion.
-/
@[expose] def path : FixedRootBoxPath.PathData budget budget :=
  { point := cofactor original
    nonzero := fun time _ => cofactor_nonzero original regular bound inside time
    firstMovement := fun time _ => by
      have paid := cofactor_movement original regular bound inside time
      rewrite [Norm.Basic.normSq_eq_canonical] at paid
      exact paid.trans_eq movement.symm
    secondMovement := fun time _ => by
      have paid := cofactor_movement original regular bound inside time
      rewrite [Norm.Basic.normSq_eq_canonical] at paid
      exact paid.trans_eq movement.symm
    scale := 32
    scale_nonnegative := by decide +kernel
    variation := fun left right leftInside rightInside => by
      have paid := cofactor_distance_le original regular bound inside left right leftInside rightInside
      rewrite [Norm.Basic.normSq_eq_canonical] at paid
      exact paid }

/-- Prepare the actual cofactor path once using the original finite fixed-box constructor. -/
def prepare :
    (retained : {value : FixedRootBoxPath.PathData budget budget //
      value = path original regular bound inside source budget movement}) ×
    FixedRootBoxPath.Preparation.Result retained.val :=
  let retained := path original regular bound inside source budget movement
  let prepared := FixedRootBoxPath.Preparation.Result.build retained
  ⟨⟨retained, rfl⟩, prepared⟩

/-- Compute the sufficient cofactor subdivision and its two signed endpoint caches.

The plan uses the original meridian cofactor path. Reading it visits one
branch and returns the corresponding complete-preparation query, including
its original Owner and signed-box refinement.
-/
def plan :
    (retained : {value : FixedRootBoxPath.PathData budget budget //
      value = path original regular bound inside source budget movement}) ×
    FixedRootBoxPath.Preparation.Plan retained.val :=
  let retained := path original regular bound inside source budget movement
  ⟨⟨retained, rfl⟩, FixedRootBoxPath.Preparation.Plan.build retained⟩

/-- Read the same exact cofactor function from the constructed meridian path. -/
theorem path_at (time : Fraction.Rational) :
    (path original regular bound inside source budget movement).point time = cofactor original time :=
  (rfl)

variable {actualPath : FixedRootBoxPath.PathData budget budget}
    (factory : actualPath = path original regular bound inside source budget movement)

include factory in
/-- The whole given path factory identifies the original cofactor at each requested time. -/
theorem path_point (time : Fraction.Rational) : actualPath.point time = cofactor original time :=
  (congrArg (fun value : FixedRootBoxPath.PathData budget budget => value.point time) factory).trans
    (path_at original regular bound inside source budget movement time)

/-- Reindex the same queried Owner through its whole cofactor-path factory. -/
def unit (time : Fraction.Rational) (reading : FixedRootBoxPath.Preparation.Reading actualPath time) :
    Owner (cofactor original time) :=
  RootIsolation.SquareRoot.Owner.Transport.castOwnerParameter
    (path_point original regular bound inside source budget movement factory time) reading.owner

/-- The reindexed query retains its actual refinement into the original signed source box. -/
theorem unit_refines (time : Fraction.Rational) (reading : FixedRootBoxPath.Preparation.Reading actualPath time) :
    (unit original regular bound inside source budget movement factory time reading).track.initial.box.Refines
      source.track.initial.box := by
  unfold unit
  rewrite [RootIsolation.SquareRoot.Owner.Transport.castOwnerParameter_initial_box]
  exact reading.refines

/-- Construct the cubic Lift from the same supplied queried cofactor Owner. -/
def liftReading (time : Fraction.Rational) (reading : FixedRootBoxPath.Preparation.Reading actualPath time) :
    Lift (largeTransport time original)
      (unit original regular bound inside source budget movement factory time reading) :=
  Lift.ofUnit (largeTransport time original)
    (unit original regular bound inside source budget movement factory time reading)

/-- Read one retained trace once and lift its actual queried Owner on the same meridian image. -/
def readLift (prepared : FixedRootBoxPath.Preparation.Result actualPath) (time : Fraction.Rational)
    (admitted : FixedRootBoxPath.Inside time) :
    (queried : {value : FixedRootBoxPath.Preparation.Reading actualPath time //
      value = prepared.read time admitted}) ×
    Lift (largeTransport time original)
      (unit original regular bound inside source budget movement factory time queried.val) :=
  let queried := prepared.read time admitted
  ⟨⟨queried, rfl⟩, liftReading original regular bound inside source budget movement factory time queried⟩

end Purelib.Curves.Legendre.Degeneration.Conic.Annulus.Twist.Meridian.largeTransport

end
