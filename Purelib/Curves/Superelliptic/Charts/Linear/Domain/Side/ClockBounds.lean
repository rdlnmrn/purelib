module

public import Purelib.Curves.Superelliptic.Charts.Linear.Domain.Side
public import Purelib.Curves.Superelliptic.Charts.Linear.FaceCone.ChartPath
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Cast
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Rational.Box.Segment
import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-!
# Native clock variation on a whole original reciprocal sector

The denominator is the original maximal signed coordinate of the
conjugate physical path. Its two endpoint values pay the lower bound
throughout a closed nonzero affine interval.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.LinearCharts.ReciprocalSector

open Purelib.Data
open Purelib.Data.Fin.Cyclic.Successor (cyclicSuccessor)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Data.Rat.Bounds.Abs (abs_add_le_direct abs_mul_direct abs_of_nonnegative)
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Box.Square
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} [Curve.Bounds curve] {degree : curve.polynomial.natDegree = 1}

/-- The supplied affine coordinate map commutes with the signed side readback. -/
private theorem signed_affine (first last : Canonical) (side : Fin 4) (time : Rational) :
    sideWeight (Affine.line first (last - first) time).conj side =
      sideWeight first.conj side + time * (sideWeight last.conj side - sideWeight first.conj side) := by
  have real : (Affine.line first (last - first) time).re = first.re + time * (last.re - first.re) := by
    simp only [Affine.line, Gaussian.Basic.add_re, Gaussian.Basic.mul_re, Gaussian.Basic.sub_re,
      Gaussian.Cast.ofCoordinate_re, Gaussian.Cast.ofCoordinate_im]
    ring1
  have imag : (Affine.line first (last - first) time).im = first.im + time * (last.im - first.im) := by
    simp only [Affine.line, Gaussian.Basic.add_im, Gaussian.Basic.mul_im, Gaussian.Basic.sub_im,
      Gaussian.Cast.ofCoordinate_re, Gaussian.Cast.ofCoordinate_im]
    ring1
  by_cases firstSide : side.val = 0
  · have reading : side = 0 := Fin.ext firstSide
    subst side
    change -(-(Affine.line first (last - first) time).im) = -(-first.im) + time * (-(-last.im) - -(-first.im))
    rewrite [imag]
    ring1
  by_cases secondSide : side.val = 1
  · have reading : side = 1 := Fin.ext secondSide
    subst side
    exact real
  by_cases thirdSide : side.val = 2
  · have reading : side = 2 := Fin.ext thirdSide
    subst side
    change -(Affine.line first (last - first) time).im = -first.im + time * (-last.im - -first.im)
    rewrite [imag]
    ring1
  have reading : side = 3 := Fin.ext (by have bound := side.isLt; omega0)
  subst side
  change -(Affine.line first (last - first) time).re = -first.re + time * (-last.re - -first.re)
  rewrite [real]
  ring1

/-- A nonzero point in a closed sector has a positive original maximal signed coordinate. -/
private theorem signed_positive {point : Canonical} {side : Fin 4} (sector : ReciprocalSector side point)
    (nonzero : point ≠ 0) : 0 < sideWeight point.conj side := by
  let maximum := sideWeight point.conj side
  have zero (coordinate : Rational) (upper : coordinate ≤ maximum) (opposite : -coordinate ≤ maximum)
      (nonpositive : maximum ≤ 0) : coordinate = 0 :=
    Basic.le_antisymm _ _ (upper.trans nonpositive)
      ((show (0 : Rational) = -0 by ring1).trans_le
        ((neg_le_neg_direct (opposite.trans nonpositive)).trans_eq (by ring1)))
  have notNonpositive (nonpositive : maximum ≤ 0) : False := by
    have conjugateZero : point.conj = 0 := Gaussian.Basic.ext
      (zero _ sector.2.1 sector.2.2.2 nonpositive)
      (zero _ sector.2.2.1 sector.1 nonpositive)
    have physicalZero := congrArg Canonical.conj conjugateZero
    rewrite [Canonical.conj_conj] at physicalZero
    exact nonzero (physicalZero.trans rfl)
  exact ⟨(Basic.le_total 0 maximum).elim id (fun otherwise => (notNonpositive otherwise).elim), notNonpositive⟩

/-- The chosen side pays one positive lower bound throughout the same original affine restriction. -/
theorem line_signed_lower (first last : Canonical) (side : Fin 4)
    (firstSector : ReciprocalSector side first) (lastSector : ReciprocalSector side last)
    (firstNonzero : first ≠ 0) (lastNonzero : last ≠ 0) (time : UnitParameter) :
    let lower := min (sideWeight first.conj side) (sideWeight last.conj side)
    0 < lower ∧ lower ≤ sideWeight (Affine.line first (last - first) time.val).conj side := by
  let a := sideWeight first.conj side
  let b := sideWeight last.conj side
  have start : min a b ≤ a ∧ a ≤ max a b := ⟨Basic.min_le_left _ _, Basic.le_max_left _ _⟩
  have finish : min a b ≤ b ∧ b ≤ max a b := ⟨Basic.min_le_right _ _, Basic.le_max_right _ _⟩
  refine ⟨Basic.lt_min (signed_positive firstSector firstNonzero) (signed_positive lastSector lastNonzero), ?_⟩
  rewrite [signed_affine]
  exact (Box.coordinate_between start finish time.property).1

/-- The segment between two supplied points of one original closed sector stays in that sector. -/
theorem contains_line (first last : Canonical) (side : Fin 4)
    (firstSector : ReciprocalSector side first) (lastSector : ReciprocalSector side last)
    (time : UnitParameter) : ReciprocalSector side (Affine.line first (last - first) time.val) := by
  let running := Affine.line first (last - first) time.val
  let t := time.val
  have blend (first last : Rational) : first + t * (last - first) = (1 - t) * first + t * last := by ring1
  have compare (direction : Fin 4)
      (firstRead : sideWeight first.conj direction ≤ sideWeight first.conj side)
      (lastRead : sideWeight last.conj direction ≤ sideWeight last.conj side) :
      sideWeight running.conj direction ≤ sideWeight running.conj side := by
    unfold running
    rewrite [signed_affine first last direction, signed_affine first last side]
    rewrite [blend, blend]
    exact add_le_add_direct
      (mul_le_mul_of_nonneg_left_direct firstRead (sub_nonneg_direct time.property.2))
      (mul_le_mul_of_nonneg_left_direct lastRead time.property.1)
  exact ⟨compare 0 firstSector.1 lastSector.1, compare 1 firstSector.2.1 lastSector.2.1,
    compare 2 firstSector.2.2.1 lastSector.2.2.1, compare 3 firstSector.2.2.2 lastSector.2.2.2⟩

/-- A scalar affine coordinate changes by its original endpoint displacement times the clock distance. -/
private theorem affine_abs_sub (first last earlier later : Rational) :
    Fraction.abs ((first + earlier * (last - first)) - (first + later * (last - first))) =
      Fraction.abs (last - first) * Fraction.abs (earlier - later) := by
  have same : (first + earlier * (last - first)) - (first + later * (last - first)) =
      (last - first) * (earlier - later) := by ring1
  rewrite [same, abs_mul_direct]
  rfl

/-- The absolute difference of two normalized unit clocks is paid by both actual numerator and denominator variation. -/
private theorem normalized_clock_abs_le (first last : UnitParameter)
    {firstNumerator lastNumerator firstDenominator lastDenominator lower : Rational}
    {numeratorSlope denominatorSlope delta : Rational}
    (positive : 0 < lower) (floor : lower ≤ firstDenominator)
    (firstRead : first.val * firstDenominator = firstNumerator)
    (lastRead : last.val * lastDenominator = lastNumerator)
    (numerator : Fraction.abs (firstNumerator - lastNumerator) ≤ numeratorSlope * delta)
    (denominator : Fraction.abs (lastDenominator - firstDenominator) ≤ denominatorSlope * delta) :
    Fraction.abs (first.val - last.val) ≤ ((numeratorSlope + denominatorSlope) / lower) * delta := by
  let difference := Fraction.abs (first.val - last.val)
  have firstDenNonneg : 0 ≤ firstDenominator := positive.le.trans floor
  have factored : (first.val - last.val) * firstDenominator =
      (firstNumerator - lastNumerator) + last.val * (lastDenominator - firstDenominator) := by
    rewrite [← firstRead, ← lastRead]
    ring1
  have bounded : difference * lower ≤ (numeratorSlope + denominatorSlope) * delta := calc
    _ ≤ difference * firstDenominator := mul_le_mul_of_nonneg_left_direct floor (abs_nonneg_direct _)
    _ = Fraction.abs ((first.val - last.val) * firstDenominator) := by
      rewrite [abs_mul_direct, abs_of_nonnegative firstDenNonneg]
      rfl
    _ ≤ Fraction.abs (firstNumerator - lastNumerator) +
        Fraction.abs (last.val * (lastDenominator - firstDenominator)) := by
      rewrite [factored]
      exact abs_add_le_direct _ _
    _ ≤ numeratorSlope * delta + denominatorSlope * delta := by
      rewrite [abs_mul_direct, abs_of_nonnegative last.property.1]
      have unit := mul_le_mul_of_nonneg_right_direct last.property.2
        (abs_nonneg_direct (lastDenominator - firstDenominator))
      exact add_le_add_direct numerator
        ((unit.trans_eq (Fraction.Field.one_mul _)).trans denominator)
    _ = _ := by ring1
  apply le_of_mul_le_mul_right_direct _ positive
  calc
    _ ≤ (numeratorSlope + denominatorSlope) * delta := bounded
    _ = ((numeratorSlope + denominatorSlope) / lower * lower) * delta := by
      rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ positive.ne']
      rfl
    _ = _ := by ring1

/-- A sum of two nonnegative scalar factors remains nonnegative. -/
private theorem sum_nonnegative {left right : Rational} (first : 0 ≤ left) (last : 0 ≤ right) :
    0 ≤ left + right :=
  (show (0 : Rational) = 0 + 0 by decide).trans_le (add_le_add_direct first last)

/-- The original signed table vanishes at the reciprocal apex. -/
private theorem weight_zero (side : Fin 4) : sideWeight (0 : Canonical) side = 0 := by
  by_cases first : side.val = 0
  · cases Fin.ext (a := side) (b := 0) first
    decide
  by_cases second : side.val = 1
  · cases Fin.ext (a := side) (b := 1) second
    decide
  by_cases third : side.val = 2
  · cases Fin.ext (a := side) (b := 2) third
    decide
  have last : side = 3 := Fin.ext (by have bound := side.isLt; omega0)
  cases last
  decide

/-- The actual reciprocal apex lies in each of the four original closed sectors. -/
theorem apex_mem (side : Fin 4) : ReciprocalSector side (0 : Canonical) := by
  change Bounds (0 : Canonical) (sideWeight (0 : Canonical) side)
  rewrite [weight_zero side]
  exact ⟨by decide, by decide, by decide, by decide⟩

/-- A symmetric scalar interval bounds the ordinary rational absolute value. -/
private theorem abs_inside {value radius : Rational} (lower : -radius ≤ value)
    (upper : value ≤ radius) : Fraction.abs value ≤ radius := by
  change max value (-value) ≤ radius
  exact Basic.max_le upper ((neg_le_neg_direct lower).trans_eq (by ring1))

/-- Bounded real source coordinates give the exact difference-of-squares estimate. -/
private theorem abs_sq_sub_le {first last radius : Rational}
    (firstBound : Fraction.abs first ≤ radius) (lastBound : Fraction.abs last ≤ radius) :
    Fraction.abs (first ^ 2 - last ^ 2) ≤ (2 * radius) * Fraction.abs (first - last) := by
  have factor : first ^ 2 - last ^ 2 = (first + last) * (first - last) := by ring1
  rewrite [factor, abs_mul_direct]
  exact mul_le_mul_of_nonneg_right_direct
    ((abs_add_le_direct first last).trans ((add_le_add_direct firstBound lastBound).trans_eq (by ring1)))
    (abs_nonneg_direct _)

/-- The actual affine reciprocal quadrance obeys a bound from the retained symmetric square. -/
private theorem quadrance_abs_le (first last : Canonical) {radius : Rational} (nonnegative : 0 ≤ radius)
    (firstInside : (Box.symmetric radius nonnegative).Contains first)
    (lastInside : (Box.symmetric radius nonnegative).Contains last)
    (earlier later : UnitParameter) :
    Fraction.abs (normSq (Affine.line first (last - first) earlier.val) -
      normSq (Affine.line first (last - first) later.val)) ≤
      (2 * radius * (Fraction.abs (last.re - first.re) + Fraction.abs (last.im - first.im))) *
        Fraction.abs (earlier.val - later.val) := by
  let a := Affine.line first (last - first) earlier.val
  let b := Affine.line first (last - first) later.val
  let delta := Fraction.abs (earlier.val - later.val)
  have aInside := Box.contains_line firstInside lastInside earlier.property
  have bInside := Box.contains_line firstInside lastInside later.property
  have real : Fraction.abs (a.re - b.re) = Fraction.abs (last.re - first.re) * delta := by
    have readEarly : a.re = first.re + earlier.val * (last.re - first.re) := signed_affine first last 1 earlier.val
    have readLate : b.re = first.re + later.val * (last.re - first.re) := signed_affine first last 1 later.val
    rewrite [readEarly, readLate]
    exact affine_abs_sub _ _ _ _
  have imag : Fraction.abs (a.im - b.im) = Fraction.abs (last.im - first.im) * delta := by
    have read (time : UnitParameter) : (Affine.line first (last - first) time.val).im =
        first.im + time.val * (last.im - first.im) := by
      have signed := signed_affine first last 0 time.val
      change -(-(Affine.line first (last - first) time.val).im) =
        -(-first.im) + time.val * (-(-last.im) - -(-first.im)) at signed
      repeat rw [neg_neg] at signed
      exact signed
    change Fraction.abs ((Affine.line first (last - first) earlier.val).im -
      (Affine.line first (last - first) later.val).im) = _
    rewrite [read earlier, read later]
    exact affine_abs_sub _ _ _ _
  have qdiff : normSq a - normSq b = (a.re ^ 2 - b.re ^ 2) + (a.im ^ 2 - b.im ^ 2) := by
    unfold normSq
    ring1
  change Fraction.abs (normSq a - normSq b) ≤ _
  rewrite [qdiff]
  calc
    _ ≤ Fraction.abs (a.re ^ 2 - b.re ^ 2) + Fraction.abs (a.im ^ 2 - b.im ^ 2) := abs_add_le_direct _ _
    _ ≤ (2 * radius) * Fraction.abs (a.re - b.re) + (2 * radius) * Fraction.abs (a.im - b.im) :=
      add_le_add_direct
        (abs_sq_sub_le (abs_inside aInside.1 aInside.2.1) (abs_inside bInside.1 bInside.2.1))
        (abs_sq_sub_le (abs_inside aInside.2.2.1 aInside.2.2.2) (abs_inside bInside.2.2.1 bInside.2.2.2))
    _ = _ := by rewrite [real, imag]; unfold delta; ring1

/-- Read the actual supplied side clocks at a point of its original affine restriction. -/
def lineClocks (saved : LinearCharts curve degree) (first last : Canonical) (side : Fin 4)
    (firstInside : (Box.symmetric (reciprocalDomainRadius saved.radius)
      (reciprocalDomainRadius_positive saved.radius_positive).le).Contains first)
    (lastInside : (Box.symmetric (reciprocalDomainRadius saved.radius)
      (reciprocalDomainRadius_positive saved.radius_positive).le).Contains last)
    (sector : ∀ time : UnitParameter, ReciprocalSector side (Affine.line first (last - first) time.val))
    (time : UnitParameter) : UnitParameter × UnitParameter :=
  (saved.locateSmallReciprocalPointOnSide side (Affine.line first (last - first) time.val)
    (Box.contains_line firstInside lastInside time.property) (sector time)).val.2.val

/-- The same original clocks reconstruct the actual affine reading throughout this sector. -/
theorem lineClocks_point (saved : LinearCharts curve degree) (first last : Canonical) (side : Fin 4)
    (firstInside : (Box.symmetric (reciprocalDomainRadius saved.radius)
      (reciprocalDomainRadius_positive saved.radius_positive).le).Contains first)
    (lastInside : (Box.symmetric (reciprocalDomainRadius saved.radius)
      (reciprocalDomainRadius_positive saved.radius_positive).le).Contains last)
    (sector : ∀ time : UnitParameter, ReciprocalSector side (Affine.line first (last - first) time.val))
    (time : UnitParameter) :
    let pair := lineClocks saved first last side firstInside lastInside sector time
    saved.fanPoint side pair.1 pair.2 = Affine.line first (last - first) time.val := by
  let selected := saved.locateSmallReciprocalPointOnSide side (Affine.line first (last - first) time.val)
    (Box.contains_line firstInside lastInside time.property) (sector time)
  let pair := selected.val.2.val
  change saved.fanPoint side pair.1 pair.2 = _
  exact (congrArg (fun index => saved.fanPoint index pair.1 pair.2) selected.property).symm.trans
    selected.val.2.property

/-- The original clocks on a nonzero full affine sector restriction have a computed common rational slope.

The same physical endpoints and bounded sector pay the denominator and
quadrance estimates. Both resulting clocks are the actual selected
native clocks of the entire affine path restriction.
-/
def lineClockBounds (saved : LinearCharts curve degree) (first last : Canonical) (side : Fin 4)
    (firstInside : (Box.symmetric (reciprocalDomainRadius saved.radius)
      (reciprocalDomainRadius_positive saved.radius_positive).le).Contains first)
    (lastInside : (Box.symmetric (reciprocalDomainRadius saved.radius)
      (reciprocalDomainRadius_positive saved.radius_positive).le).Contains last)
    (sector : ∀ time : UnitParameter, ReciprocalSector side (Affine.line first (last - first) time.val))
    (firstNonzero : first ≠ 0) (lastNonzero : last ≠ 0) :
    ChartPath.ClockBounds (lineClocks saved first last side firstInside lastInside sector) := by
  let source := fun time : UnitParameter => Affine.line first (last - first) time.val
  let normal := fun point : Canonical => sideWeight point.conj side
  let tangent := fun point : Canonical => sideWeight point.conj (cyclicSuccessor (by decide) side)
  let lower := min (normal first) (normal last)
  let boxRadius := reciprocalDomainRadius saved.radius
  let qSlope := 2 * boxRadius * (Fraction.abs (last.re - first.re) + Fraction.abs (last.im - first.im))
  let mSlope := Fraction.abs (normal last - normal first)
  let kSlope := Fraction.abs (tangent last - tangent first)
  let radialSlope := (saved.radius * qSlope + mSlope) / lower
  let angularSlope := (mSlope + kSlope + 2 * mSlope) / (2 * lower)
  have firstSector : ReciprocalSector side first := by
    have read := sector ⟨0, by decide, by decide⟩
    change ReciprocalSector side (Affine.line first (last - first) 0) at read
    exact (Affine.line_zero first _ ▸ read)
  have lastSector : ReciprocalSector side last := by
    have read := sector ⟨1, by decide, by decide⟩
    change ReciprocalSector side (Affine.line first (last - first) 1) at read
    exact (Affine.line_one first last ▸ read)
  have floor (time : UnitParameter) : 0 < lower ∧ lower ≤ normal (source time) :=
    line_signed_lower first last side firstSector lastSector firstNonzero lastNonzero time
  have positive := Basic.lt_min (signed_positive firstSector firstNonzero) (signed_positive lastSector lastNonzero)
  have twoPositive := mul_pos_direct (by decide : 0 < (2 : Rational)) positive
  have qSlopeNonnegative : 0 ≤ qSlope :=
    mul_nonneg_direct (mul_nonneg_direct (by decide) (reciprocalDomainRadius_positive saved.radius_positive).le)
      (sum_nonnegative (abs_nonneg_direct _) (abs_nonneg_direct _))
  have radialNonnegative : 0 ≤ radialSlope := Field.div_nonneg_direct
    (sum_nonnegative (mul_nonneg_direct saved.radius_positive.le qSlopeNonnegative) (abs_nonneg_direct _))
    positive.le
  refine ⟨max radialSlope angularSlope, radialNonnegative.trans (Basic.le_max_left _ _), ?_⟩
  intro earlier later
  have read (time : UnitParameter) :
      let pair := lineClocks saved first last side firstInside lastInside sector time
      pair.1.val * normal (source time) = saved.radius * normSq (source time) ∧
        pair.2.val * (2 * normal (source time)) = normal (source time) - tangent (source time) := by
    have nonzero : source time ≠ 0 := by
      intro zero
      have vanished : normal (source time) = 0 :=
        (congrArg (fun point : Canonical => sideWeight point.conj side) zero).trans (weight_zero side)
      exact positive.2 ((floor time).2.trans_eq vanished)
    exact saved.locateSmallReciprocalPointOnSide_weights side (source time)
      (Box.contains_line firstInside lastInside time.property) (sector time) nonzero
  let delta := Fraction.abs (earlier.val - later.val)
  let a := source earlier
  let b := source later
  have variation (position : Fin 4) (firstTime lastTime : UnitParameter) :
      Fraction.abs (sideWeight (source firstTime).conj position - sideWeight (source lastTime).conj position) =
        Fraction.abs (sideWeight last.conj position - sideWeight first.conj position) *
          Fraction.abs (firstTime.val - lastTime.val) := by
    unfold source
    rewrite [signed_affine first last position firstTime.val, signed_affine first last position lastTime.val]
    exact affine_abs_sub _ _ _ _
  have normalForward : Fraction.abs (normal a - normal b) = mSlope * delta := variation side earlier later
  have normalBack : Fraction.abs (normal b - normal a) = mSlope * delta :=
    (Bounds.Abs.abs_sub_comm_direct _ _).trans normalForward
  have tangentForward : Fraction.abs (tangent a - tangent b) = kSlope * delta :=
    variation (cyclicSuccessor (by decide) side) earlier later
  have radialNumerator :
      Fraction.abs (saved.radius * normSq a - saved.radius * normSq b) ≤ saved.radius * qSlope * delta := by
    have factor : saved.radius * normSq a - saved.radius * normSq b = saved.radius * (normSq a - normSq b) := by ring1
    rewrite [factor, abs_mul_direct, abs_of_nonnegative saved.radius_positive.le]
    exact (mul_le_mul_of_nonneg_left_direct (quadrance_abs_le first last _ firstInside lastInside earlier later)
      saved.radius_positive.le).trans_eq (by ring1)
  have angularNumerator :
      Fraction.abs ((normal a - tangent a) - (normal b - tangent b)) ≤ (mSlope + kSlope) * delta := by
    have factor : (normal a - tangent a) - (normal b - tangent b) =
        (normal a - normal b) + -(tangent a - tangent b) := by
      ring1
    rewrite [factor]
    refine (abs_add_le_direct _ _).trans_eq ?_
    rewrite [Bounds.Abs.abs_neg_direct, normalForward, tangentForward]
    ring1
  have angularDenominator : Fraction.abs (2 * normal b - 2 * normal a) ≤ (2 * mSlope) * delta := by
    have factor : 2 * normal b - 2 * normal a = 2 * (normal b - normal a) := by ring1
    rewrite [factor, abs_mul_direct, abs_of_nonnegative (by decide : 0 ≤ (2 : Rational)), normalBack]
    exact (show (2 : Rational) * (mSlope * delta) = 2 * mSlope * delta by ring1).le
  have radialBound := normalized_clock_abs_le _ _ positive (floor earlier).2
    (read earlier).1 (read later).1 radialNumerator normalBack.le
  have angularBound := normalized_clock_abs_le _ _ twoPositive
    (mul_le_mul_of_nonneg_left_direct (floor earlier).2 (by decide))
    (read earlier).2 (read later).2 angularNumerator angularDenominator
  exact ⟨radialBound.trans (mul_le_mul_of_nonneg_right_direct (Basic.le_max_left _ _) (abs_nonneg_direct _)),
    angularBound.trans (mul_le_mul_of_nonneg_right_direct (Basic.le_max_right _ _) (abs_nonneg_direct _))⟩

end Purelib.Curves.Superelliptic.Charts.Infinity.LinearCharts.ReciprocalSector
