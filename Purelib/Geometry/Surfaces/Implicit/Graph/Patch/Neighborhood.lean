module

public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch
import Purelib.Geometry.Surfaces.Implicit.ValueRange.Bisection
import Purelib.Geometry.Space.Box.Clearance
import Purelib.Algebra.FiniteSum.Fin.Rational
import Purelib.Data.Rat.Dyadic.Power
import Purelib.Data.Rat.Dyadic.PowerCeiling
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Interval.Arithmetic.Width
import Purelib.Tactic.Ring

/-! # A quantitative graph neighborhood from a paid rational anchor -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.Patch

open Purelib.Algebra.FiniteSum.Fin.Rational (maximum le_maximum)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Data.Rat.Bounds.Abs (abs_of_nonnegative abs_of_nonpositive abs_pos_direct)
open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate (Sparse)

variable {equation : Sparse Rational 3} {outer : Box} {point : Fin 3 → Rational} {normal : Fin 3}

/-- The outer coordinate magnitude bounds the secant's original variation coefficient. -/
private def secantCoefficient (equation : Sparse Rational 3) (outer : Box) (normal : Fin 3) : Rational :=
  equation.secantWidthCoefficient (maximum fun axis => (outer.axis axis).magnitude) normal

/-- The original secant variation coefficient is nonnegative. -/
private theorem secantCoefficient_nonneg (equation : Sparse Rational 3) (outer : Box) (normal : Fin 3) :
    0 ≤ secantCoefficient equation outer normal := by
  let radius := maximum (fun axis => (outer.axis axis).magnitude)
  have nonnegative : 0 ≤ radius :=
    ((outer.axis 0).magnitude_nonneg).trans (le_maximum _ 0)
  exact (equation.secantWidthCoefficient_order normal nonnegative
    (show radius ≤ radius from le_rfl)).1

/-- The denominator pays twice the largest half-width times the original secant coefficient. -/
private def scale (equation : Sparse Rational 3) (outer : Box) (normal : Fin 3) : Rational :=
  2 * secantCoefficient equation outer normal + 1

/-- The original slope scale is strictly positive. -/
private theorem scale_pos (equation : Sparse Rational 3) (outer : Box) (normal : Fin 3) :
    0 < scale equation outer normal :=
  Arithmetic.add_pos_of_nonneg_of_pos_direct
    (Arithmetic.mul_nonneg_direct (by decide +kernel) (secantCoefficient_nonneg equation outer normal))
    (by decide +kernel)

/-- Half the absolute derivative reading at the original point. -/
private def slopeFloor (equation : Sparse Rational 3) (point : Fin 3 → Rational) (normal : Fin 3) : Rational :=
  Fraction.abs ((equation.coordinateDerivative normal).eval point) / 2

/-- A nonzero original derivative gives a positive slope floor. -/
private theorem slopeFloor_pos (regular : (equation.coordinateDerivative normal).eval point ≠ 0) :
    0 < slopeFloor equation point normal :=
  Field.div_pos_direct (abs_pos_direct regular) (by decide +kernel)

/-- A rational half-height small enough to retain the normal secant orientation. -/
private def height (equation : Sparse Rational 3) (outer : Box) (point : Fin 3 → Rational)
    (normal : Fin 3) : Rational :=
  min (outer.clearance point) (slopeFloor equation point normal / scale equation outer normal)

/-- Both the original box room and the nonzero derivative allow a positive half-height. -/
private theorem height_pos (inside : outer.StrictContains point)
    (regular : (equation.coordinateDerivative normal).eval point ≠ 0) :
    0 < height equation outer point normal :=
  Basic.lt_min (Box.clearance_pos inside)
    (Field.div_pos_direct (slopeFloor_pos regular) (scale_pos equation outer normal))

/-- The normal half-height and secant floor determine the permitted original residual. -/
public def neighborhoodResidualLimit (equation : Sparse Rational 3) (outer : Box) (point : Fin 3 → Rational)
    (normal : Fin 3) : Rational :=
  height equation outer point normal * slopeFloor equation point normal

/-- The half-height times the secant floor is strictly positive at an interior regular anchor. -/
private theorem neighborhoodResidualLimit_pos (inside : outer.StrictContains point)
    (regular : (equation.coordinateDerivative normal).eval point ≠ 0) :
    0 < neighborhoodResidualLimit equation outer point normal :=
  Arithmetic.mul_pos_direct (height_pos inside regular) (slopeFloor_pos regular)

/-- An exact rational zero pays the computed residual comparison at any nonzero derivative. -/
public theorem zero_pays_neighborhood (inside : outer.StrictContains point)
    (regular : (equation.coordinateDerivative normal).eval point ≠ 0) (zero : equation.eval point = 0) :
    Fraction.abs (equation.eval point) < neighborhoodResidualLimit equation outer point normal := by
  rw [zero, show Fraction.abs (0 : Rational) = 0 by decide +kernel]
  exact neighborhoodResidualLimit_pos inside regular

/-- The leftover endpoint margin pays the original face enclosure after the anchor residual. -/
private def endpointMargin (equation : Sparse Rational 3) (outer : Box) (point : Fin 3 → Rational)
    (normal : Fin 3) : Rational :=
  neighborhoodResidualLimit equation outer point normal - Fraction.abs (equation.eval point)

/-- Choose the dyadic transverse depth needed for both opposing face ranges. -/
public def neighborhoodDepth (equation : Sparse Rational 3) (outer : Box) (point : Fin 3 → Rational)
    (normal : Fin 3) : Nat :=
  ValueRange.sufficientDepth equation outer (endpointMargin equation outer point normal)

/-- The original normal half-height stays fixed, and the transverse axes shrink at the dyadic rate. -/
private def axisRadius (outer : Box) (high : Rational) (normal : Fin 3) (depth : Nat) (axis : Fin 3) :
    Rational :=
  if axis = normal then high else min high (((1 / 2 : Rational) ^ depth * (outer.axis axis).width) / 2)

/-- Every chosen axis half-width is positive in the certified neighborhood. -/
private theorem axisRadius_pos (inside : outer.StrictContains point)
    (regular : (equation.coordinateDerivative normal).eval point ≠ 0) (depth : Nat) (axis : Fin 3) :
    0 < axisRadius outer (height equation outer point normal) normal depth axis := by
  unfold axisRadius
  by_cases same : axis = normal
  · rw [ite_eq_left same]
    exact height_pos inside regular
  · rw [ite_eq_right same]
    apply Basic.lt_min (height_pos inside regular)
    exact Field.div_pos_direct (Arithmetic.mul_pos_direct
      (Arithmetic.pow_pos_direct (by decide +kernel : (0 : Rational) < 1 / 2) depth)
      (Interval.Bounds.width_pos ((inside axis).1.trans (inside axis).2))) (by decide +kernel)

/-- The exact half-width on every axis is at most the common normal half-height. -/
private theorem axisRadius_le_height (equation : Sparse Rational 3) (outer : Box) (point : Fin 3 → Rational)
    (normal : Fin 3) (depth : Nat) (axis : Fin 3) :
    axisRadius outer (height equation outer point normal) normal depth axis ≤ height equation outer point normal := by
  unfold axisRadius
  by_cases same : axis = normal
  · rw [ite_eq_left same]
  · rw [ite_eq_right same]
    exact Basic.min_le_left _ _

/-- The half-height on the original normal axis is independent of the transverse depth. -/
private theorem axisRadius_normal (equation : Sparse Rational 3) (outer : Box) (point : Fin 3 → Rational)
    (normal : Fin 3) (depth : Nat) :
    axisRadius outer (height equation outer point normal) normal depth normal = height equation outer point normal := by
  unfold axisRadius
  exact ite_eq_left rfl

/-- A proper rational box centered on the original point, with a fixed normal half-height. -/
public def neighborhoodBox (inside : outer.StrictContains point)
    (regular : (equation.coordinateDerivative normal).eval point ≠ 0) (depth : Nat) : Box :=
  let high := height equation outer point normal
  ⟨fun axis =>
    let r := axisRadius outer high normal depth axis
    let positive := axisRadius_pos inside regular depth axis
    ⟨point axis - r, point axis + r, by
      have below := Arithmetic.sub_le_sub_left_direct positive.le (point axis)
      have above := Arithmetic.add_le_add_direct (show point axis ≤ point axis from le_rfl) positive.le
      rw [show point axis - 0 = point axis by ring1] at below
      rw [add_zero] at above
      exact below.trans above⟩⟩

/-- The original point lies in the strict interior of the chosen neighborhood. -/
public theorem neighborhoodBox_inside (inside : outer.StrictContains point)
    (regular : (equation.coordinateDerivative normal).eval point ≠ 0) (depth : Nat) :
    (neighborhoodBox inside regular depth).StrictContains point := by
  intro axis
  let r := axisRadius outer (height equation outer point normal) normal depth axis
  have positive : 0 < r := axisRadius_pos inside regular depth axis
  change point axis - r < point axis ∧ point axis < point axis + r
  have lower := Arithmetic.add_lt_add_left_direct (Arithmetic.neg_lt_neg_direct positive) (point axis)
  rw [neg_zero, add_zero, ← Fraction.Arithmetic.sub_eq_add_neg_direct] at lower
  have upper := Arithmetic.add_lt_add_left_direct positive (point axis)
  rw [add_zero] at upper
  exact ⟨lower, upper⟩

/-- A later transverse depth selects a subbox of an earlier neighborhood of the same anchor. -/
public theorem neighborhoodBox_refines_of_depth_le (inside : outer.StrictContains point)
    (regular : (equation.coordinateDerivative normal).eval point ≠ 0) {earlier later : Nat}
    (ordered : earlier ≤ later) :
    (neighborhoodBox inside regular later).Refines (neighborhoodBox inside regular earlier) := by
  intro axis
  let high := height equation outer point normal
  have radii : axisRadius outer high normal later axis ≤ axisRadius outer high normal earlier axis := by
    unfold axisRadius
    by_cases same : axis = normal
    · rw [ite_eq_left same, ite_eq_left same]
    · rw [ite_eq_right same, ite_eq_right same]
      have shrink := Arithmetic.mul_le_mul_of_nonneg_right_direct
        (Dyadic.Power.halfPow_antitone ordered) (outer.axis axis).width_nonneg
      exact Basic.le_min (Basic.min_le_left _ _)
        ((Basic.min_le_right _ _).trans (Field.divide_mono shrink (by decide +kernel)))
  exact ⟨Arithmetic.sub_le_sub_left_direct radii (point axis),
    Arithmetic.add_le_add_direct le_rfl radii⟩

/-- The original enclosing box contains the complete chosen graph neighborhood. -/
public theorem neighborhoodBox_refines (inside : outer.StrictContains point)
    (regular : (equation.coordinateDerivative normal).eval point ≠ 0) (depth : Nat) :
    (neighborhoodBox inside regular depth).Refines outer := by
  intro axis
  let r := axisRadius outer (height equation outer point normal) normal depth axis
  have fits : r ≤ outer.axisClearance point axis :=
    (axisRadius_le_height equation outer point normal depth axis).trans
      ((Basic.min_le_left _ _).trans (outer.clearance_le_axisClearance point axis))
  change (outer.axis axis).lower ≤ point axis - r ∧ point axis + r ≤ (outer.axis axis).upper
  have lower := Arithmetic.sub_le_sub_left_direct (fits.trans (Basic.min_le_left _ _)) (point axis)
  have upper := Arithmetic.add_le_add_direct (show point axis ≤ point axis from le_rfl)
    (fits.trans (Basic.min_le_right _ _))
  exact ⟨(show (outer.axis axis).lower = point axis - (point axis - (outer.axis axis).lower) by ring1).trans_le lower,
    upper.trans_eq (by ring1)⟩

/-- Each retained neighborhood width is twice its chosen original half-width. -/
private theorem neighborhoodBox_width (inside : outer.StrictContains point)
    (regular : (equation.coordinateDerivative normal).eval point ≠ 0) (depth : Nat) (axis : Fin 3) :
    ((neighborhoodBox inside regular depth).axis axis).width =
      2 * axisRadius outer (height equation outer point normal) normal depth axis := by
  unfold Interval.Bounds.width neighborhoodBox
  dsimp only
  ring1

/-- The computed normal half-height bounds the width of the original secant bank. -/
private theorem neighborhood_secant_width (inside : outer.StrictContains point)
    (regular : (equation.coordinateDerivative normal).eval point ≠ 0) (depth : Nat)
    (secants : AxisSecants equation (neighborhoodBox inside regular depth) normal) :
    secants.range.width ≤ slopeFloor equation point normal := by
  let inner := neighborhoodBox inside regular depth
  let cap := height equation outer point normal
  let radius := maximum (fun axis => (outer.axis axis).magnitude)
  have refines := neighborhoodBox_refines inside regular depth
  have magnitude (axis : Fin 3) : (inner.axis axis).magnitude ≤ radius := by
    apply (Basic.max_le ?_ ?_).trans (le_maximum _ axis)
    · exact (Arithmetic.neg_le_neg_direct (refines axis).1).trans (Basic.le_max_left _ _)
    · exact (refines axis).2.trans (Basic.le_max_right _ _)
  have widths (axis : Fin 3) : (inner.axis axis).width ≤ 2 * cap :=
    (neighborhoodBox_width inside regular depth axis).trans_le
      (Arithmetic.mul_le_mul_of_nonneg_left_direct (axisRadius_le_height equation outer point normal depth axis)
        (by decide +kernel))
  have paid : cap * scale equation outer normal ≤ slopeFloor equation point normal :=
    (Field.le_div_iff_pos (scale_pos equation outer normal)).mp (Basic.min_le_right _ _)
  have first : secants.range.width ≤ secantCoefficient equation outer normal * (2 * cap) := by
    rw [secants.range_eq]
    exact equation.encloseSecant_width_le inner.axis normal magnitude widths
  have factor : 2 * secantCoefficient equation outer normal ≤ scale equation outer normal := by
    have bump := Arithmetic.add_le_add_direct (show 2 * secantCoefficient equation outer normal ≤
      2 * secantCoefficient equation outer normal from le_rfl) (by decide +kernel : (0 : Rational) ≤ 1)
    rw [add_zero] at bump
    exact bump
  calc
    _ ≤ secantCoefficient equation outer normal * (2 * cap) := first
    _ = cap * (2 * secantCoefficient equation outer normal) := by ring1
    _ ≤ cap * scale equation outer normal :=
      Arithmetic.mul_le_mul_of_nonneg_left_direct factor (height_pos inside regular).le
    _ ≤ _ := paid

/-- The secant range in the computed neighborhood has at least half the magnitude of the original derivative. -/
private def neighborhood_orientation (inside : outer.StrictContains point)
    (regular : (equation.coordinateDerivative normal).eval point ≠ 0) (depth : Nat)
    (secants : AxisSecants equation (neighborhoodBox inside regular depth) normal) :
    {sign : StrictSign secants.range // slopeFloor equation point normal ≤ sign.margin} := by
  let derivative := (equation.coordinateDerivative normal).eval point
  let floor := slopeFloor equation point normal
  have contains := secants.derivative_contains (neighborhoodBox_inside inside regular depth).contains
  have width := neighborhood_secant_width inside regular depth secants
  have tight : floor + floor = Fraction.abs derivative := by
    change Fraction.abs derivative / 2 + Fraction.abs derivative / 2 = Fraction.abs derivative
    calc
      _ = (Fraction.abs derivative / 2) * 2 := by ring1
      _ = _ := Fraction.Field.div_mul_cancel_of_ne _ _ (by decide +kernel)
  exact if positive : 0 ≤ derivative then by
    have reading := tight.trans (abs_of_nonnegative positive)
    have fromWidth : floor ≤ derivative - secants.range.width := by
      have same : floor = derivative - floor :=
        ((congrArg (fun val => val - floor) reading).symm.trans (by ring1)).symm
      exact same.trans_le (Arithmetic.sub_le_sub_left_direct width derivative)
    have fromInterval : derivative - secants.range.width ≤ secants.range.lower := by
      have diff := Arithmetic.sub_le_sub_right_direct contains.2 secants.range.width
      exact diff.trans_eq (by unfold Interval.Bounds.width; ring1)
    have paid := fromWidth.trans fromInterval
    have strict := (slopeFloor_pos regular).trans_le paid
    exact ⟨.positive strict, paid.trans_eq (StrictSign.margin_positive strict).symm⟩
  else by
    have negative := (Basic.le_total derivative 0).resolve_right positive
    have reading := tight.trans (abs_of_nonpositive negative)
    have floorBound : derivative + secants.range.width ≤ -floor := by
      have packed := Arithmetic.add_le_add_direct (show derivative ≤ derivative from le_rfl) width
      apply packed.trans_eq
      have original : derivative = -(floor + floor) := by rw [reading, neg_neg]
      rw [original]
      ring1
    have fromInterval : secants.range.upper ≤ derivative + secants.range.width := by
      have high := Arithmetic.add_le_add_right_direct contains.1 secants.range.width
      exact (show secants.range.upper = secants.range.lower + secants.range.width by
        unfold Interval.Bounds.width
        ring1).trans_le high
    have paid := Arithmetic.neg_le_neg_direct (fromInterval.trans floorBound)
    rw [neg_neg] at paid
    have strict := Arithmetic.neg_lt_neg_direct ((slopeFloor_pos regular).trans_le paid)
    rw [neg_neg, neg_zero] at strict
    exact ⟨.negative strict, paid.trans_eq (StrictSign.margin_negative strict).symm⟩

/-- Shrinking the transverse widths pays the original enclosure width on either actual opposing face. -/
private theorem neighborhood_face_width (inside : outer.StrictContains point)
    (regular : (equation.coordinateDerivative normal).eval point ≠ 0) {depth : Nat} {margin : Rational}
    (positive : 0 < margin) (enough : ValueRange.sufficientDepth equation outer margin ≤ depth)
    (upper : Bool) :
    (equation.enclose ((neighborhoodBox inside regular depth).face normal upper).axis).width < margin := by
  let inner := neighborhoodBox inside regular depth
  let face := inner.face normal upper
  let lower := fun axis => (face.axis axis).lower
  let higher := fun axis => (face.axis axis).upper
  have first := (inner.face_contains_iff normal upper lower).mp
    (fun axis => ⟨le_rfl, (face.axis axis).valid⟩)
  have last := (inner.face_contains_iff normal upper higher).mp
    (fun axis => ⟨(face.axis axis).valid, le_rfl⟩)
  have face_refines (axis : Fin 3) : (face.axis axis).Refines (inner.axis axis) :=
    ⟨(first.1 axis).1, (last.1 axis).2⟩
  have bounded (axis : Fin 3) : (face.axis axis).Refines (outer.axis axis) ∧
      (face.axis axis).width ≤ (1 / 2 : Rational) ^ depth * (outer.axis axis).width := by
    have refines := neighborhoodBox_refines inside regular depth
    refine ⟨⟨(refines axis).1.trans (face_refines axis).1, (face_refines axis).2.trans (refines axis).2⟩, ?_⟩
    by_cases same : axis = normal
    · subst axis
      change higher normal - lower normal ≤ _
      rw [first.2, last.2, sub_self]
      exact Arithmetic.mul_nonneg_direct (Arithmetic.pow_nonneg_direct (by decide +kernel) depth)
        (outer.axis normal).width_nonneg
    · have width : (face.axis axis).width ≤ (inner.axis axis).width :=
        Arithmetic.sub_le_sub_direct (face_refines axis).2 (face_refines axis).1
      refine width.trans ?_
      rw [neighborhoodBox_width inside regular depth axis]
      let budget := (1 / 2 : Rational) ^ depth * (outer.axis axis).width
      have pay : axisRadius outer (height equation outer point normal) normal depth axis ≤ budget / 2 := by
        unfold axisRadius
        rw [ite_eq_right same]
        exact Basic.min_le_right _ _
      exact (Arithmetic.mul_le_mul_of_nonneg_left_direct pay (by decide +kernel : (0 : Rational) ≤ 2)).trans_eq
        ((mul_comm _ _).trans (Fraction.Field.div_mul_cancel_of_ne budget 2 (by decide +kernel)))
  exact ValueRange.enclose_width_lt_of_widths positive
    (fun axis => (bounded axis).1) enough (fun axis => (bounded axis).2)

/-- A signed secant pays its retained slope floor times the original axis displacement. -/
public theorem oriented_gap_floor {box : Box} {fiber : Fiber box}
    (secants : AxisSecants equation box fiber.direction) (sign : StrictSign secants.range)
    {first last : Rational} (firstInside : (box.axis fiber.direction).Contains first)
    (lastInside : (box.axis fiber.direction).Contains last) (order : first ≤ last) :
    (last - first) * sign.margin ≤
      secants.orientedEval (fiber := fiber) sign last - secants.orientedEval (fiber := fiber) sign first := by
  obtain ⟨slope, bounded, reads⟩ := secants.factor (fiber := fiber) firstInside lastInside
  have gap := Arithmetic.sub_nonneg_direct order
  cases sign with
  | positive lower =>
    rw [StrictSign.margin_positive lower, secants.orientedEval_positive lower, secants.orientedEval_positive lower,
      reads]
    exact Arithmetic.mul_le_mul_of_nonneg_left_direct bounded.1 gap
  | negative upper =>
    rw [StrictSign.margin_negative upper, secants.orientedEval_negative upper, secants.orientedEval_negative upper,
      show -equation.eval (fiber.point last) - -equation.eval (fiber.point first) =
        -(equation.eval (fiber.point last) - equation.eval (fiber.point first)) by ring1,
      reads, show -((last - first) * slope) = (last - first) * -slope by ring1]
    exact Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.neg_le_neg_direct bounded.2) gap

/-- Use the original anchor's transverse coordinates in the computed neighborhood. -/
private def centerFiber (inside : outer.StrictContains point)
    (regular : (equation.coordinateDerivative normal).eval point ≠ 0) (depth : Nat) :
    Fiber (neighborhoodBox inside regular depth) :=
  ⟨normal, point, fun axis _ => (neighborhoodBox_inside inside regular depth).contains axis⟩

/-- The chosen normal interval pays the opposing endpoint comparisons at the actual center fiber. -/
private theorem neighborhood_endpoint_values (inside : outer.StrictContains point)
    (regular : (equation.coordinateDerivative normal).eval point ≠ 0)
    (depth : Nat) (secants : AxisSecants equation (neighborhoodBox inside regular depth) normal)
    (sign : StrictSign secants.range) (floor : slopeFloor equation point normal ≤ sign.margin) :
    let inner := neighborhoodBox inside regular depth
    let fiber := centerFiber inside regular depth
    let read := secants.orientedEval (fiber := fiber) sign
    let margin := endpointMargin equation outer point normal
    read (inner.axis normal).lower ≤ -margin ∧ margin ≤ read (inner.axis normal).upper := by
  let inner := neighborhoodBox inside regular depth
  let fiber := centerFiber inside regular depth
  let read := secants.orientedEval (fiber := fiber) sign
  let h := height equation outer point normal
  have hPositive : 0 < h := height_pos inside regular
  have lower_eq : (inner.axis normal).lower = point normal - h := by
    dsimp only [inner, neighborhoodBox]
    rw [axisRadius_normal]
  have upper_eq : (inner.axis normal).upper = point normal + h := by
    dsimp only [inner, neighborhoodBox]
    rw [axisRadius_normal]
  have center := neighborhoodBox_inside inside regular depth normal
  have read_center : equation.eval (fiber.point (point normal)) = equation.eval point := by
    apply equation.eval_congr
    intro axis
    by_cases same : axis = normal
    · subst axis
      exact fiber.point_direction _
    · exact fiber.point_transverse _ _ same
  let value := equation.eval point
  let residual := Fraction.abs value
  let limit := neighborhoodResidualLimit equation outer point normal
  have safe : -residual ≤ read (point normal) ∧ read (point normal) ≤ residual := by
    have first : value ≤ residual := Basic.le_max_left _ _
    have last : -value ≤ residual := Basic.le_max_right _ _
    cases sign with
    | positive positive =>
      have same := (secants.orientedEval_positive (fiber := fiber) positive (point normal)).trans read_center
      exact ⟨(Arithmetic.neg_le_neg_direct last).trans_eq ((neg_neg _).trans same.symm), same.trans_le first⟩
    | negative negative =>
      have same := (secants.orientedEval_negative (fiber := fiber) negative (point normal)).trans
        (congrArg Neg.neg read_center)
      exact ⟨(Arithmetic.neg_le_neg_direct first).trans_eq same.symm, same.trans_le last⟩
  have paid : limit ≤ h * sign.margin :=
    Arithmetic.mul_le_mul_of_nonneg_left_direct floor hPositive.le
  have first := oriented_gap_floor (fiber := fiber) secants sign
    ⟨le_rfl, (inner.axis normal).valid⟩ ⟨center.1.le, center.2.le⟩ center.1.le
  have last := oriented_gap_floor (fiber := fiber) secants sign
    ⟨center.1.le, center.2.le⟩ ⟨(inner.axis normal).valid, le_rfl⟩ center.2.le
  change (point normal - (inner.axis normal).lower) * sign.margin ≤ read (point normal) -
    read (inner.axis normal).lower at first
  change ((inner.axis normal).upper - point normal) * sign.margin ≤ read (inner.axis normal).upper -
    read (point normal) at last
  have leftGap : point normal - (point normal - h) = h := by ring1
  have rightGap : point normal + h - point normal = h := by ring1
  rw [lower_eq, leftGap, ← lower_eq] at first
  rw [upper_eq, rightGap, ← upper_eq] at last
  let lower := read (inner.axis normal).lower
  let upper := read (inner.axis normal).upper
  let sample := read (point normal)
  have below : lower ≤ sample - limit := by
    have sub := Arithmetic.sub_le_sub_left_direct (paid.trans first) sample
    exact (show lower = sample - (sample - lower) by ring1).trans_le sub
  have above : limit + sample ≤ upper :=
    (Arithmetic.add_le_add_right_direct (paid.trans last) sample).trans_eq (by ring1)
  have lowerRead := (Arithmetic.sub_le_sub_right_direct safe.2 limit)
  have upperRead := Arithmetic.add_le_add_direct (show limit ≤ limit from le_rfl) safe.1
  refine ⟨below.trans (lowerRead.trans_eq ?_), ?_⟩
  · change residual - limit = -(limit - residual)
    ring1
  · exact (show endpointMargin equation outer point normal = limit + -residual by
      change limit - residual = limit + -residual
      ring1).trans_le (upperRead.trans above)

/-- An enclosed sample below a negative margin excludes zero if the whole retained range is narrower. -/
private theorem negative_of_reading {range : Interval.Bounds} {sample margin : Rational}
    (inside : range.Contains sample) (paid : sample ≤ -margin) (width : range.width < margin) :
    range.upper < 0 := by
  calc
    _ = range.lower + range.width := by unfold Interval.Bounds.width; ring1
    _ ≤ sample + range.width := Arithmetic.add_le_add_right_direct inside.1 _
    _ < sample + margin := Arithmetic.add_lt_add_left_direct width _
    _ ≤ -margin + margin := Arithmetic.add_le_add_right_direct paid _
    _ = 0 := by ring1

/-- An enclosed sample above a positive margin excludes zero if the whole retained range is narrower. -/
private theorem positive_of_reading {range : Interval.Bounds} {sample margin : Rational}
    (inside : range.Contains sample) (paid : margin ≤ sample) (width : range.width < margin) :
    0 < range.lower := by
  calc
    _ = margin - margin := by ring1
    _ < margin - range.width := by
      rw [Fraction.Arithmetic.sub_eq_add_neg_direct, Fraction.Arithmetic.sub_eq_add_neg_direct]
      exact Arithmetic.add_lt_add_left_direct (Arithmetic.neg_lt_neg_direct width) _
    _ ≤ sample - range.width := Arithmetic.sub_le_sub_right_direct paid _
    _ ≤ range.upper - range.width := Arithmetic.sub_le_sub_right_direct inside.2 _
    _ = _ := by unfold Interval.Bounds.width; ring1

/-- Construct the graph using the exact opposing face widths and the original residual margin. -/
private def ofFaceWidths (inside : outer.StrictContains point)
    (regular : (equation.coordinateDerivative normal).eval point ≠ 0) (depth : Nat)
    (paid : ∀ upper : Bool,
      (equation.enclose ((neighborhoodBox inside regular depth).face normal upper).axis).width <
        endpointMargin equation outer point normal) :
    Patch equation (neighborhoodBox inside regular depth) normal := by
  let inner := neighborhoodBox inside regular depth
  let tests := PatchTests.ofEquation equation inner normal
  let fiber := centerFiber inside regular depth
  let secants := tests.secants normal
  obtain ⟨sign, floor⟩ := neighborhood_orientation inside regular depth secants
  let margin := endpointMargin equation outer point normal
  have kept := neighborhood_endpoint_values inside regular depth secants sign floor
  have onFace (upper : Bool) : (inner.face normal upper).Contains (fiber.point (inner.endpoint normal upper)) :=
    (inner.face_contains_iff normal upper _).mpr
      ⟨fiber.point_inside (inner.endpoint_contains normal upper), fiber.point_direction _⟩
  have lowerRead := tests.lower.contains (onFace false)
  have upperRead := tests.upper.contains (onFace true)
  have lowerWidth : tests.lower.range.width < margin := by
    rw [tests.lower.range_eq]
    exact paid false
  have upperWidth : tests.upper.range.width < margin := by
    rw [tests.upper.range_eq]
    exact paid true
  have lower :
      secants.orientedEval (fiber := fiber) sign (inner.endpoint normal false) ≤ -margin := by
    rw [inner.endpoint_lower]
    exact kept.1
  have upper : margin ≤ secants.orientedEval (fiber := fiber) sign (inner.endpoint normal true) := by
    rw [inner.endpoint_upper]
    exact kept.2
  refine ⟨tests, sign, ?_, ?_⟩
  · cases sign with
    | positive positive =>
      rw [secants.orientedEval_positive (fiber := fiber) positive (inner.endpoint normal false)] at lower
      exact negative_of_reading lowerRead lower lowerWidth
    | negative negative =>
      rw [secants.orientedEval_negative (fiber := fiber) negative (inner.endpoint normal false)] at lower
      have paid := Arithmetic.neg_le_neg_direct lower
      rw [neg_neg, neg_neg] at paid
      exact positive_of_reading lowerRead paid lowerWidth
  · cases sign with
    | positive positive =>
      rw [secants.orientedEval_positive (fiber := fiber) positive (inner.endpoint normal true)] at upper
      exact positive_of_reading upperRead upper upperWidth
    | negative negative =>
      rw [secants.orientedEval_negative (fiber := fiber) negative (inner.endpoint normal true)] at upper
      have paid := Arithmetic.neg_le_neg_direct upper
      rw [neg_neg] at paid
      exact negative_of_reading upperRead paid upperWidth

/-- Construct a locally admissible graph from an interior rational anchor with paid residual.

The supplied derivative selects the normal coordinate. Its exact magnitude
and the outer variation coefficient give the normal half-height. A finite
dyadic depth shrinks both base intervals until the whole face enclosures
fit the endpoint margin left after paying the original residual.
-/
public def neighborhood (inside : outer.StrictContains point)
    (regular : (equation.coordinateDerivative normal).eval point ≠ 0)
    (small : Fraction.abs (equation.eval point) < neighborhoodResidualLimit equation outer point normal)
    {depth : Nat} (enough : neighborhoodDepth equation outer point normal ≤ depth) :
    Patch equation (neighborhoodBox inside regular depth) normal :=
  ofFaceWidths inside regular depth (neighborhood_face_width inside regular (Arithmetic.sub_pos_direct small) enough)

/-- The graph constructed at the computed width carries the original production tests. -/
public theorem neighborhood_tests (inside : outer.StrictContains point)
    (regular : (equation.coordinateDerivative normal).eval point ≠ 0)
    (small : Fraction.abs (equation.eval point) < neighborhoodResidualLimit equation outer point normal)
    {depth : Nat} (enough : neighborhoodDepth equation outer point normal ≤ depth) :
    (neighborhood inside regular small enough).tests =
      PatchTests.ofEquation equation (neighborhoodBox inside regular depth) normal := by
  unfold neighborhood ofFaceWidths
  dsimp only

/-- The production graph inspector certifies the computed neighborhood at every sufficient transverse depth. -/
public theorem inspect_neighborhood (inside : outer.StrictContains point)
    (regular : (equation.coordinateDerivative normal).eval point ≠ 0)
    (small : Fraction.abs (equation.eval point) < neighborhoodResidualLimit equation outer point normal)
    {depth : Nat} (enough : neighborhoodDepth equation outer point normal ≤ depth) :
    inspect equation (neighborhoodBox inside regular depth) normal =
      .certified (neighborhood inside regular small enough) (neighborhood_tests inside regular small enough) :=
  inspect_certifies _ (neighborhood_tests inside regular small enough)

set_option genInjectivity false in
/-- Common positive clearance and derivative scales for the same outer polynomial box. -/
public structure NeighborhoodScale (equation : Sparse Rational 3) (outer : Box) where
  /-- The requested distance of each anchor from the outer walls. -/
  room : Rational
  /-- The requested magnitude of the anchor's selected derivative. -/
  derivative : Rational
  /-- The requested wall clearance is positive. -/
  room_pos : 0 < room
  /-- The requested derivative magnitude is positive. -/
  derivative_pos : 0 < derivative

namespace NeighborhoodScale

variable (request : NeighborhoodScale equation outer)

/-- The largest denominator of the actual normal half-height formula across the original axes. -/
private def maxScale (equation : Sparse Rational 3) (outer : Box) : Rational :=
  maximum (scale equation outer)

/-- The largest denominator is positive because each original denominator is positive. -/
private theorem maxScale_pos (equation : Sparse Rational 3) (outer : Box) : 0 < maxScale equation outer :=
  (scale_pos equation outer 0).trans_le (le_maximum _ 0)

/-- A common lower bound on the original graph's normal half-height. -/
private def halfHeight : Rational :=
  min request.room ((request.derivative / 2) / maxScale equation outer)

/-- Positive common scales give a positive common normal half-height. -/
private theorem halfHeight_pos : 0 < request.halfHeight :=
  Basic.lt_min request.room_pos
    (Field.div_pos_direct (Field.div_pos_direct request.derivative_pos (by decide +kernel)) (maxScale_pos _ _))

/-- Half of the common endpoint gain is available to pay the actual residual of each sampled anchor. -/
public def residualBudget : Rational :=
  request.halfHeight * (request.derivative / 2) / 2

/-- The same computed residual budget is positive for every certified common-scale request. -/
public theorem residualBudget_pos : 0 < request.residualBudget :=
  Field.div_pos_direct
    (Arithmetic.mul_pos_direct request.halfHeight_pos (Field.div_pos_direct request.derivative_pos (by decide +kernel)))
    (by decide +kernel)

/-- The dyadic base depth computed from the common endpoint allowance. -/
public def transverseDepth : Nat :=
  ValueRange.sufficientDepth equation outer request.residualBudget

/-- The common transverse budget uses at least the smallest half-width of the original box. -/
private def transverseBudget : Rational :=
  max request.room (outer.smallestHalfWidth)

/-- A common lower half-width for each of the three actual axis intervals of the graph neighborhood. -/
public def radius : Rational :=
  min request.halfHeight ((1 / 2 : Rational) ^ request.transverseDepth * request.transverseBudget)

/-- The common half-width is strictly positive. -/
public theorem radius_pos : 0 < request.radius :=
  Basic.lt_min request.halfHeight_pos
    (Arithmetic.mul_pos_direct (Arithmetic.pow_pos_direct (by decide +kernel) _)
      (request.room_pos.trans_le (Basic.le_max_left _ _)))

/-- The anchor has the requested clearance on both sides of every original outer interval. -/
@[expose] public def HasRoom (point : Fin 3 → Rational) : Prop :=
  ∀ axis, request.room ≤ point axis - (outer.axis axis).lower ∧
    request.room ≤ (outer.axis axis).upper - point axis

/-- The quantitative clearance places the original anchor strictly inside the outer box. -/
public theorem inside_of_room (room : request.HasRoom point) : outer.StrictContains point :=
  fun axis => ⟨Arithmetic.lt_of_sub_pos_direct (request.room_pos.trans_le (room axis).1),
    Arithmetic.lt_of_sub_pos_direct (request.room_pos.trans_le (room axis).2)⟩

/-- The selected derivative lower bound rules out a zero derivative. -/
public theorem regular_of_margin
    (slope : request.derivative ≤ Fraction.abs ((equation.coordinateDerivative normal).eval point)) :
    (equation.coordinateDerivative normal).eval point ≠ 0 := by
  intro zero
  rw [zero, show Fraction.abs (0 : Rational) = 0 by decide +kernel] at slope
  exact request.derivative_pos.2 slope

/-- The actual normal height of a common-scale anchor is at least the paid half-height. -/
private theorem halfHeight_le
    (paid : request.HasRoom point)
    (slope : request.derivative ≤ Fraction.abs ((equation.coordinateDerivative normal).eval point)) :
    request.halfHeight ≤ height equation outer point normal := by
  apply Basic.le_min
  · have base : request.room ≤ outer.clearance point :=
      Box.le_clearance (fun axis => Basic.le_min (paid axis).1 (paid axis).2)
    exact (Basic.min_le_left _ _).trans base
  · let floor := request.derivative / 2
    have nonnegative : 0 ≤ floor := (Field.div_pos_direct request.derivative_pos (by decide +kernel)).le
    have denom : scale equation outer normal ≤ maxScale equation outer := le_maximum _ _
    have rate : floor / maxScale equation outer ≤ floor / scale equation outer normal :=
      Field.div_le_div_of_nonneg_left_direct nonnegative (scale_pos equation outer normal) denom
    have value : floor ≤ slopeFloor equation point normal := Field.divide_mono slope (by decide +kernel)
    exact ((Basic.min_le_right _ _).trans rate).trans (Field.divide_mono value (scale_pos equation outer normal))

/-- The common residual budget also pays the full face width in the original graph checker. -/
private theorem residualBudget_le_endpoint
    (room : request.HasRoom point)
    (slope : request.derivative ≤ Fraction.abs ((equation.coordinateDerivative normal).eval point))
    (small : Fraction.abs (equation.eval point) ≤ request.residualBudget) :
    request.residualBudget ≤ endpointMargin equation outer point normal := by
  have gain : request.halfHeight * (request.derivative / 2) ≤ neighborhoodResidualLimit equation outer point normal :=
    Arithmetic.mul_le_mul_direct (request.halfHeight_le room slope)
      (Field.divide_mono slope (by decide +kernel))
      ((Field.div_pos_direct request.derivative_pos (by decide +kernel)).le)
      (request.halfHeight_pos.trans_le (request.halfHeight_le room slope)).le
  have twice : request.residualBudget + request.residualBudget =
      request.halfHeight * (request.derivative / 2) := by
    let value := request.halfHeight * (request.derivative / 2)
    change value / 2 + value / 2 = value
    exact (show value / 2 + value / 2 = (value / 2) * 2 by ring1).trans
      (Fraction.Field.div_mul_cancel_of_ne value 2 (by decide +kernel))
  have margin := Arithmetic.sub_le_sub_direct gain small
  change request.residualBudget ≤
    neighborhoodResidualLimit equation outer point normal - Fraction.abs (equation.eval point)
  rw [← twice] at margin
  exact (show request.residualBudget = request.residualBudget + request.residualBudget - request.residualBudget
    by ring1).trans_le margin

/-- The original neighborhood at the common depth has a certified graph on its complete base. -/
public def patch (inside : outer.StrictContains point)
    (regular : (equation.coordinateDerivative normal).eval point ≠ 0)
    (room : request.HasRoom point)
    (slope : request.derivative ≤ Fraction.abs ((equation.coordinateDerivative normal).eval point))
    (small : Fraction.abs (equation.eval point) ≤ request.residualBudget) :
    Patch equation (neighborhoodBox inside regular request.transverseDepth) normal :=
  ofFaceWidths inside regular request.transverseDepth (fun upper =>
    (neighborhood_face_width inside regular request.residualBudget_pos
      (show ValueRange.sufficientDepth equation outer request.residualBudget ≤ request.transverseDepth from le_rfl)
      upper).trans_le (request.residualBudget_le_endpoint room slope small))

/-- The constructed graph retains the exact native axis and face tests. -/
public theorem patch_tests (inside : outer.StrictContains point)
    (regular : (equation.coordinateDerivative normal).eval point ≠ 0)
    (room : request.HasRoom point)
    (slope : request.derivative ≤ Fraction.abs ((equation.coordinateDerivative normal).eval point))
    (small : Fraction.abs (equation.eval point) ≤ request.residualBudget) :
    (request.patch inside regular room slope small).tests =
      PatchTests.ofEquation equation (neighborhoodBox inside regular request.transverseDepth) normal := by
  unfold patch ofFaceWidths
  dsimp only

/-- Every original axis radius of a common-scale chart is at least the common lower radius. -/
private theorem radius_le_axis
    (room : request.HasRoom point)
    (slope : request.derivative ≤ Fraction.abs ((equation.coordinateDerivative normal).eval point))
    (axis : Fin 3) :
    request.radius ≤ axisRadius outer (height equation outer point normal) normal request.transverseDepth axis := by
  have high : request.radius ≤ height equation outer point normal :=
    (Basic.min_le_left _ _).trans (request.halfHeight_le room slope)
  unfold axisRadius
  by_cases same : axis = normal
  · rw [ite_eq_left same]
    exact high
  · rw [ite_eq_right same]
    have width := Arithmetic.add_le_add_direct (room axis).1 (room axis).2
    have fit : 2 * request.room ≤ (outer.axis axis).width := by
      apply (show 2 * request.room = request.room + request.room by ring1).trans_le
      exact width.trans_eq (by unfold Interval.Bounds.width; ring1)
    have roomFits : request.room ≤ (outer.axis axis).width / 2 :=
      (Field.le_div_iff_pos (by decide +kernel : (0 : Rational) < 2)).mpr
        ((Fraction.Field.mul_comm request.room 2).trans_le fit)
    have transverseFits : request.transverseBudget ≤ (outer.axis axis).width / 2 :=
      Basic.max_le roomFits (outer.smallestHalfWidth_le axis)
    let rate := (1 / 2 : Rational) ^ request.transverseDepth
    have rateNonneg : 0 ≤ rate := Arithmetic.pow_nonneg_direct (by decide +kernel) _
    have pay := Arithmetic.mul_le_mul_of_nonneg_left_direct transverseFits rateNonneg
    have reassociate : rate * ((outer.axis axis).width / 2) = rate * (outer.axis axis).width / 2 := by
      simp only [Fraction.Field.div_eq_mul_inv_direct]
      ring1
    exact Basic.le_min high ((Basic.min_le_right _ _).trans (pay.trans_eq reassociate))

/-- An original cell whose widths fit the common radius is entirely carried by this graph chart.

The sampled anchor is a point of that very cell. The actual neighborhood
therefore contains every original position of the source cell, including
the shared boundaries where it meets other admitted cells.
-/
public theorem covers_cell (inside : outer.StrictContains point)
    (regular : (equation.coordinateDerivative normal).eval point ≠ 0)
    (room : request.HasRoom point)
    (slope : request.derivative ≤ Fraction.abs ((equation.coordinateDerivative normal).eval point))
    {cell : Box} (anchor : cell.Contains point) (widths : ∀ axis, (cell.axis axis).width ≤ request.radius) :
    cell.Refines (neighborhoodBox inside regular request.transverseDepth) := by
  intro axis
  let reach := axisRadius outer (height equation outer point normal) normal request.transverseDepth axis
  have width : (cell.axis axis).width ≤ reach := (widths axis).trans (request.radius_le_axis room slope axis)
  have lower : point axis - (cell.axis axis).lower ≤ reach :=
    (Arithmetic.sub_le_sub_right_direct (anchor axis).2 (cell.axis axis).lower).trans width
  have upper : (cell.axis axis).upper - point axis ≤ reach :=
    (Arithmetic.sub_le_sub_left_direct (anchor axis).1 (cell.axis axis).upper).trans width
  change point axis - reach ≤ (cell.axis axis).lower ∧
    (cell.axis axis).upper ≤ point axis + reach
  exact ⟨(Arithmetic.sub_le_sub_left_direct lower (point axis)).trans_eq (by ring1),
    (show (cell.axis axis).upper = point axis + ((cell.axis axis).upper - point axis) by ring1).trans_le
      (Arithmetic.add_le_add_direct le_rfl upper)⟩

/-- The required dyadic factor from the actual largest outer width and common radius. -/
private def coveringRatio : Rational :=
  max 1 (maximum (fun axis => (outer.axis axis).width) / request.radius)

/-- The required covering factor is at least one. -/
private theorem coveringRatio_pos : 0 < request.coveringRatio :=
  (by decide +kernel : (0 : Rational) < 1).trans_le (Basic.le_max_left _ _)

/-- Choose the first complete dyadic depth at which every outer width fits the common radius. -/
public def coveringDepth : Nat :=
  (Dyadic.PowerCeiling.powerCeiling request.coveringRatio request.coveringRatio_pos).exponent

/-- An actual local width at the computed spatial depth or later pays the whole-cell cover.

This inequality applies to original dyadic leaves and to transported
leaves already bounded by the same dyadic scale.
-/
public theorem width_paid {depth : Nat} (enough : request.coveringDepth ≤ depth)
    {axis : Fin 3} {width : Rational}
    (widthBound : width ≤ (1 / 2 : Rational) ^ depth * (outer.axis axis).width) :
    width ≤ request.radius := by
  let original := maximum (fun direction => (outer.axis direction).width)
  let cutoff := request.coveringDepth
  let factor := (1 / 2 : Rational) ^ cutoff
  have halfNonneg : (0 : Rational) ≤ 1 / 2 := by decide +kernel
  have factorNonneg : 0 ≤ factor := Arithmetic.pow_nonneg_direct halfNonneg cutoff
  have ratio := Dyadic.PowerCeiling.powerCeiling_upper request.coveringRatio request.coveringRatio_pos
  have paid : original ≤ Dyadic.Basic.power cutoff * request.radius :=
    (Field.div_le_iff_pos request.radius_pos).mp ((Basic.le_max_right _ _).trans ratio)
  have reciprocal : factor * Dyadic.Basic.power cutoff = 1 := by
    change (1 / 2 : Rational) ^ cutoff * (2 : Rational) ^ cutoff = 1
    rw [← Fraction.Field.mul_pow_direct, show (1 / 2 : Rational) * 2 = 1 by decide +kernel, one_pow]
  calc
    _ ≤ (1 / 2 : Rational) ^ depth * (outer.axis axis).width := widthBound
    _ ≤ factor * original :=
      Arithmetic.mul_le_mul_direct (Dyadic.Power.halfPow_antitone enough) (le_maximum _ axis)
        (outer.axis axis).width_nonneg factorNonneg
    _ ≤ factor * (Dyadic.Basic.power cutoff * request.radius) :=
      Arithmetic.mul_le_mul_of_nonneg_left_direct paid factorNonneg
    _ = request.radius := by rw [← Fraction.Field.mul_assoc, reciprocal, Fraction.Field.one_mul]

end NeighborhoodScale

end Purelib.Geometry.Surfaces.Implicit.Graph.Patch
