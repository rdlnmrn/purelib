module

public import Purelib.Geometry.Surfaces.Implicit.GaussMap.Area.Primitive
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod.Observation.Trisection
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod.Observation
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order
import Purelib.Integration.Partition.Interval.Reading
import Purelib.Tactic.Ring

/-! # The rational primitive for the remaining projective target edge -/

namespace Purelib.Geometry.Surfaces.Implicit.GaussMap

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs (abs_add_le_direct abs_mul_direct abs_neg_direct abs_of_nonnegative abs_sq_direct abs_sub_comm_direct)
open Purelib.Integration.Partition renaming Interval → Cell
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond
open QuarterPeriod (span Quadrature)

/-- The coefficient of the variable quadratic term is nonnegative on the original interval. -/
private def quadratic (base coefficient time : Rational) : Rational := base + coefficient * time ^ 2

/-- The original rational quotient with a linear numerator and even quadratic denominator. -/
private def radialSlice (base coefficient time : Rational) : Rational :=
  time / quadratic base coefficient time

/-- The original first-order quotient coefficient on that rational axis. -/
private def radialSlope (base coefficient time : Rational) : Rational :=
  (base - coefficient * time ^ 2) / quadratic base coefficient time ^ 2

/-- Taking absolute values commutes with division by a positive rational. -/
private theorem abs_div_pos (numerator divisor : Rational) (positive : 0 < divisor) :
    Fraction.abs (numerator / divisor) = Fraction.abs numerator / divisor := by
  rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
    abs_mul_direct, abs_of_nonnegative (Field.inv_pos_direct positive).le]

/-- Unit tags and the fixed coefficients retain the same positive quadratic envelope. -/
private theorem quadratic_bounds {base coefficient time : Rational}
    (baseFloor : 1 ≤ base) (baseCap : base ≤ 4) (nonnegative : 0 ≤ coefficient) (cap : coefficient ≤ 2)
    (inside : span.Contains time) :
    1 ≤ quadratic base coefficient time ∧ quadratic base coefficient time ≤ 6 := by
  have capSquare : time ^ 2 ≤ 1 :=
    (Arithmetic.pow_le_pow_direct inside.1 inside.2 2).trans_eq (by decide +kernel)
  unfold quadratic
  exact ⟨(show (1 : Rational) = 1 + 0 by decide +kernel).le.trans (Arithmetic.add_le_add_direct baseFloor
    (Arithmetic.mul_nonneg_direct nonnegative (Arithmetic.sq_nonneg_direct _))),
    (Arithmetic.add_le_add_direct baseCap (Arithmetic.mul_le_mul_direct cap capSquare
      (Arithmetic.sq_nonneg_direct _) (by decide +kernel))).trans_eq (by decide +kernel)⟩

/-- The signed derivative numerator is bounded on the same unit span. -/
private theorem radial_numerator_abs_le {base coefficient time : Rational}
    (baseFloor : 1 ≤ base) (baseCap : base ≤ 4) (nonnegative : 0 ≤ coefficient) (cap : coefficient ≤ 2)
    (inside : span.Contains time) :
    Fraction.abs (base - coefficient * time ^ 2) ≤ 6 := by
  have baseNonneg := (by decide +kernel : (0 : Rational) ≤ 1).trans baseFloor
  have square := (Arithmetic.pow_le_pow_direct inside.1 inside.2 2).trans_eq
    (by decide +kernel : (1 : Rational) ^ 2 = 1)
  have last := Arithmetic.mul_le_mul_direct cap square (Arithmetic.sq_nonneg_direct _) (by decide +kernel)
  rw [show base - coefficient * time ^ 2 = base + -(coefficient * time ^ 2) by ring1]
  apply (abs_add_le_direct _ _).trans
  rw [abs_of_nonnegative baseNonneg, abs_neg_direct,
    abs_of_nonnegative (Arithmetic.mul_nonneg_direct nonnegative (Arithmetic.sq_nonneg_direct _))]
  exact (Arithmetic.add_le_add_direct baseCap last).trans_eq (by decide +kernel)

/-- The actual quotient and its first coefficient have uniform rational magnitudes. -/
private theorem radial_bounds {base coefficient time : Rational}
    (baseFloor : 1 ≤ base) (baseCap : base ≤ 4) (nonnegative : 0 ≤ coefficient) (cap : coefficient ≤ 2)
    (inside : span.Contains time) :
    (0 ≤ radialSlice base coefficient time ∧ radialSlice base coefficient time ≤ 1) ∧
      Fraction.abs (radialSlope base coefficient time) ≤ 6 := by
  let d := quadratic base coefficient time
  have bound := quadratic_bounds baseFloor baseCap nonnegative cap inside
  have positive := (by decide +kernel : (0 : Rational) < 1).trans_le bound.1
  have square := (Arithmetic.pow_le_pow_direct (by decide +kernel) bound.1 2).trans_eq (Eq.refl _)
  have one : (1 : Rational) ≤ d ^ 2 :=
    (show (1 : Rational) = (1 : Rational) ^ 2 by decide +kernel).le.trans square
  have sqpositive := (by decide +kernel : (0 : Rational) < 1).trans_le one
  constructor
  · exact ⟨Field.div_nonneg_direct inside.1 positive.le, (Field.div_le_iff_pos positive).mpr
      ((inside.2.trans bound.1).trans_eq (Fraction.Field.one_mul _).symm)⟩
  · unfold radialSlope
    rw [abs_div_pos _ _ sqpositive]
    apply (Field.div_le_iff_pos sqpositive).mpr
    exact (radial_numerator_abs_le baseFloor baseCap nonnegative cap inside).trans
      ((show (6 : Rational) = 6 * 1 by decide +kernel).le.trans
        (Arithmetic.mul_le_mul_of_nonneg_left_direct one (by decide +kernel)))

/-- The original quotient admits its first coefficient with a quadratic remainder on the unit interval. -/
private theorem radial_remainder {base coefficient first last : Rational}
    (baseFloor : 1 ≤ base) (baseCap : base ≤ 4) (nonnegative : 0 ≤ coefficient) (cap : coefficient ≤ 2)
    (firstInside : span.Contains first) (lastInside : span.Contains last) :
    Fraction.abs (radialSlice base coefficient last - radialSlice base coefficient first -
      (last - first) * radialSlope base coefficient first) ≤ 36 * (last - first) ^ 2 := by
  let a := quadratic base coefficient first
  let b := quadratic base coefficient last
  let h := last - first
  let c := base - coefficient * first ^ 2
  let scalar := first * a + c * (first + last)
  let divisor := a ^ 2 * b
  have firstBox := quadratic_bounds baseFloor baseCap nonnegative cap firstInside
  have lastBox := quadratic_bounds baseFloor baseCap nonnegative cap lastInside
  have positiveOne : (0 : Rational) < 1 := by decide +kernel
  have aPos : 0 < a := positiveOne.trans_le firstBox.1
  have bPos : 0 < b := positiveOne.trans_le lastBox.1
  have squareFloor : 1 ≤ a ^ 2 :=
    (show (1 : Rational) = (1 : Rational) ^ 2 by decide +kernel).le.trans
      (Arithmetic.pow_le_pow_direct positiveOne.le firstBox.1 2)
  have divisorFloor : 1 ≤ divisor :=
    (show (1 : Rational) = 1 * 1 by decide +kernel).le.trans
      (Arithmetic.mul_le_mul_direct squareFloor lastBox.1 positiveOne.le (positiveOne.le.trans squareFloor))
  have divisorPos := positiveOne.trans_le divisorFloor
  have quotient : radialSlice base coefficient last - radialSlice base coefficient first =
      h * (base - coefficient * first * last) / (b * a) := by
    unfold radialSlice
    rw [Fraction.Field.div_sub_div_direct _ _ _ _ bPos.ne' aPos.ne']
    apply congrArg (fun numerator : Rational => numerator / (b * a))
    unfold a b h quadratic
    ring1
  have exactDefect : radialSlice base coefficient last - radialSlice base coefficient first -
      h * radialSlope base coefficient first = -(h ^ 2 * coefficient * scalar) / divisor := by
    rw [quotient]
    apply Fraction.Field.mul_right_cancel_of_ne divisorPos.ne'
    have firstCancel : (h * (base - coefficient * first * last) / (b * a)) * divisor =
        h * (base - coefficient * first * last) * a := by
      rw [show divisor = (b * a) * a by unfold divisor; ring1,
        ← Fraction.Field.mul_assoc, Fraction.Field.div_mul_cancel_of_ne _ _
          (Fraction.Field.mul_ne_zero_direct bPos.ne' aPos.ne')]
    have lastCancel : h * radialSlope base coefficient first * divisor = h * c * b := by
      change h * (c / a ^ 2) * (a ^ 2 * b) = _
      rw [show h * (c / a ^ 2) * (a ^ 2 * b) = h * ((c / a ^ 2) * a ^ 2) * b by ring1,
        Fraction.Field.div_mul_cancel_of_ne _ _ (Fraction.Field.pow_ne_zero_direct _ aPos.ne' _)]
    rw [show (h * (base - coefficient * first * last) / (b * a) - h * radialSlope base coefficient first) *
      divisor = (h * (base - coefficient * first * last) / (b * a)) * divisor -
        h * radialSlope base coefficient first * divisor by ring1, firstCancel, lastCancel,
      Fraction.Field.div_mul_cancel_of_ne _ _ divisorPos.ne']
    unfold scalar c h a b quadratic
    ring1
  have firstPaid : Fraction.abs (first * a) ≤ 6 := by
    rw [abs_mul_direct, abs_of_nonnegative firstInside.1, abs_of_nonnegative aPos.le]
    exact (Arithmetic.mul_le_mul_direct firstInside.2 firstBox.2 aPos.le positiveOne.le).trans_eq
      (Fraction.Field.one_mul _)
  have spanNonneg := add_nonnegative firstInside.1 lastInside.1
  have spanCap := (Arithmetic.add_le_add_direct firstInside.2 lastInside.2).trans_eq
    (by decide +kernel : (1 : Rational) + 1 = 2)
  have lastPaid : Fraction.abs (c * (first + last)) ≤ 12 := by
    rw [abs_mul_direct, abs_of_nonnegative spanNonneg]
    exact (Arithmetic.mul_le_mul_direct (radial_numerator_abs_le baseFloor baseCap nonnegative cap firstInside)
      spanCap spanNonneg (by decide +kernel)).trans_eq (by decide +kernel)
  have scalarPaid : Fraction.abs scalar ≤ 18 :=
    ((abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct firstPaid lastPaid)).trans_eq (by decide +kernel)
  rw [exactDefect, abs_div_pos _ _ divisorPos]
  apply (Field.div_le_iff_pos divisorPos).mpr
  rw [abs_neg_direct, abs_mul_direct, abs_mul_direct,
    abs_of_nonnegative (Arithmetic.sq_nonneg_direct h), abs_of_nonnegative nonnegative]
  have firstBound := Arithmetic.mul_le_mul_of_nonneg_left_direct cap (Arithmetic.sq_nonneg_direct h)
  have multiplied := Arithmetic.mul_le_mul_direct firstBound scalarPaid (Arithmetic.abs_nonneg_direct _)
    (Arithmetic.mul_nonneg_direct (Arithmetic.sq_nonneg_direct h) (by decide +kernel))
  exact (multiplied.trans_eq (by ring1 : h ^ 2 * 2 * 18 = 36 * h ^ 2)).trans
    ((show 36 * h ^ 2 = (36 * h ^ 2) * 1 by ring1).le.trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct divisorFloor
        (Arithmetic.mul_nonneg_direct (by decide +kernel) (Arithmetic.sq_nonneg_direct h))))

/-- The quadrance along the projective square's upper edge. -/
private def edgeParameter (x : Rational) : Rational := 2 + x ^ 2

/-- The original edge parameter belongs to the common positive quarter band. -/
private theorem edgeParameter_bounds {x : Rational} (inside : span.Contains x) :
    1 ≤ edgeParameter x ∧ edgeParameter x ≤ 3 := by
  have sq := (Arithmetic.pow_le_pow_direct inside.1 inside.2 2).trans_eq (by decide +kernel : (1 : Rational)^2 = 1)
  exact ⟨(show (1 : Rational) ≤ 2 + 0 by decide +kernel).trans (Arithmetic.add_le_add_direct
    (Basic.le_refl _) (Arithmetic.sq_nonneg_direct x)),
    (Arithmetic.add_le_add_direct (Basic.le_refl _) sq).trans_eq (by decide +kernel)⟩

/-- The original quarter integrand is bounded by two for parameters at least one. -/
private theorem quarter_read_bounds (grid : Quadrature) {parameter : Rational} (floor : 1 ≤ parameter) :
    0 ≤ grid.read parameter ∧ grid.read parameter ≤ 2 := by
  have bound := grid.read_bounds (lower := 1) (by decide +kernel) le_rfl floor
  exact ⟨bound.1, bound.2.trans_eq (by decide +kernel)⟩

/-- The density factor in the rational edge primitive. -/
private def edgeWeight (grid : Quadrature) (x : Rational) : Rational :=
  grid.density (edgeParameter x)

/-- The first coefficient of the original density factor along the edge. -/
private def edgeWeightSlope (grid : Quadrature) (x : Rational) : Rational :=
  let p := edgeParameter x
  2 * x * (grid.read p + p * grid.parameterSlope p)

/-- The density and its first coefficient on the original edge have rational magnitudes. -/
private theorem edgeWeight_bounds (grid : Quadrature) {x : Rational} (inside : span.Contains x) :
    (0 ≤ edgeWeight grid x ∧ edgeWeight grid x ≤ 6) ∧
      Fraction.abs (edgeWeightSlope grid x) ≤ 28 := by
  let p := edgeParameter x
  have band := edgeParameter_bounds inside
  have positive := (by decide +kernel : (0 : Rational) ≤ 1).trans band.1
  have q := quarter_read_bounds grid band.1
  have s := grid.parameterSlope_abs_le band.1
  have twoX := Arithmetic.mul_nonneg_direct (by decide +kernel : (0 : Rational) ≤ 2) inside.1
  have scaled := Arithmetic.mul_le_mul_of_nonneg_left_direct inside.2 (by decide +kernel : (0 : Rational) ≤ 2)
  have twoCap : 2 * x ≤ 2 := scaled.trans_eq (Fraction.Field.mul_one_direct _)
  constructor
  · exact ⟨Arithmetic.mul_nonneg_direct positive q.1,
      (Arithmetic.mul_le_mul_direct band.2 q.2 q.1 (by decide +kernel)).trans_eq (by decide +kernel)⟩
  · have combined : Fraction.abs (grid.read p + p * grid.parameterSlope p) ≤ 14 := by
      apply (abs_add_le_direct _ _).trans
      rw [abs_mul_direct, abs_of_nonnegative q.1, abs_of_nonnegative positive]
      exact (Arithmetic.add_le_add_direct q.2 (Arithmetic.mul_le_mul_direct band.2 s
        (Arithmetic.abs_nonneg_direct _) (by decide +kernel))).trans_eq (by decide +kernel)
    change Fraction.abs (2 * x * (grid.read p + p * grid.parameterSlope p)) ≤ _
    rw [abs_mul_direct, abs_of_nonnegative twoX]
    exact (Arithmetic.mul_le_mul_direct twoCap combined (Arithmetic.abs_nonneg_direct _)
      (by decide +kernel)).trans_eq (by decide +kernel)

/-- The original parameter secant pays the first coefficient of the weighted edge factor. -/
private theorem edgeWeight_remainder (grid : Quadrature) {first last : Rational}
    (firstInside : span.Contains first) (lastInside : span.Contains last) :
    Fraction.abs (edgeWeight grid last - edgeWeight grid first -
      (last - first) * edgeWeightSlope grid first) ≤ 126 * (last - first) ^ 2 := by
  let p := edgeParameter first
  let q := edgeParameter last
  let h := last - first
  let v := grid.read p
  let slope := grid.parameterSlope p
  let remainder := grid.read q - v - (q - p) * slope
  let correction := p + (last + first) ^ 2
  have firstBand := edgeParameter_bounds firstInside
  have lastBand := edgeParameter_bounds lastInside
  have qNonnegative := (by decide +kernel : (0 : Rational) ≤ 1).trans lastBand.1
  have read := quarter_read_bounds grid firstBand.1
  have slopeAbs := grid.parameterSlope_abs_le firstBand.1
  have hSq := Arithmetic.sq_nonneg_direct h
  have sumNonnegative := add_nonnegative lastInside.1 firstInside.1
  have sumLe : last + first ≤ 2 :=
    (Arithmetic.add_le_add_direct lastInside.2 firstInside.2).trans_eq (by decide +kernel)
  have move : q - p = (last + first) * h := by
    unfold q p edgeParameter h
    ring1
  have gap : Fraction.abs (q - p) ≤ 2 * Fraction.abs h := by
    rw [move, abs_mul_direct, abs_of_nonnegative sumNonnegative]
    exact Arithmetic.mul_le_mul_of_nonneg_right_direct sumLe (Arithmetic.abs_nonneg_direct _)
  have sq := Arithmetic.pow_le_pow_direct (Arithmetic.abs_nonneg_direct _) gap 2
  rw [abs_sq_direct, Fraction.Field.mul_pow_direct, abs_sq_direct,
    show (2 : Rational) ^ 2 = 4 by decide +kernel] at sq
  have paid := grid.read_parameter_remainder_le (lower := 1) (by decide +kernel) le_rfl firstBand.1 lastBand.1
  rw [show ((1 / 2 : Rational)⁻¹) ^ 3 = 8 by decide +kernel] at paid
  have remBound : Fraction.abs remainder ≤ 32 * h ^ 2 :=
    (paid.trans (Arithmetic.mul_le_mul_of_nonneg_right_direct sq (by decide +kernel))).trans_eq (by ring1)
  have exactStep : edgeWeight grid last - edgeWeight grid first - h * edgeWeightSlope grid first =
      q * remainder + (h ^ 2 * correction * slope + h ^ 2 * v) := by
    change q * grid.read q - p * v - h * (2 * first * (v + p * slope)) = _
    unfold remainder correction
    rw [show q = p + (last + first) * h by
      unfold q p edgeParameter h
      ring1]
    unfold h
    ring1
  rw [exactStep]
  refine (abs_add_le_direct _ _).trans ?_
  have firstPaid : Fraction.abs (q * remainder) ≤ 96 * h ^ 2 := by
    rw [abs_mul_direct, abs_of_nonnegative qNonnegative]
    exact (Arithmetic.mul_le_mul_direct lastBand.2 remBound (Arithmetic.abs_nonneg_direct _)
      (by decide +kernel)).trans_eq (by ring1)
  have corrNonnegative : 0 ≤ correction := add_nonnegative
    ((by decide +kernel : (0 : Rational) ≤ 1).trans firstBand.1) (Arithmetic.sq_nonneg_direct _)
  have corrCap : correction ≤ 7 :=
    (Arithmetic.add_le_add_direct firstBand.2 (Arithmetic.pow_le_pow_direct sumNonnegative sumLe 2)).trans_eq
      (by decide +kernel)
  have slopePaid : Fraction.abs (h ^ 2 * correction * slope) ≤ 28 * h ^ 2 := by
    rw [abs_mul_direct, abs_mul_direct, abs_of_nonnegative hSq, abs_of_nonnegative corrNonnegative]
    exact (Arithmetic.mul_le_mul_direct (Arithmetic.mul_le_mul_of_nonneg_left_direct corrCap hSq) slopeAbs
      (Arithmetic.abs_nonneg_direct _) (Arithmetic.mul_nonneg_direct hSq (by decide +kernel))).trans_eq (by ring1)
  have valuePaid : Fraction.abs (h ^ 2 * v) ≤ 2 * h ^ 2 := by
    rw [abs_mul_direct, abs_of_nonnegative hSq, abs_of_nonnegative read.1]
    exact (Arithmetic.mul_le_mul_of_nonneg_left_direct read.2 hSq).trans_eq (by ring1)
  exact (Arithmetic.add_le_add_direct firstPaid ((abs_add_le_direct _ _).trans
    (Arithmetic.add_le_add_direct slopePaid valuePaid))).trans_eq (by ring1)

/-- The original weighted edge factor has a uniform variation bound on its unit span. -/
private theorem edgeWeight_variation (grid : Quadrature) {first last : Rational}
    (firstInside : span.Contains first) (lastInside : span.Contains last) :
    Fraction.abs (edgeWeight grid last - edgeWeight grid first) ≤ 154 * Fraction.abs (last - first) := by
  let h := last - first
  let slope := edgeWeightSlope grid first
  let defect := edgeWeight grid last - edgeWeight grid first - h * slope
  have width : Fraction.abs h ≤ 1 := Basic.max_le
    ((Arithmetic.sub_le_sub_direct lastInside.2 firstInside.1).trans_eq (by decide +kernel))
    ((show -h = first - last by unfold h; ring1).le.trans
      ((Arithmetic.sub_le_sub_direct firstInside.2 lastInside.1).trans_eq (by decide +kernel)))
  have sq : h ^ 2 ≤ Fraction.abs h := by
    rw [← abs_sq_direct h, pow_two]
    exact ((Arithmetic.mul_le_mul_of_nonneg_left_direct width (Arithmetic.abs_nonneg_direct h))).trans_eq
      (Fraction.Field.mul_one_direct _)
  have rem := (edgeWeight_remainder grid firstInside lastInside).trans
    (Arithmetic.mul_le_mul_of_nonneg_left_direct sq (by decide +kernel))
  have deriv := (edgeWeight_bounds grid firstInside).2
  have lr : Fraction.abs (h * slope) ≤ 28 * Fraction.abs h := by
    rw [abs_mul_direct]
    exact (Arithmetic.mul_le_mul_of_nonneg_left_direct deriv (Arithmetic.abs_nonneg_direct h)).trans_eq (by ring1)
  rw [show edgeWeight grid last - edgeWeight grid first = defect + h * slope by unfold defect; ring1]
  exact ((abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct rem lr)).trans_eq (by ring1)

/-- The original auxiliary coordinate's second coefficient is in the unit quadratic band. -/
private theorem edgeCoefficient_bounds {s : Rational} (inside : span.Contains s) :
    (0 : Rational) ≤ 1 + s ^ 2 ∧ 1 + s ^ 2 ≤ (2 : Rational) := by
  have sq := (Arithmetic.pow_le_pow_direct inside.1 inside.2 2).trans_eq (by decide +kernel : (1 : Rational)^2 = 1)
  exact ⟨add_nonnegative (by decide +kernel) (Arithmetic.sq_nonneg_direct _),
    (Arithmetic.add_le_add_direct le_rfl sq).trans_eq (by decide +kernel)⟩

/-- The rational edge primitive integrand before its final auxiliary fold. -/
private def edgeProduct (grid : Quadrature) (x s : Rational) : Rational :=
  edgeWeight grid x * radialSlice 2 (1 + s ^ 2) x

/-- The first coefficient of the original edge primitive integrand. -/
private def edgeProductSlope (grid : Quadrature) (x s : Rational) : Rational :=
  edgeWeightSlope grid x * radialSlice 2 (1 + s ^ 2) x +
    edgeWeight grid x * radialSlope 2 (1 + s ^ 2) x

/-- The original product banks pay the quadratic first-order defect of the actual edge integrand. -/
private theorem edgeProduct_remainder (grid : Quadrature) {first last s : Rational}
    (firstInside : span.Contains first) (lastInside : span.Contains last) (auxiliary : span.Contains s) :
    Fraction.abs (edgeProduct grid last s - edgeProduct grid first s -
      (last - first) * edgeProductSlope grid first s) ≤ 1266 * (last - first) ^ 2 := by
  let h := last - first
  let c := 1 + s ^ 2
  let g := radialSlice 2 c
  let tangent := radialSlope 2 c first
  let radialDefect := g last - g first - h * tangent
  let weightDefect := edgeWeight grid last - edgeWeight grid first - h * edgeWeightSlope grid first
  let move := edgeWeight grid last - edgeWeight grid first
  have co := edgeCoefficient_bounds auxiliary
  have baseLo : (1 : Rational) ≤ 2 := by decide +kernel
  have baseHi : (2 : Rational) ≤ 4 := by decide +kernel
  have gb := radial_bounds baseLo baseHi co.1 co.2 firstInside
  have wb := (edgeWeight_bounds grid lastInside).1
  have rr := radial_remainder baseLo baseHi co.1 co.2 firstInside lastInside
  have wr := edgeWeight_remainder grid firstInside lastInside
  have wc := edgeWeight_variation grid firstInside lastInside
  have hSq := Arithmetic.sq_nonneg_direct h
  have hAbs := Arithmetic.abs_nonneg_direct h
  have split : edgeProduct grid last s - edgeProduct grid first s - h * edgeProductSlope grid first s =
      edgeWeight grid last * radialDefect + (weightDefect * g first + h * move * tangent) := by
    unfold edgeProduct edgeProductSlope radialDefect weightDefect move
    change edgeWeight grid last * g last - edgeWeight grid first * g first -
      h * (edgeWeightSlope grid first * g first + edgeWeight grid first * tangent) = _
    ring1
  rw [split]
  have firstPaid : Fraction.abs (edgeWeight grid last * radialDefect) ≤ 216 * h ^ 2 := by
    rw [abs_mul_direct, abs_of_nonnegative wb.1]
    exact (Arithmetic.mul_le_mul_direct wb.2 rr (Arithmetic.abs_nonneg_direct _)
      (by decide +kernel)).trans_eq (by ring1)
  have lastPaid : Fraction.abs (weightDefect * g first) ≤ 126 * h ^ 2 := by
    rw [abs_mul_direct, abs_of_nonnegative gb.1.1]
    exact (Arithmetic.mul_le_mul_direct wr gb.1.2 gb.1.1
      (Arithmetic.mul_nonneg_direct (by decide +kernel) hSq)).trans_eq (Fraction.Field.mul_one_direct _)
  have mixed : Fraction.abs (h * move * tangent) ≤ 924 * h ^ 2 := by
    rw [abs_mul_direct, abs_mul_direct]
    have paid := Arithmetic.mul_le_mul_direct (Arithmetic.mul_le_mul_of_nonneg_left_direct wc hAbs) gb.2
      (Arithmetic.abs_nonneg_direct _) (Arithmetic.mul_nonneg_direct hAbs
        (Arithmetic.mul_nonneg_direct (by decide +kernel) hAbs))
    exact paid.trans_eq (by rw [show Fraction.abs h * (154 * Fraction.abs h) * 6 =
      924 * Fraction.abs h ^ 2 by ring1, abs_sq_direct])
  exact ((abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct firstPaid
    ((abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct lastPaid mixed)))).trans_eq (by ring1)

/-- One finite derivative splits into the original radial primitive and the exact auxiliary law defect. -/
private theorem edgeProductSlope_eq (grid : Quadrature) {x s : Rational}
    (inside : span.Contains x) (auxiliary : span.Contains s) :
    edgeProductSlope grid x s =
      2 * grid.read (edgeParameter x) * radialSlope (edgeParameter x) (x ^ 2) s +
        x * radialSlice 2 (1 + s ^ 2) x *
          (2 * edgeParameter x * grid.parameterSlope (edgeParameter x) + grid.read (edgeParameter x)) := by
  let p := edgeParameter x
  let b := 1 + s ^ 2
  let d := quadratic 2 b x
  let g := radialSlice 2 b x
  let gprime := radialSlope 2 b x
  let radial := radialSlope p (x ^ 2) s
  have dSame : quadratic p (x ^ 2) s = d := by unfold d p b quadratic edgeParameter; ring1
  have co := edgeCoefficient_bounds auxiliary
  have floor : 1 ≤ d := (quadratic_bounds (base := 2) (by decide +kernel) (by decide +kernel) co.1 co.2 inside).1
  have dPos : 0 < d := (by decide +kernel : (0 : Rational) < 1).trans_le floor
  have dSq := Fraction.Field.pow_ne_zero_direct d dPos.ne' 2
  have identity : x * g + p * gprime = 2 * radial := by
    unfold g gprime radial radialSlice radialSlope
    rw [dSame]
    apply Fraction.Field.mul_right_cancel_of_ne dSq
    have read : x * (x / d) * d ^ 2 = x ^ 2 * d := by
      rw [show x * (x / d) * d ^ 2 = x * ((x / d) * d) * d by ring1,
        Fraction.Field.div_mul_cancel_of_ne _ _ dPos.ne']
      ring1
    rw [show (x * (x / d) + p * ((2 - b * x ^ 2) / d ^ 2)) * d ^ 2 =
          x * (x / d) * d ^ 2 + p * (((2 - b * x ^ 2) / d ^ 2) * d ^ 2) by ring1,
        show 2 * ((p - x ^ 2 * s ^ 2) / d ^ 2) * d ^ 2 =
          2 * (((p - x ^ 2 * s ^ 2) / d ^ 2) * d ^ 2) by ring1,
        read, Fraction.Field.div_mul_cancel_of_ne _ _ dSq, Fraction.Field.div_mul_cancel_of_ne _ _ dSq]
    unfold p d b quadratic edgeParameter
    ring1
  unfold edgeProductSlope edgeWeightSlope edgeWeight QuarterPeriod.Quadrature.density
  change 2 * x * (grid.read p + p * grid.parameterSlope p) * g + p * grid.read p * gprime =
    2 * grid.read p * radial + x * g * (2 * p * grid.parameterSlope p + grid.read p)
  rw [show 2 * x * (grid.read p + p * grid.parameterSlope p) * g + p * grid.read p * gprime =
    grid.read p * (x * g + p * gprime) + x * g * (2 * p * grid.parameterSlope p + grid.read p) by ring1,
    identity]
  ring1

/-- The zero source reads zero on the same retained finite interval bank. -/
private theorem taggedZero (cells : List Cell) : Cell.taggedReading cells (fun _ => 0) = 0 := by
  induction cells with
  | nil => rfl
  | cons cell tail ih =>
    change cell.signedLength * 0 + Cell.taggedReading tail (fun _ => 0) = 0
    rw [Fraction.Field.mul_zero_direct, ih]
    decide +kernel

/-- Scaling a source scales its actual reading. -/
private theorem taggedMul (cells : List Cell) (scalar : Rational) (read : Rational → Rational) :
    Cell.taggedReading cells (fun time => scalar * read time) =
      scalar * Cell.taggedReading cells read := by
  calc
    _ = Cell.taggedReading cells (fun time => scalar * read time + 0) :=
      Cell.taggedReading_congr _ (fun _ _ => by ring1)
    _ = _ := by
      rw [Cell.taggedReading_linear, taggedZero]
      ring1

/-- A finite tagged primitive inherits the original pointwise primitive's first-order remainder. -/
private theorem edgePrimitive_remainder (grid : Quadrature) {first last : Rational}
    (firstInside : span.Contains first) (lastInside : span.Contains last) :
    Fraction.abs (Cell.taggedReading grid.cells (edgeProduct grid last) -
      Cell.taggedReading grid.cells (edgeProduct grid first) -
      (last - first) * Cell.taggedReading grid.cells (edgeProductSlope grid first)) ≤
        1266 * (last - first) ^ 2 := by
  let h := last - first
  let f := edgeProduct grid last
  let g := edgeProduct grid first
  let s := edgeProductSlope grid first
  let middle := fun time => (-1) * g time + f time
  let defect := fun time => (-h) * s time + middle time
  have combined : Cell.taggedReading grid.cells defect =
      Cell.taggedReading grid.cells f - Cell.taggedReading grid.cells g -
        h * Cell.taggedReading grid.cells s := by
    unfold defect
    rw [Cell.taggedReading_linear]
    unfold middle
    rw [Cell.taggedReading_linear]
    ring1
  change Fraction.abs (Cell.taggedReading grid.cells f - Cell.taggedReading grid.cells g -
    h * Cell.taggedReading grid.cells s) ≤ _
  rw [← combined]
  have bounded := grid.chain.weightedReading_sub_le grid.ordered
    (fun cell => defect cell.start) (fun _ => 0) (error := 1266 * h ^ 2) (fun cell member => by
      rw [show defect cell.start - 0 = f cell.start - g cell.start - h * s cell.start by
        unfold defect middle
        ring1]
      exact edgeProduct_remainder grid firstInside lastInside (grid.contained member).1)
  change Fraction.abs (Cell.taggedReading grid.cells defect - Cell.taggedReading grid.cells (fun _ => 0)) ≤
    (1 - 0) * (1266 * h ^ 2) at bounded
  rw [taggedZero, show (1 : Rational) - 0 = 1 by decide +kernel, Fraction.Field.one_mul,
    show Cell.taggedReading grid.cells defect - 0 = Cell.taggedReading grid.cells defect by ring1] at bounded
  exact bounded

/-- The finite radial quotient's auxiliary slope integrates to its exact rational endpoint. -/
private theorem radialReading_error (grid : Quadrature) {base coefficient : Rational}
    (baseFloor : 1 ≤ base) (baseCap : base ≤ 4) (nonnegative : 0 ≤ coefficient) (cap : coefficient ≤ 2) :
    Fraction.abs (Cell.taggedReading grid.cells (radialSlope base coefficient) -
      1 / (base + coefficient)) ≤ 36 * (1 / 2 : Rational) ^ grid.depth := by
  have localBound (cell : Cell) (member : cell ∈ grid.cells) :
      Fraction.abs (radialSlice base coefficient cell.finish - radialSlice base coefficient cell.start -
        cell.signedLength * radialSlope base coefficient cell.start) ≤
          cell.signedLength * (36 * (1 / 2 : Rational) ^ grid.depth) := by
    have ends := grid.contained member
    exact (radial_remainder baseFloor baseCap nonnegative cap ends.1 ends.2).trans_eq (by
      change 36 * cell.signedLength ^ 2 = _
      rw [grid.signedLength member]
      ring1)
  have paid := grid.chain.taggedReading_sub_endpoint_le (radialSlice base coefficient)
    (radialSlope base coefficient) localBound
  have start : radialSlice base coefficient 0 = 0 := by
    unfold radialSlice
    rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.zero_mul_direct]
  have finish : radialSlice base coefficient 1 = 1 / (base + coefficient) := by
    unfold radialSlice quadratic
    rw [show (1 : Rational) ^ 2 = 1 by decide +kernel, Fraction.Field.mul_one_direct]
  rw [start, finish, show (1 : Rational) - 0 = 1 by decide +kernel, Fraction.Field.one_mul,
    show 1 / (base + coefficient) - 0 = 1 / (base + coefficient) by ring1, abs_sub_comm_direct] at paid
  exact paid

/-- The auxiliary fold of the edge derivative pays the original edge's kernel in both coordinates. -/
private theorem edgeSlope_error (grid : Quadrature) {x : Rational} (inside : span.Contains x) :
    Fraction.abs (Cell.taggedReading grid.cells (edgeProductSlope grid x) -
      projectiveEdgeArea grid x) ≤ 200 * (1 / 2 : Rational) ^ grid.depth := by
  let p := edgeParameter x
  let step := (1 / 2 : Rational) ^ grid.depth
  let s := fun time => 2 * grid.read p * radialSlope p (x ^ 2) time
  have band := edgeParameter_bounds inside
  have xSq := (Arithmetic.pow_le_pow_direct inside.1 inside.2 2).trans_eq (by decide +kernel : (1 : Rational)^2 = 1)
  have xSqNonneg := Arithmetic.sq_nonneg_direct x
  have oneNonneg : (0 : Rational) ≤ 1 := by decide +kernel
  have law := grid.parameter_law_error (lower := 1) (by decide +kernel) le_rfl band.1
  rw [show ((1 / 2 : Rational)⁻¹) ^ 2 = 4 by decide +kernel] at law
  have scale : (4 : Rational) * (5 + 3 * p) ≤ 56 :=
    (Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Arithmetic.add_le_add_direct (Basic.le_refl _) (Arithmetic.mul_le_mul_of_nonneg_left_direct band.2
        (by decide +kernel))) (by decide +kernel)).trans_eq (by decide +kernel)
  have lawPaid : Fraction.abs (2 * p * grid.parameterSlope p + grid.read p) ≤ 56 * step :=
    (law.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct scale
      (Arithmetic.pow_nonneg_direct (by decide +kernel) _))).trans_eq (by ring1)
  have localBound (cell : Cell) (member : cell ∈ grid.cells) :
      Fraction.abs (edgeProductSlope grid x cell.start - s cell.start) ≤ 56 * step := by
    let g := radialSlice 2 (1 + cell.start ^ 2) x
    let defect := 2 * p * grid.parameterSlope p + grid.read p
    have auxiliary := (grid.contained member).1
    have co := edgeCoefficient_bounds auxiliary
    have bounds := (radial_bounds (base := 2) (by decide +kernel) (by decide +kernel) co.1 co.2 inside).1
    rw [edgeProductSlope_eq grid inside auxiliary]
    change Fraction.abs (s cell.start + x * g * defect - s cell.start) ≤ _
    rw [show s cell.start + x * g * defect - s cell.start = x * g * defect by ring1,
      abs_mul_direct, abs_of_nonnegative (Arithmetic.mul_nonneg_direct inside.1 bounds.1)]
    have factor := (Arithmetic.mul_le_mul_direct inside.2 bounds.2 bounds.1 oneNonneg).trans_eq
      (show (1 : Rational) * 1 = 1 by decide +kernel)
    exact (Arithmetic.mul_le_mul_direct factor lawPaid (Arithmetic.abs_nonneg_direct _) oneNonneg).trans_eq
      (Fraction.Field.one_mul _)
  have retag := grid.chain.weightedReading_sub_le grid.ordered
    (fun cell => edgeProductSlope grid x cell.start) (fun cell => s cell.start) localBound
  rw [show (1 : Rational) - 0 = 1 by decide +kernel, Fraction.Field.one_mul] at retag
  change Fraction.abs (Cell.taggedReading grid.cells (edgeProductSlope grid x) -
    Cell.taggedReading grid.cells s) ≤ 56 * step at retag
  have radial := radialReading_error grid band.1 (band.2.trans (by decide +kernel)) xSqNonneg
    (xSq.trans (by decide +kernel))
  have output : 2 * grid.read p * (1 / (p + x ^ 2)) = projectiveEdgeArea grid x := by
    let a := 1 + x ^ 2
    have aFloor : (1 : Rational) ≤ a :=
      (show (1 : Rational) = 1 + 0 by decide +kernel).le.trans (Arithmetic.add_le_add_direct le_rfl xSqNonneg)
    have aPos := (by decide +kernel : (0 : Rational) < 1).trans_le aFloor
    have denom : p + x ^ 2 = 2 * a := by unfold p edgeParameter a; ring1
    have dPos : 0 < p + x ^ 2 :=
      (by decide +kernel : (0 : Rational) < 1).trans_le
        ((show (1 : Rational) = 1 + 0 by decide +kernel).le.trans
          (Arithmetic.add_le_add_direct band.1 xSqNonneg))
    rw [projectiveEdgeArea_eq]
    change (2 * grid.read p) * (1 / (p + x ^ 2)) = grid.read p / a
    rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.one_mul, ← Fraction.Field.div_eq_mul_inv_direct]
    apply Fraction.Field.div_eq_div_of_cross_mul dPos.ne' aPos.ne'
    rw [denom]
    ring1
  have primitivePaid : Fraction.abs (Cell.taggedReading grid.cells s - projectiveEdgeArea grid x) ≤
      144 * step := by
    change Fraction.abs (Cell.taggedReading grid.cells (fun time => 2 * grid.read p * radialSlope p (x ^ 2) time) -
      projectiveEdgeArea grid x) ≤ _
    rw [taggedMul, ← output, show
      2 * grid.read p * Cell.taggedReading grid.cells (radialSlope p (x ^ 2)) -
        2 * grid.read p * (1 / (p + x ^ 2)) =
          (2 * grid.read p) * (Cell.taggedReading grid.cells (radialSlope p (x ^ 2)) -
            1 / (p + x ^ 2)) by ring1, abs_mul_direct]
    have q := quarter_read_bounds grid band.1
    rw [abs_of_nonnegative (Arithmetic.mul_nonneg_direct (by decide +kernel) q.1)]
    have scaleCap := (Arithmetic.mul_le_mul_of_nonneg_left_direct q.2 (by decide +kernel : (0 : Rational) ≤ 2))
    exact (Arithmetic.mul_le_mul_direct scaleCap radial (Arithmetic.abs_nonneg_direct _)
      (by decide +kernel)).trans_eq (by ring1)
  rw [show Cell.taggedReading grid.cells (edgeProductSlope grid x) - projectiveEdgeArea grid x =
    (Cell.taggedReading grid.cells (edgeProductSlope grid x) - Cell.taggedReading grid.cells s) +
      (Cell.taggedReading grid.cells s - projectiveEdgeArea grid x) by ring1]
  exact ((abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct retag primitivePaid)).trans_eq (by ring1)

/-- The actual upper-edge reading approaches the finite rational quadrant calibration.

The horizontal bank supplies the original edge tags. The quarter bank
supplies both occurrences of the auxiliary period readings, and their
finite errors are paid against its own mesh width.
-/
public theorem projectiveEdgeArea_error (horizontal quarter : Quadrature) :
    Fraction.abs (Cell.taggedReading horizontal.cells (projectiveEdgeArea quarter) -
      3 * quarter.read 3 * quarter.thirdRead) ≤
        1266 * (1 / 2 : Rational) ^ horizontal.depth + 200 * (1 / 2 : Rational) ^ quarter.depth := by
  let f := fun x => Cell.taggedReading quarter.cells (edgeProduct quarter x)
  let s := fun x => Cell.taggedReading quarter.cells (edgeProductSlope quarter x)
  let e := projectiveEdgeArea quarter
  let step := (1 / 2 : Rational) ^ horizontal.depth
  let a := 3 * quarter.read 3 * quarter.thirdRead
  have start : f 0 = 0 := by
    calc
      f 0 = Cell.taggedReading quarter.cells (fun _ => 0) := by
        apply Cell.taggedReading_congr
        intro cell _
        unfold edgeProduct radialSlice
        rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.zero_mul_direct, Fraction.Field.mul_zero_direct]
      _ = _ := taggedZero _
  have finish : f 1 = a := by
    unfold f a
    rw [quarter.thirdRead_eq, ← taggedMul]
    apply Cell.taggedReading_congr
    intro cell _
    unfold edgeProduct edgeWeight edgeParameter radialSlice quadratic
    rw [show (1 : Rational) ^ 2 = 1 by decide +kernel, Fraction.Field.mul_one_direct,
      show (2 : Rational) + 1 = 3 by decide +kernel,
      show 2 + (1 + cell.start ^ 2) = 3 + cell.start ^ 2 by ring1]
    rfl
  have localBound (cell : Cell) (member : cell ∈ horizontal.cells) :
      Fraction.abs (f cell.finish - f cell.start - cell.signedLength * s cell.start) ≤
        cell.signedLength * (1266 * step) := by
    have ends := horizontal.contained member
    exact (edgePrimitive_remainder quarter ends.1 ends.2).trans_eq (by
      change 1266 * cell.signedLength ^ 2 = _
      rw [horizontal.signedLength member]
      ring1)
  have walked := horizontal.chain.taggedReading_sub_endpoint_le f s localBound
  rw [start, finish, show a - 0 = a by ring1, show (1 : Rational) - 0 = 1 by decide +kernel,
    Fraction.Field.one_mul, abs_sub_comm_direct] at walked
  have retag := horizontal.chain.weightedReading_sub_le horizontal.ordered
    (fun cell => s cell.start) (fun cell => e cell.start)
    (fun cell member => edgeSlope_error quarter (horizontal.contained member).1)
  rw [show (1 : Rational) - 0 = 1 by decide +kernel, Fraction.Field.one_mul, abs_sub_comm_direct] at retag
  change Fraction.abs (Cell.taggedReading horizontal.cells e - Cell.taggedReading horizontal.cells s) ≤ _ at retag
  change Fraction.abs (Cell.taggedReading horizontal.cells e - a) ≤ _
  rw [show Cell.taggedReading horizontal.cells e - a =
    (Cell.taggedReading horizontal.cells e - Cell.taggedReading horizontal.cells s) +
      (Cell.taggedReading horizontal.cells s - a) by ring1]
  exact ((abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct retag walked)).trans_eq (by ring1)

/-- Three copies of the four positive projective quadrants pay the original full-turn normalization.

The two spatial banks keep their own left tags and independent depths.
The auxiliary period and the full-turn denominator are taken from the
same original quarter bank. The three mesh widths pay the discrepancy
without any root or completed integral.
-/
public theorem projectiveUnitSquareArea_normalization_error (horizontal vertical quarter : Quadrature) :
    Fraction.abs (12 * projectiveUnitSquareArea horizontal vertical quarter - quarter.fullTurnDenominator) ≤
      12 * (1266 * (1 / 2 : Rational) ^ horizontal.depth + 44 * (1 / 2 : Rational) ^ vertical.depth +
        256 * (1 / 2 : Rational) ^ quarter.depth) +
        4 * Quadrature.thirdProductRate * (1 / 2 : Rational) ^ quarter.depth := by
  let unitArea := projectiveUnitSquareArea horizontal vertical quarter
  let edge := Cell.taggedReading horizontal.cells (projectiveEdgeArea quarter)
  let anchor := 3 * quarter.read 3 * quarter.thirdRead
  have yPaid := projectiveUnitSquareArea_edge_error horizontal vertical quarter
  have xPaid := projectiveEdgeArea_error horizontal quarter
  change Fraction.abs (unitArea - edge) ≤ _ at yPaid
  change Fraction.abs (edge - anchor) ≤ _ at xPaid
  have squarePaid := (abs_add_le_direct (unitArea - edge) (edge - anchor)).trans
    (Arithmetic.add_le_add_direct yPaid xPaid)
  have squareDifference : (unitArea - edge) + (edge - anchor) = unitArea - anchor := by ring1
  rw [squareDifference] at squarePaid
  have twelvePaid := Arithmetic.mul_le_mul_of_nonneg_left_direct squarePaid
    (by decide +kernel : (0 : Rational) ≤ 12)
  have fourPaid := Arithmetic.mul_le_mul_of_nonneg_left_direct quarter.third_product_error
    (by decide +kernel : (0 : Rational) ≤ 4)
  change Fraction.abs (12 * unitArea - quarter.fullTurnDenominator) ≤ _
  rw [show 12 * unitArea - quarter.fullTurnDenominator =
    12 * (unitArea - anchor) + 4 * (9 * quarter.read 3 * quarter.thirdRead - quarter.read 1 ^ 2) by
      unfold anchor Quadrature.fullTurnDenominator
      ring1]
  refine (abs_add_le_direct _ _).trans ?_
  rw [abs_mul_direct, abs_mul_direct, show Fraction.abs (12 : Rational) = 12 by decide +kernel,
    show Fraction.abs (4 : Rational) = 4 by decide +kernel]
  exact (Arithmetic.add_le_add_direct twelvePaid fourPaid).trans_eq (by ring1)

end Purelib.Geometry.Surfaces.Implicit.GaussMap
