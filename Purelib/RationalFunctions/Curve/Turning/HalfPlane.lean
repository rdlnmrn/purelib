module

import Purelib.RationalFunctions.Curve.Turning.Map.Differential
public import Purelib.RationalFunctions.Curve.Turning.Expression
public import Purelib.Integration.Partition.Affine.Normalization
import Purelib.RationalFunctions.Curve.Turning.Program
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
public import Purelib.RationalFunctions.Curve.Canonical.Circle.Source.Affine
public import Purelib.Geometry.Rational.Plane.Turn.Path.HalfPlane
public import Purelib.Geometry.Rational.Plane.Turn.Path.Cover
import Purelib.Integration.Program.Gaussian.Rational
import Purelib.Integration.Program.Gaussian.Admission.Restriction
public import Purelib.Integration.Program.Gaussian.Combination
import Purelib.RationalFunctions.Curve.Turning.Restriction
import Purelib.Data.List.Map
import Purelib.Data.List.Reverse
import Purelib.Data.Rat.Interval.Partition.Chain
import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
import Purelib.Data.Gaussian.Norm.Sum.Bounds
import Purelib.Data.Gaussian.Norm.Sum.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Integration.Program.Comparison
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Algebra.FiniteSum.Rational.Squares
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Vector.Basic
import Purelib.Data.Vector.Dependent
public import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.HalfPlane
public import Purelib.Polynomial.Dense.Rational.Bounds.Quotient
import Purelib.Integration.Program.Gaussian.Admission.Reparameterization
import Purelib.Data.Gaussian.Basic
import Purelib.RationalFunctions.Curve.Canonical.Line.Segment
public import Purelib.RationalFunctions.Curve.Canonical.Line.Program
import Purelib.Data.Rat.Bounds.Square
import Purelib.Polynomial.Clearance.Pair.Basic
import Purelib.Data.Rat.Interval.ConvexCombination
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Plane.Quadrant
import Purelib.Data.Rat.Sign.Typed.Compatibility
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-!
# Original rational-curve coefficients in certified half-plane charts

The actual retained preparation, cleared polynomial edge, whole-cell sign
certificate and derivative banks determine one normalized rational coordinate.
The genuine quotient-curve tangent identifies its actual angular coefficient
with the same finite half-circle kernel, without a source or winding premise.
-/

public section

namespace Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared

open Purelib
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Rat (Interval)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Rational.Plane
open Purelib.Geometry.Plane (Quadrant Point)
open Purelib.Data (Sign)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.Polynomial.Dense.Rational.Bounds
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Geometry.Rational.Plane.Turn.Path.HalfPlane (PivotCertificate)
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)

/-- The original whole-cell half-plane certificate excludes zero on the same defined quotient position. -/
theorem halfPlane_position_nonzero {curve : RationalCurve} {start stop : Rational}
    (prepared : Prepared curve start stop) {interval : Interval.Bounds}
    (cell : Turn.Path.HalfPlane prepared.edge interval) {time : Rational}
    (inside : interval.Contains time) (defined : curve.denominatorAt time ≠ 0) :
    prepared.position 1 time ≠ 0 := by
  intro zero
  have reading := prepared.value_eq 1 time defined
  rewrite [zero] at reading
  have real := congrArg Pair.re reading
  have imaginary := congrArg Pair.im reading
  change prepared.edge.realPart.eval time = (curve.denominatorAt time).normSq * 0 at real
  change prepared.edge.imagPart.eval time = (curve.denominatorAt time).normSq * 0 at imaginary
  rewrite [Data.Rat.Fraction.Field.mul_zero_direct] at real imaginary
  rcases cell.eval_ne_zero inside with nonzero | nonzero
  · exact nonzero real
  · exact nonzero imaginary

/-- The same physical quotient curve has the genuine angular ratio reading of its original certified half-plane.

The supplied coordinate tables, derivative vector and formal derivative
identities retain the original caches. The original cleared-edge tangent law
removes its actual positive denominator scaling; the sign certificate supplies
zero exclusion throughout the original cell.
-/
theorem halfPlane_turning_ratio {curve : RationalCurve} {start stop : Rational}
    (prepared : Prepared curve start stop) {interval : Interval.Bounds}
    (cell : Turn.Path.HalfPlane prepared.edge interval)
    (partials : VectorData CoordinatePolynomial 2) (partials_original : partials = prepared.edge.derivatives)
    (pivot transverse pivotDerivative transverseDerivative : CoordinatePolynomial)
    (pivot_original : pivot = cell.pivot) (transverse_original : transverse = cell.transverse)
    (pivotDerivative_original : pivotDerivative = Dense.Derivative.derivative pivot)
    (transverseDerivative_original : transverseDerivative = Dense.Derivative.derivative transverse)
    {time : Rational} (inside : interval.Contains time) (defined : curve.denominatorAt time ≠ 0) :
    Turn.Differential.eta (prepared.position 1 time) (prepared.tangent 1 time) =
      ((pivot.eval time * transverseDerivative.eval time - transverse.eval time * pivotDerivative.eval time) /
        pivot.eval time ^ 2) / (1 + (transverse.eval time / pivot.eval time) ^ 2) := by
  have pivotDerivative_actual : pivotDerivative = Dense.Derivative.derivative cell.pivot :=
    pivotDerivative_original.trans (congrArg Dense.Derivative.derivative pivot_original)
  have transverseDerivative_actual : transverseDerivative = Dense.Derivative.derivative cell.transverse :=
    transverseDerivative_original.trans (congrArg Dense.Derivative.derivative transverse_original)
  have physical := prepared.edge_turning_parameter (by decide : (0 : Rational) < 1)
    partials partials_original time defined (prepared.halfPlane_position_nonzero cell inside defined)
  have ratio := cell.turning_ratio partials partials_original pivotDerivative transverseDerivative
    pivotDerivative_actual transverseDerivative_actual inside
  rewrite [← pivot_original, ← transverse_original] at ratio
  exact physical.symm.trans ratio

/-- The actual original prepared coefficient is the genuine normalized half-circle kernel pullback.

The original cell's interval is the preparation's retained oriented parameter
interval. Actual domain and cell membership concern its same physical point.
The cached normalization factor retains its reciprocal equation; the source
and geometric identities follow from the original derivative banks.
-/
theorem halfPlane_normalized_coefficient {curve : RationalCurve} {interval : Interval.Bounds}
    (prepared : Prepared curve interval.lower interval.upper)
    (cell : Turn.Path.HalfPlane prepared.edge interval)
    (partials : VectorData CoordinatePolynomial 2) (partials_original : partials = prepared.edge.derivatives)
    (pivot transverse pivotDerivative transverseDerivative : CoordinatePolynomial)
    (pivot_original : pivot = cell.pivot) (transverse_original : transverse = cell.transverse)
    (pivotDerivative_original : pivotDerivative = Dense.Derivative.derivative pivot)
    (transverseDerivative_original : transverseDerivative = Dense.Derivative.derivative transverse)
    (radius factor time : Rational) (radiusPositive : 0 < radius)
    (factor_original : factor = 1 / (2 * radius))
    (inside : interval.Contains (interval.lower + (interval.upper - interval.lower) * time))
    (defined : curve.denominatorAt (interval.lower + (interval.upper - interval.lower) * time) ≠ 0) :
    prepared.turningCoefficient 1 time =
      (⟨2 * radius / (1 + (-radius + 2 * radius *
        Quotient.normalize transverse pivot interval radius factor time) ^ 2), 0⟩ : Canonical) *
          ⟨Quotient.normalizeTangent transverse pivot transverseDerivative pivotDerivative
            interval factor time, 0⟩ := by
  have physical := prepared.halfPlane_turning_ratio cell partials partials_original
    pivot transverse pivotDerivative transverseDerivative pivot_original transverse_original
    pivotDerivative_original transverseDerivative_original inside defined
  have normalized := Quotient.normalize_kernel transverse pivot transverseDerivative pivotDerivative interval
    radius factor time radiusPositive factor_original
  dsimp only [turningCoefficient]
  rewrite [physical]
  apply Data.Gaussian.Basic.ext
  · change (interval.upper - interval.lower) * _ = _ * _ - 0 * 0
    exact normalized.trans (by ring1)
  · change 0 = _ * 0 + 0 * _
    ring1

/-- The original cleared edge has the same imaginary/real coordinate ratio as its actual defined curve position. -/
theorem edge_imaginary_div_real {curve : RationalCurve} {start stop : Rational}
    (prepared : Prepared curve start stop) (time : Rational) (defined : curve.denominatorAt time ≠ 0) :
    prepared.edge.imagPart.eval time / prepared.edge.realPart.eval time =
      (prepared.position 1 time).im / (prepared.position 1 time).re := by
  have original := prepared.value_eq 1 time defined
  have real := congrArg Pair.re original
  have imaginary := congrArg Pair.im original
  change prepared.edge.realPart.eval time =
    (curve.denominatorAt time).normSq * (prepared.position 1 time).re at real
  change prepared.edge.imagPart.eval time =
    (curve.denominatorAt time).normSq * (prepared.position 1 time).im at imaginary
  rewrite [real, imaginary]
  exact Data.Rat.Fraction.Field.mul_div_mul_left_direct _ _ _ (prepared.scale_positive time defined).ne'

/-- The original cleared edge has the same oriented negative-real/imaginary ratio as its actual defined position. -/
theorem edge_neg_real_div_imaginary {curve : RationalCurve} {start stop : Rational}
    (prepared : Prepared curve start stop) (time : Rational) (defined : curve.denominatorAt time ≠ 0) :
    -prepared.edge.realPart.eval time / prepared.edge.imagPart.eval time =
      -(prepared.position 1 time).re / (prepared.position 1 time).im := by
  have original := prepared.value_eq 1 time defined
  have real := congrArg Pair.re original
  have imaginary := congrArg Pair.im original
  change prepared.edge.realPart.eval time =
    (curve.denominatorAt time).normSq * (prepared.position 1 time).re at real
  change prepared.edge.imagPart.eval time =
    (curve.denominatorAt time).normSq * (prepared.position 1 time).im at imaginary
  rewrite [real, imaginary]
  rewrite [show -((curve.denominatorAt time).normSq * (prepared.position 1 time).re) =
    (curve.denominatorAt time).normSq * (-(prepared.position 1 time).re) by ring1]
  exact Data.Rat.Fraction.Field.mul_div_mul_left_direct _ _ _ (prepared.scale_positive time defined).ne'

/-- A genuine nonzero chosen coordinate gives the original physical curve's oriented slope-kernel coefficient.

The axis flag chooses the real coordinate or its orientation-preserving
quarter rotation. Every polynomial and derivative table remains supplied
with its original defining identity. The nonzero coordinate is geometric
evidence and need not arise from a successful conservative sign check.
-/
theorem coordinate_turning_ratio {curve : RationalCurve} {start stop : Rational}
    (prepared : Prepared curve start stop) (imaginary : Bool)
    (partials : VectorData CoordinatePolynomial 2) (partials_original : partials = prepared.edge.derivatives)
    (pivot transverse pivotDerivative transverseDerivative : CoordinatePolynomial)
    (pivot_original : pivot = if imaginary then prepared.edge.imagPart else prepared.edge.realPart)
    (transverse_original : transverse = if imaginary then -prepared.edge.realPart else prepared.edge.imagPart)
    (pivotDerivative_original : pivotDerivative = Dense.Derivative.derivative pivot)
    (transverseDerivative_original : transverseDerivative = Dense.Derivative.derivative transverse)
    (time : Rational) (defined : curve.denominatorAt time ≠ 0) (nonzero : pivot.eval time ≠ 0) :
    Turn.Differential.eta (prepared.position 1 time) (prepared.tangent 1 time) =
      ((pivot.eval time * transverseDerivative.eval time - transverse.eval time * pivotDerivative.eval time) /
        pivot.eval time ^ 2) / (1 + (transverse.eval time / pivot.eval time) ^ 2) := by
  have positionNonzero : prepared.position 1 time ≠ 0 := by
    intro zero
    have reading := prepared.value_eq 1 time defined
    rewrite [zero] at reading
    cases imaginary with
    | false =>
        have coordinate := congrArg Pair.re reading
        change prepared.edge.realPart.eval time = (curve.denominatorAt time).normSq * 0 at coordinate
        apply nonzero
        rewrite [pivot_original, ite_eq_right (by decide), coordinate, Data.Rat.Fraction.Field.mul_zero_direct]
        rfl
    | true =>
        have coordinate := congrArg Pair.im reading
        change prepared.edge.imagPart.eval time = (curve.denominatorAt time).normSq * 0 at coordinate
        apply nonzero
        rewrite [pivot_original, ite_eq_left (by decide), coordinate, Data.Rat.Fraction.Field.mul_zero_direct]
        rfl
  have physical := prepared.edge_turning_parameter (by decide : (0 : Rational) < 1)
    partials partials_original time defined positionNonzero
  apply physical.symm.trans
  dsimp only [Turn.Path.turning]
  rewrite [PolynomialEdge.tangent_readback prepared.edge partials partials_original]
  rewrite [pivotDerivative_original, transverseDerivative_original, pivot_original, transverse_original]
  cases imaginary with
  | false =>
      simp only [-eq_self, -iff_self, ite_eq_right (by decide : (false : Bool) ≠ true)] at nonzero ⊢
      have original := Turn.Differential.coordinate_ratio (by decide : (0 : Rational) < 1)
        (⟨prepared.edge.realPart.eval time, prepared.edge.imagPart.eval time⟩ : Pair Rational 1)
        ⟨(Dense.Derivative.derivative prepared.edge.realPart).eval time,
          (Dense.Derivative.derivative prepared.edge.imagPart).eval time⟩
        (by simpa only [-eq_self, -iff_self, pivot_original,
          ite_eq_right (by decide : (false : Bool) ≠ true)] using nonzero)
      rewrite [Data.Rat.Fraction.Field.one_mul] at original
      exact original
  | true =>
      simp only [-eq_self, -iff_self, ite_eq_left (by decide : (true : Bool) = true),
        Dense.Derivative.eval_derivative_neg, Dense.Basic.DensePolynomial.eval_neg]
      have original := Turn.Differential.coordinate_ratio (by decide : (0 : Rational) < 1)
        (⟨prepared.edge.imagPart.eval time, -prepared.edge.realPart.eval time⟩ : Pair Rational 1)
        ⟨(Dense.Derivative.derivative prepared.edge.imagPart).eval time,
          -(Dense.Derivative.derivative prepared.edge.realPart).eval time⟩
        (by simpa only [-eq_self, -iff_self, pivot_original,
          ite_eq_left (by decide : (true : Bool) = true)] using nonzero)
      rewrite [Data.Rat.Fraction.Field.one_mul] at original
      have rotated : Turn.Differential.eta
          (⟨prepared.edge.realPart.eval time, prepared.edge.imagPart.eval time⟩ : Pair Rational 1)
          ⟨(Dense.Derivative.derivative prepared.edge.realPart).eval time,
            (Dense.Derivative.derivative prepared.edge.imagPart).eval time⟩ =
        Turn.Differential.eta (⟨prepared.edge.imagPart.eval time, -prepared.edge.realPart.eval time⟩ : Pair Rational 1)
          ⟨(Dense.Derivative.derivative prepared.edge.imagPart).eval time,
            -(Dense.Derivative.derivative prepared.edge.realPart).eval time⟩ := by
        dsimp only [Turn.Differential.eta, Pair.norm]
        apply congrArg₂ (fun first second : Rational => first / second)
        · ring1
        · ring1
      exact rotated.trans original

/-- The genuine chosen-coordinate normalization pulls back the same finite half-circle kernel.

This actual coefficient identity uses the original curve preparation and
cached polynomial derivatives. Its only geometric domain hypothesis is
nonvanishing of the same pivot at the actual original interval point.
-/
theorem coordinate_normalized_coefficient {curve : RationalCurve} {interval : Interval.Bounds}
    (prepared : Prepared curve interval.lower interval.upper) (imaginary : Bool)
    (partials : VectorData CoordinatePolynomial 2) (partials_original : partials = prepared.edge.derivatives)
    (pivot transverse pivotDerivative transverseDerivative : CoordinatePolynomial)
    (pivot_original : pivot = if imaginary then prepared.edge.imagPart else prepared.edge.realPart)
    (transverse_original : transverse = if imaginary then -prepared.edge.realPart else prepared.edge.imagPart)
    (pivotDerivative_original : pivotDerivative = Dense.Derivative.derivative pivot)
    (transverseDerivative_original : transverseDerivative = Dense.Derivative.derivative transverse)
    (radius factor time : Rational) (radiusPositive : 0 < radius)
    (factor_original : factor = 1 / (2 * radius))
    (defined : curve.denominatorAt (interval.lower + (interval.upper - interval.lower) * time) ≠ 0)
    (nonzero : pivot.eval (interval.lower + (interval.upper - interval.lower) * time) ≠ 0) :
    prepared.turningCoefficient 1 time =
      (⟨2 * radius / (1 + (-radius + 2 * radius *
        Quotient.normalize transverse pivot interval radius factor time) ^ 2), 0⟩ : Canonical) *
          ⟨Quotient.normalizeTangent transverse pivot transverseDerivative pivotDerivative
            interval factor time, 0⟩ := by
  have physical := prepared.coordinate_turning_ratio imaginary partials partials_original
    pivot transverse pivotDerivative transverseDerivative pivot_original transverse_original
    pivotDerivative_original transverseDerivative_original _ defined nonzero
  have normalized := Quotient.normalize_kernel transverse pivot transverseDerivative pivotDerivative interval
    radius factor time radiusPositive factor_original
  dsimp only [turningCoefficient]
  rewrite [physical]
  apply Data.Gaussian.Basic.ext
  · change (interval.upper - interval.lower) * _ = _ * _ - 0 * 0
    exact normalized.trans (by ring1)
  · change 0 = _ * 0 + 0 * _
    ring1

/-- Equal actual positions give equal chosen-coordinate ratios on both original prepared curves.

Positive clearing scales cancel from the original coordinate ratios.
Neither curve, derivative bank nor parameter interval is replaced by its
cleared polynomial value when identifying the physical endpoint.
-/
theorem coordinate_ratio_eq_of_position_eq {curve otherCurve : RationalCurve}
    {start stop otherStart otherStop : Rational}
    (prepared : Prepared curve start stop) (other : Prepared otherCurve otherStart otherStop)
    (imaginary : Bool) (time otherTime : Rational)
    (defined : curve.denominatorAt time ≠ 0) (otherDefined : otherCurve.denominatorAt otherTime ≠ 0)
    (same : prepared.position 1 time = other.position 1 otherTime) :
    (if imaginary then -prepared.edge.realPart.eval time else prepared.edge.imagPart.eval time) /
        (if imaginary then prepared.edge.imagPart.eval time else prepared.edge.realPart.eval time) =
      (if imaginary then -other.edge.realPart.eval otherTime else other.edge.imagPart.eval otherTime) /
        (if imaginary then other.edge.imagPart.eval otherTime else other.edge.realPart.eval otherTime) := by
  cases imaginary with
  | false =>
      simp only [-eq_self, -iff_self, ite_eq_right (by decide : (false : Bool) ≠ true)]
      rewrite [prepared.edge_imaginary_div_real time defined,
        other.edge_imaginary_div_real otherTime otherDefined, same]
      rfl
  | true =>
      simp only [-eq_self, -iff_self, ite_eq_left (by decide : (true : Bool) = true)]
      rewrite [prepared.edge_neg_real_div_imaginary time defined,
        other.edge_neg_real_div_imaginary otherTime otherDefined, same]
      rfl

/-- A same-sign physical endpoint chord has the genuine chosen-coordinate squared floor.

The retained preparation belongs to the actual affine segment of the two
supplied physical endpoint values. Its original cleared-coordinate law
identifies the affine interpolation, including both endpoints. No whole-chord
strict-sign checker is invoked.
-/
theorem segment_pivot_squared_floor (first last : Canonical)
    (prepared : Prepared (Line.segment first last) 0 1) (imaginary : Bool)
    (pivot : CoordinatePolynomial)
    (pivot_original : pivot = if imaginary then prepared.edge.imagPart else prepared.edge.realPart)
    (floor time : Rational) (floorNonnegative : 0 ≤ floor)
    (firstBound : floor ≤ (if imaginary then first.im else first.re) ^ 2)
    (lastBound : floor ≤ (if imaginary then last.im else last.re) ^ 2)
    (sameSign : 0 ≤ (if imaginary then first.im else first.re) * (if imaginary then last.im else last.re))
    (lower : 0 ≤ time) (upper : time ≤ 1) : floor ≤ pivot.eval time ^ 2 := by
  rewrite [pivot_original]
  cases imaginary with
  | false =>
      simp only [-eq_self, -iff_self,
        ite_eq_right (by decide : (false : Bool) ≠ true)] at firstBound lastBound sameSign ⊢
      rewrite [Line.segment_edge_real]
      exact Data.Rat.Bounds.Square.le_affine_sq_of_same_sign _ _ _ _
        floorNonnegative firstBound lastBound sameSign lower upper
  | true =>
      simp only [-eq_self, -iff_self, ite_eq_left (by decide : (true : Bool) = true)] at firstBound lastBound sameSign ⊢
      rewrite [Line.segment_edge_imaginary]
      exact Data.Rat.Bounds.Square.le_affine_sq_of_same_sign _ _ _ _
        floorNonnegative firstBound lastBound sameSign lower upper

/-- The actual physical endpoint chord stays in the same oriented slope interval as its endpoints.

A genuine positive endpoint pivot product supplies the whole-chord ratio
domain independently of the conservative sign verifier. The retained
cleared numerator and pivot are exactly the original segment coordinates.
-/
theorem segment_ratio_inside (first last : Canonical)
    (prepared : Prepared (Line.segment first last) 0 1) (imaginary : Bool)
    (pivot transverse : CoordinatePolynomial)
    (pivot_original : pivot = if imaginary then prepared.edge.imagPart else prepared.edge.realPart)
    (transverse_original : transverse = if imaginary then -prepared.edge.realPart else prepared.edge.imagPart)
    (lowerBound upperBound time : Rational)
    (firstInside : lowerBound ≤ (if imaginary then -first.re else first.im) /
        (if imaginary then first.im else first.re) ∧
      (if imaginary then -first.re else first.im) / (if imaginary then first.im else first.re) ≤ upperBound)
    (lastInside : lowerBound ≤ (if imaginary then -last.re else last.im) /
        (if imaginary then last.im else last.re) ∧
      (if imaginary then -last.re else last.im) / (if imaginary then last.im else last.re) ≤ upperBound)
    (sameSign : 0 < (if imaginary then first.im else first.re) * (if imaginary then last.im else last.re))
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    lowerBound ≤ transverse.eval time / pivot.eval time ∧
      transverse.eval time / pivot.eval time ≤ upperBound := by
  have original := Geometry.Rational.Box.coordinate_ratio_between firstInside lastInside sameSign ⟨lower, upper⟩
  rewrite [pivot_original, transverse_original]
  cases imaginary with
  | false =>
      simp only [-eq_self, -iff_self, ite_eq_right (by decide : (false : Bool) ≠ true)] at original ⊢
      rewrite [Line.segment_edge_real, Line.segment_edge_imaginary]
      exact original
  | true =>
      simp only [-eq_self, -iff_self, ite_eq_left (by decide : (true : Bool) = true),
        Dense.Basic.DensePolynomial.eval_neg] at original ⊢
      rewrite [Line.segment_edge_real, Line.segment_edge_imaginary]
      rewrite [show -(first.re + time * (last.re - first.re)) =
        -first.re + time * (-last.re - -first.re) by ring1]
      exact original

/-- The chosen original cleared coordinate reads the same physical coordinate times its actual positive scale. -/
theorem coordinate_value_eq {curve : RationalCurve} {start stop : Rational}
    (prepared : Prepared curve start stop) (imaginary : Bool) (pivot : CoordinatePolynomial)
    (pivot_original : pivot = if imaginary then prepared.edge.imagPart else prepared.edge.realPart)
    (time : Rational) (defined : curve.denominatorAt time ≠ 0) :
    pivot.eval time = (curve.denominatorAt time).normSq *
      (if imaginary then (prepared.position 1 time).im else (prepared.position 1 time).re) := by
  have original := prepared.value_eq 1 time defined
  rewrite [pivot_original]
  cases imaginary with
  | false =>
      simp only [-eq_self, -iff_self, ite_eq_right (by decide : (false : Bool) ≠ true)]
      exact congrArg Pair.re original
  | true =>
      simp only [-eq_self, -iff_self, ite_eq_left (by decide : (true : Bool) = true)]
      exact congrArg Pair.im original

/-- An original strict coordinate certificate derives the actual physical endpoint coordinate product.

Both physical points retain their original denominator-domain evidence.
The same positive clearing factors cancel from the original certificate's
strict polynomial product, without selecting a new sign or certificate.
-/
theorem coordinate_position_product_pos {curve : RationalCurve} {start stop : Rational}
    (prepared : Prepared curve start stop) (imaginary : Bool) {interval : Interval.Bounds}
    (pivot : CoordinatePolynomial)
    (pivot_original : pivot = if imaginary then prepared.edge.imagPart else prepared.edge.realPart)
    (certificate : PivotCertificate pivot interval) {first last : Rational}
    (firstInside : interval.Contains first) (lastInside : interval.Contains last)
    (firstDefined : curve.denominatorAt first ≠ 0) (lastDefined : curve.denominatorAt last ≠ 0) :
    0 < (if imaginary then (prepared.position 1 first).im else (prepared.position 1 first).re) *
      (if imaginary then (prepared.position 1 last).im else (prepared.position 1 last).re) := by
  have original := certificate.eval_mul_pos firstInside lastInside
  rewrite [prepared.coordinate_value_eq imaginary pivot pivot_original first firstDefined,
    prepared.coordinate_value_eq imaginary pivot pivot_original last lastDefined] at original
  have scales := Data.Rat.Fraction.Order.Arithmetic.mul_nonneg_direct
    (prepared.scale_positive first firstDefined).le (prepared.scale_positive last lastDefined).le
  exact Data.Rat.Fraction.Order.Arithmetic.pos_of_mul_pos_right_direct
    (original.trans_eq (by ring1)) scales

/-- Original strict source geometry derives a positive endpoint-pivot floor for the genuine physical chord.

The two supplied physical point caches are read at the same original
interval endpoints. Their actual denominator-domain witnesses retain the
positive clearing factors. The same strict certificate derives their
positive coordinate product; its endpoint square minimum is a genuine
whole-chord pivot floor, without a new chord checker or desired source law.
-/
theorem segment_endpoint_floor {curve : RationalCurve} {interval : Interval.Bounds}
    (prepared : Prepared curve interval.lower interval.upper) (imaginary : Bool)
    (pivot : CoordinatePolynomial)
    (pivot_original : pivot = if imaginary then prepared.edge.imagPart else prepared.edge.realPart)
    (certificate : PivotCertificate pivot interval)
    (first last : Canonical) (first_original : first = curve.point interval.lower)
    (last_original : last = curve.point interval.upper)
    (firstDefined : curve.denominatorAt interval.lower ≠ 0)
    (lastDefined : curve.denominatorAt interval.upper ≠ 0)
    (minimum : Rational) (minimum_original : minimum = min
      ((if imaginary then first.im else first.re) ^ 2) ((if imaginary then last.im else last.re) ^ 2)) :
    0 < minimum ∧ minimum ≤ (if imaginary then first.im else first.re) ^ 2 ∧
      minimum ≤ (if imaginary then last.im else last.re) ^ 2 ∧
        0 < (if imaginary then first.im else first.re) * (if imaginary then last.im else last.re) := by
  have positive := prepared.coordinate_position_product_pos imaginary pivot pivot_original certificate
    ⟨Basic.le_refl _, interval.valid⟩ ⟨interval.valid, Basic.le_refl _⟩ firstDefined lastDefined
  change 0 < (if imaginary then (curve.point interval.lower).im else (curve.point interval.lower).re) *
    (if imaginary then (curve.point interval.upper).im else (curve.point interval.upper).re) at positive
  rewrite [← first_original, ← last_original] at positive
  let firstCoordinate := if imaginary then first.im else first.re
  let lastCoordinate := if imaginary then last.im else last.re
  change 0 < firstCoordinate * lastCoordinate at positive
  have firstNonzero : firstCoordinate ≠ 0 := by
    intro zero
    rewrite [zero, Data.Rat.Fraction.Field.zero_mul_direct] at positive
    exact positive.2 positive.1
  have lastNonzero : lastCoordinate ≠ 0 := by
    intro zero
    rewrite [zero, Data.Rat.Fraction.Field.mul_zero_direct] at positive
    exact positive.2 positive.1
  rewrite [minimum_original]
  exact ⟨Basic.lt_min (Arithmetic.exact_rational_sq_pos firstNonzero)
    (Arithmetic.exact_rational_sq_pos lastNonzero), Basic.min_le_left _ _, Basic.min_le_right _ _, positive⟩

/-- A retained source half-plane and physical endpoint caches derive the chord's genuine normalized slope range.

The original source certificate and transverse Horner bound supply a finite
rational slope radius. Its actual denominator clearing identifies both
physical endpoint ratios. The same-sign chord interpolation then preserves
that range throughout its whole unit interval; no target strict-sign checker,
source comparison or assumed derivative estimate is required.
-/
theorem segment_ratio_range {curve : RationalCurve} {interval : Interval.Bounds}
    (prepared : Prepared curve interval.lower interval.upper) (cell : Turn.Path.HalfPlane prepared.edge interval)
    (imaginary : Bool)
    (pivot_original : cell.pivot = if imaginary then prepared.edge.imagPart else prepared.edge.realPart)
    (transverse_original : cell.transverse = if imaginary then -prepared.edge.realPart else prepared.edge.imagPart)
    (bounds : Bounds.Horner) (bounds_original : bounds = Lipschitz.denseHornerSqBounds cell.transverse interval)
    (floor : Rational) (floor_original : floor = cell.pivotCertificate.squaredFloor)
    (radius : Rational) (radiusBound : Turn.Path.HalfPlane.ratioRadius bounds floor ≤ radius)
    (first last : Canonical) (first_original : first = curve.point interval.lower)
    (last_original : last = curve.point interval.upper)
    (firstDefined : curve.denominatorAt interval.lower ≠ 0)
    (lastDefined : curve.denominatorAt interval.upper ≠ 0)
    (chord : Prepared (Line.segment first last) 0 1) (pivot transverse : CoordinatePolynomial)
    (chordPivot_original : pivot = if imaginary then chord.edge.imagPart else chord.edge.realPart)
    (chordTransverse_original : transverse = if imaginary then -chord.edge.realPart else chord.edge.imagPart) :
    0 < radius ∧ ∀ time : Rational, 0 ≤ time → time ≤ 1 →
      -radius ≤ transverse.eval time / pivot.eval time ∧ transverse.eval time / pivot.eval time ≤ radius := by
  have positive : 0 < radius :=
    (Turn.Path.HalfPlane.ratioRadius_pos bounds floor (by
      rewrite [bounds_original]
      exact (Lipschitz.denseHornerSqBounds_nonneg cell.transverse interval).1)
      (floor_original.symm ▸ cell.pivotCertificate.squaredFloor_pos)).trans_le radiusBound
  have endpoint (point : Canonical) (time : Rational) (inside : interval.Contains time)
      (same : point = curve.point time) (defined : curve.denominatorAt time ≠ 0) :
      -radius ≤ (if imaginary then -point.re else point.im) / (if imaginary then point.im else point.re) ∧
        (if imaginary then -point.re else point.im) / (if imaginary then point.im else point.re) ≤ radius := by
    have actual := cell.ratio_inside bounds bounds_original floor floor_original inside
    have physical : cell.transverse.eval time / cell.pivot.eval time =
        (if imaginary then -point.re else point.im) / (if imaginary then point.im else point.re) := by
      rewrite [transverse_original, pivot_original]
      cases imaginary with
      | false =>
          simp only [-eq_self, -iff_self, ite_eq_right (by decide : (false : Bool) ≠ true)]
          rewrite [prepared.edge_imaginary_div_real time defined]
          change (curve.point time).im / (curve.point time).re = point.im / point.re
          rewrite [← same]
          rfl
      | true =>
          simp only [-eq_self, -iff_self, ite_eq_left (by decide : (true : Bool) = true),
            Dense.Basic.DensePolynomial.eval_neg]
          rewrite [prepared.edge_neg_real_div_imaginary time defined]
          change -(curve.point time).re / (curve.point time).im = -point.re / point.im
          rewrite [← same]
          rfl
    rewrite [physical] at actual
    exact ⟨(Arithmetic.neg_le_neg_direct radiusBound).trans actual.1, actual.2.trans radiusBound⟩
  have firstInside : interval.Contains interval.lower := ⟨Basic.le_refl _, interval.valid⟩
  have lastInside : interval.Contains interval.upper := ⟨interval.valid, Basic.le_refl _⟩
  have sameSign := prepared.coordinate_position_product_pos imaginary cell.pivot pivot_original cell.pivotCertificate
    firstInside lastInside firstDefined lastDefined
  change 0 < (if imaginary then (curve.point interval.lower).im else (curve.point interval.lower).re) *
    (if imaginary then (curve.point interval.upper).im else (curve.point interval.upper).re) at sameSign
  rewrite [← first_original, ← last_original] at sameSign
  refine ⟨positive, ?_⟩
  intro time lower upper
  exact segment_ratio_inside first last chord imaginary pivot transverse chordPivot_original chordTransverse_original
    (-radius) radius time (endpoint first interval.lower firstInside first_original firstDefined)
    (endpoint last interval.upper lastInside last_original lastDefined) sameSign lower upper

/-- A whole original pivot certificate supplies semantic coordinate products for its same retained scan. -/
theorem coordinate_products_of_certificate {curve : RationalCurve} {start stop parameter : Rational}
    (prepared : Prepared curve start stop) (comparison : Comparison prepared.edge parameter) (imaginary : Bool)
    (pivot : CoordinatePolynomial)
    (pivot_original : pivot = if imaginary then prepared.edge.imagPart else prepared.edge.realPart)
    (certificate : PivotCertificate pivot comparison.interval) :
    comparison.CoordinateProducts imaginary := by
  intro time inside
  rewrite [← pivot_original]
  exact certificate.eval_mul_pos ⟨Basic.le_refl _, comparison.interval.valid⟩ inside

/-- The genuine physical endpoint chord supplies whole-edge semantic coordinate products for its original scan.

The actual first squared pivot and actual first/last pivot product are both
positive. Their affine interpolation is bounded below by their positive
minimum. Original segment-coordinate laws identify that product with the
same supplied comparison's cleared coordinate at every contained time.
-/
theorem segment_coordinate_products {parameter : Rational} (first last : Canonical)
    (prepared : Prepared (Line.segment first last) 0 1) (comparison : Comparison prepared.edge parameter)
    (imaginary : Bool)
    (sameSign : 0 < (if imaginary then first.im else first.re) * (if imaginary then last.im else last.re)) :
    comparison.CoordinateProducts imaginary := by
  let firstPivot := if imaginary then first.im else first.re
  let lastPivot := if imaginary then last.im else last.re
  have firstNonzero : firstPivot ≠ 0 := by
    intro zero
    change 0 < firstPivot * lastPivot at sameSign
    rewrite [zero, Data.Rat.Fraction.Field.zero_mul_direct] at sameSign
    exact sameSign.2 sameSign.1
  have firstPositive : 0 < firstPivot * firstPivot :=
    (Arithmetic.exact_rational_sq_pos firstNonzero).trans_eq (by ring1)
  have lastPositive : 0 < firstPivot * lastPivot := sameSign
  have firstParameter : comparison.interval.lower = 0 := comparison.start_eq.trans prepared.edge_start
  have lastParameter : comparison.interval.upper = 1 := comparison.stop_eq.trans prepared.edge_stop
  have coordinate (time : Rational) :
      (if imaginary then prepared.edge.imagPart else prepared.edge.realPart).eval time =
        firstPivot + time * (lastPivot - firstPivot) := by
    cases imaginary with
    | false =>
        simp only [-eq_self, -iff_self, ite_eq_right (by decide : (false : Bool) ≠ true)]
        exact Line.segment_edge_real first last prepared time
    | true =>
        simp only [-eq_self, -iff_self, ite_eq_left (by decide : (true : Bool) = true)]
        exact Line.segment_edge_imaginary first last prepared time
  intro time inside
  have lower : 0 ≤ time := firstParameter ▸ inside.1
  have upper : time ≤ 1 := lastParameter ▸ inside.2
  have bounded := Geometry.Rational.Box.coordinate_between
    (first := firstPivot * firstPivot) (last := firstPivot * lastPivot)
    ⟨Basic.min_le_left _ _, Basic.le_max_left _ _⟩
    ⟨Basic.min_le_right _ _, Basic.le_max_right _ _⟩ ⟨lower, upper⟩
  have positive := (Basic.lt_min firstPositive lastPositive).trans_le bounded.1
  rewrite [firstParameter, coordinate, coordinate]
  exact positive.trans_eq (by ring1)

/-- A certified original rational curve and its genuine physical endpoint chord have the same retained scan readings.

The actual cached physical endpoint equations derive the chord's positive
coordinate product from the original curve certificate. Both independent
comparisons keep their own covers and endpoint normalization caches. Their
actual quotient-point identities give endpoint direction agreement; the
original semantic half-plane theorem then derives crossings, full lifted
turn and raw-factor-four agreement. No source, turn or count equality is
an input and no conservative chord-sign success is needed.
-/
theorem segment_scan_readbacks {curve : RationalCurve} {start stop parameter : Rational}
    (prepared : Prepared curve start stop) (comparison : Comparison prepared.edge parameter) (imaginary : Bool)
    (pivot : CoordinatePolynomial)
    (pivot_original : pivot = if imaginary then prepared.edge.imagPart else prepared.edge.realPart)
    (certificate : PivotCertificate pivot comparison.interval)
    (defined : ∀ time, comparison.interval.Contains time → curve.denominatorAt time ≠ 0)
    (first last : Canonical)
    (first_original : first = curve.point comparison.interval.lower)
    (last_original : last = curve.point comparison.interval.upper)
    (chord : Prepared (Line.segment first last) 0 1) (chordComparison : Comparison chord.edge parameter) :
    chordComparison.traversal.crossings = comparison.traversal.crossings ∧
      chordComparison.traversal.turn = comparison.traversal.turn ∧
        chord.edge.doubledWinding = prepared.edge.doubledWinding := by
  have firstInside : comparison.interval.Contains comparison.interval.lower :=
    ⟨Basic.le_refl _, comparison.interval.valid⟩
  have lastInside : comparison.interval.Contains comparison.interval.upper :=
    ⟨comparison.interval.valid, Basic.le_refl _⟩
  have products := prepared.coordinate_products_of_certificate comparison imaginary pivot pivot_original certificate
  have physicalProduct := prepared.coordinate_position_product_pos imaginary pivot pivot_original certificate
    firstInside lastInside (defined _ firstInside) (defined _ lastInside)
  change 0 < (if imaginary then (curve.point comparison.interval.lower).im else
    (curve.point comparison.interval.lower).re) * (if imaginary then
    (curve.point comparison.interval.upper).im else (curve.point comparison.interval.upper).re) at physicalProduct
  rewrite [← first_original, ← last_original] at physicalProduct
  have chordProducts := Prepared.segment_coordinate_products first last chord chordComparison imaginary physicalProduct
  have firstParameter : chordComparison.interval.lower = 0 := chordComparison.start_eq.trans chord.edge_start
  have lastParameter : chordComparison.interval.upper = 1 := chordComparison.stop_eq.trans chord.edge_stop
  have firstPoint : (Line.segment first last).point chordComparison.interval.lower = first := by
    rewrite [firstParameter]
    exact (Line.segment_endpoints first last).1
  have lastPoint : (Line.segment first last).point chordComparison.interval.upper = last := by
    rewrite [lastParameter]
    exact (Line.segment_endpoints first last).2
  have initial := prepared.sample_direction_eq_of_point_eq chord parameter _ _
    comparison.traversal.initial chordComparison.traversal.initial
    (defined _ firstInside) (Line.segment_defined first last _) (first_original.symm.trans firstPoint.symm)
  have terminal := prepared.sample_direction_eq_of_point_eq chord parameter _ _
    comparison.traversal.terminal chordComparison.traversal.terminal
    (defined _ lastInside) (Line.segment_defined first last _) (last_original.symm.trans lastPoint.symm)
  exact ⟨comparison.crossings_eq_of_coordinate_products chordComparison imaginary products chordProducts
      initial.symm terminal.symm,
    comparison.turn_eq_of_coordinate_products chordComparison imaginary products chordProducts
      initial.symm terminal.symm,
    comparison.raw_eq_of_coordinate_products chordComparison imaginary products chordProducts
      initial.symm terminal.symm⟩

section CoverSegmentScans

open Purelib.Data.Vector (DependentVector)
open Purelib.Data.List.OfFn.Basic
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Resolution)

/-- The complete physical chord word reads the same original whole scanner's signed crossing count.

The indexed source comparisons adopt precisely the supplied original
compared-leaf occurrences, in their exhaustive original order. Genuine
strict source certificates and physical endpoint equations identify each
independently scanned endpoint chord with that source leaf. The retained
resolution's structural crossing law then derives the whole count, with
all signed multiplicities and the original included-cut convention intact.
No local crossing equality, whole count or source comparison is an input.
-/
theorem cover_segment_crossings {curve : RationalCurve} {start stop parameter : Rational}
    (root : Prepared curve start stop) (whole : Comparison root.edge parameter) {count : Nat}
    (entries : Fin count → Resolution.LeafComparison root.edge parameter)
    (entriesOriginal : List.ofFn entries = whole.resolution.comparedLeaves whole.traversal.positive
      whole.traversal.initial whole.traversal.terminal)
    (curves : Fin count → RationalCurve) (starts stops : Fin count → Rational)
    (preparations : DependentVector fun index => Prepared (curves index) (starts index) (stops index))
    (edgesOriginal : ∀ index, root.edge.restrict (entries index).1.1.lower (entries index).1.1.upper =
      (preparations.get index).edge)
    (comparisons : DependentVector fun index => Comparison (preparations.get index).edge parameter)
    (comparisonsOriginal : ∀ index, comparisons.get index = (entries index).2.cast (edgesOriginal index))
    (cells : DependentVector fun index => Turn.Path.HalfPlane (preparations.get index).edge
      (comparisons.get index).interval)
    (defined : ∀ index time, (comparisons.get index).interval.Contains time →
      (curves index).denominatorAt time ≠ 0)
    (first last : Fin count → Canonical)
    (firstOriginal : ∀ index, first index = (curves index).point (comparisons.get index).interval.lower)
    (lastOriginal : ∀ index, last index = (curves index).point (comparisons.get index).interval.upper)
    (chordCurves : Fin count → RationalCurve)
    (chordOriginal : ∀ index, chordCurves index = Line.segment (first index) (last index))
    (chords : DependentVector fun index => Prepared (chordCurves index) 0 1)
    (chordComparisons : DependentVector fun index => Comparison (chords.get index).edge parameter) :
    ((List.ofFn (fun index : Fin count => index)).map
      (fun index => (chordComparisons.get index).traversal.crossings)).foldr Int.add 0 =
        whole.traversal.crossings := by
  have localCount (index : Fin count) : (chordComparisons.get index).traversal.crossings =
      (comparisons.get index).traversal.crossings := by
    let chord := (chords.get index).cast (chordOriginal index)
    have edge := ((chords.get index).cast_edge (chordOriginal index)).symm
    let scanned := (chordComparisons.get index).cast edge
    have actual := (preparations.get index).segment_scan_readbacks (comparisons.get index)
      (cells.get index).axis (cells.get index).pivot (cells.get index).pivot_axis
      (cells.get index).pivotCertificate (defined index) (first index) (last index)
      (firstOriginal index) (lastOriginal index) chord scanned
    exact ((chordComparisons.get index).cast_crossings edge).symm.trans actual.1
  have rows :
      (List.ofFn (fun index : Fin count => index)).map
          (fun index => (chordComparisons.get index).traversal.crossings) =
        (whole.resolution.comparedLeaves whole.traversal.positive
          whole.traversal.initial whole.traversal.terminal).map (fun entry => entry.2.traversal.crossings) := by
    rewrite [map_ofFn, ← entriesOriginal, map_ofFn]
    apply ofFn_congr
    intro index
    exact (localCount index).trans ((congrArg (fun actual : Comparison (preparations.get index).edge parameter =>
      actual.traversal.crossings) (comparisonsOriginal index)).trans
        ((entries index).2.cast_crossings (edgesOriginal index)))
  have actual := whole.resolution.comparedLeaves_crossings whole.traversal.positive
    whole.traversal.initial whole.traversal.terminal
  have original := whole.traversal.crossings_eq
  rewrite [whole.cover_eq] at original
  exact (congrArg (fun readings : List Int => readings.foldr Int.add 0) rows).trans
    (actual.trans original.symm)

end CoverSegmentScans

section SegmentIntervals

open Purelib.Polynomial.Ascending.Rational
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.Data.Rat.Geometric
open Purelib.Polynomial.Ascending.Rational.Basic renaming CoefficientPolynomial → ScalarPolynomial

/-- Endpoint pivot evidence and actual affine quadrance bound every physical point of an original segment interval.

The supplied whole preparation retains the original pivot table. Its true
endpoint floor and sign product pay the lower norm bound; the original
endpoint quadrances pay the upper bound. The interval endpoints may be
reversed or equal, and their actual unit-range evidence bounds every
normalized source parameter.
-/
theorem segment_interval_norm_bounds (source : RationalCurve) (first last : Canonical)
    (source_original : source = Line.segment first last) (whole : Prepared source 0 1)
    (imaginary : Bool) (pivot : CoordinatePolynomial)
    (pivot_original : pivot = if imaginary then whole.edge.imagPart else whole.edge.realPart)
    (minimum ceiling : Rational) (minimumNonnegative : 0 ≤ minimum)
    (firstBound : minimum ≤ (if imaginary then first.im else first.re) ^ 2)
    (lastBound : minimum ≤ (if imaginary then last.im else last.re) ^ 2)
    (sameSign : 0 ≤ (if imaginary then first.im else first.re) * (if imaginary then last.im else last.re))
    (ceiling_original : ceiling = first.normSq + last.normSq)
    (lowerParameter upperParameter : Rational)
    (initial : 0 ≤ lowerParameter ∧ lowerParameter ≤ 1)
    (terminal : 0 ≤ upperParameter ∧ upperParameter ≤ 1)
    (prepared : Prepared source lowerParameter upperParameter)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    minimum ≤ (prepared.position 1 (lowerParameter + (upperParameter - lowerParameter) * time)).norm ∧
      (prepared.position 1 (lowerParameter + (upperParameter - lowerParameter) * time)).norm ≤ ceiling := by
  cases source_original
  let argument := lowerParameter + (upperParameter - lowerParameter) * time
  have inside := Geometry.Rational.Box.coordinate_between initial terminal ⟨lower, upper⟩
  have sameArgument : lowerParameter + time * (upperParameter - lowerParameter) = argument := by
    dsimp only [argument]
    ring1
  rewrite [sameArgument] at inside
  have floor := whole.segment_pivot_squared_floor first last imaginary pivot pivot_original minimum argument
    minimumNonnegative firstBound lastBound sameSign inside.1 inside.2
  have normReading : (prepared.position 1 argument).norm =
      whole.edge.realPart.eval argument ^ 2 + whole.edge.imagPart.eval argument ^ 2 := by
    rewrite [Line.segment_edge_real, Line.segment_edge_imaginary]
    dsimp only [Prepared.position]
    rewrite [Line.segment_point]
    dsimp only [Pair.norm]
    ring1
  constructor
  · change minimum ≤ (prepared.position 1 argument).norm
    rewrite [normReading]
    rewrite [pivot_original] at floor
    cases imaginary with
    | false =>
        simp only [-eq_self, -iff_self, ite_eq_right (by decide : (false : Bool) ≠ true)] at floor
        have total := Arithmetic.add_le_add_direct floor
          (Arithmetic.sq_nonneg_direct (whole.edge.imagPart.eval argument))
        exact (show minimum = minimum + 0 by ring1).trans_le total
    | true =>
        simp only [-eq_self, -iff_self, ite_eq_left (by decide : (true : Bool) = true)] at floor
        have total := Arithmetic.add_le_add_direct
          (Arithmetic.sq_nonneg_direct (whole.edge.realPart.eval argument)) floor
        exact (show minimum = 0 + minimum by ring1).trans_le total
  · have view : (prepared.position 1 argument).norm = ((Line.segment first last).point argument).normSq := by
      dsimp only [Prepared.position, Pair.norm, Canonical.normSq]
      ring1
    rewrite [ceiling_original]
    exact view.trans_le (Line.segment_norm_le_endpoints first last argument inside.1 inside.2)

set_option genInjectivity false in
/-- Retained original segment curve, endpoints, whole preparation and pivot polynomial. -/
structure SegmentIntervalAnchor where
  /-- The retained segment curve. -/
  source : RationalCurve
  /-- The initial physical endpoint of the segment. -/
  first : Canonical
  /-- The terminal physical endpoint of the segment. -/
  last : Canonical
  /-- Exact provenance identifying the retained curve with the line segment between its endpoints. -/
  source_original : source = Line.segment first last
  /-- The retained unit-interval preparation of the segment curve. -/
  whole : Prepared source 0 1
  /-- Whether the imaginary coordinate is selected as the pivot axis. -/
  imaginary : Bool
  /-- The retained pivot coordinate polynomial on the selected axis. -/
  pivot : CoordinatePolynomial
  /-- Exact coordinate-axis readback for the retained pivot polynomial. -/
  pivot_original : pivot = if imaginary then whole.edge.imagPart else whole.edge.realPart

set_option genInjectivity false in
/-- Retained endpoint pivot-square floor, same-sign evidence and endpoint norm ceiling for a segment. -/
structure SegmentIntervalFloor (anchor : SegmentIntervalAnchor) where
  /-- The retained positive lower bound on the squared pivot coordinate. -/
  minimum : Rational
  /-- The retained upper bound on the segment's physical squared norm. -/
  ceiling : Rational
  /-- Positivity of the retained pivot-square floor. -/
  minimumPositive : 0 < minimum
  /-- Lower bound on the initial endpoint's squared pivot coordinate. -/
  firstBound : minimum ≤ (if anchor.imaginary then anchor.first.im else anchor.first.re) ^ 2
  /-- Lower bound on the terminal endpoint's squared pivot coordinate. -/
  lastBound : minimum ≤ (if anchor.imaginary then anchor.last.im else anchor.last.re) ^ 2
  /-- Nonnegative product confirming both endpoints lie on the same side of the pivot axis. -/
  sameSign : 0 ≤ (if anchor.imaginary then anchor.first.im else anchor.first.re) *
    (if anchor.imaginary then anchor.last.im else anchor.last.re)
  /-- Exact endpoint-quadrance readback for the retained norm ceiling. -/
  ceiling_original : ceiling = anchor.first.normSq + anchor.last.normSq

set_option genInjectivity false in
/-- Retained subinterval endpoints, preparation, turning expression and numerator bound on a segment. -/
structure SegmentIntervalSlice (anchor : SegmentIntervalAnchor) where
  /-- The lower parameter of the retained segment subinterval. -/
  lowerParameter : Rational
  /-- The upper parameter of the retained segment subinterval. -/
  upperParameter : Rational
  /-- Unit-interval membership of the lower parameter. -/
  initial : 0 ≤ lowerParameter ∧ lowerParameter ≤ 1
  /-- Unit-interval membership of the upper parameter. -/
  terminal : 0 ≤ upperParameter ∧ upperParameter ≤ 1
  /-- The retained preparation of the segment curve on the subinterval. -/
  prepared : Prepared anchor.source lowerParameter upperParameter
  /-- The retained rational turning expression on the subinterval. -/
  expression : RationalPolynomial
  /-- Exact segment turning-expression provenance on the retained subinterval. -/
  expression_original : expression = Line.turningExpression anchor.first anchor.last 1 lowerParameter upperParameter
  /-- The retained squared numerator bound on the subinterval. -/
  numeratorBound : Rational
  /-- Exact determinant-square readback for the retained numerator bound. -/
  numeratorBound_original : numeratorBound =
    ((upperParameter - lowerParameter) * (anchor.first.re * anchor.last.im - anchor.first.im * anchor.last.re)) ^ 2

set_option genInjectivity false in
/-- Bundled segment anchor, endpoint floor bounds and subinterval turning expression context. -/
structure SegmentIntervalContext where
  /-- The retained segment curve, endpoints, whole preparation and pivot polynomial. -/
  anchor : SegmentIntervalAnchor
  /-- The retained positive pivot floor, same-sign evidence and endpoint norm ceiling. -/
  floor : SegmentIntervalFloor anchor
  /-- The retained subinterval preparation, turning expression and numerator bound. -/
  slice : SegmentIntervalSlice anchor

set_option genInjectivity false in
/-- Retained executable reciprocal, scaled-numerator, residual and block caches for a segment subinterval. -/
structure SegmentIntervalCachesData where
  /-- The retained reciprocal of the endpoint norm ceiling. -/
  reciprocal : Rational
  /-- The retained ceiling-scaled turning-expression numerator polynomial. -/
  scaledNumerator : ScalarPolynomial
  /-- The retained reciprocal-series residual polynomial for the turning-expression denominator. -/
  residual : ScalarPolynomial
  /-- The retained contraction block count for the floor-to-ceiling ratio. -/
  block : Nat

set_option genInjectivity false in
/-- Defining reciprocal, polynomial-cache and contraction-block readback laws for `SegmentIntervalCachesData`. -/
structure SegmentIntervalCachesLaws (context : SegmentIntervalContext)
    (data : SegmentIntervalCachesData) : Prop where
  /-- Exact ceiling-reciprocal readback. -/
  reciprocal_eq : data.reciprocal = context.floor.ceiling⁻¹
  /-- Exact scaled-numerator readback. -/
  scaled_eq : data.scaledNumerator = Basic.scale data.reciprocal context.slice.expression.numerator
  /-- Exact denominator-residual readback. -/
  residual_eq : data.residual = Reciprocal.residual context.slice.expression.denominator data.reciprocal
  /-- Exact contraction-block readback. -/
  block_eq : data.block = Contraction.block context.floor.minimum context.floor.ceiling

set_option genInjectivity false in
/-- Retained reciprocal, scaled-numerator, residual and contraction-block caches for a segment subinterval. -/
structure SegmentIntervalCaches (context : SegmentIntervalContext) where
  /-- The retained executable reciprocal, scaled-numerator, residual and contraction-block caches. -/
  data : SegmentIntervalCachesData
  /-- The defining readback laws for the retained subinterval caches. -/
  laws : SegmentIntervalCachesLaws context data

namespace SegmentIntervalCaches

/-- Read the retained reciprocal of the endpoint norm ceiling. -/
abbrev reciprocal {context : SegmentIntervalContext} (caches : SegmentIntervalCaches context) : Rational :=
  caches.data.reciprocal

/-- Exact ceiling-reciprocal readback. -/
theorem reciprocal_original {context : SegmentIntervalContext} (caches : SegmentIntervalCaches context) :
    caches.reciprocal = context.floor.ceiling⁻¹ := caches.laws.reciprocal_eq

/-- Read the retained ceiling-scaled turning-expression numerator polynomial. -/
abbrev scaledNumerator {context : SegmentIntervalContext}
    (caches : SegmentIntervalCaches context) : ScalarPolynomial := caches.data.scaledNumerator

/-- Read the retained reciprocal-series residual polynomial for the turning-expression denominator. -/
abbrev residual {context : SegmentIntervalContext}
    (caches : SegmentIntervalCaches context) : ScalarPolynomial := caches.data.residual

/-- Exact scaled-numerator readback. -/
theorem scaled_original {context : SegmentIntervalContext} (caches : SegmentIntervalCaches context) :
    caches.scaledNumerator = Basic.scale caches.reciprocal context.slice.expression.numerator :=
  caches.laws.scaled_eq

/-- Exact denominator-residual readback. -/
theorem residual_original {context : SegmentIntervalContext} (caches : SegmentIntervalCaches context) :
    caches.residual = Reciprocal.residual context.slice.expression.denominator caches.reciprocal :=
  caches.laws.residual_eq

/-- Read the retained contraction block count for the floor-to-ceiling ratio. -/
abbrev block {context : SegmentIntervalContext} (caches : SegmentIntervalCaches context) : Nat :=
  caches.data.block

/-- Exact contraction-block readback. -/
theorem block_original {context : SegmentIntervalContext} (caches : SegmentIntervalCaches context) :
    caches.block = Contraction.block context.floor.minimum context.floor.ceiling := caches.laws.block_eq

end SegmentIntervalCaches

variable (context : SegmentIntervalContext)

/-- Endpoint geometry certifies the retained rational turning expression on its same original segment interval. -/
theorem segment_interval_bounds :
    RefinementProgram.RationalBounds context.slice.expression context.floor.minimum
      context.floor.ceiling context.slice.numeratorBound := by
  rewrite [context.slice.numeratorBound_original]
  exact Line.turningExpression_bounds context.anchor.source context.anchor.first context.anchor.last
    context.anchor.source_original context.slice.prepared 1 context.slice.expression context.slice.expression_original
    context.floor.minimum context.floor.ceiling context.floor.minimumPositive
    (segment_interval_norm_bounds context.anchor.source context.anchor.first context.anchor.last
      context.anchor.source_original context.anchor.whole context.anchor.imaginary context.anchor.pivot
      context.anchor.pivot_original context.floor.minimum context.floor.ceiling context.floor.minimumPositive.le
      context.floor.firstBound context.floor.lastBound context.floor.sameSign context.floor.ceiling_original
      context.slice.lowerParameter context.slice.upperParameter context.slice.initial context.slice.terminal
      context.slice.prepared)

variable (caches : SegmentIntervalCaches context)

/-- Adopt actual interval expression and reciprocal caches and construct its genuine original physical source program.

The common reciprocal and contraction block are supplied original caches.
Only the actual interval numerator/residual and retained scalar error budget
vary between occurrences. Genuine endpoint bounds derive the admission
payment; no source output or period is selected by this constructor.
-/
def segment_interval_program : RefinementProgram :=
  RefinementProgram.ofRationalCaches context.slice.expression context.floor.minimum context.floor.ceiling
    context.slice.numeratorBound caches.reciprocal (segment_interval_bounds context)
    caches.reciprocal_original caches.scaledNumerator caches.residual caches.scaled_original caches.residual_original
    caches.block caches.block_original

/-- The same adopted interval program admits the actual original prepared curve's turning coefficient.

The program is supplied with its exact constructor provenance. Original
quotient derivatives identify the physical coefficient, and the genuine
endpoint norm floor excludes its denominator throughout the same interval.
-/
theorem segment_interval_program_admitted (program : RefinementProgram)
    (program_original : program = segment_interval_program context caches) :
    program.Admits (context.slice.prepared.turningCoefficient 1) := by
  rewrite [program_original]
  apply (RefinementProgram.ofRationalCaches_admits context.slice.expression context.floor.minimum context.floor.ceiling
    context.slice.numeratorBound caches.reciprocal (segment_interval_bounds context)
    caches.reciprocal_original caches.scaledNumerator caches.residual caches.scaled_original caches.residual_original
    caches.block caches.block_original).congr
  intro time lower upper
  have bounds := segment_interval_norm_bounds context.anchor.source context.anchor.first context.anchor.last
    context.anchor.source_original context.anchor.whole context.anchor.imaginary context.anchor.pivot
    context.anchor.pivot_original context.floor.minimum context.floor.ceiling context.floor.minimumPositive.le
    context.floor.firstBound context.floor.lastBound context.floor.sameSign context.floor.ceiling_original
    context.slice.lowerParameter context.slice.upperParameter context.slice.initial context.slice.terminal
    context.slice.prepared time lower upper
  exact Line.turningExpression_coefficient context.anchor.source context.anchor.first context.anchor.last
    context.anchor.source_original context.slice.prepared 1 context.slice.expression context.slice.expression_original
    time (context.floor.minimumPositive.trans_le bounds.1).ne'

end SegmentIntervals

section HalfPlaneSegmentSources

open Purelib.Polynomial.Ascending.Rational
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.Data.Rat.Geometric
open Purelib.Polynomial.Ascending.Rational.Basic renaming CoefficientPolynomial → ScalarPolynomial

set_option genInjectivity false in
/-- Retained executable endpoints, chord curve, preparation, pivot polynomial and floor for a half-plane cell. -/
structure HalfPlaneChordCoreData where
  /-- The retained physical initial point of the source interval. -/
  first : Canonical
  /-- The retained physical terminal point of the source interval. -/
  last : Canonical
  /-- The retained endpoint-chord curve. -/
  target : RationalCurve
  /-- The retained unit-interval preparation of the endpoint chord. -/
  chord : Prepared target 0 1
  /-- The retained pivot coordinate polynomial of the endpoint chord on the source cell's axis. -/
  pivot : CoordinatePolynomial
  /-- The retained endpoint pivot-square minimum on the source cell's axis. -/
  minimum : Rational

set_option genInjectivity false in
/-- Defining endpoint, domain, chord-segment, pivot and minimum laws for `HalfPlaneChordCoreData`. -/
structure HalfPlaneChordCoreLaws {curve : RationalCurve} {interval : Interval.Bounds}
    (prepared : Prepared curve interval.lower interval.upper) (cell : Turn.Path.HalfPlane prepared.edge interval)
    (data : HalfPlaneChordCoreData) : Type where
  /-- Exact initial-endpoint readback on the original curve. -/
  first_eq : data.first = curve.point interval.lower
  /-- Exact terminal-endpoint readback on the original curve. -/
  last_eq : data.last = curve.point interval.upper
  /-- Nonzero denominator evidence across the whole source parameter interval. -/
  domain : ∀ time, interval.Contains time → curve.denominatorAt time ≠ 0
  /-- Exact line-segment provenance for the retained chord curve. -/
  target_eq : data.target = Line.segment data.first data.last
  /-- Exact coordinate-axis readback for the retained chord pivot polynomial. -/
  pivot_eq : data.pivot = if cell.axis then data.chord.edge.imagPart else data.chord.edge.realPart
  /-- Exact endpoint-minimum readback on the source cell's selected coordinate axis. -/
  minimum_eq : data.minimum =
    min ((if cell.axis then data.first.im else data.first.re) ^ 2)
      ((if cell.axis then data.last.im else data.last.re) ^ 2)

set_option genInjectivity false in
/-- Retained physical endpoints, denominator domain, chord preparation and axis-pivot floor for a half-plane cell. -/
structure HalfPlaneChordCore {curve : RationalCurve} {interval : Interval.Bounds}
    (prepared : Prepared curve interval.lower interval.upper) (cell : Turn.Path.HalfPlane prepared.edge interval) where
  /-- The retained executable endpoints, chord curve, preparation, pivot polynomial and floor. -/
  data : HalfPlaneChordCoreData
  /-- The defining endpoint, domain, chord-segment, pivot and minimum laws. -/
  laws : HalfPlaneChordCoreLaws prepared cell data

namespace HalfPlaneChordCore

/-- Read the retained physical initial point of the source interval. -/
abbrev first {curve : RationalCurve} {interval : Interval.Bounds}
    {prepared : Prepared curve interval.lower interval.upper} {cell : Turn.Path.HalfPlane prepared.edge interval}
    (core : HalfPlaneChordCore prepared cell) : Canonical := core.data.first

/-- Read the retained physical terminal point of the source interval. -/
abbrev last {curve : RationalCurve} {interval : Interval.Bounds}
    {prepared : Prepared curve interval.lower interval.upper} {cell : Turn.Path.HalfPlane prepared.edge interval}
    (core : HalfPlaneChordCore prepared cell) : Canonical := core.data.last

/-- Exact initial-endpoint readback on the original curve. -/
theorem firstOriginal {curve : RationalCurve} {interval : Interval.Bounds}
    {prepared : Prepared curve interval.lower interval.upper} {cell : Turn.Path.HalfPlane prepared.edge interval}
    (core : HalfPlaneChordCore prepared cell) : core.first = curve.point interval.lower := core.laws.first_eq

/-- Exact terminal-endpoint readback on the original curve. -/
theorem lastOriginal {curve : RationalCurve} {interval : Interval.Bounds}
    {prepared : Prepared curve interval.lower interval.upper} {cell : Turn.Path.HalfPlane prepared.edge interval}
    (core : HalfPlaneChordCore prepared cell) : core.last = curve.point interval.upper := core.laws.last_eq

/-- Nonzero denominator evidence across the whole source parameter interval. -/
theorem domain {curve : RationalCurve} {interval : Interval.Bounds}
    {prepared : Prepared curve interval.lower interval.upper} {cell : Turn.Path.HalfPlane prepared.edge interval}
    (core : HalfPlaneChordCore prepared cell) :
    ∀ time, interval.Contains time → curve.denominatorAt time ≠ 0 := core.laws.domain

/-- Read the retained endpoint-chord curve. -/
abbrev target {curve : RationalCurve} {interval : Interval.Bounds}
    {prepared : Prepared curve interval.lower interval.upper} {cell : Turn.Path.HalfPlane prepared.edge interval}
    (core : HalfPlaneChordCore prepared cell) : RationalCurve := core.data.target

/-- Exact line-segment provenance for the retained chord curve. -/
theorem targetOriginal {curve : RationalCurve} {interval : Interval.Bounds}
    {prepared : Prepared curve interval.lower interval.upper} {cell : Turn.Path.HalfPlane prepared.edge interval}
    (core : HalfPlaneChordCore prepared cell) : core.target = Line.segment core.first core.last :=
  core.laws.target_eq

/-- Read the retained unit-interval preparation of the endpoint chord. -/
abbrev chord {curve : RationalCurve} {interval : Interval.Bounds}
    {prepared : Prepared curve interval.lower interval.upper} {cell : Turn.Path.HalfPlane prepared.edge interval}
    (core : HalfPlaneChordCore prepared cell) : Prepared core.target 0 1 := core.data.chord

/-- Read the retained pivot coordinate polynomial of the endpoint chord on the source cell's axis. -/
abbrev pivot {curve : RationalCurve} {interval : Interval.Bounds}
    {prepared : Prepared curve interval.lower interval.upper} {cell : Turn.Path.HalfPlane prepared.edge interval}
    (core : HalfPlaneChordCore prepared cell) : CoordinatePolynomial := core.data.pivot

/-- Exact coordinate-axis readback for the retained chord pivot polynomial. -/
theorem pivotOriginal {curve : RationalCurve} {interval : Interval.Bounds}
    {prepared : Prepared curve interval.lower interval.upper} {cell : Turn.Path.HalfPlane prepared.edge interval}
    (core : HalfPlaneChordCore prepared cell) :
    core.pivot = if cell.axis then core.chord.edge.imagPart else core.chord.edge.realPart := core.laws.pivot_eq

/-- Read the retained endpoint pivot-square minimum on the source cell's axis. -/
abbrev minimum {curve : RationalCurve} {interval : Interval.Bounds}
    {prepared : Prepared curve interval.lower interval.upper} {cell : Turn.Path.HalfPlane prepared.edge interval}
    (core : HalfPlaneChordCore prepared cell) : Rational := core.data.minimum

/-- Exact endpoint-minimum readback on the source cell's selected coordinate axis. -/
theorem minimumOriginal {curve : RationalCurve} {interval : Interval.Bounds}
    {prepared : Prepared curve interval.lower interval.upper} {cell : Turn.Path.HalfPlane prepared.edge interval}
    (core : HalfPlaneChordCore prepared cell) :
    core.minimum = min ((if cell.axis then core.first.im else core.first.re) ^ 2)
      ((if cell.axis then core.last.im else core.last.re) ^ 2) := core.laws.minimum_eq

end HalfPlaneChordCore

set_option genInjectivity false in
/-- Retained endpoint norm ceiling, unit-interval turning expression and numerator bound for a half-plane chord. -/
structure HalfPlaneChordBounds {curve : RationalCurve} {interval : Interval.Bounds}
    {prepared : Prepared curve interval.lower interval.upper} {cell : Turn.Path.HalfPlane prepared.edge interval}
    (core : HalfPlaneChordCore prepared cell) where
  /-- The retained endpoint-quadrance norm ceiling for the chord. -/
  ceiling : Rational
  /-- Exact endpoint-quadrance readback for the retained norm ceiling. -/
  ceilingOriginal : ceiling = core.first.normSq + core.last.normSq
  /-- The retained unit-interval rational turning expression of the endpoint chord. -/
  expression : RationalPolynomial
  /-- Exact chord turning-expression provenance on the unit interval. -/
  expressionOriginal : expression = Line.turningExpression core.first core.last 1 0 1
  /-- The retained squared numerator bound for the endpoint chord. -/
  numeratorBound : Rational
  /-- Exact determinant-square readback for the retained numerator bound. -/
  numeratorBoundOriginal : numeratorBound =
    ((1 - 0) * (core.first.re * core.last.im - core.first.im * core.last.re)) ^ 2

set_option genInjectivity false in
/-- Retained executable reciprocal, scaled-numerator, residual and contraction-block caches for a half-plane chord. -/
structure HalfPlaneChordReciprocalData where
  /-- The retained reciprocal of the chord's norm ceiling. -/
  reciprocal : Rational
  /-- The retained ceiling-scaled numerator polynomial of the chord turning expression. -/
  scaledNumerator : ScalarPolynomial
  /-- The retained reciprocal-series residual polynomial of the chord turning expression. -/
  residual : ScalarPolynomial
  /-- The retained contraction block count for the chord's floor-to-ceiling ratio. -/
  block : Nat

set_option genInjectivity false in
/-- Defining reciprocal, polynomial-cache and contraction-block readback laws for `HalfPlaneChordReciprocalData`. -/
structure HalfPlaneChordReciprocalLaws {curve : RationalCurve} {interval : Interval.Bounds}
    {prepared : Prepared curve interval.lower interval.upper} {cell : Turn.Path.HalfPlane prepared.edge interval}
    {core : HalfPlaneChordCore prepared cell} (bounds : HalfPlaneChordBounds core)
    (data : HalfPlaneChordReciprocalData) : Type where
  /-- Exact ceiling-reciprocal readback. -/
  reciprocal_eq : data.reciprocal = bounds.ceiling⁻¹
  /-- Exact scaled-numerator readback. -/
  scaled_eq : data.scaledNumerator = Basic.scale data.reciprocal bounds.expression.numerator
  /-- Exact denominator-residual readback. -/
  residual_eq : data.residual = Reciprocal.residual bounds.expression.denominator data.reciprocal
  /-- Exact contraction-block readback. -/
  block_eq : data.block = Contraction.block core.minimum bounds.ceiling

set_option genInjectivity false in
/-- Retained reciprocal, scaled-numerator, residual and contraction-block caches for a half-plane chord. -/
structure HalfPlaneChordReciprocal {curve : RationalCurve} {interval : Interval.Bounds}
    {prepared : Prepared curve interval.lower interval.upper} {cell : Turn.Path.HalfPlane prepared.edge interval}
    {core : HalfPlaneChordCore prepared cell} (bounds : HalfPlaneChordBounds core) where
  /-- The retained executable reciprocal, scaled-numerator, residual and contraction-block caches. -/
  data : HalfPlaneChordReciprocalData
  /-- The defining readback laws for the retained chord reciprocal caches. -/
  laws : HalfPlaneChordReciprocalLaws bounds data

namespace HalfPlaneChordReciprocal

/-- Read the retained reciprocal of the chord's norm ceiling. -/
abbrev reciprocal {curve : RationalCurve} {interval : Interval.Bounds}
    {prepared : Prepared curve interval.lower interval.upper} {cell : Turn.Path.HalfPlane prepared.edge interval}
    {core : HalfPlaneChordCore prepared cell} {bounds : HalfPlaneChordBounds core}
    (caches : HalfPlaneChordReciprocal bounds) : Rational := caches.data.reciprocal

/-- Exact ceiling-reciprocal readback. -/
theorem reciprocalOriginal {curve : RationalCurve} {interval : Interval.Bounds}
    {prepared : Prepared curve interval.lower interval.upper} {cell : Turn.Path.HalfPlane prepared.edge interval}
    {core : HalfPlaneChordCore prepared cell} {bounds : HalfPlaneChordBounds core}
    (caches : HalfPlaneChordReciprocal bounds) : caches.reciprocal = bounds.ceiling⁻¹ :=
  caches.laws.reciprocal_eq

/-- Read the retained ceiling-scaled numerator polynomial of the chord turning expression. -/
abbrev scaledNumerator {curve : RationalCurve} {interval : Interval.Bounds}
    {prepared : Prepared curve interval.lower interval.upper} {cell : Turn.Path.HalfPlane prepared.edge interval}
    {core : HalfPlaneChordCore prepared cell} {bounds : HalfPlaneChordBounds core}
    (caches : HalfPlaneChordReciprocal bounds) : ScalarPolynomial := caches.data.scaledNumerator

/-- Read the retained reciprocal-series residual polynomial of the chord turning expression. -/
abbrev residual {curve : RationalCurve} {interval : Interval.Bounds}
    {prepared : Prepared curve interval.lower interval.upper} {cell : Turn.Path.HalfPlane prepared.edge interval}
    {core : HalfPlaneChordCore prepared cell} {bounds : HalfPlaneChordBounds core}
    (caches : HalfPlaneChordReciprocal bounds) : ScalarPolynomial := caches.data.residual

/-- Exact scaled-numerator readback. -/
theorem scaledOriginal {curve : RationalCurve} {interval : Interval.Bounds}
    {prepared : Prepared curve interval.lower interval.upper} {cell : Turn.Path.HalfPlane prepared.edge interval}
    {core : HalfPlaneChordCore prepared cell} {bounds : HalfPlaneChordBounds core}
    (caches : HalfPlaneChordReciprocal bounds) :
    caches.scaledNumerator = Basic.scale caches.reciprocal bounds.expression.numerator :=
  caches.laws.scaled_eq

/-- Exact denominator-residual readback. -/
theorem residualOriginal {curve : RationalCurve} {interval : Interval.Bounds}
    {prepared : Prepared curve interval.lower interval.upper} {cell : Turn.Path.HalfPlane prepared.edge interval}
    {core : HalfPlaneChordCore prepared cell} {bounds : HalfPlaneChordBounds core}
    (caches : HalfPlaneChordReciprocal bounds) :
    caches.residual = Reciprocal.residual bounds.expression.denominator caches.reciprocal :=
  caches.laws.residual_eq

/-- Read the retained contraction block count for the chord's floor-to-ceiling ratio. -/
abbrev block {curve : RationalCurve} {interval : Interval.Bounds}
    {prepared : Prepared curve interval.lower interval.upper} {cell : Turn.Path.HalfPlane prepared.edge interval}
    {core : HalfPlaneChordCore prepared cell} {bounds : HalfPlaneChordBounds core}
    (caches : HalfPlaneChordReciprocal bounds) : Nat := caches.data.block

/-- Exact contraction-block readback. -/
theorem blockOriginal {curve : RationalCurve} {interval : Interval.Bounds}
    {prepared : Prepared curve interval.lower interval.upper} {cell : Turn.Path.HalfPlane prepared.edge interval}
    {core : HalfPlaneChordCore prepared cell} {bounds : HalfPlaneChordBounds core}
    (caches : HalfPlaneChordReciprocal bounds) :
    caches.block = Contraction.block core.minimum bounds.ceiling := caches.laws.block_eq

end HalfPlaneChordReciprocal

variable {curve : RationalCurve} {interval : Interval.Bounds}
variable (prepared : Prepared curve interval.lower interval.upper) (cell : Turn.Path.HalfPlane prepared.edge interval)
variable (core : HalfPlaneChordCore prepared cell)
variable (bounds : HalfPlaneChordBounds core) (caches : HalfPlaneChordReciprocal bounds)

/-- The original strict leaf derives the actual endpoint-chord norm floor and same-sign coordinate evidence. -/
private theorem segmentSourceBounds :
    0 < core.minimum ∧ core.minimum ≤ (if cell.axis then core.first.im else core.first.re) ^ 2 ∧
      core.minimum ≤ (if cell.axis then core.last.im else core.last.re) ^ 2 ∧
        0 < (if cell.axis then core.first.im else core.first.re) *
          (if cell.axis then core.last.im else core.last.re) :=
  prepared.segment_endpoint_floor cell.axis cell.pivot cell.pivot_axis cell.pivotCertificate
    core.first core.last core.firstOriginal core.lastOriginal
    (core.domain interval.lower ⟨Purelib.Data.Rat.Fraction.Order.Basic.le_refl _, interval.valid⟩)
    (core.domain interval.upper ⟨interval.valid, Purelib.Data.Rat.Fraction.Order.Basic.le_refl _⟩)
    core.minimum core.minimumOriginal

/-- View a half-plane chord core and bounds as a unit-interval `SegmentIntervalContext`. -/
private abbrev chordIntervalContext : SegmentIntervalContext :=
  have floor := segmentSourceBounds prepared cell core
  ⟨⟨core.target, core.first, core.last, core.targetOriginal, core.chord, cell.axis, core.pivot, core.pivotOriginal⟩,
    ⟨core.minimum, bounds.ceiling, floor.1, floor.2.1, floor.2.2.1, floor.2.2.2.le, bounds.ceilingOriginal⟩,
    ⟨0, 1, by constructor <;> decide, by constructor <;> decide, core.chord, bounds.expression,
      bounds.expressionOriginal, bounds.numeratorBound, bounds.numeratorBoundOriginal⟩⟩

/-- Construct a genuine endpoint-chord source from the same original strict leaf and supplied rational caches.

The original physical endpoint equations and denominator domain derive a
positive pivot-square minimum and its common sign. These facts certify the
actual chord expression before the original cache-adopting program runs.
No target checker, target admission or source-output relation is assumed.
-/
def halfPlane_segment_program : RefinementProgram :=
  segment_interval_program (chordIntervalContext prepared cell core bounds)
    ⟨⟨caches.reciprocal, caches.scaledNumerator, caches.residual, caches.block⟩,
      ⟨caches.reciprocalOriginal, caches.scaledOriginal, caches.residualOriginal, caches.blockOriginal⟩⟩

/-- The same retained endpoint-chord program admits its actual supplied original quotient differential.

The program's literal constructor equation retains every cache. The actual
source leaf supplies all floor and sign evidence internally; the original
segment law supplies the genuine affine tangent and coefficient.
-/
theorem halfPlane_segment_program_admitted (program : RefinementProgram)
    (programOriginal : program = halfPlane_segment_program prepared cell core bounds caches) :
    program.Admits (core.chord.turningCoefficient 1) :=
  segment_interval_program_admitted (chordIntervalContext prepared cell core bounds)
    ⟨⟨caches.reciprocal, caches.scaledNumerator, caches.residual, caches.block⟩,
      ⟨caches.reciprocalOriginal, caches.scaledOriginal, caches.residualOriginal, caches.blockOriginal⟩⟩
    program programOriginal

/-- Exact constructor provenance retains every supplied endpoint-chord source cache.

This proposition names the original factory equation, including its source
strict cell, physical endpoints, target preparation, coefficient tables,
reciprocal and block. It introduces no replacement program or admission.
-/
@[expose] def segmentProgramOriginal (program : RefinementProgram) : Prop :=
  program = halfPlane_segment_program prepared cell core bounds caches

/-- Actual strict-leaf geometry bounds the supplied original endpoint-chord quotient on its whole unit cell.

The source endpoint equations and true denominator domain derive its positive
pivot floor and common sign. The retained chord preparation, expression and
endpoint ceiling give genuine rational bounds, with no target admission or
output relation as an input.
-/
theorem halfPlane_segment_bounds :
    RefinementProgram.RationalBounds bounds.expression core.minimum bounds.ceiling bounds.numeratorBound :=
  segment_interval_bounds (chordIntervalContext prepared cell core bounds)

/-- The original half-plane factory is the cache constructor on any proof of the same bounds.

The supplied expression and all executable caches are unchanged. The bounds
proof may come from another construction of the same endpoint geometry.
-/
theorem halfPlane_segment_program_cached
    (rationalBounds : RefinementProgram.RationalBounds bounds.expression core.minimum bounds.ceiling
      bounds.numeratorBound) :
    segmentProgramOriginal prepared cell core bounds caches
      (RefinementProgram.ofRationalCaches bounds.expression core.minimum bounds.ceiling bounds.numeratorBound
        caches.reciprocal rationalBounds caches.reciprocalOriginal caches.scaledNumerator caches.residual
        caches.scaledOriginal caches.residualOriginal caches.block caches.blockOriginal) := by
  rfl

/-- Retain the original endpoint-chord quotient caches and already-built program as their exact source view.

The original strict source leaf derives genuine whole-chord bounds. The
supplied constructor equation identifies the actual program and all its
reciprocal caches. Only the existing RationalSource tuple is formed; no
program, polynomial, observation or preparation is reconstructed.
-/
def halfPlane_segment_source (program : RefinementProgram)
    (programOriginal : segmentProgramOriginal prepared cell core bounds caches program) :
    RefinementProgram.RationalSource bounds.expression core.minimum bounds.ceiling bounds.numeratorBound
      (halfPlane_segment_bounds prepared cell core bounds) :=
  RefinementProgram.RationalSource.ofCaches bounds.expression core.minimum bounds.ceiling bounds.numeratorBound
    (halfPlane_segment_bounds prepared cell core bounds) caches.reciprocal caches.reciprocalOriginal
    caches.scaledNumerator caches.residual caches.scaledOriginal caches.residualOriginal
    caches.block caches.blockOriginal program programOriginal

/-- Endpoint-chord source adoption retains all five supplied original cache fields exactly. -/
theorem halfPlane_segment_source_original (program : RefinementProgram)
    (programOriginal : segmentProgramOriginal prepared cell core bounds caches program) :
    let actual := halfPlane_segment_source prepared cell core bounds caches program programOriginal
    actual.reciprocal = caches.reciprocal ∧ actual.scaledNumerator = caches.scaledNumerator ∧
      actual.residual = caches.residual ∧ actual.block = caches.block ∧ actual.program = program := by
  dsimp only [halfPlane_segment_source]
  exact RefinementProgram.RationalSource.ofCaches_original bounds.expression core.minimum bounds.ceiling
    bounds.numeratorBound (halfPlane_segment_bounds prepared cell core bounds) caches.reciprocal
    caches.reciprocalOriginal caches.scaledNumerator caches.residual caches.scaledOriginal caches.residualOriginal
    caches.block caches.blockOriginal program programOriginal

/-- The adopted endpoint-chord source reads the same supplied actual program without constructing it again. -/
theorem halfPlane_segment_source_program (program : RefinementProgram)
    (programOriginal : segmentProgramOriginal prepared cell core bounds caches program) :
    (halfPlane_segment_source prepared cell core bounds caches program programOriginal).program = program :=
  (halfPlane_segment_source_original prepared cell core bounds caches program programOriginal).2.2.2.2

/-- The genuine retained chord source admits its actual original prepared angular coefficient.

Its original RationalSource equation supplies quotient admission. The source
strict leaf supplies the positive whole-chord norm floor, and the actual
segment derivative identifies that quotient with the retained preparation's
turning form. No target admission, output or winding equality is assumed.
-/
theorem halfPlane_segment_source_admitted
    (source : RefinementProgram.RationalSource bounds.expression core.minimum bounds.ceiling bounds.numeratorBound
      (halfPlane_segment_bounds prepared cell core bounds)) :
    source.program.Admits (core.chord.turningCoefficient 1) := by
  have floor := segmentSourceBounds prepared cell core
  apply source.admitted.congr
  intro time lower upper
  have norm := segment_interval_norm_bounds core.target core.first core.last core.targetOriginal core.chord cell.axis
    core.pivot core.pivotOriginal core.minimum bounds.ceiling floor.1.le floor.2.1 floor.2.2.1 floor.2.2.2.le
    bounds.ceilingOriginal 0 1 (by constructor <;> decide) (by constructor <;> decide) core.chord time lower upper
  exact Line.turningExpression_coefficient core.target core.first core.last core.targetOriginal core.chord 1
    bounds.expression bounds.expressionOriginal time (floor.1.trans_le norm.1).ne'

end HalfPlaneSegmentSources

section

set_option genInjectivity false in
/-- Retained pair of prepared rational curves, coordinate axis and derivative tables for normalized comparison. -/
structure NormalizedPairGeometry where
  /-- The two retained rational curves. -/
  curves : Fin 2 → RationalCurve
  /-- The two retained parameter intervals. -/
  intervals : Fin 2 → Interval.Bounds
  /-- The two retained curve preparations on their intervals. -/
  preparations : ∀ index, Prepared (curves index) (intervals index).lower (intervals index).upper
  /-- Whether the imaginary coordinate is selected as the shared pivot axis. -/
  imaginary : Bool
  /-- The two retained derivative tables for the cleared polynomial edges. -/
  partials : Fin 2 → VectorData CoordinatePolynomial 2
  /-- Exact derivative-table readbacks for both preparations. -/
  partials_original : ∀ index, partials index = (preparations index).edge.derivatives

set_option genInjectivity false in
/-- Retained executable pivot, transverse and formal-derivative coordinate polynomials for a normalized curve pair. -/
structure NormalizedPairDerivativesData where
  /-- The two retained pivot coordinate polynomials. -/
  pivots : Fin 2 → CoordinatePolynomial
  /-- The two retained transverse coordinate polynomials. -/
  transverses : Fin 2 → CoordinatePolynomial
  /-- The two retained formal derivatives of the pivot polynomials. -/
  pivotDerivatives : Fin 2 → CoordinatePolynomial
  /-- The two retained formal derivatives of the transverse polynomials. -/
  transverseDerivatives : Fin 2 → CoordinatePolynomial

set_option genInjectivity false in
/-- Defining coordinate-axis and formal-derivative readback laws for `NormalizedPairDerivativesData`. -/
structure NormalizedPairDerivativesLaws (geometry : NormalizedPairGeometry)
    (data : NormalizedPairDerivativesData) : Prop where
  /-- Exact pivot-polynomial readbacks on the selected coordinate axis. -/
  pivots_eq : ∀ index, data.pivots index =
    if geometry.imaginary then (geometry.preparations index).edge.imagPart
    else (geometry.preparations index).edge.realPart
  /-- Exact transverse-polynomial readbacks on the selected coordinate axis. -/
  transverses_eq : ∀ index, data.transverses index =
    if geometry.imaginary then -(geometry.preparations index).edge.realPart
    else (geometry.preparations index).edge.imagPart
  /-- Exact formal-derivative readbacks for both pivot polynomials. -/
  pivotDerivatives_eq : ∀ index, data.pivotDerivatives index = Dense.Derivative.derivative (data.pivots index)
  /-- Exact formal-derivative readbacks for both transverse polynomials. -/
  transverseDerivatives_eq : ∀ index,
    data.transverseDerivatives index = Dense.Derivative.derivative (data.transverses index)

set_option genInjectivity false in
/-- Retained pivot, transverse and formal-derivative coordinate polynomials for a normalized curve pair. -/
structure NormalizedPairDerivatives (geometry : NormalizedPairGeometry) where
  /-- The retained executable pivot, transverse and formal-derivative polynomials. -/
  data : NormalizedPairDerivativesData
  /-- The defining coordinate-axis and formal-derivative readback laws. -/
  laws : NormalizedPairDerivativesLaws geometry data

namespace NormalizedPairDerivatives

/-- Read the two retained pivot coordinate polynomials. -/
abbrev pivots {geometry : NormalizedPairGeometry}
    (derivatives : NormalizedPairDerivatives geometry) : Fin 2 → CoordinatePolynomial :=
  derivatives.data.pivots

/-- Read the two retained transverse coordinate polynomials. -/
abbrev transverses {geometry : NormalizedPairGeometry}
    (derivatives : NormalizedPairDerivatives geometry) : Fin 2 → CoordinatePolynomial :=
  derivatives.data.transverses

/-- Read the two retained formal derivatives of the pivot polynomials. -/
abbrev pivotDerivatives {geometry : NormalizedPairGeometry}
    (derivatives : NormalizedPairDerivatives geometry) : Fin 2 → CoordinatePolynomial :=
  derivatives.data.pivotDerivatives

/-- Read the two retained formal derivatives of the transverse polynomials. -/
abbrev transverseDerivatives {geometry : NormalizedPairGeometry}
    (derivatives : NormalizedPairDerivatives geometry) : Fin 2 → CoordinatePolynomial :=
  derivatives.data.transverseDerivatives

/-- Exact pivot-polynomial readbacks on the selected coordinate axis. -/
theorem pivots_original {geometry : NormalizedPairGeometry}
    (derivatives : NormalizedPairDerivatives geometry) :
    ∀ index, derivatives.pivots index =
      if geometry.imaginary then (geometry.preparations index).edge.imagPart
      else (geometry.preparations index).edge.realPart :=
  derivatives.laws.pivots_eq

/-- Exact transverse-polynomial readbacks on the selected coordinate axis. -/
theorem transverses_original {geometry : NormalizedPairGeometry}
    (derivatives : NormalizedPairDerivatives geometry) :
    ∀ index, derivatives.transverses index =
      if geometry.imaginary then -(geometry.preparations index).edge.realPart
      else (geometry.preparations index).edge.imagPart :=
  derivatives.laws.transverses_eq

/-- Exact formal-derivative readbacks for both pivot polynomials. -/
theorem pivotDerivatives_original {geometry : NormalizedPairGeometry}
    (derivatives : NormalizedPairDerivatives geometry) :
    ∀ index, derivatives.pivotDerivatives index = Dense.Derivative.derivative (derivatives.pivots index) :=
  derivatives.laws.pivotDerivatives_eq

/-- Exact formal-derivative readbacks for both transverse polynomials. -/
theorem transverseDerivatives_original {geometry : NormalizedPairGeometry}
    (derivatives : NormalizedPairDerivatives geometry) :
    ∀ index, derivatives.transverseDerivatives index = Dense.Derivative.derivative (derivatives.transverses index) :=
  derivatives.laws.transverseDerivatives_eq

end NormalizedPairDerivatives

set_option genInjectivity false in
/-- Retained slope radius, normalization factor, quotient domains and endpoint agreements for a curve pair. -/
structure NormalizedPairDomain (geometry : NormalizedPairGeometry) (derivatives : NormalizedPairDerivatives geometry)
    where
  /-- The retained symmetric slope radius bounding both normalized ratios. -/
  radius : Rational
  /-- The retained reciprocal normalization factor `1 / (2 * radius)`. -/
  factor : Rational
  /-- Positivity of the retained symmetric slope radius. -/
  radiusPositive : 0 < radius
  /-- Exact normalization-factor readback. -/
  factor_original : factor = 1 / (2 * radius)
  /-- Nonzero denominator evidence across both parameter intervals. -/
  defined : ∀ index time, (geometry.intervals index).Contains time → (geometry.curves index).denominatorAt time ≠ 0
  /-- Symmetric slope-range bounds across both parameter intervals. -/
  ranges : ∀ index time, (geometry.intervals index).Contains time →
    -radius ≤ (derivatives.transverses index).eval time / (derivatives.pivots index).eval time ∧
      (derivatives.transverses index).eval time / (derivatives.pivots index).eval time ≤ radius
  /-- Agreement of the two physical positions at their initial endpoints. -/
  initial : (geometry.preparations 0).position 1 (geometry.intervals 0).lower =
    (geometry.preparations 1).position 1 (geometry.intervals 1).lower
  /-- Agreement of the two physical positions at their terminal endpoints. -/
  terminal : (geometry.preparations 0).position 1 (geometry.intervals 0).upper =
    (geometry.preparations 1).position 1 (geometry.intervals 1).upper

set_option genInjectivity false in
/-- Bundled geometry, coordinate derivatives and normalized slope domain for a pair of prepared curves. -/
structure NormalizedPairContext where
  /-- The two retained prepared curves, selected axis and derivative tables. -/
  geometry : NormalizedPairGeometry
  /-- The retained pivot, transverse and formal-derivative polynomials. -/
  derivatives : NormalizedPairDerivatives geometry
  /-- The retained slope radius, normalization factor, domains and endpoint agreements. -/
  domain : NormalizedPairDomain geometry derivatives

variable (context : NormalizedPairContext)

/-- Actual equal physical endpoints give equal normalized slope-map endpoints on both original preparations. -/
theorem normalized_endpoints :
    Quotient.normalize (context.derivatives.transverses 0) (context.derivatives.pivots 0)
        (context.geometry.intervals 0) context.domain.radius context.domain.factor 0 =
      Quotient.normalize (context.derivatives.transverses 1) (context.derivatives.pivots 1)
        (context.geometry.intervals 1) context.domain.radius context.domain.factor 0 ∧
    Quotient.normalize (context.derivatives.transverses 0) (context.derivatives.pivots 0)
        (context.geometry.intervals 0) context.domain.radius context.domain.factor 1 =
      Quotient.normalize (context.derivatives.transverses 1) (context.derivatives.pivots 1)
        (context.geometry.intervals 1) context.domain.radius context.domain.factor 1 := by
  have ratio (firstTime lastTime : Rational)
      (firstInside : (context.geometry.intervals 0).Contains firstTime)
      (lastInside : (context.geometry.intervals 1).Contains lastTime)
      (same : (context.geometry.preparations 0).position 1 firstTime =
        (context.geometry.preparations 1).position 1 lastTime) :
      (context.derivatives.transverses 0).eval firstTime / (context.derivatives.pivots 0).eval firstTime =
        (context.derivatives.transverses 1).eval lastTime / (context.derivatives.pivots 1).eval lastTime := by
    have original := (context.geometry.preparations 0).coordinate_ratio_eq_of_position_eq
      (context.geometry.preparations 1) context.geometry.imaginary firstTime lastTime
      (context.domain.defined 0 firstTime firstInside) (context.domain.defined 1 lastTime lastInside) same
    rewrite [context.derivatives.transverses_original 0, context.derivatives.pivots_original 0,
      context.derivatives.transverses_original 1, context.derivatives.pivots_original 1]
    cases h : context.geometry.imaginary with
    | false =>
        simpa only [h, -eq_self, -iff_self, ite_eq_right (by decide : (false : Bool) ≠ true)] using original
    | true =>
        simpa only [h, -eq_self, -iff_self, ite_eq_left (by decide : (true : Bool) = true),
          Dense.Basic.DensePolynomial.eval_neg] using original
  constructor
  · have original := ratio _ _ ⟨Basic.le_refl _, (context.geometry.intervals 0).valid⟩
      ⟨Basic.le_refl _, (context.geometry.intervals 1).valid⟩ context.domain.initial
    rewrite [Quotient.normalize_eq, Quotient.normalize_eq,
      show (context.geometry.intervals 0).lower +
        ((context.geometry.intervals 0).upper - (context.geometry.intervals 0).lower) * 0 =
        (context.geometry.intervals 0).lower by ring1,
      show (context.geometry.intervals 1).lower +
        ((context.geometry.intervals 1).upper - (context.geometry.intervals 1).lower) * 0 =
        (context.geometry.intervals 1).lower by ring1,
      original]
    rfl
  · have original := ratio _ _ ⟨(context.geometry.intervals 0).valid, Basic.le_refl _⟩
      ⟨(context.geometry.intervals 1).valid, Basic.le_refl _⟩ context.domain.terminal
    rewrite [Quotient.normalize_eq, Quotient.normalize_eq,
      show (context.geometry.intervals 0).lower +
        ((context.geometry.intervals 0).upper - (context.geometry.intervals 0).lower) * 1 =
        (context.geometry.intervals 0).upper by ring1,
      show (context.geometry.intervals 1).lower +
        ((context.geometry.intervals 1).upper - (context.geometry.intervals 1).lower) * 1 =
        (context.geometry.intervals 1).upper by ring1,
      original]
    rfl

/-- Derive the actual normalized kernel coefficient from both retained coordinate derivative banks. -/
private theorem normalized_chain
    (pivotNonzero : ∀ index time, (context.geometry.intervals index).Contains time →
      (context.derivatives.pivots index).eval time ≠ 0)
    (index : Fin 2) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
      (context.geometry.preparations index).turningCoefficient 1 time =
        (⟨2 * context.domain.radius / (1 + (-context.domain.radius + 2 * context.domain.radius *
          Quotient.normalize (context.derivatives.transverses index) (context.derivatives.pivots index)
            (context.geometry.intervals index) context.domain.radius context.domain.factor time) ^ 2),
          0⟩ : Canonical) *
          ⟨Quotient.normalizeTangent (context.derivatives.transverses index) (context.derivatives.pivots index)
            (context.derivatives.transverseDerivatives index) (context.derivatives.pivotDerivatives index)
            (context.geometry.intervals index) context.domain.factor time, 0⟩ := by
  have actualInside : (context.geometry.intervals index).Contains
      ((context.geometry.intervals index).lower +
        ((context.geometry.intervals index).upper - (context.geometry.intervals index).lower) * time) := by
    have actual := Geometry.Rational.Box.coordinate_between
      (lower := (context.geometry.intervals index).lower) (upper := (context.geometry.intervals index).upper)
      (first := (context.geometry.intervals index).lower) (last := (context.geometry.intervals index).upper)
      ⟨Basic.le_refl _, (context.geometry.intervals index).valid⟩
      ⟨(context.geometry.intervals index).valid, Basic.le_refl _⟩ ⟨lower, upper⟩
    rewrite [show (context.geometry.intervals index).lower +
        time * ((context.geometry.intervals index).upper - (context.geometry.intervals index).lower) =
      (context.geometry.intervals index).lower +
        ((context.geometry.intervals index).upper - (context.geometry.intervals index).lower) * time by ring1] at actual
    exact actual
  exact Prepared.coordinate_normalized_coefficient (curve := context.geometry.curves index)
    (interval := context.geometry.intervals index)
    (context.geometry.preparations index) context.geometry.imaginary (context.geometry.partials index)
    (context.geometry.partials_original index)
    (context.derivatives.pivots index) (context.derivatives.transverses index)
    (context.derivatives.pivotDerivatives index) (context.derivatives.transverseDerivatives index)
    (context.derivatives.pivots_original index) (context.derivatives.transverses_original index)
    (context.derivatives.pivotDerivatives_original index) (context.derivatives.transverseDerivatives_original index)
    context.domain.radius context.domain.factor time context.domain.radiusPositive context.domain.factor_original
    (context.domain.defined index _ actualInside) (pivotNonzero index _ actualInside)

/-- Two actual half-plane curve sources compare through one retained finite circle-kernel primitive.

The physical endpoint identities derive the normalized endpoint telescope.
The original derivative banks derive each actual turning coefficient, while
genuine range, tangent, secant and fourth-order remainder bounds supply the
finite pullback estimates. All source programs and both pairs of observations
are supplied with exact cache provenance; no output or winding equality is
an input, and no source or observation constructor runs in this comparison.
-/
def normalized_output_equivalent
    (pivotNonzero : ∀ index time, (context.geometry.intervals index).Contains time →
      (context.derivatives.pivots index).eval time ≠ 0)
    (programs : Fin 2 → RefinementProgram)
    (admitted : ∀ index, (programs index).Admits ((context.geometry.preparations index).turningCoefficient 1))
    (common : RefinementProgram)
    (commonAdmitted : common.Admits (fun time =>
      (⟨2 * context.domain.radius / (1 + (-context.domain.radius + 2 * context.domain.radius * time) ^ 2),
        0⟩ : Canonical)))
    (tangentBounds displacementBounds remainderBounds : Fin 2 → Rational)
    (tangentNonnegative : ∀ index, 0 ≤ tangentBounds index)
    (remainderNonnegative : ∀ index, 0 ≤ remainderBounds index)
    (tangent_le : ∀ index time, 0 ≤ time → time ≤ 1 →
      Quotient.normalizeTangent (context.derivatives.transverses index) (context.derivatives.pivots index)
        (context.derivatives.transverseDerivatives index) (context.derivatives.pivotDerivatives index)
        (context.geometry.intervals index) context.domain.factor time ^ 2 ≤ tangentBounds index)
    (displacement : ∀ index x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      (Quotient.normalize (context.derivatives.transverses index) (context.derivatives.pivots index)
          (context.geometry.intervals index) context.domain.radius context.domain.factor x -
        Quotient.normalize (context.derivatives.transverses index) (context.derivatives.pivots index)
          (context.geometry.intervals index) context.domain.radius context.domain.factor y) ^ 2 ≤
          displacementBounds index * (x - y) ^ 2)
    (remainder : ∀ index x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      (Quotient.normalize (context.derivatives.transverses index) (context.derivatives.pivots index)
          (context.geometry.intervals index) context.domain.radius context.domain.factor x -
        Quotient.normalize (context.derivatives.transverses index) (context.derivatives.pivots index)
          (context.geometry.intervals index) context.domain.radius context.domain.factor y -
          Quotient.normalizeTangent (context.derivatives.transverses index) (context.derivatives.pivots index)
            (context.derivatives.transverseDerivatives index) (context.derivatives.pivotDerivatives index)
            (context.geometry.intervals index) context.domain.factor y * (x - y)) ^ 2 ≤
              remainderBounds index * (x - y) ^ 4)
    (firstOutput secondOutput : CoherentNamed)
    (firstGeometric secondGeometric : GeometricApproximation)
    (firstOutput_original : firstOutput = (programs 0).output)
    (secondOutput_original : secondOutput = (programs 1).output)
    (firstGeometric_original : firstGeometric = (programs 0).geometric)
    (secondGeometric_original : secondGeometric = (programs 1).geometric) :
    NamedEquivalent firstOutput.name secondOutput.name := by
  let maps : Fin 2 → Rational → Rational := fun index =>
    Quotient.normalize (context.derivatives.transverses index) (context.derivatives.pivots index)
      (context.geometry.intervals index) context.domain.radius context.domain.factor
  let tangents : Fin 2 → Rational → Rational := fun index =>
    Quotient.normalizeTangent (context.derivatives.transverses index) (context.derivatives.pivots index)
      (context.derivatives.transverseDerivatives index) (context.derivatives.pivotDerivatives index)
      (context.geometry.intervals index) context.domain.factor
  have endpoints : maps 0 0 = maps 1 0 ∧ maps 0 1 = maps 1 1 :=
    normalized_endpoints context
  have inside (index : Fin 2) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
      0 ≤ maps index time ∧ maps index time ≤ 1 :=
    Quotient.normalize_inside (context.derivatives.transverses index) (context.derivatives.pivots index)
      (context.geometry.intervals index) context.domain.radius context.domain.factor
      context.domain.radiusPositive context.domain.factor_original (context.domain.ranges index) time lower upper
  have chain := normalized_chain context pivotNonzero
  exact RefinementProgram.Admits.reparameterization_pair_output_equivalent_ofObservations
    (common := common)
    (first := fun time =>
      (⟨2 * context.domain.radius / (1 + (-context.domain.radius + 2 * context.domain.radius * time) ^ 2),
        0⟩ : Canonical))
    programs (fun index => (context.geometry.preparations index).turningCoefficient 1) admitted maps tangents
    endpoints.1 endpoints.2 inside tangentBounds displacementBounds remainderBounds
    tangentNonnegative remainderNonnegative
    tangent_le displacement remainder chain commonAdmitted
    firstOutput secondOutput firstGeometric secondGeometric firstOutput_original secondOutput_original
    firstGeometric_original secondGeometric_original

/-- Original quotient coefficient caches derive the same finite normalized source comparison.

Both original source programs and all four supplied output/geometric
observations remain unchanged. Exact Horner, derivative, Taylor, floor and
budget readbacks derive the genuine whole-cell C1 estimates; no derivative,
remainder, integral, output or winding comparison is a premise. The retained
positive pivot floors exclude zero on both original parameter intervals.
-/
def normalized_output_equivalent_ofBounds
    (numeratorBounds denominatorBounds numeratorDerivativeBounds denominatorDerivativeBounds : Fin 2 → Bounds.Horner)
    (numeratorBounds_original : ∀ index,
      numeratorBounds index =
        Lipschitz.denseHornerSqBounds (context.derivatives.transverses index) (context.geometry.intervals index))
    (denominatorBounds_original : ∀ index,
      denominatorBounds index =
        Lipschitz.denseHornerSqBounds (context.derivatives.pivots index) (context.geometry.intervals index))
    (numeratorDerivativeBounds_original : ∀ index,
      numeratorDerivativeBounds index =
        Lipschitz.denseHornerSqBounds (context.derivatives.transverseDerivatives index)
          (context.geometry.intervals index))
    (denominatorDerivativeBounds_original : ∀ index,
      denominatorDerivativeBounds index =
        Lipschitz.denseHornerSqBounds (context.derivatives.pivotDerivatives index) (context.geometry.intervals index))
    (numeratorTaylor denominatorTaylor floors : Fin 2 → Rational)
    (numeratorTaylor_original : ∀ index,
      numeratorTaylor index =
        Taylor.taylorRemainderBound (context.derivatives.transverses index) (context.geometry.intervals index))
    (denominatorTaylor_original : ∀ index,
      denominatorTaylor index =
        Taylor.taylorRemainderBound (context.derivatives.pivots index) (context.geometry.intervals index))
    (floorPositive : ∀ index, 0 < floors index)
    (floor_le : ∀ index time, (context.geometry.intervals index).Contains time →
      floors index ≤ (context.derivatives.pivots index).eval time ^ 2)
    (tangentBounds displacementBounds remainderBounds : Fin 2 → Rational)
    (tangentBounds_original : ∀ index, tangentBounds index = max
      (context.domain.factor ^ 2 *
        ((context.geometry.intervals index).upper - (context.geometry.intervals index).lower) ^ 2 *
        Quotient.tangentBound (numeratorBounds index) (denominatorBounds index)
          (numeratorDerivativeBounds index) (denominatorDerivativeBounds index) (floors index)) 0)
    (displacementBounds_original : ∀ index, displacementBounds index =
      context.domain.factor ^ 2 *
        Quotient.differenceBound (numeratorBounds index) (denominatorBounds index) (floors index) *
        ((context.geometry.intervals index).upper - (context.geometry.intervals index).lower) ^ 2)
    (remainderBounds_original : ∀ index, remainderBounds index = max
      (context.domain.factor ^ 2 * Quotient.remainderBound (numeratorBounds index) (denominatorBounds index)
        (numeratorDerivativeBounds index) (denominatorDerivativeBounds index)
        (numeratorTaylor index) (denominatorTaylor index) (floors index) *
          ((context.geometry.intervals index).upper - (context.geometry.intervals index).lower) ^ 4) 0)
    (programs : Fin 2 → RefinementProgram)
    (admitted : ∀ index, (programs index).Admits ((context.geometry.preparations index).turningCoefficient 1))
    (common : RefinementProgram)
    (commonAdmitted : common.Admits (fun time =>
      (⟨2 * context.domain.radius / (1 + (-context.domain.radius + 2 * context.domain.radius * time) ^ 2),
        0⟩ : Canonical)))
    (firstOutput secondOutput : CoherentNamed) (firstGeometric secondGeometric : GeometricApproximation)
    (firstOutput_original : firstOutput = (programs 0).output)
    (secondOutput_original : secondOutput = (programs 1).output)
    (firstGeometric_original : firstGeometric = (programs 0).geometric)
    (secondGeometric_original : secondGeometric = (programs 1).geometric) :
    NamedEquivalent firstOutput.name secondOutput.name := by
  have nonzero (index : Fin 2) (time : Rational) (inside : (context.geometry.intervals index).Contains time) :
      (context.derivatives.pivots index).eval time ≠ 0 := by
    intro zero
    have bounded := floor_le index time inside
    rewrite [zero, show (0 : Rational) ^ 2 = 0 by decide] at bounded
    have impossible := (floorPositive index).trans_le bounded
    exact impossible.2 impossible.1
  apply normalized_output_equivalent context nonzero programs admitted common commonAdmitted
    tangentBounds displacementBounds remainderBounds
  · intro index
    rewrite [tangentBounds_original index]
    exact Basic.le_max_right _ _
  · intro index
    rewrite [remainderBounds_original index]
    exact Basic.le_max_right _ _
  · intro index time lower upper
    have actual := Quotient.normalizeTangent_sq_le _ _ _ _ _
      (context.derivatives.transverseDerivatives_original index) (context.derivatives.pivotDerivatives_original index)
      (numeratorBounds index) (denominatorBounds index)
      (numeratorDerivativeBounds index) (denominatorDerivativeBounds index)
      (numeratorBounds_original index) (denominatorBounds_original index)
      (numeratorDerivativeBounds_original index) (denominatorDerivativeBounds_original index)
      (floors index) (floorPositive index) (floor_le index) context.domain.factor time lower upper
    rewrite [tangentBounds_original index]
    exact actual.trans (Basic.le_max_left _ _)
  · intro index x y xLower xUpper yLower yUpper
    rewrite [displacementBounds_original index]
    exact Quotient.normalize_sub_sq_le _ _ _ (numeratorBounds index) (denominatorBounds index)
      (numeratorBounds_original index) (denominatorBounds_original index)
      (floors index) (floorPositive index) (floor_le index) context.domain.radius context.domain.factor
      x y xLower xUpper yLower yUpper
  · intro index x y xLower xUpper yLower yUpper
    have actual := Quotient.normalize_remainder_sq_le _ _ _ _ _
      (context.derivatives.transverseDerivatives_original index) (context.derivatives.pivotDerivatives_original index)
      (numeratorBounds index) (denominatorBounds index)
      (numeratorDerivativeBounds index) (denominatorDerivativeBounds index)
      (numeratorBounds_original index) (denominatorBounds_original index)
      (numeratorDerivativeBounds_original index) (denominatorDerivativeBounds_original index)
      (numeratorTaylor index) (denominatorTaylor index)
      (numeratorTaylor_original index) (denominatorTaylor_original index)
      (floors index) (floorPositive index) (floor_le index) context.domain.radius context.domain.factor
      x y xLower xUpper yLower yUpper
    rewrite [remainderBounds_original index]
    exact actual.trans (Arithmetic.mul_le_mul_of_nonneg_right_direct (Basic.le_max_left _ _)
      ((Arithmetic.sq_nonneg_direct ((x - y) ^ 2)).trans_eq (by ring1)))
  · exact firstOutput_original
  · exact secondOutput_original
  · exact firstGeometric_original
  · exact secondGeometric_original

section NormalizedSamples

open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)

/-- The same genuine normalized maps bound the two retained program samples through one common primitive. -/
private theorem normalized_sample_le
    (pivotNonzero : ∀ index time, (context.geometry.intervals index).Contains time →
      (context.derivatives.pivots index).eval time ≠ 0)
    (programs : Fin 2 → RefinementProgram)
    (admitted : ∀ index, (programs index).Admits ((context.geometry.preparations index).turningCoefficient 1))
    (common : RefinementProgram)
    (commonAdmitted : common.Admits (fun time =>
      (⟨2 * context.domain.radius / (1 + (-context.domain.radius + 2 * context.domain.radius * time) ^ 2),
        0⟩ : Canonical)))
    (tangentBounds displacementBounds remainderBounds : Fin 2 → Rational)
    (tangentNonnegative : ∀ index, 0 ≤ tangentBounds index)
    (remainderNonnegative : ∀ index, 0 ≤ remainderBounds index)
    (tangent_le : ∀ index time, 0 ≤ time → time ≤ 1 →
      Quotient.normalizeTangent (context.derivatives.transverses index) (context.derivatives.pivots index)
        (context.derivatives.transverseDerivatives index) (context.derivatives.pivotDerivatives index)
        (context.geometry.intervals index) context.domain.factor time ^ 2 ≤ tangentBounds index)
    (displacement : ∀ index x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      (Quotient.normalize (context.derivatives.transverses index) (context.derivatives.pivots index)
          (context.geometry.intervals index) context.domain.radius context.domain.factor x -
        Quotient.normalize (context.derivatives.transverses index) (context.derivatives.pivots index)
          (context.geometry.intervals index) context.domain.radius context.domain.factor y) ^ 2 ≤
          displacementBounds index * (x - y) ^ 2)
    (remainder : ∀ index x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      (Quotient.normalize (context.derivatives.transverses index) (context.derivatives.pivots index)
          (context.geometry.intervals index) context.domain.radius context.domain.factor x -
        Quotient.normalize (context.derivatives.transverses index) (context.derivatives.pivots index)
          (context.geometry.intervals index) context.domain.radius context.domain.factor y -
          Quotient.normalizeTangent (context.derivatives.transverses index) (context.derivatives.pivots index)
            (context.derivatives.transverseDerivatives index) (context.derivatives.pivotDerivatives index)
            (context.geometry.intervals index) context.domain.factor y * (x - y)) ^ 2 ≤
              remainderBounds index * (x - y) ^ 4)
    (stage : Nat) : Norm.Basic.normSq (((programs 0).model stage).integralSample -
      ((programs 1).model stage).integralSample) ≤
        quarterRadius (8 * ((tangentBounds 0 + tangentBounds 1) * common.errorScale +
          (programs 0).errorScale + (programs 1).errorScale)) stage := by
  let maps : Fin 2 → Rational → Rational := fun index =>
    Quotient.normalize (context.derivatives.transverses index) (context.derivatives.pivots index)
      (context.geometry.intervals index) context.domain.radius context.domain.factor
  let tangents : Fin 2 → Rational → Rational := fun index =>
    Quotient.normalizeTangent (context.derivatives.transverses index) (context.derivatives.pivots index)
      (context.derivatives.transverseDerivatives index) (context.derivatives.pivotDerivatives index)
      (context.geometry.intervals index) context.domain.factor
  have endpoints : maps 0 0 = maps 1 0 ∧ maps 0 1 = maps 1 1 :=
    normalized_endpoints context
  have inside (index : Fin 2) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
      0 ≤ maps index time ∧ maps index time ≤ 1 :=
    Quotient.normalize_inside (context.derivatives.transverses index) (context.derivatives.pivots index)
      (context.geometry.intervals index) context.domain.radius context.domain.factor
      context.domain.radiusPositive context.domain.factor_original (context.domain.ranges index) time lower upper
  have chain := normalized_chain context pivotNonzero
  exact RefinementProgram.Admits.reparameterization_pair_sample_le
    (common := common)
    (first := fun time =>
      (⟨2 * context.domain.radius / (1 + (-context.domain.radius + 2 * context.domain.radius * time) ^ 2),
        0⟩ : Canonical))
    programs (fun index => (context.geometry.preparations index).turningCoefficient 1) admitted maps tangents
    endpoints.1 endpoints.2 inside tangentBounds displacementBounds remainderBounds
    tangentNonnegative remainderNonnegative tangent_le displacement remainder chain commonAdmitted stage

/-- Actual quotient Horner, Taylor and pivot-floor caches derive the normalized sample payment. -/
theorem normalized_sample_le_ofBounds
    (numeratorBounds denominatorBounds numeratorDerivativeBounds denominatorDerivativeBounds : Fin 2 → Bounds.Horner)
    (numeratorBounds_original : ∀ index,
      numeratorBounds index =
        Lipschitz.denseHornerSqBounds (context.derivatives.transverses index) (context.geometry.intervals index))
    (denominatorBounds_original : ∀ index,
      denominatorBounds index =
        Lipschitz.denseHornerSqBounds (context.derivatives.pivots index) (context.geometry.intervals index))
    (numeratorDerivativeBounds_original : ∀ index,
      numeratorDerivativeBounds index =
        Lipschitz.denseHornerSqBounds (context.derivatives.transverseDerivatives index)
          (context.geometry.intervals index))
    (denominatorDerivativeBounds_original : ∀ index,
      denominatorDerivativeBounds index =
        Lipschitz.denseHornerSqBounds (context.derivatives.pivotDerivatives index) (context.geometry.intervals index))
    (numeratorTaylor denominatorTaylor floors : Fin 2 → Rational)
    (numeratorTaylor_original : ∀ index,
      numeratorTaylor index =
        Taylor.taylorRemainderBound (context.derivatives.transverses index) (context.geometry.intervals index))
    (denominatorTaylor_original : ∀ index,
      denominatorTaylor index =
        Taylor.taylorRemainderBound (context.derivatives.pivots index) (context.geometry.intervals index))
    (floorPositive : ∀ index, 0 < floors index)
    (floor_le : ∀ index time, (context.geometry.intervals index).Contains time →
      floors index ≤ (context.derivatives.pivots index).eval time ^ 2)
    (tangentBounds displacementBounds remainderBounds : Fin 2 → Rational)
    (tangentBounds_original : ∀ index, tangentBounds index = max
      (context.domain.factor ^ 2 *
        ((context.geometry.intervals index).upper - (context.geometry.intervals index).lower) ^ 2 *
        Quotient.tangentBound (numeratorBounds index) (denominatorBounds index)
          (numeratorDerivativeBounds index) (denominatorDerivativeBounds index) (floors index)) 0)
    (displacementBounds_original : ∀ index, displacementBounds index =
      context.domain.factor ^ 2 *
        Quotient.differenceBound (numeratorBounds index) (denominatorBounds index) (floors index) *
        ((context.geometry.intervals index).upper - (context.geometry.intervals index).lower) ^ 2)
    (remainderBounds_original : ∀ index, remainderBounds index = max
      (context.domain.factor ^ 2 * Quotient.remainderBound (numeratorBounds index) (denominatorBounds index)
        (numeratorDerivativeBounds index) (denominatorDerivativeBounds index)
        (numeratorTaylor index) (denominatorTaylor index) (floors index) *
          ((context.geometry.intervals index).upper - (context.geometry.intervals index).lower) ^ 4) 0)
    (programs : Fin 2 → RefinementProgram)
    (admitted : ∀ index, (programs index).Admits ((context.geometry.preparations index).turningCoefficient 1))
    (common : RefinementProgram)
    (commonAdmitted : common.Admits (fun time =>
      (⟨2 * context.domain.radius / (1 + (-context.domain.radius + 2 * context.domain.radius * time) ^ 2),
        0⟩ : Canonical)))
    (stage : Nat) : Norm.Basic.normSq (((programs 0).model stage).integralSample -
      ((programs 1).model stage).integralSample) ≤
        quarterRadius (8 * ((tangentBounds 0 + tangentBounds 1) * common.errorScale +
          (programs 0).errorScale + (programs 1).errorScale)) stage := by
  have nonzero (index : Fin 2) (time : Rational) (inside : (context.geometry.intervals index).Contains time) :
      (context.derivatives.pivots index).eval time ≠ 0 := by
    intro zero
    have bounded := floor_le index time inside
    rewrite [zero, show (0 : Rational) ^ 2 = 0 by decide] at bounded
    have impossible := (floorPositive index).trans_le bounded
    exact impossible.2 impossible.1
  apply normalized_sample_le (stage := stage) context nonzero programs admitted common commonAdmitted
    tangentBounds displacementBounds remainderBounds
  · intro index
    rewrite [tangentBounds_original index]
    exact Basic.le_max_right _ _
  · intro index
    rewrite [remainderBounds_original index]
    exact Basic.le_max_right _ _
  · intro index time lower upper
    have actual := Quotient.normalizeTangent_sq_le _ _ _ _ _
      (context.derivatives.transverseDerivatives_original index) (context.derivatives.pivotDerivatives_original index)
      (numeratorBounds index) (denominatorBounds index)
      (numeratorDerivativeBounds index) (denominatorDerivativeBounds index)
      (numeratorBounds_original index) (denominatorBounds_original index)
      (numeratorDerivativeBounds_original index) (denominatorDerivativeBounds_original index)
      (floors index) (floorPositive index) (floor_le index) context.domain.factor time lower upper
    rewrite [tangentBounds_original index]
    exact actual.trans (Basic.le_max_left _ _)
  · intro index x y xLower xUpper yLower yUpper
    rewrite [displacementBounds_original index]
    exact Quotient.normalize_sub_sq_le _ _ _ (numeratorBounds index) (denominatorBounds index)
      (numeratorBounds_original index) (denominatorBounds_original index)
      (floors index) (floorPositive index) (floor_le index) context.domain.radius context.domain.factor
      x y xLower xUpper yLower yUpper
  · intro index x y xLower xUpper yLower yUpper
    have actual := Quotient.normalize_remainder_sq_le _ _ _ _ _
      (context.derivatives.transverseDerivatives_original index) (context.derivatives.pivotDerivatives_original index)
      (numeratorBounds index) (denominatorBounds index)
      (numeratorDerivativeBounds index) (denominatorDerivativeBounds index)
      (numeratorBounds_original index) (denominatorBounds_original index)
      (numeratorDerivativeBounds_original index) (denominatorDerivativeBounds_original index)
      (numeratorTaylor index) (denominatorTaylor index)
      (numeratorTaylor_original index) (denominatorTaylor_original index)
      (floors index) (floorPositive index) (floor_le index) context.domain.radius context.domain.factor
      x y xLower xUpper yLower yUpper
    rewrite [remainderBounds_original index]
    exact actual.trans (Arithmetic.mul_le_mul_of_nonneg_right_direct (Basic.le_max_left _ _)
      ((Arithmetic.sq_nonneg_direct ((x - y) ^ 2)).trans_eq (by ring1)))

end NormalizedSamples

end

section CoverSources

open Purelib.Integration
open Purelib.Data.List

/-- Actual cover leaves and same-curve admissions derive the whole source's ordered operational reassembly.

The supplied leaf cache is the actual original scanner cover's structural
enumeration. Its endpoint records and the same half-plane certificate
payloads stay distinct from the original prepared curve and source program.
The original endpoint chain and genuine affine derivative law derive every
local coefficient relation. All source/head/whole output and geometric
observations remain supplied caches; no source or winding equality is an
input. This contract uses the original physical unit-time interval.
-/
def cover_output_equivalent_ofObservations {curve : RationalCurve} (prepared : Prepared curve 0 1)
    (parameter : Rational)
    (cover : Turn.Path.Cover prepared.edge (⟨0, 1, by decide⟩ : Interval.Bounds))
    (leaves : List (Turn.Path.Cover.Leaf prepared.edge)) (leaves_original : leaves = cover.leaves)
    (intervals : List Partition.Interval)
    (intervals_original : intervals = leaves.map Turn.Path.Cover.Leaf.interval)
    (pieces : (index : Fin intervals.length) →
      Prepared curve (intervals[index.val]'index.isLt).start (intervals[index.val]'index.isLt).finish)
    (source : RefinementProgram) (sourceAdmitted : source.Admits (prepared.turningCoefficient parameter))
    (programs : Fin intervals.length → RefinementProgram)
    (admitted : ∀ index, (programs index).Admits ((pieces index).turningCoefficient parameter))
    (positions : List (Fin intervals.length)) (positions_original : positions = List.ofFn (fun index => index))
    (word : List RefinementProgram) (word_original : word = positions.map programs)
    (heads : Fin intervals.length → CoherentNamed) (heads_original : ∀ index, heads index = (programs index).output)
    (first last : CoherentNamed) (first_original : first = source.output)
    (last_original : last = RefinementProgram.outputSum word)
    (before after : GeometricApproximation) (before_original : before = source.geometric)
    (after_original : after = RefinementProgram.geometricSum word) :
    NamedEquivalent first.name last.name := by
  have chain := cover.leaves_chain
  rewrite [← leaves_original, ← intervals_original] at chain
  have bounds : ∀ interval ∈ intervals, interval.Within 0 1 := by
    intro interval member
    rewrite [intervals_original] at member
    obtain ⟨leaf, retained, same⟩ := Map.mem_map.mp member
    have actual := cover.leaves_bounds leaf (leaves_original ▸ retained)
    cases same
    exact ⟨actual.1, leaf.1.valid, actual.2⟩
  exact RefinementProgram.Admits.chain_output_equivalent_ofObservations chain bounds sourceAdmitted
    programs (fun index => index) (fun index => (admitted index).congr (by
      intro time _ _
      let interval := intervals[index.val]'index.isLt
      have derivative := prepared.turningCoefficient_restrict interval.start interval.finish parameter time
      rewrite [show (0 : Rational) + (1 - 0) * interval.start = interval.start by ring1,
        show (0 : Rational) + (1 - 0) * interval.finish = interval.finish by ring1] at derivative
      exact ((pieces index).turningCoefficient_congr
        (prepared.restrict interval.start interval.finish) rfl rfl rfl parameter time).trans derivative))
    positions positions_original word word_original heads heads_original
    first last first_original last_original before after before_original after_original

end CoverSources

/-- A strict original curve leaf and its physical endpoint chord derive one retained normalized source comparison.

The actual source half-plane, physical endpoint caches, denominator domain
and original chord curve/interval equations derive both pivot floors,
whole slope ranges and the common normalized endpoints. Exact original
Horner/Taylor and budget readbacks then supply the existing finite paired
primitive estimates. Both source programs, all operational observations
and the common kernel program remain supplied original caches; no source,
scan, integral or endpoint-period relation is an input.
-/
def segment_output_equivalent_ofBounds
    (curves : Fin 2 → RationalCurve) (intervals : Fin 2 → Interval.Bounds)
    (preparations : ∀ index, Prepared (curves index) (intervals index).lower (intervals index).upper)
    (imaginary : Bool) (partials : Fin 2 → VectorData CoordinatePolynomial 2)
    (partials_original : ∀ index, partials index = (preparations index).edge.derivatives)
    (pivots transverses pivotDerivatives transverseDerivatives : Fin 2 → CoordinatePolynomial)
    (pivots_original : ∀ index,
      pivots index = if imaginary then (preparations index).edge.imagPart else (preparations index).edge.realPart)
    (transverses_original : ∀ index,
      transverses index = if imaginary then -(preparations index).edge.realPart else (preparations index).edge.imagPart)
    (pivotDerivatives_original : ∀ index, pivotDerivatives index = Dense.Derivative.derivative (pivots index))
    (transverseDerivatives_original : ∀ index,
      transverseDerivatives index = Dense.Derivative.derivative (transverses index))
    (radius factor : Rational) (factor_original : factor = 1 / (2 * radius))
    (cell : Turn.Path.HalfPlane (preparations 0).edge (intervals 0))
    (sourcePivot_original : pivots 0 = cell.pivot)
    (sourceTransverse_original : transverses 0 = cell.transverse)
    (first last : Canonical) (first_original : first = (curves 0).point (intervals 0).lower)
    (last_original : last = (curves 0).point (intervals 0).upper)
    (sourceDefined : ∀ time, (intervals 0).Contains time → (curves 0).denominatorAt time ≠ 0)
    (chord_original : curves 1 = Line.segment first last)
    (chordInterval_original : intervals 1 = (⟨0, 1, by decide⟩ : Interval.Bounds))
    (numeratorBounds denominatorBounds numeratorDerivativeBounds denominatorDerivativeBounds : Fin 2 → Bounds.Horner)
    (numeratorBounds_original : ∀ index,
      numeratorBounds index = Lipschitz.denseHornerSqBounds (transverses index) (intervals index))
    (denominatorBounds_original : ∀ index,
      denominatorBounds index = Lipschitz.denseHornerSqBounds (pivots index) (intervals index))
    (numeratorDerivativeBounds_original : ∀ index,
      numeratorDerivativeBounds index = Lipschitz.denseHornerSqBounds (transverseDerivatives index) (intervals index))
    (denominatorDerivativeBounds_original : ∀ index,
      denominatorDerivativeBounds index = Lipschitz.denseHornerSqBounds (pivotDerivatives index) (intervals index))
    (numeratorTaylor denominatorTaylor floors : Fin 2 → Rational)
    (numeratorTaylor_original : ∀ index,
      numeratorTaylor index = Taylor.taylorRemainderBound (transverses index) (intervals index))
    (denominatorTaylor_original : ∀ index,
      denominatorTaylor index = Taylor.taylorRemainderBound (pivots index) (intervals index))
    (sourceFloor_original : floors 0 = cell.pivotCertificate.squaredFloor)
    (chordFloor_original : floors 1 = min ((if imaginary then first.im else first.re) ^ 2)
      ((if imaginary then last.im else last.re) ^ 2))
    (radiusBound : Turn.Path.HalfPlane.ratioRadius (numeratorBounds 0) (floors 0) ≤ radius)
    (tangentBounds displacementBounds remainderBounds : Fin 2 → Rational)
    (tangentBounds_original : ∀ index, tangentBounds index = max
      (factor ^ 2 * ((intervals index).upper - (intervals index).lower) ^ 2 *
        Quotient.tangentBound (numeratorBounds index) (denominatorBounds index)
          (numeratorDerivativeBounds index) (denominatorDerivativeBounds index) (floors index)) 0)
    (displacementBounds_original : ∀ index, displacementBounds index =
      factor ^ 2 * Quotient.differenceBound (numeratorBounds index) (denominatorBounds index) (floors index) *
        ((intervals index).upper - (intervals index).lower) ^ 2)
    (remainderBounds_original : ∀ index, remainderBounds index = max
      (factor ^ 2 * Quotient.remainderBound (numeratorBounds index) (denominatorBounds index)
        (numeratorDerivativeBounds index) (denominatorDerivativeBounds index)
        (numeratorTaylor index) (denominatorTaylor index) (floors index) *
          ((intervals index).upper - (intervals index).lower) ^ 4) 0)
    (programs : Fin 2 → RefinementProgram)
    (admitted : ∀ index, (programs index).Admits ((preparations index).turningCoefficient 1))
    (common : RefinementProgram)
    (commonAdmitted : common.Admits (fun time =>
      (⟨2 * radius / (1 + (-radius + 2 * radius * time) ^ 2), 0⟩ : Canonical)))
    (firstOutput secondOutput : CoherentNamed) (firstGeometric secondGeometric : GeometricApproximation)
    (firstOutput_original : firstOutput = (programs 0).output)
    (secondOutput_original : secondOutput = (programs 1).output)
    (firstGeometric_original : firstGeometric = (programs 0).geometric)
    (secondGeometric_original : secondGeometric = (programs 1).geometric) :
    NamedEquivalent firstOutput.name secondOutput.name :=
  let sourceAxis : cell.pivot =
      (if imaginary then (preparations 0).edge.imagPart else (preparations 0).edge.realPart) :=
    sourcePivot_original.symm.trans (pivots_original 0)
  let sourceTransverse : cell.transverse =
      (if imaginary then -(preparations 0).edge.realPart else (preparations 0).edge.imagPart) :=
    sourceTransverse_original.symm.trans (transverses_original 0)
  let adopted := (preparations 1).cast chord_original
  let chord := Eq.ndrec (motive := fun span : Interval.Bounds =>
    Prepared (Line.segment first last) span.lower span.upper) adopted chordInterval_original
  have edge_original : chord.edge = (preparations 1).edge := by
    have law : ∀ span (same : intervals 1 = span),
        (Eq.ndrec (motive := fun target : Interval.Bounds =>
          Prepared (Line.segment first last) target.lower target.upper) adopted same).edge = adopted.edge := by
      intro span same
      cases same
      rfl
    exact (law _ chordInterval_original).trans ((preparations 1).cast_edge chord_original)
  have chordPivot : pivots 1 = (if imaginary then chord.edge.imagPart else chord.edge.realPart) :=
    (pivots_original 1).trans (congrArg (fun edge : PolynomialEdge =>
      if imaginary then edge.imagPart else edge.realPart) edge_original.symm)
  have chordTransverse : transverses 1 = (if imaginary then -chord.edge.realPart else chord.edge.imagPart) :=
    (transverses_original 1).trans (congrArg (fun edge : PolynomialEdge =>
      if imaginary then -edge.realPart else edge.imagPart) edge_original.symm)
  have firstInside : (intervals 0).Contains (intervals 0).lower := ⟨Basic.le_refl _, (intervals 0).valid⟩
  have lastInside : (intervals 0).Contains (intervals 0).upper := ⟨(intervals 0).valid, Basic.le_refl _⟩
  have endpointBounds := (preparations 0).segment_endpoint_floor imaginary cell.pivot sourceAxis cell.pivotCertificate
    first last first_original last_original (sourceDefined _ firstInside) (sourceDefined _ lastInside)
    (floors 1) chordFloor_original
  have sourceBounds : numeratorBounds 0 = Lipschitz.denseHornerSqBounds cell.transverse (intervals 0) :=
    (numeratorBounds_original 0).trans (congrArg (fun polynomial =>
      Lipschitz.denseHornerSqBounds polynomial (intervals 0)) sourceTransverse_original)
  have chordRanges := (preparations 0).segment_ratio_range cell imaginary sourceAxis sourceTransverse
    (numeratorBounds 0) sourceBounds (floors 0) sourceFloor_original radius radiusBound
    first last first_original last_original (sourceDefined _ firstInside) (sourceDefined _ lastInside)
    chord (pivots 1) (transverses 1) chordPivot chordTransverse
  have casesIndex : ∀ index : Fin 2, index = 0 ∨ index = 1 := by decide
  have floorPositive : ∀ index, 0 < floors index := by
    intro index
    rcases casesIndex index with rfl | rfl
    · exact sourceFloor_original.symm ▸ cell.pivotCertificate.squaredFloor_pos
    · exact endpointBounds.1
  have floor_le : ∀ index time, (intervals index).Contains time → floors index ≤ (pivots index).eval time ^ 2 := by
    intro index time inside
    rcases casesIndex index with rfl | rfl
    · rewrite [sourceFloor_original, sourcePivot_original]
      exact cell.pivotCertificate.squaredFloor_le_eval_sq inside
    · have unit : 0 ≤ time ∧ time ≤ 1 := by
        rewrite [chordInterval_original] at inside
        exact inside
      exact segment_pivot_squared_floor first last chord imaginary (pivots 1) chordPivot (floors 1) time
        endpointBounds.1.le endpointBounds.2.1 endpointBounds.2.2.1 endpointBounds.2.2.2.le unit.1 unit.2
  have domain : ∀ index time, (intervals index).Contains time → (curves index).denominatorAt time ≠ 0 := by
    intro index time inside
    rcases casesIndex index with rfl | rfl
    · exact sourceDefined time inside
    · rewrite [chord_original]
      exact Line.segment_defined first last time
  have ranges : ∀ index time, (intervals index).Contains time →
      -radius ≤ (transverses index).eval time / (pivots index).eval time ∧
        (transverses index).eval time / (pivots index).eval time ≤ radius := by
    intro index time inside
    rcases casesIndex index with rfl | rfl
    · have actual := cell.ratio_inside (numeratorBounds 0) sourceBounds (floors 0) sourceFloor_original inside
      rewrite [← sourceTransverse_original, ← sourcePivot_original] at actual
      exact ⟨(Arithmetic.neg_le_neg_direct radiusBound).trans actual.1, actual.2.trans radiusBound⟩
    · have unit : 0 ≤ time ∧ time ≤ 1 := by
        rewrite [chordInterval_original] at inside
        exact inside
      exact chordRanges.2 time unit.1 unit.2
  have initial : (preparations 0).position 1 (intervals 0).lower =
      (preparations 1).position 1 (intervals 1).lower := by
    have target : (curves 1).point (intervals 1).lower = first := by
      rewrite [chord_original, chordInterval_original]
      exact (Line.segment_endpoints first last).1
    exact congrArg (fun point : Canonical => (⟨point.re, point.im⟩ : Pair Rational 1))
      (first_original.symm.trans target.symm)
  have terminal : (preparations 0).position 1 (intervals 0).upper =
      (preparations 1).position 1 (intervals 1).upper := by
    have target : (curves 1).point (intervals 1).upper = last := by
      rewrite [chord_original, chordInterval_original]
      exact (Line.segment_endpoints first last).2
    exact congrArg (fun point : Canonical => (⟨point.re, point.im⟩ : Pair Rational 1))
      (last_original.symm.trans target.symm)
  normalized_output_equivalent_ofBounds
    ⟨⟨curves, intervals, preparations, imaginary, partials, partials_original⟩,
      ⟨⟨pivots, transverses, pivotDerivatives, transverseDerivatives⟩,
        ⟨pivots_original, transverses_original, pivotDerivatives_original, transverseDerivatives_original⟩⟩,
      ⟨radius, factor, chordRanges.1, factor_original, domain, ranges, initial, terminal⟩⟩
    numeratorBounds denominatorBounds
    numeratorDerivativeBounds denominatorDerivativeBounds
    numeratorBounds_original denominatorBounds_original
    numeratorDerivativeBounds_original denominatorDerivativeBounds_original
    numeratorTaylor denominatorTaylor floors numeratorTaylor_original denominatorTaylor_original floorPositive floor_le
    tangentBounds displacementBounds remainderBounds
    tangentBounds_original displacementBounds_original remainderBounds_original
    programs admitted common commonAdmitted
    firstOutput secondOutput firstGeometric secondGeometric
    firstOutput_original secondOutput_original firstGeometric_original secondGeometric_original

/-- Original six-cache views compute the missing scalar budgets for a genuine physical leaf/chord source comparison.

The supplied quotient tuples retain the actual Horner/Taylor objects for
both source and physical chord. Three small scalar budget vectors are
materialized once, then captured by the same original paired-primitive
comparison. Geometry and genuine source admissions derive the relation;
all supplied programs and four operational observations remain unchanged.
-/
def segment_output_equivalent_ofValues
    (curves : Fin 2 → RationalCurve) (intervals : Fin 2 → Interval.Bounds)
    (preparations : ∀ index, Prepared (curves index) (intervals index).lower (intervals index).upper)
    (imaginary : Bool) (partials : Fin 2 → VectorData CoordinatePolynomial 2)
    (partials_original : ∀ index, partials index = (preparations index).edge.derivatives)
    (pivots transverses pivotDerivatives transverseDerivatives : Fin 2 → CoordinatePolynomial)
    (pivots_original : ∀ index,
      pivots index = if imaginary then (preparations index).edge.imagPart else (preparations index).edge.realPart)
    (transverses_original : ∀ index,
      transverses index = if imaginary then -(preparations index).edge.realPart else (preparations index).edge.imagPart)
    (pivotDerivatives_original : ∀ index, pivotDerivatives index = Dense.Derivative.derivative (pivots index))
    (transverseDerivatives_original : ∀ index,
      transverseDerivatives index = Dense.Derivative.derivative (transverses index))
    (radius factor : Rational) (factor_original : factor = 1 / (2 * radius))
    (cell : Turn.Path.HalfPlane (preparations 0).edge (intervals 0))
    (sourcePivot_original : pivots 0 = cell.pivot)
    (sourceTransverse_original : transverses 0 = cell.transverse)
    (first last : Canonical) (first_original : first = (curves 0).point (intervals 0).lower)
    (last_original : last = (curves 0).point (intervals 0).upper)
    (sourceDefined : ∀ time, (intervals 0).Contains time → (curves 0).denominatorAt time ≠ 0)
    (chord_original : curves 1 = Line.segment first last)
    (chordInterval_original : intervals 1 = (⟨0, 1, by decide⟩ : Interval.Bounds))
    (values : ∀ index, Quotient.Values (transverses index) (pivots index)
      (transverseDerivatives index) (pivotDerivatives index) (intervals index))
    (floors : Fin 2 → Rational) (sourceFloor_original : floors 0 = cell.pivotCertificate.squaredFloor)
    (chordFloor_original : floors 1 = min ((if imaginary then first.im else first.re) ^ 2)
      ((if imaginary then last.im else last.re) ^ 2))
    (radiusBound : Turn.Path.HalfPlane.ratioRadius (values 0).numeratorBounds (floors 0) ≤ radius)
    (programs : Fin 2 → RefinementProgram)
    (admitted : ∀ index, (programs index).Admits ((preparations index).turningCoefficient 1))
    (common : RefinementProgram)
    (commonAdmitted : common.Admits (fun time =>
      (⟨2 * radius / (1 + (-radius + 2 * radius * time) ^ 2), 0⟩ : Canonical)))
    (firstOutput secondOutput : CoherentNamed) (firstGeometric secondGeometric : GeometricApproximation)
    (firstOutput_original : firstOutput = (programs 0).output)
    (secondOutput_original : secondOutput = (programs 1).output)
    (firstGeometric_original : firstGeometric = (programs 0).geometric)
    (secondGeometric_original : secondGeometric = (programs 1).geometric) :
    NamedEquivalent firstOutput.name secondOutput.name :=
  let tangentBounds := vectorOfFn (fun index : Fin 2 => max
    (factor ^ 2 * ((intervals index).upper - (intervals index).lower) ^ 2 *
      Quotient.tangentBound (values index).numeratorBounds (values index).denominatorBounds
        (values index).numeratorDerivativeBounds (values index).denominatorDerivativeBounds (floors index)) 0)
  let displacementBounds := vectorOfFn (fun index : Fin 2 => factor ^ 2 *
    Quotient.differenceBound (values index).numeratorBounds (values index).denominatorBounds (floors index) *
      ((intervals index).upper - (intervals index).lower) ^ 2)
  let remainderBounds := vectorOfFn (fun index : Fin 2 => max
    (factor ^ 2 * Quotient.remainderBound (values index).numeratorBounds (values index).denominatorBounds
      (values index).numeratorDerivativeBounds (values index).denominatorDerivativeBounds
      (values index).numeratorTaylor (values index).denominatorTaylor (floors index) *
        ((intervals index).upper - (intervals index).lower) ^ 4) 0)
  segment_output_equivalent_ofBounds curves intervals preparations imaginary partials partials_original
    pivots transverses pivotDerivatives transverseDerivatives pivots_original transverses_original
    pivotDerivatives_original transverseDerivatives_original radius factor factor_original
    cell sourcePivot_original sourceTransverse_original first last first_original last_original
    sourceDefined chord_original chordInterval_original
    (fun index => (values index).numeratorBounds) (fun index => (values index).denominatorBounds)
    (fun index => (values index).numeratorDerivativeBounds) (fun index => (values index).denominatorDerivativeBounds)
    (fun index => (values index).numeratorBounds_original) (fun index => (values index).denominatorBounds_original)
    (fun index => (values index).numeratorDerivativeBounds_original)
    (fun index => (values index).denominatorDerivativeBounds_original)
    (fun index => (values index).numeratorTaylor) (fun index => (values index).denominatorTaylor)
    floors (fun index => (values index).numeratorTaylor_original)
    (fun index => (values index).denominatorTaylor_original)
    sourceFloor_original chordFloor_original radiusBound tangentBounds displacementBounds remainderBounds
    (fun index => vectorOfFn_apply _ index) (fun index => vectorOfFn_apply _ index)
    (fun index => vectorOfFn_apply _ index) programs admitted common commonAdmitted
    firstOutput secondOutput firstGeometric secondGeometric
    firstOutput_original secondOutput_original firstGeometric_original secondGeometric_original

/-- The combined tangent and programme charges give a nonnegative comparison allowance. -/
private theorem sample_allowance_nonnegative (left right common first second : Rational)
    (leftNonnegative : 0 ≤ left) (rightNonnegative : 0 ≤ right) (commonNonnegative : 0 ≤ common)
    (firstNonnegative : 0 ≤ first) (secondNonnegative : 0 ≤ second) :
    0 ≤ 8 * ((left + right) * common + first + second) := by
  have addNonnegative (a b : Rational) (aNonnegative : 0 ≤ a) (bNonnegative : 0 ≤ b) : 0 ≤ a + b :=
    (Purelib.Data.Rat.Fraction.Field.zero_add (0 : Rational)).symm.trans_le
      (Arithmetic.add_le_add_direct aNonnegative bNonnegative)
  have sumNonnegative := addNonnegative left right leftNonnegative rightNonnegative
  have weightedNonnegative := Arithmetic.mul_nonneg_direct sumNonnegative commonNonnegative
  exact Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 8)
    (addNonnegative ((left + right) * common + first) second
      (addNonnegative ((left + right) * common) first weightedNonnegative firstNonnegative) secondNonnegative)

section SegmentSamples

open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)

/-- Original strict leaf and physical chord geometry derive the same finite program-sample payment. -/
private theorem segment_sample_le_ofBounds
    (curves : Fin 2 → RationalCurve) (intervals : Fin 2 → Interval.Bounds)
    (preparations : ∀ index, Prepared (curves index) (intervals index).lower (intervals index).upper)
    (imaginary : Bool) (partials : Fin 2 → VectorData CoordinatePolynomial 2)
    (partials_original : ∀ index, partials index = (preparations index).edge.derivatives)
    (pivots transverses pivotDerivatives transverseDerivatives : Fin 2 → CoordinatePolynomial)
    (pivots_original : ∀ index,
      pivots index = if imaginary then (preparations index).edge.imagPart else (preparations index).edge.realPart)
    (transverses_original : ∀ index,
      transverses index = if imaginary then -(preparations index).edge.realPart else (preparations index).edge.imagPart)
    (pivotDerivatives_original : ∀ index, pivotDerivatives index = Dense.Derivative.derivative (pivots index))
    (transverseDerivatives_original : ∀ index,
      transverseDerivatives index = Dense.Derivative.derivative (transverses index))
    (radius factor : Rational) (factor_original : factor = 1 / (2 * radius))
    (cell : Turn.Path.HalfPlane (preparations 0).edge (intervals 0))
    (sourcePivot_original : pivots 0 = cell.pivot)
    (sourceTransverse_original : transverses 0 = cell.transverse)
    (first last : Canonical) (first_original : first = (curves 0).point (intervals 0).lower)
    (last_original : last = (curves 0).point (intervals 0).upper)
    (sourceDefined : ∀ time, (intervals 0).Contains time → (curves 0).denominatorAt time ≠ 0)
    (chord_original : curves 1 = Line.segment first last)
    (chordInterval_original : intervals 1 = (⟨0, 1, by decide⟩ : Interval.Bounds))
    (numeratorBounds denominatorBounds numeratorDerivativeBounds denominatorDerivativeBounds : Fin 2 → Bounds.Horner)
    (numeratorBounds_original : ∀ index,
      numeratorBounds index = Lipschitz.denseHornerSqBounds (transverses index) (intervals index))
    (denominatorBounds_original : ∀ index,
      denominatorBounds index = Lipschitz.denseHornerSqBounds (pivots index) (intervals index))
    (numeratorDerivativeBounds_original : ∀ index,
      numeratorDerivativeBounds index = Lipschitz.denseHornerSqBounds (transverseDerivatives index) (intervals index))
    (denominatorDerivativeBounds_original : ∀ index,
      denominatorDerivativeBounds index = Lipschitz.denseHornerSqBounds (pivotDerivatives index) (intervals index))
    (numeratorTaylor denominatorTaylor floors : Fin 2 → Rational)
    (numeratorTaylor_original : ∀ index,
      numeratorTaylor index = Taylor.taylorRemainderBound (transverses index) (intervals index))
    (denominatorTaylor_original : ∀ index,
      denominatorTaylor index = Taylor.taylorRemainderBound (pivots index) (intervals index))
    (sourceFloor_original : floors 0 = cell.pivotCertificate.squaredFloor)
    (chordFloor_original : floors 1 = min ((if imaginary then first.im else first.re) ^ 2)
      ((if imaginary then last.im else last.re) ^ 2))
    (radiusBound : Turn.Path.HalfPlane.ratioRadius (numeratorBounds 0) (floors 0) ≤ radius) : ∀
    (tangentBounds displacementBounds remainderBounds : Fin 2 → Rational)
    (tangentBounds_original : ∀ index, tangentBounds index = max
      (factor ^ 2 * ((intervals index).upper - (intervals index).lower) ^ 2 *
        Quotient.tangentBound (numeratorBounds index) (denominatorBounds index)
          (numeratorDerivativeBounds index) (denominatorDerivativeBounds index) (floors index)) 0)
    (displacementBounds_original : ∀ index, displacementBounds index =
      factor ^ 2 * Quotient.differenceBound (numeratorBounds index) (denominatorBounds index) (floors index) *
        ((intervals index).upper - (intervals index).lower) ^ 2)
    (remainderBounds_original : ∀ index, remainderBounds index = max
      (factor ^ 2 * Quotient.remainderBound (numeratorBounds index) (denominatorBounds index)
        (numeratorDerivativeBounds index) (denominatorDerivativeBounds index)
        (numeratorTaylor index) (denominatorTaylor index) (floors index) *
          ((intervals index).upper - (intervals index).lower) ^ 4) 0)
    (programs : Fin 2 → RefinementProgram)
    (admitted : ∀ index, (programs index).Admits ((preparations index).turningCoefficient 1))
    (common : RefinementProgram)
    (_commonAdmitted : common.Admits (fun time =>
      (⟨2 * radius / (1 + (-radius + 2 * radius * time) ^ 2), 0⟩ : Canonical)))
    (stage : Nat), Norm.Basic.normSq (((programs 0).model stage).integralSample -
      ((programs 1).model stage).integralSample) ≤
        quarterRadius (8 * ((tangentBounds 0 + tangentBounds 1) * common.errorScale +
          (programs 0).errorScale + (programs 1).errorScale)) stage :=
  let sourceAxis : cell.pivot =
      (if imaginary then (preparations 0).edge.imagPart else (preparations 0).edge.realPart) :=
    sourcePivot_original.symm.trans (pivots_original 0)
  let sourceTransverse : cell.transverse =
      (if imaginary then -(preparations 0).edge.realPart else (preparations 0).edge.imagPart) :=
    sourceTransverse_original.symm.trans (transverses_original 0)
  let adopted := (preparations 1).cast chord_original
  let chord := Eq.ndrec (motive := fun span : Interval.Bounds =>
    Prepared (Line.segment first last) span.lower span.upper) adopted chordInterval_original
  have edge_original : chord.edge = (preparations 1).edge := by
    have law : ∀ span (same : intervals 1 = span),
        (Eq.ndrec (motive := fun target : Interval.Bounds =>
          Prepared (Line.segment first last) target.lower target.upper) adopted same).edge = adopted.edge := by
      intro span same
      cases same
      rfl
    exact (law _ chordInterval_original).trans ((preparations 1).cast_edge chord_original)
  have chordPivot : pivots 1 = (if imaginary then chord.edge.imagPart else chord.edge.realPart) :=
    (pivots_original 1).trans (congrArg (fun edge : PolynomialEdge =>
      if imaginary then edge.imagPart else edge.realPart) edge_original.symm)
  have chordTransverse : transverses 1 = (if imaginary then -chord.edge.realPart else chord.edge.imagPart) :=
    (transverses_original 1).trans (congrArg (fun edge : PolynomialEdge =>
      if imaginary then -edge.realPart else edge.imagPart) edge_original.symm)
  have firstInside : (intervals 0).Contains (intervals 0).lower := ⟨Basic.le_refl _, (intervals 0).valid⟩
  have lastInside : (intervals 0).Contains (intervals 0).upper := ⟨(intervals 0).valid, Basic.le_refl _⟩
  have endpointBounds := (preparations 0).segment_endpoint_floor imaginary cell.pivot sourceAxis cell.pivotCertificate
    first last first_original last_original (sourceDefined _ firstInside) (sourceDefined _ lastInside)
    (floors 1) chordFloor_original
  have sourceBounds : numeratorBounds 0 = Lipschitz.denseHornerSqBounds cell.transverse (intervals 0) :=
    (numeratorBounds_original 0).trans (congrArg (fun polynomial =>
      Lipschitz.denseHornerSqBounds polynomial (intervals 0)) sourceTransverse_original)
  have chordRanges := (preparations 0).segment_ratio_range cell imaginary sourceAxis sourceTransverse
    (numeratorBounds 0) sourceBounds (floors 0) sourceFloor_original radius radiusBound
    first last first_original last_original (sourceDefined _ firstInside) (sourceDefined _ lastInside)
    chord (pivots 1) (transverses 1) chordPivot chordTransverse
  have casesIndex : ∀ index : Fin 2, index = 0 ∨ index = 1 := by decide
  have floorPositive : ∀ index, 0 < floors index := by
    intro index
    rcases casesIndex index with rfl | rfl
    · exact sourceFloor_original.symm ▸ cell.pivotCertificate.squaredFloor_pos
    · exact endpointBounds.1
  have floor_le : ∀ index time, (intervals index).Contains time → floors index ≤ (pivots index).eval time ^ 2 := by
    intro index time inside
    rcases casesIndex index with rfl | rfl
    · rewrite [sourceFloor_original, sourcePivot_original]
      exact cell.pivotCertificate.squaredFloor_le_eval_sq inside
    · have unit : 0 ≤ time ∧ time ≤ 1 := by
        rewrite [chordInterval_original] at inside
        exact inside
      exact segment_pivot_squared_floor first last chord imaginary (pivots 1) chordPivot (floors 1) time
        endpointBounds.1.le endpointBounds.2.1 endpointBounds.2.2.1 endpointBounds.2.2.2.le unit.1 unit.2
  have domain : ∀ index time, (intervals index).Contains time → (curves index).denominatorAt time ≠ 0 := by
    intro index time inside
    rcases casesIndex index with rfl | rfl
    · exact sourceDefined time inside
    · rewrite [chord_original]
      exact Line.segment_defined first last time
  have ranges : ∀ index time, (intervals index).Contains time →
      -radius ≤ (transverses index).eval time / (pivots index).eval time ∧
        (transverses index).eval time / (pivots index).eval time ≤ radius := by
    intro index time inside
    rcases casesIndex index with rfl | rfl
    · have actual := cell.ratio_inside (numeratorBounds 0) sourceBounds (floors 0) sourceFloor_original inside
      rewrite [← sourceTransverse_original, ← sourcePivot_original] at actual
      exact ⟨(Arithmetic.neg_le_neg_direct radiusBound).trans actual.1, actual.2.trans radiusBound⟩
    · have unit : 0 ≤ time ∧ time ≤ 1 := by
        rewrite [chordInterval_original] at inside
        exact inside
      exact chordRanges.2 time unit.1 unit.2
  have initial : (preparations 0).position 1 (intervals 0).lower =
      (preparations 1).position 1 (intervals 1).lower := by
    have target : (curves 1).point (intervals 1).lower = first := by
      rewrite [chord_original, chordInterval_original]
      exact (Line.segment_endpoints first last).1
    exact congrArg (fun point : Canonical => (⟨point.re, point.im⟩ : Pair Rational 1))
      (first_original.symm.trans target.symm)
  have terminal : (preparations 0).position 1 (intervals 0).upper =
      (preparations 1).position 1 (intervals 1).upper := by
    have target : (curves 1).point (intervals 1).upper = last := by
      rewrite [chord_original, chordInterval_original]
      exact (Line.segment_endpoints first last).2
    exact congrArg (fun point : Canonical => (⟨point.re, point.im⟩ : Pair Rational 1))
      (last_original.symm.trans target.symm)
  normalized_sample_le_ofBounds
    ⟨⟨curves, intervals, preparations, imaginary, partials, partials_original⟩,
      ⟨⟨pivots, transverses, pivotDerivatives, transverseDerivatives⟩,
        ⟨pivots_original, transverses_original, pivotDerivatives_original, transverseDerivatives_original⟩⟩,
      ⟨radius, factor, chordRanges.1, factor_original, domain, ranges, initial, terminal⟩⟩
    numeratorBounds denominatorBounds
    numeratorDerivativeBounds denominatorDerivativeBounds
    numeratorBounds_original denominatorBounds_original
    numeratorDerivativeBounds_original denominatorDerivativeBounds_original
    numeratorTaylor denominatorTaylor floors numeratorTaylor_original denominatorTaylor_original floorPositive floor_le

/-- Compute a genuine sample-error rate from the same physical leaf, chord and retained quotient caches.

The original strict certificate and physical endpoint equations derive the
whole-cell domain, range, pivot floor and C1 estimates. The retained common
kernel admission gives one primitive for both original programs. Only the
missing scalar rate is stored; no geometric observation or output object is
constructed, and no output, integral or winding comparison is a premise.
-/
def segment_sample_bound_ofValues
    (curves : Fin 2 → RationalCurve) (intervals : Fin 2 → Interval.Bounds)
    (preparations : ∀ index, Prepared (curves index) (intervals index).lower (intervals index).upper)
    (imaginary : Bool) (partials : Fin 2 → VectorData CoordinatePolynomial 2)
    (partials_original : ∀ index, partials index = (preparations index).edge.derivatives)
    (pivots transverses pivotDerivatives transverseDerivatives : Fin 2 → CoordinatePolynomial)
    (pivots_original : ∀ index,
      pivots index = if imaginary then (preparations index).edge.imagPart else (preparations index).edge.realPart)
    (transverses_original : ∀ index,
      transverses index = if imaginary then -(preparations index).edge.realPart else (preparations index).edge.imagPart)
    (pivotDerivatives_original : ∀ index, pivotDerivatives index = Dense.Derivative.derivative (pivots index))
    (transverseDerivatives_original : ∀ index,
      transverseDerivatives index = Dense.Derivative.derivative (transverses index))
    (radius factor : Rational) (factor_original : factor = 1 / (2 * radius))
    (cell : Turn.Path.HalfPlane (preparations 0).edge (intervals 0))
    (sourcePivot_original : pivots 0 = cell.pivot)
    (sourceTransverse_original : transverses 0 = cell.transverse)
    (first last : Canonical) (first_original : first = (curves 0).point (intervals 0).lower)
    (last_original : last = (curves 0).point (intervals 0).upper)
    (sourceDefined : ∀ time, (intervals 0).Contains time → (curves 0).denominatorAt time ≠ 0)
    (chord_original : curves 1 = Line.segment first last)
    (chordInterval_original : intervals 1 = (⟨0, 1, by decide⟩ : Interval.Bounds))
    (values : ∀ index, Quotient.Values (transverses index) (pivots index)
      (transverseDerivatives index) (pivotDerivatives index) (intervals index))
    (floors : Fin 2 → Rational) (sourceFloor_original : floors 0 = cell.pivotCertificate.squaredFloor)
    (chordFloor_original : floors 1 = min ((if imaginary then first.im else first.re) ^ 2)
      ((if imaginary then last.im else last.re) ^ 2))
    (radiusBound : Turn.Path.HalfPlane.ratioRadius (values 0).numeratorBounds (floors 0) ≤ radius)
    (programs : Fin 2 → RefinementProgram)
    (admitted : ∀ index, (programs index).Admits ((preparations index).turningCoefficient 1))
    (common : RefinementProgram)
    (commonAdmitted : common.Admits (fun time =>
      (⟨2 * radius / (1 + (-radius + 2 * radius * time) ^ 2), 0⟩ : Canonical))) :
    { rate : Rational // 0 ≤ rate ∧ ∀ stage, Norm.Basic.normSq
        (((programs 0).model stage).integralSample - ((programs 1).model stage).integralSample) ≤
          quarterRadius rate stage } :=
  let tangentBounds := vectorOfFn (fun index : Fin 2 => max
    (factor ^ 2 * ((intervals index).upper - (intervals index).lower) ^ 2 *
      Quotient.tangentBound (values index).numeratorBounds (values index).denominatorBounds
        (values index).numeratorDerivativeBounds (values index).denominatorDerivativeBounds (floors index)) 0)
  let displacementBounds := vectorOfFn (fun index : Fin 2 => factor ^ 2 *
    Quotient.differenceBound (values index).numeratorBounds (values index).denominatorBounds (floors index) *
      ((intervals index).upper - (intervals index).lower) ^ 2)
  let remainderBounds := vectorOfFn (fun index : Fin 2 => max
    (factor ^ 2 * Quotient.remainderBound (values index).numeratorBounds (values index).denominatorBounds
      (values index).numeratorDerivativeBounds (values index).denominatorDerivativeBounds
      (values index).numeratorTaylor (values index).denominatorTaylor (floors index) *
        ((intervals index).upper - (intervals index).lower) ^ 4) 0)
  let rate := 8 * ((tangentBounds.get 0 + tangentBounds.get 1) * common.errorScale +
    (programs 0).errorScale + (programs 1).errorScale)
  have tangentNonnegative (index : Fin 2) : 0 ≤ tangentBounds.get index := by
    dsimp only [tangentBounds]
    rewrite [vectorOfFn_apply]
    exact Basic.le_max_right _ _
  have rateNonnegative : 0 ≤ rate :=
    sample_allowance_nonnegative (tangentBounds.get 0) (tangentBounds.get 1) common.errorScale
      (programs 0).errorScale (programs 1).errorScale (tangentNonnegative 0) (tangentNonnegative 1)
      common.errorScale_nonneg (programs 0).errorScale_nonneg (programs 1).errorScale_nonneg
  ⟨rate, rateNonnegative,
    segment_sample_le_ofBounds curves intervals preparations imaginary partials partials_original
      pivots transverses pivotDerivatives transverseDerivatives pivots_original transverses_original
      pivotDerivatives_original transverseDerivatives_original radius factor factor_original
      cell sourcePivot_original sourceTransverse_original first last first_original last_original
      sourceDefined chord_original chordInterval_original
      (fun index => (values index).numeratorBounds) (fun index => (values index).denominatorBounds)
      (fun index => (values index).numeratorDerivativeBounds)
      (fun index => (values index).denominatorDerivativeBounds)
      (fun index => (values index).numeratorBounds_original) (fun index => (values index).denominatorBounds_original)
      (fun index => (values index).numeratorDerivativeBounds_original)
      (fun index => (values index).denominatorDerivativeBounds_original)
      (fun index => (values index).numeratorTaylor) (fun index => (values index).denominatorTaylor)
      floors (fun index => (values index).numeratorTaylor_original)
      (fun index => (values index).denominatorTaylor_original)
      sourceFloor_original chordFloor_original radiusBound tangentBounds displacementBounds remainderBounds
      (fun index => vectorOfFn_apply _ index) (fun index => vectorOfFn_apply _ index)
      (fun index => vectorOfFn_apply _ index) programs admitted common commonAdmitted⟩

end SegmentSamples

/-- Adopt the same original cover leaf as a half-plane view on its supplied actual restricted preparation.

The source curve and interval equations identify the original cleared
coordinate tables. Endpoint viewing and proof-only edge adoption retain
the same successful half-plane payload and strict certificate; no path,
derivative, sign checker, bound object or source program is reconstructed.
-/
def coverLeaf {curve : RationalCurve} {rootStart rootStop : Rational}
    (prepared : Prepared curve rootStart rootStop)
    (leaf : Turn.Path.Cover.Leaf prepared.edge) {target : RationalCurve} {span : Interval.Bounds}
    (piece : Prepared target span.lower span.upper) (target_original : target = curve)
    (span_original : span = leaf.1) : Turn.Path.HalfPlane piece.edge span := by
  cases target_original
  cases span_original
  have edge_original : prepared.edge.restrict leaf.1.lower leaf.1.upper = piece.edge :=
    (congrArg (fun edge : PolynomialEdge => edge.restrict leaf.1.lower leaf.1.upper) prepared.edge_eq).trans
      piece.edge_eq.symm
  exact (leaf.2.withEndpoints leaf.1.lower leaf.1.upper).cast edge_original

/-- Original cover-leaf adoption preserves the same retained coordinate selection. -/
theorem coverLeaf_axis {curve : RationalCurve} {rootStart rootStop : Rational}
    (prepared : Prepared curve rootStart rootStop)
    (leaf : Turn.Path.Cover.Leaf prepared.edge) {target : RationalCurve} {span : Interval.Bounds}
    (piece : Prepared target span.lower span.upper) (target_original : target = curve)
    (span_original : span = leaf.1) :
    (prepared.coverLeaf leaf piece target_original span_original).axis = leaf.2.axis := by
  cases target_original
  cases span_original
  dsimp only [coverLeaf]
  exact ((leaf.2.withEndpoints leaf.1.lower leaf.1.upper).axis_cast _).trans
    (leaf.2.axis_withEndpoints leaf.1.lower leaf.1.upper)

/-- The same original successful leaf retains its actual pivot polynomial through endpoint and curve-index viewing. -/
theorem coverLeaf_pivot {curve : RationalCurve} {rootStart rootStop : Rational}
    (prepared : Prepared curve rootStart rootStop)
    (leaf : Turn.Path.Cover.Leaf prepared.edge) {target : RationalCurve} {span : Interval.Bounds}
    (piece : Prepared target span.lower span.upper) (target_original : target = curve)
    (span_original : span = leaf.1) :
    (prepared.coverLeaf leaf piece target_original span_original).pivot = leaf.2.pivot := by
  cases target_original
  cases span_original
  dsimp only [coverLeaf]
  exact ((leaf.2.withEndpoints leaf.1.lower leaf.1.upper).cast_pivot _).trans
    (leaf.2.withEndpoints_pivot leaf.1.lower leaf.1.upper)

/-- Original leaf adoption retains its same actual oriented transverse coefficient table. -/
theorem coverLeaf_transverse {curve : RationalCurve} {rootStart rootStop : Rational}
    (prepared : Prepared curve rootStart rootStop)
    (leaf : Turn.Path.Cover.Leaf prepared.edge) {target : RationalCurve} {span : Interval.Bounds}
    (piece : Prepared target span.lower span.upper) (target_original : target = curve)
    (span_original : span = leaf.1) :
    (prepared.coverLeaf leaf piece target_original span_original).transverse = leaf.2.transverse := by
  cases target_original
  cases span_original
  dsimp only [coverLeaf]
  exact ((leaf.2.withEndpoints leaf.1.lower leaf.1.upper).cast_transverse _).trans
    (leaf.2.withEndpoints_transverse leaf.1.lower leaf.1.upper)

/-- Cover-leaf adoption keeps the original pivot certificate’s squared-floor reading. -/
theorem coverLeaf_squaredFloor {curve : RationalCurve} {rootStart rootStop : Rational}
    (prepared : Prepared curve rootStart rootStop)
    (leaf : Turn.Path.Cover.Leaf prepared.edge) {target : RationalCurve} {span : Interval.Bounds}
    (piece : Prepared target span.lower span.upper) (target_original : target = curve)
    (span_original : span = leaf.1) :
    (prepared.coverLeaf leaf piece target_original span_original).pivotCertificate.squaredFloor =
      leaf.2.pivotCertificate.squaredFloor := by
  cases target_original
  cases span_original
  dsimp only [coverLeaf]
  exact ((leaf.2.withEndpoints leaf.1.lower leaf.1.upper).cast_squaredFloor _).trans
    (leaf.2.withEndpoints_squaredFloor leaf.1.lower leaf.1.upper)

/-- Adopt the same preparation under equal curve and endpoint indices without rebuilding any retained field. -/
private def onInterval {curve target : RationalCurve} {first last start stop : Rational}
    (piece : Prepared target first last) (curve_original : target = curve)
    (first_original : first = start) (last_original : last = stop) : Prepared curve start stop := by
  cases curve_original
  cases first_original
  cases last_original
  exact piece

/-- Exact preparation-index viewing reads the same original physical coefficient. -/
private theorem onInterval_coefficient {curve target : RationalCurve} {first last start stop : Rational}
    (piece : Prepared target first last) (curve_original : target = curve)
    (first_original : first = start) (last_original : last = stop) (parameter time : Rational) :
    (onInterval piece curve_original first_original last_original).turningCoefficient parameter time =
      piece.turningCoefficient parameter time := by
  cases curve_original
  cases first_original
  cases last_original
  rfl

section SegmentWords

open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Rational
open Purelib.Polynomial.Ascending.Rational
open Purelib.Polynomial.Ascending.Rational.Basic renaming CoefficientPolynomial → ScalarPolynomial
open Purelib.Data.Rat.Geometric

set_option genInjectivity false in
/-- Retained pair of prepared curves, coordinate axis and derivative polynomials for one word occurrence. -/
structure SegmentOccurrenceCharts where
  /-- The source (`0`) and chord (`1`) rational curves for this occurrence. -/
  curves : Fin 2 → RationalCurve
  /-- The source (`0`) and chord (`1`) parameter intervals for this occurrence. -/
  intervals : Fin 2 → Interval.Bounds
  /-- The retained preparations on both sides of this occurrence. -/
  preparations : ∀ side, Prepared (curves side) (intervals side).lower (intervals side).upper
  /-- Whether the imaginary coordinate is selected as the pivot axis for this occurrence. -/
  imaginary : Bool
  /-- The retained cleared-edge derivative tables on both sides. -/
  partials : Fin 2 → VectorData CoordinatePolynomial 2
  /-- Exact derivative-table readbacks on both sides. -/
  partials_original : ∀ side, partials side = (preparations side).edge.derivatives
  /-- The retained pivot coordinate polynomials on both sides. -/
  pivots : Fin 2 → CoordinatePolynomial
  /-- The retained transverse coordinate polynomials on both sides. -/
  transverses : Fin 2 → CoordinatePolynomial
  /-- The retained formal derivatives of the pivot polynomials on both sides. -/
  pivotDerivatives : Fin 2 → CoordinatePolynomial
  /-- The retained formal derivatives of the transverse polynomials on both sides. -/
  transverseDerivatives : Fin 2 → CoordinatePolynomial

set_option genInjectivity false in
/-- Retained executable slope radius, normalization factor, quotient values and pivot floors for one occurrence. -/
structure SegmentOccurrenceChartValues (charts : SegmentOccurrenceCharts) where
  /-- The retained symmetric slope radius for this occurrence. -/
  radius : Rational
  /-- The retained reciprocal normalization factor `1 / (2 * radius)`. -/
  factor : Rational
  /-- The retained quotient Horner/Taylor value caches on both sides. -/
  values : ∀ side, Quotient.Values (charts.transverses side) (charts.pivots side)
    (charts.transverseDerivatives side) (charts.pivotDerivatives side) (charts.intervals side)
  /-- The retained positive pivot-square floors on both sides. -/
  floors : Fin 2 → Rational

set_option genInjectivity false in
/-- Defining coordinate readback, normalization-factor and radius-bound laws for `SegmentOccurrenceChartValues`. -/
structure SegmentOccurrenceChartSpecs (charts : SegmentOccurrenceCharts)
    (chartValues : SegmentOccurrenceChartValues charts) : Type where
  /-- Exact pivot-polynomial readbacks on the occurrence's selected coordinate axis. -/
  pivots_eq : ∀ side, charts.pivots side =
    if charts.imaginary then (charts.preparations side).edge.imagPart
    else (charts.preparations side).edge.realPart
  /-- Exact transverse-polynomial readbacks on the occurrence's selected coordinate axis. -/
  transverses_eq : ∀ side, charts.transverses side =
    if charts.imaginary then -(charts.preparations side).edge.realPart
    else (charts.preparations side).edge.imagPart
  /-- Exact formal-derivative readbacks for both pivot polynomials. -/
  pivotDerivatives_eq : ∀ side,
    charts.pivotDerivatives side = Dense.Derivative.derivative (charts.pivots side)
  /-- Exact formal-derivative readbacks for both transverse polynomials. -/
  transverseDerivatives_eq : ∀ side,
    charts.transverseDerivatives side = Dense.Derivative.derivative (charts.transverses side)
  /-- Exact normalization-factor readback. -/
  factor_eq : chartValues.factor = 1 / (2 * chartValues.radius)
  /-- Bound certifying the retained slope radius dominates the source ratio radius. -/
  radiusBound : Turn.Path.HalfPlane.ratioRadius (chartValues.values 0).numeratorBounds (chartValues.floors 0) ≤
    chartValues.radius

set_option genInjectivity false in
/-- Retained coordinate readbacks, slope radius, quotient values and pivot floors for one word occurrence. -/
structure SegmentOccurrenceChartLaws (charts : SegmentOccurrenceCharts) where
  /-- The retained executable slope radius, factor, quotient values and pivot floors. -/
  chartValues : SegmentOccurrenceChartValues charts
  /-- The defining coordinate readback, factor and radius-bound laws. -/
  specs : SegmentOccurrenceChartSpecs charts chartValues

namespace SegmentOccurrenceChartLaws

/-- Exact pivot-polynomial readbacks on the occurrence's selected coordinate axis. -/
theorem pivots_original {charts : SegmentOccurrenceCharts} (laws : SegmentOccurrenceChartLaws charts) :
    ∀ side, charts.pivots side =
      if charts.imaginary then (charts.preparations side).edge.imagPart
      else (charts.preparations side).edge.realPart := laws.specs.pivots_eq

/-- Exact transverse-polynomial readbacks on the occurrence's selected coordinate axis. -/
theorem transverses_original {charts : SegmentOccurrenceCharts} (laws : SegmentOccurrenceChartLaws charts) :
    ∀ side, charts.transverses side =
      if charts.imaginary then -(charts.preparations side).edge.realPart
      else (charts.preparations side).edge.imagPart := laws.specs.transverses_eq

/-- Exact formal-derivative readbacks for both pivot polynomials. -/
theorem pivotDerivatives_original {charts : SegmentOccurrenceCharts} (laws : SegmentOccurrenceChartLaws charts) :
    ∀ side, charts.pivotDerivatives side = Dense.Derivative.derivative (charts.pivots side) :=
  laws.specs.pivotDerivatives_eq

/-- Exact formal-derivative readbacks for both transverse polynomials. -/
theorem transverseDerivatives_original {charts : SegmentOccurrenceCharts} (laws : SegmentOccurrenceChartLaws charts) :
    ∀ side, charts.transverseDerivatives side = Dense.Derivative.derivative (charts.transverses side) :=
  laws.specs.transverseDerivatives_eq

/-- Read the retained symmetric slope radius for this occurrence. -/
abbrev radius {charts : SegmentOccurrenceCharts} (laws : SegmentOccurrenceChartLaws charts) : Rational :=
  laws.chartValues.radius

/-- Read the retained reciprocal normalization factor `1 / (2 * radius)`. -/
abbrev factor {charts : SegmentOccurrenceCharts} (laws : SegmentOccurrenceChartLaws charts) : Rational :=
  laws.chartValues.factor

/-- Exact normalization-factor readback. -/
theorem factor_original {charts : SegmentOccurrenceCharts} (laws : SegmentOccurrenceChartLaws charts) :
    laws.factor = 1 / (2 * laws.radius) := laws.specs.factor_eq

/-- Read the retained quotient Horner/Taylor value caches on both sides. -/
abbrev values {charts : SegmentOccurrenceCharts} (laws : SegmentOccurrenceChartLaws charts) :
    ∀ side, Quotient.Values (charts.transverses side) (charts.pivots side)
      (charts.transverseDerivatives side) (charts.pivotDerivatives side) (charts.intervals side) :=
  laws.chartValues.values

/-- Read the retained positive pivot-square floors on both sides. -/
abbrev floors {charts : SegmentOccurrenceCharts} (laws : SegmentOccurrenceChartLaws charts) : Fin 2 → Rational :=
  laws.chartValues.floors

/-- Bound certifying the retained slope radius dominates the source ratio radius. -/
theorem radiusBound {charts : SegmentOccurrenceCharts} (laws : SegmentOccurrenceChartLaws charts) :
    Turn.Path.HalfPlane.ratioRadius (laws.values 0).numeratorBounds (laws.floors 0) ≤ laws.radius :=
  laws.specs.radiusBound

end SegmentOccurrenceChartLaws

set_option genInjectivity false in
/-- Retained executable strict source cell and physical endpoints for one occurrence. -/
structure SegmentOccurrenceEndpointsData (charts : SegmentOccurrenceCharts) where
  /-- The strict half-plane certificate for the source side of this occurrence. -/
  cell : Turn.Path.HalfPlane (charts.preparations 0).edge (charts.intervals 0)
  /-- The retained physical initial endpoint of the source interval. -/
  firstPoint : Canonical
  /-- The retained physical terminal endpoint of the source interval. -/
  lastPoint : Canonical

set_option genInjectivity false in
/-- Defining endpoint, domain and chord provenance laws for `SegmentOccurrenceEndpointsData`. -/
structure SegmentOccurrenceEndpointsLaws (charts : SegmentOccurrenceCharts)
    (laws : SegmentOccurrenceChartLaws charts) (data : SegmentOccurrenceEndpointsData charts) : Type where
  /-- Exact initial-endpoint readback on the source curve. -/
  firstPoint_eq : data.firstPoint = (charts.curves 0).point (charts.intervals 0).lower
  /-- Exact terminal-endpoint readback on the source curve. -/
  lastPoint_eq : data.lastPoint = (charts.curves 0).point (charts.intervals 0).upper
  /-- Nonzero denominator evidence across the source parameter interval. -/
  defined : ∀ time, (charts.intervals 0).Contains time → (charts.curves 0).denominatorAt time ≠ 0
  /-- Exact line-segment provenance identifying the chord curve with the endpoint segment. -/
  chord_eq : charts.curves 1 = Line.segment data.firstPoint data.lastPoint
  /-- Exact unit-interval readback for the chord parameter interval. -/
  chordInterval_eq : charts.intervals 1 = (⟨0, 1, by decide⟩ : Interval.Bounds)
  /-- Exact endpoint-minimum readback for the chord pivot-square floor. -/
  chordFloor_eq : laws.floors 1 =
    min ((if charts.imaginary then data.firstPoint.im else data.firstPoint.re) ^ 2)
      ((if charts.imaginary then data.lastPoint.im else data.lastPoint.re) ^ 2)

set_option genInjectivity false in
/-- Retained strict source cell, physical endpoints, denominator domain and chord geometry for one occurrence. -/
structure SegmentOccurrenceEndpoints (charts : SegmentOccurrenceCharts)
    (laws : SegmentOccurrenceChartLaws charts) where
  /-- The retained executable strict source cell and physical endpoints. -/
  data : SegmentOccurrenceEndpointsData charts
  /-- The defining endpoint, domain and chord provenance laws. -/
  laws : SegmentOccurrenceEndpointsLaws charts laws data

namespace SegmentOccurrenceEndpoints

/-- Read the strict half-plane certificate for the source side of this occurrence. -/
abbrev cell {charts : SegmentOccurrenceCharts} {laws : SegmentOccurrenceChartLaws charts}
    (endpoints : SegmentOccurrenceEndpoints charts laws) :
    Turn.Path.HalfPlane (charts.preparations 0).edge (charts.intervals 0) := endpoints.data.cell

/-- Read the retained physical initial endpoint of the source interval. -/
abbrev firstPoint {charts : SegmentOccurrenceCharts} {laws : SegmentOccurrenceChartLaws charts}
    (endpoints : SegmentOccurrenceEndpoints charts laws) : Canonical := endpoints.data.firstPoint

/-- Read the retained physical terminal endpoint of the source interval. -/
abbrev lastPoint {charts : SegmentOccurrenceCharts} {laws : SegmentOccurrenceChartLaws charts}
    (endpoints : SegmentOccurrenceEndpoints charts laws) : Canonical := endpoints.data.lastPoint

/-- Exact initial-endpoint readback on the source curve. -/
theorem firstPoint_original {charts : SegmentOccurrenceCharts} {laws : SegmentOccurrenceChartLaws charts}
    (endpoints : SegmentOccurrenceEndpoints charts laws) :
    endpoints.firstPoint = (charts.curves 0).point (charts.intervals 0).lower := endpoints.laws.firstPoint_eq

/-- Exact terminal-endpoint readback on the source curve. -/
theorem lastPoint_original {charts : SegmentOccurrenceCharts} {laws : SegmentOccurrenceChartLaws charts}
    (endpoints : SegmentOccurrenceEndpoints charts laws) :
    endpoints.lastPoint = (charts.curves 0).point (charts.intervals 0).upper := endpoints.laws.lastPoint_eq

/-- Nonzero denominator evidence across the source parameter interval. -/
theorem defined {charts : SegmentOccurrenceCharts} {laws : SegmentOccurrenceChartLaws charts}
    (endpoints : SegmentOccurrenceEndpoints charts laws) :
    ∀ time, (charts.intervals 0).Contains time → (charts.curves 0).denominatorAt time ≠ 0 := endpoints.laws.defined

/-- Exact line-segment provenance identifying the chord curve with the endpoint segment. -/
theorem chord_original {charts : SegmentOccurrenceCharts} {laws : SegmentOccurrenceChartLaws charts}
    (endpoints : SegmentOccurrenceEndpoints charts laws) :
    charts.curves 1 = Line.segment endpoints.firstPoint endpoints.lastPoint := endpoints.laws.chord_eq

/-- Exact unit-interval readback for the chord parameter interval. -/
theorem chordInterval_original {charts : SegmentOccurrenceCharts} {laws : SegmentOccurrenceChartLaws charts}
    (endpoints : SegmentOccurrenceEndpoints charts laws) :
    charts.intervals 1 = (⟨0, 1, by decide⟩ : Interval.Bounds) := endpoints.laws.chordInterval_eq

/-- Exact endpoint-minimum readback for the chord pivot-square floor. -/
theorem chordFloor_original {charts : SegmentOccurrenceCharts} {laws : SegmentOccurrenceChartLaws charts}
    (endpoints : SegmentOccurrenceEndpoints charts laws) :
    laws.floors 1 = min ((if charts.imaginary then endpoints.firstPoint.im else endpoints.firstPoint.re) ^ 2)
      ((if charts.imaginary then endpoints.lastPoint.im else endpoints.lastPoint.re) ^ 2) :=
  endpoints.laws.chordFloor_eq

end SegmentOccurrenceEndpoints

/-- View one occurrence's physical endpoints and supplied chord caches as a `HalfPlaneChordCore`. -/
abbrev SegmentOccurrenceEndpoints.toChordCore {charts : SegmentOccurrenceCharts}
    {laws : SegmentOccurrenceChartLaws charts} (endpoints : SegmentOccurrenceEndpoints charts laws)
    (chord : Prepared (charts.curves 1) 0 1) (chordPivot : CoordinatePolynomial)
    (chordPivotOriginal : chordPivot =
      if endpoints.cell.axis then chord.edge.imagPart else chord.edge.realPart)
    (chordMinimum : Rational)
    (chordMinimumOriginal : chordMinimum =
      min ((if endpoints.cell.axis then endpoints.firstPoint.im else endpoints.firstPoint.re) ^ 2)
        ((if endpoints.cell.axis then endpoints.lastPoint.im else endpoints.lastPoint.re) ^ 2)) :
    HalfPlaneChordCore (charts.preparations 0) endpoints.cell :=
  ⟨⟨endpoints.firstPoint, endpoints.lastPoint, charts.curves 1, chord, chordPivot, chordMinimum⟩,
    ⟨endpoints.firstPoint_original, endpoints.lastPoint_original, endpoints.defined, endpoints.chord_original,
      chordPivotOriginal, chordMinimumOriginal⟩⟩

set_option genInjectivity false in
/-- Retained source-cell readbacks tying the source polynomials and floor to the strict half-plane cell. -/
structure SegmentOccurrenceCellReadback (charts : SegmentOccurrenceCharts)
    (laws : SegmentOccurrenceChartLaws charts) (endpoints : SegmentOccurrenceEndpoints charts laws) where
  /-- Exact source-pivot readback from the strict half-plane cell. -/
  sourcePivot_original : charts.pivots 0 = endpoints.cell.pivot
  /-- Exact source-transverse readback from the strict half-plane cell. -/
  sourceTransverse_original : charts.transverses 0 = endpoints.cell.transverse
  /-- Exact source-floor readback from the strict half-plane cell's pivot certificate. -/
  sourceFloor_original : laws.floors 0 = endpoints.cell.pivotCertificate.squaredFloor

set_option genInjectivity false in
/-- Retained source, chord and common-kernel refinement programs together with their output heads. -/
structure SegmentOccurrencePrograms where
  /-- The source (`0`) and chord (`1`) refinement programs for this occurrence. -/
  programs : Fin 2 → RefinementProgram
  /-- The shared common circle-kernel refinement program for this occurrence. -/
  common : RefinementProgram
  /-- The retained output head of the source program. -/
  sourceHead : CoherentNamed
  /-- The retained output head of the chord program. -/
  targetHead : CoherentNamed
  /-- Exact source-head readback. -/
  sourceHead_original : sourceHead = (programs 0).output
  /-- Exact chord-head readback. -/
  targetHead_original : targetHead = (programs 1).output

set_option genInjectivity false in
/-- Retained per-occurrence geometric observations for the source and chord programs. -/
structure SegmentOccurrenceGeometrics (programs : SegmentOccurrencePrograms) where
  /-- The retained geometric approximation of the source program. -/
  sourceGeometric : GeometricApproximation
  /-- The retained geometric approximation of the chord program. -/
  targetGeometric : GeometricApproximation
  /-- Exact source-geometric readback. -/
  sourceGeometric_original : sourceGeometric = (programs.programs 0).geometric
  /-- Exact chord-geometric readback. -/
  targetGeometric_original : targetGeometric = (programs.programs 1).geometric

set_option genInjectivity false in
/-- Retained turning-coefficient and common-kernel admissions for one occurrence's programs. -/
structure SegmentOccurrenceAdmissions (charts : SegmentOccurrenceCharts)
    (laws : SegmentOccurrenceChartLaws charts) (programs : SegmentOccurrencePrograms) where
  /-- Admission of both source and chord programs for their prepared turning coefficients. -/
  admitted : ∀ side, (programs.programs side).Admits ((charts.preparations side).turningCoefficient 1)
  /-- Admission of the shared common program for the symmetric circle kernel. -/
  commonAdmitted : programs.common.Admits (fun time =>
    (⟨2 * laws.radius / (1 + (-laws.radius + 2 * laws.radius * time) ^ 2), 0⟩ : Canonical))

set_option genInjectivity false in
/-- Bundled per-occurrence charts, quotient laws, physical endpoints and refinement programs. -/
structure SegmentOccurrence where
  /-- The retained curve pair, intervals, preparations and derivative polynomials. -/
  charts : SegmentOccurrenceCharts
  /-- The retained coordinate readbacks, slope radius, quotient values and pivot floors. -/
  laws : SegmentOccurrenceChartLaws charts
  /-- The retained strict cell, physical endpoints, denominator domain and chord equations. -/
  endpoints : SegmentOccurrenceEndpoints charts laws
  /-- The retained source, chord and common programs together with their output heads. -/
  programs : SegmentOccurrencePrograms

set_option genInjectivity false in
/-- Retained affine-source caches and provenance for one occurrence's physical source curve. -/
structure SegmentOccurrenceCurveSource (charts : SegmentOccurrenceCharts)
    (programs : SegmentOccurrencePrograms) where
  /-- The retained rational turning expression for the source curve. -/
  raw : RationalPolynomial
  /-- Exact source turning-expression provenance. -/
  rawOriginal : raw = (charts.preparations 0).turningExpression (charts.partials 0) 1
  /-- The retained lower denominator bound for the affine source. -/
  lower : Rational
  /-- The retained upper denominator bound for the affine source. -/
  upper : Rational
  /-- The retained squared numerator bound for the affine source. -/
  numeratorBound : Rational
  /-- The retained affine source certifying the source turning expression on the source interval. -/
  source : RefinementProgram.AffineSource raw ⟨(charts.intervals 0).lower, (charts.intervals 0).upper⟩
    lower upper numeratorBound
  /-- Exact provenance identifying the occurrence's source program with the affine source's program. -/
  sourceProgramOriginal : programs.programs 0 = source.program

set_option genInjectivity false in
/-- Retained endpoint-chord factory caches and constructor provenance for one occurrence. -/
structure SegmentOccurrenceChordSource (charts : SegmentOccurrenceCharts)
    (laws : SegmentOccurrenceChartLaws charts)
    (endpoints : SegmentOccurrenceEndpoints charts laws)
    (programs : SegmentOccurrencePrograms) where
  /-- The retained unit-interval preparation of the physical endpoint chord. -/
  chord : Prepared (charts.curves 1) 0 1
  /-- The retained pivot coordinate polynomial of the endpoint chord on the source cell's axis. -/
  chordPivot : CoordinatePolynomial
  /-- Exact coordinate-axis readback for the retained endpoint-chord pivot polynomial. -/
  chordPivotOriginal : chordPivot =
    if endpoints.cell.axis then chord.edge.imagPart else chord.edge.realPart
  /-- The retained endpoint pivot-square minimum on the source cell's axis. -/
  chordMinimum : Rational
  /-- Exact endpoint-minimum readback on the source cell's selected coordinate axis. -/
  chordMinimumOriginal : chordMinimum =
    min ((if endpoints.cell.axis then endpoints.firstPoint.im else endpoints.firstPoint.re) ^ 2)
      ((if endpoints.cell.axis then endpoints.lastPoint.im else endpoints.lastPoint.re) ^ 2)
  /-- The retained endpoint-chord ceiling, turning expression and numerator-bound caches. -/
  bounds : HalfPlaneChordBounds
    (endpoints.toChordCore chord chordPivot chordPivotOriginal chordMinimum chordMinimumOriginal)
  /-- The retained reciprocal, scaled-numerator, residual and contraction-block caches. -/
  caches : HalfPlaneChordReciprocal bounds
  /-- Exact original half-plane segment-program constructor provenance for the chord program. -/
  programOriginal : segmentProgramOriginal (charts.preparations 0) endpoints.cell
    (endpoints.toChordCore chord chordPivot chordPivotOriginal chordMinimum chordMinimumOriginal)
    bounds caches (programs.programs 1)

/-- The retained `HalfPlaneChordCore` view of one occurrence's endpoint-chord source. -/
abbrev SegmentOccurrenceChordSource.core {charts : SegmentOccurrenceCharts}
    {laws : SegmentOccurrenceChartLaws charts}
    {endpoints : SegmentOccurrenceEndpoints charts laws}
    {programs : SegmentOccurrencePrograms}
    (actual : SegmentOccurrenceChordSource charts laws endpoints programs) :
    HalfPlaneChordCore (charts.preparations 0) endpoints.cell :=
  endpoints.toChordCore actual.chord actual.chordPivot actual.chordPivotOriginal
    actual.chordMinimum actual.chordMinimumOriginal

set_option genInjectivity false in
/-- Retained symmetric circle-kernel affine source and scaling provenance for one occurrence. -/
structure SegmentOccurrenceCommonSource (charts : SegmentOccurrenceCharts)
    (laws : SegmentOccurrenceChartLaws charts) (programs : SegmentOccurrencePrograms) where
  /-- The retained lower denominator bound for the symmetric circle-kernel source. -/
  commonLower : Rational
  /-- The retained upper denominator bound for the symmetric circle-kernel source. -/
  commonUpper : Rational
  /-- The retained squared numerator bound for the symmetric circle-kernel source. -/
  commonBound : Rational
  /-- The retained affine source for the circle kernel on `[-radius, radius]`. -/
  commonSource : RefinementProgram.AffineSource Circle.kernel ⟨-laws.radius, laws.radius⟩
    commonLower commonUpper commonBound
  /-- Exact half-scaling provenance for the occurrence's common program. -/
  commonOriginal : programs.common = commonSource.program.scale (⟨1 / 2, 0⟩ : Canonical)

set_option genInjectivity false in
/-- Bundled affine curve source, endpoint-chord factory and symmetric circle-kernel source for one occurrence. -/
structure SegmentOccurrenceSourceBundle (charts : SegmentOccurrenceCharts)
    (laws : SegmentOccurrenceChartLaws charts)
    (endpoints : SegmentOccurrenceEndpoints charts laws)
    (programs : SegmentOccurrencePrograms) where
  /-- The retained affine source for the physical curve side. -/
  curveSource : SegmentOccurrenceCurveSource charts programs
  /-- The retained endpoint-chord factory caches and provenance. -/
  chordSource : SegmentOccurrenceChordSource charts laws endpoints programs
  /-- The retained symmetric circle-kernel affine source for the shared primitive. -/
  commonSource : SegmentOccurrenceCommonSource charts laws programs

variable {count : Nat} (entries : Fin count → SegmentOccurrence)
variable (readbacks : ∀ index,
  SegmentOccurrenceCellReadback (entries index).charts (entries index).laws (entries index).endpoints)
variable (admissions : ∀ index,
  SegmentOccurrenceAdmissions (entries index).charts (entries index).laws (entries index).programs)
variable (geometrics : ∀ index, SegmentOccurrenceGeometrics (entries index).programs)

/-- Materialize every genuine physical leaf/chord local comparison once from its original admitted cache banks.

The bounded occurrence index retains both actual preparations, source
programs and four observations. Every comparison is derived internally from
the original cell geometry and quantitative quotient caches. The stored
vector is captured by the finite fold; stage requests never rerun this
construction or rebuild its scalar budget vectors.
-/
private def segmentComparisons := DependentVector.ofFn (fun occurrence : Fin count =>
  let entry := entries occurrence
  let readback := readbacks occurrence
  let admission := admissions occurrence
  let geometric := geometrics occurrence
  segment_output_equivalent_ofValues entry.charts.curves entry.charts.intervals entry.charts.preparations
    entry.charts.imaginary entry.charts.partials entry.charts.partials_original
    entry.charts.pivots entry.charts.transverses entry.charts.pivotDerivatives entry.charts.transverseDerivatives
    entry.laws.pivots_original entry.laws.transverses_original
    entry.laws.pivotDerivatives_original entry.laws.transverseDerivatives_original
    entry.laws.radius entry.laws.factor entry.laws.factor_original
    entry.endpoints.cell readback.sourcePivot_original readback.sourceTransverse_original
    entry.endpoints.firstPoint entry.endpoints.lastPoint
    entry.endpoints.firstPoint_original entry.endpoints.lastPoint_original
    entry.endpoints.defined entry.endpoints.chord_original entry.endpoints.chordInterval_original
    entry.laws.values entry.laws.floors readback.sourceFloor_original entry.endpoints.chordFloor_original
    entry.laws.radiusBound entry.programs.programs admission.admitted
    entry.programs.common admission.commonAdmitted
    entry.programs.sourceHead entry.programs.targetHead geometric.sourceGeometric geometric.targetGeometric
    entry.programs.sourceHead_original entry.programs.targetHead_original
    geometric.sourceGeometric_original geometric.targetGeometric_original)

/-- Genuine physical half-plane leaf geometry derives the retained ordered source/chord output-fold comparison.

Both supplied full output folds and all supplied head/geometric observations
stay original. Local source comparisons are constructed from the actual
curves, strict cells, physical endpoint equations, quotient caches and true
program admissions; no local output equality is an input. The original
ordered word retains multiplicities. Only missing scalar budgets and the
local comparison vector are computed once; the existing observed-head fold
constructs its proper tails without rebuilding complete folds or programs.
-/
def segment_word_compare (word : List (Fin count)) (first last : CoherentNamed)
    (first_original : first = RefinementProgram.outputSum (word.map (fun index => (entries index).programs.programs 0)))
    (last_original : last = RefinementProgram.outputSum (word.map (fun index => (entries index).programs.programs 1))) :
    RefinementProgram.OutputSumComparison (word.map (fun index => (entries index).programs.programs 0))
      (word.map (fun index => (entries index).programs.programs 1)) :=
  let comparisons := segmentComparisons entries readbacks admissions geometrics
  RefinementProgram.outputSum_map_compare_ofObservations (fun index => (entries index).programs.programs 0)
    (fun index => (entries index).programs.programs 1)
    (fun index => (entries index).programs.sourceHead) (fun index => (entries index).programs.targetHead)
    (fun index => (entries index).programs.sourceHead_original)
    (fun index => (entries index).programs.targetHead_original)
    (fun index => comparisons.get index) word first last first_original last_original

/-- The derived physical-leaf word comparison retains both supplied original complete output folds. -/
theorem segment_word_compare_original (word : List (Fin count)) (first last : CoherentNamed)
    (first_original : first = RefinementProgram.outputSum (word.map (fun index => (entries index).programs.programs 0)))
    (last_original : last = RefinementProgram.outputSum (word.map (fun index => (entries index).programs.programs 1))) :
    let actual := segment_word_compare entries readbacks admissions geometrics word first last
      first_original last_original
    actual.first = first ∧ actual.last = last := by
  dsimp only [segment_word_compare]
  exact RefinementProgram.outputSum_map_compare_ofObservations_original
    (fun index => (entries index).programs.programs 0) (fun index => (entries index).programs.programs 1)
    (fun index => (entries index).programs.sourceHead) (fun index => (entries index).programs.targetHead)
    (fun index => (entries index).programs.sourceHead_original)
    (fun index => (entries index).programs.targetHead_original)
    (fun index => (segmentComparisons entries readbacks admissions geometrics).get index)
    word first last first_original last_original

/-- Store each genuine physical leaf/chord sample rate once beside its internally derived estimate. -/
private def segmentSampleBounds := DependentVector.ofFn (fun occurrence : Fin count =>
  let entry := entries occurrence
  let readback := readbacks occurrence
  let admission := admissions occurrence
  segment_sample_bound_ofValues entry.charts.curves entry.charts.intervals entry.charts.preparations
    entry.charts.imaginary entry.charts.partials entry.charts.partials_original
    entry.charts.pivots entry.charts.transverses entry.charts.pivotDerivatives entry.charts.transverseDerivatives
    entry.laws.pivots_original entry.laws.transverses_original
    entry.laws.pivotDerivatives_original entry.laws.transverseDerivatives_original
    entry.laws.radius entry.laws.factor entry.laws.factor_original
    entry.endpoints.cell readback.sourcePivot_original readback.sourceTransverse_original
    entry.endpoints.firstPoint entry.endpoints.lastPoint
    entry.endpoints.firstPoint_original entry.endpoints.lastPoint_original
    entry.endpoints.defined entry.endpoints.chord_original entry.endpoints.chordInterval_original
    entry.laws.values entry.laws.floors readback.sourceFloor_original entry.endpoints.chordFloor_original
    entry.laws.radiusBound entry.programs.programs admission.admitted
    entry.programs.common admission.commonAdmitted)

/-- Compare original source/chord folds using genuine local sample rates and both saved whole geometries.

The retained quotient caches, strict cells and physical endpoint equations
derive each sample payment. Both supplied output heads and both complete
output/geometric folds are consumed directly. No per-entry geometric view
is recovered from a whole fold or reconstructed, and no desired local or
whole output relation is supplied.
-/
def segment_word_compare_ofWholeObservations (word : List (Fin count)) (first last : CoherentNamed)
    (first_original : first = RefinementProgram.outputSum (word.map (fun index => (entries index).programs.programs 0)))
    (last_original : last = RefinementProgram.outputSum (word.map (fun index => (entries index).programs.programs 1)))
    (firstGeometric lastGeometric : GeometricApproximation)
    (firstGeometric_original : firstGeometric =
      RefinementProgram.geometricSum (word.map (fun index => (entries index).programs.programs 0)))
    (lastGeometric_original : lastGeometric =
      RefinementProgram.geometricSum (word.map (fun index => (entries index).programs.programs 1))) :
    RefinementProgram.OutputSumComparison (word.map (fun index => (entries index).programs.programs 0))
      (word.map (fun index => (entries index).programs.programs 1)) :=
  let bounds := segmentSampleBounds entries readbacks admissions
  RefinementProgram.outputSum_map_close_ofObservations (fun index => (entries index).programs.programs 0)
    (fun index => (entries index).programs.programs 1)
    (fun index => (entries index).programs.sourceHead) (fun index => (entries index).programs.targetHead)
    (fun index => (entries index).programs.sourceHead_original)
    (fun index => (entries index).programs.targetHead_original)
    (fun index => (bounds.get index).val) (fun index => (bounds.get index).property.1)
    (fun index stage => (bounds.get index).property.2 stage)
    word first last first_original last_original firstGeometric lastGeometric
    firstGeometric_original lastGeometric_original

/-- The genuine whole-sample comparison returns both supplied output objects unchanged. -/
theorem segment_word_compare_ofWholeObservations_original (word : List (Fin count)) (first last : CoherentNamed)
    (first_original : first = RefinementProgram.outputSum (word.map (fun index => (entries index).programs.programs 0)))
    (last_original : last = RefinementProgram.outputSum (word.map (fun index => (entries index).programs.programs 1)))
    (firstGeometric lastGeometric : GeometricApproximation)
    (firstGeometric_original : firstGeometric =
      RefinementProgram.geometricSum (word.map (fun index => (entries index).programs.programs 0)))
    (lastGeometric_original : lastGeometric =
      RefinementProgram.geometricSum (word.map (fun index => (entries index).programs.programs 1))) :
    let actual := segment_word_compare_ofWholeObservations entries readbacks admissions
      word first last first_original last_original firstGeometric lastGeometric
      firstGeometric_original lastGeometric_original
    actual.first = first ∧ actual.last = last := by
  dsimp only [segment_word_compare_ofWholeObservations]
  let bounds := segmentSampleBounds entries readbacks admissions
  exact RefinementProgram.outputSum_map_close_ofObservations_original
    (fun index => (entries index).programs.programs 0) (fun index => (entries index).programs.programs 1)
    (fun index => (entries index).programs.sourceHead) (fun index => (entries index).programs.targetHead)
    (fun index => (entries index).programs.sourceHead_original)
    (fun index => (entries index).programs.targetHead_original)
    (fun index => (bounds.get index).val) (fun index => (bounds.get index).property.1)
    (fun index stage => (bounds.get index).property.2 stage)
    word first last first_original last_original firstGeometric lastGeometric
    firstGeometric_original lastGeometric_original

section SegmentSourceWords

variable (sources : ∀ index, SegmentOccurrenceSourceBundle
  (entries index).charts (entries index).laws (entries index).endpoints (entries index).programs)
include sources

/-- Original physical-source and endpoint-chord constructor equations derive both paired admissions. -/
private theorem segmentSourceAdmissions (index : Fin count) (side : Fin 2) :
    ((entries index).programs.programs side).Admits
      (((entries index).charts.preparations side).turningCoefficient 1) := by
  let entry := entries index
  let bundle := sources index
  rcases (by decide : ∀ side : Fin 2, side = 0 ∨ side = 1) side with rfl | rfl
  · rewrite [bundle.curveSource.sourceProgramOriginal]
    exact (entry.charts.preparations 0).turningExpression_affineSource_admitted_of_domain
      (positive := Data.Rat.Fraction.Cast.Order.natCast_pos_direct (n := 1) (Nat.zero_lt_succ 0))
      (entry.charts.partials 0) (entry.charts.partials_original 0)
      bundle.curveSource.raw bundle.curveSource.rawOriginal
      bundle.curveSource.lower bundle.curveSource.upper bundle.curveSource.numeratorBound
      bundle.curveSource.source (fun time timeLower timeUpper => by
        have inside := Box.coordinate_between
          ⟨le_refl _, (entry.charts.intervals 0).valid⟩
          ⟨(entry.charts.intervals 0).valid, le_refl _⟩
          ⟨timeLower, timeUpper⟩
        have point : (entry.charts.intervals 0).lower +
            ((entry.charts.intervals 0).upper - (entry.charts.intervals 0).lower) * time =
            (entry.charts.intervals 0).lower +
            time * ((entry.charts.intervals 0).upper - (entry.charts.intervals 0).lower) := by ring1
        rewrite [← point] at inside
        exact entry.endpoints.defined _ inside)
  · have actual := halfPlane_segment_program_admitted (entry.charts.preparations 0) entry.endpoints.cell
      bundle.chordSource.core bundle.chordSource.bounds bundle.chordSource.caches
      (entry.programs.programs 1) bundle.chordSource.programOriginal
    exact actual.congr (fun time _ _ => bundle.chordSource.chord.turningCoefficient_congr
      (entry.charts.preparations 1) rfl
      (congrArg Interval.Bounds.lower entry.endpoints.chordInterval_original).symm
      (congrArg Interval.Bounds.upper entry.endpoints.chordInterval_original).symm 1 time)

/-- Genuine retained symmetric circle sources derive the actual shared kernel admission. -/
private theorem segmentCommonAdmissions (index : Fin count) :
    (entries index).programs.common.Admits (fun time =>
      (⟨2 * (entries index).laws.radius /
        (1 + (-(entries index).laws.radius + 2 * (entries index).laws.radius * time) ^ 2), 0⟩ : Canonical)) := by
  let entry := entries index
  let commonSrc := (sources index).commonSource
  apply (Circle.Source.interval_half_admits_ofSource (-entry.laws.radius) entry.laws.radius _ _ _
    commonSrc.commonSource entry.programs.common commonSrc.commonOriginal).congr
  intro time _ _
  rewrite [show entry.laws.radius - -entry.laws.radius = 2 * entry.laws.radius by ring1]
  rfl

/-- Actual supplied source constructors derive the ordered physical leaf/chord output comparison.

The two source roles retain their distinct rational expressions and original
preparations. Genuine physical domains and affine-source bounds derive the
curve admissions; original endpoint-chord constructor provenance derives the
chord admissions. The same retained symmetric circle sources derive the
common primitive admission. The original comparison consumes the supplied
head banks and both whole folds, without constructing any source or output.
-/
def segment_word_compare_ofSources (word : List (Fin count)) (first last : CoherentNamed)
    (first_original : first = RefinementProgram.outputSum (word.map (fun index => (entries index).programs.programs 0)))
    (last_original : last = RefinementProgram.outputSum (word.map (fun index => (entries index).programs.programs 1))) :
    RefinementProgram.OutputSumComparison (word.map (fun index => (entries index).programs.programs 0))
      (word.map (fun index => (entries index).programs.programs 1)) :=
  segment_word_compare entries readbacks
    (fun index => ⟨segmentSourceAdmissions entries sources index, segmentCommonAdmissions entries sources index⟩)
    geometrics word first last first_original last_original

/-- Source-derived comparison retains the two supplied complete output folds exactly. -/
theorem segment_word_compare_ofSources_original (word : List (Fin count)) (first last : CoherentNamed)
    (first_original : first = RefinementProgram.outputSum (word.map (fun index => (entries index).programs.programs 0)))
    (last_original : last = RefinementProgram.outputSum (word.map (fun index => (entries index).programs.programs 1))) :
    let actual := segment_word_compare_ofSources entries readbacks geometrics sources word first last
      first_original last_original
    actual.first = first ∧ actual.last = last := by
  dsimp only [segment_word_compare_ofSources]
  exact segment_word_compare_original entries readbacks
    (fun index => ⟨segmentSourceAdmissions entries sources index, segmentCommonAdmissions entries sources index⟩)
    geometrics word first last first_original last_original

/-- Original affine, chord and common-kernel source caches derive the whole-sample comparison.

The same rational source constructor equations derive all actual program
admissions. Genuine geometry and quotient caches then derive the local
sample estimates, and the retained whole-fold adopter consumes the saved
head banks and both output/geometric folds. All original source, program and
observation owners remain supplied; no per-head geometric factory or output
balance premise is used.
-/
def segment_word_compare_ofSourcesAndWholeObservations (word : List (Fin count)) (first last : CoherentNamed)
    (first_original : first = RefinementProgram.outputSum (word.map (fun index => (entries index).programs.programs 0)))
    (last_original : last = RefinementProgram.outputSum (word.map (fun index => (entries index).programs.programs 1)))
    (firstGeometric lastGeometric : GeometricApproximation)
    (firstGeometric_original : firstGeometric =
      RefinementProgram.geometricSum (word.map (fun index => (entries index).programs.programs 0)))
    (lastGeometric_original : lastGeometric =
      RefinementProgram.geometricSum (word.map (fun index => (entries index).programs.programs 1))) :
    RefinementProgram.OutputSumComparison (word.map (fun index => (entries index).programs.programs 0))
      (word.map (fun index => (entries index).programs.programs 1)) :=
  segment_word_compare_ofWholeObservations entries readbacks
    (fun index => ⟨segmentSourceAdmissions entries sources index, segmentCommonAdmissions entries sources index⟩)
    word first last first_original last_original firstGeometric lastGeometric
    firstGeometric_original lastGeometric_original

/-- The source-derived whole-fold comparison retains both actual supplied outputs. -/
theorem segment_word_compare_ofSourcesAndWholeObservations_original
    (word : List (Fin count)) (first last : CoherentNamed)
    (first_original : first = RefinementProgram.outputSum (word.map (fun index => (entries index).programs.programs 0)))
    (last_original : last = RefinementProgram.outputSum (word.map (fun index => (entries index).programs.programs 1)))
    (firstGeometric lastGeometric : GeometricApproximation)
    (firstGeometric_original : firstGeometric =
      RefinementProgram.geometricSum (word.map (fun index => (entries index).programs.programs 0)))
    (lastGeometric_original : lastGeometric =
      RefinementProgram.geometricSum (word.map (fun index => (entries index).programs.programs 1))) :
    let actual := segment_word_compare_ofSourcesAndWholeObservations entries readbacks sources
      word first last first_original last_original firstGeometric lastGeometric
      firstGeometric_original lastGeometric_original
    actual.first = first ∧ actual.last = last := by
  dsimp only [segment_word_compare_ofSourcesAndWholeObservations]
  exact segment_word_compare_ofWholeObservations_original entries readbacks
    (fun index => ⟨segmentSourceAdmissions entries sources index, segmentCommonAdmissions entries sources index⟩)
    word first last first_original last_original firstGeometric lastGeometric
    firstGeometric_original lastGeometric_original

end SegmentSourceWords

end SegmentWords

/-- The original scanner cover and genuine leaf geometry derive the whole source's physical chord-word meaning.

Each indexed source preparation and cell is an exact view of the supplied
original cover leaf. The ordered interval and leaf inventories retain the
same bounds and success payloads. Genuine admissions reassemble the whole
source; derived local quotient comparisons then identify its chord word.
Both complete word outputs, all head and geometric observations, and the
independent whole-source observations stay supplied caches. No local or
whole output, winding or integral comparison is an input.
-/
def cover_segment_output_equivalent_ofObservations {count : Nat} (entries : Fin count → SegmentOccurrence)
    (admissions : ∀ index,
      SegmentOccurrenceAdmissions (entries index).charts (entries index).laws (entries index).programs)
    (geometrics : ∀ index, SegmentOccurrenceGeometrics (entries index).programs)
    {curve : RationalCurve} (root : Prepared curve 0 1)
    (cover : Turn.Path.Cover root.edge (⟨0, 1, by decide⟩ : Interval.Bounds))
    (leaves : List (Turn.Path.Cover.Leaf root.edge)) (leaves_original : leaves = cover.leaves)
    (leafAt : Fin count → Turn.Path.Cover.Leaf root.edge)
    (leafAt_original : List.ofFn leafAt = leaves)
    (integrationIntervals : List Purelib.Integration.Partition.Interval)
    (integrationIntervals_original : integrationIntervals = leaves.map Turn.Path.Cover.Leaf.interval)
    (length_original : integrationIntervals.length = count)
    (sourceCurves_original : ∀ index, (entries index).charts.curves 0 = curve)
    (sourceIntervals_original : ∀ index, (entries index).charts.intervals 0 = (leafAt index).1)
    (cells_original : ∀ index, (entries index).endpoints.cell =
      root.coverLeaf (leafAt index) ((entries index).charts.preparations 0)
        (sourceCurves_original index) (sourceIntervals_original index))
    (axes_original : ∀ index, (entries index).charts.imaginary = (leafAt index).2.axis)
    (leafFloors_original : ∀ index, (entries index).laws.floors 0 = (leafAt index).2.pivotCertificate.squaredFloor)
    (source : RefinementProgram) (sourceAdmitted : source.Admits (root.turningCoefficient 1))
    (positions : List (Fin count)) (positions_original : positions = List.ofFn (fun index => index))
    (sourceWord : List RefinementProgram)
    (sourceWord_original : sourceWord = positions.map (fun index => (entries index).programs.programs 0))
    (whole first last : CoherentNamed) (whole_original : whole = source.output)
    (first_original : first = RefinementProgram.outputSum
      (positions.map (fun index => (entries index).programs.programs 0)))
    (last_original : last = RefinementProgram.outputSum
      (positions.map (fun index => (entries index).programs.programs 1)))
    (wholeGeometric firstGeometric : GeometricApproximation)
    (wholeGeometric_original : wholeGeometric = source.geometric)
    (firstGeometric_original : firstGeometric =
      RefinementProgram.geometricSum (positions.map (fun index => (entries index).programs.programs 0))) :
    NamedEquivalent whole.name last.name := by
  have leafIntervals_original : ∀ index : Fin count,
      integrationIntervals[index.val]'(length_original.symm ▸ index.isLt) = (leafAt index).interval := by
    intro index
    have leafBound : index.val < (List.ofFn leafAt).length := by
      rewrite [Purelib.Data.List.OfFn.Basic.length_ofFn]
      exact index.isLt
    have mappedBound : index.val < ((List.ofFn leafAt).map Turn.Path.Cover.Leaf.interval).length := by
      rewrite [Purelib.Data.List.Map.length_map]
      exact leafBound
    have actual := Purelib.Data.List.Map.getElem_map Turn.Path.Cover.Leaf.interval
      (List.ofFn leafAt) index.val leafBound mappedBound
    have sameList : (List.ofFn leafAt).map Turn.Path.Cover.Leaf.interval = integrationIntervals :=
      (congrArg (List.map Turn.Path.Cover.Leaf.interval) leafAt_original).trans integrationIntervals_original.symm
    exact (getElem_congr sameList (Eq.refl index.val) mappedBound).symm.trans
      (actual.trans (congrArg Turn.Path.Cover.Leaf.interval
        (Purelib.Data.List.OfFn.Basic.getElem_ofFn leafAt index leafBound)))
  have sourcePivots : ∀ index, (entries index).charts.pivots 0 = (entries index).endpoints.cell.pivot := by
    intro index
    have selected := (congrArg Turn.Path.HalfPlane.axis (cells_original index)).trans
      (root.coverLeaf_axis (leafAt index) ((entries index).charts.preparations 0)
        (sourceCurves_original index) (sourceIntervals_original index))
    exact ((entries index).laws.pivots_original 0).trans ((congrArg (fun axis =>
      if axis then ((entries index).charts.preparations 0).edge.imagPart else
        ((entries index).charts.preparations 0).edge.realPart)
      ((axes_original index).trans selected.symm)).trans (entries index).endpoints.cell.pivot_axis.symm)
  have sourceTransverses : ∀ index,
      (entries index).charts.transverses 0 = (entries index).endpoints.cell.transverse := by
    intro index
    have selected := (congrArg Turn.Path.HalfPlane.axis (cells_original index)).trans
      (root.coverLeaf_axis (leafAt index) ((entries index).charts.preparations 0)
        (sourceCurves_original index) (sourceIntervals_original index))
    exact ((entries index).laws.transverses_original 0).trans ((congrArg (fun axis =>
      if axis then -((entries index).charts.preparations 0).edge.realPart else
        ((entries index).charts.preparations 0).edge.imagPart)
      ((axes_original index).trans selected.symm)).trans (entries index).endpoints.cell.transverse_axis.symm)
  have sourceFloors : ∀ index,
      (entries index).laws.floors 0 = (entries index).endpoints.cell.pivotCertificate.squaredFloor := by
    intro index
    exact (leafFloors_original index).trans ((congrArg (fun cell => cell.pivotCertificate.squaredFloor)
      (cells_original index)).trans (root.coverLeaf_squaredFloor (leafAt index) ((entries index).charts.preparations 0)
        (sourceCurves_original index) (sourceIntervals_original index))).symm
  let derivedReadbacks : ∀ index,
      SegmentOccurrenceCellReadback (entries index).charts (entries index).laws (entries index).endpoints :=
    fun index => ⟨sourcePivots index, sourceTransverses index, sourceFloors index⟩
  let compared := segment_word_compare entries derivedReadbacks admissions geometrics
    positions first last first_original last_original
  have retained := segment_word_compare_original entries derivedReadbacks admissions geometrics
    positions first last first_original last_original
  have localReading : NamedEquivalent first.name last.name := by
    let before := Eq.ndrec (motive := fun name => NamedEquivalent name compared.last.name) compared.equivalent
      (congrArg (fun value : CoherentNamed => value.name) retained.1)
    exact Eq.ndrec (motive := fun name => NamedEquivalent first.name name) before
      (congrArg (fun value : CoherentNamed => value.name) retained.2)
  apply NamedEquivalent.trans (middle := first.name) ?_ localReading
  cases length_original
  have initial : ∀ index, ((entries index).charts.intervals 0).lower =
      (integrationIntervals[index.val]'index.isLt).start := by
    intro index
    exact (congrArg Interval.Bounds.lower (sourceIntervals_original index)).trans
      (congrArg Purelib.Integration.Partition.Interval.start (leafIntervals_original index)).symm
  have terminal : ∀ index, ((entries index).charts.intervals 0).upper =
      (integrationIntervals[index.val]'index.isLt).finish := by
    intro index
    exact (congrArg Interval.Bounds.upper (sourceIntervals_original index)).trans
      (congrArg Purelib.Integration.Partition.Interval.finish (leafIntervals_original index)).symm
  exact root.cover_output_equivalent_ofObservations 1 cover leaves leaves_original
    integrationIntervals integrationIntervals_original
    (fun index => onInterval ((entries index).charts.preparations 0)
      (sourceCurves_original index) (initial index) (terminal index))
    source sourceAdmitted (fun index => (entries index).programs.programs 0)
    (fun index => ((admissions index).admitted 0).congr (fun time _ _ =>
      (onInterval_coefficient ((entries index).charts.preparations 0) (sourceCurves_original index)
        (initial index) (terminal index) 1 time).symm))
    positions positions_original sourceWord sourceWord_original
    (fun index => (entries index).programs.sourceHead) (fun index => (entries index).programs.sourceHead_original)
    whole first whole_original
    (first_original.trans (congrArg RefinementProgram.outputSum sourceWord_original).symm)
    wholeGeometric firstGeometric wholeGeometric_original
    (firstGeometric_original.trans (congrArg RefinementProgram.geometricSum sourceWord_original).symm)

/-- Exact unit endpoint equations preserve the original nominal bounds record. -/
private theorem segment_unit_interval (actual : Interval.Bounds)
    (first : actual.lower = 0) (last : actual.upper = 1) : actual = ⟨0, 1, by decide⟩ := by
  cases actual with
  | mk lower upper ordered =>
      cases first
      cases last
      rfl

section HalfPlaneSegmentClearances

variable {curve : RationalCurve} {interval : Interval.Bounds}
variable (prepared : Prepared curve interval.lower interval.upper) (cell : Turn.Path.HalfPlane prepared.edge interval)
variable (core : HalfPlaneChordCore prepared cell)

/-- Original source geometry supplies genuine whole-chord clearance on the retained physical endpoint segment.

The original strict source certificate derives the positive endpoint-square
minimum and common sign. The retained chord's true affine coordinate laws
then bound its whole cleared norm. The supplied original minimum is stored
unchanged, without a target strict-sign checker or replacement preparation.
-/
def halfPlane_segment_clearance : Clearance.Pair.Basic.Certificate core.chord.edge.realPart core.chord.edge.imagPart
    (⟨0, 1, by decide⟩ : Interval.Bounds) := by
  have bounds := segmentSourceBounds prepared cell core
  refine ⟨core.minimum, bounds.1, ?_⟩
  intro time inside
  rcases core with ⟨⟨first, last, target, chord, pivot, minimum⟩, ⟨_, _, _, targetOriginal, pivotOriginal, _⟩⟩
  dsimp only at targetOriginal pivotOriginal
  cases targetOriginal
  have floor := chord.segment_pivot_squared_floor first last cell.axis pivot pivotOriginal minimum time
    bounds.1.le bounds.2.1 bounds.2.2.1 bounds.2.2.2.le inside.1 inside.2
  rewrite [pivotOriginal] at floor
  cases selected : cell.axis with
  | false =>
      have original : (if cell.axis then chord.edge.imagPart else chord.edge.realPart) = chord.edge.realPart :=
        ite_eq_right (by rewrite [selected]; decide)
      rewrite [original] at floor
      exact (show minimum = minimum + 0 by ring1).trans_le
        (Arithmetic.add_le_add_direct floor (Arithmetic.sq_nonneg_direct (chord.edge.imagPart.eval time)))
  | true =>
      have original : (if cell.axis then chord.edge.imagPart else chord.edge.realPart) = chord.edge.imagPart :=
        ite_eq_left (by rewrite [selected]; rfl)
      rewrite [original] at floor
      exact (show minimum = 0 + minimum by ring1).trans_le
        (Arithmetic.add_le_add_direct (Arithmetic.sq_nonneg_direct (chord.edge.realPart.eval time)) floor)

/-- The genuine endpoint-chord clearance reads the same supplied original endpoint minimum. -/
theorem halfPlane_segment_clearance_bound :
    (halfPlane_segment_clearance prepared cell core).bound = core.minimum :=
  Eq.trans rfl rfl

/-- Independently scan the actual retained endpoint chord from its genuine source half-plane clearance.

The original source certificate and domain derive a true positive whole
chord floor at the supplied cached minimum. The same retained chord and
preparation are scanned once by the adaptive clearance-backed constructor. No
sign-check success, target admission, scan count or source relation is
assumed, and the source comparison is neither replaced nor rescanned.
-/
def halfPlane_segment_comparison : Comparison core.chord.edge 1 := by
  let clearance := halfPlane_segment_clearance prepared cell core
  have proper : core.chord.edge.start < core.chord.edge.stop := by
    rewrite [core.chord.edge_start, core.chord.edge_stop]
    decide
  have original : (⟨core.chord.edge.start, core.chord.edge.stop, proper.le⟩ : Interval.Bounds) = ⟨0, 1, by decide⟩ :=
    segment_unit_interval _ core.chord.edge_start core.chord.edge_stop
  let retained := Eq.ndrec (motive := fun span : Interval.Bounds =>
    Clearance.Pair.Basic.Certificate core.chord.edge.realPart core.chord.edge.imagPart span) clearance original.symm
  exact Comparison.scan core.chord.edge (by decide) proper retained

/-- The derived chord comparison retains the same actual unit parameter endpoints. -/
theorem halfPlane_segment_comparison_interval :
    (halfPlane_segment_comparison prepared cell core).interval = ⟨0, 1, by decide⟩ := by
  have law (actual : Comparison core.chord.edge 1) : actual.interval = ⟨0, 1, by decide⟩ := by
    exact segment_unit_interval actual.interval (actual.start_eq.trans core.chord.edge_start)
      (actual.stop_eq.trans core.chord.edge_stop)
  exact law _

end HalfPlaneSegmentClearances

section PhysicalCoverSources

open Purelib.Integration
open Purelib.Geometry.Rational
open Purelib.Data.List
open Purelib.Data.List.OfFn.Basic
open Purelib.Algebra.FiniteSum.Rational
open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib.Data.Rat.Fraction.Cast.Order (natCast_le_direct)

/-- Genuine supplied affine source caches derive the same nonunit physical cover's operational reassembly.

The original cover supplies its ordered leaves, physical endpoint chain
and closed bounds. Both actual source families keep their original raw
expression, constructor equations and whole-cell bounds; admissions follow
internally from these caches and the original curve domain. The existing
physical-chain operation consumes the supplied normalized interval bank,
original preparations, saved heads and both whole observations. No source
or target factory, new scan or desired output/count equation is needed.
The physical outer endpoints are strictly ordered; stationary and reverse
orientations have distinct original coefficient and reversal operations.
-/
def cover_affineSources_output_equivalent_ofObservations
    {curve : RationalCurve} {parameter : Rational} {first last : Rational} (prepared : Prepared curve first last)
    (interval : Interval.Bounds) (cover : Turn.Path.Cover prepared.edge interval)
    (leaves : List (Turn.Path.Cover.Leaf prepared.edge))
    (physical : Fin leaves.length → Partition.Interval)
    (pieces : (index : Fin leaves.length) → Prepared curve (physical index).start (physical index).finish)
    (partials : VectorData CoordinatePolynomial 2) (raw : RationalPolynomial)
    (sourceLower sourceUpper sourceBound : Rational)
    (source : RefinementProgram.AffineSource raw ⟨first, last⟩ sourceLower sourceUpper sourceBound)
    (lower upper numeratorBound : Fin leaves.length → Rational)
    (actual : (index : Fin leaves.length) → RefinementProgram.AffineSource raw (physical index)
      (lower index) (upper index) (numeratorBound index))
    (reciprocal : Rational) (items : List (Fin leaves.length))
    (normalized : List Partition.Interval) (occurrences : Fin normalized.length → Fin leaves.length)
    (word : List RefinementProgram) (heads : Fin leaves.length → CoherentNamed)
    (before after : CoherentNamed) (beforeGeometric afterGeometric : GeometricApproximation) :
    interval.lower = first → interval.upper = last → first < last →
    leaves = cover.leaves →
    (∀ index, physical index = (leaves[index.val]'index.isLt).interval) →
    partials = prepared.edge.derivatives →
    raw = prepared.turningExpression partials parameter →
    (∀ time, 0 ≤ time → time ≤ 1 → curve.denominatorAt (first + (last - first) * time) ≠ 0) →
    (reciprocalOriginal : reciprocal = (last - first)⁻¹) →
    items = List.ofFn (fun index => index) → items = List.ofFn occurrences →
    (∀ index : Fin normalized.length, normalized[index.val]'index.isLt =
      Partition.Affine.normalize ⟨first, last⟩ reciprocal reciprocalOriginal (physical (occurrences index))) →
    word = items.map (fun index => (actual index).program) →
    (∀ index, heads index = (actual index).program.output) →
    before = source.program.output → after = RefinementProgram.outputSum word →
    beforeGeometric = source.program.geometric → afterGeometric = RefinementProgram.geometricSum word →
    (positive : 0 < parameter) →
    NamedEquivalent before.name after.name := by
  intro initial terminal proper leavesOriginal physicalOriginal partialsOriginal rawOriginal defined
    reciprocalOriginal itemsOriginal inventory normalizedOriginal wordOriginal headsOriginal
    beforeOriginal afterOriginal beforeGeometricOriginal afterGeometricOriginal positive
  have within (index : Fin leaves.length) : (physical index).Within first last := by
    have retained : leaves[index.val]'index.isLt ∈ cover.leaves :=
      Eq.mp (congrArg (fun values => leaves[index.val]'index.isLt ∈ values) leavesOriginal)
        (List.getElem_mem index.isLt)
    have actual := cover.leaves_bounds (leaves[index.val]'index.isLt) retained
    rewrite [initial, terminal] at actual
    rewrite [physicalOriginal index]
    exact ⟨actual.1, (leaves[index.val]'index.isLt).1.valid, actual.2⟩
  have displayed : items.map physical = leaves.map Turn.Path.Cover.Leaf.interval := by
    rewrite [itemsOriginal]
    exact (map_ofFn (function := fun index : Fin leaves.length => index) (transform := physical)).trans
      ((ofFn_congr physicalOriginal).trans (ofFn_map_cast leaves rfl Turn.Path.Cover.Leaf.interval))
  have chain : Partition.Interval.Chain first last (items.map physical) := by
    have original := cover.leaves_chain
    rewrite [initial, terminal, ← leavesOriginal, ← displayed] at original
    exact original
  have sourceAdmitted := prepared.turningExpression_affineSource_admitted_of_domain
    partials partialsOriginal raw rawOriginal sourceLower sourceUpper sourceBound source defined (positive := positive)
  have admitted (index : Fin leaves.length) : (actual index).program.Admits
      ((pieces index).turningCoefficient parameter) := by
    let part := physical index
    have domain (time : Rational) (timeLower : 0 ≤ time) (timeUpper : time ≤ 1) :
        curve.denominatorAt (part.start + (part.finish - part.start) * time) ≠ 0 := by
      have bounds := within index
      have contained := Box.coordinate_between
        ⟨bounds.1, bounds.2.1.trans bounds.2.2⟩ ⟨bounds.1.trans bounds.2.1, bounds.2.2⟩ ⟨timeLower, timeUpper⟩
      have physicalPoint : part.start + (part.finish - part.start) * time =
          part.start + time * (part.finish - part.start) := by ring1
      rewrite [← physicalPoint] at contained
      have normalized := Partition.Affine.coordinate_inside ⟨first, last⟩ reciprocal reciprocalOriginal proper
        (part.start + (part.finish - part.start) * time) contained
      have recovered := Partition.Affine.source_coordinate ⟨first, last⟩ reciprocal reciprocalOriginal
        (Arithmetic.sub_pos_direct proper).ne' (part.start + (part.finish - part.start) * time)
      rewrite [← recovered]
      exact defined _ normalized.1 normalized.2
    have original := (prepared.restrict part.start part.finish).turningExpression_affineSource_admitted_of_domain
      partials partialsOriginal raw
      (rawOriginal.trans (prepared.turningExpression_restrict partials parameter part.start part.finish).symm)
      (lower index) (upper index) (numeratorBound index) (actual index) domain (positive := positive)
    exact original.congr (fun time _ _ => (prepared.restrict part.start part.finish).turningCoefficient_congr
      (pieces index) rfl rfl rfl parameter time)
  exact prepared.interval_chain_output_equivalent_ofObservations parameter reciprocal
    physical pieces source.program (fun index => (actual index).program) items normalized occurrences
    word heads before after beforeGeometric afterGeometric
    reciprocalOriginal proper sourceAdmitted admitted chain (fun index _ => within index)
    inventory normalizedOriginal wordOriginal headsOriginal beforeOriginal afterOriginal
    beforeGeometricOriginal afterGeometricOriginal

/-- Genuine reversed original cover occurrences derive descending whole-source reassembly.

The retained cover is the actual forward owner of the original descending
edge's reversal. Its cached leaves supply decreasing physical endpoints
in the exact reversed occurrence order. Both source families retain their
actual rational tables, bounds and programs; the same curve domain derives
all admissions. Signed normalization and the original reverse-chain laws
feed the shared supplied-observation comparator without another scanner,
source factory, head fold or desired source/count relation.
-/
def descending_cover_affineSources_output_equivalent_ofObservations
    {curve : RationalCurve} {parameter : Rational} {first last : Rational} (prepared : Prepared curve first last)
    (interval : Interval.Bounds) (cover : Turn.Path.Cover prepared.edge.reverse interval)
    (leaves : List (Turn.Path.Cover.Leaf prepared.edge.reverse))
    (physical : Fin leaves.length → Partition.Interval)
    (pieces : (index : Fin leaves.length) → Prepared curve (physical index).start (physical index).finish)
    (partials : VectorData CoordinatePolynomial 2) (raw : RationalPolynomial)
    (sourceLower sourceUpper sourceBound : Rational)
    (source : RefinementProgram.AffineSource raw ⟨first, last⟩ sourceLower sourceUpper sourceBound)
    (lower upper numeratorBound : Fin leaves.length → Rational)
    (actual : (index : Fin leaves.length) → RefinementProgram.AffineSource raw (physical index)
      (lower index) (upper index) (numeratorBound index))
    (reciprocal : Rational) (items : List (Fin leaves.length))
    (normalized : List Partition.Interval) (occurrences : Fin normalized.length → Fin leaves.length)
    (word : List RefinementProgram) (heads : Fin leaves.length → CoherentNamed)
    (before after : CoherentNamed) (beforeGeometric afterGeometric : GeometricApproximation) :
    interval.lower = last → interval.upper = first → last < first →
    leaves = cover.leaves →
    (∀ index, physical index =
      (⟨(leaves[index.val]'index.isLt).interval.finish,
        (leaves[index.val]'index.isLt).interval.start⟩ : Partition.Interval)) →
    partials = prepared.edge.derivatives →
    raw = prepared.turningExpression partials parameter →
    (∀ time, 0 ≤ time → time ≤ 1 → curve.denominatorAt (first + (last - first) * time) ≠ 0) →
    (reciprocalOriginal : reciprocal = (last - first)⁻¹) →
    items = (List.ofFn (fun index => index)).reverse → items = List.ofFn occurrences →
    (∀ index : Fin normalized.length, normalized[index.val]'index.isLt =
      Partition.Affine.normalize ⟨first, last⟩ reciprocal reciprocalOriginal (physical (occurrences index))) →
    word = items.map (fun index => (actual index).program) →
    (∀ index, heads index = (actual index).program.output) →
    before = source.program.output → after = RefinementProgram.outputSum word →
    beforeGeometric = source.program.geometric → afterGeometric = RefinementProgram.geometricSum word →
    (positive : 0 < parameter) →
    NamedEquivalent before.name after.name := by
  intro initial terminal proper leavesOriginal physicalOriginal partialsOriginal rawOriginal defined
    reciprocalOriginal itemsOriginal inventory normalizedOriginal wordOriginal headsOriginal
    beforeOriginal afterOriginal beforeGeometricOriginal afterGeometricOriginal positive
  have within (index : Fin leaves.length) :
      (⟨(physical index).finish, (physical index).start⟩ : Partition.Interval).Within last first := by
    have retained : leaves[index.val]'index.isLt ∈ cover.leaves :=
      Eq.mp (congrArg (fun values => leaves[index.val]'index.isLt ∈ values) leavesOriginal)
        (List.getElem_mem index.isLt)
    have actual := cover.leaves_bounds (leaves[index.val]'index.isLt) retained
    rewrite [initial, terminal] at actual
    rewrite [physicalOriginal index]
    exact ⟨actual.1, (leaves[index.val]'index.isLt).1.valid, actual.2⟩
  let swap (part : Partition.Interval) : Partition.Interval := ⟨part.finish, part.start⟩
  have forwardDisplayed : (List.ofFn (fun index : Fin leaves.length => index)).map physical =
      leaves.map (fun leaf => swap leaf.interval) := by
    exact (map_ofFn (function := fun index : Fin leaves.length => index) (transform := physical)).trans
      ((ofFn_congr physicalOriginal).trans (ofFn_map_cast leaves rfl (fun leaf => swap leaf.interval)))
  have displayed : items.map physical = (leaves.map Turn.Path.Cover.Leaf.interval).reverse.map swap := by
    rewrite [itemsOriginal, Reverse.map_reverse, forwardDisplayed, Reverse.map_reverse]
    exact congrArg List.reverse (Map.map_map swap Turn.Path.Cover.Leaf.interval leaves).symm
  have chain : Partition.Interval.Chain first last (items.map physical) := by
    have original := cover.leaves_chain.reverse
    rewrite [initial, terminal, ← leavesOriginal, ← displayed] at original
    exact original
  let forwardReciprocal := -reciprocal
  have forwardOriginal : forwardReciprocal = (first - last)⁻¹ := by
    change -reciprocal = (first - last)⁻¹
    have actual : (first - last)⁻¹ = -(last - first)⁻¹ :=
      (congrArg (fun value : Rational => value⁻¹)
        (show first - last = -(last - first) by ring1)).trans
          (Purelib.Data.Rat.Fraction.Field.inv_neg_direct _)
    exact (congrArg Neg.neg reciprocalOriginal).trans actual.symm
  have spanNonzero : last - first ≠ 0 := by
    intro zero
    have opposite : first - last = -(last - first) := by ring1
    rewrite [zero] at opposite
    exact (Arithmetic.sub_pos_direct proper).ne' (opposite.trans (by decide))
  have sourceAdmitted := prepared.turningExpression_affineSource_admitted_of_domain
    partials partialsOriginal raw rawOriginal sourceLower sourceUpper sourceBound source defined (positive := positive)
  have admitted (index : Fin leaves.length) : (actual index).program.Admits
      ((pieces index).turningCoefficient parameter) := by
    let part := physical index
    have domain (time : Rational) (timeLower : 0 ≤ time) (timeUpper : time ≤ 1) :
        curve.denominatorAt (part.start + (part.finish - part.start) * time) ≠ 0 := by
      have bounds := within index
      have contained := Box.coordinate_between
        ⟨bounds.1.trans bounds.2.1, bounds.2.2⟩ ⟨bounds.1, bounds.2.1.trans bounds.2.2⟩ ⟨timeLower, timeUpper⟩
      have physicalPoint : part.start + (part.finish - part.start) * time =
          part.start + time * (part.finish - part.start) := by ring1
      rewrite [← physicalPoint] at contained
      have normalized := Partition.Affine.coordinate_inside_reverse ⟨last, first⟩
        forwardReciprocal forwardOriginal reciprocal reciprocalOriginal proper
        (part.start + (part.finish - part.start) * time) contained
      have recovered := Partition.Affine.source_coordinate ⟨first, last⟩ reciprocal reciprocalOriginal
        spanNonzero (part.start + (part.finish - part.start) * time)
      rewrite [← recovered]
      exact defined _ normalized.1 normalized.2
    have original := (prepared.restrict part.start part.finish).turningExpression_affineSource_admitted_of_domain
      partials partialsOriginal raw
      (rawOriginal.trans (prepared.turningExpression_restrict partials parameter part.start part.finish).symm)
      (lower index) (upper index) (numeratorBound index) (actual index) domain (positive := positive)
    exact original.congr (fun time _ _ => (prepared.restrict part.start part.finish).turningCoefficient_congr
      (pieces index) rfl rfl rfl parameter time)
  exact prepared.descending_interval_chain_output_equivalent_ofObservations
    parameter reciprocal reciprocalOriginal proper
    physical pieces source.program sourceAdmitted (fun index => (actual index).program) admitted items chain
    (fun index _ => within index) normalized occurrences inventory normalizedOriginal
    word wordOriginal heads headsOriginal before after beforeOriginal afterOriginal
    beforeGeometric afterGeometric beforeGeometricOriginal afterGeometricOriginal

/-- The same original finite source allowances retain their common geometric decay. -/
private theorem stationary_budgets {Item : Type} (items : List Item)
    (programs : Item → RefinementProgram) (stage : Nat) :
    Squares.coordinateSum
      (items.map (fun item => quarterRadius
        (4 * (programs item).errorScale) stage)) =
      quarterRadius
        (Squares.coordinateSum
          (items.map (fun item => 4 * (programs item).errorScale))) stage := by
  induction items with
  | nil =>
      change (0 : Rational) = quarterRadius 0 stage
      rewrite [quarterRadius_eq_mul_pow, Purelib.Data.Rat.Fraction.Field.zero_mul_direct]
      rfl
  | cons item tail retained =>
      change quarterRadius (4 * (programs item).errorScale) stage +
        Squares.coordinateSum
          (tail.map (fun item => quarterRadius
            (4 * (programs item).errorScale) stage)) = _
      rewrite [retained]
      change _ = quarterRadius
        (4 * (programs item).errorScale + Squares.coordinateSum
          (tail.map (fun item => 4 * (programs item).errorScale))) stage
      rewrite [quarterRadius_eq_mul_pow,
        quarterRadius_eq_mul_pow,
        quarterRadius_eq_mul_pow]
      generalize (1 / 4 : Rational) ^ stage = decay
      ring1

/-- Constant-zero admission bounds the actual ordered sample sum by its retained source allowances. -/
private theorem stationary_sum_sample_le {Item : Type} (items : List Item)
    (programs : Item → RefinementProgram)
    (admitted : ∀ item, (programs item).Admits (fun _ => (0 : Canonical))) (stage : Nat) :
    Norm.Basic.normSq (Norm.Sum.Basic.gaussianSum
      (items.map (fun item => ((programs item).model stage).integralSample))) ≤
      quarterRadius
        ((items.length : Rational) * Squares.coordinateSum
          (items.map (fun item => 4 * (programs item).errorScale))) stage := by
  have bound := Norm.Sum.Bounds.normSum_map_le items
    (fun item => ((programs item).model stage).integralSample)
    (fun item => quarterRadius (4 * (programs item).errorScale) stage)
    (by
      intro item _
      have actual := (admitted item).constant_sample_le 0 stage
      rewrite [Data.Gaussian.Basic.sub_zero] at actual
      exact actual)
  have actual := Norm.Sum.Basic.normSq_gaussianSum_le
    (items.map (fun item => ((programs item).model stage).integralSample))
  rewrite [← Norm.Basic.normSq_eq_canonical, Data.List.Map.length_map] at actual
  apply (actual.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct bound
    (natCast_le_direct (Nat.zero_le _)))).trans_eq
  rewrite [stationary_budgets,
    quarterRadius_eq_mul_pow,
    quarterRadius_eq_mul_pow]
  generalize (1 / 4 : Rational) ^ stage = decay
  ring1

/-- Genuine zero-span cover sources compare their same saved whole and ordered leaf observations.

Every original leaf lies in the retained singleton physical interval, so
its actual two endpoints equal the same original endpoint. Whole-cell
source bounds and the original curve domain derive all admissions; finite
constant-coefficient FTC pays the saved samples directly. Neither a zero
program nor a unit normalization of the collapsed interval is constructed.
-/
def stationary_cover_affineSources_output_equivalent_ofObservations
    {curve : RationalCurve} {parameter : Rational} {endpoint : Rational} (prepared : Prepared curve endpoint endpoint)
    (interval : Interval.Bounds) (cover : Turn.Path.Cover prepared.edge interval)
    (leaves : List (Turn.Path.Cover.Leaf prepared.edge))
    (physical : Fin leaves.length → Partition.Interval)
    (pieces : (index : Fin leaves.length) → Prepared curve (physical index).start (physical index).finish)
    (partials : VectorData CoordinatePolynomial 2) (raw : RationalPolynomial)
    (sourceLower sourceUpper sourceBound : Rational)
    (source : RefinementProgram.AffineSource raw ⟨endpoint, endpoint⟩ sourceLower sourceUpper sourceBound)
    (lower upper numeratorBound : Fin leaves.length → Rational)
    (sources : (index : Fin leaves.length) → RefinementProgram.AffineSource raw
      (physical index) (lower index) (upper index) (numeratorBound index))
    (items : List (Fin leaves.length)) (word : List RefinementProgram)
    (heads : Fin leaves.length → CoherentNamed) (before after : CoherentNamed)
    (beforeGeometric afterGeometric : GeometricApproximation) :
    interval.lower = endpoint → interval.upper = endpoint →
    leaves = cover.leaves →
    (∀ index, physical index = (leaves[index.val]'index.isLt).interval) →
    partials = prepared.edge.derivatives →
    raw = prepared.turningExpression partials parameter →
    curve.denominatorAt endpoint ≠ 0 →
    items = List.ofFn (fun index => index) →
    word = items.map (fun index => (sources index).program) →
    (∀ index, heads index = (sources index).program.output) →
    before = source.program.output → after = RefinementProgram.outputSum word →
    beforeGeometric = source.program.geometric → afterGeometric = RefinementProgram.geometricSum word →
    (positive : 0 < parameter) →
    NamedEquivalent before.name after.name := by
  intro initial terminal leavesOriginal physicalOriginal partialsOriginal rawOriginal defined
    itemsOriginal wordOriginal headsOriginal beforeOriginal afterOriginal
    beforeGeometricOriginal afterGeometricOriginal positive
  have endpoints (index : Fin leaves.length) :
      (physical index).start = endpoint ∧ (physical index).finish = endpoint := by
    have retained : leaves[index.val]'index.isLt ∈ cover.leaves :=
      Eq.mp (congrArg (fun values => leaves[index.val]'index.isLt ∈ values) leavesOriginal)
        (List.getElem_mem index.isLt)
    have bounds := cover.leaves_bounds (leaves[index.val]'index.isLt) retained
    rewrite [initial, terminal] at bounds
    have ordered := (leaves[index.val]'index.isLt).1.valid
    rewrite [physicalOriginal index]
    exact ⟨Basic.le_antisymm _ _ (ordered.trans bounds.2) bounds.1,
      Basic.le_antisymm _ _ bounds.2 (bounds.1.trans ordered)⟩
  have sourceAdmitted := prepared.turningExpression_affineSource_admitted_of_domain
    partials partialsOriginal raw rawOriginal sourceLower sourceUpper sourceBound source (by
      intro time _ _
      rewrite [show endpoint + (endpoint - endpoint) * time = endpoint by ring1]
      exact defined) (positive := positive)
  have sourceZero : source.program.Admits (fun _ => (0 : Canonical)) :=
    sourceAdmitted.congr (fun time _ _ => prepared.turningCoefficient_zero_span parameter time)
  have admitted (index : Fin leaves.length) : (sources index).program.Admits (fun _ => (0 : Canonical)) := by
    let part := physical index
    have domain (time : Rational) (_ : 0 ≤ time) (_ : time ≤ 1) :
        curve.denominatorAt (part.start + (part.finish - part.start) * time) ≠ 0 := by
      change curve.denominatorAt ((physical index).start +
        ((physical index).finish - (physical index).start) * time) ≠ 0
      rewrite [(endpoints index).1, (endpoints index).2,
        show endpoint + (endpoint - endpoint) * time = endpoint by ring1]
      exact defined
    have actual := (prepared.restrict part.start part.finish).turningExpression_affineSource_admitted_of_domain
      partials partialsOriginal raw
      (rawOriginal.trans (prepared.turningExpression_restrict partials parameter part.start part.finish).symm)
      (lower index) (upper index) (numeratorBound index) (sources index) domain (positive := positive)
    apply actual.congr
    intro time _ _
    exact ((prepared.restrict part.start part.finish).turningCoefficient_congr (pieces index) rfl
      rfl rfl parameter time).trans (((pieces index).turningCoefficient_congr prepared rfl
        (endpoints index).1 (endpoints index).2 parameter time).trans
          (prepared.turningCoefficient_zero_span parameter time))
  have count : items.length = leaves.length := by
    rewrite [itemsOriginal, Data.List.OfFn.Basic.length_ofFn]
    rfl
  let scale := 2 * (4 * source.program.errorScale + (leaves.length : Rational) *
    Squares.coordinateSum (items.map (fun item => 4 * (sources item).program.errorScale)))
  have nonnegative : 0 ≤ scale := Arithmetic.mul_nonneg_direct (by decide)
    (Arithmetic.add_le_add_direct (Arithmetic.mul_nonneg_direct (by decide) source.program.errorScale_nonneg)
      (Arithmetic.mul_nonneg_direct (natCast_le_direct (Nat.zero_le _))
        (Squares.coordinateSum_map_nonnegative _ _ (fun item _ =>
          Arithmetic.mul_nonneg_direct (by decide) (sources item).program.errorScale_nonneg))))
  have samples (stage : Nat) : Norm.Basic.normSq
      (beforeGeometric.sample stage - afterGeometric.sample stage) ≤
        quarterRadius scale stage := by
    rewrite [beforeGeometricOriginal, afterGeometricOriginal, wordOriginal,
      RefinementProgram.geometricSum_sample_eq_gaussianSum, Data.List.Map.map_map]
    have first := sourceZero.constant_sample_le 0 stage
    rewrite [Data.Gaussian.Basic.sub_zero] at first
    have last := stationary_sum_sample_le items (fun item => (sources item).program) admitted stage
    rewrite [count] at last
    have actual := Norm.Bounds.normSq_sub_le_via (source.program.model stage).integralSample 0
      (Norm.Sum.Basic.gaussianSum (items.map (fun item => ((sources item).program.model stage).integralSample)))
    rewrite [Data.Gaussian.Basic.sub_zero, Data.Gaussian.Basic.zero_sub, Norm.Basic.normSq_neg] at actual
    apply (actual.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Arithmetic.add_le_add_direct first last) (by decide))).trans_eq
    change _ = quarterRadius
      (2 * (4 * source.program.errorScale + (leaves.length : Rational) *
        Squares.coordinateSum
          (items.map (fun item => 4 * (sources item).program.errorScale)))) stage
    rewrite [quarterRadius_eq_mul_pow,
      quarterRadius_eq_mul_pow,
      quarterRadius_eq_mul_pow]
    generalize (1 / 4 : Rational) ^ stage = decay
    ring1
  let first := Program.Comparison.output_equivalent_geometric_ofObservations source.program
    before beforeGeometric beforeOriginal beforeGeometricOriginal
  let last := RefinementProgram.outputSum_equivalent_geometricSum_ofObservations
    (fun index => (sources index).program) heads headsOriginal items after afterGeometric
    (afterOriginal.trans (congrArg RefinementProgram.outputSum wordOriginal))
    (afterGeometricOriginal.trans (congrArg RefinementProgram.geometricSum wordOriginal))
  let middle := Program.Comparison.geometricNamed_equivalent_of_samples_close
    beforeGeometric afterGeometric scale nonnegative samples
  exact first.trans (middle.trans last.symm)

end PhysicalCoverSources

/-- A genuine nonzero real pivot reads the same original curve's parameter-valued slope coefficient.

Both original derivative banks and the supplied coordinate tables remain
operands. Actual positive quadratic parameter and the retained denominator
domain derive the eta identity without a pointwise differentiation premise.
-/
theorem quadratic_coordinate_turning_ratio {curve : RationalCurve} {start stop parameter : Rational}
    (positive : 0 < parameter) (prepared : Prepared curve start stop)
    (partials : VectorData CoordinatePolynomial 2) (partials_original : partials = prepared.edge.derivatives)
    (pivot transverse pivotDerivative transverseDerivative : CoordinatePolynomial)
    (pivot_original : pivot = prepared.edge.realPart) (transverse_original : transverse = prepared.edge.imagPart)
    (pivotDerivative_original : pivotDerivative = Dense.Derivative.derivative pivot)
    (transverseDerivative_original : transverseDerivative = Dense.Derivative.derivative transverse)
    (time : Rational) (defined : curve.denominatorAt time ≠ 0) (nonzero : pivot.eval time ≠ 0) :
    Turn.Differential.eta (prepared.position parameter time) (prepared.tangent parameter time) =
      ((pivot.eval time * transverseDerivative.eval time - transverse.eval time * pivotDerivative.eval time) /
        pivot.eval time ^ 2) / (1 + parameter * (transverse.eval time / pivot.eval time) ^ 2) := by
  have positionNonzero : prepared.position parameter time ≠ 0 := by
    intro zero
    have reading := congrArg Pair.re (prepared.value_eq parameter time defined)
    change prepared.edge.realPart.eval time =
      (curve.denominatorAt time).normSq * (prepared.position parameter time).re at reading
    rewrite [zero] at reading
    change prepared.edge.realPart.eval time = (curve.denominatorAt time).normSq * 0 at reading
    apply nonzero
    rewrite [pivot_original, reading, Data.Rat.Fraction.Field.mul_zero_direct]
    rfl
  have physical := prepared.edge_turning_parameter positive partials partials_original time defined positionNonzero
  apply physical.symm.trans
  dsimp only [Turn.Path.turning]
  rewrite [PolynomialEdge.tangent_readback prepared.edge partials partials_original,
    pivotDerivative_original, transverseDerivative_original, pivot_original, transverse_original]
  exact Turn.Differential.coordinate_ratio positive
    (⟨prepared.edge.realPart.eval time, prepared.edge.imagPart.eval time⟩ : Pair Rational parameter)
    ⟨(Dense.Derivative.derivative prepared.edge.realPart).eval time,
      (Dense.Derivative.derivative prepared.edge.imagPart).eval time⟩ (pivot_original ▸ nonzero)

/-- The original real-pivot normalization pulls back the actual quadratic slope kernel.

The retained interval, quotient differential, polynomial derivative tables
and normalization reciprocal determine the full coefficient chain. The
actual real pivot is nonzero at the true affine-time point.
-/
theorem quadratic_coordinate_normalized_coefficient {curve : RationalCurve} {interval : Interval.Bounds}
    {parameter : Rational} (positive : 0 < parameter)
    (prepared : Prepared curve interval.lower interval.upper)
    (partials : VectorData CoordinatePolynomial 2) (partials_original : partials = prepared.edge.derivatives)
    (pivot transverse pivotDerivative transverseDerivative : CoordinatePolynomial)
    (pivot_original : pivot = prepared.edge.realPart) (transverse_original : transverse = prepared.edge.imagPart)
    (pivotDerivative_original : pivotDerivative = Dense.Derivative.derivative pivot)
    (transverseDerivative_original : transverseDerivative = Dense.Derivative.derivative transverse)
    (radius factor time : Rational) (radiusPositive : 0 < radius)
    (factor_original : factor = 1 / (2 * radius))
    (defined : curve.denominatorAt (interval.lower + (interval.upper - interval.lower) * time) ≠ 0)
    (nonzero : pivot.eval (interval.lower + (interval.upper - interval.lower) * time) ≠ 0) :
    prepared.turningCoefficient parameter time =
      (⟨2 * radius / (1 + parameter * (-radius + 2 * radius *
        Quotient.normalize transverse pivot interval radius factor time) ^ 2), 0⟩ : Canonical) *
        ⟨Quotient.normalizeTangent transverse pivot transverseDerivative pivotDerivative interval factor time, 0⟩ := by
  have physical := prepared.quadratic_coordinate_turning_ratio positive partials partials_original
    pivot transverse pivotDerivative transverseDerivative pivot_original transverse_original
    pivotDerivative_original transverseDerivative_original _ defined nonzero
  have normalized := Quotient.normalize_quadratic_kernel transverse pivot transverseDerivative pivotDerivative
    interval parameter radius factor time radiusPositive factor_original
  dsimp only [turningCoefficient]
  rewrite [physical]
  apply Data.Gaussian.Basic.ext
  · change (interval.upper - interval.lower) * _ = _ * _ - 0 * 0
    exact normalized.trans (by ring1)
  · change 0 = _ * 0 + 0 * _
    ring1

/-- Genuine original coefficient jets identify the quadratic kernel on each normalized real-pivot chart. -/
private theorem quadratic_normalized_chain (parameter : Rational) (positive : 0 < parameter)
    (curves : Fin 2 → RationalCurve) (intervals : Fin 2 → Interval.Bounds)
    (preparations : ∀ index, Prepared (curves index) (intervals index).lower (intervals index).upper)
    (partials : Fin 2 → VectorData CoordinatePolynomial 2)
    (partials_original : ∀ index, partials index = (preparations index).edge.derivatives)
    (pivots transverses pivotDerivatives transverseDerivatives : Fin 2 → CoordinatePolynomial)
    (pivots_original : ∀ index, pivots index = (preparations index).edge.realPart)
    (transverses_original : ∀ index, transverses index = (preparations index).edge.imagPart)
    (pivotDerivatives_original : ∀ index, pivotDerivatives index = Dense.Derivative.derivative (pivots index))
    (transverseDerivatives_original : ∀ index,
      transverseDerivatives index = Dense.Derivative.derivative (transverses index))
    (radius factor : Rational) (radiusPositive : 0 < radius) (factor_original : factor = 1 / (2 * radius))
    (defined : ∀ index time, (intervals index).Contains time → (curves index).denominatorAt time ≠ 0)
    (pivotNonzero : ∀ index time, (intervals index).Contains time → (pivots index).eval time ≠ 0)
    (index : Fin 2) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
      (preparations index).turningCoefficient parameter time =
        (⟨2 * radius / (1 + parameter * (-radius + 2 * radius *
          Quotient.normalize (transverses index) (pivots index) (intervals index) radius factor time) ^ 2),
          0⟩ : Canonical) *
          ⟨Quotient.normalizeTangent (transverses index) (pivots index)
          (transverseDerivatives index) (pivotDerivatives index) (intervals index) factor time, 0⟩ := by
  have actualInside : (intervals index).Contains
      ((intervals index).lower + ((intervals index).upper - (intervals index).lower) * time) := by
    have actual := Geometry.Rational.Box.coordinate_between
      (lower := (intervals index).lower) (upper := (intervals index).upper)
      (first := (intervals index).lower) (last := (intervals index).upper)
      ⟨Basic.le_refl _, (intervals index).valid⟩
      ⟨(intervals index).valid, Basic.le_refl _⟩ ⟨lower, upper⟩
    rewrite [show (intervals index).lower + time * ((intervals index).upper - (intervals index).lower) =
      (intervals index).lower + ((intervals index).upper - (intervals index).lower) * time by ring1] at actual
    exact actual
  exact Prepared.quadratic_coordinate_normalized_coefficient (curve := curves index) (interval := intervals index)
    positive (preparations index) (partials index) (partials_original index)
    (pivots index) (transverses index) (pivotDerivatives index) (transverseDerivatives index)
    (pivots_original index) (transverses_original index)
    (pivotDerivatives_original index) (transverseDerivatives_original index)
    radius factor time radiusPositive factor_original (defined index _ actualInside) (pivotNonzero index _ actualInside)

/-- Actual curve containment in a closed quadrant gives the SAME cleared polynomial containment.

The original nonzero quotient denominator has a positive squared norm.
Its actual cached clearing identity and the original quadrant scaling law
transport containment without replacing the curve or its comparison.
-/
theorem quadrant_value {curve : RationalCurve} {start stop : Rational}
    (prepared : Prepared curve start stop) (entry : Quadrant) (time : Rational)
    (defined : curve.denominatorAt time ≠ 0)
    (contains : Quadrant.Contains entry (⟨(curve.point time).re, (curve.point time).im⟩ : Point Rational)) :
    Quadrant.Contains entry (⟨prepared.edge.realPart.eval time, prepared.edge.imagPart.eval time⟩ :
      Point Rational) := by
  have original := congrArg (fun value : Pair Rational 1 => (⟨value.re, value.im⟩ : Point Rational))
    (prepared.value_eq 1 time defined)
  change (⟨prepared.edge.realPart.eval time, prepared.edge.imagPart.eval time⟩ : Point Rational) =
    Point.Vector.scale (curve.denominatorAt time).normSq
      ⟨(curve.point time).re, (curve.point time).im⟩ at original
  rewrite [original]
  exact Quadrant.contains_scale entry _ contains _ (prepared.scale_positive time defined).le

/-- The retained source denominator clearing preserves its actual imaginary-coordinate sign. -/
private theorem imaginary_sign {curve : RationalCurve} {start stop : Rational}
    (prepared : Prepared curve start stop) (time : Rational) (defined : curve.denominatorAt time ≠ 0) :
    Sign.ofCoordinate (prepared.edge.imagPart.eval time) = Sign.ofCoordinate (curve.point time).im := by
  have original := congrArg Pair.im (prepared.value_eq 1 time defined)
  change prepared.edge.imagPart.eval time =
    (curve.denominatorAt time).normSq * (curve.point time).im at original
  exact (congrArg Sign.ofCoordinate original).trans
    (Purelib.Data.Rat.Sign.Typed.Compatibility.ofCoordinate_mul_pos_left _ _
      (prepared.scale_positive time defined))

/-- Actual source-quadrant containment reads the SAME original covered subinterval's signed cut increment. -/
theorem quadrant_prefix_difference {curve : RationalCurve} {start stop parameter : Rational}
    (prepared : Prepared curve start stop) (comparison : Comparison prepared.edge parameter)
    (entry : Quadrant) (first last : Rational)
    (firstInside : comparison.interval.Contains first) (lastInside : comparison.interval.Contains last)
    (ordered : first ≤ last)
    (defined : ∀ time, first ≤ time → time ≤ last → curve.denominatorAt time ≠ 0)
    (contains : ∀ time, first ≤ time → time ≤ last →
      Quadrant.Contains entry (⟨(curve.point time).re, (curve.point time).im⟩ : Point Rational)) :
    comparison.traversal.cover.prefixCount last - comparison.traversal.cover.prefixCount first =
      if entry.val = 3 then
        Purelib.Data.Sign.Pair.Cut.lowerIndicator (Sign.ofCoordinate (curve.point first).im) -
          Purelib.Data.Sign.Pair.Cut.lowerIndicator (Sign.ofCoordinate (curve.point last).im) else 0 := by
  have actual := comparison.quadrant_prefix_difference entry first last firstInside lastInside ordered
    (fun time lower upper => prepared.quadrant_value entry time (defined time lower upper)
      (contains time lower upper))
  rewrite [prepared.imaginary_sign first (defined first (Basic.le_refl _) ordered),
    prepared.imaginary_sign last (defined last ordered (Basic.le_refl _))] at actual
  exact actual

/-- The independent scan of an actual source contained in a closed quadrant has its derived endpoint cut count.

The original comparison retains the positive parameter, cover, endpoint
normalizations, raw winding and zero exclusion. The supplied domain and
whole-curve quadrant geometry derive its integer through the same finite
prefix branch; no proposed crossing count or source reading is an input.
-/
theorem quadrant_crossings {curve : RationalCurve} {start stop parameter : Rational}
    (prepared : Prepared curve start stop) (comparison : Comparison prepared.edge parameter) (entry : Quadrant)
    (defined : ∀ time, comparison.interval.Contains time → curve.denominatorAt time ≠ 0)
    (contains : ∀ time, comparison.interval.Contains time →
      Quadrant.Contains entry (⟨(curve.point time).re, (curve.point time).im⟩ : Point Rational)) :
    comparison.traversal.crossings = if entry.val = 3 then
      Purelib.Data.Sign.Pair.Cut.lowerIndicator (Sign.ofCoordinate (curve.point start).im) -
        Purelib.Data.Sign.Pair.Cut.lowerIndicator (Sign.ofCoordinate (curve.point stop).im) else 0 := by
  have actual := prepared.quadrant_prefix_difference comparison entry
    comparison.interval.lower comparison.interval.upper
    ⟨Basic.le_refl _, comparison.interval.valid⟩ ⟨comparison.interval.valid, Basic.le_refl _⟩
    comparison.interval.valid
    (fun time lower upper => defined time ⟨lower, upper⟩) (fun time lower upper => contains time ⟨lower, upper⟩)
  rewrite [comparison.traversal.cover.prefix_lower, comparison.traversal.cover.prefix_upper] at actual
  have subtract (value : Int) : value - 0 = value := by cases value <;> rfl
  rewrite [subtract, comparison.start_eq, comparison.stop_eq, prepared.edge_start, prepared.edge_stop] at actual
  exact comparison.traversal.crossings_eq.trans actual

open Purelib.Data.Rat.Fraction.Order.Field (inv_pos_direct)
open Purelib.Data.Rat.Fraction.Field (inv_mul_cancel)

open Purelib.Polynomial.Dense.Basic (DensePolynomial)

/-- The original imaginary-pivot chart has the weighted quadratic slope and its actual formal derivative.

The retained transverse polynomial is the supplied scalar multiple
`(-1 / D) * realPart`, so the slope is `-realPart / (D * imagPart)`.
Multiplication by the original fixed nonzero quadratic pair preserves eta;
no curve, scanner or derivative bank is replaced or recomputed.
-/
theorem quadratic_imaginary_turning_ratio {curve : RationalCurve} {start stop parameter : Rational}
    (positive : 0 < parameter) (prepared : Prepared curve start stop)
    (partials : VectorData CoordinatePolynomial 2) (partials_original : partials = prepared.edge.derivatives)
    (pivot transverse pivotDerivative transverseDerivative : CoordinatePolynomial)
    (pivot_original : pivot = prepared.edge.imagPart)
    (transverse_original : transverse = DensePolynomial.scale (-1 / parameter) prepared.edge.realPart)
    (pivotDerivative_original : pivotDerivative = Dense.Derivative.derivative pivot)
    (transverseDerivative_original : transverseDerivative = Dense.Derivative.derivative transverse)
    (time : Rational) (defined : curve.denominatorAt time ≠ 0) (nonzero : pivot.eval time ≠ 0) :
    Turn.Differential.eta (prepared.position parameter time) (prepared.tangent parameter time) =
      ((pivot.eval time * transverseDerivative.eval time - transverse.eval time * pivotDerivative.eval time) /
        pivot.eval time ^ 2) / (1 + parameter * (transverse.eval time / pivot.eval time) ^ 2) := by
  have positionNonzero : prepared.position parameter time ≠ 0 := by
    intro zero
    have reading := congrArg Pair.im (prepared.value_eq parameter time defined)
    change prepared.edge.imagPart.eval time =
      (curve.denominatorAt time).normSq * (prepared.position parameter time).im at reading
    rewrite [zero] at reading
    change prepared.edge.imagPart.eval time = (curve.denominatorAt time).normSq * 0 at reading
    apply nonzero
    rewrite [pivot_original, reading, Data.Rat.Fraction.Field.mul_zero_direct]
    rfl
  have physical := prepared.edge_turning_parameter positive partials partials_original time defined positionNonzero
  apply physical.symm.trans
  dsimp only [Turn.Path.turning]
  rewrite [PolynomialEdge.tangent_readback prepared.edge partials partials_original,
    pivotDerivative_original, transverseDerivative_original, pivot_original, transverse_original,
    Dense.Derivative.eval_derivative_scale, DensePolynomial.eval_scale]
  let factor : Rational := -1 / parameter
  have cancellation : factor * parameter = -1 :=
    Data.Rat.Fraction.Field.div_mul_cancel_of_ne (-1) parameter positive.ne'
  have factorNonzero : factor ≠ 0 := by
    intro zero
    have impossible := cancellation
    rewrite [zero, Data.Rat.Fraction.Field.zero_mul_direct] at impossible
    exact (by decide : (0 : Rational) ≠ -1) impossible
  have coordinates (real imaginary : Rational) :
      (⟨0, factor⟩ : Pair Rational parameter) * ⟨real, imaginary⟩ = ⟨imaginary, factor * real⟩ := by
    apply Pair.ext
    · change 0 * real - parameter * factor * imaginary = imaginary
      calc
        _ = -(factor * parameter) * imaginary := by ring1
        _ = imaginary := by rewrite [cancellation]; ring1
    · change 0 * imaginary + factor * real = factor * real
      ring1
  have axisNonzero : (⟨0, factor⟩ : Pair Rational parameter) ≠ 0 := by
    intro zero
    exact factorNonzero (congrArg Pair.im zero)
  have edgeNonzero : (⟨prepared.edge.realPart.eval time, prepared.edge.imagPart.eval time⟩ :
      Pair Rational parameter) ≠ 0 := by
    intro zero
    apply nonzero
    rewrite [pivot_original]
    exact congrArg Pair.im zero
  have invariant := Turn.Differential.multiply positive (⟨0, factor⟩ : Pair Rational parameter)
    ⟨prepared.edge.realPart.eval time, prepared.edge.imagPart.eval time⟩
    ⟨(Dense.Derivative.derivative prepared.edge.realPart).eval time,
      (Dense.Derivative.derivative prepared.edge.imagPart).eval time⟩ axisNonzero edgeNonzero
  rewrite [coordinates, coordinates] at invariant
  have ratio := Turn.Differential.coordinate_ratio positive
    (⟨prepared.edge.imagPart.eval time, factor * prepared.edge.realPart.eval time⟩ : Pair Rational parameter)
    ⟨(Dense.Derivative.derivative prepared.edge.imagPart).eval time,
      factor * (Dense.Derivative.derivative prepared.edge.realPart).eval time⟩ (pivot_original ▸ nonzero)
  exact invariant.symm.trans ratio

/-- The actual imaginary-pivot coefficient pulls back the same positive-parameter slope kernel.

The supplied weighted transverse polynomial and its original derivative
feed the existing quotient normalization. Both original quotient tangent
and affine-time width remain in the coefficient identity.
-/
theorem quadratic_imaginary_normalized_coefficient {curve : RationalCurve} {interval : Interval.Bounds}
    {parameter : Rational} (positive : 0 < parameter)
    (prepared : Prepared curve interval.lower interval.upper)
    (partials : VectorData CoordinatePolynomial 2) (partials_original : partials = prepared.edge.derivatives)
    (pivot transverse pivotDerivative transverseDerivative : CoordinatePolynomial)
    (pivot_original : pivot = prepared.edge.imagPart)
    (transverse_original : transverse = DensePolynomial.scale (-1 / parameter) prepared.edge.realPart)
    (pivotDerivative_original : pivotDerivative = Dense.Derivative.derivative pivot)
    (transverseDerivative_original : transverseDerivative = Dense.Derivative.derivative transverse)
    (radius factor time : Rational) (radiusPositive : 0 < radius)
    (factor_original : factor = 1 / (2 * radius))
    (defined : curve.denominatorAt (interval.lower + (interval.upper - interval.lower) * time) ≠ 0)
    (nonzero : pivot.eval (interval.lower + (interval.upper - interval.lower) * time) ≠ 0) :
    prepared.turningCoefficient parameter time =
      (⟨2 * radius / (1 + parameter * (-radius + 2 * radius *
        Quotient.normalize transverse pivot interval radius factor time) ^ 2), 0⟩ : Canonical) *
        ⟨Quotient.normalizeTangent transverse pivot transverseDerivative pivotDerivative interval factor time, 0⟩ := by
  have physical := prepared.quadratic_imaginary_turning_ratio positive partials partials_original
    pivot transverse pivotDerivative transverseDerivative pivot_original transverse_original
    pivotDerivative_original transverseDerivative_original _ defined nonzero
  have normalized := Quotient.normalize_quadratic_kernel transverse pivot transverseDerivative pivotDerivative
    interval parameter radius factor time radiusPositive factor_original
  dsimp only [turningCoefficient]
  rewrite [physical]
  apply Data.Gaussian.Basic.ext
  · change (interval.upper - interval.lower) * _ = _ * _ - 0 * 0
    exact normalized.trans (by ring1)
  · change 0 = _ * 0 + 0 * _
    ring1

/-- Actual equal endpoints preserve the weighted imaginary slopes on both original preparations. -/
private theorem quadratic_imaginary_normalized_endpoints (parameter : Rational)
    (curves : Fin 2 → RationalCurve) (intervals : Fin 2 → Interval.Bounds)
    (preparations : ∀ index, Prepared (curves index) (intervals index).lower (intervals index).upper)
    (pivots transverses : Fin 2 → CoordinatePolynomial)
    (pivots_original : ∀ index, pivots index = (preparations index).edge.imagPart)
    (transverses_original : ∀ index,
      transverses index = DensePolynomial.scale (-1 / parameter) (preparations index).edge.realPart)
    (radius factor : Rational)
    (defined : ∀ index time, (intervals index).Contains time → (curves index).denominatorAt time ≠ 0)
    (initial : (preparations 0).position parameter (intervals 0).lower =
      (preparations 1).position parameter (intervals 1).lower)
    (terminal : (preparations 0).position parameter (intervals 0).upper =
      (preparations 1).position parameter (intervals 1).upper) :
    Quotient.normalize (transverses 0) (pivots 0) (intervals 0) radius factor 0 =
      Quotient.normalize (transverses 1) (pivots 1) (intervals 1) radius factor 0 ∧
    Quotient.normalize (transverses 0) (pivots 0) (intervals 0) radius factor 1 =
      Quotient.normalize (transverses 1) (pivots 1) (intervals 1) radius factor 1 := by
  have ratio (firstTime lastTime : Rational)
      (firstInside : (intervals 0).Contains firstTime) (lastInside : (intervals 1).Contains lastTime)
      (same : (preparations 0).position parameter firstTime = (preparations 1).position parameter lastTime) :
      (transverses 0).eval firstTime / (pivots 0).eval firstTime =
        (transverses 1).eval lastTime / (pivots 1).eval lastTime := by
    have sameOne : (preparations 0).position 1 firstTime = (preparations 1).position 1 lastTime :=
      Pair.ext (congrArg (fun value : Pair Rational parameter => value.re) same)
        (congrArg (fun value : Pair Rational parameter => value.im) same)
    have original := (preparations 0).coordinate_ratio_eq_of_position_eq (preparations 1)
      true firstTime lastTime (defined 0 firstTime firstInside) (defined 1 lastTime lastInside) sameOne
    simp only [-eq_self, -iff_self, ite_eq_left (by decide : (true : Bool) = true)] at original
    rewrite [transverses_original 0, pivots_original 0, transverses_original 1, pivots_original 1,
      DensePolynomial.eval_scale, DensePolynomial.eval_scale]
    calc
      _ = (1 / parameter) * (-((preparations 0).edge.realPart.eval firstTime) /
          (preparations 0).edge.imagPart.eval firstTime) := by
        simp only [Data.Rat.Fraction.Field.div_eq_mul_inv_direct]; ring1
      _ = (1 / parameter) * (-((preparations 1).edge.realPart.eval lastTime) /
          (preparations 1).edge.imagPart.eval lastTime) :=
        congrArg (fun value => (1 / parameter) * value) original
      _ = _ := by simp only [Data.Rat.Fraction.Field.div_eq_mul_inv_direct]; ring1
  constructor
  · have original := ratio _ _ ⟨Basic.le_refl _, (intervals 0).valid⟩
      ⟨Basic.le_refl _, (intervals 1).valid⟩ initial
    rewrite [Quotient.normalize_eq, Quotient.normalize_eq,
      show (intervals 0).lower + ((intervals 0).upper - (intervals 0).lower) * 0 = (intervals 0).lower by ring1,
      show (intervals 1).lower + ((intervals 1).upper - (intervals 1).lower) * 0 = (intervals 1).lower by ring1,
      original]
    rfl
  · have original := ratio _ _ ⟨(intervals 0).valid, Basic.le_refl _⟩
      ⟨(intervals 1).valid, Basic.le_refl _⟩ terminal
    rewrite [Quotient.normalize_eq, Quotient.normalize_eq,
      show (intervals 0).lower + ((intervals 0).upper - (intervals 0).lower) * 1 = (intervals 0).upper by ring1,
      show (intervals 1).lower + ((intervals 1).upper - (intervals 1).lower) * 1 = (intervals 1).upper by ring1,
      original]
    rfl

/-- Genuine original coefficient jets identify the quadratic kernel on each normalized imaginary-pivot chart. -/
private theorem quadratic_imaginary_normalized_chain (parameter : Rational) (positive : 0 < parameter)
    (curves : Fin 2 → RationalCurve) (intervals : Fin 2 → Interval.Bounds)
    (preparations : ∀ index, Prepared (curves index) (intervals index).lower (intervals index).upper)
    (partials : Fin 2 → VectorData CoordinatePolynomial 2)
    (partials_original : ∀ index, partials index = (preparations index).edge.derivatives)
    (pivots transverses pivotDerivatives transverseDerivatives : Fin 2 → CoordinatePolynomial)
    (pivots_original : ∀ index, pivots index = (preparations index).edge.imagPart)
    (transverses_original : ∀ index,
      transverses index = DensePolynomial.scale (-1 / parameter) (preparations index).edge.realPart)
    (pivotDerivatives_original : ∀ index, pivotDerivatives index = Dense.Derivative.derivative (pivots index))
    (transverseDerivatives_original : ∀ index,
      transverseDerivatives index = Dense.Derivative.derivative (transverses index))
    (radius factor : Rational) (radiusPositive : 0 < radius) (factor_original : factor = 1 / (2 * radius))
    (defined : ∀ index time, (intervals index).Contains time → (curves index).denominatorAt time ≠ 0)
    (pivotNonzero : ∀ index time, (intervals index).Contains time → (pivots index).eval time ≠ 0)
    (index : Fin 2) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
      (preparations index).turningCoefficient parameter time =
        (⟨2 * radius / (1 + parameter * (-radius + 2 * radius *
          Quotient.normalize (transverses index) (pivots index) (intervals index) radius factor time) ^ 2),
          0⟩ : Canonical) *
          ⟨Quotient.normalizeTangent (transverses index) (pivots index)
          (transverseDerivatives index) (pivotDerivatives index) (intervals index) factor time, 0⟩ := by
  have actualInside : (intervals index).Contains
      ((intervals index).lower + ((intervals index).upper - (intervals index).lower) * time) := by
    have actual := Geometry.Rational.Box.coordinate_between
      (lower := (intervals index).lower) (upper := (intervals index).upper)
      (first := (intervals index).lower) (last := (intervals index).upper)
      ⟨Basic.le_refl _, (intervals index).valid⟩
      ⟨(intervals index).valid, Basic.le_refl _⟩ ⟨lower, upper⟩
    rewrite [show (intervals index).lower + time * ((intervals index).upper - (intervals index).lower) =
      (intervals index).lower + ((intervals index).upper - (intervals index).lower) * time by ring1] at actual
    exact actual
  exact Prepared.quadratic_imaginary_normalized_coefficient (curve := curves index) (interval := intervals index)
    positive (preparations index) (partials index) (partials_original index)
    (pivots index) (transverses index) (pivotDerivatives index) (transverseDerivatives index)
    (pivots_original index) (transverses_original index)
    (pivotDerivatives_original index) (transverseDerivatives_original index)
    radius factor time radiusPositive factor_original (defined index _ actualInside) (pivotNonzero index _ actualInside)

/-- Actual quotient-chart endpoints and jets compare the two supplied complete observations.

The same common source admits the normalized kernel. The two genuine maps
share their actual endpoints and retain their finite derivative, displacement
and remainder payments. The two supplied observation controllers remain
the exact outer factors of the resulting paid comparison.
-/
private def quadratic_chart_observed (parameter : Rational)
    (curves : Fin 2 → RationalCurve) (intervals : Fin 2 → Interval.Bounds)
    (preparations : ∀ index, Prepared (curves index) (intervals index).lower (intervals index).upper)
    (pivots transverses pivotDerivatives transverseDerivatives : Fin 2 → CoordinatePolynomial)
    (radius factor : Rational) (radiusPositive : 0 < radius) (factor_original : factor = 1 / (2 * radius))
    (ranges : ∀ index time, (intervals index).Contains time →
      -radius ≤ (transverses index).eval time / (pivots index).eval time ∧
        (transverses index).eval time / (pivots index).eval time ≤ radius)
    (endpoints :
      Quotient.normalize (transverses 0) (pivots 0) (intervals 0) radius factor 0 =
        Quotient.normalize (transverses 1) (pivots 1) (intervals 1) radius factor 0 ∧
      Quotient.normalize (transverses 0) (pivots 0) (intervals 0) radius factor 1 =
        Quotient.normalize (transverses 1) (pivots 1) (intervals 1) radius factor 1)
    (chain : ∀ index time, 0 ≤ time → time ≤ 1 →
      (preparations index).turningCoefficient parameter time =
        (⟨2 * radius / (1 + parameter * (-radius + 2 * radius *
          Quotient.normalize (transverses index) (pivots index) (intervals index) radius factor time) ^ 2),
          0⟩ : Canonical) *
          ⟨Quotient.normalizeTangent (transverses index) (pivots index)
            (transverseDerivatives index) (pivotDerivatives index) (intervals index) factor time, 0⟩)
    (programs : Fin 2 → RefinementProgram)
    (admitted : ∀ index, (programs index).Admits ((preparations index).turningCoefficient parameter))
    (common : RefinementProgram)
    (commonAdmitted : common.Admits (fun time =>
      (⟨2 * radius / (1 + parameter * (-radius + 2 * radius * time) ^ 2), 0⟩ : Canonical)))
    (tangentBounds displacementBounds remainderBounds : Fin 2 → Rational)
    (tangentNonnegative : ∀ index, 0 ≤ tangentBounds index)
    (remainderNonnegative : ∀ index, 0 ≤ remainderBounds index)
    (tangent_le : ∀ index time, 0 ≤ time → time ≤ 1 →
      Quotient.normalizeTangent (transverses index) (pivots index)
        (transverseDerivatives index) (pivotDerivatives index) (intervals index) factor time ^ 2 ≤ tangentBounds index)
    (displacement : ∀ index x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      (Quotient.normalize (transverses index) (pivots index) (intervals index) radius factor x -
        Quotient.normalize (transverses index) (pivots index) (intervals index) radius factor y) ^ 2 ≤
          displacementBounds index * (x - y) ^ 2)
    (remainder : ∀ index x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      (Quotient.normalize (transverses index) (pivots index) (intervals index) radius factor x -
        Quotient.normalize (transverses index) (pivots index) (intervals index) radius factor y -
          Quotient.normalizeTangent (transverses index) (pivots index)
            (transverseDerivatives index) (pivotDerivatives index) (intervals index) factor y * (x - y)) ^ 2 ≤
              remainderBounds index * (x - y) ^ 4)
    (firstObservation : (programs 0).Observation) (secondObservation : (programs 1).Observation) :
    NamedEquivalent firstObservation.output.name secondObservation.output.name := by
  let maps : Fin 2 → Rational → Rational := fun index =>
    Quotient.normalize (transverses index) (pivots index) (intervals index) radius factor
  let tangents : Fin 2 → Rational → Rational := fun index =>
    Quotient.normalizeTangent (transverses index) (pivots index)
    (transverseDerivatives index) (pivotDerivatives index) (intervals index) factor
  have inside (index : Fin 2) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
      0 ≤ maps index time ∧ maps index time ≤ 1 :=
    Quotient.normalize_inside (transverses index) (pivots index) (intervals index) radius factor
      radiusPositive factor_original (ranges index) time lower upper
  exact RefinementProgram.Admits.reparameterization_pair_output_equivalent_ofObservationCaches
    (common := common)
    (first := fun time => (⟨2 * radius / (1 + parameter * (-radius + 2 * radius * time) ^ 2), 0⟩ : Canonical))
    programs (fun index => (preparations index).turningCoefficient parameter) admitted maps tangents
    endpoints.1 endpoints.2 inside tangentBounds displacementBounds remainderBounds
    tangentNonnegative remainderNonnegative
    tangent_le displacement remainder chain commonAdmitted
    firstObservation secondObservation

/-- Retained real- or imaginary-pivot quotient bounds derive a comparison of two original observations.

The selected axis (`imaginary = false` for `imag/real`, `imaginary = true` for
`(-real/parameter)/imag`) supplies the endpoint and turning-chain proofs while
sharing the same Horner/Taylor cache payments and observation controller adoption.
-/
private def quadratic_axis_output_equivalent_ofObservationCaches
    (imaginary : Bool)
    (parameter : Rational) (positive : 0 < parameter)
    (curves : Fin 2 → RationalCurve) (intervals : Fin 2 → Interval.Bounds)
    (preparations : ∀ index, Prepared (curves index) (intervals index).lower (intervals index).upper)
    (partials : Fin 2 → VectorData CoordinatePolynomial 2)
    (partials_original : ∀ index, partials index = (preparations index).edge.derivatives)
    (pivots transverses pivotDerivatives transverseDerivatives : Fin 2 → CoordinatePolynomial)
    (pivots_original : ∀ index, pivots index =
      if imaginary then (preparations index).edge.imagPart else (preparations index).edge.realPart)
    (transverses_original : ∀ index, transverses index =
      if imaginary then DensePolynomial.scale (-1 / parameter) (preparations index).edge.realPart
      else (preparations index).edge.imagPart)
    (pivotDerivatives_original : ∀ index, pivotDerivatives index = Dense.Derivative.derivative (pivots index))
    (transverseDerivatives_original : ∀ index,
      transverseDerivatives index = Dense.Derivative.derivative (transverses index))
    (radius factor : Rational) (radiusPositive : 0 < radius) (factor_original : factor = 1 / (2 * radius))
    (defined : ∀ index time, (intervals index).Contains time → (curves index).denominatorAt time ≠ 0)
    (ranges : ∀ index time, (intervals index).Contains time →
      -radius ≤ (transverses index).eval time / (pivots index).eval time ∧
        (transverses index).eval time / (pivots index).eval time ≤ radius)
    (initial : (preparations 0).position parameter (intervals 0).lower =
      (preparations 1).position parameter (intervals 1).lower)
    (terminal : (preparations 0).position parameter (intervals 0).upper =
      (preparations 1).position parameter (intervals 1).upper)
    (numeratorBounds denominatorBounds numeratorDerivativeBounds denominatorDerivativeBounds : Fin 2 → Bounds.Horner)
    (numeratorBounds_original : ∀ index,
      numeratorBounds index = Lipschitz.denseHornerSqBounds (transverses index) (intervals index))
    (denominatorBounds_original : ∀ index,
      denominatorBounds index = Lipschitz.denseHornerSqBounds (pivots index) (intervals index))
    (numeratorDerivativeBounds_original : ∀ index,
      numeratorDerivativeBounds index = Lipschitz.denseHornerSqBounds (transverseDerivatives index) (intervals index))
    (denominatorDerivativeBounds_original : ∀ index,
      denominatorDerivativeBounds index = Lipschitz.denseHornerSqBounds (pivotDerivatives index) (intervals index))
    (numeratorTaylor denominatorTaylor floors : Fin 2 → Rational)
    (numeratorTaylor_original : ∀ index,
      numeratorTaylor index = Taylor.taylorRemainderBound (transverses index) (intervals index))
    (denominatorTaylor_original : ∀ index,
      denominatorTaylor index = Taylor.taylorRemainderBound (pivots index) (intervals index))
    (floorPositive : ∀ index, 0 < floors index)
    (floor_le : ∀ index time, (intervals index).Contains time → floors index ≤ (pivots index).eval time ^ 2)
    (tangentBounds displacementBounds remainderBounds : Fin 2 → Rational)
    (tangentBounds_original : ∀ index, tangentBounds index = max
      (factor ^ 2 * ((intervals index).upper - (intervals index).lower) ^ 2 *
        Quotient.tangentBound (numeratorBounds index) (denominatorBounds index)
          (numeratorDerivativeBounds index) (denominatorDerivativeBounds index) (floors index)) 0)
    (displacementBounds_original : ∀ index, displacementBounds index =
      factor ^ 2 * Quotient.differenceBound (numeratorBounds index) (denominatorBounds index) (floors index) *
        ((intervals index).upper - (intervals index).lower) ^ 2)
    (remainderBounds_original : ∀ index, remainderBounds index = max
      (factor ^ 2 * Quotient.remainderBound (numeratorBounds index) (denominatorBounds index)
        (numeratorDerivativeBounds index) (denominatorDerivativeBounds index)
        (numeratorTaylor index) (denominatorTaylor index) (floors index) *
          ((intervals index).upper - (intervals index).lower) ^ 4) 0)
    (programs : Fin 2 → RefinementProgram)
    (admitted : ∀ index, (programs index).Admits ((preparations index).turningCoefficient parameter))
    (common : RefinementProgram)
    (commonAdmitted : common.Admits (fun time =>
      (⟨2 * radius / (1 + parameter * (-radius + 2 * radius * time) ^ 2), 0⟩ : Canonical)))
    (firstObservation : (programs 0).Observation) (secondObservation : (programs 1).Observation) :
    NamedEquivalent firstObservation.output.name secondObservation.output.name := by
  have nonzero (index : Fin 2) (time : Rational) (inside : (intervals index).Contains time) :
      (pivots index).eval time ≠ 0 := by
    intro zero
    have bounded := floor_le index time inside
    rewrite [zero, show (0 : Rational) ^ 2 = 0 by decide] at bounded
    have impossible := (floorPositive index).trans_le bounded
    exact impossible.2 impossible.1
  have endpoints :
      Quotient.normalize (transverses 0) (pivots 0) (intervals 0) radius factor 0 =
          Quotient.normalize (transverses 1) (pivots 1) (intervals 1) radius factor 0 ∧
        Quotient.normalize (transverses 0) (pivots 0) (intervals 0) radius factor 1 =
          Quotient.normalize (transverses 1) (pivots 1) (intervals 1) radius factor 1 := by
    cases imaginary with
    | false =>
        have initialOne : (preparations 0).position 1 (intervals 0).lower =
            (preparations 1).position 1 (intervals 1).lower :=
          Pair.ext (congrArg (fun value : Pair Rational parameter => value.re) initial)
            (congrArg (fun value : Pair Rational parameter => value.im) initial)
        have terminalOne : (preparations 0).position 1 (intervals 0).upper =
            (preparations 1).position 1 (intervals 1).upper :=
          Pair.ext (congrArg (fun value : Pair Rational parameter => value.re) terminal)
            (congrArg (fun value : Pair Rational parameter => value.im) terminal)
        exact normalized_endpoints
          ⟨⟨curves, intervals, preparations, false, partials, partials_original⟩,
            ⟨⟨pivots, transverses, pivotDerivatives, transverseDerivatives⟩,
              ⟨pivots_original, transverses_original, pivotDerivatives_original, transverseDerivatives_original⟩⟩,
            ⟨radius, factor, radiusPositive, factor_original, defined, ranges, initialOne, terminalOne⟩⟩
    | true =>
        exact quadratic_imaginary_normalized_endpoints parameter curves intervals preparations
          pivots transverses pivots_original transverses_original radius factor defined initial terminal
  have chain : ∀ index time, 0 ≤ time → time ≤ 1 →
      (preparations index).turningCoefficient parameter time =
        (⟨2 * radius / (1 + parameter * (-radius + 2 * radius *
            Quotient.normalize (transverses index) (pivots index) (intervals index) radius factor time) ^ 2),
          0⟩ : Canonical) *
          (⟨Quotient.normalizeTangent (transverses index) (pivots index)
            (transverseDerivatives index) (pivotDerivatives index) (intervals index) factor time, 0⟩ : Canonical) := by
    cases imaginary with
    | false =>
        exact quadratic_normalized_chain parameter positive curves intervals preparations partials partials_original
          pivots transverses pivotDerivatives transverseDerivatives pivots_original transverses_original
          pivotDerivatives_original transverseDerivatives_original radius factor radiusPositive factor_original
          defined nonzero
    | true =>
        exact quadratic_imaginary_normalized_chain parameter positive curves intervals preparations
          partials partials_original
          pivots transverses pivotDerivatives transverseDerivatives pivots_original transverses_original
          pivotDerivatives_original transverseDerivatives_original radius factor radiusPositive factor_original
          defined nonzero
  apply quadratic_chart_observed
    (firstObservation := firstObservation) (secondObservation := secondObservation) (parameter := parameter)
    (curves := curves) (intervals := intervals) (preparations := preparations)
    (pivots := pivots) (transverses := transverses)
    (pivotDerivatives := pivotDerivatives) (transverseDerivatives := transverseDerivatives)
    (radius := radius) (factor := factor) radiusPositive factor_original ranges endpoints chain
    programs admitted common commonAdmitted tangentBounds displacementBounds remainderBounds
  · intro index
    rewrite [tangentBounds_original index]
    exact Basic.le_max_right _ _
  · intro index
    rewrite [remainderBounds_original index]
    exact Basic.le_max_right _ _
  · intro index time lower upper
    have actual := Quotient.normalizeTangent_sq_le _ _ _ _ _
      (transverseDerivatives_original index) (pivotDerivatives_original index)
      (numeratorBounds index) (denominatorBounds index)
      (numeratorDerivativeBounds index) (denominatorDerivativeBounds index)
      (numeratorBounds_original index) (denominatorBounds_original index)
      (numeratorDerivativeBounds_original index) (denominatorDerivativeBounds_original index)
      (floors index) (floorPositive index) (floor_le index) factor time lower upper
    rewrite [tangentBounds_original index]
    exact actual.trans (Basic.le_max_left _ _)
  · intro index x y xLower xUpper yLower yUpper
    rewrite [displacementBounds_original index]
    exact Quotient.normalize_sub_sq_le _ _ _ (numeratorBounds index) (denominatorBounds index)
      (numeratorBounds_original index) (denominatorBounds_original index)
      (floors index) (floorPositive index) (floor_le index) radius factor x y xLower xUpper yLower yUpper
  · intro index x y xLower xUpper yLower yUpper
    have actual := Quotient.normalize_remainder_sq_le _ _ _ _ _
      (transverseDerivatives_original index) (pivotDerivatives_original index)
      (numeratorBounds index) (denominatorBounds index)
      (numeratorDerivativeBounds index) (denominatorDerivativeBounds index)
      (numeratorBounds_original index) (denominatorBounds_original index)
      (numeratorDerivativeBounds_original index) (denominatorDerivativeBounds_original index)
      (numeratorTaylor index) (denominatorTaylor index)
      (numeratorTaylor_original index) (denominatorTaylor_original index)
      (floors index) (floorPositive index) (floor_le index) radius factor x y xLower xUpper yLower yUpper
    rewrite [remainderBounds_original index]
    exact actual.trans (Arithmetic.mul_le_mul_of_nonneg_right_direct (Basic.le_max_left _ _)
      ((Arithmetic.sq_nonneg_direct ((x - y) ^ 2)).trans_eq (by ring1)))

/-- A weighted imaginary or real slope remains between its genuine same-sign chord endpoint readings.

The original affine coordinate laws and positive product of endpoint pivot
coordinates preserve the closed range throughout the unit interval. The
imaginary choice uses the exact weighted transverse table -real/parameter;
no zero exclusion or endpoint equation is substituted for that whole law.
-/
theorem quadratic_segment_ratio_inside (parameter : Rational) (first last : Canonical)
    (prepared : Prepared (Line.segment first last) 0 1) (imaginary : Bool)
    (pivot transverse : CoordinatePolynomial)
    (pivotOriginal : pivot = if imaginary then prepared.edge.imagPart else prepared.edge.realPart)
    (transverseOriginal : transverse =
      if imaginary then DensePolynomial.scale (-1 / parameter) prepared.edge.realPart else prepared.edge.imagPart)
    (lowerBound upperBound time : Rational)
    (firstInside : lowerBound ≤ (if imaginary then (-1 / parameter) * first.re else first.im) /
        (if imaginary then first.im else first.re) ∧
      (if imaginary then (-1 / parameter) * first.re else first.im) /
        (if imaginary then first.im else first.re) ≤ upperBound)
    (lastInside : lowerBound ≤ (if imaginary then (-1 / parameter) * last.re else last.im) /
        (if imaginary then last.im else last.re) ∧
      (if imaginary then (-1 / parameter) * last.re else last.im) /
        (if imaginary then last.im else last.re) ≤ upperBound)
    (sameSign : 0 < (if imaginary then first.im else first.re) * (if imaginary then last.im else last.re))
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    lowerBound ≤ transverse.eval time / pivot.eval time ∧
      transverse.eval time / pivot.eval time ≤ upperBound := by
  have original := Geometry.Rational.Box.coordinate_ratio_between firstInside lastInside sameSign ⟨lower, upper⟩
  rewrite [pivotOriginal, transverseOriginal]
  cases imaginary with
  | false =>
      simp only [-eq_self, -iff_self, ite_eq_right (by decide : (false : Bool) ≠ true)] at original ⊢
      rewrite [Line.segment_edge_real, Line.segment_edge_imaginary]
      exact original
  | true =>
      simp only [-eq_self, -iff_self, ite_eq_left (by decide : (true : Bool) = true),
        DensePolynomial.eval_scale] at original ⊢
      rewrite [Line.segment_edge_real, Line.segment_edge_imaginary]
      rewrite [show (-1 / parameter) * (first.re + time * (last.re - first.re)) =
        (-1 / parameter) * first.re + time * ((-1 / parameter) * last.re - (-1 / parameter) * first.re) by ring1]
      exact original

/-- Transfer a certified source slope range to the same original endpoint chord.

The source range concerns the actual transverse and pivot tables. The
same strict pivot certificate gives common signs and the original curve
denominator clearing identifies the endpoints, so the chord shares the
range throughout its own unit interval.
-/
theorem quadratic_segment_ratio_range_ofSource {curve : RationalCurve} {interval : Interval.Bounds}
    (prepared : Prepared curve interval.lower interval.upper) (cell : Turn.Path.HalfPlane prepared.edge interval)
    (parameter : Rational) (imaginary : Bool) (axisOriginal : cell.axis = imaginary)
    (pivot transverse : CoordinatePolynomial)
    (pivotOriginal : pivot = if imaginary then prepared.edge.imagPart else prepared.edge.realPart)
    (transverseOriginal : transverse =
      if imaginary then DensePolynomial.scale (-1 / parameter) prepared.edge.realPart else prepared.edge.imagPart)
    (radius : Rational) (radiusPositive : 0 < radius)
    (sourceRange : ∀ time, interval.Contains time →
      -radius ≤ transverse.eval time / pivot.eval time ∧ transverse.eval time / pivot.eval time ≤ radius)
    (first last : Canonical) (firstOriginal : first = curve.point interval.lower)
    (lastOriginal : last = curve.point interval.upper)
    (defined : ∀ time, interval.Contains time → curve.denominatorAt time ≠ 0)
    (chord : Prepared (Line.segment first last) 0 1) (chordPivot chordTransverse : CoordinatePolynomial)
    (chordPivotOriginal : chordPivot = if imaginary then chord.edge.imagPart else chord.edge.realPart)
    (chordTransverseOriginal : chordTransverse =
      if imaginary then DensePolynomial.scale (-1 / parameter) chord.edge.realPart else chord.edge.imagPart) :
    0 < radius ∧
    (∀ time, interval.Contains time →
      -radius ≤ transverse.eval time / pivot.eval time ∧ transverse.eval time / pivot.eval time ≤ radius) ∧
    (∀ time, 0 ≤ time → time ≤ 1 →
      -radius ≤ chordTransverse.eval time / chordPivot.eval time ∧
        chordTransverse.eval time / chordPivot.eval time ≤ radius) := by
  have ratio (point : Canonical) (time : Rational) (inside : interval.Contains time)
      (original : point = curve.point time) :
      transverse.eval time / pivot.eval time =
        (if imaginary then (-1 / parameter) * point.re else point.im) /
          (if imaginary then point.im else point.re) := by
    rewrite [pivotOriginal, transverseOriginal]
    cases imaginary with
    | false =>
        simp only [-eq_self, -iff_self, ite_eq_right (by decide : (false : Bool) ≠ true)]
        rewrite [prepared.edge_imaginary_div_real time (defined time inside)]
        change (curve.point time).im / (curve.point time).re = point.im / point.re
        rewrite [← original]
        rfl
    | true =>
        simp only [-eq_self, -iff_self, ite_eq_left (by decide : (true : Bool) = true), DensePolynomial.eval_scale]
        have unweighted := prepared.edge_neg_real_div_imaginary time (defined time inside)
        change -prepared.edge.realPart.eval time / prepared.edge.imagPart.eval time =
          -(curve.point time).re / (curve.point time).im at unweighted
        rewrite [← original] at unweighted
        calc
          _ = (1 / parameter) * (-prepared.edge.realPart.eval time / prepared.edge.imagPart.eval time) := by
            simp only [Data.Rat.Fraction.Field.div_eq_mul_inv_direct]
            ring1
          _ = (1 / parameter) * (-point.re / point.im) := congrArg (fun value => (1 / parameter) * value) unweighted
          _ = _ := by simp only [Data.Rat.Fraction.Field.div_eq_mul_inv_direct]; ring1
  have firstInside : interval.Contains interval.lower := ⟨Basic.le_refl _, interval.valid⟩
  have lastInside : interval.Contains interval.upper := ⟨interval.valid, Basic.le_refl _⟩
  have firstRange := sourceRange interval.lower firstInside
  have lastRange := sourceRange interval.upper lastInside
  rewrite [ratio first interval.lower firstInside firstOriginal] at firstRange
  rewrite [ratio last interval.upper lastInside lastOriginal] at lastRange
  have selectedPivot : cell.pivot = if imaginary then prepared.edge.imagPart else prepared.edge.realPart :=
    cell.pivot_axis.trans (congrArg (fun axis : Bool =>
      if axis then prepared.edge.imagPart else prepared.edge.realPart) axisOriginal)
  have sameSign := prepared.coordinate_position_product_pos imaginary cell.pivot selectedPivot cell.pivotCertificate
    firstInside lastInside (defined interval.lower firstInside) (defined interval.upper lastInside)
  change 0 < (if imaginary then (curve.point interval.lower).im else (curve.point interval.lower).re) *
    (if imaginary then (curve.point interval.upper).im else (curve.point interval.upper).re) at sameSign
  rewrite [← firstOriginal, ← lastOriginal] at sameSign
  refine ⟨radiusPositive, sourceRange, ?_⟩
  intro time lower upper
  exact quadratic_segment_ratio_inside parameter first last chord imaginary chordPivot chordTransverse
    chordPivotOriginal chordTransverseOriginal (-radius) radius time firstRange lastRange sameSign lower upper

/-- The original squared Horner budget bounds the selected source slope by a positive symmetric radius. -/
private theorem quadratic_source_ratio_range {curve : RationalCurve} {interval : Interval.Bounds}
    (prepared : Prepared curve interval.lower interval.upper) (cell : Turn.Path.HalfPlane prepared.edge interval)
    (pivot transverse : CoordinatePolynomial) (pivotMatches : cell.pivot = pivot)
    (bounds : Bounds.Horner) (boundsOriginal : bounds = Lipschitz.denseHornerSqBounds transverse interval)
    (floor : Rational) (floorOriginal : floor = cell.pivotCertificate.squaredFloor)
    (radius : Rational) (radiusOriginal : radius = bounds.value / floor + 1) :
    0 < radius ∧ (∀ time, interval.Contains time →
      -radius ≤ transverse.eval time / pivot.eval time ∧ transverse.eval time / pivot.eval time ≤ radius) := by
  have sourcePivot := pivotMatches
  have floorPositive : 0 < floor := floorOriginal.symm ▸ cell.pivotCertificate.squaredFloor_pos
  have numeratorNonnegative : 0 ≤ bounds.value := by
    rewrite [boundsOriginal]
    exact (Lipschitz.denseHornerSqBounds_nonneg transverse interval).1
  have radiusPositive : 0 < radius := by
    rewrite [radiusOriginal]
    have nonnegative := Field.div_nonneg_direct numeratorNonnegative floorPositive.le
    have shifted := Arithmetic.add_lt_add_right_direct (by decide : (0 : Rational) < 1) (bounds.value / floor)
    exact nonnegative.trans_lt ((show bounds.value / floor = 0 + bounds.value / floor by ring1).trans_lt
      (shifted.trans_eq (by ring1)))
  have sourceRange (time : Rational) (inside : interval.Contains time) :
      -radius ≤ transverse.eval time / pivot.eval time ∧ transverse.eval time / pivot.eval time ≤ radius := by
    have numerator : transverse.eval time ^ 2 ≤ bounds.value := by
      rewrite [boundsOriginal]
      exact Lipschitz.eval_sq_le transverse interval inside
    have squared := cell.pivotCertificate.ratio_sq_le inside numerator
    rewrite [← floorOriginal] at squared
    rewrite [sourcePivot] at squared
    let budget := bounds.value / floor
    have nonnegative : 0 ≤ budget := Field.div_nonneg_direct numeratorNonnegative floorPositive.le
    have larger : budget ≤ (budget + 1) ^ 2 := by
      apply Arithmetic.le_of_sub_nonneg_direct
      have positive := Arithmetic.add_le_add_direct (Arithmetic.sq_nonneg_direct budget)
        (Arithmetic.add_le_add_direct nonnegative (by decide : (0 : Rational) ≤ 1))
      exact (show (0 : Rational) = 0 + (0 + 0) by ring1).trans_le (positive.trans_eq (by ring1))
    have bounded : (transverse.eval time / pivot.eval time) ^ 2 ≤ radius ^ 2 := by
      rewrite [radiusOriginal]
      exact squared.trans larger
    exact ⟨Arithmetic.neg_le_of_sq_le_sq_direct radiusPositive.le bounded,
      Arithmetic.le_of_sq_le_sq_direct radiusPositive.le bounded⟩
  exact ⟨radiusPositive, sourceRange⟩

/-- The original strict pivot and actual weighted transverse cache supply a genuine symmetric source/chord range.

The numerator may be the retained real-pivot imaginary table or the exact
weighted imaginary-pivot table -real/parameter. The original source pivot
certificate and actual Horner budget derive a finite positive radius.
Actual denominator clearing transfers its endpoint readings to the same
physical chord, whose same-sign interpolation preserves the entire range.
-/
theorem quadratic_segment_ratio_range {curve : RationalCurve} {interval : Interval.Bounds}
    (prepared : Prepared curve interval.lower interval.upper) (cell : Turn.Path.HalfPlane prepared.edge interval)
    (parameter : Rational) (imaginary : Bool) (axisOriginal : cell.axis = imaginary)
    (pivot transverse : CoordinatePolynomial)
    (pivotOriginal : pivot = if imaginary then prepared.edge.imagPart else prepared.edge.realPart)
    (transverseOriginal : transverse =
      if imaginary then DensePolynomial.scale (-1 / parameter) prepared.edge.realPart else prepared.edge.imagPart)
    (bounds : Bounds.Horner) (boundsOriginal : bounds = Lipschitz.denseHornerSqBounds transverse interval)
    (floor : Rational) (floorOriginal : floor = cell.pivotCertificate.squaredFloor)
    (radius : Rational) (radiusOriginal : radius = bounds.value / floor + 1)
    (first last : Canonical) (firstOriginal : first = curve.point interval.lower)
    (lastOriginal : last = curve.point interval.upper)
    (defined : ∀ time, interval.Contains time → curve.denominatorAt time ≠ 0)
    (chord : Prepared (Line.segment first last) 0 1) (chordPivot chordTransverse : CoordinatePolynomial)
    (chordPivotOriginal : chordPivot = if imaginary then chord.edge.imagPart else chord.edge.realPart)
    (chordTransverseOriginal : chordTransverse =
      if imaginary then DensePolynomial.scale (-1 / parameter) chord.edge.realPart else chord.edge.imagPart) :
    0 < radius ∧
    (∀ time, interval.Contains time →
      -radius ≤ transverse.eval time / pivot.eval time ∧ transverse.eval time / pivot.eval time ≤ radius) ∧
    (∀ time, 0 ≤ time → time ≤ 1 →
      -radius ≤ chordTransverse.eval time / chordPivot.eval time ∧
        chordTransverse.eval time / chordPivot.eval time ≤ radius) := by
  have sourcePivot : cell.pivot = pivot := by
    rewrite [cell.pivot_axis, axisOriginal, pivotOriginal]
    rfl
  have range := quadratic_source_ratio_range prepared cell pivot transverse sourcePivot bounds boundsOriginal
    floor floorOriginal radius radiusOriginal
  exact quadratic_segment_ratio_range_ofSource prepared cell parameter imaginary axisOriginal pivot transverse
    pivotOriginal transverseOriginal radius range.1 range.2 first last firstOriginal lastOriginal
    defined chord chordPivot chordTransverse chordPivotOriginal chordTransverseOriginal

section QuadraticSegmentBounds

variable {curve : RationalCurve} {interval : Interval.Bounds}
variable (prepared : Prepared curve interval.lower interval.upper) (cell : Turn.Path.HalfPlane prepared.edge interval)
variable (core : HalfPlaneChordCore prepared cell) (parameter : Rational) (positive : 0 < parameter)
include positive

/-- The original strict source geometry bounds its same chord's genuine positive-parameter norm.

The same endpoint pivot minimum is scaled by min(1,parameter), and the
actual parameter-weighted endpoint norms give the ceiling. The supplied
chord and derivative caches remain unchanged; no target sign checker,
new preparation or source admission is assumed.
-/
theorem quadratic_halfPlane_segment_norm (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    min 1 parameter * core.minimum ≤ (core.chord.position parameter time).norm ∧
    (core.chord.position parameter time).norm ≤
      (⟨core.first.re, core.first.im⟩ : Pair Rational parameter).norm +
        (⟨core.last.re, core.last.im⟩ : Pair Rational parameter).norm := by
  have endpoint := prepared.segment_endpoint_floor cell.axis cell.pivot cell.pivot_axis cell.pivotCertificate
    core.first core.last core.firstOriginal core.lastOriginal
    (core.domain interval.lower ⟨Basic.le_refl _, interval.valid⟩)
    (core.domain interval.upper ⟨interval.valid, Basic.le_refl _⟩) core.minimum core.minimumOriginal
  have original := segment_interval_norm_bounds core.target core.first core.last core.targetOriginal core.chord
    cell.axis core.pivot core.pivotOriginal core.minimum (core.first.normSq + core.last.normSq)
    endpoint.1.le endpoint.2.1 endpoint.2.2.1 endpoint.2.2.2.le rfl
    0 1 (by constructor <;> decide) (by constructor <;> decide) core.chord time lower upper
  rewrite [show (0 : Rational) + (1 - 0) * time = time by ring1] at original
  have coordinate : (core.chord.position 1 time).norm =
      (core.chord.position parameter time).re ^ 2 + (core.chord.position parameter time).im ^ 2 := by
    change (core.target.point time).re * (core.target.point time).re +
      1 * (core.target.point time).im * (core.target.point time).im =
        (core.target.point time).re ^ 2 + (core.target.point time).im ^ 2
    ring1
  have weightPositive : 0 < min 1 parameter := Basic.lt_min (by decide) positive
  have floor := Arithmetic.mul_le_mul_of_nonneg_left_direct original.1 weightPositive.le
  rewrite [coordinate] at floor
  refine ⟨floor.trans (Pair.scaled_square_sum_le_norm (core.chord.position parameter time)), ?_⟩
  have actual : core.chord.position parameter time =
      Pair.scale (1 - time) (⟨core.first.re, core.first.im⟩ : Pair Rational parameter) +
        Pair.scale time ⟨core.last.re, core.last.im⟩ := by
    dsimp only [Prepared.position]
    rewrite [core.targetOriginal, Line.segment_point]
    apply Pair.ext <;> dsimp only [Pair.scale] <;> change _ = (1 - time) * _ + time * _ <;> ring1
  rewrite [actual]
  exact Pair.norm_affine_le_endpoints positive.le _ _ time lower upper

/-- Genuine weighted chord geometry bounds the actual original angular expression and numerator budget.

The strict source cell supplies the positive endpoint pivot minimum. The
actual parameter-weighted chord norm pays the denominator, while the
original signed endpoint determinant supplies the unchanged numerator
square. All tables and the supplied chord preparation stay original.
-/
theorem quadratic_halfPlane_segment_bounds (expression : RationalPolynomial)
    (expressionOriginal : expression = Line.turningExpression core.first core.last parameter 0 1)
    (ceiling : Rational)
    (ceilingOriginal : ceiling =
      (⟨core.first.re, core.first.im⟩ : Pair Rational parameter).norm +
        (⟨core.last.re, core.last.im⟩ : Pair Rational parameter).norm)
    (numeratorBound : Rational)
    (numeratorOriginal : numeratorBound =
      ((1 - 0) * (core.first.re * core.last.im - core.first.im * core.last.re)) ^ 2) :
    RefinementProgram.RationalBounds expression (min 1 parameter * core.minimum) ceiling numeratorBound := by
  have endpoint := prepared.segment_endpoint_floor cell.axis cell.pivot cell.pivot_axis cell.pivotCertificate
    core.first core.last core.firstOriginal core.lastOriginal
    (core.domain interval.lower ⟨Basic.le_refl _, interval.valid⟩)
    (core.domain interval.upper ⟨interval.valid, Basic.le_refl _⟩) core.minimum core.minimumOriginal
  have floorPositive := Arithmetic.mul_pos_direct (Basic.lt_min (by decide : (0 : Rational) < 1) positive) endpoint.1
  rewrite [numeratorOriginal]
  apply Line.turningExpression_bounds core.target core.first core.last core.targetOriginal core.chord parameter
    expression expressionOriginal (min 1 parameter * core.minimum) ceiling floorPositive
  intro time lower upper
  rewrite [show (0 : Rational) + (1 - 0) * time = time by ring1, ceilingOriginal]
  exact quadratic_halfPlane_segment_norm prepared cell core parameter positive time lower upper

/-- The retained genuine weighted chord source admits its same original prepared turning coefficient.

The original rational source supplies its actual coefficient admission.
The source-derived positive weighted floor excludes the physical angular
denominator, and the original segment jet identifies that exact quotient.
No target admission, output comparison or period reading is assumed.
-/
theorem quadratic_halfPlane_segment_admitted (expression : RationalPolynomial)
    (expressionOriginal : expression = Line.turningExpression core.first core.last parameter 0 1)
    (ceiling : Rational)
    (ceilingOriginal : ceiling =
      (⟨core.first.re, core.first.im⟩ : Pair Rational parameter).norm +
        (⟨core.last.re, core.last.im⟩ : Pair Rational parameter).norm)
    (numeratorBound : Rational)
    (numeratorOriginal : numeratorBound =
      ((1 - 0) * (core.first.re * core.last.im - core.first.im * core.last.re)) ^ 2)
    (source : RefinementProgram.RationalSource expression (min 1 parameter * core.minimum) ceiling numeratorBound
      (quadratic_halfPlane_segment_bounds prepared cell core parameter positive
        expression expressionOriginal ceiling ceilingOriginal numeratorBound numeratorOriginal)) :
    source.program.Admits (core.chord.turningCoefficient parameter) := by
  have endpoint := prepared.segment_endpoint_floor cell.axis cell.pivot cell.pivot_axis cell.pivotCertificate
    core.first core.last core.firstOriginal core.lastOriginal
    (core.domain interval.lower ⟨Basic.le_refl _, interval.valid⟩)
    (core.domain interval.upper ⟨interval.valid, Basic.le_refl _⟩) core.minimum core.minimumOriginal
  have floorPositive := Arithmetic.mul_pos_direct (Basic.lt_min (by decide : (0 : Rational) < 1) positive) endpoint.1
  apply source.admitted.congr
  intro time lower upper
  have norm := quadratic_halfPlane_segment_norm prepared cell core parameter positive time lower upper
  have nonzero : (core.chord.position parameter (0 + (1 - 0) * time)).norm ≠ 0 := by
    rewrite [show (0 : Rational) + (1 - 0) * time = time by ring1]
    exact (floorPositive.trans_le norm.1).ne'
  exact Line.turningExpression_coefficient core.target core.first core.last core.targetOriginal core.chord parameter
    expression expressionOriginal time nonzero

end QuadraticSegmentBounds

/-- Compare the original observations using a certified range of the selected source slope.

The original chord has the same endpoints and strict pivot signs, so
its slopes stay inside the common programme's interval as well.
-/
def quadratic_segment_output_equivalent_ofSourceRange
    (parameter : Rational) (positive : 0 < parameter)
    (curves : Fin 2 → RationalCurve) (intervals : Fin 2 → Interval.Bounds)
    (preparations : ∀ index, Prepared (curves index) (intervals index).lower (intervals index).upper)
    (imaginary : Bool) (partials : Fin 2 → VectorData CoordinatePolynomial 2)
    (partials_original : ∀ index, partials index = (preparations index).edge.derivatives)
    (pivots transverses pivotDerivatives transverseDerivatives : Fin 2 → CoordinatePolynomial)
    (pivots_original : ∀ index,
      pivots index = if imaginary then (preparations index).edge.imagPart else (preparations index).edge.realPart)
    (transverses_original : ∀ index, transverses index = if imaginary then
      DensePolynomial.scale (-1 / parameter) (preparations index).edge.realPart else (preparations index).edge.imagPart)
    (pivotDerivatives_original : ∀ index, pivotDerivatives index = Dense.Derivative.derivative (pivots index))
    (transverseDerivatives_original : ∀ index,
      transverseDerivatives index = Dense.Derivative.derivative (transverses index))
    (radius factor : Rational) (factor_original : factor = 1 / (2 * radius))
    (cell : Turn.Path.HalfPlane (preparations 0).edge (intervals 0)) (axisOriginal : cell.axis = imaginary)
    (first last : Canonical) (first_original : first = (curves 0).point (intervals 0).lower)
    (last_original : last = (curves 0).point (intervals 0).upper)
    (sourceDefined : ∀ time, (intervals 0).Contains time → (curves 0).denominatorAt time ≠ 0)
    (chord_original : curves 1 = Line.segment first last)
    (chordInterval_original : intervals 1 = (⟨0, 1, by decide⟩ : Interval.Bounds))
    (values : ∀ index, Quotient.Values (transverses index) (pivots index)
      (transverseDerivatives index) (pivotDerivatives index) (intervals index))
    (floors : Fin 2 → Rational) (sourceFloor_original : floors 0 = cell.pivotCertificate.squaredFloor)
    (chordFloor_original : floors 1 = min ((if imaginary then first.im else first.re) ^ 2)
      ((if imaginary then last.im else last.re) ^ 2))
    (radiusPositive : 0 < radius)
    (sourceRange : ∀ time, (intervals 0).Contains time →
      -radius ≤ (transverses 0).eval time / (pivots 0).eval time ∧
        (transverses 0).eval time / (pivots 0).eval time ≤ radius)
    (programs : Fin 2 → RefinementProgram)
    (admitted : ∀ index, (programs index).Admits ((preparations index).turningCoefficient parameter))
    (common : RefinementProgram)
    (commonAdmitted : common.Admits (fun time =>
      (⟨2 * radius / (1 + parameter * (-radius + 2 * radius * time) ^ 2), 0⟩ : Canonical)))
    (firstObservation : (programs 0).Observation) (secondObservation : (programs 1).Observation) :
    NamedEquivalent firstObservation.output.name secondObservation.output.name := by
  have sourceAxis : cell.pivot =
      (if imaginary then (preparations 0).edge.imagPart else (preparations 0).edge.realPart) :=
    cell.pivot_axis.trans (congrArg (fun axis : Bool =>
      if axis then (preparations 0).edge.imagPart else (preparations 0).edge.realPart) axisOriginal)
  have sourcePivot_original : pivots 0 = cell.pivot := (pivots_original 0).trans sourceAxis.symm
  let adopted := (preparations 1).cast chord_original
  let chord := Eq.ndrec (motive := fun span : Interval.Bounds =>
    Prepared (Line.segment first last) span.lower span.upper) adopted chordInterval_original
  have edge_original : chord.edge = (preparations 1).edge := by
    have law : ∀ span (same : intervals 1 = span),
        (Eq.ndrec (motive := fun target : Interval.Bounds =>
          Prepared (Line.segment first last) target.lower target.upper) adopted same).edge = adopted.edge := by
      intro span same
      cases same
      rfl
    exact (law _ chordInterval_original).trans ((preparations 1).cast_edge chord_original)
  have chordPivot : pivots 1 = (if imaginary then chord.edge.imagPart else chord.edge.realPart) :=
    (pivots_original 1).trans (congrArg (fun edge : PolynomialEdge =>
      if imaginary then edge.imagPart else edge.realPart) edge_original.symm)
  have chordTransverse : transverses 1 = (if imaginary then DensePolynomial.scale (-1 / parameter)
    chord.edge.realPart else chord.edge.imagPart) :=
    (transverses_original 1).trans (congrArg (fun edge : PolynomialEdge =>
      if imaginary then DensePolynomial.scale (-1 / parameter) edge.realPart else edge.imagPart) edge_original.symm)
  have firstInside : (intervals 0).Contains (intervals 0).lower := ⟨Basic.le_refl _, (intervals 0).valid⟩
  have lastInside : (intervals 0).Contains (intervals 0).upper := ⟨(intervals 0).valid, Basic.le_refl _⟩
  have endpointBounds := (preparations 0).segment_endpoint_floor imaginary cell.pivot sourceAxis cell.pivotCertificate
    first last first_original last_original (sourceDefined _ firstInside) (sourceDefined _ lastInside)
    (floors 1) chordFloor_original
  have chordRanges := quadratic_segment_ratio_range_ofSource (preparations 0) cell parameter imaginary axisOriginal
    (pivots 0) (transverses 0) (pivots_original 0) (transverses_original 0)
    radius radiusPositive sourceRange first last first_original last_original sourceDefined
    chord (pivots 1) (transverses 1) chordPivot chordTransverse
  have casesIndex : ∀ index : Fin 2, index = 0 ∨ index = 1 := by decide
  have floorPositive : ∀ index, 0 < floors index := by
    intro index
    rcases casesIndex index with rfl | rfl
    · exact sourceFloor_original.symm ▸ cell.pivotCertificate.squaredFloor_pos
    · exact endpointBounds.1
  have floor_le : ∀ index time, (intervals index).Contains time → floors index ≤ (pivots index).eval time ^ 2 := by
    intro index time inside
    rcases casesIndex index with rfl | rfl
    · rewrite [sourceFloor_original, sourcePivot_original]
      exact cell.pivotCertificate.squaredFloor_le_eval_sq inside
    · have unit : 0 ≤ time ∧ time ≤ 1 := by
        rewrite [chordInterval_original] at inside
        exact inside
      exact segment_pivot_squared_floor first last chord imaginary (pivots 1) chordPivot (floors 1) time
        endpointBounds.1.le endpointBounds.2.1 endpointBounds.2.2.1 endpointBounds.2.2.2.le unit.1 unit.2
  have domain : ∀ index time, (intervals index).Contains time → (curves index).denominatorAt time ≠ 0 := by
    intro index time inside
    rcases casesIndex index with rfl | rfl
    · exact sourceDefined time inside
    · rewrite [chord_original]
      exact Line.segment_defined first last time
  have ranges : ∀ index time, (intervals index).Contains time →
      -radius ≤ (transverses index).eval time / (pivots index).eval time ∧
        (transverses index).eval time / (pivots index).eval time ≤ radius := by
    intro index time inside
    rcases casesIndex index with rfl | rfl
    · exact chordRanges.2.1 time inside
    · have unit : 0 ≤ time ∧ time ≤ 1 := by
        rewrite [chordInterval_original] at inside
        exact inside
      exact chordRanges.2.2 time unit.1 unit.2
  have initial : (preparations 0).position parameter (intervals 0).lower =
      (preparations 1).position parameter (intervals 1).lower := by
    have target : (curves 1).point (intervals 1).lower = first := by
      rewrite [chord_original, chordInterval_original]
      exact (Line.segment_endpoints first last).1
    exact congrArg (fun point : Canonical => (⟨point.re, point.im⟩ : Pair Rational parameter))
      (first_original.symm.trans target.symm)
  have terminal : (preparations 0).position parameter (intervals 0).upper =
      (preparations 1).position parameter (intervals 1).upper := by
    have target : (curves 1).point (intervals 1).upper = last := by
      rewrite [chord_original, chordInterval_original]
      exact (Line.segment_endpoints first last).2
    exact congrArg (fun point : Canonical => (⟨point.re, point.im⟩ : Pair Rational parameter))
      (last_original.symm.trans target.symm)
  let tangentBounds := vectorOfFn (fun index : Fin 2 => max
    (factor ^ 2 * ((intervals index).upper - (intervals index).lower) ^ 2 *
      Quotient.tangentBound (values index).numeratorBounds (values index).denominatorBounds
        (values index).numeratorDerivativeBounds (values index).denominatorDerivativeBounds (floors index)) 0)
  let displacementBounds := vectorOfFn (fun index : Fin 2 =>
    factor ^ 2 * Quotient.differenceBound (values index).numeratorBounds (values index).denominatorBounds
      (floors index) *
      ((intervals index).upper - (intervals index).lower) ^ 2)
  let remainderBounds := vectorOfFn (fun index : Fin 2 => max
    (factor ^ 2 * Quotient.remainderBound (values index).numeratorBounds (values index).denominatorBounds
      (values index).numeratorDerivativeBounds (values index).denominatorDerivativeBounds
      (values index).numeratorTaylor (values index).denominatorTaylor (floors index) *
        ((intervals index).upper - (intervals index).lower) ^ 4) 0)
  exact quadratic_axis_output_equivalent_ofObservationCaches imaginary parameter positive curves intervals
    preparations partials partials_original
    pivots transverses pivotDerivatives transverseDerivatives pivots_original transverses_original
    pivotDerivatives_original transverseDerivatives_original radius factor chordRanges.1 factor_original
    domain ranges initial terminal
    (fun index => (values index).numeratorBounds) (fun index => (values index).denominatorBounds)
    (fun index => (values index).numeratorDerivativeBounds)
    (fun index => (values index).denominatorDerivativeBounds)
    (fun index => (values index).numeratorBounds_original) (fun index => (values index).denominatorBounds_original)
    (fun index => (values index).numeratorDerivativeBounds_original)
    (fun index => (values index).denominatorDerivativeBounds_original)
    (fun index => (values index).numeratorTaylor) (fun index => (values index).denominatorTaylor) floors
    (fun index => (values index).numeratorTaylor_original) (fun index => (values index).denominatorTaylor_original)
    floorPositive floor_le tangentBounds displacementBounds remainderBounds
    (vectorOfFn_apply _) (vectorOfFn_apply _) (vectorOfFn_apply _)
    programs admitted common commonAdmitted firstObservation secondObservation

/-- Original half-plane/chord geometry derives the paid comparison of two supplied positive-parameter observations.

The actual selected tables use imag/real or (-real/parameter)/imag. The
same strict source cell and physical endpoint equations derive positive
pivot floors, both whole slope ranges and common parameter endpoints.
Retained quotient Horner/Taylor values derive the finite map payments.
Only the missing budget vectors and paid comparison are constructed;
both original observation controllers remain the exact outer factors.
-/
def quadratic_segment_output_equivalent_ofObservationCaches
    (parameter : Rational) (positive : 0 < parameter)
    (curves : Fin 2 → RationalCurve) (intervals : Fin 2 → Interval.Bounds)
    (preparations : ∀ index, Prepared (curves index) (intervals index).lower (intervals index).upper)
    (imaginary : Bool) (partials : Fin 2 → VectorData CoordinatePolynomial 2)
    (partials_original : ∀ index, partials index = (preparations index).edge.derivatives)
    (pivots transverses pivotDerivatives transverseDerivatives : Fin 2 → CoordinatePolynomial)
    (pivots_original : ∀ index,
      pivots index = if imaginary then (preparations index).edge.imagPart else (preparations index).edge.realPart)
    (transverses_original : ∀ index, transverses index = if imaginary then
      DensePolynomial.scale (-1 / parameter) (preparations index).edge.realPart else (preparations index).edge.imagPart)
    (pivotDerivatives_original : ∀ index, pivotDerivatives index = Dense.Derivative.derivative (pivots index))
    (transverseDerivatives_original : ∀ index,
      transverseDerivatives index = Dense.Derivative.derivative (transverses index))
    (radius factor : Rational) (factor_original : factor = 1 / (2 * radius))
    (cell : Turn.Path.HalfPlane (preparations 0).edge (intervals 0)) (axisOriginal : cell.axis = imaginary)
    (first last : Canonical) (first_original : first = (curves 0).point (intervals 0).lower)
    (last_original : last = (curves 0).point (intervals 0).upper)
    (sourceDefined : ∀ time, (intervals 0).Contains time → (curves 0).denominatorAt time ≠ 0)
    (chord_original : curves 1 = Line.segment first last)
    (chordInterval_original : intervals 1 = (⟨0, 1, by decide⟩ : Interval.Bounds))
    (values : ∀ index, Quotient.Values (transverses index) (pivots index)
      (transverseDerivatives index) (pivotDerivatives index) (intervals index))
    (floors : Fin 2 → Rational) (sourceFloor_original : floors 0 = cell.pivotCertificate.squaredFloor)
    (chordFloor_original : floors 1 = min ((if imaginary then first.im else first.re) ^ 2)
      ((if imaginary then last.im else last.re) ^ 2))
    (radiusOriginal : radius = (values 0).numeratorBounds.value / floors 0 + 1)
    (programs : Fin 2 → RefinementProgram)
    (admitted : ∀ index, (programs index).Admits ((preparations index).turningCoefficient parameter))
    (common : RefinementProgram)
    (commonAdmitted : common.Admits (fun time =>
      (⟨2 * radius / (1 + parameter * (-radius + 2 * radius * time) ^ 2), 0⟩ : Canonical)))
    (firstObservation : (programs 0).Observation) (secondObservation : (programs 1).Observation) :
    NamedEquivalent firstObservation.output.name secondObservation.output.name := by
  have pivotMatches : cell.pivot = pivots 0 := by
    rewrite [cell.pivot_axis, axisOriginal, pivots_original 0]
    rfl
  have range := quadratic_source_ratio_range (preparations 0) cell (pivots 0) (transverses 0) pivotMatches
    (values 0).numeratorBounds (values 0).numeratorBounds_original (floors 0) sourceFloor_original
    radius radiusOriginal
  exact quadratic_segment_output_equivalent_ofSourceRange parameter positive curves intervals preparations imaginary
    partials partials_original pivots transverses pivotDerivatives transverseDerivatives pivots_original
    transverses_original pivotDerivatives_original transverseDerivatives_original radius factor factor_original
    cell axisOriginal first last first_original last_original sourceDefined chord_original chordInterval_original
    values floors sourceFloor_original chordFloor_original range.1 range.2 programs admitted common commonAdmitted
    firstObservation secondObservation

section QuadraticSimilarity

open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense

variable {curve : RationalCurve} {start stop parameter : Rational}
  (prepared : Prepared curve start stop) (multiplier : Pair Rational parameter)
  (pivot transverse : CoordinatePolynomial)
  (pivotOriginal : pivot = DensePolynomial.scale multiplier.re prepared.edge.realPart +
    DensePolynomial.scale (-parameter * multiplier.im) prepared.edge.imagPart)
  (transverseOriginal : transverse = DensePolynomial.scale multiplier.re prepared.edge.imagPart +
    DensePolynomial.scale multiplier.im prepared.edge.realPart)

include pivotOriginal transverseOriginal in
/-- The same two retained polynomial combinations read the actual constant quadratic action on the original edge. -/
theorem quadratic_similarity_coordinates (time : Rational) :
    (⟨pivot.eval time, transverse.eval time⟩ : Pair Rational parameter) =
      multiplier * Turn.Path.value prepared.edge parameter time := by
  rewrite [pivotOriginal, transverseOriginal, DensePolynomial.eval_add, DensePolynomial.eval_scale,
    DensePolynomial.eval_scale, DensePolynomial.eval_add, DensePolynomial.eval_scale, DensePolynomial.eval_scale]
  dsimp only [Turn.Path.value]
  apply Pair.ext
  · change multiplier.re * _ + (-parameter * multiplier.im) * _ =
      multiplier.re * _ - parameter * multiplier.im * _
    ring1
  · change multiplier.re * _ + multiplier.im * _ =
      multiplier.re * _ + multiplier.im * _
    ring1

variable (pivotDerivative transverseDerivative : CoordinatePolynomial)
  (pivotDerivativeOriginal : pivotDerivative = Derivative.derivative pivot)
  (transverseDerivativeOriginal : transverseDerivative = Derivative.derivative transverse)

include pivotOriginal transverseOriginal pivotDerivativeOriginal transverseDerivativeOriginal in
/-- Actual formal derivative tables retain the same constant quadratic action on both original coordinate jets. -/
theorem quadratic_similarity_derivatives (time : Rational) :
    (⟨pivotDerivative.eval time, transverseDerivative.eval time⟩ : Pair Rational parameter) =
      multiplier * (⟨(Derivative.derivative prepared.edge.realPart).eval time,
        (Derivative.derivative prepared.edge.imagPart).eval time⟩ : Pair Rational parameter) := by
  rewrite [pivotDerivativeOriginal, transverseDerivativeOriginal, pivotOriginal, transverseOriginal,
    Derivative.eval_derivative_add, Derivative.eval_derivative_scale, Derivative.eval_derivative_scale,
    Derivative.eval_derivative_add, Derivative.eval_derivative_scale, Derivative.eval_derivative_scale]
  apply Pair.ext
  · change multiplier.re * _ + (-parameter * multiplier.im) * _ =
      multiplier.re * _ - parameter * multiplier.im * _
    ring1
  · change multiplier.re * _ + multiplier.im * _ =
      multiplier.re * _ + multiplier.im * _
    ring1

include pivotOriginal transverseOriginal pivotDerivativeOriginal transverseDerivativeOriginal in
/-- Constant quadratic coordinates read the original physical turning ratio through their true retained first jets.

The supplied tables are exact linear combinations of the same original
cleared coordinates. Their actual formal derivatives, quotient domain,
nonzero multiplier and nonzero pivot derive the coefficient identity;
no transformed curve, desired derivative or turning equality is assumed.
-/
theorem quadratic_similarity_turning_ratio (positive : 0 < parameter)
    (partials : VectorData CoordinatePolynomial 2) (partialsOriginal : partials = prepared.edge.derivatives)
    (multiplierNonzero : multiplier ≠ 0) (time : Rational)
    (defined : curve.denominatorAt time ≠ 0) (pivotNonzero : pivot.eval time ≠ 0) :
    Turn.Differential.eta (prepared.position parameter time) (prepared.tangent parameter time) =
      ((pivot.eval time * transverseDerivative.eval time - transverse.eval time * pivotDerivative.eval time) /
        pivot.eval time ^ 2) / (1 + parameter * (transverse.eval time / pivot.eval time) ^ 2) := by
  have coordinates := quadratic_similarity_coordinates prepared multiplier pivot transverse
    pivotOriginal transverseOriginal time
  have derivatives := quadratic_similarity_derivatives prepared multiplier pivot transverse
    pivotOriginal transverseOriginal pivotDerivative transverseDerivative
    pivotDerivativeOriginal transverseDerivativeOriginal time
  have edgeNonzero : Turn.Path.value prepared.edge parameter time ≠ 0 := by
    intro zero
    have actual := congrArg Pair.re coordinates
    rewrite [zero] at actual
    apply pivotNonzero
    change pivot.eval time = multiplier.re * 0 - parameter * multiplier.im * 0 at actual
    exact actual.trans (by ring1)
  have positionNonzero : prepared.position parameter time ≠ 0 := by
    intro zero
    have actual := prepared.value_eq parameter time defined
    rewrite [zero] at actual
    apply edgeNonzero
    apply actual.trans
    apply Pair.ext <;> simp only [Pair.scale, Pair.zero_re, Pair.zero_im] <;> ring1
  have physical := prepared.edge_turning_parameter positive partials partialsOriginal time defined positionNonzero
  dsimp only [Turn.Path.turning] at physical
  rewrite [PolynomialEdge.tangent_readback prepared.edge partials partialsOriginal] at physical
  have invariant := Turn.Differential.multiply positive multiplier
    (Turn.Path.value prepared.edge parameter time)
    (⟨(Derivative.derivative prepared.edge.realPart).eval time,
      (Derivative.derivative prepared.edge.imagPart).eval time⟩ : Pair Rational parameter)
    multiplierNonzero edgeNonzero
  have ratio := Turn.Differential.coordinate_ratio positive
    (⟨pivot.eval time, transverse.eval time⟩ : Pair Rational parameter)
    (⟨pivotDerivative.eval time, transverseDerivative.eval time⟩ : Pair Rational parameter) pivotNonzero
  rewrite [← coordinates, ← derivatives] at invariant
  exact physical.symm.trans (invariant.symm.trans ratio)

/-- Original signed turning coefficients pull back the same quadratic kernel in retained constant-action coordinates.

The actual interval width, polynomial first jets and reciprocal
normalization determine the finite chain rule. The original physical
preparation remains the owner; no replacement curve or source is built.
-/
theorem quadratic_similarity_normalized_coefficient {interval : Interval.Bounds}
    (prepared : Prepared curve interval.lower interval.upper)
    (positive : 0 < parameter) (multiplier : Pair Rational parameter)
    (multiplierNonzero : multiplier ≠ 0)
    (partials : VectorData CoordinatePolynomial 2) (partialsOriginal : partials = prepared.edge.derivatives)
    (pivot transverse pivotDerivative transverseDerivative : CoordinatePolynomial)
    (pivotOriginal : pivot = DensePolynomial.scale multiplier.re prepared.edge.realPart +
      DensePolynomial.scale (-parameter * multiplier.im) prepared.edge.imagPart)
    (transverseOriginal : transverse = DensePolynomial.scale multiplier.re prepared.edge.imagPart +
      DensePolynomial.scale multiplier.im prepared.edge.realPart)
    (pivotDerivativeOriginal : pivotDerivative = Derivative.derivative pivot)
    (transverseDerivativeOriginal : transverseDerivative = Derivative.derivative transverse)
    (radius factor time : Rational) (radiusPositive : 0 < radius) (factorOriginal : factor = 1 / (2 * radius))
    (defined : curve.denominatorAt (interval.lower + (interval.upper - interval.lower) * time) ≠ 0)
    (pivotNonzero : pivot.eval (interval.lower + (interval.upper - interval.lower) * time) ≠ 0) :
    prepared.turningCoefficient parameter time =
      (⟨2 * radius / (1 + parameter * (-radius + 2 * radius *
        Quotient.normalize transverse pivot interval radius factor time) ^ 2), 0⟩ : Canonical) *
      ⟨Quotient.normalizeTangent transverse pivot transverseDerivative pivotDerivative interval factor time, 0⟩ := by
  have physical := quadratic_similarity_turning_ratio prepared multiplier pivot transverse pivotOriginal
    transverseOriginal pivotDerivative transverseDerivative pivotDerivativeOriginal transverseDerivativeOriginal
    positive partials partialsOriginal multiplierNonzero _ defined pivotNonzero
  have normalized := Quotient.normalize_quadratic_kernel transverse pivot transverseDerivative pivotDerivative
    interval parameter radius factor time radiusPositive factorOriginal
  dsimp only [turningCoefficient]
  rewrite [physical]
  apply Purelib.Data.Gaussian.Basic.ext
  · change (interval.upper - interval.lower) * _ = _ * _ - 0 * 0
    exact normalized.trans (by ring1)
  · change 0 = _ * 0 + 0 * _
    ring1

section QuadraticSimilaritySources

open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)

variable (positive : 0 < parameter)
  (curves : Fin 2 → RationalCurve) (spans : Fin 2 → Interval.Bounds)
  (preparations : ∀ index, Prepared (curves index) (spans index).lower (spans index).upper)
  (multiplier : Pair Rational parameter) (multiplierNonzero : multiplier ≠ 0)
  (partials : Fin 2 → VectorData CoordinatePolynomial 2)
  (partialsOriginal : ∀ index, partials index = (preparations index).edge.derivatives)
  (pivots transverses pivotDerivatives transverseDerivatives : Fin 2 → CoordinatePolynomial)
  (pivotsOriginal : ∀ index, pivots index =
    DensePolynomial.scale multiplier.re (preparations index).edge.realPart +
      DensePolynomial.scale (-parameter * multiplier.im) (preparations index).edge.imagPart)
  (transversesOriginal : ∀ index, transverses index =
    DensePolynomial.scale multiplier.re (preparations index).edge.imagPart +
      DensePolynomial.scale multiplier.im (preparations index).edge.realPart)
  (pivotDerivativesOriginal : ∀ index, pivotDerivatives index = Derivative.derivative (pivots index))
  (transverseDerivativesOriginal : ∀ index,
    transverseDerivatives index = Derivative.derivative (transverses index))
  (radius factor : Rational) (radiusPositive : 0 < radius) (factorOriginal : factor = 1 / (2 * radius))
  (defined : ∀ index time, (spans index).Contains time → (curves index).denominatorAt time ≠ 0)
  (ranges : ∀ index time, (spans index).Contains time →
    -radius ≤ (transverses index).eval time / (pivots index).eval time ∧
      (transverses index).eval time / (pivots index).eval time ≤ radius)
  (initial : Quotient.normalize (transverses 0) (pivots 0) (spans 0) radius factor 0 =
    Quotient.normalize (transverses 1) (pivots 1) (spans 1) radius factor 0)
  (terminal : Quotient.normalize (transverses 0) (pivots 0) (spans 0) radius factor 1 =
    Quotient.normalize (transverses 1) (pivots 1) (spans 1) radius factor 1)
  (values : ∀ index, Quotient.Values (transverses index) (pivots index)
    (transverseDerivatives index) (pivotDerivatives index) (spans index))
  (floors : Fin 2 → Rational) (floorPositive : ∀ index, 0 < floors index)
  (floorLe : ∀ index time, (spans index).Contains time → floors index ≤ (pivots index).eval time ^ 2)
  (scalar : Canonical) (programs : VectorData RefinementProgram 2)
  (admitted : ∀ index, (programs index).Admits
    (fun time => scalar * (preparations index).turningCoefficient parameter time))
  (common : RefinementProgram)
  (commonAdmitted : common.Admits (fun time => scalar *
    (⟨2 * radius / (1 + parameter * (-radius + 2 * radius * time) ^ 2), 0⟩ : Canonical)))

include positive multiplierNonzero partialsOriginal pivotsOriginal transversesOriginal pivotDerivativesOriginal
  transverseDerivativesOriginal radiusPositive factorOriginal defined ranges initial terminal floorPositive
  floorLe admitted commonAdmitted in
/-- The same original signed coefficients have a paid sample difference in their genuine constant-action charts.

The retained polynomial jets and original quotient Values derive tangent,
displacement and fourth-order remainder bounds. Actual normalized endpoints
identify one common finite primitive, and whole-cell programme admissions
supply its two pullbacks. The scalar acts on both actual coefficients,
including minus one; no output or period relation is assumed.
-/
theorem quadratic_similarity_sample_le (stage : Nat) :
    let tangentBounds : Fin 2 → Rational := fun index => max
      (factor ^ 2 * ((spans index).upper - (spans index).lower) ^ 2 *
        Quotient.tangentBound (values index).numeratorBounds (values index).denominatorBounds
          (values index).numeratorDerivativeBounds (values index).denominatorDerivativeBounds (floors index)) 0
    Norm.Basic.normSq (((programs 0).model stage).integralSample -
      ((programs 1).model stage).integralSample) ≤
      quarterRadius (8 * ((tangentBounds 0 + tangentBounds 1) * common.errorScale +
        (programs 0).errorScale + (programs 1).errorScale)) stage := by
  let tangentBounds : Fin 2 → Rational := fun index => max
    (factor ^ 2 * ((spans index).upper - (spans index).lower) ^ 2 *
      Quotient.tangentBound (values index).numeratorBounds (values index).denominatorBounds
        (values index).numeratorDerivativeBounds (values index).denominatorDerivativeBounds (floors index)) 0
  let displacementBounds : Fin 2 → Rational := fun index =>
    factor ^ 2 * Quotient.differenceBound (values index).numeratorBounds (values index).denominatorBounds
      (floors index) * ((spans index).upper - (spans index).lower) ^ 2
  let remainderBounds : Fin 2 → Rational := fun index => max
    (factor ^ 2 * Quotient.remainderBound (values index).numeratorBounds (values index).denominatorBounds
      (values index).numeratorDerivativeBounds (values index).denominatorDerivativeBounds
      (values index).numeratorTaylor (values index).denominatorTaylor (floors index) *
        ((spans index).upper - (spans index).lower) ^ 4) 0
  let maps := fun index => Quotient.normalize (transverses index) (pivots index) (spans index) radius factor
  let tangents := fun index => Quotient.normalizeTangent (transverses index) (pivots index)
    (transverseDerivatives index) (pivotDerivatives index) (spans index) factor
  have nonzero (index : Fin 2) (time : Rational) (inside : (spans index).Contains time) :
      (pivots index).eval time ≠ 0 := by
    intro zero
    have bound := floorLe index time inside
    rewrite [zero, show (0 : Rational) ^ 2 = 0 by decide] at bound
    have impossible := (floorPositive index).trans_le bound
    exact impossible.2 impossible.1
  apply RefinementProgram.Admits.reparameterization_pair_sample_le
    (common := common) (first := fun time => scalar *
      (⟨2 * radius / (1 + parameter * (-radius + 2 * radius * time) ^ 2), 0⟩ : Canonical))
    programs.get (fun index time => scalar * (preparations index).turningCoefficient parameter time)
    admitted maps tangents initial terminal
    (fun index time lower upper => Quotient.normalize_inside _ _ _ _ _ radiusPositive factorOriginal
      (ranges index) time lower upper)
    tangentBounds displacementBounds remainderBounds (fun _ => Basic.le_max_right _ _)
    (fun _ => Basic.le_max_right _ _)
  · intro index time lower upper
    have actual := Quotient.normalizeTangent_sq_le _ _ _ _ _
      (transverseDerivativesOriginal index) (pivotDerivativesOriginal index)
      (values index).numeratorBounds (values index).denominatorBounds
      (values index).numeratorDerivativeBounds (values index).denominatorDerivativeBounds
      (values index).numeratorBounds_original (values index).denominatorBounds_original
      (values index).numeratorDerivativeBounds_original (values index).denominatorDerivativeBounds_original
      (floors index) (floorPositive index) (floorLe index) factor time lower upper
    exact actual.trans (Basic.le_max_left _ _)
  · intro index x y xLower xUpper yLower yUpper
    exact Quotient.normalize_sub_sq_le _ _ _ (values index).numeratorBounds (values index).denominatorBounds
      (values index).numeratorBounds_original (values index).denominatorBounds_original
      (floors index) (floorPositive index) (floorLe index) radius factor x y xLower xUpper yLower yUpper
  · intro index x y xLower xUpper yLower yUpper
    have actual := Quotient.normalize_remainder_sq_le _ _ _ _ _
      (transverseDerivativesOriginal index) (pivotDerivativesOriginal index)
      (values index).numeratorBounds (values index).denominatorBounds
      (values index).numeratorDerivativeBounds (values index).denominatorDerivativeBounds
      (values index).numeratorBounds_original (values index).denominatorBounds_original
      (values index).numeratorDerivativeBounds_original (values index).denominatorDerivativeBounds_original
      (values index).numeratorTaylor (values index).denominatorTaylor
      (values index).numeratorTaylor_original (values index).denominatorTaylor_original
      (floors index) (floorPositive index) (floorLe index) radius factor x y xLower xUpper yLower yUpper
    exact actual.trans (Arithmetic.mul_le_mul_of_nonneg_right_direct (Basic.le_max_left _ _)
      ((Arithmetic.sq_nonneg_direct ((x - y) ^ 2)).trans_eq (by ring1)))
  · intro index time lower upper
    have inside : (spans index).Contains
        ((spans index).lower + ((spans index).upper - (spans index).lower) * time) := by
      have actual := Geometry.Rational.Box.coordinate_between
        (lower := (spans index).lower) (upper := (spans index).upper)
        ⟨Basic.le_refl _, (spans index).valid⟩ ⟨(spans index).valid, Basic.le_refl _⟩ ⟨lower, upper⟩
      rewrite [show (spans index).lower + time * ((spans index).upper - (spans index).lower) =
        (spans index).lower + ((spans index).upper - (spans index).lower) * time by ring1] at actual
      exact actual
    have coefficient := quadratic_similarity_normalized_coefficient (preparations index) positive multiplier
      multiplierNonzero (partials index) (partialsOriginal index)
      (pivots index) (transverses index) (pivotDerivatives index) (transverseDerivatives index)
      (pivotsOriginal index) (transversesOriginal index)
      (pivotDerivativesOriginal index) (transverseDerivativesOriginal index)
      radius factor time radiusPositive factorOriginal (defined index _ inside) (nonzero index _ inside)
    exact (congrArg (fun value : Canonical => scalar * value) coefficient).trans (by
      apply Purelib.Data.Gaussian.Basic.ext <;>
        simp only [Purelib.Data.Gaussian.Basic.mul_re, Purelib.Data.Gaussian.Basic.mul_im] <;> ring1)
  · exact commonAdmitted

/-- Compare the same retained programme observations through their actual constant-coordinate primitive estimate.

Both programme values are stored before their dependent observations.
The original output/geometric controllers remain operands; only the new
between-geometric payment and its comparison are constructed. No programme,
head, geometric stream, observation or quotient-bound factory is replayed.
-/
def quadratic_similarity_output_equivalent_ofObservations
    (observations : DependentVector fun index : Fin 2 => (programs index).Observation) :
    NamedEquivalent (observations.get 0).output.name (observations.get 1).output.name := by
  let tangentScales : Fin 2 → Rational := fun index =>
    factor ^ 2 * ((spans index).upper - (spans index).lower) ^ 2 *
      Quotient.tangentBound (values index).numeratorBounds (values index).denominatorBounds
        (values index).numeratorDerivativeBounds (values index).denominatorDerivativeBounds (floors index)
  let tangentBounds : Fin 2 → Rational := fun index => max (tangentScales index) 0
  let allowance := 8 * ((tangentBounds 0 + tangentBounds 1) * common.errorScale +
    (programs 0).errorScale + (programs 1).errorScale)
  have tangentNonnegative (index : Fin 2) : 0 ≤ tangentBounds index :=
    Basic.le_max_right (tangentScales index) 0
  have allowanceNonnegative : 0 ≤ allowance :=
    sample_allowance_nonnegative (tangentBounds 0) (tangentBounds 1) common.errorScale
      (programs 0).errorScale (programs 1).errorScale (tangentNonnegative 0) (tangentNonnegative 1)
      common.errorScale_nonneg (programs 0).errorScale_nonneg (programs 1).errorScale_nonneg
  have paid (stage : Nat) : Norm.Basic.normSq
      ((observations.get 0).geometric.sample stage - (observations.get 1).geometric.sample stage) ≤
        quarterRadius allowance stage := by
    rewrite [(observations.get 0).geometric_original, (observations.get 1).geometric_original,
      RefinementProgram.geometric_sample, RefinementProgram.geometric_sample]
    exact quadratic_similarity_sample_le positive curves spans preparations multiplier multiplierNonzero
      partials partialsOriginal pivots transverses pivotDerivatives transverseDerivatives
      pivotsOriginal transversesOriginal pivotDerivativesOriginal transverseDerivativesOriginal
      radius factor radiusPositive factorOriginal defined ranges initial terminal values floors floorPositive
      floorLe scalar programs admitted common commonAdmitted stage
  let compared := Purelib.Integration.Program.Comparison.geometricNamed_equivalent_of_samples_close
    (observations.get 0).geometric (observations.get 1).geometric allowance allowanceNonnegative paid
  exact (observations.get 0).comparison.trans (compared.trans (observations.get 1).comparison.symm)

/-- Equal discrepancy allowances retain the same comparison of the original geometric streams. -/
private theorem geometric_comparison_allowance_eq (left right : GeometricApproximation)
    {supplied actual : Rational} (same : supplied = actual)
    (nonnegative : 0 ≤ supplied)
    (paid : ∀ stage, Norm.Basic.normSq (left.sample stage - right.sample stage) ≤ quarterRadius supplied stage) :
    Purelib.Integration.Program.Comparison.geometricNamed_equivalent_of_samples_close
        left right actual (same ▸ nonnegative) (same ▸ paid) =
      Purelib.Integration.Program.Comparison.geometricNamed_equivalent_of_samples_close
        left right supplied nonnegative paid := by
  cases same
  rfl

/-- The complete comparison is the original saved-controller composition with its actual discrepancy payment. -/
private theorem quadratic_similarity_output_equivalent_ofObservations_original_proof
    (observations : DependentVector fun index : Fin 2 => (programs index).Observation)
    (allowance : Rational)
    (allowanceOriginal : allowance = 8 *
      ((max (factor ^ 2 * ((spans 0).upper - (spans 0).lower) ^ 2 *
          Quotient.tangentBound (values 0).numeratorBounds (values 0).denominatorBounds
            (values 0).numeratorDerivativeBounds (values 0).denominatorDerivativeBounds (floors 0)) 0 +
        max (factor ^ 2 * ((spans 1).upper - (spans 1).lower) ^ 2 *
          Quotient.tangentBound (values 1).numeratorBounds (values 1).denominatorBounds
            (values 1).numeratorDerivativeBounds (values 1).denominatorDerivativeBounds (floors 1)) 0) *
        common.errorScale + (programs 0).errorScale + (programs 1).errorScale))
    (nonnegative : 0 ≤ allowance)
    (paid : ∀ stage, Norm.Basic.normSq
      ((observations.get 0).geometric.sample stage - (observations.get 1).geometric.sample stage) ≤
        quarterRadius allowance stage) :
    quadratic_similarity_output_equivalent_ofObservations positive curves spans preparations multiplier
      multiplierNonzero partials partialsOriginal pivots transverses pivotDerivatives transverseDerivatives
      pivotsOriginal transversesOriginal pivotDerivativesOriginal transverseDerivativesOriginal radius factor
      radiusPositive factorOriginal defined ranges initial terminal values floors floorPositive floorLe
      scalar programs admitted common commonAdmitted observations = (observations.get 0).comparison.trans
      ((Purelib.Integration.Program.Comparison.geometricNamed_equivalent_of_samples_close
        (observations.get 0).geometric (observations.get 1).geometric allowance nonnegative paid).trans
          (observations.get 1).comparison.symm) := by
  let left := observations.get 0
  let right := observations.get 1
  exact congrArg (fun middle => left.comparison.trans (NamedEquivalent.trans middle right.comparison.symm))
    (geometric_comparison_allowance_eq left.geometric right.geometric allowanceOriginal nonnegative paid)

/-- Retain both original observation controllers and the exact between-geometric comparison value.

The scalar equation only identifies the already computed allowance for this
value readback. The constructor itself derives the sample bound from the
original coefficients, formal jets and cached quotient estimates.
-/
theorem quadratic_similarity_output_equivalent_ofObservations_original
    (observations : DependentVector fun index : Fin 2 => (programs index).Observation)
    (allowance : Rational)
    (allowanceOriginal : allowance = 8 *
      ((max (factor ^ 2 * ((spans 0).upper - (spans 0).lower) ^ 2 *
          Quotient.tangentBound (values 0).numeratorBounds (values 0).denominatorBounds
            (values 0).numeratorDerivativeBounds (values 0).denominatorDerivativeBounds (floors 0)) 0 +
        max (factor ^ 2 * ((spans 1).upper - (spans 1).lower) ^ 2 *
          Quotient.tangentBound (values 1).numeratorBounds (values 1).denominatorBounds
            (values 1).numeratorDerivativeBounds (values 1).denominatorDerivativeBounds (floors 1)) 0) *
        common.errorScale + (programs 0).errorScale + (programs 1).errorScale))
    (nonnegative : 0 ≤ allowance)
    (paid : ∀ stage, Norm.Basic.normSq
      ((observations.get 0).geometric.sample stage - (observations.get 1).geometric.sample stage) ≤
        quarterRadius allowance stage) :
    quadratic_similarity_output_equivalent_ofObservations positive curves spans preparations multiplier
      multiplierNonzero partials partialsOriginal pivots transverses pivotDerivatives transverseDerivatives
      pivotsOriginal transversesOriginal pivotDerivativesOriginal transverseDerivativesOriginal radius factor
      radiusPositive factorOriginal defined ranges initial terminal values floors floorPositive floorLe
      scalar programs admitted common commonAdmitted observations = (observations.get 0).comparison.trans
      ((Purelib.Integration.Program.Comparison.geometricNamed_equivalent_of_samples_close
        (observations.get 0).geometric (observations.get 1).geometric allowance nonnegative paid).trans
          (observations.get 1).comparison.symm) :=
  quadratic_similarity_output_equivalent_ofObservations_original_proof positive curves spans preparations
    multiplier multiplierNonzero partials partialsOriginal pivots transverses pivotDerivatives
    transverseDerivatives pivotsOriginal transversesOriginal pivotDerivativesOriginal transverseDerivativesOriginal
    radius factor radiusPositive factorOriginal defined ranges initial terminal values floors floorPositive floorLe
    scalar programs admitted common commonAdmitted observations allowance allowanceOriginal nonnegative paid

end QuadraticSimilaritySources

end QuadraticSimilarity

end Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared
