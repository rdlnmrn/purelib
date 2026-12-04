module

public import Purelib.Geometry.Surfaces.Implicit.Jet.Transversal
public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Secants
public import Purelib.Data.Rat.Interval.Arithmetic
public import Purelib.Data.Rat.Interval.Arithmetic.Width
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Signed comparison of the actual corrected tangents and their horizontal Jacobian -/

namespace Purelib.Geometry.Surfaces.Implicit.Transversal

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Interval.Arithmetic (add add_contains constant scale scale_contains sub sub_contains)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3

/-- A vector product with an original signed coordinate interval on one side. -/
private def dotInterval (exactVector : Vector3 Rational) (range : Fin 3 → Bounds) : Bounds :=
  add (add (scale exactVector.t (range 0)) (scale exactVector.r (range 1))) (scale exactVector.s (range 2))

/-- The signed dot interval retains the whole cancellation of the original coordinate sum. -/
private theorem dotInterval_contains (exactVector value : Vector3 Rational) (range : Fin 3 → Bounds)
    (inside : ∀ axis, (range axis).Contains (spatialCoordinate value axis)) :
    (dotInterval exactVector range).Contains (exactVector.dot value) :=
  add_contains _ _ (add_contains _ _ (scale_contains _ _ (inside 0)) (scale_contains _ _ (inside 1)))
    (scale_contains _ _ (inside 2))

/-- Expand a dot-product difference into movement of its original two factors. -/
private theorem dotDifference_eq (g₁ g₂ v₁ v₂ : Vector3 Rational) :
    g₂.dot v₂ - g₁.dot v₁ = g₂.dot (v₂.sub v₁) + v₁.dot (g₂.sub g₁) := by
  unfold Vector3.dot Vector3.sub
  ring1

/-- Use the original two denominators to normalize the signed numerator and denominator changes. -/
private theorem signedQuotientChange_eq (first last lower upper : Rational) (hLower : lower ≠ 0)
    (hUpper : upper ≠ 0) :
    upper⁻¹ * ((last - first) - (first / lower) * (upper - lower)) = last / upper - first / lower := by
  let ratio := first / lower
  have original : ratio * lower = first := Fraction.Field.div_mul_cancel_of_ne _ _ hLower
  have numerator : (last - first) - ratio * (upper - lower) = last - ratio * upper := by
    rw [← original]
    ring1
  change upper⁻¹ * ((last - first) - ratio * (upper - lower)) = last / upper - ratio
  rw [numerator]
  apply Fraction.Field.mul_right_cancel_of_ne hUpper
  calc
    _ = (upper⁻¹ * upper) * (last - ratio * upper) := by ring1
    _ = last - ratio * upper := by rw [Fraction.Field.inv_mul_cancel _ hUpper, Fraction.Field.one_mul]
    _ = (last / upper) * upper - ratio * upper := by rw [Fraction.Field.div_mul_cancel_of_ne _ _ hUpper]
    _ = _ := by ring1

/-- The exact initial projection coefficient and signed pair intervals pay the actual quotient change. -/
private def quotientChange (g₁ g₂ d₁ d₂ v₁ : Vector3 Rational) (gradients directions : Fin 3 → Bounds) :
    Bounds :=
  let q₁ := g₁.dot v₁ / g₁.dot d₁
  let numerator := add (dotInterval g₂ directions) (dotInterval v₁ gradients)
  let denominator := add (constant (g₂.dot (d₂.sub d₁))) (dotInterval d₁ gradients)
  scale ((g₂.dot d₂)⁻¹) (sub numerator (scale q₁ denominator))

/-- Transport the two original signed changes through the two positive or nonzero original pivots. -/
private theorem quotientChange_contains (g₁ g₂ d₁ d₂ v₁ v₂ : Vector3 Rational)
    (gradients directions : Fin 3 → Bounds) (firstPivot : g₁.dot d₁ ≠ 0) (lastPivot : g₂.dot d₂ ≠ 0)
    (grad : ∀ axis, (gradients axis).Contains (spatialCoordinate (g₂.sub g₁) axis))
    (direction : ∀ axis, (directions axis).Contains (spatialCoordinate (v₂.sub v₁) axis)) :
    (quotientChange g₁ g₂ d₁ d₂ v₁ gradients directions).Contains
      (g₂.dot v₂ / g₂.dot d₂ - g₁.dot v₁ / g₁.dot d₁) := by
  let q₁ := g₁.dot v₁ / g₁.dot d₁
  have numerator : (add (dotInterval g₂ directions) (dotInterval v₁ gradients)).Contains
      (g₂.dot v₂ - g₁.dot v₁) := by
    rw [dotDifference_eq]
    exact add_contains _ _ (dotInterval_contains _ _ _ direction) (dotInterval_contains _ _ _ grad)
  have denominator : (add (constant (g₂.dot (d₂.sub d₁))) (dotInterval d₁ gradients)).Contains
      (g₂.dot d₂ - g₁.dot d₁) := by
    rw [dotDifference_eq]
    exact add_contains _ _ ⟨le_rfl, le_rfl⟩ (dotInterval_contains _ _ _ grad)
  have corrected := sub_contains numerator (scale_contains q₁ _ denominator)
  have read := signedQuotientChange_eq (g₁.dot v₁) (g₂.dot v₂) (g₁.dot d₁) (g₂.dot d₂)
    firstPivot lastPivot
  exact read ▸ (scale_contains ((g₂.dot d₂)⁻¹) _ corrected)

/-- Enclose the signed coordinate change between two original gradient-corrected tangents.

The signed gradient and uncorrected tangent differences are the supplied
paid intervals. The exact directions and original transversal pivots
keep their original values in the quotient comparison.
-/
public def tangentDifference (g₁ g₂ d₁ d₂ v₁ : Vector3 Rational) (gradients directions : Fin 3 → Bounds) :
    Fin 3 → Bounds :=
  let q₁ := g₁.dot v₁ / g₁.dot d₁
  let quotient := quotientChange g₁ g₂ d₁ d₂ v₁ gradients directions
  fun axis => sub (directions axis)
    (add (constant (q₁ * spatialCoordinate (d₂.sub d₁) axis)) (scale (spatialCoordinate d₂ axis) quotient))

/-- Every signed component covers the true difference of the two actual corrected tangents. -/
public theorem tangentDifference_contains (g₁ g₂ d₁ d₂ v₁ v₂ : Vector3 Rational)
    (gradients directions : Fin 3 → Bounds) (firstPivot : g₁.dot d₁ ≠ 0) (lastPivot : g₂.dot d₂ ≠ 0)
    (grad : ∀ axis, (gradients axis).Contains (spatialCoordinate (g₂.sub g₁) axis))
    (direction : ∀ axis, (directions axis).Contains (spatialCoordinate (v₂.sub v₁) axis)) (axis : Fin 3) :
    (tangentDifference g₁ g₂ d₁ d₂ v₁ gradients directions axis).Contains
      (spatialCoordinate ((tangent g₂ d₂ v₂).sub (tangent g₁ d₁ v₁)) axis) := by
  let q₁ := g₁.dot v₁ / g₁.dot d₁
  let q₂ := g₂.dot v₂ / g₂.dot d₂
  have quotient := quotientChange_contains g₁ g₂ d₁ d₂ v₁ v₂ gradients directions firstPivot lastPivot grad direction
  have correction := add_contains _ _
    (show (constant (q₁ * spatialCoordinate (d₂.sub d₁) axis)).Contains _ from ⟨le_rfl, le_rfl⟩)
    (scale_contains (spatialCoordinate d₂ axis) _ quotient)
  have exactSign : spatialCoordinate (v₂.sub v₁) axis -
      (q₁ * spatialCoordinate (d₂.sub d₁) axis + spatialCoordinate d₂ axis * (q₂ - q₁)) =
      spatialCoordinate ((tangent g₂ d₂ v₂).sub (tangent g₁ d₁ v₁)) axis := by
    rw [tangent_eq, tangent_eq]
    have axes : ∀ index : Fin 3, index = 0 ∨ index = 1 ∨ index = 2 := by decide +kernel
    have subtract (a b : Vector3 Rational) :
        spatialCoordinate (a.sub b) axis = spatialCoordinate a axis - spatialCoordinate b axis := by
      rcases axes axis with rfl | rfl | rfl <;> rfl
    have scaled (a : Vector3 Rational) (factor : Rational) :
        spatialCoordinate (a.scale factor) axis = factor * spatialCoordinate a axis := by
      rcases axes axis with rfl | rfl | rfl <;> rfl
    repeat rw [subtract]
    rw [scaled, scaled]
    unfold q₁ q₂
    ring1
  exact exactSign ▸ (sub_contains (direction axis) correction)

/-- The two original signed tangent changes give a signed horizontal determinant difference. -/
public def horizontalDifference (firstBefore secondAfter : Vector3 Rational)
    (firstChange secondChange : Fin 3 → Bounds) : Bounds :=
  add (sub (scale secondAfter.r (firstChange 0)) (scale secondAfter.t (firstChange 1)))
    (sub (scale firstBefore.t (secondChange 1)) (scale firstBefore.r (secondChange 0)))

/-- The determinant difference is paid before taking an absolute value. -/
public theorem horizontalDifference_contains (u₁ u₂ v₁ v₂ : Vector3 Rational)
    (firstChange secondChange : Fin 3 → Bounds)
    (first : ∀ axis, (firstChange axis).Contains (spatialCoordinate (u₂.sub u₁) axis))
    (second : ∀ axis, (secondChange axis).Contains (spatialCoordinate (v₂.sub v₁) axis)) :
    (horizontalDifference u₁ v₂ firstChange secondChange).Contains
      ((u₂.t * v₂.r - v₂.t * u₂.r) - (u₁.t * v₁.r - v₁.t * u₁.r)) := by
  have inside := add_contains _ _
    (sub_contains (scale_contains v₂.r _ (first 0)) (scale_contains v₂.t _ (first 1)))
    (sub_contains (scale_contains u₁.t _ (second 1)) (scale_contains u₁.r _ (second 0)))
  have read : (v₂.r * (u₂.t - u₁.t) - v₂.t * (u₂.r - u₁.r)) +
      (u₁.t * (v₂.r - v₁.r) - u₁.r * (v₂.t - v₁.t)) =
      (u₂.t * v₂.r - v₂.t * u₂.r) - (u₁.t * v₁.r - v₁.t * u₁.r) := by ring1
  exact read ▸ inside

/-- The three retained signed changes pay the actual normalized cross-product coefficient.

The signed numerator uses one determinant term per changing vector. The
quadrance change is the signed gradient change paired with the sum of its
original endpoints. The original gradient quadrances normalize the result. -/
public def signedFrameAreaDifference (g₁ g₂ u₁ v₁ v₂ : Vector3 Rational)
    (gradientChange firstChange secondChange : Fin 3 → Bounds) : Bounds :=
  let numerator := add
    (add (dotInterval (v₂.cross g₂) firstChange) (dotInterval (g₂.cross u₁) secondChange))
    (dotInterval (u₁.cross v₁) gradientChange)
  let denominator := dotInterval (g₂.add g₁) gradientChange
  let initial := (u₁.cross v₁).dot g₁ / g₁.quadrance
  scale g₂.quadrance⁻¹ (sub numerator (scale initial denominator))

/-- The signed interval contains the change between the two exact normalized cross products. -/
public theorem signedFrameAreaDifference_contains (g₁ g₂ u₁ u₂ v₁ v₂ : Vector3 Rational)
    (gradientChange firstChange secondChange : Fin 3 → Bounds)
    (firstRegular : g₁.quadrance ≠ 0) (lastRegular : g₂.quadrance ≠ 0)
    (grad : ∀ axis, (gradientChange axis).Contains (spatialCoordinate (g₂.sub g₁) axis))
    (first : ∀ axis, (firstChange axis).Contains (spatialCoordinate (u₂.sub u₁) axis))
    (second : ∀ axis, (secondChange axis).Contains (spatialCoordinate (v₂.sub v₁) axis)) :
    (signedFrameAreaDifference g₁ g₂ u₁ v₁ v₂ gradientChange firstChange secondChange).Contains
      ((u₂.cross v₂).dot g₂ / g₂.quadrance - (u₁.cross v₁).dot g₁ / g₁.quadrance) := by
  let firstNumerator := (u₁.cross v₁).dot g₁
  let lastNumerator := (u₂.cross v₂).dot g₂
  have numerator : (add (add (dotInterval (v₂.cross g₂) firstChange)
      (dotInterval (g₂.cross u₁) secondChange)) (dotInterval (u₁.cross v₁) gradientChange)).Contains
      (lastNumerator - firstNumerator) := by
    have components := add_contains _ _ (add_contains _ _
      (dotInterval_contains (v₂.cross g₂) _ _ first) (dotInterval_contains (g₂.cross u₁) _ _ second))
      (dotInterval_contains (u₁.cross v₁) _ _ grad)
    have split : (v₂.cross g₂).dot (u₂.sub u₁) + (g₂.cross u₁).dot (v₂.sub v₁) +
        (u₁.cross v₁).dot (g₂.sub g₁) = lastNumerator - firstNumerator := by
      unfold firstNumerator lastNumerator Vector3.dot Vector3.cross Vector3.sub
      ring1
    exact split ▸ components
  have denominator : (dotInterval (g₂.add g₁) gradientChange).Contains (g₂.quadrance - g₁.quadrance) := by
    have split : (g₂.add g₁).dot (g₂.sub g₁) = g₂.quadrance - g₁.quadrance := by
      unfold Vector3.quadrance Vector3.dot Vector3.add Vector3.sub
      ring1
    exact split ▸ dotInterval_contains _ _ _ grad
  have paid := scale_contains g₂.quadrance⁻¹ _
    (sub_contains numerator (scale_contains (firstNumerator / g₁.quadrance) _ denominator))
  exact signedQuotientChange_eq firstNumerator lastNumerator _ _ firstRegular lastRegular ▸ paid

/-- Taking the rational absolute value does not increase a difference. -/
private theorem abs_sub_abs_le (first last : Rational) :
    Fraction.abs (Fraction.abs last - Fraction.abs first) ≤ Fraction.abs (last - first) := by
  have forward := Bounds.Abs.abs_add_le_direct (last - first) first
  have backward := Bounds.Abs.abs_add_le_direct (first - last) last
  rw [show last - first + first = last by ring1] at forward
  rw [show first - last + last = first by ring1, Bounds.Abs.abs_sub_comm_direct first last] at backward
  change max (Fraction.abs last - Fraction.abs first) (-(Fraction.abs last - Fraction.abs first)) ≤ _
  rw [show -(Fraction.abs last - Fraction.abs first) = Fraction.abs first - Fraction.abs last by ring1]
  exact Basic.max_le (Arithmetic.sub_le_iff_le_add_direct.mpr forward)
    (Arithmetic.sub_le_iff_le_add_direct.mpr backward)

/-- Dividing by an original positive quadrance preserves the numerator's absolute value. -/
private theorem abs_div_positive (value denominator : Rational) (positive : 0 < denominator) :
    Fraction.abs (value / denominator) = Fraction.abs value / denominator := by
  rw [Fraction.Field.div_eq_mul_inv_direct value, Fraction.Field.div_eq_mul_inv_direct (Fraction.abs value),
    Bounds.Abs.abs_mul_direct, Bounds.Abs.abs_of_nonnegative (Field.inv_pos_direct positive).le]

/-- The signed paired enclosure bounds the actual nonnegative common-frame area change.

Both positive denominators are the exact quadrances of the original
gradients. Only the paired coordinate intervals pay the numerator and
quadrance changes. -/
public theorem correctedFrameArea_gap_le (g₁ g₂ u₁ u₂ v₁ v₂ : Vector3 Rational)
    (gradientChange firstChange secondChange : Fin 3 → Bounds)
    (firstPositive : 0 < g₁.quadrance) (lastPositive : 0 < g₂.quadrance)
    (grad : ∀ axis, (gradientChange axis).Contains (spatialCoordinate (g₂.sub g₁) axis))
    (first : ∀ axis, (firstChange axis).Contains (spatialCoordinate (u₂.sub u₁) axis))
    (second : ∀ axis, (secondChange axis).Contains (spatialCoordinate (v₂.sub v₁) axis)) :
    Fraction.abs (Fraction.abs ((u₂.cross v₂).dot g₂) / g₂.quadrance -
        Fraction.abs ((u₁.cross v₁).dot g₁) / g₁.quadrance) ≤
      (signedFrameAreaDifference g₁ g₂ u₁ v₁ v₂ gradientChange firstChange secondChange).magnitude := by
  rw [← abs_div_positive _ _ lastPositive, ← abs_div_positive _ _ firstPositive]
  exact (abs_sub_abs_le _ _).trans (Bounds.abs_le_magnitude
    (signedFrameAreaDifference_contains g₁ g₂ u₁ u₂ v₁ v₂ gradientChange firstChange secondChange
      firstPositive.ne' lastPositive.ne' grad first second))

end Purelib.Geometry.Surfaces.Implicit.Transversal
