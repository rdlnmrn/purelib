module

public import Purelib.Geometry.Plane.Metric.Field.Denominator
import Purelib.Data.Rat.Bounds.Abs
public import Purelib.Data.Rat.Interval.Basic
import Purelib.Geometry.Plane.Metric.Connection.Expressions

/-! # Shared metric coefficient ceilings for the original chart's covariant angular reading -/

namespace Purelib.Geometry.Plane.Metric.Field.Admission

open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Connection)
open Purelib.Geometry.Plane.Point (environment)
open Purelib.Geometry.Plane.Metric (Field)
open Purelib.Geometry.Rational (Box)

variable {domain : Point Rational → Prop} {metric : Field} {partials : Field.Expressions metric}

set_option genInjectivity false in
/-- Retain original metric row, row derivative, determinant derivative and trace ceilings on an admitted domain.

The same domain admission serves every curve. At an admitted point the
ceilings pay the actual metrics and partials without a new metric model.
-/
public structure AngularCeilings (_admission : Admission metric domain) where
  /-- The magnitude bound of the first metric row. -/
  row : Rational
  /-- The magnitude bound of both partials of the first metric row. -/
  derivative : Rational
  /-- The magnitude bound of both original determinant partials. -/
  determinantDerivative : Rational
  /-- The trace ceiling on the positive original metric. -/
  trace : Rational
  /-- The exact retained original metric and its partials read these domain magnitudes. -/
  paid : ∀ {point : Point Rational} {admitted : metric.Admitted point}
    (data : Field.Differential metric point admitted), domain point →
    (Fraction.abs data.form.matrix.a ≤ row ∧ Fraction.abs data.form.matrix.b ≤ row) ∧
      (∀ index, Fraction.abs (data.first.get index).a ≤ derivative ∧
        Fraction.abs (data.first.get index).b ≤ derivative) ∧
      (∀ index, Fraction.abs (data.determinantDerivative index) ≤ determinantDerivative) ∧
      data.form.matrix.a + data.form.matrix.d ≤ trace

/-- Compute the reusable coefficient ceilings from the literal denominators and one physical enclosing box. -/
@[noinline] public def angularCeilings (admission : Admission metric domain) (ambient : Box)
    (enclosed : ∀ point, domain point → ambient.Contains ⟨point.x, point.y⟩) : AngularCeilings admission := by
  let xx := DenominatorFloor.magnitudeCeiling (input := metric.xx) admission.xxDenominator ambient enclosed
  let xy := DenominatorFloor.magnitudeCeiling (input := metric.xy) admission.xyDenominator ambient enclosed
  let rowUpper := max xx.val xy.val
  let xxFirst := fun index => DenominatorFloor.magnitudeCeiling
    (DenominatorFloor.derivative (input := metric.xx) admission.xxDenominator index) ambient enclosed
  let xyFirst := fun index => DenominatorFloor.magnitudeCeiling
    (DenominatorFloor.derivative (input := metric.xy) admission.xyDenominator index) ambient enclosed
  let rowPartial := fun index : Fin 2 => max (xxFirst index).val (xyFirst index).val
  let derivativeUpper := max (rowPartial 0) (rowPartial 1)
  let determinantFirst := fun index => DenominatorFloor.magnitudeCeiling
    (DenominatorFloor.derivative (input := metric.determinant)
      admission.determinantDenominator index) ambient enclosed
  let determinantDerivativeUpper := max (determinantFirst 0).val (determinantFirst 1).val
  let trace := admission.traceCeiling ambient enclosed
  refine ⟨rowUpper, derivativeUpper, determinantDerivativeUpper, trace.val, ?_⟩
  intro point admitted data inside
  have component (index : Fin 2) : index = 0 ∨ index = 1 := (by decide +kernel : ∀ i : Fin 2, i = 0 ∨ i = 1) index
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [data.form_eq]
    exact ⟨(xx.property.2 point inside).trans (Basic.le_max_left _ _),
      (xy.property.2 point inside).trans (Basic.le_max_right _ _)⟩
  · intro index
    rw [data.first_original]
    have bound : rowPartial index ≤ derivativeUpper := by
      rcases component index with rfl | rfl
      · exact Basic.le_max_left _ _
      · exact Basic.le_max_right _ _
    exact ⟨((xxFirst index).property.2 point inside).trans ((Basic.le_max_left _ _).trans bound),
      ((xyFirst index).property.2 point inside).trans ((Basic.le_max_right _ _).trans bound)⟩
  · intro index
    rw [← data.determinant_derivative]
    rcases component index with rfl | rfl
    · exact ((determinantFirst 0).property.2 point inside).trans (Basic.le_max_left _ _)
    · exact ((determinantFirst 1).property.2 point inside).trans (Basic.le_max_right _ _)
  · rw [data.form_eq]
    exact trace.property.2 point inside

/-- Enclose the actual metric determinant and the common Euclidean period parameter. -/
public def determinantDomain (admission : Admission metric domain)
    (connection : Connection.Expressions metric partials) (ambient : Box)
    (enclosed : ∀ point, domain point → ambient.Contains ⟨point.x, point.y⟩) :
    {span : Interval.Bounds // 0 < span.lower ∧ span.Contains 1 ∧
      ∀ point, domain point → span.Contains (metric.formAt point).determinant} := by
  let determinant := admission.determinantDenominator.magnitudeCeiling ambient enclosed
  let lower := min admission.determinantLower 1
  let upper := max 1 determinant.val
  have oneAbove : lower ≤ 1 := Basic.min_le_right _ _
  have oneBelow : 1 ≤ upper := Basic.le_max_left _ _
  let span : Interval.Bounds := ⟨lower, upper, oneAbove.trans oneBelow⟩
  refine ⟨span, Basic.lt_min admission.determinant.property.1 (by decide +kernel), ⟨oneAbove, oneBelow⟩, ?_⟩
  intro point inside
  have admitted := admission.admitted point inside
  have value : metric.determinant.eval (environment point) = (metric.formAt point).determinant :=
    (congrArg (fun expression => expression.eval (environment point)) connection.determinant_eq).symm.trans
      (connection.determinant_eval point admitted.1)
  refine ⟨(Basic.min_le_left _ _).trans (admission.determinant.property.2 point inside), ?_⟩
  calc
    _ = Fraction.abs ((metric.formAt point).determinant) := (Bounds.Abs.abs_of_nonnegative admitted.2.2.le).symm
    _ = Fraction.abs (metric.determinant.eval (environment point)) := congrArg Fraction.abs value.symm
    _ ≤ determinant.val := determinant.property.2 point inside
    _ ≤ upper := Basic.le_max_right _ _

end Purelib.Geometry.Plane.Metric.Field.Admission
