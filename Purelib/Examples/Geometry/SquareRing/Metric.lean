module

public import Purelib.Examples.Geometry.SquareRing
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Metric
public import Purelib.Geometry.Plane.Metric.Field.Constant
public import Purelib.Geometry.Plane.Metric.Euclidean
import Purelib.Geometry.Plane.Point.Basic
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Flat and variable rational metrics on the original square ring -/

namespace Purelib.Examples.Geometry.SquareRing.Metric

open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Field Gram)
open Purelib.Geometry.Surfaces.Atlas (GraphStrip)
open Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs (MetricAdmission MetricFloor)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Multivariate (RationalFunction)

/-- The constant Euclidean field on the full plane. -/
@[expose] public def euclidean : Field := Field.constant Gram.euclidean

/-- The original polynomial coefficient of the varying metric. -/
@[expose] public def upper : Sparse Rational 2 :=
  Sparse.add (Sparse.constant 1) (Sparse.mul (Sparse.constant (1 / 4)) (Sparse.atom 0))

/-- The diagonal field with coefficients one and one plus a quarter of the horizontal coordinate. -/
@[expose] public def varying : Field := ⟨.constant 1, .constant 0, .ofPolynomial upper⟩

/-- A unit-valued function supplies floor one on the original strip. -/
private def unitFloor {strip : GraphStrip} {read : Point Rational → Rational}
    (unit : ∀ point, read point = 1) : MetricFloor strip read :=
  ⟨1, by decide +kernel, fun point _ => (unit point).symm ▸ Basic.le_refl _⟩

/-- A literal unit denominator has squared floor one throughout the original strip. -/
private def denominatorFloor {strip : GraphStrip} (input : RationalFunction 2)
    (unit : input.denominator = Sparse.constant 1) :
    MetricFloor strip (fun point => input.denominator.eval point.environment ^ 2) :=
  unitFloor fun point => by
    rw [unit, Sparse.eval_constant]
    decide +kernel

/-- The original constant Euclidean field has unit floors on any supplied strip. -/
public def admitEuclidean (strip : GraphStrip) : MetricAdmission strip euclidean :=
  ⟨denominatorFloor _ rfl, denominatorFloor _ rfl, denominatorFloor _ rfl,
    unitFloor (fun point => congrArg (fun form : Gram Rational => form.matrix.a)
      (Field.constant_formAt Gram.euclidean point)),
    unitFloor (fun point => (congrArg (fun form : Gram Rational => form.determinant)
      (Field.constant_formAt Gram.euclidean point)).trans (by decide +kernel))⟩

/-- Each original square-ring bank admits the same constant Euclidean field. -/
public def euclideanAdmission (bank : Fin 8) : MetricAdmission (strips bank) euclidean :=
  admitEuclidean (strips bank)

/-- The varying field reads the original affine Gram matrix in physical coordinates. -/
public theorem varying_formAt (point : Point Rational) :
    varying.formAt point = Gram.ofCoefficients 1 0 (1 + (1 / 4) * point.x) := by
  dsimp only [Field.formAt, varying, upper]
  rw [RationalFunction.eval_constant, RationalFunction.eval_constant, RationalFunction.eval_ofPolynomial,
    Sparse.eval_add, Sparse.eval_mul, Sparse.eval_constant, Sparse.eval_constant, Sparse.eval_atom,
    Point.environment_zero]

/-- The varying field has determinant one plus a quarter of the horizontal coordinate. -/
public theorem varying_determinant (point : Point Rational) :
    (varying.formAt point).determinant = 1 + (1 / 4) * point.x := by
  rw [varying_formAt, Gram.ofCoefficients_determinant]
  ring1

/-- A strip in the closed right half-plane admits the original varying field. -/
public def admitVarying (strip : GraphStrip)
    (horizontal : ∀ point, strip.Contains point → 0 ≤ point.x) : MetricAdmission strip varying :=
  ⟨denominatorFloor _ rfl, denominatorFloor _ rfl, denominatorFloor _ rfl,
    unitFloor (fun point => congrArg (fun form : Gram Rational => form.matrix.a) (varying_formAt point)),
    ⟨1, by decide +kernel, fun point inside => by
      change 1 ≤ (varying.formAt point).determinant
      rw [varying_determinant]
      have ordered := Arithmetic.add_le_add_direct (Basic.le_refl (1 : Rational))
        (Arithmetic.mul_nonneg_direct (by decide +kernel : (0 : Rational) ≤ 1 / 4) (horizontal point inside))
      rwa [show (1 : Rational) + 0 = 1 by decide +kernel] at ordered⟩⟩

/-- Each original square-ring bank admits the same varying field. -/
public def varyingAdmission (bank : Fin 8) : MetricAdmission (strips bank) varying :=
  admitVarying (strips bank) fun point inside => horizontal_nonnegative ((covers point).mpr ⟨bank, inside⟩)

end Purelib.Examples.Geometry.SquareRing.Metric
