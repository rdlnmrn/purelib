module

public import Purelib.Geometry.Plane.Metric.Connection.Scaled.Conformal
public import Purelib.Geometry.Plane.Metric.Connection.Conformal.Square
public import Purelib.Geometry.Plane.RationalForm.Curve
public import Purelib.Integration.Program.Gaussian.Admission
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-!
# Scaled forms of the original rational square-conformal metric

The original scale, metric partials, connection differential and scaled form
bank remain the same owners. The genuine product-rule half-slope reads the
normalized square-conformal angular coefficient, including along a supplied
original curve and its retained quotient differential.
-/

public section

namespace Purelib.Geometry.Plane.Metric.Connection.Scaled.Conformal.Square

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.Geometry.Plane.Metric.Connection
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Geometry.Plane.Metric renaming Gram → GramForm
open Purelib.LinearAlgebra.Coordinates2 (Matrix)

variable {scale : RationalFunction 2}
variable {partials : Field.Expressions (Field.conformal (RationalFunction.mul scale scale))}
variable {connection : Connection.Expressions (Field.conformal (RationalFunction.mul scale scale)) partials}
variable {curvature : Curvature.Expressions connection}
variable {factor : Field.DeterminantFactor.Factorization (Field.conformal (RationalFunction.mul scale scale)) 1
  (RationalFunction.mul scale scale)}
variable {point : Point Rational}
variable {admitted : (Field.conformal (RationalFunction.mul scale scale)).Admitted point}
variable {data : Field.Differential (Field.conformal (RationalFunction.mul scale scale)) point admitted}
variable {retained : data.expressions = partials} {pointConnection : Connection data}

/-- The same supplied scaled forms contract to the original square-conformal angular coefficient.

The actual scale must be defined and nonzero at the retained metric point.
The original squared density and genuine derivative caches determine the
half-logarithmic slopes; no form equality or differential identity is assumed.
-/
theorem value (differential : Differential connection data retained pointConnection)
    (scaled : Scaled curvature factor) (velocity : Point Rational)
    (defined : scale.Defined (Point.environment point))
    (nonzero : scale.eval (Point.environment point) ≠ 0) :
    RationalForm.value scaled.forms point velocity = Conformal.Square.angular scale point velocity := by
  dsimp only [RationalForm.value]
  rewrite [Scaled.Conformal.forms differential scaled 0, Scaled.Conformal.forms differential scaled 1,
    Connection.Conformal.forms differential 0, Connection.Conformal.forms differential 1]
  simp only [-eq_self, -iff_self,
    ite_eq_left (show (0 : Fin 2).val = 0 from rfl), ite_eq_right (by decide : (1 : Fin 2).val ≠ 0)]
  rewrite [Conformal.Square.slope scale point 0 defined nonzero,
    Conformal.Square.slope scale point 1 defined nonzero]
  dsimp only [Conformal.Square.angular]
  simp only [Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- The same original curve coefficient reads its actual square-conformal connection contraction.

The point equality adopts the original metric cache at the same actual
curve position. The supplied quotient differential and scaled form bank
remain unchanged; no replacement curve, metric or derivative is constructed.
-/
theorem coefficient (differential : Differential connection data retained pointConnection)
    (scaled : Scaled curvature factor) (curve : RationalCurve) (source : curve.Differential) (time : Rational)
    (point_eq : point = ⟨(curve.point time).re, (curve.point time).im⟩)
    (defined : scale.Defined (Point.environment point))
    (nonzero : scale.eval (Point.environment point) ≠ 0) :
    RationalForm.coefficient scaled.forms curve source time =
      (⟨Conformal.Square.curveAngular scale source time, 0⟩ : Canonical) := by
  let velocity : Point Rational := ⟨(source.tangent time).re, (source.tangent time).im⟩
  change (⟨RationalForm.value scaled.forms ⟨(curve.point time).re, (curve.point time).im⟩ velocity, 0⟩ : Canonical) =
    ⟨Conformal.Square.angular scale ⟨(curve.point time).re, (curve.point time).im⟩ velocity, 0⟩
  exact (congrArg (fun position : Point Rational =>
    (⟨RationalForm.value scaled.forms position velocity, 0⟩ : Canonical)) point_eq.symm).trans
      ((congrArg (fun scalar : Rational => (⟨scalar, 0⟩ : Canonical))
        (value differential scaled velocity defined nonzero)).trans
          (congrArg (fun position : Point Rational =>
            (⟨Conformal.Square.angular scale position velocity, 0⟩ : Canonical)) point_eq))

/-- The same supplied scaled-form source admits the physical normalized square-conformal connection coefficient.

Every unit-time proof consumes the original numeric metric, connection and
differentiated connection objects with their retained expression equation.
The coefficient law derives the admission without constructing any numeric
cache or replacing the source program or its original cells.
-/
theorem admits (scaled : Scaled curvature factor) (curve : RationalCurve) (source : curve.Differential)
    (program : RefinementProgram)
    (pointAdmitted : ∀ time : Rational, 0 ≤ time → time ≤ 1 →
      (Field.conformal (RationalFunction.mul scale scale)).Admitted
        ⟨(curve.point time).re, (curve.point time).im⟩)
    (pointData : ∀ time (lower : 0 ≤ time) (upper : time ≤ 1),
      Field.Differential (Field.conformal (RationalFunction.mul scale scale))
        ⟨(curve.point time).re, (curve.point time).im⟩ (pointAdmitted time lower upper))
    (pointRetained : ∀ time lower upper, (pointData time lower upper).expressions = partials)
    (pointConnections : ∀ time lower upper, Connection (pointData time lower upper))
    (pointDifferentials : ∀ time lower upper,
      Differential connection (pointData time lower upper) (pointRetained time lower upper)
        (pointConnections time lower upper))
    (defined : ∀ time : Rational, 0 ≤ time → time ≤ 1 →
      scale.Defined (Point.environment (⟨(curve.point time).re, (curve.point time).im⟩ : Point Rational)))
    (nonzero : ∀ time : Rational, 0 ≤ time → time ≤ 1 →
      scale.eval (Point.environment (⟨(curve.point time).re, (curve.point time).im⟩ : Point Rational)) ≠ 0)
    (admitted : program.Admits (RationalForm.coefficient scaled.forms curve source)) :
    program.Admits (fun time => (⟨Conformal.Square.curveAngular scale source time, 0⟩ : Canonical)) := by
  apply admitted.congr
  intro time lower upper
  exact coefficient (pointDifferentials time lower upper) scaled curve source time rfl
    (defined time lower upper) (nonzero time lower upper)

/-- A retained physical angular source admits the same original scaled connection form along its actual curve.

The supplied numeric caches identify the original metric, connection and
curve points. Their existing coefficient law transports the admission in
the reverse direction without rebuilding a program, curve or derivative.
-/
theorem admits_of_angular (scaled : Scaled curvature factor) (curve : RationalCurve)
    (source : curve.Differential) (program : RefinementProgram)
    (pointAdmitted : ∀ time : Rational, 0 ≤ time → time ≤ 1 →
      (Field.conformal (RationalFunction.mul scale scale)).Admitted
        ⟨(curve.point time).re, (curve.point time).im⟩)
    (pointData : ∀ time (lower : 0 ≤ time) (upper : time ≤ 1),
      Field.Differential (Field.conformal (RationalFunction.mul scale scale))
        ⟨(curve.point time).re, (curve.point time).im⟩ (pointAdmitted time lower upper))
    (pointRetained : ∀ time lower upper, (pointData time lower upper).expressions = partials)
    (pointConnections : ∀ time lower upper, Connection (pointData time lower upper))
    (pointDifferentials : ∀ time lower upper,
      Differential connection (pointData time lower upper) (pointRetained time lower upper)
        (pointConnections time lower upper))
    (defined : ∀ time : Rational, 0 ≤ time → time ≤ 1 →
      scale.Defined (Point.environment (⟨(curve.point time).re, (curve.point time).im⟩ : Point Rational)))
    (nonzero : ∀ time : Rational, 0 ≤ time → time ≤ 1 →
      scale.eval (Point.environment (⟨(curve.point time).re, (curve.point time).im⟩ : Point Rational)) ≠ 0)
    (admitted : program.Admits
      (fun time => (⟨Conformal.Square.curveAngular scale source time, 0⟩ : Canonical))) :
    program.Admits (RationalForm.coefficient scaled.forms curve source) := by
  apply admitted.congr
  intro time lower upper
  exact (coefficient (pointDifferentials time lower upper) scaled curve source time rfl
    (defined time lower upper) (nonzero time lower upper)).symm

namespace Gram

variable {form : GramForm Rational} {scale : RationalFunction 2}
variable {partials : Field.Expressions (Field.conformalGram form (RationalFunction.mul scale scale))}
variable {connection : Connection.Expressions (Field.conformalGram form (RationalFunction.mul scale scale)) partials}
variable {curvature : Curvature.Expressions connection}
variable {factor : Field.DeterminantFactor.Factorization
  (Field.conformalGram form (RationalFunction.mul scale scale)) form.determinant (RationalFunction.mul scale scale)}
variable {point : Point Rational}
variable {admitted : (Field.conformalGram form (RationalFunction.mul scale scale)).Admitted point}
variable {data : Field.Differential (Field.conformalGram form (RationalFunction.mul scale scale)) point admitted}
variable {retained : data.expressions = partials} {pointConnection : Connection data}

/-- The same supplied scaled form bank reads the fixed-Gram determinant-parameter connection coefficient.

The original density is the actual scale square and the retained parameter
is the original constant Gram determinant. Its first coefficient cancels
against the same genuine connection contraction; no physical area root,
source equality or connection coefficient is supplied as a premise.
-/
theorem value (differential : Differential connection data retained pointConnection)
    (scaled : Scaled curvature factor) (positive : form.Positive) (velocity : Point Rational)
    (defined : scale.Defined (Point.environment point)) (nonzero : scale.eval (Point.environment point) ≠ 0) :
    RationalForm.value scaled.forms point velocity = Conformal.Square.Gram.angular form scale point velocity := by
  let scalar := scale.eval (Point.environment point)
  let ratio := (scalar * scalar) / ((scalar * scalar) * form.matrix.a)
  have squareNonzero := Fraction.Field.mul_ne_zero_direct nonzero nonzero
  have cancel : ratio * form.matrix.a = 1 := by
    change ((scalar * scalar) * ((scalar * scalar) * form.matrix.a)⁻¹) * form.matrix.a = 1
    rewrite [Fraction.Field.inv_mul_direct]
    calc
      _ = ((scalar * scalar) * (scalar * scalar)⁻¹) * (form.matrix.a * form.matrix.a⁻¹) := by ring1
      _ = 1 := by
        rewrite [Fraction.Field.mul_inv_cancel _ squareNonzero,
          Fraction.Field.mul_inv_cancel _ positive.1.ne', Fraction.Field.mul_one_direct]
        rfl
  have firstCoefficient : data.form.matrix.a = (scalar * scalar) * form.matrix.a := by
    rewrite [data.form_eq, Field.ConformalGram.formAt, RationalFunction.eval_mul]
    rfl
  have actual := congrArg Matrix.c
    (Conformal.Square.Gram.along pointConnection positive velocity defined nonzero)
  have contraction : (differential.forms.get 0).c * velocity.x +
      (differential.forms.get 1).c * velocity.y =
        form.matrix.a * Conformal.Square.Gram.angular form scale point velocity := by
    rewrite [differential.forms_eq, differential.forms_eq]
    apply (show _ = (pointConnection.along velocity).c by
      dsimp only [Connection.along, Matrix.add, Matrix.scalarScale]
      ring1).trans actual
  dsimp only [RationalForm.value]
  rewrite [scaled.forms_eval (differential := differential), scaled.forms_eval (differential := differential),
    RationalFunction.eval_mul, firstCoefficient]
  change velocity.x * (ratio * (differential.forms.get 0).c) +
    velocity.y * (ratio * (differential.forms.get 1).c) = _
  calc
    _ = ratio * ((differential.forms.get 0).c * velocity.x + (differential.forms.get 1).c * velocity.y) := by ring1
    _ = ratio * (form.matrix.a * Conformal.Square.Gram.angular form scale point velocity) :=
      congrArg (ratio * ·) contraction
    _ = (ratio * form.matrix.a) * Conformal.Square.Gram.angular form scale point velocity := by ring1
    _ = _ := by rewrite [cancel, Fraction.Field.one_mul]; rfl

/-- The actual retained curve and its genuine differential read the same fixed-Gram scaled source coefficient.

The supplied point incidence identifies the same metric/connection caches
with the original curve position. Only the existing coefficient operation
is used; no source programme, head or integral cache is constructed.
-/
theorem coefficient (differential : Differential connection data retained pointConnection)
    (scaled : Scaled curvature factor) (positive : form.Positive)
    (curve : RationalCurve) (source : curve.Differential) (time : Rational)
    (point_eq : point = ⟨(curve.point time).re, (curve.point time).im⟩)
    (defined : scale.Defined (Point.environment point)) (nonzero : scale.eval (Point.environment point) ≠ 0) :
    RationalForm.coefficient scaled.forms curve source time =
      (⟨Conformal.Square.Gram.angular form scale point
        ⟨(source.tangent time).re, (source.tangent time).im⟩, 0⟩ : Canonical) := by
  change (⟨RationalForm.value scaled.forms ⟨(curve.point time).re, (curve.point time).im⟩
    ⟨(source.tangent time).re, (source.tangent time).im⟩, 0⟩ : Canonical) = _
  rewrite [← point_eq]
  exact congrArg (fun value : Rational => (⟨value, 0⟩ : Canonical))
    (value differential scaled positive ⟨(source.tangent time).re, (source.tangent time).im⟩ defined nonzero)

end Gram

end Purelib.Geometry.Plane.Metric.Connection.Scaled.Conformal.Square
