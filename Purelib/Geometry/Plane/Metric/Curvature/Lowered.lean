module

public import Purelib.Geometry.Plane.Metric.Curvature
import Purelib.Tactic.Ring

/-! # Sectional curvature in terms of lowered connection coefficients -/

namespace Purelib.Geometry.Plane.Metric.Curvature

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)

variable {metric : Field} {partials : Field.Expressions metric}
variable {expressions : Connection.Expressions metric partials} {point : Point Rational}
variable {admitted : metric.Admitted point} {data : Field.Differential metric point admitted}
variable {retained : data.expressions = partials} {connection : Connection data}
variable {differential : Connection.Differential expressions data retained connection}

/-- Lower the sectional curvature using the same pointwise metric and connection caches.

The original first-kind variations supply the two ordered derivative
terms. The other two terms pair the retained raised and lowered
coefficients. The identity follows from the connection's metric
compatibility, torsion law and differentiated lowering law.
-/
public theorem gaussian_mul_determinant_lowered (curvature : Curvature differential) :
    let first := connection.coefficients.get 0
    let second := connection.coefficients.get 1
    let loweredFirst := connection.lowered.get 0
    let loweredSecond := connection.lowered.get 1
    curvature.gaussian * data.form.determinant =
      (Connection.firstKindDerivative data 0 0).d - (Connection.firstKindDerivative data 1 0).b +
        (first.b * loweredFirst.b + second.b * loweredSecond.b) -
        (first.d * loweredFirst.a + second.d * loweredSecond.a) := by
  let g := data.form.matrix
  let u := connection.coefficients.get 0
  let v := connection.coefficients.get 1
  let l := connection.lowered.get 0
  let m := connection.lowered.get 1
  let gx := data.first.get 0
  let gy := data.first.get 1
  let ux := (differential.derivatives.get 0).get 0
  let vx := (differential.derivatives.get 0).get 1
  let uy := (differential.derivatives.get 1).get 0
  let vy := (differential.derivatives.get 1).get 1
  have la : g.a * u.a + g.b * v.a = l.a := congrArg Matrix.a connection.lower_first
  have lb : g.a * u.b + g.b * v.b = l.b := congrArg Matrix.b connection.lower_first
  have ld : g.a * u.d + g.b * v.d = l.d := congrArg Matrix.d connection.lower_first
  have ma : g.b * u.a + g.d * v.a = m.a := by
    have lowered := congrArg Matrix.a connection.lower_second
    change g.c * u.a + g.d * v.a = m.a at lowered
    rw [show g.c = g.b from data.form.symmetric] at lowered
    exact lowered
  have mb : g.b * u.b + g.d * v.b = m.b := by
    have lowered := congrArg Matrix.b connection.lower_second
    change g.c * u.b + g.d * v.b = m.b at lowered
    rw [show g.c = g.b from data.form.symmetric] at lowered
    exact lowered
  have compat := connection.metric_compatibility
  have gxa : gx.a = 2 * l.a := by
    have entry : gx.a = 2 * (g.a * u.a + g.b * v.a) := compat.1
    rw [la] at entry
    exact entry
  have gxb : gx.b = m.a + l.b := by
    have entry : gx.b = (g.b * u.a + g.d * v.a) + (g.a * u.b + g.b * v.b) := compat.2.1
    rw [ma, lb] at entry
    exact entry
  have gya : gy.a = 2 * l.b := by
    have entry : gy.a = 2 * (g.a * u.b + g.b * v.b) := compat.2.2.2.1
    rw [lb] at entry
    exact entry
  have gyb : gy.b = m.b + l.d := by
    have entry : gy.b = (g.b * u.b + g.d * v.b) + (g.a * u.d + g.b * v.d) := compat.2.2.2.2.1
    rw [mb, ld] at entry
    exact entry
  have loweredX := congrArg Matrix.d (differential.lowered_derivative_first 0)
  change (g.a * ux.d + g.b * vx.d) + (gx.a * u.d + gx.b * v.d) =
    (Connection.firstKindDerivative data 0 0).d at loweredX
  have loweredY := congrArg Matrix.b (differential.lowered_derivative_first 1)
  change (g.a * uy.b + g.b * vy.b) + (gy.a * u.b + gy.b * v.b) =
    (Connection.firstKindDerivative data 1 0).b at loweredY
  have original := curvature.gaussian_mul_determinant
  rw [curvature.matrix_eq, Curvature.matrixFormula, differential.forms_eq 0, differential.forms_eq 1] at original
  change curvature.gaussian * data.form.determinant =
    g.a * ((ux.d - uy.b) + ((u.a * u.d + u.b * v.d) - (u.c * u.b + u.d * v.b))) +
    g.b * ((vx.d - vy.b) + ((v.a * u.d + v.b * v.d) - (v.c * u.b + v.d * v.b))) at original
  rw [show u.c = u.b from connection.torsion_free 0,
    show v.c = v.b from connection.torsion_free 1] at original
  change _ = (Connection.firstKindDerivative data 0 0).d - (Connection.firstKindDerivative data 1 0).b +
    (u.b * l.b + v.b * m.b) - (u.d * l.a + v.d * m.a)
  calc
    _ = (g.a * ux.d + g.b * vx.d) - (g.a * uy.b + g.b * vy.b) +
        l.a * u.d + l.b * v.d - l.b * u.b - l.d * v.b := by
      rw [original, ← la, ← lb, ← ld]
      ring1
    _ = ((g.a * ux.d + g.b * vx.d) + (gx.a * u.d + gx.b * v.d)) -
        ((g.a * uy.b + g.b * vy.b) + (gy.a * u.b + gy.b * v.b)) +
        (u.b * l.b + v.b * m.b) - (u.d * l.a + v.d * m.a) := by
      rw [gxa, gxb, gya, gyb]
      ring1
    _ = _ := by rw [loweredX, loweredY]

end Purelib.Geometry.Plane.Metric.Curvature
