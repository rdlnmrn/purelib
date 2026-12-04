module

public import Purelib.Geometry.Surfaces.Implicit.GaussMap.Preimages.Coordinates
public import Purelib.Geometry.Surfaces.Implicit.Curvature.Period.Transversal
-- Reduce the original point rotation at the three actual coordinate orders.
import Purelib.Data.Fin.Cases
import Purelib.Tactic.Ring

/-! # Exact ambient frame and curvature readback through a cyclic chart -/

namespace Purelib.Geometry.Surfaces.Implicit.GaussMap

open Purelib.Data.Fin.Cases (three)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Face
open Purelib.LinearAlgebra.Coordinates3 (Matrix3)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)

/-- Rotate both indices of the same ambient matrix through the same positive cyclic chart. -/
public def chartMatrix (axis : Fin 3) (matrix : Matrix3 Rational) : Matrix3 Rational :=
  if axis.val = 0 then ⟨matrix.rr, matrix.rs, matrix.rt, matrix.sr, matrix.ss, matrix.st,
    matrix.tr, matrix.ts, matrix.tt⟩
  else if axis.val = 1 then ⟨matrix.ss, matrix.st, matrix.sr, matrix.ts, matrix.tt, matrix.tr,
    matrix.rs, matrix.rt, matrix.rr⟩
  else matrix

/-- Axis zero reads the original second, third, and first coordinates. -/
private theorem chartPoint_zero (point : Vector3 Rational) :
    chartPoint 0 point = ⟨point.r, point.s, point.t⟩ := rfl

/-- Axis one reads the original third, first, and second coordinates. -/
private theorem chartPoint_one (point : Vector3 Rational) :
    chartPoint 1 point = ⟨point.s, point.t, point.r⟩ := rfl

/-- Axis two retains the original ambient orientation and coordinate order. -/
private theorem chartPoint_two (point : Vector3 Rational) : chartPoint 2 point = point := by cases point; rfl

/-- The chart's third coordinate is the exact selected original normal component. -/
public theorem chartPoint_last (axis : Fin 3) (point : Vector3 Rational) :
    (chartPoint axis point).s = spatialCoordinate point axis := (rfl)

/-- The cyclic reassignment of axes preserves the exact original dot product. -/
public theorem chartPoint_dot (axis : Fin 3) (first second : Vector3 Rational) :
    (chartPoint axis first).dot (chartPoint axis second) = first.dot second := by
  rcases three axis with rfl | rfl | rfl
  · rw [chartPoint_zero, chartPoint_zero, Vector3.dot, Vector3.dot]
    ring1
  · rw [chartPoint_one, chartPoint_one, Vector3.dot, Vector3.dot]
    ring1
  · rw [chartPoint_two, chartPoint_two]

/-- The chart point retains the exact original quadrance. -/
public theorem chartPoint_quadrance (axis : Fin 3) (point : Vector3 Rational) :
    (chartPoint axis point).quadrance = point.quadrance :=
  chartPoint_dot axis point point

/-- All three chosen chart orders preserve signed ambient volume. -/
public theorem chartPoint_determinant (axis : Fin 3) (first second third : Vector3 Rational) :
    Vector3.determinant (chartPoint axis first) (chartPoint axis second) (chartPoint axis third) =
      Vector3.determinant first second third := by
  rcases three axis with rfl | rfl | rfl
  · rw [chartPoint_zero, chartPoint_zero, chartPoint_zero]
    dsimp only [Vector3.determinant]
    ring1
  · rw [chartPoint_one, chartPoint_one, chartPoint_one]
    dsimp only [Vector3.determinant]
    ring1
  · rw [chartPoint_two, chartPoint_two, chartPoint_two]

/-- Correcting the source tangent by its actual clock commutes with rotating the full frame. -/
public theorem chartPoint_tangent (axis : Fin 3) (gradient transversal direction : Vector3 Rational) :
    Transversal.tangent (chartPoint axis gradient) (chartPoint axis transversal) (chartPoint axis direction) =
      chartPoint axis (Transversal.tangent gradient transversal direction) := by
  rw [Transversal.tangent_eq, Transversal.tangent_eq, chartPoint_dot, chartPoint_dot]
  rcases three axis with rfl | rfl | rfl
  · rw [chartPoint_zero, chartPoint_zero, chartPoint_zero]
    rfl
  · rw [chartPoint_one, chartPoint_one, chartPoint_one]
    rfl
  · rw [chartPoint_two, chartPoint_two, chartPoint_two]

/-- The chart preserves the entire induced transverse Gram form of the actual two corrected tangents. -/
public theorem chartPoint_gram (axis : Fin 3) (gradient transversal first second : Vector3 Rational) :
    Transversal.gram (chartPoint axis gradient) (chartPoint axis transversal) (chartPoint axis first)
      (chartPoint axis second) = Transversal.gram gradient transversal first second := by
  rw [Transversal.gram_eq, Transversal.gram_eq, chartPoint_tangent, chartPoint_tangent]
  unfold Chart.gram
  rw [chartPoint_quadrance, chartPoint_dot, chartPoint_quadrance]

/-- Read the matrix rotated into the second, third, and first slots. -/
private theorem chartMatrix_zero (matrix : Matrix3 Rational) :
    chartMatrix 0 matrix = ⟨matrix.rr, matrix.rs, matrix.rt, matrix.sr, matrix.ss, matrix.st,
      matrix.tr, matrix.ts, matrix.tt⟩ := rfl

/-- Read the matrix rotated into the third, first, and second slots. -/
private theorem chartMatrix_one (matrix : Matrix3 Rational) :
    chartMatrix 1 matrix = ⟨matrix.ss, matrix.st, matrix.sr, matrix.ts, matrix.tt, matrix.tr,
      matrix.rs, matrix.rt, matrix.rr⟩ := rfl

/-- The original Gaussian cofactor is unchanged by rotating both Hessian indices and the gradient. -/
public theorem chartMatrix_cofactor (axis : Fin 3) (gradient : Vector3 Rational) (matrix : Matrix3 Rational) :
    Graph.pairing (chartMatrix axis matrix).adjugate (chartPoint axis gradient) (chartPoint axis gradient) =
      Graph.pairing matrix.adjugate gradient gradient := by
  rcases three axis with rfl | rfl | rfl
  · rw [chartPoint_zero, chartMatrix_zero]
    dsimp only [Graph.pairing, Matrix3.adjugate, Matrix3.rowMul, Vector3.dot]
    ring1
  · rw [chartPoint_one, chartMatrix_one]
    dsimp only [Graph.pairing, Matrix3.adjugate, Matrix3.rowMul, Vector3.dot]
    ring1
  · rw [chartPoint_two]
    rfl

/-- Rotate all the original ambient derivative and frame data without changing the exact signed period density. -/
public theorem chartMatrix_periodDensity (axis : Fin 3) (gradient transversal first second : Vector3 Rational)
    (matrix : Matrix3 Rational) (time : Rational) (clock : gradient.dot transversal ≠ 0)
    (frame : Vector3.determinant first second transversal ≠ 0) :
    Transversal.periodDensity (chartPoint axis gradient) (chartPoint axis transversal)
      (chartPoint axis first) (chartPoint axis second) (chartMatrix axis matrix) time =
      Transversal.periodDensity gradient transversal first second matrix time := by
  have movedClock : (chartPoint axis gradient).dot (chartPoint axis transversal) ≠ 0 := by
    rw [chartPoint_dot]
    exact clock
  have movedFrame :
      Vector3.determinant (chartPoint axis first) (chartPoint axis second) (chartPoint axis transversal) ≠ 0 := by
    rw [chartPoint_determinant]
    exact frame
  rw [Transversal.periodDensity_eq_quotient _ _ _ _ _ _ movedClock movedFrame,
    Transversal.periodDensity_eq_quotient _ _ _ _ _ _ clock frame,
    Transversal.periodDenominator_def, Transversal.periodDenominator_def,
    chartMatrix_cofactor, chartPoint_dot, chartPoint_determinant, chartPoint_quadrance]

variable {equation : Sparse Rational 3} {box : Box}

/-- Rotate the third-axis derivative reading to obtain the exact cyclic ambient gradient reading. -/
public theorem chartPoint_gradient (axis : Fin 3) (first : DerivativeRanges equation box)
    (point : Fin 3 → Rational) :
    chartPoint axis (PolynomialJet.gradient first 2 point) = PolynomialJet.gradient first axis point := by
  rw [PolynomialJet.gradient_original, PolynomialJet.gradient_original]
  rcases three axis with rfl | rfl | rfl <;> rfl

/-- The second derivative cache's cyclic reading uses both of the chart matrix's corresponding original indices. -/
public theorem chartMatrix_hessian (axis : Fin 3) {first : DerivativeRanges equation box}
    (jet : PolynomialJet first) (point : Fin 3 → Rational) :
    chartMatrix axis (jet.hessian 2 point) = jet.hessian axis point := by
  rw [PolynomialJet.hessian_original, PolynomialJet.hessian_original]
  rcases three axis with rfl | rfl | rfl <;> rfl

end Purelib.Geometry.Surfaces.Implicit.GaussMap
