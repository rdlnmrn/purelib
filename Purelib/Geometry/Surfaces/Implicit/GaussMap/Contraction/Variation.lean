module

public import Purelib.Geometry.Surfaces.Implicit.GaussMap.Contraction.Residual
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Polynomial.Multivariate.Rational.CoordinateDerivative.Linear
import Purelib.Data.Fin.Cases
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Exact variations of the original cleared normal equations with the target ray -/

namespace Purelib.Geometry.Surfaces.Implicit.GaussMap.NormalEquations

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Data.Rat.Bounds.Abs (abs_add_le_direct abs_mul_direct abs_neg_direct)
open Interval (Bounds)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Space (Box)
open Purelib.LinearAlgebra.Coordinates3 (Matrix3)
open Purelib.LinearAlgebra.Coordinates3.Enclosure (determinant determinant_contains)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open PolynomialSystem (evaluate jacobian Secants)
open PolynomialSystem.Contraction (step step_eq)

variable {equation : Sparse Rational 3} {ray next : Point Rational} {box : Box}

/-- The original normal equations' two target offsets, with zero in the surface-equation slot. -/
public def rayOffset (first last : Point Rational) : Vector3 Rational :=
  ⟨0, last.x - first.x, last.y - first.y⟩

/-- The surface-equation slot is unchanged by the two projective ray coordinates. -/
public theorem rayOffset_surface (first last : Point Rational) :
    spatialCoordinate (rayOffset first last) 0 = 0 := (rfl)

/-- The first cleared-equation slot reads the exact first projective displacement. -/
public theorem rayOffset_first (first last : Point Rational) :
    spatialCoordinate (rayOffset first last) 1 = last.x - first.x := (rfl)

/-- The second cleared-equation slot reads the exact second projective displacement. -/
public theorem rayOffset_second (first last : Point Rational) :
    spatialCoordinate (rayOffset first last) 2 = last.y - first.y := (rfl)

/-- Changing the two ray coordinates subtracts the original pivot value times their two displacements. -/
public theorem evaluate_eq_rayChange (original : NormalEquations equation ray)
    (target : NormalEquations equation next) (point : Vector3 Rational) :
    evaluate target.rows point =
      (evaluate original.rows point).sub
        ((rayOffset ray next).scale (original.pivot.eval (spatialCoordinate point))) := by
  rw [PolynomialSystem.evaluate_eq, PolynomialSystem.evaluate_eq, original.surface_eq, target.surface_eq,
    original.first_eq, original.second_eq, target.first_eq, target.second_eq,
    target.pivot_eq.trans original.pivot_eq.symm]
  simp only [-eq_self, -iff_self, Sparse.eval_sub, Sparse.eval_mul, Sparse.eval_constant]
  apply Vector3.ext <;> dsimp only [Vector3.sub, Vector3.scale, rayOffset] <;> ring1

/-- The original correction moves by the same transformed ray offset times its actual pivot value. -/
public theorem step_eq_rayChange (original : NormalEquations equation ray)
    (target : NormalEquations equation next) (correction : Matrix3 Rational) (point : Vector3 Rational) :
    step target.rows correction point = (step original.rows correction point).add
      ((correction.rowMul (rayOffset ray next)).scale (original.pivot.eval (spatialCoordinate point))) := by
  rw [step_eq, step_eq, original.evaluate_eq_rayChange target,
    Matrix3.rowMul_vector_sub, Matrix3.rowMul_vector_scale]
  apply Vector3.ext <;> dsimp only [Vector3.add, Vector3.sub] <;> ring1

/-- Read the original derivative of the pivot polynomial in all ambient directions. -/
private def pivotGradient (original : NormalEquations equation ray) (point : Vector3 Rational) : Vector3 Rational :=
  let entry := fun axis => (original.pivot.coordinateDerivative axis).eval (spatialCoordinate point)
  ⟨entry 0, entry 1, entry 2⟩

/-- Replace the second equation column by the same original pivot derivative. -/
private def secondColumn {K : Type} (matrix : Matrix3 K) (pivot : Vector3 K) : Matrix3 K :=
  ⟨matrix.tt, pivot.t, matrix.ts, matrix.rt, pivot.r, matrix.rs, matrix.st, pivot.s, matrix.ss⟩

/-- Replace the third equation column by the same original pivot derivative. -/
private def thirdColumn {K : Type} (matrix : Matrix3 K) (pivot : Vector3 K) : Matrix3 K :=
  ⟨matrix.tt, matrix.tr, pivot.t, matrix.rt, matrix.rr, pivot.r, matrix.st, matrix.sr, pivot.s⟩

/-- The ray offsets change only the two original Jacobian columns that use the pivot. -/
private def changed (matrix : Matrix3 Rational) (pivot : Vector3 Rational) (dx dy : Rational) : Matrix3 Rational :=
  ⟨matrix.tt, matrix.tr - dx * pivot.t, matrix.ts - dy * pivot.t,
    matrix.rt, matrix.rr - dx * pivot.r, matrix.rs - dy * pivot.r,
    matrix.st, matrix.sr - dx * pivot.s, matrix.ss - dy * pivot.s⟩

/-- The actual original cleared-equation Jacobian transports through that column change. -/
private theorem jacobian_rayChange (original : NormalEquations equation ray)
    (target : NormalEquations equation next) (point : Vector3 Rational) :
    jacobian target.rows point =
      changed (jacobian original.rows point) (original.pivotGradient point) (next.x - ray.x) (next.y - ray.y) := by
  rw [PolynomialSystem.jacobian_eq, PolynomialSystem.jacobian_eq, original.surface_eq, target.surface_eq,
    original.first_eq, original.second_eq, target.first_eq, target.second_eq,
    target.pivot_eq.trans original.pivot_eq.symm]
  simp only [-eq_self, -iff_self, Sparse.eval_coordinateDerivative_sub,
    Sparse.eval_coordinateDerivative_constant_mul, changed, pivotGradient]
  apply Matrix3.ext <;> dsimp only <;> ring1

/-- The determinant drift reads the two original single-column replacements.

The two simultaneous changes have a repeated pivot column, so the mixed
term cancels exactly. The two linear coefficients retain the same ambient
derivative readings as the original cleared-equation Jacobian.
-/
private theorem determinant_rayChange (original : NormalEquations equation ray)
    (target : NormalEquations equation next) (point : Vector3 Rational) :
    (jacobian target.rows point).determinant - (jacobian original.rows point).determinant =
      -((next.x - ray.x) * (secondColumn (jacobian original.rows point)
        (original.pivotGradient point)).determinant) -
        (next.y - ray.y) * (thirdColumn (jacobian original.rows point) (original.pivotGradient point)).determinant := by
  rw [jacobian_rayChange original target point]
  dsimp only [changed, Matrix3.determinant, secondColumn, thirdColumn]
  ring1

/-- The three original secant intervals also contain the three formal pivot partials. -/
private def pivotMatrixColumn {original : NormalEquations equation ray}
    (pivot : SecantRanges original.pivot box) : Vector3 Bounds :=
  ⟨(pivot 0).range, (pivot 1).range, (pivot 2).range⟩

/-- Both original one-column determinant enclosures pay the exact ray variation. -/
public def determinantSlope {original : NormalEquations equation ray}
    (secants : Secants original.rows box) (pivot : SecantRanges original.pivot box) : Rational :=
  let column := pivotMatrixColumn pivot
  (determinant (secondColumn secants.matrix column)).magnitude +
    (determinant (thirdColumn secants.matrix column)).magnitude

/-- The retained determinant drift coefficient is nonnegative. -/
public theorem determinantSlope_nonneg {original : NormalEquations equation ray}
    (secants : Secants original.rows box) (pivot : SecantRanges original.pivot box) :
    0 ≤ determinantSlope secants pivot :=
  (show (0 : Rational) = 0 + 0 by ring1).trans_le
    (Arithmetic.add_le_add_direct (Bounds.magnitude_nonneg _) (Bounds.magnitude_nonneg _))

/-- The Jacobian determinant variation has a checked uniform bound on the unchanged original box. -/
public theorem abs_det_sub_le (original : NormalEquations equation ray) (target : NormalEquations equation next)
    (secants : Secants original.rows box) (pivot : SecantRanges original.pivot box)
    {point : Vector3 Rational} (inside : box.Contains (spatialCoordinate point))
    {radius : Rational} (horizontal : Fraction.abs (next.x - ray.x) ≤ radius)
    (vertical : Fraction.abs (next.y - ray.y) ≤ radius) :
    Fraction.abs ((jacobian target.rows point).determinant - (jacobian original.rows point).determinant) ≤
      radius * determinantSlope secants pivot := by
  let j := jacobian original.rows point
  let p := original.pivotGradient point
  let pRange := pivotMatrixColumn pivot
  let a := (secondColumn j p).determinant
  let b := (thirdColumn j p).determinant
  let aBound := determinant (secondColumn secants.matrix pRange)
  let bBound := determinant (thirdColumn secants.matrix pRange)
  obtain ⟨tt, tr, ts, rt, rr, rs, st, sr, ss⟩ := secants.jacobian_contains inside
  have p0 := (pivot 0).derivative_contains inside
  have p1 := (pivot 1).derivative_contains inside
  have p2 := (pivot 2).derivative_contains inside
  have aInside : aBound.Contains a := determinant_contains
    ⟨tt, p0, ts, rt, p1, rs, st, p2, ss⟩
  have bInside : bBound.Contains b := determinant_contains
    ⟨tt, tr, p0, rt, rr, p1, st, sr, p2⟩
  have left : Fraction.abs ((next.x - ray.x) * a) ≤ radius * aBound.magnitude := by
    rw [abs_mul_direct]
    exact Arithmetic.mul_le_mul_direct horizontal (aBound.abs_le_magnitude aInside)
      (Arithmetic.abs_nonneg_direct _) ((Arithmetic.abs_nonneg_direct _).trans horizontal)
  have right : Fraction.abs ((next.y - ray.y) * b) ≤ radius * bBound.magnitude := by
    rw [abs_mul_direct]
    exact Arithmetic.mul_le_mul_direct vertical (bBound.abs_le_magnitude bInside)
      (Arithmetic.abs_nonneg_direct _) ((Arithmetic.abs_nonneg_direct _).trans vertical)
  rw [determinant_rayChange original target point]
  change Fraction.abs (-((next.x - ray.x) * a) - (next.y - ray.y) * b) ≤
    radius * (aBound.magnitude + bBound.magnitude)
  rw [show -((next.x - ray.x) * a) - (next.y - ray.y) * b =
    -((next.x - ray.x) * a) + -((next.y - ray.y) * b) by ring1]
  exact (abs_add_le_direct _ _).trans (by
    rw [abs_neg_direct, abs_neg_direct]
    exact (Arithmetic.add_le_add_direct left right).trans_eq (by ring1))

/-- All retained banks for the same original equation and target have the same exact polynomial rows. -/
public theorem rows_eq (first last : NormalEquations equation ray) : first.rows = last.rows := by
  have same := first.pivot_eq.trans last.pivot_eq.symm
  apply Vector3.ext
  · exact first.surface_eq.trans last.surface_eq.symm
  · rw [first.first_eq, last.first_eq, same]
  · rw [first.second_eq, last.second_eq, same]

/-- A target residual reading pays the original ray after adding the original pivot times the ray displacement. -/
public theorem residualWithin_of_rayChange (original : NormalEquations equation ray)
    (target : NormalEquations equation next) {point : Vector3 Rational} {budget magnitude width : Rational}
    (pivot : Fraction.abs (original.pivot.eval (spatialCoordinate point)) ≤ magnitude)
    (horizontal : Fraction.abs (next.x - ray.x) ≤ width)
    (vertical : Fraction.abs (next.y - ray.y) ≤ width)
    (residual : target.ResidualWithin point budget) :
    original.ResidualWithin point (budget + magnitude * width) := by
  have nonnegative : 0 ≤ magnitude := (Arithmetic.abs_nonneg_direct _).trans pivot
  have widthNonnegative : 0 ≤ width := (Arithmetic.abs_nonneg_direct _).trans horizontal
  let p := original.pivot.eval (spatialCoordinate point)
  let offset := rayOffset ray next
  have offsets (axis : Fin 3) : Fraction.abs (spatialCoordinate offset axis) ≤ width := by
    rcases Purelib.Data.Fin.Cases.three axis with rfl | rfl | rfl
    · rw [rayOffset_surface, Purelib.Data.Rat.Bounds.Abs.abs_of_nonnegative (le_rfl : (0 : Rational) ≤ 0)]
      exact widthNonnegative
    · rw [rayOffset_first]
      exact horizontal
    · rw [rayOffset_second]
      exact vertical
  intro axis
  let old := spatialCoordinate (evaluate original.rows point) axis
  let new := spatialCoordinate (evaluate target.rows point) axis
  let change := p * spatialCoordinate offset axis
  have moved : new = old - change := by
    dsimp only [new]
    rw [original.evaluate_eq_rayChange target]
    rcases Purelib.Data.Fin.Cases.three axis with rfl | rfl | rfl <;> rfl
  have exactRead : old = new + change := by rw [moved]; ring1
  have drift : Fraction.abs change ≤ magnitude * width := by
    dsimp only [change]
    rw [abs_mul_direct]
    exact Arithmetic.mul_le_mul_direct pivot (offsets axis) (Arithmetic.abs_nonneg_direct _) nonnegative
  change Fraction.abs old ≤ budget + magnitude * width
  rw [exactRead]
  exact (abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct (residual axis) drift)

end Purelib.Geometry.Surfaces.Implicit.GaussMap.NormalEquations
