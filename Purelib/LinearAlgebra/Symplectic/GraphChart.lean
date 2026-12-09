module

public import Purelib.LinearAlgebra.Symplectic.Lagrangian
import Purelib.LinearAlgebra.PolynomialMatrix.Determinant
import Purelib.LinearAlgebra.Matrix.Inverse.Scaled.Normalize
import Purelib.LinearAlgebra.Matrix.Determinant.Inverse
import Purelib.LinearAlgebra.Matrix.Determinant.Laplace.Row
import Purelib.Polynomial.Dense.Gaussian.NonzeroEvaluation
import Purelib.LinearAlgebra.Matrix.Rectangular.Identity
import Purelib.Data.Gaussian.Field
import Purelib.LinearAlgebra.Matrix.Hermitian.Diagonalization.Shift
meta import Purelib.Elab.ConstructiveInjectivity

/-! Selection of a common rational graph chart for finitely many Lagrangian frames. -/

public section

namespace Purelib.LinearAlgebra.Symplectic.LagrangianFrame

open Purelib.Data
open Rat.Fraction (Rational)
open Gaussian.Basic (Canonical)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Gaussian.NonzeroEvaluation
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Matrix (Rectangular matrixOfFn matrixOfFn_apply)
open Purelib.LinearAlgebra.Matrix.Multiplication (mul identity)
open Purelib.LinearAlgebra.Matrix.Hermitian
open Purelib.LinearAlgebra.Matrix.Inverse
open Purelib.LinearAlgebra.Matrix.Inverse.Scaled.Basic (ScaledInverse)
open Purelib.LinearAlgebra.Matrix.Determinant.Laplace
open Purelib.LinearAlgebra.PolynomialMatrix

/-- Horizontal block of the scalar upper shear with real parameter `s`. -/
@[expose] def shearHorizontal {n : Nat} (F : LagrangianFrame n) (s : Rational) : SquareMatrix Canonical n :=
  SquareMatrix.add F.x (SquareMatrix.Arithmetic.scale ⟨s, 0⟩ F.y)

/-- The scalar upper shear defining the rational graph chart. -/
def graphShear (n : Nat) (s : Rational) : SymplecticBlock n :=
  SymplecticBlock.upperShear _ (Diagonalization.realScalarIdentity_hermitian s)

/-- Applying the graph-chart transformation realizes the horizontal pencil and keeps the original vertical block. -/
theorem graphShear_blocks {n : Nat} (F : LagrangianFrame n) (s : Rational) :
    (F.applySymplectic (graphShear n s)).x = F.shearHorizontal s ∧ (F.applySymplectic (graphShear n s)).y = F.y := by
  have h := F.upperShear_blocks _ (Diagonalization.realScalarIdentity_hermitian s)
  refine ⟨h.1.trans ?_, h.2⟩
  unfold shearHorizontal
  rw [SquareMatrix.Multiplication.scaleIdentity_mul]
  rfl

private def pencilDet {n : Nat} (F : LagrangianFrame n) : DensePolynomial Canonical :=
  Determinant.determinant n (matrixOfFn fun i j => (⟨[F.y i j, F.x i j]⟩ : DensePolynomial Canonical))

private theorem pencilDet_eval {n : Nat} (F : LagrangianFrame n) (z : Canonical) :
    (pencilDet F).eval z = scalarDeterminant n (SquareMatrix.add F.x (SquareMatrix.Arithmetic.scale z F.y)) := by
  rw [pencilDet, Determinant.eval_determinant]
  apply scalarDeterminant_congr
  intro i j
  rw [matrixOfFn_apply, matrixOfFn_apply, SquareMatrix.add_apply, SquareMatrix.Arithmetic.scale_apply]
  change (0 * z + F.y i j) * z + F.x i j = F.x i j + z * F.y i j
  rw [zero_mul, zero_add, mul_comm, add_comm]

private def pencilProduct {n : Nat} : List (LagrangianFrame n) → DensePolynomial Canonical
  | [] => DensePolynomial.constant 1
  | F :: Fs => pencilDet F * pencilProduct Fs

private theorem pencilProduct_at_i {n : Nat} : ∀ fs : List (LagrangianFrame n),
    (pencilProduct fs).eval (⟨0, 1⟩ : Canonical) ≠ 0
  | [] => by rw [pencilProduct, DensePolynomial.eval_constant]; decide
  | f :: fs => by
    rw [pencilProduct, DensePolynomial.eval_mul, pencilDet_eval]
    exact Canonical.mul_ne_zero (scalarDeterminant_ne_zero_of_scaledInverse f.plusImagInverse
      (by rw [f.plusImagInverse_scalar]; decide)) (pencilProduct_at_i fs)

private theorem factor_clear {n : Nat} {z : Canonical} : ∀ {fs : List (LagrangianFrame n)},
    (pencilProduct fs).eval z ≠ 0 → ∀ f ∈ fs, (pencilDet f).eval z ≠ 0
  | _ :: _, clear, _, .head _ => fun zero => clear (by rw [pencilProduct, DensePolynomial.eval_mul, zero, zero_mul])
  | _ :: _, clear, _, .tail _ mem => factor_clear
      (fun zero => clear (by rw [pencilProduct, DensePolynomial.eval_mul, zero, mul_zero])) _ mem

/-- One finite real-axis search selects a rational shear at which every input frame is a graph. -/
def commonGraphChart {n : Nat} (frames : List (LagrangianFrame n)) :
    {s : Rational // ∀ f ∈ frames, scalarDeterminant n (f.shearHorizontal s) ≠ 0} := by
  let p := pencilProduct frames
  have nz := DensePolynomial.isZero_false_of_eval_ne (pencilProduct_at_i frames)
  let probe := findNonzeroEvaluation p nz
  have real : (⟨probe.point.re, 0⟩ : Canonical) = probe.point :=
    Canonical.ext rfl (findNonzeroEvaluation_im p nz).symm
  refine ⟨probe.point.re, ?_⟩
  intro f member
  unfold shearHorizontal
  rw [real, ← pencilDet_eval]
  exact factor_clear probe.valueNonzero _ member

set_option genInjectivity false in
/-- The inverse chart coordinates and the Hermitian operator for the same sheared frame. -/
structure GraphCoordinates {n : Nat} (F : LagrangianFrame n) (s : Rational) where
  /-- The inverse of the horizontal pencil at the chosen rational shear. -/
  inverse : ScaledInverse (F.shearHorizontal s)
  /-- The retained inverse has unit scalar. -/
  unit : inverse.scalar = 1
  /-- The vertical coordinate as a Hermitian function of the chart coordinate. -/
  operator : SquareMatrix Canonical n
  /-- The graph operator is Hermitian for the original Gaussian pairing. -/
  hermitian : IsHermitian operator
  /-- The graph equation holds on every original frame coefficient. -/
  graph : mul operator (F.shearHorizontal s) = F.y

constructive_injectivity GraphCoordinates

namespace GraphCoordinates

/-- Lifting a chart coordinate and applying the original horizontal pencil recovers that coordinate. -/
theorem horizontal_lift {n : Nat} {F : LagrangianFrame n} {s : Rational} (chart : GraphCoordinates F s)
    (v : Data.Vector Canonical n) :
    Rectangular.apply (F.shearHorizontal s) (Rectangular.apply chart.inverse.inverse v) = v := by
  rw [← Rectangular.apply_mul]
  change Rectangular.apply (mul (F.shearHorizontal s) chart.inverse.inverse) v = v
  rw [chart.inverse.right_identity, chart.unit, Rectangular.apply_unit]

/-- The vertical block acts by applying the retained Hermitian operator to the horizontal chart coordinate. -/
theorem vertical_action {n : Nat} {F : LagrangianFrame n} {s : Rational} (chart : GraphCoordinates F s)
    (v : Data.Vector Canonical n) :
    Rectangular.apply F.y v = Rectangular.apply chart.operator (Rectangular.apply (F.shearHorizontal s) v) := by
  rw [← Rectangular.apply_mul]
  exact congrArg (fun M => Rectangular.apply M v) chart.graph.symm

/-- Changing the frame coefficients on the right leaves the operator of a common regular graph chart unchanged. -/
theorem operator_eq_of_rightMul {n : Nat} {F G : LagrangianFrame n} {s : Rational}
    (first : GraphCoordinates F s) (last : GraphCoordinates G s) (R : SquareMatrix Canonical n)
    (hx : G.x = mul F.x R) (hy : G.y = mul F.y R) : last.operator = first.operator := by
  have pencil : G.shearHorizontal s = mul (F.shearHorizontal s) R := by
    unfold shearHorizontal
    rw [hx, hy, add_eq_arithAdd, add_eq_arithAdd, SquareMatrix.Arithmetic.add_mul, mul_scale_left]
  have graph : mul first.operator (G.shearHorizontal s) = G.y := by
    rw [pencil, ← SquareMatrix.Multiplication.mul_assoc, first.graph, hy]
  have right : mul (G.shearHorizontal s) last.inverse.inverse = identity := by
    rw [last.inverse.right_identity, last.unit, scaleIdentity_one_eq_identity]
  have both := congrArg (fun M => mul M last.inverse.inverse) (last.graph.trans graph.symm)
  rwa [SquareMatrix.Multiplication.mul_assoc, SquareMatrix.Multiplication.mul_assoc, right,
    mul_identity, mul_identity] at both

end GraphCoordinates

/-- Prepare the inverse and the Hermitian graph operator from a regular member of the horizontal pencil. -/
def graphCoordinates {n : Nat} (F : LagrangianFrame n) (s : Rational)
    (regular : scalarDeterminant n (F.shearHorizontal s) ≠ 0) : GraphCoordinates F s := by
  let X := F.shearHorizontal s
  let raw := ExactPivotInverse.invert X (leftKernel_zero_of_determinant_ne_zero X (by decide +kernel) regular)
  let inverse := raw.inverse.normalize raw.scalar_nonzero
  have left : mul inverse.inverse X = identity := by
    rw [inverse.left_identity, ScaledInverse.normalize_scalar, scaleIdentity_one_eq_identity]
  have right : mul X inverse.inverse = identity := by
    rw [inverse.right_identity, ScaledInverse.normalize_scalar, scaleIdentity_one_eq_identity]
  have iso : IsIsotropic X F.y := by
    dsimp only [X, shearHorizontal, IsIsotropic]
    rw [adjoint_add, add_eq_arithAdd, add_eq_arithAdd, SquareMatrix.Arithmetic.add_mul,
      SquareMatrix.Arithmetic.mul_add, F.isotropic]
    exact congrArg (SquareMatrix.Arithmetic.add _) (isIsotropic_scale_real (X := F.y) (Y := F.y) rfl s).symm
  let H := mul F.y inverse.inverse
  have graph := isIsotropic_rightMul iso inverse.inverse
  change mul (adjoint (mul X inverse.inverse)) H = mul (adjoint H) (mul X inverse.inverse) at graph
  rw [right, adjoint_identity, identity_mul, mul_identity] at graph
  refine ⟨inverse, ScaledInverse.normalize_scalar _ _, H, (isHermitian_iff_adjoint _).2 graph.symm, ?_⟩
  change mul (mul F.y inverse.inverse) X = F.y
  rw [SquareMatrix.Multiplication.mul_assoc, left, mul_identity]

/-- In a regular shear chart the frame has a Hermitian graph operator `H`, with `H (X+sY) = Y`. -/
def graphOperator {n : Nat} (F : LagrangianFrame n) (s : Rational)
    (regular : scalarDeterminant n (F.shearHorizontal s) ≠ 0) :
    {H : SquareMatrix Canonical n // IsHermitian H ∧ mul H (F.shearHorizontal s) = F.y} := by
  let chart := F.graphCoordinates s regular
  exact ⟨chart.operator, chart.hermitian, chart.graph⟩

end Purelib.LinearAlgebra.Symplectic.LagrangianFrame
