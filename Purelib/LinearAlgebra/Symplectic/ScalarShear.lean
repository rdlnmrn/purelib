module

public import Purelib.LinearAlgebra.Symplectic.Lagrangian
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Algebra.Ring.Multiplication
import Purelib.LinearAlgebra.Symplectic.FrameClosure
import Purelib.LinearAlgebra.Gaussian.Norm
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-! Polynomial Lagrangian segments tracing elementary rational shears in the symplectic plane. -/

public section

namespace Purelib.LinearAlgebra.Symplectic

open Purelib.Data
open Rat.Fraction (Rational)
open Rat.Fraction.Order.Arithmetic
open Gaussian.Basic (Canonical)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Matrix (matrixOfFn matrixOfFn_apply)
open Purelib.LinearAlgebra.Matrix.Multiplication (mul matrixVector matrixVector_apply)
open Purelib.LinearAlgebra.PolynomialMatrix.Evaluation (evalMatrix evalMatrix_apply)
open Purelib.LinearAlgebra.Gaussian.Norm (vector vector_nonnegative)
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_succ)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)

set_option genInjectivity false in
/-- An elementary upper or lower shear of the symplectic coordinate plane. -/
inductive ScalarShear where
  /-- Add a multiple of the vertical coordinate to the horizontal coordinate. -/
  | upper (coefficient : Rational)
  /-- Add a multiple of the horizontal coordinate to the vertical coordinate. -/
  | lower (coefficient : Rational)

constructive_injectivity ScalarShear

namespace ScalarShear

/-- Velocity along the affine segment traced by a rational state. -/
@[expose] def velocity (s : ScalarShear) (u : Rational × Rational) : Rational × Rational :=
  match s with
  | .upper a => (a * u.2, 0)
  | .lower a => (0, a * u.1)

/-- The original state after following the shear for a rational parameter. -/
@[expose] def act (s : ScalarShear) (t : Rational) (u : Rational × Rational) : Rational × Rational :=
  (u.1 + t * (s.velocity u).1, u.2 + t * (s.velocity u).2)

/-- At every parameter the two-column alternating pairing is unchanged. -/
theorem symplectic (s : ScalarShear) (t : Rational) (u v : Rational × Rational) :
    (s.act t u).1 * (s.act t v).2 - (s.act t u).2 * (s.act t v).1 = u.1 * v.2 - u.2 * v.1 := by
  cases s <;> dsimp only [act, velocity] <;> ring1

/-- A nonzero input has a fixed nonzero coordinate throughout the elementary shear. -/
theorem fixed_coordinate (s : ScalarShear) (u : Rational × Rational) (nz : u.1 ≠ 0 ∨ u.2 ≠ 0) :
    ((s.velocity u).1 = 0 ∧ u.1 ≠ 0) ∨ ((s.velocity u).2 = 0 ∧ u.2 ≠ 0) := by
  cases s with
  | upper a =>
    by_cases y : u.2 = 0
    · exact .inl ⟨(congrArg (a * ·) y).trans (mul_zero _), nz.resolve_right (fun h => h y)⟩
    · exact .inr ⟨rfl, y⟩
  | lower a =>
    by_cases x : u.1 = 0
    · exact .inr ⟨(congrArg (a * ·) x).trans (mul_zero _), nz.resolve_left (fun h => h x)⟩
    · exact .inl ⟨rfl, x⟩

/-- Elementary shear acts on displayed nonzero states at every parameter. -/
theorem nonzero (s : ScalarShear) (t : Rational) (u : Rational × Rational) (nz : u.1 ≠ 0 ∨ u.2 ≠ 0) :
    (s.act t u).1 ≠ 0 ∨ (s.act t u).2 ≠ 0 := by
  rcases fixed_coordinate s u nz with ⟨x, h⟩ | ⟨y, h⟩
  · left; change u.1 + t * _ ≠ 0; rwa [x, mul_zero, add_zero]
  · right; change u.2 + t * _ ≠ 0; rwa [y, mul_zero, add_zero]

/-- One real coordinate as a one-dimensional Gaussian matrix. -/
@[expose] def coordinate (x : Rational) : SquareMatrix Canonical 1 := matrixOfFn fun _ _ => ⟨x, 0⟩

private theorem single_sum {K : Type*} [CommRing K] (f : Fin 1 → K) : sumFin f = f 0 := by
  rw [sumFin_succ]
  exact add_zero _

private theorem real_iso (x y : Rational) : IsIsotropic (coordinate x) (coordinate y) := by
  apply SquareMatrix.matrix_ext
  intro i j
  rw [SquareMatrix.Multiplication.mul_apply, SquareMatrix.Multiplication.mul_apply, single_sum, single_sum,
    SquareMatrix.Hermitian.adjoint_apply, SquareMatrix.Hermitian.adjoint_apply]
  dsimp only [coordinate]
  rw [matrixOfFn_apply, matrixOfFn_apply, matrixOfFn_apply, matrixOfFn_apply]
  change (⟨x, -0⟩ : Canonical) * ⟨y, 0⟩ = ⟨y, -0⟩ * ⟨x, 0⟩
  rw [neg_zero, mul_comm]

/-- Composition of one-dimensional real coordinate matrices multiplies their scalar entries. -/
theorem coordinate_mul (x y : Rational) :
    mul (coordinate x) (coordinate y) = coordinate (x * y) := by
  apply SquareMatrix.matrix_ext
  intro i j
  rw [SquareMatrix.Multiplication.mul_apply, single_sum, coordinate, coordinate, coordinate,
    matrixOfFn_apply, matrixOfFn_apply, matrixOfFn_apply]
  apply Gaussian.Basic.ext
  · change x * y - 0 * 0 = _; ring1
  · change x * 0 + 0 * y = 0; ring1

private theorem coordinate_add (x y : Rational) :
    SquareMatrix.add (coordinate x) (coordinate y) = coordinate (x + y) := by
  apply SquareMatrix.matrix_ext
  intro i j
  rw [SquareMatrix.add_apply, coordinate, coordinate, coordinate, matrixOfFn_apply, matrixOfFn_apply, matrixOfFn_apply]
  apply Gaussian.Basic.ext
  · rfl
  · exact add_zero _

/-- A real coordinate matrix is fixed by the Gaussian adjoint. -/
theorem coordinate_adjoint (x : Rational) : SquareMatrix.Hermitian.adjoint (coordinate x) = coordinate x := by
  apply SquareMatrix.matrix_ext
  intro i j
  rw [SquareMatrix.Hermitian.adjoint_apply, coordinate, matrixOfFn_apply, matrixOfFn_apply]
  apply Gaussian.Basic.ext
  · rfl
  · exact neg_zero

private theorem coordinate_unit : coordinate 1 = SquareMatrix.Multiplication.identity := by
  apply SquareMatrix.matrix_ext
  intro i j
  have eq : i = j := Fin.ext (i.val_eq_zero.trans j.val_eq_zero.symm)
  rw [coordinate, matrixOfFn_apply, SquareMatrix.Multiplication.identity, matrixOfFn_apply, ite_eq_left eq]
  rfl

/-- Coordinates of the original vertical axis in the rational plane. -/
theorem vertical_coordinates : (LagrangianFrame.vertical 1).x = coordinate 0 ∧
    (LagrangianFrame.vertical 1).y = coordinate 1 := ⟨rfl, coordinate_unit.symm⟩

/-- Coordinates of the original horizontal axis in the rational plane. -/
theorem horizontal_coordinates : (LagrangianFrame.horizontal 1).x = coordinate 1 ∧
    (LagrangianFrame.horizontal 1).y = coordinate 0 := ⟨coordinate_unit.symm, rfl⟩

private theorem coordinate_minus (r : Rational) :
    SquareMatrix.Arithmetic.scale (-1 : Canonical) (coordinate r) = coordinate (-r) := by
  apply SquareMatrix.matrix_ext
  intro i j
  rw [SquareMatrix.Arithmetic.scale_apply, coordinate, coordinate, matrixOfFn_apply, matrixOfFn_apply,
    Purelib.Algebra.Ring.Multiplication.neg_mul, one_mul]
  apply Gaussian.Basic.ext
  · rfl
  · exact neg_zero

/-- A real two-by-two determinant-one matrix acts on the complexified symplectic plane. -/
def chart (a b c d : Rational) (det : a * d - c * b = 1) : SymplecticBlock 1 where
  a := coordinate a
  b := coordinate b
  c := coordinate c
  d := coordinate d
  ac_iso := real_iso a c
  bd_iso := real_iso b d
  ad_sub_cb := by
    rw [coordinate_adjoint, coordinate_adjoint, coordinate_mul, coordinate_mul]
    rw [coordinate_minus, coordinate_add, ← sub_eq_add_neg, det, coordinate_unit]

/-- The pulled-back horizontal axis of the chart is represented by the column (d,−c). -/
theorem chart_complement (a b c d : Rational) (det : a * d - c * b = 1) :
    let F := (LagrangianFrame.horizontal 1).applySymplectic (chart a b c d det).inverse
    F.x = coordinate d ∧ F.y = coordinate (-c) := by
  have h := LagrangianFrame.horizontal_inverse_blocks (chart a b c d det)
  dsimp only [chart] at h
  rw [coordinate_adjoint, coordinate_adjoint, coordinate_minus] at h
  exact h

/-- A scalar chart evaluates on the two original coordinates by ordinary two-by-two multiplication. -/
theorem chart_eval (a b c d : Rational) (det : a * d - c * b = 1) (p : LagrangianPiece 1) (t x y : Rational)
    (hx : p.evalX t = coordinate x) (hy : p.evalY t = coordinate y) :
    let q := p.applySymplectic (chart a b c d det)
    q.evalX t = coordinate (a * x + b * y) ∧ q.evalY t = coordinate (c * x + d * y) := by
  have eq := p.applySymplectic_eval (chart a b c d det) t
  rw [hx, hy] at eq
  dsimp only [chart] at eq
  rw [coordinate_mul, coordinate_mul, coordinate_mul, coordinate_mul, coordinate_add, coordinate_add] at eq
  exact eq

private theorem coordinate_action (x : Rational) (v : Data.Vector Canonical 1) :
    vector (matrixVector (coordinate x) v) = x ^ 2 * vector v := by
  unfold Purelib.LinearAlgebra.Gaussian.Norm.vector
  rw [single_sum, single_sum, matrixVector_apply, single_sum, coordinate, matrixOfFn_apply,
    Gaussian.Norm.Basic.normSq_mul]
  have sq : Gaussian.Norm.Basic.normSq (⟨x, 0⟩ : Canonical) = x ^ 2 := by
    change x ^ 2 + (0 : Rational) ^ 2 = _; rw [pow_two (0 : Rational), zero_mul, add_zero]
  rw [sq]

private def affine (start base slope : Rational) : PolyMatrix 1 := matrixOfFn fun _ _ =>
  ⟨[⟨slope, 0⟩, ⟨base - start * slope, 0⟩]⟩

private theorem affine_eval (start base slope t : Rational) :
    evalMatrix ⟨t, 0⟩ (affine start base slope) = coordinate (base + (t - start) * slope) := by
  apply SquareMatrix.matrix_ext
  intro i j
  rw [evalMatrix_apply, affine, coordinate, matrixOfFn_apply, matrixOfFn_apply]
  change (0 * (⟨t, 0⟩ : Canonical) + ⟨slope, 0⟩) * ⟨t, 0⟩ + ⟨base - start * slope, 0⟩ = _
  rw [zero_mul, zero_add]
  apply Gaussian.Basic.ext
  · change slope * t - 0 * 0 + (base - start * slope) = base + (t - start) * slope
    ring1
  · change slope * 0 + 0 * t + 0 = 0
    ring1

private def gap (s : ScalarShear) (u : Rational × Rational) : Rational :=
  if (s.velocity u).1 = 0 ∧ u.1 ≠ 0 then u.1 ^ 2 else u.2 ^ 2

private theorem gap_pos (s : ScalarShear) (u : Rational × Rational) (nz : u.1 ≠ 0 ∨ u.2 ≠ 0) : 0 < gap s u := by
  unfold gap
  split
  next h => exact exact_rational_sq_pos h.2
  next h => exact exact_rational_sq_pos (((fixed_coordinate s u nz).resolve_left h).2)

private theorem gap_le (s : ScalarShear) (u : Rational × Rational) (nz : u.1 ≠ 0 ∨ u.2 ≠ 0) (t : Rational) :
    gap s u ≤ (s.act t u).1 ^ 2 + (s.act t u).2 ^ 2 := by
  unfold gap
  split
  next h =>
    have x : (s.act t u).1 = u.1 := by change _ + t * _ = _; rw [h.1, mul_zero, add_zero]
    rw [x]
    exact (add_zero _).symm.le.trans (add_le_add_direct le_rfl (sq_nonneg_direct _))
  next h =>
    have fixedY := ((fixed_coordinate s u nz).resolve_left h).1
    have y : (s.act t u).2 = u.2 := by change _ + t * _ = _; rw [fixedY, mul_zero, add_zero]
    rw [y]
    exact (zero_add _).symm.le.trans (add_le_add_direct (sq_nonneg_direct _) le_rfl)

/-- A unit interval of spatial evolution from the original nonzero state, with an explicit uniform action gap. -/
def piece (s : ScalarShear) (u : Rational × Rational) (nz : u.1 ≠ 0 ∨ u.2 ≠ 0)
    (start : Rational) : LagrangianPiece 1 where
  start := start
  stop := start + 1
  ordered := (add_zero start).symm.trans_lt (add_lt_add_left_direct (by decide : (0 : Rational) < 1) start)
  xEntries := affine start u.1 (s.velocity u).1
  yEntries := affine start u.2 (s.velocity u).2
  isotropic t := by rw [affine_eval, affine_eval]; exact real_iso _ _
  gap := gap s u
  gap_pos := gap_pos s u nz
  gap_lower t _ v := by
    rw [affine_eval, affine_eval, coordinate_action, coordinate_action, ← add_mul]
    exact mul_le_mul_of_nonneg_right_direct (gap_le s u nz (t - start)) (vector_nonnegative v)

/-- Both original frame coordinates follow the displayed affine shear at the same parameter. -/
theorem piece_eval (s : ScalarShear) (u : Rational × Rational) (nz : u.1 ≠ 0 ∨ u.2 ≠ 0) (start t : Rational) :
    let p := s.piece u nz start
    p.evalX t = coordinate (s.act (t - start) u).1 ∧ p.evalY t = coordinate (s.act (t - start) u).2 :=
  ⟨affine_eval _ _ _ _, affine_eval _ _ _ _⟩

/-- The displayed unit segment starts at the supplied state. -/
theorem piece_start (s : ScalarShear) (u : Rational × Rational) (nz : u.1 ≠ 0 ∨ u.2 ≠ 0) (start : Rational) :
    let p := s.piece u nz start
    p.evalX p.start = coordinate u.1 ∧ p.evalY p.start = coordinate u.2 := by
  have initial : s.act (start - start) u = u := by
    unfold act
    rw [sub_self, zero_mul, zero_mul, add_zero, add_zero]
  have read := s.piece_eval u nz start start
  dsimp only at read
  rw [initial] at read
  exact read

/-- The displayed unit segment finishes at the fully sheared state. -/
theorem piece_stop (s : ScalarShear) (u : Rational × Rational) (nz : u.1 ≠ 0 ∨ u.2 ≠ 0) (start : Rational) :
    let p := s.piece u nz start
    p.evalX p.stop = coordinate (s.act 1 u).1 ∧ p.evalY p.stop = coordinate (s.act 1 u).2 := by
  have final : start + 1 - start = 1 := by ring1
  exact final ▸ s.piece_eval u nz start (start + 1)

/-- Follow a finite list of elementary shears, retaining the original spatial interval for each one. -/
@[expose] def pieces (u : Rational × Rational) (nz : u.1 ≠ 0 ∨ u.2 ≠ 0) (start : Rational) :
    List ScalarShear → List (LagrangianPiece 1)
  | [] => []
  | s :: rest => s.piece u nz start :: pieces (s.act 1 u) (s.nonzero 1 u nz) (start + 1) rest

/-- Matched Lagrangian path through every intermediate spatial state of a nonempty shear sequence. -/
def path (u : Rational × Rational) (nz : u.1 ≠ 0 ∨ u.2 ≠ 0) (start : Rational) (s : ScalarShear) :
    (rest : List ScalarShear) → LagrangianPath (pieces u nz start (s :: rest))
  | [] => .single _
  | next :: more =>
    let v := s.act 1 u
    let vn := s.nonzero 1 u nz
    let a := s.piece_stop u nz start
    let b := next.piece_start v vn (start + 1)
    .cons _ _ rfl (a.1.trans b.1.symm) (a.2.trans b.2.symm) (path v vn (start + 1) next more)

/-- Endpoint coordinates of the entire spatial path are the finite composition of its shears. -/
theorem path_stop (u : Rational × Rational) (nz : u.1 ≠ 0 ∨ u.2 ≠ 0) (start : Rational) (s : ScalarShear) :
    ∀ rest : List ScalarShear, let p := path u nz start s rest
      let v := rest.foldl (fun w a => a.act 1 w) (s.act 1 u)
      p.stopX = coordinate v.1 ∧ p.stopY = coordinate v.2
  | [] => piece_stop s u nz start
  | next :: more => path_stop (s.act 1 u) (s.nonzero 1 u nz) (start + 1) next more

end ScalarShear
end Purelib.LinearAlgebra.Symplectic
