module

public import Purelib.LinearAlgebra.Symplectic.GraphChart
import Purelib.LinearAlgebra.Symplectic.FrameEmbedding
import Purelib.LinearAlgebra.Matrix.Determinant.Inverse
import Purelib.LinearAlgebra.PolynomialMatrix.AdjointProduct
import Purelib.LinearAlgebra.PolynomialMatrix.Determinant
import Purelib.LinearAlgebra.SpectralFlow.Algebraic.GapConstancy
import Purelib.Polynomial.Geometry.NonrootRoute
import Purelib.Data.Gaussian.Cast
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-! Polynomial paths connecting displayed Lagrangian frames in a common graph chart. -/

public section

namespace Purelib.LinearAlgebra.Symplectic

open Purelib.Data
open Rat.Fraction (Rational)
open Rat.Fraction.Order.Arithmetic
open Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational.Affine (line line_zero line_one)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Geometry.NonrootRoute (ClearEdge ClearRoute)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Matrix (matrixOfFn matrixOfFn_apply)
open Purelib.LinearAlgebra.Matrix.Multiplication (mul matrixVector)
open Purelib.LinearAlgebra.Matrix.Determinant.Laplace (scalarDeterminant)
open Purelib.LinearAlgebra.Matrix.Hermitian
open Purelib.LinearAlgebra.Matrix.Hermitian.Path (RawPiece)
open Purelib.LinearAlgebra.PolynomialMatrix
open Purelib.LinearAlgebra.SpectralFlow.Algebra (polyMatMul eval_polyMatMul)
open Purelib.LinearAlgebra.Gaussian.Norm (vector vector_nonnegative)

private abbrev real (r : Rational) : Canonical := ⟨r, 0⟩

private def interpolate {n : Nat} (A B : SquareMatrix Canonical n) (z : Canonical) :=
  matrixOfFn fun i j => A i j + z * (B i j - A i j)

private theorem interpolate_zero {n : Nat} (A B : SquareMatrix Canonical n) : interpolate A B 0 = A := by
  apply SquareMatrix.matrix_ext
  intro i j
  rw [interpolate, matrixOfFn_apply, zero_mul, add_zero]

private theorem interpolate_one {n : Nat} (A B : SquareMatrix Canonical n) : interpolate A B 1 = B := by
  apply SquareMatrix.matrix_ext
  intro i j
  rw [interpolate, matrixOfFn_apply, one_mul]
  ring1

private theorem interpolate_hermitian {n : Nat} {H K : SquareMatrix Canonical n}
    (h : IsHermitian H) (k : IsHermitian K) (s : Rational) : IsHermitian (interpolate H K (real s)) := by
  intro i j
  have self : Gaussian.Basic.conj (real s) = real s := by
    apply Canonical.ext rfl
    exact neg_zero
  have sub (x y : Canonical) : Gaussian.Basic.conj (x - y) = Gaussian.Basic.conj x - Gaussian.Basic.conj y :=
    Canonical.conj_sub x y
  rw [interpolate, matrixOfFn_apply, matrixOfFn_apply, Gaussian.Basic.conj_add, Gaussian.Basic.conj_mul,
    sub, self, ← h i j, ← k i j]

private def pencil {n : Nat} (A B : SquareMatrix Canonical n) (c d : Canonical) : PolyMatrix n :=
  matrixOfFn fun i j => ⟨[d * (B i j - A i j), A i j + c * (B i j - A i j)]⟩

private theorem pencil_eval {n : Nat} (A B : SquareMatrix Canonical n) (c d z : Canonical) :
    Evaluation.evalMatrix z (pencil A B c d) = interpolate A B (c + z * d) := by
  apply SquareMatrix.matrix_ext
  intro i j
  rw [Evaluation.evalMatrix_apply, pencil, matrixOfFn_apply, interpolate, matrixOfFn_apply]
  change (0 * z + _) * z + _ = _
  ring1

private def detPencil {n : Nat} (A B : SquareMatrix Canonical n) := Determinant.determinant n (pencil A B 0 1)

private theorem detPencil_eval {n : Nat} (A B : SquareMatrix Canonical n) (z : Canonical) :
    (detPencil A B).eval z = scalarDeterminant n (interpolate A B z) := by
  rw [detPencil, Determinant.eval_determinant]
  change scalarDeterminant n (Evaluation.evalMatrix z _) = _
  rw [pencil_eval, mul_one, zero_add]

private theorem interval_order (a : Rational) : a < a + 1 := by
  have h := add_lt_add_left_direct (show (0 : Rational) < 1 by decide) a
  rwa [add_zero] at h

private theorem interval_shift {t a : Rational} (inside : a ≤ t ∧ t ≤ a + 1) :
    0 ≤ t - a ∧ t - a ≤ 1 :=
  ⟨sub_nonneg_direct inside.1, sub_le_iff_le_add_direct.mpr ((add_comm a 1) ▸ inside.2)⟩

private def segmentPencil {n : Nat} (A B : SquareMatrix Canonical n) (a : Rational) (u v : Canonical) :=
  pencil A B (u - real a * (v - u)) (v - u)

private theorem segment_eval {n : Nat} (A B : SquareMatrix Canonical n) (a t : Rational) (u v : Canonical) :
    Evaluation.evalMatrix (real t) (segmentPencil A B a u v) = interpolate A B (line u (v - u) (t - a)) := by
  rw [segmentPencil, pencil_eval]
  apply congrArg (interpolate A B)
  change _ = u + Gaussian.Cast.CoordinateTaylor.ofCoordinate (t - a) * (v - u)
  rw [Gaussian.Cast.ofCoordinate_sub]
  change _ = u + (real t - real a) * (v - u)
  ring1

private theorem real_line (u v : Canonical) (s : Rational) :
    line (real u.re) (real v.re - real u.re) s = real (line u (v - u) s).re := by
  apply Canonical.ext <;>
    simp only [line, Gaussian.Basic.add_re, Gaussian.Basic.add_im, Gaussian.Basic.sub_re,
      Gaussian.Basic.sub_im, Gaussian.Basic.mul_re, Gaussian.Basic.mul_im, real,
      Gaussian.Cast.ofCoordinate_re, Gaussian.Cast.ofCoordinate_im] <;> ring1

private theorem graph_isotropic {n : Nat} {H : SquareMatrix Canonical n} (h : IsHermitian H)
    (B : SquareMatrix Canonical n) : IsIsotropic B (mul H B) := by
  have iso := isIsotropic_rightMul (isIsotropic_ofHermitian h) B
  rw [identity_mul] at iso
  exact iso.symm

private def edgeGap {n : Nat} (A B : SquareMatrix Canonical n) (a : Rational) {u v : Canonical}
    (edge : ClearEdge (detPencil A B) u v) :
    {g : Rational // 0 < g ∧ ∀ t, a ≤ t ∧ t ≤ a + 1 → ∀ w,
      g * vector w ≤ vector (matrixVector (Evaluation.evalMatrix (real t) (segmentPencil A B a u v)) w)} := by
  let X : RawPiece n := ⟨a, a + 1, segmentPencil A B a u v⟩
  let cell : Rat.Interval.Proper.Cell := ⟨⟨a, a + 1, (interval_order a).le⟩, interval_order a⟩
  have lower (t : Rational) (inside : cell.interval.Contains t) :
      edge.bound ≤ Gaussian.Norm.Basic.normSq (scalarDeterminant n (X.eval t)) := by
    obtain ⟨lo, hi⟩ := interval_shift (a := a) (t := t) inside
    have e := edge.lower (t - a) lo hi
    rw [detPencil_eval, ← segment_eval] at e
    exact e
  let bound := SpectralFlow.Algebraic.inverseBoundOfDetNormSq X cell edge.bound edge.bound_pos lower
  refine ⟨bound.val⁻¹, Rat.Fraction.Order.Field.inv_pos_direct bound.property.1, ?_⟩
  intro t inside w
  have upper := bound.property.2 t inside w
  have divided : vector w / bound.val ≤ vector (matrixVector (X.eval t) w) :=
    (Rat.Fraction.Order.Field.div_le_iff_pos bound.property.1).2 (upper.trans_eq (mul_comm _ _))
  change vector w * bound.val⁻¹ ≤ _ at divided
  rw [mul_comm] at divided
  exact divided

private def edgePiece {n : Nat} (A B H K : SquareMatrix Canonical n) (h : IsHermitian H) (k : IsHermitian K)
    (a : Rational) {u v : Canonical} (edge : ClearEdge (detPencil A B) u v) : LagrangianPiece n := by
  let X : RawPiece n := ⟨a, a + 1, segmentPencil A B a u v⟩
  let op := segmentPencil H K a (real u.re) (real v.re)
  let Y := polyMatMul op X.entries
  let gap := edgeGap A B a edge
  refine ⟨a, a + 1, interval_order a, X.entries, Y, ?_, gap.val, gap.property.1, ?_⟩
  · intro t
    dsimp only [Y]
    rw [eval_polyMatMul]
    apply graph_isotropic
    rw [segment_eval, real_line]
    exact interpolate_hermitian h k _
  · intro t inside w
    have extra := add_le_add_right_direct (vector_nonnegative (matrixVector (Evaluation.evalMatrix (real t) Y) w))
      (vector (matrixVector (X.eval t) w))
    rw [zero_add, add_comm] at extra
    exact (gap.property.2 t inside w).trans extra

set_option genInjectivity false in
/-- A matched polynomial frame path with a uniform positive action gap for its horizontal block. -/
structure GraphPath (n : Nat) where
  /-- First polynomial piece. -/ first : LagrangianPiece n
  /-- Remaining polynomial pieces in order. -/ tail : List (LagrangianPiece n)
  /-- The endpoint identities joining the pieces. -/ path : LagrangianPath (first :: tail)
  /-- A positive squared-norm gap throughout the graph chart. -/ gap : Rational
  /-- The common gap is strictly positive. -/ positive : 0 < gap
  /-- Every piece retains this lower bound on the full horizontal action. -/
  horizontal : ∀ q ∈ first :: tail, ∀ t, q.start ≤ t ∧ t ≤ q.stop → ∀ w,
    gap * vector w ≤ vector (matrixVector (q.evalX t) w)

constructive_injectivity GraphPath

namespace GraphPath

private def prepend {n : Nat} (p : LagrangianPiece n) (rest : GraphPath n)
    (time : p.stop = rest.path.startParam) (x : p.evalX p.stop = rest.path.startX)
    (y : p.evalY p.stop = rest.path.startY)
    (horizontal : ∀ t, p.start ≤ t ∧ t ≤ p.stop → ∀ w, p.gap * vector w ≤ vector (matrixVector (p.evalX t) w)) :
    GraphPath n where
  first := p
  tail := rest.first :: rest.tail
  path := .cons p rest.first time x y rest.path
  gap := min p.gap rest.gap
  positive := Rat.Fraction.Order.Basic.lt_min p.gap_pos rest.positive
  horizontal := fun q member t inside w => by
    cases member with
    | head => exact (mul_le_mul_of_nonneg_right_direct (Rat.Fraction.Order.Basic.min_le_left _ _)
        (vector_nonnegative w)).trans (horizontal t inside w)
    | tail _ mem => exact (mul_le_mul_of_nonneg_right_direct (Rat.Fraction.Order.Basic.min_le_right _ _)
        (vector_nonnegative w)).trans (rest.horizontal q mem t inside w)

private def blocks {n : Nat} (A B H K : SquareMatrix Canonical n) (z : Canonical) :=
  (interpolate A B z, mul (interpolate H K (real z.re)) (interpolate A B z))

private theorem edge_blocks {n : Nat} (A B H K : SquareMatrix Canonical n) (h : IsHermitian H) (k : IsHermitian K)
    (a t : Rational) {u v : Canonical} (edge : ClearEdge (detPencil A B) u v) :
    let p := edgePiece A B H K h k a edge
    (p.evalX t, p.evalY t) = blocks A B H K (line u (v - u) (t - a)) := by
  apply Prod.ext
  · exact segment_eval _ _ _ _ _ _
  · change Evaluation.evalMatrix (real t) (polyMatMul _ _) = _
    rw [eval_polyMatMul, segment_eval, segment_eval, real_line]
    rfl

private theorem edge_data {n : Nat} (A B H K : SquareMatrix Canonical n) (h : IsHermitian H) (k : IsHermitian K)
    (a : Rational) {u v : Canonical} (edge : ClearEdge (detPencil A B) u v) :
    let p := edgePiece A B H K h k a edge
    p.start = a ∧ p.stop = a + 1 ∧
      (p.evalX p.start, p.evalY p.start) = blocks A B H K u ∧
      (p.evalX p.stop, p.evalY p.stop) = blocks A B H K v ∧
      ∀ t, p.start ≤ t ∧ t ≤ p.stop → ∀ w, p.gap * vector w ≤ vector (matrixVector (p.evalX t) w) := by
  refine ⟨rfl, rfl, (edge_blocks A B H K h k a a edge).trans (congrArg (blocks A B H K) ?_),
    (edge_blocks A B H K h k a (a + 1) edge).trans (congrArg (blocks A B H K) ?_), (edgeGap A B a edge).property.2⟩
  · rw [sub_self, line_zero]
  · rw [show a + 1 - a = 1 by ring1, line_one]

attribute [local irreducible] edgePiece blocks detPencil

private abbrev RoutePath {n : Nat} (A B H K : SquareMatrix Canonical n) (a : Rational) (u v : Canonical) :=
  {r : GraphPath n // r.path.startParam = a ∧ (r.path.startX, r.path.startY) = blocks A B H K u ∧
    (r.path.stopX, r.path.stopY) = blocks A B H K v}

private def single {n : Nat} (p : LagrangianPiece n)
    (horizontal : ∀ t, p.start ≤ t ∧ t ≤ p.stop → ∀ w, p.gap * vector w ≤ vector (matrixVector (p.evalX t) w)) :
    GraphPath n where
  first := p
  tail := []
  path := .single p
  gap := p.gap
  positive := p.gap_pos
  horizontal := fun _ member => by
    cases member with
    | head => exact horizontal
    | tail _ mem => exact nomatch mem

private def follow {n : Nat} (A B H K : SquareMatrix Canonical n) (h : IsHermitian H) (k : IsHermitian K)
    {v z : Canonical} (rest : ClearRoute (detPencil A B) v z) :
    ∀ {u : Canonical} (_ : ClearEdge (detPencil A B) u v) (a : Rational), RoutePath A B H K a u z :=
  match rest with
  | .nil _ => by
    intro edge a
    let p := edgePiece A B H K h k a edge
    obtain ⟨start, _, lo, hi, horizontal⟩ := edge_data A B H K h k a edge
    let out := single p horizontal
    exact ⟨out, start, lo, hi⟩
  | .cons next remaining => by
    intro edge a
    let p := edgePiece A B H K h k a edge
    let r := follow A B H K h k remaining next (a + 1)
    obtain ⟨start, stop, lo, hi, horizontal⟩ := edge_data A B H K h k a edge
    have joined := hi.trans r.property.2.1.symm
    let full := prepend p r.val (stop.trans r.property.1.symm) (congrArg Prod.fst joined) (congrArg Prod.snd joined)
      horizontal
    exact ⟨full, start, lo, r.property.2.2⟩
termination_by structural rest

private def fromRoute {n : Nat} (A B H K : SquareMatrix Canonical n) (h : IsHermitian H) (k : IsHermitian K)
    {u v : Canonical} (route : ClearRoute (detPencil A B) u v) (different : u ≠ v) (a : Rational) :
    RoutePath A B H K a u v := by
  cases route with
  | nil => exact False.elim (different rfl)
  | cons edge rest => exact follow A B H K h k rest edge a

/-- Join two displayed frames in a common rational shear chart, starting at the chosen time.
The horizontal basis follows a finite route avoiding the determinant roots. Along that route
the graph operator interpolates between the two Hermitian endpoint operators. -/
def connect {n : Nat} {F G : LagrangianFrame n} {s : Rational}
    (f : F.GraphCoordinates s) (g : G.GraphCoordinates s) (a : Rational) :
    {r : GraphPath n // r.path.startParam = a ∧
      r.path.startFrame = F.applySymplectic (LagrangianFrame.graphShear n s) ∧
      r.path.stopFrame = G.applySymplectic (LagrangianFrame.graphShear n s)} := by
  let A := F.shearHorizontal s
  let B := G.shearHorizontal s
  have first : (detPencil A B).eval 0 ≠ 0 := by
    rw [detPencil_eval, interpolate_zero]
    exact SquareMatrix.Determinant.Laplace.scalarDeterminant_ne_zero_of_scaledInverse f.inverse
      (by rw [f.unit]; decide)
  have last : (detPencil A B).eval 1 ≠ 0 := by
    rw [detPencil_eval, interpolate_one]
    exact SquareMatrix.Determinant.Laplace.scalarDeterminant_ne_zero_of_scaledInverse g.inverse
      (by rw [g.unit]; decide)
  let route := ClearRoute.connect (detPencil A B) 0 1 first last
  let r := fromRoute A B f.operator g.operator f.hermitian g.hermitian route (by decide +kernel) a
  have left : blocks A B f.operator g.operator 0 = (A, F.y) := by
    unfold blocks
    change (interpolate A B 0, mul (interpolate _ _ 0) (interpolate A B 0)) = _
    rw [interpolate_zero, interpolate_zero, f.graph]
  have right : blocks A B f.operator g.operator 1 = (B, G.y) := by
    unfold blocks
    change (interpolate A B 1, mul (interpolate _ _ 1) (interpolate A B 1)) = _
    rw [interpolate_one, interpolate_one, g.graph]
  have lo := r.property.2.1.trans left
  have hi := r.property.2.2.trans right
  have firstFrame := r.val.first.frameAt_blocks r.val.first.start ⟨le_rfl, r.val.first.ordered.le⟩
  let q := r.val.path.lastPiece
  have lastFrame := q.frameAt_blocks q.stop ⟨q.ordered.le, le_rfl⟩
  have fb := F.graphShear_blocks s
  have gb := G.graphShear_blocks s
  refine ⟨r.val, r.property.1, LagrangianFrame.eq_of_blocks ?_ ?_, LagrangianFrame.eq_of_blocks ?_ ?_⟩
  · exact firstFrame.1.trans ((congrArg Prod.fst lo).trans fb.1.symm)
  · exact firstFrame.2.trans ((congrArg Prod.snd lo).trans fb.2.symm)
  · exact lastFrame.1.trans ((congrArg Prod.fst hi).trans gb.1.symm)
  · exact lastFrame.2.trans ((congrArg Prod.snd hi).trans gb.2.symm)

end GraphPath

end Purelib.LinearAlgebra.Symplectic
