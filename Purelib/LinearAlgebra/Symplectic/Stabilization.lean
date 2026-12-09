module

public import Purelib.LinearAlgebra.Symplectic.FrameClosure
import Purelib.LinearAlgebra.Matrix.Hermitian.Inertia.Stability
public import Purelib.LinearAlgebra.Matrix.Inverse.Scaled.Norm
import Purelib.LinearAlgebra.Matrix.Determinant.Block
import Purelib.LinearAlgebra.Matrix.Determinant.Schur
public import Purelib.Data.Rat.Fraction.Order.Field

/-! Stabilization of a polynomial Lagrangian path by a stationary Lagrangian summand. -/

public section

namespace Purelib.LinearAlgebra.Symplectic

open Purelib.Data
open Rat.Fraction (Rational)
open Rat.Fraction.Order.Field (inv_pos_direct)
open Gaussian.Basic (Canonical)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Matrix (Rectangular)
open Purelib.LinearAlgebra.Matrix.Blocks (block)
open Purelib.LinearAlgebra.Matrix.Multiplication (mul identity)
open Purelib.LinearAlgebra.Matrix.Hermitian (mul_blockDiagonal)
open Purelib.LinearAlgebra.Matrix.Determinant.Laplace (scalarDeterminant scalarDeterminant_scaleIdentity)
open Purelib.LinearAlgebra.PolynomialMatrix

/-- Hold a finite Lagrangian frame fixed on a specified rational interval. -/
@[expose] def LagrangianFrame.constantPiece {n : Nat} (F : LagrangianFrame n) (a b : Rational) (ordered : a < b) :
    LagrangianPiece n where
  start := a
  stop := b
  ordered := ordered
  xEntries := constPolyMatrix F.x
  yEntries := constPolyMatrix F.y
  isotropic := fun t => by rw [eval_constPolyMatrix, eval_constPolyMatrix]; exact F.isotropic
  gap := F.plusImagInverse.actionMajorant⁻¹
  gap_pos := inv_pos_direct F.plusImagInverse.actionMajorant_pos
  gap_lower := fun t _ v => by
    rw [eval_constPolyMatrix, eval_constPolyMatrix]
    exact (F.plusImagInverse.action_lower F.plusImagInverse_scalar v).trans_eq (norm_plusImag_eq_sum F.isotropic v)

/-- Add a stationary frame to a single piece on its original interval. -/
@[expose] def LagrangianPiece.stabilize {m n : Nat} (F : LagrangianFrame n) (p : LagrangianPiece m) :
    LagrangianPiece (m + n) :=
  p.directSum (F.constantPiece p.start p.stop p.ordered) rfl rfl

/-- The two evaluated coordinates of a stabilized piece are the original block diagonals. -/
theorem LagrangianPiece.stabilize_eval {m n : Nat} (F : LagrangianFrame n) (p : LagrangianPiece m) (t : Rational) :
    (p.stabilize F).evalX t = block (p.evalX t) (Rectangular.ofFn fun _ _ => 0) (Rectangular.ofFn fun _ _ => 0) F.x ∧
      (p.stabilize F).evalY t =
        block (p.evalY t) (Rectangular.ofFn fun _ _ => 0) (Rectangular.ofFn fun _ _ => 0) F.y := by
  constructor
  · change Evaluation.evalMatrix ⟨t, 0⟩ (directSumPolyMatrix p.xEntries (constPolyMatrix F.x)) = _
    rw [eval_directSumPolyMatrix, eval_constPolyMatrix]; rfl
  · change Evaluation.evalMatrix ⟨t, 0⟩ (directSumPolyMatrix p.yEntries (constPolyMatrix F.y)) = _
    rw [eval_directSumPolyMatrix, eval_constPolyMatrix]; rfl

namespace LagrangianPath

/-- Add the same stationary summand to every piece while retaining the original joins. -/
@[expose] def stabilize {m n : Nat} (F : LagrangianFrame n) {ps : List (LagrangianPiece m)} :
    LagrangianPath ps → LagrangianPath (ps.map (LagrangianPiece.stabilize F))
  | .single p => .single (p.stabilize F)
  | .cons p q bound hx hy tail => .cons (p.stabilize F) (q.stabilize F) bound
      (by
        change (p.stabilize F).evalX p.stop = (q.stabilize F).evalX q.start
        rw [(p.stabilize_eval F p.stop).1, (q.stabilize_eval F q.start).1, hx])
      (by
        change (p.stabilize F).evalY p.stop = (q.stabilize F).evalY q.start
        rw [(p.stabilize_eval F p.stop).2, (q.stabilize_eval F q.start).2, hy]) (tail.stabilize F)

/-- The final piece has the same stationary summand as every preceding piece. -/
theorem stabilize_lastPiece {m n : Nat} (F : LagrangianFrame n) {ps : List (LagrangianPiece m)}
    (path : LagrangianPath ps) : (path.stabilize F).lastPiece = path.lastPiece.stabilize F := by
  induction path with
  | single => rfl
  | cons _ _ _ _ _ _ ih => exact ih

/-- A stationary summand preserves synchronization with a second path. -/
def SameMesh.stabilizeLeft {m n k : Nat} {ps : List (LagrangianPiece m)} {qs : List (LagrangianPiece n)}
    {a : LagrangianPath ps} {b : LagrangianPath qs} (mesh : a.SameMesh b) (F : LagrangianFrame k) :
    (a.stabilize F).SameMesh b :=
  match mesh with
  | .single lo hi => .single lo hi
  | .cons lo hi tail => .cons lo hi (tail.stabilizeLeft F)

/-- The initial change of frame on the moving summand extends by the identity on the stationary one. -/
def FrameClosure.stabilize {m n : Nat} {p : LagrangianPiece m} {ps : List (LagrangianPiece m)}
    {path : LagrangianPath (p :: ps)} (closed : path.FrameClosure) (F : LagrangianFrame n) :
    (path.stabilize F).FrameClosure := by
  let z : Rectangular Canonical m n := Rectangular.ofFn fun _ _ => 0
  let w : Rectangular Canonical n m := Rectangular.ofFn fun _ _ => 0
  refine ⟨block closed.basis z w identity, ?_, ?_, ?_⟩
  · rw [SquareMatrix.Determinant.Laplace.scalarDeterminant_blockUpper, ← scaleIdentity_one_eq_identity,
      scalarDeterminant_scaleIdentity, one_pow, mul_one, closed.unitNorm]
  · unfold stopX startX
    rw [stabilize_lastPiece]
    change (path.lastPiece.stabilize F).evalX path.lastPiece.stop = mul ((p.stabilize F).evalX p.start) _
    rw [(path.lastPiece.stabilize_eval F path.lastPiece.stop).1, (p.stabilize_eval F p.start).1,
      mul_blockDiagonal, mul_identity]
    exact congrArg (fun A => block A z w F.x) closed.horizontal
  · unfold stopY startY
    rw [stabilize_lastPiece]
    change (path.lastPiece.stabilize F).evalY path.lastPiece.stop = mul ((p.stabilize F).evalY p.start) _
    rw [(path.lastPiece.stabilize_eval F path.lastPiece.stop).2, (p.stabilize_eval F p.start).2,
      mul_blockDiagonal, mul_identity]
    exact congrArg (fun A => block A z w F.y) closed.vertical

end LagrangianPath
end Purelib.LinearAlgebra.Symplectic
