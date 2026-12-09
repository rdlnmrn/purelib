module

public import Purelib.LinearAlgebra.Symplectic.Lagrangian
import Purelib.LinearAlgebra.Matrix.Determinant.Schur
public import Purelib.LinearAlgebra.Symplectic.FrameEmbedding
import Purelib.Data.List.Map
meta import Purelib.Elab.ConstructiveInjectivity

/-! Endpoint changes of basis for polynomial frame paths and their behavior under symplectic action. -/

public section

namespace Purelib.LinearAlgebra.Symplectic

open Purelib.Data
open Rat.Fraction (Rational)
open Gaussian.Basic (Canonical)
open Gaussian.Norm.Basic (normSq)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Matrix.Multiplication (mul identity)
open Purelib.LinearAlgebra.Matrix.Multiplication renaming mul_assoc → mat_mul_assoc
open Purelib.LinearAlgebra.Matrix.Determinant.Laplace
open Purelib.LinearAlgebra.PolynomialMatrix

/-- Evaluating a transformed polynomial frame gives the corresponding two block matrix products. -/
theorem LagrangianPiece.applySymplectic_eval {n : Nat} (p : LagrangianPiece n) (S : SymplecticBlock n) (t : Rational) :
    (p.applySymplectic S).evalX t = SquareMatrix.add (mul S.a (p.evalX t)) (mul S.b (p.evalY t)) ∧
      (p.applySymplectic S).evalY t = SquareMatrix.add (mul S.c (p.evalX t)) (mul S.d (p.evalY t)) := by
  dsimp only [LagrangianPiece.evalX, LagrangianPiece.evalY, LagrangianPiece.applySymplectic]
  constructor <;> rw [eval_addPolyMatrix, eval_constMulPolyMatrix, eval_constMulPolyMatrix]

/-- Evaluating after a constant symplectic action gives the action on the evaluated frame. -/
theorem LagrangianPiece.frameAt_applySymplectic {n : Nat} (p : LagrangianPiece n) (S : SymplecticBlock n)
    (t : Rational) (inside : p.start ≤ t ∧ t ≤ p.stop) :
    (p.applySymplectic S).frameAt t inside = (p.frameAt t inside).applySymplectic S := by
  have evaluated := (p.applySymplectic S).frameAt_blocks t inside
  have transformed := (p.frameAt t inside).applySymplectic_blocks S
  have source := p.frameAt_blocks t inside
  rw [source.1, source.2] at transformed
  have blocks := p.applySymplectic_eval S t
  exact LagrangianFrame.eq_of_blocks (evaluated.1.trans (blocks.1.trans transformed.1.symm))
    (evaluated.2.trans (blocks.2.trans transformed.2.symm))

namespace LagrangianPath

/-- A uniform action gap for the matrix pairing a fixed frame against every frame of the path. -/
@[expose] def PairGap {n : Nat} {pieces : List (LagrangianPiece n)} (_ : LagrangianPath pieces)
    (A : LagrangianFrame n) (g : Rational) : Prop :=
  ∀ q ∈ pieces, ∀ t, ∀ hi : q.start ≤ t ∧ t ≤ q.stop, ∀ v,
    g * Gaussian.Norm.vector v ≤
      Gaussian.Norm.vector (Matrix.Multiplication.matrixVector (A.pairMatrix (q.frameAt t hi)) v)

/-- Moving the reference and all path frames by the same symplectic map preserves the exact gap. -/
theorem PairGap.applySymplectic {n : Nat} {pieces : List (LagrangianPiece n)} {path : LagrangianPath pieces}
    {A : LagrangianFrame n} {g : Rational} (gap : path.PairGap A g) (S : SymplecticBlock n) :
    (path.applySymplectic S).PairGap (A.applySymplectic S) g := by
  intro q mem
  obtain ⟨p, hp, rfl⟩ := Purelib.Data.List.Map.mem_map.mp mem
  intro t inside v
  rw [p.frameAt_applySymplectic S t inside, LagrangianFrame.pairMatrix_applySymplectic]
  exact gap p hp t inside v

/-- The endpoint frame records contain the actual coordinate blocks of the matched path. -/
theorem endpointFrameBlocks {n : Nat} {p : LagrangianPiece n} {ps : List (LagrangianPiece n)}
    (path : LagrangianPath (p :: ps)) :
    (path.startFrame.x, path.startFrame.y) = (path.startX, path.startY) ∧
    (path.stopFrame.x, path.stopFrame.y) = (path.stopX, path.stopY) := by
  have first := p.frameAt_blocks p.start ⟨le_rfl, p.ordered.le⟩
  have last := path.lastPiece.frameAt_blocks path.lastPiece.stop ⟨path.lastPiece.ordered.le, le_rfl⟩
  exact ⟨Prod.ext first.1 first.2, Prod.ext last.1 last.2⟩

/-- The symplectic action on an entire path acts on its first frame by the same four blocks. -/
theorem applySymplectic_startBlocks {n : Nat} {p : LagrangianPiece n} {ps : List (LagrangianPiece n)}
    (path : LagrangianPath (p :: ps)) (S : SymplecticBlock n) :
    ((path.applySymplectic S).startX, (path.applySymplectic S).startY) = S.act (path.startX, path.startY) :=
  Prod.ext (p.applySymplectic_eval S p.start).1 (p.applySymplectic_eval S p.start).2

/-- The symplectic action on an entire path acts on its last frame by the same four blocks. -/
theorem applySymplectic_stopBlocks {n : Nat} {ps : List (LagrangianPiece n)}
    (path : LagrangianPath ps) (S : SymplecticBlock n) :
    ((path.applySymplectic S).stopX, (path.applySymplectic S).stopY) = S.act (path.stopX, path.stopY) := by
  unfold stopX stopY
  rw [applySymplectic_lastPiece]
  exact Prod.ext (path.lastPiece.applySymplectic_eval S path.lastPiece.stop).1
    (path.lastPiece.applySymplectic_eval S path.lastPiece.stop).2

/-- The endpoints of a transformed path are the transforms of its original endpoint frames. -/
theorem applySymplectic_endpointFrames {n : Nat} {p : LagrangianPiece n} {ps : List (LagrangianPiece n)}
    (path : LagrangianPath (p :: ps)) (S : SymplecticBlock n) :
    (path.applySymplectic S).startFrame = path.startFrame.applySymplectic S ∧
    (path.applySymplectic S).stopFrame = path.stopFrame.applySymplectic S := by
  refine ⟨p.frameAt_applySymplectic S _ _, ?_⟩
  have last := congrArg (fun q : LagrangianPiece n => q.frameAt q.stop ⟨q.ordered.le, le_rfl⟩)
    (path.applySymplectic_lastPiece S)
  exact last.trans (path.lastPiece.frameAt_applySymplectic S _ _)

/-- Matched endpoint frames still agree after applying an ambient symplectic change of coordinates. -/
theorem applySymplectic_join {n : Nat} {ps : List (LagrangianPiece n)} {q : LagrangianPiece n}
    {qs : List (LagrangianPiece n)} {first : LagrangianPath ps} {second : LagrangianPath (q :: qs)}
    (S : SymplecticBlock n) (x : first.stopX = second.startX) (y : first.stopY = second.startY) :
    (first.applySymplectic S).stopX = (second.applySymplectic S).startX ∧
      (first.applySymplectic S).stopY = (second.applySymplectic S).startY := by
  have same := (first.applySymplectic_stopBlocks S).trans
    ((congrArg S.act (Prod.ext x y)).trans (second.applySymplectic_startBlocks S).symm)
  exact ⟨congrArg Prod.fst same, congrArg Prod.snd same⟩

/-- The ordered nonempty list of pieces determines its matched Lagrangian path. -/
theorem eq_of_same_pieces {n : Nat} : ∀ {pieces : List (LagrangianPiece n)} (a b : LagrangianPath pieces), a = b
  | _, .single _, .single _ => rfl
  | _, .cons _ _ _ _ _ rest, .cons _ _ _ _ _ other => by rw [eq_of_same_pieces rest other]

/-- Reading the last frame piece is invariant under transport of the list of original pieces. -/
theorem lastPiece_eq_of_pieces_eq {n : Nat} {ps qs : List (LagrangianPiece n)} (same : ps = qs)
    (a : LagrangianPath ps) (b : LagrangianPath qs) : a.lastPiece = b.lastPiece := by
  subst qs
  rw [eq_of_same_pieces a b]

set_option genInjectivity false in
/-- An endpoint change of frame of unit determinant norm, so both frames span the same Lagrangian. -/
structure FrameClosure {n : Nat} {p : LagrangianPiece n} {tail : List (LagrangianPiece n)}
    (path : LagrangianPath (p :: tail)) where
  /-- The common right change of basis for both frame blocks. -/ basis : SquareMatrix Canonical n
  /-- The unnormalized Souriau determinant retains its scale under this change. -/
  unitNorm : normSq (scalarDeterminant n basis) = 1
  /-- The endpoint horizontal blocks are related by this basis. -/ horizontal : path.stopX = mul path.startX basis
  /-- The endpoint vertical blocks are related by this basis. -/ vertical : path.stopY = mul path.startY basis

constructive_injectivity FrameClosure

/-- A periodic frame closes with the identity change of basis. -/
def FrameClosure.periodic {n : Nat} {p : LagrangianPiece n} {tail : List (LagrangianPiece n)}
    (path : LagrangianPath (p :: tail)) (hx : path.stopX = path.startX) (hy : path.stopY = path.startY) :
    FrameClosure path :=
  ⟨identity, by
      rw [← scaleIdentity_one_eq_identity, scalarDeterminant_scaleIdentity, one_pow, Gaussian.Norm.Basic.normSq_one],
    hx.trans (mul_identity _).symm, hy.trans (mul_identity _).symm⟩

/-- An ambient symplectic transformation preserves the original endpoint change of basis. -/
def FrameClosure.applySymplectic {n : Nat} {p : LagrangianPiece n} {tail : List (LagrangianPiece n)}
    {path : LagrangianPath (p :: tail)} (closed : FrameClosure path) (S : SymplecticBlock n) :
    FrameClosure (path.applySymplectic S) := by
  have transform (A B : SquareMatrix Canonical n) :
      SquareMatrix.add (mul A path.stopX) (mul B path.stopY) =
        mul (SquareMatrix.add (mul A path.startX) (mul B path.startY)) closed.basis := by
    rw [closed.horizontal, closed.vertical, add_eq_arithAdd, add_eq_arithAdd, SquareMatrix.Arithmetic.add_mul,
      mat_mul_assoc, mat_mul_assoc]
  let q := path.lastPiece
  have first := p.applySymplectic_eval S p.start
  have last := q.applySymplectic_eval S q.stop
  refine ⟨closed.basis, closed.unitNorm, ?_, ?_⟩
  · unfold stopX startX
    rw [applySymplectic_lastPiece]
    exact last.1.trans ((transform S.a S.b).trans (congrArg (fun A => mul A closed.basis) first.1.symm))
  · unfold stopY startY
    rw [applySymplectic_lastPiece]
    exact last.2.trans ((transform S.c S.d).trans (congrArg (fun A => mul A closed.basis) first.2.symm))

end LagrangianPath
end Purelib.LinearAlgebra.Symplectic
