module

public import Purelib.LinearAlgebra.SpectralFlow.Maslov.Symplectic
import Purelib.LinearAlgebra.SpectralFlow.Maslov.Homotopy
import Purelib.Data.List.Map
public import Purelib.LinearAlgebra.Symplectic.Stabilization
import Purelib.LinearAlgebra.SpectralFlow.Maslov.Additivity
import Purelib.LinearAlgebra.Matrix.Hermitian.Dilation
import Purelib.LinearAlgebra.Matrix.Hermitian.Inertia.Stability
import Purelib.LinearAlgebra.Matrix.Blocks.Multiplication

/-! Stabilization and arbitrary symplectic invariance of the closed Souriau index. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Maslov

open Purelib.Data
open Gaussian.Basic (Canonical)
open Rat.Fraction (Rational)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Matrix (Rectangular)
open Purelib.LinearAlgebra.Matrix.Blocks (block block_identity)
open Purelib.LinearAlgebra.Matrix.Multiplication (identity mul matrixVector)
open Purelib.LinearAlgebra.Gaussian.Norm (vector)
open Purelib.LinearAlgebra.Matrix.Multiplication renaming mul_assoc → mat_mul_assoc
open Purelib.LinearAlgebra.Matrix.Hermitian
open Purelib.LinearAlgebra.Symplectic

private abbrev diagonal {m n : Nat} (A : SquareMatrix Canonical m) (B : SquareMatrix Canonical n) :=
  block A (Rectangular.ofFn fun _ _ => 0) (Rectangular.ofFn fun _ _ => 0) B

private abbrev coords {n : Nat} (v : SquareMatrix Canonical n × SquareMatrix Canonical n) := souriauRay v.1 v.2

private theorem compare_stabilized {m n : Nat} {p : LagrangianPiece m} {ps : List (LagrangianPiece m)}
    (path : LagrangianPath (p :: ps)) (closed : path.FrameClosure) (F : LagrangianFrame n)
    (fs : List (SymplecticBlock m)) (gs : List (SymplecticBlock (m + n))) (s : Canonical)
    (read : ∀ X Y, coords (SymplecticBlock.actFactors gs (diagonal X F.x, diagonal Y F.y)) =
      coords (SymplecticBlock.actFactors fs (X, Y)) * s) :
    closedMaslovIndex ((path.stabilize F).applyFactors gs)
        (souriauRay_of_frameClosure ((closed.stabilize F).applyFactors gs)) =
      closedMaslovIndex (path.applyFactors fs) (souriauRay_of_frameClosure (closed.applyFactors fs)) := by
  let b := (p.stabilize F).applyFactors gs
  have matchPiece (q : LagrangianPiece m) (t : Rational) :
      souriauRay (((q.stabilize F).applyFactors gs).evalX t) (((q.stabilize F).applyFactors gs).evalY t) =
        souriauRay ((q.applyFactors fs).evalX t) ((q.applyFactors fs).evalY t) * s := by
    have target := congrArg coords ((q.stabilize F).applyFactors_eval gs t)
    have source := congrArg coords (q.applyFactors_eval fs t)
    rw [(q.stabilize_eval F t).1, (q.stabilize_eval F t).2] at target
    exact target.trans ((read _ _).trans (congrArg (fun z => z * s) source.symm))
  have nz : s ≠ 0 := by
    intro zero
    let e := pieceSouriauEdge b
    have val : e.evalAt e.lower = 0 := by
      dsimp only [e, b]
      rw [pieceSouriauEdge_evalAt, matchPiece, zero, mul_zero]
    have clear := e.clearance.eval_ne_zero ⟨le_rfl, e.proper.le⟩
    exact clear.elim (fun bad => bad (congrArg Canonical.re val)) (fun bad => bad (congrArg Canonical.im val))
  have mesh := (((LagrangianPath.SameMesh.refl path).applyFactorsLeft fs).symm.stabilizeLeft F).applyFactorsLeft gs
  apply closedMaslovIndex_eq_of_scaled_ray mesh.symm s nz
  intro k x y hx hy t
  rw [← LagrangianPath.factorPieces_cons] at hx hy
  obtain ⟨u, hu, rfl⟩ := LagrangianPath.lookup_factorPieces fs _ k x hx
  obtain ⟨v, hv, rfl⟩ := LagrangianPath.lookup_factorPieces_map (LagrangianPiece.stabilize F) gs (p :: ps) k y hy
  rw [hu] at hv
  cases hv
  exact matchPiece u t

/-- Adding a stationary Lagrangian summand preserves the closed Maslov index. -/
theorem closedMaslovIndex_stabilize {m n : Nat} {p : LagrangianPiece m} {ps : List (LagrangianPiece m)}
    (path : LagrangianPath (p :: ps)) (closed : path.FrameClosure) (F : LagrangianFrame n) :
    closedMaslovIndex (path.stabilize F) (souriauRay_of_frameClosure (closed.stabilize F)) =
      closedMaslovIndex path (souriauRay_of_frameClosure closed) :=
  compare_stabilized path closed F [] [] (souriauRay F.x F.y) (fun X Y => souriauRay_blockDiag X Y F.x F.y)

private theorem dilation_product {n : Nat} (A B : SquareMatrix Canonical n) :
    mul (dilation A) (dilation B) = diagonal (mul A (adjoint B)) (mul (adjoint A) B) := by
  rw [dilation_mul, Rectangular.adjoint_square, Rectangular.adjoint_square]
  rfl

private theorem dilation_inverse {n : Nat} (A B : SquareMatrix Canonical n) (right : mul A B = identity)
    (left : mul B A = identity) : mul (dilation A) (dilation (adjoint B)) = identity := by
  rw [dilation_product, adjoint_adjoint, ← adjoint_mul, left, adjoint_identity, right]
  exact block_identity n n

private theorem constantPiece_eval {n : Nat} (F : LagrangianFrame n) (a b : Rational) (ord : a < b) (t : Rational) :
    (F.constantPiece a b ord).evalX t = F.x ∧ (F.constantPiece a b ord).evalY t = F.y := by
  unfold LagrangianPiece.evalX LagrangianPiece.evalY LagrangianFrame.constantPiece
  exact ⟨eval_constPolyMatrix F.x _, eval_constPolyMatrix F.y _⟩

private def constantPathOn {m n : Nat} (F : LagrangianFrame n) :
    {qs : List (LagrangianPiece m)} → LagrangianPath qs →
      LagrangianPath (qs.map fun q => F.constantPiece q.start q.stop q.ordered)
  | [_], .single q => .single (F.constantPiece q.start q.stop q.ordered)
  | q :: r :: _, .cons _ _ bound _ _ rest =>
    .cons (F.constantPiece q.start q.stop q.ordered) (F.constantPiece r.start r.stop r.ordered) bound
      ((constantPiece_eval F q.start q.stop q.ordered q.stop).1.trans
        (constantPiece_eval F r.start r.stop r.ordered r.start).1.symm)
      ((constantPiece_eval F q.start q.stop q.ordered q.stop).2.trans
        (constantPiece_eval F r.start r.stop r.ordered r.start).2.symm)
      (constantPathOn F rest)

private def sameMesh_constantPathOn {m n : Nat} (F : LagrangianFrame n) :
    {qs : List (LagrangianPiece m)} → (ch : LagrangianPath qs) → ch.SameMesh (constantPathOn F ch)
  | [_], .single _ => .single rfl rfl
  | _ :: _ :: _, .cons _ _ _ _ _ rest => .cons rfl rfl (sameMesh_constantPathOn F rest)

private theorem directSum_constantPathOn_lastPiece {m n : Nat} (F : LagrangianFrame n) :
    {a : LagrangianPiece m} → {as : List (LagrangianPiece m)} → (ch : LagrangianPath (a :: as)) →
      (LagrangianPath.directSum (sameMesh_constantPathOn F ch)).lastPiece = (ch.stabilize F).lastPiece
  | _, [], .single _ => rfl
  | _, _ :: _, .cons _ _ _ _ _ rest => directSum_constantPathOn_lastPiece F rest

private def sameMesh_stabilize_directSum {m n : Nat} (F : LagrangianFrame n) :
    {a : LagrangianPiece m} → {as : List (LagrangianPiece m)} → (ch : LagrangianPath (a :: as)) →
      (ch.stabilize F).SameMesh (LagrangianPath.directSum (sameMesh_constantPathOn F ch))
  | _, [], .single _ => .single rfl rfl
  | _, _ :: _, .cons _ _ _ _ _ rest => .cons rfl rfl (sameMesh_stabilize_directSum F rest)

private theorem stabilize_directSum_lookup {m n : Nat} (F : LagrangianFrame n) :
    {a : LagrangianPiece m} → {as : List (LagrangianPiece m)} → (ch : LagrangianPath (a :: as)) →
      ∀ (k : Nat) (q1 q2 : LagrangianPiece (m + n)),
        ((a :: as).map (LagrangianPiece.stabilize F))[k]? = some q1 →
        (LagrangianPath.directSumHead (sameMesh_constantPathOn F ch) ::
          LagrangianPath.directSumTail (sameMesh_constantPathOn F ch))[k]? = some q2 →
        q1 = q2
  | _, [], .single _, 0, _, _, h1, h2 => by cases h1; cases h2; rfl
  | _, [], .single _, _ + 1, _, _, h1, _ => by cases h1
  | _, _ :: _, .cons _ _ _ _ _ _, 0, _, _, h1, h2 => by cases h1; cases h2; rfl
  | _, _ :: _, .cons _ _ _ _ _ rest, k + 1, q1, q2, h1, h2 =>
    stabilize_directSum_lookup F rest k q1 q2 h1 h2

/-- Adding a stationary transverse Lagrangian summand preserves the open Souriau Maslov index. -/
theorem maslovIndex_stabilize {m n : Nat} {p : LagrangianPiece m} {ps : List (LagrangianPiece m)}
    (path : LagrangianPath (p :: ps)) (F : LagrangianFrame n)
    (gA gB gF : Rational) (ha : 0 < gA) (hb : 0 < gB) (hf : 0 < gF)
    (gapA : ∀ v, gA * vector v ≤ vector (matrixVector path.startX v))
    (gapB : ∀ v, gB * vector v ≤ vector (matrixVector path.stopX v))
    (gapF : ∀ v, gF * vector v ≤ vector (matrixVector F.x v)) :
    let gA' := min gA gF
    let gB' := min gB gF
    have ha' : 0 < gA' := Rat.Fraction.Order.Basic.lt_min ha hf
    have hb' : 0 < gB' := Rat.Fraction.Order.Basic.lt_min hb hf
    have gapA' : ∀ v, gA' * vector v ≤ vector (matrixVector (path.stabilize F).startX v) := fun v => by
      change min gA gF * vector v ≤ vector (matrixVector ((p.stabilize F).evalX p.start) v)
      rw [(p.stabilize_eval F p.start).1]
      exact blockDiag_actionGap path.startX F.x gapA gapF v
    have gapB' : ∀ v, gB' * vector v ≤ vector (matrixVector (path.stabilize F).stopX v) := fun v => by
      have eq : (path.stabilize F).stopX = diagonal path.stopX F.x := by
        unfold LagrangianPath.stopX
        rw [path.stabilize_lastPiece F]
        exact (path.lastPiece.stabilize_eval F path.lastPiece.stop).1
      rw [eq]
      exact blockDiag_actionGap path.stopX F.x gapB gapF v
    maslovIndex (path.stabilize F) gA' gB' ha' hb' gapA' gapB' =
      maslovIndex path gA gB ha hb gapA gapB := by
  intro gA' gB' ha' hb' gapA' gapB'
  let cp := constantPathOn F path
  let mesh := sameMesh_constantPathOn F path
  have gapAll : ∀ q ∈ (p :: ps).map (fun r => F.constantPiece r.start r.stop r.ordered),
      ∀ t, q.start ≤ t ∧ t ≤ q.stop → ∀ v, gF * vector v ≤ vector (matrixVector (q.evalX t) v) := by
    intro q mem t _ v
    obtain ⟨r, _, rfl⟩ := Purelib.Data.List.Map.mem_map.mp mem
    rw [(constantPiece_eval F r.start r.stop r.ordered t).1]
    exact gapF v
  have constZero := maslovIndex_zero_of_transverse cp gF hf gapAll
  have hStabEq : maslovIndex (path.stabilize F) gA' gB' ha' hb' gapA' gapB' =
      maslovIndex (LagrangianPath.directSum mesh) gA' gB' ha' hb'
        (by
          have hS : (LagrangianPath.directSum mesh).startX = (path.stabilize F).startX := by
            cases path <;> rfl
          rw [hS]; exact gapA')
        (by
          have hE : (LagrangianPath.directSum mesh).stopX = (path.stabilize F).stopX := by
            unfold LagrangianPath.stopX
            rw [directSum_constantPathOn_lastPiece F path]
          rw [hE]; exact gapB') := by
    apply maslovIndex_eq_of_pointwise_eq (path.stabilize F) (LagrangianPath.directSum mesh)
      (sameMesh_stabilize_directSum F path)
      (fun k q1 q2 h1 h2 t => by rw [stabilize_directSum_lookup F path k q1 q2 h1 h2]; exact ⟨rfl, rfl⟩)
    refine ⟨by cases path <;> rfl, by cases path <;> rfl,
      by unfold LagrangianPath.stopX; rw [directSum_constantPathOn_lastPiece F path],
      by unfold LagrangianPath.stopY; rw [directSum_constantPathOn_lastPiece F path]⟩
  rw [hStabEq, maslovIndex_directSum mesh gA gB gF gF ha hb hf hf gapA gapB
    (gapAll _ (List.Mem.head _) _ ⟨Rat.Fraction.Order.Basic.le_refl _, p.ordered.le⟩)
    (gapAll _ (lastPiece_mem cp) _ ⟨cp.lastPiece.ordered.le, Rat.Fraction.Order.Basic.le_refl _⟩)
    gA' gB' ha' hb' _ _, constZero, add_zero]

/-- Every invertible horizontal change of basis, together with its inverse adjoint on the vertical
coordinates, preserves the closed Maslov index. -/
theorem closedMaslovIndex_diagonalChange {n : Nat} (A B : SquareMatrix Canonical n)
    (left : mul B A = identity) :
    PreservesClosedIndex (SymplecticBlock.diagonalChange A B left) := by
  have right : mul A B = identity := mul_eq_identity_comm left
  let I : SquareMatrix Canonical n := identity
  let swap := dilation I
  let H := dilation A
  let K := dilation (adjoint B)
  have unit : mul swap swap = identity := by
    change mul (dilation identity) (dilation identity) = identity
    rw [dilation_product, adjoint_identity, identity_mul]
    exact block_identity n n
  have hk : mul H K = identity := dilation_inverse A B right left
  have kh : mul K H = identity := by
    change mul (dilation (adjoint B)) (dilation A) = identity
    rw [dilation_product, adjoint_adjoint, ← adjoint_mul, right, adjoint_identity, left]
    exact block_identity n n
  let first := SymplecticBlock.diagonalChange swap swap unit
  let second := SymplecticBlock.diagonalChange H K kh
  have hFirst : PreservesClosedIndex first :=
    closedMaslovIndex_hermitianDiagonal swap swap (dilation_hermitian I) (dilation_hermitian I) unit
  have hSecond : PreservesClosedIndex second :=
    closedMaslovIndex_hermitianDiagonal H K (dilation_hermitian A) (dilation_hermitian (adjoint B)) kh
  intro p ps path closed
  let F := LagrangianFrame.horizontal n
  let lifted := path.stabilize F
  let closure := closed.stabilize F
  have replay : closedMaslovIndex (lifted.applyFactors [first, second])
        (souriauRay_of_frameClosure (closure.applyFactors [first, second])) =
      closedMaslovIndex lifted (souriauRay_of_frameClosure closure) :=
    (hSecond (lifted.applySymplectic first) (closure.applySymplectic first)).trans (hFirst lifted closure)
  have product (M : SquareMatrix Canonical n) :
      mul (dilation M) swap = diagonal M (adjoint M) := by
    change mul (dilation M) (dilation identity) = _
    rw [dilation_product, adjoint_identity, mul_identity, mul_identity]
  let D := SymplecticBlock.diagonalChange A B left
  let s := souriauRay (mul (adjoint A) F.x) (mul B F.y)
  have ray (X Y : SquareMatrix Canonical n) :
      coords (SymplecticBlock.actFactors [first, second] (diagonal X F.x, diagonal Y F.y)) =
        coords (SymplecticBlock.actFactors [D] (X, Y)) * s := by
    change coords ((SymplecticBlock.diagonalChange H K kh).act
      ((SymplecticBlock.diagonalChange swap swap unit).act _)) = coords (D.act _) * s
    simp only [SymplecticBlock.diagonalChange_act, (isHermitian_iff_adjoint swap).mp (dilation_hermitian I),
      (isHermitian_iff_adjoint K).mp (dilation_hermitian (adjoint B))]
    change souriauRay (mul (dilation A) (mul swap (diagonal X F.x)))
      (mul (dilation (adjoint B)) (mul swap (diagonal Y F.y))) = coords (D.act (X, Y)) * s
    rw [← mat_mul_assoc, ← mat_mul_assoc, product, product, adjoint_adjoint, mul_blockDiagonal, mul_blockDiagonal]
    dsimp only [D]
    rw [SymplecticBlock.diagonalChange_act]
    exact souriauRay_blockDiag _ _ _ _
  exact (compare_stabilized path closed F [D] [first, second] s ray).symm.trans
    (replay.trans (closedMaslovIndex_stabilize path closed F))

/-- Every ambient symplectic transformation preserves the closed Souriau Maslov index of a
geometrically closed polynomial Lagrangian path, including singular endpoints. -/
theorem closedMaslovIndex_symplectic {n : Nat} {p : LagrangianPiece n} {ps : List (LagrangianPiece n)}
    (path : LagrangianPath (p :: ps)) (closed : path.FrameClosure) (S : SymplecticBlock n) :
    closedMaslovIndex (path.applySymplectic S) (souriauRay_of_frameClosure (closed.applySymplectic S)) =
      closedMaslovIndex path (souriauRay_of_frameClosure closed) :=
  preservesClosedIndex_of_diagonalChanges closedMaslovIndex_diagonalChange S path closed

/-- Computing the open, capped Souriau index of a geometrically closed path relative to any
transverse reference gives the same integer as winding the original uncapped path. -/
theorem maslovIndexRel_eq_closed_of_frameClosure {n : Nat} {p : LagrangianPiece n} {ps : List (LagrangianPiece n)}
    (path : LagrangianPath (p :: ps)) (closed : path.FrameClosure) (ref : LagrangianFrame n)
    (a b : Rational) (ha : 0 < a) (hb : 0 < b)
    (start : ∀ v, a * vector v ≤ vector (matrixVector (path.applySymplectic ref.referenceToVertical).startX v))
    (stop : ∀ v, b * vector v ≤ vector (matrixVector (path.applySymplectic ref.referenceToVertical).stopX v)) :
    maslovIndexRel path ref a b ha hb start stop = closedMaslovIndex path (souriauRay_of_frameClosure closed) := by
  rw [maslovIndexRel_eq]
  exact (maslovIndex_eq_closed_of_frameClosure _ (closed.applySymplectic ref.referenceToVertical)
    a b ha hb start stop).trans (closedMaslovIndex_symplectic path closed ref.referenceToVertical)

end Purelib.LinearAlgebra.SpectralFlow.Maslov
