module

public import Purelib.LinearAlgebra.SpectralFlow.Maslov.Basic
public import Purelib.LinearAlgebra.Symplectic.FrameClosure
import Purelib.Polynomial.Winding.Path.Scaling
import Purelib.Tactic.Ring

/-! Geometric frame closure and symmetries of the closed Souriau index. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Maslov

open Purelib.Data
open Rat.Fraction (Rational)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Matrix.Multiplication (matrixVector mul)
open Purelib.Data.Gaussian.Basic (Canonical conj)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.LinearAlgebra.Matrix.Determinant.Laplace (scalarDeterminant scalarDeterminant_mul)
open Purelib.LinearAlgebra.Gaussian.Norm (vector)
open Purelib.LinearAlgebra.Symplectic

/-- Changing both frame blocks on the right multiplies the Souriau determinant ray by the determinant norm. -/
theorem souriauRay_rightMul {n : Nat} (X Y G : SquareMatrix Canonical n) :
    souriauRay (mul X G) (mul Y G) = souriauRay X Y * ⟨normSq (scalarDeterminant n G), 0⟩ := by
  unfold souriauRay
  rw [minusImag_mul_right, plusImag_mul_right, scalarDeterminant_mul, scalarDeterminant_mul, Gaussian.Basic.conj_mul]
  have scale : scalarDeterminant n G * conj (scalarDeterminant n G) = ⟨normSq (scalarDeterminant n G), 0⟩ := by
    change _ * Canonical.conj _ = _
    rw [Gaussian.Basic.Canonical.mul_conj, Gaussian.Norm.Basic.normSq_eq_canonical]
  rw [← scale]
  ring1

/-- A geometric endpoint closure identifies the entire family of cap rays. -/
theorem souriauRay_caps_of_frameClosure {n : Nat} {p : LagrangianPiece n} {tail : List (LagrangianPiece n)}
    {path : LagrangianPath (p :: tail)} (closed : path.FrameClosure) (s : Rational) :
    souriauRay path.stopX (SquareMatrix.Arithmetic.scale ⟨s, 0⟩ path.stopY) =
      souriauRay path.startX (SquareMatrix.Arithmetic.scale ⟨s, 0⟩ path.startY) := by
  rw [closed.horizontal, closed.vertical, ← mul_scale_left, souriauRay_rightMul, closed.unitNorm]
  exact mul_one _

/-- The original Souriau determinant therefore closes at the endpoints. -/
theorem souriauRay_of_frameClosure {n : Nat} {p : LagrangianPiece n} {tail : List (LagrangianPiece n)}
    {path : LagrangianPath (p :: tail)} (closed : path.FrameClosure) :
    souriauRay path.stopX path.stopY = souriauRay path.startX path.startY := by
  rw [closed.horizontal, closed.vertical, souriauRay_rightMul, closed.unitNorm]
  exact mul_one _

/-- For a geometrically closed frame path with transverse endpoints, the endpoint caps cancel. -/
theorem maslovIndex_eq_closed_of_frameClosure {n : Nat} {p : LagrangianPiece n} {tail : List (LagrangianPiece n)}
    (path : LagrangianPath (p :: tail)) (closed : path.FrameClosure) (a b : Rational) (ha : 0 < a) (hb : 0 < b)
    (start : ∀ v, a * vector v ≤ vector (matrixVector path.startX v))
    (stop : ∀ v, b * vector v ≤ vector (matrixVector path.stopX v)) :
    maslovIndex path a b ha hb start stop = closedMaslovIndex path (souriauRay_of_frameClosure closed) :=
  maslovIndex_eq_closedMaslovIndex path (souriauRay_caps_of_frameClosure closed) a b ha hb start stop

open Purelib.Polynomial.Winding.Path
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr sumFin_add sumFin_mul_left)

private theorem scaled_castStart {s a b c d a' c' : Canonical} (x : a = a') (y : c = c')
    {p : ClearChain a b} {q : ClearChain c d} (sync : SyncChains p q) (h : sync.Scaled s) :
    (sync.castStart x y).Scaled s := by cases x; cases y; exact h

private theorem scaled_castStop {s a b c d b' d' : Canonical} (x : b = b') (y : d = d')
    {p : ClearChain a b} {q : ClearChain c d} (sync : SyncChains p q) (h : sync.Scaled s) :
    (sync.castStop x y).Scaled s := by cases x; cases y; exact h

private theorem sync_scaled {m n : Nat} {p : LagrangianPiece m} {q : LagrangianPiece n}
    {ps : List (LagrangianPiece m)} {qs : List (LagrangianPiece n)}
    {a : LagrangianPath (p :: ps)} {b : LagrangianPath (q :: qs)} (mesh : a.SameMesh b) (s : Canonical)
    (read : ∀ (k : Nat) (x : LagrangianPiece m) (y : LagrangianPiece n),
      (p :: ps)[k]? = some x → (q :: qs)[k]? = some y → ∀ t : Rational,
      souriauRay (y.evalX t) (y.evalY t) = souriauRay (x.evalX t) (x.evalY t) * s) :
    (syncPathSouriauChains mesh).Scaled s := by
  have head (t : Rational) : (pieceSouriauEdge q).evalAt t = (pieceSouriauEdge p).evalAt t * s := by
    rw [pieceSouriauEdge_evalAt, pieceSouriauEdge_evalAt]
    exact read 0 p q rfl rfl t
  match mesh with
  | @LagrangianPath.SameMesh.single _ _ a b _ _ =>
    exact ⟨head, scaled_castStop _ _ (.nil _ _) True.intro⟩
  | @LagrangianPath.SameMesh.cons _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ tail =>
    exact ⟨head, scaled_castStart _ _ _ (sync_scaled tail s (fun k x y => read (k + 1) x y))⟩

/-- Two closed Lagrangian paths have the same Souriau index if their determinant rays
differ by a single nonzero complex scalar on their common mesh. Endpoints may be singular. -/
theorem closedMaslovIndex_eq_of_scaled_ray {m n : Nat} {p : LagrangianPiece m} {q : LagrangianPiece n}
    {ps : List (LagrangianPiece m)} {qs : List (LagrangianPiece n)}
    {a : LagrangianPath (p :: ps)} {b : LagrangianPath (q :: qs)} (mesh : a.SameMesh b) (s : Canonical) (nz : s ≠ 0)
    (closeA : souriauRay a.stopX a.stopY = souriauRay a.startX a.startY)
    (closeB : souriauRay b.stopX b.stopY = souriauRay b.startX b.startY)
    (read : ∀ (k : Nat) (x : LagrangianPiece m) (y : LagrangianPiece n),
      (p :: ps)[k]? = some x → (q :: qs)[k]? = some y → ∀ t : Rational,
      souriauRay (y.evalX t) (y.evalY t) = souriauRay (x.evalX t) (x.evalY t) * s) :
    closedMaslovIndex b closeB = closedMaslovIndex a closeA := by
  have eq := (syncPathSouriauChains mesh).scaled_rawIndex s nz (sync_scaled mesh s read)
  have cancel := congrArg (fun z => ClearEdge.productVertexCorrection z s) closeA
  rw [cancel] at eq
  rw [closedMaslovIndex_eq_rawIndex, closedMaslovIndex_eq_rawIndex]
  exact congrArg (fun k : Int => k / 4) (eq.trans (by ring1))

/-- A uniformly controlled deformation of closed Souriau rays preserves the closed index.
Only the path pieces enter the comparison, so the endpoint frames may meet the reference. -/
theorem closedMaslovIndex_homotopy_invariant {n : Nat}
    (headP : Rational → LagrangianPiece n) (tailP : Rational → List (LagrangianPiece n))
    (family : ∀ u, LagrangianPath (headP u :: tailP u))
    (mesh : ∀ u v, (family u).SameMesh (family v))
    (closed : ∀ u, souriauRay (family u).stopX (family u).stopY = souriauRay (family u).startX (family u).startY)
    (floor lip : Rational) (floorPos : 0 < floor) (lipNonneg : 0 ≤ lip)
    (step : ∀ u v : Rational, 0 ≤ u ∧ u ≤ 1 → 0 ≤ v ∧ v ≤ 1 →
      lip * (v - u) ^ 2 < floor → (syncPathSouriauChains (mesh u v)).NormDom) :
    closedMaslovIndex (family 1) (closed 1) = closedMaslovIndex (family 0) (closed 0) := by
  let loop (u : Rational) : ClosedLoop :=
    ⟨souriauRay (family u).startX (family u).startY, ClearChain.transportStop (closed u) (pathSouriauChain (family u))⟩
  have read (u : Rational) : (loop u).winding = closedMaslovIndex (family u) (closed u) := by
    rw [closedMaslovIndex_eq_rawIndex]
    exact congrArg (fun k : Int => k / 4) (transportStop_rawIndex (closed u) (pathSouriauChain (family u)))
  let sync (u v : Rational) : SyncChains (loop u).chain (loop v).chain :=
    (syncPathSouriauChains (mesh u v)).castStop (closed u) (closed v)
  rw [← read 1, ← read 0]
  exact ClosedLoop.uniform_deformation_winding loop sync floor lip floorPos lipNonneg
    (fun u v hu hv small => SyncChains.normDom_castStop (closed u) (closed v)
      (syncPathSouriauChains (mesh u v)) (step u v hu hv small))

private theorem complex_linear_product {n : Nat} (S : SymplecticBlock n) (X Y : SquareMatrix Canonical n)
    (linear : ∀ i j, S.b i j = -S.c i j ∧ S.d i j = S.a i j) (z : Canonical) (square : z * z = -1) :
    let plus (P Q : SquareMatrix Canonical n) := SquareMatrix.add P (SquareMatrix.Arithmetic.scale z Q)
    plus (SquareMatrix.add (mul S.a X) (mul S.b Y)) (SquareMatrix.add (mul S.c X) (mul S.d Y)) =
      mul (plus S.a S.c) (plus X Y) := by
  apply SquareMatrix.matrix_ext
  intro i j
  dsimp only
  rw [SquareMatrix.add_apply, SquareMatrix.Arithmetic.scale_apply, SquareMatrix.add_apply, SquareMatrix.add_apply]
  simp only [-eq_self, -iff_self, SquareMatrix.Multiplication.mul_apply]
  rw [← sumFin_add, ← sumFin_add, ← sumFin_mul_left, ← sumFin_add]
  apply sumFin_congr
  intro k
  rw [SquareMatrix.add_apply, SquareMatrix.add_apply, SquareMatrix.Arithmetic.scale_apply,
    SquareMatrix.Arithmetic.scale_apply, (linear i k).1, (linear i k).2]
  calc
    _ = (S.a i k + z * S.c i k) * (X k j + z * Y k j) - (1 + z * z) * S.c i k * Y k j := by ring1
    _ = _ := by rw [square]; ring1

/-- An ambient symplectic block commuting with the standard complex structure rotates the Souriau ray
by the fixed factor read on its first block column. -/
theorem souriauRay_complexLinear {n : Nat} (S : SymplecticBlock n) (X Y : SquareMatrix Canonical n)
    (linear : ∀ i j, S.b i j = -S.c i j ∧ S.d i j = S.a i j) :
    souriauRay (SquareMatrix.add (mul S.a X) (mul S.b Y)) (SquareMatrix.add (mul S.c X) (mul S.d Y)) =
      souriauRay X Y * souriauRay S.a S.c := by
  have plus := complex_linear_product S X Y linear ⟨0, 1⟩ (by decide +kernel)
  have minus := complex_linear_product S X Y linear ⟨0, -1⟩ (by decide +kernel)
  unfold souriauRay
  rw [show minusImag _ _ = mul (minusImag S.a S.c) (minusImag X Y) from minus,
    show plusImag _ _ = mul (plusImag S.a S.c) (plusImag X Y) from plus,
    scalarDeterminant_mul, scalarDeterminant_mul, Gaussian.Basic.conj_mul]
  ring1

private theorem mapped_lookup {α β : Type*} (f : α → β) : ∀ (l : List α) (k : Nat) (x : α) (y : β),
    l[k]? = some x → (l.map f)[k]? = some y → y = f x
  | [], k, _, _, h, _ => by cases k <;> cases h
  | _ :: _, 0, _, _, h, j => by cases h; cases j; rfl
  | _ :: l, k + 1, x, y, h, j => mapped_lookup f l k x y h j

/-- Every symplectic transformation commuting with the complex structure preserves the closed Maslov index,
including loops whose endpoints meet the reference Lagrangian. -/
theorem closedMaslovIndex_complexLinear {n : Nat} {p : LagrangianPiece n} {tail : List (LagrangianPiece n)}
    (path : LagrangianPath (p :: tail)) (closed : path.FrameClosure) (S : SymplecticBlock n)
    (linear : ∀ i j, S.b i j = -S.c i j ∧ S.d i j = S.a i j) :
    closedMaslovIndex (path.applySymplectic S) (souriauRay_of_frameClosure (closed.applySymplectic S)) =
      closedMaslovIndex path (souriauRay_of_frameClosure closed) := by
  have atPiece (q : LagrangianPiece n) (t : Rational) :
      souriauRay ((q.applySymplectic S).evalX t) ((q.applySymplectic S).evalY t) =
        souriauRay (q.evalX t) (q.evalY t) * souriauRay S.a S.c := by
    rw [(q.applySymplectic_eval S t).1, (q.applySymplectic_eval S t).2]
    exact souriauRay_complexLinear S _ _ linear
  have nz : souriauRay S.a S.c ≠ 0 := by
    intro zero
    let e := pieceSouriauEdge (p.applySymplectic S)
    have val : e.evalAt e.lower = 0 := by
      dsimp only [e]
      rw [pieceSouriauEdge_evalAt, atPiece, zero, mul_zero]
    have clear := e.clearance.eval_ne_zero ⟨le_rfl, e.proper.le⟩
    exact clear.elim (fun bad => bad (congrArg Canonical.re val)) (fun bad => bad (congrArg Canonical.im val))
  have mesh : ∀ {ps : List (LagrangianPiece n)} (ch : LagrangianPath ps), ch.SameMesh (ch.applySymplectic S) := by
    intro ps ch
    induction ch with
    | single => exact .single rfl rfl
    | cons _ _ _ _ _ _ ih => exact .cons rfl rfl ih
  apply closedMaslovIndex_eq_of_scaled_ray (mesh path) _ nz
  intro k x y h j t
  have eq := mapped_lookup (LagrangianPiece.applySymplectic S) (p :: tail) k x y h j
  rw [eq, atPiece]

end Purelib.LinearAlgebra.SpectralFlow.Maslov
