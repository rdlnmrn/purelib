module

public import Purelib.LinearAlgebra.Symplectic.FrameClosure
import Purelib.LinearAlgebra.Symplectic.GraphChart
import Purelib.LinearAlgebra.Matrix.Hermitian.Diagonalization.Shift
import Purelib.Tactic.Ring

/-! Finite products of symplectic changes of coordinates on polynomial Lagrangian paths. -/

public section

namespace Purelib.LinearAlgebra.Symplectic

open Purelib.Data
open Rat.Fraction (Rational)
open Gaussian.Basic (Canonical)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Matrix.Multiplication (mul)

/-- Apply a list of symplectic factors to coordinates, starting with the head. -/
@[expose] def SymplecticBlock.actFactors {n : Nat} : List (SymplecticBlock n) →
    SquareMatrix Canonical n × SquareMatrix Canonical n → SquareMatrix Canonical n × SquareMatrix Canonical n
  | [], v => v
  | S :: rest, v => actFactors rest (S.act v)

open Purelib.LinearAlgebra.Matrix.Hermitian (IsHermitian adjoint isHermitian_iff_adjoint)
open Purelib.LinearAlgebra.Matrix.Multiplication (identity)
open Purelib.LinearAlgebra.Matrix.Multiplication renaming mul_assoc → mat_mul_assoc

/-- A quarter-turn and three shears realize the cotangent lift of an invertible Hermitian basis change. -/
theorem SymplecticBlock.actFactors_hermitianDiagonal {n : Nat} (A B : SquareMatrix Canonical n)
    (ha : IsHermitian A) (hb : IsHermitian B) (left : mul A B = identity) (right : mul B A = identity)
    (hn : IsHermitian (SquareMatrix.Arithmetic.scale (-1 : Canonical) B))
    (v : SquareMatrix Canonical n × SquareMatrix Canonical n) :
    actFactors [jMatrix n, upperShear A ha, lowerShear (SquareMatrix.Arithmetic.scale (-1 : Canonical) B) hn,
      upperShear A ha] v = (diagonalChange A B right).act v := by
  let neg := SquareMatrix.Arithmetic.scale (-1 : Canonical) (dimension := n)
  let mid := SquareMatrix.add (neg v.2) (mul A v.1)
  have step : SquareMatrix.add (mul (neg B) mid) v.1 = mul B v.2 := by
    dsimp only [mid, neg]
    rw [mul_scale_left, add_eq_arithAdd (SquareMatrix.Arithmetic.scale _ v.2) (mul A v.1),
      SquareMatrix.Arithmetic.mul_add, mul_scale_right,
      ← mat_mul_assoc B A, right, identity_mul]
    apply SquareMatrix.matrix_ext
    intro i j
    rw [SquareMatrix.add_apply, SquareMatrix.Arithmetic.scale_apply, SquareMatrix.Arithmetic.add_apply,
      SquareMatrix.Arithmetic.scale_apply]
    ring1
  have finish : SquareMatrix.add mid (mul A (mul B v.2)) = mul A v.1 := by
    rw [← mat_mul_assoc, left, identity_mul]
    apply SquareMatrix.matrix_ext
    intro i j
    dsimp only [mid, neg]
    rw [SquareMatrix.add_apply, SquareMatrix.add_apply, SquareMatrix.Arithmetic.scale_apply]
    ring1
  simp only [actFactors, jMatrix_act, upperShear_act, lowerShear_act, diagonalChange_act,
    (isHermitian_iff_adjoint B).mp hb]
  change (SquareMatrix.add mid (mul A (SquareMatrix.add (mul (neg B) mid) v.1)),
    SquareMatrix.add (mul (neg B) mid) v.1) = _
  rw [step, finish]

namespace SymplecticBlock

open Purelib.LinearAlgebra.Matrix.Hermitian (adjoint_adjoint adjoint_mul)

private theorem cancel_cross_term (x y t : Canonical) :
    (x + t) + (-1 : Canonical) * (y + t) = x + (-1 : Canonical) * y := by ring1

/-- Postcompose a symplectic transformation with an upper shear. -/
def upperShearAfter {n : Nat} (S : SymplecticBlock n) (H : SquareMatrix Canonical n)
    (h : IsHermitian H) : SymplecticBlock n := by
  let top (X Y : SquareMatrix Canonical n) := SquareMatrix.add X (mul H Y)
  have expand (X Y W : SquareMatrix Canonical n) :
      mul (adjoint (top X Y)) W = SquareMatrix.Arithmetic.add (mul (adjoint X) W) (mul (adjoint Y) (mul H W)) := by
    dsimp only [top]
    rw [adjoint_add, adjoint_mul, (isHermitian_iff_adjoint H).mp h, add_eq_arithAdd,
      SquareMatrix.Arithmetic.add_mul, mat_mul_assoc]
  have columnIso (X Y : SquareMatrix Canonical n) (iso : IsIsotropic X Y) :
      mul (adjoint (top X Y)) Y = mul (adjoint Y) (top X Y) := by
    rw [expand]
    dsimp only [top]
    rw [add_eq_arithAdd, SquareMatrix.Arithmetic.mul_add, iso]
  refine ⟨top S.a S.c, top S.b S.d, S.c, S.d, columnIso _ _ S.ac_iso, columnIso _ _ S.bd_iso, ?_⟩
  rw [expand]
  dsimp only [top]
  rw [add_eq_arithAdd S.b _, SquareMatrix.Arithmetic.mul_add, ← S.ad_sub_cb]
  apply SquareMatrix.matrix_ext
  intro i j
  simp only [SquareMatrix.add_apply, SquareMatrix.Arithmetic.scale_apply, SquareMatrix.Arithmetic.add_apply]
  exact cancel_cross_term _ _ _

/-- Acting by the postcomposed block agrees with acting by its two factors. -/
theorem upperShearAfter_act {n : Nat} (S : SymplecticBlock n) (H : SquareMatrix Canonical n) (h : IsHermitian H)
    (v : SquareMatrix Canonical n × SquareMatrix Canonical n) :
    (S.upperShearAfter H h).act v = (upperShear H h).act (S.act v) := by
  rw [upperShear_act]
  apply Prod.ext
  · change SquareMatrix.add (mul (SquareMatrix.add S.a (mul H S.c)) v.1) (mul (SquareMatrix.add S.b (mul H S.d)) v.2) =
      SquareMatrix.add (SquareMatrix.add (mul S.a v.1) (mul S.b v.2)) (mul H (SquareMatrix.add (mul S.c v.1) _))
    simp only [add_eq_arithAdd, SquareMatrix.Arithmetic.add_mul, SquareMatrix.Arithmetic.mul_add, mat_mul_assoc]
    apply SquareMatrix.matrix_ext
    intro i j
    simp only [SquareMatrix.Arithmetic.add_apply]
    ring1
  · rfl

/-- A finite rational scalar-shear search always finds an invertible horizontal pivot.
The retained graph chart supplies both inverse identities. -/
theorem exists_upperShearAfter_pivot {n : Nat} (S : SymplecticBlock n) :
    ∃ H, ∃ h : IsHermitian H, ∃ P,
      mul P (S.upperShearAfter H h).a = identity ∧ mul (S.upperShearAfter H h).a P = identity := by
  let F := (LagrangianFrame.horizontal n).applySymplectic S
  let choice := LagrangianFrame.commonGraphChart [F]
  let s := choice.val
  let chart := F.graphCoordinates s (choice.property F (List.Mem.head _))
  let H := SquareMatrix.Multiplication.scaleIdentity (n := n) (⟨s, 0⟩ : Canonical)
  let h : IsHermitian H := SquareMatrix.Hermitian.Diagonalization.realScalarIdentity_hermitian s
  have pivot : (S.upperShearAfter H h).a = F.shearHorizontal s := by
    change SquareMatrix.add S.a (mul H S.c) = SquareMatrix.add F.x (SquareMatrix.Arithmetic.scale ⟨s, 0⟩ F.y)
    rw [(LagrangianFrame.horizontal_apply_blocks S).1, (LagrangianFrame.horizontal_apply_blocks S).2,
      scale_eq_mul_scaleIdentity]
  refine ⟨H, h, chart.inverse.inverse, ?_, ?_⟩
  · rw [pivot, chart.inverse.left_identity, chart.unit, scaleIdentity_one_eq_identity]
  · rw [pivot, chart.inverse.right_identity, chart.unit, scaleIdentity_one_eq_identity]

/-- In a chart with horizontal pivot A, the left shear is CA⁻¹ and the right shear is A⁻¹B.
Both are Hermitian by the column and row isotropy identities. -/
theorem pivotShears_hermitian {n : Nat} (S : SymplecticBlock n) (P : SquareMatrix Canonical n)
    (left : mul P S.a = identity) (right : mul S.a P = identity) :
    IsHermitian (mul S.c P) ∧ IsHermitian (mul P S.b) := by
  have first := isIsotropic_rightMul (X := S.a) (Y := S.c) S.ac_iso P
  change mul (adjoint (mul S.a P)) (mul S.c P) = mul (adjoint (mul S.c P)) (mul S.a P) at first
  rw [right, adjoint_identity, identity_mul, mul_identity] at first
  have cancel : mul (adjoint S.a) (adjoint P) = identity := by rw [← adjoint_mul, left, adjoint_identity]
  refine ⟨(isHermitian_iff_adjoint _).2 first.symm, (isHermitian_iff_adjoint _).2 ?_⟩
  rw [adjoint_mul]
  calc
    mul (adjoint S.b) (adjoint P) = mul (mul P S.a) (mul (adjoint S.b) (adjoint P)) := by rw [left, identity_mul]
    _ = mul P (mul (mul S.a (adjoint S.b)) (adjoint P)) := by rw [mat_mul_assoc, mat_mul_assoc]
    _ = mul P S.b := by rw [← S.row_isotropic, mat_mul_assoc S.b, cancel, mul_identity]

/-- Block Gaussian elimination writes a symplectic transformation with invertible horizontal
pivot as an upper shear followed by the cotangent lift of the pivot and a lower shear. -/
theorem actFactors_pivot {n : Nat} (S : SymplecticBlock n) (P : SquareMatrix Canonical n)
    (left : mul P S.a = identity) (right : mul S.a P = identity)
    (v : SquareMatrix Canonical n × SquareMatrix Canonical n) :
    let h := S.pivotShears_hermitian P left right
    actFactors [upperShear (mul P S.b) h.2, diagonalChange S.a P left, lowerShear (mul S.c P) h.1] v = S.act v := by
  have first := (isHermitian_iff_adjoint _).mp (S.pivotShears_hermitian P left right).1
  rw [adjoint_mul] at first
  have cancel : mul (adjoint P) (adjoint S.a) = identity := by rw [← adjoint_mul, right, adjoint_identity]
  have eq := congrArg (mul (adjoint P)) S.ad_sub_cb
  rw [add_eq_arithAdd, SquareMatrix.Arithmetic.mul_add, mul_scale_right,
    ← mat_mul_assoc, cancel, identity_mul, ← mat_mul_assoc, first, mul_identity] at eq
  have d : SquareMatrix.add (mul (mul S.c P) S.b) (adjoint P) = S.d := by
    rw [← eq]
    apply SquareMatrix.matrix_ext
    intro i j
    rw [SquareMatrix.add_apply, SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.scale_apply]
    ring1
  have top : mul S.a (SquareMatrix.add v.1 (mul (mul P S.b) v.2)) =
      SquareMatrix.add (mul S.a v.1) (mul S.b v.2) := by
    rw [add_eq_arithAdd, SquareMatrix.Arithmetic.mul_add, ← mat_mul_assoc S.a (mul P S.b),
      ← mat_mul_assoc S.a P, right, identity_mul, add_eq_arithAdd]
  simp only [actFactors, upperShear_act, diagonalChange_act, lowerShear_act, top]
  apply Prod.ext
  · rfl
  change SquareMatrix.add (mul (mul S.c P) (SquareMatrix.add (mul S.a v.1) (mul S.b v.2))) (mul (adjoint P) v.2) =
    SquareMatrix.add (mul S.c v.1) (mul S.d v.2)
  rw [add_eq_arithAdd (mul S.a _) _, SquareMatrix.Arithmetic.mul_add, ← mat_mul_assoc (mul S.c P) S.a,
    mat_mul_assoc S.c P S.a, left, mul_identity, ← mat_mul_assoc (mul S.c P) S.b,
    ← d, add_eq_arithAdd (mul (mul S.c P) S.b) _, SquareMatrix.Arithmetic.add_mul]
  apply SquareMatrix.matrix_ext
  intro i j
  simp only [SquareMatrix.add_apply, SquareMatrix.Arithmetic.add_apply]
  ring1

end SymplecticBlock

/-- Successive symplectic actions on one polynomial piece. -/
@[expose] def LagrangianPiece.applyFactors {n : Nat} : List (SymplecticBlock n) → LagrangianPiece n → LagrangianPiece n
  | [], p => p
  | S :: rest, p => applyFactors rest (p.applySymplectic S)

/-- Evaluation intertwines each factor with its action on the two coordinate blocks. -/
theorem LagrangianPiece.applyFactors_eval {n : Nat} (factors : List (SymplecticBlock n))
    (p : LagrangianPiece n) (t : Rational) :
    ((p.applyFactors factors).evalX t, (p.applyFactors factors).evalY t) =
      SymplecticBlock.actFactors factors (p.evalX t, p.evalY t) := by
  induction factors generalizing p with
  | nil => rfl
  | cons S rest ih =>
    exact (ih (p.applySymplectic S)).trans (congrArg (SymplecticBlock.actFactors rest)
      (Prod.ext (p.applySymplectic_eval S t).1 (p.applySymplectic_eval S t).2))

namespace LagrangianPath

/-- Original piece order after a sequence of changes of coordinates. -/
@[expose] def factorPieces {n : Nat} : List (SymplecticBlock n) → List (LagrangianPiece n) → List (LagrangianPiece n)
  | [], ps => ps
  | S :: rest, ps => factorPieces rest (ps.map (LagrangianPiece.applySymplectic S))

/-- Applying factors to a nonempty list acts on its first piece and its tail. -/
theorem factorPieces_cons {n : Nat} (fs : List (SymplecticBlock n)) (p : LagrangianPiece n)
    (ps : List (LagrangianPiece n)) : factorPieces fs (p :: ps) = p.applyFactors fs :: factorPieces fs ps := by
  induction fs generalizing p ps with
  | nil => rfl
  | cons S rest ih => exact ih _ _

/-- Change the coordinates of a whole matched path by a finite sequence of symplectic factors. -/
@[expose] def applyFactors {n : Nat} {p : LagrangianPiece n} {ps : List (LagrangianPiece n)} :
    (fs : List (SymplecticBlock n)) → LagrangianPath (p :: ps) →
      LagrangianPath (p.applyFactors fs :: factorPieces fs ps)
  | [], path => path
  | S :: rest, path => applyFactors rest (path.applySymplectic S)

/-- Every factor preserves the original geometric closure. -/
def FrameClosure.applyFactors {n : Nat} {p : LagrangianPiece n} {ps : List (LagrangianPiece n)}
    {path : LagrangianPath (p :: ps)} : (fs : List (SymplecticBlock n)) → path.FrameClosure →
      (path.applyFactors fs).FrameClosure
  | [], h => h
  | S :: rest, h => (h.applySymplectic S).applyFactors rest

/-- A change of coordinates on the first path preserves its synchronization with the second. -/
def SameMesh.applyLeft {m n : Nat} {ps : List (LagrangianPiece m)} {qs : List (LagrangianPiece n)}
    {a : LagrangianPath ps} {b : LagrangianPath qs} (mesh : a.SameMesh b) (S : SymplecticBlock m) :
    (a.applySymplectic S).SameMesh b := by
  match mesh with
  | .single lo hi => exact .single lo hi
  | .cons lo hi tail => exact .cons lo hi (tail.applyLeft S)

/-- Reverse the order of the two synchronized paths. -/
def SameMesh.symm {m n : Nat} {ps : List (LagrangianPiece m)} {qs : List (LagrangianPiece n)}
    {a : LagrangianPath ps} {b : LagrangianPath qs} (mesh : a.SameMesh b) : b.SameMesh a := by
  match mesh with
  | .single lo hi => exact .single lo.symm hi.symm
  | .cons lo hi tail => exact .cons lo.symm hi.symm tail.symm

/-- A finite sequence of coordinate changes on the first path preserves its synchronization with the second. -/
def SameMesh.applyFactorsLeft {n m : Nat} {q : LagrangianPiece n} {qs : List (LagrangianPiece n)}
    {vs : List (LagrangianPiece m)}
    {b : LagrangianPath (q :: qs)} {c : LagrangianPath vs} :
    (ls : List (SymplecticBlock n)) → b.SameMesh c → (b.applyFactors ls).SameMesh c
  | [], mesh => mesh
  | S :: rest, mesh => (mesh.applyLeft S).applyFactorsLeft rest

/-- Every path is synchronized with itself on its original pieces. -/
def SameMesh.refl {n : Nat} {zs : List (LagrangianPiece n)} (z : LagrangianPath zs) : z.SameMesh z :=
  match z with
  | .single _ => .single rfl rfl
  | .cons _ _ _ _ _ rest => .cons rfl rfl (SameMesh.refl rest)

/-- Any two products of factors on the same path retain the same parameter mesh. -/
def sameMesh_factors {n : Nat} {p : LagrangianPiece n} {ps : List (LagrangianPiece n)}
    (a : LagrangianPath (p :: ps)) (fs gs : List (SymplecticBlock n)) :
    (a.applyFactors fs).SameMesh (a.applyFactors gs) :=
  ((SameMesh.refl a).applyFactorsLeft gs).symm.applyFactorsLeft fs

private theorem lookup_map {α β : Type*} (f : α → β) :
    ∀ (xs : List α) (k : Nat) (y : β), (xs.map f)[k]? = some y → ∃ x, xs[k]? = some x ∧ y = f x
  | [], k, _, h => by cases k <;> cases h
  | x :: _, 0, _, h => by cases h; exact ⟨x, rfl, rfl⟩
  | _ :: xs, k + 1, y, h => lookup_map f xs k y h

/-- Every indexed piece of a transformed path comes from that index of the original list. -/
theorem lookup_factorPieces {n : Nat} (fs : List (SymplecticBlock n)) (ps : List (LagrangianPiece n))
    (k : Nat) (y : LagrangianPiece n) (h : (factorPieces fs ps)[k]? = some y) :
    ∃ x, ps[k]? = some x ∧ y = x.applyFactors fs := by
  induction fs generalizing ps with
  | nil => exact ⟨y, h, rfl⟩
  | cons S rest ih =>
    obtain ⟨z, hz, rfl⟩ := ih _ h
    obtain ⟨x, hx, rfl⟩ := lookup_map _ ps k z hz
    exact ⟨x, hx, rfl⟩

/-- Recover the original piece when every piece first undergoes a common construction and
the resulting list then passes through a sequence of symplectic factors. -/
theorem lookup_factorPieces_map {m n : Nat} (f : LagrangianPiece m → LagrangianPiece n)
    (fs : List (SymplecticBlock n)) (ps : List (LagrangianPiece m)) (k : Nat) (y : LagrangianPiece n)
    (h : (factorPieces fs (ps.map f))[k]? = some y) :
    ∃ x, ps[k]? = some x ∧ y = (f x).applyFactors fs := by
  obtain ⟨v, hv, rfl⟩ := lookup_factorPieces fs _ k y h
  obtain ⟨x, hx, rfl⟩ := lookup_map f ps k v hv
  exact ⟨x, hx, rfl⟩

end LagrangianPath
end Purelib.LinearAlgebra.Symplectic
