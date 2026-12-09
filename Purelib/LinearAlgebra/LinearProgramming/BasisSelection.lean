module

public import Purelib.LinearAlgebra.LinearProgramming.Basis
public import Purelib.LinearAlgebra.LinearProgramming.PerturbedDictionary
public import Purelib.LinearAlgebra.LinearProgramming.PivotValue
import Purelib.LinearAlgebra.LinearProgramming.RowBasis
public import Purelib.LinearAlgebra.Matrix.Determinant.AdjugateInverse
public import Purelib.LinearAlgebra.Matrix.Inverse.Scaled.Basic
import Purelib.Data.Fin.Check
import Purelib.Data.Fin.Minimum

/-! Basis submatrices, lexicographic feasibility decisions, and unique multiplier readback. -/

public section

namespace Purelib.LinearAlgebra.LinearProgramming

open Purelib.Data.Rat.Fraction
open Purelib.Algebra.FiniteSum.Fin
open Matrix
open Inverse.Scaled.Basic (ScaledInverse)
open Determinant.Laplace

variable {m n : Nat}

namespace Basis

/-- The square original coefficient matrix restricted to the increasing basis labels. -/
def columns (B : Basis m n) (A : Fin m → Fin n → Rational) : Matrix Rational m :=
  matrixOfFn fun i j => A i (B.label j)

/-- The entry of the retained basis matrix is the original coefficient with the selected label. -/
theorem columns_apply (B : Basis m n) (A : Fin m → Fin n → Rational) (i j : Fin m) :
    B.columns A i j = A i (B.label j) := matrixOfFn_apply _ i j

end Basis

private theorem dot_of_inverse {L R : Matrix Rational m}
    (unit : Multiplication.mul L R = Multiplication.scaleIdentity (1 : Rational)) (i j : Fin m) :
    dot (fun k => L i k) (fun k => R k j) = if i = j then 1 else 0 :=
  (Multiplication.mul_apply L R i j).symm.trans
    ((matrix_eq_at unit i j).trans (Multiplication.scaleIdentity_apply _ _ _))

private theorem recover_dot {L R : Matrix Rational m}
    (unit : Multiplication.mul L R = Multiplication.scaleIdentity (1 : Rational)) (x : Fin m → Rational) (i : Fin m) :
    dot (fun k => L i k) (fun k => dot (fun j => R k j) x) = x i := by
  apply (dot_transpose (fun k j => R k j) (fun k => L i k) x).symm.trans
  apply Eq.trans _ (dot_unit_left i x)
  apply sumFin_congr
  intro k
  apply congrArg (fun v => v * x k)
  dsimp only
  rw [dot_of_inverse unit]
  by_cases same : i = k
  · subst k; rfl
  · rw [ite_eq_right same, ite_eq_right (Ne.symm same)]

namespace Basis

variable (B : Basis m n) (p : Program m n) (I : ScaledInverse (B.columns p.matrix)) (unit : I.scalar = 1)
include unit

private theorem unit_columns (i j : Fin m) :
    dot (fun k => I.inverse i k) (fun k => p.matrix k (B.label j)) = if i = j then 1 else 0 := by
  apply Eq.trans _ (dot_of_inverse (I.left_identity.trans (congrArg Multiplication.scaleIdentity unit)) i j)
  exact sumFin_congr fun k => congrArg (fun v => I.inverse i k * v) (B.columns_apply p.matrix k j).symm

private theorem equivalent (x : Fin n → Rational) :
    (∀ i, dot (p.matrix i) x = p.rhs i) ↔ ∀ k,
      dot (fun j => dot (fun i => I.inverse k i) (fun i => p.matrix i j)) x = dot (fun i => I.inverse k i) p.rhs := by
  constructor
  · intro h k
    exact p.pair_equations h (fun i => I.inverse k i)
  · intro h i
    have round (v : Fin m → Rational) :=
      recover_dot (I.right_identity.trans (congrArg Multiplication.scaleIdentity unit)) v i
    exact (round _).symm.trans ((sumFin_congr fun k =>
      congrArg (fun v => B.columns p.matrix i k * v) ((dot_transpose p.matrix _ x).symm.trans (h k))).trans
        (round p.rhs))

private def rowBasis (nonnegative : ∀ i, 0 ≤ dot (fun k => I.inverse i k) p.rhs) : RowBasis p m :=
  { basis := B.label, weights := fun i k => I.inverse i k
    matrix := fun i j => dot (fun k => I.inverse i k) (fun k => p.matrix k j)
    rhs := fun i => dot (fun k => I.inverse i k) p.rhs, nonnegative
    unit := B.unit_columns p I unit
    represents := { equations := B.equivalent p I unit, read_matrix := fun _ _ => rfl, read_rhs := fun _ => rfl } }

variable (nn : ∀ i, 0 ≤ dot (fun k => I.inverse i k) p.rhs)

private theorem rowBasis_label (i : Fin m) : (B.rowBasis p I unit nn).basis i = B.label i := (rfl)

private theorem rowBasis_rhs (i : Fin m) : (B.rowBasis p I unit nn).rhs i = dot (fun k => I.inverse i k) p.rhs := (rfl)

private theorem rowBasis_weight (i j : Fin m) : (B.rowBasis p I unit nn).weights i j = I.inverse i j := (rfl)

end Basis

variable (p : Program m n) (B : Basis m n)

set_option genInjectivity false in
/-- A nonsingular basis with a cached unit-scaled inverse of its original columns. -/
structure BasisInverse where
  /-- The retained inverse matrix and its two multiplication identities. -/
  certified : ScaledInverse (B.columns p.matrix)
  /-- The retained inverse acts without rescaling. -/
  unit : certified.scalar = 1

namespace BasisInverse

variable {p B} (F : BasisInverse p B)

/-- Read the basic value followed by the original row multipliers of each sorted basic variable. -/
@[expose] def perturbation : LexRHS m := fun i =>
  Fin.cases (dot (fun k => F.certified.inverse i k) p.rhs) (fun k => F.certified.inverse i k)

/-- Positive symbolic rows give the original program's feasible dictionary on these exact ordered labels. -/
def dictionary (pos : ∀ i, lexPos (F.perturbation i)) : PerturbedDictionary p :=
  let nn := fun i => LexOrder.first_nonnegative (pos i)
  let rows := B.rowBasis p F.certified F.unit nn
  let D := rows.dictionary
  have read (i : Fin m) (k : Fin (m + 1)) : D.tableau.perturbation i k = F.perturbation i k :=
    Fin.cases (B.rowBasis_rhs p F.certified F.unit nn i) (B.rowBasis_weight p F.certified F.unit nn i) k
  let back := fun (x : Fin m → Rational) (i : Fin m) => dot (fun k => B.columns p.matrix i k) x
  have action (x : Fin m → Rational) (i : Fin m) :
      LexRHS.action D.tableau.perturbation x i = dot (fun k => F.certified.inverse i k) x :=
    sumFin_congr fun k => congrArg (fun v => v * x k) (read i k.succ)
  { base := D, positive := fun i => LexOrder.congr (fun _ => rfl) (fun k => (read i k).symm) (pos i)
    inverse := { recover := back
                 congr := fun eq i => sumFin_congr fun k => congrArg (fun v => B.columns p.matrix i k * v) (eq k)
                 left := fun x i => (sumFin_congr fun k =>
                   congrArg (fun v => B.columns p.matrix i k * v) (action x k)).trans
                     (recover_dot (F.certified.right_identity.trans
                       (congrArg Multiplication.scaleIdentity F.unit)) x i)
                 right := fun x i => (action (back x) i).trans
                   (recover_dot
                      (F.certified.left_identity.trans (congrArg Multiplication.scaleIdentity F.unit)) x i) } }

/-- The dictionary stores its basic columns in the original basis key's sorted order. -/
theorem dictionary_label (pos : ∀ i, lexPos (F.perturbation i)) (i : Fin m) :
    (F.dictionary pos).base.tableau.basis i = B.label i :=
  B.rowBasis_label p F.certified F.unit (fun k => LexOrder.first_nonnegative (pos k)) i

end BasisInverse

set_option genInjectivity false in
/-- Classification of a candidate basis into singular, nonsingular with a failing row, or lexicographically feasible. -/
inductive BasisSelection where
  /-- The original basis column matrix has determinant zero. -/
  | singular (zero : scalarDeterminant m (B.columns p.matrix) = 0)
  /-- The inverse exists, but a particular row is not lexicographically positive. -/
  | rejected (frame : BasisInverse p B) (index : Fin m) (fails : ¬lexPos (frame.perturbation index))
  /-- The cached inverse gives positive symbolic values at all original basic labels. -/
  | accepted (frame : BasisInverse p B) (positive : ∀ i, lexPos (frame.perturbation i))

/-- Classify one displayed basis, caching its determinant and inverse before testing the rows. -/
def selectBasis : BasisSelection p B :=
  let A := B.columns p.matrix
  let d := scalarDeterminant m A
  if zero : d = 0 then .singular zero
  else
    let frame : BasisInverse p B :=
      ⟨inverseOfDeterminant A d rfl zero, inverseOfDeterminant_scalar A d rfl zero⟩
    match Data.Fin.Check.check (fun i => lexPos (frame.perturbation i)) with
    | .valid positive => .accepted frame positive
    | .invalid i fails => .rejected frame i fails

namespace Dictionary

variable {p} (D : Dictionary p m)

/-- Find the original dictionary row carrying the requested basic column. -/
def basicRow (j : Fin n) (mem : j ∈ D.key.val) : {i : Fin m // D.tableau.basis i = j} :=
  match Data.Fin.Minimum.first (fun i => D.tableau.basis i = j) with
  | .found i h _ => ⟨i, h⟩
  | .absent excluded => False.elim (((D.tableau.mem_basisSet D.canonical j).mp mem).elim (fun i h => excluded i h))

/-- The row carrying each sorted basis coordinate, retaining its original label equality. -/
def orderedRow (i : Fin m) := D.basicRow (D.key.label i) (D.key.contains_label i)

private def orderedWeights : Matrix Rational m :=
  matrixOfFn fun i k => D.tableau.rowMultiplier (D.orderedRow i).val k

private theorem ordered_left :
    Multiplication.mul D.orderedWeights (D.key.columns p.matrix) = Multiplication.scaleIdentity (1 : Rational) := by
  apply matrix_ext
  intro i j
  rw [Multiplication.mul_apply, Multiplication.scaleIdentity_apply]
  let r := D.orderedRow
  have injective : Function.Injective (fun k => (r k).val) := fun a b eq => D.key.label_injective
    ((r a).property.symm.trans ((congrArg D.tableau.basis eq).trans (r b).property))
  calc
    _ = dot (D.tableau.rowMultiplier (r i).val) (fun k => p.matrix k (D.key.label j)) := by
      apply sumFin_congr
      intro k
      exact congrArg₂ (· * ·) (matrixOfFn_apply _ _ _) (D.key.columns_apply p.matrix _ _)
    _ = D.tableau.matrix (r i).val (D.key.label j) := (D.represents.matrix _ _).symm
    _ = if (r i).val = (r j).val then 1 else 0 :=
      (congrArg (D.tableau.matrix (r i).val) (r j).property.symm).trans (D.canonical.column _ _)
    _ = _ := by
      by_cases same : i = j
      · subst j; rw [ite_eq_left rfl, ite_eq_left rfl]
      · rw [ite_eq_right (fun eq => same (injective eq)), ite_eq_right same]

private theorem basis_nonsingular : scalarDeterminant m (D.key.columns p.matrix) ≠ 0 :=
  (determinants_of_left_inverse _ _ D.ordered_left (by decide +kernel)).2

private theorem inverse_read (F : BasisInverse p D.key) : D.orderedWeights = F.certified.inverse := by
  let W := D.orderedWeights
  let A := D.key.columns p.matrix
  let L := F.certified.inverse
  have right : Multiplication.mul A L = Multiplication.scaleIdentity 1 :=
    F.certified.right_identity.trans (congrArg Multiplication.scaleIdentity F.unit)
  calc
    W = Multiplication.mul W (Multiplication.scaleIdentity 1) := (Multiplication.mul_unit W).symm
    _ = Multiplication.mul W (Multiplication.mul A L) := congrArg (Multiplication.mul W) right.symm
    _ = Multiplication.mul (Multiplication.mul W A) L := (Multiplication.mul_assoc _ _ _).symm
    _ = L := (congrArg (fun X => Multiplication.mul X L) D.ordered_left).trans (Multiplication.unit_mul _)

/-- Every reconstructed symbolic coefficient agrees with the row carrying that same original variable. -/
theorem perturbation_read (F : BasisInverse p D.key) (i : Fin m) (k : Fin (m + 1)) :
    D.tableau.perturbation (D.orderedRow i).val k = F.perturbation i k := by
  have entries (t : Fin m) : D.tableau.rowMultiplier (D.orderedRow i).val t = F.certified.inverse i t :=
    (matrixOfFn_apply (fun row col => D.tableau.rowMultiplier (D.orderedRow row).val col) i t).symm.trans
      (matrix_eq_at (D.inverse_read F) i t)
  refine Fin.cases ?_ entries k
  exact (D.represents.rhs _).trans (sumFin_congr fun t => congrArg (fun v => v * p.rhs t) (entries t))

end Dictionary

namespace PerturbedDictionary

variable {p} (D : PerturbedDictionary p)

/-- Classifying the key of an actual positive dictionary always produces an accepted basis.
The row multipliers exclude singularity, and the original positive rows exclude rejection. -/
theorem exists_accepted (decision : BasisSelection p D.base.key) :
    ∃ F pos, decision = .accepted F pos := by
  cases decision with
  | accepted F pos => exact ⟨F, pos, rfl⟩
  | singular zero => exact (D.base.basis_nonsingular zero).elim
  | rejected F i fails =>
    exact (fails (LexOrder.congr (fun _ => rfl) (D.base.perturbation_read F i)
      (D.positive (D.base.orderedRow i).val))).elim

end PerturbedDictionary

end Purelib.LinearAlgebra.LinearProgramming

end
