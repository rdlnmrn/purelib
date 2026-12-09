module

public import Purelib.LinearAlgebra.Matrix.Hermitian.Inertia
import Purelib.LinearAlgebra.Matrix.Hermitian.QuadraticForm
public import Purelib.LinearAlgebra.Matrix.Hermitian.Pullback
public import Purelib.LinearAlgebra.Matrix.NormalForm.Coordinates
import Purelib.LinearAlgebra.Matrix.Hermitian.Inertia.Stability
import Purelib.Algebra.Ring.Multiplication
import Purelib.Tactic.QuotientFreeOmega
import Purelib.LinearAlgebra.Matrix.Rectangular.Identity
import Purelib.LinearAlgebra.Matrix.Hermitian.Inertia.Negative
import Purelib.LinearAlgebra.Matrix.Hermitian.Inertia.Positive
public import Purelib.Data.Rat.Sign.Basic

/-! Hermitian signatures and their invariance under mutual rectangular pullbacks. -/

public section

namespace Purelib.LinearAlgebra.Matrix.Hermitian

open Purelib.Data
open Gaussian.Basic (Canonical)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix

/-- The number of positive directions minus the number of negative directions of a finite Hermitian form. -/
def signature {n : Nat} (A : SquareMatrix Canonical n) (hA : IsHermitian A) : Int :=
  let counts := (Diagonalization.build A hA).signCounts
  (counts.positive : Int) - counts.negative

/-- Read the signature from any retained diagonalization of the same original form. -/
theorem signature_eq_counts {n : Nat} {A : SquareMatrix Canonical n} (hA : IsHermitian A) (d : Diagonalization A) :
    signature A hA = (d.signCounts.positive : Int) - d.signCounts.negative := by
  dsimp only [signature]
  rw [Diagonalization.signCounts_eq hA (Diagonalization.build A hA) d]

/-- The signature in dimension one is the sign of the real diagonal entry, including at zero. -/
theorem signature_one (A : SquareMatrix Canonical 1) (hA : IsHermitian A) :
    signature A hA = Rat.Sign.Basic.sign (A 0 0).re := by
  have diagonal : IsDiagonal A := fun i j ne => False.elim (ne (Fin.ext (i.val_eq_zero.trans j.val_eq_zero.symm)))
  let d := Diagonalization.ofDiagonal (Diagonalization.build A hA).history diagonal
  rw [signature_eq_counts hA d]
  let x := (A 0 0).re
  let counts : SignCounts := if x < 0 then ⟨0, 1, 0⟩ else if 0 < x then ⟨1, 0, 0⟩ else ⟨0, 0, 1⟩
  change (counts.positive : Int) - counts.negative = Rat.Sign.Basic.sign x
  rcases lt_trichotomy x 0 with neg | zero | pos
  · dsimp only [counts]; rw [ite_eq_left neg, Rat.Sign.Basic.sign_of_neg neg]; rfl
  · dsimp only [counts]; rw [zero]; decide
  · dsimp only [counts]; rw [ite_eq_right (not_lt.mpr pos.le), ite_eq_left pos, Rat.Sign.Basic.sign_of_pos pos]; rfl

/-- A rectangular map preserving every quadratic reading also preserves the source's positive directions. -/
private theorem positive_le_of_pullback {m n : Nat} {A : SquareMatrix Canonical m} {B : SquareMatrix Canonical n}
    (hA : IsHermitian A) (hB : IsHermitian B) (T : Rectangular Canonical n m)
    (equal : ∀ v, quadraticForm A v = quadraticForm B (Rectangular.apply T v)) :
    (Diagonalization.build A hA).signCounts.positive ≤ (Diagonalization.build B hB).signCounts.positive :=
  Diagonalization.positiveCount_le_of_rectangular_form_le hA hB _ _ T
    (fun v => (congrArg Canonical.re (equal v)).le)

/-- Mutual pullbacks have equal signature, even when they have different numbers of zero directions. -/
theorem signature_eq_of_mutual_pullback {m n : Nat} {A : SquareMatrix Canonical m} {B : SquareMatrix Canonical n}
    (hA : IsHermitian A) (hB : IsHermitian B) (T : Rectangular Canonical n m) (U : Rectangular Canonical m n)
    (forward : ∀ v, quadraticForm A v = quadraticForm B (Rectangular.apply T v))
    (backward : ∀ w, quadraticForm B w = quadraticForm A (Rectangular.apply U w)) :
    signature A hA = signature B hB := by
  have pos := Nat.le_antisymm (positive_le_of_pullback hA hB T forward) (positive_le_of_pullback hB hA U backward)
  let nA := isHermitian_scale_real hA (-1)
  let nB := isHermitian_scale_real hB (-1)
  have scaledForward := positive_le_of_pullback nA nB T (fun v => by
    rw [quadraticForm_scale, quadraticForm_scale, forward])
  have scaledBackward := positive_le_of_pullback nB nA U (fun w => by
    rw [quadraticForm_scale, quadraticForm_scale, backward])
  have negative := Nat.le_antisymm scaledForward scaledBackward
  rw [Diagonalization.signCounts_scale_neg hA (by decide : (-1 : Rat.Fraction.Rational) < 0)
    (Diagonalization.build A hA), Diagonalization.signCounts_scale_neg hB (by decide : (-1 : Rat.Fraction.Rational) < 0)
    (Diagonalization.build B hB)] at negative
  dsimp only [signature] at ⊢
  change (Diagonalization.build A hA).signCounts.negative = (Diagonalization.build B hB).signCounts.negative at negative
  rw [pos, negative]

/-- Signature of a Hermitian form restricted to the kernel coordinates of a retained normal form. -/
@[expose] def kernelSignature {r n : Nat} {constraint : Rectangular Canonical r n} (normal : NormalForm constraint)
    (A : SquareMatrix Canonical n) (hA : IsHermitian A) : Int :=
  signature (pullback A normal.kernelBasis) (pullback_hermitian hA _)

/-- Two maps preserving the constrained quadratic readings in both directions preserve the kernel signature.

The two kernels may be presented by unrelated rectangular systems, including redundant equations. -/
theorem kernelSignature_eq_of_maps {r s m n : Nat} {C : Rectangular Canonical r m} {D : Rectangular Canonical s n}
    (c : NormalForm C) (d : NormalForm D) {A : SquareMatrix Canonical m} {B : SquareMatrix Canonical n}
    (hA : IsHermitian A) (hB : IsHermitian B) (T : Rectangular Canonical n m) (U : Rectangular Canonical m n)
    (maps : ∀ v, C.apply v = Data.Vector.Basic.vectorOfFn (fun _ => 0) →
      D.apply (T.apply v) = Data.Vector.Basic.vectorOfFn (fun _ => 0))
    (back : ∀ w, D.apply w = Data.Vector.Basic.vectorOfFn (fun _ => 0) →
      C.apply (U.apply w) = Data.Vector.Basic.vectorOfFn (fun _ => 0))
    (form : ∀ v, C.apply v = Data.Vector.Basic.vectorOfFn (fun _ => 0) →
      quadraticForm A v = quadraticForm B (T.apply v))
    (reverse : ∀ w, D.apply w = Data.Vector.Basic.vectorOfFn (fun _ => 0) →
      quadraticForm B w = quadraticForm A (U.apply w)) :
    kernelSignature c A hA = kernelSignature d B hB := by
  apply signature_eq_of_mutual_pullback _ _ (c.kernelMap d T) (d.kernelMap c U)
  · intro v
    rw [quadraticForm_pullback, quadraticForm_pullback, ← c.kernelVector_eq_basis, ← d.kernelVector_eq_basis,
      c.kernelMap_commutes d T maps]
    exact form _ (c.matrix_kernelVector v)
  · intro w
    rw [quadraticForm_pullback, quadraticForm_pullback, ← d.kernelVector_eq_basis, ← c.kernelVector_eq_basis,
      d.kernelMap_commutes c U back]
    exact reverse _ (d.matrix_kernelVector w)

/-- Two constraint systems cutting out the same vectors give the same signature of the original restricted form. -/
theorem kernelSignature_eq_of_kernel_iff {r s n : Nat} {C : Rectangular Canonical r n} {D : Rectangular Canonical s n}
    (c : NormalForm C) (d : NormalForm D) (A : SquareMatrix Canonical n) (hA : IsHermitian A)
    (same : ∀ v, C.apply v = Data.Vector.Basic.vectorOfFn (fun _ => 0) ↔
      D.apply v = Data.Vector.Basic.vectorOfFn (fun _ => 0)) : kernelSignature c A hA = kernelSignature d A hA :=
  kernelSignature_eq_of_maps c d hA hA (Multiplication.scaleIdentity 1) (Multiplication.scaleIdentity 1)
    (fun v h => by rw [Rectangular.apply_unit]; exact (same v).mp h)
    (fun v h => by rw [Rectangular.apply_unit]; exact (same v).mpr h)
    (fun v _ => by rw [Rectangular.apply_unit]) (fun v _ => by rw [Rectangular.apply_unit])

/-- Multiplying a Hermitian form by minus one changes the sign of its signature. -/
theorem signature_neg {n : Nat} {A : SquareMatrix Canonical n} (hA : IsHermitian A)
    (hNeg : IsHermitian (Arithmetic.scale (⟨-1, 0⟩ : Canonical) A)) :
    signature (Arithmetic.scale (⟨-1, 0⟩ : Canonical) A) hNeg = -signature A hA := by
  dsimp only [signature]
  rw [Diagonalization.signCounts_scale_neg hA (by decide : (-1 : Rat.Fraction.Rational) < 0)
    (Diagonalization.build A hA)]
  dsimp only
  omega0

/-- Two coordinate changes reversing the quadratic readings in both directions negate the signature. -/
theorem signature_neg_of_mutual_pullback {m n : Nat} {A : SquareMatrix Canonical m} {B : SquareMatrix Canonical n}
    (hA : IsHermitian A) (hB : IsHermitian B) (T : Rectangular Canonical n m) (U : Rectangular Canonical m n)
    (forward : ∀ v, quadraticForm A v = -quadraticForm B (Rectangular.apply T v))
    (backward : ∀ w, quadraticForm B w = -quadraticForm A (Rectangular.apply U w)) :
    signature A hA = -signature B hB := by
  have negOne : (⟨-1, 0⟩ : Canonical) = -1 := by decide +kernel
  rw [← signature_neg hB (isHermitian_scale_real hB (-1))]
  apply signature_eq_of_mutual_pullback hA _ T U
  · intro v
    rw [quadraticForm_scale, negOne, Purelib.Algebra.Ring.Multiplication.neg_mul, one_mul, forward]
  · intro w
    rw [quadraticForm_scale, negOne, Purelib.Algebra.Ring.Multiplication.neg_mul, one_mul, backward, neg_neg]

/-- Two maps reversing the constrained quadratic readings reverse the restricted signature. -/
theorem kernelSignature_neg_of_maps {r s m n : Nat} {C : Rectangular Canonical r m} {D : Rectangular Canonical s n}
    (c : NormalForm C) (d : NormalForm D) {A : SquareMatrix Canonical m} {B : SquareMatrix Canonical n}
    (hA : IsHermitian A) (hB : IsHermitian B) (T : Rectangular Canonical n m) (U : Rectangular Canonical m n)
    (maps : ∀ v, C.apply v = Data.Vector.Basic.vectorOfFn (fun _ => 0) →
      D.apply (T.apply v) = Data.Vector.Basic.vectorOfFn (fun _ => 0))
    (back : ∀ w, D.apply w = Data.Vector.Basic.vectorOfFn (fun _ => 0) →
      C.apply (U.apply w) = Data.Vector.Basic.vectorOfFn (fun _ => 0))
    (form : ∀ v, C.apply v = Data.Vector.Basic.vectorOfFn (fun _ => 0) →
      quadraticForm A v = -quadraticForm B (T.apply v))
    (reverse : ∀ w, D.apply w = Data.Vector.Basic.vectorOfFn (fun _ => 0) →
      quadraticForm B w = -quadraticForm A (U.apply w)) :
    kernelSignature c A hA = -kernelSignature d B hB := by
  apply signature_neg_of_mutual_pullback _ _ (c.kernelMap d T) (d.kernelMap c U)
  · intro v
    rw [quadraticForm_pullback, quadraticForm_pullback, ← c.kernelVector_eq_basis, ← d.kernelVector_eq_basis,
      c.kernelMap_commutes d T maps]
    exact form _ (c.matrix_kernelVector v)
  · intro w
    rw [quadraticForm_pullback, quadraticForm_pullback, ← d.kernelVector_eq_basis, ← c.kernelVector_eq_basis,
      d.kernelMap_commutes c U back]
    exact reverse _ (d.matrix_kernelVector w)

/-- Multiplying a Hermitian form by a positive rational leaves its signature unchanged. -/
theorem signature_scale_pos {n : Nat} {A : SquareMatrix Canonical n} (hA : IsHermitian A)
    {r : Rat.Fraction.Rational} (pos : 0 < r) (hReal : IsHermitian (Arithmetic.scale (⟨r, 0⟩ : Canonical) A)) :
    signature _ hReal = signature A hA := by
  rw [signature_eq_counts hReal (Diagonalization.build _ hReal),
    Diagonalization.signCounts_scale_pos hA pos (Diagonalization.build _ hA) (Diagonalization.build _ hReal)]
  exact (signature_eq_counts hA _).symm

/-- A positive real rescaling leaves the signature on the kernel of the original constraint unchanged. -/
theorem kernelSignature_scale_pos {m n : Nat} {C : Rectangular Canonical m n} (c : NormalForm C)
    {A : SquareMatrix Canonical n} (hA : IsHermitian A) {r : Rat.Fraction.Rational} (pos : 0 < r)
    (hReal : IsHermitian (Arithmetic.scale (⟨r, 0⟩ : Canonical) A)) :
    kernelSignature c (Arithmetic.scale (⟨r, 0⟩ : Canonical) A) hReal =
      kernelSignature c A hA := by
  let hK := pullback_hermitian hA c.kernelBasis
  let hScaled := isHermitian_scale_real hK r
  let hPulled := pullback_hermitian (isHermitian_scale_real hA r) c.kernelBasis
  have same (v : Data.Vector Canonical (n - c.rank)) :
      quadraticForm (pullback (Arithmetic.scale (⟨r, 0⟩ : Canonical) A) c.kernelBasis) v =
        quadraticForm (Arithmetic.scale (⟨r, 0⟩ : Canonical) (pullback A c.kernelBasis)) v := by
    rw [quadraticForm_pullback, quadraticForm_scale, quadraticForm_scale, quadraticForm_pullback]
  have equal := signature_eq_of_mutual_pullback hPulled hScaled (Multiplication.scaleIdentity 1)
    (Multiplication.scaleIdentity 1) (fun v => by rw [Rectangular.apply_unit]; exact same v)
    (fun v => by rw [Rectangular.apply_unit]; exact (same v).symm)
  change signature _ hPulled = signature _ hK
  exact equal.trans (signature_scale_pos hK pos hScaled)

/-- An explicit parametrization and coordinate reading of the constraint kernel transfer its signature.

The maps need only preserve the quadratic readings in both directions. The parametrization
may carry redundant zero directions. -/
theorem kernelSignature_eq_of_parametrization {r m n : Nat} {C : Rectangular Canonical r m} (c : NormalForm C)
    {A : SquareMatrix Canonical m} {B : SquareMatrix Canonical n} (hA : IsHermitian A) (hB : IsHermitian B)
    (T : Rectangular Canonical n m) (U : Rectangular Canonical m n)
    (maps : ∀ w, C.apply (U.apply w) = Data.Vector.Basic.vectorOfFn (fun _ => 0))
    (forward : ∀ v, C.apply v = Data.Vector.Basic.vectorOfFn (fun _ => 0) →
      quadraticForm A v = quadraticForm B (T.apply v))
    (back : ∀ w, quadraticForm B w = quadraticForm A (U.apply w)) :
    kernelSignature c A hA = signature B hB := by
  apply signature_eq_of_mutual_pullback _ hB (Rectangular.mul T c.kernelBasis)
    (Rectangular.mul c.kernelCoordinateMatrix U)
  · intro v
    rw [quadraticForm_pullback, Rectangular.apply_mul]
    exact forward _ (c.kernelBasis_kernel v)
  · intro w
    rw [quadraticForm_pullback, Rectangular.apply_mul, c.kernelCoordinateMatrix_apply,
      c.kernelBasis_complete _ (maps w)]
    exact back w

end Purelib.LinearAlgebra.Matrix.Hermitian
