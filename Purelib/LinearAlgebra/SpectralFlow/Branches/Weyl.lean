module

public import Purelib.LinearAlgebra.SpectralFlow.Branches.EigenvalueOrder
import Purelib.LinearAlgebra.SpectralFlow.Branches.InertiaShift
import Purelib.LinearAlgebra.SpectralFlow.Crossings.Clearance
import Purelib.LinearAlgebra.Matrix.Hermitian.Inertia.Positive
import Purelib.LinearAlgebra.Matrix.Rectangular.Blocks
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-! Weyl's Hermitian spectral inequalities: Loewner monotonicity, Frobenius perturbation bounds,
and Weyl's eigenvalue sum inequalities for `A + B`. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Branches

open Purelib.Data
open Rat.Fraction (Rational)
open Rat.Fraction.Order.Arithmetic
open Gaussian.Basic (Canonical)
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr sumFin_ite_eq sumFin_split sumFin_zero)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Matrix
open Multiplication (matrixVector scaleIdentity scaleIdentity_apply)
open Hermitian
open Purelib.LinearAlgebra.Gaussian
open Purelib.LinearAlgebra.SpectralFlow.Algebra
open Purelib.RootIsolation.Sturm.Cut

/-! ## 1. Weyl monotonicity and Frobenius perturbation bounds -/

/-- **Weyl monotonicity theorem:** if `A ⪯ B` in the Hermitian Loewner order, then every ordered
eigenvalue cut satisfies `CutLe (λ_k A) (λ_k B)`. -/
theorem weyl_monotonicity {n : Nat} {A B : SquareMatrix Canonical n}
    (hA : IsHermitian A) (hB : IsHermitian B) (hLe : LoewnerLe A B) (k : Fin n) :
    CutLe (eigenvalueCuts A hA k) (eigenvalueCuts B hB k) :=
  eigenvalueCuts_le_of_negInertia_imp hA hB k k fun t hLt =>
    Nat.lt_of_lt_of_le hLt
      (negInertia_anti_of_loewnerLe (isHermitian_shiftHermitian hA t)
        (isHermitian_shiftHermitian hB t) (loewnerLe_shiftHermitian hLe t))

/-- Strictly shifting a Hermitian matrix downward (`H - δ I` for `0 < δ`) strictly decreases
every ordered eigenvalue cut. -/
theorem eigenvalueCuts_shift_lt {n : Nat} {H : SquareMatrix Canonical n} (h : IsHermitian H)
    {δ : Rational} (hδ : 0 < δ) (k : Fin n) :
    CutLt (eigenvalueCuts (shiftHermitian H δ) (isHermitian_shiftHermitian h δ) k)
      (eigenvalueCuts H h k) := by
  let c := eigenvalueCuts H h k
  cases hRef : c.bisectTo hδ with
  | exact t inside zero =>
    have hEqT : c.compareRat t = .eq := by
      obtain ⟨r⟩ := c.inhabited
      have hrEq : r.point = r.embedding.ringMap.toFun t :=
        (Purelib.RootIsolation.Sturm.Count.scalar_root_eq c.singleton (.inl c.lowerClear) r
          ⟨inside.1.le, inside.2.le⟩ zero).symm
      exact (c.compareRat_eq_iff t r).mpr hrEq
    let half := δ / 2
    have hHalfPos : 0 < half := Rat.Fraction.Order.Field.div_pos_direct hδ (by decide)
    let q := t - half
    have hQLt : q < t := by
      have h1 := sub_lt_sub_left_direct hHalfPos t
      rwa [show t - 0 = t by ring1] at h1
    have hTLt : t < q + δ := by
      have h1 := add_lt_add_left_direct hHalfPos t
      rw [add_zero] at h1
      have hHalf2 : half + half = δ := by
        change δ * (2 : Rational)⁻¹ + δ * (2 : Rational)⁻¹ = δ
        rw [← mul_add, show (2 : Rational)⁻¹ + (2 : Rational)⁻¹ = 1 by decide, mul_one]
      have hEq : q + δ = t + half := by
        calc
          q + δ = (t - half) + (half + half) := by dsimp only [q]; rw [hHalf2]
          _ = t + half := by ring1
      rwa [← hEq] at h1
    refine ⟨q, ?_, ?_⟩
    · rw [eigenvalueCuts_shift_compareRat H h δ k q]
      obtain ⟨r⟩ := c.inhabited
      have hrEq := (c.compareRat_eq_iff t r).mp hEqT
      exact (c.compareRat_lt_iff (q + δ) r).mpr (hrEq ▸ r.embedding.lt
        ((Purelib.Algebra.Galois.ArchimedeanOrderedField.rationalArchimedeanOrderedField_lt_iff _ _).mpr hTLt))
    · obtain ⟨r⟩ := c.inhabited
      have hrEq := (c.compareRat_eq_iff t r).mp hEqT
      exact (c.compareRat_gt_iff q r).mpr (hrEq ▸ r.embedding.lt
        ((Purelib.Algebra.Galois.ArchimedeanOrderedField.rationalArchimedeanOrderedField_lt_iff _ _).mpr hQLt))
  | cut sub samePoly fits narrow =>
    have hSame : SameCut sub c := by
      apply SingletonCut.sameCut_of_inside
      · intro r; rw [← samePoly]; exact r.is_root
      · exact ⟨SingletonCut.gt_of_le fits.1 sub.inside_self.1,
          SingletonCut.lt_of_le sub.inside_self.2 fits.2⟩
    let q := sub.cell.interval.lower
    have hHiLt : sub.cell.interval.upper < q + δ := by
      have h1 := add_lt_add_left_direct narrow q
      have hEq : q + sub.cell.interval.width = sub.cell.interval.upper := by
        change sub.cell.interval.lower + (sub.cell.interval.upper - sub.cell.interval.lower) =
          sub.cell.interval.upper
        ring1
      rwa [hEq] at h1
    refine ⟨q, ?_, (hSame q).symm.trans sub.inside_self.1⟩
    rw [eigenvalueCuts_shift_compareRat H h δ k q, ← hSame (q + δ)]
    exact SingletonCut.lt_of_le sub.inside_self.2 hHiLt.le

private theorem positive_eq_length_of_all_pos :
    ∀ {n : Nat} (f : Fin n → Rational), (∀ i, 0 < f i) → (SignCounts.ofFamily f).positive = n
  | 0, _, _ => rfl
  | k + 1, f, hPos => by
    change (if f 0 < 0 then _ else if 0 < f 0 then _ else _ : SignCounts).positive = k + 1
    rw [ite_eq_right (not_lt_of_gt (hPos 0)), ite_eq_left (hPos 0)]
    change (SignCounts.ofFamily fun j : Fin k => f j.succ).positive + 1 = k + 1
    rw [positive_eq_length_of_all_pos (fun j => f j.succ) (fun j => hPos j.succ)]

/-- **Strict Weyl monotonicity theorem:** if `⟨v, A v⟩ < ⟨v, B v⟩` for every nonzero vector `v`
(i.e. `B - A` is strictly positive definite, with no explicit rational gap required), then every
ordered eigenvalue cut satisfies the strict inequality `CutLt (λ_k A) (λ_k B)`. -/
theorem weyl_monotonicity_strict {n : Nat} {A B : SquareMatrix Canonical n}
    (hA : IsHermitian A) (hB : IsHermitian B)
    (hStrict : ∀ v : Data.Vector Canonical n, v ≠ Data.Vector.Basic.vectorOfFn (fun _ => 0) →
      (quadraticForm A v).re < (quadraticForm B v).re) (k : Fin n) :
    CutLt (eigenvalueCuts A hA k) (eigenvalueCuts B hB k) := by
  let D := SquareMatrix.Arithmetic.add B (SquareMatrix.Arithmetic.neg A)
  have hD : IsHermitian D := isHermitian_add hB (isHermitian_neg hA)
  let D0 := shiftHermitian D 0
  have hD0 : IsHermitian D0 := isHermitian_shiftHermitian hD 0
  let diag := Diagonalization.build D0 hD0
  have hAllPos : ∀ i : Fin n, 0 < (diag.diagonal i i).re := by
    intro i
    let ei : Data.Vector Canonical n := Data.Vector.Basic.vectorOfFn fun j => if j = i then 1 else 0
    let v := matrixVector diag.basis ei
    have hvNz : v ≠ Data.Vector.Basic.vectorOfFn (fun _ => 0) := by
      intro hv0
      have h1 := congrArg (matrixVector diag.basisInverse.inverse) hv0
      dsimp only [v] at h1
      rw [← Multiplication.matrixVector_mul, diag.basisInverse.left_identity, diag.basisInverse_scalar,
        Multiplication.matrixVector_scaleIdentity] at h1
      have hAt := congrArg (fun vec => vec i) h1
      rw [Data.Vector.Basic.vectorOfFn_apply, one_mul, Data.Vector.Basic.vectorOfFn_apply, ite_eq_left rfl,
        Multiplication.matrixVector_apply] at hAt
      have hZero : sumFin (fun j => diag.basisInverse.inverse i j *
          Data.Vector.Basic.vectorOfFn (fun _ => (0 : Canonical)) j) = 0 :=
        (sumFin_congr fun j => by rw [Data.Vector.Basic.vectorOfFn_apply, mul_zero]).trans sumFin_zero
      rw [hZero] at hAt
      exact (by decide : (1 : Rational) ≠ 0) (congrArg Canonical.re hAt)
    have hQuadV : (quadraticForm D0 v).re = (diag.diagonal i i).re := by
      have hCong : quadraticForm D0 v = quadraticForm diag.diagonal ei := by
        dsimp only [v]; rw [← quadraticForm_congruence, diag.congruence]
      rw [hCong]
      unfold quadraticForm Vector.Dot.dot
      have hMulE (r : Fin n) : matrixVector diag.diagonal ei r = diag.diagonal r i := by
        rw [Multiplication.matrixVector_apply]
        calc
          sumFin (fun j => diag.diagonal r j * ei j) =
              sumFin (fun j => if j = i then diag.diagonal r j else 0) :=
            sumFin_congr fun j => by
              dsimp only [ei]; rw [Data.Vector.Basic.vectorOfFn_apply]
              by_cases eq : j = i
              · rw [ite_eq_left eq, ite_eq_left eq, mul_one]
              · rw [ite_eq_right eq, ite_eq_right eq, mul_zero]
          _ = diag.diagonal r i := sumFin_ite_eq i _
      have hDot : sumFin (fun r => conjugateVector ei r * matrixVector diag.diagonal ei r) = diag.diagonal i i := by
        calc
          _ = sumFin (fun r => if r = i then diag.diagonal r i else 0) :=
            sumFin_congr fun r => by
              rw [hMulE r, conjugateVector_apply]; dsimp only [ei]; rw [Data.Vector.Basic.vectorOfFn_apply]
              by_cases eq : r = i
              · rw [ite_eq_left eq, ite_eq_left eq, show Gaussian.Basic.conj (1 : Canonical) = 1 from rfl, one_mul]
              · rw [ite_eq_right eq, ite_eq_right eq, Gaussian.Basic.conj_zero, zero_mul]
          _ = diag.diagonal i i := sumFin_ite_eq i _
      rw [hDot]
    rw [← hQuadV]
    dsimp only [D0]
    rw [quadraticForm_shiftHermitian_re, zero_mul, show (quadraticForm D v).re - 0 = (quadraticForm D v).re by ring1]
    dsimp only [D]
    rw [quadraticForm_add, Gaussian.Basic.add_re, quadraticForm_neg, Gaussian.Basic.neg_re]
    have hPosSub := sub_pos_direct (hStrict v hvNz)
    rwa [show (quadraticForm B v).re - (quadraticForm A v).re =
      (quadraticForm B v).re + -(quadraticForm A v).re by ring1] at hPosSub
  have hPos0 : posInertiaAt D hD 0 = n :=
    positive_eq_length_of_all_pos (fun i => (diag.diagonal i i).re) hAllPos
  obtain ⟨ε, hεPos, hPosEps⟩ := exists_right_same_posInertiaAt D hD 0
  have hNegEps : negInertiaAt D hD ε = 0 := by
    have hTot := inertiaAt_total D hD ε
    omega0
  have hIdHerm : IsHermitian (scaleIdentity (n := n) ⟨ε, 0⟩) := fun r c => by
    rw [scaleIdentity_apply, scaleIdentity_apply]
    by_cases eq : r = c
    · subst eq; rw [ite_eq_left rfl]; exact Gaussian.Basic.ext rfl neg_zero.symm
    · rw [ite_eq_right eq, ite_eq_right (fun h => eq h.symm), Gaussian.Basic.conj_zero]
  have hLoewD : LoewnerLe (scaleIdentity (n := n) ⟨ε, 0⟩) D :=
    (loewnerLe_iff_negInertia_zero hIdHerm hD).mpr hNegEps
  have hLoewShift : LoewnerLe A (shiftHermitian B ε) :=
    (loewnerLe_iff_quadraticForm_le _ _).mpr fun v => by
      have hv := (loewnerLe_iff_quadraticForm_le _ _).mp hLoewD v
      rw [quadraticForm_scaleIdentity_re] at hv
      dsimp only [D] at hv
      rw [quadraticForm_add, Gaussian.Basic.add_re, quadraticForm_neg, Gaussian.Basic.neg_re] at hv
      rw [quadraticForm_shiftHermitian_re]
      have h1 := add_le_add_right_direct hv ((quadraticForm A v).re - ε * Norm.vector v)
      rwa [show ε * Norm.vector v + ((quadraticForm A v).re - ε * Norm.vector v) = (quadraticForm A v).re by ring1,
        show (quadraticForm B v).re + -(quadraticForm A v).re + ((quadraticForm A v).re - ε * Norm.vector v) =
          (quadraticForm B v).re - ε * Norm.vector v by ring1] at h1
  have hMon := weyl_monotonicity hA (isHermitian_shiftHermitian hB ε) hLoewShift k
  have hShiftLt := eigenvalueCuts_shift_lt hB hεPos k
  rcases hMon with lt | eq
  · exact cutLt_trans lt hShiftLt
  · exact (sameCut_symm eq).cutLt_congr_left hShiftLt

/-- **Weyl perturbation bounds (Loewner enclosure):** if `cLo I ⪯ E ⪯ cHi I`, then every eigenvalue
of `H + E` is bracketed between `λ_k(H + cLo I)` and `λ_k(H + cHi I)`. -/
theorem weyl_perturbation_bounds {n : Nat} {H E : SquareMatrix Canonical n}
    (hH : IsHermitian H) (hE : IsHermitian E) {cLo cHi : Rational}
    (hLo : LoewnerLe (scaleIdentity (n := n) ⟨cLo, 0⟩) E)
    (hHi : LoewnerLe E (scaleIdentity (n := n) ⟨cHi, 0⟩)) (k : Fin n) :
    CutLe (eigenvalueCuts (shiftHermitian H (-cLo)) (isHermitian_shiftHermitian hH (-cLo)) k)
      (eigenvalueCuts (SquareMatrix.Arithmetic.add H E) (isHermitian_add hH hE) k) ∧
    CutLe (eigenvalueCuts (SquareMatrix.Arithmetic.add H E) (isHermitian_add hH hE) k)
      (eigenvalueCuts (shiftHermitian H (-cHi)) (isHermitian_shiftHermitian hH (-cHi)) k) := by
  have hLoMat : LoewnerLe (shiftHermitian H (-cLo)) (SquareMatrix.Arithmetic.add H E) :=
    (loewnerLe_iff_quadraticForm_le _ _).mpr fun v => by
      have h1 := (loewnerLe_iff_quadraticForm_le _ _).mp hLo v
      rw [quadraticForm_scaleIdentity_re] at h1
      rw [quadraticForm_shiftHermitian_re, quadraticForm_add, Gaussian.Basic.add_re,
        show (quadraticForm H v).re - -cLo * Norm.vector v = (quadraticForm H v).re + cLo * Norm.vector v by ring1]
      exact add_le_add_direct (le_refl _) h1
  have hHiMat : LoewnerLe (SquareMatrix.Arithmetic.add H E) (shiftHermitian H (-cHi)) :=
    (loewnerLe_iff_quadraticForm_le _ _).mpr fun v => by
      have h1 := (loewnerLe_iff_quadraticForm_le _ _).mp hHi v
      rw [quadraticForm_scaleIdentity_re] at h1
      rw [quadraticForm_shiftHermitian_re, quadraticForm_add, Gaussian.Basic.add_re,
        show (quadraticForm H v).re - -cHi * Norm.vector v = (quadraticForm H v).re + cHi * Norm.vector v by ring1]
      exact add_le_add_direct (le_refl _) h1
  exact ⟨weyl_monotonicity (isHermitian_shiftHermitian hH (-cLo)) (isHermitian_add hH hE) hLoMat k,
    weyl_monotonicity (isHermitian_add hH hE) (isHermitian_shiftHermitian hH (-cHi)) hHiMat k⟩

/-- **Weyl Frobenius perturbation bound:** if `0 ≤ δ` and `Norm.matrix E ≤ δ ^ 2`, then every
eigenvalue of `H + E` lies within `±δ` of the corresponding eigenvalue of `H`. -/
theorem weyl_frobenius_bound {n : Nat} {H E : SquareMatrix Canonical n}
    (hH : IsHermitian H) (hE : IsHermitian E) {δ : Rational}
    (hδ : 0 ≤ δ) (hNorm : Norm.matrix E ≤ δ ^ 2) (k : Fin n) :
    CutLe (eigenvalueCuts (shiftHermitian H δ) (isHermitian_shiftHermitian hH δ) k)
      (eigenvalueCuts (SquareMatrix.Arithmetic.add H E) (isHermitian_add hH hE) k) ∧
    CutLe (eigenvalueCuts (SquareMatrix.Arithmetic.add H E) (isHermitian_add hH hE) k)
      (eigenvalueCuts (shiftHermitian H (-δ)) (isHermitian_shiftHermitian hH (-δ)) k) := by
  have hLo : LoewnerLe (scaleIdentity (n := n) ⟨-δ, 0⟩) E :=
    (loewnerLe_iff_quadraticForm_le _ _).mpr fun v => by
      rw [quadraticForm_scaleIdentity_re, show -δ * Norm.vector v = -(δ * Norm.vector v) by ring1]
      exact (quadraticForm_re_abs_le_of_matrixNorm E hδ hNorm v).1
  have hHi : LoewnerLe E (scaleIdentity (n := n) ⟨δ, 0⟩) :=
    (loewnerLe_iff_quadraticForm_le _ _).mpr fun v => by
      rw [quadraticForm_scaleIdentity_re]
      exact (quadraticForm_re_abs_le_of_matrixNorm E hδ hNorm v).2
  have hB := weyl_perturbation_bounds hH hE hLo hHi k
  have hNegNeg : shiftHermitian H (-(-δ)) = shiftHermitian H δ := by rw [neg_neg]
  exact ⟨cutLe_trans (.inr (eigenvalueCuts_congr _ _ hNegNeg.symm k)) hB.1, hB.2⟩

/-! ## 2. Weyl's eigenvalue sum inequalities for `A + B` -/

private theorem shift_add_eq_add_shifts {n : Nat} (A B : SquareMatrix Canonical n) (α β : Rational) :
    shiftHermitian (SquareMatrix.Arithmetic.add A B) (α + β) =
      SquareMatrix.Arithmetic.add (shiftHermitian A α) (shiftHermitian B β) := by
  apply SquareMatrix.matrix_ext
  intro r c
  unfold shiftHermitian
  rw [SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.neg_apply,
    SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.add_apply,
    SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.neg_apply,
    SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.neg_apply,
    scaleIdentity_apply, scaleIdentity_apply, scaleIdentity_apply]
  by_cases h : r = c
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h]
    apply Gaussian.Basic.ext
    · change (A r c).re + (B r c).re + -(α + β) = (A r c).re + -α + ((B r c).re + -β); ring1
    · change (A r c).im + (B r c).im + -0 = (A r c).im + -0 + ((B r c).im + -0); ring1
  · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h]
    apply Gaussian.Basic.ext
    · change (A r c).re + (B r c).re + -0 = (A r c).re + -0 + ((B r c).re + -0); ring1
    · change (A r c).im + (B r c).im + -0 = (A r c).im + -0 + ((B r c).im + -0); ring1

private theorem isHermitian_blockDiagonal {n : Nat} {A B : SquareMatrix Canonical n}
    (hA : IsHermitian A) (hB : IsHermitian B) :
    IsHermitian (Blocks.block A (Rectangular.ofFn fun _ _ => 0) (Rectangular.ofFn fun _ _ => 0) B) := by
  intro r c
  rcases Data.Fin.addCases_split r with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
    rcases Data.Fin.addCases_split c with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [Blocks.block_ll, Blocks.block_ll]; exact hA i j
  · rw [Blocks.block_lr, Blocks.block_rl, Rectangular.ofFn_apply, Rectangular.ofFn_apply, Gaussian.Basic.conj_zero]
  · rw [Blocks.block_rl, Blocks.block_lr, Rectangular.ofFn_apply, Rectangular.ofFn_apply, Gaussian.Basic.conj_zero]
  · rw [Blocks.block_rr, Blocks.block_rr]; exact hB i j

/-- Subadditivity of shifted positive inertia: `posInertiaAt (A + B) (α + β) ≤ posInertiaAt A α + posInertiaAt B β`. -/
theorem posInertiaAt_add_le {n : Nat} {A B : SquareMatrix Canonical n}
    (hA : IsHermitian A) (hB : IsHermitian B) (α β : Rational) :
    posInertiaAt (SquareMatrix.Arithmetic.add A B) (isHermitian_add hA hB) (α + β) ≤
      posInertiaAt A hA α + posInertiaAt B hB β := by
  let S := shiftHermitian (SquareMatrix.Arithmetic.add A B) (α + β)
  let A' := shiftHermitian A α
  let B' := shiftHermitian B β
  have hS := isHermitian_shiftHermitian (isHermitian_add hA hB) (α + β)
  have hA' := isHermitian_shiftHermitian hA α
  have hB' := isHermitian_shiftHermitian hB β
  let Z : Rectangular Canonical n n := Rectangular.ofFn fun _ _ => 0
  let M := Blocks.block A' Z Z B'
  have hM : IsHermitian M := isHermitian_blockDiagonal hA' hB'
  let idN : SquareMatrix Canonical n := scaleIdentity (n := n) 1
  let T : Rectangular Canonical (n + n) n := Rectangular.vstack idN idN
  have hIdAct (v : Data.Vector Canonical n) (i : Fin n) : Rectangular.apply idN v i = v i := by
    rw [Rectangular.apply_at]
    calc
      sumFin (fun j => idN i j * v j) = sumFin (fun j => if j = i then v j else 0) :=
        sumFin_congr fun j => by
          dsimp only [idN]; rw [scaleIdentity_apply]
          by_cases eq : j = i
          · subst eq; rw [ite_eq_left rfl, ite_eq_left rfl, one_mul]
          · rw [ite_eq_right (fun h => eq h.symm), ite_eq_right eq, zero_mul]
      _ = v i := sumFin_ite_eq i _
  have hFormEq (v : Data.Vector Canonical n) :
      quadraticForm S v = quadraticForm M (Rectangular.apply T v) := by
    let w := Rectangular.apply T v
    have hwL (i : Fin n) : w (Fin.castAdd n i) = v i :=
      (Rectangular.vstack_apply_left idN idN v i).trans (hIdAct v i)
    have hwR (i : Fin n) : w (Fin.natAdd n i) = v i :=
      (Rectangular.vstack_apply_right idN idN v i).trans (hIdAct v i)
    have hML (i : Fin n) : matrixVector M w (Fin.castAdd n i) = matrixVector A' v i := by
      rw [Multiplication.matrixVector_apply, Multiplication.matrixVector_apply, sumFin_split]
      have h1 : sumFin (fun j : Fin n => M (Fin.castAdd n i) (Fin.castAdd n j) * w (Fin.castAdd n j)) =
          sumFin (fun j => A' i j * v j) :=
        sumFin_congr fun j => by rw [Blocks.block_ll, hwL]
      have h2 : sumFin (fun j : Fin n => M (Fin.castAdd n i) (Fin.natAdd n j) * w (Fin.natAdd n j)) = 0 :=
        (sumFin_congr fun j => by rw [Blocks.block_lr, Rectangular.ofFn_apply, zero_mul]).trans sumFin_zero
      rw [h1, h2, add_zero]
    have hMR (i : Fin n) : matrixVector M w (Fin.natAdd n i) = matrixVector B' v i := by
      rw [Multiplication.matrixVector_apply, Multiplication.matrixVector_apply, sumFin_split]
      have h1 : sumFin (fun j : Fin n => M (Fin.natAdd n i) (Fin.castAdd n j) * w (Fin.castAdd n j)) = 0 :=
        (sumFin_congr fun j => by rw [Blocks.block_rl, Rectangular.ofFn_apply, zero_mul]).trans sumFin_zero
      have h2 : sumFin (fun j : Fin n => M (Fin.natAdd n i) (Fin.natAdd n j) * w (Fin.natAdd n j)) =
          sumFin (fun j => B' i j * v j) :=
        sumFin_congr fun j => by rw [Blocks.block_rr, hwR]
      rw [h1, h2, zero_add]
    rw [show S = SquareMatrix.Arithmetic.add A' B' from shift_add_eq_add_shifts A B α β, quadraticForm_add]
    unfold quadraticForm Vector.Dot.dot
    rw [sumFin_split]
    congr 1
    · exact (sumFin_congr fun i => by rw [conjugateVector_apply, conjugateVector_apply, hwL, hML]).symm
    · exact (sumFin_congr fun i => by rw [conjugateVector_apply, conjugateVector_apply, hwR, hMR]).symm
  have hLe := Diagonalization.positiveCount_le_of_rectangular_form_le hS hM
    (Diagonalization.build S hS) (Diagonalization.build M hM) T
    (fun v => by rw [hFormEq v])
  have hBlk := Diagonalization.signCounts_blockDiagonal hA' hB'
    (Diagonalization.build A' hA') (Diagonalization.build B' hB') (Diagonalization.build M hM)
  exact hLe.trans_eq (congrArg SignCounts.positive hBlk)

/-- Subadditivity of shifted negative inertia: `negInertiaAt (A + B) (α + β) ≤ negInertiaAt A α + negInertiaAt B β`. -/
theorem negInertiaAt_add_le {n : Nat} {A B : SquareMatrix Canonical n}
    (hA : IsHermitian A) (hB : IsHermitian B) (α β : Rational) :
    negInertiaAt (SquareMatrix.Arithmetic.add A B) (isHermitian_add hA hB) (α + β) ≤
      negInertiaAt A hA α + negInertiaAt B hB β := by
  have hNegAdd : SquareMatrix.Arithmetic.neg (SquareMatrix.Arithmetic.add A B) =
      SquareMatrix.Arithmetic.add (SquareMatrix.Arithmetic.neg A) (SquareMatrix.Arithmetic.neg B) := by
    apply SquareMatrix.matrix_ext; intro r c
    rw [SquareMatrix.Arithmetic.neg_apply, SquareMatrix.Arithmetic.add_apply,
      SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.neg_apply, SquareMatrix.Arithmetic.neg_apply]
    ring1
  have hSub := posInertiaAt_add_le (isHermitian_neg hA) (isHermitian_neg hB) (-α) (-β)
  rw [posInertiaAt_neg A hA (-α), posInertiaAt_neg B hB (-β), neg_neg, neg_neg] at hSub
  have hLHS : negInertiaAt (SquareMatrix.Arithmetic.add A B) (isHermitian_add hA hB) (α + β) =
      posInertiaAt (SquareMatrix.Arithmetic.add (SquareMatrix.Arithmetic.neg A) (SquareMatrix.Arithmetic.neg B))
        (isHermitian_add (isHermitian_neg hA) (isHermitian_neg hB)) (-α + -β) := by
    have hPosNeg := posInertiaAt_neg (SquareMatrix.Arithmetic.add A B) (isHermitian_add hA hB) (-(α + β))
    rw [neg_neg] at hPosNeg
    rw [show -α + -β = -(α + β) by ring1, ← hPosNeg]
    exact congrArg SignCounts.positive
      (Crossings.signCounts_eq_of_matrix_eq (congrArg (fun M => shiftHermitian M (-(α + β))) hNegAdd) _ _)
  rw [hLHS]
  exact hSub

/-- **Weyl eigenvalue sum lower bound (`λ_{i+j}(A + B) ≥ α + β`):** if `λ_i(A) ≥ α` and `λ_j(B) ≥ β`
with `i + j < n`, then `λ_{i+j}(A + B) ≥ α + β`. -/
theorem weyl_sum_ge {n : Nat} {A B : SquareMatrix Canonical n}
    (hA : IsHermitian A) (hB : IsHermitian B) {i j : Fin n} (hij : i.val + j.val < n)
    {α β : Rational}
    (hAi : (eigenvalueCuts A hA i).compareRat α ≠ .lt)
    (hBj : (eigenvalueCuts B hB j).compareRat β ≠ .lt) :
    (eigenvalueCuts (SquareMatrix.Arithmetic.add A B) (isHermitian_add hA hB) ⟨i.val + j.val, hij⟩).compareRat
      (α + β) ≠ .lt := by
  apply (eigenvalueCuts_ge_rat_iff _ _ _ _).mpr
  exact (negInertiaAt_add_le hA hB α β).trans
    (Nat.add_le_add ((eigenvalueCuts_ge_rat_iff A hA i α).mp hAi)
      ((eigenvalueCuts_ge_rat_iff B hB j β).mp hBj))

/-- **Strict Weyl eigenvalue sum lower bound (`λ_{i+j}(A + B) > α + β`):** if `λ_i(A) > α` and
`λ_j(B) ≥ β` with `i + j < n`, then `λ_{i+j}(A + B) > α + β`. -/
theorem weyl_sum_gt {n : Nat} {A B : SquareMatrix Canonical n}
    (hA : IsHermitian A) (hB : IsHermitian B) {i j : Fin n} (hij : i.val + j.val < n)
    {α β : Rational}
    (hAi : (eigenvalueCuts A hA i).compareRat α = .gt)
    (hBj : (eigenvalueCuts B hB j).compareRat β ≠ .lt) :
    (eigenvalueCuts (SquareMatrix.Arithmetic.add A B) (isHermitian_add hA hB) ⟨i.val + j.val, hij⟩).compareRat
      (α + β) = .gt := by
  apply (eigenvalueCuts_gt_rat_iff _ _ _ _).mpr
  have h1 := (eigenvalueCuts_gt_rat_iff A hA i α).mp hAi
  have h2 := (eigenvalueCuts_ge_rat_iff B hB j β).mp hBj
  obtain ⟨α', hLt, hPosEq⟩ := exists_right_same_posInertiaAt A hA α
  have hTotA := inertiaAt_total A hA α
  have hTotA' := inertiaAt_total A hA α'
  have hStrict := negInertiaAt_add_zero_le (SquareMatrix.Arithmetic.add A B) (isHermitian_add hA hB)
    (add_lt_add_right_direct hLt β)
  have hSub := negInertiaAt_add_le hA hB α' β
  dsimp only
  omega0

/-- **Weyl eigenvalue sum upper bound (`λ_{i+j+1-n}(A + B) ≤ α + β`):** if `λ_i(A) ≤ α` and `λ_j(B) ≤ β`
with `n ≤ i + j + 1`, then `λ_{i+j+1-n}(A + B) ≤ α + β`. -/
theorem weyl_sum_le {n : Nat} {A B : SquareMatrix Canonical n}
    (hA : IsHermitian A) (hB : IsHermitian B) {i j : Fin n} (hij : n ≤ i.val + j.val + 1)
    {α β : Rational}
    (hAi : (eigenvalueCuts A hA i).compareRat α ≠ .gt)
    (hBj : (eigenvalueCuts B hB j).compareRat β ≠ .gt) :
    (eigenvalueCuts (SquareMatrix.Arithmetic.add A B) (isHermitian_add hA hB)
      ⟨i.val + j.val + 1 - n, by have := i.isLt; have := j.isLt; omega0⟩).compareRat (α + β) ≠ .gt := by
  apply (eigenvalueCuts_le_rat_iff _ _ _ _).mpr
  have h1 := (eigenvalueCuts_le_rat_iff A hA i α).mp hAi
  have h2 := (eigenvalueCuts_le_rat_iff B hB j β).mp hBj
  have hPos := posInertiaAt_add_le hA hB α β
  have hTotA := inertiaAt_total A hA α
  have hTotB := inertiaAt_total B hB β
  have hTotAB := inertiaAt_total (SquareMatrix.Arithmetic.add A B) (isHermitian_add hA hB) (α + β)
  dsimp only
  omega0

/-- **Strict Weyl eigenvalue sum upper bound (`λ_{i+j+1-n}(A + B) < α + β`):** if `λ_i(A) < α` and
`λ_j(B) ≤ β` with `n ≤ i + j + 1`, then `λ_{i+j+1-n}(A + B) < α + β`. -/
theorem weyl_sum_lt {n : Nat} {A B : SquareMatrix Canonical n}
    (hA : IsHermitian A) (hB : IsHermitian B) {i j : Fin n} (hij : n ≤ i.val + j.val + 1)
    {α β : Rational}
    (hAi : (eigenvalueCuts A hA i).compareRat α = .lt)
    (hBj : (eigenvalueCuts B hB j).compareRat β ≠ .gt) :
    (eigenvalueCuts (SquareMatrix.Arithmetic.add A B) (isHermitian_add hA hB)
      ⟨i.val + j.val + 1 - n, by have := i.isLt; have := j.isLt; omega0⟩).compareRat (α + β) = .lt := by
  apply (eigenvalueCuts_lt_rat_iff _ _ _ _).mpr
  have h1 := (eigenvalueCuts_lt_rat_iff A hA i α).mp hAi
  have h2 := (eigenvalueCuts_le_rat_iff B hB j β).mp hBj
  obtain ⟨α', hLt, hNegEq⟩ := exists_left_same_negInertiaAt A hA α
  have hPos := posInertiaAt_add_le hA hB α' β
  have hTotA' := inertiaAt_total A hA α'
  have hTotB := inertiaAt_total B hB β
  have hTotAB' := inertiaAt_total (SquareMatrix.Arithmetic.add A B) (isHermitian_add hA hB) (α' + β)
  have hStrict := negInertiaAt_add_zero_le (SquareMatrix.Arithmetic.add A B) (isHermitian_add hA hB)
    (add_lt_add_right_direct hLt β)
  dsimp only
  omega0

end Purelib.LinearAlgebra.SpectralFlow.Branches

end
