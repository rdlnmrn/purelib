module

public import Purelib.Data.Gaussian.Basic
public import Purelib.Data.Gaussian.Norm.Basic
public import Purelib.Data.Rat.Fraction
public import Purelib.Data.Rat.Fraction.Order.Basic
public import Purelib.Data.Vector.Basic
public import Purelib.LinearAlgebra.Gaussian.Norm
public import Purelib.LinearAlgebra.Matrix.Arithmetic
public import Purelib.LinearAlgebra.Matrix.Basic
public import Purelib.LinearAlgebra.Matrix.Hermitian
public import Purelib.LinearAlgebra.Matrix.Multiplication
public import Purelib.Polynomial.Laurent.Matrix.Basic
public import Purelib.Topology.Chern.BlochSymbol
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Int.Exponent
import Purelib.Data.Nat.Division
import Purelib.Data.Nat.Multiplication
import Purelib.Data.Nat.Remainder
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-!
# Finite-width strip Hamiltonians and half-plane block-Toeplitz operators

Constructs, for any finite-range `n`-band Hermitian bivariate Laurent Bloch symbol
`H(z₁, z₂) = ∑_t A_t z₁^{a_t} z₂^{b_t}`:
- its 1D `z₁`-slice `MatrixLaurent n` symbol (`sliceMatrixLaurent`, connecting directly
  to `Purelib.Polynomial.Laurent.Matrix.Toeplitz`),
- its `(L * n) × (L * n)` block-banded Hermitian strip Hamiltonian `stripMatrix H L z₂`,
- its exact half-plane block-Toeplitz operator `halfPlaneAction H z₂` with Dirichlet
  boundary condition `ψ(k) = 0` for `k < 0`, and
- exact equality of the finite-strip action and half-plane action on all left-boundary
  and interior lattice sites `0 ≤ x < L - hoppingRange H`.
-/

namespace Purelib.Topology.Chern.BulkBoundary.StripModel

open Purelib.Algebra.FiniteSum.Fin
  (sumFin sumFin_congr sumFin_add sumFin_zero sumFin_succ sumFin_mul_left sumFin_ite_eq)
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical conj conj_add conj_mul conj_conj)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_nonneg normSq_zero normSq_mul)
open Purelib.Data.Int (Exponent)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Nat.Division (div_lt_of_lt_mul mul_add_div div_eq_of_lt mod_add_div)
open Purelib.Data.Nat.Multiplication (right_distrib)
open Purelib.Data.Nat.Remainder (mul_add_mod mod_eq_of_lt)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply vector_ext)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Gaussian.Norm (vector)
open Purelib.LinearAlgebra.Matrix (matrixOfFn matrixOfFn_apply matrix_ext)
open Purelib.LinearAlgebra.Matrix.Arithmetic (add zero scale scale_apply)
open Purelib.LinearAlgebra.Matrix.Arithmetic renaming add_apply → matAdd_apply, zero_apply → matZero_apply
open Purelib.LinearAlgebra.Matrix.Hermitian (IsHermitian adjoint adjoint_apply)
open Purelib.LinearAlgebra.Matrix.Multiplication (matrixVector matrixVector_apply)
open Purelib.Polynomial.Laurent.Basic (LaurentTerm LaurentPolynomial)
open Purelib.Polynomial.Laurent.Matrix (MatrixLaurent)
open Purelib.Topology.Chern.BlochSymbol

public section

/-! ## General `n`-band vector operations and strip block indexing -/

/-- Componentwise addition of `n`-band vectors over `Canonical`. -/
@[expose] def vecAdd {n : Nat} (u v : Data.Vector Canonical n) : Data.Vector Canonical n :=
  vectorOfFn fun i => u i + v i

/-- Zero `n`-band vector over `Canonical`. -/
@[expose] def vecZero (n : Nat) : Data.Vector Canonical n :=
  vectorOfFn fun _ => 0

/-- Scalar multiplication of an `n`-band vector over `Canonical`. -/
@[expose] def vecScale {n : Nat} (c : Canonical) (u : Data.Vector Canonical n) :
    Data.Vector Canonical n :=
  vectorOfFn fun i => c * u i

/-- Component lookup for `vecAdd`. -/
theorem vecAdd_apply {n : Nat} (u v : Data.Vector Canonical n) (i : Fin n) :
    vecAdd u v i = u i + v i := vectorOfFn_apply _ i

/-- Component lookup for `vecZero`. -/
theorem vecZero_apply (n : Nat) (i : Fin n) :
    vecZero n i = 0 := vectorOfFn_apply _ i

/-- Component lookup for `vecScale`. -/
theorem vecScale_apply {n : Nat} (c : Canonical) (u : Data.Vector Canonical n) (i : Fin n) :
    vecScale c u i = c * u i := vectorOfFn_apply _ i

/-- Right zero law for `vecAdd`. -/
theorem vecAdd_zero {n : Nat} (u : Data.Vector Canonical n) :
    vecAdd u (vecZero n) = u := by
  apply vector_ext
  intro i
  rw [vecAdd_apply, vecZero_apply, add_zero]

/-- Left zero law for `vecAdd`. -/
theorem zero_vecAdd {n : Nat} (u : Data.Vector Canonical n) :
    vecAdd (vecZero n) u = u := by
  apply vector_ext
  intro i
  rw [vecAdd_apply, vecZero_apply, zero_add]

/-- Combine lattice site `x : Fin L` and band index `a : Fin n` into a flat strip index. -/
@[expose] def blockIdx {L : Nat} (n : Nat) (x : Fin L) (a : Fin n) : Fin (L * n) :=
  ⟨x.val * n + a.val, by
    have hx : x.val + 1 ≤ L := x.isLt
    have h1 : x.val * n + n ≤ L * n := by
      have hm := Nat.mul_le_mul_right n hx
      rw [right_distrib, Nat.one_mul] at hm
      exact hm
    omega0⟩

/-- Extract lattice site `x : Fin L` from a flat strip index `i : Fin (L * n)`. -/
@[expose] def siteOf {L n : Nat} (i : Fin (L * n)) : Fin L :=
  ⟨i.val / n, div_lt_of_lt_mul (Nat.lt_of_lt_of_eq i.isLt (Nat.mul_comm L n))⟩

/-- Extract band index `a : Fin n` from a flat strip index `i : Fin (L * n)` when `n > 0`. -/
@[expose] def bandOf {L n : Nat} (hn : 0 < n) (i : Fin (L * n)) : Fin n :=
  ⟨i.val % n, Nat.mod_lt i.val hn⟩

/-- Roundtrip: `siteOf` recovers the lattice site `x` from `blockIdx n x a`. -/
theorem siteOf_blockIdx {L n : Nat} (hn : 0 < n) (x : Fin L) (a : Fin n) :
    siteOf (blockIdx n x a) = x := by
  apply Fin.ext
  change (x.val * n + a.val) / n = x.val
  rw [Nat.mul_comm, mul_add_div hn, div_eq_of_lt a.isLt, Nat.add_zero]

/-- Roundtrip: `bandOf` recovers the band index `a` from `blockIdx n x a`. -/
theorem bandOf_blockIdx {L n : Nat} (hn : 0 < n) (x : Fin L) (a : Fin n) :
    bandOf hn (blockIdx n x a) = a := by
  apply Fin.ext
  change (x.val * n + a.val) % n = a.val
  rw [Nat.mul_comm, mul_add_mod, mod_eq_of_lt a.isLt]

/-- Roundtrip: `blockIdx n (siteOf i) (bandOf hn i) = i`. -/
theorem blockIdx_site_band {L n : Nat} (hn : 0 < n) (i : Fin (L * n)) :
    blockIdx n (siteOf i) (bandOf hn i) = i := by
  apply Fin.ext
  change (i.val / n) * n + i.val % n = i.val
  rw [Nat.mul_comm, Nat.add_comm]
  exact mod_add_div i.val n

/-- Extract the `n`-band slice of a strip vector `v` at lattice site `x : Fin L`. -/
@[expose] def siteSlice {L n : Nat} (v : Data.Vector Canonical (L * n)) (x : Fin L) :
    Data.Vector Canonical n :=
  vectorOfFn fun a => v (blockIdx n x a)

/-- Entry lookup for `siteSlice`. -/
theorem siteSlice_apply {L n : Nat} (v : Data.Vector Canonical (L * n)) (x : Fin L) (a : Fin n) :
    siteSlice v x a = v (blockIdx n x a) := vectorOfFn_apply _ a

/-- Squared Euclidean norm of a strip vector `v` on lattice site `x : Fin L`. -/
@[expose] def siteNormSq {L n : Nat} (v : Data.Vector Canonical (L * n)) (x : Fin L) : Rational :=
  vector (siteSlice v x)

/-- Truncate a half-plane sequence `ψ : Nat → Vector Canonical n` to a finite strip of width `L`. -/
@[expose] def truncateStrip (L : Nat) {n : Nat} (ψ : Nat → Data.Vector Canonical n) :
    Data.Vector Canonical (L * n) :=
  if hn : 0 < n then
    vectorOfFn fun i => ψ (siteOf i).val (bandOf hn i)
  else
    vectorOfFn fun i => False.elim (by
      have h0 : n = 0 := by omega0
      have hlt : i.val < L * 0 := h0 ▸ i.isLt
      rw [Nat.mul_zero] at hlt
      exact Nat.not_lt_zero _ hlt)

/-- Reading `truncateStrip L ψ` at `blockIdx n x a` recovers `ψ x.val a`. -/
theorem truncateStrip_blockIdx {L n : Nat} (ψ : Nat → Data.Vector Canonical n)
    (x : Fin L) (a : Fin n) :
    truncateStrip L ψ (blockIdx n x a) = ψ x.val a := by
  have hn : 0 < n := Nat.zero_lt_of_lt a.isLt
  unfold truncateStrip
  rw [dite_eq_left hn, vectorOfFn_apply, siteOf_blockIdx hn x a, bandOf_blockIdx hn x a]

/-- `siteSlice (truncateStrip L ψ) x = ψ x.val`. -/
theorem siteSlice_truncateStrip {L n : Nat} (ψ : Nat → Data.Vector Canonical n) (x : Fin L) :
    siteSlice (truncateStrip L ψ) x = ψ x.val := by
  apply vector_ext
  intro a
  rw [siteSlice_apply, truncateStrip_blockIdx]

/-- Extend a finite strip vector `v` by zero to the full half-plane `x ∈ ℕ`. -/
@[expose] def extendZero {L n : Nat} (v : Data.Vector Canonical (L * n)) (x : Nat) :
    Data.Vector Canonical n :=
  if hx : x < L then siteSlice v ⟨x, hx⟩ else vecZero n

/-- On strip sites `x < L`, `extendZero v x` equals `siteSlice v ⟨x, hx⟩`. -/
theorem extendZero_lt {L n : Nat} (v : Data.Vector Canonical (L * n)) {x : Nat} (hx : x < L) :
    extendZero v x = siteSlice v ⟨x, hx⟩ := by
  unfold extendZero; rw [dite_eq_left hx]

/-- Beyond the strip (`L ≤ x`), `extendZero v x` vanishes. -/
theorem extendZero_ge {L n : Nat} (v : Data.Vector Canonical (L * n)) {x : Nat} (hx : L ≤ x) :
    extendZero v x = vecZero n := by
  unfold extendZero; rw [dite_eq_right (Nat.not_lt_of_ge hx)]

/-- Double-sum flattening: `∑_{i : Fin (L * n)} f i = ∑_{x : Fin L} ∑_{a : Fin n} f (blockIdx n x a)`. -/
theorem sumFin_mul_block {α : Type} [CommRing α] :
    ∀ (L n : Nat) (f : Fin (L * n) → α),
      sumFin f = sumFin (fun x : Fin L => sumFin (fun a : Fin n => f (blockIdx n x a)))
  | 0, n, f => by
      have h0 : 0 * n = 0 := Nat.zero_mul n
      have hL : ∀ (k : Nat) (hk : k = 0) (g : Fin k → α), sumFin g = 0 := by
        intro k hk g; subst hk; rfl
      exact hL (0 * n) h0 f
  | L + 1, n, f => by
      have hsplit : (L + 1) * n = n + L * n := by
        rw [right_distrib, Nat.one_mul, Nat.add_comm]
      have hCast : ∀ (m : Nat) (hm : m = n + L * n) (g : Fin m → α),
          sumFin g = sumFin (fun a : Fin n => g ⟨a.val, hm ▸ Nat.lt_of_lt_of_le a.isLt (Nat.le_add_right n _)⟩) +
            sumFin (fun j : Fin (L * n) => g ⟨n + j.val, hm ▸ Nat.add_lt_add_left j.isLt n⟩) := by
        intro m hm g
        subst hm
        exact Purelib.Algebra.FiniteSum.Fin.sumFin_split g
      rw [hCast ((L + 1) * n) hsplit f, sumFin_succ]
      have hHead : sumFin (fun a : Fin n => f ⟨a.val, hsplit ▸ Nat.lt_of_lt_of_le a.isLt (Nat.le_add_right n _)⟩) =
          sumFin (fun a : Fin n => f (blockIdx n 0 a)) := by
        apply sumFin_congr
        intro a
        apply congrArg f
        apply Fin.ext
        change a.val = 0 * n + a.val
        omega0
      have hTail := sumFin_mul_block L n (fun j : Fin (L * n) =>
        f ⟨n + j.val, hsplit ▸ Nat.add_lt_add_left j.isLt n⟩)
      rw [hHead, hTail]
      apply congrArg (_ + ·)
      apply sumFin_congr
      intro x
      apply sumFin_congr
      intro a
      apply congrArg f
      apply Fin.ext
      change n + (x.val * n + a.val) = (x.val + 1) * n + a.val
      rw [right_distrib, Nat.one_mul]
      omega0

/-- Total squared Euclidean norm of a strip vector equals the sum of its site squared norms. -/
theorem normVector_eq_sumSites {L n : Nat} (v : Data.Vector Canonical (L * n)) :
    vector v = sumFin (fun x : Fin L => siteNormSq v x) := by
  unfold vector siteNormSq
  rw [sumFin_mul_block L n (fun i => normSq (v i))]
  apply sumFin_congr
  intro x
  apply sumFin_congr
  intro a
  rw [siteSlice_apply]

/-! ## Hopping range, `z₁`-slice block decomposition, and `MatrixLaurent n` bridge -/

/-- Axiom-free natural maximum. -/
@[expose] def natMax (a b : Nat) : Nat := if a ≤ b then b else a

private theorem le_natMax_left (a b : Nat) : a ≤ natMax a b := by
  unfold natMax
  by_cases h : a ≤ b
  · rw [ite_eq_left h]; exact h
  · rw [ite_eq_right h]

private theorem le_natMax_right (a b : Nat) : b ≤ natMax a b := by
  unfold natMax
  by_cases h : a ≤ b
  · rw [ite_eq_left h]
  · rw [ite_eq_right h]; omega0

/-- Maximum `|exp1|` hopping range over a list of bivariate Laurent terms. -/
@[expose] def termsHoppingRange {n : Nat} : List (Term n) → Nat
  | [] => 0
  | t :: rest => natMax t.exp1.natAbs (termsHoppingRange rest)

/-- Hopping range `R` along axis 1 of a bivariate Bloch symbol `H`. -/
@[expose] def hoppingRange {n : Nat} (H : Symbol n) : Nat :=
  termsHoppingRange H.terms

/-- Every term in `terms` has `|t.exp1| ≤ termsHoppingRange terms`. -/
theorem hoppingRange_ge_terms {n : Nat} : ∀ (terms : List (Term n)) (t : Term n),
    t ∈ terms → t.exp1.natAbs ≤ termsHoppingRange terms
  | [], _, h => nomatch h
  | hd :: tl, t, h => by
      cases h with
      | head => exact le_natMax_left _ _
      | tail _ hmem => exact Nat.le_trans (hoppingRange_ge_terms tl t hmem) (le_natMax_right _ _)

/-- Every term in `H.terms` has `|t.exp1| ≤ hoppingRange H`. -/
theorem hoppingRange_ge {n : Nat} (H : Symbol n) {t : Term n} (ht : t ∈ H.terms) :
    t.exp1.natAbs ≤ hoppingRange H :=
  hoppingRange_ge_terms H.terms t ht

/-- Collect all terms with `t.exp1 = d` into the `n × n` hopping block `A_d(z₂)`. -/
@[expose] def hopBlockTerms {n : Nat} : List (Term n) → Canonical → Int → SquareMatrix Canonical n
  | [], _, _ => zero
  | t :: rest, z₂, d =>
      if t.exp1 = d then
        add (scale (unitPow z₂ t.exp2) t.coeff) (hopBlockTerms rest z₂ d)
      else
        hopBlockTerms rest z₂ d

/-- The `d`-th hopping block `A_d(z₂)` of `H(z₁, z₂) = ∑_d A_d(z₂) z₁^d`. -/
@[expose] def hopBlock {n : Nat} (H : Symbol n) (z₂ : Canonical) (d : Int) :
    SquareMatrix Canonical n :=
  hopBlockTerms H.terms z₂ d

/-- Outside the hopping range (`termsHoppingRange terms < d.natAbs`), `hopBlockTerms` vanishes. -/
theorem hopBlockTerms_eq_zero_of_gt {n : Nat} :
    ∀ (terms : List (Term n)) (z₂ : Canonical) (d : Int),
      termsHoppingRange terms < d.natAbs → hopBlockTerms terms z₂ d = zero
  | [], _, _, _ => rfl
  | t :: rest, z₂, d, hgt => by
      unfold termsHoppingRange at hgt
      have h1 : t.exp1.natAbs < d.natAbs := Nat.lt_of_le_of_lt (le_natMax_left _ _) hgt
      have h2 : termsHoppingRange rest < d.natAbs := Nat.lt_of_le_of_lt (le_natMax_right _ _) hgt
      have hne : t.exp1 ≠ d := fun heq => Nat.ne_of_lt h1 (congrArg Int.natAbs heq)
      unfold hopBlockTerms
      rw [ite_eq_right hne]
      exact hopBlockTerms_eq_zero_of_gt rest z₂ d h2

/-- Outside `hoppingRange H`, the hopping block `hopBlock H z₂ d` is the zero matrix. -/
theorem hopBlock_eq_zero_of_gt_range {n : Nat} (H : Symbol n) (z₂ : Canonical) {d : Int}
    (hgt : hoppingRange H < d.natAbs) :
    hopBlock H z₂ d = zero :=
  hopBlockTerms_eq_zero_of_gt H.terms z₂ d hgt

/-- Conjugate symmetry of hopping blocks: `A_{-d}(z₂) = A_d(z₂)^*` for all `z₂ ∈ S¹_ℚ`. -/
@[expose] def HopSymmetry {n : Nat} (H : Symbol n) : Prop :=
  ∀ (d : Int) (z₂ : Canonical), normSq z₂ = 1 →
    hopBlock H z₂ (-d) = adjoint (hopBlock H z₂ d)

private theorem adjoint_zero {n : Nat} : adjoint (zero : SquareMatrix Canonical n) = zero := by
  apply matrix_ext
  intro i j
  rw [adjoint_apply, matZero_apply, matZero_apply, Gaussian.Basic.conj_zero]

private theorem adjoint_add {n : Nat} (A B : SquareMatrix Canonical n) :
    adjoint (add A B) = add (adjoint A) (adjoint B) := by
  apply matrix_ext
  intro i j
  rw [adjoint_apply, matAdd_apply, matAdd_apply, adjoint_apply, adjoint_apply, conj_add]

private theorem adjoint_scale {n : Nat} (c : Canonical) (A : SquareMatrix Canonical n) :
    adjoint (scale c A) = scale (conj c) (adjoint A) := by
  apply matrix_ext
  intro i j
  rw [adjoint_apply, scale_apply, scale_apply, adjoint_apply, conj_mul]

private theorem adjoint_adjoint_mat {n : Nat} (A : SquareMatrix Canonical n) :
    adjoint (adjoint A) = A := by
  apply matrix_ext
  intro i j
  rw [adjoint_apply, adjoint_apply, conj_conj]

private theorem hopBlockTerms_cons {n : Nat} (t : Term n) (rest : List (Term n))
    (z₂ : Canonical) (d : Int) :
    hopBlockTerms (t :: rest) z₂ d =
      if t.exp1 = d then
        add (scale (unitPow z₂ t.exp2) t.coeff) (hopBlockTerms rest z₂ d)
      else
        hopBlockTerms rest z₂ d := rfl

private theorem hopBlockTerms_pairTerms_sym {n : Nat}
    (pairs : List (Int × Int × SquareMatrix Canonical n)) (z₂ : Canonical) (d : Int) :
    hopBlockTerms (pairTerms pairs) z₂ (-d) = adjoint (hopBlockTerms (pairTerms pairs) z₂ d) := by
  induction pairs with
  | nil => exact adjoint_zero.symm
  | cons p rest ih =>
      rcases p with ⟨a, b, M⟩
      change hopBlockTerms ({ exp1 := a, exp2 := b, coeff := M } ::
          { exp1 := -a, exp2 := -b, coeff := adjoint M } :: pairTerms rest) z₂ (-d) =
        adjoint (hopBlockTerms ({ exp1 := a, exp2 := b, coeff := M } ::
          { exp1 := -a, exp2 := -b, coeff := adjoint M } :: pairTerms rest) z₂ d)
      rw [hopBlockTerms_cons, hopBlockTerms_cons, hopBlockTerms_cons, hopBlockTerms_cons]
      dsimp only
      by_cases h1 : a = -d
      · have h1' : -a = d := by omega0
        by_cases h2 : -a = -d
        · have h2' : a = d := by omega0
          rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h2', ite_eq_left h1',
            adjoint_add, adjoint_add, adjoint_scale, adjoint_scale, adjoint_adjoint_mat,
            ← unitPow_neg, ← unitPow_neg, ← ih]
          have hneg : -(-b) = b := by omega0
          rw [hneg]
          apply matrix_ext
          intro i j
          rw [matAdd_apply, matAdd_apply, matAdd_apply, matAdd_apply]
          ring0
        · have h2' : a ≠ d := fun heq => h2 (by omega0)
          rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right h2', ite_eq_left h1',
            adjoint_add, adjoint_scale, adjoint_adjoint_mat, ← unitPow_neg, ← ih]
          have hneg : -(-b) = b := by omega0
          rw [hneg]
      · have h1' : -a ≠ d := fun heq => h1 (by omega0)
        by_cases h2 : -a = -d
        · have h2' : a = d := by omega0
          rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left h2', ite_eq_right h1',
            adjoint_add, adjoint_scale, ← unitPow_neg, ← ih]
        · have h2' : a ≠ d := fun heq => h2 (by omega0)
          rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h2', ite_eq_right h1', ih]

/-- Every Bloch symbol constructed via `Symbol.ofHermitianPairs` automatically satisfies
`HopSymmetry` (`A_{-d}(z₂) = A_d(z₂)^*`). -/
theorem hopSymmetry_ofHermitianPairs {n : Nat}
    (const : SquareMatrix Canonical n) (hConst : IsHermitian const)
    (pairs : List (Int × Int × SquareMatrix Canonical n)) :
    HopSymmetry (Symbol.ofHermitianPairs const hConst pairs) := by
  intro d z₂ _
  unfold hopBlock Symbol.ofHermitianPairs hopBlockTerms
  by_cases h0 : (0 : Int) = d
  · have h0n : (0 : Int) = -d := by omega0
    rw [ite_eq_left h0n, ite_eq_left h0, adjoint_add, adjoint_scale,
      ← hopBlockTerms_pairTerms_sym pairs z₂ d]
    have hAdjConst : adjoint const = const := by
      apply matrix_ext
      intro i j
      rw [adjoint_apply]
      exact (hConst i j).symm
    have hU0 : conj (unitPow z₂ 0) = unitPow z₂ 0 := by
      change conj (1 : Canonical) = 1; decide +kernel
    rw [hAdjConst, hU0]
  · have h0n : (0 : Int) ≠ -d := fun heq => h0 (by omega0)
    rw [ite_eq_right h0n, ite_eq_right h0]
    exact hopBlockTerms_pairTerms_sym pairs z₂ d

/-- Convert a bivariate `Symbol n` at fixed `z₂` into a 1D `MatrixLaurent n` symbol along `z₁`,
plugging directly into `Purelib.Polynomial.Laurent.Matrix.Toeplitz`. -/
@[expose] def sliceMatrixLaurent {n : Nat} (H : Symbol n) (z₂ : Canonical) : MatrixLaurent n :=
  ⟨matrixOfFn fun i j =>
    ⟨H.terms.map fun t => ⟨unitPow z₂ t.exp2 * t.coeff i j, Exponent.ofInt t.exp1⟩⟩⟩

private theorem signedPower_ofInt_eq_unitPow {z : Canonical} (hz : normSq z = 1) (k : Int) :
    Purelib.Algebra.Power.Gaussian.Signed.Secant.signedPower z (Exponent.ofInt k) =
      unitPow z k := by
  have hInv : z⁻¹ = conj z := Purelib.Polynomial.Laurent.Matrix.inv_eq_conj_of_unit hz
  have hPowInv : ∀ m : Nat, (z ^ m)⁻¹ = (conj z) ^ m := by
    intro m
    have hUnitM : normSq (z ^ m) = 1 := normSq_pow_unit hz m
    rw [Purelib.Polynomial.Laurent.Matrix.inv_eq_conj_of_unit hUnitM, conj_pow]
  cases k with
  | ofNat m => rfl
  | negSucc m =>
      change (z ^ (m + 1))⁻¹ = (conj z) ^ (m + 1)
      exact hPowInv (m + 1)

/-- Evaluating `sliceMatrixLaurent H z₂` at any `z₁ ∈ S¹_ℚ` equals `H.eval z₁ z₂` identically. -/
theorem sliceMatrixLaurent_eval {n : Nat} (H : Symbol n) {z₁ : Canonical}
    (hz₁ : normSq z₁ = 1) (z₂ : Canonical) :
    (sliceMatrixLaurent H z₂).eval z₁ = H.eval z₁ z₂ := by
  apply matrix_ext
  intro i j
  rw [MatrixLaurent.eval_apply]
  unfold sliceMatrixLaurent Symbol.eval
  rw [matrixOfFn_apply]
  induction H.terms with
  | nil =>
      change (0 : Canonical) = zero i j
      rw [matZero_apply]
  | cons t rest ih =>
      unfold evalTerms
      rw [matAdd_apply, scale_apply]
      change (unitPow z₂ t.exp2 * t.coeff i j) *
          Purelib.Algebra.Power.Gaussian.Signed.Secant.signedPower z₁ (Exponent.ofInt t.exp1) +
          (⟨rest.map fun t => ⟨unitPow z₂ t.exp2 * t.coeff i j, Exponent.ofInt t.exp1⟩⟩ :
            LaurentPolynomial).eval z₁ = _
      rw [signedPower_ofInt_eq_unitPow hz₁ t.exp1, ih]
      ring0

/-! ## Finite-width `(L * n) × (L * n)` block-banded strip Hamiltonian `stripMatrix` -/

/-- The `(L * n) × (L * n)` finite-width strip Hamiltonian `H_L(z₂)` obtained by truncating
`H(·, z₂)` to `L` lattice sites `x ∈ {0, …, L - 1}` with Dirichlet boundary conditions. -/
@[expose] def stripMatrix {n : Nat} (H : Symbol n) (L : Nat) (z₂ : Canonical) :
    SquareMatrix Canonical (L * n) :=
  if hn : 0 < n then
    matrixOfFn fun i j =>
      let x := siteOf i
      let y := siteOf j
      hopBlock H z₂ ((y.val : Int) - (x.val : Int)) (bandOf hn i) (bandOf hn j)
  else
    zero

/-- Block entry lookup for `stripMatrix`. -/
theorem stripMatrix_apply {n : Nat} (H : Symbol n) (L : Nat) (z₂ : Canonical)
    (x y : Fin L) (a b : Fin n) :
    stripMatrix H L z₂ (blockIdx n x a) (blockIdx n y b) =
      hopBlock H z₂ ((y.val : Int) - (x.val : Int)) a b := by
  have hn : 0 < n := Nat.zero_lt_of_lt a.isLt
  unfold stripMatrix
  rw [dite_eq_left hn, matrixOfFn_apply, siteOf_blockIdx hn x a, siteOf_blockIdx hn y b,
    bandOf_blockIdx hn x a, bandOf_blockIdx hn y b]

/-- The finite-width strip Hamiltonian `stripMatrix H L z₂` is Hermitian for every `z₂ ∈ S¹_ℚ`
whenever `H` satisfies `HopSymmetry`. -/
theorem stripMatrix_isHermitian {n : Nat} {H : Symbol n} (hSym : HopSymmetry H)
    (L : Nat) {z₂ : Canonical} (hz₂ : normSq z₂ = 1) :
    IsHermitian (stripMatrix H L z₂) := by
  intro i j
  by_cases hn : 0 < n
  · unfold stripMatrix
    rw [dite_eq_left hn, matrixOfFn_apply, matrixOfFn_apply]
    dsimp only
    have hNeg : ((siteOf j).val : Int) - ((siteOf i).val : Int) =
        -(((siteOf i).val : Int) - ((siteOf j).val : Int)) := by omega0
    rw [hNeg, hSym _ z₂ hz₂, adjoint_apply]
  · unfold stripMatrix
    rw [dite_eq_right hn, matZero_apply, matZero_apply, Gaussian.Basic.conj_zero]

/-- Bandedness of `stripMatrix`: entries with `|y - x| > hoppingRange H` vanish identically. -/
theorem stripMatrix_banded {n : Nat} (H : Symbol n) (L : Nat) (z₂ : Canonical)
    (x y : Fin L) (a b : Fin n)
    (hFar : hoppingRange H < ((y.val : Int) - (x.val : Int)).natAbs) :
    stripMatrix H L z₂ (blockIdx n x a) (blockIdx n y b) = 0 := by
  rw [stripMatrix_apply, hopBlock_eq_zero_of_gt_range H z₂ hFar, matZero_apply]

/-! ## Exact half-plane block-Toeplitz operator and interior agreement -/

/-- Term-by-term half-plane block-Toeplitz action with exact Dirichlet boundary `ψ(k) = 0` (`k < 0`). -/
@[expose] def halfPlaneActionTerms {n : Nat} :
    List (Term n) → Canonical → (Nat → Data.Vector Canonical n) → Nat → Data.Vector Canonical n
  | [], _, _, _ => vecZero n
  | t :: rest, z₂, ψ, x =>
      let tail := halfPlaneActionTerms rest z₂ ψ x
      let idx : Int := (x : Int) + t.exp1
      if 0 ≤ idx then
        vecAdd (vecScale (unitPow z₂ t.exp2) (matrixVector t.coeff (ψ idx.toNat))) tail
      else
        tail

/-- Exact half-plane block-Toeplitz operator `T_{H(·, z₂)}` acting on sequences
`ψ : ℕ → Canonical^n` with exact Dirichlet boundary condition `ψ(k) = 0` for `k < 0`. -/
@[expose] def halfPlaneAction {n : Nat} (H : Symbol n) (z₂ : Canonical)
    (ψ : Nat → Data.Vector Canonical n) (x : Nat) : Data.Vector Canonical n :=
  halfPlaneActionTerms H.terms z₂ ψ x

/-- Right-boundary tail contribution dropped when truncating `halfPlaneAction` to width `L`:
collects only terms where `L ≤ x + t.exp1`. -/
@[expose] def rightTailActionTerms {n : Nat} (L : Nat) :
    List (Term n) → Canonical → (Nat → Data.Vector Canonical n) → Nat → Data.Vector Canonical n
  | [], _, _, _ => vecZero n
  | t :: rest, z₂, ψ, x =>
      let tail := rightTailActionTerms L rest z₂ ψ x
      let idx : Int := (x : Int) + t.exp1
      if (L : Int) ≤ idx then
        vecAdd (vecScale (unitPow z₂ t.exp2) (matrixVector t.coeff (ψ idx.toNat))) tail
      else
        tail

/-- Right-boundary discrepancy between the half-plane operator and the width-`L` strip truncation. -/
@[expose] def rightTailAction {n : Nat} (H : Symbol n) (L : Nat) (z₂ : Canonical)
    (ψ : Nat → Data.Vector Canonical n) (x : Nat) : Data.Vector Canonical n :=
  rightTailActionTerms L H.terms z₂ ψ x

/-- Helper: finite-strip matrix-vector product at site `x`, band `a` equals summing `hopBlockTerms`
over all strip sites `y : Fin L`. -/
private theorem strip_action_eq_hopSum {n : Nat} (H : Symbol n) (L : Nat) (z₂ : Canonical)
    (v : Data.Vector Canonical (L * n)) (x : Fin L) (a : Fin n) :
    matrixVector (stripMatrix H L z₂) v (blockIdx n x a) =
      sumFin fun y : Fin L =>
        matrixVector (hopBlock H z₂ ((y.val : Int) - (x.val : Int))) (siteSlice v y) a := by
  rw [matrixVector_apply, sumFin_mul_block L n]
  apply sumFin_congr
  intro y
  rw [matrixVector_apply]
  apply sumFin_congr
  intro b
  rw [stripMatrix_apply, siteSlice_apply]

private theorem halfPlaneActionTerms_cons {n : Nat} (t : Term n) (rest : List (Term n))
    (z₂ : Canonical) (ψ : Nat → Data.Vector Canonical n) (x : Nat) :
    halfPlaneActionTerms (t :: rest) z₂ ψ x =
      if 0 ≤ (x : Int) + t.exp1 then
        vecAdd (vecScale (unitPow z₂ t.exp2) (matrixVector t.coeff (ψ ((x : Int) + t.exp1).toNat)))
          (halfPlaneActionTerms rest z₂ ψ x)
      else
        halfPlaneActionTerms rest z₂ ψ x := rfl

private theorem rightTailActionTerms_cons {n : Nat} (L : Nat) (t : Term n) (rest : List (Term n))
    (z₂ : Canonical) (ψ : Nat → Data.Vector Canonical n) (x : Nat) :
    rightTailActionTerms L (t :: rest) z₂ ψ x =
      if (L : Int) ≤ (x : Int) + t.exp1 then
        vecAdd (vecScale (unitPow z₂ t.exp2) (matrixVector t.coeff (ψ ((x : Int) + t.exp1).toNat)))
          (rightTailActionTerms L rest z₂ ψ x)
      else
        rightTailActionTerms L rest z₂ ψ x := rfl

private theorem strip_term_sum_split {n : Nat} (L : Nat) (z₂ : Canonical)
    (ψ : Nat → Data.Vector Canonical n) (x : Fin L) (a : Fin n)
    (t : Term n) (rest : List (Term n)) :
    sumFin (fun y : Fin L =>
      matrixVector (hopBlockTerms (t :: rest) z₂ ((y.val : Int) - (x.val : Int))) (ψ y.val) a) =
    sumFin (fun y : Fin L =>
      if t.exp1 = (y.val : Int) - (x.val : Int) then
        unitPow z₂ t.exp2 * matrixVector t.coeff (ψ y.val) a
      else 0) +
    sumFin (fun y : Fin L =>
      matrixVector (hopBlockTerms rest z₂ ((y.val : Int) - (x.val : Int))) (ψ y.val) a) := by
  rw [← sumFin_add]
  apply sumFin_congr
  intro y
  rw [hopBlockTerms_cons]
  by_cases hEq : t.exp1 = (y.val : Int) - (x.val : Int)
  · rw [ite_eq_left hEq, ite_eq_left hEq, matrixVector_apply, matrixVector_apply,
      matrixVector_apply, ← sumFin_mul_left, ← sumFin_add]
    apply sumFin_congr
    intro b
    rw [matAdd_apply, scale_apply]; ring0
  · rw [ite_eq_right hEq, ite_eq_right hEq, zero_add]

private theorem strip_term_sum_zero {n : Nat} (L : Nat) (z₂ : Canonical)
    (ψ : Nat → Data.Vector Canonical n) (x : Fin L) (a : Fin n) (t : Term n)
    (hNone : ∀ y : Fin L, t.exp1 ≠ (y.val : Int) - (x.val : Int)) :
    sumFin (fun y : Fin L =>
      if t.exp1 = (y.val : Int) - (x.val : Int) then
        unitPow z₂ t.exp2 * matrixVector t.coeff (ψ y.val) a
      else 0) = 0 :=
  (sumFin_congr fun y => ite_eq_right (hNone y)).trans sumFin_zero

private theorem strip_term_sum_single {n : Nat} (L : Nat) (z₂ : Canonical)
    (ψ : Nat → Data.Vector Canonical n) (x : Fin L) (a : Fin n) (t : Term n)
    (y0 : Fin L) (hMatch : (x.val : Int) + t.exp1 = (y0.val : Int)) :
    sumFin (fun y : Fin L =>
      if t.exp1 = (y.val : Int) - (x.val : Int) then
        unitPow z₂ t.exp2 * matrixVector t.coeff (ψ y.val) a
      else 0) =
    unitPow z₂ t.exp2 * matrixVector t.coeff (ψ y0.val) a := by
  have hEqIte : sumFin (fun y : Fin L =>
      if t.exp1 = (y.val : Int) - (x.val : Int) then
        unitPow z₂ t.exp2 * matrixVector t.coeff (ψ y.val) a
      else 0) =
      sumFin (fun y : Fin L =>
        if y = y0 then unitPow z₂ t.exp2 * matrixVector t.coeff (ψ y.val) a else 0) := by
    apply sumFin_congr
    intro y
    by_cases hy : y = y0
    · cases hy
      have hCond : t.exp1 = (y0.val : Int) - (x.val : Int) := by omega0
      rw [ite_eq_left hCond, ite_eq_left rfl]
    · have hCond : t.exp1 ≠ (y.val : Int) - (x.val : Int) := by
        intro hEq
        apply hy
        apply Fin.ext
        omega0
      rw [ite_eq_right hCond, ite_eq_right hy]
  exact hEqIte.trans (sumFin_ite_eq y0 (fun y : Fin L =>
    unitPow z₂ t.exp2 * matrixVector t.coeff (ψ y.val) a))

private theorem int_cases_nonneg_or_neg (k : Int) :
    (∃ m : Nat, k = Int.ofNat m) ∨ (∃ m : Nat, k = Int.negSucc m) := by
  cases k with
  | ofNat m => exact Or.inl ⟨m, rfl⟩
  | negSucc m => exact Or.inr ⟨m, rfl⟩

/-- Exact finite-strip vs half-plane decomposition for any term list:
`halfPlaneActionTerms terms z₂ ψ x = stripAction + rightTailActionTerms L terms z₂ ψ x`
at every site `x : Fin L`! -/
private theorem halfPlaneTerms_eq_strip_add_tail {n : Nat} (L : Nat) (z₂ : Canonical)
    (ψ : Nat → Data.Vector Canonical n) (x : Fin L) (a : Fin n) (terms : List (Term n)) :
    halfPlaneActionTerms terms z₂ ψ x.val a =
      sumFin (fun y : Fin L =>
        matrixVector (hopBlockTerms terms z₂ ((y.val : Int) - (x.val : Int))) (ψ y.val) a) +
      rightTailActionTerms L terms z₂ ψ x.val a := by
  induction terms with
  | nil =>
      change vecZero n a =
        sumFin (fun y : Fin L => matrixVector (zero : SquareMatrix Canonical n) (ψ y.val) a) +
          vecZero n a
      rw [vecZero_apply, add_zero]
      have h0 : sumFin (fun y : Fin L => matrixVector (zero : SquareMatrix Canonical n) (ψ y.val) a) =
          sumFin (fun _ : Fin L => (0 : Canonical)) := by
        apply sumFin_congr
        intro y
        rw [matrixVector_apply]
        exact (sumFin_congr fun b => by rw [matZero_apply]; ring0).trans sumFin_zero
      rw [h0, sumFin_zero]
  | cons t rest ih =>
      rw [strip_term_sum_split L z₂ ψ x a t rest, halfPlaneActionTerms_cons,
        rightTailActionTerms_cons]
      rcases int_cases_nonneg_or_neg ((x.val : Int) + t.exp1) with ⟨m, hIdx⟩ | ⟨m, hIdx⟩
      · have hIdx' : (x.val : Int) + t.exp1 = (m : Int) := hIdx
        rw [hIdx]
        have hNonneg : (0 : Int) ≤ Int.ofNat m := Int.NonNeg.mk m
        rw [ite_eq_left hNonneg, vecAdd_apply, vecScale_apply]
        by_cases hGeL : (L : Int) ≤ Int.ofNat m
        · have hGeL' : (L : Int) ≤ (m : Int) := hGeL
          rw [ite_eq_left hGeL, vecAdd_apply, vecScale_apply,
            strip_term_sum_zero L z₂ ψ x a t (fun y => by
              have hylt : (y.val : Int) < (L : Int) := by omega0
              omega0), zero_add, ih]
          exact add_left_comm _ _ _
        · have hNotGeL' : ¬ ((L : Int) ≤ (m : Int)) := hGeL
          rw [ite_eq_right hGeL]
          have hyLt : m < L := by omega0
          let y0 : Fin L := ⟨m, hyLt⟩
          have hOneY := strip_term_sum_single L z₂ ψ x a t y0 hIdx'
          change unitPow z₂ t.exp2 * matrixVector t.coeff (ψ m) a +
              halfPlaneActionTerms rest z₂ ψ x.val a = _
          rw [hOneY, ih]
          exact (add_assoc _ _ _).symm
      · rw [hIdx]
        have hNotNonneg : ¬ (0 ≤ Int.negSucc m) := by omega0
        have hNotGeL : ¬ ((L : Int) ≤ Int.negSucc m) := by omega0
        rw [ite_eq_right hNotNonneg, ite_eq_right hNotGeL,
          strip_term_sum_zero L z₂ ψ x a t (fun y => by omega0), zero_add, ih]

/-- For every site `x : Fin L` with `x.val + hoppingRange H < L`, the right-boundary tail vanishes
identically. -/
theorem rightTailAction_eq_zero_of_interior {n : Nat} (H : Symbol n) (L : Nat) (z₂ : Canonical)
    (ψ : Nat → Data.Vector Canonical n) {x : Nat} (hInt : x + hoppingRange H < L) :
    rightTailAction H L z₂ ψ x = vecZero n := by
  have aux : ∀ (terms : List (Term n)), x + termsHoppingRange terms < L →
      rightTailActionTerms L terms z₂ ψ x = vecZero n := by
    intro terms hlt
    induction terms with
    | nil => rfl
    | cons t rest ih =>
        unfold termsHoppingRange at hlt
        have h1 : x + t.exp1.natAbs < L :=
          Nat.lt_of_le_of_lt (Nat.add_le_add_left (le_natMax_left _ _) x) hlt
        have h2 : x + termsHoppingRange rest < L :=
          Nat.lt_of_le_of_lt (Nat.add_le_add_left (le_natMax_right _ _) x) hlt
        have hNotGe : ¬ ((L : Int) ≤ (x : Int) + t.exp1) := by
          cases hE : t.exp1 with
          | ofNat m =>
              rw [hE] at h1
              change x + m < L at h1
              change ¬ ((L : Int) ≤ (x : Int) + (m : Int))
              omega0
          | negSucc m =>
              omega0
        rw [rightTailActionTerms_cons, ite_eq_right hNotGe]
        exact ih h2
  exact aux H.terms hInt

/-- **Exact strip/half-plane decomposition:** at every site `x : Fin L`, the half-plane action
on `ψ` splits into the finite-strip action on `truncateStrip L ψ` plus the right-boundary tail. -/
theorem halfPlaneAction_eq_strip_add_tail {n : Nat} (H : Symbol n) (L : Nat) (z₂ : Canonical)
    (ψ : Nat → Data.Vector Canonical n) (x : Fin L) :
    halfPlaneAction H z₂ ψ x.val =
      vecAdd (siteSlice (matrixVector (stripMatrix H L z₂) (truncateStrip L ψ)) x)
        (rightTailAction H L z₂ ψ x.val) := by
  apply vector_ext
  intro a
  rw [vecAdd_apply, siteSlice_apply, strip_action_eq_hopSum]
  have hCongr : sumFin (fun y : Fin L =>
      matrixVector (hopBlock H z₂ ((y.val : Int) - (x.val : Int)))
        (siteSlice (truncateStrip L ψ) y) a) =
      sumFin (fun y : Fin L =>
        matrixVector (hopBlock H z₂ ((y.val : Int) - (x.val : Int))) (ψ y.val) a) :=
    sumFin_congr fun y => by rw [siteSlice_truncateStrip]
  rw [hCongr]
  exact halfPlaneTerms_eq_strip_add_tail L z₂ ψ x a H.terms

/-- **Exact interior and left-boundary agreement (`strip_matches_halfPlane_interior`):**
for every lattice site `0 ≤ x < L - hoppingRange H`, the finite-strip Hamiltonian
`stripMatrix H L z₂` acting on `truncateStrip L ψ` agrees **identically** with the exact
half-plane block-Toeplitz operator `halfPlaneAction H z₂ ψ x`. -/
theorem strip_matches_halfPlane_interior {n : Nat} (H : Symbol n) (L : Nat) (z₂ : Canonical)
    (ψ : Nat → Data.Vector Canonical n) (x : Fin L) (hInt : x.val + hoppingRange H < L) :
    siteSlice (matrixVector (stripMatrix H L z₂) (truncateStrip L ψ)) x =
      halfPlaneAction H z₂ ψ x.val := by
  rw [halfPlaneAction_eq_strip_add_tail H L z₂ ψ x,
    rightTailAction_eq_zero_of_interior H L z₂ ψ hInt, vecAdd_zero]

/-- **Extension agreement:** extending any finite strip vector `v` by zero gives exact agreement
`siteSlice (stripMatrix H L z₂ * v) x = halfPlaneAction H z₂ (extendZero v) x` on all sites
`0 ≤ x < L - hoppingRange H`. -/
theorem strip_matches_halfPlane_extendZero {n : Nat} (H : Symbol n) (L : Nat) (z₂ : Canonical)
    (v : Data.Vector Canonical (L * n)) (x : Fin L) (hInt : x.val + hoppingRange H < L) :
    siteSlice (matrixVector (stripMatrix H L z₂) v) x =
      halfPlaneAction H z₂ (extendZero v) x.val := by
  have hTrunc : truncateStrip L (extendZero v) = v := by
    apply vector_ext
    intro i
    by_cases hn : 0 < n
    · have hi := (blockIdx_site_band hn i).symm
      rw [hi, truncateStrip_blockIdx, extendZero_lt v (siteOf i).isLt, siteSlice_apply]
    · have h0 : n = 0 := by omega0
      have hlt : i.val < L * 0 := h0 ▸ i.isLt
      rw [Nat.mul_zero] at hlt
      exact False.elim (Nat.not_lt_zero _ hlt)
  have h := strip_matches_halfPlane_interior H L z₂ (extendZero v) x hInt
  rwa [hTrunc] at h

end

end Purelib.Topology.Chern.BulkBoundary.StripModel
