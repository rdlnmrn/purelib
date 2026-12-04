module

public import Purelib.LinearAlgebra.Matrix.Integral.Hermitian
public import Purelib.Topology.Knot.Invariants.Signature
import Purelib.Data.Int.Arithmetic
import Purelib.Data.List.Map
import Purelib.Data.Nat.Division
import Purelib.Tactic.QuotientFreeOmega

/-!
# Purely rational Tristram–Levine signature and nullity over `S¹(ℚ)`

Parameterizes the unit circle rationally via `ω(a/b) = ((b² - a²) + 2ab·i) / (a² + b²)` and
clears the positive denominator `a² + b²` to express the Hermitian Tristram–Levine form
`(1 - ω) V + (1 - ω̄) Vᵀ` as the fraction-free `2k × 2k` symmetric integer block matrix
`M_V(a, b) = [[2a² (V + Vᵀ), -2ab (Vᵀ - V)], [2ab (Vᵀ - V), 2a² (V + Vᵀ)]]`.
Proves evenness of the block Sylvester inertia, exact agreement with Murasugi–Trotter at
`(a, b) = (1, 0)`, conjugation symmetry, projective scaling invariance, exact mirror
antisymmetry via an explicit integer Gaussian diagonal congruence, the Murasugi–Tristram genus
bound at every rational parameter `[a : b]`, and vanishing on the unknot.
-/

namespace Purelib.Topology.Knot.Invariants.TristramLevine

open Purelib.Data.Int
open Purelib.LinearAlgebra.Matrix.Integral.Hermitian
open Purelib.LinearAlgebra.Matrix.Integral.Kernel
open Purelib.LinearAlgebra.Matrix.Integral.Sylvester
open Purelib.Topology.Knot.Braid
open Purelib.Topology.Knot.Invariants.Signature
open Purelib.Topology.Knot.Surface.Seifert

public section

/-! ## Skew Seifert matrix and rational Tristram–Levine block matrix -/

/-- Skew-symmetric integer Seifert matrix `Vᵀ - V` of a braid closure `c : Closure`. -/
@[expose] def seifertSkewMatrix (c : Closure) : IntMat (seifertCycles c).length :=
  let cs := seifertCycles c
  IntMat.ofFn (fun i j => skewSeifertEntry (cs[i.val]'i.isLt) (cs[j.val]'j.isLt))

/-- `seifertSkewMatrix c` is always skew-symmetric. -/
theorem isSkewSymmetric_seifertSkewMatrix (c : Closure) :
    IsSkewSymmetric (seifertSkewMatrix c) := fun i j => by
  unfold seifertSkewMatrix
  rw [IntMat.get_ofFn, IntMat.get_ofFn]
  exact skewSeifertEntry_skew _ _

/-- Fraction-free `2k × 2k` symmetric integer real-block matrix
`M_V(a, b) = [[2a² (V + Vᵀ), -2ab (Vᵀ - V)], [2ab (Vᵀ - V), 2a² (V + Vᵀ)]]` representing the
Hermitian Tristram–Levine form at the rational circle point `u = a / b`
(`ω(u) = ((b² - a²) + 2ab·i) / (a² + b²)`). -/
@[expose] def tristramLevineBlockMatrix (a b : Int) (c : Closure) :
    IntMat ((seifertCycles c).length + (seifertCycles c).length) :=
  hermitianBlock ((symSeifertMatrix c).scale (2 * a * a))
    ((seifertSkewMatrix c).scale (2 * a * b))

/-- `tristramLevineBlockMatrix a b c` is always symmetric. -/
theorem isSymmetric_tristramLevineBlockMatrix (a b : Int) (c : Closure) :
    IsSymmetric (tristramLevineBlockMatrix a b c) :=
  isSymmetric_hermitianBlock
    (isSymmetric_scale (2 * a * a) (isSymmetric_symSeifertMatrix c))
    (isSkewSymmetric_scale (2 * a * b) (isSkewSymmetric_seifertSkewMatrix c))

/-- Exact Tristram–Levine Hermitian inertia `(pos, neg, nullity)` at the rational circle point
`[a : b]`, obtained by halving the even Sylvester inertia of `tristramLevineBlockMatrix a b c`. -/
@[expose] def tristramLevineInertia (a b : Int) (c : Closure) : Inertia :=
  let I := sylvesterInertia (tristramLevineBlockMatrix a b c)
  ⟨I.pos / 2, I.neg / 2, I.nullity / 2⟩

/-- Rational Tristram–Levine signature `σ_c(a, b) ∈ ℤ` at the rational circle point
`ω(a/b) = ((b² - a²) + 2ab·i) / (a² + b²)`. At `(a, b) = (1, 0)` (`ω = -1`), this recovers the
classical Murasugi–Trotter knot signature `knotSignature c`. -/
@[expose] def tristramLevineSignature (a b : Int) (c : Closure) : Int :=
  let I := tristramLevineInertia a b c
  (I.pos : Int) - (I.neg : Int)

/-- Rational Tristram–Levine nullity `η_c(a, b) ∈ ℕ` at the rational circle point `[a : b]`. -/
@[expose] def tristramLevineNullity (a b : Int) (c : Closure) : Nat :=
  (tristramLevineInertia a b c).nullity

/-! ## Even inertia, recovery of Murasugi–Trotter, conjugation symmetry, and scaling -/

/-- All three Sylvester inertia components `(pos, neg, nullity)` of
`tristramLevineBlockMatrix a b c` are even, so `matrixSignature = 2 · tristramLevineSignature`
and `matrixNullity = 2 · tristramLevineNullity`. -/
theorem tristramLevine_even_inertia (a b : Int) (c : Closure) :
    let I := sylvesterInertia (tristramLevineBlockMatrix a b c)
    I.pos % 2 = 0 ∧ I.neg % 2 = 0 ∧ I.nullity % 2 = 0 :=
  sylvesterInertia_hermitianBlock_even _ _
    (isSymmetric_scale (2 * a * a) (isSymmetric_symSeifertMatrix c))
    (isSkewSymmetric_scale (2 * a * b) (isSkewSymmetric_seifertSkewMatrix c))

/-- Exact doubling relation between the block-matrix signature and `tristramLevineSignature`. -/
theorem matrixSignature_tristramLevineBlockMatrix (a b : Int) (c : Closure) :
    matrixSignature (tristramLevineBlockMatrix a b c) = 2 * tristramLevineSignature a b c := by
  have ⟨hp, hn, _⟩ := tristramLevine_even_inertia a b c
  unfold matrixSignature tristramLevineSignature tristramLevineInertia
  dsimp only
  omega0

/-- Exact doubling relation between the block-matrix nullity and `tristramLevineNullity`. -/
theorem matrixNullity_tristramLevineBlockMatrix (a b : Int) (c : Closure) :
    matrixNullity (tristramLevineBlockMatrix a b c) = 2 * tristramLevineNullity a b c := by
  have ⟨_, _, hz⟩ := tristramLevine_even_inertia a b c
  unfold matrixNullity tristramLevineNullity tristramLevineInertia
  dsimp only
  omega0

/-- At `(a, b) = (1, 0)` (`ω = -1`), `tristramLevineInertia 1 0 c` equals `knotInertia c`. -/
theorem tristramLevineInertia_at_negOne (c : Closure) :
    tristramLevineInertia 1 0 c = knotInertia c := by
  unfold tristramLevineInertia tristramLevineBlockMatrix knotInertia
  have hSkew0 : (seifertSkewMatrix c).scale (2 * 1 * 0) = IntMat.zero (seifertCycles c).length :=
    IntMat.ext (fun i j => by rw [IntMat.get_scale, IntMat.get_zero]; exact Arithmetic.zero_mul _)
  rw [hSkew0, sylvesterInertia_hermitianBlock_zero_skew _
        (isSymmetric_scale (2 * 1 * 1) (isSymmetric_symSeifertMatrix c)),
      sylvesterInertia_scale_pos (2 * 1 * 1) (by decide) _ (isSymmetric_symSeifertMatrix c)]
  dsimp only
  have hp : 2 * (sylvesterInertia (symSeifertMatrix c)).pos / 2 =
      (sylvesterInertia (symSeifertMatrix c)).pos := by omega0
  have hn : 2 * (sylvesterInertia (symSeifertMatrix c)).neg / 2 =
      (sylvesterInertia (symSeifertMatrix c)).neg := by omega0
  have hz : 2 * (sylvesterInertia (symSeifertMatrix c)).nullity / 2 =
      (sylvesterInertia (symSeifertMatrix c)).nullity := by omega0
  rw [hp, hn, hz]

/-- At `(a, b) = (1, 0)` (`ω = -1`), `tristramLevineSignature` and `tristramLevineNullity`
recover Murasugi–Trotter `knotSignature` and `knotNullity`. -/
theorem tristramLevine_at_negOne (c : Closure) :
    tristramLevineSignature 1 0 c = knotSignature c ∧
    tristramLevineNullity 1 0 c = knotNullity c := by
  unfold tristramLevineSignature tristramLevineNullity knotSignature knotNullity
  rw [tristramLevineInertia_at_negOne c]
  exact ⟨rfl, rfl⟩

/-- Conjugation symmetry in `b`: `tristramLevineInertia a (-b) c = tristramLevineInertia a b c`. -/
theorem tristramLevineInertia_neg_right (a b : Int) (c : Closure) :
    tristramLevineInertia a (-b) c = tristramLevineInertia a b c := by
  unfold tristramLevineInertia tristramLevineBlockMatrix
  have hNeg : (seifertSkewMatrix c).scale (2 * a * (-b)) =
      ((seifertSkewMatrix c).scale (2 * a * b)).neg :=
    IntMat.ext (fun i j => by
      rw [IntMat.get_scale, IntMat.get_neg, IntMat.get_scale,
          Arithmetic.mul_neg (2 * a) b, Arithmetic.neg_mul])
  rw [hNeg, sylvesterInertia_hermitianBlock_conj _ _
        (isSymmetric_scale (2 * a * a) (isSymmetric_symSeifertMatrix c))
        (isSkewSymmetric_scale (2 * a * b) (isSkewSymmetric_seifertSkewMatrix c))]

/-- Conjugation symmetry in `b` for signature and nullity (`σ(a, -b) = σ(a, b)` and
`η(a, -b) = η(a, b)`). -/
theorem tristramLevine_neg_right (a b : Int) (c : Closure) :
    tristramLevineSignature a (-b) c = tristramLevineSignature a b c ∧
    tristramLevineNullity a (-b) c = tristramLevineNullity a b c := by
  unfold tristramLevineSignature tristramLevineNullity
  rw [tristramLevineInertia_neg_right a b c]
  exact ⟨rfl, rfl⟩

/-- Conjugation symmetry in `a`: `tristramLevineInertia (-a) b c = tristramLevineInertia a b c`
(reflecting `ω(-u) = ω̄(u)`). -/
theorem tristramLevineInertia_conj_symm (a b : Int) (c : Closure) :
    tristramLevineInertia (-a) b c = tristramLevineInertia a b c := by
  have hEq : tristramLevineBlockMatrix (-a) b c = tristramLevineBlockMatrix a (-b) c := by
    unfold tristramLevineBlockMatrix
    have hS : 2 * (-a) * (-a) = 2 * a * a := by
      rw [Arithmetic.mul_neg 2 a, Arithmetic.neg_mul_neg]
    have hK : 2 * (-a) * b = 2 * a * (-b) := by
      rw [Arithmetic.mul_neg 2 a, Arithmetic.neg_mul, Arithmetic.mul_neg (2 * a) b]
    rw [hS, hK]
  unfold tristramLevineInertia
  rw [hEq]
  exact tristramLevineInertia_neg_right a b c

/-- Conjugation symmetry for signature and nullity (`σ(-a, b) = σ(a, b)` and `η(-a, b) = η(a, b)`). -/
theorem tristramLevine_conj_symm (a b : Int) (c : Closure) :
    tristramLevineSignature (-a) b c = tristramLevineSignature a b c ∧
    tristramLevineNullity (-a) b c = tristramLevineNullity a b c := by
  unfold tristramLevineSignature tristramLevineNullity
  rw [tristramLevineInertia_conj_symm a b c]
  exact ⟨rfl, rfl⟩

/-- Projective scaling invariance: for every nonzero integer `k ≠ 0`,
`tristramLevineInertia (k * a) (k * b) c = tristramLevineInertia a b c`. -/
theorem tristramLevineInertia_scale_inv {k : Int} (hk : k ≠ 0) (a b : Int) (c : Closure) :
    tristramLevineInertia (k * a) (k * b) c = tristramLevineInertia a b c := by
  have hS : 2 * (k * a) * (k * a) = (k * k) * (2 * a * a) := by
    rw [Arithmetic.mul_assoc 2 (k * a) (k * a), Arithmetic.mul_assoc k a (k * a),
        ← Arithmetic.mul_assoc a k a, Arithmetic.mul_comm a k, Arithmetic.mul_assoc k a a,
        ← Arithmetic.mul_assoc k k (a * a), Arithmetic.mul_comm 2 (k * k * (a * a)),
        Arithmetic.mul_assoc (k * k) (a * a) 2, Arithmetic.mul_comm (a * a) 2,
        ← Arithmetic.mul_assoc 2 a a]
  have hK : 2 * (k * a) * (k * b) = (k * k) * (2 * a * b) := by
    rw [Arithmetic.mul_assoc 2 (k * a) (k * b), Arithmetic.mul_assoc k a (k * b),
        ← Arithmetic.mul_assoc a k b, Arithmetic.mul_comm a k, Arithmetic.mul_assoc k a b,
        ← Arithmetic.mul_assoc k k (a * b), Arithmetic.mul_comm 2 (k * k * (a * b)),
        Arithmetic.mul_assoc (k * k) (a * b) 2, Arithmetic.mul_comm (a * b) 2,
        ← Arithmetic.mul_assoc 2 a b]
  have hMatS : (symSeifertMatrix c).scale (2 * (k * a) * (k * a)) =
      ((symSeifertMatrix c).scale (2 * a * a)).scale (k * k) :=
    IntMat.ext (fun i j => by rw [IntMat.get_scale, IntMat.get_scale, IntMat.get_scale, hS, Arithmetic.mul_assoc])
  have hMatK : (seifertSkewMatrix c).scale (2 * (k * a) * (k * b)) =
      ((seifertSkewMatrix c).scale (2 * a * b)).scale (k * k) :=
    IntMat.ext (fun i j => by rw [IntMat.get_scale, IntMat.get_scale, IntMat.get_scale, hK, Arithmetic.mul_assoc])
  have hEq : tristramLevineBlockMatrix (k * a) (k * b) c =
      (tristramLevineBlockMatrix a b c).scale (k * k) := by
    unfold tristramLevineBlockMatrix
    rw [hMatS, hMatK, hermitianBlock_scale]
  unfold tristramLevineInertia
  rw [hEq, sylvesterInertia_scale_pos (k * k) (int_sq_pos hk) _
        (isSymmetric_tristramLevineBlockMatrix a b c)]

/-- Projective scaling invariance for signature and nullity (`k ≠ 0`). -/
theorem tristramLevine_scale_inv {k : Int} (hk : k ≠ 0) (a b : Int) (c : Closure) :
    tristramLevineSignature (k * a) (k * b) c = tristramLevineSignature a b c ∧
    tristramLevineNullity (k * a) (k * b) c = tristramLevineNullity a b c := by
  unfold tristramLevineSignature tristramLevineNullity
  rw [tristramLevineInertia_scale_inv hk a b c]
  exact ⟨rfl, rfl⟩

/-- At any `(a, 0)` with `a ≠ 0` (`ω = -1`), `tristramLevineInertia a 0 c` equals `knotInertia c`. -/
theorem tristramLevineInertia_at_negOne_gen {a : Int} (ha : a ≠ 0) (c : Closure) :
    tristramLevineInertia a 0 c = knotInertia c := by
  have h1 : a * 1 = a := Arithmetic.mul_one a
  have h0 : a * 0 = 0 := Int.mul_zero a
  rw [← h1, ← h0, tristramLevineInertia_scale_inv ha 1 0 c, tristramLevineInertia_at_negOne c]

/-- At any `(a, 0)` with `a ≠ 0` (`ω = -1`), `tristramLevineSignature` and `tristramLevineNullity`
recover `knotSignature` and `knotNullity`. -/
theorem tristramLevine_at_negOne_gen {a : Int} (ha : a ≠ 0) (c : Closure) :
    tristramLevineSignature a 0 c = knotSignature c ∧
    tristramLevineNullity a 0 c = knotNullity c := by
  unfold tristramLevineSignature tristramLevineNullity knotSignature knotNullity
  rw [tristramLevineInertia_at_negOne_gen ha c]
  exact ⟨rfl, rfl⟩

/-- At `a = 0` (`ω = 1`), the Tristram–Levine form vanishes identically, giving inertia
`(0, 0, seifertBetti1 c)`. -/
theorem tristramLevineInertia_at_one (b : Int) (c : Closure) :
    tristramLevineInertia 0 b c = ⟨0, 0, seifertBetti1 c⟩ := by
  have hZero : tristramLevineBlockMatrix 0 b c =
      IntMat.zero ((seifertCycles c).length + (seifertCycles c).length) := by
    refine IntMat.ext (fun i j => ?_)
    unfold tristramLevineBlockMatrix hermitianBlock
    rw [IntMat.get_ofFn, IntMat.get_zero]
    cases Nat.decLt i.val (seifertCycles c).length with
    | isTrue hi =>
        cases Nat.decLt j.val (seifertCycles c).length with
        | isTrue hj =>
            rw [dite_eq_left hi, dite_eq_left hj, IntMat.get_scale]; exact Arithmetic.zero_mul _
        | isFalse hj =>
            rw [dite_eq_left hi, dite_eq_right hj, IntMat.get_scale]
            have h0 : 2 * (0 : Int) * b = 0 := Arithmetic.zero_mul b
            rw [h0, Arithmetic.zero_mul]; rfl
    | isFalse hi =>
        cases Nat.decLt j.val (seifertCycles c).length with
        | isTrue hj =>
            rw [dite_eq_right hi, dite_eq_left hj, IntMat.get_scale]
            have h0 : 2 * (0 : Int) * b = 0 := Arithmetic.zero_mul b
            rw [h0, Arithmetic.zero_mul]
        | isFalse hj =>
            rw [dite_eq_right hi, dite_eq_right hj, IntMat.get_scale]; exact Arithmetic.zero_mul _
  unfold tristramLevineInertia seifertBetti1
  rw [hZero, sylvesterInertia_zero]
  dsimp only
  have hHalf : ((seifertCycles c).length + (seifertCycles c).length) / 2 =
      (seifertCycles c).length := by omega0
  rw [hHalf]

/-- At `a = 0` (`ω = 1`), `tristramLevineSignature 0 b c = 0` and
`tristramLevineNullity 0 b c = seifertBetti1 c`. -/
theorem tristramLevine_at_one (b : Int) (c : Closure) :
    tristramLevineSignature 0 b c = 0 ∧ tristramLevineNullity 0 b c = seifertBetti1 c := by
  unfold tristramLevineSignature tristramLevineNullity
  rw [tristramLevineInertia_at_one b c]
  exact ⟨rfl, rfl⟩

/-- **Full `ℙ¹(ℚ)` projective well-definedness**: any two nonzero integer pairs `(a₁, b₁)` and
`(a₂, b₂)` defining the same projective point `[a₁ : b₁] = [a₂ : b₂]` (`a₁ * b₂ = a₂ * b₁`)
yield identical Tristram–Levine inertia. -/
theorem tristramLevineInertia_projective {a₁ b₁ a₂ b₂ : Int}
    (hProp : a₁ * b₂ = a₂ * b₁) (hNz1 : a₁ ≠ 0 ∨ b₁ ≠ 0) (hNz2 : a₂ ≠ 0 ∨ b₂ ≠ 0)
    (c : Closure) :
    tristramLevineInertia a₁ b₁ c = tristramLevineInertia a₂ b₂ c := by
  cases decEq a₁ 0 with
  | isTrue ha1 =>
      have hb1 : b₁ ≠ 0 := by rcases hNz1 with h | h; exact False.elim (h ha1); exact h
      rw [ha1, Arithmetic.zero_mul] at hProp
      have ha2 : a₂ = 0 := by
        cases decEq a₂ 0 with
        | isTrue h => exact h
        | isFalse hNe => exact False.elim (Arithmetic.mul_ne_zero hNe hb1 hProp.symm)
      rw [ha1, ha2, tristramLevineInertia_at_one, tristramLevineInertia_at_one]
  | isFalse ha1 =>
      cases decEq a₂ 0 with
      | isTrue ha2 =>
          have hb2 : b₂ ≠ 0 := by rcases hNz2 with h | h; exact False.elim (h ha2); exact h
          rw [ha2, Arithmetic.zero_mul] at hProp
          exact False.elim (Arithmetic.mul_ne_zero ha1 hb2 hProp)
      | isFalse ha2 =>
          have h1 := tristramLevineInertia_scale_inv ha2 a₁ b₁ c
          have h2 := tristramLevineInertia_scale_inv ha1 a₂ b₂ c
          rw [← h1, ← h2, Arithmetic.mul_comm a₂ a₁, ← hProp]

/-- **Full `ℙ¹(ℚ)` projective well-definedness** for signature and nullity. -/
theorem tristramLevine_projective {a₁ b₁ a₂ b₂ : Int}
    (hProp : a₁ * b₂ = a₂ * b₁) (hNz1 : a₁ ≠ 0 ∨ b₁ ≠ 0) (hNz2 : a₂ ≠ 0 ∨ b₂ ≠ 0)
    (c : Closure) :
    tristramLevineSignature a₁ b₁ c = tristramLevineSignature a₂ b₂ c ∧
    tristramLevineNullity a₁ b₁ c = tristramLevineNullity a₂ b₂ c := by
  unfold tristramLevineSignature tristramLevineNullity
  rw [tristramLevineInertia_projective hProp hNz1 hNz2 c]
  exact ⟨rfl, rfl⟩

/-! ## Unlink vanishing, inertia sum, parity, and Murasugi–Tristram genus bound -/

private theorem collectCyclesAux_nil {n : Nat} :
    ∀ k : Nat, collectCyclesAux ([] : Word n) k = []
  | 0 => rfl
  | k + 1 => by
      change collectCyclesAux ([] : Word n) k ++ consecutiveCycles k (gapBands ([] : Word n) k) = []
      rw [collectCyclesAux_nil k]
      rfl

/-- Every `n`-component trivial unlink `⟨n, []⟩` has zero Tristram–Levine inertia `(0, 0, 0)` at
every rational circle parameter `(a, b)`. -/
theorem tristramLevineInertia_trivial_unlink (a b : Int) (n : Nat) :
    tristramLevineInertia a b ⟨n, []⟩ = ⟨0, 0, 0⟩ := by
  have hLen : (seifertCycles ⟨n, []⟩).length = 0 := by
    unfold seifertCycles
    rw [collectCyclesAux_nil]
    rfl
  have hSum := sylvesterInertia_sum (tristramLevineBlockMatrix a b ⟨n, []⟩)
  have hSum0 : (sylvesterInertia (tristramLevineBlockMatrix a b ⟨n, []⟩)).pos +
      (sylvesterInertia (tristramLevineBlockMatrix a b ⟨n, []⟩)).neg +
      (sylvesterInertia (tristramLevineBlockMatrix a b ⟨n, []⟩)).nullity = 0 :=
    hSum.trans (by rw [hLen])
  unfold tristramLevineInertia
  dsimp only
  have hp : (sylvesterInertia (tristramLevineBlockMatrix a b ⟨n, []⟩)).pos = 0 := by omega0
  have hn : (sylvesterInertia (tristramLevineBlockMatrix a b ⟨n, []⟩)).neg = 0 := by omega0
  have hz : (sylvesterInertia (tristramLevineBlockMatrix a b ⟨n, []⟩)).nullity = 0 := by omega0
  rw [hp, hn, hz]

/-- Every `n`-component trivial unlink `⟨n, []⟩` has identically zero Tristram–Levine signature and
nullity at every rational circle parameter `(a, b)`. -/
theorem tristramLevine_trivial_unlink (a b : Int) (n : Nat) :
    tristramLevineSignature a b ⟨n, []⟩ = 0 ∧ tristramLevineNullity a b ⟨n, []⟩ = 0 := by
  unfold tristramLevineSignature tristramLevineNullity
  rw [tristramLevineInertia_trivial_unlink a b n]
  exact ⟨rfl, rfl⟩

/-- The unknot `⟨1, []⟩` has identically zero Tristram–Levine signature and nullity at every
rational circle parameter `(a, b)`. -/
theorem tristramLevine_unknot (a b : Int) :
    tristramLevineSignature a b ⟨1, []⟩ = 0 ∧ tristramLevineNullity a b ⟨1, []⟩ = 0 :=
  tristramLevine_trivial_unlink a b 1

/-- Exact inertia sum law: `pos + neg + nullity = seifertBetti1 c`. -/
theorem tristramLevineInertia_sum (a b : Int) (c : Closure) :
    let I := tristramLevineInertia a b c
    I.pos + I.neg + I.nullity = seifertBetti1 c := by
  have hSum := sylvesterInertia_sum (tristramLevineBlockMatrix a b c)
  have ⟨hp, hn, hz⟩ := tristramLevine_even_inertia a b c
  unfold tristramLevineInertia seifertBetti1
  dsimp only
  omega0

private theorem nat_sub_natAbs_mod2 (p q : Nat) :
    ((p : Int) - (q : Int)).natAbs % 2 = (p + q) % 2 := by
  have hMod : ∀ a b : Nat, b ≤ a → (a - b) % 2 = (a + b) % 2 := fun a b h => by omega0
  cases Nat.decLe q p with
  | isTrue hLe =>
      have hSub : (p : Int) - (q : Int) = ((p - q : Nat) : Int) := by
        have hAdd : (p - q) + q = p := Nat.sub_add_cancel hLe
        have hC : ((p - q : Nat) : Int) + (q : Int) = (p : Int) := congrArg Int.ofNat hAdd
        omega0
      rw [hSub]
      exact hMod p q hLe
  | isFalse hGt =>
      have hLe : p ≤ q := Nat.le_of_not_le hGt
      have hSub : (p : Int) - (q : Int) = -((q - p : Nat) : Int) := by
        have hAdd : (q - p) + p = q := Nat.sub_add_cancel hLe
        have hC : ((q - p : Nat) : Int) + (p : Int) = (q : Int) := congrArg Int.ofNat hAdd
        omega0
      rw [hSub, Int.natAbs_neg, Nat.add_comm p q]
      exact hMod q p hLe

/-- Exact parity law: `|σ_c(a, b)| ≡ b₁(S(c)) - η_c(a, b) [mod 2]`. -/
theorem tristramLevineSignature_parity (a b : Int) (c : Closure) :
    (tristramLevineSignature a b c).natAbs % 2 =
      (seifertBetti1 c - tristramLevineNullity a b c) % 2 := by
  have hSum := tristramLevineInertia_sum a b c
  unfold tristramLevineSignature tristramLevineNullity
  dsimp only at hSum ⊢
  let pos := (tristramLevineInertia a b c).pos
  let neg := (tristramLevineInertia a b c).neg
  have hAdd : seifertBetti1 c - (tristramLevineInertia a b c).nullity = pos + neg := by
    have hSub : ∀ a b c : Nat, a + b = c → c - b = a := fun a b c h => by omega0
    exact hSub (pos + neg) (tristramLevineInertia a b c).nullity (seifertBetti1 c) hSum
  rw [hAdd]
  exact nat_sub_natAbs_mod2 pos neg

/-- **Murasugi–Tristram signature–nullity bound**: for every braid closure `c` and every rational
parameter `(a, b)`, `|σ_c(a, b)| + η_c(a, b) ≤ b₁(S(c))`. -/
theorem abs_tristramLevine_add_nullity_le (a b : Int) (c : Closure) :
    (tristramLevineSignature a b c).natAbs + tristramLevineNullity a b c ≤ seifertBetti1 c := by
  have hBound := abs_signature_add_nullity_le (tristramLevineBlockMatrix a b c)
  rw [matrixSignature_tristramLevineBlockMatrix a b c,
      matrixNullity_tristramLevineBlockMatrix a b c] at hBound
  have hTwoAbs : (2 * tristramLevineSignature a b c).natAbs =
      2 * (tristramLevineSignature a b c).natAbs := by
    rw [Arithmetic.natAbs_mul]; rfl
  rw [hTwoAbs] at hBound
  have hHalf : ∀ x y k : Nat, 2 * x + 2 * y ≤ k + k → x + y ≤ k := fun x y k h => by omega0
  exact hHalf _ _ _ hBound

/-- **Strengthened Murasugi–Tristram signature–nullity genus bound for knots**: for every
single-component braid closure `c` and every rational parameter `(a, b)`,
`(|σ_c(a, b)| + η_c(a, b)) / 2 ≤ seifertGenus c`. -/
theorem abs_tristramLevine_add_nullity_div_two_le_seifertGenus {c : Closure} (a b : Int)
    (hComp : Closure.Orbits.componentCount c = 1) :
    ((tristramLevineSignature a b c).natAbs + tristramLevineNullity a b c) / 2 ≤
      seifertGenus c := by
  unfold seifertGenus
  rw [hComp]
  have hLe : 1 ≤ seifertBetti1 c + 1 := Nat.succ_le_succ (Nat.zero_le _)
  rw [ite_eq_left hLe]
  have hBound := abs_tristramLevine_add_nullity_le a b c
  change ((tristramLevineSignature a b c).natAbs + tristramLevineNullity a b c) / 2 ≤
    (seifertBetti1 c + 1 - 1) / 2
  rw [Nat.add_sub_cancel]
  exact Data.Nat.Division.div_le_div_right hBound 2

/-- **Murasugi–Tristram genus bound for knots**: for every single-component braid closure `c`
and every rational parameter `(a, b)`, `|σ_c(a, b)| / 2 ≤ seifertGenus c`. -/
theorem abs_tristramLevine_div_two_le_seifertGenus {c : Closure} (a b : Int)
    (hComp : Closure.Orbits.componentCount c = 1) :
    (tristramLevineSignature a b c).natAbs / 2 ≤ seifertGenus c :=
  Nat.le_trans
    (Data.Nat.Division.div_le_div_right (Nat.le_add_right _ _) 2)
    (abs_tristramLevine_add_nullity_div_two_le_seifertGenus a b hComp)

/-! ## General mirror antisymmetry via exact integer Gaussian congruence -/

private def intPow (r : Int) : Nat → Int
  | 0 => 1
  | n + 1 => r * intPow r n

private theorem intPow_pos {r : Int} (hr : 0 < r) : ∀ n : Nat, 0 < intPow r n
  | 0 => show (0 : Int) < 1 by decide
  | n + 1 => int_mul_pos_pos hr (intPow_pos hr n)

private theorem intPow_add (r : Int) : ∀ m n : Nat, intPow r (m + n) = intPow r m * intPow r n
  | 0, n => by
      rw [Nat.zero_add]
      change intPow r n = 1 * intPow r n
      rw [Int.one_mul]
  | m + 1, n => by
      have hSucc : (m + 1) + n = (m + n) + 1 := Nat.succ_add m n
      rw [hSucc]
      change r * intPow r (m + n) = (r * intPow r m) * intPow r n
      rw [intPow_add r m n, Arithmetic.mul_assoc]

private theorem intPow_mul_sq (r : Int) : ∀ n : Nat,
    intPow (r * r) n = intPow r n * intPow r n
  | 0 => rfl
  | n + 1 => by
      change (r * r) * intPow (r * r) n = (r * intPow r n) * (r * intPow r n)
      rw [intPow_mul_sq r n, Arithmetic.mul_assoc r r, ← Arithmetic.mul_assoc r (intPow r n),
          Arithmetic.mul_comm r (intPow r n), Arithmetic.mul_assoc (intPow r n) r,
          ← Arithmetic.mul_assoc r (intPow r n), Arithmetic.mul_comm (intPow r n) r]

private def gaussStep (a b : Int) (p : Int × Int) : Int × Int :=
  (p.1 * (b * b - a * a) - p.2 * (-2 * a * b),
   p.1 * (-2 * a * b) + p.2 * (b * b - a * a))

private def gaussPow (a b : Int) : Nat → Int × Int
  | 0 => (1, 0)
  | n + 1 => gaussStep a b (gaussPow a b n)

private theorem gauss_step_norm (a b x y : Int) :
    let u := x * (b * b - a * a) - y * (-2 * a * b)
    let v := x * (-2 * a * b) + y * (b * b - a * a)
    u * u + v * v = ((a * a + b * b) * (a * a + b * b)) * (x * x + y * y) := by
  dsimp only
  let c := b * b - a * a
  let s := -2 * a * b
  have hCS : c * c + s * s = (a * a + b * b) * (a * a + b * b) := by
    change (b * b - a * a) * (b * b - a * a) + (-2 * a * b) * (-2 * a * b) =
      (a * a + b * b) * (a * a + b * b)
    rw [Arithmetic.sub_mul, Arithmetic.mul_sub, Arithmetic.mul_sub,
        Arithmetic.add_mul, Arithmetic.mul_add, Arithmetic.mul_add]
    have h4 : (-2 * a * b) * (-2 * a * b) = 4 * (a * a * (b * b)) := by
      have h1 : (-2 * a * b) = -((2 : Int) * (a * b)) := by
        rw [Arithmetic.neg_mul, Arithmetic.neg_mul, Arithmetic.mul_assoc 2 a b]
      rw [h1, Arithmetic.neg_mul_neg, Arithmetic.mul_assoc 2 (a * b),
          ← Arithmetic.mul_assoc (a * b) 2, Arithmetic.mul_comm (a * b) 2,
          Arithmetic.mul_assoc 2 (a * b), ← Arithmetic.mul_assoc 2 2,
          Arithmetic.mul_assoc a b (a * b), ← Arithmetic.mul_assoc b a b,
          Arithmetic.mul_comm b a, Arithmetic.mul_assoc a b b, ← Arithmetic.mul_assoc a a (b * b)]
      rfl
    have hAB : b * b * (a * a) = a * a * (b * b) := Arithmetic.mul_comm (b * b) (a * a)
    rw [h4, hAB]; omega0
  change (x * c - y * s) * (x * c - y * s) + (x * s + y * c) * (x * s + y * c) =
    (a * a + b * b) * (a * a + b * b) * (x * x + y * y)
  rw [← hCS,
      Arithmetic.sub_mul (x * c) (y * s) (x * c - y * s),
      Arithmetic.mul_sub (x * c) (x * c) (y * s),
      Arithmetic.mul_sub (y * s) (x * c) (y * s),
      Arithmetic.add_mul (x * s) (y * c) (x * s + y * c),
      Arithmetic.mul_add (x * s) (x * s) (y * c),
      Arithmetic.mul_add (y * c) (x * s) (y * c),
      Arithmetic.add_mul (c * c) (s * s) (x * x + y * y),
      Arithmetic.mul_add (c * c) (x * x) (y * y),
      Arithmetic.mul_add (s * s) (x * x) (y * y)]
  have h1 : x * c * (x * c) = c * c * (x * x) := by
    rw [Arithmetic.mul_assoc x c (x * c), ← Arithmetic.mul_assoc c x c,
        Arithmetic.mul_comm c x, Arithmetic.mul_assoc x c c,
        ← Arithmetic.mul_assoc x x (c * c), Arithmetic.mul_comm (x * x) (c * c)]
  have h2 : y * s * (y * s) = s * s * (y * y) := by
    rw [Arithmetic.mul_assoc y s (y * s), ← Arithmetic.mul_assoc s y s,
        Arithmetic.mul_comm s y, Arithmetic.mul_assoc y s s,
        ← Arithmetic.mul_assoc y y (s * s), Arithmetic.mul_comm (y * y) (s * s)]
  have h3 : x * s * (x * s) = s * s * (x * x) := by
    rw [Arithmetic.mul_assoc x s (x * s), ← Arithmetic.mul_assoc s x s,
        Arithmetic.mul_comm s x, Arithmetic.mul_assoc x s s,
        ← Arithmetic.mul_assoc x x (s * s), Arithmetic.mul_comm (x * x) (s * s)]
  have h4 : y * c * (y * c) = c * c * (y * y) := by
    rw [Arithmetic.mul_assoc y c (y * c), ← Arithmetic.mul_assoc c y c,
        Arithmetic.mul_comm c y, Arithmetic.mul_assoc y c c,
        ← Arithmetic.mul_assoc y y (c * c), Arithmetic.mul_comm (y * y) (c * c)]
  have hCross1 : x * c * (y * s) = x * s * (y * c) := by
    rw [Arithmetic.mul_assoc x c (y * s), Arithmetic.mul_assoc x s (y * c),
        ← Arithmetic.mul_assoc c y s, Arithmetic.mul_comm c y, Arithmetic.mul_assoc y c s,
        Arithmetic.mul_comm c s, ← Arithmetic.mul_assoc s y c, Arithmetic.mul_comm s y,
        Arithmetic.mul_assoc y s c]
  have hCross2 : y * s * (x * c) = y * c * (x * s) := by
    rw [Arithmetic.mul_comm (y * s) (x * c), Arithmetic.mul_comm (y * c) (x * s), hCross1]
  rw [h1, h2, h3, h4, hCross1, hCross2]; omega0

private theorem gaussPow_norm (a b : Int) : ∀ n : Nat,
    (gaussPow a b n).1 * (gaussPow a b n).1 + (gaussPow a b n).2 * (gaussPow a b n).2 =
      intPow ((a * a + b * b) * (a * a + b * b)) n
  | 0 => rfl
  | n + 1 => by
      change (gaussStep a b (gaussPow a b n)).1 * (gaussStep a b (gaussPow a b n)).1 +
          (gaussStep a b (gaussPow a b n)).2 * (gaussStep a b (gaussPow a b n)).2 =
        ((a * a + b * b) * (a * a + b * b)) * intPow ((a * a + b * b) * (a * a + b * b)) n
      rw [← gaussPow_norm a b n]
      exact gauss_step_norm a b (gaussPow a b n).1 (gaussPow a b n).2

private theorem gaussPow_succ_dot (a b : Int) (n : Nat) :
    let p := gaussPow a b n
    let q := gaussPow a b (n + 1)
    p.1 * q.1 + p.2 * q.2 = intPow ((a * a + b * b) * (a * a + b * b)) n * (b * b - a * a) ∧
    p.1 * q.2 - p.2 * q.1 = intPow ((a * a + b * b) * (a * a + b * b)) n * (-2 * a * b) := by
  let p := gaussPow a b n
  let c := b * b - a * a
  let s := -2 * a * b
  have hN : p.1 * p.1 + p.2 * p.2 = intPow ((a * a + b * b) * (a * a + b * b)) n :=
    gaussPow_norm a b n
  constructor
  · change p.1 * (p.1 * c - p.2 * s) + p.2 * (p.1 * s + p.2 * c) =
      intPow ((a * a + b * b) * (a * a + b * b)) n * c
    rw [← hN, Arithmetic.mul_sub p.1 (p.1 * c) (p.2 * s),
        Arithmetic.mul_add p.2 (p.1 * s) (p.2 * c),
        Arithmetic.add_mul (p.1 * p.1) (p.2 * p.2) c,
        ← Arithmetic.mul_assoc p.1 p.1 c, ← Arithmetic.mul_assoc p.2 p.2 c,
        ← Arithmetic.mul_assoc p.1 p.2 s, ← Arithmetic.mul_assoc p.2 p.1 s,
        Arithmetic.mul_comm p.2 p.1]
    omega0
  · change p.1 * (p.1 * s + p.2 * c) - p.2 * (p.1 * c - p.2 * s) =
      intPow ((a * a + b * b) * (a * a + b * b)) n * s
    rw [← hN, Arithmetic.mul_add p.1 (p.1 * s) (p.2 * c),
        Arithmetic.mul_sub p.2 (p.1 * c) (p.2 * s),
        Arithmetic.add_mul (p.1 * p.1) (p.2 * p.2) s,
        ← Arithmetic.mul_assoc p.1 p.1 s, ← Arithmetic.mul_assoc p.2 p.2 s,
        ← Arithmetic.mul_assoc p.1 p.2 c, ← Arithmetic.mul_assoc p.2 p.1 c,
        Arithmetic.mul_comm p.2 p.1]
    omega0

private theorem list_getElem_mem_tl {α : Type} :
    ∀ (xs : List α) (i : Nat) (hi : i < xs.length), xs[i]'hi ∈ xs
  | [], _, hi => False.elim (Nat.not_lt_zero _ hi)
  | _ :: _, 0, _ => List.mem_cons_self
  | _ :: rest, i + 1, hi =>
      List.mem_cons_of_mem _ (list_getElem_mem_tl rest i (Nat.lt_of_succ_lt_succ hi))

/-- **General rational Tristram–Levine mirror inertia law**: for every braid closure `c` and
every rational circle parameter `(a, b)`, mirroring flips the Tristram–Levine inertia
`(pos, neg, nullity) ↦ (neg, pos, nullity)`.

Proved via the explicit `2k × 2k` integer Gaussian block-diagonal congruence
`R_i = (a² + b²)^{G - gap_i} · [[Re((b - a i)^{2 gap_i}), -Im(...)], [Im(...), Re(...)]]`,
which satisfies `Rᵀ M_{V*}(a, b) R = (a² + b²)^{2G} · (-M_V(a, -b))` entrywise across all gaps. -/
theorem tristramLevineInertia_mirror (a b : Int) (c : Closure) :
    tristramLevineInertia a b (Markov.mirror c) = (tristramLevineInertia a b c).flip := by
  let cs := seifertCycles c
  let k := cs.length
  have hMap : seifertCycles (Markov.mirror c) = cs.map SeifertCycle.mirror :=
    seifertCycles_mirror c
  have hLen : (seifertCycles (Markov.mirror c)).length = k := by
    rw [hMap]; exact Data.List.Map.length_map SeifertCycle.mirror cs
  have hLen2 : (seifertCycles (Markov.mirror c)).length + (seifertCycles (Markov.mirror c)).length =
      k + k := by omega0
  -- Special case `a = 0 ∧ b = 0`: both block matrices are identically zero.
  by_cases hBothZero : a = 0 ∧ b = 0
  · rw [hBothZero.1, hBothZero.2]
    have hZ1 : tristramLevineBlockMatrix 0 0 (Markov.mirror c) =
        IntMat.zero ((seifertCycles (Markov.mirror c)).length + (seifertCycles (Markov.mirror c)).length) :=
      IntMat.ext (fun i j => by
        rw [IntMat.get_zero]; unfold tristramLevineBlockMatrix hermitianBlock; rw [IntMat.get_ofFn]
        by_cases hi : i.val < (seifertCycles (Markov.mirror c)).length <;>
            by_cases hj : j.val < (seifertCycles (Markov.mirror c)).length
        · rw [dite_eq_left hi, dite_eq_left hj, IntMat.get_scale]; exact Arithmetic.zero_mul _
        · rw [dite_eq_left hi, dite_eq_right hj, IntMat.get_scale]
          have h0 : 2 * 0 * 0 * (seifertSkewMatrix (Markov.mirror c)).get ⟨i.val, hi⟩
              ⟨j.val - (seifertCycles (Markov.mirror c)).length, by have := j.isLt; omega0⟩ = 0 :=
            Arithmetic.zero_mul _
          rw [h0]; rfl
        · rw [dite_eq_right hi, dite_eq_left hj, IntMat.get_scale]; exact Arithmetic.zero_mul _
        · rw [dite_eq_right hi, dite_eq_right hj, IntMat.get_scale]; exact Arithmetic.zero_mul _)
    have hZ2 : tristramLevineBlockMatrix 0 0 c = IntMat.zero (k + k) :=
      IntMat.ext (fun i j => by
        rw [IntMat.get_zero]; unfold tristramLevineBlockMatrix hermitianBlock; rw [IntMat.get_ofFn]
        by_cases hi : i.val < k <;> by_cases hj : j.val < k
        · rw [dite_eq_left hi, dite_eq_left hj, IntMat.get_scale]; exact Arithmetic.zero_mul _
        · rw [dite_eq_left hi, dite_eq_right hj, IntMat.get_scale]
          have h0 : 2 * 0 * 0 * (seifertSkewMatrix c).get ⟨i.val, hi⟩
              ⟨j.val - (seifertCycles c).length, by have := j.isLt; omega0⟩ = 0 :=
            Arithmetic.zero_mul _
          rw [h0]; rfl
        · rw [dite_eq_right hi, dite_eq_left hj, IntMat.get_scale]; exact Arithmetic.zero_mul _
        · rw [dite_eq_right hi, dite_eq_right hj, IntMat.get_scale]; exact Arithmetic.zero_mul _)
    unfold tristramLevineInertia
    rw [hZ1, hZ2, sylvesterInertia_zero, sylvesterInertia_zero, hLen2]
    rfl
  -- Main case: `r = a² + b² > 0`.
  have hrPos : 0 < a * a + b * b := by
    by_cases ha : a = 0
    · have hb : b ≠ 0 := fun hb0 => hBothZero ⟨ha, hb0⟩
      rw [ha, Int.mul_zero, Arithmetic.zero_add]
      exact int_sq_pos hb
    · have haPos := int_sq_pos ha
      have hbGe := int_sq_nonneg b
      omega0
  let r : Int := a * a + b * b
  let G : Nat := c.strands
  let N : Int := intPow r G
  have hNPos : 0 < N := intPow_pos hrPos G
  have hN2Pos : 0 < N * N := int_mul_pos_pos hNPos hNPos
  have hN2Ne : N * N ≠ 0 := by omega0
  -- Cast mirror block matrix to dimension `k + k`.
  let MmCast : IntMat (k + k) := IntMat.ofFn (fun i j =>
    (tristramLevineBlockMatrix a b (Markov.mirror c)).get
      ⟨i.val, hLen2.symm ▸ i.isLt⟩ ⟨j.val, hLen2.symm ▸ j.isLt⟩)
  have hMmCastSym : IsSymmetric MmCast := fun i j => by
    rw [IntMat.get_ofFn, IntMat.get_ofFn]
    exact isSymmetric_tristramLevineBlockMatrix a b (Markov.mirror c) _ _
  have hCastIn : sylvesterInertia (tristramLevineBlockMatrix a b (Markov.mirror c)) =
      sylvesterInertia MmCast :=
    sylvesterInertia_cast hLen2 _ _ (fun i j => by rw [IntMat.get_ofFn])
  -- Target matrix `T = (N * N) • (-(tristramLevineBlockMatrix a (-b) c))`.
  let Target : IntMat (k + k) := (tristramLevineBlockMatrix a (-b) c).neg.scale (N * N)
  have hTargetSym : IsSymmetric Target :=
    isSymmetric_scale (N * N) (fun i j => by
      rw [IntMat.get_neg, IntMat.get_neg, isSymmetric_tristramLevineBlockMatrix a (-b) c i j])
  -- Helper: Gaussian scale `(u i, v i)` for cycle `i : Fin k`.
  let gapOf (i : Fin k) : Nat := (cs[i.val]'i.isLt).gap
  have hGapLe : ∀ i : Fin k, gapOf i ≤ G := fun i =>
    Nat.le_of_lt (seifertCycles_gap_lt c (cs[i.val]'i.isLt) (list_getElem_mem_tl cs i.val i.isLt))
  let u (i : Fin k) : Int := intPow r (G - gapOf i) * (gaussPow a b (gapOf i)).1
  let v (i : Fin k) : Int := intPow r (G - gapOf i) * (gaussPow a b (gapOf i)).2
  have hUVNorm : ∀ i : Fin k, u i * u i + v i * v i = N * N := fun i => by
    let g := gapOf i
    let sc := intPow r (G - g)
    let p := gaussPow a b g
    have hLe : g ≤ G := hGapLe i
    change (sc * p.1) * (sc * p.1) + (sc * p.2) * (sc * p.2) = N * N
    have hFac : (sc * p.1) * (sc * p.1) + (sc * p.2) * (sc * p.2) =
        (sc * sc) * (p.1 * p.1 + p.2 * p.2) := by
      rw [Arithmetic.mul_add,
          Arithmetic.mul_assoc sc p.1 (sc * p.1), ← Arithmetic.mul_assoc p.1 sc p.1,
          Arithmetic.mul_comm p.1 sc, Arithmetic.mul_assoc sc p.1 p.1,
          ← Arithmetic.mul_assoc sc sc (p.1 * p.1),
          Arithmetic.mul_assoc sc p.2 (sc * p.2), ← Arithmetic.mul_assoc p.2 sc p.2,
          Arithmetic.mul_comm p.2 sc, Arithmetic.mul_assoc sc p.2 p.2,
          ← Arithmetic.mul_assoc sc sc (p.2 * p.2)]
    have hPairSq : (sc * sc) * (intPow r g * intPow r g) = (sc * intPow r g) * (sc * intPow r g) := by
      rw [Arithmetic.mul_assoc sc sc (intPow r g * intPow r g),
          ← Arithmetic.mul_assoc sc (intPow r g) (intPow r g),
          Arithmetic.mul_comm (sc * intPow r g) (intPow r g),
          ← Arithmetic.mul_assoc sc (intPow r g) (sc * intPow r g)]
    rw [hFac, gaussPow_norm a b g, intPow_mul_sq r g, hPairSq, ← intPow_add r (G - g) g]
    have hSum : G - g + g = G := by omega0
    rw [hSum]
  -- Congruence matrix `P` where `P i r` is entry `(r, i)` of block-diagonal `[[u, -v], [v, u]]`.
  -- Specifically, row `i` (`i < k`) is `(u i · e_i + v i · e_{k+i})` and
  -- row `k + i` is `(-v i · e_i + u i · e_{k+i})`.
  let P : Fin (k + k) → Fin (k + k) → Int := fun i j =>
    if hi : i.val < k then
      let i' : Fin k := ⟨i.val, hi⟩
      if hj : j.val < k then (if j.val = i'.val then u i' else 0)
      else (if j.val - k = i'.val then v i' else 0)
    else
      let i' : Fin k := ⟨i.val - k, by have := i.isLt; omega0⟩
      if hj : j.val < k then (if j.val = i'.val then -v i' else 0)
      else (if j.val - k = i'.val then u i' else 0)
  have hSumRowL : ∀ (i : Fin k) (f : Fin (k + k) → Int),
      sumFinInt (fun r' => P ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩ r' * f r') =
        u i * f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩ +
        v i * f ⟨k + i.val, Nat.add_lt_add_left i.isLt k⟩ := by
    intro i f
    rw [sumFinInt_split]
    have h1 : sumFinInt (fun r' : Fin k =>
        P ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩
          ⟨r'.val, Nat.lt_of_lt_of_le r'.isLt (Nat.le_add_right _ _)⟩ *
          f ⟨r'.val, Nat.lt_of_lt_of_le r'.isLt (Nat.le_add_right _ _)⟩) =
        u i * f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩ := by
      have hS := sumFinInt_congr (fun r' : Fin k => show
          P ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩
            ⟨r'.val, Nat.lt_of_lt_of_le r'.isLt (Nat.le_add_right _ _)⟩ *
            f ⟨r'.val, Nat.lt_of_lt_of_le r'.isLt (Nat.le_add_right _ _)⟩ =
          if r'.val = i.val then u i * f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩ else 0 by
        change (if hi : i.val < k then if hj : r'.val < k then
          if r'.val = i.val then u i else 0 else _ else _) * _ = _
        rw [dite_eq_left i.isLt, dite_eq_left r'.isLt]
        cases decEq r'.val i.val with
        | isTrue hEq =>
            have hFin : (⟨r'.val, Nat.lt_of_lt_of_le r'.isLt (Nat.le_add_right _ _)⟩ : Fin (k + k)) =
                ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩ := Fin.ext hEq
            rw [ite_eq_left hEq, ite_eq_left hEq, hFin]
        | isFalse hNe => rw [ite_eq_right hNe, ite_eq_right hNe, Arithmetic.zero_mul])
      exact hS.trans (sumFinInt_single i _)
    have h2 : sumFinInt (fun r' : Fin k =>
        P ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩
          ⟨k + r'.val, Nat.add_lt_add_left r'.isLt k⟩ *
          f ⟨k + r'.val, Nat.add_lt_add_left r'.isLt k⟩) =
        v i * f ⟨k + i.val, Nat.add_lt_add_left i.isLt k⟩ := by
      have hS := sumFinInt_congr (fun r' : Fin k => show
          P ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩
            ⟨k + r'.val, Nat.add_lt_add_left r'.isLt k⟩ *
            f ⟨k + r'.val, Nat.add_lt_add_left r'.isLt k⟩ =
          if r'.val = i.val then v i * f ⟨k + i.val, Nat.add_lt_add_left i.isLt k⟩ else 0 by
        have hNot : ¬ (k + r'.val < k) := by omega0
        change (if hi : i.val < k then if hj : k + r'.val < k then _ else
          if k + r'.val - k = i.val then v i else 0 else _) * _ = _
        rw [dite_eq_left i.isLt, dite_eq_right hNot]
        have hSub : k + r'.val - k = r'.val := by omega0
        rw [hSub]
        cases decEq r'.val i.val with
        | isTrue hEq =>
            have hFin : (⟨k + r'.val, Nat.add_lt_add_left r'.isLt k⟩ : Fin (k + k)) =
                ⟨k + i.val, Nat.add_lt_add_left i.isLt k⟩ :=
              Fin.ext (show k + r'.val = k + i.val by omega0)
            rw [ite_eq_left hEq, ite_eq_left hEq, hFin]
        | isFalse hNe => rw [ite_eq_right hNe, ite_eq_right hNe, Arithmetic.zero_mul])
      exact hS.trans (sumFinInt_single i _)
    rw [h1, h2]
  have hSumRowR : ∀ (i : Fin k) (f : Fin (k + k) → Int),
      sumFinInt (fun r' => P ⟨k + i.val, Nat.add_lt_add_left i.isLt k⟩ r' * f r') =
        (-v i) * f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩ +
        u i * f ⟨k + i.val, Nat.add_lt_add_left i.isLt k⟩ := by
    intro i f
    rw [sumFinInt_split]
    have hNotI : ¬ (k + i.val < k) := by omega0
    have hSubI : (⟨k + i.val - k, by have := i.isLt; omega0⟩ : Fin k) = i :=
      Fin.ext (show k + i.val - k = i.val by omega0)
    have h1 : sumFinInt (fun r' : Fin k =>
        P ⟨k + i.val, Nat.add_lt_add_left i.isLt k⟩
          ⟨r'.val, Nat.lt_of_lt_of_le r'.isLt (Nat.le_add_right _ _)⟩ *
          f ⟨r'.val, Nat.lt_of_lt_of_le r'.isLt (Nat.le_add_right _ _)⟩) =
        (-v i) * f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩ := by
      have hS := sumFinInt_congr (fun r' : Fin k => show
          P ⟨k + i.val, Nat.add_lt_add_left i.isLt k⟩
            ⟨r'.val, Nat.lt_of_lt_of_le r'.isLt (Nat.le_add_right _ _)⟩ *
            f ⟨r'.val, Nat.lt_of_lt_of_le r'.isLt (Nat.le_add_right _ _)⟩ =
          if r'.val = i.val then (-v i) * f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩ else 0 by
        change (if hi : k + i.val < k then _ else if hj : r'.val < k then
          if r'.val = (⟨k + i.val - k, _⟩ : Fin k).val then -v ⟨k + i.val - k, _⟩ else 0 else _) * _ = _
        rw [dite_eq_right hNotI, dite_eq_left r'.isLt, hSubI]
        cases decEq r'.val i.val with
        | isTrue hEq =>
            have hFin : (⟨r'.val, Nat.lt_of_lt_of_le r'.isLt (Nat.le_add_right _ _)⟩ : Fin (k + k)) =
                ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩ := Fin.ext hEq
            rw [ite_eq_left hEq, ite_eq_left hEq, hFin]
        | isFalse hNe => rw [ite_eq_right hNe, ite_eq_right hNe, Arithmetic.zero_mul])
      exact hS.trans (sumFinInt_single i _)
    have h2 : sumFinInt (fun r' : Fin k =>
        P ⟨k + i.val, Nat.add_lt_add_left i.isLt k⟩
          ⟨k + r'.val, Nat.add_lt_add_left r'.isLt k⟩ *
          f ⟨k + r'.val, Nat.add_lt_add_left r'.isLt k⟩) =
        u i * f ⟨k + i.val, Nat.add_lt_add_left i.isLt k⟩ := by
      have hS := sumFinInt_congr (fun r' : Fin k => show
          P ⟨k + i.val, Nat.add_lt_add_left i.isLt k⟩
            ⟨k + r'.val, Nat.add_lt_add_left r'.isLt k⟩ *
            f ⟨k + r'.val, Nat.add_lt_add_left r'.isLt k⟩ =
          if r'.val = i.val then u i * f ⟨k + i.val, Nat.add_lt_add_left i.isLt k⟩ else 0 by
        have hNotR : ¬ (k + r'.val < k) := by omega0
        change (if hi : k + i.val < k then _ else if hj : k + r'.val < k then _ else
          if k + r'.val - k = (⟨k + i.val - k, _⟩ : Fin k).val then u ⟨k + i.val - k, _⟩ else 0) * _ = _
        rw [dite_eq_right hNotI, dite_eq_right hNotR, hSubI]
        have hSubR : k + r'.val - k = r'.val := by omega0
        rw [hSubR]
        cases decEq r'.val i.val with
        | isTrue hEq =>
            have hFin : (⟨k + r'.val, Nat.add_lt_add_left r'.isLt k⟩ : Fin (k + k)) =
                ⟨k + i.val, Nat.add_lt_add_left i.isLt k⟩ :=
              Fin.ext (show k + r'.val = k + i.val by omega0)
            rw [ite_eq_left hEq, ite_eq_left hEq, hFin]
        | isFalse hNe => rw [ite_eq_right hNe, ite_eq_right hNe, Arithmetic.zero_mul])
      exact hS.trans (sumFinInt_single i _)
    rw [h1, h2]
  -- Injectivity of `P`: each `2 × 2` block `[[u i, -v i], [v i, u i]]` has det `u i² + v i² = N² > 0`.
  have hInjP : ∀ x : Fin (k + k) → Int,
      (∀ r', sumFinInt (fun j => P j r' * x j) = 0) → ∀ j, x j = 0 := by
    intro x hZero
    have hPair : ∀ i : Fin k,
        x ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩ = 0 ∧
        x ⟨k + i.val, Nat.add_lt_add_left i.isLt k⟩ = 0 := by
      intro i
      let xL := x ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩
      let xR := x ⟨k + i.val, Nat.add_lt_add_left i.isLt k⟩
      have hEq1 : u i * xL + (-v i) * xR = 0 := by
        have h := hZero ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩
        rw [sumFinInt_split] at h
        have hA : sumFinInt (fun j : Fin k =>
            P ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩
              ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩ *
              x ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩) = u i * xL := by
          have hS := sumFinInt_congr (fun j : Fin k => show
              P ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩
                ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩ *
                x ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩ =
              if j.val = i.val then u i * xL else 0 by
            change (if hi : j.val < k then if hj : i.val < k then
              if i.val = j.val then u j else 0 else _ else _) * _ = _
            rw [dite_eq_left j.isLt, dite_eq_left i.isLt]
            cases decEq j.val i.val with
            | isTrue hEq =>
                have hFj : j = i := Fin.ext hEq
                rw [ite_eq_left hEq.symm, ite_eq_left hEq, hFj]
            | isFalse hNe => rw [ite_eq_right (fun z => hNe z.symm), ite_eq_right hNe, Arithmetic.zero_mul])
          exact hS.trans (sumFinInt_single i _)
        have hB : sumFinInt (fun j : Fin k =>
            P ⟨k + j.val, Nat.add_lt_add_left j.isLt k⟩
              ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩ *
              x ⟨k + j.val, Nat.add_lt_add_left j.isLt k⟩) = (-v i) * xR := by
          have hS := sumFinInt_congr (fun j : Fin k => show
              P ⟨k + j.val, Nat.add_lt_add_left j.isLt k⟩
                ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩ *
                x ⟨k + j.val, Nat.add_lt_add_left j.isLt k⟩ =
              if j.val = i.val then (-v i) * xR else 0 by
            have hNotJ : ¬ (k + j.val < k) := by omega0
            have hSubJ : (⟨k + j.val - k, by have := j.isLt; omega0⟩ : Fin k) = j :=
              Fin.ext (show k + j.val - k = j.val by omega0)
            change (if hi : k + j.val < k then _ else if hj : i.val < k then
              if i.val = (⟨k + j.val - k, _⟩ : Fin k).val then -v ⟨k + j.val - k, _⟩ else 0 else _) * _ = _
            rw [dite_eq_right hNotJ, dite_eq_left i.isLt, hSubJ]
            cases decEq j.val i.val with
            | isTrue hEq =>
                have hFj : j = i := Fin.ext hEq
                rw [ite_eq_left hEq.symm, ite_eq_left hEq, hFj]
            | isFalse hNe => rw [ite_eq_right (fun z => hNe z.symm), ite_eq_right hNe, Arithmetic.zero_mul])
          exact hS.trans (sumFinInt_single i _)
        rw [hA, hB] at h; exact h
      have hEq2 : v i * xL + u i * xR = 0 := by
        have h := hZero ⟨k + i.val, Nat.add_lt_add_left i.isLt k⟩
        rw [sumFinInt_split] at h
        have hNotI : ¬ (k + i.val < k) := by omega0
        have hA : sumFinInt (fun j : Fin k =>
            P ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩
              ⟨k + i.val, Nat.add_lt_add_left i.isLt k⟩ *
              x ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩) = v i * xL := by
          have hS := sumFinInt_congr (fun j : Fin k => show
              P ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩
                ⟨k + i.val, Nat.add_lt_add_left i.isLt k⟩ *
                x ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩ =
              if j.val = i.val then v i * xL else 0 by
            change (if hi : j.val < k then if hj : k + i.val < k then _ else
              if k + i.val - k = j.val then v j else 0 else _) * _ = _
            rw [dite_eq_left j.isLt, dite_eq_right hNotI]
            have hSubI : k + i.val - k = i.val := by omega0
            rw [hSubI]
            cases decEq j.val i.val with
            | isTrue hEq =>
                have hFj : j = i := Fin.ext hEq
                rw [ite_eq_left hEq.symm, ite_eq_left hEq, hFj]
            | isFalse hNe => rw [ite_eq_right (fun z => hNe z.symm), ite_eq_right hNe, Arithmetic.zero_mul])
          exact hS.trans (sumFinInt_single i _)
        have hB : sumFinInt (fun j : Fin k =>
            P ⟨k + j.val, Nat.add_lt_add_left j.isLt k⟩
              ⟨k + i.val, Nat.add_lt_add_left i.isLt k⟩ *
              x ⟨k + j.val, Nat.add_lt_add_left j.isLt k⟩) = u i * xR := by
          have hS := sumFinInt_congr (fun j : Fin k => show
              P ⟨k + j.val, Nat.add_lt_add_left j.isLt k⟩
                ⟨k + i.val, Nat.add_lt_add_left i.isLt k⟩ *
                x ⟨k + j.val, Nat.add_lt_add_left j.isLt k⟩ =
              if j.val = i.val then u i * xR else 0 by
            have hNotJ : ¬ (k + j.val < k) := by omega0
            have hSubJ : (⟨k + j.val - k, by have := j.isLt; omega0⟩ : Fin k) = j :=
              Fin.ext (show k + j.val - k = j.val by omega0)
            change (if hi : k + j.val < k then _ else if hj : k + i.val < k then _ else
              if k + i.val - k = (⟨k + j.val - k, _⟩ : Fin k).val then u ⟨k + j.val - k, _⟩ else 0) * _ = _
            rw [dite_eq_right hNotJ, dite_eq_right hNotI, hSubJ]
            have hSubI : k + i.val - k = i.val := by omega0
            rw [hSubI]
            cases decEq j.val i.val with
            | isTrue hEq =>
                have hFj : j = i := Fin.ext hEq
                rw [ite_eq_left hEq.symm, ite_eq_left hEq, hFj]
            | isFalse hNe => rw [ite_eq_right (fun z => hNe z.symm), ite_eq_right hNe, Arithmetic.zero_mul])
          exact hS.trans (sumFinInt_single i _)
        rw [hA, hB] at h; exact h
      have hDet2 : ∀ p q x1 x2 : Int, p * x1 + (-q) * x2 = 0 → q * x1 + p * x2 = 0 →
          (p * p + q * q) * x1 = 0 ∧ (p * p + q * q) * x2 = 0 := fun p q x1 x2 hA hB => by
        constructor
        · have h1 := congrArg (fun z => p * z) hA
          have h2 := congrArg (fun z => q * z) hB
          rw [Arithmetic.mul_add, Int.mul_zero, Arithmetic.neg_mul q x2, Arithmetic.mul_neg p (q * x2),
              ← Arithmetic.mul_assoc p p x1, ← Arithmetic.mul_assoc p q x2] at h1
          rw [Arithmetic.mul_add, Int.mul_zero, ← Arithmetic.mul_assoc q q x1,
              ← Arithmetic.mul_assoc q p x2, Arithmetic.mul_comm q p] at h2
          rw [Arithmetic.add_mul]; omega0
        · have h1 := congrArg (fun z => q * z) hA
          have h2 := congrArg (fun z => p * z) hB
          rw [Arithmetic.mul_add, Int.mul_zero, Arithmetic.neg_mul q x2, Arithmetic.mul_neg q (q * x2),
              ← Arithmetic.mul_assoc q p x1, ← Arithmetic.mul_assoc q q x2] at h1
          rw [Arithmetic.mul_add, Int.mul_zero, ← Arithmetic.mul_assoc p q x1,
              ← Arithmetic.mul_assoc p p x2, Arithmetic.mul_comm p q] at h2
          rw [Arithmetic.add_mul]; omega0
      have ⟨hDetL, hDetR⟩ := hDet2 (u i) (v i) xL xR hEq1 hEq2
      rw [hUVNorm i] at hDetL hDetR
      have hxL : xL = 0 := match Arithmetic.eq_zero_of_mul_eq_zero hDetL with
        | Or.inl h => False.elim (hN2Ne h) | Or.inr h => h
      have hxR : xR = 0 := match Arithmetic.eq_zero_of_mul_eq_zero hDetR with
        | Or.inl h => False.elim (hN2Ne h) | Or.inr h => h
      exact ⟨hxL, hxR⟩
    intro j
    by_cases hj : j.val < k
    · exact (hPair ⟨j.val, hj⟩).1
    · let j' : Fin k := ⟨j.val - k, by have := j.isLt; omega0⟩
      have hEq : (⟨k + j'.val, Nat.add_lt_add_left j'.isLt k⟩ : Fin (k + k)) = j :=
        Fin.ext (show k + (j.val - k) = j.val by omega0)
      have h := (hPair j').2
      rw [hEq] at h; exact h
  -- Entrywise block relations for `MmCast`:
  have hMmBlock : ∀ i j : Fin k,
      let ci := cs[i.val]'i.isLt
      let cj := cs[j.val]'j.isLt
      let sm := 2 * a * a * symSeifertEntry ci.mirror cj.mirror
      let km := 2 * a * b * skewSeifertEntry ci.mirror cj.mirror
      MmCast.get ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩
          ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩ = sm ∧
      MmCast.get ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩
          ⟨k + j.val, Nat.add_lt_add_left j.isLt k⟩ = -km ∧
      MmCast.get ⟨k + i.val, Nat.add_lt_add_left i.isLt k⟩
          ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩ = km ∧
      MmCast.get ⟨k + i.val, Nat.add_lt_add_left i.isLt k⟩
          ⟨k + j.val, Nat.add_lt_add_left j.isLt k⟩ = sm := by
    intro i j
    have hMapLtI : i.val < (cs.map SeifertCycle.mirror).length := by
      rw [Data.List.Map.length_map]; exact i.isLt
    have hMapLtJ : j.val < (cs.map SeifertCycle.mirror).length := by
      rw [Data.List.Map.length_map]; exact j.isLt
    have hCi : (seifertCycles (Markov.mirror c))[i.val]'(hLen.symm ▸ i.isLt) =
        (cs[i.val]'i.isLt).mirror :=
      (getElem_congr hMap rfl (hLen.symm ▸ i.isLt)).trans
        (Purelib.Data.List.Map.getElem_map SeifertCycle.mirror cs i.val i.isLt hMapLtI)
    have hCj : (seifertCycles (Markov.mirror c))[j.val]'(hLen.symm ▸ j.isLt) =
        (cs[j.val]'j.isLt).mirror :=
      (getElem_congr hMap rfl (hLen.symm ▸ j.isLt)).trans
        (Purelib.Data.List.Map.getElem_map SeifertCycle.mirror cs j.val j.isLt hMapLtJ)
    let im : Fin (seifertCycles (Markov.mirror c)).length := ⟨i.val, hLen.symm ▸ i.isLt⟩
    let jm : Fin (seifertCycles (Markov.mirror c)).length := ⟨j.val, hLen.symm ▸ j.isLt⟩
    have hLL : MmCast.get ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩
        ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩ =
        2 * a * a * symSeifertEntry (cs[i.val]'i.isLt).mirror (cs[j.val]'j.isLt).mirror := by
      rw [IntMat.get_ofFn]
      have h1 := get_hermitianBlock_ll
        ((symSeifertMatrix (Markov.mirror c)).scale (2 * a * a))
        ((seifertSkewMatrix (Markov.mirror c)).scale (2 * a * b)) im jm
      change (tristramLevineBlockMatrix a b (Markov.mirror c)).get
        ⟨im.val, _⟩ ⟨jm.val, _⟩ = _
      rw [tristramLevineBlockMatrix, h1, IntMat.get_scale]
      unfold symSeifertMatrix; rw [IntMat.get_ofFn, hCi, hCj]
    have hLR : MmCast.get ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩
        ⟨k + j.val, Nat.add_lt_add_left j.isLt k⟩ =
        -(2 * a * b * skewSeifertEntry (cs[i.val]'i.isLt).mirror (cs[j.val]'j.isLt).mirror) := by
      rw [IntMat.get_ofFn]
      have h1 := get_hermitianBlock_lr
        ((symSeifertMatrix (Markov.mirror c)).scale (2 * a * a))
        ((seifertSkewMatrix (Markov.mirror c)).scale (2 * a * b)) im jm
      have hIdx : (⟨k + j.val, hLen2.symm ▸ Nat.add_lt_add_left j.isLt k⟩ :
          Fin ((seifertCycles (Markov.mirror c)).length + (seifertCycles (Markov.mirror c)).length)) =
          ⟨(seifertCycles (Markov.mirror c)).length + jm.val,
            Nat.add_lt_add_left jm.isLt (seifertCycles (Markov.mirror c)).length⟩ :=
        Fin.ext (show k + j.val = (seifertCycles (Markov.mirror c)).length + j.val by omega0)
      rw [hIdx]
      change (tristramLevineBlockMatrix a b (Markov.mirror c)).get ⟨im.val, _⟩
        ⟨(seifertCycles (Markov.mirror c)).length + jm.val, _⟩ = _
      rw [tristramLevineBlockMatrix, h1, IntMat.get_scale]
      unfold seifertSkewMatrix; rw [IntMat.get_ofFn, hCi, hCj]
    have hRL : MmCast.get ⟨k + i.val, Nat.add_lt_add_left i.isLt k⟩
        ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩ =
        2 * a * b * skewSeifertEntry (cs[i.val]'i.isLt).mirror (cs[j.val]'j.isLt).mirror := by
      rw [IntMat.get_ofFn]
      have h1 := get_hermitianBlock_rl
        ((symSeifertMatrix (Markov.mirror c)).scale (2 * a * a))
        ((seifertSkewMatrix (Markov.mirror c)).scale (2 * a * b)) im jm
      have hIdx : (⟨k + i.val, hLen2.symm ▸ Nat.add_lt_add_left i.isLt k⟩ :
          Fin ((seifertCycles (Markov.mirror c)).length + (seifertCycles (Markov.mirror c)).length)) =
          ⟨(seifertCycles (Markov.mirror c)).length + im.val,
            Nat.add_lt_add_left im.isLt (seifertCycles (Markov.mirror c)).length⟩ :=
        Fin.ext (show k + i.val = (seifertCycles (Markov.mirror c)).length + i.val by omega0)
      rw [hIdx]
      change (tristramLevineBlockMatrix a b (Markov.mirror c)).get
        ⟨(seifertCycles (Markov.mirror c)).length + im.val, _⟩ ⟨jm.val, _⟩ = _
      rw [tristramLevineBlockMatrix, h1, IntMat.get_scale]
      unfold seifertSkewMatrix; rw [IntMat.get_ofFn, hCi, hCj]
    have hRR : MmCast.get ⟨k + i.val, Nat.add_lt_add_left i.isLt k⟩
        ⟨k + j.val, Nat.add_lt_add_left j.isLt k⟩ =
        2 * a * a * symSeifertEntry (cs[i.val]'i.isLt).mirror (cs[j.val]'j.isLt).mirror := by
      rw [IntMat.get_ofFn]
      have h1 := get_hermitianBlock_rr
        ((symSeifertMatrix (Markov.mirror c)).scale (2 * a * a))
        ((seifertSkewMatrix (Markov.mirror c)).scale (2 * a * b)) im jm
      have hIdxI : (⟨k + i.val, hLen2.symm ▸ Nat.add_lt_add_left i.isLt k⟩ :
          Fin ((seifertCycles (Markov.mirror c)).length + (seifertCycles (Markov.mirror c)).length)) =
          ⟨(seifertCycles (Markov.mirror c)).length + im.val,
            Nat.add_lt_add_left im.isLt (seifertCycles (Markov.mirror c)).length⟩ :=
        Fin.ext (show k + i.val = (seifertCycles (Markov.mirror c)).length + i.val by omega0)
      have hIdxJ : (⟨k + j.val, hLen2.symm ▸ Nat.add_lt_add_left j.isLt k⟩ :
          Fin ((seifertCycles (Markov.mirror c)).length + (seifertCycles (Markov.mirror c)).length)) =
          ⟨(seifertCycles (Markov.mirror c)).length + jm.val,
            Nat.add_lt_add_left jm.isLt (seifertCycles (Markov.mirror c)).length⟩ :=
        Fin.ext (show k + j.val = (seifertCycles (Markov.mirror c)).length + j.val by omega0)
      rw [hIdxI, hIdxJ]
      change (tristramLevineBlockMatrix a b (Markov.mirror c)).get
        ⟨(seifertCycles (Markov.mirror c)).length + im.val, _⟩
        ⟨(seifertCycles (Markov.mirror c)).length + jm.val, _⟩ = _
      rw [tristramLevineBlockMatrix, h1, IntMat.get_scale]
      unfold symSeifertMatrix; rw [IntMat.get_ofFn, hCi, hCj]
    exact ⟨hLL, hLR, hRL, hRR⟩
  -- Core 2×2 Hermitian entry congruence: for any `(i, j : Fin k)`,
  -- `(u_i u_j + v_i v_j) * sm + (u_i v_j - v_i u_j) * km = N² * (-(2a² S_ij))` and
  -- `-(u_i v_j - v_i u_j) * sm + (u_i u_j + v_i v_j) * km = N² * (-(2a(-b) K_ij))`.
  have hPairId : ∀ i j : Fin k,
      let ci := cs[i.val]'i.isLt
      let cj := cs[j.val]'j.isLt
      let sm := 2 * a * a * symSeifertEntry ci.mirror cj.mirror
      let km := 2 * a * b * skewSeifertEntry ci.mirror cj.mirror
      let s0 := 2 * a * a * symSeifertEntry ci cj
      let k0 := 2 * a * (-b) * skewSeifertEntry ci cj
      (u i * u j + v i * v j) * sm + (v i * u j - u i * v j) * km = (N * N) * (-s0) ∧
      (u i * u j + v i * v j) * km - (v i * u j - u i * v j) * sm = (N * N) * (-k0) := by
    intro i j
    dsimp only
    let ci := cs[i.val]'i.isLt
    let cj := cs[j.val]'j.isLt
    have hMemI : ci ∈ seifertCycles c := list_getElem_mem_tl cs i.val i.isLt
    have hMemJ : cj ∈ seifertCycles c := list_getElem_mem_tl cs j.val j.isLt
    have hOrdI := seifertCycles_ordered c ci hMemI
    have hOrdJ := seifertCycles_ordered c cj hMemJ
    have hNoSwap : ¬ (ci.secondBand = cj.firstBand ∧ cj.secondBand = ci.firstBand) :=
      fun ⟨h1, h2⟩ => by omega0
    have hSame := seifertCycles_sameBand_signs c ci cj hMemI hMemJ
    have hKmEq : skewSeifertEntry ci.mirror cj.mirror = skewSeifertEntry ci cj :=
      skewSeifertEntry_mirror ci cj hSame hNoSwap
    -- Helper: scaled dot & cross for `g2 = g1 + 1`.
    have hAdjUV : ∀ p q : Fin k, gapOf q = gapOf p + 1 →
        u p * u q + v p * v q = intPow r (G - 1) * N * (b * b - a * a) ∧
        u p * v q - v p * u q = intPow r (G - 1) * N * (-2 * a * b) := by
      intro p q hAdj
      have hGp : gapOf p < G := seifertCycles_gap_lt c _ (list_getElem_mem_tl cs p.val p.isLt)
      have hGq : gapOf q ≤ G := hGapLe q
      have hDot := gaussPow_succ_dot a b (gapOf p)
      have hProdSc : intPow r (G - gapOf p) * intPow r (G - gapOf q) *
          intPow (r * r) (gapOf p) = intPow r (G - 1) * N := by
        rw [intPow_mul_sq r (gapOf p),
            Arithmetic.mul_assoc (intPow r (G - gapOf p)) (intPow r (G - gapOf q)),
            ← Arithmetic.mul_assoc (intPow r (G - gapOf q)) (intPow r (gapOf p)),
            ← intPow_add r (G - gapOf q) (gapOf p),
            ← Arithmetic.mul_assoc (intPow r (G - gapOf p)),
            Arithmetic.mul_comm (intPow r (G - gapOf p)),
            Arithmetic.mul_assoc (intPow r (G - gapOf q + gapOf p)),
            ← intPow_add r (G - gapOf p) (gapOf p)]
        have h1 : G - gapOf q + gapOf p = G - 1 := by omega0
        have h2 : G - gapOf p + gapOf p = G := by omega0
        rw [h1, h2]
      constructor
      · change (intPow r (G - gapOf p) * (gaussPow a b (gapOf p)).1) *
            (intPow r (G - gapOf q) * (gaussPow a b (gapOf q)).1) +
          (intPow r (G - gapOf p) * (gaussPow a b (gapOf p)).2) *
            (intPow r (G - gapOf q) * (gaussPow a b (gapOf q)).2) = _
        rw [hAdj]
        have hF : (intPow r (G - gapOf p) * (gaussPow a b (gapOf p)).1) *
              (intPow r (G - (gapOf p + 1)) * (gaussPow a b (gapOf p + 1)).1) +
            (intPow r (G - gapOf p) * (gaussPow a b (gapOf p)).2) *
              (intPow r (G - (gapOf p + 1)) * (gaussPow a b (gapOf p + 1)).2) =
            (intPow r (G - gapOf p) * intPow r (G - (gapOf p + 1))) *
              ((gaussPow a b (gapOf p)).1 * (gaussPow a b (gapOf p + 1)).1 +
               (gaussPow a b (gapOf p)).2 * (gaussPow a b (gapOf p + 1)).2) := by
          rw [Arithmetic.mul_add]
          have ha : (intPow r (G - gapOf p) * (gaussPow a b (gapOf p)).1) *
              (intPow r (G - (gapOf p + 1)) * (gaussPow a b (gapOf p + 1)).1) =
              (intPow r (G - gapOf p) * intPow r (G - (gapOf p + 1))) *
                ((gaussPow a b (gapOf p)).1 * (gaussPow a b (gapOf p + 1)).1) := by
            rw [Arithmetic.mul_assoc, ← Arithmetic.mul_assoc (gaussPow a b (gapOf p)).1,
                Arithmetic.mul_comm (gaussPow a b (gapOf p)).1, Arithmetic.mul_assoc,
                ← Arithmetic.mul_assoc]
          have hb : (intPow r (G - gapOf p) * (gaussPow a b (gapOf p)).2) *
              (intPow r (G - (gapOf p + 1)) * (gaussPow a b (gapOf p + 1)).2) =
              (intPow r (G - gapOf p) * intPow r (G - (gapOf p + 1))) *
                ((gaussPow a b (gapOf p)).2 * (gaussPow a b (gapOf p + 1)).2) := by
            rw [Arithmetic.mul_assoc, ← Arithmetic.mul_assoc (gaussPow a b (gapOf p)).2,
                Arithmetic.mul_comm (gaussPow a b (gapOf p)).2, Arithmetic.mul_assoc,
                ← Arithmetic.mul_assoc]
          rw [ha, hb]
        rw [hF, hDot.1, ← Arithmetic.mul_assoc, ← hAdj, hProdSc]
      · change (intPow r (G - gapOf p) * (gaussPow a b (gapOf p)).1) *
            (intPow r (G - gapOf q) * (gaussPow a b (gapOf q)).2) -
          (intPow r (G - gapOf p) * (gaussPow a b (gapOf p)).2) *
            (intPow r (G - gapOf q) * (gaussPow a b (gapOf q)).1) = _
        rw [hAdj]
        have hF : (intPow r (G - gapOf p) * (gaussPow a b (gapOf p)).1) *
              (intPow r (G - (gapOf p + 1)) * (gaussPow a b (gapOf p + 1)).2) -
            (intPow r (G - gapOf p) * (gaussPow a b (gapOf p)).2) *
              (intPow r (G - (gapOf p + 1)) * (gaussPow a b (gapOf p + 1)).1) =
            (intPow r (G - gapOf p) * intPow r (G - (gapOf p + 1))) *
              ((gaussPow a b (gapOf p)).1 * (gaussPow a b (gapOf p + 1)).2 -
               (gaussPow a b (gapOf p)).2 * (gaussPow a b (gapOf p + 1)).1) := by
          rw [Arithmetic.mul_sub]
          have ha : (intPow r (G - gapOf p) * (gaussPow a b (gapOf p)).1) *
              (intPow r (G - (gapOf p + 1)) * (gaussPow a b (gapOf p + 1)).2) =
              (intPow r (G - gapOf p) * intPow r (G - (gapOf p + 1))) *
                ((gaussPow a b (gapOf p)).1 * (gaussPow a b (gapOf p + 1)).2) := by
            rw [Arithmetic.mul_assoc, ← Arithmetic.mul_assoc (gaussPow a b (gapOf p)).1,
                Arithmetic.mul_comm (gaussPow a b (gapOf p)).1, Arithmetic.mul_assoc,
                ← Arithmetic.mul_assoc]
          have hb : (intPow r (G - gapOf p) * (gaussPow a b (gapOf p)).2) *
              (intPow r (G - (gapOf p + 1)) * (gaussPow a b (gapOf p + 1)).1) =
              (intPow r (G - gapOf p) * intPow r (G - (gapOf p + 1))) *
                ((gaussPow a b (gapOf p)).2 * (gaussPow a b (gapOf p + 1)).1) := by
            rw [Arithmetic.mul_assoc, ← Arithmetic.mul_assoc (gaussPow a b (gapOf p)).2,
                Arithmetic.mul_comm (gaussPow a b (gapOf p)).2, Arithmetic.mul_assoc,
                ← Arithmetic.mul_assoc]
          rw [ha, hb]
        rw [hF, hDot.2, ← Arithmetic.mul_assoc, ← hAdj, hProdSc]
    have hRN : r * intPow r (G - 1) = N := by
      have hGPos : 0 < G := Nat.lt_of_le_of_lt (Nat.zero_le _)
        (seifertCycles_gap_lt c ci hMemI)
      have hGSucc : (G - 1) + 1 = G := by omega0
      change intPow r ((G - 1) + 1) = intPow r G
      rw [hGSucc]
    -- Case split on `ci.gap` vs `cj.gap`:
    by_cases hGap : ci.gap = cj.gap
    · have huEq : u j = u i := by change intPow r (G - cj.gap) * (gaussPow a b cj.gap).1 = _; rw [← hGap]
      have hvEq : v j = v i := by change intPow r (G - cj.gap) * (gaussPow a b cj.gap).2 = _; rw [← hGap]
      have hCross0 : v i * u j - u i * v j = 0 := by
        rw [huEq, hvEq, Arithmetic.mul_comm (v i) (u i)]; omega0
      have hDotN2 : u i * u j + v i * v j = N * N := by rw [huEq, hvEq]; exact hUVNorm i
      have hSymFlip : symSeifertEntry ci.mirror cj.mirror = -symSeifertEntry ci cj := by
        have hM := symSeifertEntry_mirror ci cj hNoSwap
        rw [hGap] at hM
        have hSignSq : gapParitySign cj.gap * gapParitySign cj.gap = 1 := by
          unfold gapParitySign
          by_cases hm : cj.gap % 2 = 0
          · rw [ite_eq_left hm]; rfl
          · rw [ite_eq_right hm]; rfl
        rw [hSignSq, Int.one_mul] at hM; exact hM
      rw [hDotN2, hCross0, Arithmetic.zero_mul, Int.add_zero, hSymFlip, hKmEq]
      constructor
      · rw [Arithmetic.mul_neg (2 * a * a)]
      · rw [Arithmetic.mul_neg (2 * a) b, Arithmetic.neg_mul]
        have hNN : -(-(2 * a * b * skewSeifertEntry ci cj)) = 2 * a * b * skewSeifertEntry ci cj := by
          omega0
        rw [hNN]; omega0
    · by_cases hAdj1 : cj.gap = ci.gap + 1
      · have ⟨hDot, hCross⟩ := hAdjUV i j hAdj1
        have hCrossFlip : v i * u j - u i * v j = -(intPow r (G - 1) * N * (-2 * a * b)) := by
          rw [← hCross]; omega0
        have hVji0 : seifertEntry cj ci = 0 := by
          have h1 : cj.gap ≠ ci.gap := fun h => hGap h.symm
          have h2 : ci.gap ≠ cj.gap + 1 := by omega0
          unfold seifertEntry; rw [ite_eq_right h1, ite_eq_right h2]
        have hVijM : seifertEntry ci.mirror cj.mirror = seifertEntry ci cj :=
          seifertEntry_mirror_diffGap ci cj hGap
        have hVjiM : seifertEntry cj.mirror ci.mirror = 0 := by
          rw [seifertEntry_mirror_diffGap cj ci (fun h => hGap h.symm), hVji0]
        let x := seifertEntry ci cj
        have hSm : symSeifertEntry ci.mirror cj.mirror = x := by
          unfold symSeifertEntry; rw [hVijM, hVjiM, Int.add_zero]
        have hS0 : symSeifertEntry ci cj = x := by
          unfold symSeifertEntry; rw [hVji0, Int.add_zero]
        have hKm : skewSeifertEntry ci.mirror cj.mirror = -x := by
          unfold skewSeifertEntry; rw [hVijM, hVjiM]; omega0
        have hK0 : skewSeifertEntry ci cj = -x := by
          unfold skewSeifertEntry; rw [hVji0]; omega0
        rw [hDot, hCrossFlip, hSm, hS0, hKm, hK0]
        -- Pure integer polynomial identities:
        -- `(b²-a²)(2a² x) + (2ab)(2ab (-x)) = -r (2a² x)`
        -- `(b²-a²)(2ab (-x)) - (2ab)(2a² x) = -r (2a(-b)(-x))`
        let Q := intPow r (G - 1) * N
        have hQr : Q * r = N * N := by
          change (intPow r (G - 1) * N) * r = N * N
          rw [Arithmetic.mul_comm (intPow r (G - 1) * N) r, ← Arithmetic.mul_assoc, hRN]
        have hMul4A : 2 * a * b * (2 * a * b * x) = 2 * (b * b * (2 * a * a * x)) := by
          have hStep : (2 * a * b) * (2 * a * b) = 2 * (b * b * (2 * a * a)) := by
            have h1 : (2 * a * b) * (2 * a * b) = (2 * a * (2 * a)) * (b * b) := by
              rw [Arithmetic.mul_assoc (2 * a) b (2 * a * b), ← Arithmetic.mul_assoc b (2 * a) b,
                  Arithmetic.mul_comm b (2 * a), Arithmetic.mul_assoc (2 * a) b b,
                  ← Arithmetic.mul_assoc (2 * a) (2 * a) (b * b)]
            have h2 : 2 * a * (2 * a) = 2 * (2 * a * a) := by
              rw [Arithmetic.mul_assoc 2 a (2 * a), ← Arithmetic.mul_assoc a 2 a,
                  Arithmetic.mul_comm a 2, Arithmetic.mul_assoc 2 a a, ← Arithmetic.mul_assoc 2 a a]
            rw [h1, h2, Arithmetic.mul_assoc 2 (2 * a * a) (b * b),
                Arithmetic.mul_comm (2 * a * a) (b * b)]
          rw [← Arithmetic.mul_assoc (2 * a * b) (2 * a * b) x, hStep,
              Arithmetic.mul_assoc 2 (b * b * (2 * a * a)) x,
              Arithmetic.mul_assoc (b * b) (2 * a * a) x]
        have hMul4B : 2 * a * b * (2 * a * a * x) = 2 * (a * a * (2 * a * b * x)) := by
          have hStep : (2 * a * b) * (2 * a * a) = 2 * (a * a * (2 * a * b)) := by
            rw [Arithmetic.mul_comm (2 * a * b) (2 * a * a), Arithmetic.mul_assoc 2 a a,
                Arithmetic.mul_assoc 2 (a * a) (2 * a * b)]
          rw [← Arithmetic.mul_assoc (2 * a * b) (2 * a * a) x, hStep,
              Arithmetic.mul_assoc 2 (a * a * (2 * a * b)) x,
              Arithmetic.mul_assoc (a * a) (2 * a * b) x]
        have hId1 : (b * b - a * a) * (2 * a * a * x) + (2 * a * b) * (2 * a * b * (-x)) =
            r * (-(2 * a * a * x)) := by
          change (b * b - a * a) * (2 * a * a * x) + (2 * a * b) * (2 * a * b * (-x)) =
            (a * a + b * b) * (-(2 * a * a * x))
          rw [Arithmetic.sub_mul, Arithmetic.add_mul, Arithmetic.mul_neg (a * a),
              Arithmetic.mul_neg (b * b), Arithmetic.mul_neg (2 * a * b) x,
              Arithmetic.mul_neg (2 * a * b), hMul4A]; omega0
        have hId2 : (b * b - a * a) * (2 * a * b * (-x)) - (2 * a * b) * (2 * a * a * x) =
            r * (-(2 * a * (-b) * (-x))) := by
          change (b * b - a * a) * (2 * a * b * (-x)) - (2 * a * b) * (2 * a * a * x) =
            (a * a + b * b) * (-(2 * a * (-b) * (-x)))
          rw [Arithmetic.mul_neg (2 * a) b, Arithmetic.neg_mul_neg,
              Arithmetic.mul_neg (2 * a * b) x, Arithmetic.mul_neg (b * b - a * a),
              Arithmetic.sub_mul, Arithmetic.add_mul, Arithmetic.mul_neg (a * a),
              Arithmetic.mul_neg (b * b), hMul4B]; omega0
        constructor
        · change Q * (b * b - a * a) * (2 * a * a * x) +
              (-(Q * (-2 * a * b))) * (2 * a * b * (-x)) = (N * N) * (-(2 * a * a * x))
          have hNeg : -(Q * (-2 * a * b)) = Q * (2 * a * b) := by
            have h1 : -2 * a * b = -(2 * a * b) := by
              rw [Arithmetic.neg_mul, Arithmetic.neg_mul]
            rw [h1, Arithmetic.mul_neg]; omega0
          rw [hNeg, Arithmetic.mul_assoc Q (b * b - a * a), Arithmetic.mul_assoc Q (2 * a * b),
              ← Arithmetic.mul_add Q, hId1, ← Arithmetic.mul_assoc Q r, hQr]
        · change Q * (b * b - a * a) * (2 * a * b * (-x)) -
              (-(Q * (-2 * a * b))) * (2 * a * a * x) = (N * N) * (-(2 * a * (-b) * (-x)))
          have hNeg : -(Q * (-2 * a * b)) = Q * (2 * a * b) := by
            have h1 : -2 * a * b = -(2 * a * b) := by
              rw [Arithmetic.neg_mul, Arithmetic.neg_mul]
            rw [h1, Arithmetic.mul_neg]; omega0
          rw [hNeg, Arithmetic.mul_assoc Q (b * b - a * a), Arithmetic.mul_assoc Q (2 * a * b),
              ← Arithmetic.mul_sub Q, hId2, ← Arithmetic.mul_assoc Q r, hQr]
      · by_cases hAdj2 : ci.gap = cj.gap + 1
        · have ⟨hDot, hCross⟩ := hAdjUV j i hAdj2
          have hDotSym : u i * u j + v i * v j = intPow r (G - 1) * N * (b * b - a * a) := by
            rw [Arithmetic.mul_comm (u i) (u j), Arithmetic.mul_comm (v i) (v j)]; exact hDot
          have hCrossSym : v i * u j - u i * v j = intPow r (G - 1) * N * (-2 * a * b) := by
            rw [Arithmetic.mul_comm (v i) (u j), Arithmetic.mul_comm (u i) (v j)]; exact hCross
          have hVij0 : seifertEntry ci cj = 0 := by
            unfold seifertEntry; rw [ite_eq_right hGap, ite_eq_right hAdj1]
          have hVjiM : seifertEntry cj.mirror ci.mirror = seifertEntry cj ci :=
            seifertEntry_mirror_diffGap cj ci (fun h => hGap h.symm)
          have hVijM : seifertEntry ci.mirror cj.mirror = 0 := by
            rw [seifertEntry_mirror_diffGap ci cj hGap, hVij0]
          let x := seifertEntry cj ci
          have hSm : symSeifertEntry ci.mirror cj.mirror = x := by
            unfold symSeifertEntry; rw [hVijM, hVjiM, Arithmetic.zero_add]
          have hS0 : symSeifertEntry ci cj = x := by
            unfold symSeifertEntry; rw [hVij0, Arithmetic.zero_add]
          have hKm : skewSeifertEntry ci.mirror cj.mirror = x := by
            unfold skewSeifertEntry; rw [hVijM, hVjiM]; omega0
          have hK0 : skewSeifertEntry ci cj = x := by
            unfold skewSeifertEntry; rw [hVij0]; omega0
          rw [hDotSym, hCrossSym, hSm, hS0, hKm, hK0]
          let Q := intPow r (G - 1) * N
          have hQr : Q * r = N * N := by
            change (intPow r (G - 1) * N) * r = N * N
            rw [Arithmetic.mul_comm (intPow r (G - 1) * N) r, ← Arithmetic.mul_assoc, hRN]
          have hMul4A : 2 * a * b * (2 * a * b * x) = 2 * (b * b * (2 * a * a * x)) := by
            have hStep : (2 * a * b) * (2 * a * b) = 2 * (b * b * (2 * a * a)) := by
              have h1 : (2 * a * b) * (2 * a * b) = (2 * a * (2 * a)) * (b * b) := by
                rw [Arithmetic.mul_assoc (2 * a) b (2 * a * b), ← Arithmetic.mul_assoc b (2 * a) b,
                    Arithmetic.mul_comm b (2 * a), Arithmetic.mul_assoc (2 * a) b b,
                    ← Arithmetic.mul_assoc (2 * a) (2 * a) (b * b)]
              have h2 : 2 * a * (2 * a) = 2 * (2 * a * a) := by
                rw [Arithmetic.mul_assoc 2 a (2 * a), ← Arithmetic.mul_assoc a 2 a,
                    Arithmetic.mul_comm a 2, Arithmetic.mul_assoc 2 a a, ← Arithmetic.mul_assoc 2 a a]
              rw [h1, h2, Arithmetic.mul_assoc 2 (2 * a * a) (b * b),
                  Arithmetic.mul_comm (2 * a * a) (b * b)]
            rw [← Arithmetic.mul_assoc (2 * a * b) (2 * a * b) x, hStep,
                Arithmetic.mul_assoc 2 (b * b * (2 * a * a)) x,
                Arithmetic.mul_assoc (b * b) (2 * a * a) x]
          have hMul4B : 2 * a * b * (2 * a * a * x) = 2 * (a * a * (2 * a * b * x)) := by
            have hStep : (2 * a * b) * (2 * a * a) = 2 * (a * a * (2 * a * b)) := by
              rw [Arithmetic.mul_comm (2 * a * b) (2 * a * a), Arithmetic.mul_assoc 2 a a,
                  Arithmetic.mul_assoc 2 (a * a) (2 * a * b)]
            rw [← Arithmetic.mul_assoc (2 * a * b) (2 * a * a) x, hStep,
                Arithmetic.mul_assoc 2 (a * a * (2 * a * b)) x,
                Arithmetic.mul_assoc (a * a) (2 * a * b) x]
          have hId1 : (b * b - a * a) * (2 * a * a * x) + (-2 * a * b) * (2 * a * b * x) =
              r * (-(2 * a * a * x)) := by
            change (b * b - a * a) * (2 * a * a * x) + (-2 * a * b) * (2 * a * b * x) =
              (a * a + b * b) * (-(2 * a * a * x))
            have h1 : -2 * a * b = -(2 * a * b) := by rw [Arithmetic.neg_mul, Arithmetic.neg_mul]
            rw [h1, Arithmetic.neg_mul, Arithmetic.sub_mul, Arithmetic.add_mul,
                Arithmetic.mul_neg (a * a), Arithmetic.mul_neg (b * b), hMul4A]; omega0
          have hId2 : (b * b - a * a) * (2 * a * b * x) - (-2 * a * b) * (2 * a * a * x) =
              r * (-(2 * a * (-b) * x)) := by
            change (b * b - a * a) * (2 * a * b * x) - (-2 * a * b) * (2 * a * a * x) =
              (a * a + b * b) * (-(2 * a * (-b) * x))
            rw [Arithmetic.mul_neg (2 * a) b, Arithmetic.neg_mul (2 * a * b) x]
            have hNN : -(-(2 * a * b * x)) = 2 * a * b * x := by omega0
            have h1 : -2 * a * b = -(2 * a * b) := by rw [Arithmetic.neg_mul, Arithmetic.neg_mul]
            rw [hNN, h1, Arithmetic.neg_mul, Arithmetic.sub_mul, Arithmetic.add_mul, hMul4B]; omega0
          constructor
          · change Q * (b * b - a * a) * (2 * a * a * x) +
                Q * (-2 * a * b) * (2 * a * b * x) = (N * N) * (-(2 * a * a * x))
            rw [Arithmetic.mul_assoc Q (b * b - a * a), Arithmetic.mul_assoc Q (-2 * a * b),
                ← Arithmetic.mul_add Q, hId1, ← Arithmetic.mul_assoc Q r, hQr]
          · change Q * (b * b - a * a) * (2 * a * b * x) -
                Q * (-2 * a * b) * (2 * a * a * x) = (N * N) * (-(2 * a * (-b) * x))
            rw [Arithmetic.mul_assoc Q (b * b - a * a), Arithmetic.mul_assoc Q (-2 * a * b),
                ← Arithmetic.mul_sub Q, hId2, ← Arithmetic.mul_assoc Q r, hQr]
        · -- Non-adjacent distinct gaps: all entries vanish!
          have hVij0 : seifertEntry ci cj = 0 := by
            unfold seifertEntry; rw [ite_eq_right hGap, ite_eq_right hAdj1]
          have hVji0 : seifertEntry cj ci = 0 := by
            unfold seifertEntry; rw [ite_eq_right (fun h => hGap h.symm), ite_eq_right hAdj2]
          have hVijM : seifertEntry ci.mirror cj.mirror = 0 := by
            rw [seifertEntry_mirror_diffGap ci cj hGap, hVij0]
          have hVjiM : seifertEntry cj.mirror ci.mirror = 0 := by
            rw [seifertEntry_mirror_diffGap cj ci (fun h => hGap h.symm), hVji0]
          have hSm : symSeifertEntry ci.mirror cj.mirror = 0 := by
            unfold symSeifertEntry; rw [hVijM, hVjiM]; rfl
          have hS0 : symSeifertEntry ci cj = 0 := by
            unfold symSeifertEntry; rw [hVij0, hVji0]; rfl
          have hKm : skewSeifertEntry ci.mirror cj.mirror = 0 := by
            unfold skewSeifertEntry; rw [hVijM, hVjiM]; rfl
          have hK0 : skewSeifertEntry ci cj = 0 := by
            unfold skewSeifertEntry; rw [hVij0, hVji0]; rfl
          rw [hSm, hS0, hKm, hK0, Int.mul_zero, Int.mul_zero, Int.mul_zero, Int.mul_zero,
              Int.mul_zero, Int.mul_zero]
          exact ⟨by omega0, by omega0⟩
  -- Assemble the congruence `Target = Pᵀ MmCast P`.
  have hCong : ∀ i j : Fin (k + k),
      Target.get i j = sumFinInt (fun r' => sumFinInt (fun c' => P i r' * MmCast.get r' c' * P j c')) := by
    intro i j
    have hRewrite : sumFinInt (fun r' => sumFinInt (fun c' => P i r' * MmCast.get r' c' * P j c')) =
        sumFinInt (fun r' => P i r' * sumFinInt (fun c' => P j c' * MmCast.get r' c')) :=
      sumFinInt_congr (fun r' => by
        rw [← sumFinInt_mul_left]
        exact sumFinInt_congr (fun c' => by
          rw [Arithmetic.mul_assoc (P i r') (MmCast.get r' c') (P j c'),
              Arithmetic.mul_comm (MmCast.get r' c') (P j c')]))
    rw [hRewrite]
    have hBlkLL : ∀ ui vi uj vj sm km : Int,
        (ui * uj + vi * vj) * sm + (vi * uj - ui * vj) * km =
          ui * (uj * sm + vj * (-km)) + vi * (uj * km + vj * sm) := fun ui vi uj vj sm km => by
      rw [Arithmetic.add_mul, Arithmetic.sub_mul, Arithmetic.mul_add, Arithmetic.mul_add,
          Arithmetic.mul_neg vj km, Arithmetic.mul_neg ui (vj * km),
          ← Arithmetic.mul_assoc ui uj sm, ← Arithmetic.mul_assoc ui vj km,
          ← Arithmetic.mul_assoc vi uj km, ← Arithmetic.mul_assoc vi vj sm]
      omega0
    have hBlkLR : ∀ ui vi uj vj sm km : Int,
        -((ui * uj + vi * vj) * km - (vi * uj - ui * vj) * sm) =
          ui * ((-vj) * sm + uj * (-km)) + vi * ((-vj) * km + uj * sm) := fun ui vi uj vj sm km => by
      rw [Arithmetic.add_mul, Arithmetic.sub_mul, Arithmetic.mul_add, Arithmetic.mul_add,
          Arithmetic.neg_mul vj sm, Arithmetic.neg_mul vj km, Arithmetic.mul_neg uj km,
          Arithmetic.mul_neg ui (vj * sm), Arithmetic.mul_neg ui (uj * km),
          Arithmetic.mul_neg vi (vj * km),
          ← Arithmetic.mul_assoc ui vj sm, ← Arithmetic.mul_assoc ui uj km,
          ← Arithmetic.mul_assoc vi vj km, ← Arithmetic.mul_assoc vi uj sm]
      omega0
    have hBlkRL : ∀ ui vi uj vj sm km : Int,
        (ui * uj + vi * vj) * km - (vi * uj - ui * vj) * sm =
          (-vi) * (uj * sm + vj * (-km)) + ui * (uj * km + vj * sm) := fun ui vi uj vj sm km => by
      rw [Arithmetic.add_mul, Arithmetic.sub_mul, Arithmetic.mul_add, Arithmetic.mul_add,
          Arithmetic.mul_neg vj km, Arithmetic.neg_mul vi (uj * sm),
          Arithmetic.neg_mul vi (-(vj * km)), Arithmetic.mul_neg vi (vj * km),
          ← Arithmetic.mul_assoc vi uj sm, ← Arithmetic.mul_assoc vi vj km,
          ← Arithmetic.mul_assoc ui uj km, ← Arithmetic.mul_assoc ui vj sm]
      omega0
    have hBlkRR : ∀ ui vi uj vj sm km : Int,
        (ui * uj + vi * vj) * sm + (vi * uj - ui * vj) * km =
          (-vi) * ((-vj) * sm + uj * (-km)) + ui * ((-vj) * km + uj * sm) := fun ui vi uj vj sm km => by
      rw [Arithmetic.add_mul, Arithmetic.sub_mul, Arithmetic.mul_add, Arithmetic.mul_add,
          Arithmetic.neg_mul vj sm, Arithmetic.neg_mul vj km, Arithmetic.mul_neg uj km,
          Arithmetic.neg_mul_neg vi (vj * sm), Arithmetic.neg_mul_neg vi (uj * km),
          Arithmetic.mul_neg ui (vj * km),
          ← Arithmetic.mul_assoc vi vj sm, ← Arithmetic.mul_assoc vi uj km,
          ← Arithmetic.mul_assoc ui vj km, ← Arithmetic.mul_assoc ui uj sm]
      omega0
    by_cases hi : i.val < k <;> by_cases hj : j.val < k
    · let i' : Fin k := ⟨i.val, hi⟩
      let j' : Fin k := ⟨j.val, hj⟩
      have hiEq : i = ⟨i'.val, Nat.lt_of_lt_of_le i'.isLt (Nat.le_add_right _ _)⟩ := rfl
      have hjEq : j = ⟨j'.val, Nat.lt_of_lt_of_le j'.isLt (Nat.le_add_right _ _)⟩ := rfl
      rw [hiEq, hjEq, hSumRowL i', hSumRowL j', hSumRowL j']
      have ⟨hLL, hLR, hRL, hRR⟩ := hMmBlock i' j'
      rw [hLL, hLR, hRL, hRR]
      rw [IntMat.get_scale, IntMat.get_neg, tristramLevineBlockMatrix,
          get_hermitianBlock_ll, IntMat.get_scale]
      unfold symSeifertMatrix; rw [IntMat.get_ofFn]
      rw [← (hPairId i' j').1]
      exact hBlkLL _ _ _ _ _ _
    · let i' : Fin k := ⟨i.val, hi⟩
      let j' : Fin k := ⟨j.val - k, by have := j.isLt; omega0⟩
      have hiEq : i = ⟨i'.val, Nat.lt_of_lt_of_le i'.isLt (Nat.le_add_right _ _)⟩ := rfl
      have hjEq : j = ⟨k + j'.val, Nat.add_lt_add_left j'.isLt k⟩ :=
        Fin.ext (show j.val = k + (j.val - k) by omega0)
      rw [hiEq, hjEq, hSumRowL i', hSumRowR j', hSumRowR j']
      have ⟨hLL, hLR, hRL, hRR⟩ := hMmBlock i' j'
      rw [hLL, hLR, hRL, hRR]
      rw [IntMat.get_scale, IntMat.get_neg, tristramLevineBlockMatrix,
          get_hermitianBlock_lr, IntMat.get_scale]
      unfold seifertSkewMatrix; rw [IntMat.get_ofFn]
      have hNegTarget : (N * N) * -(-(2 * a * (-b) * skewSeifertEntry (cs[i'.val]'i'.isLt) (cs[j'.val]'j'.isLt))) =
          -((N * N) * -(2 * a * (-b) * skewSeifertEntry (cs[i'.val]'i'.isLt) (cs[j'.val]'j'.isLt))) :=
        Arithmetic.mul_neg _ _
      rw [hNegTarget, ← (hPairId i' j').2]
      exact hBlkLR _ _ _ _ _ _
    · let i' : Fin k := ⟨i.val - k, by have := i.isLt; omega0⟩
      let j' : Fin k := ⟨j.val, hj⟩
      have hiEq : i = ⟨k + i'.val, Nat.add_lt_add_left i'.isLt k⟩ :=
        Fin.ext (show i.val = k + (i.val - k) by omega0)
      have hjEq : j = ⟨j'.val, Nat.lt_of_lt_of_le j'.isLt (Nat.le_add_right _ _)⟩ := rfl
      rw [hiEq, hjEq, hSumRowR i', hSumRowL j', hSumRowL j']
      have ⟨hLL, hLR, hRL, hRR⟩ := hMmBlock i' j'
      rw [hLL, hLR, hRL, hRR]
      rw [IntMat.get_scale, IntMat.get_neg, tristramLevineBlockMatrix,
          get_hermitianBlock_rl, IntMat.get_scale]
      unfold seifertSkewMatrix; rw [IntMat.get_ofFn]
      rw [← (hPairId i' j').2]
      exact hBlkRL _ _ _ _ _ _
    · let i' : Fin k := ⟨i.val - k, by have := i.isLt; omega0⟩
      let j' : Fin k := ⟨j.val - k, by have := j.isLt; omega0⟩
      have hiEq : i = ⟨k + i'.val, Nat.add_lt_add_left i'.isLt k⟩ :=
        Fin.ext (show i.val = k + (i.val - k) by omega0)
      have hjEq : j = ⟨k + j'.val, Nat.add_lt_add_left j'.isLt k⟩ :=
        Fin.ext (show j.val = k + (j.val - k) by omega0)
      rw [hiEq, hjEq, hSumRowR i', hSumRowR j', hSumRowR j']
      have ⟨hLL, hLR, hRL, hRR⟩ := hMmBlock i' j'
      rw [hLL, hLR, hRL, hRR]
      rw [IntMat.get_scale, IntMat.get_neg, tristramLevineBlockMatrix,
          get_hermitianBlock_rr, IntMat.get_scale]
      unfold symSeifertMatrix; rw [IntMat.get_ofFn]
      rw [← (hPairId i' j').1]
      exact hBlkRR _ _ _ _ _ _
  -- Combine congruence, positive scaling, negation, and conjugation symmetry!
  have hFinal : sylvesterInertia (tristramLevineBlockMatrix a b (Markov.mirror c)) =
      (sylvesterInertia (tristramLevineBlockMatrix a b c)).flip := by
    rw [hCastIn,
        ← sylvesterInertia_congruent MmCast Target hMmCastSym hTargetSym P hInjP hCong,
        sylvesterInertia_scale_pos (N * N) hN2Pos (tristramLevineBlockMatrix a (-b) c).neg
          (fun i j => by rw [IntMat.get_neg, IntMat.get_neg, isSymmetric_tristramLevineBlockMatrix a (-b) c i j]),
        sylvesterInertia_neg _ (isSymmetric_tristramLevineBlockMatrix a (-b) c)]
    have hNegB : sylvesterInertia (tristramLevineBlockMatrix a (-b) c) =
        sylvesterInertia (tristramLevineBlockMatrix a b c) := by
      unfold tristramLevineBlockMatrix
      have hNeg : (seifertSkewMatrix c).scale (2 * a * (-b)) =
          ((seifertSkewMatrix c).scale (2 * a * b)).neg :=
        IntMat.ext (fun i j => by
          rw [IntMat.get_scale, IntMat.get_neg, IntMat.get_scale,
              Arithmetic.mul_neg (2 * a) b, Arithmetic.neg_mul])
      rw [hNeg, sylvesterInertia_hermitianBlock_conj _ _
            (isSymmetric_scale (2 * a * a) (isSymmetric_symSeifertMatrix c))
            (isSkewSymmetric_scale (2 * a * b) (isSkewSymmetric_seifertSkewMatrix c))]
    rw [hNegB]
  unfold tristramLevineInertia
  rw [hFinal]
  rfl

/-- **General rational Tristram–Levine mirror antisymmetry and nullity invariance**:
for every braid closure `c` and every rational parameter `(a, b)`,
`tristramLevineSignature a b (Markov.mirror c) = -tristramLevineSignature a b c` and
`tristramLevineNullity a b (Markov.mirror c) = tristramLevineNullity a b c`. -/
theorem tristramLevine_mirror (a b : Int) (c : Closure) :
    tristramLevineSignature a b (Markov.mirror c) = -tristramLevineSignature a b c ∧
    tristramLevineNullity a b (Markov.mirror c) = tristramLevineNullity a b c := by
  unfold tristramLevineSignature tristramLevineNullity
  rw [tristramLevineInertia_mirror a b c]
  unfold Inertia.flip
  dsimp only
  exact ⟨by omega0, rfl⟩

end

end Purelib.Topology.Knot.Invariants.TristramLevine
