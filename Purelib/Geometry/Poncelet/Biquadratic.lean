module

public import Mathlib.Algebra.Ring.Defs
public import Purelib.Algebra.Field.ExplicitField
import Purelib.Algebra.Group.Negation
public import Purelib.Curves.Elliptic.Weierstrass
public import Purelib.Curves.Elliptic.Isomorphism
public import Purelib.Geometry.Projective.Plane.Basic
public import Purelib.Geometry.Projective.Plane.Conic
public import Purelib.Geometry.Projective.Plane.Parametrization
public import Purelib.Geometry.Poncelet.Flags
public import Purelib.Geometry.Poncelet.PencilCubic
public import Purelib.LinearAlgebra.Coordinates3.Vector
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Biquadratic incidence reduction to 3-parameter Weierstrass elliptic curves

Connects Poncelet flags `PonceletFlag C D` to `(2, 2)`-biquadratic flags `BiqFlag H` on
`ℙ¹(K) × ℙ¹(K)` via anchored conic parametrizations (`H = M_Lᵀ M_P`, `H₀₀ = 0`), applies the
Möbius alignment `T` (when `H₀₁ ≠ 0`) to obtain the 6-parameter chart `BiqChart K`
(`H̃ = [[0, 1, 0], [a₂, a₁, a₀], [b₂, b₁, b₀]]`), proves the exact 6-variable scaling isomorphism
`(biqCurve, biqQ1) = (chartPencilCurve, chartPencilPoint).scale u` in both `a₀ ≠ 0` and `a₀ = 0`
branches, and constructs the explicit injective elliptic-curve map `BiqChart.toElliptic` with
congruence (`toElliptic_congr`) and injectivity (`toElliptic_injective`) certificates.
-/

namespace Purelib.Geometry.Poncelet

open Purelib.Algebra.Field (ExplicitField)
open Purelib.Curves.Elliptic (WeierstrassCurve Point cubicDisc)
open Purelib.Geometry.Projective.Plane
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vec3

open Purelib.Algebra.Group in
attribute [local instance high] Negation.subNegZeroMonoid

attribute [local instance high] SubNegMonoid.toNeg

public section

variable {K : Type*} [ExplicitField K]

/-! ## Projective line `ℙ¹(K)` and branch-minimal quadratic root swap -/

set_option genInjectivity false in
/-- A quotient-free point `[u₀ : u₁]` on the projective line `ℙ¹(K)`. -/
structure P1Point (K : Type*) [ExplicitField K] where
  /-- First homogeneous coordinate `u₀`. -/ u0 : K
  /-- Second homogeneous coordinate `u₁`. -/ u1 : K
  /-- Nonzero witness `u₀ ≠ 0 ∨ u₁ ≠ 0`. -/ nonzero : u0 ≠ 0 ∨ u1 ≠ 0

constructive_injectivity P1Point

namespace P1Point

/-- Projective equality `[u₀ : u₁] = [v₀ : v₁]` on `ℙ¹(K)`, defined by `u₀ v₁ = u₁ v₀`. -/
@[expose] def Eq (p q : P1Point K) : Prop :=
  p.u0 * q.u1 = p.u1 * q.u0

/-- Reflexivity of `P1Point.Eq`. -/
theorem eq_refl (p : P1Point K) : p.Eq p := by
  unfold Eq; ring1

/-- Symmetry of `P1Point.Eq`. -/
theorem eq_symm {p q : P1Point K} (h : p.Eq q) : q.Eq p := by
  unfold Eq at h ⊢; rw [mul_comm q.u0 p.u1, mul_comm q.u1 p.u0]; exact h.symm

/-- Transitivity of `P1Point.Eq`. -/
theorem eq_trans {p q r : P1Point K} (h1 : p.Eq q) (h2 : q.Eq r) : p.Eq r := by
  unfold Eq at h1 h2 ⊢
  rcases q.nonzero with hq0 | hq1
  · apply ExplicitField.eq_of_mul_eq_mul_right hq0
    calc p.u0 * r.u1 * q.u0 = p.u0 * (q.u0 * r.u1) := by ring1
      _ = p.u0 * (q.u1 * r.u0) := by rw [h2]
      _ = (p.u0 * q.u1) * r.u0 := by ring1
      _ = (p.u1 * q.u0) * r.u0 := by rw [h1]
      _ = p.u1 * r.u0 * q.u0 := by ring1
  · apply ExplicitField.eq_of_mul_eq_mul_right hq1
    calc p.u0 * r.u1 * q.u1 = (p.u0 * q.u1) * r.u1 := by ring1
      _ = (p.u1 * q.u0) * r.u1 := by rw [h1]
      _ = p.u1 * (q.u0 * r.u1) := by ring1
      _ = p.u1 * (q.u1 * r.u0) := by rw [h2]
      _ = p.u1 * r.u0 * q.u1 := by ring1

/-- Homogeneous proportionality characterization of `P1Point.Eq`. -/
theorem eq_iff_exists_scale [DecidableEq K] (p q : P1Point K) :
    p.Eq q ↔ ∃ c : K, c ≠ 0 ∧ p.u0 = c * q.u0 ∧ p.u1 = c * q.u1 := by
  constructor
  · intro h
    unfold Eq at h
    rcases q.nonzero with hq0 | hq1
    · have hp0 : p.u0 ≠ 0 := by
        intro hp0
        rw [hp0, zero_mul] at h
        have hp1 : p.u1 = 0 := ExplicitField.eq_zero_of_mul_eq_zero_left hq0 (by rw [mul_comm]; exact h.symm)
        rcases p.nonzero with h0 | h1
        · exact h0 hp0
        · exact h1 hp1
      refine ⟨p.u0 / q.u0, ExplicitField.div_ne_zero hp0 hq0, ?_, ?_⟩
      · exact (ExplicitField.div_mul_cancel p.u0 hq0).symm
      · apply ExplicitField.eq_of_mul_eq_mul_right hq0
        calc p.u1 * q.u0 = p.u0 * q.u1 := h.symm
          _ = (p.u0 / q.u0 * q.u0) * q.u1 := by rw [ExplicitField.div_mul_cancel _ hq0]
          _ = p.u0 / q.u0 * q.u1 * q.u0 := by ring1
    · have hp1 : p.u1 ≠ 0 := by
        intro hp1
        rw [hp1, zero_mul] at h
        have hp0 : p.u0 = 0 := ExplicitField.eq_zero_of_mul_eq_zero_left hq1 (by rw [mul_comm]; exact h)
        rcases p.nonzero with h0 | h1
        · exact h0 hp0
        · exact h1 hp1
      refine ⟨p.u1 / q.u1, ExplicitField.div_ne_zero hp1 hq1, ?_, ?_⟩
      · apply ExplicitField.eq_of_mul_eq_mul_right hq1
        calc p.u0 * q.u1 = p.u1 * q.u0 := h
          _ = (p.u1 / q.u1 * q.u1) * q.u0 := by rw [ExplicitField.div_mul_cancel _ hq1]
          _ = p.u1 / q.u1 * q.u0 * q.u1 := by ring1
      · exact (ExplicitField.div_mul_cancel p.u1 hq1).symm
  · rintro ⟨c, _, h0, h1⟩
    unfold Eq; rw [h0, h1]; ring1

/-- Veronese vector `(u₀², u₀ u₁, u₁²)` of a projective line point `p`. -/
@[expose] def veronese (p : P1Point K) : Vec3 K :=
  ⟨p.u0 ^ 2, p.u0 * p.u1, p.u1 ^ 2⟩

/-- `P1Point.Eq` implies projective equality of Veronese vectors. -/
theorem projEq_veronese_of_eq [DecidableEq K] {p q : P1Point K} (h : p.Eq q) :
    ProjEq p.veronese q.veronese := by
  rcases (eq_iff_exists_scale p q).mp h with ⟨c, hc, h0, h1⟩
  refine ⟨c ^ 2, ExplicitField.square_nonzero_of_nonzero hc, ?_⟩
  unfold veronese Vec3.scale
  rw [h0, h1]
  exact Vec3.ext (by ring1) (by ring1) (by ring1)

/-- Conversely, projective equality of Veronese vectors implies `P1Point.Eq`. -/
theorem eq_of_projEq_veronese [DecidableEq K] {p q : P1Point K} (h : ProjEq p.veronese q.veronese) :
    p.Eq q := by
  rcases h with ⟨c, hc, hVec⟩
  have ht : p.u0 ^ 2 = c * q.u0 ^ 2 := congrArg Vec3.t hVec
  have hr : p.u0 * p.u1 = c * (q.u0 * q.u1) := congrArg Vec3.r hVec
  have hs : p.u1 ^ 2 = c * q.u1 ^ 2 := congrArg Vec3.s hVec
  have hSq : (p.u0 * q.u1 - p.u1 * q.u0) ^ 2 = 0 := by
    calc (p.u0 * q.u1 - p.u1 * q.u0) ^ 2
        = p.u0 ^ 2 * q.u1 ^ 2 - 2 * (p.u0 * p.u1) * (q.u0 * q.u1) + p.u1 ^ 2 * q.u0 ^ 2 := by ring1
      _ = (c * q.u0 ^ 2) * q.u1 ^ 2 - 2 * (c * (q.u0 * q.u1)) * (q.u0 * q.u1) +
            (c * q.u1 ^ 2) * q.u0 ^ 2 := by rw [ht, hr, hs]
      _ = 0 := by ring1
  have hDiff : p.u0 * q.u1 - p.u1 * q.u0 = 0 := by
    by_cases h0 : p.u0 * q.u1 - p.u1 * q.u0 = 0
    · exact h0
    · exact False.elim (ExplicitField.square_nonzero_of_nonzero h0 hSq)
  unfold Eq
  calc p.u0 * q.u1 = (p.u0 * q.u1 - p.u1 * q.u0) + p.u1 * q.u0 := by ring1
    _ = 0 + p.u1 * q.u0 := by rw [hDiff]
    _ = p.u1 * q.u0 := by ring1

end P1Point

/-- Branch-minimal other root of a nondegenerate homogeneous quadratic
`A x² + B x y + C y² = 0` given one root `p = [x : y]`. -/
@[expose] def quadOtherRoot [DecidableEq K] (A B C : K) (hNZ : A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0)
    (p : P1Point K) (hRoot : A * p.u0 ^ 2 + B * p.u0 * p.u1 + C * p.u1 ^ 2 = 0) : P1Point K :=
  if hx : p.u0 ≠ 0 then
    ⟨-(C * p.u0), B * p.u0 + C * p.u1, by
      by_cases hC : C = 0
      · right
        rw [hC]
        have hSimp : B * p.u0 + 0 * p.u1 = B * p.u0 := by ring1
        rw [hSimp]
        intro hB0
        have hB : B = 0 := ExplicitField.eq_zero_of_mul_eq_zero_right hx hB0
        rw [hB, hC] at hRoot
        have hA0 : A * p.u0 ^ 2 = 0 := by
          calc A * p.u0 ^ 2 = A * p.u0 ^ 2 + 0 * p.u0 * p.u1 + 0 * p.u1 ^ 2 := by ring1
            _ = 0 := hRoot
        have hA : A = 0 :=
          ExplicitField.eq_zero_of_mul_eq_zero_right (ExplicitField.square_nonzero_of_nonzero hx) hA0
        rcases hNZ with ha | hb | hc
        · exact ha hA
        · exact hb hB
        · exact hc hC
      · left; exact ExplicitField.neg_ne_zero_of_ne_zero (ExplicitField.mul_ne_zero hC hx)⟩
  else
    ⟨B, -A, by
      have hx0 : p.u0 = 0 := by
        by_cases h0 : p.u0 = 0
        · exact h0
        · exact False.elim (hx h0)
      have hy : p.u1 ≠ 0 := by
        rcases p.nonzero with h0 | h1
        · exact False.elim (hx h0)
        · exact h1
      rw [hx0] at hRoot
      have hC0 : C * p.u1 ^ 2 = 0 := by
        calc C * p.u1 ^ 2 = A * 0 ^ 2 + B * 0 * p.u1 + C * p.u1 ^ 2 := by ring1
          _ = 0 := hRoot
      have hC : C = 0 :=
        ExplicitField.eq_zero_of_mul_eq_zero_right (ExplicitField.square_nonzero_of_nonzero hy) hC0
      rcases hNZ with ha | hb | hc
      · exact Or.inr (ExplicitField.neg_ne_zero_of_ne_zero ha)
      · exact Or.inl hb
      · exact False.elim (hc hC)⟩

/-- `quadOtherRoot` satisfies the same quadratic equation `A x'² + B x' y' + C y'² = 0`. -/
theorem quadOtherRoot_root [DecidableEq K] (A B C : K) (hNZ : A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0)
    (p : P1Point K) (hRoot : A * p.u0 ^ 2 + B * p.u0 * p.u1 + C * p.u1 ^ 2 = 0) :
    let q := quadOtherRoot A B C hNZ p hRoot
    A * q.u0 ^ 2 + B * q.u0 * q.u1 + C * q.u1 ^ 2 = 0 := by
  dsimp only [quadOtherRoot]
  by_cases hx : p.u0 ≠ 0
  · rw [dite_eq_left hx]
    dsimp only
    calc A * (-(C * p.u0)) ^ 2 + B * -(C * p.u0) * (B * p.u0 + C * p.u1) + C * (B * p.u0 + C * p.u1) ^ 2
        = C ^ 2 * (A * p.u0 ^ 2 + B * p.u0 * p.u1 + C * p.u1 ^ 2) := by ring1
      _ = C ^ 2 * 0 := by rw [hRoot]
      _ = 0 := by ring1
  · rw [dite_eq_right hx]
    dsimp only
    have hx0 : p.u0 = 0 := by
      by_cases h0 : p.u0 = 0
      · exact h0
      · exact False.elim (hx h0)
    have hy : p.u1 ≠ 0 := by
      rcases p.nonzero with h0 | h1
      · exact False.elim (hx h0)
      · exact h1
    rw [hx0] at hRoot
    have hC0 : C * p.u1 ^ 2 = 0 := by
      calc C * p.u1 ^ 2 = A * 0 ^ 2 + B * 0 * p.u1 + C * p.u1 ^ 2 := by ring1
        _ = 0 := hRoot
    have hC : C = 0 :=
      ExplicitField.eq_zero_of_mul_eq_zero_right (ExplicitField.square_nonzero_of_nonzero hy) hC0
    rw [hC]; ring1

/-- Uniqueness of the two roots of `A x² + B x y + C y² = 0`: every root `r` is projectively equal
to either `p` or `quadOtherRoot A B C hNZ p hRoot`. -/
theorem quadOtherRoot_unique [DecidableEq K] (A B C : K) (hNZ : A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0)
    {p r : P1Point K}
    (hp : A * p.u0 ^ 2 + B * p.u0 * p.u1 + C * p.u1 ^ 2 = 0)
    (hr : A * r.u0 ^ 2 + B * r.u0 * r.u1 + C * r.u1 ^ 2 = 0) :
    r.Eq p ∨ r.Eq (quadOtherRoot A B C hNZ p hp) := by
  by_cases hEq : r.u0 * p.u1 = r.u1 * p.u0
  · exact Or.inl hEq
  · right
    have hDet : r.u0 * p.u1 - r.u1 * p.u0 ≠ 0 := ExplicitField.sub_ne_zero_of_ne hEq
    dsimp only [quadOtherRoot]
    by_cases hx : p.u0 ≠ 0
    · rw [dite_eq_left hx]
      unfold P1Point.Eq; dsimp only
      -- (r.u0 * p.u1 - r.u1 * p.u0) * (r.u0 * (B p.u0 + C p.u1) + r.u1 * C p.u0) = ...
      have hProd : (r.u0 * p.u1 - r.u1 * p.u0) *
          (r.u0 * (B * p.u0 + C * p.u1) - r.u1 * -(C * p.u0)) = 0 := by
        calc (r.u0 * p.u1 - r.u1 * p.u0) * (r.u0 * (B * p.u0 + C * p.u1) - r.u1 * -(C * p.u0))
            = r.u0 ^ 2 * (A * p.u0 ^ 2 + B * p.u0 * p.u1 + C * p.u1 ^ 2) -
              p.u0 ^ 2 * (A * r.u0 ^ 2 + B * r.u0 * r.u1 + C * r.u1 ^ 2) := by ring1
          _ = r.u0 ^ 2 * 0 - p.u0 ^ 2 * 0 := by rw [hp, hr]
          _ = 0 := by ring1
      have h0 := ExplicitField.eq_zero_of_mul_eq_zero_left hDet hProd
      calc r.u0 * (B * p.u0 + C * p.u1)
          = (r.u0 * (B * p.u0 + C * p.u1) - r.u1 * -(C * p.u0)) + r.u1 * -(C * p.u0) := by ring1
        _ = 0 + r.u1 * -(C * p.u0) := by rw [h0]
        _ = r.u1 * -(C * p.u0) := by ring1
    · rw [dite_eq_right hx]
      unfold P1Point.Eq; dsimp only
      have hx0 : p.u0 = 0 := by
        by_cases h0 : p.u0 = 0
        · exact h0
        · exact False.elim (hx h0)
      have hy : p.u1 ≠ 0 := by
        rcases p.nonzero with h0 | h1
        · exact False.elim (hx h0)
        · exact h1
      rw [hx0] at hp hDet
      have hC0 : C * p.u1 ^ 2 = 0 := by
        calc C * p.u1 ^ 2 = A * 0 ^ 2 + B * 0 * p.u1 + C * p.u1 ^ 2 := by ring1
          _ = 0 := hp
      have hC : C = 0 :=
        ExplicitField.eq_zero_of_mul_eq_zero_right (ExplicitField.square_nonzero_of_nonzero hy) hC0
      have hr0 : r.u0 ≠ 0 := by
        intro h0; apply hDet; rw [h0]; ring1
      rw [hC] at hr
      have hFac : r.u0 * (A * r.u0 + B * r.u1) = 0 := by
        calc r.u0 * (A * r.u0 + B * r.u1) = A * r.u0 ^ 2 + B * r.u0 * r.u1 + 0 * r.u1 ^ 2 := by ring1
          _ = 0 := hr
      have hLin := ExplicitField.eq_zero_of_mul_eq_zero_left hr0 hFac
      calc r.u0 * -A = -(A * r.u0 + B * r.u1) + r.u1 * B := by ring1
        _ = -0 + r.u1 * B := by rw [hLin]
        _ = r.u1 * B := by ring1

/-- Fixed-point characterization: `quadOtherRoot` equals `p` iff `B² - 4 A C = 0`. -/
theorem quadOtherRoot_fixed_iff [DecidableEq K] (A B C : K) (hNZ : A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0)
    (p : P1Point K) (hRoot : A * p.u0 ^ 2 + B * p.u0 * p.u1 + C * p.u1 ^ 2 = 0) :
    (quadOtherRoot A B C hNZ p hRoot).Eq p ↔ B ^ 2 - 4 * A * C = 0 := by
  dsimp only [quadOtherRoot]
  by_cases hx : p.u0 ≠ 0
  · rw [dite_eq_left hx]
    unfold P1Point.Eq; dsimp only
    -- -(C p.u0) * p.u1 = (B p.u0 + C p.u1) * p.u0  ↔  p.u0 * (B p.u0 + 2 C p.u1) = 0
    have hId : (B * p.u0 + 2 * C * p.u1) ^ 2 = (B ^ 2 - 4 * A * C) * p.u0 ^ 2 := by
      calc (B * p.u0 + 2 * C * p.u1) ^ 2
          = (B ^ 2 - 4 * A * C) * p.u0 ^ 2 + 4 * C * (A * p.u0 ^ 2 + B * p.u0 * p.u1 + C * p.u1 ^ 2) := by ring1
        _ = (B ^ 2 - 4 * A * C) * p.u0 ^ 2 + 4 * C * 0 := by rw [hRoot]
        _ = (B ^ 2 - 4 * A * C) * p.u0 ^ 2 := by ring1
    constructor
    · intro hEq
      have hLin : B * p.u0 + 2 * C * p.u1 = 0 := by
        apply ExplicitField.eq_zero_of_mul_eq_zero_left hx
        calc p.u0 * (B * p.u0 + 2 * C * p.u1)
            = (B * p.u0 + C * p.u1) * p.u0 - -(C * p.u0) * p.u1 := by ring1
          _ = -(C * p.u0) * p.u1 - -(C * p.u0) * p.u1 := by rw [← hEq]
          _ = 0 := by ring1
      rw [hLin] at hId
      have h0 : (B ^ 2 - 4 * A * C) * p.u0 ^ 2 = 0 := by
        calc _ = (0 : K) ^ 2 := hId.symm
          _ = 0 := by ring1
      exact ExplicitField.eq_zero_of_mul_eq_zero_right (ExplicitField.square_nonzero_of_nonzero hx) h0
    · intro hDisc
      rw [hDisc, zero_mul] at hId
      have hLin : B * p.u0 + 2 * C * p.u1 = 0 := by
        by_cases h0 : B * p.u0 + 2 * C * p.u1 = 0
        · exact h0
        · exact False.elim (ExplicitField.square_nonzero_of_nonzero h0 hId)
      calc -(C * p.u0) * p.u1 = (B * p.u0 + C * p.u1) * p.u0 - p.u0 * (B * p.u0 + 2 * C * p.u1) := by ring1
        _ = (B * p.u0 + C * p.u1) * p.u0 - p.u0 * 0 := by rw [hLin]
        _ = (B * p.u0 + C * p.u1) * p.u0 := by ring1
  · rw [dite_eq_right hx]
    unfold P1Point.Eq; dsimp only
    have hx0 : p.u0 = 0 := by
      by_cases h0 : p.u0 = 0
      · exact h0
      · exact False.elim (hx h0)
    have hy : p.u1 ≠ 0 := by
      rcases p.nonzero with h0 | h1
      · exact False.elim (hx h0)
      · exact h1
    rw [hx0] at hRoot ⊢
    have hC0 : C * p.u1 ^ 2 = 0 := by
      calc C * p.u1 ^ 2 = A * 0 ^ 2 + B * 0 * p.u1 + C * p.u1 ^ 2 := by ring1
        _ = 0 := hRoot
    have hC : C = 0 :=
      ExplicitField.eq_zero_of_mul_eq_zero_right (ExplicitField.square_nonzero_of_nonzero hy) hC0
    rw [hC]
    constructor
    · intro hEq
      have hB : B = 0 := ExplicitField.eq_zero_of_mul_eq_zero_right hy (by rw [hEq]; ring1)
      rw [hB]; ring1
    · intro hDisc
      have hB2 : B ^ 2 = 0 := by
        calc B ^ 2 = B ^ 2 - 4 * A * 0 := by ring1
          _ = 0 := hDisc
      have hB : B = 0 := by
        by_cases h0 : B = 0
        · exact h0
        · exact False.elim (ExplicitField.square_nonzero_of_nonzero h0 hB2)
      rw [hB]; ring1

/-! ## Bridge between `ConicParam` root swap and `otherPoint` -/

/-- The incidence quadratic of a line `ℓ` against a parametrized conic `cp`:
`ℓ · cp.evalVec u₀ u₁ = A u₀² + B u₀ u₁ + C u₁²` where `(A, B, C) = M_Pᵀ ℓ`. -/
private theorem conicParam_line_disc_eq {C : SmoothConic K}
    (cp : ConicParam C) (ℓ : Vec3 K) :
    let v := cp.mat.transpose.mulVec ℓ
    (2 * cp.alpha ^ 2) * (v.r ^ 2 - 4 * v.t * v.s) =
      -(2 * cp.mat.det ^ 2 * C.mat.adj.qform ℓ) := by
  -- Use adj(M_Pᵀ A M_P) = adj(α J_std) = α² J_std.adj!
  -- Multiply on left by M_P and right by M_Pᵀ: det(M_P)² adj(A) = α² M_P J_std.adj M_Pᵀ!
  -- Evaluate qform on ℓ: det(M_P)² (ℓᵀ adj(A) ℓ) = α² (M_Pᵀ ℓ)ᵀ J_std.adj (M_Pᵀ ℓ)!
  have hCong : cp.mat.transpose.mul (C.mat.toMat3.mul cp.mat) =
      Mat3.scale cp.alpha (stdConicJ K).toMat3 := by
    rw [← Sym3.congruence_toMat3, ← Sym3.scale_toMat3]
    exact congrArg Sym3.toMat3 cp.congruence_eq
  have hAdj := congrArg Mat3.adj hCong
  rw [Mat3.adj_mul_rev, Mat3.adj_mul_rev, Mat3.adj_transpose, Mat3.adj_scale,
    Sym3.toMat3_adj, Sym3.toMat3_adj] at hAdj
  have hMulLR := congrArg (fun X => cp.mat.mul (X.mul cp.mat.transpose)) hAdj
  have hLHS : cp.mat.mul (((cp.mat.adj.mul C.mat.adj.toMat3).mul cp.mat.adj.transpose).mul cp.mat.transpose) =
      Mat3.scale (cp.mat.det ^ 2) C.mat.adj.toMat3 := by
    rw [Mat3.mul_assoc cp.mat.adj, Mat3.mul_assoc cp.mat.adj,
      ← Mat3.mul_assoc cp.mat cp.mat.adj, Mat3.mul_adj, Mat3.scale_mul, Mat3.one_mul,
      Mat3.mul_assoc C.mat.adj.toMat3, Mat3.adj_transpose_mul_transpose,
      Mat3.mul_scale, Mat3.mul_one, Mat3.scale_scale]
    congr 1; ring1
  have hRHS : cp.mat.mul ((Mat3.scale (cp.alpha ^ 2) (stdConicJ K).adj.toMat3).mul cp.mat.transpose) =
      Mat3.scale (cp.alpha ^ 2) (cp.mat.mul ((stdConicJ K).adj.toMat3.mul cp.mat.transpose)) := by
    rw [Mat3.scale_mul, Mat3.mul_scale]
  rw [hLHS, hRHS] at hMulLR
  -- Evaluate dot(ℓ, _ * ℓ) on both sides!
  have hDot := congrArg (fun M => Vec3.dot ℓ (M.mulVec ℓ)) hMulLR
  have hDotScale : ∀ (c : K) (M : Mat3 K), Vec3.dot ℓ ((Mat3.scale c M).mulVec ℓ) = c * Vec3.dot ℓ (M.mulVec ℓ) := by
    intro c M; unfold Mat3.scale Mat3.mulVec Vec3.dot; ring1
  rw [hDotScale, hDotScale] at hDot
  -- LHS is cp.mat.det^2 * C.mat.adj.qform ℓ; RHS is cp.alpha^2 * qform(stdConicJ.adj, cp.matᵀ ℓ)!
  have hRHSv : Vec3.dot ℓ ((cp.mat.mul ((stdConicJ K).adj.toMat3.mul cp.mat.transpose)).mulVec ℓ) =
      (stdConicJ K).adj.qform (cp.mat.transpose.mulVec ℓ) := by
    rw [Mat3.mulVec_mul, Mat3.dot_mulVec, Mat3.mulVec_mul, Sym3.toMat3_mulVec]
    rfl
  rw [hRHSv] at hDot
  have hQuadJ : (stdConicJ K).adj.qform (cp.mat.transpose.mulVec ℓ) =
      -((cp.mat.transpose.mulVec ℓ).r ^ 2 - 4 * (cp.mat.transpose.mulVec ℓ).t * (cp.mat.transpose.mulVec ℓ).s) := by
    unfold stdConicJ Sym3.adj Sym3.qform Sym3.bform Sym3.mulVec Vec3.dot
    ring1
  rw [hQuadJ] at hDot
  have hDotL : Vec3.dot ℓ (C.mat.adj.toMat3.mulVec ℓ) = C.mat.adj.qform ℓ := rfl
  rw [hDotL] at hDot
  dsimp only
  calc 2 * cp.alpha ^ 2 * ((cp.mat.transpose.mulVec ℓ).r ^ 2 -
        4 * (cp.mat.transpose.mulVec ℓ).t * (cp.mat.transpose.mulVec ℓ).s)
      = -(2 * (cp.alpha ^ 2 * -((cp.mat.transpose.mulVec ℓ).r ^ 2 -
          4 * (cp.mat.transpose.mulVec ℓ).t * (cp.mat.transpose.mulVec ℓ).s))) := by ring1
    _ = -(2 * (cp.mat.det ^ 2 * C.mat.adj.qform ℓ)) := by rw [← hDot]
    _ = -(2 * cp.mat.det ^ 2 * C.mat.adj.qform ℓ) := by ring1

/-- Exact correspondence between `quadOtherRoot` on `ℙ¹(K)` and `otherPoint` on `C`. -/
private theorem conicParam_eval_quadOtherRoot [DecidableEq K] (hTwo : (2 : K) ≠ 0) {C : SmoothConic K}
    (cp : ConicParam C) (ℓ : P2Line K) (u : P1Point K)
    (hInc : Incident (cp.eval hTwo u.u0 u.u1 u.nonzero) ℓ) :
    let v := cp.mat.transpose.mulVec ℓ.coords
    have hNZ : v.t ≠ 0 ∨ v.r ≠ 0 ∨ v.s ≠ 0 := by
      have hNe : v ≠ Vec3.zero := Mat3.mulVec_ne_zero
        (by rw [Mat3.det_transpose]; exact cp.det_ne_zero hTwo) ℓ.nonzero
      exact vec_ne_zero_cases hNe
    have hRoot : v.t * u.u0 ^ 2 + v.r * u.u0 * u.u1 + v.s * u.u1 ^ 2 = 0 := by
      unfold Incident ConicParam.eval ConicParam.evalVec at hInc
      dsimp only at hInc
      rw [Vec3.dot_comm, Mat3.dot_mulVec] at hInc
      unfold Vec3.dot at hInc
      dsimp only at hInc
      calc v.t * u.u0 ^ 2 + v.r * u.u0 * u.u1 + v.s * u.u1 ^ 2
          = (cp.mat.transpose.mulVec ℓ.coords).t * u.u0 ^ 2 +
            (cp.mat.transpose.mulVec ℓ.coords).r * (u.u0 * u.u1) +
            (cp.mat.transpose.mulVec ℓ.coords).s * u.u1 ^ 2 := by dsimp only [v]; ring1
        _ = 0 := hInc
    let u' := quadOtherRoot v.t v.r v.s hNZ u hRoot
    (cp.eval hTwo u'.u0 u'.u1 u'.nonzero).Eq
      (otherPoint hTwo C (cp.eval hTwo u.u0 u.u1 u.nonzero) ℓ (cp.evalVec_qform u.u0 u.u1) hInc) := by
  intro v hNZ hRoot u'
  set P := cp.eval hTwo u.u0 u.u1 u.nonzero
  set P' := cp.eval hTwo u'.u0 u'.u1 u'.nonzero
  set Q := otherPoint hTwo C P ℓ (cp.evalVec_qform u.u0 u.u1) hInc
  have hInc' : Incident P' ℓ := by
    unfold Incident P' ConicParam.eval ConicParam.evalVec
    dsimp only
    rw [Vec3.dot_comm, Mat3.dot_mulVec]
    unfold Vec3.dot; dsimp only
    calc (cp.mat.transpose.mulVec ℓ.coords).t * u'.u0 ^ 2 +
          (cp.mat.transpose.mulVec ℓ.coords).r * (u'.u0 * u'.u1) +
          (cp.mat.transpose.mulVec ℓ.coords).s * u'.u1 ^ 2
        = v.t * u'.u0 ^ 2 + v.r * u'.u0 * u'.u1 + v.s * u'.u1 ^ 2 := by dsimp only [v]; ring1
      _ = 0 := quadOtherRoot_root v.t v.r v.s hNZ u hRoot
  rcases otherPoint_unique hTwo C P ℓ (cp.evalVec_qform u.u0 u.u1) hInc (R := P')
      (cp.evalVec_qform u'.u0 u'.u1) hInc' with hEqP | hEqQ
  · -- P' ≃ₚ P, so u' ≃₁ u, hence v.r² - 4 v.t v.s = 0, hence C.dual.contains ℓ, hence Q ≃ₚ P ≃ₚ P'!
    have huEq : u'.Eq u := P1Point.eq_of_projEq_veronese (by
      rcases hEqP with ⟨c, hc, hVec⟩
      refine ⟨c, hc, ?_⟩
      -- cp.mat.mulVec u'.veronese = c • cp.mat.mulVec u.veronese!
      have hM : cp.mat.mulVec u'.veronese = cp.mat.mulVec (Vec3.scale c u.veronese) := by
        rw [Mat3.mulVec_scale]; exact hVec
      have hInv := congrArg cp.mat.adj.mulVec hM
      rw [← Mat3.mulVec_mul, ← Mat3.mulVec_mul, Mat3.adj_mul, Mat3.mulVec_scale_one,
        Mat3.mulVec_scale_one] at hInv
      have hDet := cp.det_ne_zero hTwo
      have hEq1 := congrArg (Vec3.scale cp.mat.det⁻¹) hInv
      rw [Vec3.scale_scale, Vec3.scale_scale,
        show cp.mat.det⁻¹ * cp.mat.det = cp.mat.det * cp.mat.det⁻¹ from mul_comm _ _,
        ExplicitField.mul_inv_cancel _ hDet, scale_one, scale_one] at hEq1
      exact hEq1)
    have hDisc0 : v.r ^ 2 - 4 * v.t * v.s = 0 :=
      (quadOtherRoot_fixed_iff v.t v.r v.s hNZ u hRoot).mp huEq
    have hDual0 : C.mat.adj.qform ℓ.coords = 0 := by
      have hD := conicParam_line_disc_eq cp ℓ.coords
      dsimp only at hD
      change (2 * cp.alpha ^ 2) * (v.r ^ 2 - 4 * v.t * v.s) = -(2 * cp.mat.det ^ 2 * C.mat.adj.qform ℓ.coords) at hD
      rw [hDisc0, mul_zero] at hD
      have hCoef : 2 * cp.mat.det ^ 2 ≠ 0 :=
        ExplicitField.mul_ne_zero hTwo (ExplicitField.square_nonzero_of_nonzero (cp.det_ne_zero hTwo))
      have hP0 : 2 * cp.mat.det ^ 2 * C.mat.adj.qform ℓ.coords = 0 := by
        calc _ = -(-(2 * cp.mat.det ^ 2 * C.mat.adj.qform ℓ.coords)) := by ring1
          _ = -0 := by rw [← hD]
          _ = 0 := by ring1
      exact ExplicitField.eq_zero_of_mul_eq_zero_left hCoef hP0
    have hFixQ : Q.Eq P :=
      (otherPoint_fixed_iff hTwo C P ℓ (cp.evalVec_qform u.u0 u.u1) hInc).mpr hDual0
    exact projEq_trans hEqP (projEq_symm hFixQ)
  · exact hEqQ

/-! ## Abstract `(2, 2)`-biquadratic flags `BiqFlag H` -/

/-- Evaluate the `(2, 2)`-bihomogeneous incidence form `s.veroneseᵀ H u.veronese`. -/
@[expose] def evalBiq (H : Mat3 K) (u s : P1Point K) : K :=
  Vec3.dot s.veronese (H.mulVec u.veronese)

/-- Symmetry of `evalBiq` under matrix transposition: `evalBiq Hᵀ s u = evalBiq H u s`. -/
theorem evalBiq_transpose (H : Mat3 K) (u s : P1Point K) :
    evalBiq H.transpose s u = evalBiq H u s := by
  unfold evalBiq
  rw [Vec3.dot_comm, Mat3.dot_mulVec]

/-- `evalBiq H u s = 0` is invariant under `P1Point.Eq`. -/
theorem evalBiq_eq_zero_of_eq [DecidableEq K] {H : Mat3 K} {u₁ u₂ s₁ s₂ : P1Point K}
    (hu : u₁.Eq u₂) (hs : s₁.Eq s₂) (h0 : evalBiq H u₁ s₁ = 0) : evalBiq H u₂ s₂ = 0 := by
  rcases P1Point.projEq_veronese_of_eq (P1Point.eq_symm hu) with ⟨cu, _, hvu⟩
  rcases P1Point.projEq_veronese_of_eq (P1Point.eq_symm hs) with ⟨cs, _, hvs⟩
  unfold evalBiq at h0 ⊢
  rw [hvu, hvs, Mat3.mulVec_scale, dot_scale_left, dot_scale_right, h0]; ring1

set_option genInjectivity false in
/-- A `(2, 2)`-biquadratic flag `(u, s) ∈ ℙ¹(K) × ℙ¹(K)` satisfying `evalBiq H u s = 0`. -/
structure BiqFlag {K : Type*} [ExplicitField K] (H : Mat3 K) where
  /-- First `ℙ¹` coordinate `u = [u₀ : u₁]`. -/ u : P1Point K
  /-- Second `ℙ¹` coordinate `s = [s₀ : s₁]`. -/ s : P1Point K
  /-- Incidence equation `evalBiq H u s = 0`. -/ onBiq : evalBiq H u s = 0

constructive_injectivity BiqFlag

namespace BiqFlag

/-- Projective equality of two biquadratic flags. -/
@[expose] def Eq {H : Mat3 K} (f₁ f₂ : BiqFlag H) : Prop :=
  f₁.u.Eq f₂.u ∧ f₁.s.Eq f₂.s

/-- Reflexivity of `BiqFlag.Eq`. -/
theorem eq_refl {H : Mat3 K} (f : BiqFlag H) : f.Eq f :=
  ⟨P1Point.eq_refl f.u, P1Point.eq_refl f.s⟩

/-- Symmetry of `BiqFlag.Eq`. -/
theorem eq_symm {H : Mat3 K} {f₁ f₂ : BiqFlag H} (h : f₁.Eq f₂) : f₂.Eq f₁ :=
  ⟨P1Point.eq_symm h.1, P1Point.eq_symm h.2⟩

/-- Transitivity of `BiqFlag.Eq`. -/
theorem eq_trans {H : Mat3 K} {f₁ f₂ f₃ : BiqFlag H} (h1 : f₁.Eq f₂) (h2 : f₂.Eq f₃) : f₁.Eq f₃ :=
  ⟨P1Point.eq_trans h1.1 h2.1, P1Point.eq_trans h1.2 h2.2⟩

/-- Transpose a flag `(u, s)` of `H` to the flag `(s, u)` of `Hᵀ`. -/
@[expose] def swap {H : Mat3 K} (f : BiqFlag H) : BiqFlag H.transpose where
  u := f.s
  s := f.u
  onBiq := by rw [evalBiq_transpose]; exact f.onBiq

/-- Second involution `σ₂` on `BiqFlag H` (fixes `u`, swaps `s` via `quadOtherRoot`). -/
@[expose] def sigma2 [DecidableEq K] {H : Mat3 K} (hDet : H.det ≠ 0) (f : BiqFlag H) : BiqFlag H :=
  let v := H.mulVec f.u.veronese
  have hNZ : v.t ≠ 0 ∨ v.r ≠ 0 ∨ v.s ≠ 0 := by
    have huNe : f.u.veronese ≠ Vec3.zero := by
      intro h0
      rcases f.u.nonzero with h1 | h2
      · exact ExplicitField.square_nonzero_of_nonzero h1 (congrArg Vec3.t h0)
      · exact ExplicitField.square_nonzero_of_nonzero h2 (congrArg Vec3.s h0)
    exact vec_ne_zero_cases (Mat3.mulVec_ne_zero hDet huNe)
  have hRoot : v.t * f.s.u0 ^ 2 + v.r * f.s.u0 * f.s.u1 + v.s * f.s.u1 ^ 2 = 0 := by
    have hB := f.onBiq
    unfold evalBiq P1Point.veronese Vec3.dot at hB
    dsimp only at hB
    calc v.t * f.s.u0 ^ 2 + v.r * f.s.u0 * f.s.u1 + v.s * f.s.u1 ^ 2
        = f.s.u0 ^ 2 * v.t + f.s.u0 * f.s.u1 * v.r + f.s.u1 ^ 2 * v.s := by ring1
      _ = 0 := hB
  let s' := quadOtherRoot v.t v.r v.s hNZ f.s hRoot
  ⟨f.u, s', by
    unfold evalBiq P1Point.veronese Vec3.dot; dsimp only
    calc s'.u0 ^ 2 * v.t + s'.u0 * s'.u1 * v.r + s'.u1 ^ 2 * v.s
        = v.t * s'.u0 ^ 2 + v.r * s'.u0 * s'.u1 + v.s * s'.u1 ^ 2 := by ring1
      _ = 0 := quadOtherRoot_root v.t v.r v.s hNZ f.s hRoot⟩

/-- First involution `σ₁` on `BiqFlag H` (fixes `s`, swaps `u` via `Hᵀ`). -/
@[expose] def sigma1 [DecidableEq K] {H : Mat3 K} (hDet : H.det ≠ 0) (f : BiqFlag H) : BiqFlag H :=
  have hDetT : H.transpose.det ≠ 0 := by rw [Mat3.det_transpose]; exact hDet
  let g := (f.swap).sigma2 hDetT
  ⟨g.s, g.u, by
    have hB := g.onBiq
    rw [evalBiq_transpose] at hB
    exact hB⟩

/-- One Poncelet billiard step `step := σ₂ ∘ σ₁` on `BiqFlag H`. -/
@[expose] def step [DecidableEq K] {H : Mat3 K} (hDet : H.det ≠ 0) (f : BiqFlag H) : BiqFlag H :=
  (f.sigma1 hDet).sigma2 hDet

/-- Inverse Poncelet step `stepInv := σ₁ ∘ σ₂` on `BiqFlag H`. -/
@[expose] def stepInv [DecidableEq K] {H : Mat3 K} (hDet : H.det ≠ 0) (f : BiqFlag H) : BiqFlag H :=
  (f.sigma2 hDet).sigma1 hDet

/-- `BiqFlag.swap` conjugates `sigma1` to `sigma2`. -/
theorem swap_sigma1 [DecidableEq K] {H : Mat3 K} (hDet : H.det ≠ 0) (f : BiqFlag H) :
    (f.sigma1 hDet).swap = f.swap.sigma2 (by rw [Mat3.det_transpose]; exact hDet) := rfl

/-- `BiqFlag.swap` conjugates `sigma2` to `sigma1`. -/
theorem swap_sigma2 [DecidableEq K] {H : Mat3 K} (hDet : H.det ≠ 0) (f : BiqFlag H) :
    (f.sigma2 hDet).swap.Eq (f.swap.sigma1 (by rw [Mat3.det_transpose]; exact hDet)) := by
  have hTT : H.transpose.transpose = H := by
    unfold Mat3.transpose; exact Mat3.ext rfl rfl rfl
  refine ⟨?_, P1Point.eq_refl _⟩
  unfold swap sigma1 sigma2
  unfold swap
  dsimp only
  have hVec : H.transpose.transpose.mulVec f.u.veronese = H.mulVec f.u.veronese := by rw [hTT]
  have hQuadEq : ∀ {v₁ v₂ : Vec3 K} (hv : v₁ = v₂)
      (h1 : v₁.t ≠ 0 ∨ v₁.r ≠ 0 ∨ v₁.s ≠ 0) (h2 : v₂.t ≠ 0 ∨ v₂.r ≠ 0 ∨ v₂.s ≠ 0)
      (r1 : v₁.t * f.s.u0 ^ 2 + v₁.r * f.s.u0 * f.s.u1 + v₁.s * f.s.u1 ^ 2 = 0)
      (r2 : v₂.t * f.s.u0 ^ 2 + v₂.r * f.s.u0 * f.s.u1 + v₂.s * f.s.u1 ^ 2 = 0),
      quadOtherRoot v₁.t v₁.r v₁.s h1 f.s r1 = quadOtherRoot v₂.t v₂.r v₂.s h2 f.s r2 := by
    intro v₁ v₂ hv; subst hv; intro _ _ _ _; rfl
  rw [hQuadEq hVec]
  exact P1Point.eq_refl _

end BiqFlag

/-! ## Exact bridge `PonceletFlag C D ↔ BiqFlag (M_Lᵀ M_P)` -/

/-- Convert a geometric Poncelet flag `(P, ℓ) : PonceletFlag C D` into a biquadratic flag of
`H = M_Lᵀ M_P`. -/
@[expose] def flagToBiq [DecidableEq K] (hTwo : (2 : K) ≠ 0) {C D : SmoothConic K}
    (cp : ConicParam C) (dp : ConicParam D.dual) (q : PonceletFlag C D) :
    BiqFlag (dp.mat.transpose.mul cp.mat) :=
  let u : P1Point K := ⟨(cp.inv q.point).1, (cp.inv q.point).2, cp.inv_ne_zero hTwo q.point⟩
  let s : P1Point K := ⟨(dp.inv q.line.toDual).1, (dp.inv q.line.toDual).2, dp.inv_ne_zero hTwo q.line.toDual⟩
  ⟨u, s, by
    unfold evalBiq
    rw [Mat3.mulVec_mul, Vec3.dot_comm, ← Mat3.dot_mulVec, Vec3.dot_comm]
    have hP : (cp.eval hTwo u.u0 u.u1 u.nonzero).Eq q.point := cp.eval_inv hTwo q.point q.onOuter
    have hL : (dp.eval hTwo s.u0 s.u1 s.nonzero).Eq q.line.toDual := dp.eval_inv hTwo q.line.toDual q.tangentInner
    rcases hP with ⟨cP, _, hVecP⟩
    rcases hL with ⟨cL, _, hVecL⟩
    change Vec3.dot (dp.eval hTwo s.u0 s.u1 s.nonzero).coords (cp.eval hTwo u.u0 u.u1 u.nonzero).coords = 0
    rw [hVecP, hVecL, dot_scale_left, dot_scale_right, Vec3.dot_comm]
    have hInc : Vec3.dot q.point.coords q.line.coords = 0 := q.incident
    change cL * (cP * Vec3.dot q.point.coords q.line.coords) = 0
    rw [hInc]; ring1⟩

/-- Convert a biquadratic flag `(u, s) : BiqFlag (M_Lᵀ M_P)` back into a geometric `PonceletFlag C D`. -/
@[expose] def biqToFlag (hTwo : (2 : K) ≠ 0) {C D : SmoothConic K}
    (cp : ConicParam C) (dp : ConicParam D.dual)
    (f : BiqFlag (dp.mat.transpose.mul cp.mat)) : PonceletFlag C D where
  point := cp.eval hTwo f.u.u0 f.u.u1 f.u.nonzero
  line := (dp.eval hTwo f.s.u0 f.s.u1 f.s.nonzero).toDual
  onOuter := cp.evalVec_qform f.u.u0 f.u.u1
  tangentInner := dp.evalVec_qform f.s.u0 f.s.u1
  incident := by
    have hB := f.onBiq
    unfold evalBiq at hB
    rw [Mat3.mulVec_mul, Vec3.dot_comm, ← Mat3.dot_mulVec] at hB
    exact hB

/-- Round-trip identity: `biqToFlag (flagToBiq q) ≃_f q`. -/
theorem biqToFlag_flagToBiq [DecidableEq K] (hTwo : (2 : K) ≠ 0) {C D : SmoothConic K}
    (cp : ConicParam C) (dp : ConicParam D.dual) (q : PonceletFlag C D) :
    (biqToFlag hTwo cp dp (flagToBiq hTwo cp dp q)).Eq q :=
  ⟨cp.eval_inv hTwo q.point q.onOuter, dp.eval_inv hTwo q.line.toDual q.tangentInner⟩

/-- Round-trip identity: `flagToBiq (biqToFlag f) ≃_b f`. -/
theorem flagToBiq_biqToFlag [DecidableEq K] (hTwo : (2 : K) ≠ 0) {C D : SmoothConic K}
    (cp : ConicParam C) (dp : ConicParam D.dual)
    (f : BiqFlag (dp.mat.transpose.mul cp.mat)) :
    (flagToBiq hTwo cp dp (biqToFlag hTwo cp dp f)).Eq f := by
  have hRT := biqToFlag_flagToBiq hTwo cp dp (biqToFlag hTwo cp dp f)
  -- Recover P1Point.Eq from ProjEq of evaluated points!
  have hFromEval : ∀ {E : SmoothConic K} (ep : ConicParam E) {p q : P1Point K},
      (ep.eval hTwo p.u0 p.u1 p.nonzero).Eq (ep.eval hTwo q.u0 q.u1 q.nonzero) → p.Eq q := by
    intro E ep p q hEq
    apply P1Point.eq_of_projEq_veronese
    rcases hEq with ⟨c, hc, hVec⟩
    refine ⟨c, hc, ?_⟩
    have hM : ep.mat.mulVec p.veronese = ep.mat.mulVec (Vec3.scale c q.veronese) := by
      rw [Mat3.mulVec_scale]; exact hVec
    have hInv := congrArg ep.mat.adj.mulVec hM
    rw [← Mat3.mulVec_mul, ← Mat3.mulVec_mul, Mat3.adj_mul, Mat3.mulVec_scale_one,
      Mat3.mulVec_scale_one] at hInv
    have hDet := ep.det_ne_zero hTwo
    have hEq1 := congrArg (Vec3.scale ep.mat.det⁻¹) hInv
    rw [Vec3.scale_scale, Vec3.scale_scale,
      show ep.mat.det⁻¹ * ep.mat.det = ep.mat.det * ep.mat.det⁻¹ from mul_comm _ _,
      ExplicitField.mul_inv_cancel _ hDet, scale_one, scale_one] at hEq1
    exact hEq1
  exact ⟨hFromEval cp hRT.1, hFromEval dp hRT.2⟩

/-- `biqToFlag` intertwines `BiqFlag.sigma2` with `PonceletFlag.sigma2`. -/
theorem biqToFlag_sigma2 [DecidableEq K] (hTwo : (2 : K) ≠ 0) {C D : SmoothConic K}
    (cp : ConicParam C) (dp : ConicParam D.dual)
    (f : BiqFlag (dp.mat.transpose.mul cp.mat)) :
    (biqToFlag hTwo cp dp (f.sigma2 (incidence_det_ne_zero hTwo cp dp))).Eq
      ((biqToFlag hTwo cp dp f).sigma2 hTwo) := by
  refine ⟨P2Point.Eq.refl _, ?_⟩
  have hInc : Incident (dp.eval hTwo f.s.u0 f.s.u1 f.s.nonzero) (cp.eval hTwo f.u.u0 f.u.u1 f.u.nonzero).toDual := by
    have hB := f.onBiq
    unfold evalBiq at hB
    rw [Mat3.mulVec_mul, Vec3.dot_comm, ← Mat3.dot_mulVec, Vec3.dot_comm] at hB
    exact hB
  have hCor := conicParam_eval_quadOtherRoot hTwo dp (cp.eval hTwo f.u.u0 f.u.u1 f.u.nonzero).toDual f.s hInc
  have hVecEq : (dp.mat.transpose.mul cp.mat).mulVec f.u.veronese =
      dp.mat.transpose.mulVec (cp.eval hTwo f.u.u0 f.u.u1 f.u.nonzero).toDual.coords := by
    rw [Mat3.mulVec_mul]; rfl
  unfold biqToFlag BiqFlag.sigma2 PonceletFlag.sigma2
  dsimp only
  dsimp only at hCor
  have hQuadEq : ∀ {v₁ v₂ : Vec3 K} (hv : v₁ = v₂)
      (h1 : v₁.t ≠ 0 ∨ v₁.r ≠ 0 ∨ v₁.s ≠ 0) (h2 : v₂.t ≠ 0 ∨ v₂.r ≠ 0 ∨ v₂.s ≠ 0)
      (r1 : v₁.t * f.s.u0 ^ 2 + v₁.r * f.s.u0 * f.s.u1 + v₁.s * f.s.u1 ^ 2 = 0)
      (r2 : v₂.t * f.s.u0 ^ 2 + v₂.r * f.s.u0 * f.s.u1 + v₂.s * f.s.u1 ^ 2 = 0),
      quadOtherRoot v₁.t v₁.r v₁.s h1 f.s r1 = quadOtherRoot v₂.t v₂.r v₂.s h2 f.s r2 := by
    intro v₁ v₂ hv
    subst hv
    intro h1 h2 r1 r2
    rfl
  have hEvalEq : ∀ {a b : P1Point K}, a = b →
      (dp.eval hTwo a.u0 a.u1 a.nonzero).toDual = (dp.eval hTwo b.u0 b.u1 b.nonzero).toDual := by
    intro a b h; subst h; rfl
  rw [hEvalEq (hQuadEq hVecEq _ _ _ _)]
  exact hCor

/-- `biqToFlag` intertwines `BiqFlag.sigma1` with `PonceletFlag.sigma1`. -/
theorem biqToFlag_sigma1 [DecidableEq K] (hTwo : (2 : K) ≠ 0) {C D : SmoothConic K}
    (cp : ConicParam C) (dp : ConicParam D.dual)
    (f : BiqFlag (dp.mat.transpose.mul cp.mat)) :
    (biqToFlag hTwo cp dp (f.sigma1 (incidence_det_ne_zero hTwo cp dp))).Eq
      ((biqToFlag hTwo cp dp f).sigma1 hTwo) := by
  refine ⟨?_, P2Line.Eq.refl _⟩
  have hInc : Incident (cp.eval hTwo f.u.u0 f.u.u1 f.u.nonzero) (dp.eval hTwo f.s.u0 f.s.u1 f.s.nonzero).toDual := by
    have hB := f.onBiq
    unfold evalBiq at hB
    rw [Mat3.mulVec_mul, Vec3.dot_comm, ← Mat3.dot_mulVec] at hB
    exact hB
  have hCor := conicParam_eval_quadOtherRoot hTwo cp (dp.eval hTwo f.s.u0 f.s.u1 f.s.nonzero).toDual f.u hInc
  have hVecEq : (dp.mat.transpose.mul cp.mat).transpose.mulVec f.s.veronese =
      cp.mat.transpose.mulVec (dp.eval hTwo f.s.u0 f.s.u1 f.s.nonzero).toDual.coords := by
    have hTrans : (dp.mat.transpose.mul cp.mat).transpose = cp.mat.transpose.mul dp.mat := by
      unfold Mat3.mul Mat3.transpose
      exact Mat3.ext
        (Vec3.ext (by ring1) (by ring1) (by ring1))
        (Vec3.ext (by ring1) (by ring1) (by ring1))
        (Vec3.ext (by ring1) (by ring1) (by ring1))
    rw [hTrans, Mat3.mulVec_mul]; rfl
  unfold biqToFlag BiqFlag.sigma1 BiqFlag.sigma2 BiqFlag.swap PonceletFlag.sigma1
  dsimp only
  dsimp only at hCor
  have hQuadEq : ∀ {v₁ v₂ : Vec3 K} (hv : v₁ = v₂)
      (h1 : v₁.t ≠ 0 ∨ v₁.r ≠ 0 ∨ v₁.s ≠ 0) (h2 : v₂.t ≠ 0 ∨ v₂.r ≠ 0 ∨ v₂.s ≠ 0)
      (r1 : v₁.t * f.u.u0 ^ 2 + v₁.r * f.u.u0 * f.u.u1 + v₁.s * f.u.u1 ^ 2 = 0)
      (r2 : v₂.t * f.u.u0 ^ 2 + v₂.r * f.u.u0 * f.u.u1 + v₂.s * f.u.u1 ^ 2 = 0),
      quadOtherRoot v₁.t v₁.r v₁.s h1 f.u r1 = quadOtherRoot v₂.t v₂.r v₂.s h2 f.u r2 := by
    intro v₁ v₂ hv
    subst hv
    intro h1 h2 r1 r2
    rfl
  have hEvalEq : ∀ {a b : P1Point K}, a = b →
      cp.eval hTwo a.u0 a.u1 a.nonzero = cp.eval hTwo b.u0 b.u1 b.nonzero := by
    intro a b h; subst h; rfl
  rw [hEvalEq (hQuadEq hVecEq _ _ _ _)]
  exact hCor

/-- `biqToFlag` intertwines `BiqFlag.step` with `PonceletFlag.step`. -/
theorem biqToFlag_step [DecidableEq K] (hTwo : (2 : K) ≠ 0) {C D : SmoothConic K}
    (cp : ConicParam C) (dp : ConicParam D.dual)
    (f : BiqFlag (dp.mat.transpose.mul cp.mat)) :
    (biqToFlag hTwo cp dp (f.step (incidence_det_ne_zero hTwo cp dp))).Eq
      ((biqToFlag hTwo cp dp f).step hTwo) := by
  have h1 := biqToFlag_sigma1 hTwo cp dp f
  have h2 := biqToFlag_sigma2 hTwo cp dp (f.sigma1 (incidence_det_ne_zero hTwo cp dp))
  exact PonceletFlag.Eq.trans h2 (PonceletFlag.sigma2_congr hTwo h1)

/-! ## Möbius alignment `H ↦ H̃` and the 6-parameter `BiqChart K` -/

/-- Upper-triangular Möbius matrix `T(h₀₁, h₀₂)` aligning row 0 of `H` to `(0, 1, 0)`. -/
@[expose] def alignMat (h01 h02 : K) : Mat3 K :=
  ⟨⟨1 / h01 ^ 2, -(2 * h02) / h01 ^ 2, h02 ^ 2 / h01 ^ 2⟩,
   ⟨0, 1 / h01, -h02 / h01⟩,
   ⟨0, 0, 1⟩⟩

/-- Determinant of `alignMat h01 h02` is `1 / h01³ ≠ 0`. -/
theorem alignMat_det {h01 : K} (hh : h01 ≠ 0) (h02 : K) :
    (alignMat h01 h02).det = 1 / h01 ^ 3 := by
  unfold alignMat Mat3.det
  dsimp only
  have hPow : (h01 ^ 2)⁻¹ * h01⁻¹ = (h01 ^ 3)⁻¹ := by
    apply ExplicitField.eq_of_mul_eq_mul_right (ExplicitField.pow_ne_zero_of_ne_zero hh 3)
    rw [show (h01 ^ 3)⁻¹ * h01 ^ 3 = h01 ^ 3 * (h01 ^ 3)⁻¹ from mul_comm _ _,
      ExplicitField.mul_inv_cancel _ (ExplicitField.pow_ne_zero_of_ne_zero hh 3)]
    calc (h01 ^ 2)⁻¹ * h01⁻¹ * h01 ^ 3
        = ((h01 ^ 2)⁻¹ * h01 ^ 2) * (h01⁻¹ * h01) := by ring1
      _ = (h01 ^ 2 * (h01 ^ 2)⁻¹) * (h01 * h01⁻¹) := by ring1
      _ = 1 * 1 := by
            rw [ExplicitField.mul_inv_cancel _ (ExplicitField.square_nonzero_of_nonzero hh),
              ExplicitField.mul_inv_cancel _ hh]
      _ = 1 := by ring1
  rw [ExplicitField.div_eq_mul_inv (1 : K) (h01 ^ 2), ExplicitField.div_eq_mul_inv (1 : K) h01,
    ExplicitField.div_eq_mul_inv (1 : K) (h01 ^ 3)]
  calc 1 * (h01 ^ 2)⁻¹ * (1 * h01⁻¹ * 1 - -h02 / h01 * 0) -
        -(2 * h02) / h01 ^ 2 * (0 * 1 - -h02 / h01 * 0) +
        h02 ^ 2 / h01 ^ 2 * (0 * 0 - 1 * h01⁻¹ * 0)
      = (h01 ^ 2)⁻¹ * h01⁻¹ := by ring1
    _ = (h01 ^ 3)⁻¹ := hPow
    _ = 1 * (h01 ^ 3)⁻¹ := by ring1

/-- `alignMat` acts as a conformal automorphism of `stdJPos`:
`Tᵀ J_pos T = (1 / h₀₁²) · J_pos`. -/
theorem alignMat_congruence_stdJPos {h01 : K} (hh : h01 ≠ 0) (h02 : K) :
    Sym3.congruence (alignMat h01 h02) (stdJPos K) = Sym3.scale (1 / h01 ^ 2) (stdJPos K) := by
  have hSq : h01 ^ 2 ≠ 0 := ExplicitField.square_nonzero_of_nonzero hh
  have hInv : h01⁻¹ * h01⁻¹ = (h01 ^ 2)⁻¹ := by
    apply ExplicitField.eq_of_mul_eq_mul_right hSq
    rw [show (h01 ^ 2)⁻¹ * h01 ^ 2 = h01 ^ 2 * (h01 ^ 2)⁻¹ from mul_comm _ _,
      ExplicitField.mul_inv_cancel _ hSq]
    calc h01⁻¹ * h01⁻¹ * h01 ^ 2 = (h01 * h01⁻¹) * (h01 * h01⁻¹) := by ring1
      _ = 1 * 1 := by rw [ExplicitField.mul_inv_cancel _ hh]
      _ = 1 := by ring1
  unfold Sym3.congruence alignMat stdJPos Sym3.scale Sym3.bform Sym3.mulVec Vec3.dot
  dsimp only
  rw [ExplicitField.div_eq_mul_inv, ExplicitField.div_eq_mul_inv, ExplicitField.div_eq_mul_inv,
    ExplicitField.div_eq_mul_inv, ExplicitField.div_eq_mul_inv]
  refine Sym3.ext (by ring1) (by ring1) (by ring1) ?_ ?_ ?_
  · calc (-(2 * h02) * (h01 ^ 2)⁻¹) * (0 * (-(2 * h02) * (h01 ^ 2)⁻¹) + 0 * (1 * h01⁻¹) + 1 * 0) +
          1 * h01⁻¹ * (0 * (-(2 * h02) * (h01 ^ 2)⁻¹) + -2 * (1 * h01⁻¹) + 0 * 0) +
          0 * (1 * (-(2 * h02) * (h01 ^ 2)⁻¹) + 0 * (1 * h01⁻¹) + 0 * 0)
        = -2 * (h01⁻¹ * h01⁻¹) := by ring1
      _ = -2 * (h01 ^ 2)⁻¹ := by rw [hInv]
      _ = 1 * (h01 ^ 2)⁻¹ * -2 := by ring1
  · calc (-(2 * h02) * (h01 ^ 2)⁻¹) * (0 * (h02 ^ 2 * (h01 ^ 2)⁻¹) + 0 * (-h02 * h01⁻¹) + 1 * 1) +
          1 * h01⁻¹ * (0 * (h02 ^ 2 * (h01 ^ 2)⁻¹) + -2 * (-h02 * h01⁻¹) + 0 * 1) +
          0 * (1 * (h02 ^ 2 * (h01 ^ 2)⁻¹) + 0 * (-h02 * h01⁻¹) + 0 * 1)
        = 2 * h02 * (h01⁻¹ * h01⁻¹) - 2 * h02 * (h01 ^ 2)⁻¹ := by ring1
      _ = 2 * h02 * (h01 ^ 2)⁻¹ - 2 * h02 * (h01 ^ 2)⁻¹ := by rw [hInv]
      _ = 1 * (h01 ^ 2)⁻¹ * 0 := by ring1
  · calc h02 ^ 2 * (h01 ^ 2)⁻¹ * (0 * (h02 ^ 2 * (h01 ^ 2)⁻¹) + 0 * (-h02 * h01⁻¹) + 1 * 1) +
          -h02 * h01⁻¹ * (0 * (h02 ^ 2 * (h01 ^ 2)⁻¹) + -2 * (-h02 * h01⁻¹) + 0 * 1) +
          1 * (1 * (h02 ^ 2 * (h01 ^ 2)⁻¹) + 0 * (-h02 * h01⁻¹) + 0 * 1)
        = 2 * h02 ^ 2 * (h01 ^ 2)⁻¹ - 2 * h02 ^ 2 * (h01⁻¹ * h01⁻¹) := by ring1
      _ = 2 * h02 ^ 2 * (h01 ^ 2)⁻¹ - 2 * h02 ^ 2 * (h01 ^ 2)⁻¹ := by rw [hInv]
      _ = 1 * (h01 ^ 2)⁻¹ * 0 := by ring1

set_option genInjectivity false in
/-- Aligned 6-parameter biquadratic chart `H̃ = [[0, 1, 0], [a₂, a₁, a₀], [b₂, b₁, b₀]]`
with explicit smoothness and nondegeneracy witnesses. -/
structure BiqChart (K : Type*) [ExplicitField K] where
  /-- Coefficient `a₂`. -/ a2 : K
  /-- Coefficient `a₁`. -/ a1 : K
  /-- Coefficient `a₀`. -/ a0 : K
  /-- Coefficient `b₂`. -/ b2 : K
  /-- Coefficient `b₁`. -/ b1 : K
  /-- Coefficient `b₀`. -/ b0 : K
  /-- Nonzero determinant `det(H̃) = a₀ b₂ - a₂ b₀ ≠ 0`. -/
  detHt_ne_zero : a0 * b2 - a2 * b0 ≠ 0
  /-- Smoothness: pencil cubic discriminant of `(J_pos, K_{H̃})` is nonzero. -/
  disc_ne_zero :
    let d0 := (a0 * b2 - a2 * b0) ^ 2 / 2
    let d1 := 2 * a0 * a2 * b1 - a0 * a1 * b2 - a1 * a2 * b0 + 2 * b0 * b2
    let d2 := a1 ^ 2 / 2 - 2 * b1 - 2 * a0 * a2
    let d3 : K := 2
    cubicDisc (d2 / d0) ((d1 / d0) * (d3 / d0)) ((d3 / d0) ^ 2) ≠ 0

constructive_injectivity BiqChart

namespace BiqChart

/-- The aligned `3 × 3` matrix `H̃ = [[0, 1, 0], [a₂, a₁, a₀], [b₂, b₁, b₀]]`. -/
@[expose] def mat (ch : BiqChart K) : Mat3 K :=
  ⟨⟨0, 1, 0⟩, ⟨ch.a2, ch.a1, ch.a0⟩, ⟨ch.b2, ch.b1, ch.b0⟩⟩

/-- `ch.mat.det = ch.a0 * ch.b2 - ch.a2 * ch.b0`. -/
theorem mat_det (ch : BiqChart K) : ch.mat.det = ch.a0 * ch.b2 - ch.a2 * ch.b0 := by
  unfold mat Mat3.det; ring1

/-- `ch.mat.det ≠ 0`. -/
theorem mat_det_ne_zero (ch : BiqChart K) : ch.mat.det ≠ 0 := by
  rw [ch.mat_det]; exact ch.detHt_ne_zero

/-- Closed-form pencil coefficients of `(stdJPos, gramOfIncidence ch.mat)`. -/
theorem gram_pencilDeltas (hTwo : (2 : K) ≠ 0) (ch : BiqChart K) :
    let Kt := gramOfIncidence ch.mat
    Kt.det = (ch.a0 * ch.b2 - ch.a2 * ch.b0) ^ 2 / 2 ∧
      pencilDelta1 (stdJPos K) Kt =
        2 * ch.a0 * ch.a2 * ch.b1 - ch.a0 * ch.a1 * ch.b2 - ch.a1 * ch.a2 * ch.b0 + 2 * ch.b0 * ch.b2 ∧
      pencilDelta2 (stdJPos K) Kt = ch.a1 ^ 2 / 2 - 2 * ch.b1 - 2 * ch.a0 * ch.a2 ∧
      pencilDelta3 (stdJPos K) Kt = 2 := by
  have h2i : (2 : K) * (2 : K)⁻¹ = 1 := ExplicitField.mul_inv_cancel 2 hTwo
  have h4 : (4 : K) ≠ 0 := by
    have h22 := ExplicitField.mul_ne_zero hTwo hTwo
    rwa [show (2 : K) * 2 = 4 by ring1] at h22
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hDet := pencilDelta0_congruence ch.mat (stdJPos K) (stdJPosInv K)
    unfold pencilDelta0 at hDet
    unfold gramOfIncidence
    rw [hDet, ch.mat_det]
    unfold stdJPosInv Sym3.det
    rw [ExplicitField.div_eq_mul_inv]; ring1
  · unfold gramOfIncidence pencilDelta1 stdJPos stdJPosInv Sym3.congruence mat
      symTrace Sym3.adj Sym3.bform Sym3.mulVec Vec3.dot
    dsimp only
    apply ExplicitField.eq_of_mul_eq_mul_right h4
    calc _ = (2 * ch.a0 * ch.a2 * ch.b1 - ch.a0 * ch.a1 * ch.b2 - ch.a1 * ch.a2 * ch.b0) *
            4 * (2 * (2 : K)⁻¹) + 8 * ch.b0 * ch.b2 := by ring1
      _ = (2 * ch.a0 * ch.a2 * ch.b1 - ch.a0 * ch.a1 * ch.b2 - ch.a1 * ch.a2 * ch.b0) *
            4 * 1 + 8 * ch.b0 * ch.b2 := by rw [h2i]
      _ = _ := by ring1
  · unfold gramOfIncidence pencilDelta2 stdJPos stdJPosInv Sym3.congruence mat
      symTrace Sym3.adj Sym3.bform Sym3.mulVec Vec3.dot
    dsimp only
    rw [ExplicitField.div_eq_mul_inv]
    apply ExplicitField.eq_of_mul_eq_mul_right hTwo
    calc _ = ch.a1 ^ 2 * (2 * (2 : K)⁻¹) - 4 * ch.b1 - 4 * ch.a0 * ch.a2 * (2 * (2 : K)⁻¹) := by ring1
      _ = ch.a1 ^ 2 * 1 - 4 * ch.b1 - 4 * ch.a0 * ch.a2 * 1 := by rw [h2i]
      _ = ch.a1 ^ 2 * (2 * (2 : K)⁻¹) - 4 * ch.b1 - 4 * ch.a0 * ch.a2 := by rw [h2i]; ring1
      _ = (ch.a1 ^ 2 * (2 : K)⁻¹ - 2 * ch.b1 - 2 * ch.a0 * ch.a2) * 2 := by ring1
  · unfold pencilDelta3 stdJPos Sym3.det; ring1

/-- Intrinsic pencil Weierstrass curve of the aligned chart `ch`. -/
@[expose] def pencilCurve (ch : BiqChart K) : WeierstrassCurve K :=
  let d0 := (ch.a0 * ch.b2 - ch.a2 * ch.b0) ^ 2 / 2
  let d1 := 2 * ch.a0 * ch.a2 * ch.b1 - ch.a0 * ch.a1 * ch.b2 - ch.a1 * ch.a2 * ch.b0 + 2 * ch.b0 * ch.b2
  let d2 := ch.a1 ^ 2 / 2 - 2 * ch.b1 - 2 * ch.a0 * ch.a2
  let d3 : K := 2
  { b2 := d2 / d0
    b4 := (d1 / d0) * (d3 / d0)
    b6 := (d3 / d0) ^ 2
    disc_ne_zero := ch.disc_ne_zero }

/-- Distinguished pencil point `P₀ = (0, d₃ / d₀)` on `ch.pencilCurve`. -/
@[expose] def pencilPoint (ch : BiqChart K) : Point ch.pencilCurve :=
  let d0 := (ch.a0 * ch.b2 - ch.a2 * ch.b0) ^ 2 / 2
  .affine 0 (2 / d0) (by
    unfold WeierstrassCurve.evalCubic pencilCurve; dsimp only; ring1)

/-- Scaling factor `u` relating `ch.pencilCurve` to the biquadratic Weierstrass curve `ch.biqCurve`:
`u = a₀ (a₀ b₂ - a₂ b₀) / 2` when `a₀ ≠ 0`, and `u = a₂ b₀ / 2` when `a₀ = 0`. -/
@[expose] def scaleU [DecidableEq K] (ch : BiqChart K) : K :=
  if ch.a0 ≠ 0 then ch.a0 * (ch.a0 * ch.b2 - ch.a2 * ch.b0) / 2
  else ch.a2 * ch.b0 / 2

/-- `ch.scaleU ≠ 0`. -/
theorem scaleU_ne_zero [DecidableEq K] (hTwo : (2 : K) ≠ 0) (ch : BiqChart K) :
    ch.scaleU ≠ 0 := by
  unfold scaleU
  by_cases ha0 : ch.a0 ≠ 0
  · rw [ite_eq_left ha0]
    exact ExplicitField.div_ne_zero (ExplicitField.mul_ne_zero ha0 ch.detHt_ne_zero) hTwo
  · rw [ite_eq_right ha0]
    have ha0' : ch.a0 = 0 := by
      by_cases h : ch.a0 = 0
      · exact h
      · exact False.elim (ha0 h)
    have hDet := ch.detHt_ne_zero
    rw [ha0'] at hDet
    have hAb : ch.a2 * ch.b0 ≠ 0 := by
      intro h0; apply hDet; calc 0 * ch.b2 - ch.a2 * ch.b0 = -(ch.a2 * ch.b0) := by ring1
        _ = -0 := by rw [h0]
        _ = 0 := by ring1
    exact ExplicitField.div_ne_zero hAb hTwo

/-- The biquadratic Weierstrass curve `E_biq(ch)` defined directly as `ch.pencilCurve.scale ch.scaleU`!
By the exact 6-variable algebraic identities below, its coefficients match the explicit
`a₀ ≠ 0` and `a₀ = 0` plane-cubic Weierstrass formulas identically. -/
@[expose] def biqCurve [DecidableEq K] (hTwo : (2 : K) ≠ 0) (ch : BiqChart K) : WeierstrassCurve K :=
  ch.pencilCurve.scale ch.scaleU (ch.scaleU_ne_zero hTwo)

/-- The translation point `Q₁ = ch.pencilPoint.scale ch.scaleU` on `ch.biqCurve`. -/
@[expose] def biqQ1 [DecidableEq K] (hTwo : (2 : K) ≠ 0) (ch : BiqChart K) :
    Point (ch.biqCurve hTwo) :=
  ch.pencilPoint.scale ch.scaleU (ch.scaleU_ne_zero hTwo)

/-- Helper: `(1 : K) ≠ 0` from `(2 : K) ≠ 0`. -/
private theorem one_ne_zero (hTwo : (2 : K) ≠ 0) : (1 : K) ≠ 0 := fun h =>
  hTwo (by calc (2 : K) = 1 + 1 := by ring1
    _ = 0 + 0 := by rw [h]
    _ = 0 := by ring1)

/-- Helper: `(4 : K) ≠ 0` from `(2 : K) ≠ 0`. -/
private theorem four_ne_zero (hTwo : (2 : K) ≠ 0) : (4 : K) ≠ 0 := by
  have h22 := ExplicitField.mul_ne_zero hTwo hTwo
  rwa [show (2 : K) * 2 = 4 by ring1] at h22

/-- Helper: `(a / 2) ^ 2 = a ^ 2 / 4`. -/
private theorem div_two_sq (hTwo : (2 : K) ≠ 0) (a : K) : (a / 2) ^ 2 = a ^ 2 / 4 := by
  have h4 := four_ne_zero hTwo
  apply ExplicitField.eq_of_mul_eq_mul_right h4
  rw [ExplicitField.div_mul_cancel _ h4]
  calc (a / 2) ^ 2 * 4 = (a / 2 * 2) ^ 2 := by ring1
    _ = a ^ 2 := by rw [ExplicitField.div_mul_cancel _ hTwo]

/-- **6-variable Universal Scaling Theorem (generic branch `a₀ ≠ 0`)**:
the coefficients of `ch.biqCurve` and the coordinates of `ch.biqQ1` match the explicit
plane-cubic Weierstrass formulas `B₂, B₄, B₆` and `(0, c₃ d₂ / 2)`. -/
theorem biqCurve_eq_generic [DecidableEq K] (hTwo : (2 : K) ≠ 0) (ch : BiqChart K)
    (ha0 : ch.a0 ≠ 0) :
    let c3 := ch.a0 ^ 2
    let d3 := ch.b0 ^ 2 - ch.a0 * ch.a1 * ch.b0 + ch.a0 ^ 2 * ch.b1
    let c2 := ch.a0 * ch.a1 - 2 * ch.b0
    let d2 := ch.a0 ^ 2 * ch.b2 - ch.a0 * ch.a2 * ch.b0
    let c1 := ch.a0 * ch.a2
    (ch.biqCurve hTwo).b2 = -d3 - c1 * c3 + c2 ^ 2 / 4 ∧
      (ch.biqCurve hTwo).b4 = d3 * c1 * c3 - c2 * c3 * d2 / 2 ∧
      (ch.biqCurve hTwo).b6 = (c3 * d2) ^ 2 / 4 ∧
      ∃ hOn, ch.biqQ1 hTwo = .affine 0 (c3 * d2 / 2) hOn := by
  have h4 := four_ne_zero hTwo
  set det := ch.a0 * ch.b2 - ch.a2 * ch.b0
  have hDet : det ≠ 0 := ch.detHt_ne_zero
  set d0 := det ^ 2 / 2
  have hd0Ne : d0 ≠ 0 := ExplicitField.div_ne_zero (ExplicitField.square_nonzero_of_nonzero hDet) hTwo
  have hd0Mul : 2 * d0 = det ^ 2 := by
    calc 2 * d0 = det ^ 2 / 2 * 2 := by ring1
      _ = det ^ 2 := ExplicitField.div_mul_cancel _ hTwo
  have huEq : ch.scaleU = ch.a0 * det / 2 := by
    unfold scaleU; rw [ite_eq_left ha0]
  have huMul : 2 * ch.scaleU = ch.a0 * det := by
    rw [huEq]
    calc 2 * (ch.a0 * det / 2) = ch.a0 * det / 2 * 2 := by ring1
      _ = ch.a0 * det := ExplicitField.div_mul_cancel _ hTwo
  have hu2d0 : ch.scaleU ^ 2 / d0 = ch.a0 ^ 2 / 2 := by
    have hDen : 4 * d0 ≠ 0 := ExplicitField.mul_ne_zero h4 hd0Ne
    apply ExplicitField.eq_of_mul_eq_mul_right hDen
    calc ch.scaleU ^ 2 / d0 * (4 * d0) = (2 * ch.scaleU) ^ 2 * (d0 / d0) := by
          rw [ExplicitField.div_eq_mul_inv, ExplicitField.div_eq_mul_inv]; ring1
      _ = (ch.a0 * det) ^ 2 * 1 := by
          rw [huMul, ExplicitField.div_eq_mul_inv, ExplicitField.mul_inv_cancel _ hd0Ne]
      _ = ch.a0 ^ 2 * (2 * d0) := by rw [hd0Mul]; ring1
      _ = (ch.a0 ^ 2 / 2 * 2) * (2 * d0) := by rw [ExplicitField.div_mul_cancel _ hTwo]
      _ = ch.a0 ^ 2 / 2 * (4 * d0) := by ring1
  have hu2d0Mul : ch.scaleU ^ 2 * 2 = ch.a0 ^ 2 * d0 := by
    apply ExplicitField.eq_of_mul_eq_mul_right hTwo
    calc ch.scaleU ^ 2 * 2 * 2 = (2 * ch.scaleU) ^ 2 := by ring1
      _ = (ch.a0 * det) ^ 2 := by rw [huMul]
      _ = ch.a0 ^ 2 * (2 * d0) := by rw [hd0Mul]; ring1
      _ = ch.a0 ^ 2 * d0 * 2 := by ring1
  have hB2 : (ch.biqCurve hTwo).b2 =
      -(ch.b0 ^ 2 - ch.a0 * ch.a1 * ch.b0 + ch.a0 ^ 2 * ch.b1) - ch.a0 * ch.a2 * ch.a0 ^ 2 +
        (ch.a0 * ch.a1 - 2 * ch.b0) ^ 2 / 4 := by
    unfold biqCurve WeierstrassCurve.scale pencilCurve; dsimp only
    apply ExplicitField.eq_of_mul_eq_mul_right (ExplicitField.mul_ne_zero h4 hd0Ne)
    have hD2 : (ch.a1 ^ 2 / 2 - 2 * ch.b1 - 2 * ch.a0 * ch.a2) / d0 * d0 =
        ch.a1 ^ 2 / 2 - 2 * ch.b1 - 2 * ch.a0 * ch.a2 := ExplicitField.div_mul_cancel _ hd0Ne
    calc ch.scaleU ^ 2 * ((ch.a1 ^ 2 / 2 - 2 * ch.b1 - 2 * ch.a0 * ch.a2) / d0) * (4 * d0)
        = 2 * (ch.scaleU ^ 2 * 2) * ((ch.a1 ^ 2 / 2 - 2 * ch.b1 - 2 * ch.a0 * ch.a2) / d0 * d0) := by ring1
      _ = 2 * (ch.a0 ^ 2 * d0) * (ch.a1 ^ 2 / 2 - 2 * ch.b1 - 2 * ch.a0 * ch.a2) := by rw [hu2d0Mul, hD2]
      _ = ch.a0 ^ 2 * d0 * (ch.a1 ^ 2 / 2 * 2 - 4 * ch.b1 - 4 * ch.a0 * ch.a2) := by ring1
      _ = ch.a0 ^ 2 * d0 * (ch.a1 ^ 2 - 4 * ch.b1 - 4 * ch.a0 * ch.a2) := by
            rw [ExplicitField.div_mul_cancel _ hTwo]
      _ = (-(ch.b0 ^ 2 - ch.a0 * ch.a1 * ch.b0 + ch.a0 ^ 2 * ch.b1) - ch.a0 * ch.a2 * ch.a0 ^ 2) * (4 * d0) +
            ((ch.a0 * ch.a1 - 2 * ch.b0) ^ 2 / 4 * 4) * d0 := by
            rw [ExplicitField.div_mul_cancel _ h4]; ring1
      _ = (-(ch.b0 ^ 2 - ch.a0 * ch.a1 * ch.b0 + ch.a0 ^ 2 * ch.b1) - ch.a0 * ch.a2 * ch.a0 ^ 2 +
            (ch.a0 * ch.a1 - 2 * ch.b0) ^ 2 / 4) * (4 * d0) := by ring1
  have hB4 : (ch.biqCurve hTwo).b4 =
      (ch.b0 ^ 2 - ch.a0 * ch.a1 * ch.b0 + ch.a0 ^ 2 * ch.b1) * (ch.a0 * ch.a2) * ch.a0 ^ 2 -
        (ch.a0 * ch.a1 - 2 * ch.b0) * ch.a0 ^ 2 * (ch.a0 ^ 2 * ch.b2 - ch.a0 * ch.a2 * ch.b0) / 2 := by
    unfold biqCurve WeierstrassCurve.scale pencilCurve; dsimp only
    set d1 := 2 * ch.a0 * ch.a2 * ch.b1 - ch.a0 * ch.a1 * ch.b2 - ch.a1 * ch.a2 * ch.b0 + 2 * ch.b0 * ch.b2
    have hDen : 2 * d0 ^ 2 ≠ 0 :=
      ExplicitField.mul_ne_zero hTwo (ExplicitField.square_nonzero_of_nonzero hd0Ne)
    apply ExplicitField.eq_of_mul_eq_mul_right hDen
    have hd1 : d1 / d0 * d0 = d1 := ExplicitField.div_mul_cancel _ hd0Ne
    have hd3 : (2 : K) / d0 * d0 = 2 := ExplicitField.div_mul_cancel _ hd0Ne
    calc ch.scaleU ^ 4 * (d1 / d0 * (2 / d0)) * (2 * d0 ^ 2)
        = (ch.scaleU ^ 2 * 2) ^ 2 / 2 * (d1 / d0 * d0) * (2 / d0 * d0) := by
            apply ExplicitField.eq_of_mul_eq_mul_right hTwo
            calc ch.scaleU ^ 4 * (d1 / d0 * (2 / d0)) * (2 * d0 ^ 2) * 2
                = (ch.scaleU ^ 2 * 2) ^ 2 * (d1 / d0 * d0) * (2 / d0 * d0) := by ring1
              _ = ((ch.scaleU ^ 2 * 2) ^ 2 / 2 * 2) * (d1 / d0 * d0) * (2 / d0 * d0) := by
                    rw [ExplicitField.div_mul_cancel _ hTwo]
              _ = (ch.scaleU ^ 2 * 2) ^ 2 / 2 * (d1 / d0 * d0) * (2 / d0 * d0) * 2 := by ring1
      _ = (ch.a0 ^ 2 * d0) ^ 2 / 2 * d1 * 2 := by rw [hu2d0Mul, hd1, hd3]
      _ = ((ch.a0 ^ 2 * d0) ^ 2 / 2 * 2) * d1 := by ring1
      _ = ch.a0 ^ 4 * d0 ^ 2 * d1 := by rw [ExplicitField.div_mul_cancel _ hTwo]; ring1
      _ = ((ch.b0 ^ 2 - ch.a0 * ch.a1 * ch.b0 + ch.a0 ^ 2 * ch.b1) * (ch.a0 * ch.a2) * ch.a0 ^ 2 * 2 -
            ((ch.a0 * ch.a1 - 2 * ch.b0) * ch.a0 ^ 2 * (ch.a0 ^ 2 * ch.b2 - ch.a0 * ch.a2 * ch.b0) / 2 * 2)) *
            d0 ^ 2 := by
            rw [ExplicitField.div_mul_cancel _ hTwo]; dsimp only [d1]; ring1
      _ = ((ch.b0 ^ 2 - ch.a0 * ch.a1 * ch.b0 + ch.a0 ^ 2 * ch.b1) * (ch.a0 * ch.a2) * ch.a0 ^ 2 -
            (ch.a0 * ch.a1 - 2 * ch.b0) * ch.a0 ^ 2 * (ch.a0 ^ 2 * ch.b2 - ch.a0 * ch.a2 * ch.b0) / 2) *
            (2 * d0 ^ 2) := by ring1
  have hY : ch.scaleU ^ 3 * (2 / d0) = ch.a0 ^ 2 * (ch.a0 ^ 2 * ch.b2 - ch.a0 * ch.a2 * ch.b0) / 2 := by
    apply ExplicitField.eq_of_mul_eq_mul_right (ExplicitField.mul_ne_zero hTwo hd0Ne)
    calc ch.scaleU ^ 3 * (2 / d0) * (2 * d0)
        = (2 * ch.scaleU) * (ch.scaleU ^ 2 * 2) * (2 / d0 * d0) / 2 := by
            apply ExplicitField.eq_of_mul_eq_mul_right hTwo
            rw [ExplicitField.div_mul_cancel _ hTwo]; ring1
      _ = (ch.a0 * det) * (ch.a0 ^ 2 * d0) * 2 / 2 := by
            rw [huMul, hu2d0Mul, ExplicitField.div_mul_cancel _ hd0Ne]
      _ = (ch.a0 * det) * (ch.a0 ^ 2 * d0) * (2 / 2) := by
            rw [ExplicitField.div_eq_mul_inv, ExplicitField.div_eq_mul_inv]; ring1
      _ = (ch.a0 * det) * (ch.a0 ^ 2 * d0) * 1 := by
            rw [ExplicitField.div_eq_mul_inv, ExplicitField.mul_inv_cancel 2 hTwo]
      _ = (ch.a0 ^ 2 * (ch.a0 ^ 2 * ch.b2 - ch.a0 * ch.a2 * ch.b0) / 2 * 2) * d0 := by
            rw [ExplicitField.div_mul_cancel _ hTwo]; dsimp only [det]; ring1
      _ = ch.a0 ^ 2 * (ch.a0 ^ 2 * ch.b2 - ch.a0 * ch.a2 * ch.b0) / 2 * (2 * d0) := by ring1
  have hB6 : (ch.biqCurve hTwo).b6 =
      (ch.a0 ^ 2 * (ch.a0 ^ 2 * ch.b2 - ch.a0 * ch.a2 * ch.b0)) ^ 2 / 4 := by
    unfold biqCurve WeierstrassCurve.scale pencilCurve; dsimp only
    calc ch.scaleU ^ 6 * (2 / d0) ^ 2 = (ch.scaleU ^ 3 * (2 / d0)) ^ 2 := by ring1
      _ = (ch.a0 ^ 2 * (ch.a0 ^ 2 * ch.b2 - ch.a0 * ch.a2 * ch.b0) / 2) ^ 2 := by rw [hY]
      _ = (ch.a0 ^ 2 * (ch.a0 ^ 2 * ch.b2 - ch.a0 * ch.a2 * ch.b0)) ^ 2 / 4 := div_two_sq hTwo _
  refine ⟨hB2, hB4, hB6, ?_⟩
  refine ⟨by
      unfold WeierstrassCurve.evalCubic; rw [hB6, div_two_sq hTwo]; ring1, ?_⟩
  unfold biqQ1 pencilPoint Point.scale; dsimp only
  exact Point.affine_ext (by ring1) hY

/-- **6-variable Universal Scaling Theorem (inflection branch `a₀ = 0`)**:
the coefficients of `ch.biqCurve` and the coordinates of `ch.biqQ1` match the explicit
inflection Weierstrass formulas `a₁²/4 - b₁`, `-b₀(a₁ a₂/2 - b₂)`, `(b₀ a₂/2)²`, `(0, b₀ a₂/2)`. -/
theorem biqCurve_eq_inflection [DecidableEq K] (hTwo : (2 : K) ≠ 0) (ch : BiqChart K)
    (ha0 : ch.a0 = 0) :
    (ch.biqCurve hTwo).b2 = ch.a1 ^ 2 / 4 - ch.b1 ∧
      (ch.biqCurve hTwo).b4 = -ch.b0 * (ch.a1 * ch.a2 / 2 - ch.b2) ∧
      (ch.biqCurve hTwo).b6 = (ch.b0 * ch.a2) ^ 2 / 4 ∧
      ∃ hOn, ch.biqQ1 hTwo = .affine 0 (ch.b0 * ch.a2 / 2) hOn := by
  have h4 := four_ne_zero hTwo
  set det := ch.a0 * ch.b2 - ch.a2 * ch.b0
  have hDet : det ≠ 0 := ch.detHt_ne_zero
  have hDetEq : det = -(ch.a2 * ch.b0) := by dsimp only [det]; rw [ha0]; ring1
  set d0 := det ^ 2 / 2
  have hd0Ne : d0 ≠ 0 := ExplicitField.div_ne_zero (ExplicitField.square_nonzero_of_nonzero hDet) hTwo
  have hd0Mul : 2 * d0 = (ch.a2 * ch.b0) ^ 2 := by
    calc 2 * d0 = det ^ 2 / 2 * 2 := by ring1
      _ = det ^ 2 := ExplicitField.div_mul_cancel _ hTwo
      _ = (ch.a2 * ch.b0) ^ 2 := by rw [hDetEq]; ring1
  have huEq : ch.scaleU = ch.a2 * ch.b0 / 2 := by
    unfold scaleU; rw [ite_eq_right (fun h => h ha0)]
  have huMul : 2 * ch.scaleU = ch.a2 * ch.b0 := by
    rw [huEq]
    calc 2 * (ch.a2 * ch.b0 / 2) = ch.a2 * ch.b0 / 2 * 2 := by ring1
      _ = ch.a2 * ch.b0 := ExplicitField.div_mul_cancel _ hTwo
  have hu2d0Mul : ch.scaleU ^ 2 * 2 = d0 := by
    apply ExplicitField.eq_of_mul_eq_mul_right hTwo
    calc ch.scaleU ^ 2 * 2 * 2 = (2 * ch.scaleU) ^ 2 := by ring1
      _ = (ch.a2 * ch.b0) ^ 2 := by rw [huMul]
      _ = 2 * d0 := hd0Mul.symm
      _ = d0 * 2 := by ring1
  have hB2 : (ch.biqCurve hTwo).b2 = ch.a1 ^ 2 / 4 - ch.b1 := by
    unfold biqCurve WeierstrassCurve.scale pencilCurve; dsimp only
    apply ExplicitField.eq_of_mul_eq_mul_right (ExplicitField.mul_ne_zero h4 hd0Ne)
    have hD2 : (ch.a1 ^ 2 / 2 - 2 * ch.b1 - 2 * ch.a0 * ch.a2) / d0 * d0 =
        ch.a1 ^ 2 / 2 - 2 * ch.b1 - 2 * ch.a0 * ch.a2 := ExplicitField.div_mul_cancel _ hd0Ne
    calc ch.scaleU ^ 2 * ((ch.a1 ^ 2 / 2 - 2 * ch.b1 - 2 * ch.a0 * ch.a2) / d0) * (4 * d0)
        = 2 * (ch.scaleU ^ 2 * 2) * ((ch.a1 ^ 2 / 2 - 2 * ch.b1 - 2 * ch.a0 * ch.a2) / d0 * d0) := by ring1
      _ = 2 * d0 * (ch.a1 ^ 2 / 2 - 2 * ch.b1 - 2 * ch.a0 * ch.a2) := by rw [hu2d0Mul, hD2]
      _ = d0 * (ch.a1 ^ 2 / 2 * 2 - 4 * ch.b1 - 4 * 0 * ch.a2) := by rw [ha0]; ring1
      _ = d0 * (ch.a1 ^ 2 - 4 * ch.b1) := by rw [ExplicitField.div_mul_cancel _ hTwo]; ring1
      _ = (ch.a1 ^ 2 / 4 * 4 - 4 * ch.b1) * d0 := by rw [ExplicitField.div_mul_cancel _ h4]; ring1
      _ = (ch.a1 ^ 2 / 4 - ch.b1) * (4 * d0) := by ring1
  have hB4 : (ch.biqCurve hTwo).b4 = -ch.b0 * (ch.a1 * ch.a2 / 2 - ch.b2) := by
    unfold biqCurve WeierstrassCurve.scale pencilCurve; dsimp only
    set d1 := 2 * ch.a0 * ch.a2 * ch.b1 - ch.a0 * ch.a1 * ch.b2 - ch.a1 * ch.a2 * ch.b0 + 2 * ch.b0 * ch.b2
    have hd1Eq : d1 = -ch.a1 * ch.a2 * ch.b0 + 2 * ch.b0 * ch.b2 := by dsimp only [d1]; rw [ha0]; ring1
    have hDen : 2 * d0 ^ 2 ≠ 0 :=
      ExplicitField.mul_ne_zero hTwo (ExplicitField.square_nonzero_of_nonzero hd0Ne)
    apply ExplicitField.eq_of_mul_eq_mul_right hDen
    have hd1 : d1 / d0 * d0 = d1 := ExplicitField.div_mul_cancel _ hd0Ne
    have hd3 : (2 : K) / d0 * d0 = 2 := ExplicitField.div_mul_cancel _ hd0Ne
    calc ch.scaleU ^ 4 * (d1 / d0 * (2 / d0)) * (2 * d0 ^ 2)
        = (ch.scaleU ^ 2 * 2) ^ 2 * (d1 / d0 * d0) * (2 / d0 * d0) / 2 := by
            apply ExplicitField.eq_of_mul_eq_mul_right hTwo
            rw [ExplicitField.div_mul_cancel _ hTwo]; ring1
      _ = d0 ^ 2 * d1 * 2 / 2 := by rw [hu2d0Mul, hd1, hd3]
      _ = d0 ^ 2 * d1 * (2 * (2 : K)⁻¹) := by rw [ExplicitField.div_eq_mul_inv]; ring1
      _ = d0 ^ 2 * (-ch.a1 * ch.a2 * ch.b0 + 2 * ch.b0 * ch.b2) := by
            rw [ExplicitField.mul_inv_cancel 2 hTwo, hd1Eq]; ring1
      _ = (-ch.b0 * (ch.a1 * ch.a2 / 2 * 2 - 2 * ch.b2)) * d0 ^ 2 := by
            rw [ExplicitField.div_mul_cancel _ hTwo]; ring1
      _ = -ch.b0 * (ch.a1 * ch.a2 / 2 - ch.b2) * (2 * d0 ^ 2) := by ring1
  have hY : ch.scaleU ^ 3 * (2 / d0) = ch.b0 * ch.a2 / 2 := by
    apply ExplicitField.eq_of_mul_eq_mul_right (ExplicitField.mul_ne_zero hTwo hd0Ne)
    calc ch.scaleU ^ 3 * (2 / d0) * (2 * d0)
        = (2 * ch.scaleU) * (ch.scaleU ^ 2 * 2) * (2 / d0 * d0) / 2 := by
            apply ExplicitField.eq_of_mul_eq_mul_right hTwo
            rw [ExplicitField.div_mul_cancel _ hTwo]; ring1
      _ = (ch.a2 * ch.b0) * d0 * 2 / 2 := by
            rw [huMul, hu2d0Mul, ExplicitField.div_mul_cancel _ hd0Ne]
      _ = (ch.a2 * ch.b0) * d0 * (2 * (2 : K)⁻¹) := by rw [ExplicitField.div_eq_mul_inv]; ring1
      _ = (ch.b0 * ch.a2 / 2 * 2) * d0 := by
            rw [ExplicitField.mul_inv_cancel 2 hTwo, ExplicitField.div_mul_cancel _ hTwo]; ring1
      _ = ch.b0 * ch.a2 / 2 * (2 * d0) := by ring1
  have hB6 : (ch.biqCurve hTwo).b6 = (ch.b0 * ch.a2) ^ 2 / 4 := by
    unfold biqCurve WeierstrassCurve.scale pencilCurve; dsimp only
    calc ch.scaleU ^ 6 * (2 / d0) ^ 2 = (ch.scaleU ^ 3 * (2 / d0)) ^ 2 := by ring1
      _ = (ch.b0 * ch.a2 / 2) ^ 2 := by rw [hY]
      _ = (ch.b0 * ch.a2) ^ 2 / 4 := div_two_sq hTwo _
  refine ⟨hB2, hB4, hB6, ?_⟩
  refine ⟨by unfold WeierstrassCurve.evalCubic; rw [hB6, div_two_sq hTwo]; ring1, ?_⟩
  unfold biqQ1 pencilPoint Point.scale; dsimp only
  exact Point.affine_ext (by ring1) hY

/-- Auxiliary reflection point `Q_R` on `ch.biqCurve`:
`(d₃, (-c₂ d₃ + c₃ d₂)/2)` when `a₀ ≠ 0`, and `𝒪` (inflection) when `a₀ = 0`. -/
@[expose] def biqQR [DecidableEq K] (hTwo : (2 : K) ≠ 0) (ch : BiqChart K) :
    Point (ch.biqCurve hTwo) :=
  if ha0 : ch.a0 ≠ 0 then
    let c3 := ch.a0 ^ 2
    let d3 := ch.b0 ^ 2 - ch.a0 * ch.a1 * ch.b0 + ch.a0 ^ 2 * ch.b1
    let c2 := ch.a0 * ch.a1 - 2 * ch.b0
    let d2 := ch.a0 ^ 2 * ch.b2 - ch.a0 * ch.a2 * ch.b0
    .affine d3 ((-c2 * d3 + c3 * d2) / 2) (by
      rcases ch.biqCurve_eq_generic hTwo ha0 with ⟨hB2, hB4, hB6, _⟩
      unfold WeierstrassCurve.evalCubic
      rw [hB2, hB4, hB6, div_two_sq hTwo]
      have h4 := four_ne_zero hTwo
      apply ExplicitField.eq_of_mul_eq_mul_right h4
      rw [ExplicitField.div_mul_cancel _ h4]
      calc (-c2 * d3 + c3 * d2) ^ 2
          = (d3 ^ 3 + (-(d3) - ch.a0 * ch.a2 * c3) * d3 ^ 2 + d3 * (ch.a0 * ch.a2) * c3 * d3) * 4 +
              (c2 ^ 2 / 4 * 4) * d3 ^ 2 - 2 * (c2 * c3 * d2 / 2 * 2) * d3 +
              ((c3 * d2) ^ 2 / 4 * 4) := by
              rw [ExplicitField.div_mul_cancel _ h4, ExplicitField.div_mul_cancel _ hTwo,
                ExplicitField.div_mul_cancel _ h4]; ring1
        _ = (d3 ^ 3 + (-d3 - ch.a0 * ch.a2 * c3 + c2 ^ 2 / 4) * d3 ^ 2 +
              (d3 * (ch.a0 * ch.a2) * c3 - c2 * c3 * d2 / 2) * d3 + (c3 * d2) ^ 2 / 4) * 4 := by ring1)
  else
    .zero

/-! ## Total bijection `BiqFlag ch.mat ↔ Point (ch.biqCurve hTwo)` -/

/-- Exact curve identity for the generic `a₀ ≠ 0` Weierstrass map from affine `(Z_c, s_c)`
satisfying `s_c² + (a₂ + a₁ Z_c + a₀ Z_c²) s_c + (b₂ Z_c + b₁ Z_c² + b₀ Z_c³) = 0`. -/
theorem generic_affine_onCurve [DecidableEq K] (hTwo : (2 : K) ≠ 0) (ch : BiqChart K)
    (ha0 : ch.a0 ≠ 0) {Zc sc : K}
    (hEq : sc ^ 2 + (ch.a2 + ch.a1 * Zc + ch.a0 * Zc ^ 2) * sc +
      (ch.b2 * Zc + ch.b1 * Zc ^ 2 + ch.b0 * Zc ^ 3) = 0) :
    let c3 := ch.a0 ^ 2
    let d3 := ch.b0 ^ 2 - ch.a0 * ch.a1 * ch.b0 + ch.a0 ^ 2 * ch.b1
    let c2 := ch.a0 * ch.a1 - 2 * ch.b0
    let d2 := ch.a0 ^ 2 * ch.b2 - ch.a0 * ch.a2 * ch.b0
    let S := ch.a0 * sc + ch.b0 * Zc
    let W := (c3 * S + d3) * Zc
    let X := -(c3 * S)
    let Y := c3 * W + (-c2 * X + c3 * d2) / 2
    Y ^ 2 = (ch.biqCurve hTwo).evalCubic X := by
  rcases ch.biqCurve_eq_generic hTwo ha0 with ⟨hB2, hB4, hB6, _⟩
  set c3 := ch.a0 ^ 2
  set d3 := ch.b0 ^ 2 - ch.a0 * ch.a1 * ch.b0 + ch.a0 ^ 2 * ch.b1
  set c2 := ch.a0 * ch.a1 - 2 * ch.b0
  set d2 := ch.a0 ^ 2 * ch.b2 - ch.a0 * ch.a2 * ch.b0
  set c1 := ch.a0 * ch.a2
  set S := ch.a0 * sc + ch.b0 * Zc
  set W := (c3 * S + d3) * Zc
  set X := -(c3 * S)
  -- First prove the clean quadratic identity in (Zc, S):
  -- (c3*S + d3)*Zc^2 + (c2*S + d2)*Zc + (S^2 + c1*S) = 0!
  have hQuad : (c3 * S + d3) * Zc ^ 2 + (c2 * S + d2) * Zc + (S ^ 2 + c1 * S) = 0 := by
    calc (c3 * S + d3) * Zc ^ 2 + (c2 * S + d2) * Zc + (S ^ 2 + c1 * S)
        = ch.a0 ^ 2 * (sc ^ 2 + (ch.a2 + ch.a1 * Zc + ch.a0 * Zc ^ 2) * sc +
            (ch.b2 * Zc + ch.b1 * Zc ^ 2 + ch.b0 * Zc ^ 3)) := by
            dsimp only [c3, d3, c2, d2, c1, S]; ring1
      _ = ch.a0 ^ 2 * 0 := by rw [hEq]
      _ = 0 := by ring1
  -- Multiply hQuad by c3 * (c3 * S + d3): W^2 + (c2*S + d2)*W + (c3*S + d3)*(S^2 + c1*S) = 0!
  have hW : W ^ 2 + (c2 * S + d2) * W + (c3 * S + d3) * (S ^ 2 + c1 * S) = 0 := by
    calc W ^ 2 + (c2 * S + d2) * W + (c3 * S + d3) * (S ^ 2 + c1 * S)
        = (c3 * S + d3) * ((c3 * S + d3) * Zc ^ 2 + (c2 * S + d2) * Zc + (S ^ 2 + c1 * S)) := by
            dsimp only [W]; ring1
      _ = (c3 * S + d3) * 0 := by rw [hQuad]
      _ = 0 := by ring1
  -- Multiply by c3^2: Y0^2 + (-c2 X + c3 d2) Y0 = X^3 + (-d3 - c1 c3) X^2 + (d3 c1 c3) X!
  have h4 := four_ne_zero hTwo
  unfold WeierstrassCurve.evalCubic
  rw [hB2, hB4, hB6]
  apply ExplicitField.eq_of_mul_eq_mul_right h4
  have h2m : (-c2 * X + c3 * d2) / 2 * 2 = -c2 * X + c3 * d2 := ExplicitField.div_mul_cancel _ hTwo
  have hDiv4a : c2 ^ 2 / 4 * 4 = c2 ^ 2 := ExplicitField.div_mul_cancel _ h4
  have hDiv2b : c2 * c3 * d2 / 2 * 2 = c2 * c3 * d2 := ExplicitField.div_mul_cancel _ hTwo
  have hDiv4c : (c3 * d2) ^ 2 / 4 * 4 = (c3 * d2) ^ 2 := ExplicitField.div_mul_cancel _ h4
  calc (c3 * W + (-c2 * X + c3 * d2) / 2) ^ 2 * 4
      = (2 * (c3 * W) + (-c2 * X + c3 * d2) / 2 * 2) ^ 2 := by ring1
    _ = (2 * (c3 * W) + (-c2 * X + c3 * d2)) ^ 2 := by rw [h2m]
    _ = 4 * c3 ^ 2 * (W ^ 2 + (c2 * S + d2) * W + (c3 * S + d3) * (S ^ 2 + c1 * S)) +
          (4 * (X ^ 3 + (-d3 - c1 * c3) * X ^ 2 + d3 * c1 * c3 * X) +
            c2 ^ 2 * X ^ 2 - 2 * (c2 * c3 * d2) * X + (c3 * d2) ^ 2) := by
          dsimp only [X]; ring1
    _ = 4 * c3 ^ 2 * 0 + (4 * (X ^ 3 + (-d3 - c1 * c3) * X ^ 2 + d3 * c1 * c3 * X) +
          (c2 ^ 2 / 4 * 4) * X ^ 2 - 2 * (c2 * c3 * d2 / 2 * 2) * X + ((c3 * d2) ^ 2 / 4 * 4)) := by
          rw [hW, hDiv4a, hDiv2b, hDiv4c]
    _ = (X ^ 3 + (-d3 - c1 * c3 + c2 ^ 2 / 4) * X ^ 2 + (d3 * c1 * c3 - c2 * c3 * d2 / 2) * X +
          (c3 * d2) ^ 2 / 4) * 4 := by ring1

/-- Exact curve identity for the inflection `a₀ = 0` Weierstrass map from affine `(Z_c, s_c)`. -/
theorem inflection_affine_onCurve [DecidableEq K] (hTwo : (2 : K) ≠ 0) (ch : BiqChart K)
    (ha0 : ch.a0 = 0) {Zc sc : K}
    (hEq : sc ^ 2 + (ch.a2 + ch.a1 * Zc) * sc +
      (ch.b2 * Zc + ch.b1 * Zc ^ 2 + ch.b0 * Zc ^ 3) = 0) :
    let X := -(ch.b0 * Zc)
    let Y := ch.b0 * (sc + (ch.a2 + ch.a1 * Zc) / 2)
    Y ^ 2 = (ch.biqCurve hTwo).evalCubic X := by
  rcases ch.biqCurve_eq_inflection hTwo ha0 with ⟨hB2, hB4, hB6, _⟩
  have h4 := four_ne_zero hTwo
  unfold WeierstrassCurve.evalCubic
  rw [hB2, hB4, hB6]
  apply ExplicitField.eq_of_mul_eq_mul_right h4
  have h2a : (ch.a2 + ch.a1 * Zc) / 2 * 2 = ch.a2 + ch.a1 * Zc := ExplicitField.div_mul_cancel _ hTwo
  have h4a : ch.a1 ^ 2 / 4 * 4 = ch.a1 ^ 2 := ExplicitField.div_mul_cancel _ h4
  have h2b : ch.a1 * ch.a2 / 2 * 2 = ch.a1 * ch.a2 := ExplicitField.div_mul_cancel _ hTwo
  have h4c : (ch.b0 * ch.a2) ^ 2 / 4 * 4 = (ch.b0 * ch.a2) ^ 2 := ExplicitField.div_mul_cancel _ h4
  calc (ch.b0 * (sc + (ch.a2 + ch.a1 * Zc) / 2)) ^ 2 * 4
      = ch.b0 ^ 2 * (2 * sc + (ch.a2 + ch.a1 * Zc) / 2 * 2) ^ 2 := by ring1
    _ = ch.b0 ^ 2 * (2 * sc + (ch.a2 + ch.a1 * Zc)) ^ 2 := by rw [h2a]
    _ = 4 * ch.b0 ^ 2 * (sc ^ 2 + (ch.a2 + ch.a1 * Zc) * sc +
          (ch.b2 * Zc + ch.b1 * Zc ^ 2 + ch.b0 * Zc ^ 3)) +
        (4 * ((-(ch.b0 * Zc)) ^ 3 - ch.b1 * (-(ch.b0 * Zc)) ^ 2 + ch.b0 * ch.b2 * (-(ch.b0 * Zc))) +
          ch.a1 ^ 2 * (-(ch.b0 * Zc)) ^ 2 - 2 * ch.b0 * (ch.a1 * ch.a2) * (-(ch.b0 * Zc)) +
          (ch.b0 * ch.a2) ^ 2) := by ring1
    _ = 4 * ch.b0 ^ 2 * 0 +
        (4 * ((-(ch.b0 * Zc)) ^ 3 - ch.b1 * (-(ch.b0 * Zc)) ^ 2 + ch.b0 * ch.b2 * (-(ch.b0 * Zc))) +
          (ch.a1 ^ 2 / 4 * 4) * (-(ch.b0 * Zc)) ^ 2 - 2 * ch.b0 * (ch.a1 * ch.a2 / 2 * 2) * (-(ch.b0 * Zc)) +
          ((ch.b0 * ch.a2) ^ 2 / 4 * 4)) := by rw [hEq, h4a, h2b, h4c]
    _ = ((-(ch.b0 * Zc)) ^ 3 + (ch.a1 ^ 2 / 4 - ch.b1) * (-(ch.b0 * Zc)) ^ 2 +
          -ch.b0 * (ch.a1 * ch.a2 / 2 - ch.b2) * (-(ch.b0 * Zc)) + (ch.b0 * ch.a2) ^ 2 / 4) * 4 := by ring1

/-- Explicit `evalBiq ch.mat u s` expansion. -/
theorem evalBiq_chart (ch : BiqChart K) (u s : P1Point K) :
    evalBiq ch.mat u s =
      s.u0 ^ 2 * (u.u0 * u.u1) +
        s.u0 * s.u1 * (ch.a2 * u.u0 ^ 2 + ch.a1 * u.u0 * u.u1 + ch.a0 * u.u1 ^ 2) +
        s.u1 ^ 2 * (ch.b2 * u.u0 ^ 2 + ch.b1 * u.u0 * u.u1 + ch.b0 * u.u1 ^ 2) := by
  unfold evalBiq mat P1Point.veronese Mat3.mulVec Vec3.dot; ring1

/-- Affine chart equation for any flag `f : BiqFlag ch.mat` with `f.u.u0 ≠ 0` and `f.s.u1 ≠ 0`. -/
theorem affine_chart_eq [DecidableEq K] (ch : BiqChart K) (f : BiqFlag ch.mat)
    (hu0 : f.u.u0 ≠ 0) (hs1 : f.s.u1 ≠ 0) :
    let Zc := f.u.u1 / f.u.u0
    let sc := (f.s.u0 / f.s.u1) * Zc
    sc ^ 2 + (ch.a2 + ch.a1 * Zc + ch.a0 * Zc ^ 2) * sc +
      (ch.b2 * Zc + ch.b1 * Zc ^ 2 + ch.b0 * Zc ^ 3) = 0 := by
  -- Note: when f.u.u1 = 0, Zc = 0, sc = 0, LHS = 0 identically!
  -- When f.u.u1 ≠ 0, multiply by f.u.u0^3 * f.s.u1^2 ≠ 0 and use f.onBiq!
  dsimp only
  by_cases hu1 : f.u.u1 = 0
  · rw [hu1, show (0 : K) / f.u.u0 = 0 by rw [ExplicitField.div_eq_mul_inv]; ring1]; ring1
  · have hDen : f.u.u0 ^ 3 * f.s.u1 ^ 2 ≠ 0 :=
      ExplicitField.mul_ne_zero (ExplicitField.pow_ne_zero_of_ne_zero hu0 3)
        (ExplicitField.square_nonzero_of_nonzero hs1)
    apply ExplicitField.eq_zero_of_mul_eq_zero_right hDen
    have hZ : f.u.u1 / f.u.u0 * f.u.u0 = f.u.u1 := ExplicitField.div_mul_cancel _ hu0
    have hS : f.s.u0 / f.s.u1 * f.s.u1 = f.s.u0 := ExplicitField.div_mul_cancel _ hs1
    have hB := f.onBiq
    rw [evalBiq_chart] at hB
    calc ((f.s.u0 / f.s.u1 * (f.u.u1 / f.u.u0)) ^ 2 +
            (ch.a2 + ch.a1 * (f.u.u1 / f.u.u0) + ch.a0 * (f.u.u1 / f.u.u0) ^ 2) *
              (f.s.u0 / f.s.u1 * (f.u.u1 / f.u.u0)) +
            (ch.b2 * (f.u.u1 / f.u.u0) + ch.b1 * (f.u.u1 / f.u.u0) ^ 2 +
              ch.b0 * (f.u.u1 / f.u.u0) ^ 3)) * (f.u.u0 ^ 3 * f.s.u1 ^ 2)
        = (f.u.u1 / f.u.u0 * f.u.u0) *
            ((f.s.u0 / f.s.u1 * f.s.u1) ^ 2 * (f.u.u0 * (f.u.u1 / f.u.u0 * f.u.u0)) +
              (f.s.u0 / f.s.u1 * f.s.u1) * f.s.u1 *
                (ch.a2 * f.u.u0 ^ 2 + ch.a1 * f.u.u0 * (f.u.u1 / f.u.u0 * f.u.u0) +
                  ch.a0 * (f.u.u1 / f.u.u0 * f.u.u0) ^ 2) +
              f.s.u1 ^ 2 *
                (ch.b2 * f.u.u0 ^ 2 + ch.b1 * f.u.u0 * (f.u.u1 / f.u.u0 * f.u.u0) +
                  ch.b0 * (f.u.u1 / f.u.u0 * f.u.u0) ^ 2)) := by ring1
      _ = f.u.u1 *
            (f.s.u0 ^ 2 * (f.u.u0 * f.u.u1) +
              f.s.u0 * f.s.u1 * (ch.a2 * f.u.u0 ^ 2 + ch.a1 * f.u.u0 * f.u.u1 + ch.a0 * f.u.u1 ^ 2) +
              f.s.u1 ^ 2 * (ch.b2 * f.u.u0 ^ 2 + ch.b1 * f.u.u0 * f.u.u1 + ch.b0 * f.u.u1 ^ 2)) := by
            rw [hZ, hS]
      _ = f.u.u1 * 0 := by rw [hB]
      _ = 0 := by ring1

/-- Total explicit map `toElliptic : BiqFlag ch.mat → Point (ch.biqCurve hTwo)` handling all
special flags (`q₀`, `σ₁(q₀)`, `R`) and both `a₀ ≠ 0` and `a₀ = 0` branches. -/
@[expose] def toElliptic [DecidableEq K] (hTwo : (2 : K) ≠ 0) (ch : BiqChart K)
    (f : BiqFlag ch.mat) : Point (ch.biqCurve hTwo) :=
  if ha0 : ch.a0 ≠ 0 then
    if hs1 : f.s.u1 = 0 then
      if hu1 : f.u.u1 = 0 then
        -- q₀ = ([1:0], [1:0]) → affine point with Zc = 0, sc = -a₂!
        let c3 := ch.a0 ^ 2
        let c2 := ch.a0 * ch.a1 - 2 * ch.b0
        let d2 := ch.a0 ^ 2 * ch.b2 - ch.a0 * ch.a2 * ch.b0
        let X := c3 * (ch.a0 * ch.a2)
        let Y := (-c2 * X + c3 * d2) / 2
        .affine X Y (by
          have h := ch.generic_affine_onCurve hTwo ha0 (Zc := 0) (sc := -ch.a2) (by ring1)
          dsimp only at h
          have hX : -(ch.a0 ^ 2 * (ch.a0 * -ch.a2 + ch.b0 * 0)) = X := by dsimp only [X, c3]; ring1
          have hY : ch.a0 ^ 2 * ((ch.a0 ^ 2 * (ch.a0 * -ch.a2 + ch.b0 * 0) +
              (ch.b0 ^ 2 - ch.a0 * ch.a1 * ch.b0 + ch.a0 ^ 2 * ch.b1)) * 0) +
              (-(ch.a0 * ch.a1 - 2 * ch.b0) * X + ch.a0 ^ 2 * (ch.a0 ^ 2 * ch.b2 - ch.a0 * ch.a2 * ch.b0)) / 2 = Y := by
            dsimp only [Y, c3, c2, d2]; ring1
          rw [hX, hY] at h; exact h)
      else
        -- σ₁(q₀) = ([0:1], [1:0]) → point at infinity 𝒪!
        .zero
    else if hu0 : f.u.u0 = 0 then
      -- R = ([0:1], [-b₀:a₀]) → -Q_R!
      (ch.biqQR hTwo).neg
    else
      let Zc := f.u.u1 / f.u.u0
      let sc := (f.s.u0 / f.s.u1) * Zc
      let c3 := ch.a0 ^ 2
      let d3 := ch.b0 ^ 2 - ch.a0 * ch.a1 * ch.b0 + ch.a0 ^ 2 * ch.b1
      let c2 := ch.a0 * ch.a1 - 2 * ch.b0
      let d2 := ch.a0 ^ 2 * ch.b2 - ch.a0 * ch.a2 * ch.b0
      let S := ch.a0 * sc + ch.b0 * Zc
      let W := (c3 * S + d3) * Zc
      let X := -(c3 * S)
      let Y := c3 * W + (-c2 * X + c3 * d2) / 2
      .affine X Y (ch.generic_affine_onCurve hTwo ha0 (ch.affine_chart_eq f hu0 hs1))
  else
    have ha0' : ch.a0 = 0 := by
      by_cases h : ch.a0 = 0
      · exact h
      · exact False.elim (ha0 h)
    if hs1 : f.s.u1 = 0 then
      if hu1 : f.u.u1 = 0 then
        -- q₀ = ([1:0], [1:0]) → -Q₁!
        (ch.biqQ1 hTwo).neg
      else
        -- σ₁(q₀) = ([0:1], [1:0]) → 𝒪!
        .zero
    else
      -- In inflection branch a₀ = 0, b₀ ≠ 0 forces f.u.u0 ≠ 0 whenever f.s.u1 ≠ 0!
      have hu0 : f.u.u0 ≠ 0 := by
        intro hu0Zero
        have hu1Ne : f.u.u1 ≠ 0 := by
          rcases f.u.nonzero with h0 | h1
          · exact False.elim (h0 hu0Zero)
          · exact h1
        have hB := f.onBiq
        rw [evalBiq_chart, hu0Zero, ha0'] at hB
        have hProd : ch.b0 * (f.s.u1 ^ 2 * f.u.u1 ^ 2) = 0 := by
          calc ch.b0 * (f.s.u1 ^ 2 * f.u.u1 ^ 2)
              = f.s.u0 ^ 2 * (0 * f.u.u1) +
                f.s.u0 * f.s.u1 * (ch.a2 * 0 ^ 2 + ch.a1 * 0 * f.u.u1 + 0 * f.u.u1 ^ 2) +
                f.s.u1 ^ 2 * (ch.b2 * 0 ^ 2 + ch.b1 * 0 * f.u.u1 + ch.b0 * f.u.u1 ^ 2) := by ring1
            _ = 0 := hB
        have hb0 : ch.b0 = 0 := ExplicitField.eq_zero_of_mul_eq_zero_right
          (ExplicitField.mul_ne_zero (ExplicitField.square_nonzero_of_nonzero hs1)
            (ExplicitField.square_nonzero_of_nonzero hu1Ne)) hProd
        apply ch.detHt_ne_zero
        rw [ha0', hb0]; ring1
      let Zc := f.u.u1 / f.u.u0
      let sc := (f.s.u0 / f.s.u1) * Zc
      let X := -(ch.b0 * Zc)
      let Y := ch.b0 * (sc + (ch.a2 + ch.a1 * Zc) / 2)
      .affine X Y (ch.inflection_affine_onCurve hTwo ha0' (by
        have hEq := ch.affine_chart_eq f hu0 hs1
        rw [ha0'] at hEq
        calc sc ^ 2 + (ch.a2 + ch.a1 * Zc) * sc + (ch.b2 * Zc + ch.b1 * Zc ^ 2 + ch.b0 * Zc ^ 3)
            = sc ^ 2 + (ch.a2 + ch.a1 * Zc + 0 * Zc ^ 2) * sc +
                (ch.b2 * Zc + ch.b1 * Zc ^ 2 + ch.b0 * Zc ^ 3) := by ring1
          _ = 0 := hEq))

/-- `toElliptic` is invariant under `BiqFlag.Eq`. -/
theorem toElliptic_congr [DecidableEq K] (hTwo : (2 : K) ≠ 0) (ch : BiqChart K)
    {f₁ f₂ : BiqFlag ch.mat} (hEq : f₁.Eq f₂) :
    ch.toElliptic hTwo f₁ = ch.toElliptic hTwo f₂ := by
  rcases (P1Point.eq_iff_exists_scale f₁.u f₂.u).mp hEq.1 with ⟨cu, hcu, hu0, hu1⟩
  rcases (P1Point.eq_iff_exists_scale f₁.s f₂.s).mp hEq.2 with ⟨cs, hcs, hs0, hs1⟩
  have hZeroIff : ∀ (c x : K), c ≠ 0 → (c * x = 0 ↔ x = 0) := fun c x hc =>
    ⟨fun h => ExplicitField.eq_zero_of_mul_eq_zero_left hc h, fun h => by rw [h, mul_zero]⟩
  have hDivEq : ∀ (c a b : K), c ≠ 0 → b ≠ 0 → (c * a) / (c * b) = a / b := fun c a b hc hb => by
    have hcb : c * b ≠ 0 := ExplicitField.mul_ne_zero hc hb
    apply ExplicitField.eq_of_mul_eq_mul_right hcb
    rw [ExplicitField.div_mul_cancel _ hcb]
    calc c * a = c * (a / b * b) := by rw [ExplicitField.div_mul_cancel _ hb]
      _ = a / b * (c * b) := by ring1
  unfold toElliptic
  by_cases ha0 : ch.a0 ≠ 0
  · rw [dite_eq_left ha0, dite_eq_left ha0]
    by_cases h2s : f₂.s.u1 = 0
    · have h1s : f₁.s.u1 = 0 := by rw [hs1, h2s, mul_zero]
      rw [dite_eq_left h1s, dite_eq_left h2s]
      by_cases h2u : f₂.u.u1 = 0
      · have h1u : f₁.u.u1 = 0 := by rw [hu1, h2u, mul_zero]
        rw [dite_eq_left h1u, dite_eq_left h2u]
      · have h1u : ¬ f₁.u.u1 = 0 := fun h => h2u ((hZeroIff cu f₂.u.u1 hcu).mp (by rw [← hu1]; exact h))
        rw [dite_eq_right h1u, dite_eq_right h2u]
    · have h1s : ¬ f₁.s.u1 = 0 := fun h => h2s ((hZeroIff cs f₂.s.u1 hcs).mp (by rw [← hs1]; exact h))
      rw [dite_eq_right h1s, dite_eq_right h2s]
      by_cases h2u0 : f₂.u.u0 = 0
      · have h1u0 : f₁.u.u0 = 0 := by rw [hu0, h2u0, mul_zero]
        rw [dite_eq_left h1u0, dite_eq_left h2u0]
      · have h1u0 : ¬ f₁.u.u0 = 0 := fun h => h2u0 ((hZeroIff cu f₂.u.u0 hcu).mp (by rw [← hu0]; exact h))
        rw [dite_eq_right h1u0, dite_eq_right h2u0]
        have hZ : f₁.u.u1 / f₁.u.u0 = f₂.u.u1 / f₂.u.u0 := by rw [hu0, hu1]; exact hDivEq cu _ _ hcu h2u0
        have hS : f₁.s.u0 / f₁.s.u1 = f₂.s.u0 / f₂.s.u1 := by rw [hs0, hs1]; exact hDivEq cs _ _ hcs h2s
        exact Point.affine_ext (by rw [hZ, hS]) (by rw [hZ, hS])
  · rw [dite_eq_right ha0, dite_eq_right ha0]
    by_cases h2s : f₂.s.u1 = 0
    · have h1s : f₁.s.u1 = 0 := by rw [hs1, h2s, mul_zero]
      rw [dite_eq_left h1s, dite_eq_left h2s]
      by_cases h2u : f₂.u.u1 = 0
      · have h1u : f₁.u.u1 = 0 := by rw [hu1, h2u, mul_zero]
        rw [dite_eq_left h1u, dite_eq_left h2u]
      · have h1u : ¬ f₁.u.u1 = 0 := fun h => h2u ((hZeroIff cu f₂.u.u1 hcu).mp (by rw [← hu1]; exact h))
        rw [dite_eq_right h1u, dite_eq_right h2u]
    · have h1s : ¬ f₁.s.u1 = 0 := fun h => h2s ((hZeroIff cs f₂.s.u1 hcs).mp (by rw [← hs1]; exact h))
      rw [dite_eq_right h1s, dite_eq_right h2s]
      -- In inflection branch, f₂.u.u0 ≠ 0 automatically!
      have ha0' : ch.a0 = 0 := by
        by_cases h : ch.a0 = 0
        · exact h
        · exact False.elim (ha0 h)
      have h2u0 : f₂.u.u0 ≠ 0 := by
        intro hu0Zero
        have hu1Ne : f₂.u.u1 ≠ 0 := by
          rcases f₂.u.nonzero with h0 | h1
          · exact False.elim (h0 hu0Zero)
          · exact h1
        have hB := f₂.onBiq
        rw [evalBiq_chart, hu0Zero, ha0'] at hB
        have hProd : ch.b0 * (f₂.s.u1 ^ 2 * f₂.u.u1 ^ 2) = 0 := by
          calc ch.b0 * (f₂.s.u1 ^ 2 * f₂.u.u1 ^ 2)
              = f₂.s.u0 ^ 2 * (0 * f₂.u.u1) +
                f₂.s.u0 * f₂.s.u1 * (ch.a2 * 0 ^ 2 + ch.a1 * 0 * f₂.u.u1 + 0 * f₂.u.u1 ^ 2) +
                f₂.s.u1 ^ 2 * (ch.b2 * 0 ^ 2 + ch.b1 * 0 * f₂.u.u1 + ch.b0 * f₂.u.u1 ^ 2) := by ring1
            _ = 0 := hB
        have hb0 : ch.b0 = 0 := ExplicitField.eq_zero_of_mul_eq_zero_right
          (ExplicitField.mul_ne_zero (ExplicitField.square_nonzero_of_nonzero h2s)
            (ExplicitField.square_nonzero_of_nonzero hu1Ne)) hProd
        apply ch.detHt_ne_zero
        rw [ha0', hb0]; ring1
      have hZ : f₁.u.u1 / f₁.u.u0 = f₂.u.u1 / f₂.u.u0 := by rw [hu0, hu1]; exact hDivEq cu _ _ hcu h2u0
      have hS : f₁.s.u0 / f₁.s.u1 = f₂.s.u0 / f₂.s.u1 := by rw [hs0, hs1]; exact hDivEq cs _ _ hcs h2s
      exact Point.affine_ext (by rw [hZ]) (by rw [hZ, hS])

/-- Helper: in `BiqChart`, `toElliptic` is injective modulo `BiqFlag.Eq`! -/
theorem toElliptic_injective [DecidableEq K] (hTwo : (2 : K) ≠ 0) (ch : BiqChart K)
    {f₁ f₂ : BiqFlag ch.mat} (hEq : ch.toElliptic hTwo f₁ = ch.toElliptic hTwo f₂) :
    f₁.Eq f₂ := by
  -- Helper: u = ([1:0]) and s = ([1:0]) or s = ([-b2:a2]) when u1 = 0!
  -- Helper: when u0 = 0 and s1 ≠ 0 and a0 ≠ 0, f.s = ([-b0:a0])!
  have hAtU0 : ∀ (ha0 : ch.a0 ≠ 0) (f : BiqFlag ch.mat), f.s.u1 ≠ 0 → f.u.u0 = 0 →
      f.u.Eq ⟨0, 1, Or.inr (fun h => hTwo (by calc (2 : K) = 1 + 1 := by ring1
        _ = 0 + 0 := by rw [h]
        _ = 0 := by ring1))⟩ ∧
      f.s.Eq ⟨-ch.b0, ch.a0, Or.inr ha0⟩ := by
    intro ha0 f hs1 hu0
    have hu1 : f.u.u1 ≠ 0 := by
      rcases f.u.nonzero with h0 | h1
      · exact False.elim (h0 hu0)
      · exact h1
    refine ⟨by unfold P1Point.Eq; rw [hu0]; ring1, ?_⟩
    have hB := f.onBiq
    rw [evalBiq_chart, hu0] at hB
    have hFac : (f.s.u1 * f.u.u1 ^ 2) * (ch.a0 * f.s.u0 + ch.b0 * f.s.u1) = 0 := by
      calc (f.s.u1 * f.u.u1 ^ 2) * (ch.a0 * f.s.u0 + ch.b0 * f.s.u1)
          = f.s.u0 ^ 2 * (0 * f.u.u1) +
            f.s.u0 * f.s.u1 * (ch.a2 * 0 ^ 2 + ch.a1 * 0 * f.u.u1 + ch.a0 * f.u.u1 ^ 2) +
            f.s.u1 ^ 2 * (ch.b2 * 0 ^ 2 + ch.b1 * 0 * f.u.u1 + ch.b0 * f.u.u1 ^ 2) := by ring1
        _ = 0 := hB
    have hLin := ExplicitField.eq_zero_of_mul_eq_zero_left
      (ExplicitField.mul_ne_zero hs1 (ExplicitField.square_nonzero_of_nonzero hu1)) hFac
    unfold P1Point.Eq; dsimp only
    calc f.s.u0 * ch.a0 = (ch.a0 * f.s.u0 + ch.b0 * f.s.u1) + f.s.u1 * -ch.b0 := by ring1
      _ = 0 + f.s.u1 * -ch.b0 := by rw [hLin]
      _ = f.s.u1 * -ch.b0 := by ring1
  -- Helper: when s1 = 0 and u1 = 0, both u and s are [1:0]!
  have hAtZero : ∀ (f : BiqFlag ch.mat), f.s.u1 = 0 → f.u.u1 = 0 →
      f.u.Eq ⟨1, 0, Or.inl (fun h => hTwo (by calc (2 : K) = 1 + 1 := by ring1
        _ = 0 + 0 := by rw [h]
        _ = 0 := by ring1))⟩ ∧
      f.s.Eq ⟨1, 0, Or.inl (fun h => hTwo (by calc (2 : K) = 1 + 1 := by ring1
        _ = 0 + 0 := by rw [h]
        _ = 0 := by ring1))⟩ := by
    intro f hs1 hu1
    exact ⟨by unfold P1Point.Eq; rw [hu1]; ring1, by unfold P1Point.Eq; rw [hs1]; ring1⟩
  -- Helper: when s1 = 0 and u1 ≠ 0, u0 = 0!
  have hAtInf : ∀ (f : BiqFlag ch.mat), f.s.u1 = 0 → f.u.u1 ≠ 0 → f.u.u0 = 0 := by
    intro f hs1 hu1
    have hs0 : f.s.u0 ≠ 0 := by
      rcases f.s.nonzero with h0 | h1
      · exact h0
      · exact False.elim (h1 hs1)
    have hB := f.onBiq
    rw [evalBiq_chart, hs1] at hB
    have hProd : (f.s.u0 ^ 2 * f.u.u1) * f.u.u0 = 0 := by
      calc (f.s.u0 ^ 2 * f.u.u1) * f.u.u0
          = f.s.u0 ^ 2 * (f.u.u0 * f.u.u1) +
            f.s.u0 * 0 * (ch.a2 * f.u.u0 ^ 2 + ch.a1 * f.u.u0 * f.u.u1 + ch.a0 * f.u.u1 ^ 2) +
            0 ^ 2 * (ch.b2 * f.u.u0 ^ 2 + ch.b1 * f.u.u0 * f.u.u1 + ch.b0 * f.u.u1 ^ 2) := by ring1
        _ = 0 := hB
    exact ExplicitField.eq_zero_of_mul_eq_zero_left
      (ExplicitField.mul_ne_zero (ExplicitField.square_nonzero_of_nonzero hs0) hu1) hProd
  -- Helper: when u1 = 0 and s1 ≠ 0, a₂ s₀ + b₂ s₁ = 0!
  have hAtU1Zero : ∀ (f : BiqFlag ch.mat), f.u.u1 = 0 → f.s.u1 ≠ 0 →
      ch.a2 * f.s.u0 + ch.b2 * f.s.u1 = 0 := by
    intro f hu1 hs1
    have hu0 : f.u.u0 ≠ 0 := by
      rcases f.u.nonzero with h0 | h1
      · exact h0
      · exact False.elim (h1 hu1)
    have hB := f.onBiq
    rw [evalBiq_chart, hu1] at hB
    have hFac : (f.s.u1 * f.u.u0 ^ 2) * (ch.a2 * f.s.u0 + ch.b2 * f.s.u1) = 0 := by
      calc (f.s.u1 * f.u.u0 ^ 2) * (ch.a2 * f.s.u0 + ch.b2 * f.s.u1)
          = f.s.u0 ^ 2 * (f.u.u0 * 0) +
            f.s.u0 * f.s.u1 * (ch.a2 * f.u.u0 ^ 2 + ch.a1 * f.u.u0 * 0 + ch.a0 * 0 ^ 2) +
            f.s.u1 ^ 2 * (ch.b2 * f.u.u0 ^ 2 + ch.b1 * f.u.u0 * 0 + ch.b0 * 0 ^ 2) := by ring1
        _ = 0 := hB
    exact ExplicitField.eq_zero_of_mul_eq_zero_left
      (ExplicitField.mul_ne_zero hs1 (ExplicitField.square_nonzero_of_nonzero hu0)) hFac
  -- Now prove injectivity cleanly by recovering (u, s) from (X, Y) in both branches!
  unfold toElliptic at hEq
  by_cases ha0 : ch.a0 ≠ 0
  · rw [dite_eq_left ha0, dite_eq_left ha0] at hEq
    set c3 := ch.a0 ^ 2
    set d3 := ch.b0 ^ 2 - ch.a0 * ch.a1 * ch.b0 + ch.a0 ^ 2 * ch.b1
    set c2 := ch.a0 * ch.a1 - 2 * ch.b0
    set d2 := ch.a0 ^ 2 * ch.b2 - ch.a0 * ch.a2 * ch.b0
    set c1 := ch.a0 * ch.a2
    have hc3 : c3 ≠ 0 := ExplicitField.square_nonzero_of_nonzero ha0
    -- An affine point with (s₁ ≠ 0, u₀ ≠ 0) cannot collide with -Q_R:
    -- if X = d₃ and Y = -y(Q_R), then c₃ S + d₃ = 0 and c₂ S + d₂ = 0 force either
    -- S = 0 (contradicting det(H̃) ≠ 0) or S = -c₁ (contradicting smoothness of E_biq).
    have hNotNegQR : ∀ (Zc sc : K),
        sc ^ 2 + (ch.a2 + ch.a1 * Zc + ch.a0 * Zc ^ 2) * sc +
          (ch.b2 * Zc + ch.b1 * Zc ^ 2 + ch.b0 * Zc ^ 3) = 0 →
        let S := ch.a0 * sc + ch.b0 * Zc
        let W := (c3 * S + d3) * Zc
        let X := -(c3 * S)
        let Y := c3 * W + (-c2 * X + c3 * d2) / 2
        X = d3 → Y = -((-c2 * d3 + c3 * d2) / 2) → False := by
      intro Zc sc hC S W X Y hX hY
      have hZero : c3 * S + d3 = 0 := by
        calc c3 * S + d3 = d3 - X := by dsimp only [X]; ring1
          _ = d3 - d3 := by rw [hX]
          _ = 0 := by ring1
      have hW0 : W = 0 := by dsimp only [W]; rw [hZero, zero_mul]
      have hY0 : (-c2 * d3 + c3 * d2) / 2 = 0 := by
        have hY' : (-c2 * d3 + c3 * d2) / 2 = -((-c2 * d3 + c3 * d2) / 2) := by
          dsimp only [Y] at hY; rw [hW0, hX] at hY
          calc (-c2 * d3 + c3 * d2) / 2 = c3 * 0 + (-c2 * d3 + c3 * d2) / 2 := by ring1
            _ = _ := hY
        apply ExplicitField.eq_zero_of_mul_eq_zero_left hTwo
        calc 2 * ((-c2 * d3 + c3 * d2) / 2)
            = (-c2 * d3 + c3 * d2) / 2 - -((-c2 * d3 + c3 * d2) / 2) := by ring1
          _ = (-c2 * d3 + c3 * d2) / 2 - (-c2 * d3 + c3 * d2) / 2 := by rw [← hY']
          _ = 0 := by ring1
      have hLin : -c2 * d3 + c3 * d2 = 0 := by
        calc -c2 * d3 + c3 * d2 = (-c2 * d3 + c3 * d2) / 2 * 2 := (ExplicitField.div_mul_cancel _ hTwo).symm
          _ = 0 * 2 := by rw [hY0]
          _ = 0 := by ring1
      have hQuad : (c3 * S + d3) * Zc ^ 2 + (c2 * S + d2) * Zc + (S ^ 2 + c1 * S) = 0 := by
        calc (c3 * S + d3) * Zc ^ 2 + (c2 * S + d2) * Zc + (S ^ 2 + c1 * S)
            = ch.a0 ^ 2 * (sc ^ 2 + (ch.a2 + ch.a1 * Zc + ch.a0 * Zc ^ 2) * sc +
                (ch.b2 * Zc + ch.b1 * Zc ^ 2 + ch.b0 * Zc ^ 3)) := by
                dsimp only [c3, d3, c2, d2, c1, S]; ring1
          _ = ch.a0 ^ 2 * 0 := by rw [hC]
          _ = 0 := by ring1
      have hC2S : c2 * S + d2 = 0 := by
        apply ExplicitField.eq_zero_of_mul_eq_zero_left hc3
        calc c3 * (c2 * S + d2) = c2 * (c3 * S + d3) + (-c2 * d3 + c3 * d2) := by ring1
          _ = c2 * 0 + 0 := by rw [hZero, hLin]
          _ = 0 := by ring1
      rw [hZero, hC2S] at hQuad
      have hSQuad : S ^ 2 + c1 * S = 0 := by
        calc S ^ 2 + c1 * S = 0 * Zc ^ 2 + 0 * Zc + (S ^ 2 + c1 * S) := by ring1
          _ = 0 := hQuad
      -- Now evaluate E_biq.evalCubic d3 = 0 AND E_biq.evalDeriv d3 = 0!
      have hF0 : (ch.biqCurve hTwo).evalCubic d3 = 0 := by
        have hOn := ch.generic_affine_onCurve hTwo ha0 hC
        dsimp only at hOn
        change Y ^ 2 = (ch.biqCurve hTwo).evalCubic X at hOn
        rw [hX] at hOn
        have hYZero : Y = 0 := by
          dsimp only [Y]; rw [hW0, hX, hY0]; ring1
        rw [hYZero] at hOn
        calc (ch.biqCurve hTwo).evalCubic d3 = (0 : K) ^ 2 := hOn.symm
          _ = 0 := by ring1
      have hD0 : (ch.biqCurve hTwo).evalDeriv d3 = 0 := by
        rcases ch.biqCurve_eq_generic hTwo ha0 with ⟨hB2, hB4, _, _⟩
        unfold WeierstrassCurve.evalDeriv
        rw [hB2, hB4]
        have h4 := four_ne_zero hTwo
        apply ExplicitField.eq_zero_of_mul_eq_zero_right (ExplicitField.mul_ne_zero h4 hc3)
        -- First show c3 * d3 = d3 * (-c3 S) = ... wait: c3 * (S^2 + c1 S) = 0 => d3 * (d3 - c1 c3) = 0!
        have hd3Fac : d3 * (d3 - c1 * c3) = 0 := by
          calc d3 * (d3 - c1 * c3) = (c3 * S + d3) * (d3 - c3 * S - c1 * c3) + c3 ^ 2 * (S ^ 2 + c1 * S) := by ring1
            _ = 0 * _ + c3 ^ 2 * 0 := by rw [hZero, hSQuad]
            _ = 0 := by ring1
        have hDiv4 : c2 ^ 2 / 4 * 4 = c2 ^ 2 := ExplicitField.div_mul_cancel _ h4
        have hDiv2 : c2 * c3 * d2 / 2 * 2 = c2 * c3 * d2 := ExplicitField.div_mul_cancel _ hTwo
        calc (3 * d3 ^ 2 + 2 * (-d3 - c1 * c3 + c2 ^ 2 / 4) * d3 + (d3 * c1 * c3 - c2 * c3 * d2 / 2)) *
              (4 * c3)
            = c3 * (4 * (d3 * (d3 - c1 * c3)) + 2 * (c2 ^ 2 / 4 * 4) * d3 - 2 * (c2 * c3 * d2 / 2 * 2)) := by ring1
          _ = c3 * (4 * 0 + 2 * c2 ^ 2 * d3 - 2 * (c2 * c3 * d2)) := by rw [hd3Fac, hDiv4, hDiv2]
          _ = -(2 * c3 * c2 * (-c2 * d3 + c3 * d2)) := by ring1
          _ = -(2 * c3 * c2 * 0) := by rw [hLin]
          _ = 0 := by ring1
      exact (ch.biqCurve hTwo).evalDeriv_ne_zero_of_evalCubic_eq_zero hF0 hD0
    -- Also prove that two (Zc, sc) pairs with equal (X, Y) must have equal Zc and equal sc!
    have hAffInj : ∀ (Z1 s1 Z2 s2 : K),
        s1 ^ 2 + (ch.a2 + ch.a1 * Z1 + ch.a0 * Z1 ^ 2) * s1 +
          (ch.b2 * Z1 + ch.b1 * Z1 ^ 2 + ch.b0 * Z1 ^ 3) = 0 →
        s2 ^ 2 + (ch.a2 + ch.a1 * Z2 + ch.a0 * Z2 ^ 2) * s2 +
          (ch.b2 * Z2 + ch.b1 * Z2 ^ 2 + ch.b0 * Z2 ^ 3) = 0 →
        -(c3 * (ch.a0 * s1 + ch.b0 * Z1)) = -(c3 * (ch.a0 * s2 + ch.b0 * Z2)) →
        c3 * ((c3 * (ch.a0 * s1 + ch.b0 * Z1) + d3) * Z1) +
            (-c2 * -(c3 * (ch.a0 * s1 + ch.b0 * Z1)) + c3 * d2) / 2 =
          c3 * ((c3 * (ch.a0 * s2 + ch.b0 * Z2) + d3) * Z2) +
            (-c2 * -(c3 * (ch.a0 * s2 + ch.b0 * Z2)) + c3 * d2) / 2 →
        Z1 = Z2 ∧ s1 = s2 := by
      intro Z1 s1 Z2 s2 hC1 hC2 hX hY
      set S1 := ch.a0 * s1 + ch.b0 * Z1
      set S2 := ch.a0 * s2 + ch.b0 * Z2
      have hSEq : S1 = S2 := by
        apply ExplicitField.eq_of_mul_eq_mul_left hc3
        calc c3 * S1 = -(-(c3 * S1)) := by ring1
          _ = -(-(c3 * S2)) := by rw [hX]
          _ = c3 * S2 := by ring1
      have hZEq : Z1 = Z2 := by
        by_cases hDen : c3 * S1 + d3 = 0
        · -- Then X = d3, so c2*S1 + d2 ≠ 0 (else hNotNegQR contradiction!)
          have hLinNe : c2 * S1 + d2 ≠ 0 := by
            intro h0
            apply hNotNegQR Z1 s1 hC1
            · calc -(c3 * S1) = d3 - (c3 * S1 + d3) := by ring1
                _ = d3 - 0 := by rw [hDen]
                _ = d3 := by ring1
            · have hLin : -c2 * d3 + c3 * d2 = 0 := by
                calc -c2 * d3 + c3 * d2 = c3 * (c2 * S1 + d2) - c2 * (c3 * S1 + d3) := by ring1
                  _ = c3 * 0 - c2 * 0 := by rw [h0, hDen]
                  _ = 0 := by ring1
              have hX' : -(c3 * S1) = d3 := by
                calc -(c3 * S1) = d3 - (c3 * S1 + d3) := by ring1
                  _ = d3 - 0 := by rw [hDen]
                  _ = d3 := by ring1
              rw [hDen, hX', hLin, show (0 : K) / 2 = 0 by rw [ExplicitField.div_eq_mul_inv]; ring1]; ring1
          have hQ1 : (c3 * S1 + d3) * Z1 ^ 2 + (c2 * S1 + d2) * Z1 + (S1 ^ 2 + c1 * S1) = 0 := by
            calc _ = ch.a0 ^ 2 * (s1 ^ 2 + (ch.a2 + ch.a1 * Z1 + ch.a0 * Z1 ^ 2) * s1 +
                  (ch.b2 * Z1 + ch.b1 * Z1 ^ 2 + ch.b0 * Z1 ^ 3)) := by
                    dsimp only [c3, d3, c2, d2, c1, S1]; ring1
              _ = ch.a0 ^ 2 * 0 := by rw [hC1]
              _ = 0 := by ring1
          have hQ2 : (c3 * S1 + d3) * Z2 ^ 2 + (c2 * S1 + d2) * Z2 + (S1 ^ 2 + c1 * S1) = 0 := by
            rw [hSEq]
            calc _ = ch.a0 ^ 2 * (s2 ^ 2 + (ch.a2 + ch.a1 * Z2 + ch.a0 * Z2 ^ 2) * s2 +
                  (ch.b2 * Z2 + ch.b1 * Z2 ^ 2 + ch.b0 * Z2 ^ 3)) := by
                    dsimp only [c3, d3, c2, d2, c1, S2]; ring1
              _ = ch.a0 ^ 2 * 0 := by rw [hC2]
              _ = 0 := by ring1
          rw [hDen] at hQ1 hQ2
          apply ExplicitField.eq_of_mul_eq_mul_left hLinNe
          calc (c2 * S1 + d2) * Z1
              = (0 * Z1 ^ 2 + (c2 * S1 + d2) * Z1 + (S1 ^ 2 + c1 * S1)) -
                (0 * Z2 ^ 2 + (c2 * S1 + d2) * Z2 + (S1 ^ 2 + c1 * S1)) + (c2 * S1 + d2) * Z2 := by ring1
            _ = 0 - 0 + (c2 * S1 + d2) * Z2 := by rw [hQ1, hQ2]
            _ = (c2 * S1 + d2) * Z2 := by ring1
        · rw [hSEq] at hY
          have hWEq : c3 * ((c3 * S2 + d3) * Z1) = c3 * ((c3 * S2 + d3) * Z2) := by
            calc c3 * ((c3 * S2 + d3) * Z1)
                = (c3 * ((c3 * S2 + d3) * Z1) + (-c2 * -(c3 * S2) + c3 * d2) / 2) -
                  (-c2 * -(c3 * S2) + c3 * d2) / 2 := by ring1
              _ = (c3 * ((c3 * S2 + d3) * Z2) + (-c2 * -(c3 * S2) + c3 * d2) / 2) -
                  (-c2 * -(c3 * S2) + c3 * d2) / 2 := by rw [hY]
              _ = c3 * ((c3 * S2 + d3) * Z2) := by ring1
          have hDen2 : c3 * S2 + d3 ≠ 0 := by rw [← hSEq]; exact hDen
          exact ExplicitField.eq_of_mul_eq_mul_left hDen2 (ExplicitField.eq_of_mul_eq_mul_left hc3 hWEq)
      have hsEq : s1 = s2 := by
        apply ExplicitField.eq_of_mul_eq_mul_left ha0
        calc ch.a0 * s1 = S1 - ch.b0 * Z1 := by dsimp only [S1]; ring1
          _ = S2 - ch.b0 * Z2 := by rw [hSEq, hZEq]
          _ = ch.a0 * s2 := by dsimp only [S2]; ring1
      exact ⟨hZEq, hsEq⟩
    -- Now dispatch the 4 branches of f₁ vs 4 branches of f₂!
    by_cases hs1 : f₁.s.u1 = 0
    · rw [dite_eq_left hs1] at hEq
      by_cases hu1 : f₁.u.u1 = 0
      · rw [dite_eq_left hu1] at hEq
        -- f₁ is q₀ (Zc = 0, sc = -a₂)!
        by_cases hs2 : f₂.s.u1 = 0
        · rw [dite_eq_left hs2] at hEq
          by_cases hu2 : f₂.u.u1 = 0
          · have h1 := hAtZero f₁ hs1 hu1
            have h2 := hAtZero f₂ hs2 hu2
            exact ⟨P1Point.eq_trans h1.1 (P1Point.eq_symm h2.1),
              P1Point.eq_trans h1.2 (P1Point.eq_symm h2.2)⟩
          · rw [dite_eq_right hu2] at hEq; cases hEq
        · rw [dite_eq_right hs2] at hEq
          by_cases hu20 : f₂.u.u0 = 0
          · rw [dite_eq_left hu20] at hEq
            unfold biqQR at hEq; rw [dite_eq_left ha0] at hEq
            have hInj := Point.affine.inj hEq
            exact False.elim (hNotNegQR 0 (-ch.a2) (by ring1)
              (by calc -(c3 * (ch.a0 * -ch.a2 + ch.b0 * 0)) = c3 * (ch.a0 * ch.a2) := by ring1
                    _ = d3 := hInj.1)
              (by calc c3 * ((c3 * (ch.a0 * -ch.a2 + ch.b0 * 0) + d3) * 0) +
                        (-c2 * -(c3 * (ch.a0 * -ch.a2 + ch.b0 * 0)) + c3 * d2) / 2
                      = (-c2 * (c3 * (ch.a0 * ch.a2)) + c3 * d2) / 2 := by
                          rw [ExplicitField.div_eq_mul_inv, ExplicitField.div_eq_mul_inv]; ring1
                    _ = -((-c2 * d3 + c3 * d2) / 2) := hInj.2))
          · rw [dite_eq_right hu20] at hEq
            have hInj := Point.affine.inj hEq
            have hZS := hAffInj 0 (-ch.a2) (f₂.u.u1 / f₂.u.u0) ((f₂.s.u0 / f₂.s.u1) * (f₂.u.u1 / f₂.u.u0))
              (by ring1) (ch.affine_chart_eq f₂ hu20 hs2)
              (by calc -(c3 * (ch.a0 * -ch.a2 + ch.b0 * 0)) = c3 * (ch.a0 * ch.a2) := by ring1
                    _ = _ := hInj.1)
              (by calc c3 * ((c3 * (ch.a0 * -ch.a2 + ch.b0 * 0) + d3) * 0) +
                        (-c2 * -(c3 * (ch.a0 * -ch.a2 + ch.b0 * 0)) + c3 * d2) / 2
                      = (-c2 * (c3 * (ch.a0 * ch.a2)) + c3 * d2) / 2 := by
                          rw [ExplicitField.div_eq_mul_inv, ExplicitField.div_eq_mul_inv]; ring1
                    _ = _ := hInj.2)
            -- hZS.1 : 0 = f₂.u.u1 / f₂.u.u0 => f₂.u.u1 = 0 => sc₂ = 0 => -a₂ = 0 => a₂ = 0!
            -- And hAtU1Zero gives a₂ * f₂.s.u0 + b₂ * f₂.s.u1 = 0 => b₂ = 0 => detHt = 0.
            have hu21 : f₂.u.u1 = 0 := by
              calc f₂.u.u1 = f₂.u.u1 / f₂.u.u0 * f₂.u.u0 := (ExplicitField.div_mul_cancel _ hu20).symm
                _ = 0 * f₂.u.u0 := by rw [← hZS.1]
                _ = 0 := by ring1
            have ha2 : ch.a2 = 0 := by
              have hsc := hZS.2
              rw [← hZS.1, mul_zero] at hsc
              calc ch.a2 = -(-ch.a2) := by ring1
                _ = -0 := by rw [hsc]
                _ = 0 := by ring1
            have hLin := hAtU1Zero f₂ hu21 hs2
            rw [ha2, zero_mul, zero_add] at hLin
            have hb2 : ch.b2 = 0 := ExplicitField.eq_zero_of_mul_eq_zero_right hs2 hLin
            exact False.elim (ch.detHt_ne_zero (by rw [ha2, hb2]; ring1))
      · rw [dite_eq_right hu1] at hEq
        -- f₁ is σ₁(q₀) (maps to .zero)!
        by_cases hs2 : f₂.s.u1 = 0
        · rw [dite_eq_left hs2] at hEq
          by_cases hu2 : f₂.u.u1 = 0
          · rw [dite_eq_left hu2] at hEq; cases hEq
          · have h1u0 := hAtInf f₁ hs1 hu1
            have h2u0 := hAtInf f₂ hs2 hu2
            exact ⟨by unfold P1Point.Eq; rw [h1u0, h2u0]; ring1,
              by unfold P1Point.Eq; rw [hs1, hs2]; ring1⟩
        · rw [dite_eq_right hs2] at hEq
          by_cases hu20 : f₂.u.u0 = 0
          · rw [dite_eq_left hu20] at hEq
            unfold biqQR at hEq; rw [dite_eq_left ha0] at hEq; cases hEq
          · rw [dite_eq_right hu20] at hEq; cases hEq
    · rw [dite_eq_right hs1] at hEq
      by_cases hu10 : f₁.u.u0 = 0
      · rw [dite_eq_left hu10] at hEq
        -- f₁ is R (maps to -Q_R)!
        by_cases hs2 : f₂.s.u1 = 0
        · rw [dite_eq_left hs2] at hEq
          by_cases hu2 : f₂.u.u1 = 0
          · rw [dite_eq_left hu2] at hEq
            unfold biqQR at hEq; rw [dite_eq_left ha0] at hEq
            have hInj := Point.affine.inj hEq
            exact False.elim (hNotNegQR 0 (-ch.a2) (by ring1)
              (by calc -(c3 * (ch.a0 * -ch.a2 + ch.b0 * 0)) = c3 * (ch.a0 * ch.a2) := by ring1
                    _ = d3 := hInj.1.symm)
              (by calc c3 * ((c3 * (ch.a0 * -ch.a2 + ch.b0 * 0) + d3) * 0) +
                        (-c2 * -(c3 * (ch.a0 * -ch.a2 + ch.b0 * 0)) + c3 * d2) / 2
                      = (-c2 * (c3 * (ch.a0 * ch.a2)) + c3 * d2) / 2 := by
                          rw [ExplicitField.div_eq_mul_inv, ExplicitField.div_eq_mul_inv]; ring1
                    _ = -((-c2 * d3 + c3 * d2) / 2) := hInj.2.symm))
          · rw [dite_eq_right hu2] at hEq
            unfold biqQR at hEq; rw [dite_eq_left ha0] at hEq; cases hEq
        · rw [dite_eq_right hs2] at hEq
          by_cases hu20 : f₂.u.u0 = 0
          · have h1 := hAtU0 ha0 f₁ hs1 hu10
            have h2 := hAtU0 ha0 f₂ hs2 hu20
            exact ⟨P1Point.eq_trans h1.1 (P1Point.eq_symm h2.1),
              P1Point.eq_trans h1.2 (P1Point.eq_symm h2.2)⟩
          · rw [dite_eq_right hu20] at hEq
            unfold biqQR at hEq; rw [dite_eq_left ha0] at hEq
            have hInj := Point.affine.inj hEq
            exact False.elim (hNotNegQR (f₂.u.u1 / f₂.u.u0) ((f₂.s.u0 / f₂.s.u1) * (f₂.u.u1 / f₂.u.u0))
              (ch.affine_chart_eq f₂ hu20 hs2) hInj.1.symm hInj.2.symm)
      · rw [dite_eq_right hu10] at hEq
        -- f₁ is general affine (s1 ≠ 0, u0 ≠ 0)!
        by_cases hs2 : f₂.s.u1 = 0
        · rw [dite_eq_left hs2] at hEq
          by_cases hu2 : f₂.u.u1 = 0
          · rw [dite_eq_left hu2] at hEq
            have hInj := Point.affine.inj hEq
            have hZS := hAffInj (f₁.u.u1 / f₁.u.u0) ((f₁.s.u0 / f₁.s.u1) * (f₁.u.u1 / f₁.u.u0)) 0 (-ch.a2)
              (ch.affine_chart_eq f₁ hu10 hs1) (by ring1)
              (by rw [hInj.1]; ring1)
              (by
                rw [hInj.2, ExplicitField.div_eq_mul_inv, ExplicitField.div_eq_mul_inv]
                dsimp only [c3, c2, d2]; ring1)
            have hu11 : f₁.u.u1 = 0 := by
              calc f₁.u.u1 = f₁.u.u1 / f₁.u.u0 * f₁.u.u0 := (ExplicitField.div_mul_cancel _ hu10).symm
                _ = 0 * f₁.u.u0 := by rw [hZS.1]
                _ = 0 := by ring1
            have ha2 : ch.a2 = 0 := by
              have hsc := hZS.2
              rw [hZS.1, mul_zero] at hsc
              calc ch.a2 = -(-ch.a2) := by ring1
                _ = -0 := by rw [← hsc]
                _ = 0 := by ring1
            have hLin := hAtU1Zero f₁ hu11 hs1
            rw [ha2, zero_mul, zero_add] at hLin
            have hb2 : ch.b2 = 0 := ExplicitField.eq_zero_of_mul_eq_zero_right hs1 hLin
            exact False.elim (ch.detHt_ne_zero (by rw [ha2, hb2]; ring1))
          · rw [dite_eq_right hu2] at hEq; cases hEq
        · rw [dite_eq_right hs2] at hEq
          by_cases hu20 : f₂.u.u0 = 0
          · rw [dite_eq_left hu20] at hEq
            unfold biqQR at hEq; rw [dite_eq_left ha0] at hEq
            have hInj := Point.affine.inj hEq
            exact False.elim (hNotNegQR (f₁.u.u1 / f₁.u.u0) ((f₁.s.u0 / f₁.s.u1) * (f₁.u.u1 / f₁.u.u0))
              (ch.affine_chart_eq f₁ hu10 hs1) hInj.1 hInj.2)
          · rw [dite_eq_right hu20] at hEq
            have hInj := Point.affine.inj hEq
            have hZS := hAffInj (f₁.u.u1 / f₁.u.u0) ((f₁.s.u0 / f₁.s.u1) * (f₁.u.u1 / f₁.u.u0))
              (f₂.u.u1 / f₂.u.u0) ((f₂.s.u0 / f₂.s.u1) * (f₂.u.u1 / f₂.u.u0))
              (ch.affine_chart_eq f₁ hu10 hs1) (ch.affine_chart_eq f₂ hu20 hs2) hInj.1 hInj.2
            have huEq : f₁.u.Eq f₂.u := by
              unfold P1Point.Eq
              calc f₁.u.u0 * f₂.u.u1 = f₁.u.u0 * (f₂.u.u1 / f₂.u.u0 * f₂.u.u0) := by
                    rw [ExplicitField.div_mul_cancel _ hu20]
                _ = f₁.u.u0 * (f₁.u.u1 / f₁.u.u0 * f₂.u.u0) := by rw [← hZS.1]
                _ = (f₁.u.u1 / f₁.u.u0 * f₁.u.u0) * f₂.u.u0 := by ring1
                _ = f₁.u.u1 * f₂.u.u0 := by rw [ExplicitField.div_mul_cancel _ hu10]
            refine ⟨huEq, ?_⟩
            by_cases hZ0 : f₁.u.u1 / f₁.u.u0 = 0
            · -- Both have u1 = 0, so both satisfy a₂ s₀ + b₂ s₁ = 0 with (a₂, b₂) ≠ (0, 0)!
              have hu11 : f₁.u.u1 = 0 := by
                calc f₁.u.u1 = f₁.u.u1 / f₁.u.u0 * f₁.u.u0 := (ExplicitField.div_mul_cancel _ hu10).symm
                  _ = 0 * f₁.u.u0 := by rw [hZ0]
                  _ = 0 := by ring1
              have hu21 : f₂.u.u1 = 0 := by
                calc f₂.u.u1 = f₂.u.u1 / f₂.u.u0 * f₂.u.u0 := (ExplicitField.div_mul_cancel _ hu20).symm
                  _ = 0 * f₂.u.u0 := by rw [← hZS.1, hZ0]
                  _ = 0 := by ring1
              have hL1 := hAtU1Zero f₁ hu11 hs1
              have hL2 := hAtU1Zero f₂ hu21 hs2
              by_cases ha2 : ch.a2 = 0
              · rw [ha2, zero_mul, zero_add] at hL1
                have hb2 : ch.b2 = 0 := ExplicitField.eq_zero_of_mul_eq_zero_right hs1 hL1
                exact False.elim (ch.detHt_ne_zero (by rw [ha2, hb2]; ring1))
              · unfold P1Point.Eq
                apply ExplicitField.eq_of_mul_eq_mul_left ha2
                calc ch.a2 * (f₁.s.u0 * f₂.s.u1)
                    = (ch.a2 * f₁.s.u0 + ch.b2 * f₁.s.u1) * f₂.s.u1 -
                      f₁.s.u1 * (ch.a2 * f₂.s.u0 + ch.b2 * f₂.s.u1) + ch.a2 * (f₁.s.u1 * f₂.s.u0) := by ring1
                  _ = 0 * f₂.s.u1 - f₁.s.u1 * 0 + ch.a2 * (f₁.s.u1 * f₂.s.u0) := by rw [hL1, hL2]
                  _ = ch.a2 * (f₁.s.u1 * f₂.s.u0) := by ring1
            · have hSRatio : f₁.s.u0 / f₁.s.u1 = f₂.s.u0 / f₂.s.u1 :=
                ExplicitField.eq_of_mul_eq_mul_right hZ0 (by rw [hZS.2, hZS.1])
              unfold P1Point.Eq
              calc f₁.s.u0 * f₂.s.u1 = (f₁.s.u0 / f₁.s.u1 * f₁.s.u1) * f₂.s.u1 := by
                    rw [ExplicitField.div_mul_cancel _ hs1]
                _ = (f₂.s.u0 / f₂.s.u1 * f₁.s.u1) * f₂.s.u1 := by rw [hSRatio]
                _ = f₁.s.u1 * (f₂.s.u0 / f₂.s.u1 * f₂.s.u1) := by ring1
                _ = f₁.s.u1 * f₂.s.u0 := by rw [ExplicitField.div_mul_cancel _ hs2]
  · -- Inflection branch a₀ = 0 (so a₂ ≠ 0 and b₀ ≠ 0!)
    rw [dite_eq_right ha0, dite_eq_right ha0] at hEq
    have ha0' : ch.a0 = 0 := by
      by_cases h : ch.a0 = 0
      · exact h
      · exact False.elim (ha0 h)
    have hAb : ch.a2 * ch.b0 ≠ 0 := by
      intro h0; apply ch.detHt_ne_zero; rw [ha0']; calc 0 * ch.b2 - ch.a2 * ch.b0 = -(ch.a2 * ch.b0) := by ring1
        _ = -0 := by rw [h0]
        _ = 0 := by ring1
    have ha2Ne : ch.a2 ≠ 0 := fun h => hAb (by rw [h, zero_mul])
    have hb0Ne : ch.b0 ≠ 0 := fun h => hAb (by rw [h, mul_zero])
    rcases ch.biqCurve_eq_inflection hTwo ha0' with ⟨_, _, _, hOnQ1, hQ1Eq⟩
    by_cases hs1 : f₁.s.u1 = 0
    · rw [dite_eq_left hs1] at hEq
      by_cases hu1 : f₁.u.u1 = 0
      · rw [dite_eq_left hu1] at hEq
        by_cases hs2 : f₂.s.u1 = 0
        · rw [dite_eq_left hs2] at hEq
          by_cases hu2 : f₂.u.u1 = 0
          · have h1 := hAtZero f₁ hs1 hu1
            have h2 := hAtZero f₂ hs2 hu2
            exact ⟨P1Point.eq_trans h1.1 (P1Point.eq_symm h2.1),
              P1Point.eq_trans h1.2 (P1Point.eq_symm h2.2)⟩
          · rw [dite_eq_right hu2, hQ1Eq] at hEq; cases hEq
        · rw [dite_eq_right hs2, hQ1Eq] at hEq
          have hInj := Point.affine.inj hEq
          -- X₂ = 0 => Z₂ = 0 => sc₂ = 0 => Y₂ = b₀ * a₂ / 2 = - (b₀ * a₂ / 2) => b₀ * a₂ = 0!
          have hZ2 : f₂.u.u1 / f₂.u.u0 = 0 := by
            apply ExplicitField.eq_zero_of_mul_eq_zero_left hb0Ne
            calc ch.b0 * (f₂.u.u1 / f₂.u.u0) = -(-(ch.b0 * (f₂.u.u1 / f₂.u.u0))) := by ring1
              _ = -0 := by rw [← hInj.1]
              _ = 0 := by ring1
          have hY2 := hInj.2
          rw [hZ2, mul_zero, zero_add] at hY2
          have hSum0 : ch.b0 * ch.a2 = 0 := by
            have h2a : (ch.a2 + ch.a1 * 0) / 2 = ch.a2 / 2 := by
              have : ch.a2 + ch.a1 * 0 = ch.a2 := by ring1
              rw [this]
            rw [h2a] at hY2
            calc ch.b0 * ch.a2 = ch.b0 * (ch.a2 / 2 * 2) := by rw [ExplicitField.div_mul_cancel _ hTwo]
              _ = ch.b0 * (ch.a2 / 2) + ch.b0 * ch.a2 / 2 := by
                    rw [ExplicitField.div_eq_mul_inv, ExplicitField.div_eq_mul_inv]; ring1
              _ = -(ch.b0 * ch.a2 / 2) + ch.b0 * ch.a2 / 2 := by rw [← hY2]
              _ = 0 := by ring1
          exact False.elim (hAb (by rw [mul_comm]; exact hSum0))
      · rw [dite_eq_right hu1] at hEq
        by_cases hs2 : f₂.s.u1 = 0
        · rw [dite_eq_left hs2] at hEq
          by_cases hu2 : f₂.u.u1 = 0
          · rw [dite_eq_left hu2, hQ1Eq] at hEq; cases hEq
          · have h1u0 := hAtInf f₁ hs1 hu1
            have h2u0 := hAtInf f₂ hs2 hu2
            exact ⟨by unfold P1Point.Eq; rw [h1u0, h2u0]; ring1,
              by unfold P1Point.Eq; rw [hs1, hs2]; ring1⟩
        · rw [dite_eq_right hs2] at hEq; cases hEq
    · rw [dite_eq_right hs1] at hEq
      by_cases hs2 : f₂.s.u1 = 0
      · rw [dite_eq_left hs2] at hEq
        by_cases hu2 : f₂.u.u1 = 0
        · rw [dite_eq_left hu2, hQ1Eq] at hEq
          have hInj := Point.affine.inj hEq
          have hZ1 : f₁.u.u1 / f₁.u.u0 = 0 := by
            apply ExplicitField.eq_zero_of_mul_eq_zero_left hb0Ne
            calc ch.b0 * (f₁.u.u1 / f₁.u.u0) = -(-(ch.b0 * (f₁.u.u1 / f₁.u.u0))) := by ring1
              _ = -0 := by rw [hInj.1]
              _ = 0 := by ring1
          have hY1 := hInj.2
          rw [hZ1, mul_zero, zero_add] at hY1
          have hSum0 : ch.b0 * ch.a2 = 0 := by
            have h2a : (ch.a2 + ch.a1 * 0) / 2 = ch.a2 / 2 := by
              have : ch.a2 + ch.a1 * 0 = ch.a2 := by ring1
              rw [this]
            rw [h2a] at hY1
            calc ch.b0 * ch.a2 = ch.b0 * (ch.a2 / 2 * 2) := by rw [ExplicitField.div_mul_cancel _ hTwo]
              _ = ch.b0 * (ch.a2 / 2) + ch.b0 * ch.a2 / 2 := by
                    rw [ExplicitField.div_eq_mul_inv, ExplicitField.div_eq_mul_inv]; ring1
              _ = -(ch.b0 * ch.a2 / 2) + ch.b0 * ch.a2 / 2 := by rw [hY1]
              _ = 0 := by ring1
          exact False.elim (hAb (by rw [mul_comm]; exact hSum0))
        · rw [dite_eq_right hu2] at hEq; cases hEq
      · rw [dite_eq_right hs2] at hEq
        have hInj := Point.affine.inj hEq
        -- Recover Z1 = Z2 and sc1 = sc2!
        have hZEq : f₁.u.u1 / f₁.u.u0 = f₂.u.u1 / f₂.u.u0 := by
          apply ExplicitField.eq_of_mul_eq_mul_left hb0Ne
          calc ch.b0 * (f₁.u.u1 / f₁.u.u0) = -(-(ch.b0 * (f₁.u.u1 / f₁.u.u0))) := by ring1
            _ = -(-(ch.b0 * (f₂.u.u1 / f₂.u.u0))) := by rw [hInj.1]
            _ = ch.b0 * (f₂.u.u1 / f₂.u.u0) := by ring1
        have hscEq : f₁.s.u0 / f₁.s.u1 * (f₁.u.u1 / f₁.u.u0) =
            f₂.s.u0 / f₂.s.u1 * (f₂.u.u1 / f₂.u.u0) := by
          have hY' := ExplicitField.eq_of_mul_eq_mul_left hb0Ne hInj.2
          rw [hZEq] at hY'
          calc f₁.s.u0 / f₁.s.u1 * (f₁.u.u1 / f₁.u.u0)
              = (f₁.s.u0 / f₁.s.u1 * (f₂.u.u1 / f₂.u.u0) + (ch.a2 + ch.a1 * (f₂.u.u1 / f₂.u.u0)) / 2) -
                (ch.a2 + ch.a1 * (f₂.u.u1 / f₂.u.u0)) / 2 := by rw [← hZEq]; ring1
            _ = (f₂.s.u0 / f₂.s.u1 * (f₂.u.u1 / f₂.u.u0) + (ch.a2 + ch.a1 * (f₂.u.u1 / f₂.u.u0)) / 2) -
                (ch.a2 + ch.a1 * (f₂.u.u1 / f₂.u.u0)) / 2 := by rw [hY']
            _ = f₂.s.u0 / f₂.s.u1 * (f₂.u.u1 / f₂.u.u0) := by ring1
        -- Both u0 ≠ 0 in inflection branch!
        have hNonzeroU0 : ∀ (f : BiqFlag ch.mat), f.s.u1 ≠ 0 → f.u.u0 ≠ 0 := by
          intro f hs hu0Zero
          have hu1Ne : f.u.u1 ≠ 0 := by
            rcases f.u.nonzero with h0 | h1
            · exact False.elim (h0 hu0Zero)
            · exact h1
          have hB := f.onBiq
          rw [evalBiq_chart, hu0Zero, ha0'] at hB
          have hProd : ch.b0 * (f.s.u1 ^ 2 * f.u.u1 ^ 2) = 0 := by
            calc ch.b0 * (f.s.u1 ^ 2 * f.u.u1 ^ 2)
                = f.s.u0 ^ 2 * (0 * f.u.u1) +
                  f.s.u0 * f.s.u1 * (ch.a2 * 0 ^ 2 + ch.a1 * 0 * f.u.u1 + 0 * f.u.u1 ^ 2) +
                  f.s.u1 ^ 2 * (ch.b2 * 0 ^ 2 + ch.b1 * 0 * f.u.u1 + ch.b0 * f.u.u1 ^ 2) := by ring1
              _ = 0 := hB
          exact hb0Ne (ExplicitField.eq_zero_of_mul_eq_zero_right
            (ExplicitField.mul_ne_zero (ExplicitField.square_nonzero_of_nonzero hs)
              (ExplicitField.square_nonzero_of_nonzero hu1Ne)) hProd)
        have hu10 := hNonzeroU0 f₁ hs1
        have hu20 := hNonzeroU0 f₂ hs2
        have huEq : f₁.u.Eq f₂.u := by
          unfold P1Point.Eq
          calc f₁.u.u0 * f₂.u.u1 = f₁.u.u0 * (f₂.u.u1 / f₂.u.u0 * f₂.u.u0) := by
                rw [ExplicitField.div_mul_cancel _ hu20]
            _ = f₁.u.u0 * (f₁.u.u1 / f₁.u.u0 * f₂.u.u0) := by rw [← hZEq]
            _ = (f₁.u.u1 / f₁.u.u0 * f₁.u.u0) * f₂.u.u0 := by ring1
            _ = f₁.u.u1 * f₂.u.u0 := by rw [ExplicitField.div_mul_cancel _ hu10]
        refine ⟨huEq, ?_⟩
        by_cases hZ0 : f₁.u.u1 / f₁.u.u0 = 0
        · have hu11 : f₁.u.u1 = 0 := by
            calc f₁.u.u1 = f₁.u.u1 / f₁.u.u0 * f₁.u.u0 := (ExplicitField.div_mul_cancel _ hu10).symm
              _ = 0 * f₁.u.u0 := by rw [hZ0]
              _ = 0 := by ring1
          have hu21 : f₂.u.u1 = 0 := by
            calc f₂.u.u1 = f₂.u.u1 / f₂.u.u0 * f₂.u.u0 := (ExplicitField.div_mul_cancel _ hu20).symm
              _ = 0 * f₂.u.u0 := by rw [← hZEq, hZ0]
              _ = 0 := by ring1
          have hL1 := hAtU1Zero f₁ hu11 hs1
          have hL2 := hAtU1Zero f₂ hu21 hs2
          unfold P1Point.Eq
          apply ExplicitField.eq_of_mul_eq_mul_left ha2Ne
          calc ch.a2 * (f₁.s.u0 * f₂.s.u1)
              = (ch.a2 * f₁.s.u0 + ch.b2 * f₁.s.u1) * f₂.s.u1 -
                f₁.s.u1 * (ch.a2 * f₂.s.u0 + ch.b2 * f₂.s.u1) + ch.a2 * (f₁.s.u1 * f₂.s.u0) := by ring1
            _ = 0 * f₂.s.u1 - f₁.s.u1 * 0 + ch.a2 * (f₁.s.u1 * f₂.s.u0) := by rw [hL1, hL2]
            _ = ch.a2 * (f₁.s.u1 * f₂.s.u0) := by ring1
        · have hSRatio : f₁.s.u0 / f₁.s.u1 = f₂.s.u0 / f₂.s.u1 :=
            ExplicitField.eq_of_mul_eq_mul_right hZ0 (by rw [hscEq, hZEq])
          unfold P1Point.Eq
          calc f₁.s.u0 * f₂.s.u1 = (f₁.s.u0 / f₁.s.u1 * f₁.s.u1) * f₂.s.u1 := by
                rw [ExplicitField.div_mul_cancel _ hs1]
            _ = (f₂.s.u0 / f₂.s.u1 * f₁.s.u1) * f₂.s.u1 := by rw [hSRatio]
            _ = f₁.s.u1 * (f₂.s.u0 / f₂.s.u1 * f₂.s.u1) := by ring1
            _ = f₁.s.u1 * f₂.s.u0 := by rw [ExplicitField.div_mul_cancel _ hs2]

/-- Construct an aligned `BiqChart K` from any invertible `3 × 3` incidence matrix `H` with
`H₀₀ = 0`, `H₀₁ ≠ 0`, and smooth Gram pencil `(J_pos, K_H)`. -/
@[expose] def ofIncidence (hTwo : (2 : K) ≠ 0) (H : Mat3 K)
    (h00 : H.a00 = 0) (h01 : H.a01 ≠ 0) (hDet : H.det ≠ 0)
    (hSm :
      let KH := gramOfIncidence H
      cubicDisc (pencilDelta2 (stdJPos K) KH / KH.det)
        ((pencilDelta1 (stdJPos K) KH / KH.det) * (pencilDelta3 (stdJPos K) KH / KH.det))
        ((pencilDelta3 (stdJPos K) KH / KH.det) ^ 2) ≠ 0) : BiqChart K :=
  let T := alignMat H.a01 H.a02
  let Ht := H.mul T
  have hRow0 : Ht.a00 = 0 ∧ Ht.a01 = 1 ∧ Ht.a02 = 0 := by
    have hInv : H.a01 * H.a01⁻¹ = 1 := ExplicitField.mul_inv_cancel _ h01
    have hSq : H.a01 ^ 2 * (H.a01 ^ 2)⁻¹ = 1 :=
      ExplicitField.mul_inv_cancel _ (ExplicitField.square_nonzero_of_nonzero h01)
    unfold Ht T alignMat Mat3.mul Mat3.a00 Mat3.a01 Mat3.a02
    dsimp only [Mat3.a00, Mat3.a01, Mat3.a02] at h00 hInv
    dsimp only
    rw [h00, ExplicitField.div_eq_mul_inv, ExplicitField.div_eq_mul_inv,
      ExplicitField.div_eq_mul_inv, ExplicitField.div_eq_mul_inv, ExplicitField.div_eq_mul_inv]
    refine ⟨by ring1, ?_, ?_⟩
    · calc 0 * (-(2 * H.row0.s) * (H.row0.r ^ 2)⁻¹) + H.row0.r * (1 * H.row0.r⁻¹) + H.row0.s * 0
          = H.row0.r * H.row0.r⁻¹ := by ring1
        _ = 1 := hInv
    · calc 0 * (H.row0.s ^ 2 * (H.row0.r ^ 2)⁻¹) + H.row0.r * (-H.row0.s * H.row0.r⁻¹) + H.row0.s * 1
          = -H.row0.s * (H.row0.r * H.row0.r⁻¹) + H.row0.s := by ring1
        _ = -H.row0.s * 1 + H.row0.s := by rw [hInv]
        _ = 0 := by ring1
  have hDetHt : Ht.det ≠ 0 := by
    unfold Ht; rw [Mat3.det_mul, alignMat_det h01 H.a02]
    exact ExplicitField.mul_ne_zero hDet
      (ExplicitField.div_ne_zero
        (fun h => hTwo (by calc (2 : K) = 1 + 1 := by ring1
          _ = 0 + 0 := by rw [h]
          _ = 0 := by ring1))
        (ExplicitField.pow_ne_zero_of_ne_zero h01 3))
  have hDetForm : Ht.a12 * Ht.a20 - Ht.a10 * Ht.a22 = Ht.det := by
    unfold Mat3.det
    dsimp only [Mat3.a00, Mat3.a01, Mat3.a02] at hRow0
    dsimp only [Mat3.a10, Mat3.a12, Mat3.a20, Mat3.a22]
    rw [hRow0.1, hRow0.2.1, hRow0.2.2]; ring1
  -- Show pencil cubic of (J_pos, K_Ht) is scaled by h01^2 from (J_pos, K_H)!
  have hDiscHt :
      let d0 := (Ht.a12 * Ht.a20 - Ht.a10 * Ht.a22) ^ 2 / 2
      let d1 := 2 * Ht.a12 * Ht.a10 * Ht.a21 - Ht.a12 * Ht.a11 * Ht.a20 -
        Ht.a11 * Ht.a10 * Ht.a22 + 2 * Ht.a22 * Ht.a20
      let d2 := Ht.a11 ^ 2 / 2 - 2 * Ht.a21 - 2 * Ht.a12 * Ht.a10
      let d3 : K := 2
      cubicDisc (d2 / d0) ((d1 / d0) * (d3 / d0)) ((d3 / d0) ^ 2) ≠ 0 := by
    -- Relate K_Ht = Sym3.congruence T K_H and Sym3.congruence T J_pos = (1/h01^2) J_pos!
    set KH := gramOfIncidence H
    set KHt := gramOfIncidence Ht
    have hCongK : Sym3.congruence T KH = KHt := by
      have hM : (Sym3.congruence T KH).toMat3 = KHt.toMat3 := by
        unfold KH KHt Ht gramOfIncidence
        rw [Sym3.congruence_toMat3, Sym3.congruence_toMat3, Sym3.congruence_toMat3,
          Mat3.transpose_mul, Mat3.mul_assoc, Mat3.mul_assoc, Mat3.mul_assoc]
      exact Sym3.ext (congrArg Mat3.a00 hM) (congrArg Mat3.a01 hM) (congrArg Mat3.a02 hM)
        (congrArg Mat3.a11 hM) (congrArg Mat3.a12 hM) (congrArg Mat3.a22 hM)
    have hCongJ : Sym3.congruence T (stdJPos K) = Sym3.scale (1 / H.a01 ^ 2) (stdJPos K) :=
      alignMat_congruence_stdJPos h01 H.a02
    have hD0 : KHt.det = T.det ^ 2 * KH.det := by
      rw [← hCongK]; exact pencilDelta0_congruence T (stdJPos K) KH
    have hD1 : (1 / H.a01 ^ 2) * pencilDelta1 (stdJPos K) KHt = T.det ^ 2 * pencilDelta1 (stdJPos K) KH := by
      have h1 := pencilDelta1_congruence T (stdJPos K) KH
      rw [hCongJ, hCongK] at h1
      have hSc := pencilDelta1_scale (1 / H.a01 ^ 2) 1 (stdJPos K) KHt
      rw [Sym3.scale_one] at hSc
      calc (1 / H.a01 ^ 2) * pencilDelta1 (stdJPos K) KHt
          = (1 / H.a01 ^ 2) * 1 ^ 2 * pencilDelta1 (stdJPos K) KHt := by ring1
        _ = _ := hSc.symm
        _ = T.det ^ 2 * pencilDelta1 (stdJPos K) KH := h1
    have hD2 : (1 / H.a01 ^ 2) ^ 2 * pencilDelta2 (stdJPos K) KHt =
        T.det ^ 2 * pencilDelta2 (stdJPos K) KH := by
      have h2 := pencilDelta2_congruence T (stdJPos K) KH
      rw [hCongJ, hCongK] at h2
      have hSc := pencilDelta2_scale (1 / H.a01 ^ 2) 1 (stdJPos K) KHt
      rw [Sym3.scale_one] at hSc
      calc (1 / H.a01 ^ 2) ^ 2 * pencilDelta2 (stdJPos K) KHt
          = (1 / H.a01 ^ 2) ^ 2 * 1 * pencilDelta2 (stdJPos K) KHt := by ring1
        _ = _ := hSc.symm
        _ = T.det ^ 2 * pencilDelta2 (stdJPos K) KH := h2
    have hD3 : (1 / H.a01 ^ 2) ^ 3 * pencilDelta3 (stdJPos K) KHt =
        T.det ^ 2 * pencilDelta3 (stdJPos K) KH := by
      have h3 := pencilDelta3_congruence T (stdJPos K) KH
      rw [hCongJ, hCongK] at h3
      have hSc := pencilDelta3_scale (1 / H.a01 ^ 2) 1 (stdJPos K) KHt
      rw [Sym3.scale_one] at hSc
      rw [← hSc]; exact h3
    -- Note KHt.det ≠ 0, T.det ≠ 0, KH.det ≠ 0!
    have hTDet : T.det ≠ 0 := by
      rw [alignMat_det h01 H.a02]
      exact ExplicitField.div_ne_zero (one_ne_zero hTwo)
        (ExplicitField.pow_ne_zero_of_ne_zero h01 3)
    have hKHNe : KH.det ≠ 0 := by
      have h0 := pencilDelta0_congruence H (stdJPos K) (stdJPosInv K)
      unfold pencilDelta0 at h0
      unfold KH gramOfIncidence
      rw [h0]
      have hJ : (stdJPosInv K).det = (2 : K)⁻¹ := by unfold stdJPosInv Sym3.det; ring1
      rw [hJ]
      exact ExplicitField.mul_ne_zero (ExplicitField.square_nonzero_of_nonzero hDet)
        (ExplicitField.inv_ne_zero hTwo)
    have hKHtNe : KHt.det ≠ 0 := by
      rw [hD0]; exact ExplicitField.mul_ne_zero (ExplicitField.square_nonzero_of_nonzero hTDet) hKHNe
    have hSqNe : H.a01 ^ 2 ≠ 0 := ExplicitField.square_nonzero_of_nonzero h01
    have hA1 : pencilDelta1 (stdJPos K) KHt / KHt.det =
        H.a01 ^ 2 * (pencilDelta1 (stdJPos K) KH / KH.det) := by
      apply ExplicitField.eq_of_mul_eq_mul_right hKHtNe
      rw [ExplicitField.div_mul_cancel _ hKHtNe, hD0]
      apply ExplicitField.eq_of_mul_eq_mul_left (ExplicitField.div_ne_zero (one_ne_zero hTwo) hSqNe)
      rw [hD1]
      have hC : 1 / H.a01 ^ 2 * H.a01 ^ 2 = 1 := by
        rw [ExplicitField.div_mul_cancel _ hSqNe]
      calc T.det ^ 2 * pencilDelta1 (stdJPos K) KH
          = T.det ^ 2 * (pencilDelta1 (stdJPos K) KH / KH.det * KH.det) := by
              rw [ExplicitField.div_mul_cancel _ hKHNe]
        _ = 1 * (pencilDelta1 (stdJPos K) KH / KH.det * (T.det ^ 2 * KH.det)) := by ring1
        _ = (1 / H.a01 ^ 2 * H.a01 ^ 2) * (pencilDelta1 (stdJPos K) KH / KH.det * (T.det ^ 2 * KH.det)) := by
              rw [hC]
        _ = 1 / H.a01 ^ 2 * (H.a01 ^ 2 * (pencilDelta1 (stdJPos K) KH / KH.det) * (T.det ^ 2 * KH.det)) := by
              ring1
    have hA2 : pencilDelta2 (stdJPos K) KHt / KHt.det =
        (H.a01 ^ 2) ^ 2 * (pencilDelta2 (stdJPos K) KH / KH.det) := by
      apply ExplicitField.eq_of_mul_eq_mul_right hKHtNe
      rw [ExplicitField.div_mul_cancel _ hKHtNe, hD0]
      have hInv2 : (1 / H.a01 ^ 2) ^ 2 ≠ 0 :=
        ExplicitField.square_nonzero_of_nonzero (ExplicitField.div_ne_zero (one_ne_zero hTwo) hSqNe)
      apply ExplicitField.eq_of_mul_eq_mul_left hInv2
      rw [hD2]
      have hC : (1 / H.a01 ^ 2) ^ 2 * (H.a01 ^ 2) ^ 2 = 1 := by
        calc _ = (1 / H.a01 ^ 2 * H.a01 ^ 2) ^ 2 := by ring1
          _ = 1 ^ 2 := by rw [ExplicitField.div_mul_cancel _ hSqNe]
          _ = 1 := by ring1
      calc T.det ^ 2 * pencilDelta2 (stdJPos K) KH
          = T.det ^ 2 * (pencilDelta2 (stdJPos K) KH / KH.det * KH.det) := by
              rw [ExplicitField.div_mul_cancel _ hKHNe]
        _ = 1 * (pencilDelta2 (stdJPos K) KH / KH.det * (T.det ^ 2 * KH.det)) := by ring1
        _ = ((1 / H.a01 ^ 2) ^ 2 * (H.a01 ^ 2) ^ 2) *
              (pencilDelta2 (stdJPos K) KH / KH.det * (T.det ^ 2 * KH.det)) := by rw [hC]
        _ = (1 / H.a01 ^ 2) ^ 2 *
              ((H.a01 ^ 2) ^ 2 * (pencilDelta2 (stdJPos K) KH / KH.det) * (T.det ^ 2 * KH.det)) := by ring1
    have hA3 : pencilDelta3 (stdJPos K) KHt / KHt.det =
        (H.a01 ^ 2) ^ 3 * (pencilDelta3 (stdJPos K) KH / KH.det) := by
      apply ExplicitField.eq_of_mul_eq_mul_right hKHtNe
      rw [ExplicitField.div_mul_cancel _ hKHtNe, hD0]
      have hInv3 : (1 / H.a01 ^ 2) ^ 3 ≠ 0 :=
        ExplicitField.pow_ne_zero_of_ne_zero (ExplicitField.div_ne_zero (one_ne_zero hTwo) hSqNe) 3
      apply ExplicitField.eq_of_mul_eq_mul_left hInv3
      rw [hD3]
      have hC : (1 / H.a01 ^ 2) ^ 3 * (H.a01 ^ 2) ^ 3 = 1 := by
        calc _ = (1 / H.a01 ^ 2 * H.a01 ^ 2) ^ 3 := by ring1
          _ = 1 ^ 3 := by rw [ExplicitField.div_mul_cancel _ hSqNe]
          _ = 1 := by ring1
      calc T.det ^ 2 * pencilDelta3 (stdJPos K) KH
          = T.det ^ 2 * (pencilDelta3 (stdJPos K) KH / KH.det * KH.det) := by
              rw [ExplicitField.div_mul_cancel _ hKHNe]
        _ = 1 * (pencilDelta3 (stdJPos K) KH / KH.det * (T.det ^ 2 * KH.det)) := by ring1
        _ = ((1 / H.a01 ^ 2) ^ 3 * (H.a01 ^ 2) ^ 3) *
              (pencilDelta3 (stdJPos K) KH / KH.det * (T.det ^ 2 * KH.det)) := by rw [hC]
        _ = (1 / H.a01 ^ 2) ^ 3 *
              ((H.a01 ^ 2) ^ 3 * (pencilDelta3 (stdJPos K) KH / KH.det) * (T.det ^ 2 * KH.det)) := by ring1
    -- Match KHt against the explicit closed forms on ⟨0, 1, 0, Ht.a10, ...⟩!
    have hHtEq : Ht = ⟨⟨0, 1, 0⟩, ⟨Ht.a10, Ht.a11, Ht.a12⟩, ⟨Ht.a20, Ht.a21, Ht.a22⟩⟩ :=
      Mat3.ext (Vec3.ext hRow0.1 hRow0.2.1 hRow0.2.2) rfl rfl
    have hDiscKHt : cubicDisc (pencilDelta2 (stdJPos K) KHt / KHt.det)
        ((pencilDelta1 (stdJPos K) KHt / KHt.det) * (pencilDelta3 (stdJPos K) KHt / KHt.det))
        ((pencilDelta3 (stdJPos K) KHt / KHt.det) ^ 2) ≠ 0 := by
      rw [hA1, hA2, hA3]
      have hSc : cubicDisc ((H.a01 ^ 2) ^ 2 * (pencilDelta2 (stdJPos K) KH / KH.det))
          (H.a01 ^ 2 * (pencilDelta1 (stdJPos K) KH / KH.det) *
            ((H.a01 ^ 2) ^ 3 * (pencilDelta3 (stdJPos K) KH / KH.det)))
          (((H.a01 ^ 2) ^ 3 * (pencilDelta3 (stdJPos K) KH / KH.det)) ^ 2) =
          (H.a01 ^ 2) ^ 12 * cubicDisc (pencilDelta2 (stdJPos K) KH / KH.det)
            ((pencilDelta1 (stdJPos K) KH / KH.det) * (pencilDelta3 (stdJPos K) KH / KH.det))
            ((pencilDelta3 (stdJPos K) KH / KH.det) ^ 2) := by
        unfold cubicDisc; ring1
      rw [hSc]
      exact ExplicitField.mul_ne_zero (ExplicitField.pow_ne_zero_of_ne_zero hSqNe 12) hSm
    -- Substitute closed forms of KHt's pencil deltas!
    have hClosed :
        KHt.det = (Ht.a12 * Ht.a20 - Ht.a10 * Ht.a22) ^ 2 / 2 ∧
        pencilDelta1 (stdJPos K) KHt =
          2 * Ht.a12 * Ht.a10 * Ht.a21 - Ht.a12 * Ht.a11 * Ht.a20 -
            Ht.a11 * Ht.a10 * Ht.a22 + 2 * Ht.a22 * Ht.a20 ∧
        pencilDelta2 (stdJPos K) KHt = Ht.a11 ^ 2 / 2 - 2 * Ht.a21 - 2 * Ht.a12 * Ht.a10 ∧
        pencilDelta3 (stdJPos K) KHt = 2 := by
      -- Reuse the exact proof of gram_pencilDeltas by noting KHt = gramOfIncidence ⟨0,1,0,...⟩!
      have h2i : (2 : K) * (2 : K)⁻¹ = 1 := ExplicitField.mul_inv_cancel 2 hTwo
      have h4 := four_ne_zero hTwo
      refine ⟨?_, ?_, ?_, ?_⟩
      · have h0 := pencilDelta0_congruence Ht (stdJPos K) (stdJPosInv K)
        unfold pencilDelta0 at h0
        unfold KHt gramOfIncidence
        rw [h0, ← hDetForm]
        unfold stdJPosInv Sym3.det
        rw [ExplicitField.div_eq_mul_inv]; ring1
      · dsimp only [KHt]
        rw [hHtEq]
        unfold gramOfIncidence pencilDelta1 stdJPos stdJPosInv Sym3.congruence
          symTrace Sym3.adj Sym3.bform Sym3.mulVec Vec3.dot
        dsimp only
        apply ExplicitField.eq_of_mul_eq_mul_right h4
        calc _ = (2 * Ht.a12 * Ht.a10 * Ht.a21 - Ht.a12 * Ht.a11 * Ht.a20 -
              Ht.a11 * Ht.a10 * Ht.a22) * 4 * (2 * (2 : K)⁻¹) + 8 * Ht.a22 * Ht.a20 := by ring1
          _ = (2 * Ht.a12 * Ht.a10 * Ht.a21 - Ht.a12 * Ht.a11 * Ht.a20 -
              Ht.a11 * Ht.a10 * Ht.a22) * 4 * 1 + 8 * Ht.a22 * Ht.a20 := by rw [h2i]
          _ = _ := by ring1
      · dsimp only [KHt]
        rw [hHtEq]
        unfold gramOfIncidence pencilDelta2 stdJPos stdJPosInv Sym3.congruence
          symTrace Sym3.adj Sym3.bform Sym3.mulVec Vec3.dot
        dsimp only
        rw [ExplicitField.div_eq_mul_inv]
        apply ExplicitField.eq_of_mul_eq_mul_right hTwo
        calc _ = Ht.a11 ^ 2 * (2 * (2 : K)⁻¹) - 4 * Ht.a21 - 4 * Ht.a12 * Ht.a10 * (2 * (2 : K)⁻¹) := by ring1
          _ = Ht.a11 ^ 2 * 1 - 4 * Ht.a21 - 4 * Ht.a12 * Ht.a10 * 1 := by rw [h2i]
          _ = Ht.a11 ^ 2 * (2 * (2 : K)⁻¹) - 4 * Ht.a21 - 4 * Ht.a12 * Ht.a10 := by rw [h2i]; ring1
          _ = (Ht.a11 ^ 2 * (2 : K)⁻¹ - 2 * Ht.a21 - 2 * Ht.a12 * Ht.a10) * 2 := by ring1
      · unfold pencilDelta3 stdJPos Sym3.det; ring1
    rw [hClosed.1, hClosed.2.1, hClosed.2.2.1, hClosed.2.2.2] at hDiscKHt
    exact hDiscKHt
  { a2 := Ht.row1.t
    a1 := Ht.row1.r
    a0 := Ht.row1.s
    b2 := Ht.row2.t
    b1 := Ht.row2.r
    b0 := Ht.row2.s
    detHt_ne_zero := by rw [hDetForm]; exact hDetHt
    disc_ne_zero := hDiscHt }

/-- Möbius alignment map on `ℙ¹(K)`: `[u₀ : u₁] ↦ [h₀₁ u₀ + h₀₂ u₁ : u₁]`. -/
@[expose] def alignP1 [DecidableEq K] {h01 : K} (hh : h01 ≠ 0) (h02 : K) (u : P1Point K) : P1Point K :=
  ⟨h01 * u.u0 + h02 * u.u1, u.u1, by
    rcases u.nonzero with hu0 | hu1
    · by_cases h1 : u.u1 = 0
      · left; rw [h1, show h01 * u.u0 + h02 * 0 = h01 * u.u0 by ring1]
        exact ExplicitField.mul_ne_zero hh hu0
      · right; exact h1
    · right; exact hu1⟩

/-- Veronese covariance of `alignP1`: `alignMat · (alignP1 u).veronese = u.veronese`. -/
private theorem alignMat_mulVec_alignP1 [DecidableEq K] {h01 : K} (hh : h01 ≠ 0) (h02 : K) (u : P1Point K) :
    (alignMat h01 h02).mulVec (alignP1 hh h02 u).veronese = u.veronese := by
  have hInv : h01 * h01⁻¹ = 1 := ExplicitField.mul_inv_cancel _ hh
  have hSq : h01 ^ 2 * (h01 ^ 2)⁻¹ = 1 :=
    ExplicitField.mul_inv_cancel _ (ExplicitField.square_nonzero_of_nonzero hh)
  unfold alignMat alignP1 P1Point.veronese Mat3.mulVec
  dsimp only
  rw [ExplicitField.div_eq_mul_inv, ExplicitField.div_eq_mul_inv,
    ExplicitField.div_eq_mul_inv, ExplicitField.div_eq_mul_inv, ExplicitField.div_eq_mul_inv]
  refine Vec3.ext ?_ ?_ (by ring1)
  · calc 1 * (h01 ^ 2)⁻¹ * (h01 * u.u0 + h02 * u.u1) ^ 2 +
          -(2 * h02) * (h01 ^ 2)⁻¹ * ((h01 * u.u0 + h02 * u.u1) * u.u1) +
          h02 ^ 2 * (h01 ^ 2)⁻¹ * u.u1 ^ 2
        = u.u0 ^ 2 * (h01 ^ 2 * (h01 ^ 2)⁻¹) := by ring1
      _ = u.u0 ^ 2 * 1 := by rw [hSq]
      _ = u.u0 ^ 2 := by ring1
  · calc 0 * (h01 * u.u0 + h02 * u.u1) ^ 2 + 1 * h01⁻¹ * ((h01 * u.u0 + h02 * u.u1) * u.u1) +
          -h02 * h01⁻¹ * u.u1 ^ 2
        = (u.u0 * u.u1) * (h01 * h01⁻¹) := by ring1
      _ = (u.u0 * u.u1) * 1 := by rw [hInv]
      _ = u.u0 * u.u1 := by ring1

/-- `alignP1` preserves `P1Point.Eq` in both directions. -/
theorem alignP1_eq_iff [DecidableEq K] {h01 : K} (hh : h01 ≠ 0) (h02 : K) (u v : P1Point K) :
    (alignP1 hh h02 u).Eq (alignP1 hh h02 v) ↔ u.Eq v := by
  unfold alignP1 P1Point.Eq; dsimp only
  constructor
  · intro h
    apply ExplicitField.eq_of_mul_eq_mul_left hh
    calc h01 * (u.u0 * v.u1) = (h01 * u.u0 + h02 * u.u1) * v.u1 - h02 * u.u1 * v.u1 := by ring1
      _ = u.u1 * (h01 * v.u0 + h02 * v.u1) - h02 * u.u1 * v.u1 := by rw [h]
      _ = h01 * (u.u1 * v.u0) := by ring1
  · intro h
    calc (h01 * u.u0 + h02 * u.u1) * v.u1 = h01 * (u.u0 * v.u1) + h02 * u.u1 * v.u1 := by ring1
      _ = h01 * (u.u1 * v.u0) + h02 * u.u1 * v.u1 := by rw [h]
      _ = u.u1 * (h01 * v.u0 + h02 * v.u1) := by ring1

/-- Transport a flag of `H` (`H₀₀ = 0, H₀₁ ≠ 0`) to a flag of `(ofIncidence ...).mat`. -/
@[expose] def alignFlag [DecidableEq K] (hTwo : (2 : K) ≠ 0) (H : Mat3 K)
    (h00 : H.a00 = 0) (h01 : H.a01 ≠ 0) (hDet : H.det ≠ 0)
    (hSm :
      let KH := gramOfIncidence H
      cubicDisc (pencilDelta2 (stdJPos K) KH / KH.det)
        ((pencilDelta1 (stdJPos K) KH / KH.det) * (pencilDelta3 (stdJPos K) KH / KH.det))
        ((pencilDelta3 (stdJPos K) KH / KH.det) ^ 2) ≠ 0)
    (f : BiqFlag H) : BiqFlag (ofIncidence hTwo H h00 h01 hDet hSm).mat :=
  ⟨alignP1 h01 H.a02 f.u, f.s, by
    -- Show (ofIncidence ...).mat = H.mul (alignMat H.a01 H.a02)!
    have hMatEq : (ofIncidence hTwo H h00 h01 hDet hSm).mat = H.mul (alignMat H.a01 H.a02) := by
      have hInv : H.a01 * H.a01⁻¹ = 1 := ExplicitField.mul_inv_cancel _ h01
      unfold ofIncidence mat alignMat Mat3.mul
      dsimp only [Mat3.a00, Mat3.a01, Mat3.a02] at h00 hInv
      dsimp only
      rw [h00, ExplicitField.div_eq_mul_inv, ExplicitField.div_eq_mul_inv,
        ExplicitField.div_eq_mul_inv, ExplicitField.div_eq_mul_inv, ExplicitField.div_eq_mul_inv]
      refine Mat3.ext (Vec3.ext (by ring1) ?_ ?_) rfl rfl
      · calc (1 : K) = H.row0.r * H.row0.r⁻¹ := hInv.symm
          _ = 0 * (-(2 * H.row0.s) * (H.row0.r ^ 2)⁻¹) + H.row0.r * (1 * H.row0.r⁻¹) + H.row0.s * 0 := by ring1
      · calc (0 : K) = -H.row0.s * 1 + H.row0.s := by ring1
          _ = -H.row0.s * (H.row0.r * H.row0.r⁻¹) + H.row0.s := by rw [hInv]
          _ = 0 * (H.row0.s ^ 2 * (H.row0.r ^ 2)⁻¹) + H.row0.r * (-H.row0.s * H.row0.r⁻¹) + H.row0.s * 1 := by ring1
    unfold evalBiq
    rw [hMatEq, Mat3.mulVec_mul, alignMat_mulVec_alignP1]
    exact f.onBiq⟩

/-- `alignFlag` intertwines `BiqFlag.sigma2`. -/
theorem alignFlag_sigma2 [DecidableEq K] (hTwo : (2 : K) ≠ 0) (H : Mat3 K)
    (h00 : H.a00 = 0) (h01 : H.a01 ≠ 0) (hDet : H.det ≠ 0)
    (hSm :
      let KH := gramOfIncidence H
      cubicDisc (pencilDelta2 (stdJPos K) KH / KH.det)
        ((pencilDelta1 (stdJPos K) KH / KH.det) * (pencilDelta3 (stdJPos K) KH / KH.det))
        ((pencilDelta3 (stdJPos K) KH / KH.det) ^ 2) ≠ 0)
    (f : BiqFlag H) :
    (alignFlag hTwo H h00 h01 hDet hSm (f.sigma2 hDet)).Eq
      ((alignFlag hTwo H h00 h01 hDet hSm f).sigma2
        (ofIncidence hTwo H h00 h01 hDet hSm).mat_det_ne_zero) := by
  refine ⟨P1Point.eq_refl _, ?_⟩
  set ch := ofIncidence hTwo H h00 h01 hDet hSm
  have hMatEq : ch.mat = H.mul (alignMat H.a01 H.a02) := by
    have hInv : H.a01 * H.a01⁻¹ = 1 := ExplicitField.mul_inv_cancel _ h01
    unfold ch ofIncidence mat alignMat Mat3.mul
    dsimp only [Mat3.a00, Mat3.a01, Mat3.a02] at h00 hInv ⊢
    rw [h00, ExplicitField.div_eq_mul_inv, ExplicitField.div_eq_mul_inv,
      ExplicitField.div_eq_mul_inv, ExplicitField.div_eq_mul_inv, ExplicitField.div_eq_mul_inv]
    refine Mat3.ext (Vec3.ext (by ring1) ?_ ?_) rfl rfl
    · calc (1 : K) = H.row0.r * H.row0.r⁻¹ := hInv.symm
        _ = 0 * (-(2 * H.row0.s) * (H.row0.r ^ 2)⁻¹) + H.row0.r * (1 * H.row0.r⁻¹) + H.row0.s * 0 := by ring1
    · calc (0 : K) = -H.row0.s * 1 + H.row0.s := by ring1
        _ = -H.row0.s * (H.row0.r * H.row0.r⁻¹) + H.row0.s := by rw [hInv]
        _ = 0 * (H.row0.s ^ 2 * (H.row0.r ^ 2)⁻¹) + H.row0.r * (-H.row0.s * H.row0.r⁻¹) + H.row0.s * 1 := by ring1
  have hVecEq : ch.mat.mulVec (alignP1 h01 H.a02 f.u).veronese = H.mulVec f.u.veronese := by
    rw [hMatEq, Mat3.mulVec_mul, alignMat_mulVec_alignP1]
  unfold alignFlag BiqFlag.sigma2
  dsimp only
  have hQuadEq : ∀ {v₁ v₂ : Vec3 K} (hv : v₁ = v₂)
      (h1 : v₁.t ≠ 0 ∨ v₁.r ≠ 0 ∨ v₁.s ≠ 0) (h2 : v₂.t ≠ 0 ∨ v₂.r ≠ 0 ∨ v₂.s ≠ 0)
      (r1 : v₁.t * f.s.u0 ^ 2 + v₁.r * f.s.u0 * f.s.u1 + v₁.s * f.s.u1 ^ 2 = 0)
      (r2 : v₂.t * f.s.u0 ^ 2 + v₂.r * f.s.u0 * f.s.u1 + v₂.s * f.s.u1 ^ 2 = 0),
      quadOtherRoot v₁.t v₁.r v₁.s h1 f.s r1 = quadOtherRoot v₂.t v₂.r v₂.s h2 f.s r2 := by
    intro v₁ v₂ hv; subst hv; intro _ _ _ _; rfl
  rw [hQuadEq hVecEq.symm]
  exact P1Point.eq_refl _

/-- `alignFlag` intertwines `BiqFlag.sigma1`. -/
theorem alignFlag_sigma1 [DecidableEq K] (hTwo : (2 : K) ≠ 0) (H : Mat3 K)
    (h00 : H.a00 = 0) (h01 : H.a01 ≠ 0) (hDet : H.det ≠ 0)
    (hSm :
      let KH := gramOfIncidence H
      cubicDisc (pencilDelta2 (stdJPos K) KH / KH.det)
        ((pencilDelta1 (stdJPos K) KH / KH.det) * (pencilDelta3 (stdJPos K) KH / KH.det))
        ((pencilDelta3 (stdJPos K) KH / KH.det) ^ 2) ≠ 0)
    (f : BiqFlag H) :
    (alignFlag hTwo H h00 h01 hDet hSm (f.sigma1 hDet)).Eq
      ((alignFlag hTwo H h00 h01 hDet hSm f).sigma1
        (ofIncidence hTwo H h00 h01 hDet hSm).mat_det_ne_zero) := by
  refine ⟨?_, P1Point.eq_refl _⟩
  set ch := ofIncidence hTwo H h00 h01 hDet hSm
  set f1 := alignFlag hTwo H h00 h01 hDet hSm (f.sigma1 hDet)
  set f2 := (alignFlag hTwo H h00 h01 hDet hSm f).sigma1 ch.mat_det_ne_zero
  -- Both f1.u and f2.u are roots of the quadratic ch.matᵀ · f.s.veronese!
  set v := ch.mat.transpose.mulVec f.s.veronese
  have hNZ : v.t ≠ 0 ∨ v.r ≠ 0 ∨ v.s ≠ 0 := by
    have hsNe : f.s.veronese ≠ Vec3.zero := by
      intro h0
      rcases f.s.nonzero with h1 | h2
      · exact ExplicitField.square_nonzero_of_nonzero h1 (congrArg Vec3.t h0)
      · exact ExplicitField.square_nonzero_of_nonzero h2 (congrArg Vec3.s h0)
    exact vec_ne_zero_cases (Mat3.mulVec_ne_zero (by rw [Mat3.det_transpose]; exact ch.mat_det_ne_zero) hsNe)
  have hRootOf : ∀ (g : BiqFlag ch.mat), g.s = f.s →
      v.t * g.u.u0 ^ 2 + v.r * g.u.u0 * g.u.u1 + v.s * g.u.u1 ^ 2 = 0 := by
    intro g hgs
    have hB := g.onBiq
    rw [← evalBiq_transpose, hgs] at hB
    unfold evalBiq P1Point.veronese Vec3.dot at hB
    dsimp only at hB
    calc v.t * g.u.u0 ^ 2 + v.r * g.u.u0 * g.u.u1 + v.s * g.u.u1 ^ 2
        = g.u.u0 ^ 2 * v.t + g.u.u0 * g.u.u1 * v.r + g.u.u1 ^ 2 * v.s := by ring1
      _ = 0 := hB
  have hRoot0 := hRootOf (alignFlag hTwo H h00 h01 hDet hSm f) rfl
  have hRoot1 := hRootOf f1 rfl
  rcases quadOtherRoot_unique v.t v.r v.s hNZ hRoot0 hRoot1 with hEq0 | hEqOther
  · -- f1.u ≃₁ alignP1 f.u, so (f.sigma1).u ≃₁ f.u, meaning discriminant of Hᵀ·f.s = 0!
    -- Show discriminant of ch.matᵀ·f.s = (1/h01^2) * discriminant of Hᵀ·f.s = 0, so f2.u ≃₁ alignP1 f.u ≃₁ f1.u!
    have hFixH : (f.sigma1 hDet).u.Eq f.u := (alignP1_eq_iff h01 H.a02 (f.sigma1 hDet).u f.u).mp hEq0
    -- Compute discriminant of v = Tᵀ (Hᵀ f.s) directly: v.r^2 - 4 v.t v.s = (1/h01^2) * (w.r^2 - 4 w.t w.s)!
    have hMatEq : ch.mat = H.mul (alignMat H.a01 H.a02) := by
      have hInv : H.a01 * H.a01⁻¹ = 1 := ExplicitField.mul_inv_cancel _ h01
      unfold ch ofIncidence mat alignMat Mat3.mul
      dsimp only [Mat3.a00, Mat3.a01, Mat3.a02] at h00 hInv ⊢
      rw [h00, ExplicitField.div_eq_mul_inv, ExplicitField.div_eq_mul_inv,
        ExplicitField.div_eq_mul_inv, ExplicitField.div_eq_mul_inv, ExplicitField.div_eq_mul_inv]
      refine Mat3.ext (Vec3.ext (by ring1) ?_ ?_) rfl rfl
      · calc (1 : K) = H.row0.r * H.row0.r⁻¹ := hInv.symm
          _ = 0 * (-(2 * H.row0.s) * (H.row0.r ^ 2)⁻¹) + H.row0.r * (1 * H.row0.r⁻¹) + H.row0.s * 0 := by ring1
      · calc (0 : K) = -H.row0.s * 1 + H.row0.s := by ring1
          _ = -H.row0.s * (H.row0.r * H.row0.r⁻¹) + H.row0.s := by rw [hInv]
          _ = 0 * (H.row0.s ^ 2 * (H.row0.r ^ 2)⁻¹) + H.row0.r * (-H.row0.s * H.row0.r⁻¹) + H.row0.s * 1 := by ring1
    set w := H.transpose.mulVec f.s.veronese
    have hvEq : v = (alignMat H.a01 H.a02).transpose.mulVec w := by
      dsimp only [v, w]
      rw [hMatEq]
      have hTrans : (H.mul (alignMat H.a01 H.a02)).transpose =
          (alignMat H.a01 H.a02).transpose.mul H.transpose := by
        unfold Mat3.mul Mat3.transpose
        exact Mat3.ext
          (Vec3.ext (by ring1) (by ring1) (by ring1))
          (Vec3.ext (by ring1) (by ring1) (by ring1))
          (Vec3.ext (by ring1) (by ring1) (by ring1))
      rw [hTrans, Mat3.mulVec_mul]
    have hDiscW : w.r ^ 2 - 4 * w.t * w.s = 0 := by
      unfold BiqFlag.sigma1 BiqFlag.sigma2 BiqFlag.swap at hFixH
      dsimp only at hFixH
      exact (quadOtherRoot_fixed_iff w.t w.r w.s _ f.u _).mp hFixH
    have hDiscV : v.r ^ 2 - 4 * v.t * v.s = 0 := by
      rw [hvEq]
      unfold alignMat Mat3.transpose Mat3.mulVec
      dsimp only
      have hInv : H.a01⁻¹ * H.a01⁻¹ = (H.a01 ^ 2)⁻¹ := by
        have hSq := ExplicitField.square_nonzero_of_nonzero h01
        apply ExplicitField.eq_of_mul_eq_mul_right hSq
        rw [show (H.a01 ^ 2)⁻¹ * H.a01 ^ 2 = H.a01 ^ 2 * (H.a01 ^ 2)⁻¹ from mul_comm _ _,
          ExplicitField.mul_inv_cancel _ hSq]
        calc H.a01⁻¹ * H.a01⁻¹ * H.a01 ^ 2 = (H.a01 * H.a01⁻¹) * (H.a01 * H.a01⁻¹) := by ring1
          _ = 1 * 1 := by rw [ExplicitField.mul_inv_cancel _ h01]
          _ = 1 := by ring1
      rw [ExplicitField.div_eq_mul_inv, ExplicitField.div_eq_mul_inv,
        ExplicitField.div_eq_mul_inv, ExplicitField.div_eq_mul_inv, ExplicitField.div_eq_mul_inv]
      calc (-(2 * H.a02) * (H.a01 ^ 2)⁻¹ * w.t + 1 * H.a01⁻¹ * w.r + 0 * w.s) ^ 2 -
            4 * (1 * (H.a01 ^ 2)⁻¹ * w.t + 0 * w.r + 0 * w.s) *
              (H.a02 ^ 2 * (H.a01 ^ 2)⁻¹ * w.t + -H.a02 * H.a01⁻¹ * w.r + 1 * w.s)
          = (H.a01⁻¹ * H.a01⁻¹) * w.r ^ 2 - 4 * (H.a01 ^ 2)⁻¹ * w.t * w.s +
            4 * H.a02 ^ 2 * ((H.a01 ^ 2)⁻¹ * (H.a01 ^ 2)⁻¹ - (H.a01 ^ 2)⁻¹ * (H.a01 ^ 2)⁻¹) * w.t ^ 2 := by ring1
        _ = (H.a01 ^ 2)⁻¹ * (w.r ^ 2 - 4 * w.t * w.s) := by rw [hInv]; ring1
        _ = (H.a01 ^ 2)⁻¹ * 0 := by rw [hDiscW]
        _ = 0 := by ring1
    have hFixV : f2.u.Eq (alignP1 h01 H.a02 f.u) :=
      (quadOtherRoot_fixed_iff v.t v.r v.s hNZ (alignP1 h01 H.a02 f.u) hRoot0).mpr hDiscV
    exact P1Point.eq_trans hEq0 (P1Point.eq_symm hFixV)
  · exact hEqOther

/-- The chart matrix of `ofIncidence H` equals `H * alignMat H.a01 H.a02`. -/
private theorem ofIncidence_mat (hTwo : (2 : K) ≠ 0) (H : Mat3 K)
    (h00 : H.a00 = 0) (h01 : H.a01 ≠ 0) (hDet : H.det ≠ 0)
    (hSmH :
      let KH := gramOfIncidence H
      cubicDisc (pencilDelta2 (stdJPos K) KH / KH.det)
        ((pencilDelta1 (stdJPos K) KH / KH.det) * (pencilDelta3 (stdJPos K) KH / KH.det))
        ((pencilDelta3 (stdJPos K) KH / KH.det) ^ 2) ≠ 0) :
    (ofIncidence hTwo H h00 h01 hDet hSmH).mat = H.mul (alignMat H.a01 H.a02) := by
  have hInv : H.a01 * H.a01⁻¹ = 1 := ExplicitField.mul_inv_cancel _ h01
  unfold ofIncidence mat alignMat Mat3.mul
  dsimp only [Mat3.a00, Mat3.a01, Mat3.a02] at h00 hInv ⊢
  rw [h00, ExplicitField.div_eq_mul_inv, ExplicitField.div_eq_mul_inv,
    ExplicitField.div_eq_mul_inv, ExplicitField.div_eq_mul_inv, ExplicitField.div_eq_mul_inv]
  refine Mat3.ext (Vec3.ext (by ring1) ?_ ?_) rfl rfl
  · calc (1 : K) = H.row0.r * H.row0.r⁻¹ := hInv.symm
      _ = 0 * (-(2 * H.row0.s) * (H.row0.r ^ 2)⁻¹) + H.row0.r * (1 * H.row0.r⁻¹) + H.row0.s * 0 := by ring1
  · calc (0 : K) = -H.row0.s * 1 + H.row0.s := by ring1
      _ = -H.row0.s * (H.row0.r * H.row0.r⁻¹) + H.row0.s := by rw [hInv]
      _ = 0 * (H.row0.s ^ 2 * (H.row0.r ^ 2)⁻¹) + H.row0.r * (-H.row0.s * H.row0.r⁻¹) + H.row0.s * 1 := by ring1

/-- Generic scaling relationship between `(ofIncidence H).pencilCurve` and `pencilCurve C D hSm`
for any invertible matrix `H` (`H₀₀ = 0, H₀₁ ≠ 0`) whose Gram pencil invariants are scaled by `κ`. -/
private theorem ofIncidence_scale_from_pencil_gen (hTwo : (2 : K) ≠ 0) {C D : SmoothConic K}
    (hSm : PencilSmooth C D) (H : Mat3 K)
    (h00 : H.a00 = 0) (h01 : H.a01 ≠ 0) (hDet : H.det ≠ 0)
    (κ : K) (hκNe : κ ≠ 0)
    (hKHNe : (gramOfIncidence H).det ≠ 0)
    (hA1C : pencilA1 C D = κ * (pencilDelta1 (stdJPos K) (gramOfIncidence H) / (gramOfIncidence H).det))
    (hA2C : pencilA2 C D = κ ^ 2 * (pencilDelta2 (stdJPos K) (gramOfIncidence H) / (gramOfIncidence H).det))
    (hA3C : pencilA3 C D = κ ^ 3 * (pencilDelta3 (stdJPos K) (gramOfIncidence H) / (gramOfIncidence H).det))
    (hSmH :
      let KH := gramOfIncidence H
      cubicDisc (pencilDelta2 (stdJPos K) KH / KH.det)
        ((pencilDelta1 (stdJPos K) KH / KH.det) * (pencilDelta3 (stdJPos K) KH / KH.det))
        ((pencilDelta3 (stdJPos K) KH / KH.det) ^ 2) ≠ 0) :
    let ch := ofIncidence hTwo H h00 h01 hDet hSmH
    let s := H.a01 ^ 2 / κ
    have hsNe : s ≠ 0 := ExplicitField.div_ne_zero (ExplicitField.square_nonzero_of_nonzero h01) hκNe
    ch.pencilCurve = (Poncelet.pencilCurve C D hSm).scale s hsNe ∧
      ∃ hEq : ch.pencilCurve = (Poncelet.pencilCurve C D hSm).scale s hsNe,
        cast (congrArg Point hEq) ch.pencilPoint =
          (Poncelet.pencilPoint C D hSm).scale s hsNe := by
  intro ch s hsNe
  set KH := gramOfIncidence H
  rcases ch.gram_pencilDeltas hTwo with ⟨hD0c, hD1c, hD2c, hD3c⟩
  set T := alignMat H.a01 H.a02
  have hMatEq : ch.mat = H.mul T := ofIncidence_mat hTwo H h00 h01 hDet hSmH
  set KHt := gramOfIncidence ch.mat
  have hCongK : Sym3.congruence T KH = KHt := by
    have hM : (Sym3.congruence T KH).toMat3 = KHt.toMat3 := by
      unfold KH KHt gramOfIncidence
      rw [hMatEq, Sym3.congruence_toMat3, Sym3.congruence_toMat3, Sym3.congruence_toMat3,
        Mat3.transpose_mul, Mat3.mul_assoc, Mat3.mul_assoc, Mat3.mul_assoc,
        ← Mat3.mul_assoc T.transpose H.transpose]
    exact Sym3.ext (congrArg Mat3.a00 hM) (congrArg Mat3.a01 hM) (congrArg Mat3.a02 hM)
      (congrArg Mat3.a11 hM) (congrArg Mat3.a12 hM) (congrArg Mat3.a22 hM)
  have hCongJ : Sym3.congruence T (stdJPos K) = Sym3.scale (1 / H.a01 ^ 2) (stdJPos K) :=
    alignMat_congruence_stdJPos h01 H.a02
  have hTDet : T.det ≠ 0 := by
    rw [alignMat_det h01 H.a02]
    exact ExplicitField.div_ne_zero (one_ne_zero hTwo)
      (ExplicitField.pow_ne_zero_of_ne_zero h01 3)
  have hD0 : KHt.det = T.det ^ 2 * KH.det := by
    rw [← hCongK]; exact pencilDelta0_congruence T (stdJPos K) KH
  have hKHtNe : KHt.det ≠ 0 := by
    rw [hD0]; exact ExplicitField.mul_ne_zero (ExplicitField.square_nonzero_of_nonzero hTDet) hKHNe
  have hSqNe : H.a01 ^ 2 ≠ 0 := ExplicitField.square_nonzero_of_nonzero h01
  have hSK : s * κ = H.a01 ^ 2 := ExplicitField.div_mul_cancel _ hκNe
  have hA1t : pencilDelta1 (stdJPos K) KHt / KHt.det = s * pencilA1 C D := by
    rw [hA1C]
    have hD1 : (1 / H.a01 ^ 2) * pencilDelta1 (stdJPos K) KHt = T.det ^ 2 * pencilDelta1 (stdJPos K) KH := by
      have h1 := pencilDelta1_congruence T (stdJPos K) KH
      rw [hCongJ, hCongK] at h1
      have hSc := pencilDelta1_scale (1 / H.a01 ^ 2) 1 (stdJPos K) KHt
      rw [Sym3.scale_one] at hSc
      calc (1 / H.a01 ^ 2) * pencilDelta1 (stdJPos K) KHt
          = (1 / H.a01 ^ 2) * 1 ^ 2 * pencilDelta1 (stdJPos K) KHt := by ring1
        _ = _ := hSc.symm
        _ = T.det ^ 2 * pencilDelta1 (stdJPos K) KH := h1
    apply ExplicitField.eq_of_mul_eq_mul_right hKHtNe
    rw [ExplicitField.div_mul_cancel _ hKHtNe, hD0]
    apply ExplicitField.eq_of_mul_eq_mul_left (ExplicitField.div_ne_zero (one_ne_zero hTwo) hSqNe)
    rw [hD1]
    calc T.det ^ 2 * pencilDelta1 (stdJPos K) KH
        = T.det ^ 2 * (pencilDelta1 (stdJPos K) KH / KH.det * KH.det) := by
            rw [ExplicitField.div_mul_cancel _ hKHNe]
      _ = 1 * (pencilDelta1 (stdJPos K) KH / KH.det * (T.det ^ 2 * KH.det)) := by ring1
      _ = (1 / H.a01 ^ 2 * (s * κ)) * (pencilDelta1 (stdJPos K) KH / KH.det * (T.det ^ 2 * KH.det)) := by
            rw [hSK, ExplicitField.div_mul_cancel _ hSqNe]
      _ = 1 / H.a01 ^ 2 * (s * (κ * (pencilDelta1 (stdJPos K) KH / KH.det)) * (T.det ^ 2 * KH.det)) := by ring1
  have hA2t : pencilDelta2 (stdJPos K) KHt / KHt.det = s ^ 2 * pencilA2 C D := by
    rw [hA2C]
    have hD2 : (1 / H.a01 ^ 2) ^ 2 * pencilDelta2 (stdJPos K) KHt = T.det ^ 2 * pencilDelta2 (stdJPos K) KH := by
      have h2 := pencilDelta2_congruence T (stdJPos K) KH
      rw [hCongJ, hCongK] at h2
      have hSc := pencilDelta2_scale (1 / H.a01 ^ 2) 1 (stdJPos K) KHt
      rw [Sym3.scale_one] at hSc
      calc (1 / H.a01 ^ 2) ^ 2 * pencilDelta2 (stdJPos K) KHt
          = (1 / H.a01 ^ 2) ^ 2 * 1 * pencilDelta2 (stdJPos K) KHt := by ring1
        _ = _ := hSc.symm
        _ = T.det ^ 2 * pencilDelta2 (stdJPos K) KH := h2
    apply ExplicitField.eq_of_mul_eq_mul_right hKHtNe
    rw [ExplicitField.div_mul_cancel _ hKHtNe, hD0]
    have hInv2 : (1 / H.a01 ^ 2) ^ 2 ≠ 0 :=
      ExplicitField.square_nonzero_of_nonzero (ExplicitField.div_ne_zero (one_ne_zero hTwo) hSqNe)
    apply ExplicitField.eq_of_mul_eq_mul_left hInv2
    rw [hD2]
    have hC : (1 / H.a01 ^ 2) ^ 2 * (s * κ) ^ 2 = 1 := by
      rw [hSK]; calc _ = (1 / H.a01 ^ 2 * H.a01 ^ 2) ^ 2 := by ring1
        _ = 1 ^ 2 := by rw [ExplicitField.div_mul_cancel _ hSqNe]
        _ = 1 := by ring1
    calc T.det ^ 2 * pencilDelta2 (stdJPos K) KH
        = T.det ^ 2 * (pencilDelta2 (stdJPos K) KH / KH.det * KH.det) := by
            rw [ExplicitField.div_mul_cancel _ hKHNe]
      _ = 1 * (pencilDelta2 (stdJPos K) KH / KH.det * (T.det ^ 2 * KH.det)) := by ring1
      _ = ((1 / H.a01 ^ 2) ^ 2 * (s * κ) ^ 2) *
            (pencilDelta2 (stdJPos K) KH / KH.det * (T.det ^ 2 * KH.det)) := by rw [hC]
      _ = (1 / H.a01 ^ 2) ^ 2 *
            (s ^ 2 * (κ ^ 2 * (pencilDelta2 (stdJPos K) KH / KH.det)) * (T.det ^ 2 * KH.det)) := by ring1
  have hA3t : pencilDelta3 (stdJPos K) KHt / KHt.det = s ^ 3 * pencilA3 C D := by
    rw [hA3C]
    have hD3 : (1 / H.a01 ^ 2) ^ 3 * pencilDelta3 (stdJPos K) KHt = T.det ^ 2 * pencilDelta3 (stdJPos K) KH := by
      have h3 := pencilDelta3_congruence T (stdJPos K) KH
      rw [hCongJ, hCongK] at h3
      have hSc := pencilDelta3_scale (1 / H.a01 ^ 2) 1 (stdJPos K) KHt
      rw [Sym3.scale_one] at hSc
      rw [← hSc]; exact h3
    apply ExplicitField.eq_of_mul_eq_mul_right hKHtNe
    rw [ExplicitField.div_mul_cancel _ hKHtNe, hD0]
    have hInv3 : (1 / H.a01 ^ 2) ^ 3 ≠ 0 :=
      ExplicitField.pow_ne_zero_of_ne_zero (ExplicitField.div_ne_zero (one_ne_zero hTwo) hSqNe) 3
    apply ExplicitField.eq_of_mul_eq_mul_left hInv3
    rw [hD3]
    have hC : (1 / H.a01 ^ 2) ^ 3 * (s * κ) ^ 3 = 1 := by
      rw [hSK]; calc _ = (1 / H.a01 ^ 2 * H.a01 ^ 2) ^ 3 := by ring1
        _ = 1 ^ 3 := by rw [ExplicitField.div_mul_cancel _ hSqNe]
        _ = 1 := by ring1
    calc T.det ^ 2 * pencilDelta3 (stdJPos K) KH
        = T.det ^ 2 * (pencilDelta3 (stdJPos K) KH / KH.det * KH.det) := by
            rw [ExplicitField.div_mul_cancel _ hKHNe]
      _ = 1 * (pencilDelta3 (stdJPos K) KH / KH.det * (T.det ^ 2 * KH.det)) := by ring1
      _ = ((1 / H.a01 ^ 2) ^ 3 * (s * κ) ^ 3) *
            (pencilDelta3 (stdJPos K) KH / KH.det * (T.det ^ 2 * KH.det)) := by rw [hC]
      _ = (1 / H.a01 ^ 2) ^ 3 *
            (s ^ 3 * (κ ^ 3 * (pencilDelta3 (stdJPos K) KH / KH.det)) * (T.det ^ 2 * KH.det)) := by ring1
  have hCurveEq : ch.pencilCurve = (Poncelet.pencilCurve C D hSm).scale s hsNe := by
    apply WeierstrassCurve.ext
    · unfold BiqChart.pencilCurve WeierstrassCurve.scale Poncelet.pencilCurve
      dsimp only
      rw [← hD0c, ← hD2c]; exact hA2t
    · unfold BiqChart.pencilCurve WeierstrassCurve.scale Poncelet.pencilCurve
      dsimp only
      rw [← hD0c, ← hD1c, ← hD3c, hA1t, hA3t]; ring1
    · unfold BiqChart.pencilCurve WeierstrassCurve.scale Poncelet.pencilCurve
      dsimp only
      rw [← hD0c, ← hD3c, hA3t]; ring1
  refine ⟨hCurveEq, hCurveEq, ?_⟩
  have hYEq : (2 : K) / ((ch.a0 * ch.b2 - ch.a2 * ch.b0) ^ 2 / 2) = s ^ 3 * pencilA3 C D := by
    rw [← hD0c, ← hD3c]; exact hA3t
  unfold BiqChart.pencilPoint Poncelet.pencilPoint Point.scale
  dsimp only
  rw [Point.cast_affine hCurveEq]
  exact Point.affine_ext (by ring1) hYEq

/-- Exact scaling relationship between `ch.pencilCurve` (where `ch = ofIncidence H`) and
`(stdJPos, gramOfIncidence H)`: `ch.biqCurve` is directly scaled from `pencilCurve C D`! -/
theorem ofIncidence_scale_from_pencil (hTwo : (2 : K) ≠ 0) {C D : SmoothConic K}
    (hSm : PencilSmooth C D) (cp : ConicParam C) (dp : ConicParam D.dual)
    (h00 : (dp.mat.transpose.mul cp.mat).a00 = 0)
    (h01 : (dp.mat.transpose.mul cp.mat).a01 ≠ 0) :
    let H := dp.mat.transpose.mul cp.mat
    have hDet := incidence_det_ne_zero hTwo cp dp
    have hSmH :
        let KH := gramOfIncidence H
        cubicDisc (pencilDelta2 (stdJPos K) KH / KH.det)
          ((pencilDelta1 (stdJPos K) KH / KH.det) * (pencilDelta3 (stdJPos K) KH / KH.det))
          ((pencilDelta3 (stdJPos K) KH / KH.det) ^ 2) ≠ 0 := by
      rcases pencilA_eq_gram_scaled hTwo cp dp with ⟨_, hA1, hA2, hA3⟩
      dsimp only
      intro h0
      unfold PencilSmooth at hSm
      apply hSm
      rw [hA1, hA2, hA3]
      set κ := cp.alpha * dp.alpha / D.mat.det
      have hSc : cubicDisc (κ ^ 2 * (pencilDelta2 (stdJPos K) (gramOfIncidence H) / (gramOfIncidence H).det))
          (κ * (pencilDelta1 (stdJPos K) (gramOfIncidence H) / (gramOfIncidence H).det) *
            (κ ^ 3 * (pencilDelta3 (stdJPos K) (gramOfIncidence H) / (gramOfIncidence H).det)))
          ((κ ^ 3 * (pencilDelta3 (stdJPos K) (gramOfIncidence H) / (gramOfIncidence H).det)) ^ 2) =
          κ ^ 12 * cubicDisc (pencilDelta2 (stdJPos K) (gramOfIncidence H) / (gramOfIncidence H).det)
            ((pencilDelta1 (stdJPos K) (gramOfIncidence H) / (gramOfIncidence H).det) *
              (pencilDelta3 (stdJPos K) (gramOfIncidence H) / (gramOfIncidence H).det))
            ((pencilDelta3 (stdJPos K) (gramOfIncidence H) / (gramOfIncidence H).det) ^ 2) := by
        unfold cubicDisc; ring1
      rw [hSc, h0, mul_zero]
    let ch := ofIncidence hTwo H h00 h01 hDet hSmH
    let s := H.a01 ^ 2 / (cp.alpha * dp.alpha / D.mat.det)
    have hsNe : s ≠ 0 :=
      ExplicitField.div_ne_zero (ExplicitField.square_nonzero_of_nonzero h01)
        (ExplicitField.div_ne_zero (ExplicitField.mul_ne_zero cp.alpha_ne_zero dp.alpha_ne_zero) D.det_ne_zero)
    ch.pencilCurve = (Poncelet.pencilCurve C D hSm).scale s hsNe ∧
      ∃ hEq : ch.pencilCurve = (Poncelet.pencilCurve C D hSm).scale s hsNe,
        cast (congrArg Point hEq) ch.pencilPoint =
          (Poncelet.pencilPoint C D hSm).scale s hsNe := by
  intro H hDet hSmH _ _ _
  rcases pencilA_eq_gram_scaled hTwo cp dp with ⟨hKHNe, hA1C, hA2C, hA3C⟩
  have hκNe : cp.alpha * dp.alpha / D.mat.det ≠ 0 :=
    ExplicitField.div_ne_zero (ExplicitField.mul_ne_zero cp.alpha_ne_zero dp.alpha_ne_zero) D.det_ne_zero
  exact ofIncidence_scale_from_pencil_gen hTwo hSm H h00 h01 hDet _ hκNe hKHNe hA1C hA2C hA3C hSmH

/-- Exact scaling relationship for the transposed incidence matrix `Hᵀ` (`H₀₀ = 0, H₁₀ ≠ 0`). -/
theorem ofIncidence_transpose_scale_from_pencil (hTwo : (2 : K) ≠ 0) {C D : SmoothConic K}
    (hSm : PencilSmooth C D) (cp : ConicParam C) (dp : ConicParam D.dual)
    (h00 : (dp.mat.transpose.mul cp.mat).a00 = 0)
    (h10 : (dp.mat.transpose.mul cp.mat).a10 ≠ 0) :
    let H := dp.mat.transpose.mul cp.mat
    let HT := H.transpose
    have h00T : HT.a00 = 0 := h00
    have h01T : HT.a01 ≠ 0 := h10
    have hDetT : HT.det ≠ 0 := by
      dsimp only [HT]; rw [Mat3.det_transpose]; exact incidence_det_ne_zero hTwo cp dp
    have hSmHT :
        let KHT := gramOfIncidence HT
        cubicDisc (pencilDelta2 (stdJPos K) KHT / KHT.det)
          ((pencilDelta1 (stdJPos K) KHT / KHT.det) * (pencilDelta3 (stdJPos K) KHT / KHT.det))
          ((pencilDelta3 (stdJPos K) KHT / KHT.det) ^ 2) ≠ 0 := by
      rcases pencilA_eq_gram_scaled hTwo cp dp with ⟨_, hA1, hA2, hA3⟩
      rcases gram_transpose_pencilDelta_eq hTwo H with ⟨hd0, hd1, hd2⟩
      dsimp only
      rw [hd0, hd1, hd2]
      intro h0
      unfold PencilSmooth at hSm
      apply hSm
      rw [hA1, hA2, hA3]
      set κ := cp.alpha * dp.alpha / D.mat.det
      have hSc : cubicDisc (κ ^ 2 * (pencilDelta2 (stdJPos K) (gramOfIncidence H) / (gramOfIncidence H).det))
          (κ * (pencilDelta1 (stdJPos K) (gramOfIncidence H) / (gramOfIncidence H).det) *
            (κ ^ 3 * (pencilDelta3 (stdJPos K) (gramOfIncidence H) / (gramOfIncidence H).det)))
          ((κ ^ 3 * (pencilDelta3 (stdJPos K) (gramOfIncidence H) / (gramOfIncidence H).det)) ^ 2) =
          κ ^ 12 * cubicDisc (pencilDelta2 (stdJPos K) (gramOfIncidence H) / (gramOfIncidence H).det)
            ((pencilDelta1 (stdJPos K) (gramOfIncidence H) / (gramOfIncidence H).det) *
              (pencilDelta3 (stdJPos K) (gramOfIncidence H) / (gramOfIncidence H).det))
            ((pencilDelta3 (stdJPos K) (gramOfIncidence H) / (gramOfIncidence H).det) ^ 2) := by
        unfold cubicDisc; ring1
      have hd3 : pencilDelta3 (stdJPos K) (gramOfIncidence HT) =
          pencilDelta3 (stdJPos K) (gramOfIncidence H) := rfl
      rw [hd3] at h0
      rw [hSc, h0, mul_zero]
    let ch := ofIncidence hTwo HT h00T h01T hDetT hSmHT
    let s := HT.a01 ^ 2 / (cp.alpha * dp.alpha / D.mat.det)
    have hsNe : s ≠ 0 :=
      ExplicitField.div_ne_zero (ExplicitField.square_nonzero_of_nonzero h01T)
        (ExplicitField.div_ne_zero (ExplicitField.mul_ne_zero cp.alpha_ne_zero dp.alpha_ne_zero) D.det_ne_zero)
    ch.pencilCurve = (Poncelet.pencilCurve C D hSm).scale s hsNe ∧
      ∃ hEq : ch.pencilCurve = (Poncelet.pencilCurve C D hSm).scale s hsNe,
        cast (congrArg Point hEq) ch.pencilPoint =
          (Poncelet.pencilPoint C D hSm).scale s hsNe := by
  intro H HT h00T h01T hDetT hSmHT _ _ _
  rcases pencilA_eq_gram_scaled hTwo cp dp with ⟨hKHNe, hA1C, hA2C, hA3C⟩
  rcases gram_transpose_pencilDelta_eq hTwo H with ⟨hd0, hd1, hd2⟩
  have hκNe : cp.alpha * dp.alpha / D.mat.det ≠ 0 :=
    ExplicitField.div_ne_zero (ExplicitField.mul_ne_zero cp.alpha_ne_zero dp.alpha_ne_zero) D.det_ne_zero
  exact ofIncidence_scale_from_pencil_gen hTwo hSm HT h00T h01T hDetT _ hκNe
    (by rw [hd0]; exact hKHNe)
    (by rw [hd0, hd1]; exact hA1C)
    (by rw [hd0, hd2]; exact hA2C)
    (by rw [hd0]; exact hA3C)
    hSmHT

end BiqChart

end

end Purelib.Geometry.Poncelet
