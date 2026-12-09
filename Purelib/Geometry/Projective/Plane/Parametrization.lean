module

public import Mathlib.Algebra.Ring.Defs
public import Purelib.Algebra.Field.Embedding
public import Purelib.Algebra.Field.ExplicitField
public import Purelib.Algebra.Group.Negation
public import Purelib.Geometry.Projective.Plane.Basic
public import Purelib.Geometry.Projective.Plane.Conic
public import Purelib.LinearAlgebra.Coordinates3.Vector
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Branch-free chord reflection and canonical rational parametrization of smooth conics

Implements the branch-free second-intersection map `otherPoint` on a smooth conic `C` (handling
both secant and tangent lines via the single formula `(Qᵀ A Q) P - 2 (Pᵀ A Q) Q`) together with
involutivity, uniqueness, `PGL₃(K)` and `Embedding` equivariance, and the canonical rational
parametrization `ConicParam` (`M_Pᵀ A M_P = α_P · J`) with explicit rational inverse.
-/

namespace Purelib.Geometry.Projective.Plane

open Purelib.Algebra.Field (ExplicitField Embedding)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vec3

open Purelib.Algebra.Group in
attribute [local instance high] Negation.subNegZeroMonoid

attribute [local instance high] SubNegMonoid.toNeg

public section

/-! ## Branch-free second intersection `otherPoint` -/

section OtherPoint

variable {K : Type*} [ExplicitField K]

/-- Branch-free second intersection vector `(Qᵀ A Q) P - 2 (Pᵀ A Q) Q` of the line `PQ`
with the conic `A` (given `P ∈ C`). Works identically for secants and tangents. -/
@[expose] def otherPointRaw (A : Sym3 K) (P Q : Vec3 K) : Vec3 K :=
  Vec3.sub (Vec3.scale (A.qform Q) P) (Vec3.scale (2 * A.bform P Q) Q)

/-- `otherPointRaw A P Q` lies on the conic `A` whenever `P` lies on `A`. -/
theorem otherPointRaw_qform (A : Sym3 K) {P : Vec3 K} (Q : Vec3 K)
    (hP : A.qform P = 0) : A.qform (otherPointRaw A P Q) = 0 := by
  unfold otherPointRaw
  rw [Sym3.qform_sub_comb, hP]
  ring1

/-- `otherPointRaw A P Q` is orthogonal to `ℓ` whenever `P` and `Q` are orthogonal to `ℓ`. -/
private theorem otherPointRaw_dot (A : Sym3 K) {P Q ℓ : Vec3 K}
    (hP : Vec3.dot P ℓ = 0) (hQ : Vec3.dot Q ℓ = 0) :
    Vec3.dot (otherPointRaw A P Q) ℓ = 0 := by
  unfold otherPointRaw Vec3.sub Vec3.scale Vec3.dot at *
  have hId :
      (A.qform Q * P.t - 2 * A.bform P Q * Q.t) * ℓ.t +
        (A.qform Q * P.r - 2 * A.bform P Q * Q.r) * ℓ.r +
        (A.qform Q * P.s - 2 * A.bform P Q * Q.s) * ℓ.s =
      A.qform Q * (P.t * ℓ.t + P.r * ℓ.r + P.s * ℓ.s) -
        2 * A.bform P Q * (Q.t * ℓ.t + Q.r * ℓ.r + Q.s * ℓ.s) := by ring1
  rw [hId, hP, hQ]
  ring1

/-- For a smooth conic `A` and two non-proportional vectors `P, Q` with `P ∈ C`, it is impossible
for both `Qᵀ A Q = 0` and `Pᵀ A Q = 0`. -/
private theorem qform_or_bform_ne_zero [DecidableEq K] {A : Sym3 K} (hDet : A.det ≠ 0)
    {P Q : Vec3 K} (hCross : Vec3.cross P Q ≠ Vec3.zero)
    (hP : A.qform P = 0) : A.qform Q ≠ 0 ∨ A.bform P Q ≠ 0 := by
  by_cases hQ : A.qform Q = 0
  · by_cases hB : A.bform P Q = 0
    · exfalso
      have hP0 : P ≠ Vec3.zero := by
        intro h0; apply hCross; rw [h0]
        unfold Vec3.cross Vec3.zero; exact Vec3.ext (by ring1) (by ring1) (by ring1)
      have hQ0 : Q ≠ Vec3.zero := by
        intro h0; apply hCross; rw [h0]
        unfold Vec3.cross Vec3.zero; exact Vec3.ext (by ring1) (by ring1) (by ring1)
      have hAP : A.mulVec P ≠ Vec3.zero := Sym3.mulVec_ne_zero hDet hP0
      have hAQ : A.mulVec Q ≠ Vec3.zero := Sym3.mulVec_ne_zero hDet hQ0
      have hAP_dotP : Vec3.dot P (A.mulVec P) = 0 := hP
      have hAP_dotQ : Vec3.dot Q (A.mulVec P) = 0 := (A.bform_symm Q P).trans hB
      have hAQ_dotP : Vec3.dot P (A.mulVec Q) = 0 := hB
      have hAQ_dotQ : Vec3.dot Q (A.mulVec Q) = 0 := hQ
      rcases projEq_cross_of_dot_zero hCross hAP hAP_dotP hAP_dotQ with ⟨c, hc, hAPEq⟩
      rcases projEq_cross_of_dot_zero hCross hAQ hAQ_dotP hAQ_dotQ with ⟨d, hd, hAQEq⟩
      have hLin : A.mulVec (Vec3.sub (Vec3.scale d P) (Vec3.scale c Q)) = Vec3.zero := by
        have hDist : A.mulVec (Vec3.sub (Vec3.scale d P) (Vec3.scale c Q)) =
            Vec3.sub (Vec3.scale d (A.mulVec P)) (Vec3.scale c (A.mulVec Q)) := by
          unfold Sym3.mulVec Vec3.sub Vec3.scale
          exact Vec3.ext (by ring1) (by ring1) (by ring1)
        rw [hDist, hAPEq, hAQEq, Vec3.scale_scale, Vec3.scale_scale, mul_comm d c]
        unfold Vec3.sub Vec3.zero
        exact Vec3.ext (by ring1) (by ring1) (by ring1)
      have hSub0 : Vec3.sub (Vec3.scale d P) (Vec3.scale c Q) = Vec3.zero := by
        by_cases hNZ : Vec3.sub (Vec3.scale d P) (Vec3.scale c Q) = Vec3.zero
        · exact hNZ
        · exact False.elim (Sym3.mulVec_ne_zero hDet hNZ hLin)
      have hEq : Vec3.scale d P = Vec3.scale c Q :=
        Vec3.ext
          (by have := congrArg Vec3.t hSub0; unfold Vec3.sub Vec3.zero at this; dsimp only at this
              calc (Vec3.scale d P).t = (Vec3.scale d P).t - (Vec3.scale c Q).t + (Vec3.scale c Q).t := by ring1
                _ = 0 + (Vec3.scale c Q).t := by rw [this]
                _ = (Vec3.scale c Q).t := by ring1)
          (by have := congrArg Vec3.r hSub0; unfold Vec3.sub Vec3.zero at this; dsimp only at this
              calc (Vec3.scale d P).r = (Vec3.scale d P).r - (Vec3.scale c Q).r + (Vec3.scale c Q).r := by ring1
                _ = 0 + (Vec3.scale c Q).r := by rw [this]
                _ = (Vec3.scale c Q).r := by ring1)
          (by have := congrArg Vec3.s hSub0; unfold Vec3.sub Vec3.zero at this; dsimp only at this
              calc (Vec3.scale d P).s = (Vec3.scale d P).s - (Vec3.scale c Q).s + (Vec3.scale c Q).s := by ring1
                _ = 0 + (Vec3.scale c Q).s := by rw [this]
                _ = (Vec3.scale c Q).s := by ring1)
      have hPEqQ : ProjEq P Q := by
        refine ⟨d⁻¹ * c, ExplicitField.mul_ne_zero (ExplicitField.inv_ne_zero hd) hc, ?_⟩
        calc P = Vec3.scale (d⁻¹ * d) P := by
              rw [show d⁻¹ * d = d * d⁻¹ from mul_comm _ _,
                ExplicitField.mul_inv_cancel d hd, scale_one]
          _ = Vec3.scale d⁻¹ (Vec3.scale d P) := (Vec3.scale_scale d⁻¹ d P).symm
          _ = Vec3.scale d⁻¹ (Vec3.scale c Q) := by rw [hEq]
          _ = Vec3.scale (d⁻¹ * c) Q := Vec3.scale_scale d⁻¹ c Q
      exact hCross ((projEq_iff_cross_eq_zero hP0 hQ0).mp hPEqQ)
    · exact Or.inr hB
  · exact Or.inl hQ

/-- `otherPointRaw A P Q` is always nonzero when `A` is smooth, `2 ≠ 0`, `P ∈ C`, and `P × Q ≠ 0`. -/
theorem otherPointRaw_ne_zero [DecidableEq K] (hTwo : (2 : K) ≠ 0) {A : Sym3 K} (hDet : A.det ≠ 0)
    {P Q : Vec3 K} (hCross : Vec3.cross P Q ≠ Vec3.zero) (hP : A.qform P = 0) :
    otherPointRaw A P Q ≠ Vec3.zero := by
  intro hZero
  have hCQ : Vec3.cross (otherPointRaw A P Q) Q = Vec3.scale (A.qform Q) (Vec3.cross P Q) := by
    unfold otherPointRaw Vec3.cross Vec3.sub Vec3.scale
    exact Vec3.ext (by ring1) (by ring1) (by ring1)
  have hCP : Vec3.cross (otherPointRaw A P Q) P =
      Vec3.scale (2 * A.bform P Q) (Vec3.cross P Q) := by
    unfold otherPointRaw Vec3.cross Vec3.sub Vec3.scale
    exact Vec3.ext (by ring1) (by ring1) (by ring1)
  rw [hZero] at hCQ hCP
  have hZeroCrossQ : Vec3.cross (Vec3.zero : Vec3 K) Q = Vec3.zero := by
    unfold Vec3.cross Vec3.zero; exact Vec3.ext (by ring1) (by ring1) (by ring1)
  have hZeroCrossP : Vec3.cross (Vec3.zero : Vec3 K) P = Vec3.zero := by
    unfold Vec3.cross Vec3.zero; exact Vec3.ext (by ring1) (by ring1) (by ring1)
  rw [hZeroCrossQ] at hCQ
  rw [hZeroCrossP] at hCP
  rcases qform_or_bform_ne_zero hDet hCross hP with hQ | hB
  · exact scale_ne_zero hQ hCross hCQ.symm
  · exact scale_ne_zero (ExplicitField.mul_ne_zero hTwo hB) hCross hCP.symm

/-- Express any vector `R` orthogonal to `P × Q` as a linear combination of `P` and `Q` via
Cramer's rule / vector triple product. -/
private theorem linear_comb_on_line [DecidableEq K] {P Q R : Vec3 K}
    (hCross : Vec3.cross P Q ≠ Vec3.zero)
    (hInc : Vec3.dot R (Vec3.cross P Q) = 0) :
    ∃ γ α β : K, γ ≠ 0 ∧
      Vec3.scale γ R = Vec3.add (Vec3.scale α P) (Vec3.scale β Q) := by
  let w := pickNonPerpBasis (Vec3.cross P Q)
  have hγ : Vec3.dot (Vec3.cross P Q) w ≠ 0 := dot_pickNonPerpBasis_ne_zero hCross
  refine ⟨Vec3.dot (Vec3.cross P Q) w,
    Vec3.dot (Vec3.cross R Q) w, Vec3.dot (Vec3.cross P R) w, hγ, ?_⟩
  -- 3D identity: ((P × Q)·w) R - ((R × Q)·w) P - ((P × R)·w) Q = (R · (P × Q)) w
  have hId : Vec3.sub (Vec3.scale (Vec3.dot (Vec3.cross P Q) w) R)
      (Vec3.add (Vec3.scale (Vec3.dot (Vec3.cross R Q) w) P)
        (Vec3.scale (Vec3.dot (Vec3.cross P R) w) Q)) =
      Vec3.scale (Vec3.dot R (Vec3.cross P Q)) w := by
    unfold Vec3.sub Vec3.add Vec3.scale Vec3.dot Vec3.cross
    exact Vec3.ext (by ring1) (by ring1) (by ring1)
  rw [hInc, scale_zero] at hId
  exact Vec3.ext
    (by have := congrArg Vec3.t hId; unfold Vec3.sub Vec3.zero at this; dsimp only at this
        calc (Vec3.scale (Vec3.dot (Vec3.cross P Q) w) R).t =
            ((Vec3.scale (Vec3.dot (Vec3.cross P Q) w) R).t -
              (Vec3.add (Vec3.scale (Vec3.dot (Vec3.cross R Q) w) P)
                (Vec3.scale (Vec3.dot (Vec3.cross P R) w) Q)).t) +
              (Vec3.add (Vec3.scale (Vec3.dot (Vec3.cross R Q) w) P)
                (Vec3.scale (Vec3.dot (Vec3.cross P R) w) Q)).t := by ring1
          _ = 0 + _ := by rw [this]
          _ = _ := by ring1)
    (by have := congrArg Vec3.r hId; unfold Vec3.sub Vec3.zero at this; dsimp only at this
        calc (Vec3.scale (Vec3.dot (Vec3.cross P Q) w) R).r =
            ((Vec3.scale (Vec3.dot (Vec3.cross P Q) w) R).r -
              (Vec3.add (Vec3.scale (Vec3.dot (Vec3.cross R Q) w) P)
                (Vec3.scale (Vec3.dot (Vec3.cross P R) w) Q)).r) +
              (Vec3.add (Vec3.scale (Vec3.dot (Vec3.cross R Q) w) P)
                (Vec3.scale (Vec3.dot (Vec3.cross P R) w) Q)).r := by ring1
          _ = 0 + _ := by rw [this]
          _ = _ := by ring1)
    (by have := congrArg Vec3.s hId; unfold Vec3.sub Vec3.zero at this; dsimp only at this
        calc (Vec3.scale (Vec3.dot (Vec3.cross P Q) w) R).s =
            ((Vec3.scale (Vec3.dot (Vec3.cross P Q) w) R).s -
              (Vec3.add (Vec3.scale (Vec3.dot (Vec3.cross R Q) w) P)
                (Vec3.scale (Vec3.dot (Vec3.cross P R) w) Q)).s) +
              (Vec3.add (Vec3.scale (Vec3.dot (Vec3.cross R Q) w) P)
                (Vec3.scale (Vec3.dot (Vec3.cross P R) w) Q)).s := by ring1
          _ = 0 + _ := by rw [this]
          _ = _ := by ring1)

/-- **Uniqueness of the two conic-line intersections**: every point `R ∈ C` on the line `PQ`
is projectively equal to either `P` or `otherPointRaw A P Q`. -/
private theorem otherPointRaw_unique [DecidableEq K] (hTwo : (2 : K) ≠ 0) {A : Sym3 K} (hDet : A.det ≠ 0)
    {P Q R : Vec3 K} (hCross : Vec3.cross P Q ≠ Vec3.zero)
    (hR0 : R ≠ Vec3.zero) (hP : A.qform P = 0) (hR : A.qform R = 0)
    (hInc : Vec3.dot R (Vec3.cross P Q) = 0) :
    ProjEq R P ∨ ProjEq R (otherPointRaw A P Q) := by
  rcases linear_comb_on_line hCross hInc with ⟨γ, α, β, hγ, hComb⟩
  have hQ0 : A.qform (Vec3.scale γ R) = 0 := by rw [Sym3.qform_scale, hR, mul_zero]
  rw [hComb, Sym3.qform_linear_comb, hP] at hQ0
  have hFact : β * (2 * α * A.bform P Q + β * A.qform Q) = 0 := by
    calc β * (2 * α * A.bform P Q + β * A.qform Q)
        = α ^ 2 * 0 + 2 * α * β * A.bform P Q + β ^ 2 * A.qform Q := by ring1
      _ = 0 := hQ0
  by_cases hβ : β = 0
  · left
    rw [hβ, scale_zero] at hComb
    have hComb' : Vec3.scale γ R = Vec3.scale α P := by
      rw [hComb]; unfold Vec3.add Vec3.zero
      exact Vec3.ext (by ring1) (by ring1) (by ring1)
    have hα : α ≠ 0 := by
      intro hα0; rw [hα0, scale_zero] at hComb'
      exact scale_ne_zero hγ hR0 hComb'
    refine ⟨γ⁻¹ * α, ExplicitField.mul_ne_zero (ExplicitField.inv_ne_zero hγ) hα, ?_⟩
    calc R = Vec3.scale (γ⁻¹ * γ) R := by
          rw [show γ⁻¹ * γ = γ * γ⁻¹ from mul_comm _ _,
            ExplicitField.mul_inv_cancel γ hγ, scale_one]
      _ = Vec3.scale γ⁻¹ (Vec3.scale γ R) := (Vec3.scale_scale γ⁻¹ γ R).symm
      _ = Vec3.scale γ⁻¹ (Vec3.scale α P) := by rw [hComb']
      _ = Vec3.scale (γ⁻¹ * α) P := Vec3.scale_scale γ⁻¹ α P
  · right
    have hLin : 2 * α * A.bform P Q + β * A.qform Q = 0 :=
      ExplicitField.eq_zero_of_mul_eq_zero_left hβ hFact
    by_cases hB : A.bform P Q = 0
    · rw [hB] at hLin
      have hβQ : β * A.qform Q = 0 := by
        calc β * A.qform Q = 2 * α * 0 + β * A.qform Q := by ring1
          _ = 0 := hLin
      rcases qform_or_bform_ne_zero hDet hCross hP with hQne | hBne
      · exact False.elim (hβ (ExplicitField.eq_zero_of_mul_eq_zero_left hQne
          (by rw [mul_comm]; exact hβQ)))
      · exact False.elim (hBne hB)
    · have h2B : 2 * A.bform P Q ≠ 0 := ExplicitField.mul_ne_zero hTwo hB
      have hRel : Vec3.scale (2 * A.bform P Q * γ) R =
          Vec3.scale (-β) (otherPointRaw A P Q) := by
        have hLHS : Vec3.scale (2 * A.bform P Q * γ) R =
            Vec3.scale (2 * A.bform P Q) (Vec3.scale γ R) :=
          (Vec3.scale_scale _ _ _).symm
        rw [hLHS, hComb]
        have h2aB : 2 * A.bform P Q * α = -(β * A.qform Q) := by
          calc 2 * A.bform P Q * α = (2 * α * A.bform P Q + β * A.qform Q) - β * A.qform Q := by ring1
            _ = 0 - β * A.qform Q := by rw [hLin]
            _ = -(β * A.qform Q) := by ring1
        unfold otherPointRaw Vec3.add Vec3.sub Vec3.scale
        exact Vec3.ext
          (by calc 2 * A.bform P Q * (α * P.t + β * Q.t)
                = (2 * A.bform P Q * α) * P.t + 2 * A.bform P Q * β * Q.t := by ring1
              _ = -(β * A.qform Q) * P.t + 2 * A.bform P Q * β * Q.t := by rw [h2aB]
              _ = -β * (A.qform Q * P.t - 2 * A.bform P Q * Q.t) := by ring1)
          (by calc 2 * A.bform P Q * (α * P.r + β * Q.r)
                = (2 * A.bform P Q * α) * P.r + 2 * A.bform P Q * β * Q.r := by ring1
              _ = -(β * A.qform Q) * P.r + 2 * A.bform P Q * β * Q.r := by rw [h2aB]
              _ = -β * (A.qform Q * P.r - 2 * A.bform P Q * Q.r) := by ring1)
          (by calc 2 * A.bform P Q * (α * P.s + β * Q.s)
                = (2 * A.bform P Q * α) * P.s + 2 * A.bform P Q * β * Q.s := by ring1
              _ = -(β * A.qform Q) * P.s + 2 * A.bform P Q * β * Q.s := by rw [h2aB]
              _ = -β * (A.qform Q * P.s - 2 * A.bform P Q * Q.s) := by ring1)
      have hDen : 2 * A.bform P Q * γ ≠ 0 := ExplicitField.mul_ne_zero h2B hγ
      refine ⟨(2 * A.bform P Q * γ)⁻¹ * (-β),
        ExplicitField.mul_ne_zero (ExplicitField.inv_ne_zero hDen)
          (ExplicitField.neg_ne_zero_of_ne_zero hβ), ?_⟩
      calc R = Vec3.scale ((2 * A.bform P Q * γ)⁻¹ * (2 * A.bform P Q * γ)) R := by
            rw [show (2 * A.bform P Q * γ)⁻¹ * (2 * A.bform P Q * γ) =
                (2 * A.bform P Q * γ) * (2 * A.bform P Q * γ)⁻¹ from mul_comm _ _,
              ExplicitField.mul_inv_cancel _ hDen, scale_one]
        _ = Vec3.scale (2 * A.bform P Q * γ)⁻¹ (Vec3.scale (2 * A.bform P Q * γ) R) :=
            (Vec3.scale_scale _ _ _).symm
        _ = Vec3.scale (2 * A.bform P Q * γ)⁻¹ (Vec3.scale (-β) (otherPointRaw A P Q)) := by
            rw [hRel]
        _ = Vec3.scale ((2 * A.bform P Q * γ)⁻¹ * (-β)) (otherPointRaw A P Q) :=
            Vec3.scale_scale _ _ _

/-- Fixed-point characterization: `otherPointRaw A P Q ≃ₚ P` iff `Pᵀ A Q = 0`. -/
private theorem otherPointRaw_fixed_iff [DecidableEq K] (hTwo : (2 : K) ≠ 0) {A : Sym3 K} (hDet : A.det ≠ 0)
    {P Q : Vec3 K} (hCross : Vec3.cross P Q ≠ Vec3.zero) (hP : A.qform P = 0) :
    ProjEq (otherPointRaw A P Q) P ↔ A.bform P Q = 0 := by
  have hP0 : P ≠ Vec3.zero := by
    intro h0; apply hCross; rw [h0]
    unfold Vec3.cross Vec3.zero; exact Vec3.ext (by ring1) (by ring1) (by ring1)
  have hO0 := otherPointRaw_ne_zero hTwo hDet hCross hP
  refine Iff.trans (projEq_iff_cross_eq_zero hO0 hP0) ?_
  have hCP : Vec3.cross (otherPointRaw A P Q) P =
      Vec3.scale (2 * A.bform P Q) (Vec3.cross P Q) := by
    unfold otherPointRaw Vec3.cross Vec3.sub Vec3.scale
    exact Vec3.ext (by ring1) (by ring1) (by ring1)
  rw [hCP]
  constructor
  · intro hZero
    by_cases hB : A.bform P Q = 0
    · exact hB
    · exact False.elim (scale_ne_zero (ExplicitField.mul_ne_zero hTwo hB) hCross hZero)
  · intro hB
    rw [hB, mul_zero, scale_zero]

/-- Independence of `otherPointRaw` from the choice of auxiliary line partner `Q`. -/
private theorem otherPointRaw_indep [DecidableEq K] (hTwo : (2 : K) ≠ 0) {A : Sym3 K} (hDet : A.det ≠ 0)
    {P Q₁ Q₂ : Vec3 K} (hC₁ : Vec3.cross P Q₁ ≠ Vec3.zero)
    (hC₂ : Vec3.cross P Q₂ ≠ Vec3.zero)
    (hSame : ProjEq (Vec3.cross P Q₁) (Vec3.cross P Q₂)) (hP : A.qform P = 0) :
    ProjEq (otherPointRaw A P Q₁) (otherPointRaw A P Q₂) := by
  have hO₁ := otherPointRaw_ne_zero hTwo hDet hC₁ hP
  have hO₂ := otherPointRaw_ne_zero hTwo hDet hC₂ hP
  have hInc₁ : Vec3.dot (otherPointRaw A P Q₁) (Vec3.cross P Q₂) = 0 := by
    rcases hSame with ⟨c, hc, hEq⟩
    have h0 : Vec3.dot (otherPointRaw A P Q₁) (Vec3.cross P Q₁) = 0 :=
      otherPointRaw_dot A (dot_left_cross P Q₁) (dot_right_cross P Q₁)
    rw [hEq, dot_scale_right] at h0
    exact ExplicitField.eq_zero_of_mul_eq_zero_left hc h0
  rcases otherPointRaw_unique hTwo hDet hC₂ hO₁ hP (otherPointRaw_qform A Q₁ hP) hInc₁ with hFix | hEq
  · have hB₁ : A.bform P Q₁ = 0 := (otherPointRaw_fixed_iff hTwo hDet hC₁ hP).mp hFix
    -- Since Pᵀ A Q₁ = 0 and Q₂ is a linear combination of P and Q₁, Pᵀ A Q₂ = 0 too
    have hIncQ₂ : Vec3.dot Q₂ (Vec3.cross P Q₁) = 0 := by
      rcases hSame with ⟨c, _, hEq⟩
      rw [hEq, dot_scale_right, dot_right_cross, mul_zero]
    rcases linear_comb_on_line hC₁ hIncQ₂ with ⟨γ, α, β, hγ, hComb⟩
    have hB₂ : A.bform P Q₂ = 0 := by
      have h0 : γ * A.bform P Q₂ = 0 := by
        rw [← Sym3.bform_scale_right, hComb, Sym3.bform_symm, Sym3.bform_add_left,
          Sym3.bform_scale_left, Sym3.bform_scale_left, Sym3.bform_symm A Q₁ P,
          show A.bform P P = A.qform P from rfl, hP, hB₁]
        ring1
      exact ExplicitField.eq_zero_of_mul_eq_zero_left hγ h0
    have hFix₂ : ProjEq (otherPointRaw A P Q₂) P :=
      (otherPointRaw_fixed_iff hTwo hDet hC₂ hP).mpr hB₂
    exact projEq_trans hFix (projEq_symm hFix₂)
  · exact hEq

/-- The branch-free second intersection `otherPoint C P ℓ` of a smooth conic `C` with a line `ℓ`
passing through `P ∈ C`. -/
@[expose] def otherPoint [DecidableEq K] (hTwo : (2 : K) ≠ 0) (C : SmoothConic K)
    (P : P2Point K) (ℓ : P2Line K) (hOn : C.contains P) (hInc : Incident P ℓ) : P2Point K :=
  let Q := pickLinePartner P.coords ℓ.coords
  ⟨otherPointRaw C.mat P.coords Q,
    otherPointRaw_ne_zero hTwo C.det_ne_zero
      (cross_pickLinePartner_ne_zero P.nonzero ℓ.nonzero hInc) hOn⟩

/-- `otherPoint C P ℓ` lies on `C`. -/
theorem otherPoint_contains [DecidableEq K] (hTwo : (2 : K) ≠ 0) (C : SmoothConic K)
    (P : P2Point K) (ℓ : P2Line K) (hOn : C.contains P) (hInc : Incident P ℓ) :
    C.contains (otherPoint hTwo C P ℓ hOn hInc) :=
  otherPointRaw_qform C.mat _ hOn

/-- `otherPoint C P ℓ` lies on `ℓ`. -/
theorem otherPoint_incident [DecidableEq K] (hTwo : (2 : K) ≠ 0) (C : SmoothConic K)
    (P : P2Point K) (ℓ : P2Line K) (hOn : C.contains P) (hInc : Incident P ℓ) :
    Incident (otherPoint hTwo C P ℓ hOn hInc) ℓ :=
  otherPointRaw_dot C.mat hInc (dot_pickLinePartner_eq_zero P.coords ℓ.coords)

/-- `otherPoint C P ℓ` agrees projectively with `otherPointRaw C.mat P Q` for ANY partner `Q ∈ ℓ`
not proportional to `P`. -/
theorem otherPoint_eq_raw [DecidableEq K] (hTwo : (2 : K) ≠ 0) (C : SmoothConic K)
    (P : P2Point K) (ℓ : P2Line K) (hOn : C.contains P) (hInc : Incident P ℓ)
    {Q : Vec3 K} (hQInc : Vec3.dot Q ℓ.coords = 0) (hCross : Vec3.cross P.coords Q ≠ Vec3.zero) :
    ProjEq (otherPoint hTwo C P ℓ hOn hInc).coords (otherPointRaw C.mat P.coords Q) := by
  have hC₁ := cross_pickLinePartner_ne_zero P.nonzero ℓ.nonzero hInc
  have h1 : ProjEq ℓ.coords (Vec3.cross P.coords (pickLinePartner P.coords ℓ.coords)) :=
    projEq_cross_of_dot_zero hC₁ ℓ.nonzero hInc (dot_pickLinePartner_eq_zero P.coords ℓ.coords)
  have h2 : ProjEq ℓ.coords (Vec3.cross P.coords Q) :=
    projEq_cross_of_dot_zero hCross ℓ.nonzero hInc hQInc
  exact otherPointRaw_indep hTwo C.det_ne_zero hC₁ hCross (projEq_trans (projEq_symm h1) h2) hOn

/-- **Uniqueness**: every point `R ∈ C ∩ ℓ` is projectively equal to `P` or `otherPoint C P ℓ`. -/
theorem otherPoint_unique [DecidableEq K] (hTwo : (2 : K) ≠ 0) (C : SmoothConic K)
    (P : P2Point K) (ℓ : P2Line K) (hOn : C.contains P) (hInc : Incident P ℓ)
    {R : P2Point K} (hROn : C.contains R) (hRInc : Incident R ℓ) :
    R.Eq P ∨ R.Eq (otherPoint hTwo C P ℓ hOn hInc) := by
  have hC := cross_pickLinePartner_ne_zero P.nonzero ℓ.nonzero hInc
  have hℓ : ProjEq ℓ.coords (Vec3.cross P.coords (pickLinePartner P.coords ℓ.coords)) :=
    projEq_cross_of_dot_zero hC ℓ.nonzero hInc (dot_pickLinePartner_eq_zero P.coords ℓ.coords)
  rcases hℓ with ⟨c, hc, hℓEq⟩
  have hRdot : Vec3.dot R.coords (Vec3.cross P.coords (pickLinePartner P.coords ℓ.coords)) = 0 := by
    have h0 : Vec3.dot R.coords ℓ.coords = 0 := hRInc
    rw [hℓEq, dot_scale_right] at h0
    exact ExplicitField.eq_zero_of_mul_eq_zero_left hc h0
  exact otherPointRaw_unique hTwo C.det_ne_zero hC R.nonzero hOn hROn hRdot

/-- **Fixed-point theorem**: `otherPoint C P ℓ ≃ₚ P` iff `ℓ` is tangent to `C`. -/
theorem otherPoint_fixed_iff [DecidableEq K] (hTwo : (2 : K) ≠ 0) (C : SmoothConic K)
    (P : P2Point K) (ℓ : P2Line K) (hOn : C.contains P) (hInc : Incident P ℓ) :
    (otherPoint hTwo C P ℓ hOn hInc).Eq P ↔ C.isTangent ℓ := by
  set Q := pickLinePartner P.coords ℓ.coords
  have hC : Vec3.cross P.coords Q ≠ Vec3.zero := cross_pickLinePartner_ne_zero P.nonzero ℓ.nonzero hInc
  have hℓ : ProjEq ℓ.coords (Vec3.cross P.coords Q) :=
    projEq_cross_of_dot_zero hC ℓ.nonzero hInc (dot_pickLinePartner_eq_zero P.coords ℓ.coords)
  refine Iff.trans (otherPointRaw_fixed_iff hTwo C.det_ne_zero hC hOn) ?_
  rcases hℓ with ⟨c, hc, hℓEq⟩
  change C.mat.bform P.coords Q = 0 ↔ C.mat.adj.qform ℓ.coords = 0
  have hRHS : C.mat.adj.qform ℓ.coords = -(c ^ 2 * C.mat.bform P.coords Q ^ 2) := by
    rw [hℓEq, Sym3.qform_scale, Sym3.qform_adj_cross, hOn, zero_mul]
    ring1
  rw [hRHS]
  constructor
  · intro hB; rw [hB]; ring1
  · intro h0
    have hPos : c ^ 2 * C.mat.bform P.coords Q ^ 2 = 0 := by
      calc _ = -(-(c ^ 2 * C.mat.bform P.coords Q ^ 2)) := by ring1
        _ = -0 := by rw [h0]
        _ = 0 := by ring1
    have hSq := ExplicitField.eq_zero_of_mul_eq_zero_left
      (ExplicitField.square_nonzero_of_nonzero hc) hPos
    by_cases hB : C.mat.bform P.coords Q = 0
    · exact hB
    · exact False.elim (ExplicitField.square_nonzero_of_nonzero hB hSq)

/-- **Projective congruence**: `otherPoint` respects projective equivalence of both `P` and `ℓ`. -/
theorem otherPoint_congr [DecidableEq K] (hTwo : (2 : K) ≠ 0) (C : SmoothConic K)
    {P₁ P₂ : P2Point K} {ℓ₁ ℓ₂ : P2Line K}
    (hP : P₁.Eq P₂) (hℓ : ℓ₁.Eq ℓ₂)
    (hOn₁ : C.contains P₁) (hInc₁ : Incident P₁ ℓ₁)
    (hOn₂ : C.contains P₂) (hInc₂ : Incident P₂ ℓ₂) :
    (otherPoint hTwo C P₁ ℓ₁ hOn₁ hInc₁).Eq (otherPoint hTwo C P₂ ℓ₂ hOn₂ hInc₂) := by
  have hO₁On := otherPoint_contains hTwo C P₁ ℓ₁ hOn₁ hInc₁
  have hO₁Inc : Incident (otherPoint hTwo C P₁ ℓ₁ hOn₁ hInc₁) ℓ₂ :=
    (incident_congr (P2Point.Eq.refl _) hℓ).mp (otherPoint_incident hTwo C P₁ ℓ₁ hOn₁ hInc₁)
  rcases otherPoint_unique hTwo C P₂ ℓ₂ hOn₂ hInc₂ hO₁On hO₁Inc with hEqP₂ | hEqO₂
  · have hFix₁ : (otherPoint hTwo C P₁ ℓ₁ hOn₁ hInc₁).Eq P₁ := hEqP₂.trans hP.symm
    have hTan₁ : C.isTangent ℓ₁ := (otherPoint_fixed_iff hTwo C P₁ ℓ₁ hOn₁ hInc₁).mp hFix₁
    have hTan₂ : C.isTangent ℓ₂ := (C.isTangent_congr hℓ).mp hTan₁
    have hFix₂ : (otherPoint hTwo C P₂ ℓ₂ hOn₂ hInc₂).Eq P₂ :=
      (otherPoint_fixed_iff hTwo C P₂ ℓ₂ hOn₂ hInc₂).mpr hTan₂
    exact hEqP₂.trans hFix₂.symm
  · exact hEqO₂

/-- **Involutivity**: `otherPoint C (otherPoint C P ℓ) ℓ ≃ₚ P`. -/
theorem otherPoint_involutive [DecidableEq K] (hTwo : (2 : K) ≠ 0) (C : SmoothConic K)
    (P : P2Point K) (ℓ : P2Line K) (hOn : C.contains P) (hInc : Incident P ℓ) :
    (otherPoint hTwo C (otherPoint hTwo C P ℓ hOn hInc) ℓ
      (otherPoint_contains hTwo C P ℓ hOn hInc)
      (otherPoint_incident hTwo C P ℓ hOn hInc)).Eq P := by
  set P' := otherPoint hTwo C P ℓ hOn hInc
  have hOn' := otherPoint_contains hTwo C P ℓ hOn hInc
  have hInc' := otherPoint_incident hTwo C P ℓ hOn hInc
  rcases otherPoint_unique hTwo C P' ℓ hOn' hInc' hOn hInc with hEqP' | hEqP''
  · have hTan : C.isTangent ℓ := (otherPoint_fixed_iff hTwo C P ℓ hOn hInc).mp hEqP'.symm
    have hFix' : (otherPoint hTwo C P' ℓ hOn' hInc').Eq P' :=
      (otherPoint_fixed_iff hTwo C P' ℓ hOn' hInc').mpr hTan
    exact hFix'.trans hEqP'.symm
  · exact hEqP''.symm

/-- `PGL₃(K)` equivariance of `otherPoint`. -/
theorem otherPoint_act [DecidableEq K] (hTwo : (2 : K) ≠ 0) (g : PGL3 K) (C : SmoothConic K)
    (P : P2Point K) (ℓ : P2Line K) (hOn : C.contains P) (hInc : Incident P ℓ) :
    (otherPoint hTwo (C.act g) (g.actPoint P) (g.actLine ℓ)
      ((C.contains_act_iff g P).mpr hOn) ((g.incident_act_iff P ℓ).mpr hInc)).Eq
      (g.actPoint (otherPoint hTwo C P ℓ hOn hInc)) := by
  set P' := otherPoint hTwo C P ℓ hOn hInc
  have hOn' : (C.act g).contains (g.actPoint P') :=
    (C.contains_act_iff g P').mpr (otherPoint_contains hTwo C P ℓ hOn hInc)
  have hInc' : Incident (g.actPoint P') (g.actLine ℓ) :=
    (g.incident_act_iff P' ℓ).mpr (otherPoint_incident hTwo C P ℓ hOn hInc)
  rcases otherPoint_unique hTwo (C.act g) (g.actPoint P) (g.actLine ℓ)
      ((C.contains_act_iff g P).mpr hOn) ((g.incident_act_iff P ℓ).mpr hInc) hOn' hInc'
    with hFix | hMatch
  · -- g(P') ≃ₚ g(P) implies P' ≃ₚ P, hence ℓ is tangent to C, hence g(ℓ) is tangent to g(C)
    have hP'EqP : P'.Eq P := by
      rcases hFix with ⟨c, hc, hEq⟩
      have hMul : g.mat.adj.mulVec (g.mat.mulVec P'.coords) =
          g.mat.adj.mulVec (Vec3.scale c (g.mat.mulVec P.coords)) := congrArg g.mat.adj.mulVec hEq
      rw [← Mat3.mulVec_mul, Mat3.adj_mul, Mat3.mulVec_scale_one, Mat3.mulVec_scale,
        ← Mat3.mulVec_mul, Mat3.adj_mul, Mat3.mulVec_scale_one, Vec3.scale_scale] at hMul
      refine ⟨c, hc, ?_⟩
      have hDet := g.det_ne_zero
      calc P'.coords = Vec3.scale (g.mat.det⁻¹ * g.mat.det) P'.coords := by
            rw [show g.mat.det⁻¹ * g.mat.det = g.mat.det * g.mat.det⁻¹ from mul_comm _ _,
              ExplicitField.mul_inv_cancel _ hDet, scale_one]
        _ = Vec3.scale g.mat.det⁻¹ (Vec3.scale g.mat.det P'.coords) := (Vec3.scale_scale _ _ _).symm
        _ = Vec3.scale g.mat.det⁻¹ (Vec3.scale (c * g.mat.det) P.coords) := by rw [hMul]
        _ = Vec3.scale (g.mat.det⁻¹ * (c * g.mat.det)) P.coords := Vec3.scale_scale _ _ _
        _ = Vec3.scale c P.coords := by
            have hC : g.mat.det⁻¹ * (c * g.mat.det) = c := by
              calc g.mat.det⁻¹ * (c * g.mat.det) = c * (g.mat.det * g.mat.det⁻¹) := by ring1
                _ = c * 1 := by rw [ExplicitField.mul_inv_cancel _ hDet]
                _ = c := mul_one c
            rw [hC]
    have hTan : C.isTangent ℓ := (otherPoint_fixed_iff hTwo C P ℓ hOn hInc).mp hP'EqP
    have hTanG : (C.act g).isTangent (g.actLine ℓ) := (C.isTangent_act_iff g ℓ).mpr hTan
    have hFixG := (otherPoint_fixed_iff hTwo (C.act g) (g.actPoint P) (g.actLine ℓ)
      ((C.contains_act_iff g P).mpr hOn) ((g.incident_act_iff P ℓ).mpr hInc)).mpr hTanG
    exact hFixG.trans hFix.symm
  · exact hMatch.symm

/-- Field-embedding equivariance of `otherPoint`. -/
theorem otherPoint_map {L : Type*} [DecidableEq K] [ExplicitField L] [DecidableEq L]
    (hTwoK : (2 : K) ≠ 0) (hTwoL : (2 : L) ≠ 0) (φ : Embedding K L)
    (C : SmoothConic K) (P : P2Point K) (ℓ : P2Line K)
    (hOn : C.contains P) (hInc : Incident P ℓ) :
    (otherPoint hTwoL (C.map φ) (P.map φ) (ℓ.map φ)
      ((C.contains_map_iff φ P).mpr hOn) ((incident_map_iff φ P ℓ).mpr hInc)).Eq
      ((otherPoint hTwoK C P ℓ hOn hInc).map φ) := by
  set P' := otherPoint hTwoK C P ℓ hOn hInc
  have hOn' : (C.map φ).contains (P'.map φ) :=
    (C.contains_map_iff φ P').mpr (otherPoint_contains hTwoK C P ℓ hOn hInc)
  have hInc' : Incident (P'.map φ) (ℓ.map φ) :=
    (incident_map_iff φ P' ℓ).mpr (otherPoint_incident hTwoK C P ℓ hOn hInc)
  rcases otherPoint_unique hTwoL (C.map φ) (P.map φ) (ℓ.map φ)
      ((C.contains_map_iff φ P).mpr hOn) ((incident_map_iff φ P ℓ).mpr hInc) hOn' hInc'
    with hFix | hMatch
  · have hP'EqP : P'.Eq P := (P2Point.map_eq_iff φ P' P).mp hFix
    have hTan : C.isTangent ℓ := (otherPoint_fixed_iff hTwoK C P ℓ hOn hInc).mp hP'EqP
    have hTanL : (C.map φ).isTangent (ℓ.map φ) := (C.isTangent_map_iff φ ℓ).mpr hTan
    have hFixL := (otherPoint_fixed_iff hTwoL (C.map φ) (P.map φ) (ℓ.map φ)
      ((C.contains_map_iff φ P).mpr hOn) ((incident_map_iff φ P ℓ).mpr hInc)).mpr hTanL
    exact hFixL.trans hFix.symm
  · exact hMatch.symm

end OtherPoint

/-! ## Canonical rational parametrization `M_Pᵀ A M_P = α_P · J` -/

/-- The standard anti-diagonal conic matrix `J = [[0, 0, -1], [0, 2, 0], [-1, 0, 0]]`, whose zero
locus is parametrized by `[u₀² : u₀ u₁ : u₁²]`. -/
@[expose] def stdConicJ (K : Type*) [ExplicitField K] : Sym3 K :=
  ⟨⟨0, 2, 0⟩, ⟨0, -1, 0⟩⟩

/-- `det(J) = -2`. -/
theorem stdConicJ_det {K : Type*} [ExplicitField K] : (stdConicJ K).det = -2 := by
  unfold stdConicJ Sym3.det; ring1

set_option genInjectivity false in
/-- A normalized rational parametrization `M_P = [p₀, p₁, p₂]` of a smooth conic `C` anchored at
`p₀ = P₀ ∈ C`, satisfying `M_Pᵀ A M_P = α · J` with `α ≠ 0` and `det M_P ≠ 0`. -/
structure ConicParam {K : Type*} [ExplicitField K] (C : SmoothConic K) where
  /-- First basis vector `p₀ ∈ C` (image of `[1 : 0]`). -/ p0 : Vec3 K
  /-- Middle basis vector `p₁` (pole of the chord `p₀ p₂`). -/ p1 : Vec3 K
  /-- Third basis vector `p₂ ∈ C` (image of `[0 : 1]`). -/ p2 : Vec3 K
  /-- Nonzero scale factor `α` in `M_Pᵀ A M_P = α · J`. -/ alpha : K
  /-- Nonzeroness of `α`. -/ alpha_ne_zero : alpha ≠ 0
  /-- Normalization identity `M_Pᵀ A M_P = α · J`. -/
  congruence_eq : Sym3.congruence (Mat3.ofCols p0 p1 p2) C.mat = Sym3.scale alpha (stdConicJ K)

constructive_injectivity ConicParam

namespace ConicParam

variable {K : Type*} [ExplicitField K]

/-- Column matrix `M_P = [p₀, p₁, p₂]` of the parametrization. -/
@[expose] def mat {C : SmoothConic K} (cp : ConicParam C) : Mat3 K :=
  Mat3.ofCols cp.p0 cp.p1 cp.p2

/-- `p₀ᵀ A p₀ = 0`. -/
theorem qform_p0 {C : SmoothConic K} (cp : ConicParam C) : C.mat.qform cp.p0 = 0 := by
  have h := congrArg Sym3.a00 cp.congruence_eq
  unfold Sym3.congruence Mat3.ofCols Sym3.scale stdConicJ at h
  dsimp only at h
  rw [mul_zero] at h
  exact h

/-- `p₀ᵀ A p₁ = 0`. -/
theorem bform_p0_p1 {C : SmoothConic K} (cp : ConicParam C) : C.mat.bform cp.p0 cp.p1 = 0 := by
  have h := congrArg Sym3.a01 cp.congruence_eq
  unfold Sym3.congruence Mat3.ofCols Sym3.scale stdConicJ at h
  dsimp only at h
  rw [mul_zero] at h
  exact h

/-- `p₀ᵀ A p₂ = -α`. -/
theorem bform_p0_p2 {C : SmoothConic K} (cp : ConicParam C) : C.mat.bform cp.p0 cp.p2 = -cp.alpha := by
  have h := congrArg Sym3.a02 cp.congruence_eq
  unfold Sym3.congruence Mat3.ofCols Sym3.scale stdConicJ at h
  dsimp only at h
  rw [show cp.alpha * -1 = -cp.alpha by ring1] at h
  exact h

/-- `p₁ᵀ A p₁ = 2 α`. -/
theorem qform_p1 {C : SmoothConic K} (cp : ConicParam C) : C.mat.qform cp.p1 = 2 * cp.alpha := by
  have h := congrArg Sym3.a11 cp.congruence_eq
  unfold Sym3.congruence Mat3.ofCols Sym3.scale stdConicJ at h
  dsimp only at h
  rw [show cp.alpha * 2 = 2 * cp.alpha by ring1] at h
  exact h

/-- `p₁ᵀ A p₂ = 0`. -/
theorem bform_p1_p2 {C : SmoothConic K} (cp : ConicParam C) : C.mat.bform cp.p1 cp.p2 = 0 := by
  have h := congrArg Sym3.a12 cp.congruence_eq
  unfold Sym3.congruence Mat3.ofCols Sym3.scale stdConicJ at h
  dsimp only at h
  rw [mul_zero] at h
  exact h

/-- `p₂ᵀ A p₂ = 0`. -/
theorem qform_p2 {C : SmoothConic K} (cp : ConicParam C) : C.mat.qform cp.p2 = 0 := by
  have h := congrArg Sym3.a22 cp.congruence_eq
  unfold Sym3.congruence Mat3.ofCols Sym3.scale stdConicJ at h
  dsimp only at h
  rw [mul_zero] at h
  exact h

/-- Determinant identity `(det M_P)² · det(A) = -2 α³`. -/
theorem det_sq_mul {C : SmoothConic K} (cp : ConicParam C) :
    cp.mat.det ^ 2 * C.mat.det = -(2 * cp.alpha ^ 3) := by
  have h := congrArg Sym3.det cp.congruence_eq
  rw [Sym3.det_congruence] at h
  unfold mat
  rw [h]
  unfold Sym3.scale stdConicJ Sym3.det
  ring1

/-- The parametrization matrix `M_P` is invertible whenever `2 ≠ 0`. -/
theorem det_ne_zero (hTwo : (2 : K) ≠ 0) {C : SmoothConic K} (cp : ConicParam C) :
    cp.mat.det ≠ 0 := by
  intro h0
  have h := cp.det_sq_mul
  rw [h0] at h
  have hL : (0 : K) ^ 2 * C.mat.det = 0 := by ring1
  rw [hL] at h
  have hR : -(2 * cp.alpha ^ 3) ≠ 0 :=
    ExplicitField.neg_ne_zero_of_ne_zero
      (ExplicitField.mul_ne_zero hTwo (ExplicitField.pow_ne_zero_of_ne_zero cp.alpha_ne_zero 3))
  exact hR h.symm

/-- Evaluate the rational parametrization at homogeneous parameters `[u₀ : u₁]`:
`eval u₀ u₁ = u₀² p₀ + u₀ u₁ p₁ + u₁² p₂`. -/
@[expose] def evalVec {C : SmoothConic K} (cp : ConicParam C) (u0 u1 : K) : Vec3 K :=
  cp.mat.mulVec ⟨u0 ^ 2, u0 * u1, u1 ^ 2⟩

/-- Every evaluated point `evalVec u₀ u₁` lies on the conic `C`. -/
theorem evalVec_qform {C : SmoothConic K} (cp : ConicParam C) (u0 u1 : K) :
    C.mat.qform (cp.evalVec u0 u1) = 0 := by
  unfold evalVec mat
  rw [← Sym3.qform_congruence, cp.congruence_eq]
  unfold Sym3.scale stdConicJ Sym3.qform Sym3.bform Vec3.dot Sym3.mulVec
  ring1

/-- `evalVec u₀ u₁` is nonzero whenever `(u₀, u₁) ≠ (0, 0)` and `2 ≠ 0`. -/
theorem evalVec_ne_zero (hTwo : (2 : K) ≠ 0) {C : SmoothConic K} (cp : ConicParam C)
    {u0 u1 : K} (hNe : u0 ≠ 0 ∨ u1 ≠ 0) :
    cp.evalVec u0 u1 ≠ Vec3.zero := by
  apply Mat3.mulVec_ne_zero (cp.det_ne_zero hTwo)
  intro h0
  rcases hNe with hu0 | hu1
  · exact ExplicitField.square_nonzero_of_nonzero hu0 (congrArg Vec3.t h0)
  · exact ExplicitField.square_nonzero_of_nonzero hu1 (congrArg Vec3.s h0)

/-- Evaluate the rational parametrization as a projective point `P2Point K`. -/
@[expose] def eval (hTwo : (2 : K) ≠ 0) {C : SmoothConic K} (cp : ConicParam C)
    (u0 u1 : K) (hNe : u0 ≠ 0 ∨ u1 ≠ 0) : P2Point K :=
  ⟨cp.evalVec u0 u1, cp.evalVec_ne_zero hTwo hNe⟩

/-- Bilinear form readback: `evalVec u₀ u₁` against `p₀, p₁, p₂`. -/
theorem evalVec_bform_p0 {C : SmoothConic K} (cp : ConicParam C) (u0 u1 : K) :
    C.mat.bform (cp.evalVec u0 u1) cp.p0 = -(cp.alpha * u1 ^ 2) := by
  have hp0 : cp.p0 = cp.mat.mulVec ⟨1, 0, 0⟩ := by
    unfold mat Mat3.ofCols Mat3.mulVec; exact Vec3.ext (by ring1) (by ring1) (by ring1)
  unfold evalVec
  rw [hp0, ← Sym3.bform_congruence, mat, cp.congruence_eq]
  unfold Sym3.scale stdConicJ Sym3.bform Vec3.dot Sym3.mulVec
  ring1

/-- Bilinear form readback against `p₁`. -/
theorem evalVec_bform_p1 {C : SmoothConic K} (cp : ConicParam C) (u0 u1 : K) :
    C.mat.bform (cp.evalVec u0 u1) cp.p1 = 2 * cp.alpha * (u0 * u1) := by
  have hp1 : cp.p1 = cp.mat.mulVec ⟨0, 1, 0⟩ := by
    unfold mat Mat3.ofCols Mat3.mulVec; exact Vec3.ext (by ring1) (by ring1) (by ring1)
  unfold evalVec
  rw [hp1, ← Sym3.bform_congruence, mat, cp.congruence_eq]
  unfold Sym3.scale stdConicJ Sym3.bform Vec3.dot Sym3.mulVec
  ring1

/-- Bilinear form readback against `p₂`. -/
theorem evalVec_bform_p2 {C : SmoothConic K} (cp : ConicParam C) (u0 u1 : K) :
    C.mat.bform (cp.evalVec u0 u1) cp.p2 = -(cp.alpha * u0 ^ 2) := by
  have hp2 : cp.p2 = cp.mat.mulVec ⟨0, 0, 1⟩ := by
    unfold mat Mat3.ofCols Mat3.mulVec; exact Vec3.ext (by ring1) (by ring1) (by ring1)
  unfold evalVec
  rw [hp2, ← Sym3.bform_congruence, mat, cp.congruence_eq]
  unfold Sym3.scale stdConicJ Sym3.bform Vec3.dot Sym3.mulVec
  ring1

/-- Explicit rational inverse `P ↦ (u₀, u₁)` from any point `P ∈ C` to `ℙ¹(K)`. -/
@[expose] def inv [DecidableEq K] {C : SmoothConic K} (cp : ConicParam C) (P : P2Point K) : K × K :=
  let a := C.mat.bform P.coords cp.p0
  let b := C.mat.bform P.coords cp.p1
  if a ≠ 0 then (b, -(2 * a)) else (1, 0)

/-- The rational inverse produces a valid nonzero homogeneous pair `(u₀, u₁) ≠ (0, 0)`. -/
theorem inv_ne_zero [DecidableEq K] (hTwo : (2 : K) ≠ 0) {C : SmoothConic K}
    (cp : ConicParam C) (P : P2Point K) :
    (cp.inv P).1 ≠ 0 ∨ (cp.inv P).2 ≠ 0 := by
  unfold inv
  dsimp only
  by_cases ha : C.mat.bform P.coords cp.p0 ≠ 0
  · rw [ite_eq_left ha]
    exact Or.inr (ExplicitField.neg_ne_zero_of_ne_zero (ExplicitField.mul_ne_zero hTwo ha))
  · rw [ite_eq_right ha]
    dsimp only
    left
    intro h1
    apply hTwo
    calc (2 : K) = 1 + 1 := by ring1
      _ = 0 + 0 := by rw [h1]
      _ = 0 := by ring1

/-- Exact round-trip identity: `eval (inv P) ≃ₚ P` for every point `P ∈ C`. -/
theorem eval_inv [DecidableEq K] (hTwo : (2 : K) ≠ 0) {C : SmoothConic K}
    (cp : ConicParam C) (P : P2Point K) (hOn : C.contains P) :
    (cp.eval hTwo (cp.inv P).1 (cp.inv P).2 (cp.inv_ne_zero hTwo P)).Eq P := by
  -- Express P in the invertible basis M_P: det(M_P) · P = M_P · v where v = adj(M_P) · P
  set v := cp.mat.adj.mulVec P.coords
  have hRep : cp.mat.mulVec v = Vec3.scale cp.mat.det P.coords := by
    rw [← Mat3.mulVec_mul, Mat3.mul_adj, Mat3.mulVec_scale_one]
  have hDet : cp.mat.det ≠ 0 := cp.det_ne_zero hTwo
  have hvQ : (Sym3.scale cp.alpha (stdConicJ K)).qform v = 0 := by
    rw [← cp.congruence_eq, Sym3.qform_congruence, ← mat, hRep, Sym3.qform_scale, hOn, mul_zero]
  have hvEq : v.r ^ 2 = v.t * v.s := by
    unfold Sym3.scale stdConicJ Sym3.qform Sym3.bform Vec3.dot Sym3.mulVec at hvQ
    dsimp only at hvQ
    have hFac : (2 * cp.alpha) * (v.r ^ 2 - v.t * v.s) = 0 := by
      calc (2 * cp.alpha) * (v.r ^ 2 - v.t * v.s) =
          v.t * (cp.alpha * 0 * v.t + cp.alpha * 0 * v.r + cp.alpha * -1 * v.s) +
          v.r * (cp.alpha * 0 * v.t + cp.alpha * 2 * v.r + cp.alpha * 0 * v.s) +
          v.s * (cp.alpha * -1 * v.t + cp.alpha * 0 * v.r + cp.alpha * 0 * v.s) := by ring1
        _ = 0 := hvQ
    have hDiff := ExplicitField.eq_zero_of_mul_eq_zero_left
      (ExplicitField.mul_ne_zero hTwo cp.alpha_ne_zero) hFac
    calc v.r ^ 2 = (v.r ^ 2 - v.t * v.s) + v.t * v.s := by ring1
      _ = 0 + v.t * v.s := by rw [hDiff]
      _ = v.t * v.s := by ring1
  -- Compute a = Pᵀ A p₀ and b = Pᵀ A p₁ in terms of v
  have hScaledA : cp.mat.det * C.mat.bform P.coords cp.p0 = -(cp.alpha * v.s) := by
    have hp0 : cp.p0 = cp.mat.mulVec ⟨1, 0, 0⟩ := by
      unfold mat Mat3.ofCols Mat3.mulVec; exact Vec3.ext (by ring1) (by ring1) (by ring1)
    rw [← Sym3.bform_scale_left, ← hRep, hp0, ← Sym3.bform_congruence, mat, cp.congruence_eq]
    unfold Sym3.scale stdConicJ Sym3.bform Vec3.dot Sym3.mulVec; ring1
  have hScaledB : cp.mat.det * C.mat.bform P.coords cp.p1 = 2 * cp.alpha * v.r := by
    have hp1 : cp.p1 = cp.mat.mulVec ⟨0, 1, 0⟩ := by
      unfold mat Mat3.ofCols Mat3.mulVec; exact Vec3.ext (by ring1) (by ring1) (by ring1)
    rw [← Sym3.bform_scale_left, ← hRep, hp1, ← Sym3.bform_congruence, mat, cp.congruence_eq]
    unfold Sym3.scale stdConicJ Sym3.bform Vec3.dot Sym3.mulVec; ring1
  have hvNe : v ≠ Vec3.zero := Mat3.mulVec_ne_zero
    (by rw [Mat3.det_adj]; exact ExplicitField.square_nonzero_of_nonzero hDet) P.nonzero
  unfold eval inv evalVec P2Point.Eq
  dsimp only
  by_cases ha : C.mat.bform P.coords cp.p0 ≠ 0
  · rw [ite_eq_left ha]
    dsimp only
    have hvs : v.s ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hScaledA
      have hNeg0 : -(0 : K) = 0 := by ring1
      rw [hNeg0] at hScaledA
      exact ha (ExplicitField.eq_zero_of_mul_eq_zero_left hDet hScaledA)
    -- Show det(M_P)² · ⟨b², b*(-2a), (-2a)²⟩ = (4 α² v.s) • v
    have hVecEq : Vec3.scale (cp.mat.det ^ 2 * v.s)
        ⟨C.mat.bform P.coords cp.p1 ^ 2,
         C.mat.bform P.coords cp.p1 * -(2 * C.mat.bform P.coords cp.p0),
         (-(2 * C.mat.bform P.coords cp.p0)) ^ 2⟩ =
        Vec3.scale (4 * cp.alpha ^ 2 * v.s ^ 2) v := by
      unfold Vec3.scale
      refine Vec3.ext ?_ ?_ ?_
      · calc cp.mat.det ^ 2 * v.s * C.mat.bform P.coords cp.p1 ^ 2
            = v.s * (cp.mat.det * C.mat.bform P.coords cp.p1) ^ 2 := by ring1
          _ = v.s * (2 * cp.alpha * v.r) ^ 2 := by rw [hScaledB]
          _ = 4 * cp.alpha ^ 2 * v.s * v.r ^ 2 := by ring1
          _ = 4 * cp.alpha ^ 2 * v.s * (v.t * v.s) := by rw [hvEq]
          _ = 4 * cp.alpha ^ 2 * v.s ^ 2 * v.t := by ring1
      · calc cp.mat.det ^ 2 * v.s * (C.mat.bform P.coords cp.p1 * -(2 * C.mat.bform P.coords cp.p0))
            = -2 * v.s * (cp.mat.det * C.mat.bform P.coords cp.p1) *
                (cp.mat.det * C.mat.bform P.coords cp.p0) := by ring1
          _ = -2 * v.s * (2 * cp.alpha * v.r) * (-(cp.alpha * v.s)) := by rw [hScaledB, hScaledA]
          _ = 4 * cp.alpha ^ 2 * v.s ^ 2 * v.r := by ring1
      · calc cp.mat.det ^ 2 * v.s * (-(2 * C.mat.bform P.coords cp.p0)) ^ 2
            = 4 * v.s * (cp.mat.det * C.mat.bform P.coords cp.p0) ^ 2 := by ring1
          _ = 4 * v.s * (-(cp.alpha * v.s)) ^ 2 := by rw [hScaledA]
          _ = 4 * cp.alpha ^ 2 * v.s ^ 2 * v.s := by ring1
    have hMul := congrArg cp.mat.mulVec hVecEq
    rw [Mat3.mulVec_scale, Mat3.mulVec_scale, hRep, Vec3.scale_scale] at hMul
    have hL : cp.mat.det ^ 2 * v.s ≠ 0 :=
      ExplicitField.mul_ne_zero (ExplicitField.square_nonzero_of_nonzero hDet) hvs
    have hR : 4 * cp.alpha ^ 2 * v.s ^ 2 * cp.mat.det ≠ 0 := by
      have h4 : (4 : K) ≠ 0 := by
        have h22 := ExplicitField.mul_ne_zero hTwo hTwo
        rwa [show (2 : K) * 2 = 4 by ring1] at h22
      exact ExplicitField.mul_ne_zero
        (ExplicitField.mul_ne_zero
          (ExplicitField.mul_ne_zero h4 (ExplicitField.square_nonzero_of_nonzero cp.alpha_ne_zero))
          (ExplicitField.square_nonzero_of_nonzero hvs))
        hDet
    refine ⟨(cp.mat.det ^ 2 * v.s)⁻¹ * (4 * cp.alpha ^ 2 * v.s ^ 2 * cp.mat.det),
      ExplicitField.mul_ne_zero (ExplicitField.inv_ne_zero hL) hR, ?_⟩
    calc cp.mat.mulVec _ =
          Vec3.scale ((cp.mat.det ^ 2 * v.s)⁻¹ * (cp.mat.det ^ 2 * v.s)) (cp.mat.mulVec _) := by
          rw [show (cp.mat.det ^ 2 * v.s)⁻¹ * (cp.mat.det ^ 2 * v.s) =
              (cp.mat.det ^ 2 * v.s) * (cp.mat.det ^ 2 * v.s)⁻¹ from mul_comm _ _,
            ExplicitField.mul_inv_cancel _ hL, scale_one]
      _ = Vec3.scale (cp.mat.det ^ 2 * v.s)⁻¹ (Vec3.scale (cp.mat.det ^ 2 * v.s) (cp.mat.mulVec _)) :=
          (Vec3.scale_scale _ _ _).symm
      _ = Vec3.scale (cp.mat.det ^ 2 * v.s)⁻¹ (Vec3.scale (4 * cp.alpha ^ 2 * v.s ^ 2 * cp.mat.det) P.coords) := by
          rw [hMul]
      _ = Vec3.scale ((cp.mat.det ^ 2 * v.s)⁻¹ * (4 * cp.alpha ^ 2 * v.s ^ 2 * cp.mat.det)) P.coords :=
          Vec3.scale_scale _ _ _
  · rw [ite_eq_right ha]
    dsimp only
    have ha0 : C.mat.bform P.coords cp.p0 = 0 := by
      by_cases h0 : C.mat.bform P.coords cp.p0 = 0
      · exact h0
      · exact False.elim (ha h0)
    rw [ha0, mul_zero] at hScaledA
    have hvs : v.s = 0 := by
      have h1 : cp.alpha * v.s = 0 := by
        calc cp.alpha * v.s = -(-(cp.alpha * v.s)) := by ring1
          _ = -0 := by rw [← hScaledA]
          _ = 0 := by ring1
      exact ExplicitField.eq_zero_of_mul_eq_zero_left cp.alpha_ne_zero h1
    rw [hvs, mul_zero] at hvEq
    have hvr : v.r = 0 := by
      by_cases h0 : v.r = 0
      · exact h0
      · exact False.elim (ExplicitField.square_nonzero_of_nonzero h0 hvEq)
    have hvt : v.t ≠ 0 := by
      intro h0; exact hvNe (Vec3.ext h0 hvr hvs)
    have hvForm : v = Vec3.scale v.t ⟨(1 : K) ^ 2, 1 * 0, 0 ^ 2⟩ := by
      unfold Vec3.scale
      exact Vec3.ext (by ring1) (by rw [hvr]; ring1) (by rw [hvs]; ring1)
    rw [hvForm, Mat3.mulVec_scale] at hRep
    refine ⟨v.t⁻¹ * cp.mat.det,
      ExplicitField.mul_ne_zero (ExplicitField.inv_ne_zero hvt) hDet, ?_⟩
    calc cp.mat.mulVec ⟨1 ^ 2, 1 * 0, 0 ^ 2⟩
        = Vec3.scale (v.t⁻¹ * v.t) (cp.mat.mulVec ⟨1 ^ 2, 1 * 0, 0 ^ 2⟩) := by
            rw [show v.t⁻¹ * v.t = v.t * v.t⁻¹ from mul_comm _ _,
              ExplicitField.mul_inv_cancel _ hvt, scale_one]
      _ = Vec3.scale v.t⁻¹ (Vec3.scale v.t (cp.mat.mulVec ⟨1 ^ 2, 1 * 0, 0 ^ 2⟩)) :=
          (Vec3.scale_scale _ _ _).symm
      _ = Vec3.scale v.t⁻¹ (Vec3.scale cp.mat.det P.coords) := by rw [hRep]
      _ = Vec3.scale (v.t⁻¹ * cp.mat.det) P.coords := Vec3.scale_scale _ _ _

/-- **Canonical 5-line construction**: every smooth conic `C` with one `K`-rational point `P₀ ∈ C`
admits a normalized rational parametrization `ConicParam C` anchored at `p₀ = P₀.coords`. -/
@[expose] def ofPoint [DecidableEq K] (hTwo : (2 : K) ≠ 0)
    (C : SmoothConic K) (P₀ : P2Point K) (hOn : C.contains P₀) : ConicParam C :=
  let t0 := C.mat.mulVec P₀.coords
  let w := pickNonPerpBasis t0
  let q2 := otherPointRaw C.mat P₀.coords w
  let beta := C.mat.bform P₀.coords q2
  let p1 := Vec3.cross t0 (C.mat.mulVec q2)
  let p2 := Vec3.scale (C.mat.det * beta / 2) q2
  let alpha : K := -(C.mat.det * beta ^ 2) / 2
  have ht0Ne : t0 ≠ Vec3.zero := Sym3.mulVec_ne_zero C.det_ne_zero P₀.nonzero
  have hPw : C.mat.bform P₀.coords w ≠ 0 := by
    rw [C.mat.bform_symm]
    change Vec3.dot w t0 ≠ 0
    rw [Vec3.dot_comm]
    exact dot_pickNonPerpBasis_ne_zero ht0Ne
  have hBetaEq : beta = -(2 * (C.mat.bform P₀.coords w) ^ 2) := by
    have hLin : ∀ a b : K, C.mat.bform P₀.coords (Vec3.sub (Vec3.scale a P₀.coords) (Vec3.scale b w)) =
        a * C.mat.qform P₀.coords - b * C.mat.bform P₀.coords w := by
      intro a b
      unfold Sym3.qform Sym3.bform Vec3.dot Vec3.sub Vec3.scale Sym3.mulVec
      ring1
    change C.mat.bform P₀.coords (otherPointRaw C.mat P₀.coords w) = _
    unfold otherPointRaw
    rw [hLin, hOn]
    ring1
  have hBetaNe : beta ≠ 0 := by
    rw [hBetaEq]
    exact ExplicitField.neg_ne_zero_of_ne_zero
      (ExplicitField.mul_ne_zero hTwo (ExplicitField.square_nonzero_of_nonzero hPw))
  have hAlphaNe : alpha ≠ 0 :=
    ExplicitField.div_ne_zero
      (ExplicitField.neg_ne_zero_of_ne_zero
        (ExplicitField.mul_ne_zero C.det_ne_zero (ExplicitField.square_nonzero_of_nonzero hBetaNe)))
      hTwo
  have hQ2 : C.mat.qform q2 = 0 := otherPointRaw_qform C.mat w hOn
  have hP1Q : C.mat.qform p1 = -(C.mat.det * beta ^ 2) := by
    have hComp := Sym3.qform_adj_cross C.mat.adj t0 (C.mat.mulVec q2)
    rw [Sym3.adj_adj] at hComp
    have hScaleQ : (Sym3.scale C.mat.det C.mat).qform p1 = C.mat.det * C.mat.qform p1 := by
      unfold Sym3.scale Sym3.qform Sym3.bform Vec3.dot Sym3.mulVec; ring1
    rw [hScaleQ, Sym3.qform_adj_mulVec, Sym3.qform_adj_mulVec, hOn, hQ2] at hComp
    have hBAdj : C.mat.adj.bform t0 (C.mat.mulVec q2) = C.mat.det * beta := by
      unfold Sym3.bform
      rw [Sym3.adj_mulVec_mulVec, dot_scale_right, Vec3.dot_comm]
      exact congrArg (C.mat.det * ·) (C.mat.bform_symm q2 P₀.coords)
    rw [hBAdj] at hComp
    apply ExplicitField.eq_of_mul_eq_mul_left C.det_ne_zero
    calc C.mat.det * C.mat.qform p1 =
          C.mat.det * 0 * (C.mat.det * 0) - (C.mat.det * beta) ^ 2 := hComp
      _ = C.mat.det * -(C.mat.det * beta ^ 2) := by ring1
  { p0 := P₀.coords
    p1 := p1
    p2 := p2
    alpha := alpha
    alpha_ne_zero := hAlphaNe
    congruence_eq := by
      unfold Sym3.congruence Mat3.ofCols Sym3.scale stdConicJ
      refine Sym3.ext ?_ ?_ ?_ ?_ ?_ ?_
      · dsimp only; rw [mul_zero]; exact hOn
      · dsimp only; rw [mul_zero]
        change C.mat.bform P₀.coords p1 = 0
        rw [C.mat.bform_symm]
        change Vec3.dot p1 t0 = 0
        rw [Vec3.dot_comm]
        exact dot_left_cross t0 (C.mat.mulVec q2)
      · dsimp only
        change C.mat.bform P₀.coords (Vec3.scale (C.mat.det * beta / 2) q2) = alpha * -1
        rw [Sym3.bform_scale_right]
        change C.mat.det * beta / 2 * beta = -(C.mat.det * beta ^ 2) / 2 * -1
        rw [ExplicitField.div_eq_mul_inv, ExplicitField.div_eq_mul_inv]
        ring1
      · dsimp only
        change C.mat.qform p1 = -(C.mat.det * beta ^ 2) / 2 * 2
        rw [hP1Q, ExplicitField.div_mul_cancel _ hTwo]
      · dsimp only; rw [mul_zero]
        change C.mat.bform p1 (Vec3.scale (C.mat.det * beta / 2) q2) = 0
        rw [Sym3.bform_scale_right]
        have h0 : C.mat.bform p1 q2 = 0 := by
          change Vec3.dot p1 (C.mat.mulVec q2) = 0
          rw [Vec3.dot_comm]
          exact dot_right_cross t0 (C.mat.mulVec q2)
        rw [h0, mul_zero]
      · dsimp only; rw [mul_zero]
        change C.mat.qform (Vec3.scale (C.mat.det * beta / 2) q2) = 0
        rw [Sym3.qform_scale, hQ2, mul_zero] }

end ConicParam

end

end Purelib.Geometry.Projective.Plane
