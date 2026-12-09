module

public import Purelib.Geometry.Poncelet.Pencil.Cocycle
import Purelib.Algebra.Group.Negation
import Purelib.Curves.Elliptic.Associativity
import Purelib.Data.List.Reverse
import Purelib.Tactic.Ring

/-!
# Poncelet's General Pencil Theorem and Poncelet Commutativity

Formalizes variable mixed `m`-gons inscribed in a smooth conic `C` (matrix `A`) whose `i`-th side
is tangent to an oriented smooth conic `D_{λ_i} = λ_i A + B` in a smooth pencil `(C, D)`.
Defines the intrinsic double cover `PencilState C D` (`P ∈ C`, `η² = -det(B) · Pᵀ B P`), the
coordinate-free difference map `pencilDiff : PencilState C D → PencilState C D → Point E_pencil`,
proves the exact cocycle identity `pencilDiff s₁ s₂ + pencilDiff s₂ s₃ = pencilDiff s₁ s₃` via
explicit 2-point and 3-point canonical conic frames, proves that every oriented pencil conic step
`pencilStep P_λ` acts as translation by `P_λ` on `E_pencil(C, D)`, and deduces **Poncelet
Commutativity** (`T_{P₂} ∘ T_{P₁} ≃ T_{P₁} ∘ T_{P₂}`) and **Poncelet's General Pencil Closure
Theorem** (`pencilWalk steps s ≃ s ↔ ∑ P_{λ_i} = 𝒪`).
-/


namespace Purelib.Geometry.Poncelet

open Purelib.Algebra.Field (ExplicitField)
open Purelib.Curves.Elliptic (WeierstrassCurve Point cubicDisc)
open Purelib.Data.List.Reverse (reverse_cons)
open Purelib.Geometry.Projective.Plane
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vec3

open Purelib.Algebra.Group in
attribute [local instance high] Negation.subNegZeroMonoid

attribute [local instance high] SubNegMonoid.toNeg

public section

variable {K : Type*} [ExplicitField K]


/-! ## Orientation-exact tangent step `pencilStep`, Commutativity, and General Pencil Closure -/

/-- Orientation-exact tangent line from a point `P` to a smooth conic `D` with signed root `s`
(`s² = tangentDisc D P`): produces an explicit line `ℓ` through `P` tangent to `D` satisfying
`P × (D.mat.adj ℓ) = s • ℓ` with zero sign ambiguity across all branches (including `s = 0`). -/
@[expose] def orientedTangentLine [DecidableEq K] (D : SmoothConic K)
    (P : P2Point K) (s : K) (_hs : s ^ 2 = PonceletFlag.tangentDisc D P) : P2Line K :=
  let basis := PonceletFlag.perpBasis P
  let L1 := basis.1
  let L2 := basis.2.1
  let c := basis.2.2
  let q11 := D.mat.adj.qform L1
  let q12 := D.mat.adj.bform L1 L2
  let q22 := D.mat.adj.qform L2
  have hCross := PonceletFlag.perpBasis_cross P
  have hCrossNe : Vec3.cross L1 L2 ≠ Vec3.zero := by
    rw [hCross.1]; exact scale_ne_zero hCross.2 P.nonzero
  if hq11 : q11 ≠ 0 then
    let ℓv := Vec3.add (Vec3.scale (c * s - q12) L1) (Vec3.scale q11 L2)
    ⟨ℓv, by
      intro h0
      have hC : Vec3.cross L1 ℓv = Vec3.scale q11 (Vec3.cross L1 L2) := by
        unfold ℓv Vec3.cross Vec3.add Vec3.scale; exact Vec3.ext (by ring1) (by ring1) (by ring1)
      rw [h0] at hC
      have hZ : Vec3.cross L1 Vec3.zero = Vec3.zero := by
        unfold Vec3.cross Vec3.zero; exact Vec3.ext (by ring1) (by ring1) (by ring1)
      rw [hZ] at hC
      exact scale_ne_zero hq11 hCrossNe hC.symm⟩
  else if hq22 : q22 ≠ 0 then
    let ℓv := Vec3.add (Vec3.scale q22 L1) (Vec3.scale (-(q12 + c * s)) L2)
    ⟨ℓv, by
      intro h0
      have hC : Vec3.cross ℓv L2 = Vec3.scale q22 (Vec3.cross L1 L2) := by
        unfold ℓv Vec3.cross Vec3.add Vec3.scale; exact Vec3.ext (by ring1) (by ring1) (by ring1)
      rw [h0] at hC
      have hZ : Vec3.cross Vec3.zero L2 = Vec3.zero := by
        unfold Vec3.cross Vec3.zero; exact Vec3.ext (by ring1) (by ring1) (by ring1)
      rw [hZ] at hC
      exact scale_ne_zero hq22 hCrossNe hC.symm⟩
  else if hq12 : q12 + c * s = 0 then
    ⟨L1, fun h0 => hCrossNe (by
      rw [h0]; unfold Vec3.cross Vec3.zero; exact Vec3.ext (by ring1) (by ring1) (by ring1))⟩
  else
    ⟨L2, fun h0 => hCrossNe (by
      rw [h0]; unfold Vec3.cross Vec3.zero; exact Vec3.ext (by ring1) (by ring1) (by ring1))⟩

/-- `orientedTangentLine` passes through `P`, is tangent to `D`, and satisfies the exact signed
eigen-cross law `P × (D.mat.adj ℓ) = s • ℓ`. -/
theorem orientedTangentLine_props [DecidableEq K] (D : SmoothConic K)
    (P : P2Point K) (s : K) (hs : s ^ 2 = PonceletFlag.tangentDisc D P) :
    let ℓ := orientedTangentLine D P s hs
    Incident P ℓ ∧ D.isTangent ℓ ∧
      Vec3.cross P.coords (D.mat.adj.mulVec ℓ.coords) = Vec3.scale s ℓ.coords := by
  intro ℓ
  set basis := PonceletFlag.perpBasis P
  set L1 := basis.1
  set L2 := basis.2.1
  set c := basis.2.2
  set q11 := D.mat.adj.qform L1
  set q12 := D.mat.adj.bform L1 L2
  set q22 := D.mat.adj.qform L2
  have hCross := PonceletFlag.perpBasis_cross P
  have hDisc : q12 ^ 2 - q11 * q22 = (c * s) ^ 2 := by
    have hComp := Sym3.qform_adj_cross D.mat.adj L1 L2
    rw [Sym3.adj_adj, hCross.1] at hComp
    have hSc : (Sym3.scale D.mat.det D.mat).qform (Vec3.scale c P.coords) =
        D.mat.det * c ^ 2 * D.mat.qform P.coords := by
      unfold Sym3.scale Sym3.qform Sym3.bform Vec3.dot Vec3.scale Sym3.mulVec; ring1
    rw [hSc] at hComp
    unfold PonceletFlag.tangentDisc at hs
    calc q12 ^ 2 - q11 * q22 = -(q11 * q22 - q12 ^ 2) := by ring1
      _ = -(D.mat.det * c ^ 2 * D.mat.qform P.coords) := by rw [← hComp]
      _ = c ^ 2 * -(D.mat.det * D.mat.qform P.coords) := by ring1
      _ = c ^ 2 * s ^ 2 := by rw [← hs]
      _ = (c * s) ^ 2 := by ring1
  have hCrossComb : ∀ (α β : K),
      Vec3.scale c (Vec3.cross P.coords
        (D.mat.adj.mulVec (Vec3.add (Vec3.scale α L1) (Vec3.scale β L2)))) =
      Vec3.add (Vec3.scale (-(α * q12 + β * q22)) L1)
        (Vec3.scale (α * q11 + β * q12) L2) := by
    intro α β
    rw [← cross_scale_left, ← hCross.1]
    have hBac : ∀ v : Vec3 K, Vec3.cross (Vec3.cross L1 L2) v =
        Vec3.add (Vec3.scale (-(Vec3.dot L2 v)) L1) (Vec3.scale (Vec3.dot L1 v) L2) := by
      intro v; unfold Vec3.cross Vec3.add Vec3.scale Vec3.dot
      exact Vec3.ext (by ring1) (by ring1) (by ring1)
    rw [hBac]
    have hD1 : Vec3.dot L1 (D.mat.adj.mulVec (Vec3.add (Vec3.scale α L1) (Vec3.scale β L2))) =
        α * q11 + β * q12 := by
      unfold q11 q12 Sym3.qform Sym3.bform Sym3.mulVec Vec3.dot Vec3.add Vec3.scale; ring1
    have hD2 : Vec3.dot L2 (D.mat.adj.mulVec (Vec3.add (Vec3.scale α L1) (Vec3.scale β L2))) =
        α * q12 + β * q22 := by
      unfold q12 q22 Sym3.qform Sym3.bform Sym3.mulVec Vec3.dot Vec3.add Vec3.scale; ring1
    rw [hD1, hD2]
  have hCancelC : ∀ (u v : Vec3 K), Vec3.scale c u = Vec3.scale c v → u = v := by
    intro u v hEq
    have h := congrArg (Vec3.scale c⁻¹) hEq
    rw [Vec3.scale_scale, Vec3.scale_scale, mul_comm c⁻¹ c,
      ExplicitField.mul_inv_cancel _ hCross.2, scale_one, scale_one] at h
    exact h
  dsimp only [ℓ]; unfold orientedTangentLine
  by_cases hq11 : q11 ≠ 0
  · rw [dite_eq_left hq11]
    refine ⟨?_, ?_, ?_⟩
    · unfold Incident; dsimp only
      have hD : Vec3.dot P.coords (Vec3.add (Vec3.scale (c * s - q12) L1) (Vec3.scale q11 L2)) =
          (c * s - q12) * Vec3.dot P.coords L1 + q11 * Vec3.dot P.coords L2 := by
        unfold Vec3.dot Vec3.add Vec3.scale; ring1
      rw [hD, PonceletFlag.perpBasis_dot1 P, PonceletFlag.perpBasis_dot2 P]; ring1
    · change D.mat.adj.qform (Vec3.add (Vec3.scale (c * s - q12) L1) (Vec3.scale q11 L2)) = 0
      rw [Sym3.qform_linear_comb]
      change (c * s - q12) ^ 2 * q11 + 2 * (c * s - q12) * q11 * q12 + q11 ^ 2 * q22 = 0
      calc (c * s - q12) ^ 2 * q11 + 2 * (c * s - q12) * q11 * q12 + q11 ^ 2 * q22
          = q11 * ((c * s) ^ 2 - (q12 ^ 2 - q11 * q22)) := by ring1
        _ = q11 * ((c * s) ^ 2 - (c * s) ^ 2) := by rw [hDisc]
        _ = 0 := by ring1
    · apply hCancelC; dsimp only; rw [hCrossComb]
      have h1 : -((c * s - q12) * q12 + q11 * q22) = c * (s * (c * s - q12)) := by
        calc -((c * s - q12) * q12 + q11 * q22) = (q12 ^ 2 - q11 * q22) - c * s * q12 := by ring1
          _ = (c * s) ^ 2 - c * s * q12 := by rw [hDisc]
          _ = c * (s * (c * s - q12)) := by ring1
      have h2 : (c * s - q12) * q11 + q11 * q12 = c * (s * q11) := by ring1
      rw [h1, h2]; unfold Vec3.scale Vec3.add; exact Vec3.ext (by ring1) (by ring1) (by ring1)
  · rw [dite_eq_right hq11]
    have hq11Z : q11 = 0 := by by_cases h : q11 = 0; exact h; exact False.elim (hq11 h)
    by_cases hq22 : q22 ≠ 0
    · rw [dite_eq_left hq22]
      refine ⟨?_, ?_, ?_⟩
      · unfold Incident; dsimp only
        have hD : Vec3.dot P.coords (Vec3.add (Vec3.scale q22 L1) (Vec3.scale (-(q12 + c * s)) L2)) =
            q22 * Vec3.dot P.coords L1 + -(q12 + c * s) * Vec3.dot P.coords L2 := by
          unfold Vec3.dot Vec3.add Vec3.scale; ring1
        rw [hD, PonceletFlag.perpBasis_dot1 P, PonceletFlag.perpBasis_dot2 P]; ring1
      · change D.mat.adj.qform (Vec3.add (Vec3.scale q22 L1) (Vec3.scale (-(q12 + c * s)) L2)) = 0
        rw [Sym3.qform_linear_comb]
        change q22 ^ 2 * q11 + 2 * q22 * -(q12 + c * s) * q12 + (-(q12 + c * s)) ^ 2 * q22 = 0
        calc q22 ^ 2 * q11 + 2 * q22 * -(q12 + c * s) * q12 + (-(q12 + c * s)) ^ 2 * q22
            = q22 * ((c * s) ^ 2 - (q12 ^ 2 - q11 * q22)) := by ring1
          _ = q22 * ((c * s) ^ 2 - (c * s) ^ 2) := by rw [hDisc]
          _ = 0 := by ring1
      · apply hCancelC; dsimp only; rw [hCrossComb]
        have h1 : -(q22 * q12 + -(q12 + c * s) * q22) = c * (s * q22) := by ring1
        have h2 : q22 * q11 + -(q12 + c * s) * q12 = c * (s * -(q12 + c * s)) := by
          calc q22 * q11 + -(q12 + c * s) * q12 = -(q12 ^ 2 - q11 * q22) - c * s * q12 := by ring1
            _ = -(c * s) ^ 2 - c * s * q12 := by rw [hDisc]
            _ = c * (s * -(q12 + c * s)) := by ring1
        rw [h1, h2]; unfold Vec3.scale Vec3.add; exact Vec3.ext (by ring1) (by ring1) (by ring1)
    · rw [dite_eq_right hq22]
      have hq22Z : q22 = 0 := by by_cases h : q22 = 0; exact h; exact False.elim (hq22 h)
      by_cases hq12 : q12 + c * s = 0
      · rw [dite_eq_left hq12]
        refine ⟨PonceletFlag.perpBasis_dot1 P, hq11Z, ?_⟩
        apply hCancelC; dsimp only
        have hL1Comb : L1 = Vec3.add (Vec3.scale 1 L1) (Vec3.scale 0 L2) := by
          unfold Vec3.add Vec3.scale; exact Vec3.ext (by ring1) (by ring1) (by ring1)
        change Vec3.scale c (Vec3.cross P.coords (D.mat.adj.mulVec L1)) = Vec3.scale c (Vec3.scale s L1)
        conv_lhs => rw [hL1Comb]
        rw [hCrossComb]
        have h1 : -(1 * q12 + 0 * q22) = c * s := by
          calc -(1 * q12 + 0 * q22) = c * s - (q12 + c * s) := by ring1
            _ = c * s - 0 := by rw [hq12]
            _ = c * s := by ring1
        have h2 : 1 * q11 + 0 * q12 = 0 := by rw [hq11Z]; ring1
        rw [h1, h2]; unfold Vec3.scale Vec3.add; exact Vec3.ext (by ring1) (by ring1) (by ring1)
      · rw [dite_eq_right hq12]
        have hq12Eq : q12 = c * s := by
          have hFac : (q12 - c * s) * (q12 + c * s) = 0 := by
            calc (q12 - c * s) * (q12 + c * s) = (q12 ^ 2 - q11 * q22) - (c * s) ^ 2 + q11 * q22 := by ring1
              _ = (c * s) ^ 2 - (c * s) ^ 2 + 0 * 0 := by rw [hDisc, hq11Z, hq22Z]
              _ = 0 := by ring1
          have hSub := ExplicitField.eq_zero_of_mul_eq_zero_right hq12 hFac
          calc q12 = (q12 - c * s) + c * s := by ring1
            _ = 0 + c * s := by rw [hSub]
            _ = c * s := by ring1
        refine ⟨PonceletFlag.perpBasis_dot2 P, hq22Z, ?_⟩
        apply hCancelC; dsimp only
        have hL2Comb : L2 = Vec3.add (Vec3.scale 0 L1) (Vec3.scale 1 L2) := by
          unfold Vec3.add Vec3.scale; exact Vec3.ext (by ring1) (by ring1) (by ring1)
        change Vec3.scale c (Vec3.cross P.coords (D.mat.adj.mulVec L2)) = Vec3.scale c (Vec3.scale s L2)
        conv_lhs => rw [hL2Comb]
        rw [hCrossComb]
        have h1 : -(0 * q12 + 1 * q22) = 0 := by rw [hq22Z]; ring1
        have h2 : 0 * q11 + 1 * q12 = c * s := by rw [hq12Eq]; ring1
        rw [h1, h2]; unfold Vec3.scale Vec3.add; exact Vec3.ext (by ring1) (by ring1) (by ring1)

/-- Tangent-discriminant scaling for an oriented pencil conic `op`:
`tangentDisc op.conic P = (op.ratio)² * tangentDisc D P` for any `P ∈ C`. -/
private theorem orientedConic_tangentDisc {C D : SmoothConic K} {hSm : PencilSmooth C D}
    (op : OrientedPencilConic C D hSm) {P : P2Point K} (hOn : C.contains P) :
    PonceletFlag.tangentDisc op.conic P = op.ratio ^ 2 * PonceletFlag.tangentDisc D P := by
  unfold PonceletFlag.tangentDisc OrientedPencilConic.conic
  dsimp only
  rw [op.det_eq]
  have hQ : (Sym3.pencil op.lam C.mat D.mat).qform P.coords = D.mat.qform P.coords := by
    have hLin : (Sym3.pencil op.lam C.mat D.mat).qform P.coords =
        op.lam * C.mat.qform P.coords + D.mat.qform P.coords := by
      unfold Sym3.pencil Sym3.qform Sym3.bform Sym3.mulVec Vec3.dot; ring1
    rw [hLin, hOn]; ring1
  rw [hQ]; ring1

/-- One Poncelet pencil step `T_{P_λ} : PencilState C D → PencilState C D` associated to an
oriented smooth conic `op` in the smooth pencil `(C, D)`: draws the oriented tangent line `ℓ` from
`s.point` to `op.conic`, takes the second intersection `P'` of `ℓ` with `C`, and extracts the
negated outgoing orientation `η'` on `D`. -/
@[expose] def pencilStep [DecidableEq K] (hTwo : (2 : K) ≠ 0)
    {C D : SmoothConic K} {hSm : PencilSmooth C D}
    (op : OrientedPencilConic C D hSm) (s : PencilState C D) : PencilState C D :=
  have hSq1 : (op.ratio * s.eta) ^ 2 = PonceletFlag.tangentDisc op.conic s.point := by
    rw [orientedConic_tangentDisc op s.onOuter, ← s.eta_sq]; ring1
  let ℓ := orientedTangentLine op.conic s.point (op.ratio * s.eta) hSq1
  have hProps := orientedTangentLine_props op.conic s.point (op.ratio * s.eta) hSq1
  let P' := otherPoint hTwo C s.point ℓ s.onOuter hProps.1
  have hP'On := otherPoint_contains hTwo C s.point ℓ s.onOuter hProps.1
  have hP'Inc := otherPoint_incident hTwo C s.point ℓ s.onOuter hProps.1
  let μ' := vecRatio (Vec3.cross P'.coords (op.conic.mat.adj.mulVec ℓ.coords)) ℓ.coords
  { point := P'
    eta := -μ' / op.ratio
    onOuter := hP'On
    eta_sq := by
      have hCr := (cross_adj_mulVec_prop op.conic.mat P'.coords ℓ.coords P'.nonzero ℓ.nonzero
        hP'Inc hProps.2.1).2
      have hTd := orientedConic_tangentDisc op hP'On
      unfold PonceletFlag.tangentDisc at hTd
      have hR2 : op.ratio ^ 2 ≠ 0 := ExplicitField.square_nonzero_of_nonzero op.ratio_ne_zero
      apply ExplicitField.eq_of_mul_eq_mul_right hR2
      calc (-μ' / op.ratio) ^ 2 * op.ratio ^ 2 = (-μ' / op.ratio * op.ratio) ^ 2 := by ring1
        _ = (-μ') ^ 2 := by rw [ExplicitField.div_mul_cancel _ op.ratio_ne_zero]
        _ = μ' ^ 2 := by ring1
        _ = -(op.conic.mat.det * op.conic.mat.qform P'.coords) := hCr
        _ = op.ratio ^ 2 * PonceletFlag.tangentDisc D P' := hTd
        _ = PonceletFlag.tangentDisc D P' * op.ratio ^ 2 := by ring1 }

/-- Smoothness forbids `B P ∝ A P` at any `P ∈ C ∩ D`: otherwise `C` and `D` are tangent at `P`
and the pencil cubic has a double root (`cubicDisc = 0`). -/
private theorem not_collinear_mulVec_of_pencilSmooth [DecidableEq K] (hTwo : (2 : K) ≠ 0)
    {C D : SmoothConic K} (hSm : PencilSmooth C D) {P : P2Point K}
    (hOnC : C.contains P) (_hOnD : D.contains P)
    (hCol : ∃ k : K, D.mat.mulVec P.coords = Vec3.scale k (C.mat.mulVec P.coords)) : False := by
  rcases exists_distinct_point_on_conic hTwo C P hOnC with ⟨P₂, hP₂On, hNe⟩
  rcases frame2_exists hTwo C hOnC hP₂On hNe with ⟨M, β, _, hMDet, hβ, _, hCong, hM0, _⟩
  set B' := Sym3.scale β⁻¹ (Sym3.congruence M D.mat)
  rcases canon_frame_pencilA_eq C D M β hMDet hβ hCong with ⟨hB'Det, ha1, ha2, ha3⟩
  rcases hCol with ⟨k, hk⟩
  have hB'Col : B'.mulVec ⟨1, 0, 0⟩ = Vec3.scale k ⟨0, 0, 1⟩ := by
    have h1 := Sym3.congruence_mulVec M D.mat ⟨1, 0, 0⟩
    rw [hM0, hk, Mat3.mulVec_scale] at h1
    have h2 := Sym3.congruence_mulVec M C.mat ⟨1, 0, 0⟩
    rw [hM0, hCong] at h2
    have hStd : (Sym3.scale β (stdJPos K)).mulVec ⟨1, 0, 0⟩ = Vec3.scale β ⟨0, 0, 1⟩ := by
      unfold Sym3.scale stdJPos Sym3.mulVec Vec3.scale; exact Vec3.ext (by ring1) (by ring1) (by ring1)
    rw [hStd] at h2
    have hSc : B'.mulVec ⟨1, 0, 0⟩ = Vec3.scale β⁻¹ ((Sym3.congruence M D.mat).mulVec ⟨1, 0, 0⟩) := by
      dsimp only [B']; unfold Sym3.scale Sym3.mulVec Vec3.scale
      exact Vec3.ext (by ring1) (by ring1) (by ring1)
    rw [hSc, h1, ← h2, Vec3.scale_scale, Vec3.scale_scale]
    have hβInv : β⁻¹ * β = 1 := by rw [mul_comm]; exact ExplicitField.mul_inv_cancel _ hβ
    congr 1; calc β⁻¹ * k * β = k * (β⁻¹ * β) := by ring1
      _ = k * 1 := by rw [hβInv]
      _ = k := by ring1
  have hb00 : B'.a00 = 0 := by
    have ht := congrArg Vec3.t hB'Col; unfold Sym3.mulVec Vec3.scale at ht; dsimp only at ht
    calc B'.a00 = B'.a00 * 1 + B'.a01 * 0 + B'.a02 * 0 := by ring1
      _ = k * 0 := ht
      _ = 0 := by ring1
  have hb01 : B'.a01 = 0 := by
    have hr := congrArg Vec3.r hB'Col; unfold Sym3.mulVec Vec3.scale at hr; dsimp only at hr
    calc B'.a01 = B'.a01 * 1 + B'.a11 * 0 + B'.a12 * 0 := by ring1
      _ = k * 0 := hr
      _ = 0 := by ring1
  have hB'Eq : B' = ⟨⟨0, B'.a11, B'.a22⟩, ⟨0, B'.a02, B'.a12⟩⟩ :=
    Sym3.ext hb00 hb01 rfl rfl rfl rfl
  apply hSm
  rw [← ha1, ← ha2, ← ha3]
  change cubicDisc (pencilDelta2 (stdJPos K) B' / B'.det)
    (pencilDelta1 (stdJPos K) B' / B'.det * (pencilDelta3 (stdJPos K) B' / B'.det))
    ((pencilDelta3 (stdJPos K) B' / B'.det) ^ 2) = 0
  rw [hB'Eq]
  exact canon_disc_zero_of_b00_b01_zero B'.a02 B'.a11 B'.a12 B'.a22 (by rw [← hB'Eq]; exact hB'Det)

/-- **Fundamental Translation Law for General Pencil Steps**:
every oriented pencil conic `op` acts as exact translation by `op.toPoint` on `pencilCurve C D hSm`:
`pencilDiff hTwo C D hSm s (pencilStep hTwo op s) = op.toPoint`. -/
theorem pencilDiff_pencilStep [DecidableEq K] (hTwo : (2 : K) ≠ 0)
    {C D : SmoothConic K} {hSm : PencilSmooth C D}
    (op : OrientedPencilConic C D hSm) (s : PencilState C D) :
    pencilDiff hTwo C D hSm s (pencilStep hTwo op s) = op.toPoint := by
  have hSq1 : (op.ratio * s.eta) ^ 2 = PonceletFlag.tangentDisc op.conic s.point := by
    rw [orientedConic_tangentDisc op s.onOuter, ← s.eta_sq]; ring1
  set ℓ := orientedTangentLine op.conic s.point (op.ratio * s.eta) hSq1
  have hProps := orientedTangentLine_props op.conic s.point (op.ratio * s.eta) hSq1
  set s' := pencilStep hTwo op s
  set P₁ := s.point
  set P₂ := s'.point
  set Dlam := op.conic.mat
  set μ₁ := op.ratio * s.eta
  set μ₂ := vecRatio (Vec3.cross P₂.coords (Dlam.adj.mulVec ℓ.coords)) ℓ.coords
  have hCr1 : Vec3.cross P₁.coords (Dlam.adj.mulVec ℓ.coords) = Vec3.scale μ₁ ℓ.coords := hProps.2.2
  have hP₂Inc : Incident P₂ ℓ := otherPoint_incident hTwo C P₁ ℓ s.onOuter hProps.1
  have hCr2 : Vec3.cross P₂.coords (Dlam.adj.mulVec ℓ.coords) = Vec3.scale μ₂ ℓ.coords :=
    (cross_adj_mulVec_prop Dlam P₂.coords ℓ.coords P₂.nonzero ℓ.nonzero hP₂Inc hProps.2.1).1
  have hη₂ : s'.eta = -μ₂ / op.ratio := rfl
  have hμ₂Eq : μ₂ = -(op.ratio * s'.eta) := by
    rw [hη₂]
    calc μ₂ = -(-μ₂ / op.ratio * op.ratio) := by rw [ExplicitField.div_mul_cancel _ op.ratio_ne_zero]; ring1
      _ = -(op.ratio * (-μ₂ / op.ratio)) := by ring1
  -- Case split on whether P₂ ≃ₚ P₁ (tangent to C) or ¬ P₂ ≃ₚ P₁ (secant chord of C):
  by_cases hbPt : P₁.beq P₂ = true
  · -- Tangent case: ℓ is tangent to C at P₁, so ℓ ∝ C.mat P₁!
    have hPt : P₁.Eq P₂ := (P2Point.beq_eq_true_iff _ _).mp hbPt
    have hCTan : C.isTangent ℓ := (otherPoint_fixed_iff hTwo C P₁ ℓ s.onOuter hProps.1).mp hPt.symm
    have hPropC := cross_adj_mulVec_prop C.mat P₁.coords ℓ.coords P₁.nonzero ℓ.nonzero hProps.1 hCTan
    have hRatC0 : vecRatio (Vec3.cross P₁.coords (C.mat.adj.mulVec ℓ.coords)) ℓ.coords = 0 := by
      have h0 : (vecRatio (Vec3.cross P₁.coords (C.mat.adj.mulVec ℓ.coords)) ℓ.coords) ^ 2 = 0 := by
        rw [hPropC.2, s.onOuter]; ring1
      by_cases h : vecRatio (Vec3.cross P₁.coords (C.mat.adj.mulVec ℓ.coords)) ℓ.coords = 0
      · exact h
      · exact False.elim (ExplicitField.square_nonzero_of_nonzero h h0)
    have hCrC0 : Vec3.cross (C.mat.adj.mulVec ℓ.coords) P₁.coords = Vec3.zero := by
      have h1 : Vec3.cross P₁.coords (C.mat.adj.mulVec ℓ.coords) = Vec3.zero := by
        rw [hPropC.1, hRatC0, scale_zero]
      have hAnti : Vec3.cross (C.mat.adj.mulVec ℓ.coords) P₁.coords =
          Vec3.scale (-1) (Vec3.cross P₁.coords (C.mat.adj.mulVec ℓ.coords)) := by
        unfold Vec3.cross Vec3.scale; exact Vec3.ext (by ring1) (by ring1) (by ring1)
      rw [hAnti, h1]; unfold Vec3.scale Vec3.zero; exact Vec3.ext (by ring1) (by ring1) (by ring1)
    rcases exists_scale_of_cross_eq_zero P₁.nonzero hCrC0 with ⟨k0, hk0⟩
    have hℓParAP : ∃ k : K, k ≠ 0 ∧ ℓ.coords = Vec3.scale k (C.mat.mulVec P₁.coords) := by
      have hMul := congrArg C.mat.mulVec hk0
      rw [Sym3.mulVec_adj_mulVec, Sym3.mulVec_scale] at hMul
      have hEq : ℓ.coords = Vec3.scale (C.mat.det⁻¹ * k0) (C.mat.mulVec P₁.coords) := by
        have h := congrArg (Vec3.scale C.mat.det⁻¹) hMul
        rw [Vec3.scale_scale, Vec3.scale_scale, mul_comm C.mat.det⁻¹ C.mat.det,
          ExplicitField.mul_inv_cancel _ C.det_ne_zero, scale_one] at h
        exact h
      have hkNe : C.mat.det⁻¹ * k0 ≠ 0 := by
        intro h0; apply ℓ.nonzero; rw [hEq, h0, scale_zero]
      exact ⟨C.mat.det⁻¹ * k0, hkNe, hEq⟩
    rcases hℓParAP with ⟨k, hk, hℓEq⟩
    -- Prove s.eta ≠ 0 (otherwise P₁ ∈ C ∩ D and D.mat P₁ ∝ C.mat P₁, contradicting PencilSmooth!):
    have hη1Ne : s.eta ≠ 0 := by
      intro h0
      have hOnD : D.contains P₁ := by
        have h := s.eta_sq; rw [h0, PonceletFlag.tangentDisc] at h
        have hMul0 : D.mat.det * D.mat.qform P₁.coords = 0 := by
          calc D.mat.det * D.mat.qform P₁.coords = -(-(D.mat.det * D.mat.qform P₁.coords)) := by ring1
            _ = -(0 ^ 2) := by rw [← h]
            _ = 0 := by ring1
        exact ExplicitField.eq_zero_of_mul_eq_zero_left D.det_ne_zero hMul0
      have hCr1Z : Vec3.cross P₁.coords (Dlam.adj.mulVec ℓ.coords) = Vec3.zero := by
        rw [hCr1]; dsimp only [μ₁]; rw [h0, mul_zero, scale_zero]
      have hCr1Z' : Vec3.cross (Dlam.adj.mulVec ℓ.coords) P₁.coords = Vec3.zero := by
        have hAnti : Vec3.cross (Dlam.adj.mulVec ℓ.coords) P₁.coords =
            Vec3.scale (-1) (Vec3.cross P₁.coords (Dlam.adj.mulVec ℓ.coords)) := by
          unfold Vec3.cross Vec3.scale; exact Vec3.ext (by ring1) (by ring1) (by ring1)
        rw [hAnti, hCr1Z]; unfold Vec3.scale Vec3.zero; exact Vec3.ext (by ring1) (by ring1) (by ring1)
      rcases exists_scale_of_cross_eq_zero P₁.nonzero hCr1Z' with ⟨m0, hm0⟩
      have hMul := congrArg Dlam.mulVec hm0
      rw [Sym3.mulVec_adj_mulVec, Sym3.mulVec_scale] at hMul
      have hDlamP : Dlam.mulVec P₁.coords =
          Vec3.add (Vec3.scale op.lam (C.mat.mulVec P₁.coords)) (D.mat.mulVec P₁.coords) := by
        unfold Dlam OrientedPencilConic.conic Sym3.pencil Sym3.mulVec Vec3.add Vec3.scale
        exact Vec3.ext (by ring1) (by ring1) (by ring1)
      have hm0Ne : m0 ≠ 0 := by
        intro h0m; rw [h0m, scale_zero] at hMul
        exact scale_ne_zero op.conic.det_ne_zero ℓ.nonzero hMul
      have hCol : D.mat.mulVec P₁.coords =
          Vec3.scale (m0⁻¹ * (Dlam.det * k) - op.lam) (C.mat.mulVec P₁.coords) := by
        rw [hℓEq, Vec3.scale_scale] at hMul
        have h1 := congrArg (Vec3.scale m0⁻¹) hMul
        rw [Vec3.scale_scale, Vec3.scale_scale, mul_comm m0⁻¹ m0,
          ExplicitField.mul_inv_cancel _ hm0Ne, scale_one, hDlamP] at h1
        have hSub : ∀ a b : K, ∀ u v : Vec3 K, Vec3.add (Vec3.scale a v) u = Vec3.scale b v →
            u = Vec3.scale (b - a) v := by
          intro a b u v hE
          have ht := congrArg Vec3.t hE; have hr := congrArg Vec3.r hE; have hs := congrArg Vec3.s hE
          unfold Vec3.add Vec3.scale at ht hr hs
          dsimp only at ht hr hs
          unfold Vec3.scale
          exact Vec3.ext
            (by calc u.t = (a * v.t + u.t) - a * v.t := by ring1
                  _ = b * v.t - a * v.t := by rw [ht]
                  _ = (b - a) * v.t := by ring1)
            (by calc u.r = (a * v.r + u.r) - a * v.r := by ring1
                  _ = b * v.r - a * v.r := by rw [hr]
                  _ = (b - a) * v.r := by ring1)
            (by calc u.s = (a * v.s + u.s) - a * v.s := by ring1
                  _ = b * v.s - a * v.s := by rw [hs]
                  _ = (b - a) * v.s := by ring1)
        exact hSub op.lam (m0⁻¹ * (Dlam.det * k)) (D.mat.mulVec P₁.coords) (C.mat.mulVec P₁.coords) h1.symm
      exact not_collinear_mulVec_of_pencilSmooth hTwo hSm s.onOuter hOnD ⟨_, hCol⟩
    -- Prove ¬ s.Eq s' (because P₂ = c P₁ implies μ₂ = c μ₁, hence s'.eta = -c * s.eta ≠ c * s.eta):
    have hNotEq : ¬ s.Eq s' := by
      rintro ⟨c, hc, hPEq, hEEq⟩
      have hCrSc : Vec3.cross P₁.coords (Dlam.adj.mulVec ℓ.coords) = Vec3.scale (c * μ₂) ℓ.coords := by
        rw [hPEq, cross_scale_left, hCr2, Vec3.scale_scale]
      have hμEq : μ₁ = c * μ₂ := eq_of_scale_eq ℓ.nonzero (hCr1.symm.trans hCrSc)
      rw [hμ₂Eq] at hμEq
      have h2 : 2 * (op.ratio * s.eta) = 0 := by
        dsimp only [μ₁] at hμEq
        calc 2 * (op.ratio * s.eta) = op.ratio * s.eta + op.ratio * (c * s'.eta) := by rw [← hEEq]; ring1
          _ = op.ratio * s.eta - c * -(op.ratio * s'.eta) := by ring1
          _ = op.ratio * s.eta - op.ratio * s.eta := by rw [← hμEq]
          _ = 0 := by ring1
      exact ExplicitField.mul_ne_zero hTwo (ExplicitField.mul_ne_zero op.ratio_ne_zero hη1Ne) h2
    -- Now pencilDiff takes the tangent branch! Match tanLam = op.lam and tanRatio = op.ratio!
    have hDqNe : D.mat.qform P₁.coords ≠ 0 := by
      intro h0; have h := s.eta_sq; rw [PonceletFlag.tangentDisc, h0, mul_zero, neg_zero] at h
      exact ExplicitField.square_nonzero_of_nonzero hη1Ne h
    have hLamEq : tanLam C D P₁.coords = op.lam := by
      -- Since Dlam.adj.qform (C.mat P₁) = 0, use the exact identity:
      -- (λ A + B).adj.qform (A P₁) = B.adj.qform (A P₁) - λ * A.det * B.qform P₁ when A.qform P₁ = 0!
      have hDlamTan : Dlam.adj.qform (C.mat.mulVec P₁.coords) = 0 := by
        have h0 := hProps.2.1
        change Dlam.adj.qform ℓ.coords = 0 at h0
        rw [hℓEq, Sym3.qform_scale] at h0
        exact ExplicitField.eq_zero_of_mul_eq_zero_left (ExplicitField.square_nonzero_of_nonzero hk) h0
      have hLinear : Dlam.adj.qform (C.mat.mulVec P₁.coords) =
          D.mat.adj.qform (C.mat.mulVec P₁.coords) -
            op.lam * (C.mat.det * D.mat.qform P₁.coords) := by
        -- Prove via 2-point frame!
        rcases exists_distinct_point_on_conic hTwo C P₁ s.onOuter with ⟨Q₂, hQ₂On, hQNe⟩
        rcases frame2_exists hTwo C s.onOuter hQ₂On hQNe with ⟨M, β, _, hMDet, hβ, _, hCong, hM0, _⟩
        set B' := Sym3.scale β⁻¹ (Sym3.congruence M D.mat)
        have hβInv : β⁻¹ ≠ 0 := ExplicitField.inv_ne_zero hβ
        have hββInv : β * β⁻¹ = 1 := ExplicitField.mul_inv_cancel _ hβ
        have hMTℓ : M.transpose.mulVec (C.mat.mulVec P₁.coords) = Vec3.scale β ⟨0, 0, 1⟩ := by
          have h := Sym3.congruence_mulVec M C.mat ⟨1, 0, 0⟩; rw [hM0, hCong] at h
          have hStd : (Sym3.scale β (stdJPos K)).mulVec ⟨1, 0, 0⟩ = Vec3.scale β ⟨0, 0, 1⟩ := by
            unfold Sym3.scale stdJPos Sym3.mulVec Vec3.scale; exact Vec3.ext (by ring1) (by ring1) (by ring1)
          rw [← h, hStd]
        have hMadjT : M.adj.transpose.mulVec ⟨0, 0, 1⟩ = Vec3.scale (β⁻¹ * M.det) (C.mat.mulVec P₁.coords) := by
          have h1 := congrArg M.adj.transpose.mulVec hMTℓ
          rw [← Mat3.mulVec_mul, Mat3.adj_transpose_mul_transpose, Mat3.mulVec_scale_one, Mat3.mulVec_scale] at h1
          have h2 := congrArg (Vec3.scale β⁻¹) h1
          rw [Vec3.scale_scale, Vec3.scale_scale, mul_comm β⁻¹ β, hββInv, scale_one] at h2
          exact h2.symm
        have hEvalAdj : ∀ S : Sym3 K,
            (Sym3.scale β⁻¹ (Sym3.congruence M S)).adj.qform ⟨0, 0, 1⟩ =
              β⁻¹ ^ 4 * M.det ^ 2 * S.adj.qform (C.mat.mulVec P₁.coords) := by
          intro S
          have hScAdj : (Sym3.scale β⁻¹ (Sym3.congruence M S)).adj =
              Sym3.scale (β⁻¹ ^ 2) (Sym3.congruence M.adj.transpose S.adj) := by
            have h1 : ∀ (k : K) (T : Sym3 K), (Sym3.scale k T).adj = Sym3.scale (k ^ 2) T.adj := by
              intro k T; unfold Sym3.scale Sym3.adj
              exact Sym3.ext (by ring1) (by ring1) (by ring1) (by ring1) (by ring1) (by ring1)
            rw [h1, Sym3.adj_congruence]
          rw [hScAdj]
          have hQ : (Sym3.scale (β⁻¹ ^ 2) (Sym3.congruence M.adj.transpose S.adj)).qform ⟨0, 0, 1⟩ =
              β⁻¹ ^ 2 * (Sym3.congruence M.adj.transpose S.adj).qform ⟨0, 0, 1⟩ := by
            unfold Sym3.scale Sym3.qform Sym3.bform Sym3.mulVec Vec3.dot; ring1
          rw [hQ, Sym3.qform_congruence, hMadjT, Sym3.qform_scale]; ring1
        have hFacNe : β⁻¹ ^ 4 * M.det ^ 2 ≠ 0 :=
          ExplicitField.mul_ne_zero (ExplicitField.pow_ne_zero_of_ne_zero hβInv 4)
            (ExplicitField.square_nonzero_of_nonzero hMDet)
        apply ExplicitField.eq_of_mul_eq_mul_left hFacNe
        rw [← hEvalAdj Dlam]
        have hD'Eq : Sym3.scale β⁻¹ (Sym3.congruence M Dlam) = Sym3.pencil op.lam (stdJPos K) B' := by
          have hCongPen : Sym3.congruence M Dlam =
              Sym3.pencil op.lam (Sym3.congruence M C.mat) (Sym3.congruence M D.mat) := by
            unfold Dlam OrientedPencilConic.conic Sym3.congruence Sym3.pencil Sym3.bform Sym3.mulVec Vec3.dot
            exact Sym3.ext (by ring1) (by ring1) (by ring1) (by ring1) (by ring1) (by ring1)
          rw [hCongPen, hCong]
          dsimp only [B']; unfold Sym3.pencil Sym3.scale
          have hScEntry : ∀ x y : K, β⁻¹ * (op.lam * (β * x) + y) = op.lam * x + β⁻¹ * y := fun x y => by
            calc β⁻¹ * (op.lam * (β * x) + y) = (β * β⁻¹) * op.lam * x + β⁻¹ * y := by ring1
              _ = op.lam * x + β⁻¹ * y := by rw [hββInv]; ring1
          exact Sym3.ext (hScEntry _ _) (hScEntry _ _) (hScEntry _ _)
            (hScEntry _ _) (hScEntry _ _) (hScEntry _ _)
        rw [hD'Eq]
        have hLHS : (Sym3.pencil op.lam (stdJPos K) B').adj.qform ⟨0, 0, 1⟩ =
            B'.adj.qform ⟨0, 0, 1⟩ - 2 * op.lam * B'.a00 := by
          unfold Sym3.pencil stdJPos Sym3.adj Sym3.qform Sym3.bform Sym3.mulVec Vec3.dot; ring1
        have hB'00 : B'.a00 = β⁻¹ * D.mat.qform P₁.coords := by
          have hQ : B'.qform ⟨1, 0, 0⟩ = B'.a00 := by unfold Sym3.qform Sym3.bform Sym3.mulVec Vec3.dot; ring1
          rw [← hQ]; dsimp only [B']
          have hSc : (Sym3.scale β⁻¹ (Sym3.congruence M D.mat)).qform ⟨1, 0, 0⟩ =
              β⁻¹ * (Sym3.congruence M D.mat).qform ⟨1, 0, 0⟩ := by
            unfold Sym3.scale Sym3.qform Sym3.bform Sym3.mulVec Vec3.dot; ring1
          rw [hSc, Sym3.qform_congruence, hM0]
        have hADet : M.det ^ 2 * C.mat.det = 2 * β ^ 3 := by
          have h := Sym3.det_congruence M C.mat; rw [hCong] at h
          have hStd : (Sym3.scale β (stdJPos K)).det = 2 * β ^ 3 := by
            unfold Sym3.scale stdJPos Sym3.det; ring1
          rw [hStd] at h; exact h.symm
        rw [hLHS, hEvalAdj D.mat, hB'00]
        calc β⁻¹ ^ 4 * M.det ^ 2 * D.mat.adj.qform (C.mat.mulVec P₁.coords) -
              2 * op.lam * (β⁻¹ * D.mat.qform P₁.coords)
            = β⁻¹ ^ 4 * M.det ^ 2 * D.mat.adj.qform (C.mat.mulVec P₁.coords) -
              (β * β⁻¹) ^ 3 * (2 * op.lam * (β⁻¹ * D.mat.qform P₁.coords)) := by rw [hββInv]; ring1
          _ = β⁻¹ ^ 4 * M.det ^ 2 * D.mat.adj.qform (C.mat.mulVec P₁.coords) -
              op.lam * β⁻¹ ^ 4 * (2 * β ^ 3) * D.mat.qform P₁.coords := by ring1
          _ = β⁻¹ ^ 4 * M.det ^ 2 * D.mat.adj.qform (C.mat.mulVec P₁.coords) -
              op.lam * β⁻¹ ^ 4 * (M.det ^ 2 * C.mat.det) * D.mat.qform P₁.coords := by rw [← hADet]
          _ = _ := by ring1
      unfold tanLam
      have hDen := ExplicitField.mul_ne_zero C.det_ne_zero hDqNe
      apply ExplicitField.eq_of_mul_eq_mul_right hDen
      rw [ExplicitField.div_mul_cancel _ hDen]
      calc D.mat.adj.qform (C.mat.mulVec P₁.coords)
          = (D.mat.adj.qform (C.mat.mulVec P₁.coords) - op.lam * (C.mat.det * D.mat.qform P₁.coords)) +
              op.lam * (C.mat.det * D.mat.qform P₁.coords) := by ring1
        _ = 0 + op.lam * (C.mat.det * D.mat.qform P₁.coords) := by rw [← hLinear, hDlamTan]
        _ = _ := by ring1
    have hRatEq : tanRatio C D P₁.coords s.eta = op.ratio := by
      unfold tanRatio; rw [hLamEq]
      have hCrAP : Vec3.cross P₁.coords (Dlam.adj.mulVec (C.mat.mulVec P₁.coords)) =
          Vec3.scale μ₁ (C.mat.mulVec P₁.coords) := by
        rw [hℓEq, Sym3.mulVec_scale, cross_scale_right, Vec3.scale_scale] at hCr1
        have h := congrArg (Vec3.scale k⁻¹) hCr1
        rw [Vec3.scale_scale, Vec3.scale_scale, mul_comm k⁻¹ k,
          ExplicitField.mul_inv_cancel _ hk, scale_one] at h
        rw [h]; congr 1
        calc k⁻¹ * (μ₁ * k) = μ₁ * (k * k⁻¹) := by ring1
          _ = μ₁ * 1 := by rw [ExplicitField.mul_inv_cancel _ hk]
          _ = μ₁ := by ring1
      have hAPNe : C.mat.mulVec P₁.coords ≠ Vec3.zero := Sym3.mulVec_ne_zero C.det_ne_zero P₁.nonzero
      change vecRatio (Vec3.cross P₁.coords (Dlam.adj.mulVec (C.mat.mulVec P₁.coords)))
        (C.mat.mulVec P₁.coords) / s.eta = op.ratio
      rw [vecRatio_of_scale hAPNe hCrAP]
      apply ExplicitField.eq_of_mul_eq_mul_right hη1Ne
      rw [ExplicitField.div_mul_cancel _ hη1Ne]
    unfold pencilDiff OrientedPencilConic.toPoint
    rw [dite_eq_right (fun h => hNotEq ((PencilState.beq_eq_true_iff _ _).mp h)),
      dite_eq_left ((P2Point.beq_eq_true_iff _ _).mpr hPt)]
    apply Point.affine_ext
    · rw [hLamEq]; unfold OrientedPencilConic.lam
      rw [mul_comm, ExplicitField.div_mul_cancel _ (pencilA3_ne_zero C D)]
    · rw [hRatEq]; unfold OrientedPencilConic.ratio
      rw [mul_comm, ExplicitField.div_mul_cancel _ (pencilA3_ne_zero C D)]
  · -- Secant chord case: ¬ P₁.Eq P₂!
    have hPt : ¬ P₁.Eq P₂ := fun h => hbPt ((P2Point.beq_eq_true_iff _ _).mpr h)
    have hNotEq : ¬ s.Eq s' := fun ⟨c, hc, hP, _⟩ => hPt ⟨c, hc, hP⟩
    have hCrNe : Vec3.cross P₁.coords P₂.coords ≠ Vec3.zero := fun hZ =>
      hPt ((projEq_iff_cross_eq_zero P₁.nonzero P₂.nonzero).mpr hZ)
    -- Since both P₁ and P₂ lie on ℓ, ℓ = k • (P₁ × P₂) with k ≠ 0:
    rcases projEq_cross_of_dot_zero hCrNe ℓ.nonzero hProps.1 hP₂Inc with ⟨k, hk, hℓEq⟩
    have hCr1' : Vec3.cross P₁.coords (Dlam.adj.mulVec (Vec3.cross P₁.coords P₂.coords)) =
        Vec3.scale μ₁ (Vec3.cross P₁.coords P₂.coords) := by
      rw [hℓEq, Sym3.mulVec_scale, cross_scale_right, Vec3.scale_scale] at hCr1
      have h := congrArg (Vec3.scale k⁻¹) hCr1
      rw [Vec3.scale_scale, Vec3.scale_scale, mul_comm k⁻¹ k,
        ExplicitField.mul_inv_cancel _ hk, scale_one] at h
      rw [h]; congr 1
      calc k⁻¹ * (μ₁ * k) = μ₁ * (k * k⁻¹) := by ring1
        _ = μ₁ * 1 := by rw [ExplicitField.mul_inv_cancel _ hk]
        _ = μ₁ := by ring1
    have hCr2' : Vec3.cross P₂.coords (Dlam.adj.mulVec (Vec3.cross P₁.coords P₂.coords)) =
        Vec3.scale μ₂ (Vec3.cross P₁.coords P₂.coords) := by
      rw [hℓEq, Sym3.mulVec_scale, cross_scale_right, Vec3.scale_scale] at hCr2
      have h := congrArg (Vec3.scale k⁻¹) hCr2
      rw [Vec3.scale_scale, Vec3.scale_scale, mul_comm k⁻¹ k,
        ExplicitField.mul_inv_cancel _ hk, scale_one] at h
      rw [h]; congr 1
      calc k⁻¹ * (μ₂ * k) = μ₂ * (k * k⁻¹) := by ring1
        _ = μ₂ * 1 := by rw [ExplicitField.mul_inv_cancel _ hk]
        _ = μ₂ := by ring1
    -- Vector BAC-CAB equations (1) and (2):
    have hEq1 : Vec3.sub (Vec3.scale (Dlam.bform P₁.coords P₂.coords) (Dlam.mulVec P₁.coords))
        (Vec3.scale (Dlam.qform P₁.coords) (Dlam.mulVec P₂.coords)) =
        Vec3.scale μ₁ (Vec3.cross P₁.coords P₂.coords) := by
      have hBac : Vec3.cross P₁.coords (Vec3.cross (Dlam.mulVec P₁.coords) (Dlam.mulVec P₂.coords)) =
          Vec3.sub (Vec3.scale (Dlam.bform P₁.coords P₂.coords) (Dlam.mulVec P₁.coords))
            (Vec3.scale (Dlam.qform P₁.coords) (Dlam.mulVec P₂.coords)) := by
        unfold Vec3.cross Vec3.sub Vec3.scale Sym3.qform Sym3.bform Sym3.mulVec Vec3.dot
        exact Vec3.ext (by ring1) (by ring1) (by ring1)
      rw [← hBac, Sym3.cross_mulVec]; exact hCr1'
    have hEq2 : Vec3.sub (Vec3.scale (Dlam.qform P₂.coords) (Dlam.mulVec P₁.coords))
        (Vec3.scale (Dlam.bform P₁.coords P₂.coords) (Dlam.mulVec P₂.coords)) =
        Vec3.scale μ₂ (Vec3.cross P₁.coords P₂.coords) := by
      have hBac : Vec3.cross P₂.coords (Vec3.cross (Dlam.mulVec P₁.coords) (Dlam.mulVec P₂.coords)) =
          Vec3.sub (Vec3.scale (Dlam.qform P₂.coords) (Dlam.mulVec P₁.coords))
            (Vec3.scale (Dlam.bform P₁.coords P₂.coords) (Dlam.mulVec P₂.coords)) := by
        unfold Vec3.cross Vec3.sub Vec3.scale Sym3.qform Sym3.bform Sym3.mulVec Vec3.dot
        exact Vec3.ext (by ring1) (by ring1) (by ring1)
      rw [← hBac, Sym3.cross_mulVec]; exact hCr2'
    -- Cross P₂ with Dlam.adj (hEq1) ⇒ -(Dlam.det * Dlam.bform P₁ P₂) = μ₁ * μ₂!
    have hBformProd : -(Dlam.det * Dlam.bform P₁.coords P₂.coords) = μ₁ * μ₂ := by
      have hStep := congrArg (fun v => Vec3.cross P₂.coords (Dlam.adj.mulVec v)) hEq1
      rw [Sym3.mulVec_sub, Sym3.mulVec_scale, Sym3.mulVec_scale, Sym3.adj_mulVec_mulVec,
        Sym3.adj_mulVec_mulVec, Sym3.mulVec_scale, cross_scale_right, hCr2'] at hStep
      have hLHS : Vec3.cross P₂.coords (Vec3.sub (Vec3.scale (Dlam.bform P₁.coords P₂.coords)
          (Vec3.scale Dlam.det P₁.coords)) (Vec3.scale (Dlam.qform P₁.coords) (Vec3.scale Dlam.det P₂.coords))) =
          Vec3.scale (-(Dlam.det * Dlam.bform P₁.coords P₂.coords)) (Vec3.cross P₁.coords P₂.coords) := by
        unfold Vec3.cross Vec3.sub Vec3.scale
        exact Vec3.ext (by ring1) (by ring1) (by ring1)
      have hStep' := hLHS.symm.trans (hStep.trans (Vec3.scale_scale μ₁ μ₂ (Vec3.cross P₁.coords P₂.coords)))
      exact eq_of_scale_eq hCrNe hStep'
    -- Extract chordLam = op.lam:
    have hDlamDet : Dlam.det = D.mat.det * op.ratio ^ 2 := op.det_eq
    have hLamEq : chordLam C D P₁.coords s.eta P₂.coords s'.eta = op.lam := by
      have hBfC := bform_ne_zero_of_ne C s.onOuter s'.onOuter hPt
      have hR2 := ExplicitField.square_nonzero_of_nonzero op.ratio_ne_zero
      have hDetBform : D.mat.det * (op.lam * C.mat.bform P₁.coords P₂.coords +
          D.mat.bform P₁.coords P₂.coords) = s.eta * s'.eta := by
        apply ExplicitField.eq_of_mul_eq_mul_left hR2
        have hLin : Dlam.bform P₁.coords P₂.coords =
            op.lam * C.mat.bform P₁.coords P₂.coords + D.mat.bform P₁.coords P₂.coords := by
          unfold Dlam OrientedPencilConic.conic Sym3.pencil Sym3.bform Sym3.mulVec Vec3.dot; ring1
        calc op.ratio ^ 2 * (D.mat.det * (op.lam * C.mat.bform P₁.coords P₂.coords +
              D.mat.bform P₁.coords P₂.coords))
            = -(-(Dlam.det * Dlam.bform P₁.coords P₂.coords)) := by rw [← hLin, hDlamDet]; ring1
          _ = -(μ₁ * μ₂) := by rw [hBformProd]
          _ = op.ratio ^ 2 * (s.eta * s'.eta) := by dsimp only [μ₁]; rw [hμ₂Eq]; ring1
      unfold chordLam
      apply ExplicitField.eq_of_mul_eq_mul_right hBfC
      rw [ExplicitField.div_mul_cancel _ hBfC]
      apply ExplicitField.eq_of_mul_eq_mul_left D.det_ne_zero
      calc D.mat.det * (s.eta * s'.eta / D.mat.det - D.mat.bform P₁.coords P₂.coords)
          = s.eta * s'.eta / D.mat.det * D.mat.det - D.mat.det * D.mat.bform P₁.coords P₂.coords := by ring1
        _ = s.eta * s'.eta - D.mat.det * D.mat.bform P₁.coords P₂.coords := by
              rw [ExplicitField.div_mul_cancel _ D.det_ne_zero]
        _ = D.mat.det * (op.lam * C.mat.bform P₁.coords P₂.coords + D.mat.bform P₁.coords P₂.coords) -
              D.mat.det * D.mat.bform P₁.coords P₂.coords := by rw [← hDetBform]
        _ = D.mat.det * (op.lam * C.mat.bform P₁.coords P₂.coords) := by ring1
    -- Extract chordRatio = op.ratio:
    have hμ1Sq : Dlam.det * Dlam.qform P₁.coords = -(μ₁ ^ 2) := by
      have h : μ₁ ^ 2 = -(Dlam.det * Dlam.qform P₁.coords) := hSq1
      calc Dlam.det * Dlam.qform P₁.coords = -(-(Dlam.det * Dlam.qform P₁.coords)) := by ring1
        _ = -(μ₁ ^ 2) := by rw [← h]
    have hμ2Sq : Dlam.det * Dlam.qform P₂.coords = -(μ₂ ^ 2) := by
      have h : μ₂ ^ 2 = -(Dlam.det * Dlam.qform P₂.coords) :=
        (cross_adj_mulVec_prop Dlam P₂.coords ℓ.coords P₂.nonzero ℓ.nonzero hP₂Inc hProps.2.1).2
      calc Dlam.det * Dlam.qform P₂.coords = -(-(Dlam.det * Dlam.qform P₂.coords)) := by ring1
        _ = -(μ₂ ^ 2) := by rw [← h]
    have hVecEq : Vec3.add (Vec3.scale (-μ₂) (Dlam.mulVec P₁.coords))
        (Vec3.scale μ₁ (Dlam.mulVec P₂.coords)) =
        Vec3.scale Dlam.det (Vec3.cross P₁.coords P₂.coords) := by
      have hM1 : Vec3.scale μ₁ (Vec3.add (Vec3.scale (-μ₂) (Dlam.mulVec P₁.coords))
          (Vec3.scale μ₁ (Dlam.mulVec P₂.coords))) =
          Vec3.scale μ₁ (Vec3.scale Dlam.det (Vec3.cross P₁.coords P₂.coords)) := by
        have h := congrArg (Vec3.scale Dlam.det) hEq1
        have hLHS : Vec3.scale Dlam.det (Vec3.sub (Vec3.scale (Dlam.bform P₁.coords P₂.coords) (Dlam.mulVec P₁.coords))
            (Vec3.scale (Dlam.qform P₁.coords) (Dlam.mulVec P₂.coords))) =
            Vec3.scale μ₁ (Vec3.add (Vec3.scale (-μ₂) (Dlam.mulVec P₁.coords))
              (Vec3.scale μ₁ (Dlam.mulVec P₂.coords))) := by
          have hbf : Dlam.det * Dlam.bform P₁.coords P₂.coords = -(μ₁ * μ₂) := by rw [← hBformProd]; ring1
          unfold Vec3.scale Vec3.sub Vec3.add
          exact Vec3.ext
            (by calc Dlam.det * (Dlam.bform P₁.coords P₂.coords * (Dlam.mulVec P₁.coords).t -
                    Dlam.qform P₁.coords * (Dlam.mulVec P₂.coords).t)
                  = (Dlam.det * Dlam.bform P₁.coords P₂.coords) * (Dlam.mulVec P₁.coords).t -
                    (Dlam.det * Dlam.qform P₁.coords) * (Dlam.mulVec P₂.coords).t := by ring1
                _ = -(μ₁ * μ₂) * (Dlam.mulVec P₁.coords).t - -(μ₁ ^ 2) * (Dlam.mulVec P₂.coords).t := by
                      rw [hbf, hμ1Sq]
                _ = _ := by ring1)
            (by calc Dlam.det * (Dlam.bform P₁.coords P₂.coords * (Dlam.mulVec P₁.coords).r -
                    Dlam.qform P₁.coords * (Dlam.mulVec P₂.coords).r)
                  = (Dlam.det * Dlam.bform P₁.coords P₂.coords) * (Dlam.mulVec P₁.coords).r -
                    (Dlam.det * Dlam.qform P₁.coords) * (Dlam.mulVec P₂.coords).r := by ring1
                _ = -(μ₁ * μ₂) * (Dlam.mulVec P₁.coords).r - -(μ₁ ^ 2) * (Dlam.mulVec P₂.coords).r := by
                      rw [hbf, hμ1Sq]
                _ = _ := by ring1)
            (by calc Dlam.det * (Dlam.bform P₁.coords P₂.coords * (Dlam.mulVec P₁.coords).s -
                    Dlam.qform P₁.coords * (Dlam.mulVec P₂.coords).s)
                  = (Dlam.det * Dlam.bform P₁.coords P₂.coords) * (Dlam.mulVec P₁.coords).s -
                    (Dlam.det * Dlam.qform P₁.coords) * (Dlam.mulVec P₂.coords).s := by ring1
                _ = -(μ₁ * μ₂) * (Dlam.mulVec P₁.coords).s - -(μ₁ ^ 2) * (Dlam.mulVec P₂.coords).s := by
                      rw [hbf, hμ1Sq]
                _ = _ := by ring1)
        have hRHS : Vec3.scale Dlam.det (Vec3.scale μ₁ (Vec3.cross P₁.coords P₂.coords)) =
            Vec3.scale μ₁ (Vec3.scale Dlam.det (Vec3.cross P₁.coords P₂.coords)) := by
          rw [Vec3.scale_scale, Vec3.scale_scale, mul_comm Dlam.det μ₁]
        exact hLHS.symm.trans (h.trans hRHS)
      have hM2 : Vec3.scale μ₂ (Vec3.add (Vec3.scale (-μ₂) (Dlam.mulVec P₁.coords))
          (Vec3.scale μ₁ (Dlam.mulVec P₂.coords))) =
          Vec3.scale μ₂ (Vec3.scale Dlam.det (Vec3.cross P₁.coords P₂.coords)) := by
        have h := congrArg (Vec3.scale Dlam.det) hEq2
        have hLHS : Vec3.scale Dlam.det (Vec3.sub (Vec3.scale (Dlam.qform P₂.coords) (Dlam.mulVec P₁.coords))
            (Vec3.scale (Dlam.bform P₁.coords P₂.coords) (Dlam.mulVec P₂.coords))) =
            Vec3.scale μ₂ (Vec3.add (Vec3.scale (-μ₂) (Dlam.mulVec P₁.coords))
              (Vec3.scale μ₁ (Dlam.mulVec P₂.coords))) := by
          have hbf : Dlam.det * Dlam.bform P₁.coords P₂.coords = -(μ₁ * μ₂) := by rw [← hBformProd]; ring1
          unfold Vec3.scale Vec3.sub Vec3.add
          exact Vec3.ext
            (by calc Dlam.det * (Dlam.qform P₂.coords * (Dlam.mulVec P₁.coords).t -
                    Dlam.bform P₁.coords P₂.coords * (Dlam.mulVec P₂.coords).t)
                  = (Dlam.det * Dlam.qform P₂.coords) * (Dlam.mulVec P₁.coords).t -
                    (Dlam.det * Dlam.bform P₁.coords P₂.coords) * (Dlam.mulVec P₂.coords).t := by ring1
                _ = -(μ₂ ^ 2) * (Dlam.mulVec P₁.coords).t - -(μ₁ * μ₂) * (Dlam.mulVec P₂.coords).t := by
                      rw [hbf, hμ2Sq]
                _ = _ := by ring1)
            (by calc Dlam.det * (Dlam.qform P₂.coords * (Dlam.mulVec P₁.coords).r -
                    Dlam.bform P₁.coords P₂.coords * (Dlam.mulVec P₂.coords).r)
                  = (Dlam.det * Dlam.qform P₂.coords) * (Dlam.mulVec P₁.coords).r -
                    (Dlam.det * Dlam.bform P₁.coords P₂.coords) * (Dlam.mulVec P₂.coords).r := by ring1
                _ = -(μ₂ ^ 2) * (Dlam.mulVec P₁.coords).r - -(μ₁ * μ₂) * (Dlam.mulVec P₂.coords).r := by
                      rw [hbf, hμ2Sq]
                _ = _ := by ring1)
            (by calc Dlam.det * (Dlam.qform P₂.coords * (Dlam.mulVec P₁.coords).s -
                    Dlam.bform P₁.coords P₂.coords * (Dlam.mulVec P₂.coords).s)
                  = (Dlam.det * Dlam.qform P₂.coords) * (Dlam.mulVec P₁.coords).s -
                    (Dlam.det * Dlam.bform P₁.coords P₂.coords) * (Dlam.mulVec P₂.coords).s := by ring1
                _ = -(μ₂ ^ 2) * (Dlam.mulVec P₁.coords).s - -(μ₁ * μ₂) * (Dlam.mulVec P₂.coords).s := by
                      rw [hbf, hμ2Sq]
                _ = _ := by ring1)
        have hRHS : Vec3.scale Dlam.det (Vec3.scale μ₂ (Vec3.cross P₁.coords P₂.coords)) =
            Vec3.scale μ₂ (Vec3.scale Dlam.det (Vec3.cross P₁.coords P₂.coords)) := by
          rw [Vec3.scale_scale, Vec3.scale_scale, mul_comm Dlam.det μ₂]
        exact hLHS.symm.trans (h.trans hRHS)
      by_cases h1 : μ₁ ≠ 0
      · have h := congrArg (Vec3.scale μ₁⁻¹) hM1
        rw [Vec3.scale_scale, Vec3.scale_scale, mul_comm μ₁⁻¹ μ₁,
          ExplicitField.mul_inv_cancel _ h1, scale_one, scale_one] at h
        exact h
      · have hμ1Z : μ₁ = 0 := by by_cases h : μ₁ = 0; exact h; exact False.elim (h1 h)
        by_cases h2 : μ₂ ≠ 0
        · have h := congrArg (Vec3.scale μ₂⁻¹) hM2
          rw [Vec3.scale_scale, Vec3.scale_scale, mul_comm μ₂⁻¹ μ₂,
            ExplicitField.mul_inv_cancel _ h2, scale_one, scale_one] at h
          exact h
        · exfalso
          have hμ2Z : μ₂ = 0 := by by_cases h : μ₂ = 0; exact h; exact False.elim (h2 h)
          have hOn1 : op.conic.contains P₁ := by
            apply ExplicitField.eq_zero_of_mul_eq_zero_left op.conic.det_ne_zero
            rw [hμ1Sq, hμ1Z]; ring1
          have hOn2 : op.conic.contains P₂ := by
            apply ExplicitField.eq_zero_of_mul_eq_zero_left op.conic.det_ne_zero
            rw [hμ2Sq, hμ2Z]; ring1
          have hBf0 : Dlam.bform P₁.coords P₂.coords = 0 := by
            apply ExplicitField.eq_zero_of_mul_eq_zero_left op.conic.det_ne_zero
            calc Dlam.det * Dlam.bform P₁.coords P₂.coords
                = -(-(Dlam.det * Dlam.bform P₁.coords P₂.coords)) := by ring1
              _ = -(μ₁ * μ₂) := by rw [hBformProd]
              _ = -(0 * 0) := by rw [hμ1Z, hμ2Z]
              _ = 0 := by ring1
          exact bform_ne_zero_of_ne op.conic hOn1 hOn2 hPt hBf0
    have hRhsEq : chordRhs C D P₁.coords s.eta P₂.coords s'.eta =
        Vec3.scale op.ratio (Vec3.cross P₁.coords P₂.coords) := by
      unfold chordRhs; rw [hLamEq]
      have hSc := congrArg (Vec3.scale (D.mat.det * op.ratio)⁻¹) hVecEq
      have hDen := ExplicitField.mul_ne_zero D.det_ne_zero op.ratio_ne_zero
      have hInv := ExplicitField.mul_inv_cancel _ hDen
      have hInvD : D.mat.det⁻¹ * D.mat.det = 1 := by
        rw [mul_comm]; exact ExplicitField.mul_inv_cancel _ D.det_ne_zero
      have hInvR : op.ratio⁻¹ * op.ratio = 1 := by
        rw [mul_comm]; exact ExplicitField.mul_inv_cancel _ op.ratio_ne_zero
      have hLHS : Vec3.scale (D.mat.det * op.ratio)⁻¹
          (Vec3.add (Vec3.scale (-μ₂) (Dlam.mulVec P₁.coords))
            (Vec3.scale μ₁ (Dlam.mulVec P₂.coords))) =
          Vec3.scale D.mat.det⁻¹ (Vec3.add (Vec3.scale s'.eta (Dlam.mulVec P₁.coords))
            (Vec3.scale s.eta (Dlam.mulVec P₂.coords))) := by
        have hCoeff : (D.mat.det * op.ratio)⁻¹ * op.ratio = D.mat.det⁻¹ := by
          apply ExplicitField.eq_of_mul_eq_mul_right D.det_ne_zero
          rw [hInvD]; calc (D.mat.det * op.ratio)⁻¹ * op.ratio * D.mat.det
              = (D.mat.det * op.ratio) * (D.mat.det * op.ratio)⁻¹ := by ring1
            _ = 1 := hInv
        dsimp only [μ₁]; rw [hμ₂Eq]
        unfold Vec3.scale Vec3.add
        exact Vec3.ext
          (by calc (D.mat.det * op.ratio)⁻¹ *
                (-( -(op.ratio * s'.eta)) * (Dlam.mulVec P₁.coords).t +
                  op.ratio * s.eta * (Dlam.mulVec P₂.coords).t)
                = ((D.mat.det * op.ratio)⁻¹ * op.ratio) *
                    (s'.eta * (Dlam.mulVec P₁.coords).t + s.eta * (Dlam.mulVec P₂.coords).t) := by ring1
              _ = _ := by rw [hCoeff])
          (by calc (D.mat.det * op.ratio)⁻¹ *
                (-( -(op.ratio * s'.eta)) * (Dlam.mulVec P₁.coords).r +
                  op.ratio * s.eta * (Dlam.mulVec P₂.coords).r)
                = ((D.mat.det * op.ratio)⁻¹ * op.ratio) *
                    (s'.eta * (Dlam.mulVec P₁.coords).r + s.eta * (Dlam.mulVec P₂.coords).r) := by ring1
              _ = _ := by rw [hCoeff])
          (by calc (D.mat.det * op.ratio)⁻¹ *
                (-( -(op.ratio * s'.eta)) * (Dlam.mulVec P₁.coords).s +
                  op.ratio * s.eta * (Dlam.mulVec P₂.coords).s)
                = ((D.mat.det * op.ratio)⁻¹ * op.ratio) *
                    (s'.eta * (Dlam.mulVec P₁.coords).s + s.eta * (Dlam.mulVec P₂.coords).s) := by ring1
              _ = _ := by rw [hCoeff])
      have hRHS : Vec3.scale (D.mat.det * op.ratio)⁻¹
          (Vec3.scale Dlam.det (Vec3.cross P₁.coords P₂.coords)) =
          Vec3.scale op.ratio (Vec3.cross P₁.coords P₂.coords) := by
        rw [Vec3.scale_scale]
        congr 1; rw [hDlamDet]
        calc (D.mat.det * op.ratio)⁻¹ * (D.mat.det * op.ratio ^ 2)
            = ((D.mat.det * op.ratio) * (D.mat.det * op.ratio)⁻¹) * op.ratio := by ring1
          _ = 1 * op.ratio := by rw [hInv]
          _ = op.ratio := by ring1
      rw [hLHS, hRHS] at hSc; exact hSc
    have hRatEq : chordRatio C D P₁.coords s.eta P₂.coords s'.eta = op.ratio :=
      vecRatio_of_scale hCrNe hRhsEq
    unfold pencilDiff OrientedPencilConic.toPoint
    rw [dite_eq_right (fun h => hNotEq ((PencilState.beq_eq_true_iff _ _).mp h)),
      dite_eq_right (fun h => hPt ((P2Point.beq_eq_true_iff _ _).mp h))]
    apply Point.affine_ext
    · rw [hLamEq]; unfold OrientedPencilConic.lam
      rw [mul_comm, ExplicitField.div_mul_cancel _ (pencilA3_ne_zero C D)]
    · rw [hRatEq]; unfold OrientedPencilConic.ratio
      rw [mul_comm, ExplicitField.div_mul_cancel _ (pencilA3_ne_zero C D)]

/-- `pencilStep` respects projective state equivalence `PencilState.Eq`. -/
theorem pencilStep_congr [DecidableEq K] (hTwo : (2 : K) ≠ 0)
    {C D : SmoothConic K} {hSm : PencilSmooth C D}
    (op : OrientedPencilConic C D hSm) {s₁ s₂ : PencilState C D} (h : s₁.Eq s₂) :
    (pencilStep hTwo op s₁).Eq (pencilStep hTwo op s₂) := by
  apply (pencilDiff_eq_zero_iff hTwo C D hSm _ _).mp
  calc pencilDiff hTwo C D hSm (pencilStep hTwo op s₁) (pencilStep hTwo op s₂)
      = Point.add (pencilDiff hTwo C D hSm (pencilStep hTwo op s₁) s₁)
          (pencilDiff hTwo C D hSm s₁ (pencilStep hTwo op s₂)) :=
            (pencilDiff_add hTwo C D hSm _ s₁ _).symm
    _ = Point.add (pencilDiff hTwo C D hSm s₁ (pencilStep hTwo op s₁)).neg
          (Point.add (pencilDiff hTwo C D hSm s₁ s₂)
            (pencilDiff hTwo C D hSm s₂ (pencilStep hTwo op s₂))) := by
          rw [pencilDiff_antisymm hTwo C D hSm s₁ (pencilStep hTwo op s₁),
            ← pencilDiff_add hTwo C D hSm s₁ s₂ (pencilStep hTwo op s₂)]
    _ = Point.add op.toPoint.neg (Point.add .zero op.toPoint) := by
          rw [pencilDiff_pencilStep, pencilDiff_pencilStep,
            (pencilDiff_eq_zero_iff hTwo C D hSm s₁ s₂).mpr h]
    _ = .zero := by rw [Point.zero_add, Point.add_comm, Point.add_neg_cancel]

/-- **Poncelet Commutativity Theorem**: for any two oriented smooth conics `op₁, op₂` in the
same smooth pencil `(C, D)`, their Poncelet steps commute on `PencilState C D`:
`T_{P₂}(T_{P₁}(s)) ≃ T_{P₁}(T_{P₂}(s))`. -/
theorem pencilStep_comm [DecidableEq K] (hTwo : (2 : K) ≠ 0)
    {C D : SmoothConic K} {hSm : PencilSmooth C D}
    (op₁ op₂ : OrientedPencilConic C D hSm) (s : PencilState C D) :
    (pencilStep hTwo op₂ (pencilStep hTwo op₁ s)).Eq
      (pencilStep hTwo op₁ (pencilStep hTwo op₂ s)) := by
  apply (pencilDiff_eq_zero_iff hTwo C D hSm _ _).mp
  have h12 : pencilDiff hTwo C D hSm s (pencilStep hTwo op₂ (pencilStep hTwo op₁ s)) =
      Point.add op₁.toPoint op₂.toPoint := by
    rw [← pencilDiff_add hTwo C D hSm s (pencilStep hTwo op₁ s),
      pencilDiff_pencilStep, pencilDiff_pencilStep]
  have h21 : pencilDiff hTwo C D hSm s (pencilStep hTwo op₁ (pencilStep hTwo op₂ s)) =
      Point.add op₂.toPoint op₁.toPoint := by
    rw [← pencilDiff_add hTwo C D hSm s (pencilStep hTwo op₂ s),
      pencilDiff_pencilStep, pencilDiff_pencilStep]
  calc pencilDiff hTwo C D hSm (pencilStep hTwo op₂ (pencilStep hTwo op₁ s))
          (pencilStep hTwo op₁ (pencilStep hTwo op₂ s))
      = Point.add (pencilDiff hTwo C D hSm (pencilStep hTwo op₂ (pencilStep hTwo op₁ s)) s)
          (pencilDiff hTwo C D hSm s (pencilStep hTwo op₁ (pencilStep hTwo op₂ s))) :=
            (pencilDiff_add hTwo C D hSm _ s _).symm
    _ = Point.add (Point.add op₁.toPoint op₂.toPoint).neg (Point.add op₂.toPoint op₁.toPoint) := by
          rw [pencilDiff_antisymm hTwo C D hSm, h12, h21]
    _ = .zero := by rw [Point.add_comm op₂.toPoint op₁.toPoint, Point.add_comm, Point.add_neg_cancel]

/-- Reversed-orientation cancellation: `T_{-P}(T_P(s)) ≃ s`. -/
theorem pencilStep_neg_cancel [DecidableEq K] (hTwo : (2 : K) ≠ 0)
    {C D : SmoothConic K} {hSm : PencilSmooth C D}
    (op : OrientedPencilConic C D hSm) (s : PencilState C D) :
    (pencilStep hTwo op.neg (pencilStep hTwo op s)).Eq s := by
  apply (pencilDiff_eq_zero_iff hTwo C D hSm _ _).mp
  have hSum : pencilDiff hTwo C D hSm s (pencilStep hTwo op.neg (pencilStep hTwo op s)) = .zero := by
    rw [← pencilDiff_add hTwo C D hSm s (pencilStep hTwo op s),
      pencilDiff_pencilStep, pencilDiff_pencilStep]
    exact Point.add_neg_cancel op.toPoint
  rw [pencilDiff_antisymm hTwo C D hSm, hSum]; rfl

/-- Variable mixed-conic Poncelet walk along a finite list `steps` of oriented pencil conics:
applies each `pencilStep hTwo op` in order. -/
@[expose] def pencilWalk [DecidableEq K] (hTwo : (2 : K) ≠ 0)
    {C D : SmoothConic K} {hSm : PencilSmooth C D} :
    List (OrientedPencilConic C D hSm) → PencilState C D → PencilState C D
  | [], s => s
  | op :: ops, s => pencilWalk hTwo ops (pencilStep hTwo op s)

/-- Total elliptic-curve translation sum `∑ P_{λ_i}` of a list of oriented pencil conics. -/
@[expose] def pencilStepSum [DecidableEq K]
    {C D : SmoothConic K} {hSm : PencilSmooth C D} :
    List (OrientedPencilConic C D hSm) → Point (pencilCurve C D hSm)
  | [] => .zero
  | op :: ops => Point.add op.toPoint (pencilStepSum ops)

/-- Total elliptic displacement of a mixed Poncelet walk equals `pencilStepSum steps`. -/
theorem pencilDiff_pencilWalk [DecidableEq K] (hTwo : (2 : K) ≠ 0)
    {C D : SmoothConic K} {hSm : PencilSmooth C D} :
    ∀ (steps : List (OrientedPencilConic C D hSm)) (s : PencilState C D),
      pencilDiff hTwo C D hSm s (pencilWalk hTwo steps s) = pencilStepSum steps
  | [], s => (pencilDiff_eq_zero_iff hTwo C D hSm s s).mpr (PencilState.Eq.refl s)
  | op :: ops, s => by
      dsimp only [pencilWalk, pencilStepSum]
      rw [← pencilDiff_add hTwo C D hSm s (pencilStep hTwo op s),
        pencilDiff_pencilStep, pencilDiff_pencilWalk hTwo ops]

/-- **Poncelet's General Pencil Closure Theorem**: a variable mixed `m`-gon inscribed in `C`
whose `i`-th side is tangent to the oriented pencil conic `steps[i]` closes from `s` if and only
if the elliptic-curve sum `∑ P_{λ_i} = 𝒪` on `pencilCurve C D hSm`. -/
theorem poncelet_general_pencil_closure [DecidableEq K] (hTwo : (2 : K) ≠ 0)
    {C D : SmoothConic K} {hSm : PencilSmooth C D}
    (steps : List (OrientedPencilConic C D hSm)) (s : PencilState C D) :
    (pencilWalk hTwo steps s).Eq s ↔ pencilStepSum steps = .zero := by
  constructor
  · intro h
    rw [← pencilDiff_pencilWalk hTwo steps s]
    exact (pencilDiff_eq_zero_iff hTwo C D hSm s _).mpr h.symm
  · intro h
    have h0 : pencilDiff hTwo C D hSm s (pencilWalk hTwo steps s) = .zero := by
      rw [pencilDiff_pencilWalk]; exact h
    exact ((pencilDiff_eq_zero_iff hTwo C D hSm s _).mp h0).symm

/-- **Poncelet's General Pencil Porism**: mixed-conic closure is completely independent of the
starting oriented state `s₁, s₂` on `C`. -/
theorem poncelet_general_pencil_porism [DecidableEq K] (hTwo : (2 : K) ≠ 0)
    {C D : SmoothConic K} {hSm : PencilSmooth C D}
    (steps : List (OrientedPencilConic C D hSm)) (s₁ s₂ : PencilState C D) :
    (pencilWalk hTwo steps s₁).Eq s₁ ↔ (pencilWalk hTwo steps s₂).Eq s₂ :=
  Iff.trans (poncelet_general_pencil_closure hTwo steps s₁)
    (poncelet_general_pencil_closure hTwo steps s₂).symm

/-- `pencilWalk` respects projective state equivalence `PencilState.Eq`. -/
theorem pencilWalk_congr [DecidableEq K] (hTwo : (2 : K) ≠ 0)
    {C D : SmoothConic K} {hSm : PencilSmooth C D} :
    ∀ (steps : List (OrientedPencilConic C D hSm)) {s₁ s₂ : PencilState C D},
      s₁.Eq s₂ → (pencilWalk hTwo steps s₁).Eq (pencilWalk hTwo steps s₂)
  | [], _, _, h => h
  | op :: ops, _, _, h => pencilWalk_congr hTwo ops (pencilStep_congr hTwo op h)

/-- Composition law for mixed Poncelet walks: `pencilWalk (l₁ ++ l₂) s = pencilWalk l₂ (pencilWalk l₁ s)`. -/
theorem pencilWalk_append [DecidableEq K] (hTwo : (2 : K) ≠ 0)
    {C D : SmoothConic K} {hSm : PencilSmooth C D} :
    ∀ (l₁ l₂ : List (OrientedPencilConic C D hSm)) (s : PencilState C D),
      pencilWalk hTwo (l₁ ++ l₂) s = pencilWalk hTwo l₂ (pencilWalk hTwo l₁ s)
  | [], _, _ => rfl
  | op :: ops, l₂, s => pencilWalk_append hTwo ops l₂ (pencilStep hTwo op s)

/-- Additivity of `pencilStepSum` over list concatenation. -/
theorem pencilStepSum_append [DecidableEq K] (hTwo : (2 : K) ≠ 0)
    {C D : SmoothConic K} {hSm : PencilSmooth C D} :
    ∀ (l₁ l₂ : List (OrientedPencilConic C D hSm)),
      pencilStepSum (l₁ ++ l₂) = Point.add (pencilStepSum l₁) (pencilStepSum l₂)
  | [], l₂ => (Point.zero_add _).symm
  | op :: ops, l₂ => by
      dsimp only [List.cons_append, pencilStepSum]
      rw [pencilStepSum_append hTwo ops l₂, Point.add_assoc hTwo]

/-- **Generalized Poncelet Commutativity inside arbitrary walks**: swapping any two adjacent
conics in a mixed Poncelet walk produces a projectively identical terminal state. -/
theorem pencilWalk_swap [DecidableEq K] (hTwo : (2 : K) ≠ 0)
    {C D : SmoothConic K} {hSm : PencilSmooth C D}
    (pre post : List (OrientedPencilConic C D hSm))
    (op₁ op₂ : OrientedPencilConic C D hSm) (s : PencilState C D) :
    (pencilWalk hTwo (pre ++ op₁ :: op₂ :: post) s).Eq
      (pencilWalk hTwo (pre ++ op₂ :: op₁ :: post) s) := by
  rw [pencilWalk_append, pencilWalk_append]
  dsimp only [pencilWalk]
  exact pencilWalk_congr hTwo post (pencilStep_comm hTwo op₁ op₂ (pencilWalk hTwo pre s))

/-- `pencilStepSum` is invariant under list reversal. -/
theorem pencilStepSum_reverse [DecidableEq K] (hTwo : (2 : K) ≠ 0)
    {C D : SmoothConic K} {hSm : PencilSmooth C D} :
    ∀ (steps : List (OrientedPencilConic C D hSm)),
      pencilStepSum steps.reverse = pencilStepSum steps
  | [] => rfl
  | op :: ops => by
      rw [reverse_cons, pencilStepSum_append hTwo ops.reverse [op],
        pencilStepSum_reverse hTwo ops]
      dsimp only [pencilStepSum]
      rw [Point.add_zero, Point.add_comm]

/-- **Order-Reversal Invariance of Mixed Poncelet Walks**: reversing the order of the tangent
pencil conics yields the exact same terminal state `pencilWalk steps.reverse s ≃ pencilWalk steps s`. -/
theorem pencilWalk_reverse [DecidableEq K] (hTwo : (2 : K) ≠ 0)
    {C D : SmoothConic K} {hSm : PencilSmooth C D}
    (steps : List (OrientedPencilConic C D hSm)) (s : PencilState C D) :
    (pencilWalk hTwo steps.reverse s).Eq (pencilWalk hTwo steps s) := by
  apply (pencilDiff_eq_zero_iff hTwo C D hSm _ _).mp
  calc pencilDiff hTwo C D hSm (pencilWalk hTwo steps.reverse s) (pencilWalk hTwo steps s)
      = Point.add (pencilDiff hTwo C D hSm (pencilWalk hTwo steps.reverse s) s)
          (pencilDiff hTwo C D hSm s (pencilWalk hTwo steps s)) :=
            (pencilDiff_add hTwo C D hSm _ s _).symm
    _ = Point.add (pencilDiff hTwo C D hSm s (pencilWalk hTwo steps.reverse s)).neg
          (pencilDiff hTwo C D hSm s (pencilWalk hTwo steps s)) := by
            rw [pencilDiff_antisymm hTwo C D hSm]
    _ = Point.add (pencilStepSum steps.reverse).neg (pencilStepSum steps) := by
            rw [pencilDiff_pencilWalk, pencilDiff_pencilWalk]
    _ = Point.add (pencilStepSum steps).neg (pencilStepSum steps) := by
            rw [pencilStepSum_reverse hTwo steps]
    _ = .zero := Point.neg_add_cancel _

/-- **Cyclic-Rotation Invariance of Mixed Poncelet Closure**: a mixed walk `(l₁ ++ l₂)` closes
iff its cyclic shift `(l₂ ++ l₁)` closes. -/
theorem pencilWalk_rotate_closure_iff [DecidableEq K] (hTwo : (2 : K) ≠ 0)
    {C D : SmoothConic K} {hSm : PencilSmooth C D}
    (l₁ l₂ : List (OrientedPencilConic C D hSm)) (s : PencilState C D) :
    (pencilWalk hTwo (l₁ ++ l₂) s).Eq s ↔ (pencilWalk hTwo (l₂ ++ l₁) s).Eq s := by
  refine Iff.trans (poncelet_general_pencil_closure hTwo (l₁ ++ l₂) s) ?_
  refine Iff.trans ?_ (poncelet_general_pencil_closure hTwo (l₂ ++ l₁) s).symm
  rw [pencilStepSum_append hTwo l₁ l₂, pencilStepSum_append hTwo l₂ l₁, Point.add_comm]

/-- Repeating the base conic `D` `n` times has total elliptic displacement `n • pencilPoint C D`. -/
theorem pencilStepSum_replicate_base [DecidableEq K] (hTwo : (2 : K) ≠ 0)
    (C D : SmoothConic K) (hSm : PencilSmooth C D) :
    ∀ n : Nat,
      pencilStepSum (List.replicate n (OrientedPencilConic.base C D hSm)) =
        Point.nsmul n (pencilPoint C D hSm)
  | 0 => rfl
  | n + 1 => by
      dsimp only [List.replicate, pencilStepSum]
      rw [pencilStepSum_replicate_base hTwo C D hSm n]
      change Point.add (pencilPoint C D hSm) (Point.nsmul n (pencilPoint C D hSm)) =
        Point.add (Point.nsmul n (pencilPoint C D hSm)) (pencilPoint C D hSm)
      exact Point.add_comm _ _

/-- **Unification of General Pencil Closure with Classical Single-Conic Poncelet Closure**:
repeating the base inner conic `D` `n` times in `pencilWalk` closes iff `n • P₀ = 𝒪` on `E_pencil`. -/
theorem poncelet_general_pencil_replicate_base [DecidableEq K] (hTwo : (2 : K) ≠ 0)
    {C D : SmoothConic K} (hSm : PencilSmooth C D) (n : Nat) (s : PencilState C D) :
    (pencilWalk hTwo (List.replicate n (OrientedPencilConic.base C D hSm)) s).Eq s ↔
      Point.nsmul n (pencilPoint C D hSm) = .zero := by
  refine Iff.trans (poncelet_general_pencil_closure hTwo _ s) ?_
  rw [pencilStepSum_replicate_base hTwo C D hSm n]

end

end Purelib.Geometry.Poncelet
