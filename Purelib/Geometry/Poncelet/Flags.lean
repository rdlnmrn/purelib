module

public import Mathlib.Algebra.Ring.Defs
public import Purelib.Algebra.Field.Embedding
public import Purelib.Algebra.Field.ExplicitField
public import Purelib.Algebra.Group.Negation
public import Purelib.Geometry.Projective.Plane.Basic
public import Purelib.Geometry.Projective.Plane.Conic
public import Purelib.Geometry.Projective.Plane.Parametrization
public import Purelib.LinearAlgebra.Coordinates3.Vector
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Poncelet incidence flags, dual involutions `σ₁`, `σ₂`, and Poncelet orbits

Defines Poncelet flags `(P, ℓ)` with `P ∈ C`, `ℓ` tangent to `D`, and `P ∈ ℓ`, the two
branch-free, square-root-free involutions `sigma1` (chord reflection on `C`) and `sigma2`
(tangent reflection on `D*` by projective duality), the Poncelet map `step = sigma2 ∘ sigma1`,
dihedral conjugation, `PGL₃(K)` and field-embedding equivariance, and constructive tangent-flag
initialization from any point `P ∈ C` given a square root of the tangent discriminant.
-/

namespace Purelib.Geometry.Poncelet

open Purelib.Algebra.Field (ExplicitField Embedding)
open Purelib.Geometry.Projective.Plane
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vec3

open Purelib.Algebra.Group in
attribute [local instance high] Negation.subNegZeroMonoid

attribute [local instance high] SubNegMonoid.toNeg

public section

/-! ## Poncelet flags and projective equivalence -/

set_option genInjectivity false in
/-- A Poncelet flag `(P, ℓ) ∈ ℰ(C, D)`: a point `P` on the outer conic `C` together with a line `ℓ`
through `P` tangent to the inner conic `D`. -/
structure PonceletFlag {K : Type*} [ExplicitField K] (C D : SmoothConic K) where
  /-- Vertex on the outer conic `C`. -/ point : P2Point K
  /-- Side line tangent to the inner conic `D`. -/ line : P2Line K
  /-- `P ∈ C`. -/ onOuter : C.contains point
  /-- `ℓ` is tangent to `D`. -/ tangentInner : D.isTangent line
  /-- `P ∈ ℓ`. -/ incident : Incident point line

constructive_injectivity PonceletFlag

namespace PonceletFlag

variable {K : Type*} [ExplicitField K]

/-- Projective equivalence of two Poncelet flags. -/
@[expose] def Eq {C D : SmoothConic K} (q₁ q₂ : PonceletFlag C D) : Prop :=
  q₁.point.Eq q₂.point ∧ q₁.line.Eq q₂.line

/-- Reflexivity of projective flag equality. -/
theorem Eq.refl {C D : SmoothConic K} (q : PonceletFlag C D) : q.Eq q :=
  ⟨P2Point.Eq.refl q.point, P2Line.Eq.refl q.line⟩

/-- Symmetry of projective flag equality. -/
theorem Eq.symm {C D : SmoothConic K} {q₁ q₂ : PonceletFlag C D} (h : q₁.Eq q₂) : q₂.Eq q₁ :=
  ⟨h.1.symm, h.2.symm⟩

/-- Transitivity of projective flag equality. -/
theorem Eq.trans {C D : SmoothConic K} {q₁ q₂ q₃ : PonceletFlag C D}
    (h₁ : q₁.Eq q₂) (h₂ : q₂.Eq q₃) : q₁.Eq q₃ :=
  ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩

/-- Decidable projective equality check on Poncelet flags. -/
@[expose] def beq [DecidableEq K] {C D : SmoothConic K} (q₁ q₂ : PonceletFlag C D) : Bool :=
  q₁.point.beq q₂.point && q₁.line.beq q₂.line

/-- `PonceletFlag.beq` decides `PonceletFlag.Eq`. -/
theorem beq_eq_true_iff [DecidableEq K] {C D : SmoothConic K} (q₁ q₂ : PonceletFlag C D) :
    q₁.beq q₂ = true ↔ q₁.Eq q₂ := by
  unfold beq Eq
  constructor
  · intro h
    cases hb1 : q₁.point.beq q₂.point with
    | false => rw [hb1] at h; exact Bool.noConfusion h
    | true =>
        cases hb2 : q₁.line.beq q₂.line with
        | false => rw [hb1, hb2] at h; exact Bool.noConfusion h
        | true =>
            exact ⟨(P2Point.beq_eq_true_iff _ _).mp hb1, (P2Line.beq_eq_true_iff _ _).mp hb2⟩
  · rintro ⟨h1, h2⟩
    rw [(P2Point.beq_eq_true_iff _ _).mpr h1, (P2Line.beq_eq_true_iff _ _).mpr h2]
    rfl

/-! ## Dual involutions `σ₁`, `σ₂` and Poncelet step `T = σ₂ ∘ σ₁` -/

/-- First Poncelet involution `σ₁(P, ℓ) = (P', ℓ)`: keep the tangent line `ℓ` and move to the other
intersection `P'` of `ℓ` with the outer conic `C`. -/
@[expose] def sigma1 [DecidableEq K] (hTwo : (2 : K) ≠ 0) {C D : SmoothConic K}
    (q : PonceletFlag C D) : PonceletFlag C D where
  point := otherPoint hTwo C q.point q.line q.onOuter q.incident
  line := q.line
  onOuter := otherPoint_contains hTwo C q.point q.line q.onOuter q.incident
  tangentInner := q.tangentInner
  incident := otherPoint_incident hTwo C q.point q.line q.onOuter q.incident

/-- Second Poncelet involution `σ₂(P, ℓ) = (P, ℓ')`: keep the vertex `P ∈ C` and switch to the
other tangent line `ℓ'` from `P` to the inner conic `D` (exact dual of `σ₁`). -/
@[expose] def sigma2 [DecidableEq K] (hTwo : (2 : K) ≠ 0) {C D : SmoothConic K}
    (q : PonceletFlag C D) : PonceletFlag C D where
  point := q.point
  line := (otherPoint hTwo D.dual q.line.toDual q.point.toDual q.tangentInner
    ((incident_dual_iff q.point q.line).mpr q.incident)).toDual
  onOuter := q.onOuter
  tangentInner := otherPoint_contains hTwo D.dual q.line.toDual q.point.toDual q.tangentInner
    ((incident_dual_iff q.point q.line).mpr q.incident)
  incident := (incident_dual_iff _ _).mp
    (otherPoint_incident hTwo D.dual q.line.toDual q.point.toDual q.tangentInner
      ((incident_dual_iff q.point q.line).mpr q.incident))

/-- One forward Poncelet polygon step `T = σ₂ ∘ σ₁`. -/
@[expose] def step [DecidableEq K] (hTwo : (2 : K) ≠ 0) {C D : SmoothConic K}
    (q : PonceletFlag C D) : PonceletFlag C D :=
  sigma2 hTwo (sigma1 hTwo q)

/-- One backward Poncelet polygon step `T⁻¹ = σ₁ ∘ σ₂`. -/
@[expose] def stepInv [DecidableEq K] (hTwo : (2 : K) ≠ 0) {C D : SmoothConic K}
    (q : PonceletFlag C D) : PonceletFlag C D :=
  sigma1 hTwo (sigma2 hTwo q)

/-- `n`-fold iteration `Tⁿ(q)` of the Poncelet map. -/
@[expose] def iterateStep [DecidableEq K] (hTwo : (2 : K) ≠ 0) {C D : SmoothConic K} :
    Nat → PonceletFlag C D → PonceletFlag C D
  | 0, q => q
  | n + 1, q => step hTwo (iterateStep hTwo n q)

/-- Exact list of the first `n` flags `[q, T(q), ..., T^{n-1}(q)]` of a Poncelet orbit. -/
@[expose] def orbit [DecidableEq K] (hTwo : (2 : K) ≠ 0) {C D : SmoothConic K} :
    Nat → PonceletFlag C D → List (PonceletFlag C D)
  | 0, _ => []
  | n + 1, q => q :: orbit hTwo n (step hTwo q)

/-- `sigma1` respects projective flag equivalence. -/
theorem sigma1_congr [DecidableEq K] (hTwo : (2 : K) ≠ 0) {C D : SmoothConic K}
    {q₁ q₂ : PonceletFlag C D} (h : q₁.Eq q₂) :
    (sigma1 hTwo q₁).Eq (sigma1 hTwo q₂) :=
  ⟨otherPoint_congr hTwo C h.1 h.2 q₁.onOuter q₁.incident q₂.onOuter q₂.incident, h.2⟩

/-- `sigma2` respects projective flag equivalence. -/
theorem sigma2_congr [DecidableEq K] (hTwo : (2 : K) ≠ 0) {C D : SmoothConic K}
    {q₁ q₂ : PonceletFlag C D} (h : q₁.Eq q₂) :
    (sigma2 hTwo q₁).Eq (sigma2 hTwo q₂) :=
  ⟨h.1, otherPoint_congr hTwo D.dual
    (show P2Point.Eq q₁.line.toDual q₂.line.toDual from h.2)
    (show P2Line.Eq q₁.point.toDual q₂.point.toDual from h.1)
    q₁.tangentInner
    ((incident_dual_iff q₁.point q₁.line).mpr q₁.incident)
    q₂.tangentInner
    ((incident_dual_iff q₂.point q₂.line).mpr q₂.incident)⟩

/-- `sigma1` is a projective involution: `σ₁(σ₁(q)) ≃_f q`. -/
theorem sigma1_involutive [DecidableEq K] (hTwo : (2 : K) ≠ 0) {C D : SmoothConic K}
    (q : PonceletFlag C D) :
    (sigma1 hTwo (sigma1 hTwo q)).Eq q :=
  ⟨otherPoint_involutive hTwo C q.point q.line q.onOuter q.incident, P2Line.Eq.refl q.line⟩

/-- `sigma2` is a projective involution: `σ₂(σ₂(q)) ≃_f q`. -/
theorem sigma2_involutive [DecidableEq K] (hTwo : (2 : K) ≠ 0) {C D : SmoothConic K}
    (q : PonceletFlag C D) :
    (sigma2 hTwo (sigma2 hTwo q)).Eq q :=
  ⟨P2Point.Eq.refl q.point,
    otherPoint_involutive hTwo D.dual q.line.toDual q.point.toDual q.tangentInner
      ((incident_dual_iff q.point q.line).mpr q.incident)⟩

/-- `step` respects projective flag equivalence. -/
theorem step_congr [DecidableEq K] (hTwo : (2 : K) ≠ 0) {C D : SmoothConic K}
    {q₁ q₂ : PonceletFlag C D} (h : q₁.Eq q₂) :
    (step hTwo q₁).Eq (step hTwo q₂) :=
  sigma2_congr hTwo (sigma1_congr hTwo h)

/-- `stepInv` respects projective flag equivalence. -/
theorem stepInv_congr [DecidableEq K] (hTwo : (2 : K) ≠ 0) {C D : SmoothConic K}
    {q₁ q₂ : PonceletFlag C D} (h : q₁.Eq q₂) :
    (stepInv hTwo q₁).Eq (stepInv hTwo q₂) :=
  sigma1_congr hTwo (sigma2_congr hTwo h)

/-- `stepInv` is a left inverse to `step`: `T⁻¹(T(q)) ≃_f q`. -/
theorem stepInv_step [DecidableEq K] (hTwo : (2 : K) ≠ 0) {C D : SmoothConic K}
    (q : PonceletFlag C D) :
    (stepInv hTwo (step hTwo q)).Eq q :=
  (sigma1_congr hTwo (sigma2_involutive hTwo (sigma1 hTwo q))).trans (sigma1_involutive hTwo q)

/-- `stepInv` is a right inverse to `step`: `T(T⁻¹(q)) ≃_f q`. -/
theorem step_stepInv [DecidableEq K] (hTwo : (2 : K) ≠ 0) {C D : SmoothConic K}
    (q : PonceletFlag C D) :
    (step hTwo (stepInv hTwo q)).Eq q :=
  (sigma2_congr hTwo (sigma1_involutive hTwo (sigma2 hTwo q))).trans (sigma2_involutive hTwo q)

/-- Dihedral conjugation law: `σ₁(T(q)) ≃_f T⁻¹(σ₁(q))`. -/
theorem sigma1_step [DecidableEq K] (hTwo : (2 : K) ≠ 0) {C D : SmoothConic K}
    (q : PonceletFlag C D) :
    (sigma1 hTwo (step hTwo q)).Eq (stepInv hTwo (sigma1 hTwo q)) :=
  Eq.refl _

/-- Dihedral conjugation law: `σ₂(T(q)) ≃_f T⁻¹(σ₂(q))` (up to `σ₂² = id`). -/
theorem sigma2_step [DecidableEq K] (hTwo : (2 : K) ≠ 0) {C D : SmoothConic K}
    (q : PonceletFlag C D) :
    (sigma2 hTwo (step hTwo q)).Eq (stepInv hTwo (sigma2 hTwo q)) :=
  (sigma2_involutive hTwo (sigma1 hTwo q)).trans
    (sigma1_congr hTwo (sigma2_involutive hTwo q).symm)

/-- `iterateStep` respects projective flag equivalence. -/
theorem iterateStep_congr [DecidableEq K] (hTwo : (2 : K) ≠ 0) {C D : SmoothConic K} :
    ∀ (n : Nat) {q₁ q₂ : PonceletFlag C D}, q₁.Eq q₂ →
      (iterateStep hTwo n q₁).Eq (iterateStep hTwo n q₂)
  | 0, _, _, h => h
  | n + 1, _, _, h => step_congr hTwo (iterateStep_congr hTwo n h)

/-- Composition law `T^{m + n}(q) ≃_f T^m(T^n(q))`. -/
theorem iterateStep_add [DecidableEq K] (hTwo : (2 : K) ≠ 0) {C D : SmoothConic K} :
    ∀ (m n : Nat) (q : PonceletFlag C D),
      (iterateStep hTwo (m + n) q).Eq (iterateStep hTwo m (iterateStep hTwo n q))
  | 0, n, q => by
      change (iterateStep hTwo (0 + n) q).Eq (iterateStep hTwo n q)
      rw [Nat.zero_add]
      exact Eq.refl _
  | m + 1, n, q => by
      have hSucc : (m + 1) + n = (m + n) + 1 := Nat.succ_add m n
      rw [hSucc]
      exact step_congr hTwo (iterateStep_add hTwo m n q)

/-! ## `PGL₃(K)` and field-embedding equivariance -/

/-- Transport a Poncelet flag along a projective transformation `g ∈ PGL₃(K)`. -/
@[expose] def act (g : PGL3 K) {C D : SmoothConic K}
    (q : PonceletFlag C D) : PonceletFlag (C.act g) (D.act g) where
  point := g.actPoint q.point
  line := g.actLine q.line
  onOuter := (C.contains_act_iff g q.point).mpr q.onOuter
  tangentInner := (D.isTangent_act_iff g q.line).mpr q.tangentInner
  incident := (g.incident_act_iff q.point q.line).mpr q.incident

/-- `PGL₃(K)` preserves projective flag equality. -/
theorem act_congr (g : PGL3 K) {C D : SmoothConic K} {q₁ q₂ : PonceletFlag C D}
    (h : q₁.Eq q₂) : (q₁.act g).Eq (q₂.act g) :=
  ⟨g.actPoint_congr h.1, g.actLine_congr h.2⟩

/-- `PGL₃(K)` commutes with `sigma1`. -/
theorem sigma1_act [DecidableEq K] (hTwo : (2 : K) ≠ 0) (g : PGL3 K) {C D : SmoothConic K}
    (q : PonceletFlag C D) :
    (sigma1 hTwo (q.act g)).Eq ((sigma1 hTwo q).act g) :=
  ⟨otherPoint_act hTwo g C q.point q.line q.onOuter q.incident, P2Line.Eq.refl (g.actLine q.line)⟩

/-- `PGL₃(K)` commutes with `sigma2`. -/
theorem sigma2_act [DecidableEq K] (hTwo : (2 : K) ≠ 0) (g : PGL3 K) {C D : SmoothConic K}
    (q : PonceletFlag C D) :
    (sigma2 hTwo (q.act g)).Eq ((sigma2 hTwo q).act g) := by
  refine ⟨P2Point.Eq.refl (g.actPoint q.point), ?_⟩
  -- Uniqueness on dual conic (D.act g).dual with dual line (g.actPoint q.point).toDual
  set ℓ' := (sigma2 hTwo q).line
  have hℓ'Tan : (D.act g).isTangent (g.actLine ℓ') :=
    (D.isTangent_act_iff g ℓ').mpr (sigma2 hTwo q).tangentInner
  have hℓ'Inc : Incident (g.actLine ℓ').toDual (g.actPoint q.point).toDual :=
    (incident_dual_iff _ _).mpr ((g.incident_act_iff q.point ℓ').mpr (sigma2 hTwo q).incident)
  rcases otherPoint_unique hTwo (D.act g).dual (g.actLine q.line).toDual (g.actPoint q.point).toDual
      ((D.isTangent_act_iff g q.line).mpr q.tangentInner)
      ((incident_dual_iff _ _).mpr ((g.incident_act_iff q.point q.line).mpr q.incident))
      hℓ'Tan hℓ'Inc
    with hFix | hMatch
  · -- g(ℓ') ≃ₚ g(ℓ) implies ℓ' ≃ₚ ℓ, hence P ∈ D, hence g(P) ∈ g(D)
    have hℓ'Eqℓ : ℓ'.Eq q.line := by
      rcases hFix with ⟨c, hc, hEq⟩
      have hDet : g.mat.adj.transpose.det ≠ 0 := by
        rw [Mat3.det_transpose, Mat3.det_adj]
        exact ExplicitField.square_nonzero_of_nonzero g.det_ne_zero
      have hMul := congrArg g.mat.adj.transpose.adj.mulVec hEq
      change g.mat.adj.transpose.adj.mulVec (g.mat.adj.transpose.mulVec ℓ'.coords) =
          g.mat.adj.transpose.adj.mulVec (Vec3.scale c (g.mat.adj.transpose.mulVec q.line.coords)) at hMul
      rw [← Mat3.mulVec_mul, Mat3.adj_mul, Mat3.mulVec_scale_one, Mat3.mulVec_scale,
        ← Mat3.mulVec_mul, Mat3.adj_mul, Mat3.mulVec_scale_one, Vec3.scale_scale] at hMul
      refine ⟨c, hc, ?_⟩
      calc ℓ'.coords = Vec3.scale (g.mat.adj.transpose.det⁻¹ * g.mat.adj.transpose.det) ℓ'.coords := by
            rw [show g.mat.adj.transpose.det⁻¹ * g.mat.adj.transpose.det =
                g.mat.adj.transpose.det * g.mat.adj.transpose.det⁻¹ from mul_comm _ _,
              ExplicitField.mul_inv_cancel _ hDet, scale_one]
        _ = Vec3.scale g.mat.adj.transpose.det⁻¹ (Vec3.scale g.mat.adj.transpose.det ℓ'.coords) :=
            (Vec3.scale_scale _ _ _).symm
        _ = Vec3.scale g.mat.adj.transpose.det⁻¹
              (Vec3.scale (c * g.mat.adj.transpose.det) q.line.coords) := by rw [hMul]
        _ = Vec3.scale (g.mat.adj.transpose.det⁻¹ * (c * g.mat.adj.transpose.det)) q.line.coords :=
            Vec3.scale_scale _ _ _
        _ = Vec3.scale c q.line.coords := by
            have hC : g.mat.adj.transpose.det⁻¹ * (c * g.mat.adj.transpose.det) = c := by
              calc _ = c * (g.mat.adj.transpose.det * g.mat.adj.transpose.det⁻¹) := by ring1
                _ = c * 1 := by rw [ExplicitField.mul_inv_cancel _ hDet]
                _ = c := mul_one c
            rw [hC]
    have hTanDual : D.dual.isTangent q.point.toDual :=
      (otherPoint_fixed_iff hTwo D.dual q.line.toDual q.point.toDual q.tangentInner
        ((incident_dual_iff q.point q.line).mpr q.incident)).mp hℓ'Eqℓ
    have hOnD : D.contains q.point := by
      unfold SmoothConic.isTangent SmoothConic.dual SmoothConic.contains P2Line.toDual P2Point.toDual at hTanDual
      dsimp only at hTanDual
      rw [Sym3.adj_adj] at hTanDual
      have hSc : (Sym3.scale D.mat.det D.mat).qform q.point.coords = D.mat.det * D.mat.qform q.point.coords := by
        unfold Sym3.scale Sym3.qform Sym3.bform Vec3.dot Sym3.mulVec; ring1
      rw [hSc] at hTanDual
      exact ExplicitField.eq_zero_of_mul_eq_zero_left D.det_ne_zero hTanDual
    have hOnDg : (D.act g).contains (g.actPoint q.point) := (D.contains_act_iff g q.point).mpr hOnD
    have hTanDualG : (D.act g).dual.isTangent (g.actPoint q.point).toDual := by
      unfold SmoothConic.isTangent SmoothConic.dual SmoothConic.contains P2Line.toDual P2Point.toDual
      dsimp only
      rw [Sym3.adj_adj]
      have hSc : (Sym3.scale (D.act g).mat.det (D.act g).mat).qform (g.actPoint q.point).coords =
          (D.act g).mat.det * (D.act g).mat.qform (g.actPoint q.point).coords := by
        unfold Sym3.scale Sym3.qform Sym3.bform Vec3.dot Sym3.mulVec; ring1
      rw [hSc, hOnDg, mul_zero]
    have hFixG := (otherPoint_fixed_iff hTwo (D.act g).dual (g.actLine q.line).toDual
      (g.actPoint q.point).toDual
      ((D.isTangent_act_iff g q.line).mpr q.tangentInner)
      ((incident_dual_iff _ _).mpr ((g.incident_act_iff q.point q.line).mpr q.incident))).mpr hTanDualG
    exact hFixG.trans hFix.symm
  · exact hMatch.symm

/-- `PGL₃(K)` commutes with `step`. -/
theorem step_act [DecidableEq K] (hTwo : (2 : K) ≠ 0) (g : PGL3 K) {C D : SmoothConic K}
    (q : PonceletFlag C D) :
    (step hTwo (q.act g)).Eq ((step hTwo q).act g) :=
  (sigma2_congr hTwo (sigma1_act hTwo g q)).trans (sigma2_act hTwo g (sigma1 hTwo q))

/-- `PGL₃(K)` commutes with `iterateStep`. -/
theorem iterateStep_act [DecidableEq K] (hTwo : (2 : K) ≠ 0) (g : PGL3 K) {C D : SmoothConic K} :
    ∀ (n : Nat) (q : PonceletFlag C D),
      (iterateStep hTwo n (q.act g)).Eq ((iterateStep hTwo n q).act g)
  | 0, _ => Eq.refl _
  | n + 1, q => (step_congr hTwo (iterateStep_act hTwo g n q)).trans
      (step_act hTwo g (iterateStep hTwo n q))

/-- Map a Poncelet flag along a field embedding `φ : Embedding K L`. -/
@[expose] def map {L : Type*} [DecidableEq K] [ExplicitField L] [DecidableEq L]
    (φ : Embedding K L) {C D : SmoothConic K} (q : PonceletFlag C D) :
    PonceletFlag (C.map φ) (D.map φ) where
  point := q.point.map φ
  line := q.line.map φ
  onOuter := (C.contains_map_iff φ q.point).mpr q.onOuter
  tangentInner := (D.isTangent_map_iff φ q.line).mpr q.tangentInner
  incident := (incident_map_iff φ q.point q.line).mpr q.incident

/-- Field embeddings preserve projective flag equality. -/
theorem map_eq_iff {L : Type*} [DecidableEq K] [ExplicitField L] [DecidableEq L]
    (φ : Embedding K L) {C D : SmoothConic K} (q₁ q₂ : PonceletFlag C D) :
    (q₁.map φ).Eq (q₂.map φ) ↔ q₁.Eq q₂ :=
  ⟨fun ⟨h1, h2⟩ => ⟨(P2Point.map_eq_iff φ _ _).mp h1, (P2Line.map_eq_iff φ _ _).mp h2⟩,
   fun ⟨h1, h2⟩ => ⟨(P2Point.map_eq_iff φ _ _).mpr h1, (P2Line.map_eq_iff φ _ _).mpr h2⟩⟩

/-- Field embeddings commute with `sigma1`. -/
theorem sigma1_map {L : Type*} [DecidableEq K] [ExplicitField L] [DecidableEq L]
    (hTwoK : (2 : K) ≠ 0) (hTwoL : (2 : L) ≠ 0) (φ : Embedding K L) {C D : SmoothConic K}
    (q : PonceletFlag C D) :
    (sigma1 hTwoL (q.map φ)).Eq ((sigma1 hTwoK q).map φ) :=
  ⟨otherPoint_map hTwoK hTwoL φ C q.point q.line q.onOuter q.incident, P2Line.Eq.refl (q.line.map φ)⟩

/-- Field embeddings commute with `sigma2`. -/
theorem sigma2_map {L : Type*} [DecidableEq K] [ExplicitField L] [DecidableEq L]
    (hTwoK : (2 : K) ≠ 0) (hTwoL : (2 : L) ≠ 0) (φ : Embedding K L) {C D : SmoothConic K}
    (q : PonceletFlag C D) :
    (sigma2 hTwoL (q.map φ)).Eq ((sigma2 hTwoK q).map φ) := by
  refine ⟨P2Point.Eq.refl (q.point.map φ), ?_⟩
  have hMap := otherPoint_map hTwoK hTwoL φ D.dual q.line.toDual q.point.toDual q.tangentInner
    ((incident_dual_iff q.point q.line).mpr q.incident)
  have hDualEq : (D.map φ).dual = D.dual.map φ := SmoothConic.dual_map φ D
  have hCoords :
      (sigma2 hTwoL (q.map φ)).line.coords =
      (otherPoint hTwoL (D.dual.map φ) (q.line.toDual.map φ) (q.point.toDual.map φ)
        ((D.dual.contains_map_iff φ q.line.toDual).mpr q.tangentInner)
        ((incident_map_iff φ q.line.toDual q.point.toDual).mpr
          ((incident_dual_iff q.point q.line).mpr q.incident))).coords := by
    change otherPointRaw (D.map φ).dual.mat _ _ = otherPointRaw (D.dual.map φ).mat _ _
    rw [hDualEq]
    rfl
  change ProjEq (sigma2 hTwoL (q.map φ)).line.coords
    ((otherPoint hTwoK D.dual q.line.toDual q.point.toDual q.tangentInner
      ((incident_dual_iff q.point q.line).mpr q.incident)).map φ).coords
  rw [hCoords]
  exact hMap

/-- Field embeddings commute with `step`. -/
theorem step_map {L : Type*} [DecidableEq K] [ExplicitField L] [DecidableEq L]
    (hTwoK : (2 : K) ≠ 0) (hTwoL : (2 : L) ≠ 0) (φ : Embedding K L) {C D : SmoothConic K}
    (q : PonceletFlag C D) :
    (step hTwoL (q.map φ)).Eq ((step hTwoK q).map φ) :=
  (sigma2_congr hTwoL (sigma1_map hTwoK hTwoL φ q)).trans
    (sigma2_map hTwoK hTwoL φ (sigma1 hTwoK q))

/-- Field embeddings commute with `iterateStep`. -/
theorem iterateStep_map {L : Type*} [DecidableEq K] [ExplicitField L] [DecidableEq L]
    (hTwoK : (2 : K) ≠ 0) (hTwoL : (2 : L) ≠ 0) (φ : Embedding K L) {C D : SmoothConic K} :
    ∀ (n : Nat) (q : PonceletFlag C D),
      (iterateStep hTwoL n (q.map φ)).Eq ((iterateStep hTwoK n q).map φ)
  | 0, _ => Eq.refl _
  | n + 1, q => (step_congr hTwoL (iterateStep_map hTwoK hTwoL φ n q)).trans
      (step_map hTwoK hTwoL φ (iterateStep hTwoK n q))

/-! ## Constructive tangent-flag initialization from any `P ∈ C` -/

/-- Exact tangent discriminant `δ(P) = -det(B) · (Pᵀ B P)` controlling the two tangent lines from
`P ∈ C` to the inner conic `D`. -/
@[expose] def tangentDisc (D : SmoothConic K) (P : P2Point K) : K :=
  -(D.mat.det * D.mat.qform P.coords)

/-- Canonical pair of linearly independent lines `(L₁, L₂)` through a nonzero point `P`,
together with the nonzero scale `c` satisfying `L₁ × L₂ = c • P`. -/
@[expose] def perpBasis [DecidableEq K] (P : P2Point K) : Vec3 K × Vec3 K × K :=
  if P.coords.t ≠ 0 then
    (⟨-P.coords.r, P.coords.t, 0⟩, ⟨-P.coords.s, 0, P.coords.t⟩, P.coords.t)
  else if P.coords.r ≠ 0 then
    (⟨-P.coords.r, P.coords.t, 0⟩, ⟨0, -P.coords.s, P.coords.r⟩, P.coords.r)
  else
    (⟨P.coords.s, 0, -P.coords.t⟩, ⟨0, P.coords.s, -P.coords.r⟩, P.coords.s)

/-- First basis line of `perpBasis P` is orthogonal to `P`. -/
theorem perpBasis_dot1 [DecidableEq K] (P : P2Point K) :
    Vec3.dot P.coords (perpBasis P).1 = 0 := by
  unfold perpBasis
  by_cases ht : P.coords.t ≠ 0
  · rw [ite_eq_left ht]; unfold Vec3.dot; dsimp only; ring1
  · rw [ite_eq_right ht]
    by_cases hr : P.coords.r ≠ 0
    · rw [ite_eq_left hr]; unfold Vec3.dot; dsimp only; ring1
    · rw [ite_eq_right hr]; unfold Vec3.dot; dsimp only; ring1

/-- Second basis line of `perpBasis P` is orthogonal to `P`. -/
theorem perpBasis_dot2 [DecidableEq K] (P : P2Point K) :
    Vec3.dot P.coords (perpBasis P).2.1 = 0 := by
  unfold perpBasis
  by_cases ht : P.coords.t ≠ 0
  · rw [ite_eq_left ht]; unfold Vec3.dot; dsimp only; ring1
  · rw [ite_eq_right ht]
    by_cases hr : P.coords.r ≠ 0
    · rw [ite_eq_left hr]; unfold Vec3.dot; dsimp only; ring1
    · rw [ite_eq_right hr]; unfold Vec3.dot; dsimp only; ring1

/-- The cross product of the two `perpBasis P` lines equals `c • P` with `c ≠ 0`. -/
theorem perpBasis_cross [DecidableEq K] (P : P2Point K) :
    Vec3.cross (perpBasis P).1 (perpBasis P).2.1 = Vec3.scale (perpBasis P).2.2 P.coords ∧
      (perpBasis P).2.2 ≠ 0 := by
  unfold perpBasis
  by_cases ht : P.coords.t ≠ 0
  · rw [ite_eq_left ht]
    exact ⟨by unfold Vec3.cross Vec3.scale; exact Vec3.ext (by ring1) (by ring1) (by ring1), ht⟩
  · rw [ite_eq_right ht]
    by_cases hr : P.coords.r ≠ 0
    · rw [ite_eq_left hr]
      exact ⟨by unfold Vec3.cross Vec3.scale; exact Vec3.ext (by ring1) (by ring1) (by ring1), hr⟩
    · rw [ite_eq_right hr]
      have hs : P.coords.s ≠ 0 := by
        rcases vec_ne_zero_cases P.nonzero with h1 | h2 | h3
        · exact False.elim (ht h1)
        · exact False.elim (hr h2)
        · exact h3
      exact ⟨by unfold Vec3.cross Vec3.scale; exact Vec3.ext (by ring1) (by ring1) (by ring1), hs⟩

/-- Construct an explicit Poncelet flag `(P, ℓ)` from any point `P ∈ C` and any square root `s`
of the tangent discriminant `tangentDisc D P = -det(B) · (Pᵀ B P)` in `K`. -/
@[expose] def ofPointAndSqrt [DecidableEq K] {C D : SmoothConic K}
    (P : P2Point K) (hOn : C.contains P) (s : K) (hs : s ^ 2 = tangentDisc D P) :
    PonceletFlag C D :=
  let basis := perpBasis P
  let L1 := basis.1
  let L2 := basis.2.1
  let c := basis.2.2
  let q11 := D.mat.adj.qform L1
  let q12 := D.mat.adj.bform L1 L2
  let q22 := D.mat.adj.qform L2
  have hCross := perpBasis_cross P
  have hCrossNe : Vec3.cross L1 L2 ≠ Vec3.zero := by
    rw [hCross.1]; exact scale_ne_zero hCross.2 P.nonzero
  have hDisc : q12 ^ 2 - q11 * q22 = (c * s) ^ 2 := by
    have hComp := Sym3.qform_adj_cross D.mat.adj L1 L2
    rw [Sym3.adj_adj, hCross.1] at hComp
    have hSc : (Sym3.scale D.mat.det D.mat).qform (Vec3.scale c P.coords) =
        D.mat.det * c ^ 2 * D.mat.qform P.coords := by
      unfold Sym3.scale Sym3.qform Sym3.bform Vec3.dot Vec3.scale Sym3.mulVec; ring1
    rw [hSc] at hComp
    unfold tangentDisc at hs
    calc q12 ^ 2 - q11 * q22 = -(q11 * q22 - q12 ^ 2) := by ring1
      _ = -(D.mat.det * c ^ 2 * D.mat.qform P.coords) := by rw [← hComp]
      _ = c ^ 2 * -(D.mat.det * D.mat.qform P.coords) := by ring1
      _ = c ^ 2 * s ^ 2 := by rw [← hs]
      _ = (c * s) ^ 2 := by ring1
  if hq11 : q11 ≠ 0 then
    let ℓv := Vec3.add (Vec3.scale (c * s - q12) L1) (Vec3.scale q11 L2)
    have hℓNe : ℓv ≠ Vec3.zero := by
      intro h0
      have hC : Vec3.cross L1 ℓv = Vec3.scale q11 (Vec3.cross L1 L2) := by
        unfold ℓv Vec3.cross Vec3.add Vec3.scale
        exact Vec3.ext (by ring1) (by ring1) (by ring1)
      rw [h0] at hC
      have hZ : Vec3.cross L1 Vec3.zero = Vec3.zero := by
        unfold Vec3.cross Vec3.zero; exact Vec3.ext (by ring1) (by ring1) (by ring1)
      rw [hZ] at hC
      exact scale_ne_zero hq11 hCrossNe hC.symm
    { point := P
      line := ⟨ℓv, hℓNe⟩
      onOuter := hOn
      tangentInner := by
        change D.mat.adj.qform ℓv = 0
        unfold ℓv
        rw [Sym3.qform_linear_comb]
        change (c * s - q12) ^ 2 * q11 + 2 * (c * s - q12) * q11 * q12 + q11 ^ 2 * q22 = 0
        calc (c * s - q12) ^ 2 * q11 + 2 * (c * s - q12) * q11 * q12 + q11 ^ 2 * q22
            = q11 * ((c * s) ^ 2 - (q12 ^ 2 - q11 * q22)) := by ring1
          _ = q11 * ((c * s) ^ 2 - (c * s) ^ 2) := by rw [hDisc]
          _ = 0 := by ring1
      incident := by
        unfold Incident ℓv; dsimp only
        have hD : Vec3.dot P.coords (Vec3.add (Vec3.scale (c * s - q12) L1) (Vec3.scale q11 L2)) =
            (c * s - q12) * Vec3.dot P.coords L1 + q11 * Vec3.dot P.coords L2 := by
          unfold Vec3.dot Vec3.add Vec3.scale; ring1
        rw [hD, perpBasis_dot1 P, perpBasis_dot2 P]; ring1 }
  else
    have hq11Zero : q11 = 0 := by
      by_cases h0 : q11 = 0
      · exact h0
      · exact False.elim (hq11 h0)
    have hL1Ne : L1 ≠ Vec3.zero := by
      intro h0; apply hCrossNe; rw [h0]
      unfold Vec3.cross Vec3.zero; exact Vec3.ext (by ring1) (by ring1) (by ring1)
    { point := P
      line := ⟨L1, hL1Ne⟩
      onOuter := hOn
      tangentInner := hq11Zero
      incident := perpBasis_dot1 P }

end PonceletFlag

end

end Purelib.Geometry.Poncelet
