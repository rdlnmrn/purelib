module

public import Mathlib.Algebra.Ring.Defs
public import Purelib.Algebra.Field.Embedding
public import Purelib.Algebra.Field.ExplicitField
import Purelib.Algebra.Group.Negation
public import Purelib.Curves.Elliptic.Weierstrass
public import Purelib.Geometry.Projective.Plane.Basic
public import Purelib.Geometry.Projective.Plane.Conic
public import Purelib.Geometry.Projective.Plane.Parametrization
import Purelib.LinearAlgebra.Coordinates3.Vector
import Purelib.Tactic.Ring

/-!
# Intrinsic pencil cubic `det(t A + B)` and Weierstrass curve `E_pencil(C, D)`

Defines the pencil cubic `det(t A + B) = δ₀ + δ₁ t + δ₂ t² + δ₃ t³` of two smooth projective
conics `C, D`, its normalized coefficients `(a₁, a₂, a₃) = (δ₁/δ₀, δ₂/δ₀, δ₃/δ₀)`, the smoothness
condition `PencilSmooth C D`, the intrinsic 3-parameter Weierstrass elliptic curve
`pencilCurve C D hSm : Y² = X³ + a₂ X² + a₁ a₃ X + a₃²` with base point `pencilPoint = (0, a₃)`,
`PGL₃(K)` and `Embedding` invariance, and the congruence bridge to the `3 × 3` incidence matrix
`H = M_Lᵀ M_P` of anchored conic parametrizations.
-/

namespace Purelib.Geometry.Poncelet

open Purelib.Algebra.Field (ExplicitField Embedding)
open Purelib.Curves.Elliptic (WeierstrassCurve Point cubicDisc)
open Purelib.Geometry.Projective.Plane
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vec3

open Purelib.Algebra.Group in
attribute [local instance high] Negation.subNegZeroMonoid

attribute [local instance high] SubNegMonoid.toNeg

public section

variable {K : Type*} [ExplicitField K]

/-! ## Matrix traces and pencil determinant expansion -/

/-- Matrix trace `tr(M) = M₀₀ + M₁₁ + M₂₂`. -/
private def matTrace (M : Mat3 K) : K :=
  M.row0.t + M.row1.r + M.row2.s

/-- Trace of the product of two symmetric `3 × 3` matrices `tr(A B)`. -/
@[expose] def symTrace (A B : Sym3 K) : K :=
  A.a00 * B.a00 + A.a11 * B.a11 + A.a22 * B.a22 +
    2 * (A.a01 * B.a01 + A.a02 * B.a02 + A.a12 * B.a12)

/-- `matTrace (A.toMat3.mul B.toMat3) = symTrace A B`. -/
private theorem matTrace_toMat3_mul (A B : Sym3 K) :
    matTrace (A.toMat3.mul B.toMat3) = symTrace A B := by
  unfold matTrace symTrace Sym3.toMat3 Mat3.mul; ring1

/-- Cyclicity of the `3 × 3` matrix trace: `tr(M N) = tr(N M)`. -/
private theorem matTrace_mul_comm (M N : Mat3 K) :
    matTrace (M.mul N) = matTrace (N.mul M) := by
  unfold matTrace Mat3.mul; ring1

/-- Linearity of `matTrace` under scalar multiplication. -/
private theorem matTrace_scale (c : K) (M : Mat3 K) :
    matTrace (Mat3.scale c M) = c * matTrace M := by
  unfold matTrace Mat3.scale; ring1

/-- Constant coefficient `δ₀ = det(B)` of `det(t A + B)`. -/
@[expose] def pencilDelta0 (_A B : Sym3 K) : K := B.det

/-- Linear coefficient `δ₁ = tr(A · adj(B))` of `det(t A + B)`. -/
@[expose] def pencilDelta1 (A B : Sym3 K) : K := symTrace A B.adj

/-- Quadratic coefficient `δ₂ = tr(adj(A) · B)` of `det(t A + B)`. -/
@[expose] def pencilDelta2 (A B : Sym3 K) : K := symTrace A.adj B

/-- Cubic coefficient `δ₃ = det(A)` of `det(t A + B)`. -/
@[expose] def pencilDelta3 (A _B : Sym3 K) : K := A.det

/-- Exact polynomial identity: `det(t A + B) = δ₀ + δ₁ t + δ₂ t² + δ₃ t³`. -/
theorem pencil_det_eq (t : K) (A B : Sym3 K) :
    (Sym3.pencil t A B).det =
      pencilDelta0 A B + pencilDelta1 A B * t + pencilDelta2 A B * t ^ 2 + pencilDelta3 A B * t ^ 3 := by
  unfold Sym3.pencil pencilDelta0 pencilDelta1 pencilDelta2 pencilDelta3 symTrace Sym3.adj Sym3.det
  ring1

/-- Congruence transformation of `δ₀`: `(Mᵀ B M).det = M.det² · B.det`. -/
theorem pencilDelta0_congruence (M : Mat3 K) (A B : Sym3 K) :
    pencilDelta0 (Sym3.congruence M A) (Sym3.congruence M B) = M.det ^ 2 * pencilDelta0 A B := by
  unfold pencilDelta0
  rw [← Sym3.toMat3_det, Sym3.congruence_toMat3, Mat3.det_mul, Mat3.det_mul,
    Mat3.det_transpose, Sym3.toMat3_det]
  ring1

/-- Congruence transformation of `δ₃`: `(Mᵀ A M).det = M.det² · A.det`. -/
theorem pencilDelta3_congruence (M : Mat3 K) (A B : Sym3 K) :
    pencilDelta3 (Sym3.congruence M A) (Sym3.congruence M B) = M.det ^ 2 * pencilDelta3 A B := by
  unfold pencilDelta3
  rw [← Sym3.toMat3_det, Sym3.congruence_toMat3, Mat3.det_mul, Mat3.det_mul,
    Mat3.det_transpose, Sym3.toMat3_det]
  ring1

/-- Congruence transformation of `δ₁`: `tr((Mᵀ A M) adj(Mᵀ B M)) = M.det² · tr(A adj(B))`. -/
theorem pencilDelta1_congruence (M : Mat3 K) (A B : Sym3 K) :
    pencilDelta1 (Sym3.congruence M A) (Sym3.congruence M B) = M.det ^ 2 * pencilDelta1 A B := by
  unfold pencilDelta1
  rw [← matTrace_toMat3_mul, ← matTrace_toMat3_mul, ← Sym3.toMat3_adj, ← Sym3.toMat3_adj,
    Sym3.congruence_toMat3, Sym3.congruence_toMat3]
  rw [Mat3.adj_mul_rev, Mat3.adj_mul_rev, Mat3.adj_transpose]
  -- Now trace of (Mᵀ A M) (M.adj B.adj M.adjᵀ):
  rw [Mat3.mul_assoc, Mat3.mul_assoc, Mat3.mul_assoc M.adj, ← Mat3.mul_assoc M M.adj, Mat3.mul_adj,
    Mat3.scale_mul, Mat3.one_mul, Mat3.mul_scale, Mat3.mul_scale, matTrace_scale]
  -- Now M.det * tr(Mᵀ (A (B.adj M.adjᵀ))):
  rw [matTrace_mul_comm M.transpose, Mat3.mul_assoc A.toMat3, Mat3.mul_assoc B.toMat3.adj,
    ← Mat3.mul_assoc A.toMat3 B.toMat3.adj]
  rw [Mat3.adj_transpose_mul_transpose, Mat3.mul_scale, Mat3.mul_one, matTrace_scale]
  ring1

/-- Congruence transformation of `δ₂`: `tr(adj(Mᵀ A M) (Mᵀ B M)) = M.det² · tr(adj(A) B)`. -/
theorem pencilDelta2_congruence (M : Mat3 K) (A B : Sym3 K) :
    pencilDelta2 (Sym3.congruence M A) (Sym3.congruence M B) = M.det ^ 2 * pencilDelta2 A B := by
  have hSym : ∀ X Y : Sym3 K, symTrace X Y = symTrace Y X := by
    intro X Y; unfold symTrace; ring1
  unfold pencilDelta2
  rw [hSym, hSym A.adj B]
  exact pencilDelta1_congruence M B A

/-- Scaling transformation of `δ₀, δ₁, δ₂, δ₃` under `(A, B) ↦ (α A, β B)`. -/
theorem pencilDelta0_scale (α β : K) (A B : Sym3 K) :
    pencilDelta0 (Sym3.scale α A) (Sym3.scale β B) = β ^ 3 * pencilDelta0 A B := by
  unfold pencilDelta0 Sym3.scale Sym3.det; ring1

/-- Scaling transformation of `δ₁` under `(A, B) ↦ (α A, β B)`. -/
theorem pencilDelta1_scale (α β : K) (A B : Sym3 K) :
    pencilDelta1 (Sym3.scale α A) (Sym3.scale β B) = α * β ^ 2 * pencilDelta1 A B := by
  unfold pencilDelta1 symTrace Sym3.scale Sym3.adj; ring1

/-- Scaling transformation of `δ₂` under `(A, B) ↦ (α A, β B)`. -/
theorem pencilDelta2_scale (α β : K) (A B : Sym3 K) :
    pencilDelta2 (Sym3.scale α A) (Sym3.scale β B) = α ^ 2 * β * pencilDelta2 A B := by
  unfold pencilDelta2 symTrace Sym3.scale Sym3.adj; ring1

/-- Scaling transformation of `δ₃` under `(A, B) ↦ (α A, β B)`. -/
theorem pencilDelta3_scale (α β : K) (A B : Sym3 K) :
    pencilDelta3 (Sym3.scale α A) (Sym3.scale β B) = α ^ 3 * pencilDelta3 A B := by
  unfold pencilDelta3 Sym3.scale Sym3.det; ring1

/-! ## Normalized pencil cubic, smoothness, and intrinsic elliptic curve `E_pencil(C, D)` -/

/-- Normalized linear pencil coefficient `a₁ = δ₁ / δ₀`. -/
@[expose] def pencilA1 (C D : SmoothConic K) : K :=
  pencilDelta1 C.mat D.mat / D.mat.det

/-- Normalized quadratic pencil coefficient `a₂ = δ₂ / δ₀`. -/
@[expose] def pencilA2 (C D : SmoothConic K) : K :=
  pencilDelta2 C.mat D.mat / D.mat.det

/-- Normalized cubic pencil coefficient `a₃ = δ₃ / δ₀ = det(A) / det(B)`. -/
@[expose] def pencilA3 (C D : SmoothConic K) : K :=
  pencilDelta3 C.mat D.mat / D.mat.det

/-- `pencilA3 C D ≠ 0` since both `C` and `D` are smooth. -/
theorem pencilA3_ne_zero (C D : SmoothConic K) : pencilA3 C D ≠ 0 :=
  ExplicitField.div_ne_zero C.det_ne_zero D.det_ne_zero

/-- Smoothness (transverse intersection) of the conic pencil `(C, D)`: the cubic discriminant of
`X³ + a₂ X² + a₁ a₃ X + a₃²` is nonzero. -/
@[expose] def PencilSmooth (C D : SmoothConic K) : Prop :=
  cubicDisc (pencilA2 C D) (pencilA1 C D * pencilA3 C D) (pencilA3 C D ^ 2) ≠ 0

/-- The intrinsic Poncelet pencil elliptic curve
`E_pencil(C, D) : Y² = X³ + a₂ X² + a₁ a₃ X + a₃²`. -/
@[expose] def pencilCurve (C D : SmoothConic K) (hSm : PencilSmooth C D) : WeierstrassCurve K where
  b2 := pencilA2 C D
  b4 := pencilA1 C D * pencilA3 C D
  b6 := pencilA3 C D ^ 2
  disc_ne_zero := hSm

/-- The distinguished Poncelet translation point `P₀ = (0, a₃)` on `pencilCurve C D hSm`. -/
@[expose] def pencilPoint (C D : SmoothConic K) (hSm : PencilSmooth C D) :
    Point (pencilCurve C D hSm) :=
  .affine 0 (pencilA3 C D) (by
    unfold WeierstrassCurve.evalCubic pencilCurve; dsimp only; ring1)

/-- Normalized pencil coefficients are invariant under any `PGL₃(K)` transformation `g`. -/
theorem pencilA1_act (g : PGL3 K) (C D : SmoothConic K) :
    pencilA1 (C.act g) (D.act g) = pencilA1 C D := by
  unfold pencilA1 SmoothConic.act
  dsimp only
  rw [pencilDelta1_congruence g.mat.adj C.mat D.mat]
  have hDet : (Sym3.congruence g.mat.adj D.mat).det = g.mat.adj.det ^ 2 * D.mat.det :=
    pencilDelta0_congruence g.mat.adj C.mat D.mat
  rw [hDet]
  have hG : g.mat.adj.det ^ 2 ≠ 0 :=
    ExplicitField.square_nonzero_of_nonzero
      (by rw [Mat3.det_adj]; exact ExplicitField.square_nonzero_of_nonzero g.det_ne_zero)
  have hDen : g.mat.adj.det ^ 2 * D.mat.det ≠ 0 := ExplicitField.mul_ne_zero hG D.det_ne_zero
  apply ExplicitField.eq_of_mul_eq_mul_right hDen
  rw [ExplicitField.div_mul_cancel _ hDen]
  calc g.mat.adj.det ^ 2 * pencilDelta1 C.mat D.mat
      = g.mat.adj.det ^ 2 * (pencilDelta1 C.mat D.mat / D.mat.det * D.mat.det) := by
          rw [ExplicitField.div_mul_cancel _ D.det_ne_zero]
    _ = pencilDelta1 C.mat D.mat / D.mat.det * (g.mat.adj.det ^ 2 * D.mat.det) := by ring1

/-- `pencilA2` is `PGL₃(K)`-invariant. -/
theorem pencilA2_act (g : PGL3 K) (C D : SmoothConic K) :
    pencilA2 (C.act g) (D.act g) = pencilA2 C D := by
  unfold pencilA2 SmoothConic.act
  dsimp only
  rw [pencilDelta2_congruence g.mat.adj C.mat D.mat]
  have hDet : (Sym3.congruence g.mat.adj D.mat).det = g.mat.adj.det ^ 2 * D.mat.det :=
    pencilDelta0_congruence g.mat.adj C.mat D.mat
  rw [hDet]
  have hG : g.mat.adj.det ^ 2 ≠ 0 :=
    ExplicitField.square_nonzero_of_nonzero
      (by rw [Mat3.det_adj]; exact ExplicitField.square_nonzero_of_nonzero g.det_ne_zero)
  have hDen : g.mat.adj.det ^ 2 * D.mat.det ≠ 0 := ExplicitField.mul_ne_zero hG D.det_ne_zero
  apply ExplicitField.eq_of_mul_eq_mul_right hDen
  rw [ExplicitField.div_mul_cancel _ hDen]
  calc g.mat.adj.det ^ 2 * pencilDelta2 C.mat D.mat
      = g.mat.adj.det ^ 2 * (pencilDelta2 C.mat D.mat / D.mat.det * D.mat.det) := by
          rw [ExplicitField.div_mul_cancel _ D.det_ne_zero]
    _ = pencilDelta2 C.mat D.mat / D.mat.det * (g.mat.adj.det ^ 2 * D.mat.det) := by ring1

/-- `pencilA3` is `PGL₃(K)`-invariant. -/
theorem pencilA3_act (g : PGL3 K) (C D : SmoothConic K) :
    pencilA3 (C.act g) (D.act g) = pencilA3 C D := by
  unfold pencilA3 SmoothConic.act
  dsimp only
  rw [pencilDelta3_congruence g.mat.adj C.mat D.mat]
  have hDet : (Sym3.congruence g.mat.adj D.mat).det = g.mat.adj.det ^ 2 * D.mat.det :=
    pencilDelta0_congruence g.mat.adj C.mat D.mat
  rw [hDet]
  have hG : g.mat.adj.det ^ 2 ≠ 0 :=
    ExplicitField.square_nonzero_of_nonzero
      (by rw [Mat3.det_adj]; exact ExplicitField.square_nonzero_of_nonzero g.det_ne_zero)
  have hDen : g.mat.adj.det ^ 2 * D.mat.det ≠ 0 := ExplicitField.mul_ne_zero hG D.det_ne_zero
  apply ExplicitField.eq_of_mul_eq_mul_right hDen
  rw [ExplicitField.div_mul_cancel _ hDen]
  calc g.mat.adj.det ^ 2 * pencilDelta3 C.mat D.mat
      = g.mat.adj.det ^ 2 * (pencilDelta3 C.mat D.mat / D.mat.det * D.mat.det) := by
          rw [ExplicitField.div_mul_cancel _ D.det_ne_zero]
    _ = pencilDelta3 C.mat D.mat / D.mat.det * (g.mat.adj.det ^ 2 * D.mat.det) := by ring1

/-- `PencilSmooth` is preserved under any `PGL₃(K)` action. -/
theorem pencilSmooth_act (g : PGL3 K) {C D : SmoothConic K} (hSm : PencilSmooth C D) :
    PencilSmooth (C.act g) (D.act g) := by
  unfold PencilSmooth at hSm ⊢
  rw [pencilA1_act, pencilA2_act, pencilA3_act]
  exact hSm

/-- Field-embedding covariance of `pencilA1`, `pencilA2`, `pencilA3`. -/
theorem pencilA1_map {L : Type*} [DecidableEq K] [ExplicitField L] [DecidableEq L]
    (φ : Embedding K L) (C D : SmoothConic K) :
    pencilA1 (C.map φ) (D.map φ) = φ.toFun (pencilA1 C D) := by
  have hMap2 : φ.toFun (2 : K) = (2 : L) := by
    rw [show (2 : K) = 1 + 1 by ring1, φ.map_add, φ.map_one]; ring1
  unfold pencilA1 pencilDelta1 symTrace Sym3.adj Sym3.det SmoothConic.map Sym3.map
  dsimp only
  rw [φ.map_div]
  congr 1
  · rw [φ.map_add, φ.map_add, φ.map_add, φ.map_mul, φ.map_mul, φ.map_mul, φ.map_mul,
      φ.map_add, φ.map_add, φ.map_mul, φ.map_mul, φ.map_mul,
      φ.map_sub, φ.map_sub, φ.map_sub, φ.map_sub, φ.map_sub, φ.map_sub,
      φ.map_mul, φ.map_mul, φ.map_mul, φ.map_mul, φ.map_mul, φ.map_mul,
      φ.map_mul, φ.map_mul, φ.map_mul, φ.map_mul, φ.map_mul, φ.map_mul, hMap2]
  · rw [φ.map_add, φ.map_sub, φ.map_mul, φ.map_mul, φ.map_mul,
      φ.map_sub, φ.map_sub, φ.map_sub,
      φ.map_mul, φ.map_mul, φ.map_mul, φ.map_mul, φ.map_mul, φ.map_mul]

/-- Field-embedding covariance of `pencilA2`. -/
theorem pencilA2_map {L : Type*} [DecidableEq K] [ExplicitField L] [DecidableEq L]
    (φ : Embedding K L) (C D : SmoothConic K) :
    pencilA2 (C.map φ) (D.map φ) = φ.toFun (pencilA2 C D) := by
  have hMap2 : φ.toFun (2 : K) = (2 : L) := by
    rw [show (2 : K) = 1 + 1 by ring1, φ.map_add, φ.map_one]; ring1
  unfold pencilA2 pencilDelta2 symTrace Sym3.adj Sym3.det SmoothConic.map Sym3.map
  dsimp only
  rw [φ.map_div]
  congr 1
  · rw [φ.map_add, φ.map_add, φ.map_add, φ.map_mul, φ.map_mul, φ.map_mul, φ.map_mul,
      φ.map_add, φ.map_add, φ.map_mul, φ.map_mul, φ.map_mul,
      φ.map_sub, φ.map_sub, φ.map_sub, φ.map_sub, φ.map_sub, φ.map_sub,
      φ.map_mul, φ.map_mul, φ.map_mul, φ.map_mul, φ.map_mul, φ.map_mul,
      φ.map_mul, φ.map_mul, φ.map_mul, φ.map_mul, φ.map_mul, φ.map_mul, hMap2]
  · rw [φ.map_add, φ.map_sub, φ.map_mul, φ.map_mul, φ.map_mul,
      φ.map_sub, φ.map_sub, φ.map_sub,
      φ.map_mul, φ.map_mul, φ.map_mul, φ.map_mul, φ.map_mul, φ.map_mul]

/-- Field-embedding covariance of `pencilA3`. -/
theorem pencilA3_map {L : Type*} [DecidableEq K] [ExplicitField L] [DecidableEq L]
    (φ : Embedding K L) (C D : SmoothConic K) :
    pencilA3 (C.map φ) (D.map φ) = φ.toFun (pencilA3 C D) := by
  unfold pencilA3 pencilDelta3 Sym3.det SmoothConic.map Sym3.map
  dsimp only
  rw [φ.map_div]
  congr 1
  · rw [φ.map_add, φ.map_sub, φ.map_mul, φ.map_mul, φ.map_mul,
      φ.map_sub, φ.map_sub, φ.map_sub,
      φ.map_mul, φ.map_mul, φ.map_mul, φ.map_mul, φ.map_mul, φ.map_mul]
  · rw [φ.map_add, φ.map_sub, φ.map_mul, φ.map_mul, φ.map_mul,
      φ.map_sub, φ.map_sub, φ.map_sub,
      φ.map_mul, φ.map_mul, φ.map_mul, φ.map_mul, φ.map_mul, φ.map_mul]

/-- `PencilSmooth` is preserved under any field embedding `φ : Embedding K L`. -/
theorem pencilSmooth_map {L : Type*} [DecidableEq K] [ExplicitField L] [DecidableEq L]
    (φ : Embedding K L) {C D : SmoothConic K} (hSm : PencilSmooth C D) :
    PencilSmooth (C.map φ) (D.map φ) := by
  unfold PencilSmooth
  rw [pencilA1_map, pencilA2_map, pencilA3_map]
  have hMap := ((pencilCurve C D hSm).map φ).disc_ne_zero
  unfold WeierstrassCurve.map pencilCurve at hMap
  dsimp only at hMap
  rw [φ.map_mul, show pencilA3 C D ^ 2 = pencilA3 C D * pencilA3 C D by ring1, φ.map_mul] at hMap
  rwa [show φ.toFun (pencilA3 C D) ^ 2 = φ.toFun (pencilA3 C D) * φ.toFun (pencilA3 C D) by ring1]

/-- `pencilCurve (C.map φ) (D.map φ)` equals `(pencilCurve C D hSm).map φ`. -/
theorem pencilCurve_map_eq {L : Type*} [DecidableEq K] [ExplicitField L] [DecidableEq L]
    (φ : Embedding K L) {C D : SmoothConic K} (hSm : PencilSmooth C D) :
    pencilCurve (C.map φ) (D.map φ) (pencilSmooth_map φ hSm) = (pencilCurve C D hSm).map φ := by
  apply WeierstrassCurve.ext
  · unfold pencilCurve WeierstrassCurve.map; dsimp only; exact pencilA2_map φ C D
  · unfold pencilCurve WeierstrassCurve.map; dsimp only
    rw [pencilA1_map, pencilA3_map, φ.map_mul]
  · unfold pencilCurve WeierstrassCurve.map; dsimp only
    rw [pencilA3_map, show _ ^ 2 = _ * _ by ring1, show pencilA3 C D ^ 2 = pencilA3 C D * pencilA3 C D by ring1,
      φ.map_mul]

/-! ## Incidence matrix `H = M_Lᵀ M_P` congruence bridge -/

/-- Canonical positive-determinant form `J_pos = -stdConicJ` (`a02 = 1, a11 = -2, det = 2`). -/
@[expose] def stdJPos (K : Type*) [ExplicitField K] : Sym3 K :=
  ⟨⟨0, -2, 0⟩, ⟨0, 1, 0⟩⟩

/-- Exact inverse `J_pos⁻¹` (`a02 = 1, a11 = -1/2, det = 1/2`). -/
@[expose] def stdJPosInv (K : Type*) [ExplicitField K] : Sym3 K :=
  ⟨⟨0, -(2 : K)⁻¹, 0⟩, ⟨0, 1, 0⟩⟩

/-- `H`-induced symmetric Gram matrix `K_H = Hᵀ J_pos⁻¹ H`. -/
@[expose] def gramOfIncidence (H : Mat3 K) : Sym3 K :=
  Sym3.congruence H (stdJPosInv K)

/-- Exact relation `M_Pᵀ B M_P = (-det(B) / α_L) · (Hᵀ J_pos⁻¹ H)` for `H = M_Lᵀ M_P`. -/
private theorem congruence_B_eq_gram (hTwo : (2 : K) ≠ 0) {C D : SmoothConic K}
    (cp : ConicParam C) (dp : ConicParam D.dual) :
    Sym3.congruence cp.mat D.mat =
      Sym3.scale (-(D.mat.det / dp.alpha)) (gramOfIncidence (dp.mat.transpose.mul cp.mat)) := by
  -- First prove (-2 * dp.alpha) • B = det(B) • (M_L · J_std.adj · M_Lᵀ)!
  have hCong : dp.mat.transpose.mul (D.mat.adj.toMat3.mul dp.mat) =
      Mat3.scale dp.alpha (stdConicJ K).toMat3 := by
    rw [← Sym3.congruence_toMat3, ← Sym3.scale_toMat3]
    exact congrArg Sym3.toMat3 dp.congruence_eq
  -- Take adjugate of both sides!
  have hAdj := congrArg Mat3.adj hCong
  rw [Mat3.adj_mul_rev, Mat3.adj_mul_rev, Mat3.adj_transpose, ← Sym3.toMat3_adj,
    Mat3.adj_adj, Sym3.toMat3_det, Mat3.adj_scale, Sym3.toMat3_adj] at hAdj
  -- Multiply on left by dp.mat and on right by dp.mat.transpose!
  have hMulLR := congrArg (fun X => dp.mat.mul (X.mul dp.mat.transpose)) hAdj
  -- Simplify LHS: dp.mat * (dp.mat.adj * (det(B) * B * dp.mat.adjᵀ)) * dp.matᵀ = det(M_L)^2 * det(B) * B!
  have hLHS : dp.mat.mul
      (((dp.mat.adj.mul (Mat3.scale D.mat.det D.mat.toMat3)).mul dp.mat.adj.transpose).mul dp.mat.transpose) =
      Mat3.scale (dp.mat.det ^ 2 * D.mat.det) D.mat.toMat3 := by
    rw [Mat3.mul_scale, Mat3.scale_mul, Mat3.scale_mul, Mat3.mul_scale,
      Mat3.mul_assoc dp.mat.adj, Mat3.mul_assoc dp.mat.adj,
      ← Mat3.mul_assoc dp.mat dp.mat.adj, Mat3.mul_adj, Mat3.scale_mul, Mat3.one_mul,
      Mat3.mul_assoc D.mat.toMat3, Mat3.adj_transpose_mul_transpose, Mat3.mul_scale, Mat3.mul_one,
      Mat3.scale_scale, Mat3.scale_scale]
    congr 1; ring1
  have hRHS : dp.mat.mul ((Mat3.scale (dp.alpha ^ 2) (stdConicJ K).adj.toMat3).mul dp.mat.transpose) =
      Mat3.scale (dp.alpha ^ 2) (dp.mat.mul ((stdConicJ K).adj.toMat3.mul dp.mat.transpose)) := by
    rw [Mat3.scale_mul, Mat3.mul_scale]
  rw [hLHS, hRHS] at hMulLR
  -- Recall dp.det_sq_mul : dp.mat.det ^ 2 * D.dual.mat.det = -(2 * dp.alpha ^ 3), and D.dual.mat.det = D.mat.det ^ 2!
  have hDetML : dp.mat.det ^ 2 * D.mat.det ^ 2 = -(2 * dp.alpha ^ 3) := by
    have hD := dp.det_sq_mul
    unfold SmoothConic.dual at hD
    dsimp only at hD
    rw [Sym3.det_adj] at hD
    exact hD
  -- Multiply hMulLR by D.mat.det and replace dp.mat.det^2 * D.mat.det^2 = -2 * dp.alpha^3!
  have hScaledB : Mat3.scale (-(2 * dp.alpha ^ 3)) D.mat.toMat3 =
      Mat3.scale (dp.alpha ^ 2 * D.mat.det) (dp.mat.mul ((stdConicJ K).adj.toMat3.mul dp.mat.transpose)) := by
    have h1 := congrArg (Mat3.scale D.mat.det) hMulLR
    rw [Mat3.scale_scale, Mat3.scale_scale] at h1
    have hC1 : D.mat.det * (dp.mat.det ^ 2 * D.mat.det) = -(2 * dp.alpha ^ 3) := by
      calc D.mat.det * (dp.mat.det ^ 2 * D.mat.det) = dp.mat.det ^ 2 * D.mat.det ^ 2 := by ring1
        _ = -(2 * dp.alpha ^ 3) := hDetML
    rw [hC1, mul_comm D.mat.det (dp.alpha ^ 2)] at h1
    exact h1
  -- Divide out -2 * dp.alpha^3 ≠ 0 and check (stdConicJ K).adj = 2 • stdJPosInv K!
  have hJAdj : (stdConicJ K).adj = Sym3.scale 2 (stdJPosInv K) := by
    unfold stdConicJ Sym3.adj Sym3.scale stdJPosInv
    have h2i : (2 : K) * -(2 : K)⁻¹ = -1 := by
      calc (2 : K) * -(2 : K)⁻¹ = -(2 * (2 : K)⁻¹) := by ring1
        _ = -1 := by rw [ExplicitField.mul_inv_cancel 2 hTwo]
    exact Sym3.ext (by ring1) (by ring1) (by ring1) (by rw [h2i]; ring1) (by ring1) (by ring1)
  have hBMat : D.mat.toMat3 =
      Mat3.scale (-(D.mat.det / dp.alpha))
        (dp.mat.mul ((stdJPosInv K).toMat3.mul dp.mat.transpose)) := by
    have hDen : -(2 * dp.alpha ^ 3) ≠ 0 :=
      ExplicitField.neg_ne_zero_of_ne_zero
        (ExplicitField.mul_ne_zero hTwo (ExplicitField.pow_ne_zero_of_ne_zero dp.alpha_ne_zero 3))
    rw [hJAdj, Sym3.scale_toMat3, Mat3.scale_mul, Mat3.mul_scale, Mat3.scale_scale] at hScaledB
    have hCoef : (-(2 * dp.alpha ^ 3))⁻¹ * (dp.alpha ^ 2 * D.mat.det * 2) = -(D.mat.det / dp.alpha) := by
      apply ExplicitField.eq_of_mul_eq_mul_left hDen
      rw [← mul_assoc, ExplicitField.mul_inv_cancel _ hDen, one_mul]
      calc dp.alpha ^ 2 * D.mat.det * 2 = 2 * dp.alpha ^ 2 * (D.mat.det / dp.alpha * dp.alpha) := by
            rw [ExplicitField.div_mul_cancel _ dp.alpha_ne_zero]; ring1
        _ = -(2 * dp.alpha ^ 3) * -(D.mat.det / dp.alpha) := by ring1
    have h2 := congrArg (Mat3.scale (-(2 * dp.alpha ^ 3))⁻¹) hScaledB
    rw [Mat3.scale_scale, Mat3.scale_scale, show (-(2 * dp.alpha ^ 3))⁻¹ * -(2 * dp.alpha ^ 3) =
        -(2 * dp.alpha ^ 3) * (-(2 * dp.alpha ^ 3))⁻¹ from mul_comm _ _,
      ExplicitField.mul_inv_cancel _ hDen, hCoef] at h2
    have hOneS : ∀ M : Mat3 K, Mat3.scale 1 M = M := fun M => by
      unfold Mat3.scale
      exact Mat3.ext
        (Vec3.ext (by ring1) (by ring1) (by ring1))
        (Vec3.ext (by ring1) (by ring1) (by ring1))
        (Vec3.ext (by ring1) (by ring1) (by ring1))
    rw [hOneS] at h2
    exact h2
  -- Now conjugate both sides by cp.mat!
  have hToMat : (Sym3.congruence cp.mat D.mat).toMat3 =
      (Sym3.scale (-(D.mat.det / dp.alpha)) (gramOfIncidence (dp.mat.transpose.mul cp.mat))).toMat3 := by
    unfold gramOfIncidence
    rw [Sym3.congruence_toMat3, Sym3.scale_toMat3, Sym3.congruence_toMat3, hBMat]
    rw [Mat3.transpose_mul, show dp.mat.transpose.transpose = dp.mat from rfl,
      Mat3.scale_mul, Mat3.mul_scale, Mat3.mul_assoc, Mat3.mul_assoc, Mat3.mul_assoc]
  -- Extract Sym3 equality from Mat3 equality!
  exact Sym3.ext (congrArg Mat3.a00 hToMat) (congrArg Mat3.a01 hToMat) (congrArg Mat3.a02 hToMat)
    (congrArg Mat3.a11 hToMat) (congrArg Mat3.a12 hToMat) (congrArg Mat3.a22 hToMat)

/-- The incidence matrix `H = M_Lᵀ M_P` is always invertible (`H.det ≠ 0`). -/
theorem incidence_det_ne_zero (hTwo : (2 : K) ≠ 0) {C D : SmoothConic K}
    (cp : ConicParam C) (dp : ConicParam D.dual) :
    (dp.mat.transpose.mul cp.mat).det ≠ 0 := by
  rw [Mat3.det_mul, Mat3.det_transpose]
  exact ExplicitField.mul_ne_zero (dp.det_ne_zero hTwo) (cp.det_ne_zero hTwo)

/-- Exact relation between normalized pencil coefficients of `(C, D)` and those of `(J_pos, K_H)`
with scale factor `κ = α_P α_L / det(B)`. -/
theorem pencilA_eq_gram_scaled (hTwo : (2 : K) ≠ 0) {C D : SmoothConic K}
    (cp : ConicParam C) (dp : ConicParam D.dual) :
    let H := dp.mat.transpose.mul cp.mat
    let KH := gramOfIncidence H
    let κ := cp.alpha * dp.alpha / D.mat.det
    KH.det ≠ 0 ∧
      pencilA1 C D = κ * (pencilDelta1 (stdJPos K) KH / KH.det) ∧
      pencilA2 C D = κ ^ 2 * (pencilDelta2 (stdJPos K) KH / KH.det) ∧
      pencilA3 C D = κ ^ 3 * (pencilDelta3 (stdJPos K) KH / KH.det) := by
  set H := dp.mat.transpose.mul cp.mat
  set KH := gramOfIncidence H
  set κ := cp.alpha * dp.alpha / D.mat.det
  have hDetH : H.det ≠ 0 := incidence_det_ne_zero hTwo cp dp
  have hKHDet : KH.det = H.det ^ 2 * (stdJPosInv K).det :=
    pencilDelta0_congruence H (stdJPos K) (stdJPosInv K)
  have hJInvDet : (stdJPosInv K).det = (2 : K)⁻¹ := by
    unfold stdJPosInv Sym3.det; ring1
  have hKHNe : KH.det ≠ 0 := by
    rw [hKHDet, hJInvDet]
    exact ExplicitField.mul_ne_zero
      (ExplicitField.square_nonzero_of_nonzero hDetH)
      (ExplicitField.inv_ne_zero hTwo)
  have hCongA : Sym3.congruence cp.mat C.mat = Sym3.scale (-cp.alpha) (stdJPos K) := by
    unfold ConicParam.mat
    rw [cp.congruence_eq]
    unfold Sym3.scale stdConicJ stdJPos
    exact Sym3.ext (by ring1) (by ring1) (by ring1) (by ring1) (by ring1) (by ring1)
  have hCongB : Sym3.congruence cp.mat D.mat = Sym3.scale (-(D.mat.det / dp.alpha)) KH :=
    congruence_B_eq_gram hTwo cp dp
  set α := -cp.alpha
  set β := -(D.mat.det / dp.alpha)
  have hβNe : β ≠ 0 :=
    ExplicitField.neg_ne_zero_of_ne_zero (ExplicitField.div_ne_zero D.det_ne_zero dp.alpha_ne_zero)
  have hRatio : α / β = κ := by
    apply ExplicitField.eq_of_mul_eq_mul_right hβNe
    rw [ExplicitField.div_mul_cancel _ hβNe]
    dsimp only [α, β, κ]
    rw [ExplicitField.div_eq_mul_inv, ExplicitField.div_eq_mul_inv]
    calc -cp.alpha = -(cp.alpha * 1 * 1) := by ring1
      _ = -(cp.alpha * (dp.alpha * dp.alpha⁻¹) * (D.mat.det * D.mat.det⁻¹)) := by
            rw [ExplicitField.mul_inv_cancel _ dp.alpha_ne_zero,
              ExplicitField.mul_inv_cancel _ D.det_ne_zero]
      _ = (cp.alpha * dp.alpha * D.mat.det⁻¹) * -(D.mat.det * dp.alpha⁻¹) := by ring1
  have hDetCP : cp.mat.det ^ 2 ≠ 0 := ExplicitField.square_nonzero_of_nonzero (cp.det_ne_zero hTwo)
  have hD0 : cp.mat.det ^ 2 * D.mat.det = β ^ 3 * KH.det := by
    have h0 := pencilDelta0_congruence cp.mat C.mat D.mat
    rw [hCongA, hCongB, pencilDelta0_scale] at h0
    exact h0.symm
  have hD1 : cp.mat.det ^ 2 * pencilDelta1 C.mat D.mat = α * β ^ 2 * pencilDelta1 (stdJPos K) KH := by
    have h1 := pencilDelta1_congruence cp.mat C.mat D.mat
    rw [hCongA, hCongB, pencilDelta1_scale] at h1
    exact h1.symm
  have hD2 : cp.mat.det ^ 2 * pencilDelta2 C.mat D.mat = α ^ 2 * β * pencilDelta2 (stdJPos K) KH := by
    have h2 := pencilDelta2_congruence cp.mat C.mat D.mat
    rw [hCongA, hCongB, pencilDelta2_scale] at h2
    exact h2.symm
  have hD3 : cp.mat.det ^ 2 * pencilDelta3 C.mat D.mat = α ^ 3 * pencilDelta3 (stdJPos K) KH := by
    have h3 := pencilDelta3_congruence cp.mat C.mat D.mat
    rw [hCongA, hCongB, pencilDelta3_scale] at h3
    exact h3.symm
  have hDen0 : cp.mat.det ^ 2 * D.mat.det ≠ 0 := ExplicitField.mul_ne_zero hDetCP D.det_ne_zero
  have hαEq : α = κ * β := by rw [← hRatio, ExplicitField.div_mul_cancel _ hβNe]
  refine ⟨hKHNe, ?_, ?_, ?_⟩
  · unfold pencilA1
    apply ExplicitField.eq_of_mul_eq_mul_right hDen0
    calc pencilDelta1 C.mat D.mat / D.mat.det * (cp.mat.det ^ 2 * D.mat.det)
        = cp.mat.det ^ 2 * (pencilDelta1 C.mat D.mat / D.mat.det * D.mat.det) := by ring1
      _ = cp.mat.det ^ 2 * pencilDelta1 C.mat D.mat := by rw [ExplicitField.div_mul_cancel _ D.det_ne_zero]
      _ = α * β ^ 2 * pencilDelta1 (stdJPos K) KH := hD1
      _ = κ * β ^ 3 * (pencilDelta1 (stdJPos K) KH / KH.det * KH.det) := by
            rw [hαEq, ExplicitField.div_mul_cancel _ hKHNe]; ring1
      _ = κ * (pencilDelta1 (stdJPos K) KH / KH.det) * (β ^ 3 * KH.det) := by ring1
      _ = κ * (pencilDelta1 (stdJPos K) KH / KH.det) * (cp.mat.det ^ 2 * D.mat.det) := by rw [hD0]
  · unfold pencilA2
    apply ExplicitField.eq_of_mul_eq_mul_right hDen0
    calc pencilDelta2 C.mat D.mat / D.mat.det * (cp.mat.det ^ 2 * D.mat.det)
        = cp.mat.det ^ 2 * (pencilDelta2 C.mat D.mat / D.mat.det * D.mat.det) := by ring1
      _ = cp.mat.det ^ 2 * pencilDelta2 C.mat D.mat := by rw [ExplicitField.div_mul_cancel _ D.det_ne_zero]
      _ = α ^ 2 * β * pencilDelta2 (stdJPos K) KH := hD2
      _ = κ ^ 2 * β ^ 3 * (pencilDelta2 (stdJPos K) KH / KH.det * KH.det) := by
            rw [hαEq, ExplicitField.div_mul_cancel _ hKHNe]; ring1
      _ = κ ^ 2 * (pencilDelta2 (stdJPos K) KH / KH.det) * (β ^ 3 * KH.det) := by ring1
      _ = κ ^ 2 * (pencilDelta2 (stdJPos K) KH / KH.det) * (cp.mat.det ^ 2 * D.mat.det) := by rw [hD0]
  · unfold pencilA3
    apply ExplicitField.eq_of_mul_eq_mul_right hDen0
    calc pencilDelta3 C.mat D.mat / D.mat.det * (cp.mat.det ^ 2 * D.mat.det)
        = cp.mat.det ^ 2 * (pencilDelta3 C.mat D.mat / D.mat.det * D.mat.det) := by ring1
      _ = cp.mat.det ^ 2 * pencilDelta3 C.mat D.mat := by rw [ExplicitField.div_mul_cancel _ D.det_ne_zero]
      _ = α ^ 3 * pencilDelta3 (stdJPos K) KH := hD3
      _ = κ ^ 3 * β ^ 3 * (pencilDelta3 (stdJPos K) KH / KH.det * KH.det) := by
            rw [hαEq, ExplicitField.div_mul_cancel _ hKHNe]; ring1
      _ = κ ^ 3 * (pencilDelta3 (stdJPos K) KH / KH.det) * (β ^ 3 * KH.det) := by ring1
      _ = κ ^ 3 * (pencilDelta3 (stdJPos K) KH / KH.det) * (cp.mat.det ^ 2 * D.mat.det) := by rw [hD0]

/-- Transpose invariance of the Gram pencil coefficients: `Hᵀ` gives the exact same
`pencilDelta0/1/2/3` against `J_pos` as `H`. -/
theorem gram_transpose_pencilDelta_eq (hTwo : (2 : K) ≠ 0) (H : Mat3 K) :
    let KH := gramOfIncidence H
    let KHT := gramOfIncidence H.transpose
    KHT.det = KH.det ∧
      pencilDelta1 (stdJPos K) KHT = pencilDelta1 (stdJPos K) KH ∧
      pencilDelta2 (stdJPos K) KHT = pencilDelta2 (stdJPos K) KH := by
  -- Use congruence by M = J_pos⁻¹ · Hᵀ: Mᵀ J_pos M = H J_pos⁻¹ Hᵀ = KHT,
  -- and Mᵀ K_H M = H J_pos⁻¹ Hᵀ J_pos⁻¹ H J_pos⁻¹ Hᵀ!
  -- Even simpler: compute traces directly via cyclic property of matTrace!
  set KH := gramOfIncidence H
  set KHT := gramOfIncidence H.transpose
  have hDetEq : KHT.det = KH.det := by
    have h1 := pencilDelta0_congruence H (stdJPos K) (stdJPosInv K)
    have h2 := pencilDelta0_congruence H.transpose (stdJPos K) (stdJPosInv K)
    dsimp only [KH, KHT, gramOfIncidence]
    unfold pencilDelta0 at h1 h2
    rw [h1, h2, Mat3.det_transpose]
  have hD2Clean : pencilDelta2 (stdJPos K) KHT = pencilDelta2 (stdJPos K) KH := by
    have hJAdj : (stdJPos K).adj = Sym3.scale 2 (stdJPosInv K) := by
      unfold stdJPos Sym3.adj Sym3.scale stdJPosInv
      have h2i : (2 : K) * -(2 : K)⁻¹ = -1 := by
        calc (2 : K) * -(2 : K)⁻¹ = -(2 * (2 : K)⁻¹) := by ring1
          _ = -1 := by rw [ExplicitField.mul_inv_cancel 2 hTwo]
      exact Sym3.ext (by ring1) (by ring1) (by ring1) (by rw [h2i]; ring1) (by ring1) (by ring1)
    unfold pencilDelta2
    dsimp only [KH, KHT, gramOfIncidence]
    rw [← matTrace_toMat3_mul, ← matTrace_toMat3_mul, hJAdj, Sym3.scale_toMat3,
      Mat3.scale_mul, Mat3.scale_mul, matTrace_scale, matTrace_scale]
    congr 1
    rw [Sym3.congruence_toMat3, Sym3.congruence_toMat3]
    have hTT : H.transpose.transpose = H := rfl
    rw [hTT]
    set J := (stdJPosInv K).toMat3
    calc matTrace (J.mul (H.mul (J.mul H.transpose)))
        = matTrace ((J.mul H).mul (J.mul H.transpose)) := by rw [← Mat3.mul_assoc]
      _ = matTrace ((J.mul H.transpose).mul (J.mul H)) := matTrace_mul_comm _ _
      _ = matTrace (J.mul (H.transpose.mul (J.mul H))) := by rw [Mat3.mul_assoc]
  have hD1Clean : pencilDelta1 (stdJPos K) KHT = pencilDelta1 (stdJPos K) KH := by
    have hJInvAdj : (stdJPosInv K).adj = Sym3.scale ((2 : K)⁻¹) (stdJPos K) := by
      unfold stdJPosInv Sym3.adj Sym3.scale stdJPos
      have h2i : (2 : K)⁻¹ * -2 = -1 := by
        calc (2 : K)⁻¹ * -2 = -(2 * (2 : K)⁻¹) := by ring1
          _ = -1 := by rw [ExplicitField.mul_inv_cancel 2 hTwo]
      exact Sym3.ext (by ring1) (by ring1) (by ring1) (by rw [h2i]; ring1) (by ring1) (by ring1)
    unfold pencilDelta1
    dsimp only [KH, KHT, gramOfIncidence]
    rw [← matTrace_toMat3_mul, ← matTrace_toMat3_mul, ← Sym3.toMat3_adj, ← Sym3.toMat3_adj,
      Sym3.congruence_toMat3, Sym3.congruence_toMat3]
    have hTT : H.transpose.transpose = H := rfl
    rw [hTT, Mat3.adj_mul_rev, Mat3.adj_mul_rev, Mat3.adj_mul_rev, Mat3.adj_mul_rev,
      Mat3.adj_transpose, Sym3.toMat3_adj, hJInvAdj, Sym3.scale_toMat3,
      Mat3.mul_scale, Mat3.scale_mul, Mat3.mul_scale, Mat3.mul_scale, Mat3.scale_mul, Mat3.mul_scale,
      matTrace_scale, matTrace_scale]
    congr 1
    set J := (stdJPos K).toMat3
    set A := H.adj
    rw [Mat3.mul_assoc A.transpose, Mat3.mul_assoc A]
    calc matTrace (J.mul (A.transpose.mul (J.mul A)))
        = matTrace ((J.mul A.transpose).mul (J.mul A)) := by rw [← Mat3.mul_assoc]
      _ = matTrace ((J.mul A).mul (J.mul A.transpose)) := matTrace_mul_comm _ _
      _ = matTrace (J.mul (A.mul (J.mul A.transpose))) := by rw [Mat3.mul_assoc]
  exact ⟨hDetEq, hD1Clean, hD2Clean⟩

/-- **Smoothness forces `H₀₁ ≠ 0 ∨ H₁₀ ≠ 0`**: if `H₀₀ = H₀₁ = H₁₀ = 0`, then `det(τ J_pos + K_H)`
has a double root and `cubicDisc` vanishes, contradicting `PencilSmooth C D`. -/
theorem incidence_h01_or_h10_ne_zero [DecidableEq K] (hTwo : (2 : K) ≠ 0)
    {C D : SmoothConic K} (hSm : PencilSmooth C D)
    (cp : ConicParam C) (dp : ConicParam D.dual)
    (h00 : (dp.mat.transpose.mul cp.mat).a00 = 0) :
    (dp.mat.transpose.mul cp.mat).a01 ≠ 0 ∨ (dp.mat.transpose.mul cp.mat).a10 ≠ 0 := by
  set H := dp.mat.transpose.mul cp.mat
  by_cases h01 : H.a01 ≠ 0
  · exact Or.inl h01
  · by_cases h10 : H.a10 ≠ 0
    · exact Or.inr h10
    · exfalso
      have h01' : H.a01 = 0 := by
        by_cases h : H.a01 = 0
        · exact h
        · exact False.elim (h01 h)
      have h10' : H.a10 = 0 := by
        by_cases h : H.a10 = 0
        · exact h
        · exact False.elim (h10 h)
      rcases pencilA_eq_gram_scaled hTwo cp dp with ⟨hKHNe, hA1, hA2, hA3⟩
      set KH := gramOfIncidence H
      set κ := cp.alpha * dp.alpha / D.mat.det
      -- Compute cubicDisc of KH directly when H.a00 = H.a01 = H.a10 = 0!
      have hKH00 : KH.a00 = 0 := by
        unfold KH gramOfIncidence Sym3.congruence stdJPosInv Sym3.bform Sym3.mulVec Vec3.dot
        dsimp only [Mat3.a00, Mat3.a10] at h00 h10'
        dsimp only; rw [h00, h10']; ring1
      have hKH01 : KH.a01 = 0 := by
        unfold KH gramOfIncidence Sym3.congruence stdJPosInv Sym3.bform Sym3.mulVec Vec3.dot
        dsimp only [Mat3.a00, Mat3.a01, Mat3.a10] at h00 h01' h10'
        dsimp only; rw [h00, h01', h10']; ring1
      -- With KH.a00 = 0 and KH.a01 = 0:
      -- det(KH) = -KH.a02^2 * KH.a11, d1 = ..., d2 = ..., d3 = 2!
      -- Show cubicDisc (d2/d0) ((d1/d0)*(d3/d0)) ((d3/d0)^2) = 0!
      have hDisc0 : cubicDisc (pencilDelta2 (stdJPos K) KH / KH.det)
          ((pencilDelta1 (stdJPos K) KH / KH.det) * (pencilDelta3 (stdJPos K) KH / KH.det))
          ((pencilDelta3 (stdJPos K) KH / KH.det) ^ 2) = 0 := by
        -- Multiply by KH.det^6 ≠ 0 to clear all denominators!
        apply ExplicitField.eq_of_mul_eq_mul_right (ExplicitField.pow_ne_zero_of_ne_zero hKHNe 6)
        rw [zero_mul]
        set d0 := KH.det
        set d1 := pencilDelta1 (stdJPos K) KH
        set d2 := pencilDelta2 (stdJPos K) KH
        set d3 := pencilDelta3 (stdJPos K) KH
        have hClear :
            cubicDisc (d2 / d0) ((d1 / d0) * (d3 / d0)) ((d3 / d0) ^ 2) * d0 ^ 6 =
              d3 ^ 2 * (-4 * d2 ^ 3 * d0 + d2 ^ 2 * d1 ^ 2 + 18 * d2 * d1 * d3 * d0 -
                4 * d1 ^ 3 * d3 - 27 * d3 ^ 2 * d0 ^ 2) := by
          unfold cubicDisc
          have h1 : d1 / d0 * d0 = d1 := ExplicitField.div_mul_cancel _ hKHNe
          have h2 : d2 / d0 * d0 = d2 := ExplicitField.div_mul_cancel _ hKHNe
          have h3 : d3 / d0 * d0 = d3 := ExplicitField.div_mul_cancel _ hKHNe
          calc (-4 * (d2 / d0) ^ 3 * (d3 / d0) ^ 2 + (d2 / d0) ^ 2 * (d1 / d0 * (d3 / d0)) ^ 2 +
                  18 * (d2 / d0) * (d1 / d0 * (d3 / d0)) * (d3 / d0) ^ 2 -
                  4 * (d1 / d0 * (d3 / d0)) ^ 3 - 27 * ((d3 / d0) ^ 2) ^ 2) * d0 ^ 6
              = -4 * (d2 / d0 * d0) ^ 3 * (d3 / d0 * d0) ^ 2 * d0 +
                (d2 / d0 * d0) ^ 2 * (d1 / d0 * d0) ^ 2 * (d3 / d0 * d0) ^ 2 +
                18 * (d2 / d0 * d0) * (d1 / d0 * d0) * (d3 / d0 * d0) ^ 3 * d0 -
                4 * (d1 / d0 * d0) ^ 3 * (d3 / d0 * d0) ^ 3 -
                27 * (d3 / d0 * d0) ^ 4 * d0 ^ 2 := by ring1
            _ = -4 * d2 ^ 3 * d3 ^ 2 * d0 + d2 ^ 2 * d1 ^ 2 * d3 ^ 2 +
                18 * d2 * d1 * d3 ^ 3 * d0 - 4 * d1 ^ 3 * d3 ^ 3 - 27 * d3 ^ 4 * d0 ^ 2 := by
                rw [h1, h2, h3]
            _ = d3 ^ 2 * (-4 * d2 ^ 3 * d0 + d2 ^ 2 * d1 ^ 2 + 18 * d2 * d1 * d3 * d0 -
                4 * d1 ^ 3 * d3 - 27 * d3 ^ 2 * d0 ^ 2) := by ring1
        rw [hClear]
        -- When KH.a00 = KH.a01 = 0, d0, d1, d2, d3 are the coefficients of -(t + KH.a02)^2 (-2t + KH.a11)!
        have hd0 : d0 = -(KH.a02 ^ 2 * KH.a11) := by
          unfold d0 Sym3.det; rw [hKH00, hKH01]; ring1
        have hd1 : d1 = 2 * KH.a02 ^ 2 - 2 * KH.a02 * KH.a11 := by
          unfold d1 pencilDelta1 stdJPos symTrace Sym3.adj; rw [hKH00, hKH01]; ring1
        have hd2 : d2 = 4 * KH.a02 - KH.a11 := by
          unfold d2 pencilDelta2 stdJPos symTrace Sym3.adj; rw [hKH00, hKH01]; ring1
        have hd3 : d3 = 2 := by
          unfold d3 pencilDelta3 stdJPos Sym3.det; ring1
        rw [hd0, hd1, hd2, hd3]
        ring1
      apply hSm
      rw [hA1, hA2, hA3]
      have hSc : cubicDisc (κ ^ 2 * (pencilDelta2 (stdJPos K) KH / KH.det))
          (κ * (pencilDelta1 (stdJPos K) KH / KH.det) * (κ ^ 3 * (pencilDelta3 (stdJPos K) KH / KH.det)))
          ((κ ^ 3 * (pencilDelta3 (stdJPos K) KH / KH.det)) ^ 2) =
          κ ^ 12 * cubicDisc (pencilDelta2 (stdJPos K) KH / KH.det)
            ((pencilDelta1 (stdJPos K) KH / KH.det) * (pencilDelta3 (stdJPos K) KH / KH.det))
            ((pencilDelta3 (stdJPos K) KH / KH.det) ^ 2) := by
        unfold cubicDisc; ring1
      rw [hSc, hDisc0, mul_zero]

end

end Purelib.Geometry.Poncelet
