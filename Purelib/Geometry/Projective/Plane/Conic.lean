module

public import Mathlib.Algebra.Ring.Defs
public import Purelib.Algebra.Field.Embedding
public import Purelib.Algebra.Field.ExplicitField
import Purelib.Algebra.Group.Negation
public import Purelib.Curves.Plane.Conic.Basic
public import Purelib.Geometry.Projective.Plane.Basic
public import Purelib.LinearAlgebra.Coordinates3.Vector
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Smooth projective conics and point–line polarity in `ℙ²(K)`

Represents symmetric `3 × 3` matrices `Sym3 K` and smooth projective conics `SmoothConic K`
(`det ≠ 0`), proving exact polarity/duality (`SmoothConic.dual`, `tangentAt`, `contactPoint`),
the Lagrange–adjugate compound identity `qform (adj A) (u × v) = qform A u · qform A v - (bform A u v)²`,
`PGL₃(K)` congruence transport, field-embedding transport, and bridges from affine conics and
rational-quadrance circles.
-/

namespace Purelib.Geometry.Projective.Plane

open Purelib.Algebra.Field (ExplicitField Embedding)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vec3

open Purelib.Algebra.Group in
attribute [local instance high] Negation.subNegZeroMonoid

attribute [local instance high] SubNegMonoid.toNeg

public section

/-! ## Symmetric `3 × 3` matrices and quadratic forms -/

set_option genInjectivity false in
/-- An explicit symmetric `3 × 3` matrix over `K`, stored by its diagonal and upper off-diagonal entries. -/
structure Sym3 (K : Type*) where
  /-- Diagonal entries `(a00, a11, a22)`. -/
  diag : Vec3 K
  /-- Upper off-diagonal entries `(a01, a02, a12)`. -/
  off : Vec3 K
deriving DecidableEq

constructive_injectivity Sym3

namespace Sym3

/-- Diagonal entry `(0, 0)`. -/
abbrev a00 {K : Type*} (A : Sym3 K) : K := A.diag.t

/-- Off-diagonal entry `(0, 1) = (1, 0)`. -/
abbrev a01 {K : Type*} (A : Sym3 K) : K := A.off.t

/-- Off-diagonal entry `(0, 2) = (2, 0)`. -/
abbrev a02 {K : Type*} (A : Sym3 K) : K := A.off.r

/-- Diagonal entry `(1, 1)`. -/
abbrev a11 {K : Type*} (A : Sym3 K) : K := A.diag.r

/-- Off-diagonal entry `(1, 2) = (2, 1)`. -/
abbrev a12 {K : Type*} (A : Sym3 K) : K := A.off.s

/-- Diagonal entry `(2, 2)`. -/
abbrev a22 {K : Type*} (A : Sym3 K) : K := A.diag.s

/-- Extensionality for symmetric `3 × 3` matrices from all six upper-triangular entries. -/
@[ext] theorem ext {K : Type*} {A B : Sym3 K}
    (h00 : A.a00 = B.a00) (h01 : A.a01 = B.a01) (h02 : A.a02 = B.a02)
    (h11 : A.a11 = B.a11) (h12 : A.a12 = B.a12) (h22 : A.a22 = B.a22) : A = B := by
  cases A with
  | mk dA oA =>
    cases B with
    | mk dB oB =>
      cases dA; cases dB; cases oA; cases oB
      cases h00; cases h01; cases h02; cases h11; cases h12; cases h22
      rfl

variable {K : Type*} [ExplicitField K]

/-- View a symmetric `3 × 3` matrix as a general `Mat3 K`. -/
@[expose] def toMat3 (A : Sym3 K) : Mat3 K :=
  ⟨⟨A.a00, A.a01, A.a02⟩, ⟨A.a01, A.a11, A.a12⟩, ⟨A.a02, A.a12, A.a22⟩⟩

/-- Symmetric scalar multiplication `c · A`. -/
@[expose] def scale (c : K) (A : Sym3 K) : Sym3 K :=
  ⟨⟨c * A.a00, c * A.a11, c * A.a22⟩, ⟨c * A.a01, c * A.a02, c * A.a12⟩⟩

/-- Symmetric linear combination `t · A + B` (pencil of conics). -/
@[expose] def pencil (t : K) (A B : Sym3 K) : Sym3 K :=
  ⟨⟨t * A.a00 + B.a00, t * A.a11 + B.a11, t * A.a22 + B.a22⟩,
   ⟨t * A.a01 + B.a01, t * A.a02 + B.a02, t * A.a12 + B.a12⟩⟩

/-- Matrix–vector product `A v`. -/
@[expose] def mulVec (A : Sym3 K) (v : Vec3 K) : Vec3 K :=
  ⟨A.a00 * v.t + A.a01 * v.r + A.a02 * v.s,
   A.a01 * v.t + A.a11 * v.r + A.a12 * v.s,
   A.a02 * v.t + A.a12 * v.r + A.a22 * v.s⟩

/-- Associated symmetric bilinear form `uᵀ A v`. -/
@[expose] def bform (A : Sym3 K) (u v : Vec3 K) : K :=
  Vec3.dot u (A.mulVec v)

/-- Associated quadratic form `vᵀ A v`. -/
@[expose] def qform (A : Sym3 K) (v : Vec3 K) : K :=
  A.bform v v

/-- Exact determinant of a symmetric `3 × 3` matrix. -/
@[expose] def det (A : Sym3 K) : K :=
  A.a00 * (A.a11 * A.a22 - A.a12 * A.a12) -
    A.a01 * (A.a01 * A.a22 - A.a12 * A.a02) +
    A.a02 * (A.a01 * A.a12 - A.a11 * A.a02)

/-- Symmetric classical adjugate matrix `adj(A)`. -/
@[expose] def adj (A : Sym3 K) : Sym3 K :=
  ⟨⟨A.a11 * A.a22 - A.a12 * A.a12,
    A.a00 * A.a22 - A.a02 * A.a02,
    A.a00 * A.a11 - A.a01 * A.a01⟩,
   ⟨A.a02 * A.a12 - A.a01 * A.a22,
    A.a01 * A.a12 - A.a02 * A.a11,
    A.a02 * A.a01 - A.a00 * A.a12⟩⟩

/-- Symmetric congruence pullback `Mᵀ A M` of a symmetric matrix `A` along `M : Mat3 K`. -/
@[expose] def congruence (M : Mat3 K) (A : Sym3 K) : Sym3 K :=
  let c0 : Vec3 K := ⟨M.row0.t, M.row1.t, M.row2.t⟩
  let c1 : Vec3 K := ⟨M.row0.r, M.row1.r, M.row2.r⟩
  let c2 : Vec3 K := ⟨M.row0.s, M.row1.s, M.row2.s⟩
  ⟨⟨A.bform c0 c0, A.bform c1 c1, A.bform c2 c2⟩,
   ⟨A.bform c0 c1, A.bform c0 c2, A.bform c1 c2⟩⟩

/-- `A.toMat3.det = A.det`. -/
theorem toMat3_det (A : Sym3 K) : A.toMat3.det = A.det := by
  unfold toMat3 Mat3.det det; ring1

/-- `A.toMat3.adj = A.adj.toMat3`. -/
theorem toMat3_adj (A : Sym3 K) : A.toMat3.adj = A.adj.toMat3 := by
  unfold toMat3 Mat3.adj adj
  exact Mat3.ext
    (Vec3.ext (by ring1) (by ring1) (by ring1))
    (Vec3.ext (by ring1) (by ring1) (by ring1))
    (Vec3.ext (by ring1) (by ring1) (by ring1))

/-- `A.toMat3.mulVec v = A.mulVec v`. -/
theorem toMat3_mulVec (A : Sym3 K) (v : Vec3 K) : A.toMat3.mulVec v = A.mulVec v := rfl

/-- Symmetry of the bilinear form `uᵀ A v = vᵀ A u`. -/
theorem bform_symm (A : Sym3 K) (u v : Vec3 K) : A.bform u v = A.bform v u := by
  unfold bform Vec3.dot mulVec; ring1

/-- Left scaling of `bform`. -/
theorem bform_scale_left (A : Sym3 K) (c : K) (u v : Vec3 K) :
    A.bform (Vec3.scale c u) v = c * A.bform u v := by
  unfold bform Vec3.dot Vec3.scale mulVec; ring1

/-- Right scaling of `bform`. -/
theorem bform_scale_right (A : Sym3 K) (c : K) (u v : Vec3 K) :
    A.bform u (Vec3.scale c v) = c * A.bform u v := by
  unfold bform Vec3.dot Vec3.scale mulVec; ring1

/-- Left additivity of `bform`. -/
theorem bform_add_left (A : Sym3 K) (u₁ u₂ v : Vec3 K) :
    A.bform (Vec3.add u₁ u₂) v = A.bform u₁ v + A.bform u₂ v := by
  unfold bform Vec3.dot Vec3.add mulVec; ring1

/-- Quadratic scaling `qform A (c • v) = c² · qform A v`. -/
theorem qform_scale (A : Sym3 K) (c : K) (v : Vec3 K) :
    A.qform (Vec3.scale c v) = c ^ 2 * A.qform v := by
  unfold qform bform Vec3.dot Vec3.scale mulVec; ring1

/-- Quadratic expansion `qform A (a u + b v)`. -/
theorem qform_linear_comb (A : Sym3 K) (a b : K) (u v : Vec3 K) :
    A.qform (Vec3.add (Vec3.scale a u) (Vec3.scale b v)) =
      a ^ 2 * A.qform u + 2 * a * b * A.bform u v + b ^ 2 * A.qform v := by
  unfold qform bform Vec3.dot Vec3.add Vec3.scale mulVec; ring1

/-- Quadratic expansion `qform A (a u - b v)`. -/
theorem qform_sub_comb (A : Sym3 K) (a b : K) (u v : Vec3 K) :
    A.qform (Vec3.sub (Vec3.scale a u) (Vec3.scale b v)) =
      a ^ 2 * A.qform u - 2 * a * b * A.bform u v + b ^ 2 * A.qform v := by
  unfold qform bform Vec3.dot Vec3.sub Vec3.scale mulVec; ring1

/-- Scaling linearity of `mulVec`. -/
theorem mulVec_scale (A : Sym3 K) (c : K) (v : Vec3 K) :
    A.mulVec (Vec3.scale c v) = Vec3.scale c (A.mulVec v) := by
  unfold mulVec Vec3.scale
  exact Vec3.ext (by ring1) (by ring1) (by ring1)

/-- Subtraction linearity of `mulVec`. -/
theorem mulVec_sub (A : Sym3 K) (u v : Vec3 K) :
    A.mulVec (Vec3.sub u v) = Vec3.sub (A.mulVec u) (A.mulVec v) := by
  unfold mulVec Vec3.sub
  exact Vec3.ext (by ring1) (by ring1) (by ring1)

/-- Compound-matrix identity `(A u) × (A v) = adj(A) (u × v)`. -/
theorem cross_mulVec (A : Sym3 K) (u v : Vec3 K) :
    Vec3.cross (A.mulVec u) (A.mulVec v) = A.adj.mulVec (Vec3.cross u v) := by
  unfold mulVec adj Vec3.cross
  exact Vec3.ext (by ring1) (by ring1) (by ring1)

/-- `scale 1 A = A`. -/
theorem scale_one (A : Sym3 K) : scale 1 A = A := by
  unfold scale
  exact Sym3.ext (by ring1) (by ring1) (by ring1) (by ring1) (by ring1) (by ring1)

/-- `(scale c A).toMat3 = Mat3.scale c A.toMat3`. -/
theorem scale_toMat3 (c : K) (A : Sym3 K) :
    (scale c A).toMat3 = Mat3.scale c A.toMat3 := by
  unfold scale toMat3 Mat3.scale
  rfl

/-- `A (adj(A) v) = det(A) · v`. -/
theorem mulVec_adj_mulVec (A : Sym3 K) (v : Vec3 K) :
    A.mulVec (A.adj.mulVec v) = Vec3.scale A.det v := by
  unfold mulVec adj det Vec3.scale
  exact Vec3.ext (by ring1) (by ring1) (by ring1)

/-- `adj(A) (A v) = det(A) · v`. -/
theorem adj_mulVec_mulVec (A : Sym3 K) (v : Vec3 K) :
    A.adj.mulVec (A.mulVec v) = Vec3.scale A.det v := by
  unfold mulVec adj det Vec3.scale
  exact Vec3.ext (by ring1) (by ring1) (by ring1)

/-- `det(adj(A)) = det(A)²`. -/
theorem det_adj (A : Sym3 K) : A.adj.det = A.det ^ 2 := by
  unfold adj det; ring1

/-- `adj(adj(A)) = det(A) · A`. -/
theorem adj_adj (A : Sym3 K) : A.adj.adj = scale A.det A := by
  unfold adj det scale
  exact Sym3.ext (by ring1) (by ring1) (by ring1) (by ring1) (by ring1) (by ring1)

/-- `qform (adj A) (A v) = det(A) · qform A v`. -/
theorem qform_adj_mulVec (A : Sym3 K) (v : Vec3 K) :
    A.adj.qform (A.mulVec v) = A.det * A.qform v := by
  unfold qform bform
  rw [adj_mulVec_mulVec, dot_scale_right, Vec3.dot_comm]

/-- `qform A (adj(A) u) = det(A) · qform (adj A) u`. -/
theorem qform_mulVec_adj (A : Sym3 K) (u : Vec3 K) :
    A.qform (A.adj.mulVec u) = A.det * A.adj.qform u := by
  unfold qform bform
  rw [mulVec_adj_mulVec, dot_scale_right, Vec3.dot_comm]

/-- **Lagrange–adjugate compound-matrix identity**:
`(u × v)ᵀ adj(A) (u × v) = (uᵀ A u)(vᵀ A v) - (uᵀ A v)²`. -/
theorem qform_adj_cross (A : Sym3 K) (u v : Vec3 K) :
    A.adj.qform (Vec3.cross u v) = A.qform u * A.qform v - (A.bform u v) ^ 2 := by
  unfold qform bform adj Vec3.cross Vec3.dot mulVec
  ring1

/-- `congruence M A` represents `Mᵀ A M` as a `Mat3 K`. -/
theorem congruence_toMat3 (M : Mat3 K) (A : Sym3 K) :
    (congruence M A).toMat3 = M.transpose.mul (A.toMat3.mul M) := by
  unfold congruence toMat3 bform Vec3.dot mulVec Mat3.transpose Mat3.mul
  exact Mat3.ext
    (Vec3.ext (by ring1) (by ring1) (by ring1))
    (Vec3.ext (by ring1) (by ring1) (by ring1))
    (Vec3.ext (by ring1) (by ring1) (by ring1))

/-- Action of a congruence matrix on a vector: `(Mᵀ A M) v = Mᵀ (A (M v))`. -/
theorem congruence_mulVec (M : Mat3 K) (A : Sym3 K) (v : Vec3 K) :
    (congruence M A).mulVec v = M.transpose.mulVec (A.mulVec (M.mulVec v)) := by
  rw [← toMat3_mulVec, congruence_toMat3, Mat3.mulVec_mul, Mat3.mulVec_mul, toMat3_mulVec]

/-- `det(Mᵀ A M) = det(M)² · det(A)`. -/
theorem det_congruence (M : Mat3 K) (A : Sym3 K) :
    (congruence M A).det = M.det ^ 2 * A.det := by
  rw [← toMat3_det, congruence_toMat3, Mat3.det_mul, Mat3.det_mul,
    Mat3.det_transpose, toMat3_det]
  ring1

/-- Quadratic form of a congruence pullback: `vᵀ (Mᵀ A M) v = (M v)ᵀ A (M v)`. -/
theorem qform_congruence (M : Mat3 K) (A : Sym3 K) (v : Vec3 K) :
    (congruence M A).qform v = A.qform (M.mulVec v) := by
  unfold congruence qform bform Vec3.dot mulVec Mat3.mulVec
  ring1

/-- Bilinear form of a congruence pullback: `uᵀ (Mᵀ A M) v = (M u)ᵀ A (M v)`. -/
theorem bform_congruence (M : Mat3 K) (A : Sym3 K) (u v : Vec3 K) :
    (congruence M A).bform u v = A.bform (M.mulVec u) (M.mulVec v) := by
  unfold congruence bform Vec3.dot mulVec Mat3.mulVec
  ring1

/-- Adjugate of a congruence pullback: `adj(Mᵀ A M) = (adj M) (adj A) (adj M)ᵀ`. -/
theorem adj_congruence (M : Mat3 K) (A : Sym3 K) :
    (congruence M A).adj = congruence M.adj.transpose A.adj := by
  have hM : (congruence M A).adj.toMat3 = (congruence M.adj.transpose A.adj).toMat3 := by
    rw [← toMat3_adj, congruence_toMat3, Mat3.adj_mul_rev, Mat3.adj_mul_rev,
      Mat3.adj_transpose, toMat3_adj, congruence_toMat3]
    have hTT : M.adj.transpose.transpose = M.adj := by
      unfold Mat3.transpose; exact Mat3.ext rfl rfl rfl
    rw [hTT]
    unfold Mat3.mul
    exact Mat3.ext
      (Vec3.ext (by ring1) (by ring1) (by ring1))
      (Vec3.ext (by ring1) (by ring1) (by ring1))
      (Vec3.ext (by ring1) (by ring1) (by ring1))
  exact Sym3.ext
    (congrArg Mat3.a00 hM) (congrArg Mat3.a01 hM) (congrArg Mat3.a02 hM)
    (congrArg Mat3.a11 hM) (congrArg Mat3.a12 hM) (congrArg Mat3.a22 hM)

/-- Nonzero determinant implies `A v ≠ 0` for every nonzero `v`. -/
theorem mulVec_ne_zero {A : Sym3 K} (hDet : A.det ≠ 0) {v : Vec3 K} (hv : v ≠ Vec3.zero) :
    A.mulVec v ≠ Vec3.zero := by
  rw [← toMat3_mulVec]
  exact Mat3.mulVec_ne_zero (by rw [toMat3_det]; exact hDet) hv

/-- Map a symmetric `3 × 3` matrix along a field embedding `φ : Embedding K L`. -/
@[expose] def map {L : Type*} [DecidableEq K] [ExplicitField L] [DecidableEq L]
    (φ : Embedding K L) (A : Sym3 K) : Sym3 L :=
  ⟨⟨φ.toFun A.a00, φ.toFun A.a11, φ.toFun A.a22⟩,
   ⟨φ.toFun A.a01, φ.toFun A.a02, φ.toFun A.a12⟩⟩

/-- `Sym3.map` preserves `det`. -/
theorem map_det {L : Type*} [DecidableEq K] [ExplicitField L] [DecidableEq L]
    (φ : Embedding K L) (A : Sym3 K) :
    (A.map φ).det = φ.toFun A.det := by
  unfold map det
  dsimp only [a00, a11, a22, a01, a02, a12]
  rw [φ.map_add, φ.map_sub, φ.map_mul, φ.map_mul, φ.map_mul,
    φ.map_sub, φ.map_sub, φ.map_sub,
    φ.map_mul, φ.map_mul, φ.map_mul, φ.map_mul, φ.map_mul, φ.map_mul]

/-- `Sym3.map` preserves `adj`. -/
theorem map_adj {L : Type*} [DecidableEq K] [ExplicitField L] [DecidableEq L]
    (φ : Embedding K L) (A : Sym3 K) :
    (A.map φ).adj = A.adj.map φ := by
  unfold map adj
  exact Sym3.ext
    (by dsimp only [a00, a11, a22, a01, a02, a12]; rw [φ.map_sub, φ.map_mul, φ.map_mul])
    (by dsimp only [a00, a11, a22, a01, a02, a12]; rw [φ.map_sub, φ.map_mul, φ.map_mul])
    (by dsimp only [a00, a11, a22, a01, a02, a12]; rw [φ.map_sub, φ.map_mul, φ.map_mul])
    (by dsimp only [a00, a11, a22, a01, a02, a12]; rw [φ.map_sub, φ.map_mul, φ.map_mul])
    (by dsimp only [a00, a11, a22, a01, a02, a12]; rw [φ.map_sub, φ.map_mul, φ.map_mul])
    (by dsimp only [a00, a11, a22, a01, a02, a12]; rw [φ.map_sub, φ.map_mul, φ.map_mul])

/-- `Sym3.map` preserves `mulVec`. -/
theorem map_mulVec {L : Type*} [DecidableEq K] [ExplicitField L] [DecidableEq L]
    (φ : Embedding K L) (A : Sym3 K) (v : Vec3 K) :
    (A.map φ).mulVec (mapVec φ v) = mapVec φ (A.mulVec v) := by
  unfold map mulVec mapVec
  exact Vec3.ext
    (by dsimp only; rw [φ.map_add, φ.map_add, φ.map_mul, φ.map_mul, φ.map_mul])
    (by dsimp only; rw [φ.map_add, φ.map_add, φ.map_mul, φ.map_mul, φ.map_mul])
    (by dsimp only; rw [φ.map_add, φ.map_add, φ.map_mul, φ.map_mul, φ.map_mul])

/-- `Sym3.map` preserves `bform`. -/
theorem map_bform {L : Type*} [DecidableEq K] [ExplicitField L] [DecidableEq L]
    (φ : Embedding K L) (A : Sym3 K) (u v : Vec3 K) :
    (A.map φ).bform (mapVec φ u) (mapVec φ v) = φ.toFun (A.bform u v) := by
  unfold bform
  rw [map_mulVec, mapVec_dot]

/-- `Sym3.map` preserves `qform`. -/
theorem map_qform {L : Type*} [DecidableEq K] [ExplicitField L] [DecidableEq L]
    (φ : Embedding K L) (A : Sym3 K) (v : Vec3 K) :
    (A.map φ).qform (mapVec φ v) = φ.toFun (A.qform v) :=
  map_bform φ A v v

end Sym3

/-! ## Smooth projective conics, duality, tangency, and bridges -/

set_option genInjectivity false in
/-- A smooth (nondegenerate) projective conic `vᵀ A v = 0` in `ℙ²(K)`. -/
@[ext]
structure SmoothConic (K : Type*) [ExplicitField K] where
  /-- Symmetric `3 × 3` matrix defining the conic. -/ mat : Sym3 K
  /-- Nonzero determinant witness certifying smoothness. -/ det_ne_zero : mat.det ≠ 0

constructive_injectivity SmoothConic

namespace SmoothConic

variable {K : Type*} [ExplicitField K]

/-- Point incidence `P ∈ C` (`Pᵀ A P = 0`). -/
@[expose] def contains (C : SmoothConic K) (P : P2Point K) : Prop :=
  C.mat.qform P.coords = 0

/-- Point incidence is invariant under projective equality. -/
theorem contains_congr (C : SmoothConic K) {P Q : P2Point K} (h : P.Eq Q) :
    C.contains P ↔ C.contains Q := by
  rcases h with ⟨c, hc, hEq⟩
  unfold contains
  rw [hEq, Sym3.qform_scale]
  constructor
  · intro h0; exact ExplicitField.eq_zero_of_mul_eq_zero_left
      (ExplicitField.square_nonzero_of_nonzero hc) h0
  · intro h0; rw [h0, mul_zero]

/-- The dual (line) conic `C*` defined by the adjugate matrix `adj(A)`. -/
@[expose] def dual (C : SmoothConic K) : SmoothConic K :=
  ⟨C.mat.adj, by rw [Sym3.det_adj]; exact ExplicitField.square_nonzero_of_nonzero C.det_ne_zero⟩

/-- Line tangency `ℓ ∈ C*` (`ℓᵀ adj(A) ℓ = 0`). -/
@[expose] def isTangent (C : SmoothConic K) (ℓ : P2Line K) : Prop :=
  C.dual.contains ℓ.toDual

/-- Line tangency is invariant under projective equality. -/
theorem isTangent_congr (C : SmoothConic K) {ℓ₁ ℓ₂ : P2Line K} (h : ℓ₁.Eq ℓ₂) :
    C.isTangent ℓ₁ ↔ C.isTangent ℓ₂ :=
  C.dual.contains_congr h

/-- The polar line `A P` of a point `P` (the tangent line to `C` when `P ∈ C`). -/
@[expose] def polarLine (C : SmoothConic K) (P : P2Point K) : P2Line K :=
  ⟨C.mat.mulVec P.coords, Sym3.mulVec_ne_zero C.det_ne_zero P.nonzero⟩

/-- The pole point `adj(A) ℓ` of a line `ℓ` (the contact point on `C` when `ℓ` is tangent to `C`). -/
@[expose] def polePoint (C : SmoothConic K) (ℓ : P2Line K) : P2Point K :=
  ⟨C.mat.adj.mulVec ℓ.coords,
    Sym3.mulVec_ne_zero (by rw [Sym3.det_adj]; exact ExplicitField.square_nonzero_of_nonzero C.det_ne_zero)
      ℓ.nonzero⟩

/-- Polarity is an involution on points: `polePoint C (polarLine C P) ≃ₚ P`. -/
theorem polePoint_polarLine (C : SmoothConic K) (P : P2Point K) :
    (C.polePoint (C.polarLine P)).Eq P :=
  ⟨C.mat.det, C.det_ne_zero, C.mat.adj_mulVec_mulVec P.coords⟩

/-- Polarity is an involution on lines: `polarLine C (polePoint C ℓ) ≃ₚ ℓ`. -/
theorem polarLine_polePoint (C : SmoothConic K) (ℓ : P2Line K) :
    (C.polarLine (C.polePoint ℓ)).Eq ℓ :=
  ⟨C.mat.det, C.det_ne_zero, C.mat.mulVec_adj_mulVec ℓ.coords⟩

/-- When `P ∈ C`, its polar line passes through `P`. -/
theorem incident_polarLine_of_contains (C : SmoothConic K) {P : P2Point K} (hP : C.contains P) :
    Incident P (C.polarLine P) := hP

/-- When `P ∈ C`, its polar line is tangent to `C`. -/
theorem isTangent_polarLine_of_contains (C : SmoothConic K) {P : P2Point K} (hP : C.contains P) :
    C.isTangent (C.polarLine P) := by
  unfold isTangent dual contains polarLine P2Line.toDual
  dsimp only
  rw [Sym3.qform_adj_mulVec, hP, mul_zero]

/-- When `ℓ` is tangent to `C`, its pole (contact point) lies on `C`. -/
theorem contains_polePoint_of_isTangent (C : SmoothConic K) {ℓ : P2Line K} (hℓ : C.isTangent ℓ) :
    C.contains (C.polePoint ℓ) := by
  unfold contains polePoint
  unfold isTangent dual contains P2Line.toDual at hℓ
  dsimp only at hℓ ⊢
  rw [Sym3.qform_mulVec_adj, hℓ, mul_zero]

/-- When `ℓ` is tangent to `C`, its pole (contact point) lies on `ℓ`. -/
theorem incident_polePoint_of_isTangent (C : SmoothConic K) {ℓ : P2Line K} (hℓ : C.isTangent ℓ) :
    Incident (C.polePoint ℓ) ℓ := by
  unfold Incident polePoint
  dsimp only
  rw [Vec3.dot_comm]
  exact hℓ

/-- Pushforward of a smooth conic `C` under `g ∈ PGL₃(K)`: `(adj g)ᵀ A (adj g)`. -/
@[expose] def act (g : PGL3 K) (C : SmoothConic K) : SmoothConic K :=
  ⟨Sym3.congruence g.mat.adj C.mat, by
    rw [Sym3.det_congruence, Mat3.det_adj]
    exact ExplicitField.mul_ne_zero
      (ExplicitField.square_nonzero_of_nonzero
        (ExplicitField.square_nonzero_of_nonzero g.det_ne_zero))
      C.det_ne_zero⟩

/-- `PGL₃(K)` preserves point membership on a smooth conic. -/
theorem contains_act_iff (g : PGL3 K) (C : SmoothConic K) (P : P2Point K) :
    (C.act g).contains (g.actPoint P) ↔ C.contains P := by
  unfold contains act PGL3.actPoint
  dsimp only
  rw [Sym3.qform_congruence, ← Mat3.mulVec_mul, Mat3.adj_mul, Mat3.mulVec_scale_one,
    Sym3.qform_scale]
  constructor
  · intro h0
    exact ExplicitField.eq_zero_of_mul_eq_zero_left
      (ExplicitField.square_nonzero_of_nonzero g.det_ne_zero) h0
  · intro h0; rw [h0, mul_zero]

/-- `PGL₃(K)` preserves line tangency to a smooth conic. -/
theorem isTangent_act_iff (g : PGL3 K) (C : SmoothConic K) (ℓ : P2Line K) :
    (C.act g).isTangent (g.actLine ℓ) ↔ C.isTangent ℓ := by
  unfold isTangent dual contains act PGL3.actLine P2Line.toDual
  dsimp only
  rw [Sym3.adj_congruence, Sym3.qform_congruence, ← Mat3.mulVec_mul]
  have hProd : g.mat.adj.adj.transpose.mul g.mat.adj.transpose =
      Mat3.scale (g.mat.det ^ 2) Mat3.one := by
    rw [Mat3.adj_adj]
    have hT : (Mat3.scale g.mat.det g.mat).transpose = Mat3.scale g.mat.det g.mat.transpose := by
      unfold Mat3.scale Mat3.transpose
      exact Mat3.ext rfl rfl rfl
    rw [hT]
    have hMul : (Mat3.scale g.mat.det g.mat.transpose).mul g.mat.adj.transpose =
        Mat3.scale g.mat.det (g.mat.adj.mul g.mat).transpose := by
      unfold Mat3.scale Mat3.mul Mat3.transpose
      exact Mat3.ext
        (Vec3.ext (by ring1) (by ring1) (by ring1))
        (Vec3.ext (by ring1) (by ring1) (by ring1))
        (Vec3.ext (by ring1) (by ring1) (by ring1))
    rw [hMul, Mat3.adj_mul]
    unfold Mat3.scale Mat3.one Mat3.transpose
    exact Mat3.ext
      (Vec3.ext (by ring1) (by ring1) (by ring1))
      (Vec3.ext (by ring1) (by ring1) (by ring1))
      (Vec3.ext (by ring1) (by ring1) (by ring1))
  rw [hProd, Mat3.mulVec_scale_one, Sym3.qform_scale]
  have hPow : (g.mat.det ^ 2) ^ 2 ≠ 0 :=
    ExplicitField.square_nonzero_of_nonzero (ExplicitField.square_nonzero_of_nonzero g.det_ne_zero)
  constructor
  · intro h0; exact ExplicitField.eq_zero_of_mul_eq_zero_left hPow h0
  · intro h0; rw [h0, mul_zero]

/-- Map a smooth conic along a field embedding `φ : Embedding K L`. -/
@[expose] def map {L : Type*} [DecidableEq K] [ExplicitField L] [DecidableEq L]
    (φ : Embedding K L) (C : SmoothConic K) : SmoothConic L :=
  ⟨C.mat.map φ, by
    rw [Sym3.map_det]
    intro h0
    exact C.det_ne_zero ((φ.map_zero_iff C.mat.det).mp h0)⟩

/-- Field embeddings preserve point membership on a smooth conic. -/
theorem contains_map_iff {L : Type*} [DecidableEq K] [ExplicitField L] [DecidableEq L]
    (φ : Embedding K L) (C : SmoothConic K) (P : P2Point K) :
    (C.map φ).contains (P.map φ) ↔ C.contains P := by
  change (C.mat.map φ).qform (mapVec φ P.coords) = 0 ↔ C.mat.qform P.coords = 0
  rw [Sym3.map_qform]
  exact φ.map_zero_iff _

/-- Field embeddings commute with conic duality. -/
theorem dual_map {L : Type*} [DecidableEq K] [ExplicitField L] [DecidableEq L]
    (φ : Embedding K L) (C : SmoothConic K) :
    (C.map φ).dual = C.dual.map φ := by
  ext
  · exact congrArg Sym3.a00 (Sym3.map_adj φ C.mat)
  · exact congrArg Sym3.a01 (Sym3.map_adj φ C.mat)
  · exact congrArg Sym3.a02 (Sym3.map_adj φ C.mat)
  · exact congrArg Sym3.a11 (Sym3.map_adj φ C.mat)
  · exact congrArg Sym3.a12 (Sym3.map_adj φ C.mat)
  · exact congrArg Sym3.a22 (Sym3.map_adj φ C.mat)

/-- Field embeddings preserve line tangency. -/
theorem isTangent_map_iff {L : Type*} [DecidableEq K] [ExplicitField L] [DecidableEq L]
    (φ : Embedding K L) (C : SmoothConic K) (ℓ : P2Line K) :
    (C.map φ).isTangent (ℓ.map φ) ↔ C.isTangent ℓ := by
  unfold isTangent
  rw [dual_map]
  exact contains_map_iff φ C.dual ℓ.toDual

/-! ## Bridges to affine conics, quadrance circles, and diagonal conics -/

/-- Build a diagonal smooth conic `a x² + b y² + c z² = 0` (covering ellipses and hyperbolas). -/
@[expose] def ofDiagonal (a b c : K) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) : SmoothConic K :=
  ⟨⟨⟨a, b, c⟩, ⟨0, 0, 0⟩⟩, by
    have hDet : (⟨⟨a, b, c⟩, ⟨0, 0, 0⟩⟩ : Sym3 K).det = a * b * c := by
      unfold Sym3.det; ring1
    rw [hDet]
    exact ExplicitField.mul_ne_zero (ExplicitField.mul_ne_zero ha hb) hc⟩

/-- Build a smooth projective circle `(x - cx z)² + (y - cy z)² = Qr z²` from its center and
rational radius quadrance `Qr ≠ 0` (works even when `Qr` is a non-square in `K`). -/
@[expose] def ofCircleQuadrance (cx cy Qr : K) (hQr : Qr ≠ 0) : SmoothConic K :=
  ⟨⟨⟨1, 1, cx ^ 2 + cy ^ 2 - Qr⟩, ⟨0, -cx, -cy⟩⟩, by
    have hDet : (⟨⟨1, 1, cx ^ 2 + cy ^ 2 - Qr⟩, ⟨0, -cx, -cy⟩⟩ : Sym3 K).det = -Qr := by
      unfold Sym3.det; ring1
    rw [hDet]
    exact ExplicitField.neg_ne_zero_of_ne_zero hQr⟩

/-- Homogenize a displayed affine conic `Curves.Plane.Conic K` (`d x² + e x y + f y² + a x + b y + c = 0`)
into a smooth projective conic (multiplying by `2` to avoid division by `2`). -/
@[expose] def ofAffineConic (C : Curves.Plane.Conic K)
    (hDet : (⟨⟨2 * C.d, 2 * C.f, 2 * C.c⟩, ⟨C.e, C.a, C.b⟩⟩ : Sym3 K).det ≠ 0) : SmoothConic K :=
  ⟨⟨⟨2 * C.d, 2 * C.f, 2 * C.c⟩, ⟨C.e, C.a, C.b⟩⟩, hDet⟩

/-- Affine incidence `[x : y : 1] ∈ ofAffineConic C` agrees with `C.Contains ⟨x, y⟩` when `2 ≠ 0`. -/
theorem ofAffineConic_contains_iff (hTwo : (2 : K) ≠ 0) (C : Curves.Plane.Conic K)
    (hDet : (⟨⟨2 * C.d, 2 * C.f, 2 * C.c⟩, ⟨C.e, C.a, C.b⟩⟩ : Sym3 K).det ≠ 0)
    (x y : K) (hOne : (1 : K) ≠ 0) :
    (ofAffineConic C hDet).contains ⟨⟨x, y, 1⟩, fun h => hOne (congrArg Vec3.s h)⟩ ↔
      C.Contains ⟨x, y⟩ := by
  unfold contains ofAffineConic Curves.Plane.Conic.Contains Curves.Plane.Conic.evaluate
  dsimp only
  have hQ : (⟨⟨2 * C.d, 2 * C.f, 2 * C.c⟩, ⟨C.e, C.a, C.b⟩⟩ : Sym3 K).qform ⟨x, y, 1⟩ =
      2 * (C.d * x ^ 2 + C.e * x * y + C.f * y ^ 2 + C.a * x + C.b * y + C.c) := by
    unfold Sym3.qform Sym3.bform Vec3.dot Sym3.mulVec; ring1
  rw [hQ]
  constructor
  · intro h0; exact ExplicitField.eq_zero_of_mul_eq_zero_left hTwo h0
  · intro h0; rw [h0, mul_zero]

end SmoothConic

end

end Purelib.Geometry.Projective.Plane
