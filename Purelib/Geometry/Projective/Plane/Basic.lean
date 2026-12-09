module

public import Mathlib.Algebra.Ring.Defs
public import Purelib.Algebra.Field.Embedding
public import Purelib.Algebra.Field.ExplicitField
import Purelib.Algebra.Group.Negation
public import Purelib.LinearAlgebra.Coordinates3.Vector
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Quotient-free projective plane `ℙ²(K)` and `PGL₃(K)`

Represents projective points and lines over an explicit field `K` as displayed nonzero vectors in
`Coordinates3.Vec3 K`, with explicit nonzero scalar proportionality `ProjEq`, exact point–line
duality, constructive join/meet, `3 × 3` matrices `Mat3 K` with adjugate identities, and
denominator-free `PGL₃(K)` actions.
-/

namespace Purelib.Geometry.Projective.Plane

open Purelib.Algebra.Field (ExplicitField Embedding)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vec3

open Purelib.Algebra.Group in
attribute [local instance high] Negation.subNegZeroMonoid

attribute [local instance high] SubNegMonoid.toNeg

public section

/-! ## Scalar and vector helpers -/

section Helpers

variable {K : Type*} [ExplicitField K]

/-- A displayed `3`-vector is zero iff all three coordinates vanish. -/
theorem vec_eq_zero_iff (v : Vec3 K) :
    v = Vec3.zero ↔ v.t = 0 ∧ v.r = 0 ∧ v.s = 0 := by
  constructor
  · intro h; subst h; exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨ht, hr, hs⟩; exact Vec3.ext ht hr hs

/-- A nonzero `3`-vector has at least one nonzero coordinate. -/
theorem vec_ne_zero_cases [DecidableEq K] {v : Vec3 K} (hv : v ≠ Vec3.zero) :
    v.t ≠ 0 ∨ v.r ≠ 0 ∨ v.s ≠ 0 := by
  by_cases ht : v.t = 0
  · by_cases hr : v.r = 0
    · by_cases hs : v.s = 0
      · exact False.elim (hv (Vec3.ext ht hr hs))
      · exact Or.inr (Or.inr hs)
    · exact Or.inr (Or.inl hr)
  · exact Or.inl ht

/-- Scaling by a nonzero scalar preserves nonzeroness of a vector. -/
theorem scale_ne_zero {c : K} {v : Vec3 K} (hc : c ≠ 0) (hv : v ≠ Vec3.zero) :
    Vec3.scale c v ≠ Vec3.zero := by
  intro hZero
  apply hv
  have ht : c * v.t = 0 := congrArg Vec3.t hZero
  have hr : c * v.r = 0 := congrArg Vec3.r hZero
  have hs : c * v.s = 0 := congrArg Vec3.s hZero
  exact Vec3.ext
    (ExplicitField.eq_zero_of_mul_eq_zero_left hc ht)
    (ExplicitField.eq_zero_of_mul_eq_zero_left hc hr)
    (ExplicitField.eq_zero_of_mul_eq_zero_left hc hs)

/-- Scaling by `1` is the identity on `Vec3 K`. -/
theorem scale_one (v : Vec3 K) : Vec3.scale (1 : K) v = v :=
  Vec3.ext (one_mul v.t) (one_mul v.r) (one_mul v.s)

/-- Scaling by `0` produces `Vec3.zero`. -/
theorem scale_zero (v : Vec3 K) : Vec3.scale (0 : K) v = Vec3.zero :=
  Vec3.ext (zero_mul v.t) (zero_mul v.r) (zero_mul v.s)

/-- Left linearity of `dot` under scaling. -/
theorem dot_scale_left (c : K) (u v : Vec3 K) :
    Vec3.dot (Vec3.scale c u) v = c * Vec3.dot u v := by
  unfold Vec3.dot Vec3.scale
  ring1

/-- Right linearity of `dot` under scaling. -/
theorem dot_scale_right (c : K) (u v : Vec3 K) :
    Vec3.dot u (Vec3.scale c v) = c * Vec3.dot u v := by
  unfold Vec3.dot Vec3.scale
  ring1

/-- Left linearity of `cross` under scaling. -/
theorem cross_scale_left (c : K) (u v : Vec3 K) :
    Vec3.cross (Vec3.scale c u) v = Vec3.scale c (Vec3.cross u v) := by
  unfold Vec3.cross Vec3.scale
  exact Vec3.ext (by ring1) (by ring1) (by ring1)

/-- Right linearity of `cross` under scaling. -/
theorem cross_scale_right (c : K) (u v : Vec3 K) :
    Vec3.cross u (Vec3.scale c v) = Vec3.scale c (Vec3.cross u v) := by
  unfold Vec3.cross Vec3.scale
  exact Vec3.ext (by ring1) (by ring1) (by ring1)

/-- `u × v` is orthogonal to `u`. -/
theorem dot_left_cross (u v : Vec3 K) : Vec3.dot u (Vec3.cross u v) = 0 := by
  unfold Vec3.dot Vec3.cross
  ring1

/-- `u × v` is orthogonal to `v`. -/
theorem dot_right_cross (u v : Vec3 K) : Vec3.dot v (Vec3.cross u v) = 0 := by
  unfold Vec3.dot Vec3.cross
  ring1

/-- The cross product of any vector with itself is zero. -/
theorem cross_self (u : Vec3 K) : Vec3.cross u u = Vec3.zero := by
  unfold Vec3.cross Vec3.zero
  exact Vec3.ext (by ring1) (by ring1) (by ring1)

/-- Quotient-free projective proportionality of two `3`-vectors. -/
@[expose] def ProjEq (u v : Vec3 K) : Prop :=
  ∃ c : K, c ≠ 0 ∧ u = Vec3.scale c v

/-- Two nonzero vectors are projectively proportional iff their cross product vanishes. -/
theorem projEq_iff_cross_eq_zero [DecidableEq K] {u v : Vec3 K}
    (hu : u ≠ Vec3.zero) (hv : v ≠ Vec3.zero) :
    ProjEq u v ↔ Vec3.cross u v = Vec3.zero := by
  constructor
  · rintro ⟨c, _, hEq⟩
    rw [hEq, cross_scale_left, cross_self]
    exact Vec3.ext (mul_zero c) (mul_zero c) (mul_zero c)
  · intro hCross
    have hA := congrArg Vec3.t hCross
    have hB := congrArg Vec3.r hCross
    have hC := congrArg Vec3.s hCross
    unfold Vec3.cross Vec3.zero at hA hB hC
    dsimp only at hA hB hC
    rcases vec_ne_zero_cases hv with hvt | hvr | hvs
    · have hut : u.t ≠ 0 := by
        intro h0; apply hu
        have hr0 : u.r = 0 := ExplicitField.eq_zero_of_mul_eq_zero_left hvt (by
          calc v.t * u.r = v.r * u.t - (u.t * v.r - v.t * u.r) := by ring1
            _ = v.r * u.t - 0 := by rw [hC]
            _ = v.r * 0 - 0 := by rw [h0]
            _ = 0 := by ring1)
        have hs0 : u.s = 0 := ExplicitField.eq_zero_of_mul_eq_zero_left hvt (by
          calc v.t * u.s = v.s * u.t + (u.s * v.t - v.s * u.t) := by ring1
            _ = v.s * u.t + 0 := by rw [hB]
            _ = v.s * 0 + 0 := by rw [h0]
            _ = 0 := by ring1)
        exact Vec3.ext h0 hr0 hs0
      refine ⟨u.t / v.t, ExplicitField.div_ne_zero hut hvt, Vec3.ext ?_ ?_ ?_⟩
      · exact (ExplicitField.div_mul_cancel u.t hvt).symm
      · apply ExplicitField.eq_of_mul_eq_mul_right hvt
        calc u.r * v.t = u.t * v.r - (u.t * v.r - v.t * u.r) := by ring1
          _ = u.t * v.r - 0 := by rw [hC]
          _ = (u.t / v.t * v.t) * v.r := by rw [ExplicitField.div_mul_cancel u.t hvt]; ring1
          _ = (u.t / v.t * v.r) * v.t := by ring1
      · apply ExplicitField.eq_of_mul_eq_mul_right hvt
        calc u.s * v.t = u.t * v.s + (u.s * v.t - v.s * u.t) := by ring1
          _ = u.t * v.s + 0 := by rw [hB]
          _ = (u.t / v.t * v.t) * v.s := by rw [ExplicitField.div_mul_cancel u.t hvt]; ring1
          _ = (u.t / v.t * v.s) * v.t := by ring1
    · have hur : u.r ≠ 0 := by
        intro h0; apply hu
        have ht0 : u.t = 0 := ExplicitField.eq_zero_of_mul_eq_zero_left hvr (by
          calc v.r * u.t = v.t * u.r + (u.t * v.r - v.t * u.r) := by ring1
            _ = v.t * u.r + 0 := by rw [hC]
            _ = v.t * 0 + 0 := by rw [h0]
            _ = 0 := by ring1)
        have hs0 : u.s = 0 := ExplicitField.eq_zero_of_mul_eq_zero_left hvr (by
          calc v.r * u.s = v.s * u.r - (u.r * v.s - v.r * u.s) := by ring1
            _ = v.s * u.r - 0 := by rw [hA]
            _ = v.s * 0 - 0 := by rw [h0]
            _ = 0 := by ring1)
        exact Vec3.ext ht0 h0 hs0
      refine ⟨u.r / v.r, ExplicitField.div_ne_zero hur hvr, Vec3.ext ?_ ?_ ?_⟩
      · apply ExplicitField.eq_of_mul_eq_mul_right hvr
        calc u.t * v.r = u.r * v.t + (u.t * v.r - v.t * u.r) := by ring1
          _ = u.r * v.t + 0 := by rw [hC]
          _ = (u.r / v.r * v.r) * v.t := by rw [ExplicitField.div_mul_cancel u.r hvr]; ring1
          _ = (u.r / v.r * v.t) * v.r := by ring1
      · exact (ExplicitField.div_mul_cancel u.r hvr).symm
      · apply ExplicitField.eq_of_mul_eq_mul_right hvr
        calc u.s * v.r = u.r * v.s - (u.r * v.s - v.r * u.s) := by ring1
          _ = u.r * v.s - 0 := by rw [hA]
          _ = (u.r / v.r * v.r) * v.s := by rw [ExplicitField.div_mul_cancel u.r hvr]; ring1
          _ = (u.r / v.r * v.s) * v.r := by ring1
    · have hus : u.s ≠ 0 := by
        intro h0; apply hu
        have ht0 : u.t = 0 := ExplicitField.eq_zero_of_mul_eq_zero_left hvs (by
          calc v.s * u.t = v.t * u.s - (u.s * v.t - v.s * u.t) := by ring1
            _ = v.t * u.s - 0 := by rw [hB]
            _ = v.t * 0 - 0 := by rw [h0]
            _ = 0 := by ring1)
        have hr0 : u.r = 0 := ExplicitField.eq_zero_of_mul_eq_zero_left hvs (by
          calc v.s * u.r = v.r * u.s + (u.r * v.s - v.r * u.s) := by ring1
            _ = v.r * u.s + 0 := by rw [hA]
            _ = v.r * 0 + 0 := by rw [h0]
            _ = 0 := by ring1)
        exact Vec3.ext ht0 hr0 h0
      refine ⟨u.s / v.s, ExplicitField.div_ne_zero hus hvs, Vec3.ext ?_ ?_ ?_⟩
      · apply ExplicitField.eq_of_mul_eq_mul_right hvs
        calc u.t * v.s = u.s * v.t - (u.s * v.t - v.s * u.t) := by ring1
          _ = u.s * v.t - 0 := by rw [hB]
          _ = (u.s / v.s * v.s) * v.t := by rw [ExplicitField.div_mul_cancel u.s hvs]; ring1
          _ = (u.s / v.s * v.t) * v.s := by ring1
      · apply ExplicitField.eq_of_mul_eq_mul_right hvs
        calc u.r * v.s = u.s * v.r + (u.r * v.s - v.r * u.s) := by ring1
          _ = u.s * v.r + 0 := by rw [hA]
          _ = (u.s / v.s * v.s) * v.r := by rw [ExplicitField.div_mul_cancel u.s hvs]; ring1
          _ = (u.s / v.s * v.r) * v.s := by ring1
      · exact (ExplicitField.div_mul_cancel u.s hvs).symm

/-- A `3`-vector orthogonal to two non-proportional vectors is proportional to their cross product. -/
theorem projEq_cross_of_dot_zero [DecidableEq K] {u v w : Vec3 K}
    (hCross : Vec3.cross u v ≠ Vec3.zero) (hw : w ≠ Vec3.zero)
    (hu : Vec3.dot u w = 0) (hv : Vec3.dot v w = 0) :
    ProjEq w (Vec3.cross u v) := by
  apply (projEq_iff_cross_eq_zero hw hCross).mpr
  have h1 : Vec3.cross w (Vec3.cross u v) =
      Vec3.sub (Vec3.scale (Vec3.dot w v) u) (Vec3.scale (Vec3.dot w u) v) := by
    unfold Vec3.cross Vec3.sub Vec3.scale Vec3.dot
    exact Vec3.ext (by ring1) (by ring1) (by ring1)
  have hwu : Vec3.dot w u = 0 := (Vec3.dot_comm w u).trans hu
  have hwv : Vec3.dot w v = 0 := (Vec3.dot_comm w v).trans hv
  rw [h1, hwu, hwv, scale_zero, scale_zero]
  unfold Vec3.sub Vec3.zero
  exact Vec3.ext (by ring1) (by ring1) (by ring1)

/-- Reflexivity of `ProjEq` on any nonzero vector (supplies nontriviality `(1 : K) ≠ 0`). -/
theorem projEq_refl {u : Vec3 K} (hu : u ≠ Vec3.zero) : ProjEq u u := by
  have h1 : (1 : K) ≠ 0 := by
    intro h0
    apply hu
    have hZ : Vec3.scale (1 : K) u = Vec3.scale (0 : K) u := by rw [h0]
    rw [scale_one, scale_zero] at hZ
    exact hZ
  exact ⟨1, h1, (scale_one u).symm⟩

/-- Symmetry of `ProjEq`. -/
theorem projEq_symm {u v : Vec3 K} (h : ProjEq u v) : ProjEq v u := by
  rcases h with ⟨c, hc, hEq⟩
  refine ⟨c⁻¹, ExplicitField.inv_ne_zero hc, ?_⟩
  rw [hEq, Vec3.scale_scale, show c⁻¹ * c = c * c⁻¹ from mul_comm _ _,
    ExplicitField.mul_inv_cancel c hc, scale_one]

/-- Transitivity of `ProjEq`. -/
theorem projEq_trans {u v w : Vec3 K} (h1 : ProjEq u v) (h2 : ProjEq v w) : ProjEq u w := by
  rcases h1 with ⟨c₁, hc₁, hEq₁⟩
  rcases h2 with ⟨c₂, hc₂, hEq₂⟩
  refine ⟨c₁ * c₂, ExplicitField.mul_ne_zero hc₁ hc₂, ?_⟩
  rw [hEq₁, hEq₂, Vec3.scale_scale]

/-- Scaling by a nonzero scalar gives a projectively proportional vector. -/
theorem projEq_scale_left {c : K} (hc : c ≠ 0) (u : Vec3 K) :
    ProjEq (Vec3.scale c u) u :=
  ⟨c, hc, rfl⟩

/-- Constructively pick a standard basis vector `e_i` not orthogonal to a nonzero vector `v`. -/
@[expose] def pickNonPerpBasis [DecidableEq K] (v : Vec3 K) : Vec3 K :=
  if v.t ≠ 0 then ⟨1, 0, 0⟩
  else if v.r ≠ 0 then ⟨0, 1, 0⟩
  else ⟨0, 0, 1⟩

/-- `pickNonPerpBasis v` has nonzero dot product with any nonzero vector `v`. -/
theorem dot_pickNonPerpBasis_ne_zero [DecidableEq K] {v : Vec3 K} (hv : v ≠ Vec3.zero) :
    Vec3.dot v (pickNonPerpBasis v) ≠ 0 := by
  unfold pickNonPerpBasis
  by_cases ht : v.t ≠ 0
  · rw [ite_eq_left ht]
    unfold Vec3.dot; dsimp only
    have hEq : v.t * 1 + v.r * 0 + v.s * 0 = v.t := by ring1
    rw [hEq]; exact ht
  · rw [ite_eq_right ht]
    by_cases hr : v.r ≠ 0
    · rw [ite_eq_left hr]
      unfold Vec3.dot; dsimp only
      have hEq : v.t * 0 + v.r * 1 + v.s * 0 = v.r := by ring1
      rw [hEq]; exact hr
    · rw [ite_eq_right hr]
      unfold Vec3.dot; dsimp only
      have hEq : v.t * 0 + v.r * 0 + v.s * 1 = v.s := by ring1
      rw [hEq]
      rcases vec_ne_zero_cases hv with h1 | h2 | h3
      · exact False.elim (ht h1)
      · exact False.elim (hr h2)
      · exact h3

/-- Constructively pick a second vector `Q` orthogonal to `ℓ` and not proportional to `P`
(given nonzero `P, ℓ` with `P · ℓ = 0`). -/
@[expose] def pickLinePartner [DecidableEq K] (P ℓ : Vec3 K) : Vec3 K :=
  let w := pickNonPerpBasis P
  Vec3.cross w ℓ

/-- `pickLinePartner P ℓ` is orthogonal to `ℓ`. -/
theorem dot_pickLinePartner_eq_zero [DecidableEq K] (P ℓ : Vec3 K) :
    Vec3.dot (pickLinePartner P ℓ) ℓ = 0 := by
  unfold pickLinePartner
  rw [Vec3.dot_comm]
  exact dot_right_cross _ ℓ

/-- `pickLinePartner P ℓ` is not proportional to `P` whenever `P ≠ 0`, `ℓ ≠ 0`, and `P · ℓ = 0`. -/
theorem cross_pickLinePartner_ne_zero [DecidableEq K] {P ℓ : Vec3 K}
    (hP : P ≠ Vec3.zero) (hℓ : ℓ ≠ Vec3.zero) (hInc : Vec3.dot P ℓ = 0) :
    Vec3.cross P (pickLinePartner P ℓ) ≠ Vec3.zero := by
  unfold pickLinePartner
  have hTrip : Vec3.cross P (Vec3.cross (pickNonPerpBasis P) ℓ) =
      Vec3.sub (Vec3.scale (Vec3.dot P ℓ) (pickNonPerpBasis P))
        (Vec3.scale (Vec3.dot P (pickNonPerpBasis P)) ℓ) := by
    unfold Vec3.cross Vec3.sub Vec3.scale Vec3.dot
    exact Vec3.ext (by ring1) (by ring1) (by ring1)
  rw [hTrip, hInc, scale_zero]
  have hNeg : Vec3.sub Vec3.zero (Vec3.scale (Vec3.dot P (pickNonPerpBasis P)) ℓ) =
      Vec3.scale (-(Vec3.dot P (pickNonPerpBasis P))) ℓ := by
    unfold Vec3.sub Vec3.zero Vec3.scale
    exact Vec3.ext (by ring1) (by ring1) (by ring1)
  rw [hNeg]
  exact scale_ne_zero (ExplicitField.neg_ne_zero_of_ne_zero (dot_pickNonPerpBasis_ne_zero hP)) hℓ

/-- `pickLinePartner P ℓ` is nonzero whenever `P ≠ 0`, `ℓ ≠ 0`, and `P · ℓ = 0`. -/
theorem pickLinePartner_ne_zero [DecidableEq K] {P ℓ : Vec3 K}
    (hP : P ≠ Vec3.zero) (hℓ : ℓ ≠ Vec3.zero) (hInc : Vec3.dot P ℓ = 0) :
    pickLinePartner P ℓ ≠ Vec3.zero := by
  intro hZero
  apply cross_pickLinePartner_ne_zero hP hℓ hInc
  rw [hZero]
  unfold Vec3.cross Vec3.zero
  exact Vec3.ext (by ring1) (by ring1) (by ring1)

end Helpers

/-! ## Projective points, projective lines, incidence, join, and meet -/

set_option genInjectivity false in
/-- A projective point in `ℙ²(K)`, represented by a displayed nonzero `3`-vector. -/
@[ext]
structure P2Point (K : Type*) [ExplicitField K] where
  /-- Homogeneous coordinates of the point. -/ coords : Vec3 K
  /-- Nonzero witness for the homogeneous coordinates. -/ nonzero : coords ≠ Vec3.zero

constructive_injectivity P2Point

set_option genInjectivity false in
/-- A projective line in `ℙ²(K)`, represented by a displayed nonzero covector. -/
@[ext]
structure P2Line (K : Type*) [ExplicitField K] where
  /-- Homogeneous line coefficients `[a : b : c]` for `a x + b y + c z = 0`. -/ coords : Vec3 K
  /-- Nonzero witness for the line covector. -/ nonzero : coords ≠ Vec3.zero

constructive_injectivity P2Line

section ProjectiveOps

variable {K : Type*} [ExplicitField K]

/-- Projective equality of two points in `ℙ²(K)`. -/
@[expose] def P2Point.Eq (P Q : P2Point K) : Prop :=
  ProjEq P.coords Q.coords

/-- Projective equality of two lines in `ℙ²(K)`. -/
@[expose] def P2Line.Eq (ℓ₁ ℓ₂ : P2Line K) : Prop :=
  ProjEq ℓ₁.coords ℓ₂.coords

/-- Reflexivity of projective point equality. -/
theorem P2Point.Eq.refl (P : P2Point K) : P.Eq P :=
  projEq_refl P.nonzero

/-- Symmetry of projective point equality. -/
theorem P2Point.Eq.symm {P Q : P2Point K} (h : P.Eq Q) : Q.Eq P :=
  projEq_symm h

/-- Transitivity of projective point equality. -/
theorem P2Point.Eq.trans {P Q R : P2Point K} (h₁ : P.Eq Q) (h₂ : Q.Eq R) : P.Eq R :=
  projEq_trans h₁ h₂

/-- Reflexivity of projective line equality. -/
theorem P2Line.Eq.refl (ℓ : P2Line K) : ℓ.Eq ℓ :=
  projEq_refl ℓ.nonzero

/-- Symmetry of projective line equality. -/
theorem P2Line.Eq.symm {ℓ₁ ℓ₂ : P2Line K} (h : ℓ₁.Eq ℓ₂) : ℓ₂.Eq ℓ₁ :=
  projEq_symm h

/-- Transitivity of projective line equality. -/
theorem P2Line.Eq.trans {ℓ₁ ℓ₂ ℓ₃ : P2Line K} (h₁ : ℓ₁.Eq ℓ₂) (h₂ : ℓ₂.Eq ℓ₃) : ℓ₁.Eq ℓ₃ :=
  projEq_trans h₁ h₂

/-- Decidable check for projective point equality via vanishing cross product. -/
@[expose] def P2Point.beq [DecidableEq K] (P Q : P2Point K) : Bool :=
  if Vec3.cross P.coords Q.coords = Vec3.zero then true else false

/-- `P2Point.beq` decides `P2Point.Eq`. -/
theorem P2Point.beq_eq_true_iff [DecidableEq K] (P Q : P2Point K) :
    P.beq Q = true ↔ P.Eq Q := by
  unfold P2Point.beq
  refine Iff.trans ?_ (projEq_iff_cross_eq_zero P.nonzero Q.nonzero).symm
  by_cases h : Vec3.cross P.coords Q.coords = Vec3.zero
  · rw [ite_eq_left h]; exact ⟨fun _ => h, fun _ => rfl⟩
  · rw [ite_eq_right h]; exact ⟨fun hT => Bool.noConfusion hT, fun hEq => False.elim (h hEq)⟩

/-- Decidable check for projective line equality via vanishing cross product. -/
@[expose] def P2Line.beq [DecidableEq K] (ℓ₁ ℓ₂ : P2Line K) : Bool :=
  if Vec3.cross ℓ₁.coords ℓ₂.coords = Vec3.zero then true else false

/-- `P2Line.beq` decides `P2Line.Eq`. -/
theorem P2Line.beq_eq_true_iff [DecidableEq K] (ℓ₁ ℓ₂ : P2Line K) :
    ℓ₁.beq ℓ₂ = true ↔ ℓ₁.Eq ℓ₂ := by
  unfold P2Line.beq
  refine Iff.trans ?_ (projEq_iff_cross_eq_zero ℓ₁.nonzero ℓ₂.nonzero).symm
  by_cases h : Vec3.cross ℓ₁.coords ℓ₂.coords = Vec3.zero
  · rw [ite_eq_left h]; exact ⟨fun _ => h, fun _ => rfl⟩
  · rw [ite_eq_right h]; exact ⟨fun hT => Bool.noConfusion hT, fun hEq => False.elim (h hEq)⟩

/-- Projective point–line incidence `P ∈ ℓ` (`P · ℓ = 0`). -/
@[expose] def Incident (P : P2Point K) (ℓ : P2Line K) : Prop :=
  Vec3.dot P.coords ℓ.coords = 0

/-- Incidence is invariant under projective equivalence of both arguments. -/
theorem incident_congr {P₁ P₂ : P2Point K} {ℓ₁ ℓ₂ : P2Line K}
    (hP : P₁.Eq P₂) (hℓ : ℓ₁.Eq ℓ₂) : Incident P₁ ℓ₁ ↔ Incident P₂ ℓ₂ := by
  rcases hP with ⟨c, hc, hPEq⟩
  rcases hℓ with ⟨d, hd, hℓEq⟩
  unfold Incident
  rw [hPEq, hℓEq, dot_scale_left, dot_scale_right, ← mul_assoc]
  constructor
  · intro h0
    exact ExplicitField.eq_zero_of_mul_eq_zero_left (ExplicitField.mul_ne_zero hc hd) h0
  · intro h0
    rw [h0, mul_zero]

/-- Point-to-line duality view (reinterprets a point coordinate triple as a dual line). -/
@[expose] def P2Point.toDual (P : P2Point K) : P2Line K :=
  ⟨P.coords, P.nonzero⟩

/-- Line-to-point duality view (reinterprets a line covector triple as a dual point). -/
@[expose] def P2Line.toDual (ℓ : P2Line K) : P2Point K :=
  ⟨ℓ.coords, ℓ.nonzero⟩

/-- Incidence is symmetric under point–line duality. -/
theorem incident_dual_iff (P : P2Point K) (ℓ : P2Line K) :
    Incident ℓ.toDual P.toDual ↔ Incident P ℓ := by
  unfold Incident P2Line.toDual P2Point.toDual
  rw [Vec3.dot_comm]

/-- The unique projective line joining two projectively distinct points `P` and `Q`. -/
@[expose] def join [DecidableEq K] (P Q : P2Point K) (hNe : ¬ P.Eq Q) : P2Line K :=
  ⟨Vec3.cross P.coords Q.coords,
    fun h => hNe ((projEq_iff_cross_eq_zero P.nonzero Q.nonzero).mpr h)⟩

/-- `join P Q` contains `P`. -/
theorem incident_left_join [DecidableEq K] (P Q : P2Point K) (hNe : ¬ P.Eq Q) :
    Incident P (join P Q hNe) :=
  dot_left_cross P.coords Q.coords

/-- `join P Q` contains `Q`. -/
theorem incident_right_join [DecidableEq K] (P Q : P2Point K) (hNe : ¬ P.Eq Q) :
    Incident Q (join P Q hNe) :=
  dot_right_cross P.coords Q.coords

/-- Uniqueness of the line through two distinct points `P` and `Q`. -/
theorem eq_join_of_incident [DecidableEq K] {P Q : P2Point K} {ℓ : P2Line K}
    (hNe : ¬ P.Eq Q) (hP : Incident P ℓ) (hQ : Incident Q ℓ) :
    ℓ.Eq (join P Q hNe) :=
  projEq_cross_of_dot_zero
    (fun h => hNe ((projEq_iff_cross_eq_zero P.nonzero Q.nonzero).mpr h))
    ℓ.nonzero hP hQ

/-- The unique intersection point of two projectively distinct lines `ℓ₁` and `ℓ₂`. -/
@[expose] def meet [DecidableEq K] (ℓ₁ ℓ₂ : P2Line K) (hNe : ¬ ℓ₁.Eq ℓ₂) : P2Point K :=
  (join ℓ₁.toDual ℓ₂.toDual hNe).toDual

/-- `meet ℓ₁ ℓ₂` lies on `ℓ₁`. -/
theorem incident_meet_left [DecidableEq K] (ℓ₁ ℓ₂ : P2Line K) (hNe : ¬ ℓ₁.Eq ℓ₂) :
    Incident (meet ℓ₁ ℓ₂ hNe) ℓ₁ :=
  (incident_dual_iff (meet ℓ₁ ℓ₂ hNe) ℓ₁).mp (incident_left_join ℓ₁.toDual ℓ₂.toDual hNe)

/-- `meet ℓ₁ ℓ₂` lies on `ℓ₂`. -/
theorem incident_meet_right [DecidableEq K] (ℓ₁ ℓ₂ : P2Line K) (hNe : ¬ ℓ₁.Eq ℓ₂) :
    Incident (meet ℓ₁ ℓ₂ hNe) ℓ₂ :=
  (incident_dual_iff (meet ℓ₁ ℓ₂ hNe) ℓ₂).mp (incident_right_join ℓ₁.toDual ℓ₂.toDual hNe)

end ProjectiveOps

/-! ## Explicit `3 × 3` matrices and denominator-free `PGL₃(K)` actions -/

set_option genInjectivity false in
/-- An explicit `3 × 3` matrix over `K`, stored as three row vectors. -/
@[ext]
structure Mat3 (K : Type*) where
  /-- First row `(a₀₀, a₀₁, a₀₂)`. -/ row0 : Vec3 K
  /-- Second row `(a₁₀, a₁₁, a₁₂)`. -/ row1 : Vec3 K
  /-- Third row `(a₂₀, a₂₁, a₂₂)`. -/ row2 : Vec3 K
deriving DecidableEq

constructive_injectivity Mat3

namespace Mat3

/-- Entry `(0, 0)`. -/ abbrev a00 {K : Type*} (M : Mat3 K) : K := M.row0.t
/-- Entry `(0, 1)`. -/ abbrev a01 {K : Type*} (M : Mat3 K) : K := M.row0.r
/-- Entry `(0, 2)`. -/ abbrev a02 {K : Type*} (M : Mat3 K) : K := M.row0.s
/-- Entry `(1, 0)`. -/ abbrev a10 {K : Type*} (M : Mat3 K) : K := M.row1.t
/-- Entry `(1, 1)`. -/ abbrev a11 {K : Type*} (M : Mat3 K) : K := M.row1.r
/-- Entry `(1, 2)`. -/ abbrev a12 {K : Type*} (M : Mat3 K) : K := M.row1.s
/-- Entry `(2, 0)`. -/ abbrev a20 {K : Type*} (M : Mat3 K) : K := M.row2.t
/-- Entry `(2, 1)`. -/ abbrev a21 {K : Type*} (M : Mat3 K) : K := M.row2.r
/-- Entry `(2, 2)`. -/ abbrev a22 {K : Type*} (M : Mat3 K) : K := M.row2.s

variable {K : Type*} [ExplicitField K]

/-- The `3 × 3` identity matrix. -/
@[expose] def one : Mat3 K := ⟨⟨1, 0, 0⟩, ⟨0, 1, 0⟩, ⟨0, 0, 1⟩⟩

/-- Build a `3 × 3` matrix from three column vectors `[c₀, c₁, c₂]`. -/
@[expose] def ofCols (c0 c1 c2 : Vec3 K) : Mat3 K :=
  ⟨⟨c0.t, c1.t, c2.t⟩, ⟨c0.r, c1.r, c2.r⟩, ⟨c0.s, c1.s, c2.s⟩⟩

/-- Transpose of a `3 × 3` matrix. -/
@[expose] def transpose (M : Mat3 K) : Mat3 K :=
  ⟨⟨M.row0.t, M.row1.t, M.row2.t⟩,
   ⟨M.row0.r, M.row1.r, M.row2.r⟩,
   ⟨M.row0.s, M.row1.s, M.row2.s⟩⟩

/-- Scalar multiplication of a `3 × 3` matrix. -/
@[expose] def scale (c : K) (M : Mat3 K) : Mat3 K :=
  ⟨⟨c * M.row0.t, c * M.row0.r, c * M.row0.s⟩,
   ⟨c * M.row1.t, c * M.row1.r, c * M.row1.s⟩,
   ⟨c * M.row2.t, c * M.row2.r, c * M.row2.s⟩⟩

/-- Matrix-vector product `M v`. -/
@[expose] def mulVec (M : Mat3 K) (v : Vec3 K) : Vec3 K :=
  ⟨M.row0.t * v.t + M.row0.r * v.r + M.row0.s * v.s,
   M.row1.t * v.t + M.row1.r * v.r + M.row1.s * v.s,
   M.row2.t * v.t + M.row2.r * v.r + M.row2.s * v.s⟩

/-- Matrix multiplication `M N`. -/
@[expose] def mul (M N : Mat3 K) : Mat3 K :=
  ⟨⟨M.row0.t * N.row0.t + M.row0.r * N.row1.t + M.row0.s * N.row2.t,
    M.row0.t * N.row0.r + M.row0.r * N.row1.r + M.row0.s * N.row2.r,
    M.row0.t * N.row0.s + M.row0.r * N.row1.s + M.row0.s * N.row2.s⟩,
   ⟨M.row1.t * N.row0.t + M.row1.r * N.row1.t + M.row1.s * N.row2.t,
    M.row1.t * N.row0.r + M.row1.r * N.row1.r + M.row1.s * N.row2.r,
    M.row1.t * N.row0.s + M.row1.r * N.row1.s + M.row1.s * N.row2.s⟩,
   ⟨M.row2.t * N.row0.t + M.row2.r * N.row1.t + M.row2.s * N.row2.t,
    M.row2.t * N.row0.r + M.row2.r * N.row1.r + M.row2.s * N.row2.r,
    M.row2.t * N.row0.s + M.row2.r * N.row1.s + M.row2.s * N.row2.s⟩⟩

/-- Exact determinant of a `3 × 3` matrix. -/
@[expose] def det (M : Mat3 K) : K :=
  M.row0.t * (M.row1.r * M.row2.s - M.row1.s * M.row2.r) -
    M.row0.r * (M.row1.t * M.row2.s - M.row1.s * M.row2.t) +
    M.row0.s * (M.row1.t * M.row2.r - M.row1.r * M.row2.t)

/-- Classical adjugate matrix `adj(M)` (transpose of cofactor matrix). -/
@[expose] def adj (M : Mat3 K) : Mat3 K :=
  ⟨⟨M.row1.r * M.row2.s - M.row1.s * M.row2.r,
    M.row0.s * M.row2.r - M.row0.r * M.row2.s,
    M.row0.r * M.row1.s - M.row0.s * M.row1.r⟩,
   ⟨M.row1.s * M.row2.t - M.row1.t * M.row2.s,
    M.row0.t * M.row2.s - M.row0.s * M.row2.t,
    M.row0.s * M.row1.t - M.row0.t * M.row1.s⟩,
   ⟨M.row1.t * M.row2.r - M.row1.r * M.row2.t,
    M.row0.r * M.row2.t - M.row0.t * M.row2.r,
    M.row0.t * M.row1.r - M.row0.r * M.row1.t⟩⟩

/-- `M * adj(M) = det(M) · I`. -/
theorem mul_adj (M : Mat3 K) : M.mul M.adj = scale M.det one := by
  unfold mul adj det scale one
  exact Mat3.ext
    (Vec3.ext (by ring1) (by ring1) (by ring1))
    (Vec3.ext (by ring1) (by ring1) (by ring1))
    (Vec3.ext (by ring1) (by ring1) (by ring1))

/-- `adj(M) * M = det(M) · I`. -/
theorem adj_mul (M : Mat3 K) : M.adj.mul M = scale M.det one := by
  unfold mul adj det scale one
  exact Mat3.ext
    (Vec3.ext (by ring1) (by ring1) (by ring1))
    (Vec3.ext (by ring1) (by ring1) (by ring1))
    (Vec3.ext (by ring1) (by ring1) (by ring1))

/-- Multiplicativity of the `3 × 3` determinant. -/
theorem det_mul (M N : Mat3 K) : (M.mul N).det = M.det * N.det := by
  unfold mul det
  ring1

/-- Invariance of the `3 × 3` determinant under transposition. -/
theorem det_transpose (M : Mat3 K) : M.transpose.det = M.det := by
  unfold transpose det
  ring1

/-- `det(adj(M)) = det(M)²`. -/
theorem det_adj (M : Mat3 K) : M.adj.det = M.det ^ 2 := by
  unfold adj det
  ring1

/-- `adj(adj(M)) = det(M) · M`. -/
theorem adj_adj (M : Mat3 K) : M.adj.adj = scale M.det M := by
  unfold adj det scale
  exact Mat3.ext
    (Vec3.ext (by ring1) (by ring1) (by ring1))
    (Vec3.ext (by ring1) (by ring1) (by ring1))
    (Vec3.ext (by ring1) (by ring1) (by ring1))

/-- `adj(M N) = adj(N) adj(M)`. -/
theorem adj_mul_rev (M N : Mat3 K) : (M.mul N).adj = N.adj.mul M.adj := by
  unfold mul adj
  exact Mat3.ext
    (Vec3.ext (by ring1) (by ring1) (by ring1))
    (Vec3.ext (by ring1) (by ring1) (by ring1))
    (Vec3.ext (by ring1) (by ring1) (by ring1))

/-- `adj(Mᵀ) = (adj M)ᵀ`. -/
theorem adj_transpose (M : Mat3 K) : M.transpose.adj = M.adj.transpose := by
  unfold transpose adj
  exact Mat3.ext
    (Vec3.ext (by ring1) (by ring1) (by ring1))
    (Vec3.ext (by ring1) (by ring1) (by ring1))
    (Vec3.ext (by ring1) (by ring1) (by ring1))

/-- `(M N) v = M (N v)`. -/
theorem mulVec_mul (M N : Mat3 K) (v : Vec3 K) :
    (M.mul N).mulVec v = M.mulVec (N.mulVec v) := by
  unfold mul mulVec
  exact Vec3.ext (by ring1) (by ring1) (by ring1)

/-- `(c · I) v = c · v`. -/
theorem mulVec_scale_one (c : K) (v : Vec3 K) :
    (scale c one).mulVec v = Vec3.scale c v := by
  unfold scale one mulVec Vec3.scale
  exact Vec3.ext (by ring1) (by ring1) (by ring1)

/-- Linearity of `mulVec` under vector scaling. -/
theorem mulVec_scale (M : Mat3 K) (c : K) (v : Vec3 K) :
    M.mulVec (Vec3.scale c v) = Vec3.scale c (M.mulVec v) := by
  unfold mulVec Vec3.scale
  exact Vec3.ext (by ring1) (by ring1) (by ring1)

/-- Adjoint identity `u · (M v) = (Mᵀ u) · v`. -/
theorem dot_mulVec (M : Mat3 K) (u v : Vec3 K) :
    Vec3.dot u (M.mulVec v) = Vec3.dot (M.transpose.mulVec u) v := by
  unfold Vec3.dot mulVec transpose
  ring1

/-- `det(ofCols c0 c1 c2)` equals `Vec3.determinant c0 c1 c2`. -/
theorem det_ofCols (c0 c1 c2 : Vec3 K) :
    (ofCols c0 c1 c2).det = Vec3.determinant c0 c1 c2 := by
  unfold ofCols det Vec3.determinant
  ring1

/-- Action of `ofCols c0 c1 c2` on a coordinate vector `[x, y, z]`. -/
theorem ofCols_mulVec (c0 c1 c2 v : Vec3 K) :
    (ofCols c0 c1 c2).mulVec v =
      Vec3.add (Vec3.scale v.t c0) (Vec3.add (Vec3.scale v.r c1) (Vec3.scale v.s c2)) := by
  unfold ofCols mulVec Vec3.add Vec3.scale
  exact Vec3.ext (by ring1) (by ring1) (by ring1)

/-- Associativity of `3 × 3` matrix multiplication. -/
theorem mul_assoc (A B C : Mat3 K) : (A.mul B).mul C = A.mul (B.mul C) := by
  unfold mul
  exact Mat3.ext
    (Vec3.ext (by ring1) (by ring1) (by ring1))
    (Vec3.ext (by ring1) (by ring1) (by ring1))
    (Vec3.ext (by ring1) (by ring1) (by ring1))

/-- Left scalar associativity for `Mat3.mul`. -/
theorem scale_mul (c : K) (A B : Mat3 K) : (scale c A).mul B = scale c (A.mul B) := by
  unfold scale mul
  exact Mat3.ext
    (Vec3.ext (by ring1) (by ring1) (by ring1))
    (Vec3.ext (by ring1) (by ring1) (by ring1))
    (Vec3.ext (by ring1) (by ring1) (by ring1))

/-- Right scalar associativity for `Mat3.mul`. -/
theorem mul_scale (A : Mat3 K) (c : K) (B : Mat3 K) : A.mul (scale c B) = scale c (A.mul B) := by
  unfold scale mul
  exact Mat3.ext
    (Vec3.ext (by ring1) (by ring1) (by ring1))
    (Vec3.ext (by ring1) (by ring1) (by ring1))
    (Vec3.ext (by ring1) (by ring1) (by ring1))

/-- Nested scalar multiplication on `Mat3`. -/
theorem scale_scale (a b : K) (A : Mat3 K) : scale a (scale b A) = scale (a * b) A := by
  unfold scale
  exact Mat3.ext
    (Vec3.ext (by ring1) (by ring1) (by ring1))
    (Vec3.ext (by ring1) (by ring1) (by ring1))
    (Vec3.ext (by ring1) (by ring1) (by ring1))

/-- `one.mul A = A`. -/
theorem one_mul (A : Mat3 K) : one.mul A = A := by
  unfold one mul
  exact Mat3.ext
    (Vec3.ext (by ring1) (by ring1) (by ring1))
    (Vec3.ext (by ring1) (by ring1) (by ring1))
    (Vec3.ext (by ring1) (by ring1) (by ring1))

/-- `A.mul one = A`. -/
theorem mul_one (A : Mat3 K) : A.mul one = A := by
  unfold one mul
  exact Mat3.ext
    (Vec3.ext (by ring1) (by ring1) (by ring1))
    (Vec3.ext (by ring1) (by ring1) (by ring1))
    (Vec3.ext (by ring1) (by ring1) (by ring1))

/-- `(A B)ᵀ = Bᵀ Aᵀ`. -/
theorem transpose_mul (A B : Mat3 K) : (A.mul B).transpose = B.transpose.mul A.transpose := by
  unfold mul transpose
  exact Mat3.ext
    (Vec3.ext (by ring1) (by ring1) (by ring1))
    (Vec3.ext (by ring1) (by ring1) (by ring1))
    (Vec3.ext (by ring1) (by ring1) (by ring1))

/-- `(adj M)ᵀ Mᵀ = det(M) · I`. -/
theorem adj_transpose_mul_transpose (M : Mat3 K) :
    M.adj.transpose.mul M.transpose = scale M.det one := by
  unfold adj transpose mul det scale one
  exact Mat3.ext
    (Vec3.ext (by ring1) (by ring1) (by ring1))
    (Vec3.ext (by ring1) (by ring1) (by ring1))
    (Vec3.ext (by ring1) (by ring1) (by ring1))

/-- `adj(c · M) = c² · adj(M)`. -/
theorem adj_scale (c : K) (M : Mat3 K) : (scale c M).adj = scale (c ^ 2) M.adj := by
  unfold scale adj
  exact Mat3.ext
    (Vec3.ext (by ring1) (by ring1) (by ring1))
    (Vec3.ext (by ring1) (by ring1) (by ring1))
    (Vec3.ext (by ring1) (by ring1) (by ring1))

/-- An invertible `3 × 3` matrix maps nonzero vectors to nonzero vectors. -/
theorem mulVec_ne_zero {M : Mat3 K} (hDet : M.det ≠ 0) {v : Vec3 K} (hv : v ≠ Vec3.zero) :
    M.mulVec v ≠ Vec3.zero := by
  intro hZero
  have h1 : M.adj.mulVec (M.mulVec v) = Vec3.scale M.det v := by
    rw [← mulVec_mul, adj_mul, mulVec_scale_one]
  rw [hZero] at h1
  have hAdj0 : M.adj.mulVec Vec3.zero = Vec3.zero := by
    unfold mulVec Vec3.zero
    exact Vec3.ext (by ring1) (by ring1) (by ring1)
  rw [hAdj0] at h1
  exact scale_ne_zero hDet hv h1.symm

end Mat3

set_option genInjectivity false in
/-- An invertible projective transformation in `PGL₃(K)`. -/
@[ext]
structure PGL3 (K : Type*) [ExplicitField K] where
  /-- The underlying `3 × 3` matrix. -/ mat : Mat3 K
  /-- Nonzero determinant witness. -/ det_ne_zero : mat.det ≠ 0

constructive_injectivity PGL3

namespace PGL3

variable {K : Type*} [ExplicitField K]

/-- Action of `g ∈ PGL₃(K)` on projective points: `P ↦ M P`. -/
@[expose] def actPoint (g : PGL3 K) (P : P2Point K) : P2Point K :=
  ⟨g.mat.mulVec P.coords, Mat3.mulVec_ne_zero g.det_ne_zero P.nonzero⟩

/-- Denominator-free dual action of `g ∈ PGL₃(K)` on projective lines: `ℓ ↦ (adj M)ᵀ ℓ`. -/
@[expose] def actLine (g : PGL3 K) (ℓ : P2Line K) : P2Line K :=
  have hDet : g.mat.adj.transpose.det ≠ 0 := by
    rw [Mat3.det_transpose, Mat3.det_adj]
    exact ExplicitField.square_nonzero_of_nonzero g.det_ne_zero
  ⟨g.mat.adj.transpose.mulVec ℓ.coords, Mat3.mulVec_ne_zero hDet ℓ.nonzero⟩

/-- `PGL₃(K)` preserves projective point equality. -/
theorem actPoint_congr (g : PGL3 K) {P Q : P2Point K} (h : P.Eq Q) :
    (g.actPoint P).Eq (g.actPoint Q) := by
  rcases h with ⟨c, hc, hEq⟩
  exact ⟨c, hc, by unfold actPoint; dsimp only; rw [hEq, Mat3.mulVec_scale]⟩

/-- `PGL₃(K)` preserves projective line equality. -/
theorem actLine_congr (g : PGL3 K) {ℓ₁ ℓ₂ : P2Line K} (h : ℓ₁.Eq ℓ₂) :
    (g.actLine ℓ₁).Eq (g.actLine ℓ₂) := by
  rcases h with ⟨c, hc, hEq⟩
  exact ⟨c, hc, by unfold actLine; dsimp only; rw [hEq, Mat3.mulVec_scale]⟩

/-- `PGL₃(K)` preserves point–line incidence. -/
theorem incident_act_iff (g : PGL3 K) (P : P2Point K) (ℓ : P2Line K) :
    Incident (g.actPoint P) (g.actLine ℓ) ↔ Incident P ℓ := by
  unfold Incident actPoint actLine
  dsimp only
  have hDot : Vec3.dot (g.mat.mulVec P.coords) (g.mat.adj.transpose.mulVec ℓ.coords) =
      g.mat.det * Vec3.dot P.coords ℓ.coords := by
    rw [Vec3.dot_comm, Mat3.dot_mulVec, ← Mat3.mulVec_mul,
      show g.mat.transpose.mul g.mat.adj.transpose = (g.mat.adj.mul g.mat).transpose by
        unfold Mat3.mul Mat3.transpose
        exact Mat3.ext
          (Vec3.ext (by ring1) (by ring1) (by ring1))
          (Vec3.ext (by ring1) (by ring1) (by ring1))
          (Vec3.ext (by ring1) (by ring1) (by ring1)),
      Mat3.adj_mul]
    have hTrans : (Mat3.scale g.mat.det Mat3.one).transpose = Mat3.scale g.mat.det Mat3.one := by
      unfold Mat3.scale Mat3.one Mat3.transpose
      exact Mat3.ext rfl rfl rfl
    rw [hTrans, Mat3.mulVec_scale_one, dot_scale_left, Vec3.dot_comm]
  rw [hDot]
  constructor
  · intro h0; exact ExplicitField.eq_zero_of_mul_eq_zero_left g.det_ne_zero h0
  · intro h0; rw [h0, mul_zero]

end PGL3

/-! ## Field-embedding transport -/

section MapEmbedding

variable {K L : Type*}
  [ExplicitField K] [DecidableEq K]
  [ExplicitField L] [DecidableEq L]

/-- Map a `3`-vector along a field embedding `φ : Embedding K L`. -/
@[expose] def mapVec (φ : Embedding K L) (v : Vec3 K) : Vec3 L :=
  ⟨φ.toFun v.t, φ.toFun v.r, φ.toFun v.s⟩

/-- Mapping along a field embedding preserves nonzeroness of a `3`-vector. -/
theorem mapVec_ne_zero (φ : Embedding K L) {v : Vec3 K} (hv : v ≠ Vec3.zero) :
    mapVec φ v ≠ Vec3.zero := by
  intro hZero
  apply hv
  exact Vec3.ext
    ((φ.map_zero_iff v.t).mp (congrArg Vec3.t hZero))
    ((φ.map_zero_iff v.r).mp (congrArg Vec3.r hZero))
    ((φ.map_zero_iff v.s).mp (congrArg Vec3.s hZero))

/-- `mapVec` preserves scalar multiplication. -/
theorem mapVec_scale (φ : Embedding K L) (c : K) (v : Vec3 K) :
    mapVec φ (Vec3.scale c v) = Vec3.scale (φ.toFun c) (mapVec φ v) :=
  Vec3.ext (φ.map_mul c v.t) (φ.map_mul c v.r) (φ.map_mul c v.s)

/-- `mapVec` preserves dot products. -/
theorem mapVec_dot (φ : Embedding K L) (u v : Vec3 K) :
    Vec3.dot (mapVec φ u) (mapVec φ v) = φ.toFun (Vec3.dot u v) := by
  unfold Vec3.dot mapVec
  dsimp only
  rw [φ.map_add, φ.map_add, φ.map_mul, φ.map_mul, φ.map_mul]

/-- `mapVec` preserves cross products. -/
theorem mapVec_cross (φ : Embedding K L) (u v : Vec3 K) :
    Vec3.cross (mapVec φ u) (mapVec φ v) = mapVec φ (Vec3.cross u v) := by
  unfold Vec3.cross mapVec
  exact Vec3.ext
    (by dsimp only; rw [φ.map_sub, φ.map_mul, φ.map_mul])
    (by dsimp only; rw [φ.map_sub, φ.map_mul, φ.map_mul])
    (by dsimp only; rw [φ.map_sub, φ.map_mul, φ.map_mul])

/-- Map a projective point along a field embedding `φ : Embedding K L`. -/
@[expose] def P2Point.map (φ : Embedding K L) (P : P2Point K) : P2Point L :=
  ⟨mapVec φ P.coords, mapVec_ne_zero φ P.nonzero⟩

/-- Map a projective line along a field embedding `φ : Embedding K L`. -/
@[expose] def P2Line.map (φ : Embedding K L) (ℓ : P2Line K) : P2Line L :=
  ⟨mapVec φ ℓ.coords, mapVec_ne_zero φ ℓ.nonzero⟩

/-- Field embeddings preserve projective point equality. -/
theorem P2Point.map_eq_iff (φ : Embedding K L) (P Q : P2Point K) :
    (P.map φ).Eq (Q.map φ) ↔ P.Eq Q := by
  refine Iff.trans (projEq_iff_cross_eq_zero (P.map φ).nonzero (Q.map φ).nonzero)
    (Iff.trans ?_ (projEq_iff_cross_eq_zero P.nonzero Q.nonzero).symm)
  change Vec3.cross (mapVec φ P.coords) (mapVec φ Q.coords) = Vec3.zero ↔
    Vec3.cross P.coords Q.coords = Vec3.zero
  rw [mapVec_cross]
  constructor
  · intro h
    exact Vec3.ext
      ((φ.map_zero_iff _).mp (congrArg Vec3.t h))
      ((φ.map_zero_iff _).mp (congrArg Vec3.r h))
      ((φ.map_zero_iff _).mp (congrArg Vec3.s h))
  · intro h
    rw [h]
    exact Vec3.ext φ.map_zero φ.map_zero φ.map_zero

/-- Field embeddings preserve projective line equality. -/
theorem P2Line.map_eq_iff (φ : Embedding K L) (ℓ₁ ℓ₂ : P2Line K) :
    (ℓ₁.map φ).Eq (ℓ₂.map φ) ↔ ℓ₁.Eq ℓ₂ :=
  P2Point.map_eq_iff φ ℓ₁.toDual ℓ₂.toDual

/-- Field embeddings preserve point–line incidence. -/
theorem incident_map_iff (φ : Embedding K L) (P : P2Point K) (ℓ : P2Line K) :
    Incident (P.map φ) (ℓ.map φ) ↔ Incident P ℓ := by
  change Vec3.dot (mapVec φ P.coords) (mapVec φ ℓ.coords) = 0 ↔ Vec3.dot P.coords ℓ.coords = 0
  rw [mapVec_dot]
  exact φ.map_zero_iff _

end MapEmbedding

end

end Purelib.Geometry.Projective.Plane
