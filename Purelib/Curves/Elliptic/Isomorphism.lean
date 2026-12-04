module

import Mathlib.Algebra.Ring.Defs
public import Purelib.Algebra.Field.Embedding
public import Purelib.Algebra.Field.ExplicitField
import Purelib.Algebra.Group.Negation
public import Purelib.Curves.Elliptic.Weierstrass
public import Purelib.Curves.Elliptic.GroupLaw
import Purelib.Tactic.Ring

/-!
# Scaling isomorphisms and field-embedding base change on Weierstrass curves

Proves that Weierstrass scaling `(x, y) ↦ (u² x, u³ y)` (`u ∈ Kˣ`) and arbitrary explicit
field embeddings `φ : Embedding K L` are exact group homomorphisms preserving `zero`, `neg`,
`add`, `nsmul`, `zsmul`, and exact torsion orders.
-/

namespace Purelib.Curves.Elliptic

open Purelib.Algebra.Field (ExplicitField Embedding)

open Purelib.Algebra.Group in
attribute [local instance high] Negation.subNegZeroMonoid

attribute [local instance high] SubNegMonoid.toNeg

public section

namespace Point

variable {K : Type*} [ExplicitField K] {E : WeierstrassCurve K}

/-! ## Weierstrass scaling isomorphism `(x, y) ↦ (u² x, u³ y)` -/

/-- Scale a point on `E` to a point on `E.scale u hu`: `(x, y) ↦ (u² x, u³ y)`. -/
@[expose] def scale (u : K) (hu : u ≠ 0) : Point E → Point (E.scale u hu)
  | .zero => .zero
  | .affine x y hOn =>
      .affine (u ^ 2 * x) (u ^ 3 * y) (by
        unfold WeierstrassCurve.evalCubic WeierstrassCurve.scale
        dsimp only
        calc (u ^ 3 * y) ^ 2 = u ^ 6 * y ^ 2 := by ring1
          _ = u ^ 6 * E.evalCubic x := by rw [hOn]
          _ = (u ^ 2 * x) ^ 3 + u ^ 2 * E.b2 * (u ^ 2 * x) ^ 2 +
                u ^ 4 * E.b4 * (u ^ 2 * x) + u ^ 6 * E.b6 := by
              unfold WeierstrassCurve.evalCubic; ring1)

/-- `Point.scale` is injective. -/
theorem scale_injective (u : K) (hu : u ≠ 0) {P Q : Point E}
    (h : P.scale u hu = Q.scale u hu) : P = Q := by
  cases P with
  | zero =>
      cases Q with
      | zero => rfl
      | affine _ _ _ => cases h
  | affine x1 y1 h1 =>
      cases Q with
      | zero => cases h
      | affine x2 y2 h2 =>
          have hInj := Point.affine.inj h
          exact affine_ext
            (ExplicitField.eq_of_mul_eq_mul_left (ExplicitField.pow_ne_zero_of_ne_zero hu 2) hInj.1)
            (ExplicitField.eq_of_mul_eq_mul_left (ExplicitField.pow_ne_zero_of_ne_zero hu 3) hInj.2)

/-- `P.scale u hu = .zero ↔ P = .zero`. -/
theorem scale_eq_zero_iff (u : K) (hu : u ≠ 0) (P : Point E) :
    P.scale u hu = .zero ↔ P = .zero :=
  ⟨fun h => scale_injective u hu h, fun h => by rw [h]; rfl⟩

/-- `Point.scale` preserves negation. -/
theorem scale_neg (u : K) (hu : u ≠ 0) : ∀ P : Point E,
    P.neg.scale u hu = (P.scale u hu).neg
  | .zero => rfl
  | .affine _ _ _ => affine_ext rfl (by ring1)

/-- `Point.scale` preserves chord-and-tangent addition. -/
theorem scale_add [DecidableEq K] (u : K) (hu : u ≠ 0) (P Q : Point E) :
    (add P Q).scale u hu = add (P.scale u hu) (Q.scale u hu) := by
  have hu2 : u ^ 2 ≠ 0 := ExplicitField.pow_ne_zero_of_ne_zero hu 2
  have hu3 : u ^ 3 ≠ 0 := ExplicitField.pow_ne_zero_of_ne_zero hu 3
  cases P with
  | zero => rfl
  | affine x1 y1 h1 =>
      cases Q with
      | zero => rfl
      | affine x2 y2 h2 =>
          dsimp only [add, scale]
          by_cases hx : x1 = x2
          · have hx' : u ^ 2 * x1 = u ^ 2 * x2 := congrArg (u ^ 2 * ·) hx
            rw [dite_eq_left hx, dite_eq_left hx']
            by_cases hy : y1 + y2 = 0
            · have hy' : u ^ 3 * y1 + u ^ 3 * y2 = 0 := by
                calc u ^ 3 * y1 + u ^ 3 * y2 = u ^ 3 * (y1 + y2) := by ring1
                  _ = u ^ 3 * 0 := by rw [hy]
                  _ = 0 := by ring1
              rw [dite_eq_left hy, dite_eq_left hy']
            · have hy' : ¬ (u ^ 3 * y1 + u ^ 3 * y2 = 0) := fun h => hy (by
                apply ExplicitField.eq_zero_of_mul_eq_zero_left hu3
                calc u ^ 3 * (y1 + y2) = u ^ 3 * y1 + u ^ 3 * y2 := by ring1
                  _ = 0 := h)
              rw [dite_eq_right hy, dite_eq_right hy']
              have hy1Eq : y1 = y2 := y_eq_of_x_eq_of_add_ne_zero h1 h2 hx hy
              have h2y : 2 * y1 ≠ 0 := by
                intro h0; apply hy
                calc y1 + y2 = 2 * y1 := by rw [← hy1Eq]; ring1
                  _ = 0 := h0
              have h2yu : 2 * (u ^ 3 * y1) ≠ 0 := by
                intro h0; apply h2y
                apply ExplicitField.eq_zero_of_mul_eq_zero_left hu3
                calc u ^ 3 * (2 * y1) = 2 * (u ^ 3 * y1) := by ring1
                  _ = 0 := h0
              have hLam : (E.scale u hu).evalDeriv (u ^ 2 * x1) / (2 * (u ^ 3 * y1)) =
                  u * (E.evalDeriv x1 / (2 * y1)) := by
                apply ExplicitField.eq_of_mul_eq_mul_right h2yu
                rw [ExplicitField.div_mul_cancel _ h2yu]
                have hNum : (E.scale u hu).evalDeriv (u ^ 2 * x1) = u ^ 4 * E.evalDeriv x1 := by
                  unfold WeierstrassCurve.evalDeriv WeierstrassCurve.scale; dsimp only; ring1
                rw [hNum]
                calc u ^ 4 * E.evalDeriv x1
                    = u ^ 4 * (E.evalDeriv x1 / (2 * y1) * (2 * y1)) := by
                        rw [ExplicitField.div_mul_cancel _ h2y]
                  _ = u * (E.evalDeriv x1 / (2 * y1)) * (2 * (u ^ 3 * y1)) := by ring1
              apply affine_ext
              · rw [hLam]; dsimp only [WeierstrassCurve.scale]; ring1
              · rw [hLam]; dsimp only [WeierstrassCurve.scale]; ring1
          · have hx' : ¬ (u ^ 2 * x1 = u ^ 2 * x2) := fun h =>
              hx (ExplicitField.eq_of_mul_eq_mul_left hu2 h)
            rw [dite_eq_right hx, dite_eq_right hx']
            have hNe : x2 - x1 ≠ 0 := ExplicitField.sub_ne_zero_of_ne (fun h => hx h.symm)
            have hNeu : u ^ 2 * x2 - u ^ 2 * x1 ≠ 0 := by
              intro h0; apply hNe
              apply ExplicitField.eq_zero_of_mul_eq_zero_left hu2
              calc u ^ 2 * (x2 - x1) = u ^ 2 * x2 - u ^ 2 * x1 := by ring1
                _ = 0 := h0
            have hLam : (u ^ 3 * y2 - u ^ 3 * y1) / (u ^ 2 * x2 - u ^ 2 * x1) =
                u * ((y2 - y1) / (x2 - x1)) := by
              apply ExplicitField.eq_of_mul_eq_mul_right hNeu
              rw [ExplicitField.div_mul_cancel _ hNeu]
              calc u ^ 3 * y2 - u ^ 3 * y1 = u ^ 3 * (y2 - y1) := by ring1
                _ = u ^ 3 * ((y2 - y1) / (x2 - x1) * (x2 - x1)) := by
                    rw [ExplicitField.div_mul_cancel _ hNe]
                _ = u * ((y2 - y1) / (x2 - x1)) * (u ^ 2 * x2 - u ^ 2 * x1) := by ring1
            apply affine_ext
            · dsimp only [WeierstrassCurve.scale]; rw [hLam]; ring1
            · dsimp only [WeierstrassCurve.scale]; rw [hLam]; ring1

/-- `Point.scale` preserves natural scalar multiplication `n • P`. -/
theorem scale_nsmul [DecidableEq K] (u : K) (hu : u ≠ 0) :
    ∀ (n : Nat) (P : Point E), (nsmul n P).scale u hu = nsmul n (P.scale u hu)
  | 0, _ => rfl
  | n + 1, P => by
      dsimp only [nsmul]
      rw [scale_add u hu, scale_nsmul u hu n P]

/-- `Point.scale` preserves torsion: `n • (P.scale u) = 𝒪 ↔ n • P = 𝒪`. -/
theorem scale_nsmul_eq_zero_iff [DecidableEq K] (u : K) (hu : u ≠ 0)
    (n : Nat) (P : Point E) :
    nsmul n (P.scale u hu) = .zero ↔ nsmul n P = .zero := by
  rw [← scale_nsmul u hu n P]
  exact scale_eq_zero_iff u hu _

/-! ## Field-embedding homomorphism `Point.map φ` -/

/-- `Point.map φ` preserves negation. -/
theorem map_neg {L : Type*} [DecidableEq K] [ExplicitField L] [DecidableEq L]
    (φ : Embedding K L) : ∀ P : Point E, P.neg.map φ = (P.map φ).neg
  | .zero => rfl
  | .affine _ _ _ => affine_ext rfl (φ.map_neg _)

/-- `Point.map φ` preserves chord-and-tangent addition. -/
theorem map_add {L : Type*} [DecidableEq K] [ExplicitField L] [DecidableEq L]
    (φ : Embedding K L) (P Q : Point E) :
    (add P Q).map φ = add (P.map φ) (Q.map φ) := by
  have hMap2 : φ.toFun (2 : K) = (2 : L) := by
    rw [show (2 : K) = 1 + 1 by ring1, φ.map_add, φ.map_one]; ring1
  have hMap3 : φ.toFun (3 : K) = (3 : L) := by
    rw [show (3 : K) = 2 + 1 by ring1, φ.map_add, hMap2, φ.map_one]; ring1
  cases P with
  | zero => rfl
  | affine x1 y1 h1 =>
      cases Q with
      | zero => rfl
      | affine x2 y2 h2 =>
          dsimp only [add, map]
          by_cases hx : x1 = x2
          · have hx' : φ.toFun x1 = φ.toFun x2 := congrArg φ.toFun hx
            rw [dite_eq_left hx, dite_eq_left hx']
            by_cases hy : y1 + y2 = 0
            · have hy' : φ.toFun y1 + φ.toFun y2 = 0 := by
                rw [← φ.map_add, hy, φ.map_zero]
              rw [dite_eq_left hy, dite_eq_left hy']
            · have hy' : ¬ (φ.toFun y1 + φ.toFun y2 = 0) := fun h =>
                hy ((φ.map_zero_iff _).mp (by rw [φ.map_add]; exact h))
              rw [dite_eq_right hy, dite_eq_right hy']
              have hLam : (E.map φ).evalDeriv (φ.toFun x1) / (2 * φ.toFun y1) =
                  φ.toFun (E.evalDeriv x1 / (2 * y1)) := by
                rw [φ.map_div, φ.map_mul, hMap2]
                congr 1
                unfold WeierstrassCurve.evalDeriv WeierstrassCurve.map
                dsimp only
                rw [φ.map_add, φ.map_add, φ.map_mul, φ.map_mul, φ.map_mul,
                  show x1 ^ 2 = x1 * x1 by ring1, show φ.toFun x1 ^ 2 = φ.toFun x1 * φ.toFun x1 by ring1,
                  φ.map_mul, hMap2, hMap3]
              apply affine_ext
              · rw [hLam]
                dsimp only [WeierstrassCurve.map]
                rw [φ.map_sub, φ.map_sub,
                  show _ ^ 2 = _ * _ by ring1, show φ.toFun _ ^ 2 = φ.toFun _ * φ.toFun _ by ring1,
                  φ.map_mul, φ.map_mul, hMap2]
              · rw [hLam]
                dsimp only [WeierstrassCurve.map]
                rw [φ.map_sub, φ.map_mul, φ.map_sub, φ.map_sub, φ.map_sub,
                  show _ ^ 2 = _ * _ by ring1, show φ.toFun _ ^ 2 = φ.toFun _ * φ.toFun _ by ring1,
                  φ.map_mul, φ.map_mul, hMap2]
          · have hx' : ¬ (φ.toFun x1 = φ.toFun x2) := fun h => hx (φ.injective h)
            rw [dite_eq_right hx, dite_eq_right hx']
            have hLam : (φ.toFun y2 - φ.toFun y1) / (φ.toFun x2 - φ.toFun x1) =
                φ.toFun ((y2 - y1) / (x2 - x1)) := by
              rw [φ.map_div, φ.map_sub, φ.map_sub]
            apply affine_ext
            · dsimp only [WeierstrassCurve.map]
              rw [hLam, φ.map_sub, φ.map_sub, φ.map_sub,
                show _ ^ 2 = _ * _ by ring1, show φ.toFun _ ^ 2 = φ.toFun _ * φ.toFun _ by ring1,
                φ.map_mul]
            · dsimp only [WeierstrassCurve.map]
              rw [hLam, φ.map_sub, φ.map_mul, φ.map_sub, φ.map_sub, φ.map_sub, φ.map_sub,
                show _ ^ 2 = _ * _ by ring1, show φ.toFun _ ^ 2 = φ.toFun _ * φ.toFun _ by ring1,
                φ.map_mul]

/-- `Point.map φ` preserves natural scalar multiplication `n • P`. -/
theorem map_nsmul {L : Type*} [DecidableEq K] [ExplicitField L] [DecidableEq L]
    (φ : Embedding K L) :
    ∀ (n : Nat) (P : Point E), (nsmul n P).map φ = nsmul n (P.map φ)
  | 0, _ => rfl
  | n + 1, P => by
      dsimp only [nsmul]
      rw [map_add φ, map_nsmul φ n P]

/-- `Point.map φ` preserves exact torsion: `n • (P.map φ) = 𝒪 ↔ n • P = 𝒪`. -/
theorem map_nsmul_eq_zero_iff {L : Type*} [DecidableEq K] [ExplicitField L] [DecidableEq L]
    (φ : Embedding K L) (n : Nat) (P : Point E) :
    nsmul n (P.map φ) = .zero ↔ nsmul n P = .zero := by
  rw [← map_nsmul φ n P]
  exact map_eq_zero_iff φ _

end Point

end

end Purelib.Curves.Elliptic
