module

public import Mathlib.Algebra.Ring.Defs
public import Purelib.Algebra.Field.Embedding
public import Purelib.Algebra.Field.ExplicitField
public import Purelib.Algebra.Group.Negation
public import Purelib.Curves.Elliptic.Weierstrass
public import Purelib.Curves.Elliptic.DivisionPoly
public import Purelib.Curves.Elliptic.CayleyHankel
public import Purelib.Geometry.Projective.Plane.Basic
public import Purelib.Geometry.Projective.Plane.Conic
public import Purelib.Geometry.Poncelet.Flags
public import Purelib.Geometry.Poncelet.PencilCubic
import Purelib.Geometry.Poncelet.Porism
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Poncelet closure criteria: division polynomials, Cayley's determinant, and certificates

Provides the primary purely polynomial Poncelet closure criterion `ponceletDivPoly C D hSm n`
(zero power series, zero matrices, unconditional for every `n : Nat`), explicit closed forms for
`n = 3, 4`, `PGL₃(K)` and `Embedding` invariance, Cayley's 1853 Hankel determinant criterion
`ponceletCayleyDet C D n` as an unconditional corollary for all `n ≥ 3`, and the typed
constructive decision certificate `ClosureCertificate` with executable decider `decideClosure`.
-/

namespace Purelib.Geometry.Poncelet

open Purelib.Algebra.Field (ExplicitField Embedding)
open Purelib.Curves.Elliptic
  (WeierstrassCurve Point cubicDisc divPoly divPoly_one divPoly_two divPoly_three_at_zero
   divPoly_four_at_zero divPoly_map nsmul_eq_zero_iff_divPoly_eq_zero
   cayleyDet cayleyDet_three cayleyDet_four cayleyDet_map nsmul_eq_zero_iff_cayleyDet_eq_zero)
open Purelib.Geometry.Projective.Plane

open Purelib.Algebra.Group in
attribute [local instance high] Negation.subNegZeroMonoid

attribute [local instance high] SubNegMonoid.toNeg

public section

variable {K : Type*} [ExplicitField K]

/-! ## Primary purely polynomial closure criterion (`ponceletDivPoly`) -/

/-- The `n`-th Poncelet division polynomial `ψ_n(E_pencil(C, D), P₀)`, computed directly by finite
bilinear recurrence from the four pencil determinants `(δ₀, δ₁, δ₂, δ₃)` with zero power series
and zero matrices. -/
@[expose] def ponceletDivPoly (C D : SmoothConic K) (hSm : PencilSmooth C D) (n : Nat) : K :=
  divPoly (pencilCurve C D hSm) (pencilPoint C D hSm) n

/-- Cayley's 1853 Hankel determinant `det H_n(a₁, a₂, a₃)` for the conic pair `(C, D)`. -/
@[expose] def ponceletCayleyDet (C D : SmoothConic K) (n : Nat) : K :=
  cayleyDet (pencilA1 C D) (pencilA2 C D) (pencilA3 C D) n

/-- **Unconditional Poncelet Division-Polynomial Closure Theorem**:
for ANY smooth conic pair `(C, D)` with smooth pencil over any explicit field `K` (`2 ≠ 0`),
ANY starting flag `q ∈ ℰ(C, D)`, and ANY `n : Nat` (including `n = 0`):
`(q.iterateStep hTwo n).Eq q ↔ ponceletDivPoly C D hSm n = 0`. -/
theorem poncelet_closure_iff_divPoly [DecidableEq K] (hTwo : (2 : K) ≠ 0) {C D : SmoothConic K}
    (hSm : PencilSmooth C D) (q : PonceletFlag C D) (n : Nat) :
    (q.iterateStep hTwo n).Eq q ↔ ponceletDivPoly C D hSm n = 0 :=
  Iff.trans (poncelet_closure_iff_pencil_torsion hTwo hSm q n)
    (nsmul_eq_zero_iff_divPoly_eq_zero hTwo (pencilPoint C D hSm) n)

/-- `ponceletDivPoly C D hSm 1 = 1` (never vanishes when `2 ≠ 0`). -/
theorem ponceletDivPoly_one (C D : SmoothConic K) (hSm : PencilSmooth C D) :
    ponceletDivPoly C D hSm 1 = 1 :=
  divPoly_one (pencilCurve C D hSm) _

/-- `ponceletDivPoly C D hSm 1 ≠ 0` when `(2 : K) ≠ 0`. -/
theorem ponceletDivPoly_one_ne_zero (hTwo : (2 : K) ≠ 0) (C D : SmoothConic K)
    (hSm : PencilSmooth C D) : ponceletDivPoly C D hSm 1 ≠ 0 := by
  rw [ponceletDivPoly_one]
  intro h1; apply hTwo
  calc (2 : K) = 1 + 1 := by ring1
    _ = 0 + 0 := by rw [h1]
    _ = 0 := by ring1

/-- `ponceletDivPoly C D hSm 2 = 2 * pencilA3 C D`. -/
theorem ponceletDivPoly_two (C D : SmoothConic K) (hSm : PencilSmooth C D) :
    ponceletDivPoly C D hSm 2 = 2 * pencilA3 C D :=
  divPoly_two (pencilCurve C D hSm) _

/-- `ponceletDivPoly C D hSm 2 ≠ 0` when `(2 : K) ≠ 0` (no 2-gons on smooth conic pairs). -/
theorem ponceletDivPoly_two_ne_zero (hTwo : (2 : K) ≠ 0) (C D : SmoothConic K)
    (hSm : PencilSmooth C D) : ponceletDivPoly C D hSm 2 ≠ 0 := by
  rw [ponceletDivPoly_two]
  exact ExplicitField.mul_ne_zero hTwo (pencilA3_ne_zero C D)

/-- Exact closed form for `n = 3`:
`ponceletDivPoly C D hSm 3 = (pencilA3 C D)² * (4 * pencilA2 C D - (pencilA1 C D)²)`. -/
theorem ponceletDivPoly_three (C D : SmoothConic K) (hSm : PencilSmooth C D) :
    ponceletDivPoly C D hSm 3 =
      pencilA3 C D ^ 2 * (4 * pencilA2 C D - pencilA1 C D ^ 2) := by
  unfold ponceletDivPoly pencilPoint
  rw [divPoly_three_at_zero (pencilCurve C D hSm)]
  unfold pencilCurve; dsimp only; ring1

/-- Triangle closure criterion (`n = 3`):
`ponceletDivPoly C D hSm 3 = 0 ↔ 4 * pencilA2 C D = (pencilA1 C D)²`. -/
theorem ponceletDivPoly_three_eq_zero_iff (C D : SmoothConic K) (hSm : PencilSmooth C D) :
    ponceletDivPoly C D hSm 3 = 0 ↔ 4 * pencilA2 C D = pencilA1 C D ^ 2 := by
  rw [ponceletDivPoly_three]
  have ha3Sq : pencilA3 C D ^ 2 ≠ 0 :=
    ExplicitField.square_nonzero_of_nonzero (pencilA3_ne_zero C D)
  constructor
  · intro h0
    have hSub := ExplicitField.eq_zero_of_mul_eq_zero_left ha3Sq h0
    calc 4 * pencilA2 C D = (4 * pencilA2 C D - pencilA1 C D ^ 2) + pencilA1 C D ^ 2 := by ring1
      _ = 0 + pencilA1 C D ^ 2 := by rw [hSub]
      _ = pencilA1 C D ^ 2 := by ring1
  · intro hEq; rw [hEq]; ring1

/-- Exact closed form for `n = 4`:
`ponceletDivPoly C D hSm 4 = -4 * a₃⁴ * (8 a₃ - 4 a₁ a₂ + a₁³)`. -/
theorem ponceletDivPoly_four (C D : SmoothConic K) (hSm : PencilSmooth C D) :
    ponceletDivPoly C D hSm 4 =
      -(4 * pencilA3 C D ^ 4) *
        (8 * pencilA3 C D - 4 * pencilA1 C D * pencilA2 C D + pencilA1 C D ^ 3) := by
  unfold ponceletDivPoly pencilPoint
  rw [divPoly_four_at_zero (pencilCurve C D hSm)]
  unfold pencilCurve; dsimp only; ring1

/-- Quadrilateral closure criterion (`n = 4`):
`ponceletDivPoly C D hSm 4 = 0 ↔ 8 a₃ - 4 a₁ a₂ + a₁³ = 0`. -/
theorem ponceletDivPoly_four_eq_zero_iff (hTwo : (2 : K) ≠ 0) (C D : SmoothConic K)
    (hSm : PencilSmooth C D) :
    ponceletDivPoly C D hSm 4 = 0 ↔
      8 * pencilA3 C D - 4 * pencilA1 C D * pencilA2 C D + pencilA1 C D ^ 3 = 0 := by
  rw [ponceletDivPoly_four]
  have h4 : (4 : K) ≠ 0 := by
    have := ExplicitField.mul_ne_zero hTwo hTwo
    rwa [show (2 : K) * 2 = 4 by ring1] at this
  have hCoef : -(4 * pencilA3 C D ^ 4) ≠ 0 := by
    have hPos : 4 * pencilA3 C D ^ 4 ≠ 0 :=
      ExplicitField.mul_ne_zero h4 (ExplicitField.pow_ne_zero_of_ne_zero (pencilA3_ne_zero C D) 4)
    intro h0; apply hPos
    calc 4 * pencilA3 C D ^ 4 = -(-(4 * pencilA3 C D ^ 4)) := by ring1
      _ = -0 := by rw [h0]
      _ = 0 := by ring1
  constructor
  · exact ExplicitField.eq_zero_of_mul_eq_zero_left hCoef
  · intro h0; rw [h0, mul_zero]

/-! ## `PGL₃(K)` and `Embedding` invariance -/

/-- `ponceletDivPoly` is strictly `PGL₃(K)`-invariant. -/
theorem ponceletDivPoly_act (g : PGL3 K) {C D : SmoothConic K} (hSm : PencilSmooth C D) (n : Nat) :
    ponceletDivPoly (C.act g) (D.act g) (pencilSmooth_act g hSm) n =
      ponceletDivPoly C D hSm n := by
  have hCurve : pencilCurve (C.act g) (D.act g) (pencilSmooth_act g hSm) = pencilCurve C D hSm := by
    apply WeierstrassCurve.ext
    · unfold pencilCurve; dsimp only; exact pencilA2_act g C D
    · unfold pencilCurve; dsimp only; rw [pencilA1_act, pencilA3_act]
    · unfold pencilCurve; dsimp only; rw [pencilA3_act]
  have hCast : ∀ {E₁ E₂ : WeierstrassCurve K} (hE : E₁ = E₂) (x y₁ y₂ : K)
      (h1 : y₁ ^ 2 = E₁.evalCubic x) (h2 : y₂ ^ 2 = E₂.evalCubic x),
      y₁ = y₂ → divPoly E₁ (.affine x y₁ h1) n = divPoly E₂ (.affine x y₂ h2) n := by
    intro E₁ E₂ hE; subst hE; intro x y₁ y₂ h1 h2 hy; subst hy; rfl
  unfold ponceletDivPoly pencilPoint
  exact hCast hCurve 0 _ _ _ _ (pencilA3_act g C D)

/-- `ponceletCayleyDet` is strictly `PGL₃(K)`-invariant. -/
theorem ponceletCayleyDet_act (g : PGL3 K) (C D : SmoothConic K) (n : Nat) :
    ponceletCayleyDet (C.act g) (D.act g) n = ponceletCayleyDet C D n := by
  unfold ponceletCayleyDet
  rw [pencilA1_act, pencilA2_act, pencilA3_act]

/-- `ponceletCayleyDet` commutes with any field embedding `φ : Embedding K L`. -/
theorem ponceletCayleyDet_map {L : Type*} [DecidableEq K] [ExplicitField L] [DecidableEq L]
    (φ : Embedding K L) (C D : SmoothConic K) (n : Nat) :
    ponceletCayleyDet (C.map φ) (D.map φ) n = φ.toFun (ponceletCayleyDet C D n) := by
  unfold ponceletCayleyDet
  rw [pencilA1_map, pencilA2_map, pencilA3_map]
  exact cayleyDet_map φ (pencilA1 C D) (pencilA2 C D) (pencilA3 C D) n

/-- `ponceletDivPoly` commutes with any field embedding `φ : Embedding K L`. -/
theorem ponceletDivPoly_map {L : Type*} [DecidableEq K] [ExplicitField L] [DecidableEq L]
    (φ : Embedding K L) {C D : SmoothConic K} (hSm : PencilSmooth C D) (n : Nat) :
    ponceletDivPoly (C.map φ) (D.map φ) (pencilSmooth_map φ hSm) n =
      φ.toFun (ponceletDivPoly C D hSm n) := by
  have hCurve : pencilCurve (C.map φ) (D.map φ) (pencilSmooth_map φ hSm) =
      (pencilCurve C D hSm).map φ :=
    pencilCurve_map_eq φ hSm
  have hCast : ∀ {E₁ E₂ : WeierstrassCurve L} (hE : E₁ = E₂) (x₁ x₂ y₁ y₂ : L)
      (h1 : y₁ ^ 2 = E₁.evalCubic x₁) (h2 : y₂ ^ 2 = E₂.evalCubic x₂),
      x₁ = x₂ → y₁ = y₂ →
        divPoly E₁ (.affine x₁ y₁ h1) n = divPoly E₂ (.affine x₂ y₂ h2) n := by
    intro E₁ E₂ hE; subst hE; intro x₁ x₂ y₁ y₂ h1 h2 hx hy; subst hx; subst hy; rfl
  unfold ponceletDivPoly
  rw [← divPoly_map φ (pencilCurve C D hSm) (pencilPoint C D hSm) n]
  unfold pencilPoint Point.map; dsimp only
  exact hCast hCurve _ _ _ _ _ _ φ.map_zero.symm (pencilA3_map φ C D)

/-! ## Cayley's 1853 Hankel determinant criterion as a corollary -/

/-- **Unconditional Poncelet–Cayley Equivalence**:
for ANY smooth conic pair `(C, D)` with smooth pencil (`2 ≠ 0`) and ANY `n ≥ 3`:
`ponceletDivPoly C D hSm n = 0 ↔ ponceletCayleyDet C D n = 0`. -/
theorem ponceletDivPoly_eq_zero_iff_cayleyDet_eq_zero [DecidableEq K] (hTwo : (2 : K) ≠ 0)
    {C D : SmoothConic K} (hSm : PencilSmooth C D) {n : Nat} (hn : 3 ≤ n) :
    ponceletDivPoly C D hSm n = 0 ↔ ponceletCayleyDet C D n = 0 :=
  Iff.trans (nsmul_eq_zero_iff_divPoly_eq_zero hTwo (pencilPoint C D hSm) n).symm
    (nsmul_eq_zero_iff_cayleyDet_eq_zero hTwo hSm hn)

/-- **Minimal-Period Division-Polynomial Criterion**:
for any smooth conic pair `(C, D)` with smooth pencil (`2 ≠ 0`), flag `q ∈ ℰ(C, D)`, and `n : Nat`,
the minimal positive closure period equals `n` iff `ponceletDivPoly C D hSm n = 0` and
`ponceletDivPoly C D hSm k ≠ 0` for all `1 ≤ k < n`. -/
theorem poncelet_minimal_period_iff_divPoly [DecidableEq K] (hTwo : (2 : K) ≠ 0)
    {C D : SmoothConic K} (hSm : PencilSmooth C D) (q : PonceletFlag C D) (n : Nat) :
    ((q.iterateStep hTwo n).Eq q ∧ ∀ k, 1 ≤ k → k < n → ¬ (q.iterateStep hTwo k).Eq q) ↔
      (ponceletDivPoly C D hSm n = 0 ∧ ∀ k, 1 ≤ k → k < n → ponceletDivPoly C D hSm k ≠ 0) := by
  constructor
  · rintro ⟨hClose, hMin⟩
    exact ⟨(poncelet_closure_iff_divPoly hTwo hSm q n).mp hClose,
      fun k hk1 hkn h0 => hMin k hk1 hkn ((poncelet_closure_iff_divPoly hTwo hSm q k).mpr h0)⟩
  · rintro ⟨hDiv0, hMin⟩
    exact ⟨(poncelet_closure_iff_divPoly hTwo hSm q n).mpr hDiv0,
      fun k hk1 hkn hC => hMin k hk1 hkn ((poncelet_closure_iff_divPoly hTwo hSm q k).mp hC)⟩

/-- **Cayley's 1853 Determinant Criterion (Unconditional)**:
for ANY smooth conic pair `(C, D)` with smooth pencil (`2 ≠ 0`), ANY flag `q ∈ ℰ(C, D)`,
and ANY `n ≥ 3`:
`(q.iterateStep hTwo n).Eq q ↔ ponceletCayleyDet C D n = 0`. -/
theorem poncelet_closure_iff_cayleyDet [DecidableEq K] (hTwo : (2 : K) ≠ 0) {C D : SmoothConic K}
    (hSm : PencilSmooth C D) (q : PonceletFlag C D) {n : Nat} (hn : 3 ≤ n) :
    (q.iterateStep hTwo n).Eq q ↔ ponceletCayleyDet C D n = 0 :=
  Iff.trans (poncelet_closure_iff_pencil_torsion hTwo hSm q n)
    (nsmul_eq_zero_iff_cayleyDet_eq_zero hTwo hSm hn)

/-- **Cayley's 1853 Minimal-Period Corollary**:
for any smooth conic pair `(C, D)` with smooth pencil (`2 ≠ 0`), flag `q ∈ ℰ(C, D)`, and `n ≥ 3`,
the minimal closure period of `(C, D)` equals `n` iff `ponceletCayleyDet C D n = 0` and
`ponceletCayleyDet C D k ≠ 0` for all `3 ≤ k < n`. -/
theorem poncelet_minimal_period_iff_cayleyDet [DecidableEq K] (hTwo : (2 : K) ≠ 0)
    {C D : SmoothConic K} (hSm : PencilSmooth C D) (q : PonceletFlag C D) {n : Nat} (hn : 3 ≤ n) :
    ((q.iterateStep hTwo n).Eq q ∧ ∀ k, 1 ≤ k → k < n → ¬ (q.iterateStep hTwo k).Eq q) ↔
      (ponceletCayleyDet C D n = 0 ∧ ∀ k, 3 ≤ k → k < n → ponceletCayleyDet C D k ≠ 0) := by
  constructor
  · rintro ⟨hClose, hMin⟩
    refine ⟨(poncelet_closure_iff_cayleyDet hTwo hSm q hn).mp hClose, ?_⟩
    intro k hk3 hkn hDet0
    exact hMin k (by omega0) hkn ((poncelet_closure_iff_cayleyDet hTwo hSm q hk3).mpr hDet0)
  · rintro ⟨hDet0, hMin⟩
    refine ⟨(poncelet_closure_iff_cayleyDet hTwo hSm q hn).mpr hDet0, ?_⟩
    intro k hk1 hkn hClose
    by_cases hk1Eq : k = 1
    · subst hk1Eq
      exact ponceletDivPoly_one_ne_zero hTwo C D hSm
        ((poncelet_closure_iff_divPoly hTwo hSm q 1).mp hClose)
    · by_cases hk2Eq : k = 2
      · subst hk2Eq
        exact ponceletDivPoly_two_ne_zero hTwo C D hSm
          ((poncelet_closure_iff_divPoly hTwo hSm q 2).mp hClose)
      · exact hMin k (by omega0) hkn
          ((poncelet_closure_iff_cayleyDet hTwo hSm q (by omega0)).mp hClose)

/-- Explicit `n = 3` Cayley determinant closed form for `(C, D)`. -/
theorem ponceletCayleyDet_three (hTwo : (2 : K) ≠ 0) (C D : SmoothConic K) :
    ponceletCayleyDet C D 3 = (4 * pencilA2 C D - pencilA1 C D ^ 2) / 8 :=
  cayleyDet_three hTwo (pencilA1 C D) (pencilA2 C D) (pencilA3 C D)

/-- Explicit `n = 4` Cayley determinant closed form for `(C, D)`. -/
theorem ponceletCayleyDet_four (hTwo : (2 : K) ≠ 0) (C D : SmoothConic K) :
    ponceletCayleyDet C D 4 =
      (8 * pencilA3 C D - 4 * pencilA1 C D * pencilA2 C D + pencilA1 C D ^ 3) / 16 :=
  cayleyDet_four hTwo (pencilA1 C D) (pencilA2 C D) (pencilA3 C D)

/-! ## Typed constructive closure decision certificate and executable decider -/

/-- Explicit degeneracy witness for a conic pair `(C, D)`: the pencil cubic discriminant vanishes,
meaning `C` and `D` are tangent (or share a singular intersection). -/
@[expose] def PencilDegeneracy (C D : SmoothConic K) : Prop :=
  cubicDisc (pencilA2 C D) (pencilA1 C D * pencilA3 C D) (pencilA3 C D ^ 2) = 0

set_option genInjectivity false in
/-- Typed constructive decision certificate for Poncelet closure of a conic pair `(C, D)` up to a
finite period `budget`.

Every outcome carries full kernel-checked mathematical evidence:
- `closed`: minimal closure period `3 ≤ n ≤ budget`, vanishing of both `ponceletDivPoly` and
  `ponceletCayleyDet`, minimality below `n`, and the full Poncelet porism for all flags;
- `degenerate`: explicit proof that the pencil cubic discriminant vanishes;
- `noClosureUpTo`: explicit proof that no Poncelet `k`-gon closes for any `1 ≤ k ≤ budget`. -/
inductive ClosureCertificate {K : Type*} [ExplicitField K] [DecidableEq K]
    (hTwo : (2 : K) ≠ 0) (C D : SmoothConic K) (budget : Nat) where
  /-- Certified minimal closure period `3 ≤ n ≤ budget` with division-polynomial, Cayley-determinant,
  and full Poncelet-porism proofs. -/
  | closed
      (n : Nat) (hSm : PencilSmooth C D) (hGe : 3 ≤ n) (hLe : n ≤ budget)
      (hDiv : ponceletDivPoly C D hSm n = 0)
      (hMinimal : ∀ k, 1 ≤ k → k < n → ponceletDivPoly C D hSm k ≠ 0)
      (hCayley : ponceletCayleyDet C D n = 0)
      (hPorism : ∀ q : PonceletFlag C D, (q.iterateStep hTwo n).Eq q)
  /-- Certified pencil degeneracy (`cubicDisc = 0`, meaning `C` and `D` are tangent or singular). -/
  | degenerate
      (hDeg : PencilDegeneracy C D)
  /-- Certified absence of closure for all periods `1 ≤ k ≤ budget`. -/
  | noClosureUpTo
      (hSm : PencilSmooth C D)
      (hNoDiv : ∀ k, 1 ≤ k → k ≤ budget → ponceletDivPoly C D hSm k ≠ 0)
      (hNoOrbit : ∀ k, 1 ≤ k → k ≤ budget → ∀ q : PonceletFlag C D, ¬ (q.iterateStep hTwo k).Eq q)

constructive_injectivity ClosureCertificate

/-- Structural helper scanning periods `1, 2, ..., m` for the smallest `n` with
`ponceletDivPoly C D hSm n = 0`. -/
@[expose] def scanClosure [DecidableEq K] (hTwo : (2 : K) ≠ 0) (C D : SmoothConic K)
    (hSm : PencilSmooth C D) :
    ∀ m : Nat, ClosureCertificate hTwo C D m
  | 0 =>
      .noClosureUpTo hSm
        (fun _ h1 h2 => False.elim (by omega0))
        (fun _ h1 h2 _ => False.elim (by omega0))
  | m + 1 =>
      match scanClosure hTwo C D hSm m with
      | .closed n hSm' hGe hLe hDiv hMin hCay hPor =>
          .closed n hSm' hGe (by omega0) hDiv hMin hCay hPor
      | .degenerate hDeg => .degenerate hDeg
      | .noClosureUpTo _ hNoDiv hNoOrb =>
          if hZero : ponceletDivPoly C D hSm (m + 1) = 0 then
            have hGe3 : 3 ≤ m + 1 := by
              by_cases h1 : m + 1 = 1
              · rw [h1] at hZero
                exact False.elim (ponceletDivPoly_one_ne_zero hTwo C D hSm hZero)
              · by_cases h2 : m + 1 = 2
                · rw [h2] at hZero
                  exact False.elim (ponceletDivPoly_two_ne_zero hTwo C D hSm hZero)
                · omega0
            .closed (m + 1) hSm hGe3 (Nat.le_refl _) hZero
              (fun k hk1 hkLt => hNoDiv k hk1 (by omega0))
              ((ponceletDivPoly_eq_zero_iff_cayleyDet_eq_zero hTwo hSm hGe3).mp hZero)
              (fun q => (poncelet_closure_iff_divPoly hTwo hSm q (m + 1)).mpr hZero)
          else
            .noClosureUpTo hSm
              (fun k hk1 hkLe =>
                if hEq : k = m + 1 then
                  by rw [hEq]; exact hZero
                else
                  hNoDiv k hk1 (by omega0))
              (fun k hk1 hkLe q hClose =>
                if hEq : k = m + 1 then
                  hZero ((poncelet_closure_iff_divPoly hTwo hSm q (m + 1)).mp
                    (by rw [← hEq]; exact hClose))
                else
                  hNoOrb k hk1 (by omega0) q hClose)

/-- **Executable Constructive Poncelet Closure Decider**:
given any smooth conic pair `(C, D)` over any explicit field `K` (`2 ≠ 0`) with `DecidableEq K`
and any finite period `budget`, returns a kernel-checked `ClosureCertificate hTwo C D budget`. -/
@[expose] def decideClosure [DecidableEq K] (hTwo : (2 : K) ≠ 0) (C D : SmoothConic K)
    (budget : Nat) : ClosureCertificate hTwo C D budget :=
  if hDeg : cubicDisc (pencilA2 C D) (pencilA1 C D * pencilA3 C D) (pencilA3 C D ^ 2) = 0 then
    .degenerate hDeg
  else
    scanClosure hTwo C D hDeg budget

end

end Purelib.Geometry.Poncelet
