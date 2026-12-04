module

public import Purelib.Topology.Knot.Spatial.Projection
public import Purelib.Topology.Knot.Spatial.RationalLinking
import Purelib.Data.List.Membership
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-!
# Projected inter-component linking, distant-apex reduction, and linking symmetry

Connects the purely 3D rational `coneLinkingNumber` (from `RationalLinking`) to 2D projected
inter-component crossings `projectedInterLinking` (from `Projection`) via exact distant-apex
`orient3` algebra:
- `projectedInterLinking_eq_sumFin`: double-sum decomposition over `(L₁.edge i, L₂.edge j)`,
- `coneLinkingNumber_distant_below` / `_above`: exact identification at sufficiently distant
  rational apexes along `∓(axisU × axisV)`,
- `coneLinkingNumber_eq_neg_projectedInterLinking`: `lk(L₁, L₂) = -projectedInterLinking L₁ L₂ ax`,
- `projectedInterLinking_symm` & `coneLinkingNumber_symm`: universal symmetry `lk(L₁, L₂) = lk(L₂, L₁)`,
- `coneLinkingNumber_delta_inv_second`: `Δ`-move invariance in the second component.
-/

namespace Purelib.Topology.Knot.Spatial.ProjectedLinking

open Purelib.Data.Rat.Fraction
open Purelib.Data.Rat.Fraction.Field
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rotations
open Purelib.Topology.Knot.Braid
open Purelib.Topology.Knot.Spatial.DeltaMove
open Purelib.Topology.Knot.Spatial.Polygon
open Purelib.Topology.Knot.Spatial.Projection
open Purelib.Topology.Knot.Spatial.RationalGeometry
open Purelib.Topology.Knot.Spatial.RationalLinking

public section

set_option genInjectivity false

/-! ## Local constructive rational order helpers -/

private theorem rat_lt_trans {a b c : Rational} (h1 : a < b) (h2 : b < c) : a < c :=
  ⟨Order.Basic.le_trans _ _ _ h1.1 h2.1, fun hca => h1.2 (Order.Basic.le_trans _ _ _ h2.1 hca)⟩

private theorem rat_lt_irrefl {a : Rational} (h : a < a) : False :=
  h.2 (Order.Basic.le_refl a)

private theorem rat_lt_asymm {a b : Rational} (h1 : a < b) (h2 : b < a) : False :=
  h1.2 h2.1

private theorem rat_neg_pos {a : Rational} (ha : a < 0) : 0 < -a := by
  have h := Order.Arithmetic.add_lt_add_right_direct ha (-a)
  have hL : a + -a = 0 := by ring1
  have hR : 0 + -a = -a := by ring1
  rw [hL, hR] at h; exact h

private theorem rat_neg_neg {a : Rational} (ha : 0 < a) : -a < 0 := by
  have h := Order.Arithmetic.add_lt_add_right_direct ha (-a)
  have hL : 0 + -a = -a := by ring1
  have hR : a + -a = 0 := by ring1
  rw [hL, hR] at h; exact h

private theorem rat_sub_pos {a b : Rational} (h : a < b) : 0 < b - a :=
  Order.Arithmetic.sub_pos_direct h

private theorem rat_lt_of_sub_pos {a b : Rational} (h : 0 < b - a) : a < b :=
  Order.Arithmetic.lt_of_sub_pos_direct h

private theorem rat_mul_pos {a b : Rational} (ha : 0 < a) (hb : 0 < b) : 0 < a * b :=
  Order.Arithmetic.mul_pos_direct ha hb

private theorem rat_mul_neg_of_pos_neg {a b : Rational} (ha : 0 < a) (hb : b < 0) : a * b < 0 :=
  Order.Arithmetic.mul_neg_of_pos_of_neg_direct ha hb

private theorem rat_pos_of_neg_neg {a : Rational} (h : -a < 0) : 0 < a := by
  have h1 := rat_neg_pos h
  have he : -(-a) = a := by ring1
  rw [he] at h1; exact h1

private theorem rat_neg_of_neg_pos {a : Rational} (h : 0 < -a) : a < 0 := by
  have h1 := rat_neg_neg h
  have he : -(-a) = a := by ring1
  rw [he] at h1; exact h1

private theorem rat_neg_ne_zero {x : Rational} (hne : x ≠ 0) : -x ≠ 0 := by
  intro h; apply hne
  have he : -(-x) = x := by ring1
  rw [← he, h]; ring1

private theorem rat_trichotomy (a : Rational) : a < 0 ∨ a = 0 ∨ 0 < a := by
  cases Int.decLt a.num 0 with
  | isTrue h =>
      left; refine (Order.Basic.lt_iff_cross a 0).mpr ?_
      have h0n : (0 : Rational).num = 0 := rfl; have h0d : (0 : Rational).den = 1 := rfl
      rw [h0n, h0d]; omega0
  | isFalse hGe =>
      cases Int.decLt 0 a.num with
      | isTrue hPos =>
          right; right; refine (Order.Basic.lt_iff_cross 0 a).mpr ?_
          have h0n : (0 : Rational).num = 0 := rfl; have h0d : (0 : Rational).den = 1 := rfl
          rw [h0n, h0d]; omega0
      | isFalse hLe =>
          right; left; have hNum : a.num = 0 := by omega0
          have h0n : (0 : Rational).num = 0 := rfl; have h0d : (0 : Rational).den = 1 := rfl
          have hLe1 : a ≤ 0 := by
            change a.num * ((0 : Rational).den : Int) ≤ (0 : Rational).num * (a.den : Int)
            rw [hNum, h0n, h0d]; omega0
          have hLe2 : 0 ≤ a := by
            change (0 : Rational).num * (a.den : Int) ≤ a.num * ((0 : Rational).den : Int)
            rw [hNum, h0n, h0d]; omega0
          exact Order.Basic.le_antisymm a 0 hLe1 hLe2

private theorem rat_pos_or_neg_of_ne {a : Rational} (hne : a ≠ 0) : 0 < a ∨ a < 0 := by
  rcases rat_trichotomy a with hNeg | hEq | hPos
  · exact Or.inr hNeg
  · exact False.elim (hne hEq)
  · exact Or.inl hPos

private theorem rat_div_pos {a b : Rational} (ha : 0 < a) (hb : 0 < b) : 0 < a / b :=
  Order.Field.div_pos_direct ha hb

private theorem rat_pos_of_mul_pos_left {a b : Rational} (ha : 0 < a) (hab : 0 < a * b) : 0 < b :=
  Order.Arithmetic.pos_of_mul_pos_right_direct hab ha.1

private theorem rat_neg_of_mul_neg_left {a b : Rational} (ha : 0 < a) (hab : a * b < 0) : b < 0 := by
  have h1 : 0 < a * (-b) := by
    have h := rat_neg_pos hab
    have he : -(a * b) = a * (-b) := by ring1
    rw [he] at h; exact h
  exact rat_neg_of_neg_pos (rat_pos_of_mul_pos_left ha h1)

/-- Signed inter-component crossing sum of `L₁` and `L₂` under projection axis `ax`
(counting crossings where an edge of `L₁` passes over an edge of `L₂` with its crossing sign). -/
@[expose] def projectedInterLinking (L₁ L₂ : PolygonalLoop) (ax : RationalProjectionAxis) : Int :=
  let link : SpatialLink := ⟨[L₁, L₂]⟩
  let crossings := collectCrossings link ax
  crossings.foldl (fun acc ev =>
    if ev.edge1.1 = 0 ∧ ev.edge2.1 = 1 then
      if ev.overIsFirst then acc + (if ev.sign = .positive then 1 else -1) else acc
    else if ev.edge1.1 = 1 ∧ ev.edge2.1 = 0 then
      if !ev.overIsFirst then acc + (if ev.sign = .positive then 1 else -1) else acc
    else acc) 0

/-- Exact `SO(3, ℚ)` rotation invariance of `projectedInterLinking`. -/
theorem projectedInterLinking_rotation (R : Basic.Rotation Rational)
    (L₁ L₂ : PolygonalLoop) (ax : RationalProjectionAxis) :
    projectedInterLinking (applyRotationLoop R L₁) (applyRotationLoop R L₂) (rotateAxis R ax) =
      projectedInterLinking L₁ L₂ ax := by
  unfold projectedInterLinking
  dsimp only
  have hEq : (⟨[applyRotationLoop R L₁, applyRotationLoop R L₂]⟩ : SpatialLink) =
      applyRotationLink R ⟨[L₁, L₂]⟩ := rfl
  rw [hEq, collectCrossings_rotation]

/-! ## Distant-apex projection theorem, symmetry of linking, and second-component `Δ`-invariance -/

/-- Exact signed over-crossing contribution of directed segment `e₁` passing strictly OVER
directed segment `e₂` under projection axis `ax` (`±1` when `e₁` crosses over `e₂`, else `0`). -/
@[expose] def edgeOverSign (ax : RationalProjectionAxis) (e₁ e₂ : Segment3) : Int :=
  match detectEdgeCrossing ax (0, 0) (1, 0) e₁ e₂ with
  | some ev => if ev.overIsFirst then (if ev.sign = .positive then 1 else -1) else 0
  | none => 0

/-- Generic 2D projection position for a pair of directed segments `(e₁, e₂)` along `ax`:
parallel pairs are non-collinear, non-parallel pairs avoid all endpoint-on-line coincidences,
and any crossing pair has nonzero `orient3` (distinct heights). -/
@[expose] def PairProjGeneric (ax : RationalProjectionAxis) (e₁ e₂ : Segment3) : Prop :=
  let p₁ := project2D ax e₁.start
  let q₁ := project2D ax e₁.finish
  let p₂ := project2D ax e₂.start
  let q₂ := project2D ax e₂.finish
  let d₁ := sub2D q₁ p₁
  let d₂ := sub2D q₂ p₂
  let dp := sub2D p₂ p₁
  let det := cross2D d₁ d₂
  let n₁ := cross2D dp d₂
  let n₂ := cross2D dp d₁
  (det = 0 → n₁ ≠ 0 ∧ n₂ ≠ 0) ∧
  (det ≠ 0 → n₁ ≠ 0 ∧ n₁ ≠ det ∧ n₂ ≠ 0 ∧ n₂ ≠ det ∧
    orient3 e₂.start e₂.finish e₁.start e₁.finish ≠ 0)

/-- `PairProjGeneric` is symmetric in the two segments `(e₁, e₂)`. -/
theorem PairProjGeneric.symm {ax : RationalProjectionAxis} {e₁ e₂ : Segment3}
    (h : PairProjGeneric ax e₁ e₂) : PairProjGeneric ax e₂ e₁ := by
  unfold PairProjGeneric at h ⊢
  set p₁ := project2D ax e₁.start
  set q₁ := project2D ax e₁.finish
  set p₂ := project2D ax e₂.start
  set q₂ := project2D ax e₂.finish
  set d₁ := sub2D q₁ p₁
  set d₂ := sub2D q₂ p₂
  set dp := sub2D p₂ p₁
  have hDetS : cross2D d₂ d₁ = -cross2D d₁ d₂ := by unfold cross2D; ring1
  have hN1S : cross2D (sub2D p₁ p₂) d₁ = -cross2D dp d₁ := by
    dsimp only [dp]; unfold cross2D sub2D; ring1
  have hN2S : cross2D (sub2D p₁ p₂) d₂ = -cross2D dp d₂ := by
    dsimp only [dp]; unfold cross2D sub2D; ring1
  have hOrS : orient3 e₁.start e₁.finish e₂.start e₂.finish =
      orient3 e₂.start e₂.finish e₁.start e₁.finish := by
    unfold orient3 Point3.dot Point3.sub cross; ring1
  dsimp only at h ⊢
  rw [hDetS, hN1S, hN2S, hOrS]
  constructor
  · intro hD0
    have h0 : cross2D d₁ d₂ = 0 := by
      have he : cross2D d₁ d₂ = -(-cross2D d₁ d₂) := by ring1
      rw [he, hD0]; ring1
    exact ⟨rat_neg_ne_zero (h.1 h0).2, rat_neg_ne_zero (h.1 h0).1⟩
  · intro hDNe
    have hNe : cross2D d₁ d₂ ≠ 0 := fun h0 => hDNe (by rw [h0]; ring1)
    have ⟨hn1, hn1d, hn2, hn2d, hOr⟩ := h.2 hNe
    refine ⟨rat_neg_ne_zero hn2, ?_, rat_neg_ne_zero hn1, ?_, hOr⟩
    · intro hEq; apply hn2d
      have h1 : cross2D dp d₁ = -(-cross2D dp d₁) := by ring1
      rw [h1, hEq]; ring1
    · intro hEq; apply hn1d
      have h1 : cross2D dp d₂ = -(-cross2D dp d₂) := by ring1
      rw [h1, hEq]; ring1

/-- Exact rational absolute value. -/
@[expose] def ratAbs (x : Rational) : Rational :=
  if 0 ≤ x then x else -x

private theorem rat_le_ratAbs (x : Rational) : x ≤ ratAbs x := by
  unfold ratAbs
  by_cases h : (0 : Rational) ≤ x
  · rw [ite_eq_left h]
  · rw [ite_eq_right h]
    rcases rat_trichotomy x with hNeg | hZ | hPos
    · exact (rat_lt_trans hNeg (rat_neg_pos hNeg)).1
    · exact False.elim (h (hZ ▸ Order.Basic.le_refl (0 : Rational)))
    · exact False.elim (h hPos.1)

private theorem rat_neg_le_ratAbs (x : Rational) : -x ≤ ratAbs x := by
  unfold ratAbs
  by_cases h : (0 : Rational) ≤ x
  · rw [ite_eq_left h]
    have h1 := Order.Arithmetic.add_le_add_direct h h
    have hL : (0 : Rational) + 0 = 0 := by ring1
    rw [hL] at h1
    have h2 := Order.Arithmetic.add_le_add_right_direct h1 (-x)
    have hL2 : (0 : Rational) + -x = -x := by ring1
    have hR2 : x + x + -x = x := by ring1
    rw [hL2, hR2] at h2; exact h2
  · rw [ite_eq_right h]

/-- Explicit large-scale condition ensuring that at apex `base ± M · (axisU × axisV)`, all four
`M`-dependent `orient3` determinants for `(e₁, e₂)` have signs strictly determined by their
leading `M`-coefficients. -/
@[expose] def DistantApexBound (M : Rational) (ax : RationalProjectionAxis) (base : Point3)
    (e₁ e₂ : Segment3) : Prop :=
  let p₁ := project2D ax e₁.start
  let q₁ := project2D ax e₁.finish
  let p₂ := project2D ax e₂.start
  let q₂ := project2D ax e₂.finish
  let d₁ := sub2D q₁ p₁
  let d₂ := sub2D q₂ p₂
  let dp := sub2D p₂ p₁
  let det := cross2D d₁ d₂
  let n₁ := cross2D dp d₂
  let n₂ := cross2D dp d₁
  0 < M ∧
  (n₂ ≠ 0 → ratAbs (orient3 base e₁.start e₁.finish e₂.start) < M * ratAbs n₂) ∧
  (n₂ - det ≠ 0 → ratAbs (orient3 base e₁.start e₁.finish e₂.finish) < M * ratAbs (n₂ - det)) ∧
  (n₁ ≠ 0 → ratAbs (orient3 e₂.start e₂.finish base e₁.start) < M * ratAbs n₁) ∧
  (n₁ - det ≠ 0 → ratAbs (orient3 e₂.start e₂.finish e₁.finish base) < M * ratAbs (n₁ - det))

private theorem ratAbs_neg (a : Rational) : ratAbs (-a) = ratAbs a := by
  rcases rat_trichotomy a with hNeg | hZ | hPos
  · unfold ratAbs; rw [ite_eq_left (rat_neg_pos hNeg).1, ite_eq_right (fun h => hNeg.2 h)]
  · subst hZ; have h0 : -(0 : Rational) = 0 := by ring1
    rw [h0]
  · unfold ratAbs; rw [ite_eq_right (fun h => (rat_neg_neg hPos).2 h), ite_eq_left hPos.1]; ring1

private theorem sign_linear_pos_M {M a c : Rational}
    (hDom : ratAbs c < M * ratAbs a) :
    (0 < a → 0 < M * a + c) ∧ (a < 0 → M * a + c < 0) := by
  constructor
  · intro ha
    have habs : ratAbs a = a := by unfold ratAbs; rw [ite_eq_left ha.1]
    rw [habs] at hDom
    have hc : -c ≤ ratAbs c := rat_neg_le_ratAbs c
    have hLt : -c < M * a := ⟨Order.Basic.le_trans _ _ _ hc hDom.1,
      fun hGe => hDom.2 (Order.Basic.le_trans _ _ _ hGe hc)⟩
    have h1 := rat_sub_pos hLt
    have hEq : M * a - (-c) = M * a + c := by ring1
    rw [hEq] at h1; exact h1
  · intro ha
    have habs : ratAbs a = -a := by
      unfold ratAbs; rw [ite_eq_right (fun h => ha.2 h)]
    rw [habs] at hDom
    have hc : c ≤ ratAbs c := rat_le_ratAbs c
    have hLt : c < M * (-a) := ⟨Order.Basic.le_trans _ _ _ hc hDom.1,
      fun hGe => hDom.2 (Order.Basic.le_trans _ _ _ hGe hc)⟩
    have h1 := rat_neg_neg (rat_sub_pos hLt)
    have hEq : -(M * (-a) - c) = M * a + c := by ring1
    rw [hEq] at h1; exact h1

private theorem sign_linear_pos_M_iff {M a c : Rational}
    (ha : a ≠ 0) (hDom : ratAbs c < M * ratAbs a) :
    (0 < M * a + c ↔ 0 < a) ∧ (M * a + c < 0 ↔ a < 0) := by
  have hS := sign_linear_pos_M hDom
  refine ⟨⟨fun h => ?_, hS.1⟩, ⟨fun h => ?_, hS.2⟩⟩
  · rcases rat_pos_or_neg_of_ne ha with hp | hn
    · exact hp
    · exact False.elim (rat_lt_asymm h (hS.2 hn))
  · rcases rat_pos_or_neg_of_ne ha with hp | hn
    · exact False.elim (rat_lt_asymm (hS.1 hp) h)
    · exact hn

private theorem sign_linear_neg_M_iff {M a c : Rational}
    (ha : a ≠ 0) (hDom : ratAbs c < M * ratAbs a) :
    ((-M) * a + c < 0 ↔ 0 < a) ∧ (0 < (-M) * a + c ↔ a < 0) := by
  have hD' : ratAbs c < M * ratAbs (-a) := by rw [ratAbs_neg]; exact hDom
  have hS := sign_linear_pos_M_iff (rat_neg_ne_zero ha) hD'
  have hFlip : (-M) * a + c = M * (-a) + c := by ring1
  rw [hFlip]
  exact ⟨⟨fun h => rat_pos_of_neg_neg (hS.2.mp h), fun h => hS.2.mpr (rat_neg_neg h)⟩,
         ⟨fun h => rat_neg_of_neg_pos (hS.1.mp h), fun h => hS.1.mpr (rat_neg_pos h)⟩⟩

private theorem orient3_add_a_rl (a t b c d : Point3) :
    orient3 (Point3.add a t) b c d =
      orient3 a b c d - Point3.dot t (cross (Point3.sub c b) (Point3.sub d b)) := by
  unfold orient3 Point3.dot Point3.add Point3.sub cross; ring1

private theorem orient3_add_c_rl (a b c t d : Point3) :
    orient3 a b (Point3.add c t) d =
      orient3 a b c d + Point3.dot t (cross (Point3.sub d a) (Point3.sub b a)) := by
  unfold orient3 Point3.dot Point3.add Point3.sub cross; ring1

private theorem orient3_add_d_rl (a b c d t : Point3) :
    orient3 a b c (Point3.add d t) =
      orient3 a b c d + Point3.dot t (cross (Point3.sub b a) (Point3.sub c a)) := by
  unfold orient3 Point3.dot Point3.add Point3.sub cross; ring1

private theorem orient3_distant_P (ax : RationalProjectionAxis) (base : Point3) (s : Rational)
    (e₁ e₂ : Segment3) :
    orient3 (Point3.add base (Point3.scale s (cross ax.axisU ax.axisV)))
        e₁.start e₁.finish e₂.start =
      s * cross2D (sub2D (project2D ax e₂.start) (project2D ax e₁.start))
            (sub2D (project2D ax e₁.finish) (project2D ax e₁.start)) +
        orient3 base e₁.start e₁.finish e₂.start := by
  rw [orient3_add_a_rl, Point3.dot_scale_left, dot_cross_cross,
      Point3.dot_sub_right, Point3.dot_sub_right, Point3.dot_sub_right, Point3.dot_sub_right]
  unfold project2D sub2D cross2D; ring1

private theorem orient3_distant_Q (ax : RationalProjectionAxis) (base : Point3) (s : Rational)
    (e₁ e₂ : Segment3) :
    orient3 (Point3.add base (Point3.scale s (cross ax.axisU ax.axisV)))
        e₁.start e₁.finish e₂.finish =
      s * (cross2D (sub2D (project2D ax e₂.start) (project2D ax e₁.start))
            (sub2D (project2D ax e₁.finish) (project2D ax e₁.start)) -
          cross2D (sub2D (project2D ax e₁.finish) (project2D ax e₁.start))
            (sub2D (project2D ax e₂.finish) (project2D ax e₂.start))) +
        orient3 base e₁.start e₁.finish e₂.finish := by
  rw [orient3_add_a_rl, Point3.dot_scale_left, dot_cross_cross,
      Point3.dot_sub_right, Point3.dot_sub_right, Point3.dot_sub_right, Point3.dot_sub_right]
  unfold project2D sub2D cross2D; ring1

private theorem orient3_distant_OA (ax : RationalProjectionAxis) (base : Point3) (s : Rational)
    (e₁ e₂ : Segment3) :
    orient3 e₂.start e₂.finish
        (Point3.add base (Point3.scale s (cross ax.axisU ax.axisV))) e₁.start =
      s * (-cross2D (sub2D (project2D ax e₂.start) (project2D ax e₁.start))
            (sub2D (project2D ax e₂.finish) (project2D ax e₂.start))) +
        orient3 e₂.start e₂.finish base e₁.start := by
  rw [orient3_add_c_rl, Point3.dot_scale_left, dot_cross_cross,
      Point3.dot_sub_right, Point3.dot_sub_right, Point3.dot_sub_right, Point3.dot_sub_right]
  unfold project2D sub2D cross2D; ring1

private theorem orient3_distant_BO (ax : RationalProjectionAxis) (base : Point3) (s : Rational)
    (e₁ e₂ : Segment3) :
    orient3 e₂.start e₂.finish e₁.finish
        (Point3.add base (Point3.scale s (cross ax.axisU ax.axisV))) =
      s * (cross2D (sub2D (project2D ax e₂.start) (project2D ax e₁.start))
            (sub2D (project2D ax e₂.finish) (project2D ax e₂.start)) -
          cross2D (sub2D (project2D ax e₁.finish) (project2D ax e₁.start))
            (sub2D (project2D ax e₂.finish) (project2D ax e₂.start))) +
        orient3 e₂.start e₂.finish e₁.finish base := by
  rw [orient3_add_d_rl, Point3.dot_scale_left, dot_cross_cross,
      Point3.dot_sub_right, Point3.dot_sub_right, Point3.dot_sub_right, Point3.dot_sub_right]
  unfold project2D sub2D cross2D; ring1

private theorem det_mul_det_3d (u v w a b c : Point3) :
    Point3.dot u (cross v w) * Point3.dot a (cross b c) =
      Point3.dot u a * (Point3.dot v b * Point3.dot w c - Point3.dot v c * Point3.dot w b) -
      Point3.dot u b * (Point3.dot v a * Point3.dot w c - Point3.dot v c * Point3.dot w a) +
      Point3.dot u c * (Point3.dot v a * Point3.dot w b - Point3.dot v b * Point3.dot w a) := by
  unfold Point3.dot cross; ring1

private theorem orient3_height_cramer_identity (ax : RationalProjectionAxis) (e₁ e₂ : Segment3) :
    let p₁ := project2D ax e₁.start
    let q₁ := project2D ax e₁.finish
    let p₂ := project2D ax e₂.start
    let q₂ := project2D ax e₂.finish
    let d₁ := sub2D q₁ p₁
    let d₂ := sub2D q₂ p₂
    let dp := sub2D p₂ p₁
    let det := cross2D d₁ d₂
    let n₁ := cross2D dp d₂
    let n₂ := cross2D dp d₁
    orient3 (Point3.ofInt 0 0 0) ax.axisU ax.axisV ax.view *
        orient3 e₂.start e₂.finish e₁.start e₁.finish =
      det * (height ax e₁.start - height ax e₂.start) +
        n₁ * (height ax e₁.finish - height ax e₁.start) -
        n₂ * (height ax e₂.finish - height ax e₂.start) := by
  have hZ0 : Cast.fromInt 0 = (0 : Rational) := by decide
  have hD : orient3 (Point3.ofInt 0 0 0) ax.axisU ax.axisV ax.view =
      Point3.dot ax.axisU (cross ax.axisV ax.view) := by
    unfold orient3 Point3.dot Point3.sub Point3.ofInt cross
    dsimp only; rw [hZ0]; ring1
  have hO : orient3 e₂.start e₂.finish e₁.start e₁.finish =
      Point3.dot (Point3.sub e₂.finish e₂.start)
        (cross (Point3.sub e₁.start e₂.start) (Point3.sub e₁.finish e₂.start)) := rfl
  dsimp only
  rw [hD, hO, det_mul_det_3d,
      Point3.dot_sub_right, Point3.dot_sub_right, Point3.dot_sub_right,
      Point3.dot_sub_right, Point3.dot_sub_right, Point3.dot_sub_right,
      Point3.dot_sub_right, Point3.dot_sub_right, Point3.dot_sub_right]
  unfold project2D height sub2D cross2D; ring1

private theorem orient3_eq_height_diff_mul_det (ax : RationalProjectionAxis) (e₁ e₂ : Segment3)
    (hDet : cross2D (sub2D (project2D ax e₁.finish) (project2D ax e₁.start))
        (sub2D (project2D ax e₂.finish) (project2D ax e₂.start)) ≠ 0) :
    let p₁ := project2D ax e₁.start
    let q₁ := project2D ax e₁.finish
    let p₂ := project2D ax e₂.start
    let q₂ := project2D ax e₂.finish
    let d₁ := sub2D q₁ p₁
    let d₂ := sub2D q₂ p₂
    let dp := sub2D p₂ p₁
    let det := cross2D d₁ d₂
    let s := cross2D dp d₂ / det
    let t := cross2D dp d₁ / det
    orient3 (Point3.ofInt 0 0 0) ax.axisU ax.axisV ax.view *
        orient3 e₂.start e₂.finish e₁.start e₁.finish =
      (height ax (e₁.atParam s) - height ax (e₂.atParam t)) * det := by
  dsimp only
  set p₁ := project2D ax e₁.start
  set q₁ := project2D ax e₁.finish
  set p₂ := project2D ax e₂.start
  set q₂ := project2D ax e₂.finish
  set d₁ := sub2D q₁ p₁
  set d₂ := sub2D q₂ p₂
  set dp := sub2D p₂ p₁
  set det := cross2D d₁ d₂
  set n₁ := cross2D dp d₂
  set n₂ := cross2D dp d₁
  have hLin : ∀ (seg : Segment3) (u : Rational),
      height ax (seg.atParam u) = height ax seg.start + u * (height ax seg.finish - height ax seg.start) := by
    intro seg u
    unfold height Segment3.atParam Point3.dot Point3.add Point3.scale Point3.sub; ring1
  rw [hLin e₁ (n₁ / det), hLin e₂ (n₂ / det)]
  have hExp : (height ax e₁.start + n₁ / det * (height ax e₁.finish - height ax e₁.start) -
      (height ax e₂.start + n₂ / det * (height ax e₂.finish - height ax e₂.start))) * det =
      det * (height ax e₁.start - height ax e₂.start) +
        (n₁ / det * det) * (height ax e₁.finish - height ax e₁.start) -
        (n₂ / det * det) * (height ax e₂.finish - height ax e₂.start) := by ring1
  rw [hExp, div_mul_cancel_of_ne _ _ hDet, div_mul_cancel_of_ne _ _ hDet]
  exact orient3_height_cramer_identity ax e₁ e₂

private theorem bboxesDisjoint2D_false_of_open_hit {p₁ q₁ p₂ q₂ : Rational × Rational}
    {s t : Rational} (hs0 : 0 < s) (hs1 : s < 1) (ht0 : 0 < t) (ht1 : t < 1)
    (hx : p₁.1 + s * (q₁.1 - p₁.1) = p₂.1 + t * (q₂.1 - p₂.1))
    (hy : p₁.2 + s * (q₁.2 - p₁.2) = p₂.2 + t * (q₂.2 - p₂.2)) :
    bboxesDisjoint2D p₁ q₁ p₂ q₂ = false := by
  have hBetween : ∀ (a b u : Rational), 0 < u → u < 1 →
      (if a ≤ b then a else b) ≤ a + u * (b - a) ∧
      a + u * (b - a) ≤ (if a ≤ b then b else a) := by
    intro a b u hu0 hu1
    have h1mu : 0 < 1 - u := rat_sub_pos hu1
    by_cases hab : a ≤ b
    · rw [ite_eq_left hab, ite_eq_left hab]
      have hba : 0 ≤ b - a := by
        have h := Order.Arithmetic.add_le_add_right_direct hab (-a)
        have hL : a + -a = 0 := by ring1
        have hR : b + -a = b - a := by ring1
        rw [hL, hR] at h; exact h
      have hL1 : 0 ≤ u * (b - a) := by
        have h := Order.Arithmetic.mul_le_mul_of_nonneg_left_direct hba hu0.1
        have hz : u * 0 = 0 := by ring1
        rw [hz] at h; exact h
      have hR1 : 0 ≤ (1 - u) * (b - a) := by
        have h := Order.Arithmetic.mul_le_mul_of_nonneg_left_direct hba h1mu.1
        have hz : (1 - u) * 0 = 0 := by ring1
        rw [hz] at h; exact h
      constructor
      · have h := Order.Arithmetic.add_le_add_right_direct hL1 a
        have hA : 0 + a = a := by ring1
        have hB : u * (b - a) + a = a + u * (b - a) := by ring1
        rw [hA, hB] at h; exact h
      · have h := Order.Arithmetic.add_le_add_right_direct hR1 (a + u * (b - a))
        have hA : 0 + (a + u * (b - a)) = a + u * (b - a) := by ring1
        have hB : (1 - u) * (b - a) + (a + u * (b - a)) = b := by ring1
        rw [hA, hB] at h; exact h
    · rw [ite_eq_right hab, ite_eq_right hab]
      have hba : b ≤ a := by
        cases Order.Basic.le_total a b with
        | inl h => exact False.elim (hab h)
        | inr h => exact h
      have hab' : 0 ≤ a - b := by
        have h := Order.Arithmetic.add_le_add_right_direct hba (-b)
        have hL : b + -b = 0 := by ring1
        have hR : a + -b = a - b := by ring1
        rw [hL, hR] at h; exact h
      have hL1 : 0 ≤ (1 - u) * (a - b) := by
        have h := Order.Arithmetic.mul_le_mul_of_nonneg_left_direct hab' h1mu.1
        have hz : (1 - u) * 0 = 0 := by ring1
        rw [hz] at h; exact h
      have hR1 : 0 ≤ u * (a - b) := by
        have h := Order.Arithmetic.mul_le_mul_of_nonneg_left_direct hab' hu0.1
        have hz : u * 0 = 0 := by ring1
        rw [hz] at h; exact h
      constructor
      · have h := Order.Arithmetic.add_le_add_right_direct hL1 b
        have hA : 0 + b = b := by ring1
        have hB : (1 - u) * (a - b) + b = a + u * (b - a) := by ring1
        rw [hA, hB] at h; exact h
      · have h := Order.Arithmetic.add_le_add_right_direct hR1 (a + u * (b - a))
        have hA : 0 + (a + u * (b - a)) = a + u * (b - a) := by ring1
        have hB : u * (a - b) + (a + u * (b - a)) = a := by ring1
        rw [hA, hB] at h; exact h
  have ⟨hx1Lo, hx1Hi⟩ := hBetween p₁.1 q₁.1 s hs0 hs1
  have ⟨hx2Lo, hx2Hi⟩ := hBetween p₂.1 q₂.1 t ht0 ht1
  have ⟨hy1Lo, hy1Hi⟩ := hBetween p₁.2 q₁.2 s hs0 hs1
  have ⟨hy2Lo, hy2Hi⟩ := hBetween p₂.2 q₂.2 t ht0 ht1
  have hNotX1 : ¬ ((if p₁.1 ≤ q₁.1 then q₁.1 else p₁.1) < (if p₂.1 ≤ q₂.1 then p₂.1 else q₂.1)) :=
    fun h => h.2 (Order.Basic.le_trans _ _ _ (hx ▸ hx2Lo) hx1Hi)
  have hNotX2 : ¬ ((if p₂.1 ≤ q₂.1 then q₂.1 else p₂.1) < (if p₁.1 ≤ q₁.1 then p₁.1 else q₁.1)) :=
    fun h => h.2 (Order.Basic.le_trans _ _ _ (hx.symm ▸ hx1Lo) hx2Hi)
  have hNotY1 : ¬ ((if p₁.2 ≤ q₁.2 then q₁.2 else p₁.2) < (if p₂.2 ≤ q₂.2 then p₂.2 else q₂.2)) :=
    fun h => h.2 (Order.Basic.le_trans _ _ _ (hy ▸ hy2Lo) hy1Hi)
  have hNotY2 : ¬ ((if p₂.2 ≤ q₂.2 then q₂.2 else p₂.2) < (if p₁.2 ≤ q₁.2 then p₁.2 else q₁.2)) :=
    fun h => h.2 (Order.Basic.le_trans _ _ _ (hy.symm ▸ hy1Lo) hy2Hi)
  unfold bboxesDisjoint2D
  dsimp only
  rw [decide_eq_false hNotX1, decide_eq_false hNotX2, decide_eq_false hNotY1, decide_eq_false hNotY2]
  rfl

private theorem div_in_open_of_pos_bounds {n d : Rational} (hd : 0 < d) (h0 : 0 < n) (h1 : n < d) :
    (0 : Rational) < n / d ∧ n / d < 1 := by
  have hdNe : d ≠ 0 := fun h => hd.2 (h ▸ Order.Basic.le_refl (0 : Rational))
  refine ⟨rat_div_pos h0 hd, ?_⟩
  have hEq : 1 - n / d = (d - n) / d := by
    apply mul_right_cancel_of_ne hdNe
    have hL : (1 - n / d) * d = d - n / d * d := by ring1
    rw [hL, div_mul_cancel_of_ne _ _ hdNe, div_mul_cancel_of_ne _ _ hdNe]
  exact rat_lt_of_sub_pos (hEq ▸ rat_div_pos (rat_sub_pos h1) hd)

private theorem div_in_open_of_neg_bounds {n d : Rational} (hd : d < 0) (h0 : d < n) (h1 : n < 0) :
    (0 : Rational) < n / d ∧ n / d < 1 := by
  have hNegD : 0 < -d := rat_neg_pos hd
  have hdNe : d ≠ 0 := fun h => hd.2 (h ▸ Order.Basic.le_refl (0 : Rational))
  have hNegDNe : -d ≠ 0 := rat_neg_ne_zero hdNe
  have hFlip : n / d = (-n) / (-d) := by
    apply mul_right_cancel_of_ne hNegDNe
    rw [div_mul_cancel_of_ne _ _ hNegDNe]
    have h1' : n / d * (-d) = -(n / d * d) := by ring1
    rw [h1', div_mul_cancel_of_ne _ _ hdNe]
  rw [hFlip]
  exact div_in_open_of_pos_bounds hNegD (rat_neg_pos h1)
    (rat_lt_of_sub_pos (by
      have h := rat_sub_pos h0
      have hEq : n - d = -d - (-n) := by ring1
      rw [← hEq]; exact h))

/-- Abstract kernel of `detectEdgeCrossing` parameterized by atomic variables so reductions avoid
re-unfolding `project2D`/`sub2D`/`cross2D` terms during `isDefEq`. -/
private def detectCrossingKernel (id₁ id₂ : Nat × Nat) (bb : Bool)
    (d₁ d₂ : Rational × Rational) (det n₁ n₂ s t h1 h2 : Rational) : Option CrossingEvent :=
  if bb then none
  else if det = 0 then none
  else
    let inOpen : Bool :=
      if 0 < det then decide (0 < n₁ ∧ n₁ < det ∧ 0 < n₂ ∧ n₂ < det)
      else decide (det < n₁ ∧ n₁ < 0 ∧ det < n₂ ∧ n₂ < 0)
    if inOpen then
      if h1 = h2 then none
      else
        let overIsFirst := decide (h2 < h1)
        let dOver := if overIsFirst then d₁ else d₂
        let dUnder := if overIsFirst then d₂ else d₁
        let sign := if cross2D dOver dUnder < 0 then CrossingSign.positive
          else CrossingSign.negative
        some ⟨id₁, id₂, s, t, overIsFirst, sign⟩
    else none

private theorem detectCrossingKernel_det_zero (id₁ id₂ : Nat × Nat) (bb : Bool)
    (d₁ d₂ : Rational × Rational) (det n₁ n₂ s t h1 h2 : Rational) (hDet0 : det = 0) :
    detectCrossingKernel id₁ id₂ bb d₁ d₂ det n₁ n₂ s t h1 h2 = none := by
  unfold detectCrossingKernel
  cases bb with
  | true => rfl
  | false => change (if det = 0 then none else _) = none; rw [ite_eq_left hDet0]

private theorem detectCrossingKernel_pos_in (id₁ id₂ : Nat × Nat)
    (d₁ d₂ : Rational × Rational) (det n₁ n₂ s t h1 h2 : Rational)
    (hDetNe : det ≠ 0) (hDetPos : 0 < det)
    (hIn : 0 < n₁ ∧ n₁ < det ∧ 0 < n₂ ∧ n₂ < det) :
    detectCrossingKernel id₁ id₂ false d₁ d₂ det n₁ n₂ s t h1 h2 =
      if h1 = h2 then none
      else
        let overIsFirst := decide (h2 < h1)
        let dOver := if overIsFirst then d₁ else d₂
        let dUnder := if overIsFirst then d₂ else d₁
        let sign := if cross2D dOver dUnder < 0 then CrossingSign.positive
          else CrossingSign.negative
        some ⟨id₁, id₂, s, t, overIsFirst, sign⟩ := by
  unfold detectCrossingKernel
  dsimp only
  rw [ite_eq_right hDetNe, ite_eq_left hDetPos, decide_eq_true hIn]; rfl

private theorem detectCrossingKernel_pos_out (id₁ id₂ : Nat × Nat) (bb : Bool)
    (d₁ d₂ : Rational × Rational) (det n₁ n₂ s t h1 h2 : Rational)
    (hDetNe : det ≠ 0) (hDetPos : 0 < det)
    (hOut : ¬ (0 < n₁ ∧ n₁ < det ∧ 0 < n₂ ∧ n₂ < det)) :
    detectCrossingKernel id₁ id₂ bb d₁ d₂ det n₁ n₂ s t h1 h2 = none := by
  unfold detectCrossingKernel
  cases bb with
  | true => rfl
  | false =>
      dsimp only
      rw [ite_eq_right hDetNe, ite_eq_left hDetPos, decide_eq_false hOut]; rfl

private theorem detectCrossingKernel_neg_in (id₁ id₂ : Nat × Nat)
    (d₁ d₂ : Rational × Rational) (det n₁ n₂ s t h1 h2 : Rational)
    (hDetNe : det ≠ 0) (hNotDetPos : ¬ (0 < det))
    (hIn : det < n₁ ∧ n₁ < 0 ∧ det < n₂ ∧ n₂ < 0) :
    detectCrossingKernel id₁ id₂ false d₁ d₂ det n₁ n₂ s t h1 h2 =
      if h1 = h2 then none
      else
        let overIsFirst := decide (h2 < h1)
        let dOver := if overIsFirst then d₁ else d₂
        let dUnder := if overIsFirst then d₂ else d₁
        let sign := if cross2D dOver dUnder < 0 then CrossingSign.positive
          else CrossingSign.negative
        some ⟨id₁, id₂, s, t, overIsFirst, sign⟩ := by
  unfold detectCrossingKernel
  dsimp only
  rw [ite_eq_right hDetNe, ite_eq_right hNotDetPos, decide_eq_true hIn]; rfl

private theorem detectCrossingKernel_neg_out (id₁ id₂ : Nat × Nat) (bb : Bool)
    (d₁ d₂ : Rational × Rational) (det n₁ n₂ s t h1 h2 : Rational)
    (hDetNe : det ≠ 0) (hNotDetPos : ¬ (0 < det))
    (hOut : ¬ (det < n₁ ∧ n₁ < 0 ∧ det < n₂ ∧ n₂ < 0)) :
    detectCrossingKernel id₁ id₂ bb d₁ d₂ det n₁ n₂ s t h1 h2 = none := by
  unfold detectCrossingKernel
  cases bb with
  | true => rfl
  | false =>
      dsimp only
      rw [ite_eq_right hDetNe, ite_eq_right hNotDetPos, decide_eq_false hOut]; rfl

private theorem edgeOverSign_explicit (ax : RationalProjectionAxis) (e₁ e₂ : Segment3) :
    let p₁ := project2D ax e₁.start
    let q₁ := project2D ax e₁.finish
    let p₂ := project2D ax e₂.start
    let q₂ := project2D ax e₂.finish
    let d₁ := sub2D q₁ p₁
    let d₂ := sub2D q₂ p₂
    let dp := sub2D p₂ p₁
    let det := cross2D d₁ d₂
    let n₁ := cross2D dp d₂
    let n₂ := cross2D dp d₁
    let oAB := orient3 e₂.start e₂.finish e₁.start e₁.finish
    edgeOverSign ax e₁ e₂ =
      if 0 < det ∧ 0 < n₁ ∧ n₁ < det ∧ 0 < n₂ ∧ n₂ < det ∧ 0 < oAB then -1
      else if det < 0 ∧ det < n₁ ∧ n₁ < 0 ∧ det < n₂ ∧ n₂ < 0 ∧ oAB < 0 then 1
      else 0 := by
  dsimp only
  set p₁ := project2D ax e₁.start
  set q₁ := project2D ax e₁.finish
  set p₂ := project2D ax e₂.start
  set q₂ := project2D ax e₂.finish
  set d₁ := sub2D q₁ p₁
  set d₂ := sub2D q₂ p₂
  set dp := sub2D p₂ p₁
  set det := cross2D d₁ d₂
  set n₁ := cross2D dp d₂
  set n₂ := cross2D dp d₁
  set s := n₁ / det
  set t := n₂ / det
  set h1 := height ax (e₁.atParam s)
  set h2 := height ax (e₂.atParam t)
  set oAB := orient3 e₂.start e₂.finish e₁.start e₁.finish
  have hDetEq : detectEdgeCrossing ax (0, 0) (1, 0) e₁ e₂ =
      detectCrossingKernel (0, 0) (1, 0) (bboxesDisjoint2D p₁ q₁ p₂ q₂) d₁ d₂ det n₁ n₂ s t h1 h2 :=
    rfl
  have hDPos : 0 < orient3 (Point3.ofInt 0 0 0) ax.axisU ax.axisV ax.view := ax.rightHanded
  have hEvalNone : ∀ (hNone : detectEdgeCrossing ax (0, 0) (1, 0) e₁ e₂ = none),
      edgeOverSign ax e₁ e₂ = 0 := by
    intro hNone; unfold edgeOverSign; rw [hNone]
  cases decEq det 0 with
  | isTrue hDet0 =>
      have hNot1 : ¬ (0 < det ∧ 0 < n₁ ∧ n₁ < det ∧ 0 < n₂ ∧ n₂ < det ∧ 0 < oAB) := fun h =>
        rat_lt_irrefl (hDet0 ▸ h.1)
      have hNot2 : ¬ (det < 0 ∧ det < n₁ ∧ n₁ < 0 ∧ det < n₂ ∧ n₂ < 0 ∧ oAB < 0) := fun h =>
        rat_lt_irrefl (hDet0 ▸ h.1)
      rw [ite_eq_right hNot1, ite_eq_right hNot2]
      exact hEvalNone (hDetEq.trans (detectCrossingKernel_det_zero _ _ _ _ _ _ _ _ _ _ _ _ hDet0))
  | isFalse hDetNe =>
      have hH := orient3_eq_height_diff_mul_det ax e₁ e₂ hDetNe
      dsimp only at hH
      have hCr := cramer2D_hit p₁ d₁ p₂ d₂ hDetNe
      dsimp only at hCr
      rcases rat_pos_or_neg_of_ne hDetNe with hDetPos | hDetNeg
      · have hNot2 : ¬ (det < 0 ∧ det < n₁ ∧ n₁ < 0 ∧ det < n₂ ∧ n₂ < 0 ∧ oAB < 0) := fun h =>
          rat_lt_asymm hDetPos h.1
        rw [ite_eq_right hNot2]
        by_cases hIn : 0 < n₁ ∧ n₁ < det ∧ 0 < n₂ ∧ n₂ < det
        · have hs := div_in_open_of_pos_bounds hDetPos hIn.1 hIn.2.1
          have ht := div_in_open_of_pos_bounds hDetPos hIn.2.2.1 hIn.2.2.2
          have hBBFalse : bboxesDisjoint2D p₁ q₁ p₂ q₂ = false :=
            bboxesDisjoint2D_false_of_open_hit hs.1 hs.2 ht.1 ht.2 hCr.1 hCr.2
          have hOverIff : (0 < oAB) ↔ (h2 < h1) := by
            constructor
            · intro ho
              have hProd : 0 < (h1 - h2) * det := hH ▸ rat_mul_pos hDPos ho
              have hComm : det * (h1 - h2) = (h1 - h2) * det := by ring1
              exact rat_lt_of_sub_pos (rat_pos_of_mul_pos_left hDetPos (hComm.symm ▸ hProd))
            · intro hh
              have hProd : 0 < orient3 (Point3.ofInt 0 0 0) ax.axisU ax.axisV ax.view * oAB :=
                hH.symm ▸ rat_mul_pos (rat_sub_pos hh) hDetPos
              exact rat_pos_of_mul_pos_left hDPos hProd
          have hNotNegDet : ¬ (det < 0) := fun h => rat_lt_asymm hDetPos h
          have hStep :=
            (hDetEq.trans (congrArg (fun b =>
              detectCrossingKernel (0, 0) (1, 0) b d₁ d₂ det n₁ n₂ s t h1 h2) hBBFalse)).trans
            (detectCrossingKernel_pos_in _ _ _ _ _ _ _ _ _ _ _ hDetNe hDetPos hIn)
          unfold edgeOverSign
          rw [hStep]
          by_cases hoAB : 0 < oAB
          · have hh : h2 < h1 := hOverIff.mp hoAB
            have hNeH : h1 ≠ h2 := fun h => rat_lt_irrefl (h ▸ hh)
            rw [ite_eq_right hNeH, decide_eq_true hh]
            have hCond : 0 < det ∧ 0 < n₁ ∧ n₁ < det ∧ 0 < n₂ ∧ n₂ < det ∧ 0 < oAB :=
              ⟨hDetPos, hIn.1, hIn.2.1, hIn.2.2.1, hIn.2.2.2, hoAB⟩
            rw [ite_eq_left hCond]
            dsimp only
            have hIfT : ∀ {α : Type} (a b : α), (if true = true then a else b) = a := fun _ _ => rfl
            rw [hIfT, hIfT, hIfT]
            have hNotNeg : ¬ (cross2D d₁ d₂ < 0) := hNotNegDet
            rw [ite_eq_right hNotNeg]
            rfl
          · have hNotHH : ¬ (h2 < h1) := fun h => hoAB (hOverIff.mpr h)
            have hNotCond : ¬ (0 < det ∧ 0 < n₁ ∧ n₁ < det ∧ 0 < n₂ ∧ n₂ < det ∧ 0 < oAB) :=
              fun h => hoAB h.2.2.2.2.2
            rw [ite_eq_right hNotCond]
            cases decEq h1 h2 with
            | isTrue hEqH => rw [ite_eq_left hEqH]
            | isFalse hNeH =>
                rw [ite_eq_right hNeH, decide_eq_false hNotHH]
                rfl
        · have hNot1 : ¬ (0 < det ∧ 0 < n₁ ∧ n₁ < det ∧ 0 < n₂ ∧ n₂ < det ∧ 0 < oAB) := fun h =>
            hIn ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
          rw [ite_eq_right hNot1]
          exact hEvalNone (hDetEq.trans
            (detectCrossingKernel_pos_out _ _ _ _ _ _ _ _ _ _ _ _ hDetNe hDetPos hIn))
      · have hNot1 : ¬ (0 < det ∧ 0 < n₁ ∧ n₁ < det ∧ 0 < n₂ ∧ n₂ < det ∧ 0 < oAB) := fun h =>
          rat_lt_asymm h.1 hDetNeg
        have hNotDetPos : ¬ (0 < det) := fun h => rat_lt_asymm h hDetNeg
        rw [ite_eq_right hNot1]
        by_cases hIn : det < n₁ ∧ n₁ < 0 ∧ det < n₂ ∧ n₂ < 0
        · have hs := div_in_open_of_neg_bounds hDetNeg hIn.1 hIn.2.1
          have ht := div_in_open_of_neg_bounds hDetNeg hIn.2.2.1 hIn.2.2.2
          have hBBFalse : bboxesDisjoint2D p₁ q₁ p₂ q₂ = false :=
            bboxesDisjoint2D_false_of_open_hit hs.1 hs.2 ht.1 ht.2 hCr.1 hCr.2
          have hOverIff : (oAB < 0) ↔ (h2 < h1) := by
            constructor
            · intro ho
              have hProd : (h1 - h2) * det < 0 := hH ▸ rat_mul_neg_of_pos_neg hDPos ho
              have hNegProd : 0 < (-det) * (h1 - h2) := by
                have h1' := rat_neg_pos hProd
                have hEq : -((h1 - h2) * det) = (-det) * (h1 - h2) := by ring1
                rw [hEq] at h1'; exact h1'
              exact rat_lt_of_sub_pos (rat_pos_of_mul_pos_left (rat_neg_pos hDetNeg) hNegProd)
            · intro hh
              have hProd : orient3 (Point3.ofInt 0 0 0) ax.axisU ax.axisV ax.view * oAB < 0 :=
                hH.symm ▸ rat_mul_neg_of_pos_neg (rat_sub_pos hh) hDetNeg
              exact rat_neg_of_mul_neg_left hDPos hProd
          have hStep :=
            (hDetEq.trans (congrArg (fun b =>
              detectCrossingKernel (0, 0) (1, 0) b d₁ d₂ det n₁ n₂ s t h1 h2) hBBFalse)).trans
            (detectCrossingKernel_neg_in _ _ _ _ _ _ _ _ _ _ _ hDetNe hNotDetPos hIn)
          unfold edgeOverSign
          rw [hStep]
          by_cases hoAB : oAB < 0
          · have hh : h2 < h1 := hOverIff.mp hoAB
            have hNeH : h1 ≠ h2 := fun h => rat_lt_irrefl (h ▸ hh)
            rw [ite_eq_right hNeH, decide_eq_true hh]
            have hCond : det < 0 ∧ det < n₁ ∧ n₁ < 0 ∧ det < n₂ ∧ n₂ < 0 ∧ oAB < 0 :=
              ⟨hDetNeg, hIn.1, hIn.2.1, hIn.2.2.1, hIn.2.2.2, hoAB⟩
            rw [ite_eq_left hCond]
            dsimp only
            have hIfT : ∀ {α : Type} (a b : α), (if true = true then a else b) = a := fun _ _ => rfl
            rw [hIfT, hIfT, hIfT]
            have hNeg : cross2D d₁ d₂ < 0 := hDetNeg
            rw [ite_eq_left hNeg]
            rfl
          · have hNotHH : ¬ (h2 < h1) := fun h => hoAB (hOverIff.mpr h)
            have hNotCond : ¬ (det < 0 ∧ det < n₁ ∧ n₁ < 0 ∧ det < n₂ ∧ n₂ < 0 ∧ oAB < 0) :=
              fun h => hoAB h.2.2.2.2.2
            rw [ite_eq_right hNotCond]
            cases decEq h1 h2 with
            | isTrue hEqH => rw [ite_eq_left hEqH]
            | isFalse hNeH =>
                rw [ite_eq_right hNeH, decide_eq_false hNotHH]
                rfl
        · have hNot2 : ¬ (det < 0 ∧ det < n₁ ∧ n₁ < 0 ∧ det < n₂ ∧ n₂ < 0 ∧ oAB < 0) := fun h =>
            hIn ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
          rw [ite_eq_right hNot2]
          exact hEvalNone (hDetEq.trans
            (detectCrossingKernel_neg_out _ _ _ _ _ _ _ _ _ _ _ _ hDetNe hNotDetPos hIn))

/-- Single-edge distant-apex identity (apex far BELOW the screen along `-(axisU × axisV)`):
`pierce(e₂, △(base - M·dir, e₁.start, e₁.finish)) = -edgeOverSign ax e₁ e₂`. -/
theorem segmentTrianglePierceSign_distant_below {M : Rational} {ax : RationalProjectionAxis}
    {base : Point3} {e₁ e₂ : Segment3}
    (hGen : PairProjGeneric ax e₁ e₂) (hBound : DistantApexBound M ax base e₁ e₂) :
    segmentTrianglePierceSign e₂
        ⟨Point3.add base (Point3.scale (-M) (cross ax.axisU ax.axisV)), e₁.start, e₁.finish⟩ =
      -edgeOverSign ax e₁ e₂ := by
  rw [edgeOverSign_explicit]
  unfold segmentTrianglePierceSign
  dsimp only
  rw [orient3_distant_P, orient3_distant_Q, orient3_distant_OA, orient3_distant_BO]
  set p₁ := project2D ax e₁.start
  set q₁ := project2D ax e₁.finish
  set p₂ := project2D ax e₂.start
  set q₂ := project2D ax e₂.finish
  set d₁ := sub2D q₁ p₁
  set d₂ := sub2D q₂ p₂
  set dp := sub2D p₂ p₁
  set det := cross2D d₁ d₂
  set n₁ := cross2D dp d₂
  set n₂ := cross2D dp d₁
  set oAB := orient3 e₂.start e₂.finish e₁.start e₁.finish
  set cP := orient3 base e₁.start e₁.finish e₂.start
  set cQ := orient3 base e₁.start e₁.finish e₂.finish
  set cOA := orient3 e₂.start e₂.finish base e₁.start
  set cBO := orient3 e₂.start e₂.finish e₁.finish base
  have hDomP := hBound.2.1
  have hDomQ := hBound.2.2.1
  have hDomOA := hBound.2.2.2.1
  have hDomBO := hBound.2.2.2.2
  have hFlip : ∀ a c : Rational, (-M) * a + c = M * (-a) + c := fun a c => by ring1
  have hSignOf : ∀ {a c : Rational}, ratAbs c < M * ratAbs a →
      (0 < a → (-M) * a + c < 0) ∧ (a < 0 → 0 < (-M) * a + c) := by
    intro a c hD
    have hD' : ratAbs c < M * ratAbs (-a) := by rw [ratAbs_neg]; exact hD
    have hS := sign_linear_pos_M hD'
    rw [hFlip]
    exact ⟨fun ha => hS.2 (rat_neg_neg ha), fun ha => hS.1 (rat_neg_pos ha)⟩
  cases decEq det 0 with
  | isTrue hDet0 =>
      have ⟨_, hn2Ne⟩ := hGen.1 hDet0
      have hSub : n₂ - det = n₂ := by rw [hDet0]; ring1
      have hNot1 : ¬ (0 < det ∧ 0 < n₁ ∧ n₁ < det ∧ 0 < n₂ ∧ n₂ < det ∧ 0 < oAB) := fun h =>
        rat_lt_irrefl (hDet0 ▸ h.1)
      have hNot2 : ¬ (det < 0 ∧ det < n₁ ∧ n₁ < 0 ∧ det < n₂ ∧ n₂ < 0 ∧ oAB < 0) := fun h =>
        rat_lt_irrefl (hDet0 ▸ h.1)
      rw [ite_eq_right hNot1, ite_eq_right hNot2]
      have hP := hSignOf (hDomP hn2Ne)
      have hQ := hSignOf (hDomQ (hSub.symm ▸ hn2Ne))
      rcases rat_pos_or_neg_of_ne hn2Ne with hn2Pos | hn2Neg
      · have hpNeg := hP.1 hn2Pos
        have hqNeg := hQ.1 (hSub.symm ▸ hn2Pos)
        rw [ite_eq_right (fun h => rat_lt_asymm h.2.1 hqNeg),
            ite_eq_right (fun h => rat_lt_asymm h.1 hpNeg)]
        rfl
      · have hpPos := hP.2 hn2Neg
        have hqPos := hQ.2 (hSub.symm ▸ hn2Neg)
        rw [ite_eq_right (fun h => rat_lt_asymm hpPos h.1),
            ite_eq_right (fun h => rat_lt_asymm hqPos h.2.1)]
        rfl
  | isFalse hDetNe =>
      have ⟨hn1Ne, hn1d, hn2Ne, hn2d, _⟩ := hGen.2 hDetNe
      have hn2SubNe : n₂ - det ≠ 0 := fun h => hn2d (by
        change n₂ = det
        have he : n₂ = (n₂ - det) + det := by ring1
        rw [he, h]; ring1)
      have hn1SubNe : n₁ - det ≠ 0 := fun h => hn1d (by
        change n₁ = det
        have he : n₁ = (n₁ - det) + det := by ring1
        rw [he, h]; ring1)
      have hP := sign_linear_neg_M_iff hn2Ne (hDomP hn2Ne)
      have hQ := sign_linear_neg_M_iff hn2SubNe (hDomQ hn2SubNe)
      have hOA_dom : ratAbs cOA < M * ratAbs (-n₁) := by rw [ratAbs_neg]; exact hDomOA hn1Ne
      have hOA := sign_linear_neg_M_iff (rat_neg_ne_zero hn1Ne) hOA_dom
      have hBO := sign_linear_neg_M_iff hn1SubNe (hDomBO hn1SubNe)
      have hSubNeg : ∀ x y : Rational, x - y < 0 ↔ x < y := fun x y =>
        ⟨fun h => rat_lt_of_sub_pos (by
            have h1 := rat_neg_pos h
            have he : -(x - y) = y - x := by ring1
            rw [he] at h1; exact h1),
         fun h => by
            have h1 := rat_neg_neg (rat_sub_pos h)
            have he : -(y - x) = x - y := by ring1
            rw [he] at h1; exact h1⟩
      have hSubPos : ∀ x y : Rational, 0 < x - y ↔ y < x := fun x y =>
        ⟨rat_lt_of_sub_pos, rat_sub_pos⟩
      have hCase1Iff :
          ((-M) * n₂ + cP < 0 ∧ 0 < (-M) * (n₂ - det) + cQ ∧
            0 < (-M) * (-n₁) + cOA ∧ 0 < oAB ∧ 0 < (-M) * (n₁ - det) + cBO) ↔
          (0 < det ∧ 0 < n₁ ∧ n₁ < det ∧ 0 < n₂ ∧ n₂ < det ∧ 0 < oAB) := by
        constructor
        · intro ⟨hp, hq, hoa, hab, hbo⟩
          have hn2_0 := hP.1.mp hp
          have hn2_d := (hSubNeg n₂ det).mp (hQ.2.mp hq)
          exact ⟨rat_lt_trans hn2_0 hn2_d, rat_pos_of_neg_neg (hOA.2.mp hoa),
            (hSubNeg n₁ det).mp (hBO.2.mp hbo), hn2_0, hn2_d, hab⟩
        · intro ⟨_, hn1_0, hn1_d, hn2_0, hn2_d, hab⟩
          exact ⟨hP.1.mpr hn2_0, hQ.2.mpr ((hSubNeg n₂ det).mpr hn2_d),
            hOA.2.mpr (rat_neg_neg hn1_0), hab, hBO.2.mpr ((hSubNeg n₁ det).mpr hn1_d)⟩
      have hCase2Iff :
          (0 < (-M) * n₂ + cP ∧ (-M) * (n₂ - det) + cQ < 0 ∧
            (-M) * (-n₁) + cOA < 0 ∧ oAB < 0 ∧ (-M) * (n₁ - det) + cBO < 0) ↔
          (det < 0 ∧ det < n₁ ∧ n₁ < 0 ∧ det < n₂ ∧ n₂ < 0 ∧ oAB < 0) := by
        constructor
        · intro ⟨hp, hq, hoa, hab, hbo⟩
          have hn2_0 := hP.2.mp hp
          have hn2_d := (hSubPos n₂ det).mp (hQ.1.mp hq)
          exact ⟨rat_lt_trans hn2_d hn2_0, (hSubPos n₁ det).mp (hBO.1.mp hbo),
            rat_neg_of_neg_pos (hOA.1.mp hoa), hn2_d, hn2_0, hab⟩
        · intro ⟨_, hn1_d, hn1_0, hn2_d, hn2_0, hab⟩
          exact ⟨hP.2.mpr hn2_0, hQ.1.mpr ((hSubPos n₂ det).mpr hn2_d),
            hOA.1.mpr (rat_neg_pos hn1_0), hab, hBO.1.mpr ((hSubPos n₁ det).mpr hn1_d)⟩
      by_cases h1 : 0 < det ∧ 0 < n₁ ∧ n₁ < det ∧ 0 < n₂ ∧ n₂ < det ∧ 0 < oAB
      · rw [ite_eq_left (hCase1Iff.mpr h1), ite_eq_left h1]; rfl
      · rw [ite_eq_right (fun h => h1 (hCase1Iff.mp h)), ite_eq_right h1]
        by_cases h2 : det < 0 ∧ det < n₁ ∧ n₁ < 0 ∧ det < n₂ ∧ n₂ < 0 ∧ oAB < 0
        · rw [ite_eq_left (hCase2Iff.mpr h2), ite_eq_left h2]
        · rw [ite_eq_right (fun h => h2 (hCase2Iff.mp h)), ite_eq_right h2]
          rfl

/-- Single-edge distant-apex identity (apex far ABOVE the screen along `+(axisU × axisV)`):
`pierce(e₂, △(base + M·dir, e₁.start, e₁.finish)) = -edgeOverSign ax e₂ e₁`. -/
theorem segmentTrianglePierceSign_distant_above {M : Rational} {ax : RationalProjectionAxis}
    {base : Point3} {e₁ e₂ : Segment3}
    (hGen : PairProjGeneric ax e₁ e₂) (hBound : DistantApexBound M ax base e₁ e₂) :
    segmentTrianglePierceSign e₂
        ⟨Point3.add base (Point3.scale M (cross ax.axisU ax.axisV)), e₁.start, e₁.finish⟩ =
      -edgeOverSign ax e₂ e₁ := by
  rw [edgeOverSign_explicit]
  unfold segmentTrianglePierceSign
  dsimp only
  rw [orient3_distant_P, orient3_distant_Q, orient3_distant_OA, orient3_distant_BO]
  set p₁ := project2D ax e₁.start
  set q₁ := project2D ax e₁.finish
  set p₂ := project2D ax e₂.start
  set q₂ := project2D ax e₂.finish
  set d₁ := sub2D q₁ p₁
  set d₂ := sub2D q₂ p₂
  set dp := sub2D p₂ p₁
  set det := cross2D d₁ d₂
  set n₁ := cross2D dp d₂
  set n₂ := cross2D dp d₁
  set oAB := orient3 e₂.start e₂.finish e₁.start e₁.finish
  set cP := orient3 base e₁.start e₁.finish e₂.start
  set cQ := orient3 base e₁.start e₁.finish e₂.finish
  set cOA := orient3 e₂.start e₂.finish base e₁.start
  set cBO := orient3 e₂.start e₂.finish e₁.finish base
  have hDetS : cross2D d₂ d₁ = -det := by dsimp only [det]; unfold cross2D; ring1
  have hN1S : cross2D (sub2D p₁ p₂) d₁ = -n₂ := by dsimp only [n₂, dp]; unfold cross2D sub2D; ring1
  have hN2S : cross2D (sub2D p₁ p₂) d₂ = -n₁ := by dsimp only [n₁, dp]; unfold cross2D sub2D; ring1
  have hOrS : orient3 e₁.start e₁.finish e₂.start e₂.finish = oAB := by
    dsimp only [oAB]; unfold orient3 Point3.dot Point3.sub cross; ring1
  rw [hDetS, hN1S, hN2S, hOrS]
  have hDomP := hBound.2.1
  have hDomQ := hBound.2.2.1
  have hDomOA := hBound.2.2.2.1
  have hDomBO := hBound.2.2.2.2
  cases decEq det 0 with
  | isTrue hDet0 =>
      have ⟨_, hn2Ne⟩ := hGen.1 hDet0
      have hSub : n₂ - det = n₂ := by rw [hDet0]; ring1
      have hNegDet0 : -det = 0 := by rw [hDet0]; ring1
      have hNot1 : ¬ (0 < -det ∧ 0 < -n₂ ∧ -n₂ < -det ∧ 0 < -n₁ ∧ -n₁ < -det ∧ 0 < oAB) := fun h =>
        rat_lt_irrefl (hNegDet0 ▸ h.1)
      have hNot2 : ¬ (-det < 0 ∧ -det < -n₂ ∧ -n₂ < 0 ∧ -det < -n₁ ∧ -n₁ < 0 ∧ oAB < 0) := fun h =>
        rat_lt_irrefl (hNegDet0 ▸ h.1)
      rw [ite_eq_right hNot1, ite_eq_right hNot2]
      have hP := sign_linear_pos_M (hDomP hn2Ne)
      have hQ := sign_linear_pos_M (hDomQ (hSub.symm ▸ hn2Ne))
      rcases rat_pos_or_neg_of_ne hn2Ne with hn2Pos | hn2Neg
      · have hpPos := hP.1 hn2Pos
        have hqPos := hQ.1 (hSub.symm ▸ hn2Pos)
        rw [ite_eq_right (fun h => rat_lt_asymm hpPos h.1),
            ite_eq_right (fun h => rat_lt_asymm hqPos h.2.1)]
        rfl
      · have hpNeg := hP.2 hn2Neg
        have hqNeg := hQ.2 (hSub.symm ▸ hn2Neg)
        rw [ite_eq_right (fun h => rat_lt_asymm h.2.1 hqNeg),
            ite_eq_right (fun h => rat_lt_asymm h.1 hpNeg)]
        rfl
  | isFalse hDetNe =>
      have ⟨hn1Ne, hn1d, hn2Ne, hn2d, _⟩ := hGen.2 hDetNe
      have hn2SubNe : n₂ - det ≠ 0 := fun h => hn2d (by
        change n₂ = det
        have he : n₂ = (n₂ - det) + det := by ring1
        rw [he, h]; ring1)
      have hn1SubNe : n₁ - det ≠ 0 := fun h => hn1d (by
        change n₁ = det
        have he : n₁ = (n₁ - det) + det := by ring1
        rw [he, h]; ring1)
      have hP := sign_linear_pos_M_iff hn2Ne (hDomP hn2Ne)
      have hQ := sign_linear_pos_M_iff hn2SubNe (hDomQ hn2SubNe)
      have hOA_dom : ratAbs cOA < M * ratAbs (-n₁) := by rw [ratAbs_neg]; exact hDomOA hn1Ne
      have hOA := sign_linear_pos_M_iff (rat_neg_ne_zero hn1Ne) hOA_dom
      have hBO := sign_linear_pos_M_iff hn1SubNe (hDomBO hn1SubNe)
      have hNegLt : ∀ x y : Rational, -x < -y ↔ y < x := by
        intro x y; constructor <;> intro h
        · exact rat_lt_of_sub_pos (by
            have h1 := rat_sub_pos h; have he : -y - -x = x - y := by ring1
            rw [he] at h1; exact h1)
        · exact rat_lt_of_sub_pos (by
            have h1 := rat_sub_pos h; have he : x - y = -y - -x := by ring1
            rw [← he]; exact h1)
      have hSubNeg : ∀ x y : Rational, x - y < 0 ↔ x < y := fun x y =>
        ⟨fun h => rat_lt_of_sub_pos (by
            have h1 := rat_neg_pos h
            have he : -(x - y) = y - x := by ring1
            rw [he] at h1; exact h1),
         fun h => by
            have h1 := rat_neg_neg (rat_sub_pos h)
            have he : -(y - x) = x - y := by ring1
            rw [he] at h1; exact h1⟩
      have hSubPos : ∀ x y : Rational, 0 < x - y ↔ y < x := fun x y =>
        ⟨rat_lt_of_sub_pos, rat_sub_pos⟩
      have hCase1Iff :
          (M * n₂ + cP < 0 ∧ 0 < M * (n₂ - det) + cQ ∧
            0 < M * (-n₁) + cOA ∧ 0 < oAB ∧ 0 < M * (n₁ - det) + cBO) ↔
          (0 < -det ∧ 0 < -n₂ ∧ -n₂ < -det ∧ 0 < -n₁ ∧ -n₁ < -det ∧ 0 < oAB) := by
        constructor
        · intro ⟨hp, hq, hoa, hab, hbo⟩
          have hn2_0 := hP.2.mp hp
          have hn2_d := (hSubPos n₂ det).mp (hQ.1.mp hq)
          have hn1_0 := rat_neg_of_neg_pos (hOA.1.mp hoa)
          have hn1_d := (hSubPos n₁ det).mp (hBO.1.mp hbo)
          exact ⟨rat_neg_pos (rat_lt_trans hn2_d hn2_0), rat_neg_pos hn2_0,
            (hNegLt n₂ det).mpr hn2_d, rat_neg_pos hn1_0, (hNegLt n₁ det).mpr hn1_d, hab⟩
        · intro ⟨_, hn2_0, hn2_d, hn1_0, hn1_d, hab⟩
          exact ⟨hP.2.mpr (rat_neg_of_neg_pos hn2_0),
            hQ.1.mpr ((hSubPos n₂ det).mpr ((hNegLt n₂ det).mp hn2_d)),
            hOA.1.mpr hn1_0, hab,
            hBO.1.mpr ((hSubPos n₁ det).mpr ((hNegLt n₁ det).mp hn1_d))⟩
      have hCase2Iff :
          (0 < M * n₂ + cP ∧ M * (n₂ - det) + cQ < 0 ∧
            M * (-n₁) + cOA < 0 ∧ oAB < 0 ∧ M * (n₁ - det) + cBO < 0) ↔
          (-det < 0 ∧ -det < -n₂ ∧ -n₂ < 0 ∧ -det < -n₁ ∧ -n₁ < 0 ∧ oAB < 0) := by
        constructor
        · intro ⟨hp, hq, hoa, hab, hbo⟩
          have hn2_0 := hP.1.mp hp
          have hn2_d := (hSubNeg n₂ det).mp (hQ.2.mp hq)
          have hn1_0 := rat_pos_of_neg_neg (hOA.2.mp hoa)
          have hn1_d := (hSubNeg n₁ det).mp (hBO.2.mp hbo)
          exact ⟨rat_neg_neg (rat_lt_trans hn2_0 hn2_d), (hNegLt det n₂).mpr hn2_d,
            rat_neg_neg hn2_0, (hNegLt det n₁).mpr hn1_d, rat_neg_neg hn1_0, hab⟩
        · intro ⟨_, hn2_d, hn2_0, hn1_d, hn1_0, hab⟩
          exact ⟨hP.1.mpr (rat_pos_of_neg_neg hn2_0),
            hQ.2.mpr ((hSubNeg n₂ det).mpr ((hNegLt det n₂).mp hn2_d)),
            hOA.2.mpr hn1_0, hab,
            hBO.2.mpr ((hSubNeg n₁ det).mpr ((hNegLt det n₁).mp hn1_d))⟩
      by_cases h1 : 0 < -det ∧ 0 < -n₂ ∧ -n₂ < -det ∧ 0 < -n₁ ∧ -n₁ < -det ∧ 0 < oAB
      · rw [ite_eq_left (hCase1Iff.mpr h1), ite_eq_left h1]; rfl
      · rw [ite_eq_right (fun h => h1 (hCase1Iff.mp h)), ite_eq_right h1]
        by_cases h2 : -det < 0 ∧ -det < -n₂ ∧ -n₂ < 0 ∧ -det < -n₁ ∧ -n₁ < 0 ∧ oAB < 0
        · rw [ite_eq_left (hCase2Iff.mpr h2), ite_eq_left h2]
        · rw [ite_eq_right (fun h => h2 (hCase2Iff.mp h)), ite_eq_right h2]
          rfl

private theorem foldl_overSign_add (f : CrossingEvent → Int) :
    ∀ (xs : List CrossingEvent) (acc : Int),
      xs.foldl (fun a ev => a + f ev) acc = acc + xs.foldl (fun a ev => a + f ev) 0
  | [], acc => by change acc = acc + 0; omega0
  | hd :: tl, acc => by
      change tl.foldl (fun a ev => a + f ev) (acc + f hd) =
        acc + tl.foldl (fun a ev => a + f ev) (0 + f hd)
      rw [foldl_overSign_add f tl (acc + f hd), foldl_overSign_add f tl (0 + f hd)]
      omega0

private theorem foldl_overSign_append (f : CrossingEvent → Int) (xs ys : List CrossingEvent) :
    (xs ++ ys).foldl (fun a ev => a + f ev) 0 =
      xs.foldl (fun a ev => a + f ev) 0 + ys.foldl (fun a ev => a + f ev) 0 := by
  induction xs with
  | nil => change ys.foldl _ 0 = 0 + ys.foldl _ 0; omega0
  | cons hd tl ih =>
      change (tl ++ ys).foldl (fun a ev => a + f ev) (0 + f hd) =
        tl.foldl (fun a ev => a + f ev) (0 + f hd) + ys.foldl (fun a ev => a + f ev) 0
      rw [foldl_overSign_add f (tl ++ ys) (0 + f hd),
          foldl_overSign_add f tl (0 + f hd), ih]
      omega0

private theorem detectEdgeCrossing_edgeIds (ax : RationalProjectionAxis) (id1 id2 id1' id2' : Nat × Nat)
    (s1 s2 : Segment3) :
    (match detectEdgeCrossing ax id1 id2 s1 s2 with
      | some ev => if ev.overIsFirst then (if ev.sign = CrossingSign.positive then (1 : Int) else -1) else 0
      | none => 0) =
    (match detectEdgeCrossing ax id1' id2' s1 s2 with
      | some ev => if ev.overIsFirst then (if ev.sign = CrossingSign.positive then (1 : Int) else -1) else 0
      | none => 0) := by
  set p1 := project2D ax s1.start
  set q1 := project2D ax s1.finish
  set p2 := project2D ax s2.start
  set q2 := project2D ax s2.finish
  set d1 := sub2D q1 p1
  set d2 := sub2D q2 p2
  set dp := sub2D p2 p1
  set det := cross2D d1 d2
  set n1 := cross2D dp d2
  set n2 := cross2D dp d1
  set s := n1 / det
  set t := n2 / det
  unfold detectEdgeCrossing
  dsimp only
  cases bboxesDisjoint2D p1 q1 p2 q2 with
  | true => rfl
  | false =>
      by_cases hDet : det = 0
      · rw [ite_eq_left hDet, ite_eq_left hDet]
      · rw [ite_eq_right hDet, ite_eq_right hDet]
        cases (if 0 < det then decide (0 < n1 ∧ n1 < det ∧ 0 < n2 ∧ n2 < det)
            else decide (det < n1 ∧ n1 < 0 ∧ det < n2 ∧ n2 < 0)) with
        | false => rfl
        | true =>
            by_cases hH : height ax (s1.atParam s) = height ax (s2.atParam t)
            · rw [ite_eq_left hH, ite_eq_left hH]
            · rw [ite_eq_right hH, ite_eq_right hH]; rfl

private def interWeight (ev : CrossingEvent) : Int :=
  if ev.edge1.1 = 0 ∧ ev.edge2.1 = 1 then
    if ev.overIsFirst then (if ev.sign = .positive then 1 else -1) else 0
  else if ev.edge1.1 = 1 ∧ ev.edge2.1 = 0 then
    if !ev.overIsFirst then (if ev.sign = .positive then 1 else -1) else 0
  else 0

private theorem projectedInterLinking_eq_foldl_weight (L₁ L₂ : PolygonalLoop)
    (ax : RationalProjectionAxis) :
    projectedInterLinking L₁ L₂ ax =
      (collectCrossings ⟨[L₁, L₂]⟩ ax).foldl (fun acc ev => acc + interWeight ev) 0 := by
  unfold projectedInterLinking
  have hGen : ∀ (evs : List CrossingEvent) (acc : Int),
      evs.foldl (fun a ev =>
        if ev.edge1.1 = 0 ∧ ev.edge2.1 = 1 then
          if ev.overIsFirst then a + (if ev.sign = .positive then 1 else -1) else a
        else if ev.edge1.1 = 1 ∧ ev.edge2.1 = 0 then
          if !ev.overIsFirst then a + (if ev.sign = .positive then 1 else -1) else a
        else a) acc = evs.foldl (fun a ev => a + interWeight ev) acc := by
    intro evs
    induction evs with
    | nil => intro _; rfl
    | cons ev tl ih =>
        intro acc
        change tl.foldl _ _ = tl.foldl _ _
        have hStep :
            (if ev.edge1.1 = 0 ∧ ev.edge2.1 = 1 then
              if ev.overIsFirst then acc + (if ev.sign = .positive then 1 else -1) else acc
            else if ev.edge1.1 = 1 ∧ ev.edge2.1 = 0 then
              if !ev.overIsFirst then acc + (if ev.sign = .positive then 1 else -1) else acc
            else acc) = acc + interWeight ev := by
          unfold interWeight
          by_cases h01 : ev.edge1.1 = 0 ∧ ev.edge2.1 = 1
          · rw [ite_eq_left h01, ite_eq_left h01]
            cases ev.overIsFirst with
            | true => rfl
            | false => change acc = acc + 0; omega0
          · rw [ite_eq_right h01, ite_eq_right h01]
            by_cases h10 : ev.edge1.1 = 1 ∧ ev.edge2.1 = 0
            · rw [ite_eq_left h10, ite_eq_left h10]
              cases ev.overIsFirst with
              | true => change acc = acc + 0; omega0
              | false => rfl
            · rw [ite_eq_right h10, ite_eq_right h10]; omega0
        dsimp only; rw [hStep]; exact ih (acc + interWeight ev)
  exact hGen (collectCrossings ⟨[L₁, L₂]⟩ ax) 0

private theorem collectCrossingsAgainst_append (ax : RationalProjectionAxis)
    (id1 : Nat × Nat) (s1 : Segment3) (xs ys : List ((Nat × Nat) × Segment3)) :
    collectCrossingsAgainst ax id1 s1 (xs ++ ys) =
      collectCrossingsAgainst ax id1 s1 xs ++ collectCrossingsAgainst ax id1 s1 ys := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨id2, s2⟩
      change (match detectEdgeCrossing ax id1 id2 s1 s2 with
        | none => collectCrossingsAgainst ax id1 s1 (tl ++ ys)
        | some ev => ev :: collectCrossingsAgainst ax id1 s1 (tl ++ ys)) =
        (match detectEdgeCrossing ax id1 id2 s1 s2 with
        | none => collectCrossingsAgainst ax id1 s1 tl
        | some ev => ev :: collectCrossingsAgainst ax id1 s1 tl) ++
          collectCrossingsAgainst ax id1 s1 ys
      cases detectEdgeCrossing ax id1 id2 s1 s2 with
      | none => exact ih
      | some ev => exact congrArg (List.cons ev) ih

private theorem foldl_against_zero_same (ax : RationalProjectionAxis) (c : Nat)
    (id1 : Nat × Nat) (hc1 : id1.1 = c) (s1 : Segment3)
    (xs : List ((Nat × Nat) × Segment3)) (hxs : ∀ e ∈ xs, e.1.1 = c) :
    (collectCrossingsAgainst ax id1 s1 xs).foldl (fun a ev => a + interWeight ev) 0 = 0 := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨id2, s2⟩
      have hc2 : id2.1 = c := hxs (id2, s2) (List.Mem.head _)
      have htl : ∀ e ∈ tl, e.1.1 = c := fun e he => hxs e (List.Mem.tail _ he)
      change (match detectEdgeCrossing ax id1 id2 s1 s2 with
        | none => collectCrossingsAgainst ax id1 s1 tl
        | some ev => ev :: collectCrossingsAgainst ax id1 s1 tl).foldl
          (fun a ev => a + interWeight ev) 0 = 0
      cases hDet : detectEdgeCrossing ax id1 id2 s1 s2 with
      | none => exact ih htl
      | some ev =>
          have hSnd := detectEdgeCrossing_sound hDet
          have hW0 : interWeight ev = 0 := by
            unfold interWeight
            rw [hSnd.1, hSnd.2.1, hc1, hc2]
            have hNot1 : ¬ (c = 0 ∧ c = 1) := by intro h; omega0
            have hNot2 : ¬ (c = 1 ∧ c = 0) := by intro h; omega0
            rw [ite_eq_right hNot1, ite_eq_right hNot2]
          change (collectCrossingsAgainst ax id1 s1 tl).foldl (fun a e => a + interWeight e)
            (0 + interWeight ev) = 0
          rw [hW0]
          exact ih htl

private theorem foldl_aux_zero_same (ax : RationalProjectionAxis) (c : Nat)
    (xs : List ((Nat × Nat) × Segment3)) (hxs : ∀ e ∈ xs, e.1.1 = c) :
    (collectCrossingsAux ax xs).foldl (fun a ev => a + interWeight ev) 0 = 0 := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨id1, s1⟩
      have hc1 : id1.1 = c := hxs (id1, s1) (List.Mem.head _)
      have htl : ∀ e ∈ tl, e.1.1 = c := fun e he => hxs e (List.Mem.tail _ he)
      change (collectCrossingsAgainst ax id1 s1 tl ++ collectCrossingsAux ax tl).foldl
          (fun a ev => a + interWeight ev) 0 = 0
      rw [foldl_overSign_append, foldl_against_zero_same ax c id1 hc1 s1 tl htl, ih htl]
      rfl

private theorem foldl_against_cross (ax : RationalProjectionAxis)
    (id1 : Nat × Nat) (hc1 : id1.1 = 0) (s1 : Segment3) (L₂ : PolygonalLoop) :
    ∀ (k : Nat) (hk : k ≤ L₂.edgeCount),
      (collectCrossingsAgainst ax id1 s1 (loopEdgesIndexed.go 1 L₂ k)).foldl
          (fun a ev => a + interWeight ev) 0 =
        sumFinPrefix (fun j : Fin L₂.edgeCount => edgeOverSign ax s1 (L₂.edge j)) k hk
  | 0, _ => rfl
  | k + 1, hk => by
      change (collectCrossingsAgainst ax id1 s1
          (if h : k < L₂.edgeCount then
            loopEdgesIndexed.go 1 L₂ k ++ [((1, k), L₂.edge ⟨k, h⟩)]
          else loopEdgesIndexed.go 1 L₂ k)).foldl (fun a ev => a + interWeight ev) 0 =
        sumFinPrefix (fun j => edgeOverSign ax s1 (L₂.edge j)) k (Nat.le_of_succ_le hk) +
          edgeOverSign ax s1 (L₂.edge ⟨k, hk⟩)
      have hkLt : k < L₂.edgeCount := hk
      rw [dite_eq_left hkLt, collectCrossingsAgainst_append, foldl_overSign_append,
          foldl_against_cross ax id1 hc1 s1 L₂ k (Nat.le_of_succ_le hk)]
      congr 1
      change (match detectEdgeCrossing ax id1 (1, k) s1 (L₂.edge ⟨k, hk⟩) with
        | none => []
        | some ev => [ev]).foldl (fun a ev => a + interWeight ev) 0 =
        edgeOverSign ax s1 (L₂.edge ⟨k, hk⟩)
      unfold edgeOverSign
      rw [← detectEdgeCrossing_edgeIds ax id1 (1, k) (0, 0) (1, 0) s1 (L₂.edge ⟨k, hk⟩)]
      cases hDet : detectEdgeCrossing ax id1 (1, k) s1 (L₂.edge ⟨k, hk⟩) with
      | none => rfl
      | some ev =>
          have hSnd := detectEdgeCrossing_sound hDet
          change 0 + interWeight ev = _
          unfold interWeight
          rw [hSnd.1, hSnd.2.1, hc1]
          rw [ite_eq_left ⟨rfl, rfl⟩]; exact Int.zero_add _

private theorem loopEdgesIndexed_go_compIdx (c : Nat) (L : PolygonalLoop) :
    ∀ (k : Nat) (e : (Nat × Nat) × Segment3), e ∈ loopEdgesIndexed.go c L k → e.1.1 = c
  | 0, _, hm => False.elim (by cases hm)
  | k + 1, e, hm => by
      change e ∈ (if h : k < L.edgeCount then
        loopEdgesIndexed.go c L k ++ [((c, k), L.edge ⟨k, h⟩)]
      else loopEdgesIndexed.go c L k) at hm
      cases Nat.decLt k L.edgeCount with
      | isFalse hNot => rw [dite_eq_right hNot] at hm; exact loopEdgesIndexed_go_compIdx c L k e hm
      | isTrue hLt =>
          rw [dite_eq_left hLt] at hm
          rcases Purelib.Data.List.Membership.mem_append.mp hm with hL | hR
          · exact loopEdgesIndexed_go_compIdx c L k e hL
          · cases hR with
            | head => rfl
            | tail _ hEmp => cases hEmp

/-- Exact double-sum decomposition of `projectedInterLinking L₁ L₂ ax`:
`projectedInterLinking L₁ L₂ ax = ∑_i ∑_j edgeOverSign ax (L₁.edge i) (L₂.edge j)`. -/
theorem projectedInterLinking_eq_sumFin (L₁ L₂ : PolygonalLoop) (ax : RationalProjectionAxis) :
    projectedInterLinking L₁ L₂ ax =
      sumFin (fun i : Fin L₁.edgeCount =>
        sumFin (fun j : Fin L₂.edgeCount => edgeOverSign ax (L₁.edge i) (L₂.edge j))) := by
  rw [projectedInterLinking_eq_foldl_weight]
  have hEdges : linkEdgesIndexed ⟨[L₁, L₂]⟩ =
      loopEdgesIndexed 0 L₁ ++ loopEdgesIndexed 1 L₂ := by
    unfold linkEdgesIndexed
    change loopEdgesIndexed 0 L₁ ++ (loopEdgesIndexed 1 L₂ ++ []) = _
    rw [List.append_nil]
  unfold collectCrossings
  rw [hEdges]
  have hAuxSplit : ∀ (xs ys : List ((Nat × Nat) × Segment3)),
      (∀ e ∈ xs, e.1.1 = 0) → (∀ e ∈ ys, e.1.1 = 1) →
      (collectCrossingsAux ax (xs ++ ys)).foldl (fun a ev => a + interWeight ev) 0 =
        xs.foldl (fun acc e => acc +
          (collectCrossingsAgainst ax e.1 e.2 ys).foldl (fun a ev => a + interWeight ev) 0) 0 := by
    intro xs ys hxs hys
    induction xs with
    | nil => exact foldl_aux_zero_same ax 1 ys hys
    | cons hd tl ih =>
        rcases hd with ⟨id1, s1⟩
        have hc1 : id1.1 = 0 := hxs (id1, s1) (List.Mem.head _)
        have htl : ∀ e ∈ tl, e.1.1 = 0 := fun e he => hxs e (List.Mem.tail _ he)
        change (collectCrossingsAgainst ax id1 s1 (tl ++ ys) ++
            collectCrossingsAux ax (tl ++ ys)).foldl (fun a ev => a + interWeight ev) 0 =
          tl.foldl (fun acc e => acc +
            (collectCrossingsAgainst ax e.1 e.2 ys).foldl (fun a ev => a + interWeight ev) 0)
            (0 + (collectCrossingsAgainst ax id1 s1 ys).foldl (fun a ev => a + interWeight ev) 0)
        rw [collectCrossingsAgainst_append, foldl_overSign_append, foldl_overSign_append,
            foldl_against_zero_same ax 0 id1 hc1 s1 tl htl, ih htl]
        have hFoldAdd : ∀ (zs : List ((Nat × Nat) × Segment3)) (g : ((Nat × Nat) × Segment3) → Int)
            (acc : Int), zs.foldl (fun a e => a + g e) acc =
              acc + zs.foldl (fun a e => a + g e) 0 := by
          intro zs g
          induction zs with
          | nil => intro acc; change acc = acc + 0; omega0
          | cons z zs' ihZ =>
              intro acc
              change zs'.foldl (fun a e => a + g e) (acc + g z) =
                acc + zs'.foldl (fun a e => a + g e) (0 + g z)
              rw [ihZ (acc + g z), ihZ (0 + g z)]; omega0
        rw [hFoldAdd tl _ (0 + _)]
  rw [hAuxSplit (loopEdgesIndexed 0 L₁) (loopEdgesIndexed 1 L₂)
        (loopEdgesIndexed_go_compIdx 0 L₁ L₁.edgeCount)
        (loopEdgesIndexed_go_compIdx 1 L₂ L₂.edgeCount)]
  have hGoL1 : ∀ (k : Nat) (hk : k ≤ L₁.edgeCount),
      (loopEdgesIndexed.go 0 L₁ k).foldl (fun acc e => acc +
          (collectCrossingsAgainst ax e.1 e.2 (loopEdgesIndexed 1 L₂)).foldl
            (fun a ev => a + interWeight ev) 0) 0 =
        sumFinPrefix (fun i : Fin L₁.edgeCount =>
          sumFin (fun j : Fin L₂.edgeCount => edgeOverSign ax (L₁.edge i) (L₂.edge j))) k hk := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k' ih =>
        intro hk
        change (if h : k' < L₁.edgeCount then
            loopEdgesIndexed.go 0 L₁ k' ++ [((0, k'), L₁.edge ⟨k', h⟩)]
          else loopEdgesIndexed.go 0 L₁ k').foldl _ 0 =
          sumFinPrefix _ k' (Nat.le_of_succ_le hk) +
            sumFin (fun j : Fin L₂.edgeCount => edgeOverSign ax (L₁.edge ⟨k', hk⟩) (L₂.edge j))
        have hkLt : k' < L₁.edgeCount := hk
        rw [dite_eq_left hkLt]
        have hFoldApp : ∀ (as bs : List ((Nat × Nat) × Segment3)) (g : ((Nat × Nat) × Segment3) → Int),
            (as ++ bs).foldl (fun a e => a + g e) 0 =
              as.foldl (fun a e => a + g e) 0 + bs.foldl (fun a e => a + g e) 0 := by
          intro as bs g
          have hAdd : ∀ (zs : List ((Nat × Nat) × Segment3)) (acc : Int),
              zs.foldl (fun a e => a + g e) acc = acc + zs.foldl (fun a e => a + g e) 0 := by
            intro zs; induction zs with
            | nil => intro acc; change acc = acc + 0; omega0
            | cons z zs' ihZ =>
                intro acc
                change zs'.foldl (fun a e => a + g e) (acc + g z) =
                  acc + zs'.foldl (fun a e => a + g e) (0 + g z)
                rw [ihZ (acc + g z), ihZ (0 + g z)]; omega0
          induction as with
          | nil => change bs.foldl _ 0 = 0 + bs.foldl _ 0; omega0
          | cons a as' ihA =>
              change (as' ++ bs).foldl (fun x e => x + g e) (0 + g a) =
                as'.foldl (fun x e => x + g e) (0 + g a) + bs.foldl (fun x e => x + g e) 0
              rw [hAdd (as' ++ bs) (0 + g a), hAdd as' (0 + g a), ihA]; omega0
        rw [hFoldApp, ih (Nat.le_of_succ_le hk)]
        congr 1
        change 0 + (collectCrossingsAgainst ax (0, k') (L₁.edge ⟨k', hk⟩)
            (loopEdgesIndexed.go 1 L₂ L₂.edgeCount)).foldl (fun a ev => a + interWeight ev) 0 = _
        rw [foldl_against_cross ax (0, k') rfl (L₁.edge ⟨k', hk⟩) L₂ L₂.edgeCount (Nat.le_refl _)]
        unfold sumFin; omega0
  exact hGoL1 L₁.edgeCount (Nat.le_refl _)

/-- **Distant-apex projection identity (below)**: for a sufficiently distant apex
`base - M · (axisU × axisV)` along the negative projection ray, `coneLinkingNumber` equals
`-projectedInterLinking L₁ L₂ ax` identically. -/
theorem coneLinkingNumber_distant_below {M : Rational} {ax : RationalProjectionAxis}
    {base : Point3} {L₁ L₂ : PolygonalLoop}
    (hGen : ∀ (i : Fin L₁.edgeCount) (j : Fin L₂.edgeCount),
      PairProjGeneric ax (L₁.edge i) (L₂.edge j))
    (hBound : ∀ (i : Fin L₁.edgeCount) (j : Fin L₂.edgeCount),
      DistantApexBound M ax base (L₁.edge i) (L₂.edge j)) :
    coneLinkingNumber (Point3.add base (Point3.scale (-M) (cross ax.axisU ax.axisV))) L₁ L₂ =
      -projectedInterLinking L₁ L₂ ax := by
  rw [projectedInterLinking_eq_sumFin, ← sumFin_neg]
  unfold coneLinkingNumber
  have hInner : ∀ i : Fin L₁.edgeCount,
      loopTrianglePierce L₂
          ⟨Point3.add base (Point3.scale (-M) (cross ax.axisU ax.axisV)),
            (L₁.edge i).start, (L₁.edge i).finish⟩ =
        -sumFin (fun j : Fin L₂.edgeCount => edgeOverSign ax (L₁.edge i) (L₂.edge j)) := by
    intro i
    unfold loopTrianglePierce
    rw [← sumFin_neg]
    unfold sumFin
    exact sumFinPrefix_congr (fun j => segmentTrianglePierceSign_distant_below (hGen i j) (hBound i j)) _ _
  unfold sumFin
  exact sumFinPrefix_congr hInner _ _

/-- **Distant-apex projection identity (above)**: for a sufficiently distant apex
`base + M · (axisU × axisV)` along the positive projection ray, `coneLinkingNumber` equals
`-projectedInterLinking L₂ L₁ ax` identically. -/
theorem coneLinkingNumber_distant_above {M : Rational} {ax : RationalProjectionAxis}
    {base : Point3} {L₁ L₂ : PolygonalLoop}
    (hGen : ∀ (i : Fin L₁.edgeCount) (j : Fin L₂.edgeCount),
      PairProjGeneric ax (L₁.edge i) (L₂.edge j))
    (hBound : ∀ (i : Fin L₁.edgeCount) (j : Fin L₂.edgeCount),
      DistantApexBound M ax base (L₁.edge i) (L₂.edge j)) :
    coneLinkingNumber (Point3.add base (Point3.scale M (cross ax.axisU ax.axisV))) L₁ L₂ =
      -projectedInterLinking L₂ L₁ ax := by
  rw [projectedInterLinking_eq_sumFin]
  have hSwap : ∀ (n m : Nat) (f : Fin n → Fin m → Int),
      sumFin (fun i : Fin n => sumFin (fun j : Fin m => f i j)) =
        sumFin (fun j : Fin m => sumFin (fun i : Fin n => f i j)) := by
    intro n m f
    unfold sumFin
    have hGo : ∀ (k : Nat) (hk : k ≤ n),
        sumFinPrefix (fun i : Fin n => sumFinPrefix (fun j : Fin m => f i j) m (Nat.le_refl m)) k hk =
          sumFinPrefix (fun j : Fin m => sumFinPrefix (fun i : Fin n => f i j) k hk) m (Nat.le_refl m) := by
      intro k
      induction k with
      | zero => intro _; exact (sumFinPrefix_zero m (Nat.le_refl m)).symm
      | succ k' ih =>
          intro hk
          change sumFinPrefix _ k' _ + sumFinPrefix (fun j => f ⟨k', hk⟩ j) m (Nat.le_refl m) =
            sumFinPrefix (fun j => sumFinPrefix (fun i => f i j) k' _ + f ⟨k', hk⟩ j) m (Nat.le_refl m)
          rw [ih (Nat.le_of_succ_le hk), sumFinPrefix_add]
    exact hGo n (Nat.le_refl n)
  rw [hSwap L₂.edgeCount L₁.edgeCount (fun j i => edgeOverSign ax (L₂.edge j) (L₁.edge i)),
      ← sumFin_neg]
  unfold coneLinkingNumber
  have hInner : ∀ i : Fin L₁.edgeCount,
      loopTrianglePierce L₂
          ⟨Point3.add base (Point3.scale M (cross ax.axisU ax.axisV)),
            (L₁.edge i).start, (L₁.edge i).finish⟩ =
        -sumFin (fun j : Fin L₂.edgeCount => edgeOverSign ax (L₂.edge j) (L₁.edge i)) := by
    intro i
    unfold loopTrianglePierce
    rw [← sumFin_neg]
    unfold sumFin
    exact sumFinPrefix_congr (fun j => segmentTrianglePierceSign_distant_above (hGen i j) (hBound i j)) _ _
  unfold sumFin
  exact sumFinPrefix_congr hInner _ _

/-- **Cone linking equals negative projected inter-linking**: for any apex generically connected
to a distant apex `base - M · (axisU × axisV)`, `coneLinkingNumber apex L₁ L₂ = -projectedInterLinking L₁ L₂ ax`. -/
theorem coneLinkingNumber_eq_neg_projectedInterLinking (apex base : Point3) (M : Rational)
    (ax : RationalProjectionAxis) (L₁ L₂ : PolygonalLoop)
    (hProjGen : ∀ (i : Fin L₁.edgeCount) (j : Fin L₂.edgeCount),
      PairProjGeneric ax (L₁.edge i) (L₂.edge j))
    (hBound : ∀ (i : Fin L₁.edgeCount) (j : Fin L₂.edgeCount),
      DistantApexBound M ax base (L₁.edge i) (L₂.edge j))
    (hTetGen : ∀ (i : Fin L₁.edgeCount) (j : Fin L₂.edgeCount),
      SegmentTetGeneric apex (Point3.add base (Point3.scale (-M) (cross ax.axisU ax.axisV)))
        (L₁.edge i).start (L₁.edge i).finish (L₂.edge j)) :
    coneLinkingNumber apex L₁ L₂ = -projectedInterLinking L₁ L₂ ax :=
  (coneLinkingNumber_apex_indep apex _ L₁ L₂ hTetGen).trans
    (coneLinkingNumber_distant_below hProjGen hBound)

/-- **Symmetry of projected inter-linking** (`projectedInterLinking L₁ L₂ ax = projectedInterLinking L₂ L₁ ax`):
proved purely algebraically by moving the cone apex from `-M · (axisU × axisV)` to `+M · (axisU × axisV)`
via discrete 3D Stokes (`coneLinkingNumber_apex_indep`). -/
theorem projectedInterLinking_symm (base : Point3) (M : Rational) (ax : RationalProjectionAxis)
    (L₁ L₂ : PolygonalLoop)
    (hProjGen : ∀ (i : Fin L₁.edgeCount) (j : Fin L₂.edgeCount),
      PairProjGeneric ax (L₁.edge i) (L₂.edge j))
    (hBound : ∀ (i : Fin L₁.edgeCount) (j : Fin L₂.edgeCount),
      DistantApexBound M ax base (L₁.edge i) (L₂.edge j))
    (hTetGen : ∀ (i : Fin L₁.edgeCount) (j : Fin L₂.edgeCount),
      SegmentTetGeneric
        (Point3.add base (Point3.scale (-M) (cross ax.axisU ax.axisV)))
        (Point3.add base (Point3.scale M (cross ax.axisU ax.axisV)))
        (L₁.edge i).start (L₁.edge i).finish (L₂.edge j)) :
    projectedInterLinking L₁ L₂ ax = projectedInterLinking L₂ L₁ ax := by
  have hBelow := coneLinkingNumber_distant_below hProjGen hBound
  have hAbove := coneLinkingNumber_distant_above hProjGen hBound
  have hIndep := coneLinkingNumber_apex_indep _ _ L₁ L₂ hTetGen
  omega0

/-- **Symmetry of rational 3D cone linking number** (`lk(L₁, L₂) = lk(L₂, L₁)`):
proved purely algebraically over `ℚ` by connecting both apexes to distant projection apexes. -/
theorem coneLinkingNumber_symm (apex₁ apex₂ base : Point3) (M : Rational)
    (ax : RationalProjectionAxis) (L₁ L₂ : PolygonalLoop)
    (hProjGen : ∀ (i : Fin L₁.edgeCount) (j : Fin L₂.edgeCount),
      PairProjGeneric ax (L₁.edge i) (L₂.edge j))
    (hBound12 : ∀ (i : Fin L₁.edgeCount) (j : Fin L₂.edgeCount),
      DistantApexBound M ax base (L₁.edge i) (L₂.edge j))
    (hBound21 : ∀ (j : Fin L₂.edgeCount) (i : Fin L₁.edgeCount),
      DistantApexBound M ax base (L₂.edge j) (L₁.edge i))
    (hTet1 : ∀ (i : Fin L₁.edgeCount) (j : Fin L₂.edgeCount),
      SegmentTetGeneric apex₁ (Point3.add base (Point3.scale (-M) (cross ax.axisU ax.axisV)))
        (L₁.edge i).start (L₁.edge i).finish (L₂.edge j))
    (hTetFlip : ∀ (i : Fin L₁.edgeCount) (j : Fin L₂.edgeCount),
      SegmentTetGeneric
        (Point3.add base (Point3.scale (-M) (cross ax.axisU ax.axisV)))
        (Point3.add base (Point3.scale M (cross ax.axisU ax.axisV)))
        (L₁.edge i).start (L₁.edge i).finish (L₂.edge j))
    (hTet2 : ∀ (j : Fin L₂.edgeCount) (i : Fin L₁.edgeCount),
      SegmentTetGeneric apex₂ (Point3.add base (Point3.scale (-M) (cross ax.axisU ax.axisV)))
        (L₂.edge j).start (L₂.edge j).finish (L₁.edge i)) :
    coneLinkingNumber apex₁ L₁ L₂ = coneLinkingNumber apex₂ L₂ L₁ := by
  have h1 := coneLinkingNumber_eq_neg_projectedInterLinking apex₁ base M ax L₁ L₂ hProjGen hBound12 hTet1
  have hSym := projectedInterLinking_symm base M ax L₁ L₂ hProjGen hBound12 hTetFlip
  have h2 := coneLinkingNumber_eq_neg_projectedInterLinking apex₂ base M ax L₂ L₁
    (fun j i => (hProjGen i j).symm) hBound21 hTet2
  rw [h1, hSym, h2]

/-- **Second-component `Δ`-move invariance of `coneLinkingNumber`**: whenever `coneLinkingNumber`
agrees with its symmetric swap on both `L₂` and `insertVertex L₂ idx c`, a `Δ`-move on the
second component `L₂` avoiding `L₁` preserves `coneLinkingNumber apex L₁ L₂`. -/
theorem coneLinkingNumber_delta_inv_second (apex apex₂ : Point3) (L₁ L₂ : PolygonalLoop)
    (idx : Fin L₂.edgeCount) (c : Point3)
    (hSymBefore : coneLinkingNumber apex L₁ L₂ = coneLinkingNumber apex₂ L₂ L₁)
    (hSymAfter : coneLinkingNumber apex L₁ (insertVertex L₂ idx c) =
      coneLinkingNumber apex₂ (insertVertex L₂ idx c) L₁)
    (hABC : loopTrianglePierce L₁ ⟨(L₂.edge idx).start, (L₂.edge idx).finish, c⟩ = 0)
    (hGen : ∀ i : Fin L₁.edgeCount,
      SegmentTetGeneric apex₂ (L₂.edge idx).start (L₂.edge idx).finish c (L₁.edge i)) :
    coneLinkingNumber apex L₁ (insertVertex L₂ idx c) = coneLinkingNumber apex L₁ L₂ := by
  rw [hSymAfter, coneLinkingNumber_delta_inv_of_pierce_zero apex₂ L₂ L₁ idx c hABC hGen, ← hSymBefore]

end

end Purelib.Topology.Knot.Spatial.ProjectedLinking
