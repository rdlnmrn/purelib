module

public import Purelib.Data.Rat.Fraction
public import Purelib.Data.Rat.Fraction.Field
public import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
public import Purelib.Geometry.Rotations.Basic
public import Purelib.Topology.Knot.Braid.Basic
public import Purelib.Topology.Knot.Diagram.Basic
public import Purelib.Topology.Knot.Invariants.Jones
public import Purelib.Topology.Knot.Spatial.DeltaMove
public import Purelib.Topology.Knot.Spatial.Polygon
public import Purelib.Topology.Knot.Spatial.Projection
public import Purelib.Topology.Knot.Spatial.RationalGeometry
import Purelib.Data.Nat.Remainder
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-!
# Purely rational stick number, `≤ 5`-stick `Δ`-unknottedness, and certified 6-stick trefoil

Eliminates Fáry–Milnor's transcendental curvature integral `∫ κ ds > 4π` in favor of exact
3D rational `orient3` algebra and constructive `Δ`-moves in `ℚ³`:
1. **5-point Plücker identity** (`orient3_five_point_sum`): `w₀ + w₁ + w₂ + w₃ + w₄ = 0`.
2. **Constructive skew-edge separating plane** (`skewEdgeSeparatingPlane`): any two skew
   segments (`orient3 a b c d ≠ 0`) are strictly separated by their rational cross-product
   plane with exact margin `|orient3 a b c d| > 0`.
3. **Constructive 4-stick and 5-stick `Δ`-contraction theorems** (`fourStick_deltaEquivalent_triangle`,
   `fiveStick_deltaEquivalent_triangle`): every generic 4-stick or 5-stick rational polygon in `ℚ³`
   is constructively `DeltaEquivalent` to a rational triangle in at most 2 explicit `DeltaStep`s.
4. **Certified 6-stick integer trefoil** (`sixStickTrefoilLink`): concrete 6-vertex embedded
   polygon in `ℤ³` with certified `EmbeddingCertificate`, exact 3-crossing regular `axisZ`
   projection, and `Jones.jones = Jones.jones trefoil ≠ 1` (certifying stick number of `3_1` = 6).
5. **Rational unimodal height count & spread-turning functional** (`countLocalMaxima`,
   `totalSpreadTurning`) with exact `SO(3, ℚ)` rotation invariance.
-/

namespace Purelib.Topology.Knot.Spatial.StickNumber

open Purelib.Data.Nat
open Purelib.Data.Rat.Fraction
open Purelib.Data.Rat.Fraction.Field
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rotations
open Purelib.Topology.Knot.Braid
open Purelib.Topology.Knot.Diagram.Basic
open Purelib.Topology.Knot.Invariants.Jones
open Purelib.Topology.Knot.Spatial.DeltaMove
open Purelib.Topology.Knot.Spatial.Polygon
open Purelib.Topology.Knot.Spatial.Projection
open Purelib.Topology.Knot.Spatial.RationalGeometry

public section

set_option genInjectivity false

/-! ## Local constructive rational helpers -/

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

private theorem rat_add_pos {a b : Rational} (ha : 0 < a) (hb : 0 < b) : 0 < a + b := by
  have h1 := Order.Arithmetic.add_lt_add_right_direct ha b
  have hL : 0 + b = b := by ring1
  rw [hL] at h1
  exact ⟨Order.Basic.le_trans _ _ _ hb.1 h1.1, fun h => hb.2 (Order.Basic.le_trans _ _ _ h1.1 h)⟩

private theorem rat_trichotomy (a : Rational) : a < 0 ∨ a = 0 ∨ 0 < a := by
  cases Int.decLt a.num 0 with
  | isTrue h =>
      left
      refine (Order.Basic.lt_iff_cross a 0).mpr ?_
      have h0n : (0 : Rational).num = 0 := rfl
      have h0d : (0 : Rational).den = 1 := rfl
      rw [h0n, h0d]; omega0
  | isFalse hGe =>
      cases Int.decLt 0 a.num with
      | isTrue hPos =>
          right; right
          refine (Order.Basic.lt_iff_cross 0 a).mpr ?_
          have h0n : (0 : Rational).num = 0 := rfl
          have h0d : (0 : Rational).den = 1 := rfl
          rw [h0n, h0d]; omega0
      | isFalse hLe =>
          right; left
          have hNum : a.num = 0 := by omega0
          have hLe1 : a ≤ 0 := by
            change a.num * ((0 : Rational).den : Int) ≤ (0 : Rational).num * (a.den : Int)
            have h0n : (0 : Rational).num = 0 := rfl
            have h0d : (0 : Rational).den = 1 := rfl
            rw [hNum, h0n, h0d]; omega0
          have hLe2 : 0 ≤ a := by
            change (0 : Rational).num * (a.den : Int) ≤ a.num * ((0 : Rational).den : Int)
            have h0n : (0 : Rational).num = 0 := rfl
            have h0d : (0 : Rational).den = 1 := rfl
            rw [hNum, h0n, h0d]; omega0
          exact Order.Basic.le_antisymm a 0 hLe1 hLe2

private theorem rat_pos_or_neg_of_ne {a : Rational} (hne : a ≠ 0) : 0 < a ∨ a < 0 := by
  rcases rat_trichotomy a with hNeg | hEq | hPos
  · exact Or.inr hNeg
  · exact False.elim (hne hEq)
  · exact Or.inl hPos

/-! ## 5-point Plücker identity and skew-edge separating planes -/

/-- **5-point cyclic Plücker identity** in `ℚ³`: the five cyclic oriented tetrahedron volumes
of any five rational points sum identically to `0`. -/
theorem orient3_five_point_sum (p0 p1 p2 p3 p4 : Point3) :
    orient3 p1 p2 p3 p4 + orient3 p2 p3 p4 p0 + orient3 p3 p4 p0 p1 +
      orient3 p4 p0 p1 p2 + orient3 p0 p1 p2 p3 = 0 := by
  unfold orient3 Point3.dot Point3.sub cross; ring1

/-- Constructive separating plane between any two skew segments `⟨a, b⟩` and `⟨c, d⟩`
(`orient3 a b c d ≠ 0`), using the rational cross-product normal `±(b - a) × (d - c)`
with exact positive margin `|orient3 a b c d| > 0`. -/
def skewEdgeSeparatingPlane (a b c d : Point3) (hNe : orient3 a b c d ≠ 0) :
    PlaneSeparation ⟨a, b⟩ ⟨c, d⟩ :=
  let n0 := cross (Point3.sub b a) (Point3.sub d c)
  if hPos : 0 < orient3 a b c d then
    let n : Point3 := ⟨-n0.x, -n0.y, -n0.z⟩
    { normal := n
      cut := Point3.dot n a
      margin := orient3 a b c d
      marginPositive := hPos
      firstStartLe := Order.Basic.le_refl _
      firstFinishLe := by
        have hEq : Point3.dot n b = Point3.dot n a := by
          dsimp only [n, n0]; unfold Point3.dot cross Point3.sub; ring1
        exact hEq ▸ Order.Basic.le_refl _
      secondStartGe := by
        have hEq : Point3.dot n c = Point3.dot n a + orient3 a b c d := by
          dsimp only [n, n0]; unfold orient3 Point3.dot cross Point3.sub; ring1
        exact hEq ▸ Order.Basic.le_refl _
      secondFinishGe := by
        have hEq : Point3.dot n d = Point3.dot n a + orient3 a b c d := by
          dsimp only [n, n0]; unfold orient3 Point3.dot cross Point3.sub; ring1
        exact hEq ▸ Order.Basic.le_refl _ }
  else
    have hNeg : orient3 a b c d < 0 := by
      rcases rat_pos_or_neg_of_ne hNe with hp | hn
      · exact False.elim (hPos hp)
      · exact hn
    { normal := n0
      cut := Point3.dot n0 a
      margin := -orient3 a b c d
      marginPositive := rat_neg_pos hNeg
      firstStartLe := Order.Basic.le_refl _
      firstFinishLe := by
        have hEq : Point3.dot n0 b = Point3.dot n0 a := by
          dsimp only [n0]; unfold Point3.dot cross Point3.sub; ring1
        exact hEq ▸ Order.Basic.le_refl _
      secondStartGe := by
        have hEq : Point3.dot n0 c = Point3.dot n0 a + -orient3 a b c d := by
          dsimp only [n0]; unfold orient3 Point3.dot cross Point3.sub; ring1
        exact hEq ▸ Order.Basic.le_refl _
      secondFinishGe := by
        have hEq : Point3.dot n0 d = Point3.dot n0 a + -orient3 a b c d := by
          dsimp only [n0]; unfold orient3 Point3.dot cross Point3.sub; ring1
        exact hEq ▸ Order.Basic.le_refl _ }

/-- Nonzero `orient3 a b c d` certifies that `△abc` is non-degenerate (`0 < Q(normal)`). -/
theorem triangle_nondeg_of_orient3_ne {a b c d : Point3} (hNe : orient3 a b c d ≠ 0) :
    Triangle3.Nondegenerate ⟨a, b, c⟩ := by
  unfold Triangle3.Nondegenerate Triangle3.normal
  dsimp only
  apply quadrance_pos_of_ne_zero
  intro hZero
  apply hNe
  have hZ0 : Cast.fromInt 0 = (0 : Rational) := by decide
  have hx : (cross (Point3.sub b a) (Point3.sub c a)).x = 0 :=
    (congrArg Point3.x hZero).trans hZ0
  have hy : (cross (Point3.sub b a) (Point3.sub c a)).y = 0 :=
    (congrArg Point3.y hZero).trans hZ0
  have hz : (cross (Point3.sub b a) (Point3.sub c a)).z = 0 :=
    (congrArg Point3.z hZero).trans hZ0
  have hDot : orient3 a b c d =
      (d.x - a.x) * (cross (Point3.sub b a) (Point3.sub c a)).x +
      (d.y - a.y) * (cross (Point3.sub b a) (Point3.sub c a)).y +
      (d.z - a.z) * (cross (Point3.sub b a) (Point3.sub c a)).z := by
    unfold orient3 Point3.dot Point3.sub cross; dsimp only; ring1
  rw [hDot, hx, hy, hz]; ring1

private theorem ne_ac_of_orient3_ne {a b c d : Point3} (hNe : orient3 a b c d ≠ 0) : a ≠ c := by
  intro h; subst h; apply hNe
  unfold orient3 Point3.dot Point3.sub cross; ring1

private theorem ne_ad_of_orient3_ne {a b c d : Point3} (hNe : orient3 a b c d ≠ 0) : a ≠ d := by
  intro h; subst h; apply hNe
  unfold orient3 Point3.dot Point3.sub cross; ring1

private theorem ne_cd_of_orient3_ne {a b c d : Point3} (hNe : orient3 a b c d ≠ 0) : c ≠ d := by
  intro h; subst h; apply hNe
  unfold orient3 Point3.dot Point3.sub cross; ring1

private theorem rat_neg_ne {x : Rational} (hn : x ≠ 0) : -x ≠ 0 := by
  intro h; apply hn
  have he : -(-x) = x := by ring1
  rw [← he, h]; ring1

private theorem orient3_cyc1 {a b c d : Point3} (h : orient3 a b c d ≠ 0) :
    orient3 b c d a ≠ 0 := by
  have he : orient3 b c d a = -orient3 a b c d := by unfold orient3 Point3.dot Point3.sub cross; ring1
  rw [he]; exact rat_neg_ne h

private theorem orient3_cyc2 {a b c d : Point3} (h : orient3 a b c d ≠ 0) :
    orient3 c d a b ≠ 0 := by
  have he : orient3 c d a b = orient3 a b c d := by unfold orient3 Point3.dot Point3.sub cross; ring1
  rw [he]; exact h

private theorem orient3_cyc3 {a b c d : Point3} (h : orient3 a b c d ≠ 0) :
    orient3 d a b c ≠ 0 := by
  have he : orient3 d a b c = -orient3 a b c d := by unfold orient3 Point3.dot Point3.sub cross; ring1
  rw [he]; exact rat_neg_ne h

private theorem orient3_swap_bc {a b c d : Point3} (h : orient3 a b c d ≠ 0) :
    orient3 a c b d ≠ 0 := by
  have he : orient3 a c b d = -orient3 a b c d := by unfold orient3 Point3.dot Point3.sub cross; ring1
  rw [he]; exact rat_neg_ne h

private theorem orient3_swap_cd {a b c d : Point3} (h : orient3 a b c d ≠ 0) :
    orient3 a b d c ≠ 0 := by
  have he : orient3 a b d c = -orient3 a b c d := by unfold orient3 Point3.dot Point3.sub cross; ring1
  rw [he]; exact rat_neg_ne h

private theorem orient3_acdb {a b c d : Point3} (h : orient3 a b c d ≠ 0) :
    orient3 a c d b ≠ 0 := by
  have he : orient3 a c d b = orient3 a b c d := by unfold orient3 Point3.dot Point3.sub cross; ring1
  rw [he]; exact h

private def disjoint_of_same_side {seg : Segment3} {tri : Triangle3}
    (hSame : (0 < orient3 tri.a tri.b tri.c seg.start ∧ 0 < orient3 tri.a tri.b tri.c seg.finish) ∨
             (orient3 tri.a tri.b tri.c seg.start < 0 ∧ orient3 tri.a tri.b tri.c seg.finish < 0)) :
    SegmentTriangleDisjoint seg tri := by
  apply SegmentTriangleDisjoint.byOrient
  unfold segmentTriangleDisjointByOrient
  exact decide_eq_true (by
    rcases hSame with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h))

private theorem orient3_cyc_eq (a b c d : Point3) :
    orient3 a c b d = orient3 d a b c := by
  unfold orient3 Point3.dot Point3.sub cross; ring1

/-! ## Constructive `≤ 5`-stick `Δ`-contraction to a rational triangle -/

/-- A 3-stick rational triangle link `⟨[a, b, c]⟩`. -/
@[expose] def triangleLink (a b c : Point3) : SpatialLink :=
  ⟨[⟨[a, b, c], Nat.le_refl 3⟩]⟩

/-- A 4-stick rational quadrilateral link `⟨[p0, p1, p2, p3]⟩`. -/
@[expose] def quadLink (p0 p1 p2 p3 : Point3) : SpatialLink :=
  ⟨[⟨[p0, p1, p2, p3], by change 3 ≤ 4; decide⟩]⟩

/-- A 5-stick rational pentagon link `⟨[p0, p1, p2, p3, p4]⟩`. -/
@[expose] def pentLink (p0 p1 p2 p3 p4 : Point3) : SpatialLink :=
  ⟨[⟨[p0, p1, p2, p3, p4], by change 3 ≤ 5; decide⟩]⟩

private theorem list_getElem_eq_idx_sn {α : Type} (xs : List α) (a b : Nat) (hab : a = b)
    (ha : a < xs.length) (hb : b < xs.length) : xs[a]'ha = xs[b]'hb := by
  subst hab; rfl

private theorem tri_edge2_eq (a b c : Point3) (hc : 0 < (triangleLink a b c).componentCount)
    (hi : 2 < ((triangleLink a b c).componentAt ⟨0, hc⟩).edgeCount) :
    ((triangleLink a b c).componentAt ⟨0, hc⟩).edge ⟨2, hi⟩ = ⟨c, a⟩ :=
  Segment3.ext rfl (list_getElem_eq_idx_sn [a, b, c] ((2 + 1) % 3) 0 (by decide) _ (by change 0 < 3; decide))

private theorem quad_edge3_eq (p0 p1 p2 p3 : Point3)
    (hc : 0 < (quadLink p0 p1 p2 p3).componentCount)
    (hi : 3 < ((quadLink p0 p1 p2 p3).componentAt ⟨0, hc⟩).edgeCount) :
    ((quadLink p0 p1 p2 p3).componentAt ⟨0, hc⟩).edge ⟨3, hi⟩ = ⟨p3, p0⟩ :=
  Segment3.ext rfl
    (list_getElem_eq_idx_sn [p0, p1, p2, p3] ((3 + 1) % 4) 0 (by decide) _ (by change 0 < 4; decide))

/-- Every triangle with distinct vertices is embedded in `ℚ³`. -/
def triangleLink_embedded {a b c : Point3} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    SpatialLink.EmbeddingCertificate (triangleLink a b c) where
  nondegenerate := by
    intro ⟨comp, hcomp⟩ ⟨i, hi⟩
    match comp, hcomp with
    | 0, hc =>
        match i, hi with
        | 0, _ => exact hab
        | 1, _ => exact hbc
        | 2, h2 => rw [tri_edge2_eq a b c hc h2]; exact hca
  sameComponentSeparated := by
    intro ⟨comp, hcomp⟩ ⟨i, hi⟩ ⟨j, hj⟩ hNonAdj
    match comp, hcomp with
    | 0, _ =>
        match i, hi, j, hj with
        | 0, _, 0, _ => exact False.elim (hNonAdj (Or.inl rfl))
        | 0, _, 1, _ => exact False.elim (hNonAdj (Or.inr (Or.inl (Fin.ext rfl))))
        | 0, _, 2, _ => exact False.elim (hNonAdj (Or.inr (Or.inr (Fin.ext (by change (2 + 1) % 3 = 0; decide)))))
        | 1, _, 0, _ => exact False.elim (hNonAdj (Or.inr (Or.inr (Fin.ext rfl))))
        | 1, _, 1, _ => exact False.elim (hNonAdj (Or.inl rfl))
        | 1, _, 2, _ => exact False.elim (hNonAdj (Or.inr (Or.inl (Fin.ext rfl))))
        | 2, _, 0, _ => exact False.elim (hNonAdj (Or.inr (Or.inl (Fin.ext (by change (2 + 1) % 3 = 0; decide)))))
        | 2, _, 1, _ => exact False.elim (hNonAdj (Or.inr (Or.inr (Fin.ext rfl))))
        | 2, _, 2, _ => exact False.elim (hNonAdj (Or.inl rfl))
  distinctComponentsSeparated := by
    intro ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ hDiff
    match c₁, hc₁, c₂, hc₂ with
    | 0, _, 0, _ => exact False.elim (hDiff rfl)

/-- **Constructive 1-step `Δ`-move from triangle `(p0, p2, p3)` to any non-coplanar 4-stick
polygon `(p0, p1, p2, p3)`** (`orient3 p0 p1 p2 p3 ≠ 0`). -/
def quadLink_deltaStep_from_triangle {p0 p1 p2 p3 : Point3}
    (hVol : orient3 p0 p1 p2 p3 ≠ 0) :
    DeltaStep (triangleLink p0 p2 p3) (quadLink p0 p1 p2 p3) where
  comp := ⟨0, Nat.zero_lt_one⟩
  edgeIdx := ⟨0, by change 0 < 3; decide⟩
  apex := p1
  targetEq := rfl
  triangleNondeg := triangle_nondeg_of_orient3_ne (orient3_swap_bc hVol)
  sourceEmbedded := triangleLink_embedded (ne_ac_of_orient3_ne hVol)
    (ne_cd_of_orient3_ne hVol) (fun h => ne_ad_of_orient3_ne hVol h.symm)
  certificates :=
    { disjointSameComp := by
        intro ⟨j, hj⟩ hNonAdj
        match j, hj with
        | 0, _ => exact False.elim (hNonAdj (Or.inl rfl))
        | 1, _ => exact False.elim (hNonAdj (Or.inr (Or.inl (Fin.ext rfl))))
        | 2, _ => exact False.elim (hNonAdj (Or.inr (Or.inr (Fin.ext (by change (2 + 1) % 3 = 0; decide)))))
      disjointOtherComp := by
        intro ⟨c₂, hc₂⟩ hDiff
        match c₂, hc₂ with
        | 0, _ => exact False.elim (hDiff rfl)
      sepACSameComp := by
        intro ⟨j, hj⟩ hjNe hjNext
        match j, hj with
        | 0, _ => exact False.elim (hjNe rfl)
        | 1, _ => exact skewEdgeSeparatingPlane p0 p1 p2 p3 hVol
        | 2, _ => exact False.elim (hjNext (Fin.ext (by change (2 + 1) % 3 = 0; decide)))
      sepCBSameComp := by
        intro ⟨j, hj⟩ hjNe hjNext
        match j, hj with
        | 0, _ => exact False.elim (hjNe rfl)
        | 1, _ => exact False.elim (hjNext (Fin.ext rfl))
        | 2, h2 =>
            rw [tri_edge2_eq p0 p2 p3 Nat.zero_lt_one h2]
            exact skewEdgeSeparatingPlane p1 p2 p3 p0 (orient3_cyc1 hVol)
      sepACOtherComp := by
        intro ⟨c₂, hc₂⟩ hDiff
        match c₂, hc₂ with
        | 0, _ => exact False.elim (hDiff rfl)
      sepCBOtherComp := by
        intro ⟨c₂, hc₂⟩ hDiff
        match c₂, hc₂ with
        | 0, _ => exact False.elim (hDiff rfl) }

/-- **4-stick unknottedness theorem**: every non-coplanar 4-stick rational polygon in `ℚ³`
is embedded and constructively `DeltaEquivalent` to the rational triangle `(p0, p2, p3)` in
one single rational `Δ`-move. -/
theorem fourStick_deltaEquivalent_triangle {p0 p1 p2 p3 : Point3}
    (hVol : orient3 p0 p1 p2 p3 ≠ 0) :
    DeltaEquivalent (quadLink p0 p1 p2 p3) (triangleLink p0 p2 p3) ∧
      SpatialLink.Embedded (quadLink p0 p1 p2 p3) :=
  let step := quadLink_deltaStep_from_triangle hVol
  ⟨DeltaEquivalent.symm (DeltaEquivalent.step step), ⟨deltaStep_preserves_embedded step⟩⟩

/-- Constructive embeddedness certificate for any non-coplanar 4-stick rational polygon. -/
def quadLink_embedded {p0 p1 p2 p3 : Point3} (hVol : orient3 p0 p1 p2 p3 ≠ 0) :
    SpatialLink.EmbeddingCertificate (quadLink p0 p1 p2 p3) :=
  deltaStep_preserves_embedded (quadLink_deltaStep_from_triangle hVol)

/-- General position hypothesis for a 5-stick rational polygon `(p0, p1, p2, p3, p4)` in `ℚ³`
(all five 4-vertex subsets are non-coplanar). -/
structure FiveStickGeneric (p0 p1 p2 p3 p4 : Point3) : Prop where
  /-- `orient3 p1 p2 p3 p4 ≠ 0`. -/ w0Ne : orient3 p1 p2 p3 p4 ≠ 0
  /-- `orient3 p2 p3 p4 p0 ≠ 0`. -/ w1Ne : orient3 p2 p3 p4 p0 ≠ 0
  /-- `orient3 p3 p4 p0 p1 ≠ 0`. -/ w2Ne : orient3 p3 p4 p0 p1 ≠ 0
  /-- `orient3 p4 p0 p1 p2 ≠ 0`. -/ w3Ne : orient3 p4 p0 p1 p2 ≠ 0
  /-- `orient3 p0 p1 p2 p3 ≠ 0`. -/ w4Ne : orient3 p0 p1 p2 p3 ≠ 0

section
attribute [local irreducible] orient3

private def quadInsert_deltaStep_0 {p0 p1 p2 p3 p4 : Point3}
    (hG : FiveStickGeneric p0 p1 p2 p3 p4)
    (hOpp : (0 < orient3 p0 p1 p2 p3 ∧ orient3 p4 p0 p1 p2 < 0) ∨
            (orient3 p0 p1 p2 p3 < 0 ∧ 0 < orient3 p4 p0 p1 p2)) :
    DeltaStep (quadLink p0 p2 p3 p4) (pentLink p0 p1 p2 p3 p4) where
  comp := ⟨0, Nat.zero_lt_one⟩
  edgeIdx := ⟨0, by change 0 < 4; decide⟩
  apex := p1
  targetEq := rfl
  triangleNondeg := triangle_nondeg_of_orient3_ne (orient3_swap_bc hG.w4Ne)
  sourceEmbedded := quadLink_embedded (orient3_cyc3 hG.w1Ne)
  certificates :=
    { disjointSameComp := by
        intro ⟨j, hj⟩ hNonAdj
        match j, hj with
        | 0, _ => exact False.elim (hNonAdj (Or.inl rfl))
        | 1, _ => exact False.elim (hNonAdj (Or.inr (Or.inl (Fin.ext rfl))))
        | 3, _ => exact False.elim (hNonAdj (Or.inr (Or.inr (Fin.ext (by change (3 + 1) % 4 = 0; decide)))))
        | 2, _ =>
            apply disjoint_of_same_side
            have hTri : deltaTriangle (quadLink p0 p2 p3 p4) ⟨0, Nat.zero_lt_one⟩
                ⟨0, by change 0 < 4; decide⟩ p1 = ⟨p0, p2, p1⟩ := rfl
            have hEdge : ((quadLink p0 p2 p3 p4).componentAt ⟨0, Nat.zero_lt_one⟩).edge
                ⟨2, by change 2 < 4; decide⟩ = ⟨p3, p4⟩ := rfl
            rw [hTri, hEdge]
            dsimp only
            rw [RationalGeometry.orient3_swap_bc p0 p1 p2 p3, orient3_cyc_eq p0 p1 p2 p4]
            rcases hOpp with ⟨hp, hn⟩ | ⟨hn, hp⟩
            · exact Or.inr ⟨rat_neg_neg hp, hn⟩
            · exact Or.inl ⟨rat_neg_pos hn, hp⟩
      disjointOtherComp := by
        intro ⟨c₂, hc₂⟩ hDiff
        match c₂, hc₂ with
        | 0, _ => exact False.elim (hDiff rfl)
      sepACSameComp := by
        intro ⟨j, hj⟩ hjNe hjNext
        match j, hj with
        | 0, _ => exact False.elim (hjNe rfl)
        | 1, _ => exact skewEdgeSeparatingPlane p0 p1 p2 p3 hG.w4Ne
        | 2, _ => exact skewEdgeSeparatingPlane p0 p1 p3 p4 (orient3_cyc2 hG.w2Ne)
        | 3, _ => exact False.elim (hjNext (Fin.ext (by change (3 + 1) % 4 = 0; decide)))
      sepCBSameComp := by
        intro ⟨j, hj⟩ hjNe hjNext
        match j, hj with
        | 0, _ => exact False.elim (hjNe rfl)
        | 1, _ => exact False.elim (hjNext (Fin.ext rfl))
        | 2, _ => exact skewEdgeSeparatingPlane p1 p2 p3 p4 hG.w0Ne
        | 3, h3 =>
            rw [quad_edge3_eq p0 p2 p3 p4 Nat.zero_lt_one h3]
            exact skewEdgeSeparatingPlane p1 p2 p4 p0 (orient3_cyc2 hG.w3Ne)
      sepACOtherComp := by
        intro ⟨c₂, hc₂⟩ hDiff
        match c₂, hc₂ with
        | 0, _ => exact False.elim (hDiff rfl)
      sepCBOtherComp := by
        intro ⟨c₂, hc₂⟩ hDiff
        match c₂, hc₂ with
        | 0, _ => exact False.elim (hDiff rfl) }

private def quadInsert_deltaStep_1 {p0 p1 p2 p3 p4 : Point3}
    (hG : FiveStickGeneric p0 p1 p2 p3 p4)
    (hOpp : (0 < orient3 p1 p2 p3 p4 ∧ orient3 p0 p1 p2 p3 < 0) ∨
            (orient3 p1 p2 p3 p4 < 0 ∧ 0 < orient3 p0 p1 p2 p3)) :
    DeltaStep (quadLink p0 p1 p3 p4) (pentLink p0 p1 p2 p3 p4) where
  comp := ⟨0, Nat.zero_lt_one⟩
  edgeIdx := ⟨1, by change 1 < 4; decide⟩
  apex := p2
  targetEq := rfl
  triangleNondeg := triangle_nondeg_of_orient3_ne (orient3_swap_bc hG.w0Ne)
  sourceEmbedded := quadLink_embedded (orient3_cyc2 hG.w2Ne)
  certificates :=
    { disjointSameComp := by
        intro ⟨j, hj⟩ hNonAdj
        match j, hj with
        | 0, _ => exact False.elim (hNonAdj (Or.inr (Or.inr (Fin.ext rfl))))
        | 1, _ => exact False.elim (hNonAdj (Or.inl rfl))
        | 2, _ => exact False.elim (hNonAdj (Or.inr (Or.inl (Fin.ext rfl))))
        | 3, h3 =>
            apply disjoint_of_same_side
            have hTri : deltaTriangle (quadLink p0 p1 p3 p4) ⟨0, Nat.zero_lt_one⟩
                ⟨1, by change 1 < 4; decide⟩ p2 = ⟨p1, p3, p2⟩ := rfl
            rw [hTri, quad_edge3_eq p0 p1 p3 p4 Nat.zero_lt_one h3]
            dsimp only
            rw [RationalGeometry.orient3_swap_bc p1 p2 p3 p4, orient3_cyc_eq p1 p2 p3 p0]
            rcases hOpp with ⟨hp, hn⟩ | ⟨hn, hp⟩
            · exact Or.inr ⟨rat_neg_neg hp, hn⟩
            · exact Or.inl ⟨rat_neg_pos hn, hp⟩
      disjointOtherComp := by
        intro ⟨c₂, hc₂⟩ hDiff
        match c₂, hc₂ with
        | 0, _ => exact False.elim (hDiff rfl)
      sepACSameComp := by
        intro ⟨j, hj⟩ hjNe hjNext
        match j, hj with
        | 0, _ => exact False.elim (hjNext (Fin.ext rfl))
        | 1, _ => exact False.elim (hjNe rfl)
        | 2, _ => exact skewEdgeSeparatingPlane p1 p2 p3 p4 hG.w0Ne
        | 3, h3 =>
            rw [quad_edge3_eq p0 p1 p3 p4 Nat.zero_lt_one h3]
            exact skewEdgeSeparatingPlane p1 p2 p4 p0 (orient3_cyc2 hG.w3Ne)
      sepCBSameComp := by
        intro ⟨j, hj⟩ hjNe hjNext
        match j, hj with
        | 0, _ => exact skewEdgeSeparatingPlane p2 p3 p0 p1 (orient3_cyc2 hG.w4Ne)
        | 1, _ => exact False.elim (hjNe rfl)
        | 2, _ => exact False.elim (hjNext (Fin.ext rfl))
        | 3, h3 =>
            rw [quad_edge3_eq p0 p1 p3 p4 Nat.zero_lt_one h3]
            exact skewEdgeSeparatingPlane p2 p3 p4 p0 hG.w1Ne
      sepACOtherComp := by
        intro ⟨c₂, hc₂⟩ hDiff
        match c₂, hc₂ with
        | 0, _ => exact False.elim (hDiff rfl)
      sepCBOtherComp := by
        intro ⟨c₂, hc₂⟩ hDiff
        match c₂, hc₂ with
        | 0, _ => exact False.elim (hDiff rfl) }

private def quadInsert_deltaStep_2 {p0 p1 p2 p3 p4 : Point3}
    (hG : FiveStickGeneric p0 p1 p2 p3 p4)
    (hOpp : (0 < orient3 p2 p3 p4 p0 ∧ orient3 p1 p2 p3 p4 < 0) ∨
            (orient3 p2 p3 p4 p0 < 0 ∧ 0 < orient3 p1 p2 p3 p4)) :
    DeltaStep (quadLink p0 p1 p2 p4) (pentLink p0 p1 p2 p3 p4) where
  comp := ⟨0, Nat.zero_lt_one⟩
  edgeIdx := ⟨2, by change 2 < 4; decide⟩
  apex := p3
  targetEq := rfl
  triangleNondeg := triangle_nondeg_of_orient3_ne (orient3_swap_bc hG.w1Ne)
  sourceEmbedded := quadLink_embedded (orient3_cyc1 hG.w3Ne)
  certificates :=
    { disjointSameComp := by
        intro ⟨j, hj⟩ hNonAdj
        match j, hj with
        | 1, _ => exact False.elim (hNonAdj (Or.inr (Or.inr (Fin.ext rfl))))
        | 2, _ => exact False.elim (hNonAdj (Or.inl rfl))
        | 3, _ => exact False.elim (hNonAdj (Or.inr (Or.inl (Fin.ext rfl))))
        | 0, _ =>
            apply disjoint_of_same_side
            have hTri : deltaTriangle (quadLink p0 p1 p2 p4) ⟨0, Nat.zero_lt_one⟩
                ⟨2, by change 2 < 4; decide⟩ p3 = ⟨p2, p4, p3⟩ := rfl
            have hEdge : ((quadLink p0 p1 p2 p4).componentAt ⟨0, Nat.zero_lt_one⟩).edge
                ⟨0, by change 0 < 4; decide⟩ = ⟨p0, p1⟩ := rfl
            rw [hTri, hEdge]
            dsimp only
            rw [RationalGeometry.orient3_swap_bc p2 p3 p4 p0, orient3_cyc_eq p2 p3 p4 p1]
            rcases hOpp with ⟨hp, hn⟩ | ⟨hn, hp⟩
            · exact Or.inr ⟨rat_neg_neg hp, hn⟩
            · exact Or.inl ⟨rat_neg_pos hn, hp⟩
      disjointOtherComp := by
        intro ⟨c₂, hc₂⟩ hDiff
        match c₂, hc₂ with
        | 0, _ => exact False.elim (hDiff rfl)
      sepACSameComp := by
        intro ⟨j, hj⟩ hjNe hjNext
        match j, hj with
        | 0, _ => exact skewEdgeSeparatingPlane p2 p3 p0 p1 (orient3_cyc2 hG.w4Ne)
        | 1, _ => exact False.elim (hjNext (Fin.ext rfl))
        | 2, _ => exact False.elim (hjNe rfl)
        | 3, h3 =>
            rw [quad_edge3_eq p0 p1 p2 p4 Nat.zero_lt_one h3]
            exact skewEdgeSeparatingPlane p2 p3 p4 p0 hG.w1Ne
      sepCBSameComp := by
        intro ⟨j, hj⟩ hjNe hjNext
        match j, hj with
        | 0, _ => exact skewEdgeSeparatingPlane p3 p4 p0 p1 hG.w2Ne
        | 1, _ => exact skewEdgeSeparatingPlane p3 p4 p1 p2 (orient3_cyc2 hG.w0Ne)
        | 2, _ => exact False.elim (hjNe rfl)
        | 3, _ => exact False.elim (hjNext (Fin.ext rfl))
      sepACOtherComp := by
        intro ⟨c₂, hc₂⟩ hDiff
        match c₂, hc₂ with
        | 0, _ => exact False.elim (hDiff rfl)
      sepCBOtherComp := by
        intro ⟨c₂, hc₂⟩ hDiff
        match c₂, hc₂ with
        | 0, _ => exact False.elim (hDiff rfl) }

private def quadInsert_deltaStep_3 {p0 p1 p2 p3 p4 : Point3}
    (hG : FiveStickGeneric p0 p1 p2 p3 p4)
    (hOpp : (0 < orient3 p3 p4 p0 p1 ∧ orient3 p2 p3 p4 p0 < 0) ∨
            (orient3 p3 p4 p0 p1 < 0 ∧ 0 < orient3 p2 p3 p4 p0)) :
    DeltaStep (quadLink p0 p1 p2 p3) (pentLink p0 p1 p2 p3 p4) where
  comp := ⟨0, Nat.zero_lt_one⟩
  edgeIdx := ⟨3, by change 3 < 4; decide⟩
  apex := p4
  targetEq := rfl
  triangleNondeg := by
    have hTri : deltaTriangle (quadLink p0 p1 p2 p3) ⟨0, Nat.zero_lt_one⟩
        ⟨3, by change 3 < 4; decide⟩ p4 = ⟨p3, p0, p4⟩ := by
      unfold deltaTriangle
      rw [quad_edge3_eq p0 p1 p2 p3 Nat.zero_lt_one (by change 3 < 4; decide)]
    rw [hTri]
    exact triangle_nondeg_of_orient3_ne (orient3_swap_bc hG.w2Ne)
  sourceEmbedded := quadLink_embedded hG.w4Ne
  certificates :=
    { disjointSameComp := by
        intro ⟨j, hj⟩ hNonAdj
        match j, hj with
        | 2, _ => exact False.elim (hNonAdj (Or.inr (Or.inr (Fin.ext rfl))))
        | 3, _ => exact False.elim (hNonAdj (Or.inl rfl))
        | 0, _ => exact False.elim (hNonAdj (Or.inr (Or.inl (Fin.ext (by change (3 + 1) % 4 = 0; decide)))))
        | 1, _ =>
            apply disjoint_of_same_side
            have hTri : deltaTriangle (quadLink p0 p1 p2 p3) ⟨0, Nat.zero_lt_one⟩
                ⟨3, by change 3 < 4; decide⟩ p4 = ⟨p3, p0, p4⟩ := by
              unfold deltaTriangle
              rw [quad_edge3_eq p0 p1 p2 p3 Nat.zero_lt_one (by change 3 < 4; decide)]
            have hEdge : ((quadLink p0 p1 p2 p3).componentAt ⟨0, Nat.zero_lt_one⟩).edge
                ⟨1, by change 1 < 4; decide⟩ = ⟨p1, p2⟩ := rfl
            rw [hTri, hEdge]
            dsimp only
            rw [RationalGeometry.orient3_swap_bc p3 p4 p0 p1, orient3_cyc_eq p3 p4 p0 p2]
            rcases hOpp with ⟨hp, hn⟩ | ⟨hn, hp⟩
            · exact Or.inr ⟨rat_neg_neg hp, hn⟩
            · exact Or.inl ⟨rat_neg_pos hn, hp⟩
      disjointOtherComp := by
        intro ⟨c₂, hc₂⟩ hDiff
        match c₂, hc₂ with
        | 0, _ => exact False.elim (hDiff rfl)
      sepACSameComp := by
        intro ⟨j, hj⟩ hjNe hjNext
        match j, hj with
        | 0, _ => exact skewEdgeSeparatingPlane p3 p4 p0 p1 hG.w2Ne
        | 1, _ => exact skewEdgeSeparatingPlane p3 p4 p1 p2 (orient3_cyc2 hG.w0Ne)
        | 2, _ => exact False.elim (hjNext (Fin.ext rfl))
        | 3, _ => exact False.elim (hjNe rfl)
      sepCBSameComp := by
        intro ⟨j, hj⟩ hjNe hjNext
        match j, hj with
        | 0, _ => exact False.elim (hjNext (Fin.ext (by change (3 + 1) % 4 = 0; decide)))
        | 1, _ =>
            have hE : ((quadLink p0 p1 p2 p3).componentAt ⟨0, Nat.zero_lt_one⟩).edge
                ⟨3, by change 3 < 4; decide⟩ = ⟨p3, p0⟩ :=
              quad_edge3_eq p0 p1 p2 p3 Nat.zero_lt_one (by change 3 < 4; decide)
            rw [hE]
            exact skewEdgeSeparatingPlane p4 p0 p1 p2 hG.w3Ne
        | 2, _ =>
            have hE : ((quadLink p0 p1 p2 p3).componentAt ⟨0, Nat.zero_lt_one⟩).edge
                ⟨3, by change 3 < 4; decide⟩ = ⟨p3, p0⟩ :=
              quad_edge3_eq p0 p1 p2 p3 Nat.zero_lt_one (by change 3 < 4; decide)
            rw [hE]
            exact skewEdgeSeparatingPlane p4 p0 p2 p3 (orient3_cyc2 hG.w1Ne)
        | 3, _ => exact False.elim (hjNe rfl)
      sepACOtherComp := by
        intro ⟨c₂, hc₂⟩ hDiff
        match c₂, hc₂ with
        | 0, _ => exact False.elim (hDiff rfl)
      sepCBOtherComp := by
        intro ⟨c₂, hc₂⟩ hDiff
        match c₂, hc₂ with
        | 0, _ => exact False.elim (hDiff rfl) }

end

/-- **Purely rational 5-stick unknottedness theorem** (rational Fáry–Milnor corollary, zero `π`,
zero `arccos`, zero projections): every generic 5-stick rational polygon in `ℚ³` is embedded and
constructively `DeltaEquivalent` to a rational triangle in **at most 2 explicit `DeltaStep`s**. -/
theorem fiveStick_deltaEquivalent_triangle {p0 p1 p2 p3 p4 : Point3}
    (hG : FiveStickGeneric p0 p1 p2 p3 p4) :
    ∃ (a b c : Point3), Triangle3.Nondegenerate ⟨a, b, c⟩ ∧
      DeltaEquivalent (pentLink p0 p1 p2 p3 p4) (triangleLink a b c) ∧
      SpatialLink.Embedded (pentLink p0 p1 p2 p3 p4) := by
  have hSum := orient3_five_point_sum p0 p1 p2 p3 p4
  have hStep0 :
      ((0 < orient3 p0 p1 p2 p3 ∧ orient3 p4 p0 p1 p2 < 0) ∨
       (orient3 p0 p1 p2 p3 < 0 ∧ 0 < orient3 p4 p0 p1 p2)) →
      ∃ (a b c : Point3), Triangle3.Nondegenerate ⟨a, b, c⟩ ∧
        DeltaEquivalent (pentLink p0 p1 p2 p3 p4) (triangleLink a b c) ∧
        SpatialLink.Embedded (pentLink p0 p1 p2 p3 p4) := fun hOpp =>
    let s1 := quadInsert_deltaStep_0 hG hOpp
    let h4Tri := fourStick_deltaEquivalent_triangle (orient3_cyc3 hG.w1Ne)
    ⟨p0, p3, p4, triangle_nondeg_of_orient3_ne (orient3_acdb (orient3_cyc3 hG.w1Ne)),
     DeltaEquivalent.trans (DeltaEquivalent.symm (DeltaEquivalent.step s1)) h4Tri.1,
     ⟨deltaStep_preserves_embedded s1⟩⟩
  have hStep1 :
      ((0 < orient3 p1 p2 p3 p4 ∧ orient3 p0 p1 p2 p3 < 0) ∨
       (orient3 p1 p2 p3 p4 < 0 ∧ 0 < orient3 p0 p1 p2 p3)) →
      ∃ (a b c : Point3), Triangle3.Nondegenerate ⟨a, b, c⟩ ∧
        DeltaEquivalent (pentLink p0 p1 p2 p3 p4) (triangleLink a b c) ∧
        SpatialLink.Embedded (pentLink p0 p1 p2 p3 p4) := fun hOpp =>
    let s1 := quadInsert_deltaStep_1 hG hOpp
    let h4Tri := fourStick_deltaEquivalent_triangle (orient3_cyc2 hG.w2Ne)
    ⟨p0, p3, p4, triangle_nondeg_of_orient3_ne (orient3_acdb (orient3_cyc2 hG.w2Ne)),
     DeltaEquivalent.trans (DeltaEquivalent.symm (DeltaEquivalent.step s1)) h4Tri.1,
     ⟨deltaStep_preserves_embedded s1⟩⟩
  have hStep2 :
      ((0 < orient3 p2 p3 p4 p0 ∧ orient3 p1 p2 p3 p4 < 0) ∨
       (orient3 p2 p3 p4 p0 < 0 ∧ 0 < orient3 p1 p2 p3 p4)) →
      ∃ (a b c : Point3), Triangle3.Nondegenerate ⟨a, b, c⟩ ∧
        DeltaEquivalent (pentLink p0 p1 p2 p3 p4) (triangleLink a b c) ∧
        SpatialLink.Embedded (pentLink p0 p1 p2 p3 p4) := fun hOpp =>
    let s1 := quadInsert_deltaStep_2 hG hOpp
    let h4Tri := fourStick_deltaEquivalent_triangle (orient3_cyc1 hG.w3Ne)
    ⟨p0, p2, p4, triangle_nondeg_of_orient3_ne (orient3_acdb (orient3_cyc1 hG.w3Ne)),
     DeltaEquivalent.trans (DeltaEquivalent.symm (DeltaEquivalent.step s1)) h4Tri.1,
     ⟨deltaStep_preserves_embedded s1⟩⟩
  have hStep3 :
      ((0 < orient3 p3 p4 p0 p1 ∧ orient3 p2 p3 p4 p0 < 0) ∨
       (orient3 p3 p4 p0 p1 < 0 ∧ 0 < orient3 p2 p3 p4 p0)) →
      ∃ (a b c : Point3), Triangle3.Nondegenerate ⟨a, b, c⟩ ∧
        DeltaEquivalent (pentLink p0 p1 p2 p3 p4) (triangleLink a b c) ∧
        SpatialLink.Embedded (pentLink p0 p1 p2 p3 p4) := fun hOpp =>
    let s1 := quadInsert_deltaStep_3 hG hOpp
    let h4Tri := fourStick_deltaEquivalent_triangle hG.w4Ne
    ⟨p0, p2, p3, triangle_nondeg_of_orient3_ne (orient3_acdb hG.w4Ne),
     DeltaEquivalent.trans (DeltaEquivalent.symm (DeltaEquivalent.step s1)) h4Tri.1,
     ⟨deltaStep_preserves_embedded s1⟩⟩
  rcases rat_pos_or_neg_of_ne hG.w4Ne with h4 | h4
  · rcases rat_pos_or_neg_of_ne hG.w3Ne with h3 | h3
    · rcases rat_pos_or_neg_of_ne hG.w0Ne with h0 | h0
      · rcases rat_pos_or_neg_of_ne hG.w1Ne with h1 | h1
        · rcases rat_pos_or_neg_of_ne hG.w2Ne with h2 | h2
          · have hPos := rat_add_pos (rat_add_pos (rat_add_pos (rat_add_pos h0 h1) h2) h3) h4
            rw [hSum] at hPos; exact False.elim (hPos.2 (Order.Basic.le_refl (0 : Rational)))
          · exact hStep3 (Or.inr ⟨h2, h1⟩)
        · exact hStep2 (Or.inr ⟨h1, h0⟩)
      · exact hStep1 (Or.inr ⟨h0, h4⟩)
    · exact hStep0 (Or.inl ⟨h4, h3⟩)
  · rcases rat_pos_or_neg_of_ne hG.w3Ne with h3 | h3
    · exact hStep0 (Or.inr ⟨h4, h3⟩)
    · rcases rat_pos_or_neg_of_ne hG.w0Ne with h0 | h0
      · exact hStep1 (Or.inl ⟨h0, h4⟩)
      · rcases rat_pos_or_neg_of_ne hG.w1Ne with h1 | h1
        · exact hStep2 (Or.inl ⟨h1, h0⟩)
        · rcases rat_pos_or_neg_of_ne hG.w2Ne with h2 | h2
          · exact hStep3 (Or.inl ⟨h2, h1⟩)
          · have hPos := rat_add_pos (rat_add_pos (rat_add_pos (rat_add_pos (rat_neg_pos h0)
              (rat_neg_pos h1)) (rat_neg_pos h2)) (rat_neg_pos h3)) (rat_neg_pos h4)
            have hNegSum : -(orient3 p1 p2 p3 p4 + orient3 p2 p3 p4 p0 + orient3 p3 p4 p0 p1 +
                orient3 p4 p0 p1 p2 + orient3 p0 p1 p2 p3) =
              -orient3 p1 p2 p3 p4 + -orient3 p2 p3 p4 p0 + -orient3 p3 p4 p0 p1 +
                -orient3 p4 p0 p1 p2 + -orient3 p0 p1 p2 p3 := by ring1
            rw [← hNegSum, hSum] at hPos
            have hz : -(0 : Rational) = 0 := by ring1
            rw [hz] at hPos
            exact False.elim (hPos.2 (Order.Basic.le_refl (0 : Rational)))

/-! ## Certified 6-stick integer trefoil in `ℤ³` (stick number of `3_1` = 6) -/

/-- Minimal certified 6-stick integer right-handed trefoil `3_1` in `ℤ³`:
`(3,3,1) → (-2,-3,-1) → (1,-3,1) → (2,3,-1) → (-1,-2,0) → (3,0,-2)`.
Projects along `axisZ` to an exact 3-crossing alternating diagram isomorphic to `ofBraidClosure 3_1`. -/
@[expose] def sixStickTrefoilLoop : PolygonalLoop :=
  ⟨[Point3.ofInt 3 3 1,
    Point3.ofInt (-2) (-3) (-1),
    Point3.ofInt 1 (-3) 1,
    Point3.ofInt 2 3 (-1),
    Point3.ofInt (-1) (-2) 0,
    Point3.ofInt 3 0 (-2)], by decide⟩

/-- The certified 6-stick integer trefoil as a single-component `SpatialLink`. -/
@[expose] def sixStickTrefoilLink : SpatialLink :=
  ⟨[sixStickTrefoilLoop]⟩

private theorem six_edge_eq (k : Nat) (hc : 0 < sixStickTrefoilLink.componentCount)
    (hk : k < (sixStickTrefoilLink.componentAt ⟨0, hc⟩).edgeCount)
    (hk' : k < sixStickTrefoilLoop.edgeCount) :
    (sixStickTrefoilLink.componentAt ⟨0, hc⟩).edge ⟨k, hk⟩ = sixStickTrefoilLoop.edge ⟨k, hk'⟩ := rfl

/-- Constructive `EmbeddingCertificate` for `sixStickTrefoilLink` in `ℚ³` (all 9 non-adjacent
edge pairs separated by explicit integer planes with margin `≥ 2`). -/
def sixStickTrefoilEmbedded : SpatialLink.EmbeddingCertificate sixStickTrefoilLink where
  nondegenerate := by
    intro ⟨c, hc⟩ ⟨i, hi⟩
    match c, hc with
    | 0, hc0 =>
        match i, hi with
        | 0, _ => intro h; exact (by decide : Cast.fromInt 1 ≠ Cast.fromInt (-1)) (congrArg Point3.z h)
        | 1, _ => intro h; exact (by decide : Cast.fromInt (-1) ≠ Cast.fromInt 1) (congrArg Point3.z h)
        | 2, _ => intro h; exact (by decide : Cast.fromInt 1 ≠ Cast.fromInt (-1)) (congrArg Point3.z h)
        | 3, _ => intro h; exact (by decide : Cast.fromInt (-1) ≠ Cast.fromInt 0) (congrArg Point3.z h)
        | 4, _ => intro h; exact (by decide : Cast.fromInt 0 ≠ Cast.fromInt (-2)) (congrArg Point3.z h)
        | 5, h5 =>
            rw [six_edge_eq 5 hc0 h5 (by decide)]
            intro h
            have hE5 : sixStickTrefoilLoop.edge ⟨5, by decide⟩ =
                ⟨Point3.ofInt 3 0 (-2), Point3.ofInt 3 3 1⟩ :=
              Segment3.ext rfl (list_getElem_eq_idx_sn sixStickTrefoilLoop.vertices
                ((5 + 1) % 6) 0 (by decide) _ (by decide))
            rw [hE5] at h
            exact (by decide : Cast.fromInt (-2) ≠ Cast.fromInt 1) (congrArg Point3.z h)
  sameComponentSeparated := by
    intro ⟨c, hc⟩ ⟨i, hi⟩ ⟨j, hj⟩ hNonAdj
    let mkSep : ∀ (a b : Fin sixStickTrefoilLoop.edgeCount) (nx ny nz cut margin : Int),
        0 < Cast.fromInt margin →
        Point3.dot (Point3.ofInt nx ny nz) (sixStickTrefoilLoop.edge a).start ≤ Cast.fromInt cut →
        Point3.dot (Point3.ofInt nx ny nz) (sixStickTrefoilLoop.edge a).finish ≤ Cast.fromInt cut →
        Cast.fromInt cut + Cast.fromInt margin ≤
          Point3.dot (Point3.ofInt nx ny nz) (sixStickTrefoilLoop.edge b).start →
        Cast.fromInt cut + Cast.fromInt margin ≤
          Point3.dot (Point3.ofInt nx ny nz) (sixStickTrefoilLoop.edge b).finish →
        PlaneSeparation (sixStickTrefoilLoop.edge a) (sixStickTrefoilLoop.edge b) :=
      fun _ _ nx ny nz cut margin hp h1 h2 h3 h4 =>
        ⟨Point3.ofInt nx ny nz, Cast.fromInt cut, Cast.fromInt margin, hp, h1, h2, h3, h4⟩
    match c, hc with
    | 0, hc0 =>
        match i, hi, j, hj with
        | 0, _, 0, _ => exact False.elim (hNonAdj (Or.inl rfl))
        | 0, _, 1, _ => exact False.elim (hNonAdj (Or.inr (Or.inl (Fin.ext rfl))))
        | 0, _, 5, _ => exact False.elim (hNonAdj (Or.inr (Or.inr (Fin.ext (by change (5 + 1) % 6 = 0; decide)))))
        | 1, _, 0, _ => exact False.elim (hNonAdj (Or.inr (Or.inr (Fin.ext rfl))))
        | 1, _, 1, _ => exact False.elim (hNonAdj (Or.inl rfl))
        | 1, _, 2, _ => exact False.elim (hNonAdj (Or.inr (Or.inl (Fin.ext rfl))))
        | 2, _, 1, _ => exact False.elim (hNonAdj (Or.inr (Or.inr (Fin.ext rfl))))
        | 2, _, 2, _ => exact False.elim (hNonAdj (Or.inl rfl))
        | 2, _, 3, _ => exact False.elim (hNonAdj (Or.inr (Or.inl (Fin.ext rfl))))
        | 3, _, 2, _ => exact False.elim (hNonAdj (Or.inr (Or.inr (Fin.ext rfl))))
        | 3, _, 3, _ => exact False.elim (hNonAdj (Or.inl rfl))
        | 3, _, 4, _ => exact False.elim (hNonAdj (Or.inr (Or.inl (Fin.ext rfl))))
        | 4, _, 3, _ => exact False.elim (hNonAdj (Or.inr (Or.inr (Fin.ext rfl))))
        | 4, _, 4, _ => exact False.elim (hNonAdj (Or.inl rfl))
        | 4, _, 5, _ => exact False.elim (hNonAdj (Or.inr (Or.inl (Fin.ext rfl))))
        | 5, _, 4, _ => exact False.elim (hNonAdj (Or.inr (Or.inr (Fin.ext rfl))))
        | 5, _, 5, _ => exact False.elim (hNonAdj (Or.inl rfl))
        | 5, _, 0, _ => exact False.elim (hNonAdj (Or.inr (Or.inl (Fin.ext (by change (5 + 1) % 6 = 0; decide)))))
        -- 9 non-adjacent pairs (and their symmetric opposites)
        | 0, h0, 2, h2 =>
            rw [six_edge_eq 0 hc0 h0 (by decide), six_edge_eq 2 hc0 h2 (by decide)]
            exact mkSep ⟨0, by decide⟩ ⟨2, by decide⟩ 24 (-12) (-24) 12 24
              (by decide) (by decide) (by decide) (by decide) (by decide)
        | 2, h2, 0, h0 =>
            rw [six_edge_eq 2 hc0 h2 (by decide), six_edge_eq 0 hc0 h0 (by decide)]
            exact (mkSep ⟨0, by decide⟩ ⟨2, by decide⟩ 24 (-12) (-24) 12 24
              (by decide) (by decide) (by decide) (by decide) (by decide)).symm
        | 0, h0, 3, h3 =>
            rw [six_edge_eq 0 hc0 h0 (by decide), six_edge_eq 3 hc0 h3 (by decide)]
            exact mkSep ⟨0, by decide⟩ ⟨3, by decide⟩ (-16) 11 7 (-8) 2
              (by decide) (by decide) (by decide) (by decide) (by decide)
        | 3, h3, 0, h0 =>
            rw [six_edge_eq 3 hc0 h3 (by decide), six_edge_eq 0 hc0 h0 (by decide)]
            exact (mkSep ⟨0, by decide⟩ ⟨3, by decide⟩ (-16) 11 7 (-8) 2
              (by decide) (by decide) (by decide) (by decide) (by decide)).symm
        | 0, h0, 4, h4 =>
            rw [six_edge_eq 0 hc0 h0 (by decide), six_edge_eq 4 hc0 h4 (by decide)]
            exact mkSep ⟨0, by decide⟩ ⟨4, by decide⟩ 16 (-18) 14 8 12
              (by decide) (by decide) (by decide) (by decide) (by decide)
        | 4, h4, 0, h0 =>
            rw [six_edge_eq 4 hc0 h4 (by decide), six_edge_eq 0 hc0 h0 (by decide)]
            exact (mkSep ⟨0, by decide⟩ ⟨4, by decide⟩ 16 (-18) 14 8 12
              (by decide) (by decide) (by decide) (by decide) (by decide)).symm
        | 1, h1, 3, h3 =>
            rw [six_edge_eq 1 hc0 h1 (by decide), six_edge_eq 3 hc0 h3 (by decide)]
            exact mkSep ⟨1, by decide⟩ ⟨3, by decide⟩ (-10) 9 15 (-22) 14
              (by decide) (by decide) (by decide) (by decide) (by decide)
        | 3, h3, 1, h1 =>
            rw [six_edge_eq 3 hc0 h3 (by decide), six_edge_eq 1 hc0 h1 (by decide)]
            exact (mkSep ⟨1, by decide⟩ ⟨3, by decide⟩ (-10) 9 15 (-22) 14
              (by decide) (by decide) (by decide) (by decide) (by decide)).symm
        | 1, h1, 4, h4 =>
            rw [six_edge_eq 1 hc0 h1 (by decide), six_edge_eq 4 hc0 h4 (by decide)]
            exact mkSep ⟨1, by decide⟩ ⟨4, by decide⟩ (-4) 14 6 (-40) 16
              (by decide) (by decide) (by decide) (by decide) (by decide)
        | 4, h4, 1, h1 =>
            rw [six_edge_eq 4 hc0 h4 (by decide), six_edge_eq 1 hc0 h1 (by decide)]
            exact (mkSep ⟨1, by decide⟩ ⟨4, by decide⟩ (-4) 14 6 (-40) 16
              (by decide) (by decide) (by decide) (by decide) (by decide)).symm
        | 1, h1, 5, h5 =>
            rw [six_edge_eq 1 hc0 h1 (by decide), six_edge_eq 5 hc0 h5 (by decide)]
            exact mkSep ⟨1, by decide⟩ ⟨5, by decide⟩ 6 9 (-9) (-30) 66
              (by decide) (by decide) (by decide) (by decide) (by decide)
        | 5, h5, 1, h1 =>
            rw [six_edge_eq 5 hc0 h5 (by decide), six_edge_eq 1 hc0 h1 (by decide)]
            exact (mkSep ⟨1, by decide⟩ ⟨5, by decide⟩ 6 9 (-9) (-30) 66
              (by decide) (by decide) (by decide) (by decide) (by decide)).symm
        | 2, h2, 4, h4 =>
            rw [six_edge_eq 2 hc0 h2 (by decide), six_edge_eq 4 hc0 h4 (by decide)]
            exact mkSep ⟨2, by decide⟩ ⟨4, by decide⟩ (-8) (-6) (-22) (-12) 32
              (by decide) (by decide) (by decide) (by decide) (by decide)
        | 4, h4, 2, h2 =>
            rw [six_edge_eq 4 hc0 h4 (by decide), six_edge_eq 2 hc0 h2 (by decide)]
            exact (mkSep ⟨2, by decide⟩ ⟨4, by decide⟩ (-8) (-6) (-22) (-12) 32
              (by decide) (by decide) (by decide) (by decide) (by decide)).symm
        | 2, h2, 5, h5 =>
            rw [six_edge_eq 2 hc0 h2 (by decide), six_edge_eq 5 hc0 h5 (by decide)]
            exact mkSep ⟨2, by decide⟩ ⟨5, by decide⟩ 24 (-3) 3 36 30
              (by decide) (by decide) (by decide) (by decide) (by decide)
        | 5, h5, 2, h2 =>
            rw [six_edge_eq 5 hc0 h5 (by decide), six_edge_eq 2 hc0 h2 (by decide)]
            exact (mkSep ⟨2, by decide⟩ ⟨5, by decide⟩ 24 (-3) 3 36 30
              (by decide) (by decide) (by decide) (by decide) (by decide)).symm
        | 3, h3, 5, h5 =>
            rw [six_edge_eq 3 hc0 h3 (by decide), six_edge_eq 5 hc0 h5 (by decide)]
            exact mkSep ⟨3, by decide⟩ ⟨5, by decide⟩ 18 (-9) 9 0 36
              (by decide) (by decide) (by decide) (by decide) (by decide)
        | 5, h5, 3, h3 =>
            rw [six_edge_eq 5 hc0 h5 (by decide), six_edge_eq 3 hc0 h3 (by decide)]
            exact (mkSep ⟨3, by decide⟩ ⟨5, by decide⟩ 18 (-9) 9 0 36
              (by decide) (by decide) (by decide) (by decide) (by decide)).symm
  distinctComponentsSeparated := by
    intro ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ hDiff
    match c₁, hc₁, c₂, hc₂ with
    | 0, _, 0, _ => exact False.elim (hDiff rfl)

/-- Standard 2-strand braid closure of the right-handed trefoil `3_1`. -/
@[expose] def trefoilClosure : Closure :=
  ⟨2, [⟨0, CrossingSign.positive⟩, ⟨0, CrossingSign.positive⟩, ⟨0, CrossingSign.positive⟩]⟩

/-- The 6-stick integer trefoil projects regularly along `axisZ` to a minimal 3-crossing diagram
whose Jones polynomial equals that of the trefoil `3_1` (and differs from the unknot `1`),
certifying that the rational stick number of the trefoil is `6`. -/
theorem sixStickTrefoil_certified :
    isRegularProjection sixStickTrefoilLink axisZ = true ∧
    (projectToDiagram sixStickTrefoilLink axisZ).crossings = 3 ∧
    jones (projectToDiagram sixStickTrefoilLink axisZ) = jones (ofBraidClosure trefoilClosure) ∧
    jones (projectToDiagram sixStickTrefoilLink axisZ) ≠ 1 := by
  decide +kernel

/-- Complete stick-number upper-bound certificate for the trefoil `3_1`: combines constructive
3D embeddedness, exact 6-stick count, regular minimal 3-crossing `axisZ` projection, and exact
Jones polynomial witness `V(L) = V(3_1) ≠ 1`. -/
theorem sixStickTrefoil_stickNumber_certified :
    SpatialLink.Embedded sixStickTrefoilLink ∧
    sixStickTrefoilLoop.edgeCount = 6 ∧
    isRegularProjection sixStickTrefoilLink axisZ = true ∧
    (projectToDiagram sixStickTrefoilLink axisZ).crossings = 3 ∧
    jones (projectToDiagram sixStickTrefoilLink axisZ) = jones (ofBraidClosure trefoilClosure) ∧
    jones (projectToDiagram sixStickTrefoilLink axisZ) ≠ 1 :=
  ⟨⟨sixStickTrefoilEmbedded⟩, rfl, sixStickTrefoil_certified⟩

/-! ## Rational unimodal height count and spread-turning functional -/

/-- Count strict local maxima of the rational height `i ↦ dir · P_i` around `loop`. -/
@[expose] def countLocalMaxima (loop : PolygonalLoop) (dir : Point3) : Nat :=
  let n := loop.edgeCount
  let rec go : (k : Nat) → k ≤ n → Nat
    | 0, _ => 0
    | k + 1, hk =>
        let prevIdx : Fin n := ⟨(k + n - 1) % n, Nat.mod_lt _ (Nat.lt_of_lt_of_le (by decide) loop.lengthGeThree)⟩
        let currIdx : Fin n := ⟨k, hk⟩
        let nextIdx : Fin n := ⟨(k + 1) % n, Nat.mod_lt _ (Nat.lt_of_lt_of_le (by decide) loop.lengthGeThree)⟩
        let hp := Point3.dot dir (loop.vertexAt prevIdx)
        let hc := Point3.dot dir (loop.vertexAt currIdx)
        let hn := Point3.dot dir (loop.vertexAt nextIdx)
        go k (Nat.le_of_succ_le hk) + (if hp < hc ∧ hn < hc then 1 else 0)
  go n (Nat.le_refl n)

/-- Exact `SO(3, ℚ)` rotation invariance of `countLocalMaxima`. -/
theorem countLocalMaxima_rotation (R : Basic.Rotation Rational)
    (loop : PolygonalLoop) (dir : Point3) :
    countLocalMaxima (applyRotationLoop R loop) (applyRotation R dir) =
      countLocalMaxima loop dir := by
  unfold countLocalMaxima
  have hLen : (applyRotationLoop R loop).edgeCount = loop.edgeCount := by
    unfold applyRotationLoop PolygonalLoop.edgeCount
    have hM : ∀ {α β : Type} (f : α → β) (xs : List α), (xs.map f).length = xs.length := by
      intro α β f xs; induction xs with | nil => rfl | cons _ tl ih => exact congrArg Nat.succ ih
    exact hM _ _
  have hVert : ∀ (a b : Nat) (hab : a = b)
      (ha : a < (applyRotationLoop R loop).edgeCount) (hb : b < loop.edgeCount),
      (applyRotationLoop R loop).vertexAt ⟨a, ha⟩ = applyRotation R (loop.vertexAt ⟨b, hb⟩) := by
    intro a b hab ha hb; subst hab
    have hGet : ∀ (xs : List Point3) (p : Nat)
        (hp : p < (xs.map (applyRotation R)).length) (hq : p < xs.length),
        (xs.map (applyRotation R))[p]'hp = applyRotation R (xs[p]'hq) := by
      intro xs p hp hq
      induction xs generalizing p with
      | nil => exact False.elim (Nat.not_lt_zero _ hq)
      | cons _ tl ih =>
          cases p with
          | zero => rfl
          | succ p' => exact ih p' (Nat.lt_of_succ_lt_succ hp) (Nat.lt_of_succ_lt_succ hq)
    exact hGet loop.vertices a ha hb
  have hGo : ∀ (k : Nat) (hk1 : k ≤ (applyRotationLoop R loop).edgeCount) (hk2 : k ≤ loop.edgeCount),
      countLocalMaxima.go (applyRotationLoop R loop) (applyRotation R dir) k hk1 =
        countLocalMaxima.go loop dir k hk2 := by
    intro k
    induction k with
    | zero => intro _ _; rfl
    | succ k' ih =>
        intro hk1 hk2
        change countLocalMaxima.go (applyRotationLoop R loop) (applyRotation R dir) k' _ + _ =
          countLocalMaxima.go loop dir k' _ + _
        rw [ih (Nat.le_of_succ_le hk1) (Nat.le_of_succ_le hk2)]
        have hPrevMod : (k' + (applyRotationLoop R loop).edgeCount - 1) % (applyRotationLoop R loop).edgeCount =
            (k' + loop.edgeCount - 1) % loop.edgeCount :=
          congrArg (fun m => (k' + m - 1) % m) hLen
        have hNextMod : (k' + 1) % (applyRotationLoop R loop).edgeCount = (k' + 1) % loop.edgeCount :=
          congrArg (fun m => (k' + 1) % m) hLen
        rw [hVert _ _ hPrevMod _ _, hVert k' k' rfl hk1 hk2, hVert _ _ hNextMod _ _,
            applyRotation_dot, applyRotation_dot, applyRotation_dot]
  have hGoEq : ∀ {m k : Nat} (h : m = k) (hm : m ≤ loop.edgeCount) (hk : k ≤ loop.edgeCount),
      countLocalMaxima.go loop dir m hm = countLocalMaxima.go loop dir k hk := by
    intro m k h; subst h; intro _ _; rfl
  exact (hGo (applyRotationLoop R loop).edgeCount (Nat.le_refl _) (hLen ▸ Nat.le_refl _)).trans
    (hGoEq hLen (hLen ▸ Nat.le_refl _) (Nat.le_refl _))

private theorem rat_lt_asymm_sn {a b : Rational} (h1 : a < b) (h2 : b < a) : False :=
  h1.2 h2.1

/-- Strict local maxima cannot occur at two cyclically adjacent vertices, so every polygonal loop
has at most `⌊edgeCount / 2⌋` strict local maxima along any rational direction `dir`. -/
theorem countLocalMaxima_le_half (loop : PolygonalLoop) (dir : Point3) :
    2 * countLocalMaxima loop dir ≤ loop.edgeCount := by
  let n := loop.edgeCount
  have hn3 : 3 ≤ n := loop.lengthGeThree
  have hnPos : 0 < n := by omega0
  let hVal : Fin n → Rational := fun i => Point3.dot dir (loop.vertexAt i)
  let isMax : (k : Nat) → k < n → Prop := fun k hk =>
    hVal ⟨(k + n - 1) % n, Nat.mod_lt _ hnPos⟩ < hVal ⟨k, hk⟩ ∧
    hVal ⟨(k + 1) % n, Nat.mod_lt _ hnPos⟩ < hVal ⟨k, hk⟩
  have hModEq : ∀ (a b : Nat) (hab : a = b) (ha : a < n) (hb : b < n),
      hVal ⟨a, ha⟩ = hVal ⟨b, hb⟩ := by
    intro a b hab ha hb; subst hab; rfl
  have hNotAdjMax : ∀ (k : Nat) (hk : k + 1 < n),
      isMax k (by omega0) → ¬ isMax (k + 1) hk := by
    intro k hk h1 h2
    have hNext1 : (k + 1) % n = k + 1 := Remainder.mod_eq_of_lt hk
    have hPrev2 : (k + 1 + n - 1) % n = k := by
      have hEq : k + 1 + n - 1 = k + n := by omega0
      rw [hEq, Nat.add_comm k n]
      have h := Remainder.mul_add_mod n 1 k
      rw [Nat.mul_one] at h
      rw [h, Remainder.mod_eq_of_lt (by omega0)]
    have hLt1 : hVal ⟨k + 1, hk⟩ < hVal ⟨k, by omega0⟩ :=
      (hModEq _ _ hNext1 _ hk) ▸ h1.2
    have hLt2 : hVal ⟨k, by omega0⟩ < hVal ⟨k + 1, hk⟩ :=
      (hModEq _ _ hPrev2 _ (by omega0)) ▸ h2.1
    exact rat_lt_asymm_sn hLt1 hLt2
  have hNotWrapMax : isMax (n - 1) (by omega0) → ¬ isMax 0 hnPos := by
    intro hLast h0
    have hNextL : (n - 1 + 1) % n = 0 := by
      have hEq : n - 1 + 1 = n := by omega0
      rw [hEq]
      have h := Remainder.mul_add_mod n 1 0
      rw [Nat.mul_one, Nat.add_zero] at h
      rw [h, Remainder.mod_eq_of_lt hnPos]
    have hPrev0 : (0 + n - 1) % n = n - 1 := by
      have hEq : 0 + n - 1 = n - 1 := by omega0
      rw [hEq]; exact Remainder.mod_eq_of_lt (by omega0)
    have hLt1 : hVal ⟨0, hnPos⟩ < hVal ⟨n - 1, by omega0⟩ :=
      (hModEq _ _ hNextL _ hnPos) ▸ hLast.2
    have hLt2 : hVal ⟨n - 1, by omega0⟩ < hVal ⟨0, hnPos⟩ :=
      (hModEq _ _ hPrev0 _ (by omega0)) ▸ h0.1
    exact rat_lt_asymm_sn hLt1 hLt2
  have hIsMaxEq : ∀ (a b : Nat) (hab : a = b) (ha : a < n) (hb : b < n),
      isMax a ha = isMax b hb := by
    intro a b hab; subst hab; intro _ _; rfl
  have hGoStep : ∀ (k : Nat) (hk : k + 1 ≤ n),
      countLocalMaxima.go loop dir (k + 1) hk =
        countLocalMaxima.go loop dir k (Nat.le_of_succ_le hk) +
          if isMax k hk then 1 else 0 := fun _ _ => rfl
  by_cases h0 : isMax 0 hnPos
  · have hNotLast : ¬ isMax (n - 1) (by omega0) := fun hL => hNotWrapMax hL h0
    have hInv : ∀ (k : Nat) (hk : k ≤ n),
        2 * countLocalMaxima.go loop dir k hk ≤
          k + if hPos : 0 < k then (if isMax (k - 1) (by omega0) then 1 else 0) else 0 := by
      intro k
      induction k with
      | zero => intro _; change 0 ≤ 0; exact Nat.le_refl 0
      | succ k' ih =>
          intro hk
          rw [hGoStep k' hk]
          have hPrev := ih (Nat.le_of_succ_le hk)
          have hSuccPos : 0 < k' + 1 := Nat.zero_lt_succ k'
          rw [dite_eq_left hSuccPos]
          have hMaxEq : (if isMax (k' + 1 - 1) (by omega0) then (1 : Nat) else 0) =
              if isMax k' hk then 1 else 0 := by
            have hEq := hIsMaxEq (k' + 1 - 1) k' (Nat.succ_sub_one k') (by omega0) hk
            by_cases hM : isMax k' hk
            · rw [ite_eq_left hM, ite_eq_left (hEq.symm ▸ hM)]
            · rw [ite_eq_right hM, ite_eq_right (hEq.symm ▸ hM)]
          rw [hMaxEq]
          by_cases hM : isMax k' hk
          · rw [ite_eq_left hM]
            cases k' with
            | zero =>
                change 2 * (0 + 1) ≤ 1 + 1; decide
            | succ k'' =>
                have hkPos : 0 < k'' + 1 := Nat.zero_lt_succ k''
                rw [dite_eq_left hkPos] at hPrev
                have hPrevNot : ¬ isMax k'' (by omega0) := fun hPrevM => hNotAdjMax k'' hk hPrevM hM
                have hEqP := hIsMaxEq (k'' + 1 - 1) k'' (Nat.succ_sub_one k'') (by omega0) (by omega0)
                have hPrevZero : (if isMax (k'' + 1 - 1) (by omega0) then (1 : Nat) else 0) = 0 :=
                  ite_eq_right (hEqP.symm ▸ hPrevNot)
                rw [hPrevZero] at hPrev
                omega0
          · rw [ite_eq_right hM]
            cases k' with
            | zero => change 2 * (0 + 0) ≤ 1 + 0; decide
            | succ k'' =>
                have hkPos : 0 < k'' + 1 := Nat.zero_lt_succ k''
                rw [dite_eq_left hkPos] at hPrev
                by_cases hPM : isMax (k'' + 1 - 1) (by omega0)
                · rw [ite_eq_left hPM] at hPrev; omega0
                · rw [ite_eq_right hPM] at hPrev; omega0
    have hFinal := hInv n (Nat.le_refl n)
    rw [dite_eq_left hnPos, ite_eq_right hNotLast] at hFinal
    change 2 * countLocalMaxima.go loop dir n (Nat.le_refl n) ≤ n
    omega0
  · have hInv : ∀ (k : Nat) (hk : k ≤ n), 1 ≤ k →
        2 * countLocalMaxima.go loop dir k hk ≤
          (k - 1) + if isMax (k - 1) (by omega0) then 1 else 0 := by
      intro k
      induction k with
      | zero => intro _ h1; exact False.elim (by omega0)
      | succ k' ih =>
          intro hk _
          rw [hGoStep k' hk]
          cases k' with
          | zero =>
              have hZero : countLocalMaxima.go loop dir 0 (Nat.zero_le n) = 0 := rfl
              rw [hZero, ite_eq_right h0]
          | succ k'' =>
              have hPrev := ih (Nat.le_of_succ_le hk) (Nat.succ_pos k'')
              have hEqP := hIsMaxEq (k'' + 1 - 1) k'' (Nat.succ_sub_one k'') (by omega0) (by omega0)
              have hEqC := hIsMaxEq (k'' + 1 + 1 - 1) (k'' + 1) (Nat.succ_sub_one (k'' + 1)) (by omega0) hk
              by_cases hM : isMax (k'' + 1) hk
              · rw [ite_eq_left hM, ite_eq_left (hEqC.symm ▸ hM)]
                have hPrevNot : ¬ isMax k'' (by omega0) := fun hPM => hNotAdjMax k'' hk hPM hM
                rw [ite_eq_right (hEqP.symm ▸ hPrevNot)] at hPrev
                omega0
              · rw [ite_eq_right hM, ite_eq_right (hEqC.symm ▸ hM)]
                by_cases hPM : isMax (k'' + 1 - 1) (by omega0)
                · rw [ite_eq_left hPM] at hPrev; omega0
                · rw [ite_eq_right hPM] at hPrev; omega0
    have hFinal := hInv n (Nat.le_refl n) (by omega0)
    change 2 * countLocalMaxima.go loop dir n (Nat.le_refl n) ≤ n
    by_cases hLast : isMax (n - 1) (by omega0)
    · rw [ite_eq_left hLast] at hFinal; omega0
    · rw [ite_eq_right hLast] at hFinal; omega0

/-- **Rational spread-turning functional**: sum of the exact Wildberger 3D spreads
`spread3(e_i, e_{i+1})` between consecutive directed edges around `loop` (purely rational
analog of total turning curvature, zero `arccos`, zero `π`). -/
@[expose] def totalSpreadTurning (loop : PolygonalLoop) : Rational :=
  let n := loop.edgeCount
  let rec go : (k : Nat) → k ≤ n → Rational
    | 0, _ => 0
    | k + 1, hk =>
        let e1 := loop.edge ⟨k, hk⟩
        let e2 := loop.edge (loop.nextIndex ⟨k, hk⟩)
        let u := Point3.sub e1.finish e1.start
        let v := Point3.sub e2.finish e2.start
        go k (Nat.le_of_succ_le hk) + spread3 u v
  go n (Nat.le_refl n)

/-- Exact `SO(3, ℚ)` rotation invariance of `totalSpreadTurning`. -/
theorem totalSpreadTurning_rotation (R : Basic.Rotation Rational) (loop : PolygonalLoop) :
    totalSpreadTurning (applyRotationLoop R loop) = totalSpreadTurning loop := by
  unfold totalSpreadTurning
  have hLen : (applyRotationLoop R loop).edgeCount = loop.edgeCount := by
    unfold applyRotationLoop PolygonalLoop.edgeCount
    have hM : ∀ {α β : Type} (f : α → β) (xs : List α), (xs.map f).length = xs.length := by
      intro α β f xs; induction xs with | nil => rfl | cons _ tl ih => exact congrArg Nat.succ ih
    exact hM _ _
  have hEdge : ∀ (a b : Nat) (hab : a = b)
      (ha : a < (applyRotationLoop R loop).edgeCount) (hb : b < loop.edgeCount),
      (applyRotationLoop R loop).edge ⟨a, ha⟩ = applyRotationSegment R (loop.edge ⟨b, hb⟩) := by
    intro a b hab ha hb; subst hab
    have hGet : ∀ (xs : List Point3) (p q : Nat) (hpq : p = q)
        (hp : p < (xs.map (applyRotation R)).length) (hq : q < xs.length),
        (xs.map (applyRotation R))[p]'hp = applyRotation R (xs[q]'hq) := by
      intro xs p q hpq hp hq; subst hpq
      induction xs generalizing p with
      | nil => exact False.elim (Nat.not_lt_zero _ hq)
      | cons _ tl ih =>
          cases p with
          | zero => rfl
          | succ p' => exact ih p' (Nat.lt_of_succ_lt_succ hp) (Nat.lt_of_succ_lt_succ hq)
    apply Segment3.ext
    · exact hGet loop.vertices a a rfl ha hb
    · exact hGet loop.vertices _ _ (congrArg (fun m => (a + 1) % m) hLen) _ _
  have hGo : ∀ (k : Nat) (hk1 : k ≤ (applyRotationLoop R loop).edgeCount) (hk2 : k ≤ loop.edgeCount),
      totalSpreadTurning.go (applyRotationLoop R loop) k hk1 = totalSpreadTurning.go loop k hk2 := by
    intro k
    induction k with
    | zero => intro _ _; rfl
    | succ k' ih =>
        intro hk1 hk2
        change totalSpreadTurning.go (applyRotationLoop R loop) k' _ + _ =
          totalSpreadTurning.go loop k' _ + _
        rw [ih (Nat.le_of_succ_le hk1) (Nat.le_of_succ_le hk2)]
        have hE1 := hEdge k' k' rfl hk1 hk2
        have hNextMod : (k' + 1) % (applyRotationLoop R loop).edgeCount = (k' + 1) % loop.edgeCount :=
          congrArg (fun m => (k' + 1) % m) hLen
        have hE2 := hEdge ((k' + 1) % (applyRotationLoop R loop).edgeCount)
          ((k' + 1) % loop.edgeCount) hNextMod
          (Nat.mod_lt _ (Nat.lt_of_lt_of_le (by decide) (applyRotationLoop R loop).lengthGeThree))
          (Nat.mod_lt _ (Nat.lt_of_lt_of_le (by decide) loop.lengthGeThree))
        change _ + spread3
            (Point3.sub ((applyRotationLoop R loop).edge ⟨k', hk1⟩).finish
              ((applyRotationLoop R loop).edge ⟨k', hk1⟩).start)
            (Point3.sub ((applyRotationLoop R loop).edge ⟨(k' + 1) % (applyRotationLoop R loop).edgeCount, _⟩).finish
              ((applyRotationLoop R loop).edge ⟨(k' + 1) % (applyRotationLoop R loop).edgeCount, _⟩).start) =
          _ + spread3
            (Point3.sub (loop.edge ⟨k', hk2⟩).finish (loop.edge ⟨k', hk2⟩).start)
            (Point3.sub (loop.edge ⟨(k' + 1) % loop.edgeCount, _⟩).finish
              (loop.edge ⟨(k' + 1) % loop.edgeCount, _⟩).start)
        rw [hE1, hE2]
        unfold applyRotationSegment
        dsimp only
        rw [← applyRotation_sub, ← applyRotation_sub, applyRotation_spread3]
  have hGoEq : ∀ {m k : Nat} (h : m = k) (hm : m ≤ loop.edgeCount) (hk : k ≤ loop.edgeCount),
      totalSpreadTurning.go loop m hm = totalSpreadTurning.go loop k hk := by
    intro m k h; subst h; intro _ _; rfl
  exact (hGo (applyRotationLoop R loop).edgeCount (Nat.le_refl _) (hLen ▸ Nat.le_refl _)).trans
    (hGoEq hLen (hLen ▸ Nat.le_refl _) (Nat.le_refl _))

/-- The rational spread-turning functional is non-negative on every polygonal loop. -/
theorem totalSpreadTurning_nonneg (loop : PolygonalLoop) :
    0 ≤ totalSpreadTurning loop := by
  unfold totalSpreadTurning
  have hGo : ∀ (k : Nat) (hk : k ≤ loop.edgeCount), 0 ≤ totalSpreadTurning.go loop k hk := by
    intro k
    induction k with
    | zero => intro _; exact Order.Basic.le_refl (0 : Rational)
    | succ k' ih =>
        intro hk
        change 0 ≤ totalSpreadTurning.go loop k' (Nat.le_of_succ_le hk) + spread3 _ _
        have h1 := ih (Nat.le_of_succ_le hk)
        have h2 := spread3_nonneg
          (Point3.sub (loop.edge ⟨k', hk⟩).finish (loop.edge ⟨k', hk⟩).start)
          (Point3.sub (loop.edge (loop.nextIndex ⟨k', hk⟩)).finish
            (loop.edge (loop.nextIndex ⟨k', hk⟩)).start)
        have h3 := Order.Arithmetic.add_le_add_right_direct h1
          (spread3 (Point3.sub (loop.edge ⟨k', hk⟩).finish (loop.edge ⟨k', hk⟩).start)
            (Point3.sub (loop.edge (loop.nextIndex ⟨k', hk⟩)).finish
              (loop.edge (loop.nextIndex ⟨k', hk⟩)).start))
        have hL : (0 : Rational) + spread3
            (Point3.sub (loop.edge ⟨k', hk⟩).finish (loop.edge ⟨k', hk⟩).start)
            (Point3.sub (loop.edge (loop.nextIndex ⟨k', hk⟩)).finish
              (loop.edge (loop.nextIndex ⟨k', hk⟩)).start) =
          spread3 (Point3.sub (loop.edge ⟨k', hk⟩).finish (loop.edge ⟨k', hk⟩).start)
            (Point3.sub (loop.edge (loop.nextIndex ⟨k', hk⟩)).finish
              (loop.edge (loop.nextIndex ⟨k', hk⟩)).start) := by ring1
        rw [hL] at h3
        exact Order.Basic.le_trans _ _ _ h2 h3
  exact hGo loop.edgeCount (Nat.le_refl _)

/-! ## Universal rational vertex-jiggle and `EmbeddingCertificate`-only `≤ 5`-stick unknottedness -/

private def ratAbsSn (a : Rational) : Rational :=
  if 0 ≤ a then a else -a

private def ratMinSn (a b : Rational) : Rational :=
  if a ≤ b then a else b

private def ratMaxSn (a b : Rational) : Rational :=
  if a ≤ b then b else a

private theorem ratAbsSn_pos_of_ne {a : Rational} (h : a ≠ 0) : 0 < ratAbsSn a := by
  unfold ratAbsSn
  rcases rat_pos_or_neg_of_ne h with hp | hn
  · rw [ite_eq_left hp.1]; exact hp
  · rw [ite_eq_right (fun hle => hn.2 hle)]; exact rat_neg_pos hn

private theorem rat_le_ratAbsSn (a : Rational) : a ≤ ratAbsSn a := by
  unfold ratAbsSn
  rcases rat_trichotomy a with hNeg | hZ | hPos
  · rw [ite_eq_right (fun h => hNeg.2 h)]
    exact Order.Basic.le_trans _ _ _ hNeg.1 (rat_neg_pos hNeg).1
  · subst hZ; rw [ite_eq_left (Order.Basic.le_refl _)]
  · rw [ite_eq_left hPos.1]

private theorem rat_neg_le_ratAbsSn (a : Rational) : -a ≤ ratAbsSn a := by
  unfold ratAbsSn
  rcases rat_trichotomy a with hNeg | hZ | hPos
  · rw [ite_eq_right (fun h => hNeg.2 h)]
  · subst hZ; rw [ite_eq_left (Order.Basic.le_refl _)]
    have h0 : -(0 : Rational) = 0 := by ring1
    rw [h0]
  · rw [ite_eq_left hPos.1]
    exact Order.Basic.le_trans _ _ _ (rat_neg_neg hPos).1 hPos.1

private theorem ratMinSn_le_left (a b : Rational) : ratMinSn a b ≤ a := by
  unfold ratMinSn
  rcases Order.Basic.le_total a b with h | h
  · rw [ite_eq_left h]
  · by_cases h' : a ≤ b
    · rw [ite_eq_left h']
    · rw [ite_eq_right h']; exact h

private theorem ratMinSn_le_right (a b : Rational) : ratMinSn a b ≤ b := by
  unfold ratMinSn
  by_cases h : a ≤ b
  · rw [ite_eq_left h]; exact h
  · rw [ite_eq_right h]

private theorem ratMinSn_pos {a b : Rational} (ha : 0 < a) (hb : 0 < b) : 0 < ratMinSn a b := by
  unfold ratMinSn
  by_cases h : a ≤ b
  · rw [ite_eq_left h]; exact ha
  · rw [ite_eq_right h]; exact hb

private theorem rat_div_pos_sn {a b : Rational} (ha : 0 < a) (hb : 0 < b) : 0 < a / b :=
  Order.Field.div_pos_direct ha hb

private theorem rat_lt_of_lt_of_le_sn {a b c : Rational} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  ⟨Order.Basic.le_trans _ _ _ h1.1 h2, fun hca => h1.2 (Order.Basic.le_trans _ _ _ h2 hca)⟩

private theorem rat_lt_of_le_of_lt_sn {a b c : Rational} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  ⟨Order.Basic.le_trans _ _ _ h1 h2.1, fun hca => h2.2 (Order.Basic.le_trans _ _ _ hca h1)⟩

private theorem rat_ne_zero_of_pos {a : Rational} (h : 0 < a) : a ≠ 0 :=
  fun heq => h.2 (heq ▸ Order.Basic.le_refl _)

private theorem rat_zero_lt_two : (0 : Rational) < Cast.fromInt 2 := by decide

private theorem rat_half_pos {m : Rational} (hm : 0 < m) : 0 < m / Cast.fromInt 2 :=
  rat_div_pos_sn hm rat_zero_lt_two

private theorem rat_half_add_half (m : Rational) :
    m / Cast.fromInt 2 + m / Cast.fromInt 2 = m := by
  have h2Ne : (Cast.fromInt 2 : Rational) ≠ 0 := by decide
  have h1 : m / Cast.fromInt 2 + m / Cast.fromInt 2 =
      (m / Cast.fromInt 2) * Cast.fromInt 2 := by
    have hTwo : (Cast.fromInt 2 : Rational) = 1 + 1 := by decide
    rw [hTwo]; ring1
  rw [h1, Field.div_mul_cancel_of_ne m (Cast.fromInt 2) h2Ne]

/-! ### Moment-curve direction picker avoiding finite normal lists -/

private def momentVec (t : Nat) : Point3 :=
  let q := Cast.fromInt (t : Int)
  ⟨1, q, q * q⟩

private theorem moment_dot_three_roots {n : Point3} {t1 t2 t3 : Nat}
    (h12 : t1 < t2) (h23 : t2 < t3)
    (hz1 : Point3.dot n (momentVec t1) = 0)
    (hz2 : Point3.dot n (momentVec t2) = 0)
    (hz3 : Point3.dot n (momentVec t3) = 0) :
    n = Point3.ofInt 0 0 0 := by
  set q1 := Cast.fromInt (t1 : Int)
  set q2 := Cast.fromInt (t2 : Int)
  set q3 := Cast.fromInt (t3 : Int)
  have hCastLt : ∀ {a b : Nat}, a < b → Cast.fromInt (a : Int) < Cast.fromInt (b : Int) := by
    intro a b hab
    refine (Order.Basic.lt_iff_cross _ _).mpr ?_
    change (a : Int) * (1 : Nat) < (b : Int) * (1 : Nat)
    omega0
  have hd12 : q2 - q1 ≠ 0 := rat_ne_zero_of_pos (Order.Arithmetic.sub_pos_direct (hCastLt h12))
  have hd23 : q3 - q2 ≠ 0 := rat_ne_zero_of_pos (Order.Arithmetic.sub_pos_direct (hCastLt h23))
  have hd13 : q3 - q1 ≠ 0 := rat_ne_zero_of_pos (Order.Arithmetic.sub_pos_direct (hCastLt (Nat.lt_trans h12 h23)))
  have hP1 : n.x + n.y * q1 + n.z * (q1 * q1) = 0 := by
    unfold Point3.dot momentVec at hz1; dsimp only at hz1
    have hEq : n.x + n.y * q1 + n.z * (q1 * q1) = n.x * 1 + n.y * q1 + n.z * (q1 * q1) := by ring1
    rw [hEq]; exact hz1
  have hP2 : n.x + n.y * q2 + n.z * (q2 * q2) = 0 := by
    unfold Point3.dot momentVec at hz2; dsimp only at hz2
    have hEq : n.x + n.y * q2 + n.z * (q2 * q2) = n.x * 1 + n.y * q2 + n.z * (q2 * q2) := by ring1
    rw [hEq]; exact hz2
  have hP3 : n.x + n.y * q3 + n.z * (q3 * q3) = 0 := by
    unfold Point3.dot momentVec at hz3; dsimp only at hz3
    have hEq : n.x + n.y * q3 + n.z * (q3 * q3) = n.x * 1 + n.y * q3 + n.z * (q3 * q3) := by ring1
    rw [hEq]; exact hz3
  have hVand : n.z * ((q2 - q1) * (q3 - q1) * (q3 - q2)) =
      (n.x + n.y * q1 + n.z * (q1 * q1)) * (q3 - q2) -
      (n.x + n.y * q2 + n.z * (q2 * q2)) * (q3 - q1) +
      (n.x + n.y * q3 + n.z * (q3 * q3)) * (q2 - q1) := by ring1
  have hProdNe : (q2 - q1) * (q3 - q1) * (q3 - q2) ≠ 0 :=
    Field.mul_ne_zero_direct (Field.mul_ne_zero_direct hd12 hd13) hd23
  have hNz : n.z = 0 := by
    have hMul0 : n.z * ((q2 - q1) * (q3 - q1) * (q3 - q2)) = 0 := by
      rw [hVand, hP1, hP2, hP3]; ring1
    have hMul1 : ((q2 - q1) * (q3 - q1) * (q3 - q2)) * n.z =
        ((q2 - q1) * (q3 - q1) * (q3 - q2)) * 0 := by
      have hC : ((q2 - q1) * (q3 - q1) * (q3 - q2)) * n.z =
          n.z * ((q2 - q1) * (q3 - q1) * (q3 - q2)) := by ring1
      rw [hC, hMul0]; ring1
    exact mul_left_cancel_of_nonzero hProdNe hMul1
  have hNy : n.y = 0 := by
    have hDiff : (q2 - q1) * n.y =
        (n.x + n.y * q2 + n.z * (q2 * q2)) - (n.x + n.y * q1 + n.z * (q1 * q1)) -
          n.z * (q2 * q2 - q1 * q1) := by ring1
    have hMul0 : (q2 - q1) * n.y = (q2 - q1) * 0 := by
      rw [hDiff, hP1, hP2, hNz]; ring1
    exact mul_left_cancel_of_nonzero hd12 hMul0
  have hNx : n.x = 0 := by
    rw [hNy, hNz] at hP1
    have hEq : n.x = n.x + 0 * q1 + 0 * (q1 * q1) := by ring1
    rw [hEq, hP1]
  have hZ0 : (0 : Rational) = Cast.fromInt 0 := by decide
  cases n
  dsimp only at hNx hNy hNz
  unfold Point3.ofInt
  rw [hNx, hNy, hNz, hZ0]

private def countZerosRange (n : Point3) : Nat → Nat
  | 0 => 0
  | k + 1 => countZerosRange n k + if Point3.dot n (momentVec k) = 0 then 1 else 0

private theorem countZerosRange_le_two {n : Point3} (hn : n ≠ Point3.ofInt 0 0 0) :
    ∀ m : Nat, countZerosRange n m ≤ 2 := by
  have hFind : ∀ (m : Nat),
      (countZerosRange n m ≥ 1 → ∃ t1, t1 < m ∧ Point3.dot n (momentVec t1) = 0) ∧
      (countZerosRange n m ≥ 2 → ∃ t1 t2, t1 < t2 ∧ t2 < m ∧
        Point3.dot n (momentVec t1) = 0 ∧ Point3.dot n (momentVec t2) = 0) ∧
      (countZerosRange n m ≤ 2) := by
    intro m
    induction m with
    | zero => exact ⟨fun h => False.elim (by change 0 ≥ 1 at h; omega0),
        fun h => False.elim (by change 0 ≥ 2 at h; omega0), Nat.zero_le 2⟩
    | succ m' ih =>
        rcases ih with ⟨ih1, ih2, ihLe⟩
        by_cases hz : Point3.dot n (momentVec m') = 0
        · have hStep : countZerosRange n (m' + 1) = countZerosRange n m' + 1 := by
            change countZerosRange n m' + (if Point3.dot n (momentVec m') = 0 then 1 else 0) = _
            rw [ite_eq_left hz]
          refine ⟨fun _ => ⟨m', Nat.lt_succ_self m', hz⟩, ?_, ?_⟩
          · intro hGe2
            have hGe1 : countZerosRange n m' ≥ 1 := by omega0
            rcases ih1 hGe1 with ⟨t1, ht1, hz1⟩
            exact ⟨t1, m', ht1, Nat.lt_succ_self m', hz1, hz⟩
          · cases Nat.decLe 2 (countZerosRange n m') with
            | isFalse hLt2 => omega0
            | isTrue hGe2 =>
                rcases ih2 hGe2 with ⟨t1, t2, h12, h2m, hz1, hz2⟩
                exact False.elim (hn (moment_dot_three_roots h12 h2m hz1 hz2 hz))
        · have hStep : countZerosRange n (m' + 1) = countZerosRange n m' := by
            change countZerosRange n m' + (if Point3.dot n (momentVec m') = 0 then 1 else 0) = _
            rw [ite_eq_right hz]; omega0
          refine ⟨?_, ?_, ?_⟩
          · intro hGe1
            rcases ih1 (by omega0) with ⟨t1, ht1, hz1⟩
            exact ⟨t1, Nat.lt_succ_of_lt ht1, hz1⟩
          · intro hGe2
            rcases ih2 (by omega0) with ⟨t1, t2, h12, h2m, hz1, hz2⟩
            exact ⟨t1, t2, h12, Nat.lt_succ_of_lt h2m, hz1, hz2⟩
          · omega0
  intro m
  exact (hFind m).2.2

private def isBadDir (ns : List Point3) (t : Nat) : Bool :=
  match ns with
  | [] => false
  | n :: rest => decide (Point3.dot n (momentVec t) = 0) || isBadDir rest t

private def countBadRange (ns : List Point3) : Nat → Nat
  | 0 => 0
  | k + 1 => countBadRange ns k + if isBadDir ns k then 1 else 0

private theorem countBadRange_le_sum (ns : List Point3) (hNz : ∀ n ∈ ns, n ≠ Point3.ofInt 0 0 0) :
    ∀ m : Nat, countBadRange ns m ≤ 2 * ns.length := by
  induction ns with
  | nil =>
      intro m
      have h0 : ∀ k, countBadRange [] k = 0 := by
        intro k; induction k with
        | zero => rfl
        | succ k' ih => exact ih
      rw [h0 m]; exact Nat.zero_le _
  | cons n rest ih =>
      have hn : n ≠ Point3.ofInt 0 0 0 := hNz n (List.Mem.head rest)
      have hRest : ∀ x ∈ rest, x ≠ Point3.ofInt 0 0 0 := fun x hx => hNz x (List.Mem.tail n hx)
      have hSub : ∀ m, countBadRange (n :: rest) m ≤ countZerosRange n m + countBadRange rest m := by
        intro m
        induction m with
        | zero => exact Nat.le_refl 0
        | succ m' ihm =>
            change countBadRange (n :: rest) m' +
                (if (decide (Point3.dot n (momentVec m') = 0) || isBadDir rest m') = true then 1 else 0) ≤
              (countZerosRange n m' + if Point3.dot n (momentVec m') = 0 then 1 else 0) +
                (countBadRange rest m' + if isBadDir rest m' = true then 1 else 0)
            by_cases hz : Point3.dot n (momentVec m') = 0
            · rw [decide_eq_true hz, ite_eq_left hz]
              cases isBadDir rest m' with
              | true =>
                  change countBadRange (n :: rest) m' + 1 ≤
                    (countZerosRange n m' + 1) + (countBadRange rest m' + 1)
                  omega0
              | false =>
                  change countBadRange (n :: rest) m' + 1 ≤
                    (countZerosRange n m' + 1) + (countBadRange rest m' + 0)
                  omega0
            · rw [decide_eq_false hz, ite_eq_right hz]
              cases isBadDir rest m' with
              | true =>
                  change countBadRange (n :: rest) m' + 1 ≤
                    (countZerosRange n m' + 0) + (countBadRange rest m' + 1)
                  omega0
              | false =>
                  change countBadRange (n :: rest) m' + 0 ≤
                    (countZerosRange n m' + 0) + (countBadRange rest m' + 0)
                  omega0
      intro m
      have h1 := hSub m
      have h2 := countZerosRange_le_two hn m
      have h3 := ih hRest m
      change countBadRange (n :: rest) m ≤ 2 * (rest.length + 1)
      omega0

private def findGoodIdxAux (ns : List Point3) : Nat → Nat
  | 0 => 0
  | k + 1 => if isBadDir ns k then findGoodIdxAux ns k else k

private theorem findGoodIdxAux_spec (ns : List Point3) :
    ∀ m : Nat, countBadRange ns m < m → isBadDir ns (findGoodIdxAux ns m) = false
  | 0, h => False.elim (Nat.not_lt_zero _ h)
  | m + 1, h => by
      unfold findGoodIdxAux
      cases hB : isBadDir ns m with
      | false => exact hB
      | true =>
          change countBadRange ns m + (if isBadDir ns m = true then 1 else 0) < m + 1 at h
          rw [hB] at h
          have h1 : countBadRange ns m + 1 < m + 1 := h
          exact findGoodIdxAux_spec ns m (by omega0)

private theorem isBadDir_false_mem :
    ∀ {ns : List Point3} {t : Nat}, isBadDir ns t = false →
      ∀ n ∈ ns, Point3.dot n (momentVec t) ≠ 0
  | [], _, _, _, hm => False.elim (by cases hm)
  | n :: rest, t, hF, x, hm => by
      unfold isBadDir at hF
      have hParts : decide (Point3.dot n (momentVec t) = 0) = false ∧ isBadDir rest t = false := by
        cases h1 : decide (Point3.dot n (momentVec t) = 0) with
        | true => rw [h1] at hF; cases hF
        | false => rw [h1] at hF; exact ⟨rfl, hF⟩
      cases hm with
      | head =>
          intro hEq
          rw [decide_eq_true hEq] at hParts
          cases hParts.1
      | tail _ htl => exact isBadDir_false_mem hParts.2 x htl

private def findGoodDirection (ns : List Point3) : Point3 :=
  momentVec (findGoodIdxAux ns (2 * ns.length + 1))

private theorem findGoodDirection_spec (ns : List Point3)
    (hNz : ∀ n ∈ ns, n ≠ Point3.ofInt 0 0 0) :
    ∀ n ∈ ns, Point3.dot n (findGoodDirection ns) ≠ 0 := by
  have hCount := countBadRange_le_sum ns hNz (2 * ns.length + 1)
  exact isBadDir_false_mem (findGoodIdxAux_spec ns (2 * ns.length + 1) (by omega0))

private def perpSelector (v : Point3) : Point3 :=
  if v.z ≠ 0 then ⟨0, v.z, -v.y⟩
  else if v.y ≠ 0 then ⟨0, v.z, -v.y⟩
  else ⟨0, -v.x, 0⟩

private theorem perpSelector_ne_zero {v : Point3} (hv : v ≠ Point3.ofInt 0 0 0) :
    perpSelector v ≠ Point3.ofInt 0 0 0 := by
  have hZ0 : Cast.fromInt 0 = (0 : Rational) := by decide
  unfold perpSelector
  by_cases hz : v.z ≠ 0
  · rw [ite_eq_left hz]
    intro hEq
    exact hz ((congrArg Point3.y hEq).trans hZ0)
  · rw [ite_eq_right hz]
    by_cases hy : v.y ≠ 0
    · rw [ite_eq_left hy]
      intro hEq
      have hNeg0 : -v.y = 0 := (congrArg Point3.z hEq).trans hZ0
      apply hy
      have he : v.y = -(-v.y) := by ring1
      rw [he, hNeg0]; ring1
    · rw [ite_eq_right hy]
      intro hEq
      have hNeg0 : -v.x = 0 := (congrArg Point3.y hEq).trans hZ0
      have hx0 : v.x = 0 := by
        have he : v.x = -(-v.x) := by ring1
        rw [he, hNeg0]; ring1
      have hy0 : v.y = 0 := by cases decEq v.y 0 with | isTrue h => exact h | isFalse h => exact False.elim (hy h)
      have hz0 : v.z = 0 := by cases decEq v.z 0 with | isTrue h => exact h | isFalse h => exact False.elim (hz h)
      apply hv
      cases v; dsimp only at hx0 hy0 hz0
      unfold Point3.ofInt; rw [hx0, hy0, hz0, hZ0]

private theorem cross_ne_zero_of_perpSelector {u v : Point3}
    (hDot : Point3.dot (perpSelector v) u ≠ 0) :
    cross u v ≠ Point3.ofInt 0 0 0 := by
  have hZ0 : Cast.fromInt 0 = (0 : Rational) := by decide
  unfold perpSelector at hDot
  intro hCross
  apply hDot
  have hcx : (cross u v).x = 0 := (congrArg Point3.x hCross).trans hZ0
  have hcz : (cross u v).z = 0 := (congrArg Point3.z hCross).trans hZ0
  by_cases hz : v.z ≠ 0
  · rw [ite_eq_left hz]
    have hEq : Point3.dot ⟨0, v.z, -v.y⟩ u = (cross u v).x := by unfold Point3.dot cross; ring1
    rw [hEq, hcx]
  · rw [ite_eq_right hz]
    by_cases hy : v.y ≠ 0
    · rw [ite_eq_left hy]
      have hEq : Point3.dot ⟨0, v.z, -v.y⟩ u = (cross u v).x := by unfold Point3.dot cross; ring1
      rw [hEq, hcx]
    · rw [ite_eq_right hy]
      have hy0 : v.y = 0 := by cases decEq v.y 0 with | isTrue h => exact h | isFalse h => exact False.elim (hy h)
      have hEq : Point3.dot ⟨0, -v.x, 0⟩ u = (cross u v).z - u.x * v.y := by
        unfold Point3.dot cross; ring1
      rw [hEq, hcz, hy0]; ring1

private theorem cross_ne_zero_of_nondeg {a b c : Point3} (h : Triangle3.Nondegenerate ⟨a, b, c⟩) :
    cross (Point3.sub b a) (Point3.sub c a) ≠ Point3.ofInt 0 0 0 := by
  intro hZ
  have hQ : quadrance (cross (Point3.sub b a) (Point3.sub c a)) = 0 := by
    rw [hZ]; decide
  unfold Triangle3.Nondegenerate Triangle3.normal at h
  dsimp only at h
  rw [hQ] at h
  exact h.2 (Order.Basic.le_refl _)

private theorem sub_ne_zero_of_ne {a b : Point3} (h : a ≠ b) :
    Point3.sub a b ≠ Point3.ofInt 0 0 0 := by
  have hZ0 : Cast.fromInt 0 = (0 : Rational) := by decide
  intro hEq
  apply h
  have hx : a.x - b.x = 0 := (congrArg Point3.x hEq).trans hZ0
  have hy : a.y - b.y = 0 := (congrArg Point3.y hEq).trans hZ0
  have hz : a.z - b.z = 0 := (congrArg Point3.z hEq).trans hZ0
  have hAx : a.x = b.x := by
    have e : a.x = (a.x - b.x) + b.x := by ring1
    rw [e, hx]; ring1
  have hAy : a.y = b.y := by
    have e : a.y = (a.y - b.y) + b.y := by ring1
    rw [e, hy]; ring1
  have hAz : a.z = b.z := by
    have e : a.z = (a.z - b.z) + b.z := by ring1
    rw [e, hz]; ring1
  cases a; cases b; dsimp only at hAx hAy hAz
  rw [hAx, hAy, hAz]

/-! ### Plane-separation margin slack and small-`ε` picker -/

private theorem dot_add_scale_le {n p dir : Point3} {ε cut half : Rational}
    (hP : Point3.dot n p ≤ cut) (hEps : 0 < ε)
    (hSlack : ε * ratAbsSn (Point3.dot n dir) ≤ half) :
    Point3.dot n (Point3.add p (Point3.scale ε dir)) ≤ cut + half := by
  have hDot : Point3.dot n (Point3.add p (Point3.scale ε dir)) =
      Point3.dot n p + ε * Point3.dot n dir := by
    unfold Point3.dot Point3.add Point3.scale; ring1
  rw [hDot]
  have h1 : ε * Point3.dot n dir ≤ ε * ratAbsSn (Point3.dot n dir) :=
    Order.Arithmetic.mul_le_mul_of_nonneg_left_direct (rat_le_ratAbsSn _) hEps.1
  exact Order.Arithmetic.add_le_add_direct hP (Order.Basic.le_trans _ _ _ h1 hSlack)

private def sepMarginBound {s1 s2 : Segment3} (sep : PlaneSeparation s1 s2) (dir : Point3) : Rational :=
  if Point3.dot sep.normal dir = 0 then 1
  else (sep.margin / Cast.fromInt 2) / ratAbsSn (Point3.dot sep.normal dir)

private theorem sepMarginBound_pos {s1 s2 : Segment3} (sep : PlaneSeparation s1 s2) (dir : Point3) :
    0 < sepMarginBound sep dir := by
  unfold sepMarginBound
  by_cases h0 : Point3.dot sep.normal dir = 0
  · rw [ite_eq_left h0]; decide
  · rw [ite_eq_right h0]
    exact rat_div_pos_sn (rat_half_pos sep.marginPositive) (ratAbsSn_pos_of_ne h0)

private theorem sep_slack_of_le_bound {s1 s2 : Segment3} (sep : PlaneSeparation s1 s2)
    (dir : Point3) {ε : Rational} (hLe : ε ≤ sepMarginBound sep dir) :
    ε * ratAbsSn (Point3.dot sep.normal dir) ≤ sep.margin / Cast.fromInt 2 := by
  unfold sepMarginBound at hLe
  by_cases h0 : Point3.dot sep.normal dir = 0
  · rw [h0]
    have hAbs0 : ratAbsSn 0 = 0 := by unfold ratAbsSn; rw [ite_eq_left (Order.Basic.le_refl _)]
    rw [hAbs0]
    have hZ : ε * 0 = 0 := by ring1
    rw [hZ]
    exact (rat_half_pos sep.marginPositive).1
  · rw [ite_eq_right h0] at hLe
    have hAbsPos := ratAbsSn_pos_of_ne h0
    have hMul := Order.Arithmetic.mul_le_mul_of_nonneg_right_direct hLe hAbsPos.1
    rw [Field.div_mul_cancel_of_ne _ _ (rat_ne_zero_of_pos hAbsPos)] at hMul
    exact hMul

private theorem dot_le_cut_add_half {n p : Point3} {cut m : Rational}
    (hLe : Point3.dot n p ≤ cut) (hm : 0 < m) :
    Point3.dot n p ≤ cut + m / Cast.fromInt 2 := by
  have h1 := Order.Arithmetic.add_le_add_direct hLe (rat_half_pos hm).1
  have hL : Point3.dot n p + 0 = Point3.dot n p := by ring1
  rw [hL] at h1; exact h1

private def planeSep_half_margin {s1 s2 : Segment3} (sep : PlaneSeparation s1 s2)
    {p q : Point3}
    (hp : Point3.dot sep.normal p ≤ sep.cut + sep.margin / Cast.fromInt 2)
    (hq : Point3.dot sep.normal q ≤ sep.cut + sep.margin / Cast.fromInt 2) :
    PlaneSeparation ⟨p, q⟩ s2 where
  normal := sep.normal
  cut := sep.cut + sep.margin / Cast.fromInt 2
  margin := sep.margin / Cast.fromInt 2
  marginPositive := rat_half_pos sep.marginPositive
  firstStartLe := hp
  firstFinishLe := hq
  secondStartGe := by
    have hA : sep.cut + sep.margin / Cast.fromInt 2 + sep.margin / Cast.fromInt 2 =
        sep.cut + (sep.margin / Cast.fromInt 2 + sep.margin / Cast.fromInt 2) := by ring1
    rw [hA, rat_half_add_half]; exact sep.secondStartGe
  secondFinishGe := by
    have hA : sep.cut + sep.margin / Cast.fromInt 2 + sep.margin / Cast.fromInt 2 =
        sep.cut + (sep.margin / Cast.fromInt 2 + sep.margin / Cast.fromInt 2) := by ring1
    rw [hA, rat_half_add_half]; exact sep.secondFinishGe

private def planeSep_shift_finish {a b : Point3} {s2 : Segment3}
    (sep : PlaneSeparation ⟨a, b⟩ s2) (dir : Point3) {ε : Rational}
    (hEps : 0 < ε) (hLe : ε ≤ sepMarginBound sep dir) :
    PlaneSeparation ⟨a, Point3.add b (Point3.scale ε dir)⟩ s2 :=
  planeSep_half_margin sep
    (dot_le_cut_add_half sep.firstStartLe sep.marginPositive)
    (dot_add_scale_le sep.firstFinishLe hEps (sep_slack_of_le_bound sep dir hLe))

private def planeSep_shift_start {a b : Point3} {s2 : Segment3}
    (sep : PlaneSeparation ⟨a, b⟩ s2) (dir : Point3) {ε : Rational}
    (hEps : 0 < ε) (hLe : ε ≤ sepMarginBound sep dir) :
    PlaneSeparation ⟨Point3.add a (Point3.scale ε dir), b⟩ s2 :=
  planeSep_half_margin sep
    (dot_add_scale_le sep.firstStartLe hEps (sep_slack_of_le_bound sep dir hLe))
    (dot_le_cut_add_half sep.firstFinishLe sep.marginPositive)

private def planeSep_shift_both_from_finish {a b : Point3} {s2 : Segment3}
    (sep : PlaneSeparation ⟨a, b⟩ s2) (dir : Point3) {ε : Rational}
    (hEps : 0 < ε) (hLe : ε ≤ sepMarginBound sep dir) :
    PlaneSeparation ⟨b, Point3.add b (Point3.scale ε dir)⟩ s2 :=
  planeSep_half_margin sep
    (dot_le_cut_add_half sep.firstFinishLe sep.marginPositive)
    (dot_add_scale_le sep.firstFinishLe hEps (sep_slack_of_le_bound sep dir hLe))

private def planeSep_shift_both_from_start {a b : Point3} {s2 : Segment3}
    (sep : PlaneSeparation ⟨a, b⟩ s2) (dir : Point3) {ε : Rational}
    (hEps : 0 < ε) (hLe : ε ≤ sepMarginBound sep dir) :
    PlaneSeparation ⟨a, Point3.add a (Point3.scale ε dir)⟩ s2 :=
  planeSep_half_margin sep
    (dot_le_cut_add_half sep.firstStartLe sep.marginPositive)
    (dot_add_scale_le sep.firstStartLe hEps (sep_slack_of_le_bound sep dir hLe))

private def triSep_of_planeSep_half {s1 seg : Segment3} (sep : PlaneSeparation s1 seg)
    {p q r : Point3}
    (hp : Point3.dot sep.normal p ≤ sep.cut + sep.margin / Cast.fromInt 2)
    (hq : Point3.dot sep.normal q ≤ sep.cut + sep.margin / Cast.fromInt 2)
    (hr : Point3.dot sep.normal r ≤ sep.cut + sep.margin / Cast.fromInt 2) :
    SegmentTrianglePlaneSep seg ⟨p, q, r⟩ :=
  have hCutEq : -(sep.cut + sep.margin) + sep.margin / Cast.fromInt 2 =
      -(sep.cut + sep.margin / Cast.fromInt 2) := by
    have h1 := rat_half_add_half sep.margin
    have h2 : -(sep.cut + (sep.margin / Cast.fromInt 2 + sep.margin / Cast.fromInt 2)) +
        sep.margin / Cast.fromInt 2 = -(sep.cut + sep.margin / Cast.fromInt 2) := by ring1
    rw [h1] at h2; exact h2
  { normal := Point3.neg sep.normal
    cut := -(sep.cut + sep.margin)
    margin := sep.margin / Cast.fromInt 2
    marginPositive := rat_half_pos sep.marginPositive
    segStartLe := by rw [Point3.dot_neg_left]; exact Order.Arithmetic.neg_le_neg_direct sep.secondStartGe
    segFinishLe := by rw [Point3.dot_neg_left]; exact Order.Arithmetic.neg_le_neg_direct sep.secondFinishGe
    triAGe := by rw [Point3.dot_neg_left, hCutEq]; exact Order.Arithmetic.neg_le_neg_direct hp
    triBGe := by rw [Point3.dot_neg_left, hCutEq]; exact Order.Arithmetic.neg_le_neg_direct hq
    triCGe := by rw [Point3.dot_neg_left, hCutEq]; exact Order.Arithmetic.neg_le_neg_direct hr }

private def triSep_of_planeSep_start {a b : Point3} {seg : Segment3}
    (sep : PlaneSeparation ⟨a, b⟩ seg) (dir : Point3) {ε : Rational}
    (hEps : 0 < ε) (hLe : ε ≤ sepMarginBound sep dir) :
    SegmentTrianglePlaneSep seg ⟨a, b, Point3.add a (Point3.scale ε dir)⟩ :=
  triSep_of_planeSep_half sep
    (dot_le_cut_add_half sep.firstStartLe sep.marginPositive)
    (dot_le_cut_add_half sep.firstFinishLe sep.marginPositive)
    (dot_add_scale_le sep.firstStartLe hEps (sep_slack_of_le_bound sep dir hLe))

private def triSep_of_planeSep_finish {a b : Point3} {seg : Segment3}
    (sep : PlaneSeparation ⟨a, b⟩ seg) (dir : Point3) {ε : Rational}
    (hEps : 0 < ε) (hLe : ε ≤ sepMarginBound sep dir) :
    SegmentTrianglePlaneSep seg ⟨a, Point3.add b (Point3.scale ε dir), b⟩ :=
  triSep_of_planeSep_half sep
    (dot_le_cut_add_half sep.firstStartLe sep.marginPositive)
    (dot_add_scale_le sep.firstFinishLe hEps (sep_slack_of_le_bound sep dir hLe))
    (dot_le_cut_add_half sep.firstFinishLe sep.marginPositive)

private def minMarginForEdge (L : PolygonalLoop)
    (cert : SpatialLink.EmbeddingCertificate ⟨[L]⟩)
    (eIdx : Fin L.edgeCount) (dir : Point3) : Rational :=
  let rec go : (m : Nat) → m ≤ L.edgeCount → Rational
    | 0, _ => 1
    | m + 1, hm =>
        let prev := go m (Nat.le_of_succ_le hm)
        let j : Fin L.edgeCount := ⟨m, hm⟩
        if hAdj : eIdx = j ∨ L.nextIndex eIdx = j ∨ L.nextIndex j = eIdx then prev
        else
          let sep := cert.sameComponentSeparated ⟨0, Nat.zero_lt_one⟩ eIdx j hAdj
          ratMinSn prev (sepMarginBound sep dir)
  go L.edgeCount (Nat.le_refl _)

private theorem minMarginForEdge_pos (L : PolygonalLoop)
    (cert : SpatialLink.EmbeddingCertificate ⟨[L]⟩)
    (eIdx : Fin L.edgeCount) (dir : Point3) :
    0 < minMarginForEdge L cert eIdx dir := by
  unfold minMarginForEdge
  have hGo : ∀ (m : Nat) (hm : m ≤ L.edgeCount),
      0 < minMarginForEdge.go L cert eIdx dir m hm := by
    intro m
    induction m with
    | zero => intro _; change 0 < (1 : Rational); decide
    | succ m' ih =>
        intro hm
        change 0 < (if hAdj : eIdx = ⟨m', hm⟩ ∨ L.nextIndex eIdx = ⟨m', hm⟩ ∨
            L.nextIndex ⟨m', hm⟩ = eIdx then _ else _)
        by_cases hAdj : eIdx = ⟨m', hm⟩ ∨ L.nextIndex eIdx = ⟨m', hm⟩ ∨
            L.nextIndex ⟨m', hm⟩ = eIdx
        · rw [dite_eq_left hAdj]; exact ih (Nat.le_of_succ_le hm)
        · rw [dite_eq_right hAdj]
          exact ratMinSn_pos (ih (Nat.le_of_succ_le hm)) (sepMarginBound_pos _ dir)
  exact hGo L.edgeCount (Nat.le_refl _)

private theorem minMarginForEdge_le (L : PolygonalLoop)
    (cert : SpatialLink.EmbeddingCertificate ⟨[L]⟩)
    (eIdx j : Fin L.edgeCount) (dir : Point3) (hNonAdj : ¬ L.Adjacent eIdx j) :
    minMarginForEdge L cert eIdx dir ≤
      sepMarginBound (cert.sameComponentSeparated ⟨0, Nat.zero_lt_one⟩ eIdx j hNonAdj) dir := by
  unfold minMarginForEdge
  have hGo : ∀ (m : Nat) (hm : m ≤ L.edgeCount), j.val < m →
      minMarginForEdge.go L cert eIdx dir m hm ≤
        sepMarginBound (cert.sameComponentSeparated ⟨0, Nat.zero_lt_one⟩ eIdx j hNonAdj) dir := by
    intro m
    induction m with
    | zero => intro _ hLt; exact False.elim (Nat.not_lt_zero _ hLt)
    | succ m' ih =>
        intro hm hLt
        change (if hAdj : eIdx = ⟨m', hm⟩ ∨ L.nextIndex eIdx = ⟨m', hm⟩ ∨
            L.nextIndex ⟨m', hm⟩ = eIdx then _ else _) ≤ _
        cases decEq j.val m' with
        | isTrue hEq =>
            have hjEq : (⟨m', hm⟩ : Fin L.edgeCount) = j := Fin.ext hEq.symm
            have hNotAdj' : ¬ (eIdx = ⟨m', hm⟩ ∨ L.nextIndex eIdx = ⟨m', hm⟩ ∨
                L.nextIndex ⟨m', hm⟩ = eIdx) := hjEq.symm ▸ hNonAdj
            rw [dite_eq_right hNotAdj']
            have hSame : sepMarginBound (cert.sameComponentSeparated ⟨0, Nat.zero_lt_one⟩ eIdx ⟨m', hm⟩ hNotAdj') dir =
                sepMarginBound (cert.sameComponentSeparated ⟨0, Nat.zero_lt_one⟩ eIdx j hNonAdj) dir := by
              cases hjEq; rfl
            rw [← hSame]
            exact ratMinSn_le_right _ _
        | isFalse hNe =>
            have hPrev := ih (Nat.le_of_succ_le hm) (by omega0)
            by_cases hAdj : eIdx = ⟨m', hm⟩ ∨ L.nextIndex eIdx = ⟨m', hm⟩ ∨
                L.nextIndex ⟨m', hm⟩ = eIdx
            · rw [dite_eq_left hAdj]; exact hPrev
            · rw [dite_eq_right hAdj]
              exact Order.Basic.le_trans _ _ _ (ratMinSn_le_left _ _) hPrev
  exact hGo L.edgeCount (Nat.le_refl _) j.isLt

private def minAvoidBound : List (Rational × Rational) → Rational
  | [] => 1
  | (a, b) :: rest =>
      let prev := minAvoidBound rest
      if a = 0 then prev
      else if b = 0 then prev
      else ratMinSn prev (ratAbsSn a / (Cast.fromInt 2 * ratAbsSn b))

private theorem minAvoidBound_pos : ∀ xs : List (Rational × Rational), 0 < minAvoidBound xs
  | [] => by decide
  | (a, b) :: rest => by
      unfold minAvoidBound
      by_cases ha : a = 0
      · rw [ite_eq_left ha]; exact minAvoidBound_pos rest
      · rw [ite_eq_right ha]
        by_cases hb : b = 0
        · rw [ite_eq_left hb]; exact minAvoidBound_pos rest
        · rw [ite_eq_right hb]
          exact ratMinSn_pos (minAvoidBound_pos rest)
            (rat_div_pos_sn (ratAbsSn_pos_of_ne ha)
              (Order.Arithmetic.mul_pos_direct rat_zero_lt_two (ratAbsSn_pos_of_ne hb)))

private theorem avoid_linear_ne_zero :
    ∀ {xs : List (Rational × Rational)} {a b ε : Rational},
      (a, b) ∈ xs → b ≠ 0 → 0 < ε → ε ≤ minAvoidBound xs → a + ε * b ≠ 0
  | [], _, _, _, hm, _, _, _ => False.elim (by cases hm)
  | (a0, b0) :: rest, a, b, ε, hm, hb, hEps, hLe => by
      cases hm with
      | head =>
          by_cases ha : a0 = 0
          · rw [ha]
            have h1 : (0 : Rational) + ε * b0 = ε * b0 := by ring1
            rw [h1]
            exact Field.mul_ne_zero_direct (rat_ne_zero_of_pos hEps) hb
          · unfold minAvoidBound at hLe
            rw [ite_eq_right ha, ite_eq_right hb] at hLe
            have hLe1 := Order.Basic.le_trans _ _ _ hLe (ratMinSn_le_right _ _)
            have hAbsB := ratAbsSn_pos_of_ne hb
            have h2B := Order.Arithmetic.mul_pos_direct rat_zero_lt_two hAbsB
            have hMul := Order.Arithmetic.mul_le_mul_of_nonneg_right_direct hLe1 h2B.1
            rw [Field.div_mul_cancel_of_ne _ _ (rat_ne_zero_of_pos h2B)] at hMul
            have h2Eq : ε * (Cast.fromInt 2 * ratAbsSn b0) =
                ε * ratAbsSn b0 + ε * ratAbsSn b0 := by
              have hTwo : (Cast.fromInt 2 : Rational) = 1 + 1 := by decide
              rw [hTwo]; ring1
            rw [h2Eq] at hMul
            have hProdPos := Order.Arithmetic.mul_pos_direct hEps hAbsB
            have hStrict : ε * ratAbsSn b0 < ratAbsSn a0 :=
              rat_lt_of_lt_of_le_sn (by
                have hAdd := Order.Arithmetic.add_lt_add_left_direct hProdPos (ε * ratAbsSn b0)
                have hL : ε * ratAbsSn b0 + 0 = ε * ratAbsSn b0 := by ring1
                rw [hL] at hAdd; exact hAdd) hMul
            intro hZ
            have hNegEq : -a0 = ε * b0 := by
              have h2 : (a0 + ε * b0) - a0 = ε * b0 := by ring1
              rw [← h2, hZ]; ring1
            have hAbsA : ratAbsSn a0 ≤ ε * ratAbsSn b0 := by
              unfold ratAbsSn
              rcases rat_pos_or_neg_of_ne ha with hp | hn
              · rw [ite_eq_left hp.1]
                have haNeg : a0 = ε * (-b0) := by
                  have h1 : a0 = -(-a0) := by ring1
                  rw [h1, hNegEq]; ring1
                rw [haNeg]
                exact Order.Arithmetic.mul_le_mul_of_nonneg_left_direct (rat_neg_le_ratAbsSn b0) hEps.1
              · rw [ite_eq_right (fun h => hn.2 h), hNegEq]
                exact Order.Arithmetic.mul_le_mul_of_nonneg_left_direct (rat_le_ratAbsSn b0) hEps.1
            exact hStrict.2 hAbsA
      | tail _ htl =>
          have hLeRest : ε ≤ minAvoidBound rest := by
            unfold minAvoidBound at hLe
            by_cases ha0 : a0 = 0
            · rw [ite_eq_left ha0] at hLe; exact hLe
            · rw [ite_eq_right ha0] at hLe
              by_cases hb0 : b0 = 0
              · rw [ite_eq_left hb0] at hLe; exact hLe
              · rw [ite_eq_right hb0] at hLe
                exact Order.Basic.le_trans _ _ _ hLe (ratMinSn_le_left _ _)
          exact avoid_linear_ne_zero htl hb hEps hLeRest

/-! ### Universal interior vertex-jiggle (`DeltaEquivalent` in 2 `DeltaStep`s) -/

/-- Replace vertex `k` of `loop` with `p'`. -/
@[expose] def setVertex (loop : PolygonalLoop) (k : Nat) (p' : Point3) : PolygonalLoop :=
  ⟨listSetAt k p' loop.vertices, by rw [listSetAt_length]; exact loop.lengthGeThree⟩

private theorem setVertex_edgeCount (loop : PolygonalLoop) (k : Nat) (p' : Point3) :
    (setVertex loop k p').edgeCount = loop.edgeCount :=
  listSetAt_length k p' loop.vertices

private theorem listInsertAfter_listSetAt_prev {α : Type} :
    ∀ (k : Nat) (y : α) (xs : List α) (_hk1 : 1 ≤ k) (hkLt : k < xs.length),
      listInsertAfter (k - 1) (xs[k]'hkLt) (listSetAt k y xs) =
        listInsertAfter k y xs
  | 0, _, _, hk1, _ => False.elim (by omega0)
  | 1, _, _ :: _ :: _, _, _ => rfl
  | 1, _, [], _, hkLt => False.elim (by cases hkLt)
  | 1, _, [_], _, hkLt => False.elim (by change 1 < 1 at hkLt; omega0)
  | k + 2, y, hd :: tl, _, hkLt => by
      have ih := listInsertAfter_listSetAt_prev (k + 1) y tl (by omega0)
        (Nat.lt_of_succ_lt_succ hkLt)
      change hd :: listInsertAfter k (tl[k + 1]'(Nat.lt_of_succ_lt_succ hkLt)) (listSetAt (k + 1) y tl) =
        hd :: listInsertAfter (k + 1) y tl
      exact congrArg (List.cons hd) ih
  | k + 2, _, [], _, hkLt => False.elim (by cases hkLt)

private theorem setVertex_edge_prev (L : PolygonalLoop) (k : Nat) (p' : Point3)
    (hk1 : 1 ≤ k) (hkLt : k < L.edgeCount) :
    (setVertex L k p').edge ⟨k - 1, by rw [setVertex_edgeCount]; omega0⟩ =
      ⟨L.vertexAt ⟨k - 1, by omega0⟩, p'⟩ := by
  have hLen := setVertex_edgeCount L k p'
  have hMod : (k - 1 + 1) % (setVertex L k p').edgeCount = k := by
    have hEq : k - 1 + 1 = k := by omega0
    rw [hEq, hLen]; exact Remainder.mod_eq_of_lt hkLt
  apply Segment3.ext
  · exact listSetAt_getElem_ne k (k - 1) p' L.vertices (by omega0) _ _
  · exact (list_getElem_eq_idx_sn (listSetAt k p' L.vertices) _ k hMod _
      (by rw [listSetAt_length]; exact hkLt)).trans
      (listSetAt_getElem_eq k p' L.vertices (by rw [listSetAt_length]; exact hkLt))

private theorem setVertex_edge_curr (L : PolygonalLoop) (k : Nat) (p' : Point3)
    (hkLt : k + 1 < L.edgeCount) :
    (setVertex L k p').edge ⟨k, by rw [setVertex_edgeCount]; omega0⟩ =
      ⟨p', L.vertexAt ⟨k + 1, hkLt⟩⟩ := by
  have hLen := setVertex_edgeCount L k p'
  have hMod : (k + 1) % (setVertex L k p').edgeCount = k + 1 := by
    rw [hLen]; exact Remainder.mod_eq_of_lt hkLt
  apply Segment3.ext
  · exact listSetAt_getElem_eq k p' L.vertices _
  · exact (list_getElem_eq_idx_sn (listSetAt k p' L.vertices) _ (k + 1) hMod _
      (by rw [listSetAt_length]; exact hkLt)).trans
      (listSetAt_getElem_ne k (k + 1) p' L.vertices (by omega0) _ hkLt)

private theorem setVertex_edge_other (L : PolygonalLoop) (k : Nat) (p' : Point3)
    (hk1 : 1 ≤ k) (hkLt : k < L.edgeCount)
    (j : Fin L.edgeCount) (hj1 : j.val ≠ k - 1) (hj2 : j.val ≠ k) :
    (setVertex L k p').edge ⟨j.val, by rw [setVertex_edgeCount]; exact j.isLt⟩ = L.edge j := by
  have hLen := setVertex_edgeCount L k p'
  have hNextNe : (j.val + 1) % L.edgeCount ≠ k := by
    cases Nat.decLt (j.val + 1) L.edgeCount with
    | isTrue hLt => rw [Remainder.mod_eq_of_lt hLt]; omega0
    | isFalse hGe =>
        have hEq : j.val + 1 = L.edgeCount := by have := j.isLt; omega0
        rw [hEq]
        have h := Remainder.mul_add_mod L.edgeCount 1 0
        rw [Nat.mul_one, Nat.add_zero] at h
        rw [h, Remainder.mod_eq_of_lt (by omega0)]; omega0
  have hModEq : (j.val + 1) % (setVertex L k p').edgeCount = (j.val + 1) % L.edgeCount :=
    congrArg (fun m => (j.val + 1) % m) hLen
  apply Segment3.ext
  · exact listSetAt_getElem_ne k j.val p' L.vertices hj2 _ j.isLt
  · exact (list_getElem_eq_idx_sn (listSetAt k p' L.vertices) _ ((j.val + 1) % L.edgeCount) hModEq _
      (by rw [listSetAt_length]; exact Nat.mod_lt _ (by omega0))).trans
      (listSetAt_getElem_ne k ((j.val + 1) % L.edgeCount) p' L.vertices hNextNe _ _)

private theorem loop_edge_prev_eq (L : PolygonalLoop) (k : Nat) (hk1 : 1 ≤ k) (hkLt : k < L.edgeCount) :
    L.edge ⟨k - 1, by omega0⟩ = ⟨L.vertexAt ⟨k - 1, by omega0⟩, L.vertexAt ⟨k, hkLt⟩⟩ := by
  have hMod : (k - 1 + 1) % L.edgeCount = k := by
    have hEq : k - 1 + 1 = k := by omega0
    rw [hEq]; exact Remainder.mod_eq_of_lt hkLt
  exact Segment3.ext rfl (list_getElem_eq_idx_sn L.vertices _ k hMod _ hkLt)

private theorem loop_edge_curr_eq (L : PolygonalLoop) (k : Nat) (hkLt : k + 1 < L.edgeCount) :
    L.edge ⟨k, by omega0⟩ = ⟨L.vertexAt ⟨k, by omega0⟩, L.vertexAt ⟨k + 1, hkLt⟩⟩ := by
  have hMod : (k + 1) % L.edgeCount = k + 1 := Remainder.mod_eq_of_lt hkLt
  exact Segment3.ext rfl (list_getElem_eq_idx_sn L.vertices _ (k + 1) hMod _ hkLt)

private theorem nonAdj_two_apart (L : PolygonalLoop) (h4 : 4 ≤ L.edgeCount)
    (k : Nat) (hk1 : 1 ≤ k) (hkLt : k + 1 < L.edgeCount) :
    ¬ L.Adjacent ⟨k - 1, by omega0⟩ ⟨(k + 1) % L.edgeCount, Nat.mod_lt _ (by omega0)⟩ ∧
    ¬ L.Adjacent ⟨k, by omega0⟩ ⟨(k - 1 + L.edgeCount - 1) % L.edgeCount, Nat.mod_lt _ (by omega0)⟩ := by
  have hMod1 : (k + 1) % L.edgeCount = k + 1 := Remainder.mod_eq_of_lt hkLt
  have hModKm1 : (k - 1 + 1) % L.edgeCount = k := by
    have hEq : k - 1 + 1 = k := by omega0
    rw [hEq]; exact Remainder.mod_eq_of_lt (by omega0)
  have hModK1 : (k + 1 + 1) % L.edgeCount ≠ k - 1 := by
    cases Nat.decLt (k + 2) L.edgeCount with
    | isTrue hLt =>
        have hE : k + 1 + 1 = k + 2 := by omega0
        rw [hE, Remainder.mod_eq_of_lt hLt]; omega0
    | isFalse hGe =>
        have hEq : k + 1 + 1 = L.edgeCount := by omega0
        rw [hEq]
        have h := Remainder.mul_add_mod L.edgeCount 1 0
        rw [Nat.mul_one, Nat.add_zero] at h
        rw [h, Remainder.mod_eq_of_lt (by omega0)]; omega0
  constructor
  · rintro (hEq | hNext1 | hNext2)
    · have hv := congrArg Fin.val hEq; dsimp only at hv; rw [hMod1] at hv; omega0
    · have hv := congrArg Fin.val hNext1
      change (k - 1 + 1) % L.edgeCount = (k + 1) % L.edgeCount at hv
      rw [hModKm1, hMod1] at hv; omega0
    · have hv := congrArg Fin.val hNext2
      change ((k + 1) % L.edgeCount + 1) % L.edgeCount = k - 1 at hv
      rw [hMod1] at hv; exact hModK1 hv
  · cases decEq k 1 with
    | isTrue hkEq1 =>
        have hPrevMod : (k - 1 + L.edgeCount - 1) % L.edgeCount = L.edgeCount - 1 := by
          rw [hkEq1]
          have hEq : 1 - 1 + L.edgeCount - 1 = L.edgeCount - 1 := by omega0
          rw [hEq]; exact Remainder.mod_eq_of_lt (by omega0)
        rintro (hEq | hNext1 | hNext2)
        · have hv := congrArg Fin.val hEq; dsimp only at hv; rw [hPrevMod, hkEq1] at hv; omega0
        · have hv := congrArg Fin.val hNext1
          change (k + 1) % L.edgeCount = (k - 1 + L.edgeCount - 1) % L.edgeCount at hv
          rw [hMod1, hPrevMod, hkEq1] at hv; omega0
        · have hv := congrArg Fin.val hNext2
          change ((k - 1 + L.edgeCount - 1) % L.edgeCount + 1) % L.edgeCount = k at hv
          rw [hPrevMod] at hv
          have hEqN : L.edgeCount - 1 + 1 = L.edgeCount := by omega0
          rw [hEqN] at hv
          have h := Remainder.mul_add_mod L.edgeCount 1 0
          rw [Nat.mul_one, Nat.add_zero] at h
          rw [h, Remainder.mod_eq_of_lt (by omega0), hkEq1] at hv; omega0
    | isFalse hkNe1 =>
        have hPrevMod : (k - 1 + L.edgeCount - 1) % L.edgeCount = k - 2 := by
          have hEq : k - 1 + L.edgeCount - 1 = L.edgeCount + (k - 2) := by omega0
          rw [hEq]
          have h := Remainder.mul_add_mod L.edgeCount 1 (k - 2)
          rw [Nat.mul_one] at h
          rw [h, Remainder.mod_eq_of_lt (by omega0)]
        rintro (hEq | hNext1 | hNext2)
        · have hv := congrArg Fin.val hEq; dsimp only at hv; rw [hPrevMod] at hv; omega0
        · have hv := congrArg Fin.val hNext1
          change (k + 1) % L.edgeCount = (k - 1 + L.edgeCount - 1) % L.edgeCount at hv
          rw [hMod1, hPrevMod] at hv; omega0
        · have hv := congrArg Fin.val hNext2
          change ((k - 1 + L.edgeCount - 1) % L.edgeCount + 1) % L.edgeCount = k at hv
          rw [hPrevMod] at hv
          have hEq : k - 2 + 1 = k - 1 := by omega0
          rw [hEq, Remainder.mod_eq_of_lt (by omega0)] at hv; omega0

private theorem sepMarginBound_cast_left {s1 s1' s2 : Segment3} (h : s1 = s1')
    (sep : PlaneSeparation s1 s2) (dir : Point3) :
    sepMarginBound (h ▸ sep) dir = sepMarginBound sep dir := by
  subst h; rfl

/-- **Universal Rational Interior Vertex-Jiggle**: for any embedded single-component polygonal loop
`L` with `edgeCount ≥ 4`, any interior vertex `k` (`1 ≤ k`, `k + 1 < L.edgeCount`), any rational
direction `dir` and positive step `ε` staying within the half-margins of the two incident edges
such that `orient3 A B C B' ≠ 0`, replacing `B = L.vertexAt k` with `B' = B + ε · dir` is
constructively `DeltaEquivalent` in 2 explicit `DeltaStep`s and yields an `EmbeddingCertificate`. -/
private def jiggleInteriorVertex (L : PolygonalLoop) (cert : SpatialLink.EmbeddingCertificate ⟨[L]⟩)
    (h4 : 4 ≤ L.edgeCount) (k : Nat) (hk1 : 1 ≤ k) (hkLt : k + 1 < L.edgeCount)
    (dir : Point3) (ε : Rational) (hEps : 0 < ε)
    (hLePrev : ε ≤ minMarginForEdge L cert ⟨k - 1, by omega0⟩ dir)
    (hLeCurr : ε ≤ minMarginForEdge L cert ⟨k, by omega0⟩ dir)
    (hOrient : orient3 (L.vertexAt ⟨k - 1, by omega0⟩) (L.vertexAt ⟨k, by omega0⟩)
      (L.vertexAt ⟨k + 1, hkLt⟩) (Point3.add (L.vertexAt ⟨k, by omega0⟩) (Point3.scale ε dir)) ≠ 0) :
    PProd (DeltaEquivalent ⟨[L]⟩ ⟨[setVertex L k (Point3.add (L.vertexAt ⟨k, by omega0⟩) (Point3.scale ε dir))]⟩)
      (SpatialLink.EmbeddingCertificate
        ⟨[setVertex L k (Point3.add (L.vertexAt ⟨k, by omega0⟩) (Point3.scale ε dir))]⟩) := by
  let A := L.vertexAt ⟨k - 1, by omega0⟩
  let B := L.vertexAt ⟨k, by omega0⟩
  let C := L.vertexAt ⟨k + 1, hkLt⟩
  let B' := Point3.add B (Point3.scale ε dir)
  let L' := setVertex L k B'
  let kPrev : Fin L.edgeCount := ⟨k - 1, by omega0⟩
  let kCurr : Fin L.edgeCount := ⟨k, by omega0⟩
  let kPrev' : Fin L'.edgeCount := ⟨k - 1, by rw [setVertex_edgeCount]; omega0⟩
  let kCurr' : Fin L'.edgeCount := ⟨k, by rw [setVertex_edgeCount]; omega0⟩
  have hLen' : L'.edgeCount = L.edgeCount := setVertex_edgeCount L k B'
  have hEPrev : L.edge kPrev = ⟨A, B⟩ := loop_edge_prev_eq L k hk1 (by omega0)
  have hECurr : L.edge kCurr = ⟨B, C⟩ := loop_edge_curr_eq L k hkLt
  have hEPrev' : L'.edge kPrev' = ⟨A, B'⟩ := setVertex_edge_prev L k B' hk1 (by omega0)
  have hECurr' : L'.edge kCurr' = ⟨B', C⟩ := setVertex_edge_curr L k B' hkLt
  have hAdjEquiv : ∀ (i j : Fin L'.edgeCount),
      L'.Adjacent i j ↔ L.Adjacent ⟨i.val, hLen' ▸ i.isLt⟩ ⟨j.val, hLen' ▸ j.isLt⟩ := by
    intro i j
    set iv := i.val
    set jv := j.val
    unfold PolygonalLoop.Adjacent
    constructor
    · rintro (h | h | h)
      · exact Or.inl (Fin.ext (show iv = jv from congrArg (Fin.val (n := L'.edgeCount)) h))
      · refine Or.inr (Or.inl (Fin.ext ?_))
        have hv : (iv + 1) % L'.edgeCount = jv := congrArg Fin.val h
        rw [hLen'] at hv; exact hv
      · refine Or.inr (Or.inr (Fin.ext ?_))
        have hv : (jv + 1) % L'.edgeCount = iv := congrArg Fin.val h
        rw [hLen'] at hv; exact hv
    · rintro (h | h | h)
      · exact Or.inl (Fin.ext (show iv = jv from congrArg (Fin.val (n := L.edgeCount)) h))
      · refine Or.inr (Or.inl (Fin.ext ?_))
        have hv : (iv + 1) % L.edgeCount = jv := congrArg Fin.val h
        change (iv + 1) % L'.edgeCount = jv
        rw [hLen']; exact hv
      · refine Or.inr (Or.inr (Fin.ext ?_))
        have hv : (jv + 1) % L.edgeCount = iv := congrArg Fin.val h
        change (jv + 1) % L'.edgeCount = iv
        rw [hLen']; exact hv
  have hNextMod : ∀ (m : Nat), (m + 1) % L.edgeCount = k → m < L.edgeCount → m = k - 1 := by
    intro m hMod hmLt
    cases Nat.decLt (m + 1) L.edgeCount with
    | isTrue hLt => rw [Remainder.mod_eq_of_lt hLt] at hMod; omega0
    | isFalse hGe =>
        have hEq : m + 1 = L.edgeCount := by omega0
        rw [hEq] at hMod
        have h := Remainder.mul_add_mod L.edgeCount 1 0
        rw [Nat.mul_one, Nat.add_zero] at h
        rw [h, Remainder.mod_eq_of_lt (by omega0)] at hMod; omega0
  have hNextModPrev : ∀ (m : Nat), (m + 1) % L.edgeCount = k - 1 → m < L.edgeCount →
      m = (k - 1 + L.edgeCount - 1) % L.edgeCount := by
    intro m hMod hmLt
    cases decEq k 1 with
    | isTrue hkEq1 =>
        rw [hkEq1] at hMod ⊢
        have hEq0 : 1 - 1 + L.edgeCount - 1 = L.edgeCount - 1 := by omega0
        rw [hEq0, Remainder.mod_eq_of_lt (by omega0)]
        cases Nat.decLt (m + 1) L.edgeCount with
        | isTrue hLt => rw [Remainder.mod_eq_of_lt hLt] at hMod; omega0
        | isFalse hGe => omega0
    | isFalse hkNe1 =>
        have hEq2 : k - 1 + L.edgeCount - 1 = L.edgeCount + (k - 2) := by omega0
        rw [hEq2]
        have h := Remainder.mul_add_mod L.edgeCount 1 (k - 2)
        rw [Nat.mul_one] at h
        rw [h, Remainder.mod_eq_of_lt (by omega0)]
        cases Nat.decLt (m + 1) L.edgeCount with
        | isTrue hLt => rw [Remainder.mod_eq_of_lt hLt] at hMod; omega0
        | isFalse hGe =>
            have hEq : m + 1 = L.edgeCount := by omega0
            rw [hEq] at hMod
            have h0 := Remainder.mul_add_mod L.edgeCount 1 0
            rw [Nat.mul_one, Nat.add_zero] at h0
            rw [h0, Remainder.mod_eq_of_lt (by omega0)] at hMod; omega0
  have hSepPrev : ∀ (j : Fin L.edgeCount) (hNA : ¬ L.Adjacent kPrev j),
      ε ≤ sepMarginBound (cert.sameComponentSeparated ⟨0, Nat.zero_lt_one⟩ kPrev j hNA) dir :=
    fun j hNA => Order.Basic.le_trans _ _ _ hLePrev (minMarginForEdge_le L cert kPrev j dir hNA)
  have hSepCurr : ∀ (j : Fin L.edgeCount) (hNA : ¬ L.Adjacent kCurr j),
      ε ≤ sepMarginBound (cert.sameComponentSeparated ⟨0, Nat.zero_lt_one⟩ kCurr j hNA) dir :=
    fun j hNA => Order.Basic.le_trans _ _ _ hLeCurr (minMarginForEdge_le L cert kCurr j dir hNA)
  have hSepAB' : ∀ (j : Fin L.edgeCount) (hNA : ¬ L.Adjacent kPrev j),
      PlaneSeparation ⟨A, B'⟩ (L.edge j) := by
    intro j hNA
    let hRaw : PlaneSeparation (L.edge kPrev) (L.edge j) :=
      cert.sameComponentSeparated ⟨0, Nat.zero_lt_one⟩ kPrev j hNA
    have hLe : ε ≤ sepMarginBound hRaw dir := hSepPrev j hNA
    exact planeSep_shift_finish (hEPrev ▸ hRaw) dir hEps
      ((sepMarginBound_cast_left hEPrev hRaw dir).symm ▸ hLe)
  have hSepB'C : ∀ (j : Fin L.edgeCount) (hNA : ¬ L.Adjacent kCurr j),
      PlaneSeparation ⟨B', C⟩ (L.edge j) := by
    intro j hNA
    let hRaw : PlaneSeparation (L.edge kCurr) (L.edge j) :=
      cert.sameComponentSeparated ⟨0, Nat.zero_lt_one⟩ kCurr j hNA
    have hLe : ε ≤ sepMarginBound hRaw dir := hSepCurr j hNA
    exact planeSep_shift_start (hECurr ▸ hRaw) dir hEps
      ((sepMarginBound_cast_left hECurr hRaw dir).symm ▸ hLe)
  have hSepBB'FromPrev : ∀ (j : Fin L.edgeCount) (hNA : ¬ L.Adjacent kPrev j),
      PlaneSeparation ⟨B, B'⟩ (L.edge j) := by
    intro j hNA
    let hRaw : PlaneSeparation (L.edge kPrev) (L.edge j) :=
      cert.sameComponentSeparated ⟨0, Nat.zero_lt_one⟩ kPrev j hNA
    have hLe : ε ≤ sepMarginBound hRaw dir := hSepPrev j hNA
    exact planeSep_shift_both_from_finish (hEPrev ▸ hRaw) dir hEps
      ((sepMarginBound_cast_left hEPrev hRaw dir).symm ▸ hLe)
  have hSepBB'FromCurr : ∀ (j : Fin L.edgeCount) (hNA : ¬ L.Adjacent kCurr j),
      PlaneSeparation ⟨B, B'⟩ (L.edge j) := by
    intro j hNA
    let hRaw : PlaneSeparation (L.edge kCurr) (L.edge j) :=
      cert.sameComponentSeparated ⟨0, Nat.zero_lt_one⟩ kCurr j hNA
    have hLe : ε ≤ sepMarginBound hRaw dir := hSepCurr j hNA
    exact planeSep_shift_both_from_start (hECurr ▸ hRaw) dir hEps
      ((sepMarginBound_cast_left hECurr hRaw dir).symm ▸ hLe)
  let cert' : SpatialLink.EmbeddingCertificate ⟨[L']⟩ :=
    { nondegenerate := by
        intro ⟨c, hc⟩ ⟨i, hi⟩
        match c, hc with
        | 0, _ =>
            change (L'.edge ⟨i, hi⟩).start ≠ (L'.edge ⟨i, hi⟩).finish
            cases decEq i (k - 1) with
            | isTrue hEq =>
                have hiEq : (⟨i, hi⟩ : Fin L'.edgeCount) = kPrev' := Fin.ext hEq
                rw [hiEq, hEPrev']
                exact ne_ad_of_orient3_ne hOrient
            | isFalse hNe1 =>
                cases decEq i k with
                | isTrue hEq2 =>
                    have hiEq : (⟨i, hi⟩ : Fin L'.edgeCount) = kCurr' := Fin.ext hEq2
                    rw [hiEq, hECurr']
                    exact fun h => ne_cd_of_orient3_ne hOrient h.symm
                | isFalse hNe2 =>
                    have hSame := setVertex_edge_other L k B' hk1 (by omega0)
                      ⟨i, hLen' ▸ hi⟩ hNe1 hNe2
                    have hFin : (⟨i, hi⟩ : Fin L'.edgeCount) =
                        ⟨i, by rw [setVertex_edgeCount]; exact hLen' ▸ hi⟩ := Fin.ext rfl
                    rw [hFin, hSame]
                    exact cert.nondegenerate ⟨0, Nat.zero_lt_one⟩ ⟨i, hLen' ▸ hi⟩
      sameComponentSeparated := by
        intro ⟨c, hc⟩ i j hNA'
        match c, hc with
        | 0, _ =>
            change PlaneSeparation (L'.edge i) (L'.edge j)
            let i0 : Fin L.edgeCount := ⟨i.val, hLen' ▸ i.isLt⟩
            let j0 : Fin L.edgeCount := ⟨j.val, hLen' ▸ j.isLt⟩
            have hNA : ¬ L.Adjacent i0 j0 := fun h => hNA' ((hAdjEquiv i j).mpr h)
            have hEdgeAt : ∀ (m : Fin L'.edgeCount),
                (m.val ≠ k - 1 → m.val ≠ k → L'.edge m = L.edge ⟨m.val, hLen' ▸ m.isLt⟩) := by
              intro m h1 h2
              exact setVertex_edge_other L k B' hk1 (by omega0) ⟨m.val, hLen' ▸ m.isLt⟩ h1 h2
            cases decEq i.val (k - 1) with
            | isTrue hi1 =>
                have hiEq : i = kPrev' := Fin.ext hi1
                have hi0Eq : i0 = kPrev := Fin.ext hi1
                have hjNe1 : j.val ≠ k - 1 := fun h => hNA (Or.inl (Fin.ext (by rw [hi1, h])))
                have hjNe2 : j.val ≠ k := fun h => hNA (Or.inr (Or.inl (Fin.ext (by
                  change (i0.val + 1) % L.edgeCount = j0.val
                  dsimp only [i0, j0]; rw [hi1, h]
                  have hE : k - 1 + 1 = k := by omega0
                  rw [hE]; exact Remainder.mod_eq_of_lt (by omega0)))))
                rw [hiEq, hEPrev', hEdgeAt j hjNe1 hjNe2]
                exact hSepAB' j0 (hi0Eq ▸ hNA)
            | isFalse hiNe1 =>
                cases decEq i.val k with
                | isTrue hi2 =>
                    have hiEq : i = kCurr' := Fin.ext hi2
                    have hi0Eq : i0 = kCurr := Fin.ext hi2
                    have hjNe2 : j.val ≠ k := fun h => hNA (Or.inl (Fin.ext (by rw [hi2, h])))
                    have hjNe1 : j.val ≠ k - 1 := fun h => hNA (Or.inr (Or.inr (Fin.ext (by
                      change (j0.val + 1) % L.edgeCount = i0.val
                      dsimp only [i0, j0]; rw [hi2, h]
                      have hE : k - 1 + 1 = k := by omega0
                      rw [hE]; exact Remainder.mod_eq_of_lt (by omega0)))))
                    rw [hiEq, hECurr', hEdgeAt j hjNe1 hjNe2]
                    exact hSepB'C j0 (hi0Eq ▸ hNA)
                | isFalse hiNe2 =>
                    rw [hEdgeAt i hiNe1 hiNe2]
                    cases decEq j.val (k - 1) with
                    | isTrue hj1 =>
                        have hjEq : j = kPrev' := Fin.ext hj1
                        have hj0Eq : j0 = kPrev := Fin.ext hj1
                        rw [hjEq, hEPrev']
                        exact (hSepAB' i0 (fun h => hNA (by
                          have hSym : L.Adjacent i0 j0 := by
                            rcases hj0Eq ▸ h with h1 | h2 | h3
                            · exact Or.inl h1.symm
                            · exact Or.inr (Or.inr h2)
                            · exact Or.inr (Or.inl h3)
                          exact hSym))).symm
                    | isFalse hjNe1 =>
                        cases decEq j.val k with
                        | isTrue hj2 =>
                            have hjEq : j = kCurr' := Fin.ext hj2
                            have hj0Eq : j0 = kCurr := Fin.ext hj2
                            rw [hjEq, hECurr']
                            exact (hSepB'C i0 (fun h => hNA (by
                              have hSym : L.Adjacent i0 j0 := by
                                rcases hj0Eq ▸ h with h1 | h2 | h3
                                · exact Or.inl h1.symm
                                · exact Or.inr (Or.inr h2)
                                · exact Or.inr (Or.inl h3)
                              exact hSym))).symm
                        | isFalse hjNe2 =>
                            rw [hEdgeAt j hjNe1 hjNe2]
                            exact cert.sameComponentSeparated ⟨0, Nat.zero_lt_one⟩ i0 j0 hNA
      distinctComponentsSeparated := by
        intro ⟨c1, hc1⟩ ⟨c2, hc2⟩ hDiff
        match c1, hc1, c2, hc2 with
        | 0, _, 0, _ => exact False.elim (hDiff rfl) }
  let Lmid := insertVertex L kCurr B'
  let step1 : DeltaStep ⟨[L]⟩ ⟨[Lmid]⟩ :=
    { comp := ⟨0, Nat.zero_lt_one⟩
      edgeIdx := kCurr
      apex := B'
      targetEq := rfl
      triangleNondeg := by
        have hTri : deltaTriangle ⟨[L]⟩ ⟨0, Nat.zero_lt_one⟩ kCurr B' = ⟨B, C, B'⟩ := by
          unfold deltaTriangle
          change (⟨(L.edge kCurr).start, (L.edge kCurr).finish, B'⟩ : Triangle3) = ⟨B, C, B'⟩
          rw [hECurr]
        rw [hTri]
        exact triangle_nondeg_of_orient3_ne (orient3_cyc1 hOrient)
      sourceEmbedded := cert
      certificates :=
        { disjointSameComp := by
            intro j hNA
            have hTri : deltaTriangle ⟨[L]⟩ ⟨0, Nat.zero_lt_one⟩ kCurr B' = ⟨B, C, B'⟩ := by
              unfold deltaTriangle
              change (⟨(L.edge kCurr).start, (L.edge kCurr).finish, B'⟩ : Triangle3) = ⟨B, C, B'⟩
              rw [hECurr]
            rw [hTri]
            let hRaw : PlaneSeparation (L.edge kCurr) (L.edge j) :=
              cert.sameComponentSeparated ⟨0, Nat.zero_lt_one⟩ kCurr j hNA
            have hLe : ε ≤ sepMarginBound hRaw dir := hSepCurr j hNA
            exact SegmentTriangleDisjoint.byPlane
              (triSep_of_planeSep_start (hECurr ▸ hRaw) dir hEps
                ((sepMarginBound_cast_left hECurr hRaw dir).symm ▸ hLe))
          disjointOtherComp := by
            intro ⟨c2, hc2⟩ hDiff
            match c2, hc2 with
            | 0, _ => exact False.elim (hDiff rfl)
          sepACSameComp := by
            intro j hjNe hjPrev
            change PlaneSeparation ⟨(L.edge kCurr).start, B'⟩ (L.edge j)
            rw [hECurr]
            cases decEq (L.nextIndex kCurr).val j.val with
            | isTrue hNextV =>
                have hNext : L.nextIndex kCurr = j := Fin.ext hNextV
                have hjMod : j = ⟨(k + 1) % L.edgeCount, Nat.mod_lt _ (by omega0)⟩ := hNext.symm
                rw [hjMod]
                exact hSepBB'FromPrev _ (nonAdj_two_apart L h4 k hk1 hkLt).1
            | isFalse hNextV =>
                have hNA : ¬ L.Adjacent kCurr j := by
                  rintro (h1 | h2 | h3)
                  · exact hjNe h1.symm
                  · exact hNextV (congrArg Fin.val h2)
                  · exact hjPrev h3
                exact hSepBB'FromCurr j hNA
          sepCBSameComp := by
            intro j hjNe hjNext
            change PlaneSeparation ⟨B', (L.edge kCurr).finish⟩ (L.edge j)
            rw [hECurr]
            cases decEq (L.nextIndex j).val kCurr.val with
            | isTrue hPrevV =>
                have hjVal : j.val = k - 1 := hNextMod j.val hPrevV j.isLt
                have hjEq : j = kPrev := Fin.ext hjVal
                rw [hjEq, hEPrev]
                exact skewEdgeSeparatingPlane B' C A B (orient3_cyc2 (orient3_swap_cd hOrient))
            | isFalse hPrevV =>
                have hNA : ¬ L.Adjacent kCurr j := by
                  rintro (h1 | h2 | h3)
                  · exact hjNe h1.symm
                  · exact hjNext h2
                  · exact hPrevV (congrArg Fin.val h3)
                exact hSepB'C j hNA
          sepACOtherComp := by
            intro ⟨c2, hc2⟩ hDiff
            match c2, hc2 with
            | 0, _ => exact False.elim (hDiff rfl)
          sepCBOtherComp := by
            intro ⟨c2, hc2⟩ hDiff
            match c2, hc2 with
            | 0, _ => exact False.elim (hDiff rfl) } }
  have hMidEq : Lmid = insertVertex L' kPrev' B := by
    have hkLtV : k < L.vertices.length := by change k < L.edgeCount; omega0
    have hV : Lmid.vertices = (insertVertex L' kPrev' B).vertices := by
      change listInsertAfter k B' L.vertices =
        listInsertAfter (k - 1) (L.vertices[k]'hkLtV) (listSetAt k B' L.vertices)
      exact (listInsertAfter_listSetAt_prev k B' L.vertices hk1 hkLtV).symm
    cases hLmid : Lmid
    cases hIns : insertVertex L' kPrev' B
    have hV' := hV
    rw [hLmid, hIns] at hV'
    dsimp only at hV'
    cases hV'
    rfl
  let step2 : DeltaStep ⟨[L']⟩ ⟨[Lmid]⟩ :=
    { comp := ⟨0, Nat.zero_lt_one⟩
      edgeIdx := kPrev'
      apex := B
      targetEq := by
        change (⟨[Lmid]⟩ : SpatialLink) = ⟨[insertVertex L' kPrev' B]⟩
        rw [hMidEq]
      triangleNondeg := by
        have hTri : deltaTriangle ⟨[L']⟩ ⟨0, Nat.zero_lt_one⟩ kPrev' B = ⟨A, B', B⟩ := by
          unfold deltaTriangle
          change (⟨(L'.edge kPrev').start, (L'.edge kPrev').finish, B⟩ : Triangle3) = ⟨A, B', B⟩
          rw [hEPrev']
        rw [hTri]
        exact triangle_nondeg_of_orient3_ne (orient3_swap_bc (orient3_swap_cd hOrient))
      sourceEmbedded := cert'
      certificates :=
        { disjointSameComp := by
            intro j hNA'
            have hTri : deltaTriangle ⟨[L']⟩ ⟨0, Nat.zero_lt_one⟩ kPrev' B = ⟨A, B', B⟩ := by
              unfold deltaTriangle
              change (⟨(L'.edge kPrev').start, (L'.edge kPrev').finish, B⟩ : Triangle3) = ⟨A, B', B⟩
              rw [hEPrev']
            rw [hTri]
            change SegmentTriangleDisjoint (L'.edge j) ⟨A, B', B⟩
            let j0 : Fin L.edgeCount := ⟨j.val, hLen' ▸ j.isLt⟩
            have hNA : ¬ L.Adjacent kPrev j0 := fun h => hNA' ((hAdjEquiv kPrev' j).mpr h)
            have hjNe1 : j.val ≠ k - 1 := fun h => hNA (Or.inl (Fin.ext h.symm))
            have hjNe2 : j.val ≠ k := fun h => hNA (Or.inr (Or.inl (Fin.ext (by
              change (k - 1 + 1) % L.edgeCount = j0.val
              dsimp only [j0]; rw [h]
              have hE : k - 1 + 1 = k := by omega0
              rw [hE]; exact Remainder.mod_eq_of_lt (by omega0)))))
            have hEdgeJ : L'.edge j = L.edge j0 :=
              setVertex_edge_other L k B' hk1 (by omega0) j0 hjNe1 hjNe2
            rw [hEdgeJ]
            let hRaw : PlaneSeparation (L.edge kPrev) (L.edge j0) :=
              cert.sameComponentSeparated ⟨0, Nat.zero_lt_one⟩ kPrev j0 hNA
            have hLe : ε ≤ sepMarginBound hRaw dir := hSepPrev j0 hNA
            exact SegmentTriangleDisjoint.byPlane
              (triSep_of_planeSep_finish (hEPrev ▸ hRaw) dir hEps
                ((sepMarginBound_cast_left hEPrev hRaw dir).symm ▸ hLe))
          disjointOtherComp := by
            intro ⟨c2, hc2⟩ hDiff
            match c2, hc2 with
            | 0, _ => exact False.elim (hDiff rfl)
          sepACSameComp := by
            intro j hjNe hjPrev
            change PlaneSeparation ⟨(L'.edge kPrev').start, B⟩ (L'.edge j)
            rw [hEPrev']
            cases decEq j.val kCurr'.val with
            | isTrue hjCurrV =>
                have hjCurr : j = kCurr' := Fin.ext hjCurrV
                rw [hjCurr, hECurr']
                exact skewEdgeSeparatingPlane A B B' C (orient3_swap_cd hOrient)
            | isFalse hjCurrV =>
                let j0 : Fin L.edgeCount := ⟨j.val, hLen' ▸ j.isLt⟩
                have hjNe1 : j.val ≠ k - 1 := fun h => hjNe (Fin.ext h)
                have hjNe2 : j.val ≠ k := hjCurrV
                have hEdgeJ : L'.edge j = L.edge j0 :=
                  setVertex_edge_other L k B' hk1 (by omega0) j0 hjNe1 hjNe2
                rw [hEdgeJ]
                have hNA : ¬ L.Adjacent kPrev j0 := by
                  rintro (h1 | h2 | h3)
                  · exact hjNe1 (congrArg Fin.val h1).symm
                  · have hv := congrArg Fin.val h2
                    change (k - 1 + 1) % L.edgeCount = j.val at hv
                    have hE : k - 1 + 1 = k := by omega0
                    rw [hE, Remainder.mod_eq_of_lt (by omega0)] at hv
                    exact hjNe2 hv.symm
                  · exact hjPrev (Fin.ext (by
                      change (j.val + 1) % L'.edgeCount = k - 1
                      rw [hLen']; exact congrArg Fin.val h3))
                have hRaw := cert.sameComponentSeparated ⟨0, Nat.zero_lt_one⟩ kPrev j0 hNA
                exact hEPrev ▸ hRaw
          sepCBSameComp := by
            intro j hjNe hjNext
            change PlaneSeparation ⟨B, (L'.edge kPrev').finish⟩ (L'.edge j)
            rw [hEPrev']
            let j0 : Fin L.edgeCount := ⟨j.val, hLen' ▸ j.isLt⟩
            have hjNe1 : j.val ≠ k - 1 := fun h => hjNe (Fin.ext h)
            have hjNe2 : j.val ≠ k := fun h => hjNext (Fin.ext (by
              change (k - 1 + 1) % L'.edgeCount = j.val
              rw [hLen', h]
              have hE : k - 1 + 1 = k := by omega0
              rw [hE]; exact Remainder.mod_eq_of_lt (by omega0)))
            have hEdgeJ : L'.edge j = L.edge j0 :=
              setVertex_edge_other L k B' hk1 (by omega0) j0 hjNe1 hjNe2
            rw [hEdgeJ]
            cases decEq (L.nextIndex j0).val kPrev.val with
            | isTrue hPrevV =>
                have hjVal := hNextModPrev j0.val hPrevV j0.isLt
                have hjEq : j0 = ⟨(k - 1 + L.edgeCount - 1) % L.edgeCount, Nat.mod_lt _ (by omega0)⟩ :=
                  Fin.ext hjVal
                rw [hjEq]
                exact hSepBB'FromCurr _ (nonAdj_two_apart L h4 k hk1 hkLt).2
            | isFalse hPrevV =>
                have hNA : ¬ L.Adjacent kPrev j0 := by
                  rintro (h1 | h2 | h3)
                  · exact hjNe1 (congrArg Fin.val h1).symm
                  · have hv := congrArg Fin.val h2
                    change (k - 1 + 1) % L.edgeCount = j.val at hv
                    have hE : k - 1 + 1 = k := by omega0
                    rw [hE, Remainder.mod_eq_of_lt (by omega0)] at hv
                    exact hjNe2 hv.symm
                  · exact hPrevV (congrArg Fin.val h3)
                exact hSepBB'FromPrev j0 hNA
          sepACOtherComp := by
            intro ⟨c2, hc2⟩ hDiff
            match c2, hc2 with
            | 0, _ => exact False.elim (hDiff rfl)
          sepCBOtherComp := by
            intro ⟨c2, hc2⟩ hDiff
            match c2, hc2 with
            | 0, _ => exact False.elim (hDiff rfl) } }
  exact ⟨DeltaEquivalent.trans (DeltaEquivalent.step step1)
    (DeltaEquivalent.symm (DeltaEquivalent.step step2)), cert'⟩

/-! ### 1D collinearity impossibility for embedded 4-gons and 5-gons -/

private theorem collinear_param {a b p : Point3} (hab : a ≠ b)
    (hCross : cross (Point3.sub p a) (Point3.sub b a) = Point3.ofInt 0 0 0) :
    let v := Point3.sub b a
    let t := Point3.dot (Point3.sub p a) v / quadrance v
    p = Point3.add a (Point3.scale t v) := by
  have hvNe : Point3.sub b a ≠ Point3.ofInt 0 0 0 := sub_ne_zero_of_ne (fun h => hab h.symm)
  have hQPos : 0 < quadrance (Point3.sub b a) := quadrance_pos_of_ne_zero hvNe
  have hQNe : quadrance (Point3.sub b a) ≠ 0 := rat_ne_zero_of_pos hQPos
  have hZ0 : Cast.fromInt 0 = (0 : Rational) := by decide
  have hx : (cross (Point3.sub p a) (Point3.sub b a)).x = 0 := (congrArg Point3.x hCross).trans hZ0
  have hy : (cross (Point3.sub p a) (Point3.sub b a)).y = 0 := (congrArg Point3.y hCross).trans hZ0
  have hz : (cross (Point3.sub p a) (Point3.sub b a)).z = 0 := (congrArg Point3.z hCross).trans hZ0
  set v := Point3.sub b a
  set w := Point3.sub p a
  set t := Point3.dot w v / quadrance v
  have hScal : ∀ (c1 c2 : Rational), quadrance v * c1 = quadrance v * c2 → c1 = c2 :=
    fun c1 c2 h => mul_left_cancel_of_nonzero hQNe h
  have hQt : quadrance v * t = Point3.dot w v := by
    dsimp only [t]
    have hComm : quadrance v * (Point3.dot w v / quadrance v) =
        (Point3.dot w v / quadrance v) * quadrance v := by ring1
    rw [hComm, Field.div_mul_cancel_of_ne _ _ hQNe]
  have hX : p.x = a.x + t * v.x := by
    apply hScal
    have h1 : quadrance v * p.x - quadrance v * (a.x + t * v.x) =
        quadrance v * w.x - (quadrance v * t) * v.x := by
      dsimp only [w]; unfold Point3.sub; ring1
    have h2 : quadrance v * w.x - Point3.dot w v * v.x =
        (cross w v).z * v.y - (cross w v).y * v.z := by
      unfold quadrance Point3.dot cross; ring1
    have hZ : quadrance v * p.x - quadrance v * (a.x + t * v.x) = 0 := by
      rw [h1, hQt, h2, hy, hz]; ring1
    have hEq : quadrance v * p.x =
        (quadrance v * p.x - quadrance v * (a.x + t * v.x)) + quadrance v * (a.x + t * v.x) := by ring1
    rw [hEq, hZ]; ring1
  have hY : p.y = a.y + t * v.y := by
    apply hScal
    have h1 : quadrance v * p.y - quadrance v * (a.y + t * v.y) =
        quadrance v * w.y - (quadrance v * t) * v.y := by
      dsimp only [w]; unfold Point3.sub; ring1
    have h2 : quadrance v * w.y - Point3.dot w v * v.y =
        (cross w v).x * v.z - (cross w v).z * v.x := by
      unfold quadrance Point3.dot cross; ring1
    have hZ : quadrance v * p.y - quadrance v * (a.y + t * v.y) = 0 := by
      rw [h1, hQt, h2, hx, hz]; ring1
    have hEq : quadrance v * p.y =
        (quadrance v * p.y - quadrance v * (a.y + t * v.y)) + quadrance v * (a.y + t * v.y) := by ring1
    rw [hEq, hZ]; ring1
  have hZ : p.z = a.z + t * v.z := by
    apply hScal
    have h1 : quadrance v * p.z - quadrance v * (a.z + t * v.z) =
        quadrance v * w.z - (quadrance v * t) * v.z := by
      dsimp only [w]; unfold Point3.sub; ring1
    have h2 : quadrance v * w.z - Point3.dot w v * v.z =
        (cross w v).y * v.x - (cross w v).x * v.y := by
      unfold quadrance Point3.dot cross; ring1
    have hZero : quadrance v * p.z - quadrance v * (a.z + t * v.z) = 0 := by
      rw [h1, hQt, h2, hx, hy]; ring1
    have hEq : quadrance v * p.z =
        (quadrance v * p.z - quadrance v * (a.z + t * v.z)) + quadrance v * (a.z + t * v.z) := by ring1
    rw [hEq, hZero]; ring1
  cases p; dsimp only at hX hY hZ
  unfold Point3.add Point3.scale; rw [hX, hY, hZ]

private theorem interval_disjoint_of_planeSep {a v : Point3} {t1 t2 t3 t4 s : Rational}
    (sep : PlaneSeparation
      ⟨Point3.add a (Point3.scale t1 v), Point3.add a (Point3.scale t2 v)⟩
      ⟨Point3.add a (Point3.scale t3 v), Point3.add a (Point3.scale t4 v)⟩)
    (hs1 : (t1 ≤ s ∧ s ≤ t2) ∨ (t2 ≤ s ∧ s ≤ t1))
    (hs2 : (t3 ≤ s ∧ s ≤ t4) ∨ (t4 ≤ s ∧ s ≤ t3)) : False := by
  let f : Rational → Rational := fun t => Point3.dot sep.normal (Point3.add a (Point3.scale t v))
  have hLin : ∀ t, f t = Point3.dot sep.normal a + t * Point3.dot sep.normal v := fun t => by
    dsimp only [f]; unfold Point3.dot Point3.add Point3.scale; ring1
  have hBetweenLe : ∀ {x y cut : Rational}, f x ≤ cut → f y ≤ cut →
      ((x ≤ s ∧ s ≤ y) ∨ (y ≤ s ∧ s ≤ x)) → f s ≤ cut := by
    intro x y cut hx hy hB
    rw [hLin s]
    rw [hLin x] at hx; rw [hLin y] at hy
    rcases Order.Basic.le_total 0 (Point3.dot sep.normal v) with hPos | hNeg
    · rcases hB with ⟨_, hsy⟩ | ⟨_, hsx⟩
      · exact Order.Basic.le_trans _ _ _
          (Order.Arithmetic.add_le_add_direct (Order.Basic.le_refl _)
            (Order.Arithmetic.mul_le_mul_of_nonneg_right_direct hsy hPos)) hy
      · exact Order.Basic.le_trans _ _ _
          (Order.Arithmetic.add_le_add_direct (Order.Basic.le_refl _)
            (Order.Arithmetic.mul_le_mul_of_nonneg_right_direct hsx hPos)) hx
    · have hNegPos : 0 ≤ -Point3.dot sep.normal v := by
        have h := Order.Arithmetic.neg_le_neg_direct hNeg
        have h0 : -(0 : Rational) = 0 := by ring1
        rw [h0] at h; exact h
      have hDec : ∀ {u w : Rational}, u ≤ w →
          Point3.dot sep.normal a + w * Point3.dot sep.normal v ≤
            Point3.dot sep.normal a + u * Point3.dot sep.normal v := by
        intro u w huw
        have hm := Order.Arithmetic.mul_le_mul_of_nonneg_right_direct huw hNegPos
        have hm' := Order.Arithmetic.neg_le_neg_direct hm
        have h1 : -(w * -Point3.dot sep.normal v) = w * Point3.dot sep.normal v := by ring1
        have h2 : -(u * -Point3.dot sep.normal v) = u * Point3.dot sep.normal v := by ring1
        rw [h1, h2] at hm'
        exact Order.Arithmetic.add_le_add_direct (Order.Basic.le_refl _) hm'
      rcases hB with ⟨hxs, _⟩ | ⟨hys, _⟩
      · exact Order.Basic.le_trans _ _ _ (hDec hxs) hx
      · exact Order.Basic.le_trans _ _ _ (hDec hys) hy
  have hBetweenGe : ∀ {x y bound : Rational}, bound ≤ f x → bound ≤ f y →
      ((x ≤ s ∧ s ≤ y) ∨ (y ≤ s ∧ s ≤ x)) → bound ≤ f s := by
    intro x y bound hx hy hB
    rw [hLin s]
    rw [hLin x] at hx; rw [hLin y] at hy
    rcases Order.Basic.le_total 0 (Point3.dot sep.normal v) with hPos | hNeg
    · rcases hB with ⟨hxs, _⟩ | ⟨hys, _⟩
      · exact Order.Basic.le_trans _ _ _ hx
          (Order.Arithmetic.add_le_add_direct (Order.Basic.le_refl _)
            (Order.Arithmetic.mul_le_mul_of_nonneg_right_direct hxs hPos))
      · exact Order.Basic.le_trans _ _ _ hy
          (Order.Arithmetic.add_le_add_direct (Order.Basic.le_refl _)
            (Order.Arithmetic.mul_le_mul_of_nonneg_right_direct hys hPos))
    · have hNegPos : 0 ≤ -Point3.dot sep.normal v := by
        have h := Order.Arithmetic.neg_le_neg_direct hNeg
        have h0 : -(0 : Rational) = 0 := by ring1
        rw [h0] at h; exact h
      have hDec : ∀ {u w : Rational}, u ≤ w →
          Point3.dot sep.normal a + w * Point3.dot sep.normal v ≤
            Point3.dot sep.normal a + u * Point3.dot sep.normal v := by
        intro u w huw
        have hm := Order.Arithmetic.mul_le_mul_of_nonneg_right_direct huw hNegPos
        have hm' := Order.Arithmetic.neg_le_neg_direct hm
        have h1 : -(w * -Point3.dot sep.normal v) = w * Point3.dot sep.normal v := by ring1
        have h2 : -(u * -Point3.dot sep.normal v) = u * Point3.dot sep.normal v := by ring1
        rw [h1, h2] at hm'
        exact Order.Arithmetic.add_le_add_direct (Order.Basic.le_refl _) hm'
      rcases hB with ⟨_, hsy⟩ | ⟨_, hsx⟩
      · exact Order.Basic.le_trans _ _ _ hy (hDec hsy)
      · exact Order.Basic.le_trans _ _ _ hx (hDec hsx)
  have hLe := hBetweenLe sep.firstStartLe sep.firstFinishLe hs1
  have hGe := hBetweenGe sep.secondStartGe sep.secondFinishGe hs2
  have hContra := Order.Basic.le_trans _ _ _ hGe hLe
  have hLt := Order.Arithmetic.add_lt_add_left_direct sep.marginPositive sep.cut
  have hL : sep.cut + 0 = sep.cut := by ring1
  rw [hL] at hLt
  exact hLt.2 hContra

private theorem interval_strict_sep {a v : Point3} {t1 t2 t3 t4 : Rational}
    (sep : PlaneSeparation
      ⟨Point3.add a (Point3.scale t1 v), Point3.add a (Point3.scale t2 v)⟩
      ⟨Point3.add a (Point3.scale t3 v), Point3.add a (Point3.scale t4 v)⟩) :
    (t1 < t3 ∧ t1 < t4 ∧ t2 < t3 ∧ t2 < t4) ∨
    (t3 < t1 ∧ t3 < t2 ∧ t4 < t1 ∧ t4 < t2) := by
  have hNo : ∀ s, ((t1 ≤ s ∧ s ≤ t2) ∨ (t2 ≤ s ∧ s ≤ t1)) →
      ((t3 ≤ s ∧ s ≤ t4) ∨ (t4 ≤ s ∧ s ≤ t3)) → False :=
    fun s h1 h2 => interval_disjoint_of_planeSep sep h1 h2
  have hIn1 : ∀ s, ratMinSn t1 t2 ≤ s → s ≤ ratMaxSn t1 t2 →
      (t1 ≤ s ∧ s ≤ t2) ∨ (t2 ≤ s ∧ s ≤ t1) := by
    intro s hLo hHi
    unfold ratMinSn at hLo; unfold ratMaxSn at hHi
    by_cases h : t1 ≤ t2
    · rw [ite_eq_left h] at hLo hHi; exact Or.inl ⟨hLo, hHi⟩
    · rw [ite_eq_right h] at hLo hHi; exact Or.inr ⟨hLo, hHi⟩
  have hIn2 : ∀ s, ratMinSn t3 t4 ≤ s → s ≤ ratMaxSn t3 t4 →
      (t3 ≤ s ∧ s ≤ t4) ∨ (t4 ≤ s ∧ s ≤ t3) := by
    intro s hLo hHi
    unfold ratMinSn at hLo; unfold ratMaxSn at hHi
    by_cases h : t3 ≤ t4
    · rw [ite_eq_left h] at hLo hHi; exact Or.inl ⟨hLo, hHi⟩
    · rw [ite_eq_right h] at hLo hHi; exact Or.inr ⟨hLo, hHi⟩
  have hMinLeMax : ∀ x y : Rational, ratMinSn x y ≤ ratMaxSn x y := by
    intro x y; unfold ratMinSn ratMaxSn
    by_cases h : x ≤ y
    · rw [ite_eq_left h, ite_eq_left h]; exact h
    · rw [ite_eq_right h, ite_eq_right h]; exact Order.Arithmetic.le_of_not_gt_direct (fun h' => h h'.1)
  have hLeftLeMax : ∀ x y : Rational, x ≤ ratMaxSn x y ∧ y ≤ ratMaxSn x y := by
    intro x y; unfold ratMaxSn
    by_cases h : x ≤ y
    · rw [ite_eq_left h]; exact ⟨h, Order.Basic.le_refl _⟩
    · rw [ite_eq_right h]; exact ⟨Order.Basic.le_refl _, Order.Arithmetic.le_of_not_gt_direct (fun h' => h h'.1)⟩
  by_cases h12 : ratMaxSn t1 t2 < ratMinSn t3 t4
  · left
    have h1 := hLeftLeMax t1 t2
    exact ⟨rat_lt_of_le_of_lt_sn h1.1 (rat_lt_of_lt_of_le_sn h12 (ratMinSn_le_left t3 t4)),
           rat_lt_of_le_of_lt_sn h1.1 (rat_lt_of_lt_of_le_sn h12 (ratMinSn_le_right t3 t4)),
           rat_lt_of_le_of_lt_sn h1.2 (rat_lt_of_lt_of_le_sn h12 (ratMinSn_le_left t3 t4)),
           rat_lt_of_le_of_lt_sn h1.2 (rat_lt_of_lt_of_le_sn h12 (ratMinSn_le_right t3 t4))⟩
  · have hGe1 := Order.Arithmetic.le_of_not_gt_direct h12
    by_cases h21 : ratMaxSn t3 t4 < ratMinSn t1 t2
    · right
      have h2 := hLeftLeMax t3 t4
      exact ⟨rat_lt_of_le_of_lt_sn h2.1 (rat_lt_of_lt_of_le_sn h21 (ratMinSn_le_left t1 t2)),
             rat_lt_of_le_of_lt_sn h2.1 (rat_lt_of_lt_of_le_sn h21 (ratMinSn_le_right t1 t2)),
             rat_lt_of_le_of_lt_sn h2.2 (rat_lt_of_lt_of_le_sn h21 (ratMinSn_le_left t1 t2)),
             rat_lt_of_le_of_lt_sn h2.2 (rat_lt_of_lt_of_le_sn h21 (ratMinSn_le_right t1 t2))⟩
    · have hGe2 := Order.Arithmetic.le_of_not_gt_direct h21
      let s := ratMaxSn (ratMinSn t1 t2) (ratMinSn t3 t4)
      have hsLo1 := (hLeftLeMax (ratMinSn t1 t2) (ratMinSn t3 t4)).1
      have hsLo2 := (hLeftLeMax (ratMinSn t1 t2) (ratMinSn t3 t4)).2
      have hsHi1 : s ≤ ratMaxSn t1 t2 := by
        change ratMaxSn (ratMinSn t1 t2) (ratMinSn t3 t4) ≤ ratMaxSn t1 t2
        unfold ratMaxSn
        by_cases h : ratMinSn t1 t2 ≤ ratMinSn t3 t4
        · rw [ite_eq_left h]; exact hGe1
        · rw [ite_eq_right h]; exact hMinLeMax t1 t2
      have hsHi2 : s ≤ ratMaxSn t3 t4 := by
        change ratMaxSn (ratMinSn t1 t2) (ratMinSn t3 t4) ≤ ratMaxSn t3 t4
        unfold ratMaxSn
        by_cases h : ratMinSn t1 t2 ≤ ratMinSn t3 t4
        · rw [ite_eq_left h]; exact hMinLeMax t3 t4
        · rw [ite_eq_right h]; exact hGe2
      exact False.elim (hNo s (hIn1 s hsLo1 hsHi1) (hIn2 s hsLo2 hsHi2))

private theorem scale_neg1_zero_sn : Point3.scale (-1) (Point3.ofInt 0 0 0) = Point3.ofInt 0 0 0 := by
  have hZ0 : Cast.fromInt 0 = (0 : Rational) := by decide
  apply Point3.ext <;> (unfold Point3.scale Point3.ofInt; dsimp only; rw [hZ0]; ring1)

private theorem quad_has_noncollinear_triple {p0 p1 p2 p3 : Point3}
    (cert : SpatialLink.EmbeddingCertificate (quadLink p0 p1 p2 p3)) :
    Triangle3.Nondegenerate ⟨p0, p1, p2⟩ ∨ Triangle3.Nondegenerate ⟨p1, p2, p3⟩ := by
  by_cases h012 : cross (Point3.sub p1 p0) (Point3.sub p2 p0) = Point3.ofInt 0 0 0
  · by_cases h123 : cross (Point3.sub p2 p1) (Point3.sub p3 p1) = Point3.ofInt 0 0 0
    · exfalso
      have hp12 : p1 ≠ p2 := cert.nondegenerate ⟨0, Nat.zero_lt_one⟩ ⟨1, by change 1 < 4; decide⟩
      have h0c : cross (Point3.sub p0 p1) (Point3.sub p2 p1) = Point3.ofInt 0 0 0 := by
        have hEq : cross (Point3.sub p0 p1) (Point3.sub p2 p1) =
            Point3.scale (-1) (cross (Point3.sub p1 p0) (Point3.sub p2 p0)) := by
          apply Point3.ext <;> (unfold cross Point3.sub Point3.scale; dsimp only; ring1)
        rw [hEq, h012, scale_neg1_zero_sn]
      have h3c : cross (Point3.sub p3 p1) (Point3.sub p2 p1) = Point3.ofInt 0 0 0 := by
        have hEq : cross (Point3.sub p3 p1) (Point3.sub p2 p1) =
            Point3.scale (-1) (cross (Point3.sub p2 p1) (Point3.sub p3 p1)) := by
          apply Point3.ext <;> (unfold cross Point3.sub Point3.scale; dsimp only; ring1)
        rw [hEq, h123, scale_neg1_zero_sn]
      set v := Point3.sub p2 p1
      set t0 := Point3.dot (Point3.sub p0 p1) v / quadrance v
      set t3 := Point3.dot (Point3.sub p3 p1) v / quadrance v
      have hp0Eq : p0 = Point3.add p1 (Point3.scale t0 v) := collinear_param hp12 h0c
      have hp1Eq : p1 = Point3.add p1 (Point3.scale 0 v) := by
        apply Point3.ext <;> (unfold Point3.add Point3.scale; dsimp only; ring1)
      have hp2Eq : p2 = Point3.add p1 (Point3.scale 1 v) := by
        apply Point3.ext <;> (dsimp only [v]; unfold Point3.add Point3.scale Point3.sub; dsimp only; ring1)
      have hp3Eq : p3 = Point3.add p1 (Point3.scale t3 v) := collinear_param hp12 h3c
      have hSep02 : PlaneSeparation ⟨p0, p1⟩ ⟨p2, p3⟩ :=
        cert.sameComponentSeparated ⟨0, Nat.zero_lt_one⟩ ⟨0, by change 0 < 4; decide⟩
          ⟨2, by change 2 < 4; decide⟩ (by
            rintro (h | h | h)
            · exact (by decide : (0 : Nat) ≠ 2) (congrArg Fin.val h)
            · exact (by decide : (0 + 1) % 4 ≠ 2) (congrArg Fin.val h)
            · exact (by decide : (2 + 1) % 4 ≠ 0) (congrArg Fin.val h))
      have hSep13 : PlaneSeparation ⟨p1, p2⟩ ⟨p3, p0⟩ := by
        have hRaw := cert.sameComponentSeparated ⟨0, Nat.zero_lt_one⟩ ⟨1, by change 1 < 4; decide⟩
          ⟨3, by change 3 < 4; decide⟩ (by
            rintro (h | h | h)
            · exact (by decide : (1 : Nat) ≠ 3) (congrArg Fin.val h)
            · exact (by decide : (1 + 1) % 4 ≠ 3) (congrArg Fin.val h)
            · exact (by decide : (3 + 1) % 4 ≠ 1) (congrArg Fin.val h))
        rw [quad_edge3_eq p0 p1 p2 p3 Nat.zero_lt_one (by change 3 < 4; decide)] at hRaw
        exact hRaw
      have hSep02' : PlaneSeparation
          ⟨Point3.add p1 (Point3.scale t0 v), Point3.add p1 (Point3.scale 0 v)⟩
          ⟨Point3.add p1 (Point3.scale 1 v), Point3.add p1 (Point3.scale t3 v)⟩ := by
        rw [← hp0Eq, ← hp1Eq, ← hp2Eq, ← hp3Eq]; exact hSep02
      have hSep13' : PlaneSeparation
          ⟨Point3.add p1 (Point3.scale 0 v), Point3.add p1 (Point3.scale 1 v)⟩
          ⟨Point3.add p1 (Point3.scale t3 v), Point3.add p1 (Point3.scale t0 v)⟩ := by
        rw [← hp0Eq, ← hp1Eq, ← hp2Eq, ← hp3Eq]; exact hSep13
      have hLtMin : ∀ {a x y : Rational}, a < x → a < y → a < ratMinSn x y := by
        intro a x y hx hy; unfold ratMinSn; by_cases h : x ≤ y
        · rw [ite_eq_left h]; exact hx
        · rw [ite_eq_right h]; exact hy
      rcases interval_strict_sep hSep02' with ⟨h02, h03, h12, h13⟩ | ⟨h20, h21, h30, h31⟩
      · exact interval_disjoint_of_planeSep (s := ratMinSn 1 t3) hSep13'
          (Or.inl ⟨(hLtMin h12 h13).1, ratMinSn_le_left _ _⟩)
          (Or.inr ⟨(hLtMin h02 h03).1, ratMinSn_le_right _ _⟩)
      · exact interval_disjoint_of_planeSep (s := ratMinSn 0 t0) hSep13'
          (Or.inr ⟨(hLtMin h21 h20).1, ratMinSn_le_left _ _⟩)
          (Or.inl ⟨(hLtMin h31 h30).1, ratMinSn_le_right _ _⟩)
    · exact Or.inr (quadrance_pos_of_ne_zero h123)
  · exact Or.inl (quadrance_pos_of_ne_zero h012)

private theorem pent_edge4_eq (p0 p1 p2 p3 p4 : Point3)
    (hc : 0 < (pentLink p0 p1 p2 p3 p4).componentCount)
    (hi : 4 < ((pentLink p0 p1 p2 p3 p4).componentAt ⟨0, hc⟩).edgeCount) :
    ((pentLink p0 p1 p2 p3 p4).componentAt ⟨0, hc⟩).edge ⟨4, hi⟩ = ⟨p4, p0⟩ :=
  Segment3.ext rfl
    (list_getElem_eq_idx_sn [p0, p1, p2, p3, p4] ((4 + 1) % 5) 0 (by decide) _ (by change 0 < 5; decide))

private theorem pent_has_noncollinear_triple {p0 p1 p2 p3 p4 : Point3}
    (cert : SpatialLink.EmbeddingCertificate (pentLink p0 p1 p2 p3 p4)) :
    Triangle3.Nondegenerate ⟨p0, p1, p2⟩ ∨
    Triangle3.Nondegenerate ⟨p1, p2, p3⟩ ∨
    Triangle3.Nondegenerate ⟨p2, p3, p4⟩ := by
  by_cases h012 : cross (Point3.sub p1 p0) (Point3.sub p2 p0) = Point3.ofInt 0 0 0
  · by_cases h123 : cross (Point3.sub p2 p1) (Point3.sub p3 p1) = Point3.ofInt 0 0 0
    · by_cases h234 : cross (Point3.sub p3 p2) (Point3.sub p4 p2) = Point3.ofInt 0 0 0
      · exfalso
        have hp12 : p1 ≠ p2 := cert.nondegenerate ⟨0, Nat.zero_lt_one⟩ ⟨1, by change 1 < 5; decide⟩
        have hp23 : p2 ≠ p3 := cert.nondegenerate ⟨0, Nat.zero_lt_one⟩ ⟨2, by change 2 < 5; decide⟩
        have h0c : cross (Point3.sub p0 p1) (Point3.sub p2 p1) = Point3.ofInt 0 0 0 := by
          have hEq : cross (Point3.sub p0 p1) (Point3.sub p2 p1) =
              Point3.scale (-1) (cross (Point3.sub p1 p0) (Point3.sub p2 p0)) := by
            apply Point3.ext <;> (unfold cross Point3.sub Point3.scale; dsimp only; ring1)
          rw [hEq, h012, scale_neg1_zero_sn]
        have h3c : cross (Point3.sub p3 p1) (Point3.sub p2 p1) = Point3.ofInt 0 0 0 := by
          have hEq : cross (Point3.sub p3 p1) (Point3.sub p2 p1) =
              Point3.scale (-1) (cross (Point3.sub p2 p1) (Point3.sub p3 p1)) := by
            apply Point3.ext <;> (unfold cross Point3.sub Point3.scale; dsimp only; ring1)
          rw [hEq, h123, scale_neg1_zero_sn]
        set v := Point3.sub p2 p1
        set t0 := Point3.dot (Point3.sub p0 p1) v / quadrance v
        set t3 := Point3.dot (Point3.sub p3 p1) v / quadrance v
        have hp0Eq : p0 = Point3.add p1 (Point3.scale t0 v) := collinear_param hp12 h0c
        have hp1Eq : p1 = Point3.add p1 (Point3.scale 0 v) := by
          apply Point3.ext <;> (unfold Point3.add Point3.scale; dsimp only; ring1)
        have hp2Eq : p2 = Point3.add p1 (Point3.scale 1 v) := by
          apply Point3.ext <;> (dsimp only [v]; unfold Point3.add Point3.scale Point3.sub; dsimp only; ring1)
        have hp3Eq : p3 = Point3.add p1 (Point3.scale t3 v) := collinear_param hp12 h3c
        have h4c23 : cross (Point3.sub p4 p2) (Point3.sub p3 p2) = Point3.ofInt 0 0 0 := by
          have hEq : cross (Point3.sub p4 p2) (Point3.sub p3 p2) =
              Point3.scale (-1) (cross (Point3.sub p3 p2) (Point3.sub p4 p2)) := by
            apply Point3.ext <;> (unfold cross Point3.sub Point3.scale; dsimp only; ring1)
          rw [hEq, h234, scale_neg1_zero_sn]
        have hp4On23 := collinear_param hp23 h4c23
        set s4 := Point3.dot (Point3.sub p4 p2) (Point3.sub p3 p2) / quadrance (Point3.sub p3 p2)
        set t4 := (1 : Rational) + s4 * (t3 - 1)
        have hp4Eq : p4 = Point3.add p1 (Point3.scale t4 v) := by
          have h32 : Point3.sub p3 p2 = Point3.scale (t3 - 1) v := by
            rw [hp3Eq, hp2Eq]
            apply Point3.ext <;> (unfold Point3.sub Point3.add Point3.scale; dsimp only; ring1)
          have hStep : Point3.add p2 (Point3.scale s4 (Point3.sub p3 p2)) =
              Point3.add p1 (Point3.scale t4 v) := by
            rw [h32, hp2Eq]
            apply Point3.ext <;> (dsimp only [t4]; unfold Point3.add Point3.scale; dsimp only; ring1)
          exact hp4On23.trans hStep
        have hSep02 : PlaneSeparation ⟨p0, p1⟩ ⟨p2, p3⟩ :=
          cert.sameComponentSeparated ⟨0, Nat.zero_lt_one⟩ ⟨0, by change 0 < 5; decide⟩
            ⟨2, by change 2 < 5; decide⟩ (by
              rintro (h | h | h)
              · exact (by decide : (0 : Nat) ≠ 2) (congrArg Fin.val h)
              · exact (by decide : (0 + 1) % 5 ≠ 2) (congrArg Fin.val h)
              · exact (by decide : (2 + 1) % 5 ≠ 0) (congrArg Fin.val h))
        have hSep03 : PlaneSeparation ⟨p0, p1⟩ ⟨p3, p4⟩ :=
          cert.sameComponentSeparated ⟨0, Nat.zero_lt_one⟩ ⟨0, by change 0 < 5; decide⟩
            ⟨3, by change 3 < 5; decide⟩ (by
              rintro (h | h | h)
              · exact (by decide : (0 : Nat) ≠ 3) (congrArg Fin.val h)
              · exact (by decide : (0 + 1) % 5 ≠ 3) (congrArg Fin.val h)
              · exact (by decide : (3 + 1) % 5 ≠ 0) (congrArg Fin.val h))
        have hSep14 : PlaneSeparation ⟨p1, p2⟩ ⟨p4, p0⟩ := by
          have hRaw := cert.sameComponentSeparated ⟨0, Nat.zero_lt_one⟩ ⟨1, by change 1 < 5; decide⟩
            ⟨4, by change 4 < 5; decide⟩ (by
              rintro (h | h | h)
              · exact (by decide : (1 : Nat) ≠ 4) (congrArg Fin.val h)
              · exact (by decide : (1 + 1) % 5 ≠ 4) (congrArg Fin.val h)
              · exact (by decide : (4 + 1) % 5 ≠ 1) (congrArg Fin.val h))
          rw [pent_edge4_eq p0 p1 p2 p3 p4 Nat.zero_lt_one (by change 4 < 5; decide)] at hRaw
          exact hRaw
        have hSep02' : PlaneSeparation
            ⟨Point3.add p1 (Point3.scale t0 v), Point3.add p1 (Point3.scale 0 v)⟩
            ⟨Point3.add p1 (Point3.scale 1 v), Point3.add p1 (Point3.scale t3 v)⟩ := by
          rw [← hp0Eq, ← hp1Eq, ← hp2Eq, ← hp3Eq]; exact hSep02
        have hSep03' : PlaneSeparation
            ⟨Point3.add p1 (Point3.scale t0 v), Point3.add p1 (Point3.scale 0 v)⟩
            ⟨Point3.add p1 (Point3.scale t3 v), Point3.add p1 (Point3.scale t4 v)⟩ := by
          rw [← hp0Eq, ← hp1Eq, ← hp3Eq, ← hp4Eq]; exact hSep03
        have hSep14' : PlaneSeparation
            ⟨Point3.add p1 (Point3.scale 0 v), Point3.add p1 (Point3.scale 1 v)⟩
            ⟨Point3.add p1 (Point3.scale t4 v), Point3.add p1 (Point3.scale t0 v)⟩ := by
          rw [← hp0Eq, ← hp1Eq, ← hp2Eq, ← hp4Eq]; exact hSep14
        have hLtMin : ∀ {a x y : Rational}, a < x → a < y → a < ratMinSn x y := by
          intro a x y hx hy; unfold ratMinSn; by_cases h : x ≤ y
          · rw [ite_eq_left h]; exact hx
          · rw [ite_eq_right h]; exact hy
        rcases interval_strict_sep hSep02' with ⟨h02, h03, h12, h13⟩ | ⟨h20, h21, h30, h31⟩
        · rcases interval_strict_sep hSep03' with ⟨_, h04, _, h14⟩ | ⟨h30', _, _, _⟩
          · exact interval_disjoint_of_planeSep (s := ratMinSn 1 t4) hSep14'
              (Or.inl ⟨(hLtMin h12 h14).1, ratMinSn_le_left _ _⟩)
              (Or.inr ⟨(hLtMin h02 h04).1, ratMinSn_le_right _ _⟩)
          · exact rat_lt_asymm_sn h03 h30'
        · rcases interval_strict_sep hSep03' with ⟨h03', _, _, _⟩ | ⟨_, _, h40, h41⟩
          · exact rat_lt_asymm_sn h30 h03'
          · exact interval_disjoint_of_planeSep (s := ratMinSn 0 t0) hSep14'
              (Or.inr ⟨(hLtMin h21 h20).1, ratMinSn_le_left _ _⟩)
              (Or.inl ⟨(hLtMin h41 h40).1, ratMinSn_le_right _ _⟩)
      · exact Or.inr (Or.inr (quadrance_pos_of_ne_zero h234))
    · exact Or.inr (Or.inl (quadrance_pos_of_ne_zero h123))
  · exact Or.inl (quadrance_pos_of_ne_zero h012)

/-! ### Perturbation helpers and `EmbeddingCertificate`-only 4-stick & 5-stick unknottedness -/

private theorem orient3_add_scale_4 (a b c d dir : Point3) (ε : Rational) :
    orient3 a b c (Point3.add d (Point3.scale ε dir)) =
      orient3 a b c d + ε * Point3.dot (cross (Point3.sub b a) (Point3.sub c a)) dir := by
  unfold orient3 Point3.dot Point3.add Point3.scale Point3.sub cross; ring1

private theorem orient3_add_scale_3 (a b c d dir : Point3) (ε : Rational) :
    orient3 a b (Point3.add c (Point3.scale ε dir)) d =
      orient3 a b c d + ε * Point3.dot (cross (Point3.sub d a) (Point3.sub b a)) dir := by
  unfold orient3 Point3.dot Point3.add Point3.scale Point3.sub cross; ring1

private theorem orient3_add_scale_2 (a b c d dir : Point3) (ε : Rational) :
    orient3 a (Point3.add b (Point3.scale ε dir)) c d =
      orient3 a b c d + ε * Point3.dot (cross (Point3.sub c a) (Point3.sub d a)) dir := by
  unfold orient3 Point3.dot Point3.add Point3.scale Point3.sub cross; ring1

private theorem orient3_self_mid (a b c : Point3) : orient3 a b c b = 0 := by
  unfold orient3 Point3.dot Point3.sub cross; ring1

private theorem cross_add_scale_left (a b c dir : Point3) (ε : Rational) :
    cross (Point3.sub (Point3.add a (Point3.scale ε dir)) b) (Point3.sub c b) =
      Point3.add (cross (Point3.sub a b) (Point3.sub c b))
        (Point3.scale ε (cross dir (Point3.sub c b))) := by
  apply Point3.ext <;> (unfold cross Point3.sub Point3.add Point3.scale; dsimp only; ring1)

private def firstNonzeroCoordPair (base step : Point3) : Rational × Rational :=
  if step.x ≠ 0 then (base.x, step.x)
  else if step.y ≠ 0 then (base.y, step.y)
  else (base.z, step.z)

private theorem firstNonzeroCoordPair_ne {base step : Point3} (hStep : step ≠ Point3.ofInt 0 0 0) :
    (firstNonzeroCoordPair base step).2 ≠ 0 := by
  have hZ0 : Cast.fromInt 0 = (0 : Rational) := by decide
  unfold firstNonzeroCoordPair
  by_cases hx : step.x ≠ 0
  · rw [ite_eq_left hx]; exact hx
  · rw [ite_eq_right hx]
    by_cases hy : step.y ≠ 0
    · rw [ite_eq_left hy]; exact hy
    · rw [ite_eq_right hy]
      intro hz
      have hx0 : step.x = 0 := by cases decEq step.x 0 with | isTrue h => exact h | isFalse h => exact False.elim (hx h)
      have hy0 : step.y = 0 := by cases decEq step.y 0 with | isTrue h => exact h | isFalse h => exact False.elim (hy h)
      apply hStep
      cases step; dsimp only at hx0 hy0 hz
      unfold Point3.ofInt; rw [hx0, hy0, hz, hZ0]

private theorem add_scale_ne_zero_of_pair {base step : Point3} {ε : Rational}
    (hNe : (firstNonzeroCoordPair base step).1 + ε * (firstNonzeroCoordPair base step).2 ≠ 0) :
    Point3.add base (Point3.scale ε step) ≠ Point3.ofInt 0 0 0 := by
  have hZ0 : Cast.fromInt 0 = (0 : Rational) := by decide
  intro hZ
  apply hNe
  unfold firstNonzeroCoordPair
  by_cases hx : step.x ≠ 0
  · rw [ite_eq_left hx]; exact (congrArg Point3.x hZ).trans hZ0
  · rw [ite_eq_right hx]
    by_cases hy : step.y ≠ 0
    · rw [ite_eq_left hy]; exact (congrArg Point3.y hZ).trans hZ0
    · rw [ite_eq_right hy]; exact (congrArg Point3.z hZ).trans hZ0

private theorem triangle_nondeg_perm_abc {a b c : Point3}
    (h : Triangle3.Nondegenerate ⟨a, b, c⟩) :
    Triangle3.Nondegenerate ⟨b, c, a⟩ ∧ Triangle3.Nondegenerate ⟨a, c, b⟩ := by
  unfold Triangle3.Nondegenerate Triangle3.normal at h ⊢
  dsimp only at h ⊢
  have hv1 : cross (Point3.sub c b) (Point3.sub a b) = cross (Point3.sub b a) (Point3.sub c a) := by
    apply Point3.ext <;> (unfold cross Point3.sub; dsimp only; ring1)
  have hv2 : cross (Point3.sub c a) (Point3.sub b a) =
      Point3.scale (-1) (cross (Point3.sub b a) (Point3.sub c a)) := by
    apply Point3.ext <;> (unfold cross Point3.sub Point3.scale; dsimp only; ring1)
  have hq2 : ∀ u : Point3, quadrance (Point3.scale (-1) u) = quadrance u := fun u => by
    unfold quadrance Point3.dot Point3.scale; dsimp only; ring1
  rw [hv1, hv2, hq2]; exact ⟨h, h⟩

private theorem triangle_nondeg_of_add_scale_first {a b c dir : Point3} {ε : Rational}
    (hPair : (firstNonzeroCoordPair (cross (Point3.sub a b) (Point3.sub c b))
      (cross dir (Point3.sub c b))).1 +
      ε * (firstNonzeroCoordPair (cross (Point3.sub a b) (Point3.sub c b))
        (cross dir (Point3.sub c b))).2 ≠ 0) :
    Triangle3.Nondegenerate ⟨Point3.add a (Point3.scale ε dir), b, c⟩ := by
  have hNe := add_scale_ne_zero_of_pair hPair
  have hNe' : cross (Point3.sub (Point3.add a (Point3.scale ε dir)) b) (Point3.sub c b) ≠
      Point3.ofInt 0 0 0 := (cross_add_scale_left a b c dir ε).symm ▸ hNe
  have hBac : Triangle3.Nondegenerate ⟨b, Point3.add a (Point3.scale ε dir), c⟩ :=
    quadrance_pos_of_ne_zero hNe'
  exact (triangle_nondeg_perm_abc (triangle_nondeg_perm_abc hBac).1).2

private theorem ne_finish_of_planeSep {a b c d : Point3} (sep : PlaneSeparation ⟨a, b⟩ ⟨c, d⟩) :
    b ≠ d := by
  intro hEq
  have hLe : Point3.dot sep.normal b ≤ sep.cut := sep.firstFinishLe
  have hGe : sep.cut + sep.margin ≤ Point3.dot sep.normal d := sep.secondFinishGe
  have hLe' : Point3.dot sep.normal d ≤ sep.cut := hEq ▸ hLe
  have hContra := Order.Basic.le_trans _ _ _ hGe hLe'
  have hLt := Order.Arithmetic.add_lt_add_left_direct sep.marginPositive sep.cut
  have hL : sep.cut + 0 = sep.cut := by ring1
  rw [hL] at hLt
  exact hLt.2 hContra

private theorem fourStick_of_012 {p0 p1 p2 p3 : Point3}
    (cert : SpatialLink.EmbeddingCertificate (quadLink p0 p1 p2 p3))
    (h012 : Triangle3.Nondegenerate ⟨p0, p1, p2⟩) :
    ∃ (a b c : Point3), Triangle3.Nondegenerate ⟨a, b, c⟩ ∧
      DeltaEquivalent (quadLink p0 p1 p2 p3) (triangleLink a b c) := by
  let L0 : PolygonalLoop := ⟨[p0, p1, p2, p3], by change 3 ≤ 4; decide⟩
  have hp30 : p3 ≠ p0 := by
    have h := cert.nondegenerate ⟨0, Nat.zero_lt_one⟩ ⟨3, by change 3 < 4; decide⟩
    rw [quad_edge3_eq p0 p1 p2 p3 Nat.zero_lt_one (by change 3 < 4; decide)] at h
    exact h
  have hp23 : p2 ≠ p3 := cert.nondegenerate ⟨0, Nat.zero_lt_one⟩ ⟨2, by change 2 < 4; decide⟩
  -- Step 1: jiggle p1 → p1' avoiding plane(p0,p1,p2) and lines (p0,p3), (p2,p3)
  let n012 := cross (Point3.sub p1 p0) (Point3.sub p2 p0)
  let s03 := perpSelector (Point3.sub p3 p0)
  let s23 := perpSelector (Point3.sub p3 p2)
  let ns1 : List Point3 := [n012, s03, s23]
  have hNs1 : ∀ n ∈ ns1, n ≠ Point3.ofInt 0 0 0 := by
    intro n hm; dsimp only [ns1] at hm
    cases hm with
    | head => exact cross_ne_zero_of_nondeg h012
    | tail _ hm1 =>
        cases hm1 with
        | head => exact perpSelector_ne_zero (sub_ne_zero_of_ne hp30)
        | tail _ hm2 =>
            cases hm2 with
            | head => exact perpSelector_ne_zero (sub_ne_zero_of_ne (fun h => hp23 h.symm))
            | tail _ hEmp => cases hEmp
  let dir1 := findGoodDirection ns1
  have hD1 := findGoodDirection_spec ns1 hNs1
  have hDot012 : Point3.dot n012 dir1 ≠ 0 := hD1 n012 (List.Mem.head _)
  have hCross03 : cross dir1 (Point3.sub p3 p0) ≠ Point3.ofInt 0 0 0 :=
    cross_ne_zero_of_perpSelector (hD1 s03 (List.Mem.tail _ (List.Mem.head _)))
  have hCross23 : cross dir1 (Point3.sub p3 p2) ≠ Point3.ofInt 0 0 0 :=
    cross_ne_zero_of_perpSelector (hD1 s23 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
  let pair03 := firstNonzeroCoordPair (cross (Point3.sub p1 p0) (Point3.sub p3 p0)) (cross dir1 (Point3.sub p3 p0))
  let pair23 := firstNonzeroCoordPair (cross (Point3.sub p1 p2) (Point3.sub p3 p2)) (cross dir1 (Point3.sub p3 p2))
  let avoid1 : List (Rational × Rational) := [pair03, pair23]
  let ε1 := ratMinSn (ratMinSn (minMarginForEdge L0 cert ⟨0, by change 0 < 4; decide⟩ dir1)
    (minMarginForEdge L0 cert ⟨1, by change 1 < 4; decide⟩ dir1)) (minAvoidBound avoid1)
  have hEps1 : 0 < ε1 := ratMinSn_pos (ratMinSn_pos (minMarginForEdge_pos L0 cert _ dir1)
    (minMarginForEdge_pos L0 cert _ dir1)) (minAvoidBound_pos avoid1)
  let p1' := Point3.add p1 (Point3.scale ε1 dir1)
  have hOr1 : orient3 p0 p1 p2 p1' ≠ 0 := by
    dsimp only [p1']; rw [orient3_add_scale_4, orient3_self_mid]
    have h0 : 0 + ε1 * Point3.dot n012 dir1 = ε1 * Point3.dot n012 dir1 := by ring1
    rw [h0]; exact Field.mul_ne_zero_direct (rat_ne_zero_of_pos hEps1) hDot012
  have hJ1 := jiggleInteriorVertex L0 cert (Nat.le_refl 4) 1 (Nat.le_refl 1)
    (by change 2 < 4; decide) dir1 ε1 hEps1
    (Order.Basic.le_trans _ _ _ (ratMinSn_le_left _ _) (ratMinSn_le_left _ _))
    (Order.Basic.le_trans _ _ _ (ratMinSn_le_left _ _) (ratMinSn_le_right _ _)) hOr1
  have hNondeg103 : Triangle3.Nondegenerate ⟨p1', p0, p3⟩ :=
    triangle_nondeg_of_add_scale_first (avoid_linear_ne_zero (List.Mem.head _)
      (firstNonzeroCoordPair_ne hCross03) hEps1 (ratMinSn_le_right _ _))
  have hNondeg123 : Triangle3.Nondegenerate ⟨p1', p2, p3⟩ :=
    triangle_nondeg_of_add_scale_first (avoid_linear_ne_zero (List.Mem.tail _ (List.Mem.head _))
      (firstNonzeroCoordPair_ne hCross23) hEps1 (ratMinSn_le_right _ _))
  -- Step 2: jiggle p2 → p2' on quadLink p0 p1' p2 p3 avoiding plane(p1',p2,p3) and plane(p0,p1',p3)
  let L1 : PolygonalLoop := ⟨[p0, p1', p2, p3], by change 3 ≤ 4; decide⟩
  let cert1 : SpatialLink.EmbeddingCertificate ⟨[L1]⟩ := hJ1.2
  let n123 := cross (Point3.sub p2 p1') (Point3.sub p3 p1')
  let n031 := cross (Point3.sub p3 p0) (Point3.sub p1' p0)
  have h031 : Triangle3.Nondegenerate ⟨p0, p3, p1'⟩ := (triangle_nondeg_perm_abc hNondeg103).1
  let ns2 : List Point3 := [n123, n031]
  have hNs2 : ∀ n ∈ ns2, n ≠ Point3.ofInt 0 0 0 := by
    intro n hm; dsimp only [ns2] at hm
    cases hm with
    | head => exact cross_ne_zero_of_nondeg hNondeg123
    | tail _ hm1 =>
        cases hm1 with
        | head => exact cross_ne_zero_of_nondeg h031
        | tail _ hEmp => cases hEmp
  let dir2 := findGoodDirection ns2
  have hD2 := findGoodDirection_spec ns2 hNs2
  have hDot123 : Point3.dot n123 dir2 ≠ 0 := hD2 n123 (List.Mem.head _)
  have hDot031 : Point3.dot n031 dir2 ≠ 0 := hD2 n031 (List.Mem.tail _ (List.Mem.head _))
  let avoid2 : List (Rational × Rational) := [(orient3 p0 p1' p2 p3, Point3.dot n031 dir2)]
  let ε2 := ratMinSn (ratMinSn (minMarginForEdge L1 cert1 ⟨1, by change 1 < 4; decide⟩ dir2)
    (minMarginForEdge L1 cert1 ⟨2, by change 2 < 4; decide⟩ dir2)) (minAvoidBound avoid2)
  have hEps2 : 0 < ε2 := ratMinSn_pos (ratMinSn_pos (minMarginForEdge_pos L1 cert1 _ dir2)
    (minMarginForEdge_pos L1 cert1 _ dir2)) (minAvoidBound_pos avoid2)
  let p2' := Point3.add p2 (Point3.scale ε2 dir2)
  have hOr2 : orient3 p1' p2 p3 p2' ≠ 0 := by
    dsimp only [p2']; rw [orient3_add_scale_4, orient3_self_mid]
    have h0 : 0 + ε2 * Point3.dot n123 dir2 = ε2 * Point3.dot n123 dir2 := by ring1
    rw [h0]; exact Field.mul_ne_zero_direct (rat_ne_zero_of_pos hEps2) hDot123
  have hJ2 := jiggleInteriorVertex L1 cert1 (Nat.le_refl 4) 2 (by decide)
    (by change 3 < 4; decide) dir2 ε2 hEps2
    (Order.Basic.le_trans _ _ _ (ratMinSn_le_left _ _) (ratMinSn_le_left _ _))
    (Order.Basic.le_trans _ _ _ (ratMinSn_le_left _ _) (ratMinSn_le_right _ _)) hOr2
  have hVol' : orient3 p0 p1' p2' p3 ≠ 0 := by
    dsimp only [p2']; rw [orient3_add_scale_3]
    exact avoid_linear_ne_zero (List.Mem.head _) hDot031 hEps2 (ratMinSn_le_right _ _)
  exact ⟨p0, p2', p3, triangle_nondeg_of_orient3_ne (orient3_acdb hVol'),
    DeltaEquivalent.trans hJ1.1 (DeltaEquivalent.trans hJ2.1 (fourStick_deltaEquivalent_triangle hVol').1)⟩

/-- **Unconditional 4-stick unknottedness theorem** (zero coplanarity / general-position
hypotheses): EVERY embedded 4-stick rational polygon in `ℚ³` (even planar!) is constructively
`DeltaEquivalent` to a nondegenerate rational triangle. -/
theorem fourStick_embedded_deltaEquivalent_triangle {p0 p1 p2 p3 : Point3}
    (cert : SpatialLink.EmbeddingCertificate (quadLink p0 p1 p2 p3)) :
    ∃ (a b c : Point3), Triangle3.Nondegenerate ⟨a, b, c⟩ ∧
      DeltaEquivalent (quadLink p0 p1 p2 p3) (triangleLink a b c) := by
  by_cases hVol : orient3 p0 p1 p2 p3 = 0
  · rcases quad_has_noncollinear_triple cert with h012 | h123
    · exact fourStick_of_012 cert h012
    · -- Jiggle p2 → p2' avoiding plane(p1,p2,p3) and line(p0,p1) so (p0,p1,p2') is non-degenerate
      let L0 : PolygonalLoop := ⟨[p0, p1, p2, p3], by change 3 ≤ 4; decide⟩
      have hp01 : p0 ≠ p1 := cert.nondegenerate ⟨0, Nat.zero_lt_one⟩ ⟨0, by change 0 < 4; decide⟩
      let n123 := cross (Point3.sub p2 p1) (Point3.sub p3 p1)
      let s01 := perpSelector (Point3.sub p1 p0)
      let ns : List Point3 := [n123, s01]
      have hNs : ∀ n ∈ ns, n ≠ Point3.ofInt 0 0 0 := by
        intro n hm; dsimp only [ns] at hm
        cases hm with
        | head => exact cross_ne_zero_of_nondeg h123
        | tail _ hm1 =>
            cases hm1 with
            | head => exact perpSelector_ne_zero (sub_ne_zero_of_ne (fun h => hp01 h.symm))
            | tail _ hEmp => cases hEmp
      let dir := findGoodDirection ns
      have hD := findGoodDirection_spec ns hNs
      have hDot123 : Point3.dot n123 dir ≠ 0 := hD n123 (List.Mem.head _)
      have hCross01 : cross dir (Point3.sub p1 p0) ≠ Point3.ofInt 0 0 0 :=
        cross_ne_zero_of_perpSelector (hD s01 (List.Mem.tail _ (List.Mem.head _)))
      let pair01 := firstNonzeroCoordPair (cross (Point3.sub p2 p0) (Point3.sub p1 p0)) (cross dir (Point3.sub p1 p0))
      let avoid : List (Rational × Rational) := [pair01]
      let ε := ratMinSn (ratMinSn (minMarginForEdge L0 cert ⟨1, by change 1 < 4; decide⟩ dir)
        (minMarginForEdge L0 cert ⟨2, by change 2 < 4; decide⟩ dir)) (minAvoidBound avoid)
      have hEps : 0 < ε := ratMinSn_pos (ratMinSn_pos (minMarginForEdge_pos L0 cert _ dir)
        (minMarginForEdge_pos L0 cert _ dir)) (minAvoidBound_pos avoid)
      let p2' := Point3.add p2 (Point3.scale ε dir)
      have hOr : orient3 p1 p2 p3 p2' ≠ 0 := by
        dsimp only [p2']; rw [orient3_add_scale_4, orient3_self_mid]
        have h0 : 0 + ε * Point3.dot n123 dir = ε * Point3.dot n123 dir := by ring1
        rw [h0]; exact Field.mul_ne_zero_direct (rat_ne_zero_of_pos hEps) hDot123
      have hJ := jiggleInteriorVertex L0 cert (Nat.le_refl 4) 2 (by decide)
        (by change 3 < 4; decide) dir ε hEps
        (Order.Basic.le_trans _ _ _ (ratMinSn_le_left _ _) (ratMinSn_le_left _ _))
        (Order.Basic.le_trans _ _ _ (ratMinSn_le_left _ _) (ratMinSn_le_right _ _)) hOr
      have h201 : Triangle3.Nondegenerate ⟨p2', p0, p1⟩ :=
        triangle_nondeg_of_add_scale_first (avoid_linear_ne_zero (List.Mem.head _)
          (firstNonzeroCoordPair_ne hCross01) hEps (ratMinSn_le_right _ _))
      have h012' : Triangle3.Nondegenerate ⟨p0, p1, p2'⟩ := (triangle_nondeg_perm_abc h201).1
      rcases fourStick_of_012 hJ.2 h012' with ⟨a, b, c, hTri, hEq⟩
      exact ⟨a, b, c, hTri, DeltaEquivalent.trans hJ.1 hEq⟩
  · exact ⟨p0, p2, p3, triangle_nondeg_of_orient3_ne (orient3_acdb hVol),
      (fourStick_deltaEquivalent_triangle hVol).1⟩

private theorem fiveStick_of_012 {p0 p1 p2 p3 p4 : Point3}
    (cert : SpatialLink.EmbeddingCertificate (pentLink p0 p1 p2 p3 p4))
    (h012 : Triangle3.Nondegenerate ⟨p0, p1, p2⟩) :
    ∃ (a b c : Point3), Triangle3.Nondegenerate ⟨a, b, c⟩ ∧
      DeltaEquivalent (pentLink p0 p1 p2 p3 p4) (triangleLink a b c) := by
  let L0 : PolygonalLoop := ⟨[p0, p1, p2, p3, p4], by change 3 ≤ 5; decide⟩
  have hp23 : p2 ≠ p3 := cert.nondegenerate ⟨0, Nat.zero_lt_one⟩ ⟨2, by change 2 < 5; decide⟩
  have hp40 : p4 ≠ p0 := by
    have h := cert.nondegenerate ⟨0, Nat.zero_lt_one⟩ ⟨4, by change 4 < 5; decide⟩
    rw [pent_edge4_eq p0 p1 p2 p3 p4 Nat.zero_lt_one (by change 4 < 5; decide)] at h
    exact h
  -- Jiggle 1: p1 → p1' so (p1', p2, p3) and (p1', p4, p0) are non-degenerate
  let n012 := cross (Point3.sub p1 p0) (Point3.sub p2 p0)
  let s23 := perpSelector (Point3.sub p3 p2)
  let s40 := perpSelector (Point3.sub p0 p4)
  let ns1 : List Point3 := [n012, s23, s40]
  have hNs1 : ∀ n ∈ ns1, n ≠ Point3.ofInt 0 0 0 := by
    intro n hm; dsimp only [ns1] at hm
    cases hm with
    | head => exact cross_ne_zero_of_nondeg h012
    | tail _ hm1 =>
        cases hm1 with
        | head => exact perpSelector_ne_zero (sub_ne_zero_of_ne (fun h => hp23 h.symm))
        | tail _ hm2 =>
            cases hm2 with
            | head => exact perpSelector_ne_zero (sub_ne_zero_of_ne (fun h => hp40 h.symm))
            | tail _ hEmp => cases hEmp
  let dir1 := findGoodDirection ns1
  have hD1 := findGoodDirection_spec ns1 hNs1
  have hDot012 : Point3.dot n012 dir1 ≠ 0 := hD1 n012 (List.Mem.head _)
  have hCross23 : cross dir1 (Point3.sub p3 p2) ≠ Point3.ofInt 0 0 0 :=
    cross_ne_zero_of_perpSelector (hD1 s23 (List.Mem.tail _ (List.Mem.head _)))
  have hCross40 : cross dir1 (Point3.sub p0 p4) ≠ Point3.ofInt 0 0 0 :=
    cross_ne_zero_of_perpSelector (hD1 s40 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
  let pair23 := firstNonzeroCoordPair (cross (Point3.sub p1 p2) (Point3.sub p3 p2)) (cross dir1 (Point3.sub p3 p2))
  let pair40 := firstNonzeroCoordPair (cross (Point3.sub p1 p4) (Point3.sub p0 p4)) (cross dir1 (Point3.sub p0 p4))
  let avoid1 : List (Rational × Rational) := [pair23, pair40]
  let ε1 := ratMinSn (ratMinSn (minMarginForEdge L0 cert ⟨0, by change 0 < 5; decide⟩ dir1)
    (minMarginForEdge L0 cert ⟨1, by change 1 < 5; decide⟩ dir1)) (minAvoidBound avoid1)
  have hEps1 : 0 < ε1 := ratMinSn_pos (ratMinSn_pos (minMarginForEdge_pos L0 cert _ dir1)
    (minMarginForEdge_pos L0 cert _ dir1)) (minAvoidBound_pos avoid1)
  let p1' := Point3.add p1 (Point3.scale ε1 dir1)
  have hOr1 : orient3 p0 p1 p2 p1' ≠ 0 := by
    dsimp only [p1']; rw [orient3_add_scale_4, orient3_self_mid]
    have h0 : 0 + ε1 * Point3.dot n012 dir1 = ε1 * Point3.dot n012 dir1 := by ring1
    rw [h0]; exact Field.mul_ne_zero_direct (rat_ne_zero_of_pos hEps1) hDot012
  have hJ1 := jiggleInteriorVertex L0 cert (by change 4 ≤ 5; decide) 1 (Nat.le_refl 1)
    (by change 2 < 5; decide) dir1 ε1 hEps1
    (Order.Basic.le_trans _ _ _ (ratMinSn_le_left _ _) (ratMinSn_le_left _ _))
    (Order.Basic.le_trans _ _ _ (ratMinSn_le_left _ _) (ratMinSn_le_right _ _)) hOr1
  have h123 : Triangle3.Nondegenerate ⟨p1', p2, p3⟩ :=
    triangle_nondeg_of_add_scale_first (avoid_linear_ne_zero (List.Mem.head _)
      (firstNonzeroCoordPair_ne hCross23) hEps1 (ratMinSn_le_right _ _))
  have h140 : Triangle3.Nondegenerate ⟨p1', p4, p0⟩ :=
    triangle_nondeg_of_add_scale_first (avoid_linear_ne_zero (List.Mem.tail _ (List.Mem.head _))
      (firstNonzeroCoordPair_ne hCross40) hEps1 (ratMinSn_le_right _ _))
  have h401 : Triangle3.Nondegenerate ⟨p4, p0, p1'⟩ := (triangle_nondeg_perm_abc h140).1
  -- Jiggle 2: p2 → p2' on pentLink p0 p1' p2 p3 p4
  let L1 : PolygonalLoop := ⟨[p0, p1', p2, p3, p4], by change 3 ≤ 5; decide⟩
  let cert1 : SpatialLink.EmbeddingCertificate ⟨[L1]⟩ := hJ1.2
  have hp34 : p3 ≠ p4 := cert1.nondegenerate ⟨0, Nat.zero_lt_one⟩ ⟨3, by change 3 < 5; decide⟩
  have hp01' : p0 ≠ p1' := cert1.nondegenerate ⟨0, Nat.zero_lt_one⟩ ⟨0, by change 0 < 5; decide⟩
  have hp1'4 : p1' ≠ p4 := ne_finish_of_planeSep
    (cert1.sameComponentSeparated ⟨0, Nat.zero_lt_one⟩ ⟨0, by change 0 < 5; decide⟩
      ⟨3, by change 3 < 5; decide⟩ (by
        rintro (h | h | h)
        · exact (by decide : (0 : Nat) ≠ 3) (congrArg Fin.val h)
        · exact (by decide : (0 + 1) % 5 ≠ 3) (congrArg Fin.val h)
        · exact (by decide : (3 + 1) % 5 ≠ 0) (congrArg Fin.val h)))
  let n123 := cross (Point3.sub p2 p1') (Point3.sub p3 p1')
  let n401 := cross (Point3.sub p0 p4) (Point3.sub p1' p4)
  let s34 := perpSelector (Point3.sub p4 p3)
  let s01' := perpSelector (Point3.sub p1' p0)
  let s04 := perpSelector (Point3.sub p4 p0)
  let s1'4 := perpSelector (Point3.sub p4 p1')
  let ns2 : List Point3 := [n123, n401, s34, s01', s04, s1'4]
  have hNs2 : ∀ n ∈ ns2, n ≠ Point3.ofInt 0 0 0 := by
    intro n hm; dsimp only [ns2] at hm
    cases hm with
    | head => exact cross_ne_zero_of_nondeg h123
    | tail _ hm1 => cases hm1 with
      | head => exact cross_ne_zero_of_nondeg h401
      | tail _ hm2 => cases hm2 with
        | head => exact perpSelector_ne_zero (sub_ne_zero_of_ne (fun h => hp34 h.symm))
        | tail _ hm3 => cases hm3 with
          | head => exact perpSelector_ne_zero (sub_ne_zero_of_ne (fun h => hp01' h.symm))
          | tail _ hm4 => cases hm4 with
            | head => exact perpSelector_ne_zero (sub_ne_zero_of_ne hp40)
            | tail _ hm5 => cases hm5 with
              | head => exact perpSelector_ne_zero (sub_ne_zero_of_ne (fun h => hp1'4 h.symm))
              | tail _ hEmp => cases hEmp
  let dir2 := findGoodDirection ns2
  have hD2 := findGoodDirection_spec ns2 hNs2
  have hDot123 : Point3.dot n123 dir2 ≠ 0 := hD2 n123 (List.Mem.head _)
  have hDot401 : Point3.dot n401 dir2 ≠ 0 := hD2 n401 (List.Mem.tail _ (List.Mem.head _))
  have hCross34 : cross dir2 (Point3.sub p4 p3) ≠ Point3.ofInt 0 0 0 :=
    cross_ne_zero_of_perpSelector (hD2 s34 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
  have hCross01' : cross dir2 (Point3.sub p1' p0) ≠ Point3.ofInt 0 0 0 :=
    cross_ne_zero_of_perpSelector (hD2 s01' (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
  have hCross04 : cross dir2 (Point3.sub p4 p0) ≠ Point3.ofInt 0 0 0 :=
    cross_ne_zero_of_perpSelector (hD2 s04 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
      (List.Mem.tail _ (List.Mem.head _))))))
  have hCross1'4 : cross dir2 (Point3.sub p4 p1') ≠ Point3.ofInt 0 0 0 :=
    cross_ne_zero_of_perpSelector (hD2 s1'4 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))
  let pW3 := (orient3 p4 p0 p1' p2, Point3.dot n401 dir2)
  let pair34 := firstNonzeroCoordPair (cross (Point3.sub p2 p3) (Point3.sub p4 p3)) (cross dir2 (Point3.sub p4 p3))
  let pair01' := firstNonzeroCoordPair (cross (Point3.sub p2 p0) (Point3.sub p1' p0)) (cross dir2 (Point3.sub p1' p0))
  let pair04 := firstNonzeroCoordPair (cross (Point3.sub p2 p0) (Point3.sub p4 p0)) (cross dir2 (Point3.sub p4 p0))
  let pair1'4 := firstNonzeroCoordPair (cross (Point3.sub p2 p1') (Point3.sub p4 p1')) (cross dir2 (Point3.sub p4 p1'))
  let avoid2 : List (Rational × Rational) := [pW3, pair34, pair01', pair04, pair1'4]
  let ε2 := ratMinSn (ratMinSn (minMarginForEdge L1 cert1 ⟨1, by change 1 < 5; decide⟩ dir2)
    (minMarginForEdge L1 cert1 ⟨2, by change 2 < 5; decide⟩ dir2)) (minAvoidBound avoid2)
  have hEps2 : 0 < ε2 := ratMinSn_pos (ratMinSn_pos (minMarginForEdge_pos L1 cert1 _ dir2)
    (minMarginForEdge_pos L1 cert1 _ dir2)) (minAvoidBound_pos avoid2)
  let p2' := Point3.add p2 (Point3.scale ε2 dir2)
  have hOr2 : orient3 p1' p2 p3 p2' ≠ 0 := by
    dsimp only [p2']; rw [orient3_add_scale_4, orient3_self_mid]
    have h0 : 0 + ε2 * Point3.dot n123 dir2 = ε2 * Point3.dot n123 dir2 := by ring1
    rw [h0]; exact Field.mul_ne_zero_direct (rat_ne_zero_of_pos hEps2) hDot123
  have hJ2 := jiggleInteriorVertex L1 cert1 (by change 4 ≤ 5; decide) 2 (by decide)
    (by change 3 < 5; decide) dir2 ε2 hEps2
    (Order.Basic.le_trans _ _ _ (ratMinSn_le_left _ _) (ratMinSn_le_left _ _))
    (Order.Basic.le_trans _ _ _ (ratMinSn_le_left _ _) (ratMinSn_le_right _ _)) hOr2
  have hW3 : orient3 p4 p0 p1' p2' ≠ 0 := by
    dsimp only [p2']; rw [orient3_add_scale_4]
    exact avoid_linear_ne_zero (List.Mem.head _) hDot401 hEps2 (ratMinSn_le_right _ _)
  have h234 : Triangle3.Nondegenerate ⟨p2', p3, p4⟩ :=
    triangle_nondeg_of_add_scale_first (avoid_linear_ne_zero (List.Mem.tail _ (List.Mem.head _))
      (firstNonzeroCoordPair_ne hCross34) hEps2 (ratMinSn_le_right _ _))
  have h201 : Triangle3.Nondegenerate ⟨p2', p0, p1'⟩ :=
    triangle_nondeg_of_add_scale_first (avoid_linear_ne_zero (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
      (firstNonzeroCoordPair_ne hCross01') hEps2 (ratMinSn_le_right _ _))
  have h204 : Triangle3.Nondegenerate ⟨p2', p0, p4⟩ :=
    triangle_nondeg_of_add_scale_first (avoid_linear_ne_zero (List.Mem.tail _ (List.Mem.tail _
      (List.Mem.tail _ (List.Mem.head _)))) (firstNonzeroCoordPair_ne hCross04) hEps2 (ratMinSn_le_right _ _))
  have h214 : Triangle3.Nondegenerate ⟨p2', p1', p4⟩ :=
    triangle_nondeg_of_add_scale_first (avoid_linear_ne_zero (List.Mem.tail _ (List.Mem.tail _
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) (firstNonzeroCoordPair_ne hCross1'4)
      hEps2 (ratMinSn_le_right _ _))
  -- Jiggle 3: p3 → p3' on pentLink p0 p1' p2' p3 p4 making w0, w1, w2, w4 ≠ 0 (w3 already ≠ 0!)
  let L2 : PolygonalLoop := ⟨[p0, p1', p2', p3, p4], by change 3 ≤ 5; decide⟩
  let cert2 : SpatialLink.EmbeddingCertificate ⟨[L2]⟩ := hJ2.2
  have h142 : Triangle3.Nondegenerate ⟨p1', p4, p2'⟩ := (triangle_nondeg_perm_abc h214).1
  have h240 : Triangle3.Nondegenerate ⟨p2', p4, p0⟩ := (triangle_nondeg_perm_abc h204).2
  have h012' : Triangle3.Nondegenerate ⟨p0, p1', p2'⟩ := (triangle_nondeg_perm_abc h201).1
  let n234 := cross (Point3.sub p3 p2') (Point3.sub p4 p2')
  let n142 := cross (Point3.sub p4 p1') (Point3.sub p2' p1')
  let n240 := cross (Point3.sub p4 p2') (Point3.sub p0 p2')
  let n012' := cross (Point3.sub p1' p0) (Point3.sub p2' p0)
  let ns3 : List Point3 := [n234, n142, n240, n401, n012']
  have hNs3 : ∀ n ∈ ns3, n ≠ Point3.ofInt 0 0 0 := by
    intro n hm; dsimp only [ns3] at hm
    cases hm with
    | head => exact cross_ne_zero_of_nondeg h234
    | tail _ hm1 => cases hm1 with
      | head => exact cross_ne_zero_of_nondeg h142
      | tail _ hm2 => cases hm2 with
        | head => exact cross_ne_zero_of_nondeg h240
        | tail _ hm3 => cases hm3 with
          | head => exact cross_ne_zero_of_nondeg h401
          | tail _ hm4 => cases hm4 with
            | head => exact cross_ne_zero_of_nondeg h012'
            | tail _ hEmp => cases hEmp
  let dir3 := findGoodDirection ns3
  have hD3 := findGoodDirection_spec ns3 hNs3
  have hDot234 : Point3.dot n234 dir3 ≠ 0 := hD3 n234 (List.Mem.head _)
  have hDot142 : Point3.dot n142 dir3 ≠ 0 := hD3 n142 (List.Mem.tail _ (List.Mem.head _))
  have hDot240 : Point3.dot n240 dir3 ≠ 0 := hD3 n240 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
  have hDot401' : Point3.dot n401 dir3 ≠ 0 := hD3 n401 (List.Mem.tail _ (List.Mem.tail _
    (List.Mem.tail _ (List.Mem.head _))))
  have hDot012' : Point3.dot n012' dir3 ≠ 0 := hD3 n012' (List.Mem.tail _ (List.Mem.tail _
    (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
  let avoid3 : List (Rational × Rational) :=
    [(orient3 p1' p2' p3 p4, Point3.dot n142 dir3),
     (orient3 p2' p3 p4 p0, Point3.dot n240 dir3),
     (orient3 p4 p0 p1' p3, Point3.dot n401 dir3),
     (orient3 p0 p1' p2' p3, Point3.dot n012' dir3)]
  let ε3 := ratMinSn (ratMinSn (minMarginForEdge L2 cert2 ⟨2, by change 2 < 5; decide⟩ dir3)
    (minMarginForEdge L2 cert2 ⟨3, by change 3 < 5; decide⟩ dir3)) (minAvoidBound avoid3)
  have hEps3 : 0 < ε3 := ratMinSn_pos (ratMinSn_pos (minMarginForEdge_pos L2 cert2 _ dir3)
    (minMarginForEdge_pos L2 cert2 _ dir3)) (minAvoidBound_pos avoid3)
  let p3' := Point3.add p3 (Point3.scale ε3 dir3)
  have hOr3 : orient3 p2' p3 p4 p3' ≠ 0 := by
    dsimp only [p3']; rw [orient3_add_scale_4, orient3_self_mid]
    have h0 : 0 + ε3 * Point3.dot n234 dir3 = ε3 * Point3.dot n234 dir3 := by ring1
    rw [h0]; exact Field.mul_ne_zero_direct (rat_ne_zero_of_pos hEps3) hDot234
  have hJ3 := jiggleInteriorVertex L2 cert2 (by change 4 ≤ 5; decide) 3 (by decide)
    (by change 4 < 5; decide) dir3 ε3 hEps3
    (Order.Basic.le_trans _ _ _ (ratMinSn_le_left _ _) (ratMinSn_le_left _ _))
    (Order.Basic.le_trans _ _ _ (ratMinSn_le_left _ _) (ratMinSn_le_right _ _)) hOr3
  have hGen : FiveStickGeneric p0 p1' p2' p3' p4 :=
    { w0Ne := by
        dsimp only [p3']; rw [orient3_add_scale_3]
        exact avoid_linear_ne_zero (List.Mem.head _) hDot142 hEps3 (ratMinSn_le_right _ _)
      w1Ne := by
        dsimp only [p3']; rw [orient3_add_scale_2]
        exact avoid_linear_ne_zero (List.Mem.tail _ (List.Mem.head _)) hDot240 hEps3 (ratMinSn_le_right _ _)
      w2Ne := orient3_cyc3 (by
        dsimp only [p3']; rw [orient3_add_scale_4]
        exact avoid_linear_ne_zero (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
          hDot401' hEps3 (ratMinSn_le_right _ _))
      w3Ne := hW3
      w4Ne := by
        dsimp only [p3']; rw [orient3_add_scale_4]
        exact avoid_linear_ne_zero (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
          hDot012' hEps3 (ratMinSn_le_right _ _) }
  rcases fiveStick_deltaEquivalent_triangle hGen with ⟨a, b, c, hTri, hEq, _⟩
  exact ⟨a, b, c, hTri, DeltaEquivalent.trans hJ1.1
    (DeltaEquivalent.trans hJ2.1 (DeltaEquivalent.trans hJ3.1 hEq))⟩

private theorem fiveStick_of_123 {p0 p1 p2 p3 p4 : Point3}
    (cert : SpatialLink.EmbeddingCertificate (pentLink p0 p1 p2 p3 p4))
    (h123 : Triangle3.Nondegenerate ⟨p1, p2, p3⟩) :
    ∃ (a b c : Point3), Triangle3.Nondegenerate ⟨a, b, c⟩ ∧
      DeltaEquivalent (pentLink p0 p1 p2 p3 p4) (triangleLink a b c) := by
  let L0 : PolygonalLoop := ⟨[p0, p1, p2, p3, p4], by change 3 ≤ 5; decide⟩
  have hp01 : p0 ≠ p1 := cert.nondegenerate ⟨0, Nat.zero_lt_one⟩ ⟨0, by change 0 < 5; decide⟩
  let n123 := cross (Point3.sub p2 p1) (Point3.sub p3 p1)
  let s01 := perpSelector (Point3.sub p1 p0)
  let ns : List Point3 := [n123, s01]
  have hNs : ∀ n ∈ ns, n ≠ Point3.ofInt 0 0 0 := by
    intro n hm; dsimp only [ns] at hm
    cases hm with
    | head => exact cross_ne_zero_of_nondeg h123
    | tail _ hm1 => cases hm1 with
      | head => exact perpSelector_ne_zero (sub_ne_zero_of_ne (fun h => hp01 h.symm))
      | tail _ hEmp => cases hEmp
  let dir := findGoodDirection ns
  have hD := findGoodDirection_spec ns hNs
  have hDot123 : Point3.dot n123 dir ≠ 0 := hD n123 (List.Mem.head _)
  have hCross01 : cross dir (Point3.sub p1 p0) ≠ Point3.ofInt 0 0 0 :=
    cross_ne_zero_of_perpSelector (hD s01 (List.Mem.tail _ (List.Mem.head _)))
  let pair01 := firstNonzeroCoordPair (cross (Point3.sub p2 p0) (Point3.sub p1 p0)) (cross dir (Point3.sub p1 p0))
  let avoid : List (Rational × Rational) := [pair01]
  let ε := ratMinSn (ratMinSn (minMarginForEdge L0 cert ⟨1, by change 1 < 5; decide⟩ dir)
    (minMarginForEdge L0 cert ⟨2, by change 2 < 5; decide⟩ dir)) (minAvoidBound avoid)
  have hEps : 0 < ε := ratMinSn_pos (ratMinSn_pos (minMarginForEdge_pos L0 cert _ dir)
    (minMarginForEdge_pos L0 cert _ dir)) (minAvoidBound_pos avoid)
  let p2' := Point3.add p2 (Point3.scale ε dir)
  have hOr : orient3 p1 p2 p3 p2' ≠ 0 := by
    dsimp only [p2']; rw [orient3_add_scale_4, orient3_self_mid]
    have h0 : 0 + ε * Point3.dot n123 dir = ε * Point3.dot n123 dir := by ring1
    rw [h0]; exact Field.mul_ne_zero_direct (rat_ne_zero_of_pos hEps) hDot123
  have hJ := jiggleInteriorVertex L0 cert (by change 4 ≤ 5; decide) 2 (by decide)
    (by change 3 < 5; decide) dir ε hEps
    (Order.Basic.le_trans _ _ _ (ratMinSn_le_left _ _) (ratMinSn_le_left _ _))
    (Order.Basic.le_trans _ _ _ (ratMinSn_le_left _ _) (ratMinSn_le_right _ _)) hOr
  have h201 : Triangle3.Nondegenerate ⟨p2', p0, p1⟩ :=
    triangle_nondeg_of_add_scale_first (avoid_linear_ne_zero (List.Mem.head _)
      (firstNonzeroCoordPair_ne hCross01) hEps (ratMinSn_le_right _ _))
  rcases fiveStick_of_012 hJ.2 (triangle_nondeg_perm_abc h201).1 with ⟨a, b, c, hTri, hEq⟩
  exact ⟨a, b, c, hTri, DeltaEquivalent.trans hJ.1 hEq⟩

/-- **Unconditional 5-stick unknottedness theorem** (zero `FiveStickGeneric` / general-position
hypotheses): EVERY embedded 5-stick rational polygon in `ℚ³` (even planar or with coplanar
4-tuples!) is constructively `DeltaEquivalent` to a nondegenerate rational triangle. -/
theorem fiveStick_embedded_deltaEquivalent_triangle {p0 p1 p2 p3 p4 : Point3}
    (cert : SpatialLink.EmbeddingCertificate (pentLink p0 p1 p2 p3 p4)) :
    ∃ (a b c : Point3), Triangle3.Nondegenerate ⟨a, b, c⟩ ∧
      DeltaEquivalent (pentLink p0 p1 p2 p3 p4) (triangleLink a b c) := by
  rcases pent_has_noncollinear_triple cert with h012 | h123 | h234
  · exact fiveStick_of_012 cert h012
  · exact fiveStick_of_123 cert h123
  · let L0 : PolygonalLoop := ⟨[p0, p1, p2, p3, p4], by change 3 ≤ 5; decide⟩
    have hp12 : p1 ≠ p2 := cert.nondegenerate ⟨0, Nat.zero_lt_one⟩ ⟨1, by change 1 < 5; decide⟩
    let n234 := cross (Point3.sub p3 p2) (Point3.sub p4 p2)
    let s12 := perpSelector (Point3.sub p2 p1)
    let ns : List Point3 := [n234, s12]
    have hNs : ∀ n ∈ ns, n ≠ Point3.ofInt 0 0 0 := by
      intro n hm; dsimp only [ns] at hm
      cases hm with
      | head => exact cross_ne_zero_of_nondeg h234
      | tail _ hm1 => cases hm1 with
        | head => exact perpSelector_ne_zero (sub_ne_zero_of_ne (fun h => hp12 h.symm))
        | tail _ hEmp => cases hEmp
    let dir := findGoodDirection ns
    have hD := findGoodDirection_spec ns hNs
    have hDot234 : Point3.dot n234 dir ≠ 0 := hD n234 (List.Mem.head _)
    have hCross12 : cross dir (Point3.sub p2 p1) ≠ Point3.ofInt 0 0 0 :=
      cross_ne_zero_of_perpSelector (hD s12 (List.Mem.tail _ (List.Mem.head _)))
    let pair12 := firstNonzeroCoordPair (cross (Point3.sub p3 p1) (Point3.sub p2 p1)) (cross dir (Point3.sub p2 p1))
    let avoid : List (Rational × Rational) := [pair12]
    let ε := ratMinSn (ratMinSn (minMarginForEdge L0 cert ⟨2, by change 2 < 5; decide⟩ dir)
      (minMarginForEdge L0 cert ⟨3, by change 3 < 5; decide⟩ dir)) (minAvoidBound avoid)
    have hEps : 0 < ε := ratMinSn_pos (ratMinSn_pos (minMarginForEdge_pos L0 cert _ dir)
      (minMarginForEdge_pos L0 cert _ dir)) (minAvoidBound_pos avoid)
    let p3' := Point3.add p3 (Point3.scale ε dir)
    have hOr : orient3 p2 p3 p4 p3' ≠ 0 := by
      dsimp only [p3']; rw [orient3_add_scale_4, orient3_self_mid]
      have h0 : 0 + ε * Point3.dot n234 dir = ε * Point3.dot n234 dir := by ring1
      rw [h0]; exact Field.mul_ne_zero_direct (rat_ne_zero_of_pos hEps) hDot234
    have hJ := jiggleInteriorVertex L0 cert (by change 4 ≤ 5; decide) 3 (by decide)
      (by change 4 < 5; decide) dir ε hEps
      (Order.Basic.le_trans _ _ _ (ratMinSn_le_left _ _) (ratMinSn_le_left _ _))
      (Order.Basic.le_trans _ _ _ (ratMinSn_le_left _ _) (ratMinSn_le_right _ _)) hOr
    have h312 : Triangle3.Nondegenerate ⟨p3', p1, p2⟩ :=
      triangle_nondeg_of_add_scale_first (avoid_linear_ne_zero (List.Mem.head _)
        (firstNonzeroCoordPair_ne hCross12) hEps (ratMinSn_le_right _ _))
    rcases fiveStick_of_123 hJ.2 (triangle_nondeg_perm_abc h312).1 with ⟨a, b, c, hTri, hEq⟩
    exact ⟨a, b, c, hTri, DeltaEquivalent.trans hJ.1 hEq⟩

end

end Purelib.Topology.Knot.Spatial.StickNumber
