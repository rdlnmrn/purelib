module

public import Purelib.Data.Rat.Fraction
public import Purelib.Data.Rat.Fraction.Field
public import Purelib.Data.Rat.Fraction.Cast
public import Purelib.Data.Rat.Fraction.Order.Basic
public import Purelib.LinearAlgebra.Coordinates3.Vector
public import Purelib.LinearAlgebra.Coordinates3.Matrix
public import Purelib.Geometry.Space.Tetrahedron.Orientation
public import Purelib.Geometry.Rotations.Basic
public import Purelib.Geometry.Rotations.Cayley.Cap
public import Purelib.Topology.Knot.Spatial.Polygon
import Purelib.Data.List.Map
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-!
# Rational 3D geometry, `SO(3, ℚ)` rotations, and exact segment–triangle intersection

Bridges `Spatial.Polygon.Point3` with `Coordinates3.Vector Rational`, `Tetrahedron.Orientation`,
and `Rotations.Cayley.Cap`, providing Wildberger's rational 3D primitives (quadrance, cross
product, 3D spread, Lagrange's identity, oriented tetrahedron volume `orient3`), unconditional
rational Cayley `SO(3, ℚ)` rotations preserving `SpatialLink.EmbeddingCertificate`, and exact
decidable segment–triangle piercing and disjointness certificates over `ℚ³`.
-/

namespace Purelib.Topology.Knot.Spatial.RationalGeometry

open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction
open Purelib.Data.Rat.Fraction.Field
open Purelib.Data.Rat.Fraction.Order
open Purelib.LinearAlgebra
open Purelib.Geometry.Rotations
open Purelib.Geometry.Space
open Purelib.Topology.Knot.Spatial.Polygon

public section

set_option genInjectivity false

/-! ## Bijection between `Point3` and `Coordinates3.Vector Rational` -/

/-- Convert a `Polygon.Point3` to a `Coordinates3.Vector Rational`. -/
@[expose] def toVec3 (p : Point3) : Coordinates3.Vector Rational :=
  ⟨p.x, p.y, p.z⟩

/-- Convert a `Coordinates3.Vector Rational` to a `Polygon.Point3`. -/
@[expose] def ofVec3 (v : Coordinates3.Vector Rational) : Point3 :=
  ⟨v.t, v.r, v.s⟩

/-- Left inverse: `ofVec3 (toVec3 p) = p`. -/
theorem ofVec3_toVec3 (p : Point3) : ofVec3 (toVec3 p) = p := rfl

/-- Right inverse: `toVec3 (ofVec3 v) = v`. -/
theorem toVec3_ofVec3 (v : Coordinates3.Vector Rational) : toVec3 (ofVec3 v) = v := rfl

/-- `toVec3` preserves addition. -/
theorem toVec3_add (u v : Point3) :
    toVec3 (Point3.add u v) = Coordinates3.Vector.add (toVec3 u) (toVec3 v) := rfl

/-- `toVec3` preserves subtraction. -/
theorem toVec3_sub (u v : Point3) :
    toVec3 (Point3.sub u v) = Coordinates3.Vector.sub (toVec3 u) (toVec3 v) := rfl

/-- `toVec3` preserves scalar multiplication. -/
theorem toVec3_scale (s : Rational) (u : Point3) :
    toVec3 (Point3.scale s u) = Coordinates3.Vector.scale s (toVec3 u) := rfl

/-- `toVec3` preserves dot products. -/
theorem toVec3_dot (u v : Point3) :
    Point3.dot u v = Coordinates3.Vector.dot (toVec3 u) (toVec3 v) := rfl

/-! ## Constructive rational order helpers -/

private theorem rat_lt_trans {a b c : Rational} (h1 : a < b) (h2 : b < c) : a < c :=
  ⟨Basic.le_trans _ _ _ h1.1 h2.1, fun hca => h1.2 (Basic.le_trans _ _ _ h2.1 hca)⟩

private theorem rat_lt_or_ge (a b : Rational) : a < b ∨ b ≤ a := by
  cases Int.decLt (a.num * (b.den : Int)) (b.num * (a.den : Int)) with
  | isTrue h => exact Or.inl ((Basic.lt_iff_cross a b).mpr h)
  | isFalse h =>
      refine Or.inr ?_
      change b.num * (a.den : Int) ≤ a.num * (b.den : Int)
      omega0

private theorem rat_add_lt_of_lt_of_le {a b c d : Rational} (h1 : a < b) (h2 : c ≤ d) :
    a + c < b + d := by
  refine ⟨Order.Arithmetic.add_le_add_direct h1.1 h2, fun hGe => h1.2 ?_⟩
  have hbc : b + c ≤ b + d := by
    have h := Order.Arithmetic.add_le_add_right_direct h2 b
    have hL : c + b = b + c := by ring1
    have hR : d + b = b + d := by ring1
    rw [hL, hR] at h; exact h
  have hba : b + c ≤ a + c := Basic.le_trans _ _ _ hbc hGe
  have hCancel := Order.Arithmetic.add_le_add_right_direct hba (-c)
  have hL : (b + c) + -c = b := by ring1
  have hR : (a + c) + -c = a := by ring1
  rw [hL, hR] at hCancel; exact hCancel

private theorem rat_neg_pos_of_lt_zero {a : Rational} (ha : a < 0) : 0 < -a := by
  have h := Order.Arithmetic.add_lt_add_right_direct ha (-a)
  have hL : a + -a = 0 := by ring1
  have hR : 0 + -a = -a := by ring1
  rw [hL, hR] at h; exact h

private theorem rat_lt_of_sub_pos {a b : Rational} (h : 0 < b - a) : a < b :=
  Order.Arithmetic.lt_of_sub_pos_direct h

private theorem rat_sub_pos_of_lt {a b : Rational} (h : a < b) : 0 < b - a :=
  Order.Arithmetic.sub_pos_direct h

private theorem rat_div_pos_of_pos {a b : Rational} (ha : 0 < a) (hb : 0 < b) : 0 < a / b :=
  Order.Field.div_pos_direct ha hb

/-! ## Wildberger rational 3D primitives: quadrance, cross product, spread, `orient3` -/

/-- Exact rational vector quadrance `Q(u) = u · u = u_x² + u_y² + u_z²`. -/
@[expose] def quadrance (u : Point3) : Rational :=
  Point3.dot u u

/-- Exact rational point-to-point quadrance `Q(p, q) = Q(p - q)`. -/
@[expose] def pointQuadrance (p q : Point3) : Rational :=
  quadrance (Point3.sub p q)

/-- Exact rational 3D cross product `u × v`. -/
@[expose] def cross (u v : Point3) : Point3 :=
  ⟨u.y * v.z - u.z * v.y, u.z * v.x - u.x * v.z, u.x * v.y - u.y * v.x⟩

/-- Exact rational 3D spread `s(u, v) = Q(u × v) / (Q(u) · Q(v))`. -/
@[expose] def spread3 (u v : Point3) : Rational :=
  quadrance (cross u v) / (quadrance u * quadrance v)

/-- Oriented tetrahedron determinant `orient3(a, b, c, d) = (b - a) · ((c - a) × (d - a))`. -/
@[expose] def orient3 (a b c d : Point3) : Rational :=
  Point3.dot (Point3.sub b a) (cross (Point3.sub c a) (Point3.sub d a))

/-- `quadrance` matches `Coordinates3.Vector.quadrance`. -/
theorem quadrance_eq_vec3 (u : Point3) :
    quadrance u = Coordinates3.Vector.quadrance (toVec3 u) := by
  unfold quadrance Point3.dot Coordinates3.Vector.quadrance Coordinates3.Vector.dot toVec3; ring1

/-- `toVec3` preserves the 3D cross product. -/
theorem toVec3_cross (u v : Point3) :
    toVec3 (cross u v) = Coordinates3.Vector.cross (toVec3 u) (toVec3 v) := by
  apply Coordinates3.Vector.ext <;>
    (unfold toVec3 cross Coordinates3.Vector.cross; ring1)

/-- `orient3` matches `Tetrahedron.referenceDeterminant`. -/
theorem orient3_eq_referenceDeterminant (a b c d : Point3) :
    orient3 a b c d =
      Tetrahedron.referenceDeterminant (toVec3 a) (toVec3 b) (toVec3 c) (toVec3 d) := by
  unfold orient3 Point3.dot Point3.sub cross
    Tetrahedron.referenceDeterminant Coordinates3.Vector.determinant
    Coordinates3.Vector.displacement toVec3
  ring1

/-- Every rational square is nonnegative. -/
theorem sq_nonneg_rat (x : Rational) : (0 : Rational) ≤ x * x := by
  change (0 : Int) * ((x * x).den : Int) ≤ (x * x).num * (1 : Int)
  have hEquiv := Fraction.mul_plain x x
  have hCross : (x * x).num * ((x.den * x.den : Nat) : Int) = (x.num * x.num) * ((x * x).den : Int) := by
    dsimp only [Fraction.Equivalent, Fraction.plainMulRaw, Rational.toRaw] at hEquiv
    exact hEquiv
  have hNumNonneg : 0 ≤ x.num * x.num := by
    cases x.num with
    | ofNat n =>
        change (0 : Int) ≤ ((n : Int) * (n : Int))
        rw [← Int.natCast_mul]
        exact Int.natCast_nonneg (n * n)
    | negSucc n =>
        have hEq : Int.negSucc n * Int.negSucc n = (((n + 1) * (n + 1) : Nat) : Int) := by
          change (-((n + 1 : Nat) : Int)) * (-((n + 1 : Nat) : Int)) = _
          rw [Int.natCast_mul]; ring1
        rw [hEq]
        exact Int.natCast_nonneg _
  have hProdNonneg : 0 ≤ (x.num * x.num) * ((x * x).den : Int) := by
    cases h : x.num * x.num with
    | ofNat m =>
        change (0 : Int) ≤ (m : Int) * ((x * x).den : Int)
        rw [← Int.natCast_mul]; exact Int.natCast_nonneg _
    | negSucc m => rw [h] at hNumNonneg; omega0
  have hLHSNonneg : 0 ≤ (x * x).num * ((x.den * x.den : Nat) : Int) := by
    rw [hCross]; exact hProdNonneg
  have hNumGe : 0 ≤ (x * x).num := by
    cases h : (x * x).num with
    | ofNat m => exact Int.natCast_nonneg m
    | negSucc m =>
        rw [h] at hLHSNonneg
        have hPos : 0 < (m + 1) * (x.den * x.den) :=
          Nat.mul_pos (Nat.succ_pos m) (Nat.mul_pos x.den_pos x.den_pos)
        have hNeg : Int.negSucc m * ((x.den * x.den : Nat) : Int) =
            -((((m + 1) * (x.den * x.den) : Nat) : Int)) := by
          change (-((m + 1 : Nat) : Int)) * ((x.den * x.den : Nat) : Int) = _
          rw [Int.natCast_mul ((m + 1)) (x.den * x.den)]; ring1
        rw [hNeg] at hLHSNonneg
        omega0
  omega0

/-- Strict positivity of the square of a nonzero rational. -/
theorem sq_pos_of_ne_zero {x : Rational} (hx : x ≠ 0) : (0 : Rational) < x * x := by
  have hLe := sq_nonneg_rat x
  have hNe : x * x ≠ 0 := mul_ne_zero_direct hx hx
  exact ⟨hLe, fun hGe => hNe (Basic.le_antisymm _ _ hGe hLe)⟩

/-- A rational square vanishes iff its base vanishes. -/
theorem sq_eq_zero_iff (x : Rational) : x * x = 0 ↔ x = 0 := by
  constructor
  · intro h
    cases decEq x 0 with
    | isTrue hx => exact hx
    | isFalse hx => exact False.elim (mul_ne_zero_direct hx hx h)
  · intro hx; subst hx; ring1

/-- A rational square is strictly positive iff its base is nonzero. -/
theorem sq_pos_iff (x : Rational) : (0 : Rational) < x * x ↔ x ≠ 0 := by
  constructor
  · intro hPos hx
    subst hx
    have hz : (0 : Rational) * 0 = 0 := by ring1
    rw [hz] at hPos
    exact hPos.2 (Basic.le_refl (0 : Rational))
  · exact sq_pos_of_ne_zero

/-- Quadrance is always nonnegative. -/
theorem quadrance_nonneg (u : Point3) : (0 : Rational) ≤ quadrance u := by
  unfold quadrance Point3.dot
  have hx := sq_nonneg_rat u.x
  have hy := sq_nonneg_rat u.y
  have hz := sq_nonneg_rat u.z
  have hxy := Order.Arithmetic.add_le_add_direct hx hy
  have h0 : (0 : Rational) + 0 = 0 := by ring1
  rw [h0] at hxy
  have hxyz := Order.Arithmetic.add_le_add_direct hxy hz
  rw [h0] at hxyz
  exact hxyz

/-- A rational 3D vector has strictly positive quadrance iff it is nonzero. -/
theorem quadrance_pos_of_ne_zero {u : Point3} (hu : u ≠ Point3.ofInt 0 0 0) :
    (0 : Rational) < quadrance u := by
  unfold quadrance Point3.dot
  have hx0 := sq_nonneg_rat u.x
  have hy0 := sq_nonneg_rat u.y
  have hz0 := sq_nonneg_rat u.z
  have hAddZero : ∀ a b : Rational, (0 : Rational) < a → (0 : Rational) ≤ b → (0 : Rational) < a + b := by
    intro a b ha hb
    have h := rat_add_lt_of_lt_of_le ha hb
    have hz : (0 : Rational) + 0 = 0 := by ring1
    rw [hz] at h; exact h
  have hAddZeroR : ∀ a b : Rational, (0 : Rational) ≤ a → (0 : Rational) < b → (0 : Rational) < a + b := by
    intro a b ha hb
    have h := hAddZero b a hb ha
    have hc : b + a = a + b := by ring1
    rw [hc] at h; exact h
  have hNonnegAdd : ∀ a b : Rational, (0 : Rational) ≤ a → (0 : Rational) ≤ b → (0 : Rational) ≤ a + b := by
    intro a b ha hb
    have h := Order.Arithmetic.add_le_add_direct ha hb
    have hz : (0 : Rational) + 0 = 0 := by ring1
    rw [hz] at h; exact h
  cases decEq u.x 0 with
  | isFalse hxNe =>
      exact hAddZero (u.x * u.x + u.y * u.y) (u.z * u.z)
        (hAddZero (u.x * u.x) (u.y * u.y) (sq_pos_of_ne_zero hxNe) hy0) hz0
  | isTrue hxEq =>
      cases decEq u.y 0 with
      | isFalse hyNe =>
          exact hAddZero (u.x * u.x + u.y * u.y) (u.z * u.z)
            (hAddZeroR (u.x * u.x) (u.y * u.y) hx0 (sq_pos_of_ne_zero hyNe)) hz0
      | isTrue hyEq =>
          cases decEq u.z 0 with
          | isFalse hzNe =>
              exact hAddZeroR (u.x * u.x + u.y * u.y) (u.z * u.z)
                (hNonnegAdd (u.x * u.x) (u.y * u.y) hx0 hy0) (sq_pos_of_ne_zero hzNe)
          | isTrue hzEq =>
              exact False.elim (hu (Point3.ext hxEq hyEq hzEq))

/-- Quadrance of a 3D rational vector vanishes iff the vector is zero. -/
theorem quadrance_eq_zero_iff (u : Point3) : quadrance u = 0 ↔ u = Point3.ofInt 0 0 0 := by
  constructor
  · intro h
    cases decEq u (Point3.ofInt 0 0 0) with
    | isTrue hu => exact hu
    | isFalse hu =>
        have hPos := quadrance_pos_of_ne_zero hu
        rw [h] at hPos
        exact False.elim (hPos.2 (Basic.le_refl (0 : Rational)))
  · intro hu; subst hu; decide

/-- Strict positivity of 3D rational quadrance characterizes nonzero vectors. -/
theorem quadrance_pos_iff (u : Point3) : (0 : Rational) < quadrance u ↔ u ≠ Point3.ofInt 0 0 0 := by
  constructor
  · intro hPos hu
    rw [(quadrance_eq_zero_iff u).mpr hu] at hPos
    exact hPos.2 (Basic.le_refl (0 : Rational))
  · exact quadrance_pos_of_ne_zero

/-- Quadratic scaling law for vector quadrance: `Q(s · u) = s² · Q(u)`. -/
theorem quadrance_scale (s : Rational) (u : Point3) :
    quadrance (Point3.scale s u) = s * s * quadrance u := by
  unfold quadrance Point3.dot Point3.scale; ring1

/-- Negating a vector preserves its quadrance. -/
theorem quadrance_neg (u : Point3) : quadrance (Point3.neg u) = quadrance u := by
  unfold quadrance Point3.dot Point3.neg; ring1

/-- Point quadrance is always nonnegative. -/
theorem pointQuadrance_nonneg (p q : Point3) : (0 : Rational) ≤ pointQuadrance p q :=
  quadrance_nonneg (Point3.sub p q)

/-- Point quadrance is symmetric. -/
theorem pointQuadrance_symm (p q : Point3) : pointQuadrance p q = pointQuadrance q p := by
  unfold pointQuadrance quadrance Point3.dot Point3.sub; ring1

/-- Point quadrance of a point with itself is zero. -/
theorem pointQuadrance_self (p : Point3) : pointQuadrance p p = 0 := by
  unfold pointQuadrance quadrance Point3.dot Point3.sub; ring1

/-- Distinct rational points have strictly positive quadrance. -/
theorem pointQuadrance_pos_of_ne {p q : Point3} (hNe : p ≠ q) : (0 : Rational) < pointQuadrance p q := by
  apply quadrance_pos_of_ne_zero
  intro hSub
  apply hNe
  apply Point3.ext
  · have h := congrArg Point3.x hSub
    change p.x - q.x = 0 at h
    have h1 : p.x = (p.x - q.x) + q.x := by ring1
    rw [h1, h]; ring1
  · have h := congrArg Point3.y hSub
    change p.y - q.y = 0 at h
    have h1 : p.y = (p.y - q.y) + q.y := by ring1
    rw [h1, h]; ring1
  · have h := congrArg Point3.z hSub
    change p.z - q.z = 0 at h
    have h1 : p.z = (p.z - q.z) + q.z := by ring1
    rw [h1, h]; ring1

/-- Point quadrance vanishes iff the two rational points coincide. -/
theorem pointQuadrance_eq_zero_iff (p q : Point3) : pointQuadrance p q = 0 ↔ p = q := by
  constructor
  · intro h
    cases decEq p q with
    | isTrue hpq => exact hpq
    | isFalse hNe =>
        have hPos := pointQuadrance_pos_of_ne hNe
        rw [h] at hPos
        exact False.elim (hPos.2 (Basic.le_refl (0 : Rational)))
  · intro hpq; subst hpq; exact pointQuadrance_self p

/-- Point quadrance is strictly positive iff the two rational points are distinct. -/
theorem pointQuadrance_pos_iff (p q : Point3) : (0 : Rational) < pointQuadrance p q ↔ p ≠ q := by
  constructor
  · intro hPos hpq
    subst hpq
    rw [pointQuadrance_self] at hPos
    exact hPos.2 (Basic.le_refl (0 : Rational))
  · exact pointQuadrance_pos_of_ne

/-- **Lagrange's identity** in `ℚ³`: `Q(u) · Q(v) = (u · v)² + Q(u × v)`. -/
theorem lagrange_identity (u v : Point3) :
    quadrance u * quadrance v = Point3.dot u v * Point3.dot u v + quadrance (cross u v) := by
  unfold quadrance Point3.dot cross; ring1

/-- **Cauchy–Schwarz inequality** in `ℚ³`: `(u · v)² ≤ Q(u) · Q(v)`. -/
theorem cauchy_schwarz_rat (u v : Point3) :
    Point3.dot u v * Point3.dot u v ≤ quadrance u * quadrance v := by
  rw [lagrange_identity]
  have h := Order.Arithmetic.add_le_add_right_direct (quadrance_nonneg (cross u v))
    (Point3.dot u v * Point3.dot u v)
  have hL : (0 : Rational) + Point3.dot u v * Point3.dot u v = Point3.dot u v * Point3.dot u v := by ring1
  have hR : quadrance (cross u v) + Point3.dot u v * Point3.dot u v =
      Point3.dot u v * Point3.dot u v + quadrance (cross u v) := by ring1
  rw [hL, hR] at h; exact h

/-- Self cross product vanishes identically: `u × u = 0`. -/
theorem cross_self (u : Point3) : cross u u = Point3.ofInt 0 0 0 := by
  apply Point3.ext
  · change u.y * u.z - u.z * u.y = 0; ring1
  · change u.z * u.x - u.x * u.z = 0; ring1
  · change u.x * u.y - u.y * u.x = 0; ring1

/-- Cross product antisymmetry: `u × v = -(v × u)`. -/
theorem cross_antisymm (u v : Point3) : cross u v = Point3.neg (cross v u) := by
  apply Point3.ext <;> (unfold cross Point3.neg; ring1)

/-- Cross product is orthogonal to its left factor. -/
theorem dot_cross_left (u v : Point3) : Point3.dot u (cross u v) = 0 := by
  unfold Point3.dot cross; ring1

/-- Cross product is orthogonal to its right factor. -/
theorem dot_cross_right (u v : Point3) : Point3.dot v (cross u v) = 0 := by
  unfold Point3.dot cross; ring1

/-- Symmetry of the 3D spread: `s(u, v) = s(v, u)`. -/
theorem spread3_symm (u v : Point3) : spread3 u v = spread3 v u := by
  unfold spread3
  have hQ : quadrance (cross u v) = quadrance (cross v u) := by
    unfold quadrance Point3.dot cross; ring1
  have hDen : quadrance u * quadrance v = quadrance v * quadrance u := by ring1
  rw [hQ, hDen]

/-- Complementary identity for 3D spread: `s(u, v) = 1 - (u · v)² / (Q(u) Q(v))` for non-null
vectors. -/
theorem spread3_eq_one_sub {u v : Point3} (hu : quadrance u ≠ 0) (hv : quadrance v ≠ 0) :
    spread3 u v = 1 - (Point3.dot u v * Point3.dot u v) / (quadrance u * quadrance v) := by
  unfold spread3
  have hDen : quadrance u * quadrance v ≠ 0 := mul_ne_zero_direct hu hv
  apply mul_right_cancel_of_ne hDen
  have hDist : (1 - (Point3.dot u v * Point3.dot u v) / (quadrance u * quadrance v)) *
        (quadrance u * quadrance v) =
      quadrance u * quadrance v -
        (Point3.dot u v * Point3.dot u v) / (quadrance u * quadrance v) *
          (quadrance u * quadrance v) := by ring1
  rw [div_mul_cancel_of_ne _ _ hDen, hDist, div_mul_cancel_of_ne _ _ hDen, lagrange_identity]
  ring1

/-- `spread3` agrees with `Coordinates3.Vector.spread` for every pair of non-null vectors. -/
theorem spread3_eq_vec3_spread {u v : Point3} (hu : quadrance u ≠ 0) (hv : quadrance v ≠ 0) :
    spread3 u v =
      Coordinates3.Vector.spread (toVec3 u) (toVec3 v)
        (by rw [← quadrance_eq_vec3]; exact hu)
        (by rw [← quadrance_eq_vec3]; exact hv) := by
  rw [Coordinates3.Vector.spread_eq_cross_quadrance, ← toVec3_cross,
      ← quadrance_eq_vec3, ← quadrance_eq_vec3, ← quadrance_eq_vec3]
  rfl

/-- Every 3D rational spread is nonnegative: `0 ≤ s(u, v)`. -/
theorem spread3_nonneg (u v : Point3) : (0 : Rational) ≤ spread3 u v := by
  unfold spread3
  cases decEq (quadrance u * quadrance v) 0 with
  | isTrue h0 => rw [h0, div_zero_direct]
  | isFalse hNe =>
      have hDenNonneg : (0 : Rational) ≤ quadrance u * quadrance v := by
        have h := Order.Arithmetic.mul_le_mul_of_nonneg_left_direct (quadrance_nonneg v) (quadrance_nonneg u)
        have hz : quadrance u * 0 = 0 := by ring1
        rw [hz] at h; exact h
      have hDenPos : (0 : Rational) < quadrance u * quadrance v :=
        ⟨hDenNonneg, fun hGe => hNe (Basic.le_antisymm _ _ hGe hDenNonneg)⟩
      cases decEq (quadrance (cross u v)) 0 with
      | isTrue hc0 => rw [hc0, zero_div_direct]
      | isFalse hcNe =>
          have hcPos : (0 : Rational) < quadrance (cross u v) :=
            ⟨quadrance_nonneg _, fun hGe => hcNe (Basic.le_antisymm _ _ hGe (quadrance_nonneg _))⟩
          exact (rat_div_pos_of_pos hcPos hDenPos).1

/-- Every 3D rational spread of non-null vectors is at most `1`: `s(u, v) ≤ 1`. -/
theorem spread3_le_one {u v : Point3} (hu : quadrance u ≠ 0) (hv : quadrance v ≠ 0) :
    spread3 u v ≤ 1 := by
  rw [spread3_eq_one_sub hu hv]
  have hDenPos : (0 : Rational) < quadrance u * quadrance v := by
    have hDenNonneg : (0 : Rational) ≤ quadrance u * quadrance v := by
      have h := Order.Arithmetic.mul_le_mul_of_nonneg_left_direct (quadrance_nonneg v) (quadrance_nonneg u)
      have hz : quadrance u * 0 = 0 := by ring1
      rw [hz] at h; exact h
    exact ⟨hDenNonneg, fun hGe => mul_ne_zero_direct hu hv (Basic.le_antisymm _ _ hGe hDenNonneg)⟩
  have hFracNonneg : (0 : Rational) ≤ (Point3.dot u v * Point3.dot u v) / (quadrance u * quadrance v) := by
    cases decEq (Point3.dot u v) 0 with
    | isTrue hd =>
        rw [hd]
        have hz : (0 : Rational) * 0 = 0 := by ring1
        rw [hz, zero_div_direct]
    | isFalse hd => exact (rat_div_pos_of_pos (sq_pos_of_ne_zero hd) hDenPos).1
  have hAdd := Order.Arithmetic.add_le_add_right_direct hFracNonneg
    (1 - (Point3.dot u v * Point3.dot u v) / (quadrance u * quadrance v))
  have hL : (0 : Rational) + (1 - (Point3.dot u v * Point3.dot u v) / (quadrance u * quadrance v)) =
      1 - (Point3.dot u v * Point3.dot u v) / (quadrance u * quadrance v) := by ring1
  have hR : (Point3.dot u v * Point3.dot u v) / (quadrance u * quadrance v) +
      (1 - (Point3.dot u v * Point3.dot u v) / (quadrance u * quadrance v)) = 1 := by ring1
  rw [hL, hR] at hAdd; exact hAdd

/-- The spread of a vector with itself vanishes: `s(u, u) = 0`. -/
theorem spread3_self (u : Point3) : spread3 u u = 0 := by
  unfold spread3
  rw [cross_self]
  have hz : quadrance (Point3.ofInt 0 0 0) = 0 := (quadrance_eq_zero_iff _).mpr rfl
  rw [hz, zero_div_direct]

/-- Left projective scale invariance of 3D spread: `s(k · u, v) = s(u, v)` for `k ≠ 0`. -/
theorem spread3_scale_left {k : Rational} (hk : k ≠ 0) (u v : Point3) :
    spread3 (Point3.scale k u) v = spread3 u v := by
  unfold spread3
  have hCross : cross (Point3.scale k u) v = Point3.scale k (cross u v) := by
    apply Point3.ext <;> (unfold cross Point3.scale; ring1)
  rw [hCross, quadrance_scale, quadrance_scale]
  have hk2 : k * k ≠ 0 := mul_ne_zero_direct hk hk
  have hDen : k * k * quadrance u * quadrance v = k * k * (quadrance u * quadrance v) := by ring1
  rw [hDen]
  exact mul_div_mul_left_direct (k * k) (quadrance (cross u v)) (quadrance u * quadrance v) hk2

/-- Right projective scale invariance of 3D spread: `s(u, k · v) = s(u, v)` for `k ≠ 0`. -/
theorem spread3_scale_right {k : Rational} (hk : k ≠ 0) (u v : Point3) :
    spread3 u (Point3.scale k v) = spread3 u v := by
  rw [spread3_symm, spread3_scale_left hk, spread3_symm]

/-- Perpendicularity characterization: for non-null vectors, `s(u, v) = 1 ↔ u · v = 0`. -/
theorem spread3_eq_one_iff {u v : Point3} (hu : quadrance u ≠ 0) (hv : quadrance v ≠ 0) :
    spread3 u v = 1 ↔ Point3.dot u v = 0 := by
  have hDen : quadrance u * quadrance v ≠ 0 := mul_ne_zero_direct hu hv
  rw [spread3_eq_one_sub hu hv]
  constructor
  · intro h
    have hFrac0 : (Point3.dot u v * Point3.dot u v) / (quadrance u * quadrance v) = 0 := by
      have h1 : (Point3.dot u v * Point3.dot u v) / (quadrance u * quadrance v) =
          1 - (1 - (Point3.dot u v * Point3.dot u v) / (quadrance u * quadrance v)) := by ring1
      rw [h1, h]; ring1
    have hSq0 : Point3.dot u v * Point3.dot u v = 0 := by
      have hMul := congrArg (· * (quadrance u * quadrance v)) hFrac0
      rw [div_mul_cancel_of_ne _ _ hDen] at hMul
      have hz : (0 : Rational) * (quadrance u * quadrance v) = 0 := by ring1
      exact hMul.trans hz
    exact (sq_eq_zero_iff (Point3.dot u v)).mp hSq0
  · intro hd
    rw [hd]
    have hz : (0 : Rational) * 0 = 0 := by ring1
    rw [hz, zero_div_direct]; ring1

/-- Collinearity characterization: for non-null vectors, `s(u, v) = 0 ↔ u × v = 0`. -/
theorem spread3_eq_zero_iff {u v : Point3} (hu : quadrance u ≠ 0) (hv : quadrance v ≠ 0) :
    spread3 u v = 0 ↔ cross u v = Point3.ofInt 0 0 0 := by
  have hDen : quadrance u * quadrance v ≠ 0 := mul_ne_zero_direct hu hv
  unfold spread3
  constructor
  · intro h
    have hQ0 : quadrance (cross u v) = 0 := by
      have hMul := congrArg (· * (quadrance u * quadrance v)) h
      rw [div_mul_cancel_of_ne _ _ hDen] at hMul
      have hz : (0 : Rational) * (quadrance u * quadrance v) = 0 := by ring1
      exact hMul.trans hz
    exact (quadrance_eq_zero_iff (cross u v)).mp hQ0
  · intro hc
    rw [(quadrance_eq_zero_iff (cross u v)).mpr hc, zero_div_direct]

/-- `orient3` changes sign when swapping the last two arguments. -/
theorem orient3_swap_cd (a b c d : Point3) : orient3 a b d c = -orient3 a b c d := by
  unfold orient3 Point3.dot Point3.sub cross; ring1

/-- `orient3` changes sign when swapping the middle two arguments. -/
theorem orient3_swap_bc (a b c d : Point3) : orient3 a c b d = -orient3 a b c d := by
  unfold orient3 Point3.dot Point3.sub cross; ring1

/-- `orient3` changes sign when swapping the first two arguments. -/
theorem orient3_swap_ab (a b c d : Point3) : orient3 b a c d = -orient3 a b c d := by
  unfold orient3 Point3.dot Point3.sub cross; ring1

/-- `orient3` is invariant under even permutations `(a, b, c, d) ↦ (b, c, a, d)`. -/
theorem orient3_cyclic_abc (a b c d : Point3) : orient3 b c a d = orient3 a b c d := by
  unfold orient3 Point3.dot Point3.sub cross; ring1

/-- Affine linearity of `orient3` in its fourth argument along a segment. -/
theorem orient3_affine_d (a b c : Point3) (seg : Segment3) (t : Rational) :
    orient3 a b c (seg.atParam t) =
      (1 - t) * orient3 a b c seg.start + t * orient3 a b c seg.finish := by
  unfold orient3 Segment3.atParam Point3.dot Point3.add Point3.scale Point3.sub cross; ring1

/-- `orient3` vanishes on any affine combination of its first three vertices. -/
theorem orient3_barycentric_zero (a b c : Point3) (u v w : Rational) (hSum : u + v + w = 1) :
    orient3 a b c (Point3.add (Point3.scale u a) (Point3.add (Point3.scale v b) (Point3.scale w c))) = 0 := by
  have hu : u = 1 - v - w := by
    have h : u = (u + v + w) - v - w := by ring1
    rw [h, hSum]
  rw [hu]
  unfold orient3 Point3.dot Point3.add Point3.scale Point3.sub cross; ring1

/-- Translation invariance of `orient3`. -/
theorem orient3_translate (a b c d t : Point3) :
    orient3 (Point3.add a t) (Point3.add b t) (Point3.add c t) (Point3.add d t) =
      orient3 a b c d := by
  unfold orient3 Point3.dot Point3.sub Point3.add cross; ring1

/-- Cubic homogeneity of `orient3` under uniform scaling. -/
theorem orient3_scale (s : Rational) (a b c d : Point3) :
    orient3 (Point3.scale s a) (Point3.scale s b) (Point3.scale s c) (Point3.scale s d) =
      s * s * s * orient3 a b c d := by
  unfold orient3 Point3.dot Point3.sub Point3.scale cross; ring1

/-! ## Rational `SO(3, ℚ)` rotations via Cayley's parameterization -/

/-- Over `ℚ`, the Cayley cap denominator `1 + Q(v)` is strictly positive for every vector `v`. -/
theorem capDenominator_pos (v : Point3) :
    (0 : Rational) < Cayley.Cap.capDenominator (toVec3 v) := by
  unfold Cayley.Cap.capDenominator
  rw [← quadrance_eq_vec3]
  have h1 : (0 : Rational) < 1 := fromInt_lt_fromInt (by omega0)
  have hq : (0 : Rational) ≤ quadrance v := quadrance_nonneg v
  have h := rat_add_lt_of_lt_of_le h1 hq
  have hz : (0 : Rational) + 0 = 0 := by ring1
  rw [hz] at h; exact h

/-- Over `ℚ`, the Cayley cap denominator `1 + Q(v)` is unconditionally nonzero. -/
theorem capDenominator_ne_zero (v : Point3) :
    Cayley.Cap.capDenominator (toVec3 v) ≠ 0 := by
  have hPos := capDenominator_pos v
  intro hZero
  rw [hZero] at hPos
  exact hPos.2 (Basic.le_refl (0 : Rational))

/-- Unconditional rational `SO(3, ℚ)` rotation generated by any Cayley vector `v ∈ ℚ³`. -/
@[expose] def cayleyRotation (v : Point3) : Basic.Rotation Rational :=
  Cayley.Cap.capRotation (toVec3 v) (capDenominator_ne_zero v)

/-- The identity rotation `I ∈ SO(3, ℚ)`. -/
@[expose] def idRotation : Basic.Rotation Rational where
  matrix := Coordinates3.Matrix3.identity
  orthogonal := by
    unfold Coordinates3.Matrix3.IsOrthogonal
    rw [Coordinates3.Matrix3.transpose_identity, Coordinates3.Matrix3.mul_identity]
  determinantOne := by
    unfold Coordinates3.Matrix3.determinant Coordinates3.Matrix3.identity; ring1

/-- Left-orthogonality `Rᵀ · R = I` for every `R ∈ SO(3, ℚ)`, proved via the adjugate identity. -/
theorem rotation_transpose_mul_self (R : Basic.Rotation Rational) :
    Coordinates3.Matrix3.mul R.matrix.transpose R.matrix = Coordinates3.Matrix3.identity := by
  have hAdj : R.matrix.transpose = R.matrix.adjugate := by
    calc
      R.matrix.transpose =
          Coordinates3.Matrix3.mul Coordinates3.Matrix3.identity R.matrix.transpose :=
        (Coordinates3.Matrix3.identity_mul _).symm
      _ = Coordinates3.Matrix3.mul
            (Coordinates3.Matrix3.scale 1 Coordinates3.Matrix3.identity) R.matrix.transpose := by
        rw [Coordinates3.Matrix3.one_scale]
      _ = Coordinates3.Matrix3.mul
            (Coordinates3.Matrix3.scale R.matrix.determinant Coordinates3.Matrix3.identity)
            R.matrix.transpose := by rw [R.determinantOne]
      _ = Coordinates3.Matrix3.mul
            (Coordinates3.Matrix3.mul R.matrix.adjugate R.matrix) R.matrix.transpose := by
        rw [Coordinates3.Matrix3.adjugate_mul]
      _ = Coordinates3.Matrix3.mul R.matrix.adjugate
            (Coordinates3.Matrix3.mul R.matrix R.matrix.transpose) :=
        Coordinates3.Matrix3.mul_assoc _ _ _
      _ = Coordinates3.Matrix3.mul R.matrix.adjugate Coordinates3.Matrix3.identity := by
        rw [R.orthogonal]
      _ = R.matrix.adjugate := Coordinates3.Matrix3.mul_identity _
  rw [hAdj, Coordinates3.Matrix3.adjugate_mul, R.determinantOne, Coordinates3.Matrix3.one_scale]

/-- Inverse rotation `R⁻¹ = Rᵀ ∈ SO(3, ℚ)` for every certified rational rotation `R`. -/
@[expose] def invRotation (R : Basic.Rotation Rational) : Basic.Rotation Rational where
  matrix := R.matrix.transpose
  orthogonal := by
    unfold Coordinates3.Matrix3.IsOrthogonal
    rw [Coordinates3.Matrix3.transpose_transpose]
    exact rotation_transpose_mul_self R
  determinantOne := by
    rw [Coordinates3.Matrix3.determinant_transpose]
    exact R.determinantOne

/-- Apply a certified rational rotation `R ∈ SO(3, ℚ)` to a 3D point. -/
@[expose] def applyRotation (R : Basic.Rotation Rational) (p : Point3) : Point3 :=
  ofVec3 (Coordinates3.Matrix3.rowMul (toVec3 p) R.matrix)

/-- Apply a certified rational rotation `R ∈ SO(3, ℚ)` to a 3D segment. -/
@[expose] def applyRotationSegment (R : Basic.Rotation Rational) (seg : Segment3) : Segment3 :=
  ⟨applyRotation R seg.start, applyRotation R seg.finish⟩

private theorem list_length_map {α β : Type} (f : α → β) (xs : List α) :
    (xs.map f).length = xs.length :=
  Purelib.Data.List.Map.length_map f xs

private theorem list_getElem_map_clean {α β : Type} (f : α → β) (xs : List α) :
    ∀ (k : Nat) (h1 : k < (xs.map f).length) (h2 : k < xs.length),
      (xs.map f)[k]'h1 = f (xs[k]'h2) :=
  fun k h1 h2 => Purelib.Data.List.Map.getElem_map f xs k h2 h1

/-- Apply a certified rational rotation `R ∈ SO(3, ℚ)` to a polygonal loop. -/
@[expose] def applyRotationLoop (R : Basic.Rotation Rational) (loop : PolygonalLoop) : PolygonalLoop :=
  ⟨loop.vertices.map (applyRotation R), by rw [list_length_map]; exact loop.lengthGeThree⟩

/-- Apply a certified rational rotation `R ∈ SO(3, ℚ)` to a spatial link. -/
@[expose] def applyRotationLink (R : Basic.Rotation Rational) (link : SpatialLink) : SpatialLink :=
  ⟨link.components.map (applyRotationLoop R)⟩

/-- `applyRotation` preserves addition. -/
theorem applyRotation_add (R : Basic.Rotation Rational) (u v : Point3) :
    applyRotation R (Point3.add u v) = Point3.add (applyRotation R u) (applyRotation R v) := by
  apply Point3.ext <;>
    (unfold applyRotation ofVec3 toVec3 Coordinates3.Matrix3.rowMul Point3.add; ring1)

/-- `applyRotation` preserves subtraction. -/
theorem applyRotation_sub (R : Basic.Rotation Rational) (u v : Point3) :
    applyRotation R (Point3.sub u v) = Point3.sub (applyRotation R u) (applyRotation R v) := by
  apply Point3.ext <;>
    (unfold applyRotation ofVec3 toVec3 Coordinates3.Matrix3.rowMul Point3.sub; ring1)

/-- `applyRotation` preserves scalar multiplication. -/
theorem applyRotation_scale (R : Basic.Rotation Rational) (s : Rational) (u : Point3) :
    applyRotation R (Point3.scale s u) = Point3.scale s (applyRotation R u) := by
  apply Point3.ext <;>
    (unfold applyRotation ofVec3 toVec3 Coordinates3.Matrix3.rowMul Point3.scale; ring1)

/-- `applyRotation` commutes with affine segment parameterization. -/
theorem applyRotation_atParam (R : Basic.Rotation Rational) (seg : Segment3) (t : Rational) :
    applyRotation R (seg.atParam t) = (applyRotationSegment R seg).atParam t := by
  unfold Segment3.atParam applyRotationSegment
  rw [applyRotation_add, applyRotation_scale, applyRotation_sub]

/-- Composition law: `applyRotation (R₁.mul R₂) p = applyRotation R₂ (applyRotation R₁ p)`. -/
theorem applyRotation_mul (R₁ R₂ : Basic.Rotation Rational) (p : Point3) :
    applyRotation (Basic.Rotation.mul R₁ R₂) p = applyRotation R₂ (applyRotation R₁ p) := by
  unfold applyRotation Basic.Rotation.mul
  rw [toVec3_ofVec3, Coordinates3.Matrix3.rowMul_mul]

/-- The identity rotation acts trivially on every 3D point. -/
theorem applyRotation_id (p : Point3) : applyRotation idRotation p = p := by
  apply Point3.ext <;>
    (unfold applyRotation idRotation ofVec3 toVec3 Coordinates3.Matrix3.rowMul
      Coordinates3.Matrix3.identity; ring1)

/-- Left inverse action: `applyRotation (invRotation R) (applyRotation R p) = p`. -/
theorem applyRotation_inv_left (R : Basic.Rotation Rational) (p : Point3) :
    applyRotation (invRotation R) (applyRotation R p) = p := by
  rw [← applyRotation_mul]
  have hEq : Basic.Rotation.mul R (invRotation R) = idRotation := by
    apply Basic.Rotation.eq_of_matrix_eq
    exact R.orthogonal
  rw [hEq, applyRotation_id]

/-- Right inverse action: `applyRotation R (applyRotation (invRotation R) p) = p`. -/
theorem applyRotation_inv_right (R : Basic.Rotation Rational) (p : Point3) :
    applyRotation R (applyRotation (invRotation R) p) = p := by
  rw [← applyRotation_mul]
  have hEq : Basic.Rotation.mul (invRotation R) R = idRotation := by
    apply Basic.Rotation.eq_of_matrix_eq
    exact rotation_transpose_mul_self R
  rw [hEq, applyRotation_id]

/-- The zero Cayley vector generates the identity rotation. -/
theorem cayleyRotation_zero : cayleyRotation (Point3.ofInt 0 0 0) = idRotation := by
  apply Basic.Rotation.eq_of_matrix_eq
  apply Coordinates3.Matrix3.ext <;>
    (unfold cayleyRotation idRotation Cayley.Cap.capRotation Cayley.Cap.cap
      Cayley.Cap.capDenominator Coordinates3.Antisymmetric.anchor toVec3 Point3.ofInt
      Coordinates3.Matrix3.add Coordinates3.Matrix3.scale Coordinates3.Matrix3.mul
      Coordinates3.Matrix3.identity Coordinates3.Vector.quadrance Coordinates3.Vector.dot;
      decide)

/-- Negating the Cayley vector inverts the rotation: `cayleyRotation (-v) = invRotation (cayleyRotation v)`. -/
theorem cayleyRotation_neg (v : Point3) :
    cayleyRotation (Point3.neg v) = invRotation (cayleyRotation v) := by
  apply Basic.Rotation.eq_of_matrix_eq
  have hDen : Cayley.Cap.capDenominator (toVec3 (Point3.neg v)) = Cayley.Cap.capDenominator (toVec3 v) := by
    unfold Cayley.Cap.capDenominator
    rw [← quadrance_eq_vec3, ← quadrance_eq_vec3, quadrance_neg]
  change Cayley.Cap.cap (toVec3 (Point3.neg v)) (capDenominator_ne_zero (Point3.neg v)) =
    (Cayley.Cap.cap (toVec3 v) (capDenominator_ne_zero v)).transpose
  unfold Cayley.Cap.cap
  rw [hDen]
  apply Coordinates3.Matrix3.ext <;>
    (unfold Coordinates3.Matrix3.transpose Coordinates3.Matrix3.add Coordinates3.Matrix3.scale
      Coordinates3.Matrix3.mul Coordinates3.Matrix3.identity Coordinates3.Antisymmetric.anchor
      toVec3 Point3.neg; ring1)

/-- Every Cayley rotation fixes its own axis vector: `applyRotation (cayleyRotation v) v = v`. -/
theorem cayleyRotation_axis_fixed (v : Point3) :
    applyRotation (cayleyRotation v) v = v := by
  apply Point3.ext <;>
    (unfold applyRotation cayleyRotation Cayley.Cap.capRotation Cayley.Cap.cap
      ofVec3 toVec3 Coordinates3.Matrix3.rowMul Coordinates3.Matrix3.add
      Coordinates3.Matrix3.scale Coordinates3.Matrix3.mul Coordinates3.Matrix3.identity
      Coordinates3.Antisymmetric.anchor; ring1)

/-- `applyRotationLoop` acts trivially for `idRotation`. -/
theorem applyRotationLoop_id (loop : PolygonalLoop) : applyRotationLoop idRotation loop = loop := by
  have hMap : ∀ xs : List Point3, xs.map (applyRotation idRotation) = xs := by
    intro xs
    induction xs with
    | nil => rfl
    | cons hd tl ih =>
        change applyRotation idRotation hd :: tl.map _ = hd :: tl
        rw [applyRotation_id, ih]
  cases loop with
  | mk verts hLen =>
      unfold applyRotationLoop
      congr 1
      exact hMap verts

/-- `applyRotationLoop` is functorial under rotation multiplication. -/
theorem applyRotationLoop_mul (R₁ R₂ : Basic.Rotation Rational) (loop : PolygonalLoop) :
    applyRotationLoop (Basic.Rotation.mul R₁ R₂) loop =
      applyRotationLoop R₂ (applyRotationLoop R₁ loop) := by
  have hMap : ∀ xs : List Point3,
      xs.map (applyRotation (Basic.Rotation.mul R₁ R₂)) =
        (xs.map (applyRotation R₁)).map (applyRotation R₂) := by
    intro xs
    induction xs with
    | nil => rfl
    | cons hd tl ih =>
        change applyRotation (Basic.Rotation.mul R₁ R₂) hd :: _ =
          applyRotation R₂ (applyRotation R₁ hd) :: _
        rw [applyRotation_mul, ih]
  cases loop with
  | mk verts hLen =>
      unfold applyRotationLoop
      congr 1
      exact hMap verts

/-- Left inverse action on polygonal loops. -/
theorem applyRotationLoop_inv_left (R : Basic.Rotation Rational) (loop : PolygonalLoop) :
    applyRotationLoop (invRotation R) (applyRotationLoop R loop) = loop := by
  rw [← applyRotationLoop_mul]
  have hEq : Basic.Rotation.mul R (invRotation R) = idRotation :=
    Basic.Rotation.eq_of_matrix_eq _ _ R.orthogonal
  rw [hEq, applyRotationLoop_id]

/-- Right inverse action on polygonal loops. -/
theorem applyRotationLoop_inv_right (R : Basic.Rotation Rational) (loop : PolygonalLoop) :
    applyRotationLoop R (applyRotationLoop (invRotation R) loop) = loop := by
  rw [← applyRotationLoop_mul]
  have hEq : Basic.Rotation.mul (invRotation R) R = idRotation :=
    Basic.Rotation.eq_of_matrix_eq _ _ (rotation_transpose_mul_self R)
  rw [hEq, applyRotationLoop_id]

/-- `applyRotationLink` acts trivially for `idRotation`. -/
theorem applyRotationLink_id (link : SpatialLink) : applyRotationLink idRotation link = link := by
  cases link with
  | mk comps =>
      unfold applyRotationLink
      congr 1
      induction comps with
      | nil => rfl
      | cons hd tl ih =>
          change applyRotationLoop idRotation hd :: tl.map _ = hd :: tl
          rw [applyRotationLoop_id, ih]

/-- `applyRotationLink` is functorial under rotation multiplication. -/
theorem applyRotationLink_mul (R₁ R₂ : Basic.Rotation Rational) (link : SpatialLink) :
    applyRotationLink (Basic.Rotation.mul R₁ R₂) link =
      applyRotationLink R₂ (applyRotationLink R₁ link) := by
  cases link with
  | mk comps =>
      unfold applyRotationLink
      congr 1
      induction comps with
      | nil => rfl
      | cons hd tl ih =>
          change applyRotationLoop (Basic.Rotation.mul R₁ R₂) hd :: _ =
            applyRotationLoop R₂ (applyRotationLoop R₁ hd) :: _
          rw [applyRotationLoop_mul, ih]

/-- Left inverse action on spatial links. -/
theorem applyRotationLink_inv_left (R : Basic.Rotation Rational) (link : SpatialLink) :
    applyRotationLink (invRotation R) (applyRotationLink R link) = link := by
  rw [← applyRotationLink_mul]
  have hEq : Basic.Rotation.mul R (invRotation R) = idRotation :=
    Basic.Rotation.eq_of_matrix_eq _ _ R.orthogonal
  rw [hEq, applyRotationLink_id]

/-- Right inverse action on spatial links. -/
theorem applyRotationLink_inv_right (R : Basic.Rotation Rational) (link : SpatialLink) :
    applyRotationLink R (applyRotationLink (invRotation R) link) = link := by
  rw [← applyRotationLink_mul]
  have hEq : Basic.Rotation.mul (invRotation R) R = idRotation :=
    Basic.Rotation.eq_of_matrix_eq _ _ (rotation_transpose_mul_self R)
  rw [hEq, applyRotationLink_id]

/-- Every `R ∈ SO(3, ℚ)` preserves Euclidean dot products. -/
theorem applyRotation_dot (R : Basic.Rotation Rational) (u v : Point3) :
    Point3.dot (applyRotation R u) (applyRotation R v) = Point3.dot u v := by
  rw [toVec3_dot, toVec3_dot]
  unfold applyRotation
  rw [toVec3_ofVec3, toVec3_ofVec3]
  exact Coordinates3.Matrix3.dot_rowMul_of_isOrthogonal R.orthogonal (toVec3 u) (toVec3 v)

/-- Every `R ∈ SO(3, ℚ)` preserves vector quadrance. -/
theorem applyRotation_quadrance (R : Basic.Rotation Rational) (u : Point3) :
    quadrance (applyRotation R u) = quadrance u :=
  applyRotation_dot R u u

/-- Every `R ∈ SO(3, ℚ)` preserves point-to-point quadrance. -/
theorem applyRotation_pointQuadrance (R : Basic.Rotation Rational) (p q : Point3) :
    pointQuadrance (applyRotation R p) (applyRotation R q) = pointQuadrance p q := by
  unfold pointQuadrance
  rw [← applyRotation_sub, applyRotation_quadrance]

/-- Determinant multiplicativity for `Matrix3.rowMul`:
`det(u M, v M, w M) = det(u, v, w) · det(M)`. -/
theorem determinant_rowMul_matrix3 (M : Coordinates3.Matrix3 Rational)
    (u v w : Coordinates3.Vector Rational) :
    Coordinates3.Vector.determinant (Coordinates3.Matrix3.rowMul u M)
      (Coordinates3.Matrix3.rowMul v M) (Coordinates3.Matrix3.rowMul w M) =
      Coordinates3.Vector.determinant u v w * M.determinant := by
  unfold Coordinates3.Vector.determinant Coordinates3.Matrix3.rowMul Coordinates3.Matrix3.determinant
  ring1

/-- Every `R ∈ SO(3, ℚ)` preserves oriented tetrahedron volume `orient3`. -/
theorem applyRotation_orient3 (R : Basic.Rotation Rational) (a b c d : Point3) :
    orient3 (applyRotation R a) (applyRotation R b) (applyRotation R c) (applyRotation R d) =
      orient3 a b c d := by
  rw [orient3_eq_referenceDeterminant, orient3_eq_referenceDeterminant]
  unfold Tetrahedron.referenceDeterminant
  have hDisp : ∀ p q : Point3,
      Coordinates3.Vector.displacement (toVec3 (applyRotation R p)) (toVec3 (applyRotation R q)) =
        Coordinates3.Matrix3.rowMul (Coordinates3.Vector.displacement (toVec3 p) (toVec3 q)) R.matrix := by
    intro p q
    apply Coordinates3.Vector.ext <;>
      (unfold Coordinates3.Vector.displacement applyRotation ofVec3 toVec3
        Coordinates3.Matrix3.rowMul; ring1)
  rw [hDisp a b, hDisp a c, hDisp a d, determinant_rowMul_matrix3, R.determinantOne]
  ring1

/-- Every `R ∈ SO(3, ℚ)` is equivariant with respect to the 3D cross product:
`R(u × v) = (R u) × (R v)`. -/
theorem applyRotation_cross (R : Basic.Rotation Rational) (u v : Point3) :
    applyRotation R (cross u v) = cross (applyRotation R u) (applyRotation R v) := by
  apply (pointQuadrance_eq_zero_iff _ _).mp
  have hExpand : ∀ a b : Point3,
      pointQuadrance a b = quadrance a + quadrance b - 2 * Point3.dot a b := by
    intro a b; unfold pointQuadrance quadrance Point3.dot Point3.sub; ring1
  rw [hExpand, applyRotation_quadrance]
  have hCrossQ : quadrance (cross (applyRotation R u) (applyRotation R v)) = quadrance (cross u v) := by
    have h1 := lagrange_identity (applyRotation R u) (applyRotation R v)
    have h2 := lagrange_identity u v
    rw [applyRotation_quadrance, applyRotation_quadrance, applyRotation_dot] at h1
    have hEq : Point3.dot u v * Point3.dot u v + quadrance (cross (applyRotation R u) (applyRotation R v)) =
        Point3.dot u v * Point3.dot u v + quadrance (cross u v) := h1.symm.trans h2
    have hCancel : quadrance (cross (applyRotation R u) (applyRotation R v)) =
        (Point3.dot u v * Point3.dot u v + quadrance (cross (applyRotation R u) (applyRotation R v))) -
          Point3.dot u v * Point3.dot u v := by ring1
    rw [hCancel, hEq]; ring1
  have hDotEq : Point3.dot (applyRotation R (cross u v)) (cross (applyRotation R u) (applyRotation R v)) =
      quadrance (cross u v) := by
    have hDetDot : ∀ a b c : Point3,
        Point3.dot a (cross b c) = Coordinates3.Vector.determinant (toVec3 a) (toVec3 b) (toVec3 c) := by
      intro a b c; unfold Point3.dot cross Coordinates3.Vector.determinant toVec3; ring1
    rw [hDetDot]
    unfold applyRotation
    rw [toVec3_ofVec3, toVec3_ofVec3, toVec3_ofVec3, determinant_rowMul_matrix3, R.determinantOne]
    have h1 : Coordinates3.Vector.determinant (toVec3 (cross u v)) (toVec3 u) (toVec3 v) * 1 =
        Point3.dot (cross u v) (cross u v) := by
      rw [← hDetDot]; ring1
    exact h1
  rw [hCrossQ, hDotEq]; ring1

/-- Every `R ∈ SO(3, ℚ)` preserves 3D spreads `spread3`. -/
theorem applyRotation_spread3 (R : Basic.Rotation Rational) (u v : Point3) :
    spread3 (applyRotation R u) (applyRotation R v) = spread3 u v := by
  unfold spread3
  rw [← applyRotation_cross, applyRotation_quadrance, applyRotation_quadrance, applyRotation_quadrance]

/-- Every `R ∈ SO(3, ℚ)` is injective on `ℚ³`. -/
theorem applyRotation_injective (R : Basic.Rotation Rational) {p q : Point3}
    (hEq : applyRotation R p = applyRotation R q) : p = q := by
  cases decEq p q with
  | isTrue h => exact h
  | isFalse hNe =>
      have hPos : (0 : Rational) < pointQuadrance p q := pointQuadrance_pos_of_ne hNe
      rw [← applyRotation_pointQuadrance R p q, hEq, pointQuadrance_self] at hPos
      exact False.elim (hPos.2 (Basic.le_refl (0 : Rational)))

/-- Rotating both segments and the separating normal transports any `PlaneSeparation` with
identical cut and margin. -/
def applyRotationPlaneSep (R : Basic.Rotation Rational) {s₁ s₂ : Segment3}
    (cert : PlaneSeparation s₁ s₂) :
    PlaneSeparation (applyRotationSegment R s₁) (applyRotationSegment R s₂) where
  normal := applyRotation R cert.normal
  cut := cert.cut
  margin := cert.margin
  marginPositive := cert.marginPositive
  firstStartLe := by
    change Point3.dot (applyRotation R cert.normal) (applyRotation R s₁.start) ≤ cert.cut
    rw [applyRotation_dot]; exact cert.firstStartLe
  firstFinishLe := by
    change Point3.dot (applyRotation R cert.normal) (applyRotation R s₁.finish) ≤ cert.cut
    rw [applyRotation_dot]; exact cert.firstFinishLe
  secondStartGe := by
    change cert.cut + cert.margin ≤ Point3.dot (applyRotation R cert.normal) (applyRotation R s₂.start)
    rw [applyRotation_dot]; exact cert.secondStartGe
  secondFinishGe := by
    change cert.cut + cert.margin ≤ Point3.dot (applyRotation R cert.normal) (applyRotation R s₂.finish)
    rw [applyRotation_dot]; exact cert.secondFinishGe

private theorem list_getElem_map_eq {α β : Type} (f : α → β) (xs : List β) (ys : List α)
    (hEq : xs = ys.map f) (k₁ k₂ : Nat) (hkEq : k₁ = k₂)
    (h₁ : k₁ < xs.length) (h₂ : k₂ < ys.length) :
    xs[k₁]'h₁ = f (ys[k₂]'h₂) := by
  subst hEq; subst hkEq; exact list_getElem_map_clean f ys k₁ h₁ h₂

private theorem rotatedComponent_edgeCount (R : Basic.Rotation Rational) (link : SpatialLink)
    (c : Fin (applyRotationLink R link).componentCount)
    (c' : Fin link.componentCount) (hcEq : c'.val = c.val) :
    ((applyRotationLink R link).componentAt c).edgeCount = (link.componentAt c').edgeCount := by
  have hComp : (applyRotationLink R link).componentAt c = applyRotationLoop R (link.componentAt c') :=
    list_getElem_map_eq (applyRotationLoop R) (applyRotationLink R link).components link.components
      rfl c.val c'.val hcEq.symm c.isLt c'.isLt
  have hVerts : ((applyRotationLink R link).componentAt c).vertices =
      (link.componentAt c').vertices.map (applyRotation R) :=
    congrArg PolygonalLoop.vertices hComp
  unfold PolygonalLoop.edgeCount
  rw [hVerts, list_length_map]

private theorem rotatedComponent_edge_eq (R : Basic.Rotation Rational) (link : SpatialLink)
    (c : Fin (applyRotationLink R link).componentCount)
    (c' : Fin link.componentCount) (hcEq : c'.val = c.val)
    (i : Fin ((applyRotationLink R link).componentAt c).edgeCount)
    (i' : Fin (link.componentAt c').edgeCount) (hiEq : i'.val = i.val) :
    ((applyRotationLink R link).componentAt c).edge i =
      applyRotationSegment R ((link.componentAt c').edge i') := by
  have hComp : (applyRotationLink R link).componentAt c = applyRotationLoop R (link.componentAt c') :=
    list_getElem_map_eq (applyRotationLoop R) (applyRotationLink R link).components link.components
      rfl c.val c'.val hcEq.symm c.isLt c'.isLt
  have hVerts : ((applyRotationLink R link).componentAt c).vertices =
      (link.componentAt c').vertices.map (applyRotation R) :=
    congrArg PolygonalLoop.vertices hComp
  have hLen : ((applyRotationLink R link).componentAt c).edgeCount = (link.componentAt c').edgeCount :=
    rotatedComponent_edgeCount R link c c' hcEq
  have hModEq : (i.val + 1) % ((applyRotationLink R link).componentAt c).edgeCount =
      (i'.val + 1) % (link.componentAt c').edgeCount := by
    have h1 : (i.val + 1) % ((applyRotationLink R link).componentAt c).edgeCount =
        (i.val + 1) % (link.componentAt c').edgeCount :=
      congrArg (fun m => (i.val + 1) % m) hLen
    rw [h1, hiEq]
  apply Segment3.ext
  · exact list_getElem_map_eq (applyRotation R) _ _ hVerts i.val i'.val hiEq.symm i.isLt i'.isLt
  · exact list_getElem_map_eq (applyRotation R) _ _ hVerts _ _ hModEq _ _

/-- Every rational rotation `R ∈ SO(3, ℚ)` preserves `SpatialLink.EmbeddingCertificate`
constructively by rotating every separating plane normal. -/
def applyRotation_embedded (R : Basic.Rotation Rational) {link : SpatialLink}
    (cert : SpatialLink.EmbeddingCertificate link) :
    SpatialLink.EmbeddingCertificate (applyRotationLink R link) where
  nondegenerate := by
    intro c i
    have hLenC : (applyRotationLink R link).componentCount = link.componentCount := list_length_map _ _
    let c' : Fin link.componentCount := ⟨c.val, hLenC ▸ c.isLt⟩
    have hLen : ((applyRotationLink R link).componentAt c).edgeCount = (link.componentAt c').edgeCount :=
      rotatedComponent_edgeCount R link c c' rfl
    let i' : Fin (link.componentAt c').edgeCount := ⟨i.val, hLen ▸ i.isLt⟩
    rw [rotatedComponent_edge_eq R link c c' rfl i i' rfl]
    unfold Segment3.Nondegenerate applyRotationSegment
    intro hEq
    exact cert.nondegenerate c' i' (applyRotation_injective R hEq)
  sameComponentSeparated := by
    intro c i j hNonAdj
    have hLenC : (applyRotationLink R link).componentCount = link.componentCount := list_length_map _ _
    let c' : Fin link.componentCount := ⟨c.val, hLenC ▸ c.isLt⟩
    have hLen : ((applyRotationLink R link).componentAt c).edgeCount = (link.componentAt c').edgeCount :=
      rotatedComponent_edgeCount R link c c' rfl
    let i' : Fin (link.componentAt c').edgeCount := ⟨i.val, hLen ▸ i.isLt⟩
    let j' : Fin (link.componentAt c').edgeCount := ⟨j.val, hLen ▸ j.isLt⟩
    have hNonAdj' : ¬ (link.componentAt c').Adjacent i' j' := by
      intro hAdj
      apply hNonAdj
      rcases hAdj with h1 | h2 | h3
      · exact Or.inl (Fin.ext (congrArg (fun x : Fin (link.componentAt c').edgeCount => x.val) h1))
      · exact Or.inr (Or.inl (Fin.ext (by
          have hv : (i.val + 1) % (link.componentAt c').edgeCount = j.val := congrArg Fin.val h2
          exact (congrArg (fun m => (i.val + 1) % m) hLen).trans hv)))
      · exact Or.inr (Or.inr (Fin.ext (by
          have hv : (j.val + 1) % (link.componentAt c').edgeCount = i.val := congrArg Fin.val h3
          exact (congrArg (fun m => (j.val + 1) % m) hLen).trans hv)))
    rw [rotatedComponent_edge_eq R link c c' rfl i i' rfl,
        rotatedComponent_edge_eq R link c c' rfl j j' rfl]
    exact applyRotationPlaneSep R (cert.sameComponentSeparated c' i' j' hNonAdj')
  distinctComponentsSeparated := by
    intro c₁ c₂ hDiff i j
    have hLenC : (applyRotationLink R link).componentCount = link.componentCount := list_length_map _ _
    let c₁' : Fin link.componentCount := ⟨c₁.val, hLenC ▸ c₁.isLt⟩
    let c₂' : Fin link.componentCount := ⟨c₂.val, hLenC ▸ c₂.isLt⟩
    have hDiff' : c₁' ≠ c₂' := fun h =>
      hDiff (Fin.ext (congrArg (fun x : Fin link.componentCount => x.val) h))
    have hL1 : ((applyRotationLink R link).componentAt c₁).edgeCount = (link.componentAt c₁').edgeCount :=
      rotatedComponent_edgeCount R link c₁ c₁' rfl
    have hL2 : ((applyRotationLink R link).componentAt c₂).edgeCount = (link.componentAt c₂').edgeCount :=
      rotatedComponent_edgeCount R link c₂ c₂' rfl
    let i' : Fin (link.componentAt c₁').edgeCount := ⟨i.val, hL1 ▸ i.isLt⟩
    let j' : Fin (link.componentAt c₂').edgeCount := ⟨j.val, hL2 ▸ j.isLt⟩
    rw [rotatedComponent_edge_eq R link c₁ c₁' rfl i i' rfl,
        rotatedComponent_edge_eq R link c₂ c₂' rfl j j' rfl]
    exact applyRotationPlaneSep R (cert.distinctComponentsSeparated c₁' c₂' hDiff' i' j')

/-- Inverse transport of an embedding certificate back across `applyRotationLink R`. -/
def applyRotation_embedded_inv (R : Basic.Rotation Rational) {link : SpatialLink}
    (cert : SpatialLink.EmbeddingCertificate (applyRotationLink R link)) :
    SpatialLink.EmbeddingCertificate link :=
  applyRotationLink_inv_left R link ▸ applyRotation_embedded (invRotation R) cert

/-- Rotating by any `R ∈ SO(3, ℚ)` preserves embeddability in both directions. -/
theorem applyRotation_embedded_iff (R : Basic.Rotation Rational) (link : SpatialLink) :
    Nonempty (SpatialLink.EmbeddingCertificate (applyRotationLink R link)) ↔
      Nonempty (SpatialLink.EmbeddingCertificate link) :=
  ⟨fun ⟨c⟩ => ⟨applyRotation_embedded_inv R c⟩, fun ⟨c⟩ => ⟨applyRotation_embedded R c⟩⟩

/-! ## Rational triangles and exact `orient3`-based segment–triangle intersection / disjointness -/

/-- A rational oriented triangle `(a, b, c)` in `ℚ³`. -/
@[ext]
structure Triangle3 where
  /-- First vertex. -/ a : Point3
  /-- Second vertex. -/ b : Point3
  /-- Third vertex. -/ c : Point3
deriving DecidableEq

namespace Triangle3

/-- Oriented area normal `(b - a) × (c - a)` of the triangle. -/
@[expose] def normal (tri : Triangle3) : Point3 :=
  cross (Point3.sub tri.b tri.a) (Point3.sub tri.c tri.a)

/-- Nondegeneracy (non-collinearity): `0 < Q((b - a) × (c - a))`. -/
@[expose] def Nondegenerate (tri : Triangle3) : Prop :=
  (0 : Rational) < quadrance tri.normal

/-- Barycentric membership in the closed rational triangle `△abc`. -/
@[expose] def ContainsPoint (tri : Triangle3) (p : Point3) : Prop :=
  ∃ u v w : Rational,
    0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧ u + v + w = 1 ∧
    p = Point3.add (Point3.scale u tri.a)
      (Point3.add (Point3.scale v tri.b) (Point3.scale w tri.c))

/-- Apply a rotation `R ∈ SO(3, ℚ)` to a triangle. -/
@[expose] def applyRotation (R : Basic.Rotation Rational) (tri : Triangle3) : Triangle3 :=
  ⟨RationalGeometry.applyRotation R tri.a,
   RationalGeometry.applyRotation R tri.b,
   RationalGeometry.applyRotation R tri.c⟩

/-- `Triangle3.applyRotation` acts trivially for `idRotation`. -/
theorem applyRotation_id (tri : Triangle3) : tri.applyRotation idRotation = tri := by
  apply Triangle3.ext <;> exact RationalGeometry.applyRotation_id _

/-- `Triangle3.applyRotation` is functorial under rotation multiplication. -/
theorem applyRotation_mul (R₁ R₂ : Basic.Rotation Rational) (tri : Triangle3) :
    tri.applyRotation (Basic.Rotation.mul R₁ R₂) =
      (tri.applyRotation R₁).applyRotation R₂ := by
  apply Triangle3.ext <;> exact RationalGeometry.applyRotation_mul R₁ R₂ _

/-- Left inverse action on triangles. -/
theorem applyRotation_inv_left (R : Basic.Rotation Rational) (tri : Triangle3) :
    (tri.applyRotation R).applyRotation (invRotation R) = tri := by
  apply Triangle3.ext <;> exact RationalGeometry.applyRotation_inv_left R _

/-- Right inverse action on triangles. -/
theorem applyRotation_inv_right (R : Basic.Rotation Rational) (tri : Triangle3) :
    (tri.applyRotation (invRotation R)).applyRotation R = tri := by
  apply Triangle3.ext <;> exact RationalGeometry.applyRotation_inv_right R _

/-- Rotating a triangle rotates its oriented normal vector. -/
theorem applyRotation_normal (R : Basic.Rotation Rational) (tri : Triangle3) :
    (tri.applyRotation R).normal = RationalGeometry.applyRotation R tri.normal := by
  unfold normal applyRotation
  rw [← applyRotation_sub, ← applyRotation_sub, applyRotation_cross]

/-- Rotation preserves triangle nondegeneracy in both directions. -/
theorem applyRotation_nondegenerate_iff (R : Basic.Rotation Rational) (tri : Triangle3) :
    (tri.applyRotation R).Nondegenerate ↔ tri.Nondegenerate := by
  unfold Nondegenerate
  rw [applyRotation_normal, applyRotation_quadrance]

/-- Rotation preserves barycentric triangle membership in both directions. -/
theorem applyRotation_containsPoint_iff (R : Basic.Rotation Rational) (tri : Triangle3) (p : Point3) :
    (tri.applyRotation R).ContainsPoint (RationalGeometry.applyRotation R p) ↔ tri.ContainsPoint p := by
  unfold ContainsPoint applyRotation
  constructor
  · rintro ⟨u, v, w, hu, hv, hw, hSum, hEq⟩
    refine ⟨u, v, w, hu, hv, hw, hSum, ?_⟩
    apply applyRotation_injective R
    rw [applyRotation_add, applyRotation_scale, applyRotation_add, applyRotation_scale, applyRotation_scale]
    exact hEq
  · rintro ⟨u, v, w, hu, hv, hw, hSum, hEq⟩
    refine ⟨u, v, w, hu, hv, hw, hSum, ?_⟩
    rw [hEq, applyRotation_add, applyRotation_scale, applyRotation_add, applyRotation_scale, applyRotation_scale]

end Triangle3

/-- Universal `orient3` sum identity:
`orient3(p, q, a, b) + orient3(p, q, b, c) + orient3(p, q, c, a) = orient3(a, b, c, q) - orient3(a, b, c, p)`. -/
theorem orient3_triangle_sum (a b c p q : Point3) :
    orient3 p q a b + orient3 p q b c + orient3 p q c a =
      orient3 a b c q - orient3 a b c p := by
  unfold orient3 Point3.dot Point3.sub cross; ring1

/-- Universal 3D Cramer identity (x-coordinate) for segment–triangle intersection. -/
theorem orient3_cramer_x (a b c p q : Point3) :
    orient3 p q b c * a.x + orient3 p q c a * b.x + orient3 p q a b * c.x =
      orient3 a b c q * p.x - orient3 a b c p * q.x := by
  unfold orient3 Point3.dot Point3.sub cross; ring1

/-- Universal 3D Cramer identity (y-coordinate) for segment–triangle intersection. -/
theorem orient3_cramer_y (a b c p q : Point3) :
    orient3 p q b c * a.y + orient3 p q c a * b.y + orient3 p q a b * c.y =
      orient3 a b c q * p.y - orient3 a b c p * q.y := by
  unfold orient3 Point3.dot Point3.sub cross; ring1

/-- Universal 3D Cramer identity (z-coordinate) for segment–triangle intersection. -/
theorem orient3_cramer_z (a b c p q : Point3) :
    orient3 p q b c * a.z + orient3 p q c a * b.z + orient3 p q a b * c.z =
      orient3 a b c q * p.z - orient3 a b c p * q.z := by
  unfold orient3 Point3.dot Point3.sub cross; ring1

/-- Universal 3D Cramer identity for segment–triangle intersection:
`oBC · a + oCA · b + oAB · c = oQ · p - oP · q`. -/
theorem orient3_cramer_point (a b c p q : Point3) :
    Point3.add (Point3.scale (orient3 p q b c) a)
      (Point3.add (Point3.scale (orient3 p q c a) b)
        (Point3.scale (orient3 p q a b) c)) =
    Point3.sub (Point3.scale (orient3 a b c q) p) (Point3.scale (orient3 a b c p) q) := by
  apply Point3.ext
  · unfold Point3.add Point3.sub Point3.scale
    have hx := orient3_cramer_x a b c p q
    have hL : orient3 p q b c * a.x + (orient3 p q c a * b.x + orient3 p q a b * c.x) =
        orient3 p q b c * a.x + orient3 p q c a * b.x + orient3 p q a b * c.x := by ring1
    rw [hL, hx]
  · unfold Point3.add Point3.sub Point3.scale
    have hy := orient3_cramer_y a b c p q
    have hL : orient3 p q b c * a.y + (orient3 p q c a * b.y + orient3 p q a b * c.y) =
        orient3 p q b c * a.y + orient3 p q c a * b.y + orient3 p q a b * c.y := by ring1
    rw [hL, hy]
  · unfold Point3.add Point3.sub Point3.scale
    have hz := orient3_cramer_z a b c p q
    have hL : orient3 p q b c * a.z + (orient3 p q c a * b.z + orient3 p q a b * c.z) =
        orient3 p q b c * a.z + orient3 p q c a * b.z + orient3 p q a b * c.z := by ring1
    rw [hL, hz]

/-- Barycentric coordinates of any point lying simultaneously on line `p q` and plane `△abc`
are uniquely determined by `orient3`:
`orient3(p, q, b, c) = u · (oQ - oP)`, `orient3(p, q, c, a) = v · (oQ - oP)`,
`orient3(p, q, a, b) = w · (oQ - oP)`. -/
theorem orient3_barycentric_eq (a b c p q : Point3) (t u v w : Rational)
    (hSum : u + v + w = 1)
    (hHit : Segment3.atParam ⟨p, q⟩ t =
      Point3.add (Point3.scale u a) (Point3.add (Point3.scale v b) (Point3.scale w c))) :
    orient3 p q b c = u * (orient3 a b c q - orient3 a b c p) ∧
    orient3 p q c a = v * (orient3 a b c q - orient3 a b c p) ∧
    orient3 p q a b = w * (orient3 a b c q - orient3 a b c p) := by
  have hLinear : ∀ x : Point3, orient3 p q x (Segment3.atParam ⟨p, q⟩ t) = 0 := by
    intro x
    unfold orient3 Segment3.atParam Point3.dot Point3.add Point3.scale Point3.sub cross; ring1
  have hExp : ∀ x : Point3,
      orient3 p q x (Point3.add (Point3.scale u a)
          (Point3.add (Point3.scale v b) (Point3.scale w c))) =
        u * orient3 p q x a + v * orient3 p q x b + w * orient3 p q x c := by
    intro x
    have hu : u = 1 - v - w := by
      have h : u = (u + v + w) - v - w := by ring1
      rw [h, hSum]
    rw [hu]
    unfold orient3 Point3.dot Point3.add Point3.scale Point3.sub cross; ring1
  have hA : u * orient3 p q a a + v * orient3 p q a b + w * orient3 p q a c = 0 := by
    rw [← hExp a, ← hHit]; exact hLinear a
  have hB : u * orient3 p q b a + v * orient3 p q b b + w * orient3 p q b c = 0 := by
    rw [← hExp b, ← hHit]; exact hLinear b
  have hC : u * orient3 p q c a + v * orient3 p q c b + w * orient3 p q c c = 0 := by
    rw [← hExp c, ← hHit]; exact hLinear c
  have hAA : orient3 p q a a = 0 := by unfold orient3 Point3.dot Point3.sub cross; ring1
  have hBB : orient3 p q b b = 0 := by unfold orient3 Point3.dot Point3.sub cross; ring1
  have hCC : orient3 p q c c = 0 := by unfold orient3 Point3.dot Point3.sub cross; ring1
  have hAC : orient3 p q a c = -orient3 p q c a := orient3_swap_cd p q c a
  have hBA : orient3 p q b a = -orient3 p q a b := orient3_swap_cd p q a b
  have hCB : orient3 p q c b = -orient3 p q b c := orient3_swap_cd p q b c
  rw [hAA, hAC] at hA
  rw [hBB, hBA] at hB
  rw [hCC, hCB] at hC
  have h1 : v * orient3 p q a b = w * orient3 p q c a := by
    have h : v * orient3 p q a b - w * orient3 p q c a =
        u * 0 + v * orient3 p q a b + w * -orient3 p q c a := by ring1
    have hz : v * orient3 p q a b - w * orient3 p q c a = 0 := h.trans hA
    have h2 : v * orient3 p q a b = (v * orient3 p q a b - w * orient3 p q c a) + w * orient3 p q c a := by
      ring1
    rw [h2, hz]; ring1
  have h2 : u * orient3 p q a b = w * orient3 p q b c := by
    have h : w * orient3 p q b c - u * orient3 p q a b =
        u * -orient3 p q a b + v * 0 + w * orient3 p q b c := by ring1
    have hz : w * orient3 p q b c - u * orient3 p q a b = 0 := h.trans hB
    have h3 : u * orient3 p q a b = w * orient3 p q b c - (w * orient3 p q b c - u * orient3 p q a b) := by
      ring1
    rw [h3, hz]; ring1
  have h3 : u * orient3 p q c a = v * orient3 p q b c := by
    have h : u * orient3 p q c a - v * orient3 p q b c =
        u * orient3 p q c a + v * -orient3 p q b c + w * 0 := by ring1
    have hz : u * orient3 p q c a - v * orient3 p q b c = 0 := h.trans hC
    have h4 : u * orient3 p q c a = (u * orient3 p q c a - v * orient3 p q b c) + v * orient3 p q b c := by
      ring1
    rw [h4, hz]; ring1
  have hTot := orient3_triangle_sum a b c p q
  refine ⟨?_, ?_, ?_⟩
  · rw [← hTot]
    calc
      orient3 p q b c = (u + v + w) * orient3 p q b c := by rw [hSum]; ring1
      _ = u * orient3 p q b c + v * orient3 p q b c + w * orient3 p q b c := by ring1
      _ = u * orient3 p q b c + u * orient3 p q c a + u * orient3 p q a b := by rw [← h3, ← h2]
      _ = u * (orient3 p q a b + orient3 p q b c + orient3 p q c a) := by ring1
  · rw [← hTot]
    calc
      orient3 p q c a = (u + v + w) * orient3 p q c a := by rw [hSum]; ring1
      _ = u * orient3 p q c a + v * orient3 p q c a + w * orient3 p q c a := by ring1
      _ = v * orient3 p q b c + v * orient3 p q c a + v * orient3 p q a b := by rw [h3, ← h1]
      _ = v * (orient3 p q a b + orient3 p q b c + orient3 p q c a) := by ring1
  · rw [← hTot]
    calc
      orient3 p q a b = (u + v + w) * orient3 p q a b := by rw [hSum]; ring1
      _ = u * orient3 p q a b + v * orient3 p q a b + w * orient3 p q a b := by ring1
      _ = w * orient3 p q b c + w * orient3 p q c a + w * orient3 p q a b := by rw [h2, h1]
      _ = w * (orient3 p q a b + orient3 p q b c + orient3 p q c a) := by ring1

/-- Parameter determination along a segment piercing the plane of `△abc`:
`t · (oQ - oP) = -oP`. -/
theorem orient3_barycentric_param (a b c p q : Point3) (t u v w : Rational)
    (hSum : u + v + w = 1)
    (hHit : Segment3.atParam ⟨p, q⟩ t =
      Point3.add (Point3.scale u a) (Point3.add (Point3.scale v b) (Point3.scale w c))) :
    t * (orient3 a b c q - orient3 a b c p) = -orient3 a b c p := by
  have hAff : (1 - t) * orient3 a b c p + t * orient3 a b c q = 0 := by
    rw [← orient3_affine_d a b c ⟨p, q⟩ t, hHit]
    exact orient3_barycentric_zero a b c u v w hSum
  have hRearr : t * (orient3 a b c q - orient3 a b c p) + orient3 a b c p =
      (1 - t) * orient3 a b c p + t * orient3 a b c q := by ring1
  have hZero : t * (orient3 a b c q - orient3 a b c p) + orient3 a b c p = 0 := hRearr.trans hAff
  have hEq : t * (orient3 a b c q - orient3 a b c p) =
      (t * (orient3 a b c q - orient3 a b c p) + orient3 a b c p) - orient3 a b c p := by ring1
  rw [hEq, hZero]; ring1

/-- Exact rational signed piercing number of directed segment `seg` through oriented triangle
`tri`: `+1` for strict positive interior piercing (`p` below, `q` above), `-1` for strict
negative interior piercing (`p` above, `q` below), and `0` otherwise. -/
@[expose] def segmentTrianglePierceSign (seg : Segment3) (tri : Triangle3) : Int :=
  let oP := orient3 tri.a tri.b tri.c seg.start
  let oQ := orient3 tri.a tri.b tri.c seg.finish
  let oAB := orient3 seg.start seg.finish tri.a tri.b
  let oBC := orient3 seg.start seg.finish tri.b tri.c
  let oCA := orient3 seg.start seg.finish tri.c tri.a
  if oP < 0 ∧ 0 < oQ ∧ 0 < oAB ∧ 0 < oBC ∧ 0 < oCA then 1
  else if 0 < oP ∧ oQ < 0 ∧ oAB < 0 ∧ oBC < 0 ∧ oCA < 0 then -1
  else 0

/-- Exact rational `orient3`-based disjointness predicate for a segment and a triangle (decidable
over `ℚ`, handling both same-side separation and exterior-edge separation). -/
@[expose] def segmentTriangleDisjointByOrient (seg : Segment3) (tri : Triangle3) : Bool :=
  let oP := orient3 tri.a tri.b tri.c seg.start
  let oQ := orient3 tri.a tri.b tri.c seg.finish
  let oAB := orient3 seg.start seg.finish tri.a tri.b
  let oBC := orient3 seg.start seg.finish tri.b tri.c
  let oCA := orient3 seg.start seg.finish tri.c tri.a
  decide ((0 < oP ∧ 0 < oQ) ∨ (oP < 0 ∧ oQ < 0) ∨
    (oP < 0 ∧ 0 < oQ ∧ (oAB < 0 ∨ oBC < 0 ∨ oCA < 0)) ∨
    (0 < oP ∧ oQ < 0 ∧ (0 < oAB ∨ 0 < oBC ∨ 0 < oCA)))

/-- Separating-plane certificate proving strict disjointness between a 3D segment and a 3D triangle
(also covering coplanar disjoint configurations). -/
structure SegmentTrianglePlaneSep (seg : Segment3) (tri : Triangle3) where
  /-- Separating normal vector in `ℚ³`. -/ normal : Point3
  /-- Upper bound on `dot normal` along `seg`. -/ cut : Rational
  /-- Strictly positive separation margin. -/ margin : Rational
  /-- Positivity of margin. -/ marginPositive : 0 < margin
  /-- Segment start lies on or below `cut`. -/ segStartLe : Point3.dot normal seg.start ≤ cut
  /-- Segment finish lies on or below `cut`. -/ segFinishLe : Point3.dot normal seg.finish ≤ cut
  /-- Triangle vertex `a` lies at least `margin` above `cut`. -/ triAGe : cut + margin ≤ Point3.dot normal tri.a
  /-- Triangle vertex `b` lies at least `margin` above `cut`. -/ triBGe : cut + margin ≤ Point3.dot normal tri.b
  /-- Triangle vertex `c` lies at least `margin` above `cut`. -/ triCGe : cut + margin ≤ Point3.dot normal tri.c

/-- Constructive certificate proving strict disjointness between a rational segment and a rational
triangle, either by exact `orient3` signs or by an explicit separating plane. -/
inductive SegmentTriangleDisjoint (seg : Segment3) (tri : Triangle3) : Type
  /-- Certified disjoint by exact `orient3` determinant signs. -/
  | byOrient (hCheck : segmentTriangleDisjointByOrient seg tri = true) :
      SegmentTriangleDisjoint seg tri
  /-- Certified disjoint by an explicit affine separating plane. -/
  | byPlane (cert : SegmentTrianglePlaneSep seg tri) :
      SegmentTriangleDisjoint seg tri

/-- Reversing segment orientation negates `segmentTrianglePierceSign`. -/
theorem segmentTrianglePierceSign_rev (seg : Segment3) (tri : Triangle3) :
    segmentTrianglePierceSign ⟨seg.finish, seg.start⟩ tri = -segmentTrianglePierceSign seg tri := by
  unfold segmentTrianglePierceSign
  have hAB : orient3 seg.finish seg.start tri.a tri.b = -orient3 seg.start seg.finish tri.a tri.b :=
    orient3_swap_ab seg.start seg.finish tri.a tri.b
  have hBC : orient3 seg.finish seg.start tri.b tri.c = -orient3 seg.start seg.finish tri.b tri.c :=
    orient3_swap_ab seg.start seg.finish tri.b tri.c
  have hCA : orient3 seg.finish seg.start tri.c tri.a = -orient3 seg.start seg.finish tri.c tri.a :=
    orient3_swap_ab seg.start seg.finish tri.c tri.a
  rw [hAB, hBC, hCA]
  set oP := orient3 tri.a tri.b tri.c seg.start
  set oQ := orient3 tri.a tri.b tri.c seg.finish
  set oAB := orient3 seg.start seg.finish tri.a tri.b
  set oBC := orient3 seg.start seg.finish tri.b tri.c
  set oCA := orient3 seg.start seg.finish tri.c tri.a
  have hNegPos : ∀ x : Rational, x < 0 → 0 < -x := fun _ h => rat_neg_pos_of_lt_zero h
  have hPosNeg : ∀ x : Rational, 0 < x → -x < 0 := by
    intro x hx
    have h := Order.Arithmetic.add_lt_add_right_direct hx (-x)
    have hL : (0 : Rational) + -x = -x := by ring1
    have hR : x + -x = 0 := by ring1
    rw [hL, hR] at h; exact h
  have hNegPosRev : ∀ x : Rational, 0 < -x → x < 0 := by
    intro x hx
    have h := hPosNeg (-x) hx
    have hEq : -(-x) = x := by ring1
    rw [hEq] at h; exact h
  have hPosNegRev : ∀ x : Rational, -x < 0 → 0 < x := by
    intro x hx
    have h := hNegPos (-x) hx
    have hEq : -(-x) = x := by ring1
    rw [hEq] at h; exact h
  by_cases h1 : oP < 0 ∧ 0 < oQ ∧ 0 < oAB ∧ 0 < oBC ∧ 0 < oCA
  · have hNotR1 : ¬ (oQ < 0 ∧ 0 < oP ∧ 0 < -oAB ∧ 0 < -oBC ∧ 0 < -oCA) :=
      fun h => (rat_lt_trans h1.2.1 h.1).2 (Basic.le_refl (0 : Rational))
    have hR2 : 0 < oQ ∧ oP < 0 ∧ -oAB < 0 ∧ -oBC < 0 ∧ -oCA < 0 :=
      ⟨h1.2.1, h1.1, hPosNeg _ h1.2.2.1, hPosNeg _ h1.2.2.2.1, hPosNeg _ h1.2.2.2.2⟩
    rw [ite_eq_left h1, ite_eq_right hNotR1, ite_eq_left hR2]
  · rw [ite_eq_right h1]
    by_cases h2 : 0 < oP ∧ oQ < 0 ∧ oAB < 0 ∧ oBC < 0 ∧ oCA < 0
    · have hR1 : oQ < 0 ∧ 0 < oP ∧ 0 < -oAB ∧ 0 < -oBC ∧ 0 < -oCA :=
        ⟨h2.2.1, h2.1, hNegPos _ h2.2.2.1, hNegPos _ h2.2.2.2.1, hNegPos _ h2.2.2.2.2⟩
      rw [ite_eq_left h2, ite_eq_left hR1]; rfl
    · rw [ite_eq_right h2]
      have hNotR1 : ¬ (oQ < 0 ∧ 0 < oP ∧ 0 < -oAB ∧ 0 < -oBC ∧ 0 < -oCA) := fun h =>
        h2 ⟨h.2.1, h.1, hNegPosRev _ h.2.2.1, hNegPosRev _ h.2.2.2.1, hNegPosRev _ h.2.2.2.2⟩
      have hNotR2 : ¬ (0 < oQ ∧ oP < 0 ∧ -oAB < 0 ∧ -oBC < 0 ∧ -oCA < 0) := fun h =>
        h1 ⟨h.2.1, h.1, hPosNegRev _ h.2.2.1, hPosNegRev _ h.2.2.2.1, hPosNegRev _ h.2.2.2.2⟩
      rw [ite_eq_right hNotR1, ite_eq_right hNotR2]; rfl

/-- Swapping triangle vertices `b` and `c` negates `segmentTrianglePierceSign`. -/
theorem segmentTrianglePierceSign_swap_bc (seg : Segment3) (tri : Triangle3) :
    segmentTrianglePierceSign seg ⟨tri.a, tri.c, tri.b⟩ = -segmentTrianglePierceSign seg tri := by
  unfold segmentTrianglePierceSign
  have hP : orient3 tri.a tri.c tri.b seg.start = -orient3 tri.a tri.b tri.c seg.start :=
    orient3_swap_bc tri.a tri.b tri.c seg.start
  have hQ : orient3 tri.a tri.c tri.b seg.finish = -orient3 tri.a tri.b tri.c seg.finish :=
    orient3_swap_bc tri.a tri.b tri.c seg.finish
  have hAC : orient3 seg.start seg.finish tri.a tri.c = -orient3 seg.start seg.finish tri.c tri.a :=
    orient3_swap_cd seg.start seg.finish tri.c tri.a
  have hCB : orient3 seg.start seg.finish tri.c tri.b = -orient3 seg.start seg.finish tri.b tri.c :=
    orient3_swap_cd seg.start seg.finish tri.b tri.c
  have hBA : orient3 seg.start seg.finish tri.b tri.a = -orient3 seg.start seg.finish tri.a tri.b :=
    orient3_swap_cd seg.start seg.finish tri.a tri.b
  rw [hP, hQ, hAC, hCB, hBA]
  set oP := orient3 tri.a tri.b tri.c seg.start
  set oQ := orient3 tri.a tri.b tri.c seg.finish
  set oAB := orient3 seg.start seg.finish tri.a tri.b
  set oBC := orient3 seg.start seg.finish tri.b tri.c
  set oCA := orient3 seg.start seg.finish tri.c tri.a
  have hNegPos : ∀ x : Rational, x < 0 → 0 < -x := fun _ h => rat_neg_pos_of_lt_zero h
  have hPosNeg : ∀ x : Rational, 0 < x → -x < 0 := by
    intro x hx
    have h := Order.Arithmetic.add_lt_add_right_direct hx (-x)
    have hL : (0 : Rational) + -x = -x := by ring1
    have hR : x + -x = 0 := by ring1
    rw [hL, hR] at h; exact h
  have hNegPosRev : ∀ x : Rational, 0 < -x → x < 0 := by
    intro x hx
    have h := hPosNeg (-x) hx
    have hEq : -(-x) = x := by ring1
    rw [hEq] at h; exact h
  have hPosNegRev : ∀ x : Rational, -x < 0 → 0 < x := by
    intro x hx
    have h := hNegPos (-x) hx
    have hEq : -(-x) = x := by ring1
    rw [hEq] at h; exact h
  by_cases h1 : oP < 0 ∧ 0 < oQ ∧ 0 < oAB ∧ 0 < oBC ∧ 0 < oCA
  · have hNotR1 : ¬ (-oP < 0 ∧ 0 < -oQ ∧ 0 < -oCA ∧ 0 < -oBC ∧ 0 < -oAB) :=
      fun h => (rat_lt_trans (hNegPos _ h1.1) h.1).2 (Basic.le_refl (0 : Rational))
    have hR2 : 0 < -oP ∧ -oQ < 0 ∧ -oCA < 0 ∧ -oBC < 0 ∧ -oAB < 0 :=
      ⟨hNegPos _ h1.1, hPosNeg _ h1.2.1, hPosNeg _ h1.2.2.2.2,
       hPosNeg _ h1.2.2.2.1, hPosNeg _ h1.2.2.1⟩
    rw [ite_eq_left h1, ite_eq_right hNotR1, ite_eq_left hR2]
  · rw [ite_eq_right h1]
    by_cases h2 : 0 < oP ∧ oQ < 0 ∧ oAB < 0 ∧ oBC < 0 ∧ oCA < 0
    · have hR1 : -oP < 0 ∧ 0 < -oQ ∧ 0 < -oCA ∧ 0 < -oBC ∧ 0 < -oAB :=
        ⟨hPosNeg _ h2.1, hNegPos _ h2.2.1, hNegPos _ h2.2.2.2.2,
         hNegPos _ h2.2.2.2.1, hNegPos _ h2.2.2.1⟩
      rw [ite_eq_left h2, ite_eq_left hR1]; rfl
    · rw [ite_eq_right h2]
      have hNotR1 : ¬ (-oP < 0 ∧ 0 < -oQ ∧ 0 < -oCA ∧ 0 < -oBC ∧ 0 < -oAB) := fun h =>
        h2 ⟨hPosNegRev _ h.1, hNegPosRev _ h.2.1, hNegPosRev _ h.2.2.2.2,
            hNegPosRev _ h.2.2.2.1, hNegPosRev _ h.2.2.1⟩
      have hNotR2 : ¬ (0 < -oP ∧ -oQ < 0 ∧ -oCA < 0 ∧ -oBC < 0 ∧ -oAB < 0) := fun h =>
        h1 ⟨hNegPosRev _ h.1, hPosNegRev _ h.2.1, hPosNegRev _ h.2.2.2.2,
            hPosNegRev _ h.2.2.2.1, hPosNegRev _ h.2.2.1⟩
      rw [ite_eq_right hNotR1, ite_eq_right hNotR2]; rfl

/-- Binet–Cauchy identity for 3D rational cross products:
`(u × v) · (a × b) = (u · a)(v · b) - (u · b)(v · a)`. -/
theorem dot_cross_cross (u v a b : Point3) :
    Point3.dot (cross u v) (cross a b) =
      Point3.dot u a * Point3.dot v b - Point3.dot u b * Point3.dot v a := by
  unfold Point3.dot cross; ring1

/-- Cyclic permutation of triangle vertices preserves `segmentTrianglePierceSign`. -/
theorem segmentTrianglePierceSign_cyc (seg : Segment3) (a b c : Point3) :
    segmentTrianglePierceSign seg ⟨a, b, c⟩ = segmentTrianglePierceSign seg ⟨c, a, b⟩ := by
  unfold segmentTrianglePierceSign
  have h1 : orient3 a b c seg.start = orient3 c a b seg.start := by
    unfold orient3 Point3.dot Point3.sub cross; ring1
  have h2 : orient3 a b c seg.finish = orient3 c a b seg.finish := by
    unfold orient3 Point3.dot Point3.sub cross; ring1
  dsimp only; rw [h1, h2]
  by_cases ha : orient3 c a b seg.start < 0 ∧ 0 < orient3 c a b seg.finish ∧
      0 < orient3 seg.start seg.finish a b ∧ 0 < orient3 seg.start seg.finish b c ∧
      0 < orient3 seg.start seg.finish c a
  · have ha' : orient3 c a b seg.start < 0 ∧ 0 < orient3 c a b seg.finish ∧
        0 < orient3 seg.start seg.finish c a ∧ 0 < orient3 seg.start seg.finish a b ∧
        0 < orient3 seg.start seg.finish b c :=
      ⟨ha.1, ha.2.1, ha.2.2.2.2, ha.2.2.1, ha.2.2.2.1⟩
    rw [ite_eq_left ha, ite_eq_left ha']
  · have ha' : ¬ (orient3 c a b seg.start < 0 ∧ 0 < orient3 c a b seg.finish ∧
        0 < orient3 seg.start seg.finish c a ∧ 0 < orient3 seg.start seg.finish a b ∧
        0 < orient3 seg.start seg.finish b c) :=
      fun h => ha ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2, h.2.2.1⟩
    rw [ite_eq_right ha, ite_eq_right ha']
    by_cases hb : 0 < orient3 c a b seg.start ∧ orient3 c a b seg.finish < 0 ∧
        orient3 seg.start seg.finish a b < 0 ∧ orient3 seg.start seg.finish b c < 0 ∧
        orient3 seg.start seg.finish c a < 0
    · have hb' : 0 < orient3 c a b seg.start ∧ orient3 c a b seg.finish < 0 ∧
          orient3 seg.start seg.finish c a < 0 ∧ orient3 seg.start seg.finish a b < 0 ∧
          orient3 seg.start seg.finish b c < 0 :=
        ⟨hb.1, hb.2.1, hb.2.2.2.2, hb.2.2.1, hb.2.2.2.1⟩
      rw [ite_eq_left hb, ite_eq_left hb']
    · have hb' : ¬ (0 < orient3 c a b seg.start ∧ orient3 c a b seg.finish < 0 ∧
          orient3 seg.start seg.finish c a < 0 ∧ orient3 seg.start seg.finish a b < 0 ∧
          orient3 seg.start seg.finish b c < 0) :=
        fun h => hb ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2, h.2.2.1⟩
      rw [ite_eq_right hb, ite_eq_right hb']

/-- Reversing the segment leaves `segmentTriangleDisjointByOrient` unchanged. -/
theorem segmentTriangleDisjointByOrient_rev (seg : Segment3) (tri : Triangle3) :
    segmentTriangleDisjointByOrient ⟨seg.finish, seg.start⟩ tri =
      segmentTriangleDisjointByOrient seg tri := by
  unfold segmentTriangleDisjointByOrient
  have hAB : orient3 seg.finish seg.start tri.a tri.b = -orient3 seg.start seg.finish tri.a tri.b :=
    orient3_swap_ab seg.start seg.finish tri.a tri.b
  have hBC : orient3 seg.finish seg.start tri.b tri.c = -orient3 seg.start seg.finish tri.b tri.c :=
    orient3_swap_ab seg.start seg.finish tri.b tri.c
  have hCA : orient3 seg.finish seg.start tri.c tri.a = -orient3 seg.start seg.finish tri.c tri.a :=
    orient3_swap_ab seg.start seg.finish tri.c tri.a
  rw [hAB, hBC, hCA]
  set oP := orient3 tri.a tri.b tri.c seg.start
  set oQ := orient3 tri.a tri.b tri.c seg.finish
  set oAB := orient3 seg.start seg.finish tri.a tri.b
  set oBC := orient3 seg.start seg.finish tri.b tri.c
  set oCA := orient3 seg.start seg.finish tri.c tri.a
  have hNegPos : ∀ x : Rational, x < 0 → 0 < -x := fun _ h => rat_neg_pos_of_lt_zero h
  have hPosNeg : ∀ x : Rational, 0 < x → -x < 0 := by
    intro x hx
    have h := Order.Arithmetic.add_lt_add_right_direct hx (-x)
    have hL : (0 : Rational) + -x = -x := by ring1
    have hR : x + -x = 0 := by ring1
    rw [hL, hR] at h; exact h
  have hNegPosRev : ∀ x : Rational, 0 < -x → x < 0 := by
    intro x hx
    have h := hPosNeg (-x) hx
    have hEq : -(-x) = x := by ring1
    rw [hEq] at h; exact h
  have hPosNegRev : ∀ x : Rational, -x < 0 → 0 < x := by
    intro x hx
    have h := hNegPos (-x) hx
    have hEq : -(-x) = x := by ring1
    rw [hEq] at h; exact h
  have hIff :
      ((0 < oQ ∧ 0 < oP) ∨ (oQ < 0 ∧ oP < 0) ∨
        (oQ < 0 ∧ 0 < oP ∧ (-oAB < 0 ∨ -oBC < 0 ∨ -oCA < 0)) ∨
        (0 < oQ ∧ oP < 0 ∧ (0 < -oAB ∨ 0 < -oBC ∨ 0 < -oCA))) ↔
      ((0 < oP ∧ 0 < oQ) ∨ (oP < 0 ∧ oQ < 0) ∨
        (oP < 0 ∧ 0 < oQ ∧ (oAB < 0 ∨ oBC < 0 ∨ oCA < 0)) ∨
        (0 < oP ∧ oQ < 0 ∧ (0 < oAB ∨ 0 < oBC ∨ 0 < oCA))) := by
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · exact Or.inl ⟨h2, h1⟩
      · exact Or.inr (Or.inl ⟨h2, h1⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨h2, h1, h3.imp (hPosNegRev _) (Or.imp (hPosNegRev _) (hPosNegRev _))⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨h2, h1, h3.imp (hNegPosRev _) (Or.imp (hNegPosRev _) (hNegPosRev _))⟩))
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · exact Or.inl ⟨h2, h1⟩
      · exact Or.inr (Or.inl ⟨h2, h1⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨h2, h1, h3.imp (hNegPos _) (Or.imp (hNegPos _) (hNegPos _))⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨h2, h1, h3.imp (hPosNeg _) (Or.imp (hPosNeg _) (hPosNeg _))⟩))
  cases hL : decide ((0 < oQ ∧ 0 < oP) ∨ (oQ < 0 ∧ oP < 0) ∨
      (oQ < 0 ∧ 0 < oP ∧ (-oAB < 0 ∨ -oBC < 0 ∨ -oCA < 0)) ∨
      (0 < oQ ∧ oP < 0 ∧ (0 < -oAB ∨ 0 < -oBC ∨ 0 < -oCA))) with
  | true => exact (decide_eq_true (hIff.mp (of_decide_eq_true hL))).symm
  | false =>
      exact (decide_eq_false (fun hR => of_decide_eq_false hL (hIff.mpr hR))).symm

/-- Cyclic permutation of triangle vertices preserves `segmentTriangleDisjointByOrient`. -/
theorem segmentTriangleDisjointByOrient_cyclic (seg : Segment3) (tri : Triangle3) :
    segmentTriangleDisjointByOrient seg ⟨tri.b, tri.c, tri.a⟩ =
      segmentTriangleDisjointByOrient seg tri := by
  unfold segmentTriangleDisjointByOrient
  rw [orient3_cyclic_abc tri.a tri.b tri.c seg.start,
      orient3_cyclic_abc tri.a tri.b tri.c seg.finish]
  set oP := orient3 tri.a tri.b tri.c seg.start
  set oQ := orient3 tri.a tri.b tri.c seg.finish
  set oAB := orient3 seg.start seg.finish tri.a tri.b
  set oBC := orient3 seg.start seg.finish tri.b tri.c
  set oCA := orient3 seg.start seg.finish tri.c tri.a
  have hIff :
      ((0 < oP ∧ 0 < oQ) ∨ (oP < 0 ∧ oQ < 0) ∨
        (oP < 0 ∧ 0 < oQ ∧ (oBC < 0 ∨ oCA < 0 ∨ oAB < 0)) ∨
        (0 < oP ∧ oQ < 0 ∧ (0 < oBC ∨ 0 < oCA ∨ 0 < oAB))) ↔
      ((0 < oP ∧ 0 < oQ) ∨ (oP < 0 ∧ oQ < 0) ∨
        (oP < 0 ∧ 0 < oQ ∧ (oAB < 0 ∨ oBC < 0 ∨ oCA < 0)) ∨
        (0 < oP ∧ oQ < 0 ∧ (0 < oAB ∨ 0 < oBC ∨ 0 < oCA))) := by
    constructor
    · rintro (h | h | ⟨h1, h2, h3 | h3 | h3⟩ | ⟨h1, h2, h3 | h3 | h3⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, Or.inr (Or.inl h3)⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, Or.inr (Or.inr h3)⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, Or.inl h3⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨h1, h2, Or.inr (Or.inl h3)⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨h1, h2, Or.inr (Or.inr h3)⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨h1, h2, Or.inl h3⟩))
    · rintro (h | h | ⟨h1, h2, h3 | h3 | h3⟩ | ⟨h1, h2, h3 | h3 | h3⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, Or.inr (Or.inr h3)⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, Or.inl h3⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, Or.inr (Or.inl h3)⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨h1, h2, Or.inr (Or.inr h3)⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨h1, h2, Or.inl h3⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨h1, h2, Or.inr (Or.inl h3)⟩))
  cases hL : decide ((0 < oP ∧ 0 < oQ) ∨ (oP < 0 ∧ oQ < 0) ∨
      (oP < 0 ∧ 0 < oQ ∧ (oBC < 0 ∨ oCA < 0 ∨ oAB < 0)) ∨
      (0 < oP ∧ oQ < 0 ∧ (0 < oBC ∨ 0 < oCA ∨ 0 < oAB))) with
  | true => exact (decide_eq_true (hIff.mp (of_decide_eq_true hL))).symm
  | false =>
      exact (decide_eq_false (fun hR => of_decide_eq_false hL (hIff.mpr hR))).symm

/-- Swapping triangle vertices `b` and `c` preserves `segmentTriangleDisjointByOrient`. -/
theorem segmentTriangleDisjointByOrient_swap_bc (seg : Segment3) (tri : Triangle3) :
    segmentTriangleDisjointByOrient seg ⟨tri.a, tri.c, tri.b⟩ =
      segmentTriangleDisjointByOrient seg tri := by
  unfold segmentTriangleDisjointByOrient
  rw [orient3_swap_bc tri.a tri.b tri.c seg.start,
      orient3_swap_bc tri.a tri.b tri.c seg.finish,
      orient3_swap_cd seg.start seg.finish tri.c tri.a,
      orient3_swap_cd seg.start seg.finish tri.b tri.c,
      orient3_swap_cd seg.start seg.finish tri.a tri.b]
  set oP := orient3 tri.a tri.b tri.c seg.start
  set oQ := orient3 tri.a tri.b tri.c seg.finish
  set oAB := orient3 seg.start seg.finish tri.a tri.b
  set oBC := orient3 seg.start seg.finish tri.b tri.c
  set oCA := orient3 seg.start seg.finish tri.c tri.a
  have hNegPos : ∀ x : Rational, x < 0 → 0 < -x := fun _ h => rat_neg_pos_of_lt_zero h
  have hPosNeg : ∀ x : Rational, 0 < x → -x < 0 := by
    intro x hx
    have h := Order.Arithmetic.add_lt_add_right_direct hx (-x)
    have hL : (0 : Rational) + -x = -x := by ring1
    have hR : x + -x = 0 := by ring1
    rw [hL, hR] at h; exact h
  have hNegPosRev : ∀ x : Rational, 0 < -x → x < 0 := by
    intro x hx
    have h := hPosNeg (-x) hx
    have hEq : -(-x) = x := by ring1
    rw [hEq] at h; exact h
  have hPosNegRev : ∀ x : Rational, -x < 0 → 0 < x := by
    intro x hx
    have h := hNegPos (-x) hx
    have hEq : -(-x) = x := by ring1
    rw [hEq] at h; exact h
  have hIff :
      ((0 < -oP ∧ 0 < -oQ) ∨ (-oP < 0 ∧ -oQ < 0) ∨
        (-oP < 0 ∧ 0 < -oQ ∧ (-oCA < 0 ∨ -oBC < 0 ∨ -oAB < 0)) ∨
        (0 < -oP ∧ -oQ < 0 ∧ (0 < -oCA ∨ 0 < -oBC ∨ 0 < -oAB))) ↔
      ((0 < oP ∧ 0 < oQ) ∨ (oP < 0 ∧ oQ < 0) ∨
        (oP < 0 ∧ 0 < oQ ∧ (oAB < 0 ∨ oBC < 0 ∨ oCA < 0)) ∨
        (0 < oP ∧ oQ < 0 ∧ (0 < oAB ∨ 0 < oBC ∨ 0 < oCA))) := by
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3 | h3 | h3⟩ | ⟨h1, h2, h3 | h3 | h3⟩)
      · exact Or.inr (Or.inl ⟨hNegPosRev _ h1, hNegPosRev _ h2⟩)
      · exact Or.inl ⟨hPosNegRev _ h1, hPosNegRev _ h2⟩
      · exact Or.inr (Or.inr (Or.inr ⟨hPosNegRev _ h1, hNegPosRev _ h2, Or.inr (Or.inr (hPosNegRev _ h3))⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨hPosNegRev _ h1, hNegPosRev _ h2, Or.inr (Or.inl (hPosNegRev _ h3))⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨hPosNegRev _ h1, hNegPosRev _ h2, Or.inl (hPosNegRev _ h3)⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨hNegPosRev _ h1, hPosNegRev _ h2, Or.inr (Or.inr (hNegPosRev _ h3))⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨hNegPosRev _ h1, hPosNegRev _ h2, Or.inr (Or.inl (hNegPosRev _ h3))⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨hNegPosRev _ h1, hPosNegRev _ h2, Or.inl (hNegPosRev _ h3)⟩))
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3 | h3 | h3⟩ | ⟨h1, h2, h3 | h3 | h3⟩)
      · exact Or.inr (Or.inl ⟨hPosNeg _ h1, hPosNeg _ h2⟩)
      · exact Or.inl ⟨hNegPos _ h1, hNegPos _ h2⟩
      · exact Or.inr (Or.inr (Or.inr ⟨hNegPos _ h1, hPosNeg _ h2, Or.inr (Or.inr (hNegPos _ h3))⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨hNegPos _ h1, hPosNeg _ h2, Or.inr (Or.inl (hNegPos _ h3))⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨hNegPos _ h1, hPosNeg _ h2, Or.inl (hNegPos _ h3)⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨hPosNeg _ h1, hNegPos _ h2, Or.inr (Or.inr (hPosNeg _ h3))⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨hPosNeg _ h1, hNegPos _ h2, Or.inr (Or.inl (hPosNeg _ h3))⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨hPosNeg _ h1, hNegPos _ h2, Or.inl (hPosNeg _ h3)⟩))
  cases hL : decide ((0 < -oP ∧ 0 < -oQ) ∨ (-oP < 0 ∧ -oQ < 0) ∨
      (-oP < 0 ∧ 0 < -oQ ∧ (-oCA < 0 ∨ -oBC < 0 ∨ -oAB < 0)) ∨
      (0 < -oP ∧ -oQ < 0 ∧ (0 < -oCA ∨ 0 < -oBC ∨ 0 < -oAB))) with
  | true => exact (decide_eq_true (hIff.mp (of_decide_eq_true hL))).symm
  | false =>
      exact (decide_eq_false (fun hR => of_decide_eq_false hL (hIff.mpr hR))).symm

/-- Rotation invariance of `segmentTrianglePierceSign`. -/
theorem segmentTrianglePierceSign_rotation (R : Basic.Rotation Rational) (seg : Segment3) (tri : Triangle3) :
    segmentTrianglePierceSign (applyRotationSegment R seg) (tri.applyRotation R) =
      segmentTrianglePierceSign seg tri := by
  unfold segmentTrianglePierceSign applyRotationSegment Triangle3.applyRotation
  rw [applyRotation_orient3, applyRotation_orient3, applyRotation_orient3,
      applyRotation_orient3, applyRotation_orient3]

/-- Rotation invariance of `segmentTriangleDisjointByOrient`. -/
theorem segmentTriangleDisjointByOrient_rotation (R : Basic.Rotation Rational) (seg : Segment3) (tri : Triangle3) :
    segmentTriangleDisjointByOrient (applyRotationSegment R seg) (tri.applyRotation R) =
      segmentTriangleDisjointByOrient seg tri := by
  unfold segmentTriangleDisjointByOrient applyRotationSegment Triangle3.applyRotation
  rw [applyRotation_orient3, applyRotation_orient3, applyRotation_orient3,
      applyRotation_orient3, applyRotation_orient3]

/-- Rotate a `SegmentTriangleDisjoint` certificate by any `R ∈ SO(3, ℚ)`. -/
def SegmentTriangleDisjoint.applyRotation (R : Basic.Rotation Rational) {seg : Segment3} {tri : Triangle3}
    (cert : SegmentTriangleDisjoint seg tri) :
    SegmentTriangleDisjoint (applyRotationSegment R seg) (tri.applyRotation R) :=
  match cert with
  | .byOrient h => .byOrient (by rw [segmentTriangleDisjointByOrient_rotation]; exact h)
  | .byPlane p => .byPlane
      { normal := RationalGeometry.applyRotation R p.normal
        cut := p.cut
        margin := p.margin
        marginPositive := p.marginPositive
        segStartLe := by
          change Point3.dot (RationalGeometry.applyRotation R p.normal)
            (RationalGeometry.applyRotation R seg.start) ≤ p.cut
          rw [applyRotation_dot]; exact p.segStartLe
        segFinishLe := by
          change Point3.dot (RationalGeometry.applyRotation R p.normal)
            (RationalGeometry.applyRotation R seg.finish) ≤ p.cut
          rw [applyRotation_dot]; exact p.segFinishLe
        triAGe := by
          change p.cut + p.margin ≤ Point3.dot (RationalGeometry.applyRotation R p.normal)
            (RationalGeometry.applyRotation R tri.a)
          rw [applyRotation_dot]; exact p.triAGe
        triBGe := by
          change p.cut + p.margin ≤ Point3.dot (RationalGeometry.applyRotation R p.normal)
            (RationalGeometry.applyRotation R tri.b)
          rw [applyRotation_dot]; exact p.triBGe
        triCGe := by
          change p.cut + p.margin ≤ Point3.dot (RationalGeometry.applyRotation R p.normal)
            (RationalGeometry.applyRotation R tri.c)
          rw [applyRotation_dot]; exact p.triCGe }

private theorem cramer_coord_hit {oP oQ oAB oBC oCA pA pB pC pS pF : Rational}
    (hDenNe : oQ - oP ≠ 0)
    (hC : oBC * pA + oCA * pB + oAB * pC = oQ * pS - oP * pF) :
    pS + ((-oP) / (oQ - oP)) * (pF - pS) =
      (oBC / (oQ - oP)) * pA + ((oCA / (oQ - oP)) * pB + (oAB / (oQ - oP)) * pC) := by
  set d := oQ - oP
  apply mul_right_cancel_of_ne hDenNe
  have hL : (pS + (-oP) / d * (pF - pS)) * d = pS * d + ((-oP) / d * d) * (pF - pS) := by ring1
  have hR : (oBC / d * pA + (oCA / d * pB + oAB / d * pC)) * d =
      (oBC / d * d) * pA + (oCA / d * d) * pB + (oAB / d * d) * pC := by ring1
  rw [hL, hR, div_mul_cancel_of_ne _ _ hDenNe, div_mul_cancel_of_ne _ _ hDenNe,
      div_mul_cancel_of_ne _ _ hDenNe, div_mul_cancel_of_ne _ _ hDenNe, hC]
  dsimp only [d]; ring1

/-- **Strict soundness & uniqueness of exact rational piercing**: whenever
`segmentTrianglePierceSign seg tri ≠ 0`, there exist UNIQUE exact rational parameters
`t ∈ (0, 1)` and strictly positive barycentric coordinates `u, v, w ∈ (0, 1)` with `u + v + w = 1`
witnessing the unique strict interior intersection point `seg.atParam t ∈ int(△tri)`. -/
theorem segmentTrianglePierceSign_sound_strict {seg : Segment3} {tri : Triangle3}
    (hHit : segmentTrianglePierceSign seg tri ≠ 0) :
    ∃ t u v w : Rational,
      0 < t ∧ t < 1 ∧ 0 < u ∧ 0 < v ∧ 0 < w ∧ u + v + w = 1 ∧
      seg.atParam t = Point3.add (Point3.scale u tri.a)
        (Point3.add (Point3.scale v tri.b) (Point3.scale w tri.c)) ∧
      (∀ t' u' v' w' : Rational, u' + v' + w' = 1 →
        seg.atParam t' = Point3.add (Point3.scale u' tri.a)
          (Point3.add (Point3.scale v' tri.b) (Point3.scale w' tri.c)) →
        t' = t ∧ u' = u ∧ v' = v ∧ w' = w) := by
  set oP := orient3 tri.a tri.b tri.c seg.start
  set oQ := orient3 tri.a tri.b tri.c seg.finish
  set oAB := orient3 seg.start seg.finish tri.a tri.b
  set oBC := orient3 seg.start seg.finish tri.b tri.c
  set oCA := orient3 seg.start seg.finish tri.c tri.a
  set denom := oQ - oP
  have hSum : oAB + oBC + oCA = denom := orient3_triangle_sum tri.a tri.b tri.c seg.start seg.finish
  have hCases : (oP < 0 ∧ 0 < oQ ∧ 0 < oAB ∧ 0 < oBC ∧ 0 < oCA) ∨
      (0 < oP ∧ oQ < 0 ∧ oAB < 0 ∧ oBC < 0 ∧ oCA < 0) := by
    unfold segmentTrianglePierceSign at hHit
    by_cases h1 : oP < 0 ∧ 0 < oQ ∧ 0 < oAB ∧ 0 < oBC ∧ 0 < oCA
    · exact Or.inl h1
    · rw [ite_eq_right h1] at hHit
      by_cases h2 : 0 < oP ∧ oQ < 0 ∧ oAB < 0 ∧ oBC < 0 ∧ oCA < 0
      · exact Or.inr h2
      · rw [ite_eq_right h2] at hHit
        exact False.elim (hHit rfl)
  have hDenNe : denom ≠ 0 := by
    rcases hCases with ⟨hoP, hoQ, _, _, _⟩ | ⟨hoP, hoQ, _, _, _⟩
    · have hPos : 0 < denom := rat_sub_pos_of_lt (rat_lt_trans hoP hoQ)
      intro hZ; rw [hZ] at hPos; exact hPos.2 (Basic.le_refl (0 : Rational))
    · have hNeg : denom < 0 := by
        have hPos : 0 < oP - oQ := rat_sub_pos_of_lt (rat_lt_trans hoQ hoP)
        have h1 := Order.Arithmetic.add_lt_add_right_direct hPos (oQ - oP)
        have hL : 0 + (oQ - oP) = denom := by ring1
        have hR : (oP - oQ) + (oQ - oP) = 0 := by ring1
        rw [hL, hR] at h1; exact h1
      intro hZ; rw [hZ] at hNeg; exact hNeg.2 (Basic.le_refl (0 : Rational))
  let t : Rational := (-oP) / denom
  let u : Rational := oBC / denom
  let v : Rational := oCA / denom
  let w : Rational := oAB / denom
  have htBounds : 0 < t ∧ t < 1 ∧ 0 < u ∧ 0 < v ∧ 0 < w := by
    rcases hCases with ⟨hoP, hoQ, hAB, hBC, hCA⟩ | ⟨hoP, hoQ, hAB, hBC, hCA⟩
    · have hDenPos : 0 < denom := rat_sub_pos_of_lt (rat_lt_trans hoP hoQ)
      have hNegP : 0 < -oP := rat_neg_pos_of_lt_zero hoP
      have ht0 : 0 < t := rat_div_pos_of_pos hNegP hDenPos
      have h1mt : 1 - t = oQ / denom := by
        apply mul_right_cancel_of_ne hDenNe
        have hDist : (1 - (-oP) / denom) * denom = denom - (-oP) / denom * denom := by ring1
        change (1 - (-oP) / denom) * denom = oQ / denom * denom
        rw [hDist, div_mul_cancel_of_ne _ _ hDenNe, div_mul_cancel_of_ne _ _ hDenNe]
        dsimp only [denom]; ring1
      have ht1 : t < 1 := rat_lt_of_sub_pos (h1mt ▸ rat_div_pos_of_pos hoQ hDenPos)
      exact ⟨ht0, ht1, rat_div_pos_of_pos hBC hDenPos,
        rat_div_pos_of_pos hCA hDenPos, rat_div_pos_of_pos hAB hDenPos⟩
    · have hNegDen : 0 < -denom := by
        have hPos : 0 < oP - oQ := rat_sub_pos_of_lt (rat_lt_trans hoQ hoP)
        have hEq : oP - oQ = -denom := by dsimp only [denom]; ring1
        rw [← hEq]; exact hPos
      have hDivNeg : ∀ x : Rational, x / denom = (-x) / (-denom) := by
        intro x
        have hNegDenNe : -denom ≠ 0 := fun h => hNegDen.2 (h ▸ Basic.le_refl (0 : Rational))
        apply mul_right_cancel_of_ne hNegDenNe
        rw [div_mul_cancel_of_ne _ _ hNegDenNe]
        have h1 : x / denom * (-denom) = -(x / denom * denom) := by ring1
        rw [h1, div_mul_cancel_of_ne _ _ hDenNe]
      have htEq : t = oP / (-denom) := by
        change (-oP) / denom = oP / (-denom)
        rw [hDivNeg (-oP)]
        have h1 : -(-oP) = oP := by ring1
        rw [h1]
      have ht0 : 0 < t := htEq ▸ rat_div_pos_of_pos hoP hNegDen
      have h1mt : 1 - t = (-oQ) / (-denom) := by
        have hNegDenNe : -denom ≠ 0 := fun h => hNegDen.2 (h ▸ Basic.le_refl (0 : Rational))
        apply mul_right_cancel_of_ne hNegDenNe
        rw [htEq]
        have hDist : (1 - oP / (-denom)) * (-denom) = (-denom) - oP / (-denom) * (-denom) := by ring1
        rw [hDist, div_mul_cancel_of_ne _ _ hNegDenNe, div_mul_cancel_of_ne _ _ hNegDenNe]
        dsimp only [denom]; ring1
      have ht1 : t < 1 := rat_lt_of_sub_pos (h1mt ▸ rat_div_pos_of_pos (rat_neg_pos_of_lt_zero hoQ) hNegDen)
      have huPos : 0 < u := by
        change 0 < oBC / denom; rw [hDivNeg oBC]
        exact rat_div_pos_of_pos (rat_neg_pos_of_lt_zero hBC) hNegDen
      have hvPos : 0 < v := by
        change 0 < oCA / denom; rw [hDivNeg oCA]
        exact rat_div_pos_of_pos (rat_neg_pos_of_lt_zero hCA) hNegDen
      have hwPos : 0 < w := by
        change 0 < oAB / denom; rw [hDivNeg oAB]
        exact rat_div_pos_of_pos (rat_neg_pos_of_lt_zero hAB) hNegDen
      exact ⟨ht0, ht1, huPos, hvPos, hwPos⟩
  refine ⟨t, u, v, w, htBounds.1, htBounds.2.1, htBounds.2.2.1, htBounds.2.2.2.1,
    htBounds.2.2.2.2, ?_, ?_, ?_⟩
  · apply mul_right_cancel_of_ne hDenNe
    have hDist : (u + v + w) * denom = u * denom + v * denom + w * denom := by ring1
    rw [hDist]
    dsimp only [u, v, w]
    rw [div_mul_cancel_of_ne _ _ hDenNe, div_mul_cancel_of_ne _ _ hDenNe,
        div_mul_cancel_of_ne _ _ hDenNe]
    have hRearr : oBC + oCA + oAB = oAB + oBC + oCA := by ring1
    rw [hRearr, hSum]; ring1
  · apply Point3.ext
    · exact cramer_coord_hit hDenNe (orient3_cramer_x tri.a tri.b tri.c seg.start seg.finish)
    · exact cramer_coord_hit hDenNe (orient3_cramer_y tri.a tri.b tri.c seg.start seg.finish)
    · exact cramer_coord_hit hDenNe (orient3_cramer_z tri.a tri.b tri.c seg.start seg.finish)
  · intro t' u' v' w' hSum' hHit'
    have hBar := orient3_barycentric_eq tri.a tri.b tri.c seg.start seg.finish t' u' v' w' hSum' hHit'
    have hPar := orient3_barycentric_param tri.a tri.b tri.c seg.start seg.finish t' u' v' w' hSum' hHit'
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply mul_right_cancel_of_ne hDenNe
      dsimp only [t]; rw [div_mul_cancel_of_ne _ _ hDenNe]; exact hPar
    · apply mul_right_cancel_of_ne hDenNe
      dsimp only [u]; rw [div_mul_cancel_of_ne _ _ hDenNe]; exact hBar.1.symm
    · apply mul_right_cancel_of_ne hDenNe
      dsimp only [v]; rw [div_mul_cancel_of_ne _ _ hDenNe]; exact hBar.2.1.symm
    · apply mul_right_cancel_of_ne hDenNe
      dsimp only [w]; rw [div_mul_cancel_of_ne _ _ hDenNe]; exact hBar.2.2.symm

/-- **Soundness of exact rational piercing**: whenever `segmentTrianglePierceSign seg tri ≠ 0`,
there exist exact rational parameters `t ∈ (0, 1)` and barycentric coordinates `u, v, w ∈ (0, 1)`
with `u + v + w = 1` witnessing the unique interior intersection point `seg.atParam t ∈ △tri`. -/
theorem segmentTrianglePierceSign_sound {seg : Segment3} {tri : Triangle3}
    (hHit : segmentTrianglePierceSign seg tri ≠ 0) :
    ∃ t : Rational, 0 < t ∧ t < 1 ∧ tri.ContainsPoint (seg.atParam t) := by
  rcases segmentTrianglePierceSign_sound_strict hHit with ⟨t, u, v, w, ht0, ht1, hu, hv, hw, hSum, hPt, _⟩
  exact ⟨t, ht0, ht1, u, v, w, hu.1, hv.1, hw.1, hSum, hPt⟩

/-- **Soundness and completeness of exact rational piercing**: `segmentTrianglePierceSign seg tri ≠ 0`
iff `seg` crosses the plane of `tri` transversely (`oP ≠ oQ`) at a strict interior point of both
`seg` (`0 < t < 1`) and `△tri` (`0 < u, v, w`, `u + v + w = 1`). -/
theorem segmentTrianglePierceSign_ne_zero_iff (seg : Segment3) (tri : Triangle3) :
    segmentTrianglePierceSign seg tri ≠ 0 ↔
      orient3 tri.a tri.b tri.c seg.start ≠ orient3 tri.a tri.b tri.c seg.finish ∧
      ∃ t u v w : Rational,
        0 < t ∧ t < 1 ∧ 0 < u ∧ 0 < v ∧ 0 < w ∧ u + v + w = 1 ∧
        seg.atParam t = Point3.add (Point3.scale u tri.a)
          (Point3.add (Point3.scale v tri.b) (Point3.scale w tri.c)) := by
  constructor
  · intro hHit
    rcases segmentTrianglePierceSign_sound_strict hHit with ⟨t, u, v, w, ht0, ht1, hu, hv, hw, hSum, hPt, _⟩
    have hNe : orient3 tri.a tri.b tri.c seg.start ≠ orient3 tri.a tri.b tri.c seg.finish := by
      intro hEq
      unfold segmentTrianglePierceSign at hHit
      rw [hEq] at hHit
      set o := orient3 tri.a tri.b tri.c seg.finish
      have hNot1 : ¬ (o < 0 ∧ 0 < o ∧
          0 < orient3 seg.start seg.finish tri.a tri.b ∧
          0 < orient3 seg.start seg.finish tri.b tri.c ∧
          0 < orient3 seg.start seg.finish tri.c tri.a) :=
        fun h => (rat_lt_trans h.2.1 h.1).2 (Basic.le_refl (0 : Rational))
      have hNot2 : ¬ (0 < o ∧ o < 0 ∧
          orient3 seg.start seg.finish tri.a tri.b < 0 ∧
          orient3 seg.start seg.finish tri.b tri.c < 0 ∧
          orient3 seg.start seg.finish tri.c tri.a < 0) :=
        fun h => (rat_lt_trans h.1 h.2.1).2 (Basic.le_refl (0 : Rational))
      rw [ite_eq_right hNot1, ite_eq_right hNot2] at hHit
      exact hHit rfl
    exact ⟨hNe, t, u, v, w, ht0, ht1, hu, hv, hw, hSum, hPt⟩
  · rintro ⟨hNe, t, u, v, w, ht0, ht1, hu, hv, hw, hSum, hPt⟩
    set oP := orient3 tri.a tri.b tri.c seg.start
    set oQ := orient3 tri.a tri.b tri.c seg.finish
    set oAB := orient3 seg.start seg.finish tri.a tri.b
    set oBC := orient3 seg.start seg.finish tri.b tri.c
    set oCA := orient3 seg.start seg.finish tri.c tri.a
    have hBar := orient3_barycentric_eq tri.a tri.b tri.c seg.start seg.finish t u v w hSum hPt
    have hPar := orient3_barycentric_param tri.a tri.b tri.c seg.start seg.finish t u v w hSum hPt
    have h1mt : 0 < 1 - t := rat_sub_pos_of_lt ht1
    have hMulPos : ∀ a b : Rational, 0 < a → 0 < b → 0 < a * b := by
      intro a b ha hb
      have hLe := Order.Arithmetic.mul_le_mul_of_nonneg_left_direct hb.1 ha.1
      have hz : a * 0 = 0 := by ring1
      rw [hz] at hLe
      have haNe : a ≠ 0 := fun h => ha.2 (h ▸ Basic.le_refl (0 : Rational))
      have hbNe : b ≠ 0 := fun h => hb.2 (h ▸ Basic.le_refl (0 : Rational))
      exact ⟨hLe, fun hGe => mul_ne_zero_direct haNe hbNe (Basic.le_antisymm _ _ hGe hLe)⟩
    have hPosNeg : ∀ x : Rational, 0 < x → -x < 0 := by
      intro x hx
      have h := Order.Arithmetic.add_lt_add_right_direct hx (-x)
      have hL : (0 : Rational) + -x = -x := by ring1
      have hR : x + -x = 0 := by ring1
      rw [hL, hR] at h; exact h
    have hoQEq : oQ = (1 - t) * (oQ - oP) := by
      have h1 : (1 - t) * (oQ - oP) = oQ - oP - t * (oQ - oP) := by ring1
      rw [h1, hPar]; ring1
    have hoPEq : oP = -(t * (oQ - oP)) := by
      rw [hPar]; ring1
    have hBCeq : oBC = u * (oQ - oP) := hBar.1
    have hCAeq : oCA = v * (oQ - oP) := hBar.2.1
    have hABeq : oAB = w * (oQ - oP) := hBar.2.2
    cases rat_lt_or_ge oP oQ with
    | inl hLt =>
        have hDenPos : 0 < oQ - oP := rat_sub_pos_of_lt hLt
        have hoP : oP < 0 := hoPEq ▸ hPosNeg _ (hMulPos t (oQ - oP) ht0 hDenPos)
        have hoQ : 0 < oQ := hoQEq ▸ hMulPos (1 - t) (oQ - oP) h1mt hDenPos
        have hoBC : 0 < oBC := hBCeq ▸ hMulPos u (oQ - oP) hu hDenPos
        have hoCA : 0 < oCA := hCAeq ▸ hMulPos v (oQ - oP) hv hDenPos
        have hoAB : 0 < oAB := hABeq ▸ hMulPos w (oQ - oP) hw hDenPos
        unfold segmentTrianglePierceSign
        rw [ite_eq_left ⟨hoP, hoQ, hoAB, hoBC, hoCA⟩]
        decide
    | inr hGe =>
        have hGt : oQ < oP := ⟨hGe, fun hLe => hNe (Basic.le_antisymm _ _ hLe hGe)⟩
        have hDenPos : 0 < oP - oQ := rat_sub_pos_of_lt hGt
        have hoP : 0 < oP := by
          have hEq : oP = t * (oP - oQ) := by
            have h1 : t * (oP - oQ) = -(t * (oQ - oP)) := by ring1
            rw [h1, hPar]; ring1
          exact hEq ▸ hMulPos t (oP - oQ) ht0 hDenPos
        have hoQ : oQ < 0 := by
          have hEq : oQ = -((1 - t) * (oP - oQ)) := by
            conv_lhs => rw [hoQEq]
            ring1
          exact hEq ▸ hPosNeg _ (hMulPos (1 - t) (oP - oQ) h1mt hDenPos)
        have hoBC : oBC < 0 := by
          have hEq : oBC = -(u * (oP - oQ)) := by rw [hBCeq]; ring1
          exact hEq ▸ hPosNeg _ (hMulPos u (oP - oQ) hu hDenPos)
        have hoCA : oCA < 0 := by
          have hEq : oCA = -(v * (oP - oQ)) := by rw [hCAeq]; ring1
          exact hEq ▸ hPosNeg _ (hMulPos v (oP - oQ) hv hDenPos)
        have hoAB : oAB < 0 := by
          have hEq : oAB = -(w * (oP - oQ)) := by rw [hABeq]; ring1
          exact hEq ▸ hPosNeg _ (hMulPos w (oP - oQ) hw hDenPos)
        have hNot1 : ¬ (oP < 0 ∧ 0 < oQ ∧ 0 < oAB ∧ 0 < oBC ∧ 0 < oCA) :=
          fun h => (rat_lt_trans hoP h.1).2 (Basic.le_refl (0 : Rational))
        unfold segmentTrianglePierceSign
        rw [ite_eq_right hNot1, ite_eq_left ⟨hoP, hoQ, hoAB, hoBC, hoCA⟩]
        decide

/-- **Soundness of segment–triangle disjointness**: any `SegmentTriangleDisjoint seg tri`
certificate proves that no point `seg.atParam t` (`0 ≤ t ≤ 1`) lies in `△tri`. -/
theorem SegmentTriangleDisjoint.disjoint {seg : Segment3} {tri : Triangle3}
    (cert : SegmentTriangleDisjoint seg tri) {t : Rational} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ¬ tri.ContainsPoint (seg.atParam t) := by
  rintro ⟨u, v, w, hu, hv, hw, hSum, hHit⟩
  cases cert with
  | byOrient hCheck =>
      unfold segmentTriangleDisjointByOrient at hCheck
      have hProp := of_decide_eq_true hCheck
      set oP := orient3 tri.a tri.b tri.c seg.start
      set oQ := orient3 tri.a tri.b tri.c seg.finish
      set oAB := orient3 seg.start seg.finish tri.a tri.b
      set oBC := orient3 seg.start seg.finish tri.b tri.c
      set oCA := orient3 seg.start seg.finish tri.c tri.a
      have hAffZero : (1 - t) * oP + t * oQ = 0 := by
        rw [← orient3_affine_d tri.a tri.b tri.c seg t, hHit]
        exact orient3_barycentric_zero tri.a tri.b tri.c u v w hSum
      have h1mt : 0 ≤ 1 - t := by
        have h := Order.Arithmetic.add_le_add_right_direct ht1 (-t)
        have hL : t + -t = 0 := by ring1
        have hR : 1 + -t = 1 - t := by ring1
        rw [hL, hR] at h; exact h
      have hPosConv : ∀ a b : Rational, 0 < a → 0 < b → 0 < (1 - t) * a + t * b := by
        intro a b ha hb
        cases decEq t 0 with
        | isTrue htZ =>
            subst htZ
            have hEq : (1 - 0) * a + 0 * b = a := by ring1
            rw [hEq]; exact ha
        | isFalse htNe =>
            have hT : 0 < t * b := by
              have hLe := Order.Arithmetic.mul_le_mul_of_nonneg_left_direct hb.1 ht0
              have hz : t * 0 = 0 := by ring1
              rw [hz] at hLe
              have hbNe : b ≠ 0 := fun h => hb.2 (h ▸ Basic.le_refl (0 : Rational))
              exact ⟨hLe, fun hGe => mul_ne_zero_direct htNe hbNe (Basic.le_antisymm _ _ hGe hLe)⟩
            have h1 : 0 ≤ (1 - t) * a := by
              have hLe := Order.Arithmetic.mul_le_mul_of_nonneg_left_direct ha.1 h1mt
              have hz : (1 - t) * 0 = 0 := by ring1
              rw [hz] at hLe; exact hLe
            have hAdd := rat_add_lt_of_lt_of_le hT h1
            have hL : (0 : Rational) + (0 : Rational) = 0 := by ring1
            have hR : t * b + (1 - t) * a = (1 - t) * a + t * b := by ring1
            rw [hL, hR] at hAdd; exact hAdd
      rcases hProp with ⟨hoP, hoQ⟩ | ⟨hoP, hoQ⟩ | ⟨hoP, hoQ, hOut⟩ | ⟨hoP, hoQ, hOut⟩
      · have hPos := hPosConv oP oQ hoP hoQ
        rw [hAffZero] at hPos
        exact hPos.2 (Basic.le_refl (0 : Rational))
      · have hPos := hPosConv (-oP) (-oQ) (rat_neg_pos_of_lt_zero hoP) (rat_neg_pos_of_lt_zero hoQ)
        have hNeg : (1 - t) * (-oP) + t * (-oQ) = -((1 - t) * oP + t * oQ) := by ring1
        rw [hNeg, hAffZero] at hPos
        have hz : -(0 : Rational) = 0 := by ring1
        rw [hz] at hPos
        exact hPos.2 (Basic.le_refl (0 : Rational))
      · have hBar := orient3_barycentric_eq tri.a tri.b tri.c seg.start seg.finish t u v w hSum hHit
        have hDenPos : 0 < oQ - oP := rat_sub_pos_of_lt (rat_lt_trans hoP hoQ)
        have hNonnegMul : ∀ c : Rational, 0 ≤ c → 0 ≤ c * (oQ - oP) := by
          intro c hc
          have h := Order.Arithmetic.mul_le_mul_of_nonneg_left_direct hDenPos.1 hc
          have hz : c * 0 = 0 := by ring1
          rw [hz] at h
          exact h
        rcases hOut with hAB | hBC | hCA
        · exact hAB.2 (by change 0 ≤ orient3 seg.start seg.finish tri.a tri.b; rw [hBar.2.2]; exact hNonnegMul w hw)
        · exact hBC.2 (by change 0 ≤ orient3 seg.start seg.finish tri.b tri.c; rw [hBar.1]; exact hNonnegMul u hu)
        · exact hCA.2 (by change 0 ≤ orient3 seg.start seg.finish tri.c tri.a; rw [hBar.2.1]; exact hNonnegMul v hv)
      · have hBar := orient3_barycentric_eq tri.a tri.b tri.c seg.start seg.finish t u v w hSum hHit
        have hDenPos : 0 < oP - oQ := rat_sub_pos_of_lt (rat_lt_trans hoQ hoP)
        have hNonposMul : ∀ c : Rational, 0 ≤ c → c * (oQ - oP) ≤ 0 := by
          intro c hc
          have h := Order.Arithmetic.mul_le_mul_of_nonneg_left_direct hDenPos.1 hc
          have hz : c * 0 = 0 := by ring1
          rw [hz] at h
          have hAdd := Order.Arithmetic.add_le_add_right_direct h (c * (oQ - oP))
          have hL : (0 : Rational) + c * (oQ - oP) = c * (oQ - oP) := by ring1
          have hR : c * (oP - oQ) + c * (oQ - oP) = 0 := by ring1
          rw [hL, hR] at hAdd
          exact hAdd
        rcases hOut with hAB | hBC | hCA
        · exact hAB.2 (by change orient3 seg.start seg.finish tri.a tri.b ≤ 0; rw [hBar.2.2]; exact hNonposMul w hw)
        · exact hBC.2 (by change orient3 seg.start seg.finish tri.b tri.c ≤ 0; rw [hBar.1]; exact hNonposMul u hu)
        · exact hCA.2 (by change orient3 seg.start seg.finish tri.c tri.a ≤ 0; rw [hBar.2.1]; exact hNonposMul v hv)
  | byPlane p =>
      have h1mt : 0 ≤ 1 - t := by
        have h := Order.Arithmetic.add_le_add_right_direct ht1 (-t)
        have hL : t + -t = 0 := by ring1
        have hR : 1 + -t = 1 - t := by ring1
        rw [hL, hR] at h; exact h
      have hSegLe : Point3.dot p.normal (seg.atParam t) ≤ p.cut := by
        rw [Segment3.atParam, Point3.dot_affine]
        have hL := Order.Arithmetic.mul_le_mul_of_nonneg_left_direct p.segStartLe h1mt
        have hR := Order.Arithmetic.mul_le_mul_of_nonneg_left_direct p.segFinishLe ht0
        have hS := Order.Arithmetic.add_le_add_direct hL hR
        have hEq : (1 - t) * p.cut + t * p.cut = p.cut := by ring1
        rw [hEq] at hS; exact hS
      have hTriGe : p.cut + p.margin ≤ Point3.dot p.normal (seg.atParam t) := by
        rw [hHit]
        have hDot : Point3.dot p.normal (Point3.add (Point3.scale u tri.a)
            (Point3.add (Point3.scale v tri.b) (Point3.scale w tri.c))) =
            u * Point3.dot p.normal tri.a + v * Point3.dot p.normal tri.b +
              w * Point3.dot p.normal tri.c := by
          unfold Point3.dot Point3.add Point3.scale; ring1
        rw [hDot]
        have hA := Order.Arithmetic.mul_le_mul_of_nonneg_left_direct p.triAGe hu
        have hB := Order.Arithmetic.mul_le_mul_of_nonneg_left_direct p.triBGe hv
        have hC := Order.Arithmetic.mul_le_mul_of_nonneg_left_direct p.triCGe hw
        have hAB := Order.Arithmetic.add_le_add_direct hA hB
        have hABC := Order.Arithmetic.add_le_add_direct hAB hC
        have hL : u * (p.cut + p.margin) + v * (p.cut + p.margin) + w * (p.cut + p.margin) =
            (u + v + w) * (p.cut + p.margin) := by ring1
        rw [hL, hSum] at hABC
        have hOne : (1 : Rational) * (p.cut + p.margin) = p.cut + p.margin := by ring1
        rw [hOne] at hABC; exact hABC
      have hChain : p.cut + p.margin ≤ p.cut := Basic.le_trans _ _ _ hTriGe hSegLe
      have hLt : p.cut < p.cut + p.margin := by
        have hAdd := Order.Arithmetic.add_lt_add_right_direct p.marginPositive p.cut
        have hL : 0 + p.cut = p.cut := by ring1
        have hR : p.margin + p.cut = p.cut + p.margin := by ring1
        rw [hL, hR] at hAdd; exact hAdd
      exact hLt.2 hChain

/-- If `SegmentTriangleDisjoint seg tri`, then `segmentTrianglePierceSign seg tri = 0`. -/
theorem segmentTrianglePierceSign_eq_zero_of_disjoint {seg : Segment3} {tri : Triangle3}
    (hDisj : SegmentTriangleDisjoint seg tri) :
    segmentTrianglePierceSign seg tri = 0 := by
  by_cases hZ : segmentTrianglePierceSign seg tri = 0
  · exact hZ
  · rcases segmentTrianglePierceSign_sound hZ with ⟨_, ht0, ht1, hIn⟩
    exact False.elim (hDisj.disjoint ht0.1 ht1.1 hIn)

end

end Purelib.Topology.Knot.Spatial.RationalGeometry
