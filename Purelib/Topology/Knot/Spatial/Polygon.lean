module

public import Purelib.Data.Rat.Fraction
public import Purelib.Data.Rat.Fraction.Arithmetic
public import Purelib.Data.Rat.Fraction.Cast
public import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-!
# Rational 3D polygonal links and separating-plane certificates

Defines rational 3D points, line segments, affine separating-plane certificates
with exact disjointness soundness, integer bounding-box separation helpers,
closed polygonal loops, spatial polygonal links, and data-carrying embeddedness
certificates.
-/

namespace Purelib.Topology.Knot.Spatial.Polygon

open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction
open Purelib.Data.Rat.Fraction.Order

public section

set_option genInjectivity false

/-! ## Rational 3D points and segments -/

/-- A point in rational three-dimensional space `ℚ³`. -/
@[ext]
structure Point3 where
  /-- First Cartesian coordinate. -/
  x : Rational
  /-- Second Cartesian coordinate. -/
  y : Rational
  /-- Third Cartesian coordinate. -/
  z : Rational
deriving DecidableEq

namespace Point3

/-- Construct a rational 3D point from integer lattice coordinates. -/
@[expose] def ofInt (x y z : Int) : Point3 :=
  ⟨Cast.fromInt x, Cast.fromInt y, Cast.fromInt z⟩

/-- Coordinatewise addition of two 3D rational points. -/
@[expose] def add (first second : Point3) : Point3 :=
  ⟨first.x + second.x, first.y + second.y, first.z + second.z⟩

/-- Coordinatewise subtraction of two 3D rational points. -/
@[expose] def sub (first second : Point3) : Point3 :=
  ⟨first.x - second.x, first.y - second.y, first.z - second.z⟩

/-- Coordinatewise negation of a 3D rational point. -/
@[expose] def neg (point : Point3) : Point3 :=
  ⟨-point.x, -point.y, -point.z⟩

/-- Scalar multiplication of a 3D rational point by a rational scalar. -/
@[expose] def scale (scalar : Rational) (point : Point3) : Point3 :=
  ⟨scalar * point.x, scalar * point.y, scalar * point.z⟩

/-- Euclidean dot product of two 3D rational points. -/
@[expose] def dot (first second : Point3) : Rational :=
  first.x * second.x + first.y * second.y + first.z * second.z

/-- First standard basis vector `(1, 0, 0)`. -/
@[expose] def eX : Point3 := ofInt 1 0 0

/-- Second standard basis vector `(0, 1, 0)`. -/
@[expose] def eY : Point3 := ofInt 0 1 0

/-- Third standard basis vector `(0, 0, 1)`. -/
@[expose] def eZ : Point3 := ofInt 0 0 1

/-- Negated first standard basis vector `(-1, 0, 0)`. -/
@[expose] def negEX : Point3 := ofInt (-1) 0 0

/-- Negated second standard basis vector `(0, -1, 0)`. -/
@[expose] def negEY : Point3 := ofInt 0 (-1) 0

/-- Negated third standard basis vector `(0, 0, -1)`. -/
@[expose] def negEZ : Point3 := ofInt 0 0 (-1)

/-- Dot product with `eX` extracts the `x` coordinate. -/
theorem dot_eX (p : Point3) : dot eX p = p.x := by
  unfold dot eX ofInt
  change (1 : Rational) * p.x + (0 : Rational) * p.y + (0 : Rational) * p.z = p.x
  ring1

/-- Dot product with `eY` extracts the `y` coordinate. -/
theorem dot_eY (p : Point3) : dot eY p = p.y := by
  unfold dot eY ofInt
  change (0 : Rational) * p.x + (1 : Rational) * p.y + (0 : Rational) * p.z = p.y
  ring1

/-- Dot product with `eZ` extracts the `z` coordinate. -/
theorem dot_eZ (p : Point3) : dot eZ p = p.z := by
  unfold dot eZ ofInt
  change (0 : Rational) * p.x + (0 : Rational) * p.y + (1 : Rational) * p.z = p.z
  ring1

/-- Dot product with `negEX` extracts `-p.x`. -/
theorem dot_negEX (p : Point3) : dot negEX p = -p.x := by
  unfold dot negEX ofInt
  change (-1 : Rational) * p.x + (0 : Rational) * p.y + (0 : Rational) * p.z = -p.x
  ring1

/-- Dot product with `negEY` extracts `-p.y`. -/
theorem dot_negEY (p : Point3) : dot negEY p = -p.y := by
  unfold dot negEY ofInt
  change (0 : Rational) * p.x + (-1 : Rational) * p.y + (0 : Rational) * p.z = -p.y
  ring1

/-- Dot product with `negEZ` extracts `-p.z`. -/
theorem dot_negEZ (p : Point3) : dot negEZ p = -p.z := by
  unfold dot negEZ ofInt
  change (0 : Rational) * p.x + (0 : Rational) * p.y + (-1 : Rational) * p.z = -p.z
  ring1

/-- Negating the left argument of `dot` negates the dot product. -/
theorem dot_neg_left (u v : Point3) : dot (neg u) v = -dot u v := by
  unfold dot neg
  ring1

/-- Scaling the left argument of `dot` scales the dot product. -/
theorem dot_scale_left (s : Rational) (u v : Point3) : dot (scale s u) v = s * dot u v := by
  unfold dot scale
  ring1

/-- `dot` distributes over subtraction in its right argument. -/
theorem dot_sub_right (u a b : Point3) : dot u (sub a b) = dot u a - dot u b := by
  unfold dot sub
  ring1

/-- Dot product along an affine combination `a + t * (b - a)` equals `(1 - t) * (n·a) + t * (n·b)`. -/
theorem dot_affine (n a b : Point3) (t : Rational) :
    dot n (add a (scale t (sub b a))) = (1 - t) * dot n a + t * dot n b := by
  unfold dot add scale sub
  ring1

end Point3

/-- A directed rational line segment in `ℚ³`. -/
@[ext]
structure Segment3 where
  /-- Initial endpoint (`t = 0`). -/
  start : Point3
  /-- Terminal endpoint (`t = 1`). -/
  finish : Point3
deriving DecidableEq

namespace Segment3

/-- Affine point at rational parameter `t` along the segment (`0 ≤ t ≤ 1`). -/
@[expose] def atParam (seg : Segment3) (t : Rational) : Point3 :=
  Point3.add seg.start (Point3.scale t (Point3.sub seg.finish seg.start))

/-- A segment is nondegenerate when its endpoints are distinct. -/
@[expose] def Nondegenerate (seg : Segment3) : Prop :=
  seg.start ≠ seg.finish

/-- Evaluating at `t = 0` returns the initial endpoint. -/
theorem atParam_zero (seg : Segment3) : seg.atParam 0 = seg.start := by
  apply Point3.ext <;> (unfold atParam Point3.add Point3.scale Point3.sub; ring1)

/-- Evaluating at `t = 1` returns the terminal endpoint. -/
theorem atParam_one (seg : Segment3) : seg.atParam 1 = seg.finish := by
  apply Point3.ext <;> (unfold atParam Point3.add Point3.scale Point3.sub; ring1)

end Segment3

/-! ## Rational affine separation certificates and soundness -/

/-- Monotonicity of integer-cast weak order into `Rational`. -/
theorem fromInt_le_fromInt {a b : Int} (h : a ≤ b) :
    Cast.fromInt a ≤ Cast.fromInt b := by
  change a * (1 : Int) ≤ b * (1 : Int)
  omega0

/-- Strict monotonicity of integer-cast order into `Rational`. -/
theorem fromInt_lt_fromInt {a b : Int} (h : a < b) :
    Cast.fromInt a < Cast.fromInt b :=
  (Basic.lt_iff_cross _ _).mpr (by change a * (1 : Int) < b * (1 : Int); omega0)

/-- Negating an integer commutes with `Cast.fromInt`. -/
theorem fromInt_neg (a : Int) : Cast.fromInt (-a) = -Cast.fromInt a :=
  Rational.ext rfl rfl

/-- Convex combination of two values bounded above by `cut` remains bounded above by `cut`. -/
private theorem convex_le {u v cut t : Rational}
    (hu : u ≤ cut) (hv : v ≤ cut) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) * u + t * v ≤ cut := by
  have h1mt : 0 ≤ 1 - t := by
    have h := Order.Arithmetic.add_le_add_right_direct ht1 (-t)
    have hL : t + -t = 0 := by ring1
    have hR : 1 + -t = 1 - t := by ring1
    rw [hL, hR] at h
    exact h
  have hLeft : (1 - t) * u ≤ (1 - t) * cut :=
    Order.Arithmetic.mul_le_mul_of_nonneg_left_direct hu h1mt
  have hRight : t * v ≤ t * cut :=
    Order.Arithmetic.mul_le_mul_of_nonneg_left_direct hv ht0
  have hSum := Order.Arithmetic.add_le_add_direct hLeft hRight
  have hEq : (1 - t) * cut + t * cut = cut := by ring1
  rw [hEq] at hSum
  exact hSum

/-- Convex combination of two values bounded below by `bound` remains bounded below by `bound`. -/
private theorem convex_ge {u v bound t : Rational}
    (hu : bound ≤ u) (hv : bound ≤ v) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    bound ≤ (1 - t) * u + t * v := by
  have h1mt : 0 ≤ 1 - t := by
    have h := Order.Arithmetic.add_le_add_right_direct ht1 (-t)
    have hL : t + -t = 0 := by ring1
    have hR : 1 + -t = 1 - t := by ring1
    rw [hL, hR] at h
    exact h
  have hLeft : (1 - t) * bound ≤ (1 - t) * u :=
    Order.Arithmetic.mul_le_mul_of_nonneg_left_direct hu h1mt
  have hRight : t * bound ≤ t * v :=
    Order.Arithmetic.mul_le_mul_of_nonneg_left_direct hv ht0
  have hSum := Order.Arithmetic.add_le_add_direct hLeft hRight
  have hEq : (1 - t) * bound + t * bound = bound := by ring1
  rw [hEq] at hSum
  exact hSum

/-- An exact rational separating-plane certificate proving two 3D segments are strictly disjoint. -/
structure PlaneSeparation (first second : Segment3) where
  /-- Separating normal vector in `ℚ³`. -/
  normal : Point3
  /-- Upper bound on `dot normal` along `first`. -/
  cut : Rational
  /-- Strictly positive separation margin between `first` and `second`. -/
  margin : Rational
  /-- Proof that the separation margin is strictly positive. -/
  marginPositive : 0 < margin
  /-- Initial endpoint of `first` lies on or below `cut`. -/
  firstStartLe : Point3.dot normal first.start ≤ cut
  /-- Terminal endpoint of `first` lies on or below `cut`. -/
  firstFinishLe : Point3.dot normal first.finish ≤ cut
  /-- Initial endpoint of `second` lies at least `margin` above `cut`. -/
  secondStartGe : cut + margin ≤ Point3.dot normal second.start
  /-- Terminal endpoint of `second` lies at least `margin` above `cut`. -/
  secondFinishGe : cut + margin ≤ Point3.dot normal second.finish

namespace PlaneSeparation

/-- Any separating plane certificate proves strict geometric disjointness of the two segments. -/
theorem disjoint {first second : Segment3} (cert : PlaneSeparation first second)
    {t₁ t₂ : Rational} (ht₁0 : 0 ≤ t₁) (ht₁1 : t₁ ≤ 1) (ht₂0 : 0 ≤ t₂) (ht₂1 : t₂ ≤ 1) :
    first.atParam t₁ ≠ second.atParam t₂ := by
  intro hEq
  have hLe : Point3.dot cert.normal (first.atParam t₁) ≤ cert.cut := by
    rw [Segment3.atParam, Point3.dot_affine]
    exact convex_le cert.firstStartLe cert.firstFinishLe ht₁0 ht₁1
  have hGe : cert.cut + cert.margin ≤ Point3.dot cert.normal (second.atParam t₂) := by
    rw [Segment3.atParam, Point3.dot_affine]
    exact convex_ge cert.secondStartGe cert.secondFinishGe ht₂0 ht₂1
  rw [hEq] at hLe
  have hChain : cert.cut + cert.margin ≤ cert.cut := Basic.le_trans _ _ _ hGe hLe
  have hLt : cert.cut < cert.cut + cert.margin := by
    have hAdd := Order.Arithmetic.add_lt_add_right_direct cert.marginPositive cert.cut
    have hL : 0 + cert.cut = cert.cut := by ring1
    have hR : cert.margin + cert.cut = cert.cut + cert.margin := by ring1
    rw [hL, hR] at hAdd
    exact hAdd
  exact hLt.2 hChain

/-- Reversing the normal flips a separating-plane certificate from `(first, second)` to `(second, first)`. -/
def symm {first second : Segment3} (cert : PlaneSeparation first second) :
    PlaneSeparation second first where
  normal := Point3.neg cert.normal
  cut := -(cert.cut + cert.margin)
  margin := cert.margin
  marginPositive := cert.marginPositive
  firstStartLe := by
    rw [Point3.dot_neg_left]
    have h := Order.Arithmetic.add_le_add_right_direct cert.secondStartGe
      (-(cert.cut + cert.margin) - Point3.dot cert.normal second.start)
    have hL : (cert.cut + cert.margin) + (-(cert.cut + cert.margin) - Point3.dot cert.normal second.start) =
        -Point3.dot cert.normal second.start := by ring1
    have hR : Point3.dot cert.normal second.start +
        (-(cert.cut + cert.margin) - Point3.dot cert.normal second.start) =
        -(cert.cut + cert.margin) := by ring1
    rw [hL, hR] at h
    exact h
  firstFinishLe := by
    rw [Point3.dot_neg_left]
    have h := Order.Arithmetic.add_le_add_right_direct cert.secondFinishGe
      (-(cert.cut + cert.margin) - Point3.dot cert.normal second.finish)
    have hL : (cert.cut + cert.margin) + (-(cert.cut + cert.margin) - Point3.dot cert.normal second.finish) =
        -Point3.dot cert.normal second.finish := by ring1
    have hR : Point3.dot cert.normal second.finish +
        (-(cert.cut + cert.margin) - Point3.dot cert.normal second.finish) =
        -(cert.cut + cert.margin) := by ring1
    rw [hL, hR] at h
    exact h
  secondStartGe := by
    rw [Point3.dot_neg_left]
    have h := Order.Arithmetic.add_le_add_right_direct cert.firstStartLe
      (-cert.cut - Point3.dot cert.normal first.start)
    have hL : Point3.dot cert.normal first.start + (-cert.cut - Point3.dot cert.normal first.start) =
        -(cert.cut + cert.margin) + cert.margin := by ring1
    have hR : cert.cut + (-cert.cut - Point3.dot cert.normal first.start) =
        -Point3.dot cert.normal first.start := by ring1
    rw [hL, hR] at h
    exact h
  secondFinishGe := by
    rw [Point3.dot_neg_left]
    have h := Order.Arithmetic.add_le_add_right_direct cert.firstFinishLe
      (-cert.cut - Point3.dot cert.normal first.finish)
    have hL : Point3.dot cert.normal first.finish + (-cert.cut - Point3.dot cert.normal first.finish) =
        -(cert.cut + cert.margin) + cert.margin := by ring1
    have hR : cert.cut + (-cert.cut - Point3.dot cert.normal first.finish) =
        -Point3.dot cert.normal first.finish := by ring1
    rw [hL, hR] at h
    exact h

end PlaneSeparation

/-! ## Integer axis-aligned bounding boxes and axis separation -/

/-- An integer axis-aligned bounding box in `ℚ³`. -/
structure Box3 where
  /-- Minimum `x` bound. -/
  xMin : Int
  /-- Maximum `x` bound. -/
  xMax : Int
  /-- Minimum `y` bound. -/
  yMin : Int
  /-- Maximum `y` bound. -/
  yMax : Int
  /-- Minimum `z` bound. -/
  zMin : Int
  /-- Maximum `z` bound. -/
  zMax : Int
deriving DecidableEq

namespace Box3

/-- Predicate stating that a rational 3D point lies inside an integer bounding box. -/
structure ContainsPoint (box : Box3) (p : Point3) : Prop where
  /-- Lower `x` bound. -/
  xGe : Cast.fromInt box.xMin ≤ p.x
  /-- Upper `x` bound. -/
  xLe : p.x ≤ Cast.fromInt box.xMax
  /-- Lower `y` bound. -/
  yGe : Cast.fromInt box.yMin ≤ p.y
  /-- Upper `y` bound. -/
  yLe : p.y ≤ Cast.fromInt box.yMax
  /-- Lower `z` bound. -/
  zGe : Cast.fromInt box.zMin ≤ p.z
  /-- Upper `z` bound. -/
  zLe : p.z ≤ Cast.fromInt box.zMax

/-- Predicate stating that both endpoints of a segment lie inside an integer bounding box. -/
structure ContainsSegment (box : Box3) (seg : Segment3) : Prop where
  /-- Initial endpoint lies in `box`. -/
  startIn : box.ContainsPoint seg.start
  /-- Terminal endpoint lies in `box`. -/
  finishIn : box.ContainsPoint seg.finish

/-- Construct a `ContainsPoint` proof for an integer-lattice point `Point3.ofInt x y z`. -/
theorem containsPoint_ofInt {box : Box3} {x y z : Int}
    (hx1 : box.xMin ≤ x) (hx2 : x ≤ box.xMax)
    (hy1 : box.yMin ≤ y) (hy2 : y ≤ box.yMax)
    (hz1 : box.zMin ≤ z) (hz2 : z ≤ box.zMax) :
    box.ContainsPoint (Point3.ofInt x y z) where
  xGe := fromInt_le_fromInt hx1
  xLe := fromInt_le_fromInt hx2
  yGe := fromInt_le_fromInt hy1
  yLe := fromInt_le_fromInt hy2
  zGe := fromInt_le_fromInt hz1
  zLe := fromInt_le_fromInt hz2

/-- Witness that two integer boxes are separated by at least `1` along some coordinate axis. -/
inductive AxisSeparation (first second : Box3) : Type
  /-- `first` lies strictly left of `second` along `x`. -/
  | xLt (bound : first.xMax + 1 ≤ second.xMin) : AxisSeparation first second
  /-- `second` lies strictly left of `first` along `x`. -/
  | xGt (bound : second.xMax + 1 ≤ first.xMin) : AxisSeparation first second
  /-- `first` lies strictly below `second` along `y`. -/
  | yLt (bound : first.yMax + 1 ≤ second.yMin) : AxisSeparation first second
  /-- `second` lies strictly below `first` along `y`. -/
  | yGt (bound : second.yMax + 1 ≤ first.yMin) : AxisSeparation first second
  /-- `first` lies strictly below `second` along `z`. -/
  | zLt (bound : first.zMax + 1 ≤ second.zMin) : AxisSeparation first second
  /-- `second` lies strictly below `first` along `z`. -/
  | zGt (bound : second.zMax + 1 ≤ first.zMin) : AxisSeparation first second

/-- Helper: `Cast.fromInt (a + 1) = Cast.fromInt a + 1`. -/
private theorem fromInt_add_one (a : Int) : Cast.fromInt (a + 1) = Cast.fromInt a + 1 :=
  (Cast.add_fromInt a 1).symm

/-- Positive `x`-axis separation between two boxed segments. -/
private def planeSepXLt {b₁ b₂ : Box3} {s₁ s₂ : Segment3}
    (h₁ : b₁.ContainsSegment s₁) (h₂ : b₂.ContainsSegment s₂)
    (h : b₁.xMax + 1 ≤ b₂.xMin) : PlaneSeparation s₁ s₂ where
  normal := Point3.eX
  cut := Cast.fromInt b₁.xMax
  margin := 1
  marginPositive := fromInt_lt_fromInt (by omega0)
  firstStartLe := by rw [Point3.dot_eX]; exact h₁.startIn.xLe
  firstFinishLe := by rw [Point3.dot_eX]; exact h₁.finishIn.xLe
  secondStartGe := by
    rw [Point3.dot_eX, ← fromInt_add_one]
    exact Basic.le_trans _ _ _ (fromInt_le_fromInt h) h₂.startIn.xGe
  secondFinishGe := by
    rw [Point3.dot_eX, ← fromInt_add_one]
    exact Basic.le_trans _ _ _ (fromInt_le_fromInt h) h₂.finishIn.xGe

/-- Positive `y`-axis separation between two boxed segments. -/
private def planeSepYLt {b₁ b₂ : Box3} {s₁ s₂ : Segment3}
    (h₁ : b₁.ContainsSegment s₁) (h₂ : b₂.ContainsSegment s₂)
    (h : b₁.yMax + 1 ≤ b₂.yMin) : PlaneSeparation s₁ s₂ where
  normal := Point3.eY
  cut := Cast.fromInt b₁.yMax
  margin := 1
  marginPositive := fromInt_lt_fromInt (by omega0)
  firstStartLe := by rw [Point3.dot_eY]; exact h₁.startIn.yLe
  firstFinishLe := by rw [Point3.dot_eY]; exact h₁.finishIn.yLe
  secondStartGe := by
    rw [Point3.dot_eY, ← fromInt_add_one]
    exact Basic.le_trans _ _ _ (fromInt_le_fromInt h) h₂.startIn.yGe
  secondFinishGe := by
    rw [Point3.dot_eY, ← fromInt_add_one]
    exact Basic.le_trans _ _ _ (fromInt_le_fromInt h) h₂.finishIn.yGe

/-- Positive `z`-axis separation between two boxed segments. -/
private def planeSepZLt {b₁ b₂ : Box3} {s₁ s₂ : Segment3}
    (h₁ : b₁.ContainsSegment s₁) (h₂ : b₂.ContainsSegment s₂)
    (h : b₁.zMax + 1 ≤ b₂.zMin) : PlaneSeparation s₁ s₂ where
  normal := Point3.eZ
  cut := Cast.fromInt b₁.zMax
  margin := 1
  marginPositive := fromInt_lt_fromInt (by omega0)
  firstStartLe := by rw [Point3.dot_eZ]; exact h₁.startIn.zLe
  firstFinishLe := by rw [Point3.dot_eZ]; exact h₁.finishIn.zLe
  secondStartGe := by
    rw [Point3.dot_eZ, ← fromInt_add_one]
    exact Basic.le_trans _ _ _ (fromInt_le_fromInt h) h₂.startIn.zGe
  secondFinishGe := by
    rw [Point3.dot_eZ, ← fromInt_add_one]
    exact Basic.le_trans _ _ _ (fromInt_le_fromInt h) h₂.finishIn.zGe

/-- Any axis separation between enclosing integer boxes yields a unit-margin `PlaneSeparation`. -/
def toPlaneSeparation {b₁ b₂ : Box3} {s₁ s₂ : Segment3}
    (h₁ : b₁.ContainsSegment s₁) (h₂ : b₂.ContainsSegment s₂)
    (sep : AxisSeparation b₁ b₂) : PlaneSeparation s₁ s₂ :=
  match sep with
  | .xLt h => planeSepXLt h₁ h₂ h
  | .xGt h => (planeSepXLt h₂ h₁ h).symm
  | .yLt h => planeSepYLt h₁ h₂ h
  | .yGt h => (planeSepYLt h₂ h₁ h).symm
  | .zLt h => planeSepZLt h₁ h₂ h
  | .zGt h => (planeSepZLt h₂ h₁ h).symm

/-- Convexity of axis-aligned boxes: if a box contains both endpoints of a segment, it contains
every point `seg.atParam t` for `0 ≤ t ≤ 1`. -/
theorem containsSegment_atParam {box : Box3} {seg : Segment3} (hSeg : box.ContainsSegment seg)
    {t : Rational} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    box.ContainsPoint (seg.atParam t) := by
  have hx : (seg.atParam t).x = (1 - t) * seg.start.x + t * seg.finish.x := by
    unfold Segment3.atParam Point3.add Point3.scale Point3.sub; ring1
  have hy : (seg.atParam t).y = (1 - t) * seg.start.y + t * seg.finish.y := by
    unfold Segment3.atParam Point3.add Point3.scale Point3.sub; ring1
  have hz : (seg.atParam t).z = (1 - t) * seg.start.z + t * seg.finish.z := by
    unfold Segment3.atParam Point3.add Point3.scale Point3.sub; ring1
  exact
    { xGe := hx ▸ convex_ge hSeg.startIn.xGe hSeg.finishIn.xGe ht0 ht1
      xLe := hx ▸ convex_le hSeg.startIn.xLe hSeg.finishIn.xLe ht0 ht1
      yGe := hy ▸ convex_ge hSeg.startIn.yGe hSeg.finishIn.yGe ht0 ht1
      yLe := hy ▸ convex_le hSeg.startIn.yLe hSeg.finishIn.yLe ht0 ht1
      zGe := hz ▸ convex_ge hSeg.startIn.zGe hSeg.finishIn.zGe ht0 ht1
      zLe := hz ▸ convex_le hSeg.startIn.zLe hSeg.finishIn.zLe ht0 ht1 }

end Box3

/-! ## Closed rational polygonal loops and spatial links -/

/-- A closed polygonal loop in `ℚ³` given by a cyclic list of at least three rational vertices. -/
structure PolygonalLoop where
  /-- Cyclic vertex sequence of the closed polygon. -/
  vertices : List Point3
  /-- A closed polygon has at least three vertices and edges. -/
  lengthGeThree : 3 ≤ vertices.length
deriving DecidableEq

namespace PolygonalLoop

/-- Number of vertices (equivalently edges) in the polygonal loop. -/
@[expose] def edgeCount (loop : PolygonalLoop) : Nat :=
  loop.vertices.length

/-- Vertex at cyclic index `i`. -/
@[expose] def vertexAt (loop : PolygonalLoop) (i : Fin loop.edgeCount) : Point3 :=
  loop.vertices[i.val]'i.isLt

/-- Cyclic successor index modulo `loop.edgeCount`. -/
@[expose] def nextIndex (loop : PolygonalLoop) (i : Fin loop.edgeCount) : Fin loop.edgeCount :=
  ⟨(i.val + 1) % loop.edgeCount, Nat.mod_lt _ (by
    change 0 < loop.vertices.length
    have := loop.lengthGeThree
    omega0)⟩

/-- Directed edge `i`, running from `vertexAt i` to `vertexAt (nextIndex i)`. -/
@[expose] def edge (loop : PolygonalLoop) (i : Fin loop.edgeCount) : Segment3 :=
  ⟨loop.vertexAt i, loop.vertexAt (loop.nextIndex i)⟩

/-- Two edge indices on the same cyclic polygon are adjacent when equal or sharing a vertex. -/
@[expose] def Adjacent (loop : PolygonalLoop) (i j : Fin loop.edgeCount) : Prop :=
  i = j ∨ loop.nextIndex i = j ∨ loop.nextIndex j = i

end PolygonalLoop

/-- A finite spatial polygonal link in `ℚ³`, represented as a list of closed rational polygonal loops. -/
structure SpatialLink where
  /-- Ordered list of closed polygonal components. -/
  components : List PolygonalLoop
deriving DecidableEq

namespace SpatialLink

/-- Number of polygonal components in the spatial link. -/
@[expose] def componentCount (link : SpatialLink) : Nat :=
  link.components.length

/-- Component loop at index `c`. -/
@[expose] def componentAt (link : SpatialLink) (c : Fin link.componentCount) : PolygonalLoop :=
  link.components[c.val]'c.isLt

/-- Constructive embeddedness certificate for a rational spatial polygonal link: every edge is
nondegenerate, every nonadjacent edge pair on the same component has a rational separating plane,
and every edge pair on distinct components has a rational separating plane. -/
structure EmbeddingCertificate (link : SpatialLink) where
  /-- Every edge of every component has distinct endpoints. -/
  nondegenerate :
    ∀ (c : Fin link.componentCount) (i : Fin (link.componentAt c).edgeCount),
      ((link.componentAt c).edge i).Nondegenerate
  /-- Nonadjacent edges on the same component admit an exact rational separating plane. -/
  sameComponentSeparated :
    ∀ (c : Fin link.componentCount) (i j : Fin (link.componentAt c).edgeCount),
      ¬ (link.componentAt c).Adjacent i j →
      PlaneSeparation ((link.componentAt c).edge i) ((link.componentAt c).edge j)
  /-- Edges on distinct components admit an exact rational separating plane. -/
  distinctComponentsSeparated :
    ∀ (c₁ c₂ : Fin link.componentCount), c₁ ≠ c₂ →
      ∀ (i : Fin (link.componentAt c₁).edgeCount) (j : Fin (link.componentAt c₂).edgeCount),
      PlaneSeparation ((link.componentAt c₁).edge i) ((link.componentAt c₂).edge j)

/-- A spatial link is embedded when it carries a constructive `EmbeddingCertificate`. -/
@[expose] def Embedded (link : SpatialLink) : Prop :=
  Nonempty (EmbeddingCertificate link)

/-- Distinct components of a certified embedded spatial link are pointwise disjoint everywhere. -/
theorem EmbeddingCertificate.disjoint_distinct_components {link : SpatialLink}
    (cert : EmbeddingCertificate link)
    {c₁ c₂ : Fin link.componentCount} (hDiff : c₁ ≠ c₂)
    (i : Fin (link.componentAt c₁).edgeCount) (j : Fin (link.componentAt c₂).edgeCount)
    {t₁ t₂ : Rational} (ht₁0 : 0 ≤ t₁) (ht₁1 : t₁ ≤ 1) (ht₂0 : 0 ≤ t₂) (ht₂1 : t₂ ≤ 1) :
    ((link.componentAt c₁).edge i).atParam t₁ ≠ ((link.componentAt c₂).edge j).atParam t₂ :=
  (cert.distinctComponentsSeparated c₁ c₂ hDiff i j).disjoint ht₁0 ht₁1 ht₂0 ht₂1

/-- Nonadjacent edges on the same component of a certified embedded link are pointwise disjoint. -/
theorem EmbeddingCertificate.disjoint_nonadjacent_same_component {link : SpatialLink}
    (cert : EmbeddingCertificate link)
    (c : Fin link.componentCount)
    {i j : Fin (link.componentAt c).edgeCount} (hNonAdj : ¬ (link.componentAt c).Adjacent i j)
    {t₁ t₂ : Rational} (ht₁0 : 0 ≤ t₁) (ht₁1 : t₁ ≤ 1) (ht₂0 : 0 ≤ t₂) (ht₂1 : t₂ ≤ 1) :
    ((link.componentAt c).edge i).atParam t₁ ≠ ((link.componentAt c).edge j).atParam t₂ :=
  (cert.sameComponentSeparated c i j hNonAdj).disjoint ht₁0 ht₁1 ht₂0 ht₂1

/-- Every component of a certified embedded spatial link has pairwise distinct vertices. -/
theorem EmbeddingCertificate.vertexAt_injective {link : SpatialLink}
    (cert : EmbeddingCertificate link) (c : Fin link.componentCount)
    {i j : Fin (link.componentAt c).edgeCount} (hNe : i ≠ j) :
    (link.componentAt c).vertexAt i ≠ (link.componentAt c).vertexAt j := by
  by_cases hNext1 : (link.componentAt c).nextIndex i = j
  · rw [← hNext1]
    exact cert.nondegenerate c i
  · by_cases hNext2 : (link.componentAt c).nextIndex j = i
    · rw [← hNext2]
      exact fun h => cert.nondegenerate c j h.symm
    · have hNonAdj : ¬ (link.componentAt c).Adjacent i j := by
        rintro (hEq | h1 | h2)
        · exact hNe hEq
        · exact hNext1 h1
        · exact hNext2 h2
      have hDisj := cert.disjoint_nonadjacent_same_component c hNonAdj
        (Basic.le_refl (0 : Rational)) (fromInt_le_fromInt (by omega0))
        (Basic.le_refl (0 : Rational)) (fromInt_le_fromInt (by omega0))
      rw [Segment3.atParam_zero, Segment3.atParam_zero] at hDisj
      exact hDisj

end SpatialLink

end

end Purelib.Topology.Knot.Spatial.Polygon
