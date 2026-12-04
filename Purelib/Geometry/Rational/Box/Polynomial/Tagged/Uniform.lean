module

public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Payment
public import Purelib.Data.Rat.Interval.Bisection
public import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Geometric.QuarterRadius
/-! # Finite midpoint cut trees with their original anchor tags -/

public section

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Approximation.Rational

/-- The midpoint of the original box's horizontal interval. -/
@[expose] def xMidpoint (box : Box) : Rational :=
  Interval.Bisection.midpoint ⟨box.xLower, box.xUpper, box.x_valid⟩

/-- The midpoint of the original box's vertical interval. -/
@[expose] def yMidpoint (box : Box) : Rational :=
  Interval.Bisection.midpoint ⟨box.yLower, box.yUpper, box.y_valid⟩

/-- The horizontal midpoint lies in the original closed horizontal interval. -/
theorem xMidpoint_inside (box : Box) : box.xLower ≤ xMidpoint box ∧ xMidpoint box ≤ box.xUpper :=
  ⟨Interval.Bisection.lower_le_midpoint _, Interval.Bisection.midpoint_le_upper _⟩

/-- The vertical midpoint lies in the original closed vertical interval. -/
theorem yMidpoint_inside (box : Box) : box.yLower ≤ yMidpoint box ∧ yMidpoint box ≤ box.yUpper :=
  ⟨Interval.Bisection.lower_le_midpoint _, Interval.Bisection.midpoint_le_upper _⟩

/-- Construct an ordered midpoint cut tree of the requested finite depth.

At depth zero the original lower-left anchor is the tag. Each successor
cuts both coordinates and recursively retains the four actual child boxes.
Collapsed coordinate intervals are allowed.
-/
@[expose] def uniform : (box : Box) → Nat → Mesh box
  | box, 0 => .leaf ⟨box.anchor, box.contains_anchor⟩
  | box, depth + 1 =>
      let x := xMidpoint box
      let y := yMidpoint box
      let hx := xMidpoint_inside box
      let hy := yMidpoint_inside box
      let left := box.verticalLeft x hx
      let right := box.verticalRight x hx
      .vertical x hx
        (.horizontal y hy (uniform (left.horizontalLower y hy) depth)
          (uniform (left.horizontalUpper y hy) depth))
        (.horizontal y hy (uniform (right.horizontalLower y hy) depth)
          (uniform (right.horizontalUpper y hy) depth))

/-- Every actual midpoint quadrant has one quarter of the original squared diagonal. -/
private theorem quadrants_diagonal (box : Box) :
    let x := xMidpoint box
    let y := yMidpoint box
    let hx := xMidpoint_inside box
    let hy := yMidpoint_inside box
    ((box.verticalLeft x hx).horizontalLower y hy).diagonalSq = box.diagonalSq * (1 / 4) ∧
    ((box.verticalLeft x hx).horizontalUpper y hy).diagonalSq = box.diagonalSq * (1 / 4) ∧
    ((box.verticalRight x hx).horizontalLower y hy).diagonalSq = box.diagonalSq * (1 / 4) ∧
    ((box.verticalRight x hx).horizontalUpper y hy).diagonalSq = box.diagonalSq * (1 / 4) := by
  have xl : xMidpoint box - box.xLower = (box.xUpper - box.xLower) * (1 / 2) :=
    Interval.Bisection.midpoint_sub_lower_eq_half_width _ _
  have xr : box.xUpper - xMidpoint box = (box.xUpper - box.xLower) * (1 / 2) :=
    Interval.Bisection.upper_sub_midpoint_eq_half_width _ _
  have yl : yMidpoint box - box.yLower = (box.yUpper - box.yLower) * (1 / 2) :=
    Interval.Bisection.midpoint_sub_lower_eq_half_width _ _
  have yu : box.yUpper - yMidpoint box = (box.yUpper - box.yLower) * (1 / 2) :=
    Interval.Bisection.upper_sub_midpoint_eq_half_width _ _
  have scalar (a b : Rational) : (a * (1 / 2)) ^ 2 + (b * (1 / 2)) ^ 2 =
      (a ^ 2 + b ^ 2) * (1 / 4) := by
    have halfSquare : (1 / 2 : Rational) ^ 2 = 1 / 4 := by decide
    calc
      _ = (a ^ 2 + b ^ 2) * (1 / 2 : Rational) ^ 2 := by ring1
      _ = _ := by rw [halfSquare]
  rewrite [Box.diagonalSq_eq_original]
  constructor
  · rewrite [Box.diagonalSq_eq_original]
    change (xMidpoint box - box.xLower) ^ 2 + (yMidpoint box - box.yLower) ^ 2 = _
    rw [xl, yl]
    exact scalar _ _
  constructor
  · rewrite [Box.diagonalSq_eq_original]
    change (xMidpoint box - box.xLower) ^ 2 + (box.yUpper - yMidpoint box) ^ 2 = _
    rw [xl, yu]
    exact scalar _ _
  constructor
  · rewrite [Box.diagonalSq_eq_original]
    change (box.xUpper - xMidpoint box) ^ 2 + (yMidpoint box - box.yLower) ^ 2 = _
    rw [xr, yl]
    exact scalar _ _
  · rewrite [Box.diagonalSq_eq_original]
    change (box.xUpper - xMidpoint box) ^ 2 + (box.yUpper - yMidpoint box) ^ 2 = _
    rw [xr, yu]
    exact scalar _ _

/-- The constructed depth has the original box's quarter-power squared-diagonal bound. -/
theorem uniform_fine (box : Box) (depth : Nat) :
    (uniform box depth).Fine
      (quarterRadius box.diagonalSq depth) := by
  induction depth generalizing box with
  | zero =>
      change box.diagonalSq ≤ _
      rewrite [quarterRadius_eq_mul_pow]
      change box.diagonalSq ≤ box.diagonalSq * 1
      rewrite [Fraction.Field.mul_one_direct]
      exact Fraction.Order.Basic.le_refl _
  | succ depth ih =>
      let x := xMidpoint box
      let y := yMidpoint box
      let hx := xMidpoint_inside box
      let hy := yMidpoint_inside box
      let left := box.verticalLeft x hx
      let right := box.verticalRight x hx
      let ll := left.horizontalLower y hy
      let lu := left.horizontalUpper y hy
      let rl := right.horizontalLower y hy
      let ru := right.horizontalUpper y hy
      have corners := quadrants_diagonal box
      have decay (child : Box) (identity : child.diagonalSq = box.diagonalSq * (1 / 4)) :
          quarterRadius child.diagonalSq depth =
            quarterRadius box.diagonalSq (depth + 1) := by
        rewrite [identity, Nat.add_comm depth 1,
          quarterRadius_add]
        have one : quarterRadius box.diagonalSq 1 =
            box.diagonalSq * (1 / 4) := by
          rewrite [quarterRadius_eq_mul_pow]
          rfl
        rewrite [one]
        rfl
      change ((uniform ll depth).Fine _ ∧ (uniform lu depth).Fine _) ∧
        ((uniform rl depth).Fine _ ∧ (uniform ru depth).Fine _)
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · rw [← decay ll corners.1]; exact ih ll
      · rw [← decay lu corners.2.1]; exact ih lu
      · rw [← decay rl corners.2.2.1]; exact ih rl
      · rw [← decay ru corners.2.2.2]; exact ih ru

/-- A coarser diagonal allowance preserves the same original fine-mesh certificate. -/
theorem Fine.mono {box : Box} (mesh : Mesh box) {first last : Rational}
    (fine : mesh.Fine first) (bound : first ≤ last) : mesh.Fine last := by
  induction mesh with
  | leaf _ => exact fine.trans bound
  | vertical _ _ left right leftIH rightIH => exact ⟨leftIH fine.1, rightIH fine.2⟩
  | horizontal _ _ lower upper lowerIH upperIH => exact ⟨lowerIH fine.1, upperIH fine.2⟩

/-- Select a finite midpoint mesh for an original positive squared-diagonal request.

The depth is the existing bounded quarter-radius search on the original
box's squared diagonal. The returned tree retains the original box and
all of its midpoint cuts and anchor tags.
-/
@[expose] def forTolerance (box : Box) (target : Rational) : Mesh box :=
  uniform box (Geometric.Search.firstQuarterBelow box.diagonalSq 0 target)

/-- The selected original midpoint mesh pays its positive squared-diagonal request. -/
theorem forTolerance_fine (box : Box) (target : Rational) (positive : 0 < target) :
    (forTolerance box target).Fine target := by
  let depth := Geometric.Search.firstQuarterBelow box.diagonalSq 0 target
  have small := Geometric.Search.firstQuarterBelow_accurate
    box.diagonalSq box.diagonalSq_nonneg 0 target positive
  exact Fine.mono (uniform box depth) (uniform_fine box depth) small.le

end Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh

end
