module

public import Purelib.Geometry.Surfaces.Implicit.GaussMap.Census.Area.Grid.Refinement
import Purelib.Data.Nat.Order
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Geometry.Rational.Box.Dimensions
import Purelib.Geometry.Rational.Box.Refinement
import Purelib.Tactic.Ring

/-! # Retained mixed-depth inverse target covers and their geometric allowances -/

namespace Purelib.Geometry.Surfaces.Implicit.GaussMap.Census.Named

open Purelib.Algebra.FiniteSum.Fin (sumFin)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational renaming Box → RayBox
open Purelib.Geometry.Rational.Box.Content (boxContent boxContent_nonneg)
open Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions (child child_content child_refines)
open Purelib.Geometry.Space (Box)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Gluing LinkOrder Manifold)

set_option genInjectivity false in
/-- A mixed-depth cover by actual dyadic rectangles of an original inverse target.

Each leaf either keeps an original checked inverse cell or records that
same rectangle as omitted. A split retains all four original quadrants.
Different branches can stop at different depths.
-/
public inductive TargetCover {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
    (equation : Sparse Rational 3) {ambient : Box} (partition : ambient.Partition)
    (orders : VectorData (LinkOrder owner) vertexCount) (points : Fin vertexCount → Vector3 Rational) :
    RayBox → Type 1 where
  /-- The current original rectangle is either retained with its own census or omitted. -/
  | leaf {box : RayBox} (entry : Option (GridCell equation partition orders points box)) : TargetCover
      equation partition orders points box
  /-- The four actual child rectangles retain their own independent continuations. -/
  | split {box : RayBox} (lowerLeft : TargetCover equation partition orders points (child box false false))
      (lowerRight : TargetCover equation partition orders points (child box true false))
      (upperLeft : TargetCover equation partition orders points (child box false true))
      (upperRight : TargetCover equation partition orders points (child box true true)) :
      TargetCover equation partition orders points box

namespace TargetCover

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
variable {equation : Sparse Rational 3} {ambient : Box} {partition : ambient.Partition}
variable {gluing : Gluing owner} {orders : VectorData (LinkOrder owner) vertexCount}
variable {points : Fin vertexCount → Vector3 Rational} {box : RayBox}

/-- Fold original retained leaves without materializing their refinements. -/
public def sum (read : (box : RayBox) → Option (GridCell equation partition orders points box) → Rational) :
    {box : RayBox} → TargetCover equation partition orders points box → Rational
  | box, .leaf entry => read box entry
  | _, .split ll lr ul ur => sum read ll + sum read lr + sum read ul + sum read ur

/-- Combine two leaf readings that disjointly recover one conserved geometric reading.

The child identity applies to the actual ordered four quadrants of
every retained rectangle. No uniform level is supplied to the fold.
-/
public theorem sum_add_eq (cover : TargetCover equation partition orders points box)
    (left right : (cell : RayBox) → Option (GridCell equation partition orders points cell) → Rational)
    (read : RayBox → Rational)
    (leaves : ∀ cell entry, left cell entry + right cell entry = read cell)
    (quadrants : ∀ cell, read cell = read (child cell false false) + read (child cell true false) +
      read (child cell false true) + read (child cell true true)) :
    cover.sum left + cover.sum right = read box := by
  induction cover with
  | leaf entry => exact leaves _ entry
  | @split cell ll lr ul ur hl hr hu hv =>
    change (ll.sum left + lr.sum left + ul.sum left + ur.sum left) +
      (ll.sum right + lr.sum right + ul.sum right + ur.sum right) = read cell
    rw [quadrants cell, ← hl, ← hr, ← hu, ← hv]
    ring1

/-- A complete uniform level at this depth refines every leaf in the retained cover. -/
public def depth : {box : RayBox} → TargetCover equation partition orders points box → Nat
  | _, .leaf _ => 0
  | _, .split ll lr ul ur => max (max ll.depth lr.depth) (max ul.depth ur.depth) + 1

/-- A retained or omitted original rectangle has no extra subdivision depth. -/
public theorem depth_leaf (entry : Option (GridCell equation partition orders points box)) :
    (TargetCover.leaf entry).depth = 0 := (rfl)

/-- A split adds one to the largest depth of its four original quadrants. -/
public theorem depth_split (lowerLeft : TargetCover equation partition orders points (child box false false))
    (lowerRight : TargetCover equation partition orders points (child box true false))
    (upperLeft : TargetCover equation partition orders points (child box false true))
    (upperRight : TargetCover equation partition orders points (child box true true)) :
    (TargetCover.split lowerLeft lowerRight upperLeft upperRight).depth =
      max (max lowerLeft.depth lowerRight.depth) (max upperLeft.depth upperRight.depth) + 1 := (rfl)

/-- The area contributed by every original retained or omitted rectangle. -/
public def content (cover : TargetCover equation partition orders points box) : Rational :=
  cover.sum fun cell _ => boxContent cell

/-- The actual mixed-depth leaves recover the full original target area exactly. -/
public theorem content_eq (cover : TargetCover equation partition orders points box) :
    cover.content = boxContent box := by
  induction cover with
  | leaf entry => rfl
  | @split cell ll lr ul ur hl hr hu hv =>
    change ll.content + lr.content + ul.content + ur.content = boxContent cell
    rw [hl, hr, hu, hv, child_content, child_content, child_content, child_content]
    rw [show boxContent cell / 4 + boxContent cell / 4 + boxContent cell / 4 + boxContent cell / 4 =
      (boxContent cell / 4) * 4 by ring1]
    exact Fraction.Field.div_mul_cancel_of_ne _ _ (by decide +kernel)

/-- The omitted content sums only the actual absent inverse leaves. -/
public def omittedContent (cover : TargetCover equation partition orders points box) : Rational :=
  cover.sum fun cell entry => match entry with
    | none => boxContent cell
    | some _ => 0

/-- The same projective weights on retained inverse leaves, in their original mixed-depth order. -/
public def retainedWeight (cover : TargetCover equation partition orders points box)
    (period : QuarterPeriod.Quadrature) : Rational :=
  cover.sum fun cell entry => match entry with
    | none => 0
    | some _ => CellBank.targetWeight cell period

/-- The weighted signed census uses the original ambient-leaf counts of each accepted cell. -/
public def countSource (cover : TargetCover equation partition orders points box)
    (period : QuarterPeriod.Quadrature) : Rational :=
  cover.sum fun cell entry => match entry with
    | none => 0
    | some saved => (sumFin fun leaf => (saved.bank.leafCount leaf : Rational)) * CellBank.targetWeight cell period

/-- The exact original weighted census equals Euler times the weights of precisely the accepted cells. -/
public theorem countSource_eq_euler_mul_retained (cover : TargetCover equation partition orders points box)
    (surface : Manifold gluing orders) (period : QuarterPeriod.Quadrature) :
    cover.countSource period = (owner.eulerCharacteristic : Rational) * cover.retainedWeight period := by
  induction cover with
  | leaf entry =>
    cases entry with
    | none => exact (Fraction.Field.mul_zero_direct _).symm
    | some saved =>
      change (sumFin fun leaf => (saved.bank.leafCount leaf : Rational)) * _ = _
      rw [saved.bank.leafCounts_eq_count, saved.countEvidence.euler surface]
      rfl
  | split ll lr ul ur hl hr hu hv =>
    change ll.countSource period + lr.countSource period + ul.countSource period + ur.countSource period =
      _ * (ll.retainedWeight period + lr.retainedWeight period + ul.retainedWeight period + ur.retainedWeight period)
    rw [hl, hr, hu, hv]
    ring1

/-- Only accepted original leaves need the coarse-to-fine retagging allowance. -/
public def retagAllowance (cover : TargetCover equation partition orders points box)
    (period : QuarterPeriod.Quadrature) : Rational :=
  cover.sum fun cell entry => match entry with
    | none => 0
    | some _ => DyadicGrid.refinementAllowance cell period

/-- Compute the largest sum of side widths among the actual accepted target rectangles. -/
public def acceptedWidth : {box : RayBox} → TargetCover equation partition orders points box → Rational
  | _, .leaf none => 0
  | box, .leaf (some _) => box.widthX + box.widthY
  | _, .split ll lr ul ur => max (max ll.acceptedWidth lr.acceptedWidth) (max ul.acceptedWidth ur.acceptedWidth)

/-- The retagging charge is paid by the measured width of accepted leaves times the original target content.

Every accepted occurrence uses its own certified inverse cell. Omitted
leaves contribute zero to this bound and keep their separate charge.
-/
public theorem retagAllowance_le_acceptedWidth (cover : TargetCover equation partition orders points box)
    (period : QuarterPeriod.Quadrature) :
    cover.retagAllowance period ≤ 28 * cover.acceptedWidth * boxContent box := by
  induction cover with
  | @leaf cell entry =>
    cases entry with
    | none =>
      change (0 : Rational) ≤ 28 * 0 * boxContent cell
      rw [Fraction.Field.mul_zero_direct, Fraction.Field.zero_mul_direct]
    | some saved => exact DyadicGrid.refinementAllowance_le_width cell period (Basic.le_refl _)
  | @split cell ll lr ul ur hl hr hu hv =>
    let width := (TargetCover.split ll lr ul ur).acceptedWidth
    let low := max ll.acceptedWidth lr.acceptedWidth
    let high := max ul.acceptedWidth ur.acceptedWidth
    have left : low ≤ width := Basic.le_max_left _ _
    have up : high ≤ width := Basic.le_max_right _ _
    have scaled (part : RayBox) {localWidth : Rational} (bounded : localWidth ≤ width) :
        28 * localWidth * boxContent part ≤ 28 * width * boxContent part :=
      Arithmetic.mul_le_mul_of_nonneg_right_direct (Arithmetic.mul_le_mul_of_nonneg_left_direct bounded
        (by decide +kernel)) (boxContent_nonneg part)
    have bottomLeft := hl.trans (scaled _ ((Basic.le_max_left _ _).trans left))
    have bottomRight := hr.trans (scaled _ ((Basic.le_max_right _ _).trans left))
    have upperLeft := hu.trans (scaled _ ((Basic.le_max_left _ _).trans up))
    have upperRight := hv.trans (scaled _ ((Basic.le_max_right _ _).trans up))
    have added := Arithmetic.add_le_add_direct
      (Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct bottomLeft bottomRight) upperLeft) upperRight
    refine added.trans_eq ?_
    rw [child_content, child_content, child_content, child_content]
    calc
      _ = 28 * width * (boxContent cell / 4 * 4) := by ring1
      _ = _ := by rw [Fraction.Field.div_mul_cancel_of_ne _ _ (by decide +kernel)]

/-- Pay accepted leaf retagging and missing fine mass with the actual retained leaf geometry. -/
public def allowance (cover : TargetCover equation partition orders points box)
    (period : QuarterPeriod.Quadrature) : Rational :=
  cover.sum fun cell entry => match entry with
    | none => 2 * boxContent cell / period.fullTurnDenominator
    | some _ => DyadicGrid.refinementAllowance cell period

/-- The budget pays the exact omitted content once, independently of how deep its hypothetical refinement is. -/
public theorem allowance_eq (cover : TargetCover equation partition orders points box)
    (period : QuarterPeriod.Quadrature) :
    cover.allowance period = cover.retagAllowance period + 2 * cover.omittedContent / period.fullTurnDenominator := by
  induction cover with
  | @leaf cell entry =>
    cases entry with
    | none => exact (Fraction.Field.zero_add _).symm
    | some saved =>
      change DyadicGrid.refinementAllowance cell period =
        DyadicGrid.refinementAllowance cell period + 2 * 0 / period.fullTurnDenominator
      rw [Fraction.Field.mul_zero_direct, Fraction.Field.zero_div_direct, _root_.add_zero]
  | split ll lr ul ur hl hr hu hv =>
    change ll.allowance period + lr.allowance period + ul.allowance period + ur.allowance period =
      (ll.retagAllowance period + lr.retagAllowance period + ul.retagAllowance period + ur.retagAllowance period) +
      2 * (ll.omittedContent + lr.omittedContent + ul.omittedContent + ur.omittedContent) / period.fullTurnDenominator
    rw [hl, hr, hu, hv]
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1

/-- Compare the retained weights with their common finer level using only the mixed-depth budget.

The complete uniform level appears only in the comparison statement.
The retained count and allowance are evaluated solely on the displayed
mixed-depth leaves, including the explicitly omitted ones.
-/
public theorem abs_retainedWeight_sub_fine_le (cover : TargetCover equation partition orders points box)
    (fine : Nat) (enough : cover.depth ≤ fine) (period : QuarterPeriod.Quadrature)
    (bounded : ∀ p : Point Rational, box.Contains ⟨p.x, p.y⟩ → Fraction.abs p.x ≤ 1 ∧ Fraction.abs p.y ≤ 1) :
    Fraction.abs (cover.retainedWeight period - DyadicGrid.targetWeight fine box period) ≤ cover.allowance period := by
  induction cover generalizing fine with
  | @leaf cell entry =>
    cases entry with
    | none =>
      have limits := DyadicGrid.targetWeight_bounds fine cell period
      change Fraction.abs (0 - DyadicGrid.targetWeight fine cell period) ≤ _
      rw [show (0 : Rational) - DyadicGrid.targetWeight fine cell period =
        -DyadicGrid.targetWeight fine cell period by ring1, Bounds.Abs.abs_neg_direct,
        Bounds.Abs.abs_of_nonnegative limits.1]
      exact limits.2
    | some saved => exact DyadicGrid.abs_targetWeight_sub_refined_le fine cell period bounded
  | @split cell ll lr ul ur hl hr hu hv =>
    cases fine with
    | zero => exact False.elim (Nat.not_succ_le_zero _ enough)
    | succ fine =>
      have childBound : max (max ll.depth lr.depth) (max ul.depth ur.depth) ≤ fine := Nat.le_of_succ_le_succ enough
      have boundLower := (Purelib.Data.Nat.Order.le_max_left _ _).trans childBound
      have boundUpper := (Purelib.Data.Nat.Order.le_max_right _ _).trans childBound
      have lowerLeft := hl fine ((Purelib.Data.Nat.Order.le_max_left _ _).trans boundLower) (fun p inside =>
        bounded p ((child_refines cell false false).contains inside))
      have lowerRight := hr fine ((Purelib.Data.Nat.Order.le_max_right _ _).trans boundLower) (fun p inside =>
        bounded p ((child_refines cell true false).contains inside))
      have upperLeft := hu fine ((Purelib.Data.Nat.Order.le_max_left _ _).trans boundUpper) (fun p inside =>
        bounded p ((child_refines cell false true).contains inside))
      have upperRight := hv fine ((Purelib.Data.Nat.Order.le_max_right _ _).trans boundUpper) (fun p inside =>
        bounded p ((child_refines cell true true).contains inside))
      let first := DyadicGrid.targetWeight fine (child cell false false) period
      let second := DyadicGrid.targetWeight fine (child cell true false) period
      let third := DyadicGrid.targetWeight fine (child cell false true) period
      let fourth := DyadicGrid.targetWeight fine (child cell true true) period
      rw [DyadicGrid.targetWeight_succ]
      change Fraction.abs ((ll.retainedWeight period + lr.retainedWeight period + ul.retainedWeight period +
        ur.retainedWeight period) - (first + second + third + fourth)) ≤ _
      rw [show (ll.retainedWeight period + lr.retainedWeight period + ul.retainedWeight period +
          ur.retainedWeight period) - (first + second + third + fourth) =
          (ll.retainedWeight period - first) + (lr.retainedWeight period - second) +
            (ul.retainedWeight period - third) + (ur.retainedWeight period - fourth) by ring1]
      refine (Bounds.Abs.abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct ?_ upperRight)
      refine (Bounds.Abs.abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct ?_ upperLeft)
      exact (Bounds.Abs.abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct lowerLeft lowerRight)

/-- The actual mixed-depth inverse census approximates Euler times a common fine target reading. -/
public theorem abs_countSource_sub_fine_euler_le (cover : TargetCover equation partition orders points box)
    (surface : Manifold gluing orders) (fine : Nat) (enough : cover.depth ≤ fine) (period : QuarterPeriod.Quadrature)
    (bounded : ∀ p : Point Rational, box.Contains ⟨p.x, p.y⟩ → Fraction.abs p.x ≤ 1 ∧ Fraction.abs p.y ≤ 1) :
    Fraction.abs (cover.countSource period - (owner.eulerCharacteristic : Rational) *
      DyadicGrid.targetWeight fine box period) ≤
      Fraction.abs (owner.eulerCharacteristic : Rational) * cover.allowance period := by
  let euler : Rational := owner.eulerCharacteristic
  let fineWeight := DyadicGrid.targetWeight fine box period
  rw [cover.countSource_eq_euler_mul_retained surface period,
    show euler * cover.retainedWeight period - euler * fineWeight =
      euler * (cover.retainedWeight period - fineWeight) by ring1, Bounds.Abs.abs_mul_direct]
  exact Arithmetic.mul_le_mul_of_nonneg_left_direct (cover.abs_retainedWeight_sub_fine_le fine enough period bounded)
    (Arithmetic.abs_nonneg_direct euler)

end TargetCover

end Purelib.Geometry.Surfaces.Implicit.GaussMap.Census.Named
