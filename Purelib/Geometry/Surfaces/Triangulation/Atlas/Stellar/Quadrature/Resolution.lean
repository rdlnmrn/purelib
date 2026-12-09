module

public import Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Quadrature.Refinement
public import Purelib.Approximation.Rational.Geometric.Search
public import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Geometric.Refinement
import Purelib.Algebra.FiniteSum.Fin.Rational
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Data.Gaussian.RationalEmbedding
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Bounds.Square
import Purelib.Data.Rat.Dyadic
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring
public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Uniform.Outer
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Uniform.Grid
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Boundary.Signed
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Fin.Product.Code

open Purelib.Data.Rat.Geometric.QuarterRadius
/-! # Finite resolution error of the actual radial-square quadrature -/

namespace Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Triangle

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs
open Purelib.Algebra.FiniteSum.Fin
open Purelib.Algebra.FiniteSum.Fin.Rational (sum_constant sumFin_two_constant)
open Purelib.Algebra.FiniteSum.Rational.Order.IndexedBudget (sumFin_le)
open Purelib.Approximation.Rational
open Purelib.Data.Gaussian.RationalEmbedding (realPoint realPoint_sub normSq_realPoint)
open Purelib.Geometry.Plane (Point)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List.OfFn
open Purelib.Data.Fin
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged

/-- The unit-square admission used by the radial-square quadrature. -/
public abbrev UnitPoint := { point : Point Rational // 0 ≤ point.x ∧ point.x ≤ 1 ∧ 0 ≤ point.y ∧ point.y ≤ 1 }

/-- The actual density and radial factor at an admitted square point.

The independent constant affine determinant is retained in the triangle's
quadrature. Only the variable radial factor multiplies this tag value.
-/
@[expose] public def radialSource (triangle : Triangle)
    (density : ∀ point, triangle.Contains point → Rational) (point : UnitPoint) : Rational :=
  point.val.x * density (triangle.radialPoint point.val)
    (triangle.radialPoint_contains point.val ⟨point.property.1, point.property.2.1⟩ point.property.2.2)

/-- The Chebyshev distance of the two original coordinate tags. -/
@[expose] public def coordinateDistance (first last : Point Rational) : Rational :=
  max (Fraction.abs (first.x - last.x)) (Fraction.abs (first.y - last.y))

/-- Retain an original square tag inside its closed unit domain. -/
private def gridPoint {count : Nat} (i j : Fin (count + 1)) : UnitPoint :=
  ⟨⟨midpoint i, midpoint j⟩, (midpoint_inside i).1, (midpoint_inside i).2, midpoint_inside j⟩

/-- Reindex an original interval as two ordered children of its doubled grid. -/
private def childIndex {count : Nat} (index : Fin (count + 1)) (side : Fin 2) : Fin (2 * count + 1 + 1) :=
  Fin.cast (by omega0) (Fin.mkDivMod index side)

/-- Replace the doubled index order by the same original interval and child positions. -/
private theorem sum_refined {count : Nat} (values : Fin (2 * count + 1 + 1) → Rational) :
    sumFin values = sumFin (fun index : Fin (count + 1) =>
      sumFin (fun side : Fin 2 => values (childIndex index side))) := by
  have size : (count + 1) * 2 = 2 * count + 1 + 1 := by omega0
  exact (sumFin_cast size values).symm.trans
    (sumFin_product (count + 1) 2 (fun index => values (Fin.cast size index)))

/-- Reindex a tensor grid by its original cells and the four ordered child offsets. -/
private theorem square_sum_refined {count : Nat}
    (values : Fin (2 * count + 1 + 1) → Fin (2 * count + 1 + 1) → Rational) :
    sumFin (fun i => sumFin (values i)) =
      sumFin (fun i : Fin (count + 1) => sumFin (fun j : Fin (count + 1) =>
        sumFin (fun u : Fin 2 => sumFin (fun v : Fin 2 => values (childIndex i u) (childIndex j v))))) := by
  rw [sum_refined]
  apply sumFin_congr
  intro i
  calc
    _ = sumFin (fun u : Fin 2 => sumFin (fun j : Fin (count + 1) =>
        sumFin (fun v : Fin 2 => values (childIndex i u) (childIndex j v)))) :=
      sumFin_congr fun u => sum_refined _
    _ = _ := sumFin_swap _

/-- The positive denominator of the local comparison is the number of old axis intervals. -/
private theorem size_positive (count : Nat) : 0 < ((count + 1 : Nat) : Rational) :=
  Fraction.Cast.Order.natCast_pos_direct (Nat.zero_lt_succ count)

/-- The doubled grid has exactly twice as many intervals on each axis. -/
private theorem size_double (count : Nat) :
    ((2 * count + 1 + 1 : Nat) : Rational) = 2 * ((count + 1 : Nat) : Rational) := by
  rw [show 2 * count + 1 + 1 = 2 * (count + 1) by omega0, Fraction.Cast.natCast_mul_direct]
  rfl

/-- Parent and child tag coordinates differ by only one quarter of the parent interval width. -/
private theorem midpoint_child_close {count : Nat} (i : Fin (count + 1)) (u : Fin 2) :
    Fraction.abs (midpoint (childIndex i u) - midpoint i) ≤ 1 / ((count + 1 : Nat) : Rational) := by
  let size := ((count + 1 : Nat) : Rational)
  have positive : 0 < size := size_positive count
  have fourPositive : 0 < 4 * size := Arithmetic.mul_pos_direct (by decide) positive
  have parentDenominator : ((2 * (count + 1) : Nat) : Rational) = 2 * size :=
    Fraction.Cast.natCast_mul_direct _ _
  have childDenominator : ((2 * (2 * count + 1 + 1) : Nat) : Rational) = 4 * size := by
    rw [Fraction.Cast.natCast_mul_direct, size_double]
    ring1
  have castNumerator (index : Nat) : ((2 * index + 1 : Nat) : Rational) = 2 * (index : Rational) + 1 := by
    rw [Fraction.Cast.natCast_add_direct, Fraction.Cast.natCast_mul_direct]
    rfl
  have cornerIndex : (((childIndex i u).val : Nat) : Rational) = 2 * (i.val : Rational) + u.val := by
    change ((2 * i.val + u.val : Nat) : Rational) = _
    rw [Fraction.Cast.natCast_add_direct, Fraction.Cast.natCast_mul_direct]
    rfl
  have difference : (midpoint (childIndex i u) - midpoint i) * (4 * size) = 2 * (u.val : Rational) - 1 := by
    unfold midpoint
    rw [childDenominator, parentDenominator, castNumerator, castNumerator, cornerIndex]
    have doubled : (4 : Rational) * size = (2 * size) * 2 := by ring1
    rw [show
      ((2 * (2 * (i.val : Rational) + u.val) + 1) / (4 * size) - (2 * (i.val : Rational) + 1) / (2 * size)) *
          (4 * size) =
        ((2 * (2 * (i.val : Rational) + u.val) + 1) / (4 * size)) * (4 * size) -
          ((2 * (i.val : Rational) + 1) / (2 * size)) * (4 * size) by ring1]
    rw [Fraction.Field.div_mul_cancel_of_ne _ _ fourPositive.ne']
    rw [doubled, ← Fraction.Field.mul_assoc, Fraction.Field.div_mul_cancel_of_ne _ _
      (Arithmetic.mul_pos_direct (by decide) positive).ne']
    ring1
  have scaled : Fraction.abs (midpoint (childIndex i u) - midpoint i) * (4 * size) = 1 := by
    have factor := abs_mul_direct (midpoint (childIndex i u) - midpoint i) (4 * size)
    rw [abs_of_nonnegative fourPositive.le, difference] at factor
    rw [← factor]
    have cases : u = 0 ∨ u = 1 := (by decide +kernel : ∀ bit : Fin 2, bit = 0 ∨ bit = 1) u
    rcases cases with rfl | rfl <;> decide
  have exactValue : Fraction.abs (midpoint (childIndex i u) - midpoint i) = 1 / (4 * size) := by
    apply Fraction.Field.mul_right_cancel_of_ne fourPositive.ne'
    exact scaled.trans (Fraction.Field.div_mul_cancel_of_ne _ _ fourPositive.ne').symm
  rw [exactValue]
  exact Field.div_le_div_of_nonneg_left_direct (by decide) positive (by
    calc
      size = 1 * size := (Fraction.Field.one_mul _).symm
      _ ≤ 4 * size := Arithmetic.mul_le_mul_of_nonneg_right_direct (by decide) positive.le)

/-- The two actual square tags in a dyadic child and its parent have a common coordinate bound. -/
private theorem gridPoint_close {count : Nat} (i j : Fin (count + 1)) (u v : Fin 2) :
    coordinateDistance (gridPoint (childIndex i u) (childIndex j v)).val (gridPoint i j).val ≤
      1 / ((count + 1 : Nat) : Rational) :=
  Basic.max_le (midpoint_child_close i u) (midpoint_child_close j v)

/-- Pass a common pointwise absolute bound to the same finite sum. -/
private theorem abs_sum_le {count : Nat} (values : Fin count → Rational) (radius : Rational)
    (paid : ∀ index, Fraction.abs (values index) ≤ radius) :
    Fraction.abs (sumFin values) ≤ (count : Rational) * radius := by
  change max (sumFin values) (-(sumFin values)) ≤ _
  rw [← sumFin_neg, ← sum_constant]
  exact Basic.max_le (sumFin_le fun i => (Basic.le_max_left _ _).trans (paid i))
    (sumFin_le fun i => (Basic.le_max_right _ _).trans (paid i))

/-- The original square-grid content is positive. -/
private theorem weight_nonnegative (count : Nat) : 0 ≤ gridWeight count :=
  Field.div_nonneg_direct (by decide) (Arithmetic.sq_nonneg_direct _)

/-- The doubled grid has one quarter of the original sample weight. -/
private theorem weight_refined (count : Nat) : gridWeight count = 4 * gridWeight (2 * count + 1) := by
  let n := ((count + 1 : Nat) : Rational)
  have positive := size_positive count
  have squareNonzero : n ^ 2 ≠ 0 := (Arithmetic.pow_pos_direct positive 2).ne'
  have doubledNonzero : (2 * n) ^ 2 ≠ 0 :=
    (Arithmetic.pow_pos_direct (Arithmetic.mul_pos_direct (by decide) positive) 2).ne'
  unfold gridWeight
  rw [size_double]
  change 1 / n ^ 2 = (4 : Rational) * (1 / (2 * n) ^ 2)
  apply Fraction.Field.mul_right_cancel_of_ne doubledNonzero
  calc
    (1 / n ^ 2) * (2 * n) ^ 2 = ((1 / n ^ 2) * n ^ 2) * 4 := by ring1
    _ = 4 := by rw [Fraction.Field.div_mul_cancel_of_ne _ _ squareNonzero, Fraction.Field.one_mul]
    _ = _ := by rw [Fraction.Field.mul_assoc, Fraction.Field.div_mul_cancel_of_ne _ _ doubledNonzero,
      Fraction.Field.mul_one_direct]

/-- Summing pointwise differences on a bounded product gives the difference of its two totals. -/
private theorem sum_product_sub {n m : Nat} (first last : Fin n → Fin m → Rational) :
    sumFin (fun i => sumFin (fun j => first i j - last i j)) =
      sumFin (fun i => sumFin (first i)) - sumFin (fun i => sumFin (last i)) :=
  (sumFin_congr fun i => sumFin_sub (first i) (last i)).trans
    (sumFin_sub (fun i => sumFin (first i)) (fun i => sumFin (last i)))

/-- Repeat one original parent tag across the four offsets without changing its total weight. -/
private theorem subtract_in_cell (values : Fin 2 → Fin 2 → Rational) (parent : Rational) :
    sumFin (fun i => sumFin (fun j => values i j - parent)) =
      sumFin (fun i => sumFin (values i)) - 4 * parent := by
  rw [sum_product_sub, sumFin_two_constant, sumFin_two_constant]
  ring1

/-- The refined sample discrepancy uses the original parent weights. -/
private theorem sum_error {count : Nat}
    (coarse : Fin (count + 1) → Fin (count + 1) → Rational)
    (fine : Fin (2 * count + 1 + 1) → Fin (2 * count + 1 + 1) → Rational) :
    sumFin (fun i => sumFin (fun j => sumFin (fun u => sumFin (fun v =>
      fine (childIndex i u) (childIndex j v) - coarse i j)))) =
      sumFin (fun i => sumFin (fine i)) - 4 * sumFin (fun i => sumFin (coarse i)) := by
  let grouped i j := sumFin (fun u : Fin 2 => sumFin (fun v : Fin 2 => fine (childIndex i u) (childIndex j v)))
  have originalScale :
      sumFin (fun i => sumFin (fun j => 4 * coarse i j)) =
        4 * sumFin (fun i => sumFin (coarse i)) :=
    (sumFin_congr fun i => sumFin_mul_left 4 (coarse i)).trans (sumFin_mul_left 4 _)
  calc
    _ = sumFin (fun i => sumFin (fun j => grouped i j - 4 * coarse i j)) :=
      sumFin_congr fun i => sumFin_congr fun j =>
        subtract_in_cell (fun u v => fine (childIndex i u) (childIndex j v)) (coarse i j)
    _ = sumFin (fun i => sumFin (grouped i)) - sumFin (fun i => sumFin (fun j => 4 * coarse i j)) :=
      sum_product_sub grouped (fun i j => 4 * coarse i j)
    _ = _ := by rw [← square_sum_refined fine, originalScale]

/-- All densities on the same original bounded square share the same midpoint content. -/
private def squareReading (count : Nat) (source : UnitPoint → Rational) : Rational :=
  gridWeight count *
    sumFin (fun i : Fin (count + 1) => sumFin (fun j : Fin (count + 1) => source (gridPoint i j)))

/-- Adjacent midpoint rules reuse the same original unit-square cells and exact contents. -/
private theorem squareReading_adjacent (count : Nat) (source : UnitPoint → Rational)
    (slope : Rational) (slopeNonnegative : 0 ≤ slope)
    (secant : ∀ first last : UnitPoint, Fraction.abs (source first - source last) ≤
        slope * coordinateDistance first.val last.val) :
    Fraction.abs (squareReading (2 * count + 1) source - squareReading count source) ≤
      slope * (1 / ((count + 1 : Nat) : Rational)) := by
  let coarse (i j : Fin (count + 1)) := source (gridPoint i j)
  let fine (i j : Fin (2 * count + 1 + 1)) := source (gridPoint i j)
  let scale := gridWeight (2 * count + 1)
  let errors (i j : Fin (count + 1)) (u v : Fin 2) :=
    fine (childIndex i u) (childIndex j v) - coarse i j
  let whole := sumFin (fun i => sumFin (fun j => sumFin (fun u => sumFin (errors i j u))))
  let radius := slope * (1 / ((count + 1 : Nat) : Rational))
  have comparison : squareReading (2 * count + 1) source - squareReading count source = scale * whole := by
    change scale * sumFin (fun i => sumFin (fine i)) -
      gridWeight count * sumFin (fun i => sumFin (coarse i)) = _
    have split : whole = sumFin (fun i => sumFin (fine i)) - 4 * sumFin (fun i => sumFin (coarse i)) :=
      sum_error coarse fine
    rw [weight_refined, split]
    change scale * _ - 4 * scale * _ = _
    ring1
  have pointPaid (i j : Fin (count + 1)) (u v : Fin 2) : Fraction.abs (errors i j u v) ≤ radius :=
    (secant (gridPoint (childIndex i u) (childIndex j v)) (gridPoint i j)).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct (gridPoint_close i j u v) slopeNonnegative)
  let n := ((count + 1 : Nat) : Rational)
  have cellPaid (i j : Fin (count + 1)) :
      Fraction.abs (sumFin (fun u : Fin 2 => sumFin (errors i j u))) ≤ 2 * (2 * radius) :=
    abs_sum_le (fun u : Fin 2 => sumFin (errors i j u)) (2 * radius)
      (fun u => abs_sum_le (errors i j u) radius (pointPaid i j u))
  have rowPaid (i : Fin (count + 1)) :
      Fraction.abs (sumFin (fun j : Fin (count + 1) => sumFin (fun u : Fin 2 => sumFin (errors i j u)))) ≤
        n * (2 * (2 * radius)) :=
    abs_sum_le (fun j : Fin (count + 1) => sumFin (fun u : Fin 2 => sumFin (errors i j u)))
      (2 * (2 * radius)) (cellPaid i)
  have last : Fraction.abs whole ≤ n * (n * (2 * (2 * radius))) :=
    abs_sum_le (fun i : Fin (count + 1) => sumFin (fun j : Fin (count + 1) =>
      sumFin (fun u : Fin 2 => sumFin (errors i j u)))) (n * (2 * (2 * radius))) rowPaid
  have totalPaid : Fraction.abs whole ≤ (2 * n) ^ 2 * radius := last.trans_eq (by ring1)
  have nonnegative : 0 ≤ scale := weight_nonnegative (2 * count + 1)
  rw [comparison, abs_mul_direct, abs_of_nonnegative nonnegative]
  apply (Arithmetic.mul_le_mul_of_nonneg_left_direct totalPaid nonnegative).trans_eq
  have positive : 0 < n := size_positive count
  have nonzero := (Arithmetic.pow_pos_direct (Arithmetic.mul_pos_direct (by decide : (0 : Rational) < 2) positive)
    2).ne'
  have paidScale : scale * (2 * n) ^ 2 = 1 := by
    dsimp only [scale, gridWeight]
    rw [size_double]
    exact Fraction.Field.div_mul_cancel_of_ne _ _ nonzero
  calc
    _ = (scale * (2 * n) ^ 2) * radius := by ring1
    _ = _ := by rw [paidScale, Fraction.Field.one_mul]

/-- The actual quadrature contains the same square reading with its original affine determinant. -/
private theorem square_readback (triangle : Triangle) (count : Nat)
    (density : ∀ point, triangle.Contains point → Rational) :
    triangle.quadrature count density = triangle.doubleArea * squareReading count (triangle.radialSource density) := by
  let entries := sumFin (fun i : Fin (count + 1) => sumFin (fun j : Fin (count + 1) =>
    triangle.radialSource density (gridPoint i j)))
  change (gridWeight count * triangle.doubleArea) * entries = triangle.doubleArea * (gridWeight count * entries)
  ring1

/-- Exact midpoint readings agree up to the prescribed radial-source secant after doubling.

Both readings use the same geometric cell and same original density.
The common refinement pairs each new tag with its old square cell.
-/
public theorem quadrature_adjacent_abs_le (triangle : Triangle) (count : Nat)
    (density : ∀ point, triangle.Contains point → Rational) (slope : Rational) (slopeNonnegative : 0 ≤ slope)
    (secant : ∀ first last : UnitPoint,
      Fraction.abs (triangle.radialSource density first - triangle.radialSource density last) ≤
        slope * coordinateDistance first.val last.val) :
    Fraction.abs (triangle.quadrature (2 * count + 1) density - triangle.quadrature count density) ≤
      triangle.doubleArea * (slope * (1 / ((count + 1 : Nat) : Rational))) := by
  rw [square_readback, square_readback]
  let first := squareReading (2 * count + 1) (triangle.radialSource density)
  let last := squareReading count (triangle.radialSource density)
  change Fraction.abs (triangle.doubleArea * first - triangle.doubleArea * last) ≤ _
  rw [show triangle.doubleArea * first - triangle.doubleArea * last = triangle.doubleArea * (first - last) by ring1,
    abs_mul_direct, abs_of_nonnegative triangle.doubleArea_positive.le]
  exact Arithmetic.mul_le_mul_of_nonneg_left_direct
    (squareReading_adjacent count (triangle.radialSource density) slope slopeNonnegative secant)
    triangle.doubleArea_positive.le

/-- The original midpoint rule at this resolution uses `2 ^ depth` intervals on each axis. -/
@[expose] public def resolutionCount (depth : Nat) : Nat := 2 ^ depth - 1

/-- Dyadic refinement uses the exact doubling of the original square grid. -/
public theorem resolutionCount_succ (depth : Nat) :
    resolutionCount (depth + 1) = 2 * resolutionCount depth + 1 := by
  have positive : 0 < 2 ^ depth := Nat.pow_pos (by decide : 0 < 2)
  unfold resolutionCount
  rw [Nat.pow_succ]
  omega0

/-- The same axis width decays geometrically as the resolution increases. -/
public theorem resolution_width (depth : Nat) :
    1 / ((resolutionCount depth + 1 : Nat) : Rational) = (1 / 2 : Rational) ^ depth := by
  have positive : 0 < 2 ^ depth := Nat.pow_pos (by decide : 0 < 2)
  have width : resolutionCount depth + 1 = 2 ^ depth := by unfold resolutionCount; omega0
  have cast (index : Nat) : ((2 ^ index : Nat) : Rational) = (2 : Rational) ^ index := by
    induction index with
    | zero => rfl
    | succ index ih =>
      rw [Nat.pow_succ, Fraction.Cast.natCast_mul_direct, ih, pow_succ]
      rfl
  rw [width, cast]
  clear width positive
  induction depth with
  | zero => decide
  | succ depth previous =>
    exact (Dyadic.half_mul_inversePower depth).symm.trans (by rw [previous, pow_succ]; ring1)

/-- The retained positive midpoint grid count equals the corresponding dyadic grid count. -/
private theorem resolutionSize (depth : Nat) : resolutionCount depth + 1 = 2 ^ depth := by
  have positive := Nat.pow_pos (n := depth) (by decide : 0 < 2)
  unfold resolutionCount
  omega0

/-- Summing the same ordered enumeration retains the original finite sum. -/
private theorem sum_ofFn_eq {count : Nat} (value : Fin count → Rational) :
    (List.ofFn value).sum = sumFin value := by
  induction count with
  | zero => rfl
  | succ count previous =>
    rw [Basic.ofFn_succ, sumFin_succ]
    exact congrArg (fun tail => value 0 + tail) (previous (fun index => value index.succ))

/-- The actual original tagged sample remains admitted on the original whole unit square. -/
private def anchorTag (depth : Nat) (i j : Fin (2 ^ depth)) (source : Canonical → Rational) : UnitPoint :=
  let sample := Mesh.gridSample Box.unit depth i j source
  ⟨⟨sample.tag.point.re, sample.tag.point.im⟩,
    Mesh.samples_tag_inside (Mesh.uniform Box.unit depth) source sample
      (Mesh.gridSample_mem Box.unit depth i j source)⟩

/-- The original midpoint lies halfway between those two consecutive nodes. -/
private theorem midpoint_between (depth : Nat) (index : Fin (2 ^ depth)) :
    let denominator := 2 ^ depth
    let point := midpoint (Fin.cast (resolutionSize depth).symm index)
    Grid.Unit.node denominator index.castSucc ≤ point ∧ point ≤ Grid.Unit.node denominator index.succ := by
  let size := 2 ^ depth
  let n := (size : Rational)
  let i := (index.val : Rational)
  let point := midpoint (Fin.cast (resolutionSize depth).symm index)
  have sizePositive : 0 < size := Nat.pow_pos (by decide)
  have nPositive : 0 < n := Fraction.Cast.Order.natCast_pos_direct sizePositive
  have scaled : point * n = i + 1 / 2 := by
    have twice : 2 * (1 / 2 : Rational) = 1 := by decide +kernel
    have twoPositive : (0 : Rational) < 2 := by decide +kernel
    have positive := Arithmetic.mul_pos_direct twoPositive nPositive
    have quotient : point = (2 * i + 1) / (2 * n) := by
      change ((2 * index.val + 1 : Nat) : Rational) /
        ((2 * (resolutionCount depth + 1) : Nat) : Rational) = _
      rw [resolutionSize, Fraction.Cast.natCast_mul_direct, Fraction.Cast.natCast_add_direct,
        Fraction.Cast.natCast_mul_direct]
      rfl
    apply Fraction.Field.mul_right_cancel_of_ne (show (2 : Rational) ≠ 0 by decide +kernel)
    calc
      _ = point * (2 * n) := by ring1
      _ = 2 * i + 1 := by rw [quotient, Fraction.Field.div_mul_cancel_of_ne _ _ positive.ne']
      _ = (i + 1 / 2) * 2 := by
        calc
          _ = 2 * i + 2 * (1 / 2) := by rw [twice]
          _ = _ := by ring1
  have low := Grid.Unit.node_scaled sizePositive index.castSucc
  have high := Grid.Unit.node_scaled sizePositive index.succ
  change Grid.Unit.node size index.castSucc * n = i at low
  change Grid.Unit.node size index.succ * n = ((index.val + 1 : Nat) : Rational) at high
  rw [Fraction.Cast.natCast_add_direct] at high
  constructor
  · apply Arithmetic.le_of_mul_le_mul_right_direct (c := n) _ nPositive
    rw [low, scaled]
    exact (show i = i + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct (Basic.le_refl i) (by decide : (0 : Rational) ≤ 1 / 2))
  · apply Arithmetic.le_of_mul_le_mul_right_direct (c := n) _ nPositive
    rw [scaled, high]
    exact Arithmetic.add_le_add_direct (Basic.le_refl i) (by decide : (1 / 2 : Rational) ≤ (1 : Nat))

/-- The actual width between those consecutive retained ordered nodes. -/
private theorem node_width (depth : Nat) (index : Fin (2 ^ depth)) :
    Grid.Unit.node (2 ^ depth) index.succ - Grid.Unit.node (2 ^ depth) index.castSucc =
      1 / (((2 ^ depth) : Nat) : Rational) := by
  have positive : 0 < 2 ^ depth := Nat.pow_pos (by decide)
  let n := ((2 ^ depth : Nat) : Rational)
  let a := Grid.Unit.node (2 ^ depth) index.castSucc
  let b := Grid.Unit.node (2 ^ depth) index.succ
  have nonzero : n ≠ 0 := (Fraction.Cast.Order.natCast_pos_direct positive).ne'
  apply Fraction.Field.mul_right_cancel_of_ne nonzero
  change (b - a) * n = (1 / n) * n
  calc
    _ = b * n - a * n := by ring1
    _ = _ := by
      unfold a b
      rw [Grid.Unit.node_scaled positive, Grid.Unit.node_scaled positive,
        Fraction.Field.div_mul_cancel_of_ne _ _ nonzero]
      change ((index.val + 1 : Nat) : Rational) - (index.val : Rational) = 1
      rw [Fraction.Cast.natCast_add_direct]
      ring1

/-- Two points inside the same original coordinate interval are at most its width apart. -/
private theorem interval_abs_sub_le {a b p q : Rational}
    (first : a ≤ p ∧ p ≤ b) (last : a ≤ q ∧ q ≤ b) : Fraction.abs (p - q) ≤ b - a := by
  change max (p - q) (-(p - q)) ≤ b - a
  rw [show -(p - q) = q - p by ring1]
  exact Basic.max_le (Arithmetic.sub_le_sub_direct first.2 last.1)
    (Arithmetic.sub_le_sub_direct last.2 first.1)

/-- Same-cell midpoint retagging changes both source coordinates by at most the original grid width. -/
private theorem sourceTag_close (depth : Nat) (i j : Fin (2 ^ depth)) (source : Canonical → Rational) :
    coordinateDistance
      (gridPoint (Fin.cast (resolutionSize depth).symm i) (Fin.cast (resolutionSize depth).symm j)).val
      (anchorTag depth i j source).val ≤ 1 / (((2 ^ depth) : Nat) : Rational) := by
  let sample := Mesh.gridSample Box.unit depth i j source
  have box := Mesh.gridSample_unit_grid depth i j source
  have lx := box.1
  have ux := box.2.1
  have ly := box.2.2.1
  have uy := box.2.2.2
  have x := interval_abs_sub_le (midpoint_between depth i)
    (show Grid.Unit.node (2 ^ depth) i.castSucc ≤ sample.tag.point.re ∧
      sample.tag.point.re ≤ Grid.Unit.node (2 ^ depth) i.succ from
      ⟨lx ▸ sample.tag.inside.1, ux ▸ sample.tag.inside.2.1⟩)
  have y := interval_abs_sub_le (midpoint_between depth j)
    (show Grid.Unit.node (2 ^ depth) j.castSucc ≤ sample.tag.point.im ∧
      sample.tag.point.im ≤ Grid.Unit.node (2 ^ depth) j.succ from
      ⟨ly ▸ sample.tag.inside.2.2.1, uy ▸ sample.tag.inside.2.2.2⟩)
  rw [node_width] at x y
  exact Basic.max_le x y

/-- Each actual original leaf retains exactly the same mass as the corresponding midpoint entry. -/
private theorem anchor_weight (depth : Nat) (i j : Fin (2 ^ depth)) (source : Canonical → Rational) :
    (Mesh.gridSample Box.unit depth i j source).weight = gridWeight (resolutionCount depth) := by
  let sample := Mesh.gridSample Box.unit depth i j source
  have box := Mesh.gridSample_unit_grid depth i j source
  change sample.weight = _
  rw [sample.weight_eq]
  change (sample.box.xUpper - sample.box.xLower) * (sample.box.yUpper - sample.box.yLower) = _
  rw [box.1, box.2.1, box.2.2.1, box.2.2.2, node_width, node_width]
  unfold gridWeight
  rw [resolutionSize, Fraction.Field.div_mul_div_direct]
  have one : (1 : Rational) * 1 = 1 := by decide +kernel
  rw [one]
  apply congrArg (fun denominator : Rational => 1 / denominator)
  ring1

/-- Compare independent actual midpoint and anchor observations over the same radial square.

Every lower-anchor sample stays in its original uniform box and retains
its exact weight. Its midpoint carries that same mass. A source secant
on the original radial chart pays the displacement, without requiring
any assumptions on a sample outside the closed square.
-/
public theorem quadrature_sub_anchor_le (triangle : Triangle) (depth : Nat)
    (density : ∀ point, triangle.Contains point → Rational) (source : Canonical → Rational)
    (observed : Mesh.Observation (Mesh.uniform Box.unit depth) source)
    (original : ∀ tag : UnitPoint, source ⟨tag.val.x, tag.val.y⟩ =
      triangle.doubleArea * triangle.radialSource density tag)
    (slope : Rational) (slopeNonnegative : 0 ≤ slope)
    (secant : ∀ first last : UnitPoint,
      Fraction.abs (triangle.radialSource density first - triangle.radialSource density last) ≤
        slope * coordinateDistance first.val last.val) :
    Fraction.abs (triangle.quadrature (resolutionCount depth) density - observed.total) ≤
      triangle.doubleArea * (slope * (1 / 2 : Rational) ^ depth) := by
  let size := 2 ^ depth
  let count := resolutionCount depth
  let a := triangle.doubleArea
  let w := gridWeight count
  let s := triangle.radialSource density
  let midpointRead (i j : Fin size) := s
    (gridPoint (Fin.cast (resolutionSize depth).symm i) (Fin.cast (resolutionSize depth).symm j))
  let anchorRead (i j : Fin size) := s (anchorTag depth i j source)
  have gridCast (i : Fin size) :
      sumFin (midpointRead i) =
        sumFin (fun j : Fin (count + 1) => s (gridPoint (Fin.cast (resolutionSize depth).symm i) j)) :=
    sumFin_cast (resolutionSize depth).symm (fun j : Fin (count + 1) =>
      s (gridPoint (Fin.cast (resolutionSize depth).symm i) j))
  have midpointTotal :
      triangle.quadrature count density = a * (w * sumFin (fun i => sumFin (midpointRead i))) := by
    rw [square_readback]
    change a * (w * sumFin (fun i : Fin (count + 1) => sumFin (fun j => s (gridPoint i j)))) = _
    apply congrArg (fun total : Rational => a * (w * total))
    calc
      _ = sumFin (fun i : Fin size => sumFin (fun j : Fin (count + 1) =>
        s (gridPoint (Fin.cast (resolutionSize depth).symm i) j))) :=
        (sumFin_cast (resolutionSize depth).symm
          (fun i : Fin (count + 1) => sumFin (fun j : Fin (count + 1) => s (gridPoint i j)))).symm
      _ = _ := sumFin_congr fun i => (gridCast i).symm
  have readSample (i j : Fin size) :
      (Mesh.gridSample Box.unit depth i j source).weighted = a * (w * anchorRead i j) := by
    let sample := Mesh.gridSample Box.unit depth i j source
    rw [Mesh.Sample.weighted, sample.value_eq, anchor_weight]
    change source ⟨(anchorTag depth i j source).val.x, (anchorTag depth i j source).val.y⟩ * w = _
    rw [original]
    unfold a anchorRead s
    ring1
  have anchorTotal : observed.total = a * (w * sumFin (fun i => sumFin (anchorRead i))) := by
    rw [observed.total_reading, ← Mesh.gridSamples_weighted_sum depth source, Mesh.gridSamples,
      Basic.map_ofFn, sum_ofFn_eq, sumFin_product]
    have positive : 0 < size := Nat.pow_pos (by decide)
    have entry (i j : Fin size) :
        (Mesh.gridSample Box.unit depth (Product.Code.first positive (Fin.mkDivMod i j))
          (Product.Code.second positive (Fin.mkDivMod i j)) source).weighted = a * (w * anchorRead i j) := by
      have code : Fin.mkDivMod i j = Product.Code.encode i j := Fin.ext rfl
      rw [code, Product.Code.first_encode, Product.Code.second_encode]
      exact readSample i j
    change sumFin (fun i : Fin size => sumFin (fun j : Fin size =>
        (Mesh.gridSample Box.unit depth (Product.Code.first positive (Fin.mkDivMod i j))
          (Product.Code.second positive (Fin.mkDivMod i j)) source).weighted)) = _
    calc
      _ = sumFin (fun i : Fin size => sumFin (fun j : Fin size => a * (w * anchorRead i j))) :=
        sumFin_congr fun i => sumFin_congr fun j => entry i j
      _ = sumFin (fun i : Fin size => a * (w * sumFin (anchorRead i))) :=
        sumFin_congr fun i =>
          (sumFin_mul_left a _).trans (congrArg (a * ·) (sumFin_mul_left w (anchorRead i)))
      _ = a * sumFin (fun i : Fin size => w * sumFin (anchorRead i)) := sumFin_mul_left a _
      _ = _ := congrArg (a * ·) (sumFin_mul_left w _)
  let width := (1 : Rational) / (size : Rational)
  let error := slope * width
  have gridError (i j : Fin size) : Fraction.abs (midpointRead i j - anchorRead i j) ≤ error :=
    (secant _ _).trans (Arithmetic.mul_le_mul_of_nonneg_left_direct (sourceTag_close depth i j source)
      slopeNonnegative)
  have summed :
      Fraction.abs (sumFin (fun i : Fin size => sumFin (fun j : Fin size =>
        midpointRead i j - anchorRead i j))) ≤ (size : Rational) * ((size : Rational) * error) :=
    abs_sum_le _ _ fun i => abs_sum_le _ _ (gridError i)
  have weightNonnegative := Arithmetic.mul_nonneg_direct triangle.doubleArea_positive.le (weight_nonnegative count)
  rw [midpointTotal, anchorTotal, show a * (w * sumFin (fun i => sumFin (midpointRead i))) -
      a * (w * sumFin (fun i => sumFin (anchorRead i))) =
      (a * w) * (sumFin (fun i => sumFin (midpointRead i)) -
        sumFin (fun i => sumFin (anchorRead i))) by ring1,
    ← sum_product_sub, abs_mul_direct, abs_of_nonnegative weightNonnegative]
  apply (Arithmetic.mul_le_mul_of_nonneg_left_direct summed weightNonnegative).trans_eq
  have squaredPositive := (Arithmetic.pow_pos_direct (size_positive count) 2).ne'
  have cancel : w * ((size : Rational) ^ 2) = 1 := by
    dsimp only [w, gridWeight, size]
    rw [← resolutionSize depth]
    exact Fraction.Field.div_mul_cancel_of_ne _ _ squaredPositive
  have step : width = (1 / 2 : Rational) ^ depth := by
    unfold width size
    rw [← resolutionSize depth]
    exact resolution_width depth
  calc
    _ = a * ((w * ((size : Rational) ^ 2)) * error) := by ring1
    _ = _ := by rw [cancel, Fraction.Field.one_mul]; unfold error; rw [step]

end Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Triangle

namespace Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Mesh

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs
open Purelib.Algebra.FiniteSum.Fin
open Purelib.Algebra.FiniteSum.Fin.Rational (sum_constant)
open Purelib.Algebra.FiniteSum.Rational.Order.IndexedBudget (sumFin_le)
open Purelib.Approximation.Rational
open Purelib.Data.Gaussian.RationalEmbedding (realPoint realPoint_sub normSq_realPoint)
open Purelib.Geometry.Plane (Point)
open Purelib.Topology.Polygon
open Purelib.Geometry.Triangles (InteriorPoint)
open Triangle (UnitPoint coordinateDistance resolutionCount resolution_width)

universe u v

variable {rootVertices rootFaces : Nat} {Ambient : Type u} {Observation : Fin rootFaces → Type v}
  {original : Stokes.Triangulation rootVertices rootFaces} {charts : Charts rootFaces Ambient Observation}
  {vertices faces : Nat} (mesh : Mesh original charts vertices faces)
  (density : ∀ face point, (charts.triangles face).Contains point → Rational)

/-- Total oriented double area of the mesh in its supplied original chart coordinates. -/
public def quadratureVolume : Rational := sumFin fun cell => (mesh.triangles cell).doubleArea

/-- The retained quadrature volume is exactly the sum of the original oriented double areas. -/
public theorem quadratureVolume_eq :
    mesh.quadratureVolume = sumFin (fun cell => (mesh.triangles cell).doubleArea) := by
  unfold quadratureVolume
  rfl

/-- Every certified current cell contributes a nonnegative volume. -/
public theorem quadratureVolume_nonnegative : 0 ≤ mesh.quadratureVolume := by
  unfold quadratureVolume
  exact (sumFin_zero (n := faces) (K := Rational)).symm ▸
    sumFin_le (fun cell => (mesh.triangles cell).doubleArea_positive.le)

/-- The constant-one rule uses exactly half the total oriented double area. -/
private theorem Quadrature.constantVolume (saved : mesh.Quadrature 0 (fun _ _ _ => 1)) :
    saved.total = mesh.quadratureVolume * (1 / 2) := by
  rw [saved.total_eq, quadratureVolume, ← sumFin_mul_right]
  apply sumFin_congr
  intro cell
  rw [saved.cells_eq, Triangle.quadrature_constant, Fraction.Field.mul_one_direct]

/-- Actual stellar insertion preserves the exact total parameter volume. -/
public theorem quadratureVolume_insert {oldFaces : Nat}
    (before : Mesh original charts vertices (oldFaces + 1)) (selected : Fin (oldFaces + 1))
    (center : InteriorPoint (before.triangles selected).first (before.triangles selected).second
      (before.triangles selected).third) :
    (before.insert selected center).quadratureVolume = before.quadratureVolume := by
  let start := before.quadrature 0 (fun _ _ _ => 1)
  let last := (before.insert selected center).quadrature 0 (fun _ _ _ => 1)
  have noChange := Quadrature.insert_total_abs_le start last (constant := 1) (radius := 0)
    (fun _ _ => by decide)
  rw [show (before.triangles selected).doubleArea * 0 = 0 by ring1] at noChange
  have first : last.total - start.total ≤ 0 := (Basic.le_max_left _ _).trans noChange
  have second : start.total - last.total ≤ 0 := by
    rw [show start.total - last.total = -(last.total - start.total) by ring1]
    exact (Basic.le_max_right _ _).trans noChange
  have same : last.total = start.total := Basic.le_antisymm _ _
    ((Arithmetic.sub_le_iff_le_add_direct.mp first).trans_eq (by ring1))
    ((Arithmetic.sub_le_iff_le_add_direct.mp second).trans_eq (by ring1))
  have numeric : ((before.insert selected center).quadratureVolume * (1 / 2)) =
      before.quadratureVolume * (1 / 2) :=
    (Quadrature.constantVolume _ last).symm.trans (same.trans (Quadrature.constantVolume _ start))
  exact Fraction.Field.mul_right_cancel_of_ne (by decide) numeric

/-- One original volume serves every compatible stellar depth in the resolution cutoff. -/
public theorem quadratureVolume_atDepth {oldFaces : Nat}
    (originalMesh : Mesh original charts vertices (oldFaces + 1)) (depth : Nat) :
    (originalMesh.atDepth depth).quadratureVolume = originalMesh.quadratureVolume := by
  induction depth with
  | zero => rw [originalMesh.atDepth_zero]
  | succ depth previous =>
    rw [originalMesh.atDepth_succ]
    exact (quadratureVolume_insert (originalMesh.atDepth depth) 0
      ((originalMesh.atDepth depth).triangles 0).centroid).trans previous

/-- Square sampling at any current cell uses the same original chart density and radial factor. -/
@[expose] public def radialSource (cell : Fin faces) : UnitPoint → Rational :=
  (mesh.triangles cell).radialSource
    (fun point inside => density (mesh.source cell) point (mesh.contained cell point inside))

/-- The actual finite resolution compares adjacent independent readings of every current cell. -/
public theorem Quadrature.resolution_adjacent_abs_le (depth : Nat)
    (first : mesh.Quadrature (resolutionCount depth) density)
    (last : mesh.Quadrature (resolutionCount (depth + 1)) density)
    (slope : Rational) (slopeNonnegative : 0 ≤ slope)
    (secant : ∀ cell (first last : UnitPoint),
      Fraction.abs (mesh.radialSource density cell first - mesh.radialSource density cell last) ≤
        slope * coordinateDistance first.val last.val) :
    Fraction.abs (last.total - first.total) ≤
      mesh.quadratureVolume * (slope * (1 / 2 : Rational) ^ depth) := by
  let budget := slope * (1 / 2 : Rational) ^ depth
  let difference := fun cell => last.cells.get cell - first.cells.get cell
  have paid (cell : Fin faces) : Fraction.abs (difference cell) ≤ (mesh.triangles cell).doubleArea * budget := by
    dsimp only [difference]
    rw [last.cells_eq, first.cells_eq, Triangle.resolutionCount_succ]
    have localBound := (mesh.triangles cell).quadrature_adjacent_abs_le (resolutionCount depth)
      (fun point inside => density (mesh.source cell) point (mesh.contained cell point inside))
      slope slopeNonnegative (secant cell)
    rw [resolution_width] at localBound
    exact localBound
  rw [last.total_eq, first.total_eq, ← sumFin_sub]
  change max (sumFin difference) (-(sumFin difference)) ≤ mesh.quadratureVolume * budget
  unfold quadratureVolume
  rw [← sumFin_mul_right, ← sumFin_neg]
  exact Basic.max_le (sumFin_le fun cell => (Basic.le_max_left _ _).trans (paid cell))
    (sumFin_le fun cell => (Basic.le_max_right _ _).trans (paid cell))

/-- The scale used for the finite resolution cutoff at any geometric mesh. -/
public def resolutionScale (slope : Rational) : Rational :=
  4 * (mesh.quadratureVolume * slope) ^ 2

/-- The same root area selects the resolution cutoff at every geometric subdivision depth. -/
public theorem resolutionScale_atDepth {oldFaces : Nat}
    (originalMesh : Mesh original charts vertices (oldFaces + 1)) (depth : Nat) (slope : Rational) :
    (originalMesh.atDepth depth).resolutionScale slope = originalMesh.resolutionScale slope := by
  unfold resolutionScale
  rw [quadratureVolume_atDepth]

/-- All later resolutions of the same mesh satisfy a geometric squared-difference bound.

The two readings retain their original density and determinant weights.
The relative step is determined entirely by the common secant bound on
the original radial-square reading in each current chart cell.
-/
public theorem Quadrature.resolution_later_sq_le {earlier later : Nat} (ordered : earlier ≤ later)
    (first : mesh.Quadrature (resolutionCount earlier) density)
    (last : mesh.Quadrature (resolutionCount later) density)
    (slope : Rational) (slopeNonnegative : 0 ≤ slope)
    (secant : ∀ cell (first last : UnitPoint),
      Fraction.abs (mesh.radialSource density cell first - mesh.radialSource density cell last) ≤
        slope * coordinateDistance first.val last.val) :
    (last.total - first.total) ^ 2 ≤ quarterRadius (mesh.resolutionScale slope) earlier := by
  let sample := fun depth => realPoint ((mesh.quadrature (resolutionCount depth) density).total)
  let scale := mesh.quadratureVolume * slope
  have scaleNonnegative : 0 ≤ scale := Arithmetic.mul_nonneg_direct mesh.quadratureVolume_nonnegative slopeNonnegative
  have adjacent (depth : Nat) :
      Purelib.Data.Gaussian.Norm.Basic.normSq (sample (depth + 1) - sample depth) ≤
        quarterRadius (scale ^ 2) depth := by
    dsimp only [sample]
    rw [realPoint_sub, normSq_realPoint]
    have error := Quadrature.resolution_adjacent_abs_le mesh density depth
      (mesh.quadrature (resolutionCount depth) density)
      (mesh.quadrature (resolutionCount (depth + 1)) density) slope slopeNonnegative secant
    have bound : Fraction.abs
        ((mesh.quadrature (resolutionCount (depth + 1)) density).total -
          (mesh.quadrature (resolutionCount depth) density).total) ≤ scale * (1 / 2 : Rational) ^ depth :=
      error.trans_eq (by dsimp only [scale]; ring1)
    have squared := Bounds.Square.sq_le_sq_of_nonneg bound (Arithmetic.abs_nonneg_direct _)
      (Arithmetic.mul_nonneg_direct scaleNonnegative (Arithmetic.pow_nonneg_direct (by decide) depth))
    rw [abs_sq_direct] at squared
    exact squared.trans_eq (by rw [quarterRadius_eq_mul_pow, ← Dyadic.half_pow_sq]; ring1)
  have laterPaid := Purelib.Approximation.Gaussian.Geometric.GeometricApproximation.later_close_of_adjacent
    sample (scale ^ 2) (Arithmetic.sq_nonneg_direct _) adjacent ordered
  have same {depth : Nat} (saved : mesh.Quadrature (resolutionCount depth) density) :
      (mesh.quadrature (resolutionCount depth) density).total = saved.total := by
    rw [saved.total_eq, (mesh.quadrature (resolutionCount depth) density).total_eq]
    exact sumFin_congr fun cell =>
      ((mesh.quadrature (resolutionCount depth) density).cells_eq cell).trans (saved.cells_eq cell).symm
  dsimp only [sample] at laterPaid
  rw [realPoint_sub, normSq_realPoint, same last, same first] at laterPaid
  exact laterPaid

/-- Choose the finite dyadic resolution before evaluating any chart density. -/
public def resolutionCutoff (slope : Rational) (start : Nat) (target : Rational) (positive : 0 < target) :
    Geometric.Search.Selection (mesh.resolutionScale slope) start target :=
  Geometric.Search.Selection.build (mesh.resolutionScale slope)
    (Arithmetic.mul_nonneg_direct (by decide) (Arithmetic.sq_nonneg_direct _)) start target positive

/-- The retained cutoff pays the request for any two later actual resolutions. -/
public theorem Quadrature.resolution_paid {earlier later start : Nat} (ordered : earlier ≤ later)
    (first : mesh.Quadrature (resolutionCount earlier) density)
    (last : mesh.Quadrature (resolutionCount later) density)
    (slope : Rational) (slopeNonnegative : 0 ≤ slope)
    (secant : ∀ cell (first last : UnitPoint),
      Fraction.abs (mesh.radialSource density cell first - mesh.radialSource density cell last) ≤
        slope * coordinateDistance first.val last.val)
    {target : Rational} (cutoff : Geometric.Search.Selection (mesh.resolutionScale slope) start target)
    (ready : cutoff.stage ≤ earlier) :
    (last.total - first.total) ^ 2 < target :=
  (Quadrature.resolution_later_sq_le mesh density ordered first last slope slopeNonnegative secant).trans_lt
    (cutoff.later_accurate ready)

/-- The retained same-resolution quadrature is bounded by the original total area times its magnitude. -/
public theorem Quadrature.magnitude_le {count : Nat} (saved : mesh.Quadrature count density)
    (magnitude : Rational) (bounded : ∀ face point inside, Fraction.abs (density face point inside) ≤ magnitude) :
    Fraction.abs saved.total ≤ mesh.quadratureVolume * magnitude * (1 / 2) := by
  let zero := mesh.quadrature count (fun _ _ _ => 0)
  have zeroTotal : zero.total = 0 := by
    rw [zero.total_eq]
    calc
      _ = sumFin (fun _ : Fin faces => (0 : Rational)) := sumFin_congr fun cell => by
        rw [zero.cells_eq, Triangle.quadrature_constant]
        ring1
      _ = _ := sumFin_zero
  have paid := Quadrature.total_sub_le saved zero (fun _ => magnitude) (fun face point inside => by
    rw [show density face point inside - 0 = density face point inside by ring1]
    exact bounded face point inside)
  rw [zeroTotal, show saved.total - 0 = saved.total by ring1] at paid
  calc
    _ ≤ sumFin (fun cell => (mesh.triangles cell).doubleArea * magnitude * (1 / 2)) := paid
    _ = _ := by rw [sumFin_mul_right, sumFin_mul_right]; rfl

/-- Adopt the exact original dyadic quadrature sequence as a bounded geometric reading.

Each finite sample is the original mesh quadrature at its stated dyadic
resolution. The range proof supplies its center bound, and the actual
resolution theorem supplies the all-later coherence for that same sequence.
-/
public def resolutionApproximation (magnitude slope : Rational) (nonnegative : 0 ≤ magnitude)
    (slopeNonnegative : 0 ≤ slope)
    (bounded : ∀ face point inside, Fraction.abs (density face point inside) ≤ magnitude)
    (secant : ∀ cell (first last : UnitPoint),
      Fraction.abs (mesh.radialSource density cell first - mesh.radialSource density cell last) ≤
        slope * coordinateDistance first.val last.val) :
    Purelib.Approximation.Gaussian.Geometric.GeometricApproximation where
  sample := fun depth => realPoint ((mesh.quadrature (resolutionCount depth) density).total)
  errorScale := mesh.resolutionScale slope
  errorScale_nonneg := Arithmetic.mul_nonneg_direct (by decide) (Arithmetic.sq_nonneg_direct _)
  later_close := fun {earlier later} ordered => by
    rw [realPoint_sub, normSq_realPoint]
    exact Quadrature.resolution_later_sq_le mesh density ordered
      (mesh.quadrature (resolutionCount earlier) density) (mesh.quadrature (resolutionCount later) density)
      slope slopeNonnegative secant
  centerBound := (mesh.quadratureVolume * magnitude * (1 / 2)) ^ 2
  centerBound_nonneg := Arithmetic.sq_nonneg_direct _
  sample_bounded := fun depth => by
    rw [normSq_realPoint]
    have actual := Quadrature.magnitude_le mesh density
      (mesh.quadrature (resolutionCount depth) density) magnitude bounded
    have area := Arithmetic.mul_nonneg_direct mesh.quadratureVolume_nonnegative nonnegative
    have square := Bounds.Square.sq_le_sq_of_nonneg actual (Arithmetic.abs_nonneg_direct _)
      (Arithmetic.mul_nonneg_direct area (by decide))
    rw [abs_sq_direct] at square
    exact square

/-- The approximation reads exactly the actual dyadic quadrature sample. -/
public theorem resolutionApproximation_sample (magnitude slope : Rational) (nonnegative : 0 ≤ magnitude)
    (slopeNonnegative : 0 ≤ slope)
    (bounded : ∀ face point inside, Fraction.abs (density face point inside) ≤ magnitude)
    (secant : ∀ cell (first last : UnitPoint),
      Fraction.abs (mesh.radialSource density cell first - mesh.radialSource density cell last) ≤
        slope * coordinateDistance first.val last.val)
    (depth : Nat) :
    (mesh.resolutionApproximation density magnitude slope nonnegative slopeNonnegative bounded secant).sample depth =
      realPoint ((mesh.quadrature (resolutionCount depth) density).total) := (rfl)

end Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Mesh
