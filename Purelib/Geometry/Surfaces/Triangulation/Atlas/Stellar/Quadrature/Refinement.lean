module

public import Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Quadrature
import Purelib.Algebra.FiniteSum.Bijection
public import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Approximation.Gaussian.Geometric.Refinement
import Purelib.Data.Rat.Dyadic
import Purelib.Data.Gaussian.RationalEmbedding
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Bounds.Square
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Geometric.QuarterRadius
/-! # Original quadrature readings under actual stellar insertion -/

namespace Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Mesh

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs
open Purelib.Approximation.Rational
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_succ sumFin_congr sumFin_bijection)
open Purelib.Data.Gaussian.RationalEmbedding (realPoint realPoint_sub normSq_realPoint)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Triangles (InteriorPoint)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation

universe u v

variable {rootVertices rootFaces : Nat} {Ambient : Type u} {Observation : Fin rootFaces → Type v}
  {original : Stokes.Triangulation rootVertices rootFaces} {charts : Charts rootFaces Ambient Observation}
  {vertices oldFaces count : Nat}
  {density : ∀ face point, (charts.triangles face).Contains point → Rational}

/-- Identical original chart and triangle inputs give identical bounded quadrature values. -/
private theorem restrict_congr {first last : Triangle} {source target : Fin rootFaces}
    {firstInside : ∀ point, first.Contains point → (charts.triangles source).Contains point}
    {lastInside : ∀ point, last.Contains point → (charts.triangles target).Contains point}
    (triangle : first = last) (chart : source = target) :
    first.quadrature count (fun point inside => density source point (firstInside point inside)) =
      last.quadrature count (fun point inside => density target point (lastInside point inside)) := by
  cases triangle
  cases chart
  rfl

section Insertion

variable {mesh : Mesh original charts vertices (oldFaces + 1)} {selected : Fin (oldFaces + 1)}
  {center : InteriorPoint (mesh.triangles selected).first (mesh.triangles selected).second
    (mesh.triangles selected).third}

/-- Every untouched face reads the same original tag sum in both actual meshes. -/
public theorem Quadrature.insert_oldFace
    (before : mesh.Quadrature count density) (after : (mesh.insert selected center).Quadrature count density)
    (face : Fin (oldFaces + 1)) (different : face ≠ selected) :
    after.cells.get (Insertion.oldFace selected face) = before.cells.get face := by
  rw [after.cells_eq, before.cells_eq]
  have old := mesh.insert_oldFace selected center face different
  exact restrict_congr old.2 old.1

/-- Read the actual child sum directly against the same selected original density. -/
private theorem child_reading (after : (mesh.insert selected center).Quadrature count density) (child : Fin 3) :
    after.cells.get (Insertion.childFace child) = ((mesh.triangles selected).child center child).quadrature count
      (fun point inside => density (mesh.source selected) point
        (mesh.contained selected point ((mesh.triangles selected).child_contains center child point inside))) := by
  rw [after.cells_eq]
  have read := mesh.insert_child selected center child
  exact restrict_congr read.2 read.1

/-- Remove the original three head occurrences without permuting the untouched tail. -/
private theorem sum_after (reads : Fin (oldFaces + 3) → Rational) :
    sumFin reads = reads (Insertion.childFace 0) + reads (Insertion.childFace 1) + reads (Insertion.childFace 2) +
      sumFin (fun index : Fin oldFaces => reads index.succ.succ.succ) := by
  rw [sumFin_succ, sumFin_succ, sumFin_succ]
  change reads (Insertion.childFace 0) + (reads (Insertion.childFace 1) +
    (reads (Insertion.childFace 2) + sumFin (fun index : Fin oldFaces => reads index.succ.succ.succ))) = _
  ring1

/-- The untouched tail selects the same exact original predecessor after its retained face-order bijection. -/
private theorem tail_face (selected : Fin (oldFaces + 1)) (index : Fin oldFaces) :
    Insertion.oldFace selected ((Insertion.faceOrder selected).forward index.succ) = index.succ.succ.succ := by
  apply Fin.ext
  change ((Insertion.faceOrder selected).backward ((Insertion.faceOrder selected).forward index.succ)).val + 2 =
    index.succ.succ.succ.val
  rw [(Insertion.faceOrder selected).backward_forward]
  rfl

/-- Every noninitial enumerated original face differs from the selected face. -/
private theorem tail_different (selected : Fin (oldFaces + 1)) (index : Fin oldFaces) :
    (Insertion.faceOrder selected).forward index.succ ≠ selected := by
  intro same
  have position := (Insertion.faceOrder selected).forward_injective
    (same.trans (Insertion.faceOrder_first selected).symm)
  exact Nat.noConfusion (congrArg Fin.val position)

/-- A retained face sum changes by the three inserted readings minus the replaced reading.

The two sums consume the original face count and the exact insertion
indexing. Agreement is proved only at their actual untouched occurrences.
-/
public theorem insert_sum_sub (selected : Fin (oldFaces + 1))
    (before : Fin (oldFaces + 1) → Rational) (after : Fin (oldFaces + 3) → Rational)
    (untouched : ∀ face, face ≠ selected → after (Insertion.oldFace selected face) = before face) :
    sumFin after - sumFin before =
      after (Insertion.childFace 0) + after (Insertion.childFace 1) +
        after (Insertion.childFace 2) - before selected := by
  let order := Insertion.faceOrder selected
  have beforeOrder : sumFin before = before selected +
      sumFin (fun index : Fin oldFaces => before (order.forward index.succ)) := by
    calc
      _ = sumFin (fun face => before (order.forward face)) :=
        (sumFin_bijection order before).symm
      _ = _ := by
        rw [sumFin_succ, show order.forward 0 = selected from Insertion.faceOrder_first selected]
  have retained :
      sumFin (fun index : Fin oldFaces => after index.succ.succ.succ) =
        sumFin (fun index : Fin oldFaces => before (order.forward index.succ)) :=
    sumFin_congr fun index =>
      (congrArg after (tail_face selected index)).symm.trans
        (untouched (order.forward index.succ) (tail_different selected index))
  rw [sum_after, retained, beforeOrder]
  ring1

/-- The total change is exactly the three actual child readings minus the replaced reading.

Both quadrature caches and their original density and chart indices remain
fixed. The original incidence enumeration cancels the untouched sums.
-/
public theorem Quadrature.insert_total_sub
    (before : mesh.Quadrature count density) (after : (mesh.insert selected center).Quadrature count density) :
    after.total - before.total =
      after.cells.get (Insertion.childFace 0) + after.cells.get (Insertion.childFace 1) +
        after.cells.get (Insertion.childFace 2) - before.cells.get selected := by
  rw [after.total_eq, before.total_eq]
  exact insert_sum_sub selected before.cells.get after.cells.get (before.insert_oldFace after)

/-- A bound on original density variation pays the change caused by one actual stellar insertion.

The constant is a single chart value, shared in the estimate for the old
triangle and all three new triangles. Its signed contributions cancel
exactly by volume preservation, leaving only the original density bound.
-/
public theorem Quadrature.insert_total_abs_le
    (before : mesh.Quadrature count density) (after : (mesh.insert selected center).Quadrature count density)
    {constant radius : Rational}
    (bound : ∀ point (inside : (mesh.triangles selected).Contains point),
      Fraction.abs (density (mesh.source selected) point (mesh.contained selected point inside) - constant) ≤ radius) :
    Fraction.abs (after.total - before.total) ≤ (mesh.triangles selected).doubleArea * radius := by
  let parent := mesh.triangles selected
  let a := parent.doubleArea
  let child := parent.child center
  let area := fun i => (child i).doubleArea
  let observed := fun i => after.cells.get (Insertion.childFace i)
  let base := before.cells.get selected
  have basePaid : Fraction.abs (base - a * constant * (1 / 2)) ≤ a * radius * (1 / 2) := by
    dsimp only [base]
    rw [before.cells_eq]
    exact parent.quadrature_sub_constant_le count _ bound
  have childPaid (index : Fin 3) :
      Fraction.abs (observed index - area index * constant * (1 / 2)) ≤ area index * radius * (1 / 2) := by
    dsimp only [observed]
    rw [child_reading]
    exact (child index).quadrature_sub_constant_le count _ (fun point inside =>
      bound point (parent.child_contains center index point inside))
  let error := fun i => observed i - area i * constant * (1 / 2)
  let parentError := base - a * constant * (1 / 2)
  have areaSum : area 0 + area 1 + area 2 = a := parent.doubleArea_children center
  have difference : after.total - before.total = (error 0 + error 1 + error 2) + -parentError := by
    rw [before.insert_total_sub after]
    change observed 0 + observed 1 + observed 2 - base =
      (error 0 + error 1 + error 2) + -parentError
    dsimp only [error, parentError]
    calc
      _ = (observed 0 - area 0 * constant * (1 / 2)) +
        (observed 1 - area 1 * constant * (1 / 2)) + (observed 2 - area 2 * constant * (1 / 2)) +
        ((area 0 + area 1 + area 2) * constant * (1 / 2) - base) := by ring1
      _ = _ := by rw [areaSum]; ring1
  have childrenPaid : Fraction.abs (error 0 + error 1 + error 2) ≤ a * radius * (1 / 2) := by
    calc
      _ ≤ Fraction.abs (error 0 + error 1) + Fraction.abs (error 2) := abs_add_le_direct _ _
      _ ≤ (area 0 * radius * (1 / 2) + area 1 * radius * (1 / 2)) + area 2 * radius * (1 / 2) :=
        Arithmetic.add_le_add_direct
          ((abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct (childPaid 0) (childPaid 1))) (childPaid 2)
      _ = (area 0 + area 1 + area 2) * radius * (1 / 2) := by ring1
      _ = _ := by rw [areaSum]
  rw [difference]
  exact (abs_add_le_direct _ _).trans (by
    rw [abs_neg_direct]
    apply (Arithmetic.add_le_add_direct childrenPaid basePaid).trans_eq
    calc
      _ = a * radius * ((1 / 2) + (1 / 2)) := by ring1
      _ = _ := by
        rw [show (1 / 2 : Rational) + (1 / 2) = 1 by decide, Fraction.Field.mul_one_direct])

end Insertion

variable (mesh : Mesh original charts vertices (oldFaces + 1))

/-- The first cell retained for the next insertion has its exact volume at every depth. -/
public theorem atDepth_first_area (depth : Nat) :
    ((mesh.atDepth depth).triangles 0).doubleArea =
      (1 / 3 : Rational) ^ depth * (mesh.triangles 0).doubleArea := by
  induction depth with
  | zero => rw [mesh.atDepth_zero, pow_zero, Fraction.Field.one_mul]
  | succ depth previous =>
    let before := mesh.atDepth depth
    let triangle := before.triangles 0
    let center := triangle.centroid
    have first := (before.insert_child 0 center 0).2
    change ((before.insert 0 center).triangles 0) = triangle.child center 0 at first
    rw [mesh.atDepth_succ]
    change ((before.insert 0 center).triangles 0).doubleArea = _
    rw [first, triangle.doubleArea_first_child center, triangle.centroid_weights.2.2]
    change (1 / 3 : Rational) * ((mesh.atDepth depth).triangles 0).doubleArea = _
    rw [previous, pow_succ]
    ring1

/-- The finite squared-error scale for further geometric refinement at fixed quadrature resolution. -/
public def quadratureScale (radius : Rational) : Rational :=
  4 * ((mesh.triangles 0).doubleArea * radius) ^ 2

/-- The scale is nonnegative for every supplied rational radius. -/
private theorem quadratureScale_nonnegative (radius : Rational) : 0 ≤ mesh.quadratureScale radius :=
  Arithmetic.mul_nonneg_direct (by decide) (Arithmetic.sq_nonneg_direct _)

/-- Any two cached quadratures of the same cells and density have the same total. -/
private theorem quadrature_total_eq {vertices faces : Nat}
    {owner : Mesh original charts vertices faces}
    (first last : owner.Quadrature count density) : first.total = last.total := by
  rw [first.total_eq, last.total_eq]
  exact sumFin_congr fun face => (first.cells_eq face).trans (last.cells_eq face).symm

/-- Later generated meshes pay the same finite geometric refinement bound.

Only one local triangle changes per step. Its volume decreases by one third
and the original density bound holds on every child via its chart owner.
The squared estimate uses a dyadic upper bound on that exact volume decay
and concerns two actual retained quadratures at the same resolution.
-/
public theorem Quadrature.atDepth_later_sq_le {earlier later : Nat} (ordered : earlier ≤ later)
    (first : (mesh.atDepth earlier).Quadrature count density)
    (last : (mesh.atDepth later).Quadrature count density)
    {radius : Rational} (nonnegative : 0 ≤ radius)
    (bounded : ∀ face point inside, Fraction.abs (density face point inside) ≤ radius) :
    (last.total - first.total) ^ 2 ≤ quarterRadius (mesh.quadratureScale radius) earlier := by
  let sample := fun depth => realPoint (((mesh.atDepth depth).quadrature count density).total)
  let scale := (mesh.triangles 0).doubleArea * radius
  have scaleNonnegative : 0 ≤ scale :=
    Arithmetic.mul_nonneg_direct (mesh.triangles 0).doubleArea_positive.le nonnegative
  have adjacent (depth : Nat) :
      Purelib.Data.Gaussian.Norm.Basic.normSq (sample (depth + 1) - sample depth) ≤
        quarterRadius (scale ^ 2) depth := by
    dsimp only [sample]
    rw [realPoint_sub, normSq_realPoint]
    have error :
        Fraction.abs (((mesh.atDepth (depth + 1)).quadrature count density).total -
          ((mesh.atDepth depth).quadrature count density).total) ≤ scale * (1 / 2 : Rational) ^ depth := by
      rw [mesh.atDepth_succ]
      let before := mesh.atDepth depth
      let center := (before.triangles 0).centroid
      have paid := Quadrature.insert_total_abs_le (before.quadrature count density)
        ((before.insert 0 center).quadrature count density) (constant := 0) (radius := radius)
        (fun point inside => by
          rw [show density (before.source 0) point (before.contained 0 point inside) - 0 =
            density (before.source 0) point (before.contained 0 point inside) by ring1]
          exact bounded _ _ _)
      apply paid.trans
      change ((mesh.atDepth depth).triangles 0).doubleArea * radius ≤ _
      rw [mesh.atDepth_first_area]
      calc
        _ = scale * (1 / 3 : Rational) ^ depth := by dsimp only [scale]; ring1
        _ ≤ _ := Arithmetic.mul_le_mul_of_nonneg_left_direct
          (Arithmetic.pow_le_pow_direct (by decide) (by decide : (1 / 3 : Rational) ≤ 1 / 2) depth) scaleNonnegative
    have squared := Bounds.Square.sq_le_sq_of_nonneg error (Arithmetic.abs_nonneg_direct _)
      (Arithmetic.mul_nonneg_direct scaleNonnegative (Arithmetic.pow_nonneg_direct (by decide) depth))
    rw [abs_sq_direct] at squared
    exact squared.trans_eq (by
      rw [quarterRadius_eq_mul_pow, ← Dyadic.half_pow_sq]
      ring1)
  have laterPaid := Purelib.Approximation.Gaussian.Geometric.GeometricApproximation.later_close_of_adjacent
    sample (scale ^ 2) (Arithmetic.sq_nonneg_direct _) adjacent ordered
  dsimp only [sample] at laterPaid
  rw [realPoint_sub, normSq_realPoint, quadrature_total_eq _ last, quadrature_total_eq _ first] at laterPaid
  exact laterPaid

/-- Choose a sufficient stellar subdivision depth before sampling the density.

The exact current volume and retained original magnitude bound determine a
finite search. All later compatible geometric depths satisfy the same
requested pairwise squared bound at a common quadrature resolution.
-/
public def quadratureCutoff (radius : Rational) (start : Nat) (target : Rational) (positive : 0 < target) :
    Geometric.Search.Selection (mesh.quadratureScale radius) start target :=
  Geometric.Search.Selection.build (mesh.quadratureScale radius) (quadratureScale_nonnegative mesh radius)
    start target positive

/-- The selected depth pays the request for the two actual later quadratures. -/
public theorem Quadrature.atDepth_paid {earlier later start : Nat} (ordered : earlier ≤ later)
    (first : (mesh.atDepth earlier).Quadrature count density)
    (last : (mesh.atDepth later).Quadrature count density)
    {radius target : Rational} (nonnegative : 0 ≤ radius)
    (bounded : ∀ face point inside, Fraction.abs (density face point inside) ≤ radius)
    (cutoff : Geometric.Search.Selection (mesh.quadratureScale radius) start target)
    (after : cutoff.stage ≤ earlier) :
    (last.total - first.total) ^ 2 < target :=
  (Quadrature.atDepth_later_sq_le mesh ordered first last nonnegative bounded).trans_lt
    (cutoff.later_accurate after)

end Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Mesh
