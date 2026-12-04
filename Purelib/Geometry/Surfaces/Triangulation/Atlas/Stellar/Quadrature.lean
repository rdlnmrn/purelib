module

public import Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar
public import Purelib.Geometry.Triangles.Radial
public import Purelib.Data.Vector.Basic
import Purelib.Algebra.FiniteSum.Fin
public import Purelib.Geometry.Plane.Point.RationalMap.Polynomial
import Purelib.Algebra.FiniteSum.Fin.Rational
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-! # Determinant-weighted quadrature of a stellar chart mesh -/

namespace Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_succ sumFin_congr sumFin_add sumFin_mul_right sumFin_sub sumFin_neg)
open Purelib.Algebra.FiniteSum.Fin.Rational (sum_constant)
open Purelib.Algebra.FiniteSum.Rational.Order.IndexedBudget (sumFin_le)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point
open Purelib.Geometry.Triangles
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Corner)

namespace Triangle

/-- Read the exact two oriented edge vectors in the original parameter coordinates. -/
@[expose] public def edgeMatrix (triangle : Triangle) : Matrix Rational :=
  let first := Vector.displacement triangle.first triangle.second
  let second := Vector.displacement triangle.first triangle.third
  ⟨first.x, second.x, first.y, second.y⟩

/-- The oriented double area is exactly the determinant of the triangle's two edge vectors. -/
@[expose] public def doubleArea (triangle : Triangle) : Rational := triangle.edgeMatrix.determinant

/-- Every admitted triangle has a positive volume scale. -/
public theorem doubleArea_positive (triangle : Triangle) : 0 < triangle.doubleArea := triangle.positive

/-- The three actual children partition the original triangle's signed volume exactly. -/
public theorem doubleArea_children (triangle : Triangle)
    (center : InteriorPoint triangle.first triangle.second triangle.third) :
    (triangle.child center 0).doubleArea + (triangle.child center 1).doubleArea +
      (triangle.child center 2).doubleArea = triangle.doubleArea := by
  have first : (triangle.child center 0).doubleArea = center.thirdWeight * triangle.doubleArea := center.first_area
  have second : (triangle.child center 1).doubleArea = center.firstWeight * triangle.doubleArea := center.second_area
  have third : (triangle.child center 2).doubleArea = center.secondWeight * triangle.doubleArea := center.third_area
  rw [first, second, third]
  calc
    _ = (center.firstWeight + center.secondWeight + center.thirdWeight) * triangle.doubleArea := by ring1
    _ = _ := by rw [center.normalized, Fraction.Field.one_mul]

/-- The first child carries the exact volume fraction of the original third barycentric weight. -/
public theorem doubleArea_first_child (triangle : Triangle)
    (center : InteriorPoint triangle.first triangle.second triangle.third) :
    (triangle.child center 0).doubleArea = center.thirdWeight * triangle.doubleArea :=
  center.first_area

/-- The radial-square image uses all three vertices of the same parameter triangle. -/
@[expose] public def radialPoint (triangle : Triangle) (point : Point Rational) : Point Rational :=
  Affine.affineCombinationThree (1 - point.x) triangle.first
    (point.x * (1 - point.y)) triangle.second (point.x * point.y) triangle.third

/-- The full parameter square maps into the given closed triangle by the actual radial weights. -/
public theorem radialPoint_contains (triangle : Triangle) (point : Point Rational)
    (horizontal : 0 ≤ point.x ∧ point.x ≤ 1) (vertical : 0 ≤ point.y ∧ point.y ≤ 1) :
    triangle.Contains (triangle.radialPoint point) :=
  LiesOnTriangle.ofWeights _ _ _ _ _ _ _ (Arithmetic.sub_nonneg_direct horizontal.2)
    (Arithmetic.mul_nonneg_direct horizontal.1 (Arithmetic.sub_nonneg_direct vertical.2))
    (Arithmetic.mul_nonneg_direct horizontal.1 vertical.1) (by ring1) rfl

/-- Read the radial square's original three affine weights. -/
public theorem radialPoint_readback (triangle : Triangle) (point : Point Rational) :
    triangle.radialPoint point = Affine.affineCombinationThree (1 - point.x) triangle.first
      (point.x * (1 - point.y)) triangle.second (point.x * point.y) triangle.third := rfl

/-- Read the actual matrix columns as the first two displacements from the original vertex. -/
public theorem edgeMatrix_readback (triangle : Triangle) :
    triangle.edgeMatrix =
      ⟨triangle.second.x - triangle.first.x, triangle.third.x - triangle.first.x,
        triangle.second.y - triangle.first.y, triangle.third.y - triangle.first.y⟩ := by
  unfold edgeMatrix Vector.displacement
  rfl

/-- The actual square image is the standard radial map followed by the same triangle's affine map. -/
public theorem radialPoint_map (triangle : Triangle) (point : Point Rational) :
    (Radial.ofAffine (RationalMap.Affine.ofMatrix triangle.edgeMatrix triangle.first)).eval point =
      triangle.radialPoint point := by
  rw [Radial.ofAffine_eval _ _ (RationalMap.Affine.defined _ _ _),
    RationalMap.Affine.eval, Radial.eval]
  apply Point.ext <;>
    dsimp only [edgeMatrix, radialPoint, Vector.displacement, Vector.transform,
      Affine.affineCombinationThree, Affine.translationPoint] <;> ring1

/-- The actual radial-square determinant retains the same double area and the original radial scale. -/
public theorem radialPoint_volume (triangle : Triangle) (point : Point Rational)
    (affinePartials : RationalMap.Expressions (RationalMap.Affine.ofMatrix triangle.edgeMatrix triangle.first))
    (radialPartials : RationalMap.Expressions Radial.map)
    (compositePartials : RationalMap.Expressions
      (Radial.ofAffine (RationalMap.Affine.ofMatrix triangle.edgeMatrix triangle.first))) :
    compositePartials.determinant.eval (Point.environment point) = point.x * triangle.doubleArea :=
  Radial.ofAffine_determinant triangle.edgeMatrix triangle.first rfl affinePartials radialPartials
    compositePartials point

/-- The literal radial square map followed by the original triangle's affine map. -/
@[expose] public def radialMap (triangle : Triangle) : RationalMap :=
  Radial.ofAffine (RationalMap.Affine.ofMatrix triangle.edgeMatrix triangle.first)

/-- Retain the rational partials of the same square parametrization. -/
public def radialExpressions (triangle : Triangle) : RationalMap.Expressions triangle.radialMap :=
  RationalMap.Expressions.ofMap triangle.radialMap

/-- This square parametrization has no poles, including at its collapsed edge. -/
public theorem radialMap_defined (triangle : Triangle) (point : Point Rational) :
    triangle.radialMap.Defined point :=
  Radial.ofAffine_defined _ point (RationalMap.Affine.defined _ _ _)

/-- The actual radial-square map uses literal polynomial coordinate denominators. -/
public theorem radialMap_unitDenominators (triangle : Triangle) : triangle.radialMap.UnitDenominators :=
  ⟨Radial.ofAffine_coordinate_denominator _ (RationalMap.Affine.coordinate_denominator _ _) 0,
    Radial.ofAffine_coordinate_denominator _ (RationalMap.Affine.coordinate_denominator _ _) 1⟩

/-- Evaluate the original square parametrization at its exact barycentric point. -/
public theorem radialMap_eval (triangle : Triangle) (point : Point Rational) :
    triangle.radialMap.eval point = triangle.radialPoint point :=
  triangle.radialPoint_map point

/-- The signed Jacobian retains the original double area and the actual radial tag. -/
public theorem radialExpressions_determinant (triangle : Triangle) (point : Point Rational) :
    triangle.radialExpressions.determinant.eval (environment point) = point.x * triangle.doubleArea :=
  triangle.radialPoint_volume point (RationalMap.Expressions.ofMap _) (RationalMap.Expressions.ofMap _)
    triangle.radialExpressions

/-- The square parametrization retains the Jacobian of the affine and radial maps in their given order. -/
public theorem radialExpressions_jacobian (triangle : Triangle) (point : Point Rational) :
    Matrix.RationalFunctions.eval (environment point) triangle.radialExpressions.jacobian =
      triangle.edgeMatrix.mul ⟨1 - point.y, -point.x, point.y, point.x⟩ :=
  Radial.ofAffine_jacobian triangle.edgeMatrix triangle.first rfl
    (RationalMap.Expressions.ofMap _) (RationalMap.Expressions.ofMap _) triangle.radialExpressions point

/-- The actual unit-clock velocity of a parameter triangle edge is its end minus its start. -/
@[expose] public def edgeVelocity (triangle : Triangle) (edge : Fin 3) : Point Rational :=
  Vector.displacement (triangle.vertex edge) (triangle.vertex (Corner.nextPosition edge))

/-- The four counterclockwise square sides read the respective three triangle edges and the collapsed vertex. -/
public theorem radialPoint_sides (triangle : Triangle) (time : Rational) :
    triangle.radialPoint ⟨time, 0⟩ = triangle.edge 0 time ∧
    triangle.radialPoint ⟨1, time⟩ = triangle.edge 1 time ∧
    triangle.radialPoint ⟨1 - time, 1⟩ = triangle.edge 2 time ∧
    triangle.radialPoint ⟨0, 1 - time⟩ = triangle.first := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply Point.ext <;>
    dsimp [radialPoint, edge, vertex, Corner.nextPosition, Affine.affineCombination,
      Affine.affineCombinationThree] <;> ring1

/-- The counterclockwise unit-square velocities push forward to the corresponding exact edge velocities. -/
public theorem radialExpressions_sideVelocities (triangle : Triangle) (time : Rational) :
    let forward (point tangent : Point Rational) :=
      Vector.transform (Matrix.RationalFunctions.eval (environment point) triangle.radialExpressions.jacobian)
        tangent
    forward ⟨time, 0⟩ ⟨1, 0⟩ = triangle.edgeVelocity 0 ∧
    forward ⟨1, time⟩ ⟨0, 1⟩ = triangle.edgeVelocity 1 ∧
    forward ⟨1 - time, 1⟩ ⟨-1, 0⟩ = triangle.edgeVelocity 2 ∧
    forward ⟨0, 1 - time⟩ ⟨0, -1⟩ = ⟨0, 0⟩ := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [triangle.radialExpressions_jacobian] <;>
    apply Point.ext <;>
    dsimp [Vector.transform, Matrix.mul, edgeMatrix, edgeVelocity, vertex, Corner.nextPosition,
      Vector.displacement] <;> ring1

/-- Select the exact midpoint of one of the rational uniform source intervals. -/
@[expose] public def midpoint {count : Nat} (index : Fin (count + 1)) : Rational :=
  ((2 * index.val + 1 : Nat) : Rational) / ((2 * (count + 1) : Nat) : Rational)

/-- Each midpoint lies inside the original complete parameter interval. -/
public theorem midpoint_inside {count : Nat} (index : Fin (count + 1)) :
    0 ≤ midpoint index ∧ midpoint index ≤ 1 := by
  have positive : 0 < (((2 * (count + 1) : Nat)) : Rational) :=
    Fraction.Cast.Order.natCast_lt_direct (m := 0) (n := 2 * (count + 1)) (by omega0)
  have within : 2 * index.val + 1 ≤ 2 * (count + 1) := by
    have bound := index.isLt
    omega0
  exact ⟨Field.div_nonneg_direct (Fraction.Cast.Order.natCast_le_direct (Nat.zero_le _)) positive.le,
    (Field.div_le_iff_pos positive).mpr
      ((Fraction.Cast.Order.natCast_le_direct within).trans_eq (Fraction.Field.one_mul _).symm)⟩

/-- Each box of the original square grid has this exact rational area. -/
@[expose] public def gridWeight (count : Nat) : Rational := (1 : Rational) / ((count + 1 : Nat) : Rational) ^ 2

/-- Evaluate the original density independently at every weighted tag of this triangle.

The positive triangle supplies the new local affine factor. The unit-square
radial factor at each tag and the constant square-grid content both multiply
the actual sampled original chart density. The input density is only called
with certified points of this same parameter triangle.
-/
@[expose] public def quadrature (triangle : Triangle) (count : Nat)
    (density : ∀ point, triangle.Contains point → Rational) : Rational :=
  let samples := sumFin fun row : Fin (count + 1) =>
    let scale := midpoint row
    sumFin fun column : Fin (count + 1) =>
      let time := midpoint column
      let square : Point Rational := ⟨scale, time⟩
      scale * density (triangle.radialPoint square)
        (triangle.radialPoint_contains square (midpoint_inside row) (midpoint_inside column))
  (gridWeight count * triangle.doubleArea) * samples

/-- The integer labels of consecutive midpoint numerators sum to the square of their count. -/
private theorem sum_midpoint_numerators (count : Nat) :
    sumFin (fun index : Fin count => ((2 * index.val + 1 : Nat) : Rational)) = (count : Rational) ^ 2 := by
  induction count with
  | zero => decide
  | succ count before =>
    rw [sumFin_succ]
    have shifted : sumFin (fun index : Fin count => ((2 * index.succ.val + 1 : Nat) : Rational)) =
        sumFin (fun index : Fin count => ((2 * index.val + 1 : Nat) : Rational) + 2) :=
      sumFin_congr fun index => by
        change ((2 * (index.val + 1) + 1 : Nat) : Rational) =
          ((2 * index.val + 1 : Nat) : Rational) + 2
        rw [show 2 * (index.val + 1) + 1 = (2 * index.val + 1) + 2 by omega0,
          Fraction.Cast.natCast_add_direct]
        rfl
    rw [shifted, sumFin_add, before, sum_constant]
    change (1 : Rational) + ((count : Rational) ^ 2 + (count : Rational) * 2) =
      ((count + 1 : Nat) : Rational) ^ 2
    rw [Fraction.Cast.natCast_add_direct]
    ring1

/-- Summing the exact uniform midpoints gives half their original finite count. -/
private theorem sum_midpoints (count : Nat) :
    sumFin (fun index : Fin (count + 1) => midpoint index) = ((count + 1 : Nat) : Rational) * (1 / 2) := by
  let size := ((count + 1 : Nat) : Rational)
  let denominator := ((2 * (count + 1) : Nat) : Rational)
  have factored : sumFin (fun index : Fin (count + 1) => midpoint index) =
      sumFin (fun index : Fin (count + 1) => ((2 * index.val + 1 : Nat) : Rational)) * denominator⁻¹ := by
    rw [← sumFin_mul_right]
    apply sumFin_congr
    intro index
    exact Fraction.Field.div_eq_mul_inv_direct _ _
  have positive : 0 < denominator :=
    Fraction.Cast.Order.natCast_lt_direct (m := 0) (n := 2 * (count + 1)) (by omega0)
  rw [factored, sum_midpoint_numerators, ← Fraction.Field.div_eq_mul_inv_direct]
  apply Fraction.Field.mul_right_cancel_of_ne positive.ne'
  rw [Fraction.Field.div_mul_cancel_of_ne _ _ positive.ne']
  have scale : denominator = 2 * size := Fraction.Cast.natCast_mul_direct _ _
  rw [scale]
  change size ^ 2 = size * (1 / 2) * (2 * size)
  calc
    _ = size ^ 2 * 1 := (Fraction.Field.mul_one_direct _).symm
    _ = size ^ 2 * ((1 / 2) * 2) := by rw [show (1 / 2 : Rational) * 2 = 1 by decide]
    _ = _ := by ring1

/-- The normalized rule integrates constant chart density with exactly the original triangle volume. -/
public theorem quadrature_constant (triangle : Triangle) (count : Nat) (value : Rational) :
    triangle.quadrature count (fun _ _ => value) = triangle.doubleArea * value * (1 / 2) := by
  let size := ((count + 1 : Nat) : Rational)
  have positive : 0 < size :=
    Fraction.Cast.Order.natCast_lt_direct (m := 0) (n := count + 1) (Nat.zero_lt_succ count)
  have nonzero : size ^ 2 ≠ 0 := (Arithmetic.pow_pos_direct positive 2).ne'
  unfold quadrature
  have columns :
      sumFin (fun row : Fin (count + 1) => sumFin (fun _ : Fin (count + 1) => midpoint row * value)) =
        sumFin (fun row : Fin (count + 1) => midpoint row * (size * value)) :=
    sumFin_congr fun row => by rw [sum_constant]; change size * (midpoint row * value) = _; ring1
  change (gridWeight count * triangle.doubleArea) *
      sumFin (fun row : Fin (count + 1) => sumFin (fun _ : Fin (count + 1) => midpoint row * value)) = _
  rw [columns, sumFin_mul_right, sum_midpoints]
  change ((1 / size ^ 2) * triangle.doubleArea) * ((size * (1 / 2)) * (size * value)) =
    triangle.doubleArea * value * (1 / 2)
  calc
    _ = ((1 / size ^ 2) * size ^ 2) * (triangle.doubleArea * value * (1 / 2)) := by ring1
    _ = _ := by rw [Fraction.Field.div_mul_cancel_of_ne _ _ nonzero, Fraction.Field.one_mul]

/-- The positive original quadrature weights preserve pointwise order of two densities. -/
public theorem quadrature_mono (triangle : Triangle) (count : Nat)
    (first last : ∀ point, triangle.Contains point → Rational)
    (ordered : ∀ point inside, first point inside ≤ last point inside) :
    triangle.quadrature count first ≤ triangle.quadrature count last := by
  unfold quadrature
  have volume : 0 ≤ gridWeight count * triangle.doubleArea :=
    Arithmetic.mul_nonneg_direct
      (Field.div_nonneg_direct (by decide) (Arithmetic.sq_nonneg_direct _))
      triangle.doubleArea_positive.le
  apply Arithmetic.mul_le_mul_of_nonneg_left_direct _ volume
  apply sumFin_le
  intro row
  apply sumFin_le
  intro column
  exact Arithmetic.mul_le_mul_of_nonneg_left_direct (ordered _ _) (midpoint_inside row).1

/-- A uniform density range pays the quadrature error relative to the exact constant model.

The rate uses the same actual tags and determinant weights, and the constant
model integrates exactly at every resolution.
-/
public theorem quadrature_sub_constant_le (triangle : Triangle) (count : Nat)
    (density : ∀ point, triangle.Contains point → Rational) {constant radius : Rational}
    (bound : ∀ point inside, Fraction.abs (density point inside - constant) ≤ radius) :
    Fraction.abs (triangle.quadrature count density - triangle.doubleArea * constant * (1 / 2)) ≤
      triangle.doubleArea * radius * (1 / 2) := by
  have lower := triangle.quadrature_mono count (fun _ _ => constant - radius) density fun point inside => by
    have paid := (Basic.le_max_right (density point inside - constant) (-(density point inside - constant))).trans
      (bound point inside)
    exact (Arithmetic.sub_le_iff_le_add_direct.mpr (by
      have shifted := Arithmetic.add_le_add_right_direct paid (density point inside)
      exact (show constant = -(density point inside - constant) + density point inside by ring1).trans_le
        (shifted.trans_eq (by ring1))))
  have upper := triangle.quadrature_mono count density (fun _ _ => constant + radius) fun point inside => by
    have paid : density point inside - constant ≤ radius :=
      (Basic.le_max_left (density point inside - constant) (-(density point inside - constant))).trans
        (bound point inside)
    exact (Arithmetic.sub_le_iff_le_add_direct.mp paid).trans_eq (Fraction.Field.add_comm _ _)
  rw [quadrature_constant] at lower upper
  let reading := triangle.quadrature count density
  change max (reading - triangle.doubleArea * constant * (1 / 2))
    (-(reading - triangle.doubleArea * constant * (1 / 2))) ≤ triangle.doubleArea * radius * (1 / 2)
  apply Basic.max_le
  · apply Arithmetic.sub_le_iff_le_add_direct.mpr
    exact upper.trans_eq (by ring1)
  · rw [show -(reading - triangle.doubleArea * constant * (1 / 2)) =
      triangle.doubleArea * constant * (1 / 2) - reading from by ring1]
    apply Arithmetic.sub_le_iff_le_add_direct.mpr
    have shifted := Arithmetic.add_le_add_right_direct lower (triangle.doubleArea * radius * (1 / 2))
    exact (show triangle.doubleArea * constant * (1 / 2) =
      triangle.doubleArea * (constant - radius) * (1 / 2) + triangle.doubleArea * radius * (1 / 2) by ring1).trans_le
        (shifted.trans_eq (by ring1))

/-- The same exact weighted tags preserve the pointwise difference of two original densities. -/
public theorem quadrature_sub (triangle : Triangle) (count : Nat)
    (first last : ∀ point, triangle.Contains point → Rational) :
    triangle.quadrature count first - triangle.quadrature count last =
      triangle.quadrature count (fun point inside => first point inside - last point inside) := by
  let row (density : ∀ point, triangle.Contains point → Rational) (i j : Fin (count + 1)) : Rational :=
    let square : Point Rational := ⟨midpoint i, midpoint j⟩
    midpoint i * density (triangle.radialPoint square)
      (triangle.radialPoint_contains square (midpoint_inside i) (midpoint_inside j))
  let weight := gridWeight count * triangle.doubleArea
  let a := sumFin fun i => sumFin (row first i)
  let b := sumFin fun i => sumFin (row last i)
  change weight * a - weight * b = weight * sumFin
    (fun i => sumFin (row (fun point inside => first point inside - last point inside) i))
  rw [show weight * a - weight * b = weight * (a - b) by ring1]
  apply congrArg (weight * ·)
  dsimp only [a, b]
  rw [← sumFin_sub]
  apply sumFin_congr
  intro i
  rw [← sumFin_sub]
  apply sumFin_congr
  intro j
  dsimp only [row]
  ring1

/-- Certified pointwise observation errors pay the exact original triangle volume times their common bound.

Both evaluations use the same retained chart samples. This transfers
a checked finite bounded evaluation program to the same mesh rule.
-/
public theorem quadrature_sub_le (triangle : Triangle) (count : Nat)
    (first last : ∀ point, triangle.Contains point → Rational) {radius : Rational}
    (bound : ∀ point inside, Fraction.abs (first point inside - last point inside) ≤ radius) :
    Fraction.abs (triangle.quadrature count first - triangle.quadrature count last) ≤
      triangle.doubleArea * radius * (1 / 2) := by
  let difference := fun point inside => first point inside - last point inside
  have paid := triangle.quadrature_sub_constant_le count difference (constant := 0) (by
    intro point inside
    change Fraction.abs (first point inside - last point inside - 0) ≤ radius
    rw [show first point inside - last point inside - 0 = first point inside - last point inside by ring1]
    exact bound point inside)
  rw [triangle.quadrature_sub]
  exact (show Fraction.abs (triangle.quadrature count difference) =
    Fraction.abs (triangle.quadrature count difference - triangle.doubleArea * 0 * (1 / 2)) by
      apply congrArg Fraction.abs
      ring1).trans_le paid

end Triangle

universe u v

namespace Mesh

variable {rootVertices rootFaces : Nat} {Ambient : Type u} {Observation : Fin rootFaces → Type v}
  {original : Stokes.Triangulation rootVertices rootFaces} {charts : Charts rootFaces Ambient Observation}
  {vertices faces : Nat}

set_option genInjectivity false in
/-- The retained individual quadrature values of the current triangles and their exact total.

The density input uses original chart coordinates and original closed-domain
membership. The mesh's ownership and containment give the same chart and
unchanged observation to every child query.
-/
public structure Quadrature (mesh : Mesh original charts vertices faces) (count : Nat)
    (density : ∀ face point, (charts.triangles face).Contains point → Rational) where
  /-- The independent weighted value for each actual child triangle. -/
  cells : VectorData Rational faces
  /-- Each saved value is precisely the original density's rule on the given child domain. -/
  cells_eq : ∀ cell, cells.get cell =
    (mesh.triangles cell).quadrature count (fun point inside =>
      density (mesh.source cell) point (mesh.contained cell point inside))
  /-- The exact combined signed reading. -/
  total : Rational
  /-- The total uses those same saved cell readings in the order of the actual face bank. -/
  total_eq : total = sumFin cells.get

/-- Compute and retain every child quadrature value, then add those same cached readings. -/
public def quadrature (mesh : Mesh original charts vertices faces) (count : Nat)
    (density : ∀ face point, (charts.triangles face).Contains point → Rational) :
    mesh.Quadrature count density :=
  let read := fun cell => (mesh.triangles cell).quadrature count (fun point inside =>
    density (mesh.source cell) point (mesh.contained cell point inside))
  let cells := vectorOfFn read
  ⟨cells, fun index => vectorOfFn_apply _ index, sumFin cells.get, rfl⟩

/-- Pointwise original density errors pay the total over the same actual chart sample bank.

Each original chart has its own common evaluation-error bound. Every
child pays precisely its own parameter volume times its chart's bound.
The two cached readings retain their actual observation functions.
-/
public theorem Quadrature.total_sub_le {mesh : Mesh original charts vertices faces} {count : Nat}
    {originalDensity observedDensity : ∀ face point, (charts.triangles face).Contains point → Rational}
    (original : mesh.Quadrature count originalDensity) (observed : mesh.Quadrature count observedDensity)
    (radius : Fin rootFaces → Rational)
    (bounded : ∀ face point inside,
      Fraction.abs (originalDensity face point inside - observedDensity face point inside) ≤ radius face) :
    Fraction.abs (original.total - observed.total) ≤
      sumFin (fun cell => (mesh.triangles cell).doubleArea * radius (mesh.source cell) * (1 / 2)) := by
  let differences := fun cell => original.cells.get cell - observed.cells.get cell
  let budget := fun cell => (mesh.triangles cell).doubleArea * radius (mesh.source cell) * (1 / 2)
  have cellPaid (cell : Fin faces) : Fraction.abs (differences cell) ≤ budget cell := by
    dsimp only [differences]
    rw [original.cells_eq, observed.cells_eq]
    exact (mesh.triangles cell).quadrature_sub_le count _ _ fun _ _ => bounded _ _ _
  rw [original.total_eq, observed.total_eq, ← sumFin_sub]
  change max (sumFin differences) (-(sumFin differences)) ≤ sumFin budget
  apply Basic.max_le
  · exact sumFin_le fun cell => (Basic.le_max_left _ _).trans (cellPaid cell)
  · rw [← sumFin_neg]
    exact sumFin_le fun cell => (Basic.le_max_right _ _).trans (cellPaid cell)

end Mesh

end Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar
