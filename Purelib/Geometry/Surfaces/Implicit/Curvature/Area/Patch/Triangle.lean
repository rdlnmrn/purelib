module

public import Purelib.Geometry.Surfaces.Implicit.Curvature.Area.Patch
public import Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Quadrature
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-!
# Triangular trims of an original implicit graph

A transverse triangle restricts whole original fibers. The oriented boundary
uses the triangle's original edge clocks, and the signed curvature reading
uses its determinant-weighted tags on the same original graph.
-/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.Patch

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point
open Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar (Triangle)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond
open Purelib.Topology.Surface.Triangulation (Corner)

variable {equation : Sparse Rational 3} {ambient : Space.Box} {normal : Fin 3}
variable {first : DerivativeRanges equation ambient}

/-- A normalized nonnegative weighted sum stays in the interval of its three entries. -/
private theorem weighted_mem (range : Bounds) {a b c x y z : Rational}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (sum : a + b + c = 1)
    (hx : range.Contains x) (hy : range.Contains y) (hz : range.Contains z) :
    range.Contains (a * x + b * y + c * z) := by
  have lower : a * range.lower + b * range.lower + c * range.lower = range.lower := by
    calc
      _ = (a + b + c) * range.lower := by ring1
      _ = _ := by rw [sum, Fraction.Field.one_mul]
  have upper : a * range.upper + b * range.upper + c * range.upper = range.upper := by
    calc
      _ = (a + b + c) * range.upper := by ring1
      _ = _ := by rw [sum, Fraction.Field.one_mul]
  exact ⟨lower ▸ Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct
        (Arithmetic.mul_le_mul_of_nonneg_left_direct hx.1 ha)
        (Arithmetic.mul_le_mul_of_nonneg_left_direct hy.1 hb))
        (Arithmetic.mul_le_mul_of_nonneg_left_direct hz.1 hc),
    upper ▸ Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct
        (Arithmetic.mul_le_mul_of_nonneg_left_direct hx.2 ha)
        (Arithmetic.mul_le_mul_of_nonneg_left_direct hy.2 hb))
        (Arithmetic.mul_le_mul_of_nonneg_left_direct hz.2 hc)⟩

/-- Three original vertex admissions certify the entire closed transverse trim inside the graph's box. -/
public theorem triangle_contains (patch : Patch equation ambient normal) (triangle : Triangle)
    (verticesInside : ∀ position, patch.Contains (triangle.vertex position))
    {point : Point Rational} (inside : triangle.Contains point) : patch.Contains point := by
  obtain ⟨a, b, c, ha, hb, hc, sum, readback⟩ := inside
  have hx : patch.Contains triangle.first := verticesInside 0
  have hy : patch.Contains triangle.second := verticesInside 1
  have hz : patch.Contains triangle.third := verticesInside 2
  rw [← readback]
  exact ⟨weighted_mem _ ha hb hc sum hx.1 hy.1 hz.1, weighted_mem _ ha hb hc sum hx.2 hy.2 hz.2⟩

/-- The point at the selected depth on an oriented original trim side.

The side uses the given positive transverse order. Its two coordinates are
the original oriented edge at the given unit clock, and its normal clock
is the lower endpoint of the original graph's retained bracket.
-/
public def triangleSideLift (patch : Patch equation ambient normal) (triangle : Triangle)
    (verticesInside : ∀ position, patch.Contains (triangle.vertex position))
    (depth : Nat) (side : Fin 3) {time : Rational} (lower : 0 ≤ time) (upper : time ≤ 1) :
    Fin 3 → Rational :=
  patch.liftAt (triangle.edge side time)
    (patch.triangle_contains triangle verticesInside (triangle.edge_contains side time lower upper)) depth

/-- The finite side sample stays in the original equation's ambient box and projects to the exact trim clock. -/
public theorem triangleSideLift_inside (patch : Patch equation ambient normal) (triangle : Triangle)
    (verticesInside : ∀ position, patch.Contains (triangle.vertex position))
    (depth : Nat) (side : Fin 3) {time : Rational} (lower : 0 ≤ time) (upper : time ≤ 1) :
    let sample := patch.triangleSideLift triangle verticesInside depth side lower upper
    ambient.Contains sample ∧ patch.project sample = triangle.edge side time :=
  ⟨patch.liftAt_inside _ _ depth, patch.liftAt_project _ _ depth⟩

/-- The oriented trim side samples close at each original next vertex at the common graph depth. -/
public theorem triangleSideLift_next (patch : Patch equation ambient normal) (triangle : Triangle)
    (verticesInside : ∀ position, patch.Contains (triangle.vertex position)) (depth : Nat)
    (side : Fin 3) :
    patch.triangleSideLift triangle verticesInside depth side (time := 1) (by decide) (by decide) =
      patch.triangleSideLift triangle verticesInside depth (Corner.nextPosition side)
        (time := 0) (by decide) (by decide) := by
  have clocks : triangle.edge side 1 = triangle.edge (Corner.nextPosition side) 0 := by
    trans triangle.vertex (Corner.nextPosition side)
    · apply Point.ext <;> simp only [Triangle.edge, Affine.affineCombination] <;> ring1
    · symm
      apply Point.ext <;> simp only [Triangle.edge, Affine.affineCombination] <;> ring1
  let start : {tag // patch.Contains tag} := ⟨_, patch.triangle_contains triangle verticesInside
    (triangle.edge_contains side 1 (by decide) (by decide))⟩
  let finish : {tag // patch.Contains tag} := ⟨_, patch.triangle_contains triangle verticesInside
    (triangle.edge_contains (Corner.nextPosition side) 0 (by decide) (by decide))⟩
  have same : start = finish := Subtype.ext clocks
  exact congrArg (fun tag : {tag // patch.Contains tag} =>
    patch.liftAt tag.val tag.property depth) same

/-- An original zero on an oriented trim side is retained in its same original normal bracket.

Only the normal clock can differ from the finite side sample. The theorem
pays that difference by the exact dyadic width of the retained bracket.
-/
public theorem triangleSideLift_gap_le (patch : Patch equation ambient normal) (triangle : Triangle)
    (verticesInside : ∀ position, patch.Contains (triangle.vertex position))
    (depth : Nat) (side : Fin 3) {time : Rational} (lower : 0 ≤ time) (upper : time ≤ 1)
    {point : Fin 3 → Rational} (inside : ambient.Contains point) (zero : equation.eval point = 0)
    (onSide : patch.project point = triangle.edge side time) :
    Fraction.abs
      ((patch.triangleSideLift triangle verticesInside depth side lower upper) normal - point normal) ≤
      (1 / 2 : Rational) ^ depth * (ambient.axis normal).width := by
  have gap := patch.liftAt_gap_le inside zero depth
  dsimp only at gap
  have width := patch.selectedBracket_width (patch.project point) (patch.project_inside inside) depth
  let sample := fun tag : {tag // patch.Contains tag} => patch.liftAt tag.val tag.property depth normal
  let source : {tag // patch.Contains tag} := ⟨patch.project point, patch.project_inside inside⟩
  let target : {tag // patch.Contains tag} := ⟨triangle.edge side time,
    patch.triangle_contains triangle verticesInside (triangle.edge_contains side time lower upper)⟩
  have same : source = target := Subtype.ext onSide
  change Fraction.abs (sample target - point normal) ≤ _
  rw [← same]
  exact gap.trans_eq width

/-- The signed curvature area reading of the triangular trim at the requested finite depths.

The original implicit jet and original normal brackets determine every
density. The existing positive triangle rule supplies the integration
tags, their weights and their exact determinant normalization.
-/
public def triangleCurvature (patch : Patch equation ambient normal) (triangle : Triangle)
    (verticesInside : ∀ position, patch.Contains (triangle.vertex position))
    (jet : PolynomialJet first) (grid : QuarterPeriod.Quadrature) (depth count : Nat) : Rational :=
  triangle.quadrature count fun point inside =>
    jet.fullTurnValue normal grid
      (patch.liftAt point (patch.triangle_contains triangle verticesInside inside) depth)

/-- The original signed density range bounds the actual finite reading scaled by the exact trim area. -/
public theorem triangleCurvature_bounds (patch : Patch equation ambient normal) (triangle : Triangle)
    (verticesInside : ∀ position, patch.Contains (triangle.vertex position))
    (jet : PolynomialJet first) (grid : QuarterPeriod.Quadrature) (depth count : Nat) :
    let range := (patch.curvatureRange jet grid).val
    let reading := patch.triangleCurvature triangle verticesInside jet grid depth count
    triangle.doubleArea * range.lower * (1 / 2) ≤ reading ∧
      reading ≤ triangle.doubleArea * range.upper * (1 / 2) := by
  let range := patch.curvatureRange jet grid
  let density := fun point (inside : triangle.Contains point) =>
    jet.fullTurnValue normal grid
      (patch.liftAt point (patch.triangle_contains triangle verticesInside inside) depth)
  have mem (point : Point Rational) (inside : triangle.Contains point) :
      range.val.Contains (density point inside) :=
    range.property _ (patch.liftAt_inside _ _ depth)
  change _ ≤ triangle.quadrature count density ∧ triangle.quadrature count density ≤ _
  constructor
  · rw [← triangle.quadrature_constant count range.val.lower]
    exact triangle.quadrature_mono count _ _ fun point inside => (mem point inside).1
  · rw [← triangle.quadrature_constant count range.val.upper]
    exact triangle.quadrature_mono count _ _ fun point inside => (mem point inside).2

end Purelib.Geometry.Surfaces.Implicit.Graph.Patch
