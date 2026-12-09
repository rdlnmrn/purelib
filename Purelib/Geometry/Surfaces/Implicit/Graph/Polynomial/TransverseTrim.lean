module

public import Purelib.Geometry.Surfaces.Implicit.Graph.Polynomial.Period
public import Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Chart.Period
public import Purelib.Geometry.Triangles.AffineCut
import Purelib.Geometry.Triangles.AffineCut.Containment
public import Purelib.Geometry.Polygons.SignedArea.CoordinateFan
import Purelib.Data.Fin.Cases
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring
import Purelib.Geometry.Triangles.SignedArea

/-! # Ambient transverse clipping of a rational polynomial graph triangle -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.TransverseTrim

open Purelib.Approximation.Gaussian.Observation (Request)
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point
open Purelib.Geometry.Plane.Point.Vector (displacement)
open Purelib.Geometry.Polygons.SignedArea
open Purelib.Geometry.Rational.Polygon.Vertical (Region)
open Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar (Triangle)
open Purelib.Geometry.Triangles
open Purelib.Geometry.Triangles.AffineCut (Apex CrossingCache)
open Purelib.Geometry.Triangles.SignedArea (coordinateTriangleArea)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

/-- The original ambient affine plane level in positive transverse coordinate order.

The directed anchors specify an affine half-space that is constant along the
original graph's normal fibers. Its nonnegative side is kept.
-/
@[expose] public def level (normal : Fin 3) (first last : Canonical) (physical : Vector3 Rational) : Rational :=
  AffineCut.level first last (CoordinateFan.coordinate (polynomialCoordinates normal physical))

/-- Compute directed line anchors for the transverse inequality `a*x + b*y ≤ c`.

A nonzero coefficient gives an intercept. The direction `(-b, a)`
fixes the kept side without a normalization or square root.
-/
@[expose] public def coefficientLine (a b c : Rational) : Canonical × Canonical :=
  let start : Canonical := if a = 0 then ⟨0, c / b⟩ else ⟨c / a, 0⟩
  (start, ⟨start.re - b, start.im + a⟩)

/-- The generated affine line reads the literal ambient inequality in the original chart coordinates. -/
public theorem coefficientLevel (a b c : Rational) (nonconstant : ¬ (a = 0 ∧ b = 0))
    (normal : Fin 3) (physical : Vector3 Rational) :
    level normal (coefficientLine a b c).1 (coefficientLine a b c).2 physical =
      c - a * (polynomialCoordinates normal physical).x - b * (polynomialCoordinates normal physical).y := by
  let point := polynomialCoordinates normal physical
  unfold level coefficientLine
  by_cases zero : a = 0
  · rw [ite_eq_left zero, AffineCut.level_eq]
    have cancel := Fraction.Field.div_mul_cancel_of_ne c b (fun equal => nonconstant ⟨zero, equal⟩)
    calc
      _ = (c / b) * b - a * point.x - b * point.y := by
        rw [zero]
        dsimp only [CoordinateFan.coordinate]
        ring1
      _ = _ := by rw [cancel]
  · rw [ite_eq_right zero, AffineCut.level_eq]
    have cancel := Fraction.Field.div_mul_cancel_of_ne c a zero
    calc
      _ = (c / a) * a - a * point.x - b * point.y := by
        dsimp only [CoordinateFan.coordinate]
        ring1
      _ = _ := by rw [cancel]

set_option genInjectivity false in
/-- The retained apex clipping of an original counterclockwise chart triangle.

The active branch keeps the selected positive half-plane. Both plane meets
and the ordered apex child are retained by the existing affine cut owner.
-/
public structure ApexClip (first last : Canonical) (source : Triangle) where
  /-- The actual original cyclic corner occurrence selected by the finite cut. -/
  apex : Apex first last (CoordinateFan.triangle source.first source.second source.third)
  /-- The selected apex lies strictly on the kept side of the original plane. -/
  retained : apex.2.val = true
  /-- The original cached intersections and sewn cut children at that apex. -/
  cut : CrossingCache first last (CoordinateFan.triangle source.first source.second source.third) apex

set_option genInjectivity false in
/-- The original affine classification together with the implemented apex clip.

Classification outside the apex branch records its actual on-plane,
one-sided or opposite-apex evidence.
-/
public inductive Outcome (first last : Canonical) (source : Triangle)
  | clipped (value : ApexClip first last source)
  | onPlane (readings : AffineCut.OnLine first last (CoordinateFan.triangle source.first source.second source.third))
  | oneSide (positive : Bool)
      (readings : AffineCut.InHalf positive first last (CoordinateFan.triangle source.first source.second source.third))
      (nonzero : ¬ AffineCut.OnLine first last (CoordinateFan.triangle source.first source.second source.third))
  | oppositeApex (apex : Apex first last (CoordinateFan.triangle source.first source.second source.third))
      (opposite : apex.2.val = false)

/-- Classify and clip the original chart by its ambient transverse half-plane.

The procedure computes each cut fraction and intersection through the
original affine cut constructor when the selected apex is retained.
-/
public def clip (first last : Canonical) (source : Triangle) : Outcome first last source :=
  let coordinates := CoordinateFan.triangle source.first source.second source.third
  match AffineCut.classify first last coordinates with
  | .inl onPlane => .onPlane onPlane.property
  | .inr (.inl oneSide) => .oneSide oneSide.val oneSide.property.1 oneSide.property.2
  | .inr (.inr apex) =>
    if retained : apex.2.val = true then
      .clipped ⟨apex, retained, AffineCut.acquireCrossing first last coordinates apex⟩
    else
      .oppositeApex apex (match sign : apex.2.val with
        | false => rfl
        | true => False.elim (retained sign))

/-- Clip an original graph chart directly from its ambient transverse coefficients.

A constant inequality identifies both zero direction coefficients. For a
nonconstant inequality the ordinary affine classifier consumes the actual
computed anchors and retains its original typed outcome.
-/
public def clipCoefficients (a b c : Rational) (source : Triangle) :
    {_constant : Unit // a = 0 ∧ b = 0} ⊕
      {_outcome : Outcome (coefficientLine a b c).1 (coefficientLine a b c).2 source //
        ¬ (a = 0 ∧ b = 0)} :=
  if constant : a = 0 ∧ b = 0 then .inl ⟨(), constant⟩
  else
    let anchors := coefficientLine a b c
    .inr ⟨clip anchors.1 anchors.2 source, constant⟩

namespace ApexClip

variable {first last : Canonical} {source : Triangle} (saved : ApexClip first last source)

/-- Coordinate area is half the same oriented triangle's displacement determinant. -/
private theorem area_eq (a b c : Point Rational) :
    coordinateTriangleArea (CoordinateFan.coordinate a) (CoordinateFan.coordinate b)
        (CoordinateFan.coordinate c) =
      Determinant.positionDeterminant (displacement a b)
        (displacement a c) / 2 := by
  change coordinateTriangleArea (CoordinateFan.triangle a b c).first
    (CoordinateFan.triangle a b c).second (CoordinateFan.triangle a b c).third = _
  refine (CoordinateFan.triangle_area a b c).trans (congrArg (fun area : Rational => area / 2) ?_)
  dsimp only [SignedArea.triangleDoubleSignedArea, Determinant.positionDeterminant, displacement]
  ring1

/-- The oriented area of the original coordinate triangle is strictly positive. -/
private theorem sourceArea :
    0 < coordinateTriangleArea (CoordinateFan.coordinate source.first) (CoordinateFan.coordinate source.second)
      (CoordinateFan.coordinate source.third) := by
  rw [area_eq]
  exact Field.div_pos_direct source.positive (by decide +kernel)

/-- The positively oriented retained parameter triangle of the ambient clip. -/
public def triangle : Triangle := by
  let child := saved.cut.children.1
  let a : Point Rational := ⟨child.first.re, child.first.im⟩
  let b : Point Rational := ⟨child.second.re, child.second.im⟩
  let c : Point Rational := ⟨child.third.re, child.third.im⟩
  have area : 0 < coordinateTriangleArea child.first child.second child.third := by
    change 0 < coordinateTriangleArea saved.cut.children.1.first
      saved.cut.children.1.second saved.cut.children.1.third
    rw [saved.cut.areas.1, saved.cut.original_area]
    exact Arithmetic.mul_pos_direct
      (Arithmetic.mul_pos_direct saved.cut.bounds.1.1 saved.cut.bounds.2.1) (sourceArea (source := source))
  have scaled : 0 < Determinant.positionDeterminant
      (displacement a b)
      (displacement a c) / 2 :=
    (area_eq a b c).symm ▸ area
  refine ⟨a, b, c, (show (0 : Rational) = 0 * 2 by ring1).trans_lt ?_⟩
  exact (Field.lt_div_iff_pos (by decide +kernel : (0 : Rational) < 2)).mp scaled

/-- The retained positive triangle uses the original apex and two ordered plane meets. -/
public theorem triangle_vertices :
    saved.triangle.first = ⟨saved.cut.original.first.re, saved.cut.original.first.im⟩ ∧
      saved.triangle.second = ⟨saved.cut.points.1.re, saved.cut.points.1.im⟩ ∧
      saved.triangle.third = ⟨saved.cut.points.2.re, saved.cut.points.2.im⟩ := by
  have child := (congrArg Prod.fst saved.cut.children_eq).trans
    (AffineCut.childFactory_first saved.cut.original saved.cut.points.1 saved.cut.points.2)
  have first := congrArg (fun value : CoordinateTriangle =>
    (⟨value.first.re, value.first.im⟩ : Point Rational)) child
  have second := congrArg (fun value : CoordinateTriangle =>
    (⟨value.second.re, value.second.im⟩ : Point Rational)) child
  have third := congrArg (fun value : CoordinateTriangle =>
    (⟨value.third.re, value.third.im⟩ : Point Rational)) child
  exact ⟨first, second, third⟩

/-- Cyclic starting occurrence preserves the original chart triangle's closed domain. -/
private theorem original_contains (point : Point Rational) :
    LiesOnTriangle point ⟨saved.cut.original.first.re, saved.cut.original.first.im⟩
      ⟨saved.cut.original.second.re, saved.cut.original.second.im⟩
      ⟨saved.cut.original.third.re, saved.cut.original.third.im⟩ ↔ source.Contains point := by
  rw [saved.cut.original_eq]
  rcases Purelib.Data.Fin.Cases.three saved.apex.1 with head | middle | tail
  · rw [head, AffineCut.rotate_zero]
    exact Iff.rfl
  · rw [middle, AffineCut.rotate_one]
    exact ⟨fun inside => inside.rotate.rotate, fun inside => inside.rotate⟩
  · rw [tail, AffineCut.rotate_two]
    exact ⟨fun inside => inside.rotate, fun inside => inside.rotate.rotate⟩

/-- The retained parameter triangle covers exactly the original chart in the kept half-plane. -/
public theorem contains_iff (point : Point Rational) :
    saved.triangle.Contains point ↔
      source.Contains point ∧ 0 ≤ AffineCut.level first last (CoordinateFan.coordinate point) := by
  have exactCut := saved.cut.first_contains_iff point
  rw [saved.retained, AffineCut.reading_true] at exactCut
  refine exactCut.trans ?_
  constructor
  · intro inside
    exact ⟨(saved.original_contains point).mp inside.1, inside.2⟩
  · intro inside
    exact ⟨(saved.original_contains point).mpr inside.1, inside.2⟩

/-- The derived chart domain is exactly the original sparse graph cut by the ambient inequality. -/
public theorem trimmed_iff (height : Sparse Rational 2) (normal : Fin 3) (physical : Vector3 Rational) :
    PolynomialTrimmed height normal saved.triangle.Contains physical ↔
      PolynomialTrimmed height normal source.Contains physical ∧ 0 ≤ level normal first last physical := by
  constructor
  · intro inside
    have kept := (saved.contains_iff (polynomialCoordinates normal physical)).mp inside.2
    exact ⟨⟨inside.1, kept.1⟩, kept.2⟩
  · intro inside
    exact ⟨inside.1.1, (saved.contains_iff (polynomialCoordinates normal physical)).mpr ⟨inside.1.2, inside.2⟩⟩

/-- The retained sparse graph is exactly the original chart with the literal ambient coefficient bound. -/
public theorem trimmed_coefficients_iff {a b c : Rational}
    (saved : ApexClip (coefficientLine a b c).1 (coefficientLine a b c).2 source)
    (nonconstant : ¬ (a = 0 ∧ b = 0)) (height : Sparse Rational 2) (normal : Fin 3)
    (physical : Vector3 Rational) :
    PolynomialTrimmed height normal saved.triangle.Contains physical ↔
      PolynomialTrimmed height normal source.Contains physical ∧
        0 ≤ c - a * (polynomialCoordinates normal physical).x - b * (polynomialCoordinates normal physical).y := by
  have domain := saved.trimmed_iff height normal physical
  rw [coefficientLevel a b c nonconstant normal physical] at domain
  exact domain

/-- Every directed child side lifts to the original graph inside the ambient trim.

The unit side clock uses the same sparse surface position as the parent
chart and the same weak half-space inequality as the original clip.
-/
public theorem edge_onTrim (height : Sparse Rational 2) (normal : Fin 3) (position : Fin 3) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    let physical := polynomialPosition height normal (saved.triangle.edge position time)
    PolynomialTrimmed height normal source.Contains physical ∧ 0 ≤ level normal first last physical := by
  apply (saved.trimmed_iff height normal _).mp
  exact (polynomialChart height normal saved.triangle.Contains).image_mem _
    (saved.triangle.edge_contains position time lower upper)

/-- The new directed clip edge runs from the first retained meet to the second, in the original plane. -/
public theorem edge_level (height : Sparse Rational 2) (normal : Fin 3) (time : Rational) :
    level normal first last (polynomialPosition height normal (saved.triangle.edge 1 time)) = 0 := by
  rw [level, polynomialCoordinates_position]
  have edge : CoordinateFan.coordinate (saved.triangle.edge 1 time) =
      Rational.Affine.line saved.cut.points.1 (saved.cut.points.2 - saved.cut.points.1) time := by
    change CoordinateFan.coordinate (Affine.affineCombination (1 - time) saved.triangle.second
      time saved.triangle.third) = _
    rw [saved.triangle_vertices.2.1, saved.triangle_vertices.2.2]
    apply Gaussian.Basic.Canonical.ext <;>
      dsimp only [CoordinateFan.coordinate, Affine.affineCombination, Rational.Affine.line,
        Gaussian.Basic.add_re, Gaussian.Basic.add_im,
        Gaussian.Basic.mul_re, Gaussian.Basic.mul_im,
        Gaussian.Basic.sub_re, Gaussian.Basic.sub_im,
        Gaussian.Cast.ofCoordinate_re, Gaussian.Cast.ofCoordinate_im] <;> ring1
  rw [edge, ← AffineCut.reading_true, AffineCut.reading_affine, AffineCut.reading_true,
    AffineCut.reading_true, saved.cut.points_level.1, saved.cut.points_level.2]
  ring1

/-- Run the polynomial graph's existing signed period reader on the derived directed clip loop.

The metric still uses the original sparse height. The loop is the retained
positive child in its actual cyclic order, with the new clip at edge one.
-/
public def readPeriod (height : Sparse Rational 2) (request : Request) :
    Region.LoopsRequestedPeriodOutcome saved.triangle.boundaryLoop (polynomialMetric height) request 0 :=
  readPolynomialPeriod height saved.triangle.boundaryLoop request

end ApexClip

end Purelib.Geometry.Surfaces.Implicit.Graph.TransverseTrim
