module

public import Purelib.Integration.Path.Dyadic.RadialTriangles
public import Purelib.Geometry.Rational.Affine
public import Purelib.Geometry.Rational.Box.Bounds
import Purelib.Geometry.Rational.Affine.Segment
import Purelib.Geometry.Rational.Box.Segment
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Physical spans of the retained radial-and-rim refined faces -/

namespace Purelib.Integration.Path.Dyadic.RadialTriangles.Parameters

open Purelib.Data
open Gaussian.Basic (Canonical)
open Gaussian.Norm.Basic (normSq normSq_nonneg normSq_zero)
open Gaussian.Norm.Bounds (normSq_add_le_two)
open Rat.Fraction.Order
open Purelib.Geometry.Rational
open Purelib.Geometry.Rectangle.Partition.PreparedBoxTriangulation (boxTriangles)

/-- The nested affine interpolation stays in the same convex rational box. -/
private theorem point_inside {box : Box} {apex first last parameter : Canonical}
    (apexInside : box.Contains apex) (firstInside : box.Contains first) (lastInside : box.Contains last)
    (unit : RadialTriangles.unitBox.Contains parameter) :
    box.Contains (Affine.Triangle.point apex first last parameter.re parameter.im) :=
  Box.contains_line apexInside (Box.contains_line firstInside lastInside unit.2.2) ⟨unit.1, unit.2.1⟩

/-- Radial and longitudinal movements in the same affine triangle obey one squared-distance bound. -/
private theorem point_distance {box : Box} {apex first last source target : Canonical}
    (apexInside : box.Contains apex) (firstInside : box.Contains first) (lastInside : box.Contains last)
    (sourceUnit : RadialTriangles.unitBox.Contains source) (targetUnit : RadialTriangles.unitBox.Contains target) :
    normSq (Affine.Triangle.point apex first last source.re source.im -
      Affine.Triangle.point apex first last target.re target.im) ≤
      (2 * box.diagonalSq) * normSq (source - target) := by
  let line := Affine.line first (last - first)
  let forward (clock : Canonical) := Affine.Triangle.point apex first last clock.re clock.im
  let middle := Affine.line apex (line source.im - apex) target.re
  let radial := forward source - middle
  let angular := middle - forward target
  let factor := box.diagonalSq
  have radialRead : normSq radial = normSq (line source.im - apex) * (source.re - target.re) ^ 2 :=
    Affine.normSq_line_sub apex (line source.im - apex) source.re target.re
  have radialBound : normSq radial ≤ factor * (source.re - target.re) ^ 2 :=
    radialRead.trans_le (Arithmetic.mul_le_mul_of_nonneg_right_direct
      (Box.normSq_sub_le_diagonalSq (Box.contains_line firstInside lastInside sourceUnit.2.2) apexInside)
      (Arithmetic.sq_nonneg_direct _))
  have axisBound : normSq (line source.im - line target.im) ≤ factor * (source.im - target.im) ^ 2 :=
    (Affine.normSq_line_sub first (last - first) source.im target.im).trans_le
      (Arithmetic.mul_le_mul_of_nonneg_right_direct (Box.normSq_sub_le_diagonalSq lastInside firstInside)
        (Arithmetic.sq_nonneg_direct _))
  have axisNonnegative := (normSq_nonneg (line source.im - line target.im)).trans axisBound
  have zeroBound : normSq (apex - apex) ≤ factor * (source.im - target.im) ^ 2 :=
    ((congrArg normSq (Gaussian.Basic.sub_self apex)).trans normSq_zero).trans_le axisNonnegative
  have angularBound : normSq angular ≤ factor * (source.im - target.im) ^ 2 :=
    Affine.Segment.normSq_line_sub_line_le_of_endpoint_bounds apex (line source.im)
      apex (line target.im) zeroBound axisBound ⟨targetUnit.1, targetUnit.2.1⟩
  have vectorRead : forward source - forward target = radial + angular := by
    dsimp only [radial, angular]
    ring1
  have parameterRead :
      normSq (source - target) = (source.re - target.re) ^ 2 + (source.im - target.im) ^ 2 := by
    rw [Gaussian.Norm.Basic.normSq_eq_canonical]
    simp only [Gaussian.Basic.Canonical.normSq, Gaussian.Basic.sub_re, Gaussian.Basic.sub_im]
    ring1
  change normSq (forward source - forward target) ≤ _
  rw [vectorRead, parameterRead]
  exact (normSq_add_le_two radial angular).trans
    ((Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct radialBound angularBound)
      (by decide)).trans_eq (by ring1))

/-- Each face of the actual parameter mesh stays in the original chart and its two spans shrink in both clocks.

The original apex and both ordered rim points lie in the same convex box.
The two squared physical displacements from the retained face's first
vertex use that box's fixed diagonal and the actual refined parameter
leaf diagonal.
-/
public theorem fanFaceGeometry {depth : Nat} (parameters : RadialTriangles.Parameters depth)
    (box : Box) (apex first last : Canonical)
    (apexInside : box.Contains apex) (firstInside : box.Contains first) (lastInside : box.Contains last)
    (face : Fin (boxTriangles parameters.mesh.partition.leaves).length) :
    let mesh := parameters.mesh.mesh
    let triangle := mesh.triangulation.faces face
    let mapped (vertex : Fin mesh.vertices.length) :=
      let clock := mesh.coordinate vertex
      Affine.Triangle.point apex first last clock.re clock.im
    let first := mapped triangle.first
    let second := mapped triangle.second
    let third := mapped triangle.third
    box.Contains first ∧ box.Contains second ∧ box.Contains third ∧
      normSq (second - first) ≤ (2 * box.diagonalSq) * parameters.mesh.partition.leafDiagonalSq ∧
      normSq (third - first) ≤ (2 * box.diagonalSq) * parameters.mesh.partition.leafDiagonalSq := by
  intro mesh triangle mapped source second third
  let clock := mesh.coordinate
  let parent := parameters.mesh.partition.parent
  let target := RadialTriangles.unitBox
  let bound := 2 * box.diagonalSq
  have parentRead {point : Canonical} (inside : parent.Contains point) : target.Contains point :=
    Eq.mp (congrArg (fun b : Box => b.Contains point) parameters.parent_eq) inside
  have spans := parameters.mesh.face_geometry face
  have a := parentRead spans.1
  have b := parentRead spans.2.1
  have c := parentRead spans.2.2.1
  have diagonalNonnegative := (normSq_nonneg (last - first)).trans (Box.normSq_sub_le_diagonalSq lastInside firstInside)
  have nonnegative : 0 ≤ bound := Arithmetic.mul_nonneg_direct (by decide) diagonalNonnegative
  exact ⟨point_inside apexInside firstInside lastInside a,
    point_inside apexInside firstInside lastInside b,
    point_inside apexInside firstInside lastInside c,
    (point_distance apexInside firstInside lastInside b a).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct spans.2.2.2.1 nonnegative),
    (point_distance apexInside firstInside lastInside c a).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct spans.2.2.2.2 nonnegative)⟩

end Purelib.Integration.Path.Dyadic.RadialTriangles.Parameters
