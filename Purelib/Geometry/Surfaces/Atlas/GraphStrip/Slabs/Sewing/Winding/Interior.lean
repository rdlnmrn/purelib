module

public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Winding.Rays
public import Purelib.Geometry.Triangles.Containment.Ray
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Inverse
import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Edge.Tangent
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Actual local interior rays of the original sewn strip charts -/

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Point (RationalMap)
open Point.Vector (displacement transform)
open Point.Determinant (positionDeterminant)
open Purelib.Geometry.Triangles (StrictRay InteriorPoint)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.Topology.Surface.Triangulation (Corner)

variable {bankCount vertexCount : Nat} {strips : Fin bankCount → GraphStrip}
  {cuts : Fin bankCount → List Rational} {points : Fin vertexCount → Point Rational}
  {layout : Sewing strips cuts points}

/-- Read the already retained physical outgoing velocity in the original planar point coordinates. -/
@[expose] public def EdgeJetBank.outgoingVector (jets : EdgeJetBank layout) (corner : Corner layout.triangulation) :
    Point Rational :=
  let pair := jets.outgoingVelocity (parameter := (1 : Rational)) corner
  ⟨pair.re, pair.im⟩

/-- Read the already retained physical backwards velocity in the original planar point coordinates. -/
@[expose] public def EdgeJetBank.backwardsVector (jets : EdgeJetBank layout) (corner : Corner layout.triangulation) :
    Point Rational :=
  let pair := jets.backwardsVelocity (parameter := (1 : Rational)) corner
  ⟨pair.re, pair.im⟩

/-- A strict interior direction between the actual physical tangent rays enters the same source triangle.

The inverse Jacobian takes both original endpoint ray derivatives back to
their actual source displacements. Its determinant is the positive
reciprocal strip height. The original inverse chart therefore has strictly
positive derivatives for both vanishing barycentric weights and provides
a finite rational interior interval.
-/
public def strictInteriorRay (jets : EdgeJetBank layout) (corner : Corner layout.triangulation)
    (direction : Point Rational)
    (oriented : 0 < positionDeterminant (jets.outgoingVector corner) (jets.backwardsVector corner))
    (strict : 0 < positionDeterminant (jets.outgoingVector corner) direction ∧
      0 < positionDeterminant direction (jets.backwardsVector corner)) :
    StrictRay (strips (layout.source corner.face).1).inverse (points corner.vertex) direction
      (layout.sourcePoint corner) (layout.sourcePoint corner.next) (layout.sourcePoint corner.previous) := by
  let bank := (layout.source corner.face).1
  let strip := strips bank
  let regular := layout.regular bank
  let source := layout.sourcePoint corner
  let next := layout.sourcePoint corner.next
  let previous := layout.sourcePoint corner.previous
  let anchor := strip.forward.eval source
  let forward := RationalMap.Expressions.ofMap strip.forward
  let inverse := RationalMap.Expressions.ofMap strip.inverse
  let J := Matrix2.RationalFunctions.eval (Point.environment source) forward.jacobian
  let K := Matrix2.RationalFunctions.eval (Point.environment anchor) inverse.jacobian
  let width := strip.upperAt source.x - strip.lowerAt source.x
  have inside := layout.sourcePoint_inside corner
  have vertical := layout.sourcePoint_vertical corner
  have sourceInside : strip.box.Contains ⟨source.x, source.y⟩ :=
    ⟨inside.1, inside.2, vertical.1, vertical.2⟩
  have image := (GraphStrip.chart regular).image_mem source sourceInside
  have defined := GraphStrip.inverse_defined regular anchor image.1
  have inverseSource := (GraphStrip.chart regular).coordinates_position source sourceInside
  have widthPositive : 0 < width := Arithmetic.sub_pos_direct (regular.ordered source.x inside)
  have outVector : jets.outgoingVector corner = transform J (displacement source next) :=
    (jets.atCorner corner).tangent_start forward
  have backVector : jets.backwardsVector corner = transform J (displacement source previous) := by
    have original := (jets.atCorner corner.previous).tangent_finish_reverse forward
    rw [Corner.next_previous] at original
    exact original
  have outPull : transform K (jets.outgoingVector corner) = displacement source next :=
    (congrArg (transform K) outVector).trans
      (GraphStrip.inverse_jacobian_transform regular forward inverse source inside _)
  have backPull : transform K (jets.backwardsVector corner) = displacement source previous :=
    (congrArg (transform K) backVector).trans
      (GraphStrip.inverse_jacobian_transform regular forward inverse source inside _)
  have pullPositive (first last : Point Rational) (positive : 0 < positionDeterminant first last) :
      0 < positionDeterminant (transform K first) (transform K last) :=
    (Field.div_pos_direct positive widthPositive).trans_eq
      (GraphStrip.inverse_jacobian_determinant regular forward inverse source inside first last).symm
  have nativeOrientation := pullPositive _ _ oriented
  rw [outPull, backPull] at nativeOrientation
  have left := pullPositive _ _ strict.1
  have right := pullPositive _ _ strict.2
  rw [outPull] at left
  rw [backPull] at right
  let neighborhood := StrictRay.ofDirection strip.inverse inverse anchor direction source next previous
    defined inverseSource nativeOrientation ⟨left, right⟩
  exact Eq.ndrec (motive := fun point => StrictRay strip.inverse point direction source next previous)
    neighborhood (layout.sourcePoint_eval corner)

open Purelib.Geometry.Plane.Point.RationalMap.Affine (rayPoint)

/-- A strict barycentric witness in the actual original source triangle, with its genuine chart image. -/
public abbrev StrictSourceImage (corner : Corner layout.triangulation) (physical : Point Rational) :=
  {sample : InteriorPoint (layout.sourcePoint corner) (layout.sourcePoint corner.next)
    (layout.sourcePoint corner.previous) //
    (strips (layout.source corner.face).1).forward.eval sample.point = physical}

/-- The source sample stays in any horizontal interval containing its original triangle vertices. -/
private theorem interior_horizontal {base first last : Point Rational} (sample : InteriorPoint base first last)
    (span : Purelib.Data.Rat.Interval.Bounds) (baseInside : span.Contains base.x)
    (firstInside : span.Contains first.x) (lastInside : span.Contains last.x) :
    span.Contains sample.point.x := by
  let a := sample.firstWeight
  let b := sample.secondWeight
  let c := sample.thirdWeight
  have point : sample.point.x = a * base.x + b * first.x + c * last.x :=
    congrArg Point.x sample.point_eq
  have weighted (value : Rational) : a * value + b * value + c * value = value := by
    calc
      _ = (a + b + c) * value := by ring1
      _ = _ := by rw [sample.normalized, one_mul]
  have lower := Arithmetic.add_le_add_direct
    (Arithmetic.add_le_add_direct
      (Arithmetic.mul_le_mul_of_nonneg_left_direct baseInside.1 sample.firstPositive.le)
      (Arithmetic.mul_le_mul_of_nonneg_left_direct firstInside.1 sample.secondPositive.le))
    (Arithmetic.mul_le_mul_of_nonneg_left_direct lastInside.1 sample.thirdPositive.le)
  have upper := Arithmetic.add_le_add_direct
    (Arithmetic.add_le_add_direct
      (Arithmetic.mul_le_mul_of_nonneg_left_direct baseInside.2 sample.firstPositive.le)
      (Arithmetic.mul_le_mul_of_nonneg_left_direct firstInside.2 sample.secondPositive.le))
    (Arithmetic.mul_le_mul_of_nonneg_left_direct lastInside.2 sample.thirdPositive.le)
  exact ⟨((weighted span.lower).symm.trans_le lower).trans_eq point.symm,
    (point.trans_le upper).trans_eq (weighted span.upper)⟩

/-- The actual finite ray witness has its original physical image at every admitted positive clock. -/
public def strictInteriorPoint (corner : Corner layout.triangulation) (direction : Point Rational)
    (neighborhood : StrictRay (strips (layout.source corner.face).1).inverse (points corner.vertex) direction
      (layout.sourcePoint corner) (layout.sourcePoint corner.next) (layout.sourcePoint corner.previous))
    (time : Rational) (positive : 0 < time) (bounded : time ≤ neighborhood.radius) :
    StrictSourceImage corner (rayPoint (points corner.vertex) direction time) := by
  let bank := (layout.source corner.face).1
  let strip := strips bank
  let physical := rayPoint (points corner.vertex) direction time
  let sample := neighborhood.interior time positive bounded
  have originalInside := interior_horizontal sample.val strip.horizontal (layout.sourcePoint_inside corner)
    (layout.sourcePoint_inside corner.next) (layout.sourcePoint_inside corner.previous)
  have originalX := (congrArg Point.x sample.property).trans (strip.inverse_eval_x physical)
  have horizontal : strip.horizontal.Contains physical.x := originalX ▸ originalInside
  exact ⟨sample.val, (congrArg strip.forward.eval sample.property).trans
    (GraphStrip.forward_inverse_eval (layout.regular bank) physical horizontal)⟩

end Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing
