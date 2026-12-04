module

public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap.Differential
public import Purelib.RationalFunctions.Curve.Turning.Map
import Purelib.Data.Vector.Basic
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-!
# The original chord cap as an actual retained rational map

The supplied original arc preparation supplies its stored cleared-coordinate
polynomials to the map conversion. One converted arc map and one original
scale/complement pair construct both chord coordinates. Their actual image
is the same original cap parameterization, with its same coverage and inverse
owners. This supplies the rational-map coefficient owner for later pullbacks.
-/

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap.Map

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Data.Rat
open Purelib.RationalFunctions.Curve.RationalCurve

variable {boundaries : Boundaries} {index : Quadrant}

/-- Construct both original chord-map coordinates from one conversion of the same supplied arc preparation. -/
@[expose] def ofPrepared (prepared : Turning.Prepared (boundaries.curve index 1) 0 1) : RationalMap :=
  let arc := prepared.rationalMap 1
  let denominator := arc.x.denominator
  let chord := Sparse.atom 0
  let fixed := Sparse.mul (Sparse.sub (Sparse.constant 1) chord) denominator
  let axis := Quadrant.axis index
  let first := Sparse.add (Sparse.mul (Sparse.constant axis.x) fixed) (Sparse.mul chord arc.x.numerator)
  let second := Sparse.add (Sparse.mul (Sparse.constant axis.y) fixed) (Sparse.mul chord arc.y.numerator)
  ⟨⟨first, denominator⟩, ⟨second, denominator⟩⟩

/-- Both original chord coordinates consume the exact same original converted arc denominator cache. -/
theorem denominator_eq (prepared : Turning.Prepared (boundaries.curve index 1) 0 1) :
    (ofPrepared prepared).x.denominator = (prepared.rationalMap 1).x.denominator ∧
      (ofPrepared prepared).y.denominator = (prepared.rationalMap 1).x.denominator := ⟨rfl, rfl⟩

/-- The same original stored arc denominator proves that the actual chord-map owner is defined on the whole plane. -/
theorem defined (prepared : Turning.Prepared (boundaries.curve index 1) 0 1) (point : Point Rational) :
    (ofPrepared prepared).Defined point := by
  have original := prepared.rationalMap_defined 1 point (boundaries.defined index 1 point.y)
  exact ⟨original.1, original.1⟩

/-- The actual shared homogeneous denominator gives the affine chord quotient without rebuilding a denominator. -/
private theorem affine_quotient (scale axis numerator denominator : Rational) (defined : denominator ≠ 0) :
    (axis * ((1 - scale) * denominator) + scale * numerator) / denominator =
      (1 - scale) * axis + scale * (numerator / denominator) := by
  apply Fraction.Field.mul_right_cancel_of_ne defined
  rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ defined]
  calc
    _ = (1 - scale) * axis * denominator + scale * ((numerator / denominator) * denominator) := by
      rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ defined]
      ring1
    _ = _ := by ring1

/-- The actual converted chord-map owner reads the same original cap point at the original supplied scale and time. -/
theorem eval (prepared : Turning.Prepared (boundaries.curve index 1) 0 1) (point : Point Rational) :
    (ofPrepared prepared).eval point = parameterize boundaries index point.x point.y := by
  let arc := prepared.rationalMap 1
  have arcDomain : arc.Defined point := prepared.rationalMap_defined 1 point (boundaries.defined index 1 point.y)
  have arcReading : arc.eval point = boundaries.point index 1 point.y :=
    prepared.rationalMap_eval 1 point (boundaries.defined index 1 point.y)
  have first := congrArg Point.x arcReading
  have second := congrArg Point.y arcReading
  apply Point.ext
  · change (Sparse.add
      (Sparse.mul (Sparse.constant (Quadrant.axis index).x)
        (Sparse.mul (Sparse.sub (Sparse.constant 1) (Sparse.atom 0)) arc.x.denominator))
      (Sparse.mul (Sparse.atom 0) arc.x.numerator)).eval (Point.environment point) /
        arc.x.denominator.eval (Point.environment point) = _
    rewrite [Sparse.eval_add, Sparse.eval_mul, Sparse.eval_constant, Sparse.eval_mul,
      Sparse.eval_sub, Sparse.eval_constant, Sparse.eval_atom, Sparse.eval_mul, Sparse.eval_atom]
    rewrite [affine_quotient _ _ _ _ arcDomain.1]
    change (1 - point.x) * (Quadrant.axis index).x + point.x * (arc.eval point).x = _
    rewrite [first]
    rfl
  · change (Sparse.add
      (Sparse.mul (Sparse.constant (Quadrant.axis index).y)
        (Sparse.mul (Sparse.sub (Sparse.constant 1) (Sparse.atom 0)) arc.x.denominator))
      (Sparse.mul (Sparse.atom 0) arc.y.numerator)).eval (Point.environment point) /
        arc.x.denominator.eval (Point.environment point) = _
    rewrite [Sparse.eval_add, Sparse.eval_mul, Sparse.eval_constant, Sparse.eval_mul,
      Sparse.eval_sub, Sparse.eval_constant, Sparse.eval_atom, Sparse.eval_mul, Sparse.eval_atom]
    rewrite [affine_quotient _ _ _ _ arcDomain.1]
    change (1 - point.x) * (Quadrant.axis index).y + point.x * (arc.eval point).y = _
    rewrite [second]
    rfl

/-- The original unit parameter square maps into the same actual original cap through its converted owner. -/
theorem contains (prepared : Turning.Prepared (boundaries.curve index 1) 0 1) (point : Point Rational)
    (scaleLower : 0 ≤ point.x) (scaleUpper : point.x ≤ 1) (timeLower : 0 ≤ point.y) (timeUpper : point.y ≤ 1) :
    Contains index ((ofPrepared prepared).eval point) := by
  rewrite [eval]
  exact parameterize_contains boundaries index point.x point.y scaleLower scaleUpper timeLower timeUpper

/-- Every original rational cap point has the same constructed inverse in this actual converted map owner. -/
theorem covers (prepared : Turning.Prepared (boundaries.curve index 1) 0 1) (point : Point Rational)
    (inside : Contains index point) : (ofPrepared prepared).eval (coordinates index point) = point := by
  rewrite [eval]
  exact (Cap.covers boundaries index point inside).2.2.2.2

/-- The original computed cap coordinates read both actual noncollapsed parameters of the converted map owner. -/
theorem coordinates_eval (prepared : Turning.Prepared (boundaries.curve index 1) 0 1) (point : Point Rational)
    (scalePositive : 0 < point.x) (scaleUpper : point.x ≤ 1) (timePositive : 0 < point.y) (timeUpper : point.y ≤ 1) :
    coordinates index ((ofPrepared prepared).eval point) = point := by
  rewrite [eval]
  exact coordinates_parameterize boundaries index point.x point.y scalePositive scaleUpper timePositive timeUpper

/-- Store the four converted original chord maps once from the same supplied original preparation bank. -/
@[expose] def ofPreparations (preparations : Boundaries.Preparations boundaries) : Data.Vector RationalMap 4 :=
  vectorOfFn (fun index => ofPrepared (preparations.get index))

/-- Reading the converted map bank consumes the same supplied original bounded preparation occurrence. -/
theorem ofPreparations_get (preparations : Boundaries.Preparations boundaries) (index : Quadrant) :
    (ofPreparations preparations).get index = ofPrepared (preparations.get index) :=
  vectorOfFn_apply _ index

/-- The same retained rational cap map sends strict chord scale and positive arc time into its open disk sector. -/
theorem strict_contains (prepared : Turning.Prepared (boundaries.curve index 1) 0 1) (point : Point Rational)
    (scalePositive : 0 < point.x) (scaleUpper : point.x < 1)
    (timePositive : 0 < point.y) (timeUpper : point.y ≤ 1) :
    Sector.StrictContains index ((ofPrepared prepared).eval point) := by
  rewrite [eval]
  exact Cap.strict_contains boundaries index point.x point.y scalePositive scaleUpper timePositive timeUpper

end Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap.Map
