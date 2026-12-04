module

public import Purelib.Geometry.Space.Sphere.Stereographic.RadialTransport
public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Boundaries
public import Purelib.Geometry.Space.Sphere.Equator
public import Purelib.Data.Vector.Basic
public import Purelib.Data.Vector.Dependent
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-!
# The original sector's chronologically joined parallel field

The exact outward and inward radial fields use the original round metric.
The middle field uses the original quarter arc's equatorial parallel frame.
Each later field receives the actual endpoint of the preceding field.
-/

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Sector.Transport

open Purelib.Data
open Rat.Fraction (Rational)
open Gaussian.Basic (Canonical)
open Gaussian.Scale (scale scale_re scale_im)
open Purelib.Data.Vector (DependentVector)
open Purelib.Data renaming Vector → VectorData
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Metric (Field Gram Connection)
open Purelib.Geometry.Space.Sphere
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve (Differential)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Multivariate (RationalFunction)

/-- Read a vector in the equatorial frame at the actual original start point. -/
def arcCoefficients (point : Point Rational) (initial : Canonical) : Point Rational :=
  ⟨-point.y * initial.re + point.x * initial.im, point.x * initial.re + point.y * initial.im⟩

/-- The equatorial frame reproduces the supplied vector at its original unit point. -/
private theorem arcValue_start (point : Point Rational) (initial : Canonical)
    (unit : radiusSquared.eval (Point.environment point) = 1) :
    Equator.chartValue point (arcCoefficients point initial) = ⟨initial.re, initial.im⟩ := by
  have squared := (radiusSquared_eval point).symm.trans unit
  apply Point.ext
  · calc
      _ = initial.re * (point.x * point.x + point.y * point.y) := by
        dsimp only [Equator.chartValue, arcCoefficients]
        ring1
      _ = _ := by rewrite [squared]; ring1
  · calc
      _ = initial.im * (point.x * point.x + point.y * point.y) := by
        dsimp only [Equator.chartValue, arcCoefficients]
        ring1
      _ = _ := by rewrite [squared]; ring1

/-- The equator field starts from the actual supplied outward terminal coordinate. -/
private def alongArc (boundaries : Boundaries) (quarter : Quadrant) (outwardTerminal : Canonical) : RationalCurve :=
  let coefficients := arcCoefficients (boundaries.point quarter 1 0) outwardTerminal
  Equator.chartCurve (boundaries.curve quarter 1) coefficients

/-- Scaling an original chart vector by zero gives the original coordinate origin. -/
private theorem scaleZero (vector : Canonical) : scale 0 vector = 0 := by
  apply Gaussian.Basic.ext <;> simp only [scale_re, scale_im, Gaussian.Basic.zero_re, Gaussian.Basic.zero_im] <;> ring1

/-- Scaling an original chart vector by one preserves its coordinates. -/
private theorem scaleOne (vector : Canonical) : scale 1 vector = vector := by
  apply Gaussian.Basic.ext <;> simp only [scale_re, scale_im] <;> ring1

/-- Adopt the same original outward radial curve as an affine ray from zero to one. -/
private theorem outward_original (boundaries : Boundaries) (quarter : Quadrant) :
    boundaries.curve quarter 0 = Line.segment (scale 0 (base quarter)) (scale 1 (base quarter)) :=
  (boundaries.radial_out_curve quarter).trans (congrArg₂ Line.segment (scaleZero _).symm (scaleOne _).symm)

/-- Adopt the same original returning radial curve as an affine ray from one to zero. -/
private theorem returning_original (boundaries : Boundaries) (quarter : Quadrant) :
    boundaries.curve quarter 2 =
      Line.segment (scale 1 (base (Quadrant.next quarter))) (scale 0 (base (Quadrant.next quarter))) :=
  (boundaries.radial_in_curve quarter).trans (congrArg₂ Line.segment (scaleOne _).symm (scaleZero _).symm)

/-- A quadrant axis has its original inverse length factors at the center and equator. -/
private theorem endpointFactors (quarter : Quadrant) :
    RadialTransport.lengthFactor (base quarter) 0 = 1 ∧ RadialTransport.lengthFactor (base quarter) 1 = 2 := by
  have norm : Gaussian.Norm.Basic.normSq (base quarter) = 1 :=
    (Gaussian.Norm.Basic.normSq_eq_canonical (base quarter)).trans (Quadrant.axis_radius quarter)
  constructor <;> rewrite [RadialTransport.lengthFactor_eq, norm] <;> decide

/-- The next physical axis is the positive quarter-turn of the current physical axis. -/
private theorem axisNext (quarter : Quadrant) :
    Quadrant.axis (Quadrant.next quarter) =
      ⟨-(Quadrant.axis quarter).y, (Quadrant.axis quarter).x⟩ := by
  have indices : ∀ index : Quadrant, index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 := by decide
  rcases indices quarter with rfl | rfl | rfl | rfl <;> decide

/-- The same equatorial frame rotates a vector by a positive quarter-turn on the original arc. -/
private theorem arcValue_next (quarter : Quadrant) (initial : Canonical) :
    Equator.chartValue (Quadrant.axis (Quadrant.next quarter))
      (arcCoefficients (Quadrant.axis quarter) initial) = ⟨-initial.im, initial.re⟩ := by
  have squared := Quadrant.axis_radius quarter
  rewrite [axisNext]
  apply Point.ext
  · calc
      _ = -initial.im * ((Quadrant.axis quarter).x * (Quadrant.axis quarter).x +
          (Quadrant.axis quarter).y * (Quadrant.axis quarter).y) := by
        dsimp only [Equator.chartValue, arcCoefficients]
        ring1
      _ = _ := by rewrite [squared]; ring1
  · calc
      _ = initial.re * ((Quadrant.axis quarter).x * (Quadrant.axis quarter).x +
          (Quadrant.axis quarter).y * (Quadrant.axis quarter).y) := by
        dsimp only [Equator.chartValue, arcCoefficients]
        ring1
      _ = _ := by rewrite [squared]; ring1

set_option genInjectivity false in
/-- The three exact field curves and their formal derivatives on an original oriented sector.

The constructor derives the fields from the original boundary bank and keeps
their chronological order. Each original field derivative is computed once.
-/
structure Fields (boundaries : Boundaries) (quarter : Quadrant) (initial : Canonical) where
  /-- The outward, equatorial and returning coordinate field curves. -/
  curves : VectorData RationalCurve 3
  /-- The retained formal derivative of each exact coordinate field curve. -/
  differentials : DependentVector (fun side : Fin 3 => Differential (curves.get side))
  /-- The outward curve has the original radial transport construction. -/
  outward_eq : curves.get 0 = RadialTransport.fieldCurve (base quarter) 0 1 initial
  /-- The equatorial field consumes the supplied outward curve's actual endpoint. -/
  arc_eq : curves.get 1 =
    Equator.chartCurve (boundaries.curve quarter 1)
      (arcCoefficients (boundaries.point quarter 1 0) ((curves.get 0).point 1))
  /-- The returning curve starts from the supplied equatorial field's actual endpoint. -/
  returning_eq : curves.get 2 =
    RadialTransport.fieldCurve (base (Quadrant.next quarter)) 1 0 ((curves.get 1).point 1)

/-- Build the exact joined sector fields from the same original boundary and initial vector. -/
def prepare (boundaries : Boundaries) (quarter : Quadrant) (initial : Canonical) :
    Fields boundaries quarter initial :=
  let first := RadialTransport.fieldCurve (base quarter) 0 1 initial
  let second := alongArc boundaries quarter (first.point 1)
  let last := RadialTransport.fieldCurve (base (Quadrant.next quarter)) 1 0 (second.point 1)
  let curves : VectorData RationalCurve 3 := .cons first (.cons second (.cons last .nil))
  ⟨curves, DependentVector.ofFn (fun side => Differential.ofCurve (curves.get side)), rfl, rfl, rfl⟩

namespace Fields

variable {boundaries : Boundaries} {quarter : Quadrant} {initial : Canonical}

/-- The actual radial outward field starts at the original supplied vector. -/
theorem initial_value (fields : Fields boundaries quarter initial) : (fields.curves.get 0).point 0 = initial := by
  rewrite [fields.outward_eq]
  exact (RadialTransport.fieldCurve_endpoints _ _ _ _).1

/-- Both original chronological joins retain the same base point and the same vector value. -/
theorem meetings (fields : Fields boundaries quarter initial) :
    (boundaries.point quarter 0 1 = boundaries.point quarter 1 0 ∧
      (fields.curves.get 0).point 1 = (fields.curves.get 1).point 0) ∧
    (boundaries.point quarter 1 1 = boundaries.point quarter 2 0 ∧
      (fields.curves.get 1).point 1 = (fields.curves.get 2).point 0) := by
  constructor
  · refine ⟨(boundaries.radial_endpoints quarter).1.2.trans (boundaries.arc_endpoints quarter).1.symm, ?_⟩
    rewrite [fields.arc_eq]
    let value := (fields.curves.get 0).point 1
    have valueEqual := (Equator.chartCurve_point (boundaries.curve quarter 1)
      (arcCoefficients (boundaries.point quarter 1 0) value) 0).trans
        (arcValue_start (boundaries.point quarter 1 0) value (boundaries.arc_radius quarter 0))
    exact (Gaussian.Basic.ext (congrArg Point.x valueEqual) (congrArg Point.y valueEqual)).symm
  · refine ⟨(boundaries.arc_endpoints quarter).2.trans (boundaries.radial_endpoints quarter).2.1.symm, ?_⟩
    rewrite [fields.returning_eq]
    exact (RadialTransport.fieldCurve_endpoints _ _ _ _).1.symm

/-- At the original equator the outward field has twice its initial chart coordinates. -/
theorem outward_terminal (fields : Fields boundaries quarter initial) :
    (fields.curves.get 0).point 1 = scale 2 initial := by
  rewrite [fields.outward_eq, (RadialTransport.fieldCurve_endpoints _ _ _ _).2,
    (endpointFactors quarter).1, (endpointFactors quarter).2]
  rw [show (2 : Rational) / 1 = 2 by decide]

/-- The original quarter arc gives the positive quarter-turn of the outward terminal vector. -/
theorem arc_terminal (fields : Fields boundaries quarter initial) :
    let value := (fields.curves.get 0).point 1
    (fields.curves.get 1).point 1 = ⟨-value.im, value.re⟩ := by
  let value := (fields.curves.get 0).point 1
  have actual := Equator.chartCurve_point (boundaries.curve quarter 1)
    (arcCoefficients (boundaries.point quarter 1 0) value) 1
  change Equator.chartPoint _ 1 = Equator.chartValue (boundaries.point quarter 1 1)
    (arcCoefficients (boundaries.point quarter 1 0) value) at actual
  rewrite [← fields.arc_eq, (boundaries.arc_endpoints quarter).1, (boundaries.arc_endpoints quarter).2] at actual
  have read := actual.trans (arcValue_next quarter value)
  exact Gaussian.Basic.ext (congrArg Point.x read) (congrArg Point.y read)

/-- The complete original sector has the exact transported quarter-turn at its returning base point. -/
theorem terminal_value (fields : Fields boundaries quarter initial) :
    (fields.curves.get 2).point 1 = ⟨-initial.im, initial.re⟩ := by
  rewrite [fields.returning_eq, (RadialTransport.fieldCurve_endpoints _ _ _ _).2,
    (endpointFactors (Quadrant.next quarter)).1, (endpointFactors (Quadrant.next quarter)).2]
  have arc := fields.arc_terminal
  dsimp only at arc
  rewrite [arc, fields.outward_terminal]
  have halfTwice : (1 : Rational) / 2 * 2 = 1 := by decide
  apply Gaussian.Basic.ext <;> simp only [scale_re, scale_im]
  · calc
      _ = -(initial.im * ((1 : Rational) / 2 * 2)) := by ring1
      _ = _ := by rewrite [halfTwice]; ring1
  · calc
      _ = initial.re * ((1 : Rational) / 2 * 2) := by ring1
      _ = _ := by rewrite [halfTwice]; ring1

/-- The original first-quadrant arc field retains its original curve scaled by the outward terminal value two. -/
theorem zero_arc (fields : Fields boundaries 0 1) :
    fields.curves.get 1 = (boundaries.curve 0 1).scale 2 := by
  rewrite [fields.arc_eq, fields.outward_terminal, (boundaries.arc_endpoints 0).1]
  change (boundaries.curve 0 1).scale _ = _
  apply congrArg ((boundaries.curve 0 1).scale)
  apply Gaussian.Basic.ext <;> decide

/-- The outward field at the fixed original initial vector is a positive scale of the first axis. -/
theorem zero_outward (fields : Fields boundaries 0 1) (time : Rational) :
    let factor := RadialTransport.lengthFactor (base 0) (RadialTransport.radius 0 1 time) /
      RadialTransport.lengthFactor (base 0) 0
    0 < factor ∧ (fields.curves.get 0).point time = scale factor 1 := by
  dsimp only
  refine ⟨Rat.Fraction.Order.Field.div_pos_direct (RadialTransport.lengthFactor_pos _ _)
    (RadialTransport.lengthFactor_pos _ _), ?_⟩
  rw [fields.outward_eq, RadialTransport.fieldCurve_point]

/-- The returning field at the fixed original initial vector is a positive scale of the next axis. -/
theorem zero_returning (fields : Fields boundaries 0 1) (time : Rational) :
    let factor := 2 * (RadialTransport.lengthFactor (base 1) (RadialTransport.radius 1 0 time) /
      RadialTransport.lengthFactor (base 1) 1)
    0 < factor ∧ (fields.curves.get 2).point time = scale factor (base 1) := by
  dsimp only
  refine ⟨Rat.Fraction.Order.Arithmetic.mul_pos_direct (by decide)
    (Rat.Fraction.Order.Field.div_pos_direct (RadialTransport.lengthFactor_pos _ _)
      (RadialTransport.lengthFactor_pos _ _)), ?_⟩
  have arc := fields.arc_terminal
  dsimp only at arc
  rewrite [fields.returning_eq, RadialTransport.fieldCurve_point, arc, fields.outward_terminal]
  have order : Quadrant.next (0 : Quadrant) = 1 := by decide
  rw [order]
  have zero : (scale 2 (1 : Canonical)).im = 0 := by decide
  have two : (scale 2 (1 : Canonical)).re = 2 := by decide
  have axis : base 1 = ⟨0, 1⟩ := by decide
  rewrite [zero, two, axis]
  apply Gaussian.Basic.ext <;> simp only [scale_re, scale_im] <;> ring1

/-- All three exact fields are defined at every actual original parameter. -/
theorem defined (fields : Fields boundaries quarter initial) (side : Fin 3) (time : Rational) :
    (fields.curves.get side).denominatorAt time ≠ 0 := by
  have indices : ∀ position : Fin 3, position = 0 ∨ position = 1 ∨ position = 2 := by decide
  rcases indices side with rfl | rfl | rfl
  · rw [fields.outward_eq]
    exact RadialTransport.fieldCurve_defined _ _ _ _ _
  · rewrite [fields.arc_eq, RationalCurve.denominatorAt, Equator.chartCurve_denominator]
    exact boundaries.defined quarter 1 time
  · rw [fields.returning_eq]
    exact RadialTransport.fieldCurve_defined _ _ _ _ _

/-- The same three original fields have pointwise zero covariant derivative.

Argument `source` supplies the original boundary derivative at the selected
occurrence. The actual prepared field and its stored derivative are supplied
by `fields`, including both radial branches and the equatorial branch.
-/
theorem parallel (fields : Fields boundaries quarter initial) (side : Fin 3) (time : Rational)
    (source : Differential (boundaries.curve quarter side))
    {admitted : metric.Admitted (boundaries.point quarter side time)}
    {data : Field.Differential metric (boundaries.point quarter side time) admitted}
    (connection : Connection data) :
    let velocity := source.tangent time
    let value := (fields.curves.get side).point time
    let tangent := (fields.differentials.get side).tangent time
    connection.covariantDerivative ⟨velocity.re, velocity.im⟩ ⟨value.re, value.im⟩ ⟨tangent.re, tangent.im⟩ =
      ⟨0, 0⟩ := by
  dsimp only
  have indices : ∀ position : Fin 3, position = 0 ∨ position = 1 ∨ position = 2 := by decide
  rcases indices side with rfl | rfl | rfl
  · let same := fields.outward_eq
    have paid := RadialTransport.fieldCurve_parallel (base quarter) 0 1 time initial
      (outward_original boundaries quarter) source ((fields.differentials.get 0).cast same) connection
    dsimp only at paid
    rewrite [Differential.cast_tangent, ← same] at paid
    exact paid
  · let same := fields.arc_eq
    have norm : (base quarter).normSq = 1 := Quadrant.axis_radius quarter
    exact Equator.connection_parallel_curve (base quarter) norm (boundaries.curve quarter 1)
      (fields.curves.get 1) (arcCoefficients (boundaries.point quarter 1 0) ((fields.curves.get 0).point 1))
        (boundaries.arc_curve quarter) same source (fields.differentials.get 1) time connection
  · let ray := base (Quadrant.next quarter)
    let same := fields.returning_eq
    have paid := RadialTransport.fieldCurve_parallel ray 1 0 time ((fields.curves.get 1).point 1)
      (returning_original boundaries quarter) source ((fields.differentials.get 2).cast same) connection
    dsimp only at paid
    rewrite [Differential.cast_tangent, ← same] at paid
    exact paid

/-- Read the original metric quadrance of the actual field at its original sector base point. -/
def quadranceAt (fields : Fields boundaries quarter initial) (side : Fin 3) (time : Rational) : Rational :=
  let value := (fields.curves.get side).point time
  (metric.formAt (boundaries.point quarter side time)).quadrance ⟨value.re, value.im⟩

/-- On the unit equator the chart metric quadrance is the original coordinate quadrance. -/
private theorem curveQuadrance (point vector : Point Rational)
    (unit : radiusSquared.eval (Point.environment point) = 1) :
    (metric.formAt point).quadrance vector = vector.x * vector.x + vector.y * vector.y := by
  have squared := (radiusSquared_eval point).symm.trans unit
  have weight : density.eval (Point.environment point) = 1 := by
    rewrite [density_eval]
    have denominator : 1 + point.x * point.x + point.y * point.y = (2 : Rational) := by
      calc
        _ = 1 + (point.x * point.x + point.y * point.y) := by ring1
        _ = _ := by rewrite [squared]; decide
    rewrite [denominator]
    decide
  dsimp only [metric, Field.formAt, Gram.quadrance, Gram.pairing]
  rewrite [Gram.ofCoefficients_matrix, weight, RationalFunction.eval_constant]
  ring1

/-- The same retained equatorial field keeps the squared norm of its two actual frame coefficients. -/
private theorem arcQuadrance (fields : Fields boundaries quarter initial) (time : Rational) :
    let coefficients := arcCoefficients (boundaries.point quarter 1 0) ((fields.curves.get 0).point 1)
    fields.quadranceAt 1 time = coefficients.x * coefficients.x + coefficients.y * coefficients.y := by
  intro coefficients
  unfold quadranceAt
  rewrite [curveQuadrance _ _ (boundaries.arc_radius quarter time)]
  have vector := Equator.chartCurve_point (boundaries.curve quarter 1) coefficients time
  change Equator.chartPoint _ time = Equator.chartValue (boundaries.point quarter 1 time) coefficients at vector
  rewrite [← fields.arc_eq] at vector
  have squared := (radiusSquared_eval (boundaries.point quarter 1 time)).symm.trans
    (boundaries.arc_radius quarter time)
  change (Equator.chartPoint (fields.curves.get 1) time).x * (Equator.chartPoint (fields.curves.get 1) time).x +
    (Equator.chartPoint (fields.curves.get 1) time).y * (Equator.chartPoint (fields.curves.get 1) time).y = _
  rewrite [vector]
  calc
    _ = (coefficients.x * coefficients.x + coefficients.y * coefficients.y) *
        ((boundaries.point quarter 1 time).x * (boundaries.point quarter 1 time).x +
          (boundaries.point quarter 1 time).y * (boundaries.point quarter 1 time).y) := by
      dsimp only [Equator.chartValue]
      ring1
    _ = _ := by rewrite [squared]; ring1

/-- Every actual field value preserves the original initial metric norm through both chronological joins. -/
theorem quadrance_constant (fields : Fields boundaries quarter initial) (side : Fin 3) (time : Rational) :
    fields.quadranceAt side time = fields.quadranceAt 0 0 := by
  have outwardPaid (time : Rational) : fields.quadranceAt 0 time = fields.quadranceAt 0 0 := by
    unfold quadranceAt
    rewrite [fields.initial_value, fields.outward_eq]
    exact RadialTransport.fieldCurve_quadrance (base quarter) 0 1 time initial (outward_original boundaries quarter)
  have firstJoin : fields.quadranceAt 1 0 = fields.quadranceAt 0 1 := by
    unfold quadranceAt
    rw [fields.meetings.1.1, fields.meetings.1.2]
  have secondJoin : fields.quadranceAt 2 0 = fields.quadranceAt 1 1 := by
    unfold quadranceAt
    rw [fields.meetings.2.1, fields.meetings.2.2]
  have middle (time : Rational) : fields.quadranceAt 1 time = fields.quadranceAt 0 0 := by
    exact ((fields.arcQuadrance time).trans (fields.arcQuadrance 0).symm).trans
      (firstJoin.trans (outwardPaid 1))
  have indices : ∀ position : Fin 3, position = 0 ∨ position = 1 ∨ position = 2 := by decide
  rcases indices side with rfl | rfl | rfl
  · exact outwardPaid time
  · exact middle time
  · apply Eq.trans _ (secondJoin.trans (middle 1))
    unfold quadranceAt
    rewrite [fields.returning_eq, (RadialTransport.fieldCurve_endpoints _ _ _ _).1]
    exact RadialTransport.fieldCurve_quadrance (base (Quadrant.next quarter)) 1 0 time
      ((fields.curves.get 1).point 1) (returning_original boundaries quarter)

end Fields

end Purelib.Geometry.Space.Sphere.Stereographic.Sector.Transport
