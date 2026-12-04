module

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.Curves

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.Raw

import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.ConnectorSources

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceReference.Triangle

import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.Interpolation

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Base
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.SurfaceReference
public import Purelib.RationalFunctions.Curve.Differential

public import Purelib.Geometry.Plane.Point.RationalMap.Contraction
import Purelib.Geometry.Surfaces.Triangulation.Face.Coframe
import Purelib.Geometry.Surfaces.Triangulation.Face.Planar
import Purelib.Topology.Surface.Triangulation.Quadrilateral
public import Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid.Jacobian
public import Purelib.RationalFunctions.Curve.Turning
import Purelib.Data.Rat.Interval.Basic
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.Base
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange
public import Purelib.RationalFunctions.Curve.Basic
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
public import Purelib.RationalFunctions.Multivariate.Identity
public import Purelib.Geometry.Plane.Point.RationalMap.Curve
public import Purelib.Data.Vector.Dependent
public import Purelib.Data.Vector.Basic
import Purelib.Geometry.Plane.Metric.Gram
public import Purelib.Geometry.Plane.Point.Basic
public import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.Polynomial.Multivariate.Sparse
public import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
public import Purelib.RationalFunctions.Multivariate.Composition.Guarded
import Purelib.RationalFunctions.Multivariate.Differential
import Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement
import Purelib.Geometry.Rational.Affine
public import Purelib.Geometry.Surfaces.Triangulation.Face
import Purelib.Geometry.Triangles.Metric
public import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
public import Purelib.Algebra.Quadratic.Pair.Basic
public import Purelib.Data.Gaussian.Basic
public import Purelib.Geometry.Plane.Point.RationalMap.Composition

/-!
# Local positive frame density on the original radial chart
The original chart and pullback caches remain private in their parent, whose
bodies are needed for the actual finite determinant identity. The same signed
Jacobian is positive on the retained unit box and negative on another admitted
component of this same source metric. A local factor constructs the original
parameter map and frame there without asserting a positive global extension.
The retained scalar, map and frame caches are built once outside readers.
-/
open Purelib.Data.Rat.Fraction.Cast.Order (natCast_pos_direct)

namespace Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain

namespace Jacobian.Boundary.SurfaceReference.Triangle.Curves.Perimeter

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Point.RationalMap
open Purelib.Geometry.Plane.Point.RationalMap.Composition renaming Realization → MapRealization
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Plane.Turn.Path.Filling
open Purelib.Geometry.Surfaces.Triangulation.Turning.CommonParameter
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Multivariate.RationalFunction.Composition (Source)
open Purelib.Topology.Surface.Triangulation (Corner)
open Purelib.Algebra.Quadratic (Pair)

/-- The genuinely missing diagonal source map uses the same original face endpoints and existing radial-line factory. -/
@[expose] public def diagonalMap : RationalMap :=
  RationalMap.Contraction.map
    (JacobianTriangle.point (inputs := reference.inputs) 1 2)
    (JacobianTriangle.point (inputs := reference.inputs) 1 0)
    (JacobianTriangle.point (inputs := reference.inputs) 1 0)

/-- Retain the missing diagonal's actual source quotient once. -/
@[expose] public def diagonalSource := RationalMap.Horizontal.ofMap diagonalMap 0

/-- Retain the missing diagonal's actual source quotient derivative once. -/
@[expose] public def diagonalSourceDifferential := RationalCurve.Differential.ofCurve diagonalSource.curve

/-- Only the original diagonal source first-partial bank is materialized. -/
@[expose] public def diagonalSourceFirst := FirstDerivatives.ofMap diagonalMap

/-- The diagonal's original source map supplies its missing composition clearing bank once. -/
public def diagonalClearing := Source.ofCoordinates (Point.environment diagonalMap)

/-- Retain the genuinely missing nonlinear image of that same original diagonal. -/
@[expose] public def diagonalPosition := MapRealization.ofMaps slopeMap diagonalMap diagonalClearing

/-- Retain the image's actual quotient curve rather than a tangent or affine corner surrogate. -/
@[expose] public def diagonalCurve := RationalMap.Horizontal.ofMap diagonalPosition.1 0

/-- Retain the genuine quotient first jet of the same diagonal image. -/
@[expose] public def diagonalDifferential := RationalCurve.Differential.ofCurve diagonalCurve.curve

/-- Retain the image's original first partials without any second or inverse bank. -/
@[expose] public def diagonalFirst := FirstDerivatives.ofMap diagonalPosition.1

/-- The original first two parameter maps and missing diagonal retain the actual original face-side order. -/
@[expose] public def maps : VectorData RationalMap 3 :=
  .cons (parameterMaps.get 0) (.cons (parameterMaps.get 1) (.cons diagonalMap .nil))

/-- Adopt both complete original source quotients before the genuinely missing diagonal source. -/
@[expose] public def sources : DependentVector fun position : Fin 3 => RationalMap.Horizontal (maps.get position) 0 :=
  .cons (sourceSides.get 0) (.cons (sourceSides.get 1) (.cons diagonalSource .nil))

/-- Adopt the original source derivatives and retain the one missing diagonal derivative. -/
@[expose]
public def sourceDifferentials : DependentVector fun position : Fin 3 => (sources.get position).curve.Differential :=
  .cons (sourcePreparations.get 0).differential
    (.cons (sourcePreparations.get 1).differential (.cons diagonalSourceDifferential .nil))

/-- Every source first bank is its actual retained old or genuinely missing original cache. -/
@[expose] public def sourceFirsts : VectorData FirstDerivatives 3 :=
  .cons (sourceExpressions.get 0).first (.cons (sourceExpressions.get 1).first (.cons diagonalSourceFirst .nil))

/-- Both complete old clearing owners precede the missing diagonal clearing owner unchanged. -/
@[expose]
public def clearings : DependentVector fun position : Fin 3 => Source (Point.environment (maps.get position)) :=
  .cons (Curves.clearings.get 0) (.cons (Curves.clearings.get 1) (.cons diagonalClearing .nil))

/-- Adopt both complete old image realizations and the same retained missing diagonal realization. -/
@[expose] public def positions : DependentVector fun position : Fin 3 =>
    (result : RationalMap) × MapRealization slopeMap (maps.get position) (clearings.get position) result :=
  .cons (Curves.positions.get 0) (.cons (Curves.positions.get 1) (.cons diagonalPosition .nil))

/-- Retain the three actual original image quotients, adopting both complete earlier caches. -/
@[expose]
public def curves : DependentVector fun position : Fin 3 => RationalMap.Horizontal (positions.get position).1 0 :=
  .cons (Curves.curves.get 0) (.cons (Curves.curves.get 1) (.cons diagonalCurve .nil))

/-- Both saved image differentials are adopted whole before the one genuinely missing image jet. -/
@[expose] public def differentials : DependentVector fun position : Fin 3 => (curves.get position).curve.Differential :=
  .cons (Curves.differentials.get 0) (.cons (Curves.differentials.get 1) (.cons diagonalDifferential .nil))

/-- Retain the same original image first-partial banks at all three original side occurrences. -/
@[expose] public def firsts : VectorData FirstDerivatives 3 :=
  .cons (Curves.firsts.get 0) (.cons (Curves.firsts.get 1) (.cons diagonalFirst .nil))

/-- The complete first two mapped position caches, curves and differentials survive without factory replay. -/
private theorem retained_original :
    HEq (positions.get 0) (Curves.positions.get 0) ∧ HEq (positions.get 1) (Curves.positions.get 1) ∧
    HEq (curves.get 0) (Curves.curves.get 0) ∧ HEq (curves.get 1) (Curves.curves.get 1) ∧
    HEq (differentials.get 0) (Curves.differentials.get 0) ∧
    HEq (differentials.get 1) (Curves.differentials.get 1) :=
  ⟨HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩

/-- Both complete old source curves and quotient derivatives remain their same original retained parents. -/
private theorem source_original :
    HEq (sources.get 0) (sourceSides.get 0) ∧ HEq (sources.get 1) (sourceSides.get 1) ∧
    HEq (sourceDifferentials.get 0) (sourcePreparations.get 0).differential ∧
    HEq (sourceDifferentials.get 1) (sourcePreparations.get 1).differential ∧
    sourceFirsts.get 0 = (sourceExpressions.get 0).first ∧
    sourceFirsts.get 1 = (sourceExpressions.get 1).first :=
  ⟨HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl, rfl, rfl⟩

/-- Both old composition clearings and all first-partial tables are adopted without reconstructing their data. -/
private theorem remaining_original :
    HEq (clearings.get 0) (Curves.clearings.get 0) ∧ HEq (clearings.get 1) (Curves.clearings.get 1) ∧
    firsts.get 0 = Curves.firsts.get 0 ∧ firsts.get 1 = Curves.firsts.get 1 :=
  ⟨HEq.rfl, HEq.rfl, rfl, rfl⟩

/-- Every same retained source first bank differentiates its same original source map. -/
public theorem source_first_equations (position : Fin 3) :
    FirstDerivatives.Equations (maps.get position) (sourceFirsts.get position) := by
  refine Fin.cases (sourceExpressions.get 0).first_eq (fun next => Fin.cases
    (sourceExpressions.get 1).first_eq (fun last => Fin.cases
      (FirstDerivatives.ofMap_equations diagonalMap) (fun empty => Fin.elim0 empty) last) next) position

/-- Every same retained image first bank differentiates its actual original mapped position. -/
public theorem first_equations (position : Fin 3) :
    FirstDerivatives.Equations (positions.get position).1 (firsts.get position) := by
  refine Fin.cases (Curves.first_equations 0) (fun next => Fin.cases
    (Curves.first_equations 1) (fun last => Fin.cases
      (FirstDerivatives.ofMap_equations diagonalPosition.1) (fun empty => Fin.elim0 empty) last) next) position

/-- The same actual original source maps are genuinely defined at every horizontal source parameter. -/
public theorem source_defined (position : Fin 3) (time : Rational) :
    (maps.get position).Defined (⟨time, 0⟩ : Point Rational) := by
  refine Fin.cases (parameter_defined 0 time) (fun next => Fin.cases
    (parameter_defined 1 time) (fun last => Fin.cases ?_
      (fun empty => Fin.elim0 empty) last) next) position
  exact RationalMap.Contraction.defined _ _ _ _

/-- The true original chart denominator domain persists at each same source-side point. -/
public theorem map_defined (position : Fin 3) (time : Rational) :
    slopeMap.Defined ((maps.get position).eval (⟨time, 0⟩ : Point Rational)) :=
  slope_defined ⟨((maps.get position).eval (⟨time, 0⟩ : Point Rational)).x,
    ((maps.get position).eval (⟨time, 0⟩ : Point Rational)).y⟩

/-- Every actual original mapped quotient has its genuine domain, including both closed cut endpoints. -/
public theorem image_defined (position : Fin 3) (time : Rational) :
    (curves.get position).curve.denominatorAt time ≠ 0 :=
  (curves.get position).defined time
    ((positions.get position).2.defined _ (source_defined position time) (map_defined position time))

/-- The actual original three source maps have the same face-coordinate side equations in cyclic order. -/
public theorem coordinate_identities (position : Fin 3) :
    (maps.get position).x.Identity
      (RationalFunction.add (RationalFunction.constant ((reference.inputs 1).points position).x)
        (RationalFunction.mul (RationalFunction.coordinate 0) (RationalFunction.constant
          (((reference.inputs 1).points (Corner.nextPosition position)).x -
            ((reference.inputs 1).points position).x)))) ∧
    (maps.get position).y.Identity
      (RationalFunction.add (RationalFunction.constant ((reference.inputs 1).points position).y)
        (RationalFunction.mul (RationalFunction.coordinate 0) (RationalFunction.constant
          (((reference.inputs 1).points (Corner.nextPosition position)).y -
            ((reference.inputs 1).points position).y)))) := by
  have x0 := congrArg Canonical.re point_zero
  have y0 := congrArg Canonical.im point_zero
  have x1 := congrArg Canonical.re point_one
  have y1 := congrArg Canonical.im point_one
  have x2 := congrArg Canonical.re point_two
  have y2 := congrArg Canonical.im point_two
  change ((reference.inputs 1).points 0).x = (starts.get 0).re at x0
  change ((reference.inputs 1).points 0).y = (starts.get 0).im at y0
  change ((reference.inputs 1).points 1).x = (finishes.get 0).re at x1
  change ((reference.inputs 1).points 1).y = (finishes.get 0).im at y1
  change ((reference.inputs 1).points 2).x = (finishes.get 1).re at x2
  change ((reference.inputs 1).points 2).y = (finishes.get 1).im at y2
  refine Fin.cases ?_ (fun next => Fin.cases ?_ (fun last => Fin.cases ?_
    (fun empty => Fin.elim0 empty) last) next) position
  · change (parameterMaps.get 0).x.Identity
        (RationalFunction.add (RationalFunction.constant ((reference.inputs 1).points 0).x)
          (RationalFunction.mul (RationalFunction.coordinate 0) (RationalFunction.constant
            (((reference.inputs 1).points 1).x - ((reference.inputs 1).points 0).x)))) ∧
      (parameterMaps.get 0).y.Identity
        (RationalFunction.add (RationalFunction.constant ((reference.inputs 1).points 0).y)
          (RationalFunction.mul (RationalFunction.coordinate 0) (RationalFunction.constant
            (((reference.inputs 1).points 1).y - ((reference.inputs 1).points 0).y))))
    rewrite [x0, y0, x1, y1]
    exact Curves.coordinate_identities 0
  · change (parameterMaps.get 1).x.Identity
        (RationalFunction.add (RationalFunction.constant ((reference.inputs 1).points 1).x)
          (RationalFunction.mul (RationalFunction.coordinate 0) (RationalFunction.constant
            (((reference.inputs 1).points 2).x - ((reference.inputs 1).points 1).x)))) ∧
      (parameterMaps.get 1).y.Identity
        (RationalFunction.add (RationalFunction.constant ((reference.inputs 1).points 1).y)
          (RationalFunction.mul (RationalFunction.coordinate 0) (RationalFunction.constant
            (((reference.inputs 1).points 2).y - ((reference.inputs 1).points 1).y))))
    have meeting : finishes.get 0 = starts.get 1 := by apply Canonical.ext <;> decide
    rewrite [x1, y1, x2, y2, meeting]
    exact Curves.coordinate_identities 1
  · change diagonalMap.x.Identity
        (RationalFunction.add (RationalFunction.constant ((reference.inputs 1).points 2).x)
          (RationalFunction.mul (RationalFunction.coordinate 0) (RationalFunction.constant
            (((reference.inputs 1).points 0).x - ((reference.inputs 1).points 2).x)))) ∧
      diagonalMap.y.Identity
        (RationalFunction.add (RationalFunction.constant ((reference.inputs 1).points 2).y)
          (RationalFunction.mul (RationalFunction.coordinate 0) (RationalFunction.constant
            (((reference.inputs 1).points 0).y - ((reference.inputs 1).points 2).y))))
    dsimp only [diagonalMap]
    rewrite [point_two, point_zero, x2, y2, x0, y0]
    constructor
    · have coordinate := RationalMap.Contraction.map_coordinate (finishes.get 1) (starts.get 0) (starts.get 0) 0
      change (RationalMap.Contraction.map (finishes.get 1) (starts.get 0) (starts.get 0)).x = _ at coordinate
      rewrite [coordinate]
      decide
    · have coordinate := RationalMap.Contraction.map_coordinate (finishes.get 1) (starts.get 0) (starts.get 0) 1
      change (RationalMap.Contraction.map (finishes.get 1) (starts.get 0) (starts.get 0)).y = _ at coordinate
      rewrite [coordinate]
      decide

/-- All three original face occurrences retain their genuine nonlinear quotient velocities.

The first two complete image/jet caches are adopted, and only the missing
diagonal is new. The source face and its exact edge-vector identities
remain operands; this does not identify its fixed Gram form with the
varying metric at another point or assign a source/period meaning.
-/
private theorem velocity (position : Fin 3) (time : Rational) :
    let square := (sides.get position).source.denominator.eval
      (Point.environment (⟨1, time⟩ : Point Rational)) ^ 2
    0 < square ∧ Point.Vector.scale square
      (⟨((differentials.get position).tangent time).re,
        ((differentials.get position).tangent time).im⟩ : Point Rational) =
      Grid.image ((sides.get position).coordinates 0) ((sides.get position).coordinates 1) ⟨1, time⟩ := by
  have actual := (reference.realization.face 1).chart_side_tangent position slopeExpressions (⟨0, 0⟩ : Canonical)
    (sides.get position) (positions.get position).2 (sources.get position) (curves.get position)
    (sourceDifferentials.get position) (differentials.get position)
    (sourceFirsts.get position) (source_first_equations position)
    (firsts.get position) (first_equations position)
    (RationalFunction.coordinate 0) ((RationalFunction.coordinate 0).derivative 0) rfl
    (coordinate_identities position).1 (coordinate_identities position).2 time
    (source_defined position time) (RationalFunction.defined_ofPolynomial _ _) (map_defined position time)
  have positive := actual.1
  have retained := actual.2
  have speed := RationalFunction.derivative_eval_coordinate
    (Point.environment (⟨time, 0⟩ : Point Rational)) (0 : Fin 2) (0 : Fin 2)
  change ((RationalFunction.coordinate 0).derivative 0).eval
    (Point.environment (⟨time, 0⟩ : Point Rational)) = 1 at speed
  rewrite [RationalFunction.eval_coordinate, Point.environment_zero] at positive retained
  rewrite [speed] at retained
  exact ⟨positive, retained.trans (Point.Vector.scale_one _)⟩

/-- Each original even occurrence is the positive-cleared true velocity of its actual same chart-image curve. -/
public theorem scan_value (position : Fin 3) (time : Rational) :
    Pair.scale ((sides.get position).source.denominator.eval
      (Point.environment (⟨1, time⟩ : Point Rational)) ^ 2)
      (⟨((differentials.get position).tangent time).re,
        ((differentials.get position).tangent time).im⟩ : Pair Rational 1) =
      Path.value ((Raw.Sides.wholeSides.get position).edges 1) 1 time := by
  have retained := congrArg (fun point : Point Rational => (⟨point.x, point.y⟩ : Pair Rational 1))
    (velocity position time).2
  have original := (Raw.Sides.wholeSides.get position).value 1 time
  have parameters := Grid.WholeSides.unit_parameters
  rewrite [parameters.2.2.1, parameters.2.2.2.1, NativeFrame.Interpolation.right_parameter] at original
  exact retained.trans original.symm

/-- The original independent comparison excludes zero in each actual same nonlinear velocity on the closed unit side. -/
public theorem nonzero (position : Fin 3) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (differentials.get position).tangent time ≠ 0 := by
  intro zero
  have retained := scan_value position time
  rewrite [zero] at retained
  have vanished : Pair.scale ((sides.get position).source.denominator.eval
      (Point.environment (⟨1, time⟩ : Point Rational)) ^ 2)
      (⟨(0 : Canonical).re, (0 : Canonical).im⟩ : Pair Rational 1) = 0 := by
    apply Pair.ext <;> change _ * (0 : Rational) = 0 <;> ring1
  exact whole_nonzero (Raw.Sides.wholeSides.get position) 1 time lower upper
    (retained.symm.trans vanished)

/-- The original endpoint samples retain both physical tangent rays and their genuine positive clearing factors.

The cached original directions and lengths remain unchanged. These are
endpoint readbacks of the independently scanned same whole tangent
occurrence; neither the endpoints nor equal rays assign its full lift.
-/
private theorem endpoint_rays (position : Fin 3) :
    let actual := (Raw.Sides.wholeSides.get position).comparisons.get 1
    let square := fun time => (sides.get position).source.denominator.eval
      (Point.environment (⟨1, time⟩ : Point Rational)) ^ 2
    0 < square 0 ∧ 0 < square 1 ∧
      Pair.scale (square 0) (⟨((differentials.get position).tangent 0).re,
        ((differentials.get position).tangent 0).im⟩ : Pair Rational 1) =
        Pair.scale actual.traversal.initial.length actual.traversal.initial.direction.value ∧
      Pair.scale (square 1) (⟨((differentials.get position).tangent 1).re,
        ((differentials.get position).tangent 1).im⟩ : Pair Rational 1) =
        Pair.scale actual.traversal.terminal.length actual.traversal.terminal.direction.value := by
  let whole := Raw.Sides.wholeSides.get position
  let actual := whole.comparisons.get 1
  have lower : actual.interval.lower = 0 := actual.start_eq.trans (whole.unit 1).1
  have upper : actual.interval.upper = 1 := actual.stop_eq.trans (whole.unit 1).2
  have initial := (congrArg (Path.value (whole.edges 1) (1 : Rational)) lower).symm.trans
    actual.traversal.initial.source_eq
  have terminal := (congrArg (Path.value (whole.edges 1) (1 : Rational)) upper).symm.trans
    actual.traversal.terminal.source_eq
  exact ⟨(velocity position 0).1, (velocity position 1).1,
    (scan_value position 0).trans initial, (scan_value position 1).trans terminal⟩

end Jacobian.Boundary.SurfaceReference.Triangle.Curves.Perimeter

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
