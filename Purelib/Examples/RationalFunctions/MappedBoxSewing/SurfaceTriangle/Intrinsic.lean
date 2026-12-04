module

import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.Image
import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.CurvesGeodesicDiagonal
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.CurvatureArea

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Coframe.Triangle.VertexMetric
import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.CurvesAcceleration

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeTriangle.AngularPhysical
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeTriangle.AngularPhysicalComparison

import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeTriangle.AngularSourceBoundary

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Coframe.Triangle.Angular
import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeTriangle.AngularCornerSources

import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeTriangle.RawRadialCanonical

import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.Physical
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Coframe.Triangle

import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceReference.Triangle

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Base
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.SurfaceReference
import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.RelativeCorners

import Purelib.Geometry.Surfaces.Triangulation.Face.Planar
import Purelib.Topology.Surface.Triangulation.Quadrilateral
import Purelib.Geometry.Rational.Plane.Turn.Lifted.Sum
import Purelib.Data.List.Permutation
import Purelib.Geometry.Rational.Plane.Turn.Path.Differential
import Purelib.Polynomial.Dense.Rational.Pair.Path.Differential
import Purelib.Algebra.Quadratic.Pair.Scale
import Purelib.Data.Rat.Interval.Basic
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
import Purelib.Integration.Program.Gaussian.Admission
import Purelib.Integration.Program.Comparison
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Data.Vector.Dependent
import Purelib.Data.Vector.Basic
import Purelib.Approximation.Gaussian.Arithmetic.Add
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Geometry.Plane.Metric.Field.DeterminantFactor.Frame
import Purelib.Geometry.Plane.Metric.Field
import Purelib.Geometry.Plane.Metric.Gram
import Purelib.Geometry.Plane.Point.Basic
import Purelib.Polynomial.Multivariate.Sparse
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement
import Purelib.Geometry.Surfaces.Triangulation.Face
import Purelib.Geometry.Rational.Plane.Turn.Lifted.Parameter
import Purelib.Geometry.Triangles.Metric.Lifted
import Purelib.Geometry.Triangles.Metric
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
import Purelib.Algebra.Quadratic.Pair.Basic
import Purelib.Geometry.Rational.Box.Polynomial.Rational.Source
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Data.Gaussian.Basic
import Purelib.Approximation.Gaussian.Equivalence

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

section

namespace Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain

namespace Jacobian.Boundary.SurfaceReference.Triangle

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Plane.Turn.Path.Filling
open Purelib.Geometry.Surfaces.Triangulation.Turning.CommonParameter
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Arithmetic
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum

open Coframe.Triangle

namespace Intrinsic

/-- The three odd coefficients retain the angular source of each same original pointwise-metric corner scan. -/
private def cornerCoefficient (position : Fin 3) : Rational → Canonical :=
  Box.rightCoefficient Box.unit
    ((Angular.forms.get (Angular.CornerSources.codes.get position)).get 1)

/-- The retained corner-form coefficient is the true angular source of its same original pointwise-metric edge. -/
private theorem corner_coefficient_original (position : Fin 3) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    cornerCoefficient position time =
      (⟨Path.turning ((Coframe.Triangle.whole
        (Angular.CornerSources.codes.get position)).edges 1)
        ((Coframe.Triangle.whole
          (Angular.CornerSources.codes.get position)).edges 1).derivatives 1 time, 0⟩ : Canonical) :=
  (Angular.edge_coefficients
    (Angular.CornerSources.codes.get position) time lower upper).2.1

/-- The same six source slots now read three true intrinsic side coefficients and their actual exterior corners. -/
private def coefficients : VectorData (Rational → Canonical) 6 :=
  .cons (Curves.Acceleration.coefficient 0) (.cons (cornerCoefficient 0)
    (.cons (Curves.Acceleration.coefficient 1) (.cons (cornerCoefficient 1)
      (.cons Curves.GeodesicDiagonal.coefficient (.cons (cornerCoefficient 2) .nil)))))

/-- Every original programme admits its genuine side or pointwise-metric exterior coefficient in original order. -/
private theorem admitted (index : Fin 6) : (Physical.Perimeter.programs.get index).Admits (coefficients.get index) := by
  refine Fin.cases (Curves.Acceleration.admitted 0) (fun next => Fin.cases ?_
    (fun next => Fin.cases (Curves.Acceleration.admitted 1) (fun next => Fin.cases ?_
      (fun next => Fin.cases Curves.GeodesicDiagonal.boundary_admitted
        (fun next => Fin.cases ?_ (fun empty => Fin.elim0 empty) next) next) next) next) next) index
  · exact Angular.Source.Boundary.right 1
  · exact Angular.Source.Boundary.right 3
  · exact Angular.Source.Boundary.right 5

/-- All six intrinsic readings retain their complete old Observation and exact original programme indices. -/
private abbrev observations := Physical.Perimeter.observations

/-- The intrinsic adoption retains the whole old six-source bank without creating an observer or programme. -/
private theorem observations_original : HEq observations Physical.Perimeter.observations := HEq.rfl

/-- The physical source output remains the exact original ordered six-head fold. -/
public abbrev boundaryOutput := Angular.Physical.output

/-- The complete original nonzero Trace correction stays an independent retained whole-source operand. -/
private abbrev traceOutput := Angular.Physical.traceOutput

/-- The new positive curvature area is added to that same retained six-head boundary, with no source reordering. -/
@[expose] public def output := CoherentNamed.add CurvatureArea.positive boundaryOutput

/-- The actual area and original boundary-period factors derive the same retained canonical period. -/
private def period : NamedEquivalent output.name Coframe.Triangle.Raw.Radial.Canonical.period.1.name :=
  (Congruence.coherentAdd_respects CurvatureArea.positive (CoherentNamed.Coherence.exact 0)
    boundaryOutput boundaryOutput CurvatureArea.positiveZero (NamedEquivalent.refl boundaryOutput.name)).trans
      ((Add.coherentAdd_zero_left boundaryOutput).trans Angular.Physical.period)

/-- The local comparison keeps the genuine area payment and complete old Trace/period chain in order. -/
private theorem period_original : period =
    (Congruence.coherentAdd_respects CurvatureArea.positive (CoherentNamed.Coherence.exact 0)
      boundaryOutput boundaryOutput CurvatureArea.positiveZero (NamedEquivalent.refl boundaryOutput.name)).trans
        ((Add.coherentAdd_zero_left boundaryOutput).trans Angular.Physical.period) := by rfl

open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Data.Rat (Interval)
open Coframe.Triangle.Angular

/-- Both original corner scans keep their full turn under the genuine nonzero constant frame factor. -/
private theorem corner_turn (position : Fin 3) :
    ((Coframe.Triangle.whole (CornerSources.codes.get position)).comparisons.get 1).traversal.turn =
      ((whole.get (CornerSources.codes.get position)).comparisons.get 1).traversal.turn := by
  let source := (whole.get (CornerSources.codes.get position)).comparisons.get 1
  let target := (Coframe.Triangle.whole (CornerSources.codes.get position)).comparisons.get 1
  have sourceUnit := (whole.get (CornerSources.codes.get position)).unit 1
  have targetUnit := (Coframe.Triangle.whole (CornerSources.codes.get position)).unit 1
  have same (first last : Interval.Bounds) (lower : first.lower = last.lower)
      (upper : first.upper = last.upper) : first = last := by
    cases first
    cases last
    cases lower
    cases upper
    rfl
  have interval : target.interval = source.interval := same _ _
    ((target.start_eq.trans targetUnit.1).trans (source.start_eq.trans sourceUnit.1).symm)
    ((target.stop_eq.trans targetUnit.2).trans (source.stop_eq.trans sourceUnit.2).symm)
  have proper : source.interval.lower < source.interval.upper := by
    rewrite [source.start_eq.trans sourceUnit.1, source.stop_eq.trans sourceUnit.2]
    decide
  exact (Comparison.similarity_readings source target interval proper (CornerSources.factor position)
    (CornerSources.factor_nonzero position) (fun _ => 1) (fun _ _ => by decide) (fun time _ =>
      (CornerSources.values position time).trans (Pair.scale_one _).symm)).1

open Jacobian.Boundary.PhysicalSources.Relative

/-- The first original physical corner reads its actual next-vertex metric interior complement. -/
private theorem first_corner : ((whole.get 1).comparisons.get 1).traversal.turn =
    Lifted.compose (Lifted.halfTurn (by decide : (0 : Rational) < 1))
      (Lifted.transport (localFactor.parameterMap (Corners.data.get 0)
        (source_domain 0 1 (by decide) (by decide))) (VertexMetric.frame_positive 0) (by decide)
        (VertexMetric.corners.1.lifted (Corners.data.get 0).positive)).inverse :=
  (corner_turn 0).symm.trans VertexMetric.first_turn

/-- The middle original physical corner retains its independently evaluated pointwise metric and positive map. -/
private theorem second_corner : ((whole.get 3).comparisons.get 1).traversal.turn =
    Lifted.compose (Lifted.halfTurn (by decide : (0 : Rational) < 1))
      (Lifted.transport (localFactor.parameterMap (Corners.data.get 1)
        (source_domain 1 1 (by decide) (by decide))) (VertexMetric.frame_positive 1) (by decide)
        (VertexMetric.corners.2.1.lifted (Corners.data.get 1).positive)).inverse :=
  (corner_turn 1).symm.trans VertexMetric.second_turn

/-- The final original corner retains the original first vertex and its own genuine interior lift. -/
private theorem third_corner : ((whole.get 5).comparisons.get 1).traversal.turn =
    Lifted.compose (Lifted.halfTurn (by decide : (0 : Rational) < 1))
      (Lifted.transport (localFactor.parameterMap (Corners.data.get 3)
        (source_domain 3 1 (by decide) (by decide))) (VertexMetric.frame_positive 3) (by decide)
        (VertexMetric.corners.2.2.lifted (Corners.data.get 3).positive)).inverse :=
  (corner_turn 2).symm.trans VertexMetric.third_turn

open Purelib.Data.List

/-- The actual three side lifts read the excess of the three independently evaluated vertex-metric interior corners.

Only commutative lifted sums are regrouped. The original six source
programmes and their chronological path word stay in place. Each interior
corner retains its own original positive parameter map; their sum is not
replaced by a fixed-Gram triangle half turn.
-/
private theorem side_excess :
    let first := Lifted.transport (localFactor.parameterMap (Corners.data.get 0)
      (source_domain 0 1 (by decide) (by decide))) (VertexMetric.frame_positive 0) (by decide)
      (VertexMetric.corners.1.lifted (Corners.data.get 0).positive)
    let second := Lifted.transport (localFactor.parameterMap (Corners.data.get 1)
      (source_domain 1 1 (by decide) (by decide))) (VertexMetric.frame_positive 1) (by decide)
      (VertexMetric.corners.2.1.lifted (Corners.data.get 1).positive)
    let third := Lifted.transport (localFactor.parameterMap (Corners.data.get 3)
      (source_domain 3 1 (by decide) (by decide))) (VertexMetric.frame_positive 3) (by decide)
      (VertexMetric.corners.2.2.lifted (Corners.data.get 3).positive)
    Lifted.sum (by decide : (0 : Rational) < 1)
      (fun index : Fin 6 => ((whole.get index).comparisons.get 1).traversal.turn) [0, 2, 4] =
      Lifted.compose (Lifted.compose first (Lifted.compose second third)) (Lifted.halfTurn (by decide)).inverse := by
  let first := Lifted.transport (localFactor.parameterMap (Corners.data.get 0)
    (source_domain 0 1 (by decide) (by decide))) (VertexMetric.frame_positive 0) (by decide)
    (VertexMetric.corners.1.lifted (Corners.data.get 0).positive)
  let second := Lifted.transport (localFactor.parameterMap (Corners.data.get 1)
    (source_domain 1 1 (by decide) (by decide))) (VertexMetric.frame_positive 1) (by decide)
    (VertexMetric.corners.2.1.lifted (Corners.data.get 1).positive)
  let third := Lifted.transport (localFactor.parameterMap (Corners.data.get 3)
    (source_domain 3 1 (by decide) (by decide))) (VertexMetric.frame_positive 3) (by decide)
    (VertexMetric.corners.2.2.lifted (Corners.data.get 3).positive)
  let interior := Lifted.compose first (Lifted.compose second third)
  let half := Lifted.halfTurn (by decide : (0 : Rational) < 1)
  let full := Lifted.fullTurn (by decide : (0 : Rational) < 1)
  let reading := fun index : Fin 6 => ((whole.get index).comparisons.get 1).traversal.turn
  let sides := Lifted.sum (by decide : (0 : Rational) < 1) reading [0, 2, 4]
  let corners := Lifted.sum (by decide : (0 : Rational) < 1) reading [1, 3, 5]
  change sides = Lifted.compose interior half.inverse
  have ordering : List.Perm JacobianTriangle.word ([0, 2, 4] ++ [1, 3, 5]) := by
    let checked := Permutation.certify JacobianTriangle.word ([0, 2, 4] ++ [1, 3, 5])
    have accepted : checked.isOk = true := by decide
    cases observed : checked with
    | ok certificate => exact certificate.permutation
    | error _ => rewrite [observed] at accepted; cases accepted
  have same (index : Fin 6) : ((compared.get index).get 1).traversal.turn = reading index := by
    rewrite [retained_comparisons index]
    rfl
  have fullWord : Lifted.sum (by decide) reading JacobianTriangle.word = full :=
    (Lifted.sum_congr (by decide) JacobianTriangle.word
      (fun index => ((compared.get index).get 1).traversal.turn) reading (fun index _ => same index)).symm.trans
        image_physical_turn
  have split : Lifted.sum (by decide) reading JacobianTriangle.word = Lifted.compose sides corners :=
    (Lifted.sum_permutation (by decide) reading ordering).trans
      (Lifted.sum_append (by decide) reading [0, 2, 4] [1, 3, 5])
  have closed : Lifted.compose sides corners = full := split.symm.trans fullWord
  have reversed : interior.inverse = Lifted.compose first.inverse
      (Lifted.compose second.inverse third.inverse) := by
    dsimp only [interior]
    rewrite [Lifted.inverse_compose_eq, Lifted.inverse_compose_eq]
    rfl
  have twice : Lifted.compose half half = full := Lifted.halfTurn_compose (by decide)
  have exterior : corners = Lifted.compose (Lifted.compose full half) interior.inverse := by
    change Lifted.compose (reading 1) (Lifted.compose (reading 3)
      (Lifted.compose (reading 5) (Lifted.zero (by decide)))) = _
    dsimp only [reading]
    rewrite [first_corner, second_corner, third_corner]
    change Lifted.compose (Lifted.compose half first.inverse)
      (Lifted.compose (Lifted.compose half second.inverse)
        (Lifted.compose (Lifted.compose half third.inverse) (Lifted.zero (by decide)))) = _
    rewrite [Lifted.compose_zero, Lifted.compose_interchange half second.inverse half third.inverse,
      Lifted.compose_interchange half first.inverse (Lifted.compose half half)
        (Lifted.compose second.inverse third.inverse), twice, Lifted.compose_comm half full, reversed]
    rfl
  have balanced : Lifted.compose (Lifted.compose interior half.inverse) corners = full := by
    rewrite [exterior, Lifted.compose_interchange interior half.inverse (Lifted.compose full half) interior.inverse,
      Lifted.compose_comm half.inverse interior.inverse,
      Lifted.compose_interchange interior (Lifted.compose full half) interior.inverse half.inverse,
      Lifted.compose_inverse, Lifted.zero_compose, Lifted.compose_assoc, Lifted.compose_inverse, Lifted.compose_zero]
    rfl
  exact Lifted.compose_right_cancel sides (Lifted.compose interior half.inverse) corners
    (closed.trans balanced.symm)

end Intrinsic

end Jacobian.Boundary.SurfaceReference.Triangle

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain

end
