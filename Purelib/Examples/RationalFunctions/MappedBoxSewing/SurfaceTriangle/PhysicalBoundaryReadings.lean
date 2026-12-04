module

import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.Image
import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.CurvatureArea
import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.Intrinsic

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeTriangle.RawRadialCanonicalAdoption

import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeTriangle.AngularPhysical
import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeTriangle.AngularPhysicalComparison

import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.CurvesBoundaryWord

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeTriangle.RawRadialCanonical

import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.Physical

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceReference.Triangle

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.SurfaceReference
import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.Core
import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.Side

import Purelib.Approximation.Gaussian.Coherent.Additive
import Purelib.Geometry.Surfaces.Triangulation.Face.Planar
import Purelib.Topology.Surface.Triangulation.Quadrilateral
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Observation
import Purelib.Data.Rat.Interval.Basic
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Data.Vector.Dependent
import Purelib.Data.Vector.Basic
import Purelib.Approximation.Gaussian.Arithmetic.Add
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Geometry.Plane.Metric.Gram
import Purelib.Polynomial.Multivariate.Sparse
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
import Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement
import Purelib.Geometry.Surfaces.Triangulation.Face
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
import Purelib.Algebra.Quadratic.Pair.Basic
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Data.Gaussian.Basic
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Polynomial.Dense.Basic
public import Purelib.Geometry.Surfaces.Triangulation.Turning.CommonParameter.JacobianTriangle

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

namespace Jacobian.Boundary.SurfaceReference.Triangle.Physical.Perimeter

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Plane.Turn.Path
open Purelib.Geometry.Rational.Plane.Turn.Path.Filling
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Geometry.Surfaces.Triangulation.Turning.CommonParameter
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Arithmetic
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum

open Coframe.Triangle
open Coframe.Triangle.Raw

namespace Readings

/-- Each signed crossing is read from its same independent physical comparison. -/
@[expose] public def crossings (index : Fin 6) : Int := ((compared.get index).get 1).traversal.crossings

/-- The whole signed count retains all six original occurrences in their original order. -/
@[expose] public def count : Int := (JacobianTriangle.word.map crossings).foldl Int.add 0

/-- The count is calibrated by the actual filled Jacobian image, without an Euler premise. -/
public theorem count_one : count = 1 := image_crossings_one

/-- The raw word keeps both open endpoint phases before any closed-word cancellation. -/
private theorem raw_endpoints :
    (JacobianTriangle.word.map (fun index => ((whole.get index).edges 1).doubledWinding)).foldl Int.add 0 =
      Winding.quarterPhase ((whole.get 5).edges 1) ((compared.get 5).get 1).interval.upper -
        Winding.quarterPhase ((whole.get 0).edges 1) ((compared.get 0).get 1).interval.lower + 4 * count :=
  Curves.Perimeter.Word.raw_endpoints

/-- Genuine endpoint incidence gives the same repository factor-four normalization at the retained count. -/
private theorem raw_normalization :
    (JacobianTriangle.word.map (fun index => ((whole.get index).edges 1).doubledWinding)).foldl Int.add 0 =
      4 * count :=
  Comparison.closed_sum_raw (fun index : Fin 6 => (compared.get index).get 1)
    JacobianTriangle.word Curves.Perimeter.Word.closed_path

/-- The actual first physical sample has the positive-cut east direction by its whole cleared side value. -/
private theorem first_phase : ((compared.get 0).get 1).traversal.initial.direction =
    (Direction.one : Direction (1 : Rational)) := by
  apply Direction.ext
  let time := ((compared.get 0).get 1).interval.lower
  have value := (PhysicalSources.Side.values 0 time)
  rewrite [PhysicalSources.Side.edge_value, Angular.Physical.first_endpoints] at value
  have scalar : (⟨(1 : Rational) + time * (1 - 1), 0 + time * (0 - 0)⟩ : Pair Rational 1) = ⟨1, 0⟩ := by
    apply Pair.ext <;> dsimp only <;> ring1
  rewrite [scalar] at value
  have original := congrArg Direction.value ((compared.get 0).get 1).traversal.initial.direction_eq
  change Direction.normalizedPair (Path.value ((whole.get 0).edges 1) 1 time) = _ at original
  have physical := (congrArg (fun edge => Path.value edge (1 : Rational) time) Physical.first_edge).trans value
  have normalized := congrArg Direction.normalizedPair physical
  have scaled := congrArg Direction.value (Direction.ofPair_scale
    ((PhysicalSources.Side.factors.get 0).eval time) (PhysicalSources.Side.factor_positive 0 time)
    (⟨1, 0⟩ : Pair Rational 1) (by decide))
  exact original.symm.trans (normalized.trans (scaled.trans (by decide)))

/-- The genuine final connector identifies the last physical direction with the same positive-cut east ray. -/
private theorem last_phase : ((compared.get 5).get 1).traversal.terminal.direction =
    (Direction.one : Direction (1 : Rational)) :=
  Curves.Perimeter.Word.closed_directions.trans first_phase

/-- Adopt the whole original east endpoint at the proved first physical direction. -/
public def initial : Endpoint.Observation Radial.Canonical.canonical Radial.Canonical.period
    ((compared.get 0).get 1).traversal.initial.direction :=
  Radial.Canonical.east.cast first_phase.symm

/-- Adopt the same complete endpoint at the independently retained final physical sample. -/
public def terminal : Endpoint.Observation Radial.Canonical.canonical Radial.Canonical.period
    ((compared.get 5).get 1).traversal.terminal.direction :=
  Radial.Canonical.east.cast last_phase.symm

/-- The initial endpoint retains the complete original phase-cast factory. -/
private theorem initial_original : initial = Radial.Canonical.east.cast first_phase.symm := by rfl

/-- The final endpoint retains its own actual direction-index adoption of the original cache. -/
private theorem terminal_original : terminal = Radial.Canonical.east.cast last_phase.symm := by rfl

/-- Both saved fold fields of the initial endpoint are exactly the original east fold. -/
private theorem initial_fold : initial.fold = Radial.Canonical.east.fold :=
  Endpoint.Observation.cast_fold _ _

/-- Both saved fold fields of the terminal endpoint are exactly the same original east fold. -/
private theorem terminal_fold : terminal.fold = Radial.Canonical.east.fold :=
  Endpoint.Observation.cast_fold _ _

/-- Both whole endpoint caches retain their original observations, with only proved direction indices transported. -/
private theorem endpoints_retained : HEq initial Radial.Canonical.east ∧ HEq terminal Radial.Canonical.east := by
  have original {first last : Direction (1 : Rational)} (same : first = last)
      (actual : Endpoint.Observation Radial.Canonical.canonical Radial.Canonical.period first) :
      HEq (actual.cast same) actual := by
    cases same
    exact heq_of_eq (Endpoint.Observation.cast_rfl actual)
  exact ⟨original first_phase.symm Radial.Canonical.east, original last_phase.symm Radial.Canonical.east⟩

/-- The observed physical word retains both actual endpoint operands and its independently scanned count.

The source comparison is the original physical six-head payment, including
its two nonzero frame terms. The saved canonical-cell reading and genuine
endpoint phase adoptions supply the original endpoint/period controller;
only the independently derived whole count is transported.
-/
private def reading : Endpoint.Reading Angular.Physical.output
    initial.fold.1 terminal.fold.1 Radial.Canonical.period.1 count := by
  have retained : Endpoint.Reading Angular.Physical.output
      Radial.Canonical.east.fold.1 Radial.Canonical.east.fold.1 Radial.Canonical.period.1 1 :=
    Angular.Physical.period.trans
      (Radial.Canonical.endpointPeriod.symm.trans Radial.Canonical.closedReadings)
  have counted := Eq.mpr (congrArg (fun value : Int => Endpoint.Reading
    Angular.Physical.output Radial.Canonical.east.fold.1
    Radial.Canonical.east.fold.1 Radial.Canonical.period.1 value) count_one) retained
  have first := congrArg (fun pair : CoherentNamed ×
    GeometricApproximation => pair.1) initial_fold
  have last := congrArg (fun pair : CoherentNamed ×
    GeometricApproximation => pair.1) terminal_fold
  exact Eq.mp (congrArg (fun value => Endpoint.Reading Angular.Physical.output
    initial.fold.1 value Radial.Canonical.period.1 count) last.symm)
      (Eq.mp (congrArg (fun value => Endpoint.Reading Angular.Physical.output
        value Radial.Canonical.east.fold.1 Radial.Canonical.period.1 count) first.symm) counted)

/-- The full reading factory retains the original physical and canonical-cell factors and scalar endpoint transports. -/
private theorem reading_original : reading = (by
  have retained : Endpoint.Reading Angular.Physical.output
      Radial.Canonical.east.fold.1 Radial.Canonical.east.fold.1 Radial.Canonical.period.1 1 :=
    Angular.Physical.period.trans
      (Radial.Canonical.endpointPeriod.symm.trans Radial.Canonical.closedReadings)
  have counted := Eq.mpr (congrArg (fun value : Int => Endpoint.Reading
    Angular.Physical.output Radial.Canonical.east.fold.1
    Radial.Canonical.east.fold.1 Radial.Canonical.period.1 value) count_one) retained
  have first := congrArg (fun pair : CoherentNamed ×
    GeometricApproximation => pair.1) initial_fold
  have last := congrArg (fun pair : CoherentNamed ×
    GeometricApproximation => pair.1) terminal_fold
  exact Eq.mp (congrArg (fun value => Endpoint.Reading Angular.Physical.output
    initial.fold.1 value Radial.Canonical.period.1 count) last.symm)
      (Eq.mp (congrArg (fun value => Endpoint.Reading Angular.Physical.output
        value Radial.Canonical.east.fold.1 Radial.Canonical.period.1 count) first.symm) counted)
) := by rfl

/-- The genuine radial curvature-area payment joins the same ordered boundary reading without changing its count. -/
private def area_reading : Endpoint.Reading Intrinsic.output initial.fold.1 terminal.fold.1
    Radial.Canonical.period.1 count :=
  (Congruence.coherentAdd_respects CurvatureArea.positive (CoherentNamed.Coherence.exact 0)
    Intrinsic.boundaryOutput Intrinsic.boundaryOutput CurvatureArea.positiveZero
      (NamedEquivalent.refl Intrinsic.boundaryOutput.name)).trans
        ((Add.coherentAdd_zero_left Intrinsic.boundaryOutput).trans reading)

/-- The area comparison uses the exact saved signed-area factor before the same old boundary reading. -/
private theorem area_reading_original : area_reading =
    (Congruence.coherentAdd_respects CurvatureArea.positive (CoherentNamed.Coherence.exact 0)
      Intrinsic.boundaryOutput Intrinsic.boundaryOutput CurvatureArea.positiveZero
        (NamedEquivalent.refl Intrinsic.boundaryOutput.name)).trans
          ((Add.coherentAdd_zero_left Intrinsic.boundaryOutput).trans reading) := by rfl

end Readings

end Jacobian.Boundary.SurfaceReference.Triangle.Physical.Perimeter

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain

end
