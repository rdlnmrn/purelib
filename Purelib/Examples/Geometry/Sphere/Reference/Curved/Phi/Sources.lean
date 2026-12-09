module

meta import Purelib.Elab.ConstructiveInjectivity

import Purelib.Geometry.Plane.Metric.Field.Pullback

import Purelib.Polynomial.Dense.Rational.Bounds.Quotient
import Purelib.Geometry.Plane.Metric.Connection.Scaled.Pullback
import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle.Metric
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle
import Purelib.RationalFunctions.Curve.Turning.Expression
import Purelib.Algebra.Field.ExplicitField
import Purelib.Polynomial.Dense.Basic
import Purelib.Geometry.Space.Sphere.Stereographic.Curvature
import Purelib.Geometry.Plane.Metric.Connection.Scaled
import Purelib.RationalFunctions.Curve.Turning.Map
import Purelib.RationalFunctions.Multivariate.Basic

import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Boundaries
import Purelib.Geometry.Plane.Point.RationalMap.ThirdDerivatives
import Purelib.LinearAlgebra.Coordinates2.Matrix
import Purelib.RationalFunctions.Multivariate.Composition.Guarded
import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap.Map
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle.Radial.Map
import Purelib.LinearAlgebra.Coordinates2.Matrix.RationalFunctions
import Purelib.RationalFunctions.Multivariate.Identity
import Purelib.Data.Gaussian.Cast
import Purelib.Geometry.Plane.RationalForm.Curve
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap.Polynomial
import Purelib.Geometry.Rational.Box.Polynomial.Integral

import Purelib.Integration.Program.Comparison
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Geometry.Rational.Affine
import Purelib.Algebra.Quadratic.Pair.Norm
import Purelib.Polynomial.Clearance.Pair.Basic
import Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange.Curve
import Purelib.Geometry.Plane.Metric.Field
import Purelib.Geometry.Rational.Plane.Turn.Path.Differential
import Purelib.RationalFunctions.Curve.Turning
import Purelib.Integration.Program.Gaussian.Combination
import Purelib.Geometry.Plane.Metric.Connection.Expressions
import Purelib.Geometry.Plane.Metric.Curvature.Expressions
import Purelib.Data.Vector.Dependent
import Purelib.Data.Vector.Basic
import Purelib.Polynomial.Bounds.Horner
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Polynomial.Dense.Rational.Bounds.Lipschitz
import Purelib.Tactic.Ring
import Purelib.Integration.Program.Gaussian.Admission.Reparameterization.Chain
import Purelib.Data.Rat.Fraction.Field
import Purelib.RationalFunctions.Curve.Canonical.Line.Segment
import Purelib.Algebra.Quadratic.Pair.Basic
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
import Purelib.Polynomial.Dense.Derivative
import Purelib.Approximation.Gaussian.Arithmetic.Add
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Riemann.Periods.PeriodMatrix
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Gaussian.Basic
import Purelib.Geometry.Rational.Plane.Turn.Differential
import Purelib.Integration.Program.Gaussian.Admission
import Purelib.Approximation.Gaussian.Coherent.Additive
import Purelib.Approximation.Gaussian.Coherent.Additive.Sum
import Purelib.Geometry.Space.Sphere.Stereographic.Sector
import Purelib.RationalFunctions.Curve.Differential
import Purelib.Geometry.Plane.Quadrant
import Purelib.Data.Rat.Fraction.Arithmetic

import Purelib.Approximation.Gaussian.Coherent.Additive.Sum.Observation
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap.Integral
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle.Integral
import Purelib.Geometry.Plane.Metric.Curvature.Values
import Purelib.Geometry.Plane.Point.RationalMap.Curve
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Geometry.Space.Sphere.Stereographic
import Purelib.Geometry.Plane.Metric.Field.DeterminantFactor.Frame
import Purelib.Polynomial.Dense.Rational.Pair.Path.Differential
import Purelib.Integration.Program.Gaussian.Basic
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Integration.Program.Gaussian.Arithmetic

import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle.Turning

import Purelib.Geometry.Rational.Plane.Turn.Path.Expression

public import Purelib.Examples.Geometry.Sphere.Reference.Curved.Phi.Images
import Purelib.Geometry.Plane.Metric.Curvature.Pullback

/-!
# Reference Curved Phi Sources on the original stereographic sphere

The original maps, curves, source programmes and retained caches remain
parents of these constructions and their exact geometric/source readbacks.
-/

open Purelib.Data.Rat.Fraction.Cast.Order (natCast_pos_direct)

namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Phi

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat (Interval)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Plane
open Purelib.Geometry.Rational.Plane.Turn.Path.Filling
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)

/-- The saved original phase comparison retains both normalized source endpoints. -/
private theorem phase_source_interval (quarter : Quadrant) (row : PhaseRow quarter) (side : Fin 3) :
    (row.scans.get side).interval.Contains 0 ∧ (row.scans.get side).interval.Contains 1 := by
  have original := phase_edge quarter row.columns.val row.edges side
  have first := (row.scans.get side).start_eq.trans
    ((congrArg PolynomialEdge.start original).trans (Grid.segment_unit _ _ _ _).1)
  have last := (row.scans.get side).stop_eq.trans
    ((congrArg PolynomialEdge.stop original).trans (Grid.segment_unit _ _ _ _).2)
  change ((_ ≤ (0 : Rational)) ∧ ((0 : Rational) ≤ _)) ∧ ((_ ≤ (1 : Rational)) ∧ ((1 : Rational) ≤ _))
  rewrite [first, last]
  decide

/-- The original certificate's same numerical floor bounds its saved edge on the saved comparison interval. -/
private theorem phase_source_lower (quarter : Quadrant) (row : PhaseRow quarter) (side : Fin 3)
    (time : Rational) (inside : (row.scans.get side).interval.Contains time) :
    1 / 16 ≤ (Turn.Path.value (row.edges.val.get side) 1 time).norm := by
  let actual := phaseClearance quarter row.source row.columns row.edges side
  have initial : (row.edges.val.get side).start ≤ time :=
    (row.scans.get side).start_eq ▸ inside.1
  have terminal : time ≤ (row.edges.val.get side).stop :=
    (row.scans.get side).stop_eq ▸ inside.2
  have paid : (1 / 16 : Rational) ≤ (row.edges.val.get side).realPart.eval time ^ 2 +
      (row.edges.val.get side).imagPart.eval time ^ 2 := actual.lower time ⟨initial, terminal⟩
  exact paid.trans_eq (by dsimp only [Turn.Path.value, Purelib.Algebra.Quadratic.Pair.norm]; ring1)

/-- Three original edge source tuples retain their same independent observations. -/
public abbrev PhaseSources (quarter : Quadrant) (row : PhaseRow quarter) :=
  DependentVector (fun side : Fin 3 => Turn.Path.HornerSource (row.edges.val.get side) ⟨0, 1⟩
    (row.scans.get side).interval (1 / 16) 1)

/-- Adopt the complete three-source row before constructing only missing angular source and observation caches. -/
public def preparePhaseSources (quarter : Quadrant) (row : PhaseRow quarter)
    (cached : Option (PhaseSources quarter row)) : PhaseSources quarter row :=
  match cached with
  | some retained => retained
  | none =>
    let edges := row.edges.val
    let comparisons := row.scans
    DependentVector.ofFn fun side => Turn.Path.HornerSource.prepare (edges.get side) ⟨0, 1⟩
      (comparisons.get side).interval (1 / 16) 1
      (phase_source_interval quarter row side).1 (phase_source_interval quarter row side).2
      (by decide) (phase_source_lower quarter row side) none

/-- Whole-row adoption retains all three original programmes and their complete observations. -/
private theorem preparePhaseSources_saved (quarter : Quadrant) (row : PhaseRow quarter)
    (retained : PhaseSources quarter row) : preparePhaseSources quarter row (some retained) = retained := by rfl

/-- The missing-source factory consumes the same saved edges and comparisons, without another scan or clearing. -/
private theorem preparePhaseSources_original (quarter : Quadrant) (row : PhaseRow quarter) :
    preparePhaseSources quarter row none =
      let edges := row.edges.val
      let comparisons := row.scans
      DependentVector.ofFn fun side => Turn.Path.HornerSource.prepare (edges.get side) ⟨0, 1⟩
        (comparisons.get side).interval (1 / 16) 1
        (phase_source_interval quarter row side).1 (phase_source_interval quarter row side).2
        (by decide) (phase_source_lower quarter row side) none := by rfl

/-- The four source rows adopt the same once-retained phase rows outside every side getter. -/
@[expose] public def phaseSources : DependentVector (fun quarter => PhaseSources quarter (phaseRows.get quarter)) :=
  .ofFn fun quarter => preparePhaseSources quarter (phaseRows.get quarter) none

/-- A quadrant lookup reads the same original three-source construction. -/
private theorem phaseSources_original (quarter : Quadrant) : phaseSources.get quarter =
    preparePhaseSources quarter (phaseRows.get quarter) none := DependentVector.ofFn_get _ _

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Phi

namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Phi

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Plane
open Purelib.Geometry.Rational.Plane.Turn.Path.Filling
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Topology.Surface.Triangulation (Corner)

/-- Read the native point of the same original affine phase-edge occurrence. -/
@[expose] public def phasePoint (quarter : Quadrant) (side : Fin 3) (time : Rational) : Point Rational :=
  let first := (phaseVertices.get quarter).get side
  let last := (phaseVertices.get quarter).get (Corner.nextPosition side)
  let point := Affine.line first (last - first) time
  ⟨point.re, point.im⟩

/-- Read the same affine side's genuine signed velocity from its original endpoint occurrences. -/
@[expose] public def phaseVelocity (quarter : Quadrant) (side : Fin 3) : Point Rational :=
  let first := (phaseVertices.get quarter).get side
  let last := (phaseVertices.get quarter).get (Corner.nextPosition side)
  ⟨last.re - first.re, last.im - first.im⟩

/-- The phase coefficient evaluates the original first column and its supplied ordered second-partial bank. -/
private def phaseCoefficient (quarter : Quadrant) (side : Fin 3) (time : Rational) : Canonical :=
  let expressions := (caches.2.get quarter).expressions
  let environment := Point.environment (phasePoint quarter side time)
  let velocity := phaseVelocity quarter side
  ⟨Turn.Differential.eta
    (⟨((expressions.first.get 0).get 0).eval environment,
      ((expressions.first.get 0).get 1).eval environment⟩ : Pair Rational 1)
    ⟨(((expressions.second.get 0).get 0).get 0).eval environment * velocity.x +
      (((expressions.second.get 1).get 0).get 0).eval environment * velocity.y,
      (((expressions.second.get 0).get 0).get 1).eval environment * velocity.x +
      (((expressions.second.get 1).get 0).get 1).eval environment * velocity.y⟩, 0⟩

/-- The genuine column norm excludes zero independently of the phase scanner or programme. -/
private theorem phase_column_nonzero (quarter : Quadrant) (side : Fin 3) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    (⟨((((caches.2.get quarter).expressions.first.get 0).get 0).eval
        (Point.environment (phasePoint quarter side time))),
      ((((caches.2.get quarter).expressions.first.get 0).get 1).eval
        (Point.environment (phasePoint quarter side time)))⟩ : Pair Rational 1) ≠ 0 := by
  have paid := column_norm_lower quarter (caches.2.get quarter) (phasePoint quarter side time)
    (phase_segment_inside quarter side time lower upper)
  intro zero
  have first := congrArg Pair.re zero
  have last := congrArg Pair.im zero
  change _ = (0 : Rational) at first last
  dsimp only at first last
  rewrite [first, last] at paid
  exact (by decide : ¬ (1 / 16 : Rational) ≤ 0) (paid.trans_eq (by ring1))

/-- The same raw phase edge reads the genuine directional first-column coefficient on its whole unit interval. -/
private theorem phase_source_coefficient (quarter : Quadrant) (row : PhaseRow quarter)
    (sources : PhaseSources quarter row) (side : Fin 3) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    (⟨Turn.Path.turning (row.edges.val.get side) (sources.get side).partials 1 time, 0⟩ : Canonical) =
      phaseCoefficient quarter side time := by
  have actual := Grid.segment_square_turning row.source row.columns.val row.columns.property
    ((phaseVertices.get quarter).get side)
    ((phaseVertices.get quarter).get (Corner.nextPosition side))
    (row.edges.val.get side) (phase_edge quarter row.columns.val row.edges side)
    (sources.get side).partials (sources.get side).partials_eq time (phasePoint quarter side time) rfl
    (column_source_defined quarter (caches.2.get quarter) row.source (phasePoint quarter side time))
    (phase_column_nonzero quarter side time lower upper)
  apply Canonical.ext
  · change Turn.Path.turning _ _ 1 time = _
    apply actual.trans
    dsimp only [phaseCoefficient, phaseVelocity]
    rewrite [(caches.2.get quarter).expressions.second_eq, (caches.2.get quarter).expressions.second_eq,
      (caches.2.get quarter).expressions.second_eq, (caches.2.get quarter).expressions.second_eq]
    rfl
  · rfl

/-- Read one programme from its exact original edge source without reconstructing a cache. -/
public def sourceProgram (quarter : Quadrant) (row : PhaseRow quarter)
    (sources : PhaseSources quarter row) (side : Fin 3) :
    Purelib.Integration.Program.Gaussian.Basic.RefinementProgram :=
  Turn.Path.HornerSource.program (edge := row.edges.val.get side) (physical := ⟨0, 1⟩)
    (interval := (row.scans.get side).interval) (floor := 1 / 16) (factor := 1) (sources.get side)

/-- Read the complete same observation at that retained source programme. -/
public def sourceObservation (quarter : Quadrant) (row : PhaseRow quarter)
    (sources : PhaseSources quarter row) (side : Fin 3) : (sourceProgram quarter row sources side).Observation :=
  Turn.Path.HornerSource.observation (edge := row.edges.val.get side) (physical := ⟨0, 1⟩)
    (interval := (row.scans.get side).interval) (floor := 1 / 16) (factor := 1) (sources.get side)

/-- A unit raw-edge source admits the same unscaled retained angular coefficient. -/
public theorem phase_unit_admitted {edge : PolynomialEdge} {interval : Interval.Bounds} {floor : Rational}
    (actual : Turn.Path.HornerSource edge ⟨0, 1⟩ interval floor 1) :
    actual.program.Admits (fun time => (⟨Turn.Path.turning edge actual.partials 1 time, 0⟩ : Canonical)) := by
  have original := Turn.Path.HornerSource.admitted actual
  apply original.congr
  intro time lower upper
  have parameter : (0 : Rational) + (1 - 0) * time = time := by ring1
  change (1 : Canonical) * ((⟨(1 : Rational) - 0, 0⟩ : Canonical) *
    ⟨Turn.Path.turning _ _ 1 (0 + (1 - 0) * time), 0⟩) = _
  rewrite [parameter, Purelib.Data.Gaussian.Basic.one_mul]
  apply Canonical.ext
  · change ((1 : Rational) - 0) * _ - 0 * 0 = _
    ring1
  · change ((1 : Rational) - 0) * 0 + 0 * _ = 0
    ring1

/-- Genuine raw-edge admission gives each same saved phase programme its physical first-column coefficient. -/
private theorem phase_source_admitted (quarter : Quadrant) (row : PhaseRow quarter)
    (sources : PhaseSources quarter row) (side : Fin 3) :
    (sourceProgram quarter row sources side).Admits (phaseCoefficient quarter side) :=
  (phase_unit_admitted (sources.get side)).congr (phase_source_coefficient quarter row sources side)

/-- Read the same once-retained source programme without invoking any source or observation factory. -/
@[expose] public def phaseProgram (quarter : Quadrant) (side : Fin 3) :=
  sourceProgram quarter (phaseRows.get quarter) (phaseSources.get quarter) side

/-- The complete saved observation belongs to that exact same phase programme. -/
@[expose] public def phaseObservation (quarter : Quadrant) (side : Fin 3) : (phaseProgram quarter side).Observation :=
  sourceObservation quarter (phaseRows.get quarter) (phaseSources.get quarter) side

/-- All three retained actual phase programmes admit their genuine directional column coefficients. -/
private theorem phaseProgram_admitted (quarter : Quadrant) (side : Fin 3) :
    (phaseProgram quarter side).Admits (phaseCoefficient quarter side) :=
  phase_source_admitted quarter (phaseRows.get quarter) (phaseSources.get quarter) side

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Phi

namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Phi

open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Metric
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Plane
open Purelib.Topology.Surface.Triangulation (Corner)
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Integration.Polynomial.Gaussian.Cell.Basic (CellModel)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Examples.Geometry.Sphere.Reference.Seams.RadialStrips.Chords.Pairs
open Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature.Signed

/-- The same saved reference vertices read their genuine zero and two directed axis endpoints. -/
public theorem phase_endpoint_values (quarter : Quadrant) :
    (phaseVertices.get quarter).get 0 = (0 : Canonical) ∧
      (phaseVertices.get quarter).get 1 = Sector.base quarter ∧
      (phaseVertices.get quarter).get 2 = Sector.base (Quadrant.next quarter) := by
  have actual := phase_vertices quarter
  exact ⟨actual.1.trans
      ((by decide : ∀ quarter : Quadrant, Sector.Triangle.parameterPair quarter 0 0 = (0 : Canonical)) quarter),
    actual.2.1.trans ((by decide : ∀ quarter : Quadrant,
      Sector.Triangle.parameterPair quarter 1 0 = Sector.base quarter) quarter),
    actual.2.2.trans ((by decide : ∀ quarter : Quadrant,
      Sector.Triangle.parameterPair quarter 0 1 = Sector.base (Quadrant.next quarter)) quarter)⟩

/-- An original affine side preparation has the same native phase point and genuine signed phase velocity. -/
private theorem phase_line_jets (quarter : Quadrant) (side : Fin 3) {curve : RationalCurve}
    (original : curve = Line.segment ((phaseVertices.get quarter).get side)
      ((phaseVertices.get quarter).get (Corner.nextPosition side)))
    (prepared : Prepared curve 0 1) (time : Rational) :
    prepared.chartPoint time = phasePoint quarter side time ∧
      prepared.chartTangent time = phaseVelocity quarter side := by
  cases original
  constructor
  · change (⟨((Line.segment _ _).point time).re, ((Line.segment _ _).point time).im⟩ : Point Rational) = _
    rewrite [Line.segment_point]
    apply Point.ext <;> dsimp only [phasePoint, Affine.line]
    all_goals
      simp only [Basic.add_re, Basic.add_im, Basic.mul_re, Basic.mul_im,
        Basic.sub_re, Basic.sub_im, Cast.ofCoordinate_re, Cast.ofCoordinate_im]
      ring1
  · change (⟨(prepared.differential.tangent time).re,
      (prepared.differential.tangent time).im⟩ : Point Rational) = _
    rewrite [Line.segment_tangent]
    apply Point.ext <;> dsimp only [phaseVelocity]
    · exact Basic.sub_re _ _
    · exact Basic.sub_im _ _

/-- The outgoing radial retains its actual phase-edge point and first jet. -/
public theorem outgoing_phase_jets (quarter : Quadrant) (time : Rational) :
    (positions.get quarter).1.chartPoint time = phasePoint quarter 0 time ∧
      (positions.get quarter).1.chartTangent time = phaseVelocity quarter 0 := by
  apply phase_line_jets quarter 0 _ (positions.get quarter).1 time
  change boundaries.curve quarter 0 = Line.segment ((phaseVertices.get quarter).get 0)
    ((phaseVertices.get quarter).get 1)
  rewrite [(phase_endpoint_values quarter).1, (phase_endpoint_values quarter).2.1]
  exact boundaries.radial_out_curve quarter

/-- The genuine descending native chord retains its same phase-edge point and negative first component. -/
public theorem chord_phase_jets (quarter : Quadrant) (time : Rational) :
    (positions.get quarter).2.1.chartPoint time = phasePoint quarter 1 time ∧
      (positions.get quarter).2.1.chartTangent time = phaseVelocity quarter 1 := by
  apply phase_line_jets quarter 1 _ (positions.get quarter).2.1 time
  change chords quarter = Line.segment ((phaseVertices.get quarter).get 1) ((phaseVertices.get quarter).get 2)
  rewrite [(phase_endpoint_values quarter).2.1, (phase_endpoint_values quarter).2.2]
  exact chord_original quarter

/-- The returning radial retains its actual phase-edge point and true descending radial first jet. -/
public theorem returning_phase_jets (quarter : Quadrant) (time : Rational) :
    (positions.get quarter).2.2.chartPoint time = phasePoint quarter 2 time ∧
      (positions.get quarter).2.2.chartTangent time = phaseVelocity quarter 2 := by
  apply phase_line_jets quarter 2 _ (positions.get quarter).2.2 time
  change boundaries.curve quarter 2 = Line.segment ((phaseVertices.get quarter).get 2)
    ((phaseVertices.get quarter).get 0)
  rewrite [(phase_endpoint_values quarter).2.2, (phase_endpoint_values quarter).1]
  exact boundaries.radial_in_curve quarter

/-- The original ordered first and second partials read exactly the actual Jacobian-column coefficient. -/
private theorem phase_coefficient_jacobian (quarter : Quadrant) (side : Fin 3) (time : Rational) :
    (phaseCoefficient quarter side time).re =
      let expressions := (caches.2.get quarter).expressions
      let point := phasePoint quarter side time
      let velocity := phaseVelocity quarter side
      let jacobian := Matrix.RationalFunctions.eval (Point.environment point) expressions.jacobian
      let variation := Matrix.add
        (Matrix.scalarScale velocity.x (Matrix.RationalFunctions.eval (Point.environment point)
          (expressions.jacobianDerivatives.get 0)))
        (Matrix.scalarScale velocity.y (Matrix.RationalFunctions.eval (Point.environment point)
          (expressions.jacobianDerivatives.get 1)))
      Turn.Differential.eta (⟨jacobian.a, jacobian.c⟩ : Pair Rational 1) ⟨variation.a, variation.c⟩ := by
  dsimp only
  rewrite [(caches.2.get quarter).expressions.jacobian_eq,
    (caches.2.get quarter).expressions.jacobianDerivatives_eq 0,
    (caches.2.get quarter).expressions.jacobianDerivatives_eq 1]
  dsimp only [phaseCoefficient, Matrix.RationalFunctions.eval, Matrix.map, Matrix.add, Matrix.scalarScale]
  apply congrArg (fun tangent : Pair Rational 1 => Turn.Differential.eta
    (⟨_, _⟩ : Pair Rational 1) tangent)
  apply Pair.ext <;> ring1

/-- The same saved phase programme admits the actual frame correction along the same native prepared side.

Both point and first-jet equations come from the original affine side.
The phase admission uses its retained RF partials and original raw edge;
the conformal-column law identifies the physical correction without any
phase integral or winding premise.
-/
public theorem correction_admitted (quarter : Quadrant) (side : Fin 3) {curve : RationalCurve}
    (prepared : Prepared curve 0 1)
    (points : ∀ time, prepared.chartPoint time = phasePoint quarter side time)
    (velocities : ∀ time, prepared.chartTangent time = phaseVelocity quarter side) :
    (phaseProgram quarter side).Admits (fun time =>
      (⟨(sourceForms.get quarter).2.2.alongCurve prepared time, 0⟩ : Canonical)) := by
  apply (phaseProgram_admitted quarter side).congr
  intro time lower upper
  have inside : Sector.Triangle.Contains quarter (prepared.chartPoint time) := by
    rewrite [points time]
    exact phase_segment_inside quarter side time lower upper
  have actual := correction_column quarter (caches.2.get quarter) (sourceExpressions.get quarter)
    (sourceForms.get quarter) prepared time inside
  rewrite [points time, velocities time] at actual
  apply Canonical.ext
  · exact (phase_coefficient_jacobian quarter side time).trans actual.symm
  · rfl

/-- Read the retained singleton target cell from the original zero or negative-arc model. -/
public def connectionTargetCells (quarter : Quadrant) (side : Fin 3) (stage : Nat) : CellModel :=
  if side.val = 1 then
    (target_arc_admitted quarter (preparations.get quarter)).cellOfModel stage (SideSources.arcProgram.model stage) rfl
  else Phases.Source.zero_admitted.cellOfModel stage (Phases.Source.program.model stage) rfl

/-- The target model keeps its same original single-cell list at each finite stage. -/
public theorem connectionTargetCells_original (quarter : Quadrant) (side : Fin 3) (stage : Nat) :
    ((targetProgram side).model stage).cells = [connectionTargetCells quarter side stage] := by
  by_cases middle : side.val = 1
  · dsimp only [targetProgram, connectionTargetCells]
    rewrite [ite_eq_left middle, ite_eq_left middle]
    exact (target_arc_admitted quarter (preparations.get quarter)).cellOfModel_original stage _ rfl
  · dsimp only [targetProgram, connectionTargetCells]
    rewrite [ite_eq_right middle, ite_eq_right middle]
    exact Phases.Source.zero_admitted.cellOfModel_original stage _ rfl

/-- Read the same actual singleton phase model cell without rebuilding its source or observation. -/
public def connectionPhaseCells (quarter : Quadrant) (side : Fin 3) (stage : Nat) : CellModel :=
  (phaseProgram_admitted quarter side).cellOfModel stage ((phaseProgram quarter side).model stage) rfl

/-- The actual phase programme retains that same original singleton model cell. -/
public theorem connectionPhaseCells_original (quarter : Quadrant) (side : Fin 3) (stage : Nat) :
    ((phaseProgram quarter side).model stage).cells = [connectionPhaseCells quarter side stage] :=
  (phaseProgram_admitted quarter side).cellOfModel_original stage _ rfl

set_option genInjectivity false in
/-- One source cache retains the original sum models, their exact sum programme and its complete observation. -/
public structure ConnectionSource (quarter : Quadrant) (side : Fin 3) : Type 1 where
  /-- The retained sum models pairing the target and phase programmes. -/
  models : RefinementProgram.SumModels (targetProgram side) (phaseProgram quarter side)
  /-- The retained sum models equal the cell-based sum-model construction. -/
  models_eq : models = RefinementProgram.SumModels.ofCells (targetProgram side) (phaseProgram quarter side)
    (connectionTargetCells quarter side) (connectionPhaseCells quarter side)
    (connectionTargetCells_original quarter side) (connectionPhaseCells_original quarter side)
  /-- The sum refinement programme formed from the target and phase programmes. -/
  program : RefinementProgram
  /-- The retained sum programme equals the sum of the target and phase programmes under the retained models. -/
  program_eq : program = RefinementProgram.add (targetProgram side) (phaseProgram quarter side) models
  /-- The complete observation retained for the sum programme. -/
  observation : program.Observation

/-- Adopt a complete source sum before constructing only missing sum models, programme and observation.

The target and phase programme pointers remain original. The two existing
model callbacks supply their actual singleton cells, and the existing sum
and observation constructors are each invoked once for this new source.
-/
private def prepareConnectionSource (quarter : Quadrant) (side : Fin 3)
    (cached : Option (ConnectionSource quarter side)) : ConnectionSource quarter side :=
  match cached with
  | some retained => retained
  | none =>
    let models := RefinementProgram.SumModels.ofCells (targetProgram side) (phaseProgram quarter side)
      (connectionTargetCells quarter side) (connectionPhaseCells quarter side)
      (connectionTargetCells_original quarter side) (connectionPhaseCells_original quarter side)
    let program := RefinementProgram.add (targetProgram side) (phaseProgram quarter side) models
    let observation := RefinementProgram.Observation.prepare program
    ⟨models, rfl, program, rfl, observation⟩

/-- Whole-source adoption retains every saved model, programme and complete controller. -/
private theorem prepareConnectionSource_saved (quarter : Quadrant) (side : Fin 3)
    (retained : ConnectionSource quarter side) :
    prepareConnectionSource quarter side (some retained) = retained := by rfl

/-- The missing-source branch is exactly the retained sum-model, programme and observation factory. -/
private theorem prepareConnectionSource_original (quarter : Quadrant) (side : Fin 3) :
    prepareConnectionSource quarter side none =
      let models := RefinementProgram.SumModels.ofCells (targetProgram side) (phaseProgram quarter side)
        (connectionTargetCells quarter side) (connectionPhaseCells quarter side)
        (connectionTargetCells_original quarter side) (connectionPhaseCells_original quarter side)
      let program := RefinementProgram.add (targetProgram side) (phaseProgram quarter side) models
      let observation := RefinementProgram.Observation.prepare program
      (⟨models, rfl, program, rfl, observation⟩ : ConnectionSource quarter side) := by rfl

/-- Retain each actual three-side source construction once before any programme or comparison lookup. -/
public def connectionSources : DependentVector (fun quarter : Quadrant =>
    DependentVector (fun side : Fin 3 => ConnectionSource quarter side)) :=
  .ofFn fun quarter => .ofFn fun side => prepareConnectionSource quarter side none

/-- Read the same new source programme without constructing another sum model. -/
@[expose] public def connectionProgram (quarter : Quadrant) (side : Fin 3) : RefinementProgram :=
  ((connectionSources.get quarter).get side).program

/-- Read the exact complete observation already retained with that source programme. -/
@[expose]
public def connectionObservation (quarter : Quadrant) (side : Fin 3) : (connectionProgram quarter side).Observation :=
  ((connectionSources.get quarter).get side).observation

/-- The actual source programme and three retained observations realize the genuine native connection assignment. -/
public def side_connection_assignment (quarter : Quadrant) (side : Fin 3) {curve : RationalCurve}
    (original : curve = if side.val = 1
      then Line.segment (Sector.base quarter) (Sector.base (Quadrant.next quarter))
      else boundaries.curve quarter side)
    (prepared : Prepared curve 0 1) (sourceAcceleration : prepared.differential.tangentCurve.Differential)
    (targetPrepared : Prepared (boundaries.curve quarter side) 0 1)
    (targetSecond : targetPrepared.differential.tangentCurve.Differential)
    (points : ∀ time, prepared.chartPoint time = phasePoint quarter side time)
    (velocities : ∀ time, prepared.chartTangent time = phaseVelocity quarter side) :=
  connection_assignment quarter (caches.2.get quarter) (sourceExpressions.get quarter) (sourceForms.get quarter)
    side original prepared sourceAcceleration targetPrepared targetSecond
    (fun time lower upper => (points time).symm ▸ phase_segment_inside quarter side time lower upper)
    (phaseProgram quarter side) (connectionProgram quarter side)
    (correction_admitted quarter side prepared points velocities)
    (connectionTargetCells quarter side) (connectionPhaseCells quarter side)
    (connectionTargetCells_original quarter side) (connectionPhaseCells_original quarter side)
    ((connectionSources.get quarter).get side).models ((connectionSources.get quarter).get side).models_eq
    ((connectionSources.get quarter).get side).program_eq
    (connectionObservation quarter side) (phaseObservation quarter side)

/-- The outgoing source uses its actual retained native jets, old zero target and same saved phase observation. -/
public def outgoing_connection_assignment (quarter : Quadrant) :=
  side_connection_assignment quarter 0 rfl (positions.get quarter).1 (nativeAccelerations.get quarter).1
    (positions.get quarter).1 (nativeAccelerations.get quarter).1
    (fun time => (outgoing_phase_jets quarter time).1) (fun time => (outgoing_phase_jets quarter time).2)

/-- The descending native chord uses its true jets, old negative-arc target and same independent phase observation. -/
public def chord_connection_assignment (quarter : Quadrant) :=
  side_connection_assignment quarter 1 (chord_original quarter) (positions.get quarter).2.1
    (nativeAccelerations.get quarter).2.1 (preparations.get quarter) (targetAcceleration quarter)
    (fun time => (chord_phase_jets quarter time).1) (fun time => (chord_phase_jets quarter time).2)

/-- The returning source preserves its actual negative radial jet and the same original target and phase controllers. -/
public def returning_connection_assignment (quarter : Quadrant) :=
  side_connection_assignment quarter 2 rfl (positions.get quarter).2.2 (nativeAccelerations.get quarter).2.2
    (positions.get quarter).2.2 (nativeAccelerations.get quarter).2.2
    (fun time => (returning_phase_jets quarter time).1) (fun time => (returning_phase_jets quarter time).2)

/-- The actual outgoing source sum admits the genuine varying-metric physical connection coefficient. -/
public theorem outgoing_connection_admitted (quarter : Quadrant) :
    (connectionProgram quarter 0).Admits (RationalForm.coefficient (sourceForms.get quarter).2.1.forms
      (boundaries.curve quarter 0) (positions.get quarter).1.differential) :=
  (outgoing_connection_assignment quarter).property

/-- The actual descending native chord source sum admits its genuine physical connection coefficient. -/
public theorem chord_connection_admitted (quarter : Quadrant) :
    (connectionProgram quarter 1).Admits (RationalForm.coefficient (sourceForms.get quarter).2.1.forms
      (chords quarter) (positions.get quarter).2.1.differential) :=
  (chord_connection_assignment quarter).property

/-- The actual returning source sum admits its genuine signed physical connection coefficient. -/
public theorem returning_connection_admitted (quarter : Quadrant) :
    (connectionProgram quarter 2).Admits (RationalForm.coefficient (sourceForms.get quarter).2.1.forms
      (boundaries.curve quarter 2) (positions.get quarter).2.2.differential) :=
  (returning_connection_assignment quarter).property

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Phi

namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Phi

open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Examples.Geometry.Sphere.Ordinary

/-- The original image comparison covers both normalized endpoints of its same prepared image. -/
private theorem angular_source_interval (quarter : Quadrant) (index : Fin 6) (actual : Image quarter index false)
    (scan : Comparison actual.2.edge 1) : scan.interval.Contains 0 ∧ scan.interval.Contains 1 := by
  have first := scan.start_eq.trans actual.2.edge_start
  have last := scan.stop_eq.trans actual.2.edge_stop
  change ((_ ≤ (0 : Rational)) ∧ ((0 : Rational) ≤ _)) ∧ ((_ ≤ (1 : Rational)) ∧ ((1 : Rational) ≤ _))
  rewrite [first, last]
  decide

/-- The same actual source-clearance floor bounds the saved image on its original comparison interval. -/
public theorem angular_source_lower (quarter : Quadrant) (index : Fin 6) (actual : Image quarter index false)
    (scan : Comparison actual.2.edge 1) (time : Rational) (inside : scan.interval.Contains time) :
    (sourceClearance quarter index actual).bound ≤ (Path.value actual.2.edge 1 time).norm := by
  have lower : actual.2.edge.start ≤ time := scan.start_eq ▸ inside.1
  have upper : time ≤ actual.2.edge.stop := scan.stop_eq ▸ inside.2
  have paid := (sourceClearance quarter index actual).lower time ⟨lower, upper⟩
  exact paid.trans_eq (by dsimp only [Path.value, Pair.norm]; ring1)

/-- Actual angular source tuples retain the six original image preparations, scan intervals and paid source floors. -/
public abbrev AngularSources (quarter : Quadrant)
    (images : DependentVector (fun index : Fin 6 => Image quarter index false))
    (scans : DependentVector (fun index : Fin 6 => Comparison (images.get index).2.edge 1)) :=
  DependentVector (fun index : Fin 6 => Prepared.HornerSource (images.get index).2 (scans.get index).interval
    (sourceClearance quarter index (images.get index)).bound 1)

/-- Adopt the whole angular source row before computing its missing polynomial, programme and observation caches. -/
public def prepareAngularSources (quarter : Quadrant)
    (images : DependentVector (fun index : Fin 6 => Image quarter index false))
    (scans : DependentVector (fun index : Fin 6 => Comparison (images.get index).2.edge 1))
    (cached : Option (AngularSources quarter images scans)) : AngularSources quarter images scans :=
  match cached with
  | some retained => retained
  | none =>
    DependentVector.ofFn fun index => Prepared.HornerSource.prepare (images.get index).2
      (scans.get index).interval (sourceClearance quarter index (images.get index)).bound 1
      (angular_source_interval quarter index (images.get index) (scans.get index)).1
      (angular_source_interval quarter index (images.get index) (scans.get index)).2
      (sourceClearance quarter index (images.get index)).positive
      (angular_source_lower quarter index (images.get index) (scans.get index)) none

/-- Supplying the complete source row returns its original programmes, observations and bounds unchanged. -/
public theorem prepareAngularSources_saved (quarter : Quadrant)
    (images : DependentVector (fun index : Fin 6 => Image quarter index false))
    (scans : DependentVector (fun index : Fin 6 => Comparison (images.get index).2.edge 1))
    (retained : AngularSources quarter images scans) :
    prepareAngularSources quarter images scans (some retained) = retained := (rfl)

/-- The absent row constructs each source exactly once on its same preparation, paid floor and saved scan interval. -/
private theorem prepareAngularSources_original (quarter : Quadrant)
    (images : DependentVector (fun index : Fin 6 => Image quarter index false))
    (scans : DependentVector (fun index : Fin 6 => Comparison (images.get index).2.edge 1)) :
    prepareAngularSources quarter images scans none =
      DependentVector.ofFn fun index => Prepared.HornerSource.prepare (images.get index).2
        (scans.get index).interval (sourceClearance quarter index (images.get index)).bound 1
        (angular_source_interval quarter index (images.get index) (scans.get index)).1
        (angular_source_interval quarter index (images.get index) (scans.get index)).2
        (sourceClearance quarter index (images.get index)).positive
        (angular_source_lower quarter index (images.get index) (scans.get index)) none := by rfl

/-- Read the same retained image-angular programme without a source or scaling factory. -/
@[expose] public def imageAngularProgram (quarter : Quadrant)
    (images : DependentVector (fun index : Fin 6 => Image quarter index false))
    (scans : DependentVector (fun index : Fin 6 => Comparison (images.get index).2.edge 1))
    (sources : AngularSources quarter images scans) (index : Fin 6) : RefinementProgram :=
  Prepared.HornerSource.program (sources.get index)

/-- Read the complete original observation of the same retained image-angular programme. -/
@[expose] public def imageAngularObservation (quarter : Quadrant)
    (images : DependentVector (fun index : Fin 6 => Image quarter index false))
    (scans : DependentVector (fun index : Fin 6 => Comparison (images.get index).2.edge 1))
    (sources : AngularSources quarter images scans) (index : Fin 6) :
    (imageAngularProgram quarter images scans sources index).Observation :=
  Prepared.HornerSource.observation (sources.get index)

/-- The saved programme admits the genuine angular coefficient of its same original image differential. -/
public theorem imageAngularProgram_admitted (quarter : Quadrant)
    (images : DependentVector (fun index : Fin 6 => Image quarter index false))
    (scans : DependentVector (fun index : Fin 6 => Comparison (images.get index).2.edge 1))
    (sources : AngularSources quarter images scans) (index : Fin 6) :
    (imageAngularProgram quarter images scans sources index).Admits
      (fun time => (images.get index).2.turningCoefficient 1 time) := by
  have original := Prepared.HornerSource.admitted (sources.get index) (fun time lower upper => by
    have parameter : (0 : Rational) + (1 - 0) * time = time := by ring1
    rewrite [parameter]
    exact source_image_defined quarter index (images.get index) time lower upper)
  apply original.congr
  intro time _ _
  exact Basic.one_mul _

/-- Actual image and source factories retain the genuine admissions and independently computed whole winding. -/
private theorem prepared_angular_sources (quarter : Quadrant)
    (savedImages : Option (DependentVector (fun index : Fin 6 => Image quarter index false))) :
    let rows := prepareMatrixRows quarter none
    let images := prepareImages quarter false rows savedImages
    let scans := DependentVector.ofFn fun index : Fin 6 =>
      prepareSourceComparison quarter index (images.get index) none
    let sources := prepareAngularSources quarter images scans none
    (∀ index, (imageAngularProgram quarter images scans sources index).Admits
      (fun time => (images.get index).2.turningCoefficient 1 time)) ∧
      (TangentWord.order.map (fun index => (scans.get index).traversal.crossings)).foldl Int.add 0 = 1 ∧
      (TangentWord.order.map (fun index => (images.get index).2.edge.doubledWinding)).foldl Int.add 0 = 4 := by
  intro rows images scans sources
  exact ⟨imageAngularProgram_admitted quarter images scans sources,
    source_count_one quarter (phaseRows.get quarter) images scans,
    source_raw_four quarter (phaseRows.get quarter) images scans⟩

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Phi

namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Phi

open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Approximation.Gaussian.Arithmetic
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum
open Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature.Signed
open Purelib.Examples.Geometry.Sphere.Reference.Seams.RadialStrips.Chords.Pairs

/-- Each original side keeps the comparison of its actual source, target and phase observations. -/
@[expose] public def connectionCompared (quarter : Quadrant) (side : Fin 3) :
    NamedEquivalent (connectionObservation quarter side).output.name
      (CoherentNamed.add (targetObservation side).output (phaseObservation quarter side).output).name :=
  Fin.cases (outgoing_connection_assignment quarter).val
    (fun side => Fin.cases (chord_connection_assignment quarter).val
      (fun side => Fin.cases (returning_connection_assignment quarter).val
        (fun empty => Fin.elim0 empty) side) side) side

/-- The original three sides index the same retained source, target and phase output folds. -/
public abbrev ConnectionSum (quarter : Quadrant) :=
  RefinementProgram.OutputSumAddition (connectionProgram quarter) targetProgram (phaseProgram quarter) [0, 1, 2]

/-- Adopt the complete output comparison before constructing only its missing ordered folds.

Each head is read from the original complete observation. The existing
finite sum operation constructs the three whole folds together, sharing
their proper tails without replaying a programme or observation factory.
-/
public def prepareConnectionSum (quarter : Quadrant) (cached : Option (ConnectionSum quarter)) :
    ConnectionSum quarter :=
  match cached with
  | some retained => retained
  | none => RefinementProgram.outputSum_add_ofObservations
      (connectionProgram quarter) targetProgram (phaseProgram quarter)
      (fun side => (connectionObservation quarter side).output)
      (fun side => (targetObservation side).output)
      (fun side => (phaseObservation quarter side).output)
      (fun side => (connectionObservation quarter side).output_original)
      (fun side => (targetObservation side).output_original)
      (fun side => (phaseObservation quarter side).output_original)
      [0, 1, 2] (fun side _ => connectionCompared quarter side)

/-- A saved whole comparison preserves its three original folds and paid controller. -/
private theorem prepareConnectionSum_saved (quarter : Quadrant) (retained : ConnectionSum quarter) :
    prepareConnectionSum quarter (some retained) = retained := by rfl

/-- The missing branch is the original ordered sum operation on the same saved observations. -/
private theorem prepareConnectionSum_original (quarter : Quadrant) :
    prepareConnectionSum quarter none = RefinementProgram.outputSum_add_ofObservations
      (connectionProgram quarter) targetProgram (phaseProgram quarter)
      (fun side => (connectionObservation quarter side).output)
      (fun side => (targetObservation side).output)
      (fun side => (phaseObservation quarter side).output)
      (fun side => (connectionObservation quarter side).output_original)
      (fun side => (targetObservation side).output_original)
      (fun side => (phaseObservation quarter side).output_original)
      [0, 1, 2] (fun side _ => connectionCompared quarter side) := by rfl

/-- Retain each original quadrant's three whole source folds and their additive comparison once. -/
@[expose] public def connectionSums : DependentVector (fun quarter : Quadrant => ConnectionSum quarter) :=
  .ofFn fun quarter => prepareConnectionSum quarter none

/-- Read the original whole native connection output without rebuilding its ordered fold. -/
@[expose] public def connectionWhole (quarter : Quadrant) : CoherentNamed := (connectionSums.get quarter).first

/-- Read the same whole target connection output from the retained common sum. -/
private def connectionTargetWhole (quarter : Quadrant) : CoherentNamed := (connectionSums.get quarter).second

/-- Read the same whole phase output from the retained common sum. -/
public def phaseWhole (quarter : Quadrant) : CoherentNamed := (connectionSums.get quarter).third

/-- The whole native connection is its original target fold plus the same complete phase fold. -/
private def connection_whole_compared (quarter : Quadrant) :
    NamedEquivalent (connectionWhole quarter).name
      (CoherentNamed.add (connectionTargetWhole quarter) (phaseWhole quarter)).name :=
  (connectionSums.get quarter).equivalent

/-- The cached phase whole retains its actual original programme word. -/
private theorem phaseWhole_original (quarter : Quadrant) :
    phaseWhole quarter = RefinementProgram.outputSum ([0, 1, 2].map (phaseProgram quarter)) :=
  (connectionSums.get quarter).third_eq

/-- The same phase whole reads exactly the three retained observation heads. -/
public theorem phaseWhole_heads (quarter : Quadrant) :
    phaseWhole quarter = Sum.sumList ([0, 1, 2].map
      (fun side => (phaseObservation quarter side).output)) := by
  change phaseWhole quarter = CoherentNamed.add (phaseObservation quarter 0).output
    (CoherentNamed.add (phaseObservation quarter 1).output
      (CoherentNamed.add (phaseObservation quarter 2).output (CoherentNamed.Coherence.exact 0)))
  rewrite [(phaseObservation quarter 0).output_original, (phaseObservation quarter 1).output_original,
    (phaseObservation quarter 2).output_original]
  exact phaseWhole_original quarter

/-- The original three phase observations index their retained productive and geometric whole. -/
private abbrev PhaseFold (quarter : Quadrant) :=
  Sum.ObservedFold (fun side : Fin 3 => (phaseObservation quarter side).output)
    (fun side => (phaseObservation quarter side).geometric) [0, 1, 2]

/-- Adopt a whole phase view or attach the missing geometric fold to its existing productive whole.

The whole productive output is the phase component of the saved connection
sum. The original observation comparisons construct only the required
geometric fold and comparison tails; no programme, observation or productive
whole is prepared again.
-/
private def preparePhaseFold (quarter : Quadrant) (cached : Option (PhaseFold quarter)) : PhaseFold quarter :=
  match cached with
  | some retained => retained
  | none =>
    let head := phaseWhole quarter
    let geometric := Sum.geometricList ([0, 1, 2].map (fun side => (phaseObservation quarter side).geometric))
    let compared := Sum.equivalent_geometric_ofHeadComparisons
      (fun side : Fin 3 => (phaseObservation quarter side).output)
      (fun side => (phaseObservation quarter side).geometric)
      (fun side => (phaseObservation quarter side).comparison) [0, 1, 2]
      head geometric (phaseWhole_heads quarter) rfl
    ⟨head, geometric, compared, phaseWhole_heads quarter, rfl⟩

/-- A saved whole phase view returns its original output, geometric stream and comparison. -/
private theorem preparePhaseFold_saved (quarter : Quadrant) (retained : PhaseFold quarter) :
    preparePhaseFold quarter (some retained) = retained := by rfl

/-- The missing phase view adopts exactly the productive whole already retained by the connection sum. -/
private theorem preparePhaseFold_head (quarter : Quadrant) :
    (preparePhaseFold quarter none).value = phaseWhole quarter := by rfl

/-- Retain each original phase whole and its actual geometric observations once. -/
private def phaseFolds : DependentVector (fun quarter : Quadrant => PhaseFold quarter) :=
  .ofFn fun quarter => preparePhaseFold quarter none

/-- Read the same original phase whole view without reconstructing its geometric fold. -/
private def phaseFold (quarter : Quadrant) : PhaseFold quarter := phaseFolds.get quarter

/-- The retained phase view keeps the exact whole output used in the native connection comparison. -/
private theorem phaseFold_head (quarter : Quadrant) : (phaseFold quarter).value = phaseWhole quarter := by
  have retained := DependentVector.ofFn_get (fun quarter => preparePhaseFold quarter none) quarter
  exact (congrArg (fun value : PhaseFold quarter => value.value) retained).trans (preparePhaseFold_head quarter)

/-- The cached target whole retains its actual original three-side programme word. -/
private theorem connectionTargetWhole_original (quarter : Quadrant) :
    connectionTargetWhole quarter = RefinementProgram.outputSum ([0, 1, 2].map targetProgram) :=
  (connectionSums.get quarter).second_eq

/-- The target whole reads its original saved observation heads in the same three-side order. -/
private theorem connectionTargetWhole_heads (quarter : Quadrant) :
    connectionTargetWhole quarter = Sum.sumList ([0, 1, 2].map
      (fun side => (targetObservation side).output)) := by
  change connectionTargetWhole quarter = CoherentNamed.add (targetObservation 0).output
    (CoherentNamed.add (targetObservation 1).output
      (CoherentNamed.add (targetObservation 2).output (CoherentNamed.Coherence.exact 0)))
  rewrite [(targetObservation 0).output_original, (targetObservation 1).output_original,
    (targetObservation 2).output_original]
  exact connectionTargetWhole_original quarter

/-- The two radial targets and negative arc retain their exact original saved heads. -/
private theorem connection_target_heads :
    (targetObservation 0).output = Phases.Source.output ∧
      (targetObservation 1).output = SideSources.arcHead ∧
      (targetObservation 2).output = Phases.Source.output := by
  exact ⟨(targetObservation 0).output_original,
    Reference.Seams.CutMaps.Source.Descending.observations_original.1,
    (targetObservation 2).output_original⟩

/-- The genuine original radial-zero meanings leave the retained whole target equal to its old negative arc.

The old exact-zero controller removes only the two original radial source
outputs. The actual arc head and the complete target whole stay unchanged;
no phase, curvature, winding or desired source total is supplied.
-/
private def connectionTargetWhole_arc (quarter : Quadrant) :
    NamedEquivalent (connectionTargetWhole quarter).name SideSources.arcHead.name := by
  rewrite [connectionTargetWhole_heads quarter]
  change NamedEquivalent (CoherentNamed.add (targetObservation 0).output
    (CoherentNamed.add (targetObservation 1).output
      (CoherentNamed.add (targetObservation 2).output (CoherentNamed.Coherence.exact 0)))).name _
  rewrite [connection_target_heads.1, connection_target_heads.2.1, connection_target_heads.2.2]
  let zero := CoherentNamed.Coherence.exact 0
  let tail := CoherentNamed.add Phases.Source.output zero
  let removeTail := (Add.coherentAdd_zero_right Phases.Source.output).trans Phases.Source.output_reading
  let middle := (Congruence.coherentAdd_respects SideSources.arcHead SideSources.arcHead tail zero
    (NamedEquivalent.refl _) removeTail).trans (Add.coherentAdd_zero_right SideSources.arcHead)
  exact (Congruence.coherentAdd_respects Phases.Source.output zero
    (CoherentNamed.add SideSources.arcHead tail) SideSources.arcHead
    Phases.Source.output_reading middle).trans (Add.coherentAdd_zero_left SideSources.arcHead)

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Phi

namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Phi

open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Metric
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box (PolynomialBoundary)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)

universe u

set_option genInjectivity false in
/-- A finite family of separately retained, delayed source rows.

Each original indexed producer is evaluated at most once, when its row is
first read. The retained spine and dependent family preserve the indices of
the actual source data.
-/
public structure DeferredRows {size : Nat} (family : Fin size → Type u) where
  /-- The separately delayed rows of the original family. -/
  rows : DependentVector (fun index => Thunk (family index))

constructive_injectivity DeferredRows

/-- Retain each indexed producer without evaluating an unrequested row. -/
@[expose] public def DeferredRows.ofFn {size : Nat} {family : Fin size → Type u}
    (entries : (index : Fin size) → family index) : DeferredRows family :=
  ⟨.ofFn fun index => Thunk.mk fun _ => entries index⟩

/-- Read the same retained row at its original index. -/
@[expose] public def DeferredRows.get {size : Nat} {family : Fin size → Type u}
    (bank : DeferredRows family) (index : Fin size) : family index :=
  (bank.rows.get index).get

/-- A selected delayed row has the original producer's value. -/
public theorem DeferredRows.ofFn_get {size : Nat} {family : Fin size → Type u}
    (entries : (index : Fin size) → family index) (index : Fin size) :
    (DeferredRows.ofFn entries).get index = entries index := by
  change ((DependentVector.ofFn fun index => Thunk.mk fun _ => entries index).get index).get = _
  rewrite [DependentVector.ofFn_get]
  rfl

/-- One exact preimage cache retains the same inverse, target region, composite map and genuine expression bank. -/
@[expose] public def PreimageRegion (inverse target : RationalMap) : Type :=
  (region : { value : RationalMap // value = inverse.compose target }) × RationalMap.Expressions region.val

set_option genInjectivity false in
/-- The inverse and separately delayed expression, chart-jet and preimage caches. -/
public structure AreaCaches (quarter : Quadrant) (row : Row quarter) where
  /-- The retained inverse sector map with its defining equation. -/
  inverse : { value : RationalMap // value = Sector.Triangle.fromSector quarter }
  /-- The delayed expression bank of the retained inverse map. -/
  inverseExpressions : Thunk (RationalMap.Expressions inverse.val)
  /-- The delayed third-derivative jet bank of the quadrant chart expressions. -/
  thirdDerivatives : Thunk (RationalMap.ThirdDerivatives row.expressions)
  /-- The delayed inverse preimage of the original triangle region. -/
  triangle : Thunk (PreimageRegion inverse.val (Curvature.triangleMaps.get quarter))
  /-- The delayed inverse preimage of the original cap region. -/
  cap : Thunk (PreimageRegion inverse.val (capMaps quarter))

/-- Adopt a complete area cache or retain each missing component without forcing the others.

Each delayed preimage uses the same retained inverse and its original target
map. The chart-third table uses the original row when it is requested.
-/
public def prepareAreaCaches (quarter : Quadrant) (row : Thunk (Row quarter))
    (cached : Option (AreaCaches quarter row.get)) : AreaCaches quarter row.get :=
  match cached with
  | some retained => retained
  | none =>
    let inverse := Sector.Triangle.fromSector quarter
    ⟨⟨inverse, rfl⟩,
      Thunk.mk fun _ => RationalMap.Expressions.ofMap inverse,
      Thunk.mk fun _ => RationalMap.ThirdDerivatives.ofExpressions row.get.expressions,
      Thunk.mk fun _ =>
        let triangle := inverse.compose (Curvature.triangleMaps.get quarter)
        ⟨⟨triangle, rfl⟩, RationalMap.Expressions.ofMap triangle⟩,
      Thunk.mk fun _ =>
        let cap := inverse.compose (capMaps quarter)
        ⟨⟨cap, rfl⟩, RationalMap.Expressions.ofMap cap⟩⟩

/-- Whole-area-cache adoption retains the original delayed components. -/
private theorem prepareAreaCaches_saved (quarter : Quadrant) (row : Thunk (Row quarter))
    (retained : AreaCaches quarter row.get) : prepareAreaCaches quarter row (some retained) = retained := by rfl

/-- The missing cache reads back the original inverse, expressions, chart thirds and region factories. -/
private theorem prepareAreaCaches_original (quarter : Quadrant) (row : Thunk (Row quarter)) :
    let inverse := Sector.Triangle.fromSector quarter
    let saved := prepareAreaCaches quarter row none
    saved.inverse.val = inverse ∧
      saved.inverseExpressions.get = RationalMap.Expressions.ofMap inverse ∧
      saved.thirdDerivatives.get = RationalMap.ThirdDerivatives.ofExpressions row.get.expressions ∧
      saved.triangle.get =
        (⟨⟨inverse.compose (Curvature.triangleMaps.get quarter), rfl⟩,
          RationalMap.Expressions.ofMap (inverse.compose (Curvature.triangleMaps.get quarter))⟩ :
            PreimageRegion inverse (Curvature.triangleMaps.get quarter)) ∧
      saved.cap.get =
        (⟨⟨inverse.compose (capMaps quarter), rfl⟩,
          RationalMap.Expressions.ofMap (inverse.compose (capMaps quarter))⟩ :
            PreimageRegion inverse (capMaps quarter)) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Retain each quadrant's inverse and independently delayed dependent caches. -/
@[expose] public def areaCaches : DeferredRows (fun quarter => AreaCaches quarter (caches.2.get quarter)) :=
  .ofFn fun quarter => prepareAreaCaches quarter (Thunk.mk fun _ => caches.2.get quarter) none

/-- Read the actual cached inverse-preimage of the same original triangle region. -/
@[expose] public def triangleRegion (quarter : Quadrant) :
    PreimageRegion (areaCaches.get quarter).inverse.val (Curvature.triangleMaps.get quarter) :=
  (areaCaches.get quarter).triangle.get

/-- Read the actual cached inverse-preimage of the same original cap region. -/
@[expose] public def capRegion (quarter : Quadrant) :
    PreimageRegion (areaCaches.get quarter).inverse.val (capMaps quarter) :=
  (areaCaches.get quarter).cap.get

/-- The retained preimage factory derives its actual forward domain and native triangle inclusion. -/
public theorem preimage_region_domain (quarter : Quadrant)
    (inverse : { value : RationalMap // value = Sector.Triangle.fromSector quarter })
    {target : RationalMap} (region : PreimageRegion inverse.val target) (point : Point Rational)
    (defined : target.Defined point) (inside : Sector.Contains quarter (target.eval point)) :
    region.1.val.Defined point ∧ Sector.Triangle.Contains quarter (region.1.val.eval point) := by
  have inverseDefined : inverse.val.Defined (target.eval point) := by
    rewrite [inverse.property]
    exact Sector.Triangle.fromSector_defined quarter _ inside
  have sourceDefined : region.1.val.Defined point := by
    rewrite [region.1.property]
    exact RationalMap.compose_defined _ _ point defined inverseDefined
  have value : region.1.val.eval point = (Sector.Triangle.fromSector quarter).eval (target.eval point) := by
    rewrite [region.1.property]
    exact (RationalMap.compose_eval _ _ point defined inverseDefined).trans
      (congrArg (fun map : RationalMap => map.eval (target.eval point)) inverse.property)
  exact ⟨sourceDefined, value.symm ▸ Sector.Triangle.fromSector_contains quarter _ inside⟩

/-- Original row and inverse-map equalities transport the genuine image and Jacobian preimage law. -/
public theorem area_preimage_geometry (quarter : Quadrant) (row : Row quarter)
    (inverse : { value : RationalMap // value = Sector.Triangle.fromSector quarter })
    (inverseExpressions : RationalMap.Expressions inverse.val) {target : RationalMap}
    (targetExpressions : RationalMap.Expressions target) (region : PreimageRegion inverse.val target)
    (point : Point Rational) (defined : target.Defined point) (inside : Sector.Contains quarter (target.eval point))
    {admitted : row.expressions.Admitted (region.1.val.eval point)}
    (data : RationalMap.Differential row.expressions _ admitted) :
    region.1.val.Defined point ∧ Sector.Triangle.Contains quarter (region.1.val.eval point) ∧
      target.eval point = data.image ∧
      Matrix.RationalFunctions.eval (Point.environment point) targetExpressions.jacobian =
        Matrix.mul data.jacobian (Matrix.RationalFunctions.eval (Point.environment point) region.2.jacobian) := by
  rcases row with ⟨map, original, expressions, pullback, density, _, frame, _⟩
  cases original
  rcases inverse with ⟨inverse, inverseOriginal⟩
  cases inverseOriginal
  exact Sector.Triangle.preimage_geometry quarter expressions inverseExpressions targetExpressions region.2
    region.1.property point defined inside data

/-- The actual local source curvature reads its density-Jacobian and the same old target area coefficient.

Only the chart differential is invertible. The cached preimage region
keeps its original forward domain even at a zero region Jacobian. Genuine
third jets and both retained curvature chains derive the coefficient law;
no area programme or output equivalence is a premise.
-/
private theorem area_region_reading (quarter : Quadrant) (row : Row quarter)
    (banks : SourceExpressions quarter row) (forms : SourceForms quarter row banks)
    (third : RationalMap.ThirdDerivatives row.expressions)
    (inverse : { value : RationalMap // value = Sector.Triangle.fromSector quarter })
    (inverseExpressions : RationalMap.Expressions inverse.val) {target : RationalMap}
    (targetExpressions : RationalMap.Expressions target) (region : PreimageRegion inverse.val target)
    (point : Point Rational) (defined : target.Defined point) (inside : Sector.Contains quarter (target.eval point)) :
    forms.1.gaussian.eval (Point.environment (region.1.val.eval point)) = 1 ∧
      forms.2.1.pulledCurvature region.1.val region.2 point =
        row.density.eval (Point.environment (region.1.val.eval point)) *
          region.2.determinant.eval (Point.environment point) ∧
      forms.2.1.pulledCurvature region.1.val region.2 point =
        scaled.pulledCurvature target targetExpressions point := by
  have domain := preimage_region_domain quarter inverse region point defined inside
  let data := RationalMap.Differential.ofPoint row.expressions _ (row_admitted quarter row _ domain.2)
  have geometry := area_preimage_geometry quarter row inverse inverseExpressions targetExpressions region
    point defined inside data
  let targetValues : Metric.Curvature.Values connectionExpressions data.image (metric_admitted data.image) :=
    (Curvature.values (target.eval point)).cast geometry.2.2.1
  have sourceDomain := row.pullback.source_admitted data (metric_admitted data.image)
  have compactDomain := compact_admitted quarter row (region.1.val.eval point) domain.2
  let originalPartials := Field.Expressions.ofMetric row.pullback.source
  let originalConnection := Connection.Expressions.ofPartials originalPartials
  let originalCurvature := Metric.Curvature.Expressions.ofConnection originalConnection
  let originalFactor := density_on quarter row
  let originalScaled := Connection.Scaled.ofCurvature originalCurvature originalFactor.factorization
  let originalValues := Metric.Curvature.Values.ofExpressions originalConnection
    (region.1.val.eval point) sourceDomain
  let compactValues := Metric.Curvature.Values.ofExpressions banks.2 (region.1.val.eval point) compactDomain
  let thirdValues := RationalMap.ThirdDerivatives.Values.ofPoint third data
  have identities := compact_identities quarter row
  have originalOne : originalValues.curvature.gaussian = 1 :=
    (Metric.Curvature.gaussian_pullback data row.pullback third thirdValues
      targetValues.differential originalValues.differential originalValues.curvature targetValues.curvature).trans
        (gaussian_one targetValues.curvature)
  have gaussianSame := Metric.Curvature.gaussian_eq_of_identities originalValues.curvature compactValues.curvature
    identities.1 identities.2.1 identities.2.2
  have coefficientSame := Connection.Scaled.curvature_eq_of_identities originalScaled forms.2.1
    originalValues.curvature compactValues.curvature identities.1 identities.2.1 identities.2.2
    (originalFactor.density_defined _ sourceDomain domain.2)
    ((compact_density_on quarter).density_defined _ compactDomain domain.2)
    (originalFactor.density_positive _ sourceDomain domain.2)
    ((compact_density_on quarter).density_positive _ compactDomain domain.2)
  have coefficientOriginal : originalScaled.curvatureCoefficient.eval
      (Point.environment (region.1.val.eval point)) =
        row.density.eval (Point.environment (region.1.val.eval point)) := by
    apply (originalScaled.curvature_eval originalValues.curvature).trans
    rewrite [originalOne]
    exact Fraction.Field.one_mul _
  have reading : forms.2.1.curvatureCoefficient.eval (Point.environment (region.1.val.eval point)) =
      row.density.eval (Point.environment (region.1.val.eval point)) :=
    coefficientSame.symm.trans coefficientOriginal
  have actual := Connection.Scaled.pulledCurvature_of_chart data row.pullback third thirdValues
    targetValues.differential originalValues.differential scaled originalScaled
    (density_defined _) (originalFactor.density_defined _ sourceDomain domain.2)
    (density_positive _) (originalFactor.density_positive _ sourceDomain domain.2)
    targetValues.curvature originalValues.curvature 1 (by decide)
    ((map_positive quarter row _ domain.2 data).trans_eq (Fraction.Field.one_mul _).symm)
    region.2 targetExpressions point rfl domain.1 defined geometry.2.2.1 geometry.2.2.2
  have pullbackSame : forms.2.1.pulledCurvature region.1.val region.2 point =
      originalScaled.pulledCurvature region.1.val region.2 point := by
    dsimp only [Connection.Scaled.pulledCurvature]
    exact congrArg (fun value : Rational => value * region.2.determinant.eval (Point.environment point))
      coefficientSame.symm
  refine ⟨(forms.1.gaussian_eval compactValues.curvature).trans (gaussianSame.symm.trans originalOne), ?_,
    pullbackSame.trans (actual.trans (Fraction.Field.one_mul _))⟩
  exact congrArg (fun value : Rational => value * region.2.determinant.eval (Point.environment point)) reading

/-- The same original triangle family and programme integrate source curvature on its genuine inverse-preimage region.

Every original sample, model and scale-sixty-four request is retained.
The actual local curvature and original chart/region jets transport only
the integrand; no new area programme or observation is constructed.
-/
private theorem triangle_source_curvature (quarter : Quadrant) :
    PolynomialBoundary.Family.Integrates (Curvature.triangleFamilies.get quarter)
      (fun point => (sourceForms.get quarter).2.1.pulledCurvature
        (triangleRegion quarter).1.val (triangleRegion quarter).2 ⟨point.re, point.im⟩)
      64 (Curvature.trianglePrograms.get quarter) := by
  have original := Curvature.triangle_curvature quarter
  refine ⟨original.nonnegative, original.scale_le, original.sample, ?_⟩
  intro stage point inside
  have defined : (Curvature.triangleMaps.get quarter).Defined (⟨point.re, point.im⟩ : Point Rational) := by
    rewrite [Curvature.triangle_original]
    exact Sector.Triangle.Radial.Map.defined quarter _
  have targetInside := (Sector.Triangle.Integral.contains (Curvature.triangle_original quarter)
    (⟨point.re, point.im⟩ : Point Rational) inside).1
  have reading := area_region_reading quarter (caches.2.get quarter) (sourceExpressions.get quarter)
    (sourceForms.get quarter) (areaCaches.get quarter).thirdDerivatives.get (areaCaches.get quarter).inverse
    (areaCaches.get quarter).inverseExpressions.get (Curvature.trianglePartials.get quarter) (triangleRegion quarter)
    (⟨point.re, point.im⟩ : Point Rational) defined targetInside
  rewrite [reading.2.2]
  exact original.residual stage point inside

/-- The same original cap family and shared programme retain their source-curvature preimage meaning and scale.

The old cap map, preparation, expression bank and complete model family
remain operands. Its source-preimage map is distinct from the native whole
triangle map; the genuine original area controller is unchanged.
-/
private theorem cap_source_curvature (quarter : Quadrant) : PolynomialBoundary.Family.Integrates Curvature.capFamily
    (fun point => (sourceForms.get quarter).2.1.pulledCurvature
      (capRegion quarter).1.val (capRegion quarter).2 ⟨point.re, point.im⟩) 64 Curvature.capProgram := by
  have original := Curvature.cap_curvature quarter
  refine ⟨original.nonnegative, original.scale_le, original.sample, ?_⟩
  intro stage point inside
  have defined : (capMaps quarter).Defined (⟨point.re, point.im⟩ : Point Rational) := by
    rewrite [cap_original]
    exact Sector.Cap.Map.defined (preparations.get quarter) _
  have targetInside := (Sector.Cap.Integral.contains (preparations.get quarter) (cap_original quarter)
    (⟨point.re, point.im⟩ : Point Rational) inside).1
  have reading := area_region_reading quarter (caches.2.get quarter) (sourceExpressions.get quarter)
    (sourceForms.get quarter) (areaCaches.get quarter).thirdDerivatives.get (areaCaches.get quarter).inverse
    (areaCaches.get quarter).inverseExpressions.get (capPartials.get quarter) (capRegion quarter)
    (⟨point.re, point.im⟩ : Point Rational) defined targetInside
  rewrite [reading.2.2]
  exact original.residual stage point inside

/-- The actual source-region collapse has zero area Jacobian while the original phi chart remains invertible.

The retained target contraction has zero determinant at scale zero. Its
true preimage image/Jacobian law gives the source determinant zero, while
the original regional chart admission keeps its independent positive
Jacobian. No curvature, area output or vector closure is inferred.
-/
private theorem triangle_region_collapsed (quarter : Quadrant) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    (triangleRegion quarter).2.determinant.eval (Point.environment (⟨0, time⟩ : Point Rational)) = 0 ∧
      0 < (caches.2.get quarter).expressions.determinant.eval
        (Point.environment ((triangleRegion quarter).1.val.eval ⟨0, time⟩)) := by
  let parameter : Point Rational := ⟨0, time⟩
  have defined : (Curvature.triangleMaps.get quarter).Defined parameter := by
    rewrite [Curvature.triangle_original]
    exact Sector.Triangle.Radial.Map.defined quarter _
  have targetInside := (Sector.Triangle.Integral.contains (Curvature.triangle_original quarter)
    parameter (⟨(by decide : (0 : Rational) ≤ 0), (by decide : (0 : Rational) ≤ 1), lower, upper⟩ :
      Box.unit.Contains (⟨0, time⟩ : Canonical))).1
  have domain := preimage_region_domain quarter (areaCaches.get quarter).inverse (triangleRegion quarter)
    parameter defined targetInside
  let data := RationalMap.Differential.ofPoint (caches.2.get quarter).expressions _
    (row_admitted quarter (caches.2.get quarter) _ domain.2)
  have geometry := area_preimage_geometry quarter (caches.2.get quarter) (areaCaches.get quarter).inverse
    (areaCaches.get quarter).inverseExpressions.get (Curvature.trianglePartials.get quarter) (triangleRegion quarter)
    parameter defined targetInside data
  have determinant := congrArg Matrix.determinant geometry.2.2.2
  rewrite [← (Curvature.trianglePartials.get quarter).determinant_eval parameter defined,
    Matrix.determinant_mul, ← data.factor_eq,
    ← (triangleRegion quarter).2.determinant_eval parameter domain.1] at determinant
  have zero : (Curvature.trianglePartials.get quarter).determinant.eval (Point.environment parameter) = 0 := by
    have read (map : RationalMap) (original : map = Sector.Triangle.Radial.Map.ofQuadrant quarter)
        (expressions : RationalMap.Expressions map) :
        expressions.determinant.eval (Point.environment parameter) = 0 := by
      cases original
      exact Sector.Triangle.Radial.Map.determinant_eval quarter expressions parameter
    exact read _ (Curvature.triangle_original quarter) (Curvature.trianglePartials.get quarter)
  rewrite [zero] at determinant
  have sourceZero := Fraction.mul_left_cancel_of_nonzero data.factor_ne_zero
    (determinant.symm.trans (Fraction.Field.mul_zero_direct data.factor).symm)
  exact ⟨sourceZero, (map_positive quarter (caches.2.get quarter) _ domain.2 data).trans_eq data.factor_original⟩

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Phi

namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Phi

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Plane
open Purelib.Geometry.Rational.Plane.Turn.Path.Filling
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.Polynomial
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Topology.Surface.Triangulation (Corner)
open Purelib.Polynomial.Dense.Rational.Bounds
open Purelib.Integration
open Purelib.Data.Gaussian
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)

/-- Select the actual scalar pivot of the retained edge in one fixed unit-slope chart. -/
@[expose] public def phasePivot (quarter : Quadrant) (edge : PolynomialEdge) : DensePolynomial Rational :=
  if quarter.val = 0 ∨ quarter.val = 2 then edge.realPart else DensePolynomial.scale 2 edge.realPart - edge.imagPart

/-- Select the actual transverse scalar in that same fixed complex coordinate. -/
@[expose] public def phaseTransverse (quarter : Quadrant) (edge : PolynomialEdge) : DensePolynomial Rational :=
  if quarter.val = 0 ∨ quarter.val = 2 then edge.imagPart else edge.realPart + DensePolynomial.scale 2 edge.imagPart

/-- Reading the pivot consumes exactly the retained original two coordinate polynomials. -/
public theorem phase_pivot_value (quarter : Quadrant) (edge : PolynomialEdge) (time : Rational) :
    (phasePivot quarter edge).eval time =
      if quarter.val = 0 ∨ quarter.val = 2 then edge.realPart.eval time
      else 2 * edge.realPart.eval time - edge.imagPart.eval time := by
  by_cases even : quarter.val = 0 ∨ quarter.val = 2
  · rewrite [phasePivot, ite_eq_left even, ite_eq_left even]
    rfl
  · rewrite [phasePivot, ite_eq_right even, ite_eq_right even, DensePolynomial.eval_sub, DensePolynomial.eval_scale]
    rfl

/-- The transverse reading retains the same original coordinate owners and fixed complex multiplier. -/
public theorem phase_transverse_value (quarter : Quadrant) (edge : PolynomialEdge) (time : Rational) :
    (phaseTransverse quarter edge).eval time =
      if quarter.val = 0 ∨ quarter.val = 2 then edge.imagPart.eval time
      else edge.realPart.eval time + 2 * edge.imagPart.eval time := by
  by_cases even : quarter.val = 0 ∨ quarter.val = 2
  · rewrite [phaseTransverse, ite_eq_left even, ite_eq_left even]
    rfl
  · rewrite [phaseTransverse, ite_eq_right even, ite_eq_right even, DensePolynomial.eval_add,
    DensePolynomial.eval_scale]
    rfl

/-- The same retained map row has the genuine unit-slope first-column cone. -/
public theorem phase_row_cone (quarter : Quadrant) (row : Row quarter) (point : Point Rational)
    (inside : Sector.Triangle.Contains quarter point) :
    let jacobian := Matrix2.RationalFunctions.eval (Point.environment point) row.expressions.jacobian
    let pivot := if quarter.val = 0 ∨ quarter.val = 2 then jacobian.a else 2 * jacobian.a - jacobian.c
    let transverse := if quarter.val = 0 ∨ quarter.val = 2 then jacobian.c else jacobian.a + 2 * jacobian.c
    1 ≤ pivot ∧ 0 ≤ transverse ∧ transverse ≤ pivot := by
  rcases row with ⟨map, original, expressions, pullback, density, _, frame, _⟩
  cases original
  exact Sector.Triangle.firstColumn_unit_cone quarter expressions point inside

/-- The saved original comparison interval contains only its actual unit parameters. -/
private theorem phase_time_bounds (quarter : Quadrant) (row : PhaseRow quarter) (side : Fin 3)
    (time : Rational) (inside : (row.scans.get side).interval.Contains time) : 0 ≤ time ∧ time ≤ 1 := by
  have original := phase_edge quarter row.columns.val row.edges side
  have first := (row.scans.get side).start_eq.trans
    ((congrArg PolynomialEdge.start original).trans (Grid.segment_unit _ _ _ _).1)
  have last := (row.scans.get side).stop_eq.trans
    ((congrArg PolynomialEdge.stop original).trans (Grid.segment_unit _ _ _ _).2)
  exact ⟨first ▸ inside.1, last ▸ inside.2⟩

/-- Genuine original quotient and triangle geometry bound the same cleared phase scalars on the whole saved interval. -/
public theorem phase_scalar_cone (quarter : Quadrant) (row : PhaseRow quarter) (side : Fin 3)
    (time : Rational) (inside : (row.scans.get side).interval.Contains time) :
    1 ≤ (phasePivot quarter (row.edges.val.get side)).eval time ∧
      0 ≤ (phaseTransverse quarter (row.edges.val.get side)).eval time ∧
        (phaseTransverse quarter (row.edges.val.get side)).eval time ≤
          (phasePivot quarter (row.edges.val.get side)).eval time := by
  let point := phasePoint quarter side time
  let environment := Point.environment point
  let expressions := (caches.2.get quarter).expressions
  let jacobian := Matrix2.RationalFunctions.eval environment expressions.jacobian
  let denominator := row.source.denominator.eval environment
  have bounds := phase_time_bounds quarter row side time inside
  have cone := phase_row_cone quarter (caches.2.get quarter) point
    (phase_segment_inside quarter side time bounds.1 bounds.2)
  have defined := column_source_defined quarter (caches.2.get quarter) row.source point
  have denominatorLower := column_source_denominator quarter (caches.2.get quarter) row.source point
  have squareLower : 1 ≤ denominator ^ 2 := (by decide : (1 : Rational) = 1 ^ 2).trans_le
    (Arithmetic.pow_le_pow_direct (by decide : (0 : Rational) ≤ 1) denominatorLower 2)
  have squareNonnegative : 0 ≤ denominator ^ 2 := Arithmetic.sq_nonneg_direct denominator
  have image := (congrArg (fun edge : PolynomialEdge => Turn.Path.value edge 1 time)
    (phase_edge quarter row.columns.val row.edges side)).trans
    (Grid.segment_value (row.columns.val.get 0) (row.columns.val.get 1)
      ((phaseVertices.get quarter).get side) ((phaseVertices.get quarter).get (Corner.nextPosition side)) time)
  have real := congrArg Pair.re image
  have imaginary := congrArg Pair.im image
  change _ = (row.columns.val.get 0).eval environment at real
  change _ = (row.columns.val.get 1).eval environment at imaginary
  have realSource := real.trans (congrArg (fun columns : VectorData (Sparse Rational 2) 2 =>
    (columns.get 0).eval environment) row.columns.property)
  have imaginarySource := imaginary.trans (congrArg (fun columns : VectorData (Sparse Rational 2) 2 =>
    (columns.get 1).eval environment) row.columns.property)
  have first : jacobian.a = ((expressions.first.get 0).get 0).eval environment := by
    dsimp only [jacobian]
    rewrite [expressions.jacobian_eq]
    rfl
  have last : jacobian.c = ((expressions.first.get 0).get 1).eval environment := by
    dsimp only [jacobian]
    rewrite [expressions.jacobian_eq]
    rfl
  have realReading : (row.edges.val.get side).realPart.eval time = denominator ^ 2 * jacobian.a :=
    realSource.trans ((row.source.squareCoordinates_zero environment defined).trans
      (congrArg (fun x => denominator ^ 2 * x) first.symm))
  have imaginaryReading : (row.edges.val.get side).imagPart.eval time = denominator ^ 2 * jacobian.c :=
    imaginarySource.trans ((row.source.squareCoordinates_one environment defined).trans
      (congrArg (fun x => denominator ^ 2 * x) last.symm))
  let pivot := if quarter.val = 0 ∨ quarter.val = 2 then jacobian.a else 2 * jacobian.a - jacobian.c
  let transverse := if quarter.val = 0 ∨ quarter.val = 2 then jacobian.c else jacobian.a + 2 * jacobian.c
  have pivotReading : (phasePivot quarter (row.edges.val.get side)).eval time = denominator ^ 2 * pivot := by
    rewrite [phase_pivot_value, realReading, imaginaryReading]
    dsimp only [pivot]
    by_cases even : quarter.val = 0 ∨ quarter.val = 2
    · rewrite [ite_eq_left even, ite_eq_left even]
      rfl
    · rewrite [ite_eq_right even, ite_eq_right even]
      ring1
  have transverseReading : (phaseTransverse quarter (row.edges.val.get side)).eval time =
      denominator ^ 2 * transverse := by
    rewrite [phase_transverse_value, realReading, imaginaryReading]
    dsimp only [transverse]
    by_cases even : quarter.val = 0 ∨ quarter.val = 2
    · rewrite [ite_eq_left even, ite_eq_left even]
      rfl
    · rewrite [ite_eq_right even, ite_eq_right even]
      ring1
  have paid := Arithmetic.mul_le_mul_direct squareLower cone.1 (by decide : (0 : Rational) ≤ 1)
    ((by decide : (0 : Rational) ≤ 1).trans squareLower)
  have initial : 1 ≤ denominator ^ 2 * pivot := (show (1 : Rational) = 1 * 1 by ring1).trans_le paid
  have middle := Arithmetic.mul_nonneg_direct squareNonnegative cone.2.1
  have terminal := Arithmetic.mul_le_mul_of_nonneg_left_direct cone.2.2 squareNonnegative
  exact ⟨initial.trans_eq pivotReading.symm, middle.trans_eq transverseReading.symm,
    transverseReading.trans_le (terminal.trans_eq pivotReading.symm)⟩

/-- The original phase interval and two actual scalar tables index the same six-cache quotient bounds. -/
public abbrev PhaseSlopeValues (quarter : Quadrant) (row : PhaseRow quarter) (side : Fin 3) :=
  Quotient.Values (phaseTransverse quarter (row.edges.val.get side)) (phasePivot quarter (row.edges.val.get side))
    (Dense.Derivative.derivative (phaseTransverse quarter (row.edges.val.get side)))
    (Dense.Derivative.derivative (phasePivot quarter (row.edges.val.get side))) (row.scans.get side).interval

/-- Reuse all four original Horner objects in even quadrants and construct only the missing scalar quotient bounds.

Odd quadrants have genuinely different fixed linear scalar views. Their
four Horner and two Taylor objects are computed once by the original
quotient factory. No curve, source programme or comparison is prepared.
-/
public def phaseSlopeValuesOfSource (quarter : Quadrant) (row : PhaseRow quarter)
    (sources : PhaseSources quarter row) (side : Fin 3) : PhaseSlopeValues quarter row side :=
  let edge := row.edges.val.get side
  let interval := (row.scans.get side).interval
  let numerator := phaseTransverse quarter edge
  let denominator := phasePivot quarter edge
  if even : quarter.val = 0 ∨ quarter.val = 2 then
    let actual := sources.get side
    let numeratorTaylor := Taylor.taylorRemainderBound numerator interval
    let denominatorTaylor := Taylor.taylorRemainderBound denominator interval
    have numeratorOriginal : numerator = edge.imagPart := by
      dsimp only [numerator, phaseTransverse]
      exact ite_eq_left even
    have denominatorOriginal : denominator = edge.realPart := by
      dsimp only [denominator, phasePivot]
      exact ite_eq_left even
    have numeratorDerivative : actual.partials.get 1 = Dense.Derivative.derivative numerator :=
      (congrArg (fun entries => entries.get 1) actual.partials_eq).trans
        (congrArg Dense.Derivative.derivative numeratorOriginal.symm)
    have denominatorDerivative : actual.partials.get 0 = Dense.Derivative.derivative denominator :=
      (congrArg (fun entries => entries.get 0) actual.partials_eq).trans
        (congrArg Dense.Derivative.derivative denominatorOriginal.symm)
    Quotient.Values.ofBounds
      (numerator := numerator) (denominator := denominator)
      (numeratorDerivative := Dense.Derivative.derivative numerator)
      (denominatorDerivative := Dense.Derivative.derivative denominator)
      actual.bounds.imaginary actual.bounds.real
      actual.bounds.imaginaryDerivative actual.bounds.realDerivative
      (actual.bounds.imaginary_eq.trans (congrArg (fun table => Lipschitz.denseHornerSqBounds table interval)
        numeratorOriginal.symm))
      (actual.bounds.real_eq.trans (congrArg (fun table => Lipschitz.denseHornerSqBounds table interval)
        denominatorOriginal.symm))
      (actual.bounds.imaginaryDerivative_eq.trans
        (congrArg (fun table => Lipschitz.denseHornerSqBounds table interval)
          numeratorDerivative))
      (actual.bounds.realDerivative_eq.trans (congrArg (fun table => Lipschitz.denseHornerSqBounds table interval)
        denominatorDerivative)) numeratorTaylor denominatorTaylor rfl rfl
  else
    Quotient.Values.ofPolynomials numerator denominator (Dense.Derivative.derivative numerator)
      (Dense.Derivative.derivative denominator) interval

/-- Retain the same original phase row and source row before producing each missing side's scalar bounds. -/
@[expose] public def phaseSlopeValues : DependentVector (fun quarter => DependentVector (fun side =>
    PhaseSlopeValues quarter (phaseRows.get quarter) side)) :=
  .ofFn fun quarter =>
    let row := phaseRows.get quarter
    let sources := phaseSources.get quarter
    DependentVector.ofFn fun side => phaseSlopeValuesOfSource quarter row sources side

/-- The same two retained scalar tables define the actual slope coordinate. -/
@[expose] public def quotientSlope (numerator denominator : DensePolynomial Rational) (time : Rational) : Rational :=
  numerator.eval time / denominator.eval time

/-- The original formal scalar derivatives give the genuine slope variation. -/
public def quotientTangent (numerator denominator : DensePolynomial Rational) (time : Rational) : Rational :=
  ((Dense.Derivative.derivative numerator).eval time * denominator.eval time -
    numerator.eval time * (Dense.Derivative.derivative denominator).eval time) / denominator.eval time ^ 2

section QuotientBounds

variable {numerator denominator : DensePolynomial Rational} {interval : Interval.Bounds}
variable (values : Quotient.Values numerator denominator (Dense.Derivative.derivative numerator)
  (Dense.Derivative.derivative denominator) interval)

/-- The actual retained four Horner objects supply the same slope-tangent budget. -/
@[expose] public def slopeTangentBound : Rational :=
  Quotient.tangentBound values.numeratorBounds values.denominatorBounds values.numeratorDerivativeBounds
    values.denominatorDerivativeBounds 1

/-- The original numerator and denominator Horner objects supply the secant budget. -/
@[expose] public def slopeDifferenceBound : Rational :=
  Quotient.differenceBound values.numeratorBounds values.denominatorBounds 1

/-- Both saved scalar Taylor bounds supply the same quotient-remainder budget. -/
@[expose] public def slopeRemainderBound : Rational :=
  Quotient.remainderBound values.numeratorBounds values.denominatorBounds values.numeratorDerivativeBounds
    values.denominatorDerivativeBounds values.numeratorTaylor values.denominatorTaylor 1

variable (cone : ∀ time, interval.Contains time →
  1 ≤ denominator.eval time ∧ 0 ≤ numerator.eval time ∧ numerator.eval time ≤ denominator.eval time)

include cone

/-- The positive original scalar pivot gives a unit squared denominator floor. -/
private theorem slope_denominator_lower (time : Rational) (inside : interval.Contains time) :
    1 ≤ denominator.eval time ^ 2 :=
  (by decide : (1 : Rational) = 1 ^ 2).trans_le
    (Arithmetic.pow_le_pow_direct (by decide : (0 : Rational) ≤ 1) (cone time inside).1 2)

/-- The two genuine closed cone walls place the actual quotient in the unit interval. -/
public theorem slope_inside (time : Rational) (inside : interval.Contains time) :
    0 ≤ quotientSlope numerator denominator time ∧ quotientSlope numerator denominator time ≤ 1 := by
  have actual := cone time inside
  have positive : 0 < denominator.eval time := (by decide : (0 : Rational) < 1).trans_le actual.1
  constructor
  · exact Field.div_nonneg_direct actual.2.1 positive.le
  · apply (Field.div_le_iff_pos positive).mpr
    exact actual.2.2.trans_eq (Fraction.Field.one_mul _).symm

/-- The saved original scalar derivative caches bound the actual quotient variation. -/
public theorem slope_tangent_le (time : Rational) (inside : interval.Contains time) :
    quotientTangent numerator denominator time ^ 2 ≤ slopeTangentBound values :=
  Quotient.tangent_sq_le numerator denominator _ _ interval rfl rfl
    values.numeratorBounds values.denominatorBounds values.numeratorDerivativeBounds values.denominatorDerivativeBounds
    values.numeratorBounds_original values.denominatorBounds_original values.numeratorDerivativeBounds_original
    values.denominatorDerivativeBounds_original 1 (by decide) (slope_denominator_lower cone) inside

/-- The same retained Horner pair pays the actual quotient secant. -/
public theorem slope_difference_le {x y : Rational} (xInside : interval.Contains x) (yInside : interval.Contains y) :
    (quotientSlope numerator denominator x - quotientSlope numerator denominator y) ^ 2 ≤
      slopeDifferenceBound values * (x - y) ^ 2 :=
  Quotient.difference_sq_le numerator denominator interval values.numeratorBounds values.denominatorBounds
    values.numeratorBounds_original values.denominatorBounds_original 1 (by decide)
    (slope_denominator_lower cone) xInside yInside

/-- The original six caches pay the actual quotient-rule second-order remainder. -/
public theorem slope_remainder_le {x y : Rational} (xInside : interval.Contains x) (yInside : interval.Contains y) :
    (quotientSlope numerator denominator x - quotientSlope numerator denominator y -
      quotientTangent numerator denominator y * (x - y)) ^ 2 ≤ slopeRemainderBound values * (x - y) ^ 4 :=
  Quotient.remainder_sq_le numerator denominator _ _ interval rfl rfl
    values.numeratorBounds values.denominatorBounds values.numeratorDerivativeBounds values.denominatorDerivativeBounds
    values.numeratorBounds_original values.denominatorBounds_original values.numeratorDerivativeBounds_original
    values.denominatorDerivativeBounds_original values.numeratorTaylor values.denominatorTaylor
    values.numeratorTaylor_original values.denominatorTaylor_original 1 (by decide)
    (slope_denominator_lower cone) xInside yInside

end QuotientBounds

/-- The same true polynomial jets pull back the turning form through the fixed scalar slope chart. -/
public theorem phase_turning_slope (quarter : Quadrant) (edge : PolynomialEdge)
    (partials : VectorData (DensePolynomial Rational) 2) (original : partials = edge.derivatives)
    (time : Rational) (pivotNonzero : (phasePivot quarter edge).eval time ≠ 0) :
    Turn.Path.turning edge partials 1 time =
      quotientTangent (phaseTransverse quarter edge) (phasePivot quarter edge) time /
        (1 + quotientSlope (phaseTransverse quarter edge) (phasePivot quarter edge) time ^ 2) := by
  let factor : Pair Rational 1 := if quarter.val = 0 ∨ quarter.val = 2 then ⟨1, 0⟩ else ⟨2, 1⟩
  let position : Pair Rational 1 := ⟨(phasePivot quarter edge).eval time, (phaseTransverse quarter edge).eval time⟩
  let tangent : Pair Rational 1 := ⟨(Dense.Derivative.derivative (phasePivot quarter edge)).eval time,
    (Dense.Derivative.derivative (phaseTransverse quarter edge)).eval time⟩
  have positionReading : position = factor * Turn.Path.value edge 1 time := by
    apply Pair.ext
    all_goals
      dsimp only [position, factor]
      simp only [-eq_self, -iff_self, phase_pivot_value, phase_transverse_value]
      by_cases even : quarter.val = 0 ∨ quarter.val = 2
      · simp only [-eq_self, -iff_self, ite_eq_left even]
        simp only [-eq_self, -iff_self, Pair.mul_re, Pair.mul_im]
        dsimp only [Turn.Path.value]
        ring1
      · simp only [-eq_self, -iff_self, ite_eq_right even]
        simp only [-eq_self, -iff_self, Pair.mul_re, Pair.mul_im]
        dsimp only [Turn.Path.value]
        ring1
  have tangentReading : tangent = factor * PolynomialEdge.tangent partials 1 time := by
    rewrite [PolynomialEdge.tangent_readback edge partials original]
    apply Pair.ext
    all_goals
      dsimp only [tangent, factor]
      by_cases even : quarter.val = 0 ∨ quarter.val = 2
      · simp only [phasePivot, phaseTransverse, ite_eq_left even]
        simp only [-eq_self, -iff_self, Pair.mul_re, Pair.mul_im]
        ring1
      · simp only [phasePivot, phaseTransverse, ite_eq_right even,
          Dense.Derivative.eval_derivative_sub, Dense.Derivative.eval_derivative_add,
          Dense.Derivative.eval_derivative_scale]
        simp only [-eq_self, -iff_self, Pair.mul_re, Pair.mul_im]
        ring1
  have factorNonzero : factor ≠ 0 := by
    dsimp only [factor]
    by_cases even : quarter.val = 0 ∨ quarter.val = 2
    · rewrite [ite_eq_left even]
      exact (by decide : (⟨1, 0⟩ : Pair Rational 1) ≠ 0)
    · rewrite [ite_eq_right even]
      exact (by decide : (⟨2, 1⟩ : Pair Rational 1) ≠ 0)
  have originalNonzero : Turn.Path.value edge 1 time ≠ 0 := by
    intro zero
    have impossible := congrArg Pair.re positionReading
    rewrite [zero, Pair.mul_re, Pair.zero_re, Pair.zero_im] at impossible
    exact pivotNonzero (impossible.trans (by ring1))
  have preserved := Turn.Differential.multiply (by decide : (0 : Rational) < 1) factor
    (Turn.Path.value edge 1 time) (PolynomialEdge.tangent partials 1 time) factorNonzero originalNonzero
  have ratio := Turn.Differential.coordinate_ratio (by decide : (0 : Rational) < 1) position tangent pivotNonzero
  change Turn.Differential.eta _ _ = _
  calc
    _ = Turn.Differential.eta position tangent := by
      rewrite [positionReading, tangentReading]
      exact preserved.symm
    _ = _ := ratio.trans (by
      dsimp only [position, tangent, quotientSlope, quotientTangent]
      rewrite [Fraction.Field.one_mul]
      apply congrArg (fun scalar : Rational => scalar / _)
      apply congrArg (fun scalar : Rational => scalar / _)
      ring1)

/-- The same saved slant in quadrant zero has its true native affine point and velocity. -/
private theorem phase_kernel_jets (time : Rational) :
    phasePoint 0 1 time = Sector.Triangle.parameterize 0 (1 - time) time ∧
      phaseVelocity 0 1 = Quadrant.rotate 0 (⟨-1, 1⟩ : Point Rational) := by
  have vertices := phase_vertices (0 : Quadrant)
  constructor
  · dsimp only [phasePoint]
    change (⟨(Affine.line ((phaseVertices.get 0).get 1)
        ((phaseVertices.get 0).get 2 - (phaseVertices.get 0).get 1) time).re,
      (Affine.line ((phaseVertices.get 0).get 1)
        ((phaseVertices.get 0).get 2 - (phaseVertices.get 0).get 1) time).im⟩ : Point Rational) = _
    rewrite [vertices.2.1, vertices.2.2, Sector.Triangle.reference_line]
    exact congrArg₂ (Sector.Triangle.parameterize 0) (by ring1) (by ring1)
  · dsimp only [phaseVelocity]
    change (⟨((phaseVertices.get 0).get 2).re - ((phaseVertices.get 0).get 1).re,
      ((phaseVertices.get 0).get 2).im - ((phaseVertices.get 0).get 1).im⟩ : Point Rational) = _
    rewrite [vertices.2.1, vertices.2.2]
    exact (by decide : (⟨(Sector.Triangle.parameterPair 0 0 1).re -
      (Sector.Triangle.parameterPair 0 1 0).re, (Sector.Triangle.parameterPair 0 0 1).im -
      (Sector.Triangle.parameterPair 0 1 0).im⟩ : Point Rational) = Quadrant.rotate 0 ⟨-1, 1⟩)

/-- The same retained map row reads the genuine unit-circle primitive coefficient on its original slant. -/
private theorem phase_row_kernel (row : Row 0) (time : Rational) (lower : 0 ≤ time) :
    let expressions := row.expressions
    let point := Sector.Triangle.parameterize 0 (1 - time) time
    let direction := Quadrant.rotate 0 (⟨-1, 1⟩ : Point Rational)
    let jacobian := Matrix2.RationalFunctions.eval (Point.environment point) expressions.jacobian
    let variation := Matrix2.add
      (Matrix2.scalarScale direction.x (Matrix2.RationalFunctions.eval (Point.environment point)
        (expressions.jacobianDerivatives.get 0)))
      (Matrix2.scalarScale direction.y (Matrix2.RationalFunctions.eval (Point.environment point)
        (expressions.jacobianDerivatives.get 1)))
    Turn.Differential.eta (⟨jacobian.a, jacobian.c⟩ : Pair Rational 1) ⟨variation.a, variation.c⟩ =
      1 / (1 + time ^ 2) := by
  rcases row with ⟨map, original, expressions, pullback, density, _, frame, _⟩
  cases original
  have actual := Sector.Triangle.firstColumn_coefficient 0 expressions (1 - time) time ⟨-1, 1⟩ lower
  dsimp only at actual
  rewrite [ite_eq_left (by decide : (0 : Quadrant).val = 0 ∨ (0 : Quadrant).val = 2)] at actual
  exact actual.trans (congrArg (fun scalar : Rational => 1 / scalar) (by ring1))

/-- The original saved phase slant programme supplies the genuine common primitive kernel. -/
public theorem phase_kernel_admitted : (phaseProgram 0 1).Admits
    (fun time => (⟨1 / (1 + time ^ 2), 0⟩ : Canonical)) := by
  apply (phaseProgram_admitted 0 1).congr
  intro time lower _upper
  apply Canonical.ext
  · have actual := phase_coefficient_jacobian 0 1 time
    rewrite [(phase_kernel_jets time).1, (phase_kernel_jets time).2] at actual
    exact actual.trans (phase_row_kernel (caches.2.get 0) time lower)
  · rfl

/-- Read the genuine slope coordinate of one original retained phase edge. -/
@[expose]
public def phaseSlope (quarter : Quadrant) (row : PhaseRow quarter) (side : Fin 3) (time : Rational) : Rational :=
  quotientSlope (phaseTransverse quarter (row.edges.val.get side))
    (phasePivot quarter (row.edges.val.get side)) time

/-- Read its actual formal quotient-rule tangent without rebuilding the original derivative bank. -/
@[expose] public def phaseSlopeTangent (quarter : Quadrant) (row : PhaseRow quarter) (side : Fin 3)
    (time : Rational) : Rational :=
  quotientTangent (phaseTransverse quarter (row.edges.val.get side))
    (phasePivot quarter (row.edges.val.get side)) time

/-- Both endpoints of the original saved comparison interval are the original unit endpoints. -/
public theorem phase_interval (quarter : Quadrant) (row : PhaseRow quarter) (side : Fin 3)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (row.scans.get side).interval.Contains time := by
  have original := phase_edge quarter row.columns.val row.edges side
  have first := (row.scans.get side).start_eq.trans
    ((congrArg PolynomialEdge.start original).trans (Grid.segment_unit _ _ _ _).1)
  have last := (row.scans.get side).stop_eq.trans
    ((congrArg PolynomialEdge.stop original).trans (Grid.segment_unit _ _ _ _).2)
  exact ⟨first.symm ▸ lower, last.symm ▸ upper⟩

/-- The same cleared polynomial edges retain the actual common endpoint value at adjacent original vertices. -/
private theorem phase_edge_join (quarter : Quadrant) (row : PhaseRow quarter) (first last : Fin 3)
    (following : Corner.nextPosition first = last) :
    Turn.Path.value (row.edges.val.get first) 1 1 = Turn.Path.value (row.edges.val.get last) 1 0 := by
  have before := (congrArg (fun edge : PolynomialEdge => Turn.Path.value edge 1 1)
    (phase_edge quarter row.columns.val row.edges first)).trans (Grid.segment_endpoints _ _ _ _).2
  have after := (congrArg (fun edge : PolynomialEdge => Turn.Path.value edge 1 0)
    (phase_edge quarter row.columns.val row.edges last)).trans (Grid.segment_endpoints _ _ _ _).1
  rewrite [following] at before
  exact before.trans after.symm

/-- The fixed scalar coordinate preserves those exact original endpoint values. -/
private theorem phase_slope_join (quarter : Quadrant) (row : PhaseRow quarter) (first last : Fin 3)
    (following : Corner.nextPosition first = last) :
    phaseSlope quarter row first 1 = phaseSlope quarter row last 0 := by
  have joined := phase_edge_join quarter row first last following
  have pivot := congrArg (fun value : Pair Rational 1 =>
    if quarter.val = 0 ∨ quarter.val = 2 then value.re else 2 * value.re - value.im) joined
  have transverse := congrArg (fun value : Pair Rational 1 =>
    if quarter.val = 0 ∨ quarter.val = 2 then value.im else value.re + 2 * value.im) joined
  change quotientSlope _ _ 1 = quotientSlope _ _ 0
  dsimp only [quotientSlope]
  rewrite [phase_pivot_value, phase_pivot_value, phase_transverse_value, phase_transverse_value]
  exact congrArg₂ (fun numerator denominator : Rational => numerator / denominator) transverse pivot

/-- The original three phase edges form one genuine closed chain in the same scalar primitive chart. -/
private theorem phase_slope_chain (quarter : Quadrant) (row : PhaseRow quarter) :
    Partition.Interval.Chain (phaseSlope quarter row 0 0) (phaseSlope quarter row 0 0)
      (([0, 1, 2] : List (Fin 3)).map (fun side =>
        (⟨phaseSlope quarter row side 0, phaseSlope quarter row side 1⟩ : Partition.Interval))) := by
  have first := phase_slope_join quarter row 0 1 rfl
  have second := phase_slope_join quarter row 1 2 rfl
  have third := phase_slope_join quarter row 2 0 rfl
  change Partition.Interval.Chain _ _ [⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩]
  rewrite [← first, ← second, third]
  exact .cons (.cons (.cons (.nil _)))

/-- The original edge source admits the genuine slope pullback of the same common kernel. -/
public theorem source_slope_admitted (quarter : Quadrant) (row : PhaseRow quarter)
    (sources : PhaseSources quarter row) (side : Fin 3) :
    (sourceProgram quarter row sources side).Admits (fun time =>
      (⟨1 / (1 + phaseSlope quarter row side time ^ 2), 0⟩ : Canonical) *
        ⟨phaseSlopeTangent quarter row side time, 0⟩) := by
  apply (phase_unit_admitted (sources.get side)).congr
  intro time lower upper
  have cone := phase_scalar_cone quarter row side time (phase_interval quarter row side time lower upper)
  have nonzero : (phasePivot quarter (row.edges.val.get side)).eval time ≠ 0 :=
    ((by decide : (0 : Rational) < 1).trans_le cone.1).ne'
  have actual := phase_turning_slope quarter (row.edges.val.get side)
    (sources.get side).partials (sources.get side).partials_eq time nonzero
  apply Canonical.ext
  · change Turn.Path.turning _ _ 1 time = _
    rewrite [actual]
    change _ = 1 / (1 + phaseSlope quarter row side time ^ 2) * phaseSlopeTangent quarter row side time - 0 * 0
    dsimp only [phaseSlope, phaseSlopeTangent]
    rewrite [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
    ring1
  · change (0 : Rational) = 1 / (1 + phaseSlope quarter row side time ^ 2) * 0 +
      0 * phaseSlopeTangent quarter row side time
    ring1

/-- The same retained three programmes have coherent zero output by their genuine closed primitive telescope.

The common source is the original quadrant-zero slant programme. Original
Horner and Taylor bounds pay every parameter secant and remainder, while
exact original shared endpoints close the chain. The supplied whole fold
retains the actual three saved observations and its productive head.
-/
private def phase_output_zero (quarter : Quadrant)
    (fold : Sum.ObservedFold (fun side : Fin 3 => (phaseObservation quarter side).output)
      (fun side => (phaseObservation quarter side).geometric) [0, 1, 2]) :
    Equivalence.NamedEquivalent fold.value.name (CoherentNamed.Coherence.exact 0).name := by
  let row := phaseRows.get quarter
  let values := phaseSlopeValues.get quarter
  let tangentBudget (side : Fin 3) := slopeTangentBound (values.get side)
  let differenceBudget (side : Fin 3) := slopeDifferenceBound (values.get side)
  let remainderBudget (side : Fin 3) := slopeRemainderBound (values.get side)
  have admitted (side : Fin 3) := source_slope_admitted quarter row (phaseSources.get quarter) side
  have inside (side : Fin 3) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
      0 ≤ phaseSlope quarter row side time ∧ phaseSlope quarter row side time ≤ 1 :=
    slope_inside (phase_scalar_cone quarter row side) time (phase_interval quarter row side time lower upper)
  have tangentBounded (side : Fin 3) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
      phaseSlopeTangent quarter row side time ^ 2 ≤ tangentBudget side :=
    slope_tangent_le (values.get side) (phase_scalar_cone quarter row side) time
      (phase_interval quarter row side time lower upper)
  have displacement (side : Fin 3) (x y : Rational) (xLower : 0 ≤ x) (xUpper : x ≤ 1)
      (yLower : 0 ≤ y) (yUpper : y ≤ 1) :
      (phaseSlope quarter row side x - phaseSlope quarter row side y) ^ 2 ≤ differenceBudget side * (x - y) ^ 2 :=
    slope_difference_le (values.get side) (phase_scalar_cone quarter row side)
      (phase_interval quarter row side x xLower xUpper) (phase_interval quarter row side y yLower yUpper)
  have remainder (side : Fin 3) (x y : Rational) (xLower : 0 ≤ x) (xUpper : x ≤ 1)
      (yLower : 0 ≤ y) (yUpper : y ≤ 1) :
      (phaseSlope quarter row side x - phaseSlope quarter row side y -
        phaseSlopeTangent quarter row side y * (x - y)) ^ 2 ≤ remainderBudget side * (x - y) ^ 4 :=
    slope_remainder_le (values.get side) (phase_scalar_cone quarter row side)
      (phase_interval quarter row side x xLower xUpper) (phase_interval quarter row side y yLower yUpper)
  have tangentNonnegative (side : Fin 3) : 0 ≤ tangentBudget side :=
    (Arithmetic.sq_nonneg_direct (phaseSlopeTangent quarter row side 0)).trans
      (tangentBounded side 0 (by decide) (by decide))
  have remainderNonnegative (side : Fin 3) : 0 ≤ remainderBudget side := by
    have actual := remainder side 1 0 (by decide) (by decide) (by decide) (by decide)
    have width : (1 - 0 : Rational) ^ 4 = 1 := by decide
    rewrite [width, Fraction.Field.mul_one_direct] at actual
    exact (Arithmetic.sq_nonneg_direct _).trans actual
  exact RefinementProgram.Admits.closed_chain_reparameterization_output_zero_ofObservedFold
    phase_kernel_admitted (phaseProgram quarter) [0, 1, 2] (phaseSlope quarter row)
    (phaseSlopeTangent quarter row) (phase_slope_chain quarter row)
    tangentBudget differenceBudget remainderBudget admitted inside tangentNonnegative remainderNonnegative
    tangentBounded displacement remainder (phaseObservation quarter) fold

/-- The actual retained whole phase output has coherent zero by the genuine closed primitive telescope. -/
public def phaseWhole_zero (quarter : Quadrant) :
    Equivalence.NamedEquivalent (phaseWhole quarter).name (CoherentNamed.Coherence.exact 0).name := by
  have actual := phase_output_zero quarter (phaseFold quarter)
  rewrite [phaseFold_head quarter] at actual
  exact actual

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Phi

namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Phi

open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Arithmetic
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum
open Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature.Signed

/-- The genuine phase telescope removes the same retained correction from the native connection whole.

The original local source assignments give addition of their three actual
whole outputs. The independently paid primitive telescope proves zero for
that very phase whole, and the old radial-zero meanings retain the target's
original negative arc. No curvature total or period equality is supplied.
-/
private def connectionMeaning (quarter : Quadrant) :
    NamedEquivalent (connectionWhole quarter).name SideSources.arcHead.name :=
  (connection_whole_compared quarter).trans
    ((Congruence.coherentAdd_respects (connectionTargetWhole quarter) (connectionTargetWhole quarter)
      (phaseWhole quarter) (CoherentNamed.Coherence.exact 0)
      (NamedEquivalent.refl _) (phaseWhole_zero quarter)).trans
        ((Add.coherentAdd_zero_right (connectionTargetWhole quarter)).trans (connectionTargetWhole_arc quarter)))

/-- Retain each exact native connection-to-old-arc comparison once on its original quadrant and whole output. -/
public def connectionMeanings : DependentVector (fun quarter : Quadrant =>
    NamedEquivalent (connectionWhole quarter).name SideSources.arcHead.name) :=
  .ofFn connectionMeaning

/-- Read the same cached whole native-connection meaning without recomputing a source or phase comparison. -/
@[expose] public def connectionWhole_arc (quarter : Quadrant) :
    NamedEquivalent (connectionWhole quarter).name SideSources.arcHead.name := connectionMeanings.get quarter

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Phi

namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Phi

open Purelib.Data
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn_apply)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box (PolynomialBoundary)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Approximation.Gaussian.Arithmetic
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum
open Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature
open Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature.Signed
open Purelib.Examples.Geometry.Sphere.Reference.Seams.RadialStrips.Chords.Pairs

/-- The original inverse and region factory equations transport the same bounded target dissection choice. -/
public theorem area_preimage_eq (quarter : Quadrant)
    (inverse : { value : RationalMap // value = Sector.Triangle.fromSector quarter })
    (triangle : PreimageRegion inverse.val (Curvature.triangleMaps.get quarter))
    (cap : PreimageRegion inverse.val (capMaps quarter))
    (point : Point Rational) (inside : Sector.Triangle.Contains quarter point)
    (parameters : Sector.Dissection.Parameters boundaries quarter ((Sector.Triangle.toSector quarter).eval point)) :
    Box.unit.Contains ⟨parameters.point.x, parameters.point.y⟩ ∧
      parameters.mapPoint triangle.1.val cap.1.val = point := by
  rcases inverse with ⟨inverse, original⟩
  cases original
  exact Sector.Dissection.Parameters.preimage_eq quarter boundaries (preparations.get quarter)
    (Curvature.triangle_original quarter) (cap_original quarter)
    triangle.1.property cap.1.property point inside parameters

/-- The retained triangle/cap preimages cover every native point with its genuine original parameter and branch.

The original executable dissection chooses the target branch. Its same
bounded parameter reads the native point through the stored inverse-chart
region, without identifying the internal chord with the native boundary.
-/
private theorem area_coverage (quarter : Quadrant) (point : Point Rational)
    (inside : Sector.Triangle.Contains quarter point) :
    let parameters := Sector.Dissection.Parameters.ofPoint boundaries quarter
      ((Sector.Triangle.toSector quarter).eval point) (Sector.Triangle.toSector_contains quarter point inside)
    Box.unit.Contains ⟨parameters.point.x, parameters.point.y⟩ ∧
      parameters.mapPoint (triangleRegion quarter).1.val (capRegion quarter).1.val = point :=
  area_preimage_eq quarter (areaCaches.get quarter).inverse (triangleRegion quarter) (capRegion quarter)
    point inside (Sector.Dissection.Parameters.ofPoint boundaries quarter
      ((Sector.Triangle.toSector quarter).eval point) (Sector.Triangle.toSector_contains quarter point inside))

/-- Negation preserves the actual ordered scalar curvature-density product. -/
public theorem negative_product (density jacobian : Rational) : -(density * jacobian) = -density * jacobian := by
  ring1

/-- The old signed triangle programme integrates negative native curvature on its same inverse-preimage region.

Its entire original family, samples, residual scale and programme remain
unchanged. Only the physical integrand is transported by the proved
chart-curvature law with the retained chart and region jet caches.
-/
public theorem triangle_signed_source_curvature (quarter : Quadrant) :
    PolynomialBoundary.Family.Integrates (Signed.triangleFamilies.get quarter)
      (fun point => -(sourceForms.get quarter).2.1.pulledCurvature
        (triangleRegion quarter).1.val (triangleRegion quarter).2 ⟨point.re, point.im⟩)
      64 (Signed.trianglePrograms.get quarter) := by
  have original := Signed.triangle_integrates quarter
  refine ⟨original.nonnegative, original.scale_le, original.sample, ?_⟩
  intro stage point inside
  have defined : (Curvature.triangleMaps.get quarter).Defined (⟨point.re, point.im⟩ : Point Rational) := by
    rewrite [Curvature.triangle_original]
    exact Sector.Triangle.Radial.Map.defined quarter _
  have targetInside := (Sector.Triangle.Integral.contains (Curvature.triangle_original quarter)
    (⟨point.re, point.im⟩ : Point Rational) inside).1
  have reading := area_region_reading quarter (caches.2.get quarter) (sourceExpressions.get quarter)
    (sourceForms.get quarter) (areaCaches.get quarter).thirdDerivatives.get (areaCaches.get quarter).inverse
    (areaCaches.get quarter).inverseExpressions.get (Curvature.trianglePartials.get quarter) (triangleRegion quarter)
    (⟨point.re, point.im⟩ : Point Rational) defined targetInside
  rewrite [reading.2.2]
  change (-(_ * _) - _) ^ 2 ≤ _
  rewrite [negative_product]
  exact original.residual stage point inside

/-- The same old signed cap programme keeps its native negative-curvature meaning and original finite allowance. -/
public theorem cap_signed_source_curvature (quarter : Quadrant) :
    PolynomialBoundary.Family.Integrates Signed.capFamily
      (fun point => -(sourceForms.get quarter).2.1.pulledCurvature
        (capRegion quarter).1.val (capRegion quarter).2 ⟨point.re, point.im⟩)
      64 Signed.capProgram := by
  have original := Signed.cap_integrates quarter
  refine ⟨original.nonnegative, original.scale_le, original.sample, ?_⟩
  intro stage point inside
  have defined : (capMaps quarter).Defined (⟨point.re, point.im⟩ : Point Rational) := by
    rewrite [cap_original]
    exact Sector.Cap.Map.defined (preparations.get quarter) _
  have targetInside := (Sector.Cap.Integral.contains (preparations.get quarter) (cap_original quarter)
    (⟨point.re, point.im⟩ : Point Rational) inside).1
  have reading := area_region_reading quarter (caches.2.get quarter) (sourceExpressions.get quarter)
    (sourceForms.get quarter) (areaCaches.get quarter).thirdDerivatives.get (areaCaches.get quarter).inverse
    (areaCaches.get quarter).inverseExpressions.get (capPartials.get quarter) (capRegion quarter)
    (⟨point.re, point.im⟩ : Point Rational) defined targetInside
  rewrite [reading.2.2]
  change (-(_ * _) - _) ^ 2 ≤ _
  rewrite [negative_product]
  exact original.residual stage point inside

/-- The old triangle whole boundary retains only its original negative-chord head after the paid zero sides. -/
private def triangle_boundary_chord :
    NamedEquivalent PhysicalSources.triangleSides.name SideSources.negativeChordHead.name := by
  let zero := Phases.Source.output
  let chord := SideSources.negativeChordHead
  let exactZero := CoherentNamed.Coherence.exact 0
  have zeros : NamedEquivalent (CoherentNamed.add zero (CoherentNamed.add zero exactZero)).name exactZero.name :=
    (Add.addLeftZero zero (CoherentNamed.add zero exactZero) Phases.Source.output_reading).trans
      (Add.addLeftZero zero exactZero Phases.Source.output_reading)
  change NamedEquivalent
    (CoherentNamed.add zero (CoherentNamed.add chord (CoherentNamed.add zero
      (CoherentNamed.add zero exactZero)))).name chord.name
  exact (Add.addLeftZero zero _ Phases.Source.output_reading).trans (Add.addRightZero chord _ zeros)

/-- The old cap whole boundary retains its actual negative arc followed by its original positive chord. -/
private def cap_boundary_chord : NamedEquivalent PhysicalSources.capSides.name
    (CoherentNamed.add SideSources.arcHead SideSources.chordHead).name := by
  let zero := Phases.Source.output
  let exactZero := CoherentNamed.Coherence.exact 0
  have tailZero : NamedEquivalent (CoherentNamed.add zero exactZero).name exactZero.name :=
    Add.addLeftZero zero exactZero Phases.Source.output_reading
  have chord := Add.addRightZero SideSources.chordHead (CoherentNamed.add zero exactZero) tailZero
  change NamedEquivalent
    (CoherentNamed.add zero (CoherentNamed.add SideSources.arcHead
      (CoherentNamed.add SideSources.chordHead (CoherentNamed.add zero exactZero)))).name _
  exact (Add.addLeftZero zero _ Phases.Source.output_reading).trans
    (Congruence.coherentAdd_respects SideSources.arcHead SideSources.arcHead _ SideSources.chordHead
      (NamedEquivalent.refl _) chord)

/-- The paid internal-chord comparison adopts both original head-row getters by their exact scalar readbacks. -/
private def internal_chord_zero (quarter : Quadrant) : NamedEquivalent
    (CoherentNamed.add SideSources.negativeChordHead SideSources.chordHead).name
      (CoherentNamed.Coherence.exact 0).name := by
  have first : (PhysicalSources.triangleHeadRows.get quarter).get 1 = SideSources.negativeChordHead :=
    congrArg (fun heads => heads.get 1)
      (show PhysicalSources.triangleHeadRows.get quarter = SideSources.triangleHeads from vectorOfFn_apply _ _)
  have last : (PhysicalSources.capHeadRows.get quarter).get 2 = SideSources.chordHead :=
    congrArg (fun heads => heads.get 2)
      (show PhysicalSources.capHeadRows.get quarter = SideSources.capHeads from vectorOfFn_apply _ _)
  let before := Eq.ndrec (motive := fun head : CoherentNamed => NamedEquivalent
    (CoherentNamed.add head ((PhysicalSources.capHeadRows.get quarter).get 2)).name
      (CoherentNamed.Coherence.exact 0).name) (PhysicalSources.chord_cancellation quarter) first
  exact Eq.ndrec (motive := fun head : CoherentNamed => NamedEquivalent
    (CoherentNamed.add SideSources.negativeChordHead head).name (CoherentNamed.Coherence.exact 0).name) before last

/-- Genuine reversed-curve FTC cancels the same retained internal chord after ordered boundary addition. -/
public def area_boundaries_arc (quarter : Quadrant) :
    NamedEquivalent (CoherentNamed.add PhysicalSources.triangleSides PhysicalSources.capSides).name
      SideSources.arcHead.name := by
  have changed := Congruence.coherentAdd_respects PhysicalSources.triangleSides SideSources.negativeChordHead
    PhysicalSources.capSides (CoherentNamed.add SideSources.arcHead SideSources.chordHead)
    triangle_boundary_chord cap_boundary_chord
  have swapped := coherentAdd_swap_assoc SideSources.negativeChordHead SideSources.arcHead SideSources.chordHead
  have associated := Add.coherentAdd_assoc SideSources.arcHead SideSources.negativeChordHead SideSources.chordHead
  have cancelled := Add.addRightZero SideSources.arcHead _ (internal_chord_zero quarter)
  exact changed.trans (swapped.trans (associated.trans cancelled))

/-- Retain each local two-area whole using the original signed Green bank heads, without new area observations. -/
public def areaWholes : DependentVector (fun _ : Quadrant => CoherentNamed) := .ofFn fun quarter =>
  CoherentNamed.add (PhysicalSources.sourceHead (quarter, 0)) (PhysicalSources.sourceHead (quarter, 1))

/-- Read the original local signed-area whole without rebuilding either source bank or its comparisons. -/
@[expose] public def areaWhole (quarter : Quadrant) : CoherentNamed := areaWholes.get quarter

/-- The same local whole retains both complete original signed area outputs. -/
public theorem areaWhole_original (quarter : Quadrant) : areaWhole quarter =
    CoherentNamed.add (PhysicalSources.sourceHead (quarter, 0)) (PhysicalSources.sourceHead (quarter, 1)) :=
  DependentVector.ofFn_get _ quarter

/-- The local signed-area whole keeps both actual original programme outputs through their saved bank readbacks. -/
public theorem areaWhole_programs (quarter : Quadrant) : areaWhole quarter =
    CoherentNamed.add (Signed.trianglePrograms.get quarter).output Signed.capProgram.output := by
  rewrite [areaWhole_original, PhysicalSources.sourceHead_original, PhysicalSources.sourceHead_original]
  rfl

/-- Original Green comparisons and the actual reversed chord give the same old negative-arc meaning. -/
@[expose] public def areaWhole_arc (quarter : Quadrant) :
    NamedEquivalent (areaWhole quarter).name SideSources.arcHead.name := by
  rewrite [areaWhole_original]
  exact (Congruence.coherentAdd_respects (PhysicalSources.sourceHead (quarter, 0)) PhysicalSources.triangleSides
    (PhysicalSources.sourceHead (quarter, 1)) PhysicalSources.capSides
    (PhysicalSources.triangle_side_meaning quarter) (PhysicalSources.cap_side_meaning quarter)).trans
      (area_boundaries_arc quarter)

/-- Cache the genuine local native-curvature versus native-boundary comparison once at every original quadrant.

The area side keeps the old target area programmes with their proved
native preimage meaning. The boundary side is the actual three-source
connection whole: its independently paid phase primitive and old target
controllers supply the same arc meaning. No Stokes or period relation is
supplied, and no internal inverse-preimage chord programme is constructed.
-/
public def areaBoundaryComparisons : DependentVector (fun quarter : Quadrant =>
    NamedEquivalent (areaWhole quarter).name (connectionWhole quarter).name) :=
  .ofFn fun quarter => (areaWhole_arc quarter).trans (connectionWhole_arc quarter).symm

/-- The original area and actual native three-source boundary retain their same paid whole comparison. -/
@[expose] public def area_boundary_compared (quarter : Quadrant) :
    NamedEquivalent (areaWhole quarter).name (connectionWhole quarter).name := areaBoundaryComparisons.get quarter

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Phi
