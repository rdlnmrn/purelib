module

import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeTriangle.AngularCornerSources

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.Physical
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Coframe.Triangle

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceReference.Triangle
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Coframe

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Traces.Sources.Curvature

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Base
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Traces
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.SurfaceReference
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.Relative

import Purelib.Geometry.Plane.Point.RationalMap.Contraction
import Purelib.Geometry.Surfaces.Triangulation.Face.Planar
import Purelib.Topology.Surface.Triangulation.Quadrilateral
import Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid.Jacobian
import Purelib.RationalFunctions.Curve.Turning
public import Purelib.Geometry.Rational.Plane.Turn.Path.Differential
public import Purelib.Polynomial.Dense.Rational.Pair.Path.Differential
import Purelib.Algebra.Quadratic.Pair.Scale
import Purelib.Data.Rat.Interval.Basic
import Purelib.Examples.RationalFunctions.MappedBoxSewing.Base
public import Purelib.Examples.RationalFunctions.MappedBoxSewing
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange
import Purelib.Geometry.Plane.Metric.Connection.Scaled
import Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange.Curve
import Purelib.RationalFunctions.Curve.Basic
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
public import Purelib.Integration.Program.Gaussian.Admission
import Purelib.Geometry.Rational.Plane.Turn.Differential
public import Purelib.Integration.Program.Comparison
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Geometry.Plane.Point.RationalMap.Curve
import Purelib.Data.Vector.Dependent
import Purelib.Data.Vector.Basic
import Purelib.Geometry.Plane.Metric.Curvature.Expressions
import Purelib.Geometry.Plane.Metric.Connection.Expressions
import Purelib.Geometry.Plane.Metric.Field.Pullback
import Purelib.Geometry.Plane.Metric.Field
import Purelib.Geometry.Plane.Metric.Gram
import Purelib.Geometry.Plane.Point.Basic
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.Polynomial.Multivariate.Sparse
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
import Purelib.RationalFunctions.Multivariate.Composition.Guarded
import Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement
import Purelib.LinearAlgebra.Coordinates2.Matrix.RationalFunctions
public import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Surfaces.Triangulation.Face
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
public import Purelib.Algebra.Quadratic.Pair.Basic
import Purelib.Polynomial.Dense.Arithmetic
import Purelib.RationalFunctions.Curve.Turning.Map.Differential
public import Purelib.Approximation.Gaussian.Name.Coherent
public import Purelib.Data.Gaussian.Basic
import Purelib.Geometry.Plane.Point.RationalMap.Composition
public import Purelib.Integration.Program.Gaussian.Arithmetic
public import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Polynomial.Dense.Basic
public import Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid.Preparation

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

namespace Coframe.Triangle.Angular.DiagonalSources

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Topology.Surface.Triangulation (Corner)
open Jacobian.Boundary

/-- Retain the original left Trace preparation, quotient differential and same cleared polynomial edge. -/
public abbrev phasePrepared := (Traces.retained.get 3).outputPrepared

/-- The original left Trace keeps its same retained polynomial edge owner. -/
public abbrev phaseEdge := phasePrepared.edge

/-- The original Trace first-jet vector is selected without differentiating or rebuilding its tables. -/
public abbrev phasePartials := (Traces.retained.get 3).edgePartials

/-- The retained phase vector has the exact same original polynomial derivative provenance. -/
public theorem phase_partials_original : phasePartials = phaseEdge.derivatives :=
  (Traces.retained.get 3).edgePartials_eq

/-- The same original diagonal occurrence reads its actual whole descending source point. -/
private theorem diagonal_point (time : Rational) :
    (pointMaps 4).eval (⟨1, time⟩ : Point Rational) = (⟨1 - time, 1 - time⟩ : Point Rational) := by
  rewrite [pointMaps_original]
  have reading := RationalMap.Contraction.eval (⟨0, 0⟩ : Canonical)
    (vertex 2) (vertex 0) (⟨1, time⟩ : Canonical)
  apply reading.trans
  rewrite [RationalMap.Contraction.terminal, CornerSources.vertex_values.1, CornerSources.vertex_values.2.2]
  apply Point.ext
  · change 1 + (time * (0 - 1) - 0 * (0 - 1)) = 1 - time
    ring1
  · change 1 + (time * (0 - 1) + 0 * (0 - 1)) = 1 - time
    ring1

/-- The original left Trace supplies the full diagonal first-column phase, with its genuine descending parameter. -/
public theorem phase_value (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    Path.value phaseEdge 1 time = (⟨1 - (1 - time) ^ 2, 2 * (1 - time)⟩ : Pair Rational 1) := by
  have original := congrArg (fun point : Canonical => (⟨point.re, point.im⟩ : Pair Rational 1))
    (Traces.point_value 3 time lower upper)
  exact (PhysicalSources.Relative.frame_scan_value 3 time lower upper).trans original

/-- Actual diagonal geometry identifies the saved whole phase with the genuine original first Jacobian column. -/
private theorem phase_geometry (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    Path.value phaseEdge 1 time =
      let point := (pointMaps 4).eval (⟨1, time⟩ : Point Rational)
      (⟨1 - point.y ^ 2, 2 * point.y⟩ : Pair Rational 1) := by
  rewrite [diagonal_point]
  exact phase_value time lower upper

/-- The original whole left Trace domain and original frame evidence exclude zero at every actual diagonal parameter. -/
public theorem phase_nonzero (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    Path.value phaseEdge 1 time ≠ 0 := by
  rewrite [PhysicalSources.Relative.frame_scan_value 3 time lower upper]
  exact Traces.nonzero 3 time lower upper

/-- Adopt the original descending frame programme before any missing diagonal source construction. -/
public abbrev phaseProgram := angularPrograms.get 3

/-- The complete original left frame observation retains its actual source, geometry and chronological controller. -/
public abbrev phaseObservation : phaseProgram.Observation := PhysicalSources.Relative.frameObservations.get 3

/-- Genuine Trace first jets admit the saved left frame programme to the same diagonal phase coefficient. -/
public theorem phase_admitted : phaseProgram.Admits
    (fun time => (⟨Path.turning phaseEdge phasePartials 1 time, 0⟩ : Canonical)) := by
  apply (Traces.turning_admitted 3).congr
  intro time lower upper
  have actual := phasePrepared.edge_turning_parameter (by decide : (0 : Rational) < 1)
    phasePartials phase_partials_original time (Traces.defined 3 time lower upper)
    (Traces.nonzero 3 time lower upper)
  exact (phasePrepared.turningCoefficient_unit 1 time).trans
    (congrArg (fun value : Rational => (⟨value, 0⟩ : Canonical)) actual.symm)

/-- The phase programme is the exact original descending angular source, rather than an endpoint-selected substitute. -/
private theorem phase_program_original : phaseProgram = angularPrograms.get 3 := by rfl

/-- The whole original left Trace observation is adopted without a source, head or controller factory. -/
private theorem phase_observation_original : HEq phaseObservation
    (PhysicalSources.Relative.frameObservations.get 3) := by rfl

/-- The same original completed controller remains the paid source factor at the diagonal phase occurrence. -/
private theorem phase_comparison_original : HEq phaseObservation.comparison
    (PhysicalSources.Relative.frameObservations.get 3).comparison := by rfl

/-- Read the same complete original phase observation and its own retained controller. -/
private def retainedPhase := (phaseObservation, phaseObservation.comparison)

/-- The actual cache view keeps the original whole observation and comparison together. -/
private theorem retainedPhase_original : retainedPhase =
    (PhysicalSources.Relative.frameObservations.get 3,
      (PhysicalSources.Relative.frameObservations.get 3).comparison) := by rfl

end Coframe.Triangle.Angular.DiagonalSources

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain

namespace Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain

namespace Coframe.Triangle.Angular.DiagonalSources

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Plane.Turn.Path.Filling
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Jacobian.Boundary

/-- The original diagonal physical edge is read from its same complete retained whole-side tuple. -/
public abbrev physicalEdge := (SurfaceReference.Triangle.whole.get 4).edges 1

/-- The terminal coframe edge remains the original independent polynomial occurrence. -/
public abbrev coframeEdge := (whole 4).edges 1

/-- Retain the actual physical diagonal source denominator square without replacing it by a numerical unit. -/
private def physicalSquare (time : Rational) : Rational :=
  (SurfaceReference.Triangle.sides.get 2).source.denominator.eval
    (Point.environment (⟨1, time⟩ : Point Rational)) ^ 2

/-- The original diagonal source endpoints give their genuine descending whole affine parameter. -/
private theorem source_point (time : Rational) :
    Affine.line (vertex 2) (vertex 0 - vertex 2) time = (⟨1 - time, 1 - time⟩ : Canonical) := by
  rewrite [CornerSources.vertex_values.1, CornerSources.vertex_values.2.2]
  apply Canonical.ext
  · change 1 + (time * (0 - 1) - 0 * (0 - 1)) = 1 - time
    ring1
  · change 1 + (time * (0 - 1) + 0 * (0 - 1)) = 1 - time
    ring1

/-- Actual map-domain evidence makes the same retained original physical clearing square strictly positive. -/
private theorem physical_square_positive (time : Rational) : 0 < physicalSquare time := by
  apply (SurfaceReference.Triangle.sides.get 2).scale_positive (⟨1, time⟩ : Canonical)
  rewrite [Purelib.Geometry.Plane.Point.RationalMap.Contraction.terminal]
  exact slope_defined _

/-- The same unit terminal side retains its original forward parameter at every actual time. -/
public theorem terminal_parameter (time : Rational) :
    Affine.line (Grid.WholeSides.start Box.unit 1)
      (Grid.WholeSides.finish Box.unit 1 - Grid.WholeSides.start Box.unit 1) time = (⟨1, time⟩ : Canonical) := by
  have endpoints := Grid.WholeSides.unit_parameters
  rewrite [endpoints.2.2.1, endpoints.2.2.2.1]
  apply Canonical.ext
  · change 1 + (time * (1 - 1) - 0 * (1 - 0)) = 1
    ring1
  · change 0 + (time * (1 - 0) + 0 * (1 - 1)) = time
    ring1

/-- The original physical polynomial edge keeps its actual Jacobian action and unchanged denominator square. -/
private theorem physical_value (time : Rational) :
    Path.value physicalEdge 1 time = Pair.scale (physicalSquare time)
      (⟨(Point.Vector.transform
        (⟨1 - (1 - time) ^ 2, -(2 * (1 + (1 - time)) * (1 - time)),
          2 * (1 - time), 2 * (1 + (1 - time))⟩ : Matrix Rational) (sourceRay 2)).x,
        (Point.Vector.transform
        (⟨1 - (1 - time) ^ 2, -(2 * (1 + (1 - time)) * (1 - time)),
          2 * (1 - time), 2 * (1 + (1 - time))⟩ : Matrix Rational) (sourceRay 2)).y⟩ : Pair Rational 1) := by
  have original := (SurfaceReference.Triangle.sides.get 2).terminal_image time (slope_defined _)
  have geometry := source_point time
  change Grid.image ((SurfaceReference.Triangle.sides.get 2).coordinates 0)
    ((SurfaceReference.Triangle.sides.get 2).coordinates 1) ⟨1, time⟩ =
      Point.Vector.scale (physicalSquare time)
        (Point.Vector.transform (Matrix.RationalFunctions.eval
          (Point.environment (⟨(Affine.line (vertex 2) (vertex 0 - vertex 2) time).re,
            (Affine.line (vertex 2) (vertex 0 - vertex 2) time).im⟩ : Point Rational))
          slopeExpressions.jacobian) (sourceRay 2)) at original
  rewrite [geometry, Jacobian.jacobian_value] at original
  have edge := (SurfaceReference.Triangle.whole.get 4).value 1 time
  rewrite [terminal_parameter] at edge
  exact edge.trans (congrArg (fun point : Point Rational => (⟨point.x, point.y⟩ : Pair Rational 1)) original)

/-- The actual coframe diagonal uses its genuine cleared metric matrix on the same original outgoing ray. -/
private theorem coframe_value (time : Rational) :
    Path.value coframeEdge 1 time =
      (⟨(Point.Vector.transform
        (⟨(1 + (1 - time) ^ 2) ^ 2,
          2 * (1 + (1 - time)) * (1 - time) * (1 + (1 - time) ^ 2),
          0, 2 * (1 + (1 - time)) * (1 + (1 - time) ^ 2)⟩ : Matrix Rational) (sourceRay 2)).x,
        (Point.Vector.transform
        (⟨(1 + (1 - time) ^ 2) ^ 2,
          2 * (1 + (1 - time)) * (1 - time) * (1 + (1 - time) ^ 2),
          0, 2 * (1 + (1 - time)) * (1 + (1 - time) ^ 2)⟩ : Matrix Rational) (sourceRay 2)).y⟩ : Pair Rational 1) := by
  have original := field_value 4 (⟨1, time⟩ : Canonical)
  rewrite [Matrix.identityInterpolation_one, diagonal_point, CornerSources.coframe_matrix] at original
  have edge := (whole 4).value 1 time
  rewrite [terminal_parameter] at edge
  exact edge.trans (congrArg (fun point : Point Rational => (⟨point.x, point.y⟩ : Pair Rational 1)) original)

/-- The genuine whole coframe/physical product retains the old Trace and original physical clearing square. -/
private theorem product_value (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    Pair.scale (physicalSquare time) (Path.value coframeEdge 1 time) =
      (Path.value phaseEdge 1 time).conjugate * Path.value physicalEdge 1 time := by
  rewrite [physical_value, coframe_value, phase_value time lower upper]
  apply Pair.ext
  all_goals dsimp only [Point.Vector.transform, Pair.scale, Pair.conjugate]
  all_goals simp only [Pair.mul_re, Pair.mul_im]
  all_goals ring1

/-- Finite original polynomial jets derive the diagonal coefficient difference with its genuine varying Trace.

The original physical denominator square is retained as a polynomial
clearing factor, with nonzero evidence from its actual source domain.
The local product witness is erased; both original scanned paths and
all saved observations remain unchanged.
-/
public theorem coefficient (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    Path.turning coframeEdge coframeEdge.derivatives 1 time =
      Path.turning physicalEdge physicalEdge.derivatives 1 time -
        Path.turning phaseEdge phasePartials 1 time := by
  let denominator := (SurfaceReference.Triangle.sides.get 2).source.denominator
  let square := (Grid.segment (denominator * denominator) (denominator * denominator) ⟨1, 0⟩ ⟨1, 1⟩).realPart
  have square_value (amount : Rational) : square.eval amount = physicalSquare amount := by
    have actual := congrArg (fun value : Pair Rational 1 => value.re)
      (Grid.segment_value (denominator * denominator) (denominator * denominator) ⟨1, 0⟩ ⟨1, 1⟩ amount)
    have right : Affine.line (⟨1, 0⟩ : Canonical) ((⟨1, 1⟩ : Canonical) - ⟨1, 0⟩) amount =
        (⟨1, amount⟩ : Canonical) := by
      apply Canonical.ext
      · change 1 + (amount * (1 - 1) - 0 * (1 - 0)) = 1
        ring1
      · change 0 + (amount * (1 - 0) + 0 * (1 - 1)) = amount
        ring1
    rewrite [right] at actual
    exact actual.trans ((Sparse.eval_mul _ _ _).trans (by change _ * _ = _ ^ 2; ring1))
  let product : Purelib.Polynomial.Dense.Rational.Pair.Path.Basic.PolynomialEdge :=
    ⟨phaseEdge.realPart * physicalEdge.realPart + phaseEdge.imagPart * physicalEdge.imagPart,
      phaseEdge.realPart * physicalEdge.imagPart - phaseEdge.imagPart * physicalEdge.realPart,
      coframeEdge.start, coframeEdge.stop⟩
  have product_values (amount : Rational) : Path.value product 1 amount =
      (Path.value phaseEdge 1 amount).conjugate * Path.value physicalEdge 1 amount := by
    apply Pair.ext
    · dsimp only [Path.value, product]
      rewrite [DensePolynomial.eval_add,
        DensePolynomial.eval_mul,
        DensePolynomial.eval_mul]
      simp only [Pair.mul_re]
      dsimp only [Pair.conjugate]
      ring1
    · dsimp only [Path.value, product]
      rewrite [DensePolynomial.eval_sub,
        DensePolynomial.eval_mul,
        DensePolynomial.eval_mul]
      simp only [Pair.mul_im]
      dsimp only [Pair.conjugate]
      ring1
  let physical := SurfaceReference.Triangle.whole.get 4
  let coframe := whole 4
  have physicalNonzero : Path.value physicalEdge 1 time ≠ 0 :=
    Path.value_ne_zero (physical.comparisons.get 1).traversal.cover 1
      ⟨(physical.comparisons.get 1).start_eq.trans_le ((physical.unit 1).1.trans_le lower),
        upper.trans_eq ((physical.unit 1).2.symm.trans (physical.comparisons.get 1).stop_eq.symm)⟩
  have coframeNonzero : Path.value coframeEdge 1 time ≠ 0 :=
    Path.value_ne_zero (coframe.comparisons.get 1).traversal.cover 1
      ⟨(coframe.comparisons.get 1).start_eq.trans_le ((coframe.unit 1).1.trans_le lower),
        upper.trans_eq ((coframe.unit 1).2.symm.trans (coframe.comparisons.get 1).stop_eq.symm)⟩
  have conjugateNonzero : (Path.value phaseEdge 1 time).conjugate ≠ 0 := by
    have normNonzero := Differential.denominator_nonzero (by decide : (0 : Rational) < 1)
      (Path.value phaseEdge 1 time) (phase_nonzero time lower upper)
    intro zero
    have original := Pair.norm_conjugate (Path.value phaseEdge 1 time)
    rewrite [zero] at original
    exact normNonzero (original.symm.trans (by change (0 : Rational) * 0 + 1 * 0 * 0 = 0; ring1))
  have productNonzero : Path.value product 1 time ≠ 0 := by
    rewrite [product_values]
    exact Pair.mul_ne_zero_of_pos_parameter (by decide) _ _ conjugateNonzero physicalNonzero
  have cross (amount : Rational) (after : (0 : Rational) < amount) (before : amount < 1) :
      Pair.scale (square.eval amount) (Path.value coframeEdge 1 amount) =
        Pair.scale ((DensePolynomial.constant (1 : Rational)).eval amount)
          (Path.value product 1 (0 + 1 * amount)) := by
    rewrite [square_value, DensePolynomial.eval_constant,
      show (0 : Rational) + 1 * amount = amount by ring1, Pair.scale_one, product_values]
    exact product_value amount after.le before.le
  have radial := Path.turning_affine_of_cross_scaled_values product coframeEdge
    (DensePolynomial.constant 1) square product.derivatives coframeEdge.derivatives rfl rfl 1 (by decide)
    0 1 0 1 (by decide) cross time
    (by rewrite [show (0 : Rational) + 1 * time = time by ring1]; exact productNonzero)
    coframeNonzero (by rewrite [DensePolynomial.eval_constant]; decide)
    (by rewrite [square_value]; exact (physical_square_positive time).ne')
  rewrite [show (0 : Rational) + 1 * time = time by ring1] at radial
  have multiplied := Path.turning_conjugate_axis_of_values phaseEdge physicalEdge product
    phasePartials physicalEdge.derivatives product.derivatives phase_partials_original rfl rfl
    1 (by decide) 0 1 (by decide) (fun amount _ _ => product_values amount) time
    (phase_nonzero time lower upper) physicalNonzero
  exact radial.trans ((show (1 : Rational) * Path.turning product product.derivatives 1 time =
    Path.turning product product.derivatives 1 time by ring1).trans multiplied)

end Coframe.Triangle.Angular.DiagonalSources

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain

namespace Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain

namespace Coframe.Triangle.Angular.DiagonalSources

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian
open Basic (Canonical)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Integration.Polynomial.Gaussian.Cell.Basic (CellModel)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Geometry.Rational.Plane.Turn
open Jacobian.Boundary.SurfaceReference.Triangle.Physical

/-- Read the original physical diagonal programme at its unchanged six-occurrence index. -/
public abbrev physicalProgram := Perimeter.programs.get 4

/-- Adopt its same complete original observation before constructing any missing diagonal data. -/
public abbrev physicalObservation : physicalProgram.Observation := Perimeter.observations.get 4

/-- The original physical admission reads the same original diagonal polynomial and genuine first jets. -/
public theorem physical_admitted : physicalProgram.Admits
    (fun time => (⟨Path.turning physicalEdge physicalEdge.derivatives 1 time, 0⟩ : Canonical)) :=
  Perimeter.admitted 4

/-- Construct only the missing negative-Trace programme from the same original supplied angular programme. -/
public def negativePhase := phaseProgram.scale (-1)

/-- The negative phase retains the exact original programme and actual scalar factory. -/
private theorem negative_phase_original : negativePhase = phaseProgram.scale (-1) := by rfl

/-- Its signed coefficient retains the actual original phase programme and whole-cell payment. -/
private theorem negative_phase_admitted : negativePhase.Admits
    (fun time => (-1 : Canonical) * (⟨Path.turning phaseEdge phasePartials 1 time, 0⟩ : Canonical)) :=
  phase_admitted.scale (-1)

/-- Each original physical stage is read once through its actual singleton-cell cache accessor. -/
private def physicalCell (stage : Nat) : CellModel :=
  physical_admitted.cellOfModel stage (physicalProgram.model stage) rfl

/-- Each signed phase stage reads its same actual singleton cell without selecting a propositional witness. -/
private def negativePhaseCell (stage : Nat) : CellModel :=
  negative_phase_admitted.cellOfModel stage (negativePhase.model stage) rfl

/-- The selected physical cell belongs to the same original complete stage model. -/
private theorem physical_cell_original (stage : Nat) : (physicalProgram.model stage).cells = [physicalCell stage] :=
  physical_admitted.cellOfModel_original stage _ rfl

/-- The selected signed phase cell belongs to its original scaled stage model. -/
private theorem negative_phase_cell_original (stage : Nat) :
    (negativePhase.model stage).cells = [negativePhaseCell stage] :=
  negative_phase_admitted.cellOfModel_original stage _ rfl

/-- The missing synchronized model bank adds only the two actual retained source-stage cells. -/
public def models : RefinementProgram.SumModels physicalProgram negativePhase :=
  .ofCells physicalProgram negativePhase physicalCell negativePhaseCell
    physical_cell_original negative_phase_cell_original

/-- The synchronized bank retains both exact singleton readers and their original complete stage equations. -/
private theorem models_original : models =
    RefinementProgram.SumModels.ofCells physicalProgram negativePhase physicalCell negativePhaseCell
      physical_cell_original negative_phase_cell_original := by rfl

/-- Construct the one missing coframe diagonal programme from the original physical source minus genuine Trace. -/
@[expose] public def program := RefinementProgram.add physicalProgram negativePhase models

/-- The new programme keeps the same two original source operands and exact sum-model factory. -/
private theorem program_original : program = RefinementProgram.add physicalProgram negativePhase models := by rfl

/-- Genuine coefficient subtraction admits the new programme to the same original coframe diagonal edge. -/
public theorem admitted : program.Admits
    (fun time => (⟨Path.turning coframeEdge coframeEdge.derivatives 1 time, 0⟩ : Canonical)) := by
  have actual := physical_admitted.add negative_phase_admitted physicalCell negativePhaseCell
    physical_cell_original negative_phase_cell_original
  apply actual.congr
  intro time lower upper
  apply Basic.ext
  · have original := coefficient time lower upper
    change Path.turning physicalEdge physicalEdge.derivatives 1 time +
      (-1 * Path.turning phaseEdge phasePartials 1 time - 0 * 0) = _
    exact (show Path.turning physicalEdge physicalEdge.derivatives 1 time +
      (-1 * Path.turning phaseEdge phasePartials 1 time - 0 * 0) =
        Path.turning physicalEdge physicalEdge.derivatives 1 time -
          Path.turning phaseEdge phasePartials 1 time by ring1).trans original.symm
  · change 0 + (-1 * 0 + 0 * _) = (0 : Rational)
    ring1

/-- Complete only the one genuinely missing coframe diagonal observation, outside every sewing consumer. -/
@[expose] public def observation : program.Observation := RefinementProgram.Observation.prepare program

/-- The completed source observation retains its exact new programme and original preparation algorithm. -/
private theorem observation_original : observation = RefinementProgram.Observation.prepare program := by rfl

/-- The original physical and original Trace observations remain complete supplied factors. -/
private theorem supplied_original : HEq physicalObservation (Perimeter.observations.get 4) ∧
    HEq phaseObservation (Jacobian.Boundary.PhysicalSources.Relative.frameObservations.get 3) := by
  exact ⟨HEq.rfl, phase_observation_original⟩

/-- The true coefficient addition pays the actual physical diagonal as the same retained Trace plus new coframe
source. -/
@[expose] public def physical_trace_compared : NamedEquivalent physicalObservation.output.name
    (CoherentNamed.add phaseObservation.output observation.output).name :=
  physical_admitted.add_output_equivalent_ofObservations phase_admitted admitted
    (fun time lower upper => by
      apply Basic.ext
      · change Path.turning physicalEdge physicalEdge.derivatives 1 time =
          Path.turning phaseEdge phasePartials 1 time + Path.turning coframeEdge coframeEdge.derivatives 1 time
        rewrite [coefficient time lower upper]
        ring1
      · change (0 : Rational) = 0 + 0
        ring1)
    physicalObservation phaseObservation observation

/-- The paid comparison consumes the same three retained observations in physical, Trace, coframe request order. -/
private theorem physical_trace_compared_original : physical_trace_compared =
    physical_admitted.add_output_equivalent_ofObservations phase_admitted admitted
      (fun time lower upper => by
        apply Basic.ext
        · change Path.turning physicalEdge physicalEdge.derivatives 1 time =
            Path.turning phaseEdge phasePartials 1 time + Path.turning coframeEdge coframeEdge.derivatives 1 time
          rewrite [coefficient time lower upper]
          ring1
        · change (0 : Rational) = 0 + 0
          ring1)
      physicalObservation phaseObservation observation := by rfl

/-- The original physical controller stays the exact saved input to the new paid diagonal comparison. -/
private theorem physical_controller_original : HEq physicalObservation.comparison
    (Perimeter.observations.get 4).comparison := by rfl

/-- The original Trace controller remains the same previously completed left-Trace observation factor. -/
private theorem phase_controller_original : HEq phaseObservation.comparison
    (Jacobian.Boundary.PhysicalSources.Relative.frameObservations.get 3).comparison := by rfl

end Coframe.Triangle.Angular.DiagonalSources

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
