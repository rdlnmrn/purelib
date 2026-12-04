module

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Coframe.Triangle.Raw
import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeTriangle.RawNormalized

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Coframe.Triangle
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Coframe.Triangle.Calibration

import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceReference.Triangle

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Base
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.SurfaceReference

import Purelib.Geometry.Surfaces.Triangulation.Face.Planar
import Purelib.Topology.Surface.Triangulation.Quadrilateral
public import Purelib.RationalFunctions.Curve.Turning
public import Purelib.RationalFunctions.Curve.Canonical.Line.Segment
import Purelib.Data.Rat.Interval.Basic
import Purelib.RationalFunctions.Curve.Turning.Program
import Purelib.RationalFunctions.Curve.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
public import Purelib.Integration.Program.Gaussian.Admission
public import Purelib.Integration.Program.Comparison
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Data.Rat.Geometric.Contraction
import Purelib.Polynomial.Bounds.Horner
import Purelib.Polynomial.Dense.Rational.Bounds.Lipschitz
import Purelib.RationalFunctions.Curve.Turning.Restriction
public import Purelib.Integration.Program.Gaussian.Rational.Affine
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Map
public import Purelib.Approximation.Gaussian.Coherent.Additive.Sum
import Purelib.Integration.Program.Gaussian.Combination
public import Purelib.Data.Vector.Dependent
public import Purelib.Data.Vector.Basic
import Purelib.Geometry.Plane.Metric.Gram
public import Purelib.Geometry.Plane.Point.Basic
import Purelib.Polynomial.Multivariate.Sparse
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
import Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement
import Purelib.Integration.Program.Gaussian.Admission.Reversal
import Purelib.Geometry.Surfaces.Triangulation.Face
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Integration.Program.Gaussian.Admission.Restriction
public import Purelib.Approximation.Gaussian.Coherent.Additive.Sum.Observation
import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
import Purelib.Algebra.Quadratic.Pair.Basic
import Purelib.Polynomial.Ascending.Rational.Basic
import Purelib.RationalFunctions.Ascending.Rational.Basic
public import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Integration.Program.Gaussian.Reversal
public import Purelib.Data.Gaussian.Basic
public import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Data.Gaussian.Norm.Sum.Basic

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

namespace Coframe.Triangle.Raw.Radial

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Surfaces.Triangulation.Turning.CommonParameter
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Topology.Surface.Triangulation (Corner)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Curve.RationalCurve.Turning renaming Prepared → CurvePrepared
open Jacobian.Boundary

/-- Read the same original local outgoing ray as a Gaussian affine endpoint. -/
@[expose] public def point (position : Fin 3) : Canonical := ⟨(sourceRay position).x, (sourceRay position).y⟩

/-- The first original outgoing local ray has its actual retained unit-axis value. -/
public theorem point_zero : point 0 = ⟨1, 0⟩ :=
  (congrArg (fun vector : Point Rational => (⟨vector.x, vector.y⟩ : Canonical))
    SurfaceReference.Triangle.ray_zero).trans rfl

/-- The second original outgoing local ray has its actual retained unit-axis value. -/
private theorem point_one : point 1 = ⟨0, 1⟩ :=
  (congrArg (fun vector : Point Rational => (⟨vector.x, vector.y⟩ : Canonical))
    SurfaceReference.Triangle.ray_one).trans rfl

/-- The remaining original outgoing local ray is diagonal(-1,-1). -/
private theorem point_two : point 2 = ⟨-1, -1⟩ :=
  congrArg (fun vector : Point Rational => (⟨vector.x, vector.y⟩ : Canonical)) SurfaceReference.Triangle.ray_two

/-- Every original raw corner is the same affine endpoint chord at every time. -/
private theorem value (position : Fin 3) (time : Rational) : Path.value (Corners.edges.get position) 1 time =
    (⟨(point position).re + time * ((point (Corner.nextPosition position)).re - (point position).re),
      (point position).im + time *
        ((point (Corner.nextPosition position)).im - (point position).im)⟩ : Pair Rational 1) := by
  have actual := (congrArg (fun edge => Path.value edge (1 : Rational) time)
    (Corners.edge_original position)).trans
      ((Calibration.raw_value (Corners.codes.get position) time).trans
        (congrArg (fun vector : Point Rational => (⟨vector.x, vector.y⟩ : Pair Rational 1))
          (Normalized.rayPoint_original position time)))
  exact actual.trans (by apply Pair.ext <;> dsimp only [point] <;> ring1)

/-- The original triangle's adjacent raw endpoint rays are distinct at every retained corner position. -/
private theorem endpoint_distinct (position : Fin 3) : point (Corner.nextPosition position) ≠ point position := by
  rcases (by decide : ∀ entry : Fin 3, entry = 0 ∨ entry = 1 ∨ entry = 2) position with rfl | rfl | rfl
  · rewrite [show Corner.nextPosition (0 : Fin 3) = 1 by decide, point_zero, point_one]
    decide
  · rewrite [show Corner.nextPosition (1 : Fin 3) = 2 by decide, point_one, point_two]
    decide
  · rewrite [show Corner.nextPosition (2 : Fin 3) = 0 by decide, point_two, point_zero]
    decide

/-- The original polynomial source curve is the actual endpoint segment as a complete curve owner.

This whole-table law is stronger than endpoint coincidence. The existing
original preparation, differential, scan, floor and programme remain the
same retained values; no replacement line preparation is constructed.
-/
public theorem curve_original (position : Fin 3) : Corners.curves.get position =
    Line.segment (point position) (point (Corner.nextPosition position)) := by
  exact (Corners.curve_original position).trans
    (Line.polynomialCurve_eq_segment (Corners.edges.get position)
      ((Corners.preparations.get position).cast (Corners.curve_original position))
      (point position) (point (Corner.nextPosition position)) (endpoint_distinct position) (value position))

/-- Read the actual line preparation by exact index adoption of the same original raw-corner cache. -/
@[expose] public def segmentPreparation (position : Fin 3) :
    CurvePrepared (Line.segment (point position) (point (Corner.nextPosition position))) 0 1 :=
  (Corners.preparations.get position).cast (curve_original position)

/-- Every complete differential and denominator-cleared edge field is the same retained original preparation. -/
public theorem segmentPreparation_retained (position : Fin 3) :
    HEq (segmentPreparation position) (Corners.preparations.get position) :=
  CurvePrepared.cast_original _ _

/-- Reindex the exact original raw comparison by the adopted preparation's unchanged edge. -/
private def segmentComparison (position : Fin 3) :
    Path.Winding.Comparison (segmentPreparation position).edge 1 :=
  (Normalized.scans.get position).cast
    (CurvePrepared.cast_edge (Corners.preparations.get position) (curve_original position)).symm

/-- The entire adopted scan, including both endpoint phases, lengths, crossings and raw normalization, is original. -/
private theorem segmentComparison_retained (position : Fin 3) :
    HEq (segmentComparison position) ((whole (Corners.codes.get position)).comparisons.get 3) :=
  (Path.Winding.Comparison.cast_original _ _).trans (Normalized.scan_retained position)

/-- The original saved corner programme admits its same actual line-view coefficient through exact retained jets. -/
private theorem segment_admitted (position : Fin 3) :
    (Corners.sources.get position).program.Admits ((segmentPreparation position).turningCoefficient 1) := by
  apply (Corners.admitted position).congr
  intro time _ _
  exact CurvePrepared.turningCoefficient_heq (curve_original position) (Corners.preparations.get position)
    (segmentPreparation position) (segmentPreparation_retained position).symm 1 time

/-- The original programme's signed reversal admits the true reversed line-view coefficient. -/
private theorem segment_backward_admitted (position : Fin 3) :
    (Corners.sources.get position).program.reverseParameter.Admits
      (fun time => -(segmentPreparation position).turningCoefficient 1 (1 - time)) :=
  (segment_admitted position).reverseParameter

/-- Select the same complete saved corner observation without a new programme, head, sampler or controller. -/
@[expose] public def segmentObservation (position : Fin 3) : (Corners.sources.get position).program.Observation :=
  Corners.observations.get position

/-- The actual retained line-source observation is the complete old observation value. -/
public theorem segmentObservation_retained (position : Fin 3) :
    segmentObservation position = Corners.observations.get position := by rfl

end Coframe.Triangle.Raw.Radial

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain

namespace Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain

namespace Coframe.Triangle.Raw.Radial

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rectangle (AxisPartition)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Surfaces.Triangulation.Turning.CommonParameter
open Purelib.Topology.Surface.Triangulation (Corner)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial
open Purelib.Polynomial.Dense.Rational.Bounds
open Purelib.RationalFunctions.Curve.RationalCurve.Turning renaming Prepared → CurvePrepared
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Integration.Program
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Algebra.Quadratic (Pair)

/-- Every original root preparation reads the same actual polynomial position, with its original first jets. -/
private theorem position_original (root : Fin 3) (time : Rational) :
    (Corners.preparations.get root).position 1 time =
      Path.value (Corners.preparations.get root).edge 1 time :=
  (Corners.position root time).trans (Corners.value root time).symm

/-- Read the original two Horner value budgets rather than computing another chord ceiling. -/
private def upper (root : Fin 3) : Rational :=
  ((Corners.bounds.get root).get 0).value + ((Corners.bounds.get root).get 1).value

/-- Actual old coordinate Horner caches bound the same prepared root throughout its original unit interval. -/
private theorem norm_upper (root : Fin 3) (time : Rational) (lower : 0 ≤ time) (last : time ≤ 1) :
    (Path.value (Corners.preparations.get root).edge 1 time).norm ≤ upper root := by
  have firstBound := Lipschitz.eval_sq_le (Corners.preparations.get root).edge.realPart
    (⟨0, 1, by decide⟩ : Interval.Bounds) ⟨lower, last⟩
  have lastBound := Lipschitz.eval_sq_le (Corners.preparations.get root).edge.imagPart
    (⟨0, 1, by decide⟩ : Interval.Bounds) ⟨lower, last⟩
  have actual := Arithmetic.add_le_add_direct firstBound lastBound
  have norm : (Path.value (Corners.preparations.get root).edge 1 time).norm =
      (Corners.preparations.get root).edge.realPart.eval time ^ 2 +
        (Corners.preparations.get root).edge.imagPart.eval time ^ 2 := by
    dsimp only [Path.value, Pair.norm]
    ring1
  apply norm.trans_le
  change _ ≤ ((Corners.bounds.get root).get 0).value + ((Corners.bounds.get root).get 1).value
  rewrite [Corners.bounds_original]
  exact actual

/-- Both actual root norm bounds retain the original numerical floor, coefficient budgets and preparation. -/
private theorem norms (root : Fin 3) (time : Rational) (lower : 0 ≤ time) (last : time ≤ 1) :
    Corners.floors.get root ≤ ((Corners.preparations.get root).position 1 time).norm ∧
      ((Corners.preparations.get root).position 1 time).norm ≤ upper root := by
  rewrite [position_original]
  exact ⟨Corners.norm_lower root time ⟨lower, last⟩, norm_upper root time lower last⟩

/-- Construct only the absent canonical radial partitions of the same original endpoint segments. -/
@[expose] public def partitions : DependentVector fun root : Fin 3 =>
    AxisPartition 0 1 (Line.Radial.cuts (point root) (point (Corner.nextPosition root))) :=
  .ofFn fun root => Line.Radial.partition (point root) (point (Corner.nextPosition root))

/-- Every partition retains its exact actual endpoint constructor. -/
private theorem partition_original (root : Fin 3) : partitions.get root =
    Line.Radial.partition (point root) (point (Corner.nextPosition root)) := DependentVector.ofFn_get _ root

/-- Retain each missing radial source reciprocal once outside all cell producers. -/
private def reciprocals : VectorData Rational 3 := vectorOfFn fun root => (upper root)⁻¹

/-- Retain each missing radial contraction schedule once using the original root floor and ceiling. -/
private def blocks : VectorData Nat 3 := vectorOfFn fun root =>
  Geometric.Contraction.block (Corners.floors.get root) (upper root)

/-- The existing radial-cell owner keeps the original raw curve, endpoint indices, parameter and partition. -/
public abbrev Cells (root : Fin 3) := CellPrograms (Corners.curves.get root)
  (point root) (point (Corner.nextPosition root)) 1 (partitions.get root)

/-- Construct only the absent radial cells, using the exact original root preparation and all old uniform caches. -/
public def bankAt (root : Fin 3) : Cells root :=
  CellPrograms.ofBounds (Corners.curves.get root) (point root) (point (Corner.nextPosition root))
    (curve_original root) 1 (partitions.get root) ⟨Corners.curves.get root, rfl⟩
    (Corners.preparations.get root) (Corners.floors.get root) (upper root)
    (reciprocals.get root) (blocks.get root) (Corners.floor_positive root) (norms root)
    (vectorOfFn_apply _ root) (vectorOfFn_apply _ root)

/-- Materialize the three missing radial rows once, before any observed sums or source consumers. -/
@[expose] public def banks : DependentVector Cells := .ofFn bankAt

/-- Each complete row retains the exact original root, prepared curve, floors and common scalar constructor. -/
private theorem bank_original (root : Fin 3) : banks.get root = bankAt root := DependentVector.ofFn_get _ root

/-- Every radial physical preparation is the original whole preparation's actual endpoint restriction. -/
private theorem physical_original (root : Fin 3) (cell : Fin (partitions.get root).count) :
    ((banks.get root).get cell).1 = (Corners.preparations.get root).restrict
      (cellAt (partitions.get root) cell).lower (cellAt (partitions.get root) cell).upper := by
  rewrite [bank_original]
  exact CellPrograms.ofBounds_physical ..

/-- Read the existing completed cell heads without rerunning their source-output constructor. -/
public def heads : DependentVector fun root : Fin 3 =>
    VectorData CoherentNamed (partitions.get root).count := .ofFn fun root => CellPrograms.heads (banks.get root)

/-- Read each original stored radial programme without another rational-source construction. -/
@[expose] public def programs : DependentVector fun root : Fin 3 =>
    VectorData RefinementProgram (partitions.get root).count :=
  .ofFn fun root => CellPrograms.programs (banks.get root)

/-- Every stored programme view selects the original actual radial cell. -/
private theorem program_original (root : Fin 3) (cell : Fin (partitions.get root).count) :
    (programs.get root) cell = CellPrograms.program (banks.get root) cell := by
  dsimp only [programs]
  rewrite [DependentVector.ofFn_get]
  exact CellPrograms.programs_get _ cell

/-- Every stored head is the exact original already-completed output of its same radial programme. -/
public theorem head_original (root : Fin 3) (cell : Fin (partitions.get root).count) :
    (heads.get root) cell = ((programs.get root) cell).output := by
  dsimp only [heads, programs]
  rewrite [DependentVector.ofFn_get, DependentVector.ofFn_get]
  exact CellPrograms.heads_original _ cell

/-- Only absent geometric views of the new radial programmes are materialized. -/
public def views := DependentVector.ofFn fun root : Fin 3 =>
  vectorOfFn fun cell => ((programs.get root) cell).geometric

/-- Each geometric view retains its actual original radial programme. -/
public theorem view_original (root : Fin 3) (cell : Fin (partitions.get root).count) :
    (views.get root) cell = ((programs.get root) cell).geometric := by
  dsimp only [views]
  rewrite [DependentVector.ofFn_get]
  exact vectorOfFn_apply _ cell

/-- The exact completed observation row retains the original radial programme indices. -/
public abbrev ObservationRow (root : Fin 3) := DependentVector fun cell : Fin (partitions.get root).count =>
  ((programs.get root) cell).Observation

/-- Adopt old cell heads and new views, completing only their genuinely missing comparison controllers. -/
@[expose] public def observations : DependentVector ObservationRow := .ofFn fun root => .ofFn fun cell =>
  let compared := Comparison.output_equivalent_geometric_ofObservations ((programs.get root) cell)
    ((heads.get root) cell) ((views.get root) cell) (head_original root cell) (view_original root cell)
  RefinementProgram.Observation.ofCaches ((programs.get root) cell) ((heads.get root) cell) ((views.get root) cell)
    (head_original root cell) (view_original root cell) compared rfl

/-- The complete radial observation is the original cache adopter over its saved head, view and one missing factor. -/
private theorem observation_original (root : Fin 3) (cell : Fin (partitions.get root).count) :
    (observations.get root).get cell =
      RefinementProgram.Observation.ofCaches ((programs.get root) cell)
        ((heads.get root) cell) ((views.get root) cell)
        (head_original root cell) (view_original root cell)
        (Comparison.output_equivalent_geometric_ofObservations ((programs.get root) cell)
          ((heads.get root) cell) ((views.get root) cell) (head_original root cell) (view_original root cell)) rfl := by
  dsimp only [observations]
  rewrite [DependentVector.ofFn_get]
  exact DependentVector.ofFn_get _ cell

/-- Every stored radial programme admits its same retained physical cell preparation's coefficient. -/
private theorem admitted (root : Fin 3) (cell : Fin (partitions.get root).count) :
    ((programs.get root) cell).Admits ((CellPrograms.physical (banks.get root) cell).turningCoefficient 1) := by
  rewrite [program_original]
  exact CellPrograms.admitted _ cell

/-- The actual radial source coefficient has the true affine parameter width against the original whole coefficient. -/
private theorem restricted_admitted (root : Fin 3) (cell : Fin (partitions.get root).count) :
    ((programs.get root) cell).Admits (fun time =>
      (Corners.preparations.get root).turningCoefficient 1
          ((cellAt (partitions.get root) cell).lower +
            ((cellAt (partitions.get root) cell).upper - (cellAt (partitions.get root) cell).lower) * time) *
        (⟨(cellAt (partitions.get root) cell).upper - (cellAt (partitions.get root) cell).lower, 0⟩ : Canonical)) := by
  apply (admitted root cell).congr
  intro time _ _
  have same := (CellPrograms.physical (banks.get root) cell).turningCoefficient_congr
    ((Corners.preparations.get root).restrict
      (cellAt (partitions.get root) cell).lower (cellAt (partitions.get root) cell).upper)
    rfl rfl rfl 1 time
  have actual := (Corners.preparations.get root).turningCoefficient_restrict
    (cellAt (partitions.get root) cell).lower (cellAt (partitions.get root) cell).upper 1 time
  have initial : (0 : Rational) + (1 - 0) * (cellAt (partitions.get root) cell).lower =
      (cellAt (partitions.get root) cell).lower := by ring1
  have terminal : (0 : Rational) + (1 - 0) * (cellAt (partitions.get root) cell).upper =
      (cellAt (partitions.get root) cell).upper := by ring1
  rewrite [initial, terminal] at actual
  exact same.trans actual

end Coframe.Triangle.Raw.Radial

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain

namespace Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain

namespace Coframe.Triangle.Raw.Radial

open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Gaussian.Norm.Sum.Basic (gaussianSum)
open Purelib.Data.List.OfFn.Basic

/-- The physical-cell row is a view of the original stored preparations, not another restriction factory. -/
@[expose] public def physical := DependentVector.ofFn fun root : Fin 3 => CellPrograms.physicals (banks.get root)

/-- Every physical row entry selects its original retained radial cell preparation. -/
private theorem physical_row_original (root : Fin 3) (cell : Fin (partitions.get root).count) :
    (physical.get root).get cell = CellPrograms.physical (banks.get root) cell := by
  dsimp only [physical]
  rewrite [DependentVector.ofFn_get]
  exact CellPrograms.physicals_get _ cell

/-- The stored radial source admission refers to the exact retained physical row entry. -/
public theorem cell_admitted (root : Fin 3) (cell : Fin (partitions.get root).count) :
    ((programs.get root) cell).Admits (((physical.get root).get cell).turningCoefficient 1) := by
  rewrite [physical_row_original]
  exact admitted root cell

/-- Retain each exhaustive radial cell word in its original finite partition order. -/
@[expose] public def positions := DependentVector.ofFn fun root : Fin 3 =>
  List.ofFn (fun cell : Fin (partitions.get root).count => cell)

/-- The retained occurrence word is the exact original finite partition enumeration. -/
public theorem positions_original (root : Fin 3) : positions.get root =
    List.ofFn (fun cell : Fin (partitions.get root).count => cell) := DependentVector.ofFn_get _ root

/-- Read the original stored programmes into one ordered word without rebuilding any source. -/
private def words := DependentVector.ofFn fun root : Fin 3 =>
  (positions.get root).map (fun cell => (programs.get root) cell)

/-- Each programme word keeps its actual chronological occurrence map. -/
private theorem word_original (root : Fin 3) :
    (positions.get root).map (fun cell => (programs.get root) cell) = words.get root := by
  dsimp only [words]
  rewrite [DependentVector.ofFn_get]
  rfl

/-- The word is exactly the retained finite enumeration used by the original analytic partition telescope. -/
private theorem word_enumeration (root : Fin 3) :
    words.get root = List.ofFn (fun cell => (programs.get root) cell) := by
  rewrite [← word_original, positions_original]
  exact map_ofFn

/-- Read a stored cell output from its actual complete observation. -/
@[expose] public def output (root : Fin 3) (cell : Fin (partitions.get root).count) :=
  ((observations.get root).get cell).output

/-- Read a stored cell sampling view from the same complete observation. -/
public def geometric (root : Fin 3) (cell : Fin (partitions.get root).count) :=
  ((observations.get root).get cell).geometric

/-- Materialize only absent whole-cell folds from the exact saved cell observations. -/
@[expose] public def folds := DependentVector.ofFn fun root : Fin 3 =>
  (Sum.sumList ((positions.get root).map (output root)),
    Sum.geometricList ((positions.get root).map (geometric root)))

/-- The whole output fold retains its exact original observed-head word. -/
public theorem output_original (root : Fin 3) : (folds.get root).1 =
    Sum.sumList ((positions.get root).map (output root)) := by
  dsimp only [folds]
  rewrite [DependentVector.ofFn_get]
  rfl

/-- The whole geometric fold retains its exact original observed-view word. -/
private theorem geometric_original (root : Fin 3) : (folds.get root).2 =
    Sum.geometricList ((positions.get root).map (geometric root)) := by
  dsimp only [folds]
  rewrite [DependentVector.ofFn_get]
  rfl

/-- The whole radial factor retains both exact original fold objects. -/
private def FoldMeaning (root : Fin 3) :=
  NamedEquivalent (folds.get root).1.name (folds.get root).2.toApproximation.toNamed

/-- Complete only the missing whole-fold controller from supplied original cell controllers. -/
private def foldMeaningAt (root : Fin 3) : FoldMeaning root :=
  Sum.equivalent_geometric_ofHeadComparisons (output root) (geometric root)
    (fun cell => ((observations.get root).get cell).comparison) (positions.get root)
    (folds.get root).1 (folds.get root).2 (output_original root) (geometric_original root)

/-- Store whole-fold factors once before root-to-cell and canonical consumers. -/
private def foldMeanings : DependentVector FoldMeaning := .ofFn foldMeaningAt

/-- Every saved factor is the exact supplied-head-comparison algorithm over its actual ordered folds. -/
private theorem fold_meaning_original (root : Fin 3) : foldMeanings.get root =
    Sum.equivalent_geometric_ofHeadComparisons (output root) (geometric root)
      (fun cell => ((observations.get root).get cell).comparison) (positions.get root)
      (folds.get root).1 (folds.get root).2 (output_original root) (geometric_original root) :=
  DependentVector.ofFn_get _ root

/-- Actual source error allowances determine the finite same-quantity partition payment. -/
private def payment (root : Fin 3) :=
  RefinementProgram.Admits.restrictionScale (Corners.sources.get root).program.errorScale (words.get root)

/-- The actual original whole/cell programme budget has a nonnegative payment. -/
private theorem payment_nonnegative (root : Fin 3) : 0 ≤ payment root :=
  RefinementProgram.Admits.restrictionScale_nonneg _ (Corners.sources.get root).program.errorScale_nonneg _

/-- Original whole and physical-cell admissions pay their actual finite analytic partition discrepancy. -/
private theorem sample_le (root : Fin 3) (stage : Nat) :
    normSq (((Corners.sources.get root).program.model stage).integralSample -
      gaussianSum ((words.get root).map fun actual => (actual.model stage).integralSample)) ≤
        quarterRadius (payment root) stage := by
  have actual := (Corners.preparations.get root).partition_sample_le 1
    (partitions.get root) (cellAt (partitions.get root)) (fun _ => rfl) (physical.get root)
    (Corners.sources.get root).program (Corners.admitted root)
    (fun cell => (programs.get root) cell) (cell_admitted root) stage
  rewrite [← word_enumeration root, RefinementProgram.geometricSum_sample_eq_gaussianSum] at actual
  exact actual

/-- Root-to-word meanings retain the exact old original root output and new genuine cell fold. -/
@[expose] public def Meaning (root : Fin 3) :=
  NamedEquivalent (Corners.observations.get root).output.name (folds.get root).1.name

/-- Adopt both original folds and their saved controller as an exact original ObservedFold view.

This adds only the existing tuple certificate. The productive head,
geometric stream and choosing/payment/readback controller are the actual
stored values; no observed-fold or comparison factory is invoked.
-/
private def observedView (root : Fin 3) : Sum.ObservedFold
    (fun cell => ((observations.get root).get cell).output)
    (fun cell => ((observations.get root).get cell).geometric) (positions.get root) :=
  ⟨(folds.get root).1, (folds.get root).2,
    ⟨foldMeanings.get root, output_original root, geometric_original root⟩⟩

/-- All three complete observed-view fields are the same original cached operands and controller. -/
private theorem observedView_retained (root : Fin 3) :
    (observedView root).1 = (folds.get root).1 ∧ (observedView root).2.1 = (folds.get root).2 ∧
      (observedView root).2.2.val = foldMeanings.get root := ⟨rfl, rfl, rfl⟩

/-- Pay the actual root-to-radial discrepancy using both saved controllers in their original order. -/
public def compareAt (root : Fin 3) : Meaning root :=
  (Corners.preparations.get root).partition_output_equivalent_ofObservedFold 1
    (partitions.get root) (cellAt (partitions.get root)) (fun _ => rfl) (physical.get root)
    (Corners.sources.get root).program (Corners.admitted root)
    (fun cell => (programs.get root) cell) (cell_admitted root)
    (positions.get root) (words.get root) (word_original root) (word_enumeration root)
    (Corners.observations.get root) (fun cell => (observations.get root).get cell) (observedView root)

/-- The observed-partition completion preserves the entire original comparison and its request/controller algorithm. -/
private theorem compareAt_retained_original (root : Fin 3) : compareAt root =
  RefinementProgram.whole_word_output_equivalent_ofObservations (Corners.sources.get root).program
    (fun cell => (programs.get root) cell) (positions.get root) (words.get root) (word_original root)
    (output root) (geometric root)
    (fun cell => ((observations.get root).get cell).output_original)
    (fun cell => ((observations.get root).get cell).geometric_original)
    (Corners.observations.get root).output (folds.get root).1
    (Corners.observations.get root).geometric (folds.get root).2
    (Corners.observations.get root).output_original (Corners.observations.get root).geometric_original
    (output_original root) (geometric_original root)
    (fun cell => ((observations.get root).get cell).comparison)
    (fun cell => ((observations.get root).get cell).comparison_original)
    (Corners.observations.get root).comparison (Corners.observations.get root).comparison_original
    (foldMeanings.get root) (fold_meaning_original root) (payment root) (payment_nonnegative root)
    (sample_le root) := by
  let wholeProgram : RefinementProgram := (Corners.sources.get root).program
  let sourcePrograms (cell : Fin (partitions.get root).count) : RefinementProgram := (programs.get root) cell
  have partition := (Corners.preparations.get root).partition_output_equivalent_ofObservedFold_original 1
    (partitions.get root) (cellAt (partitions.get root)) (fun _ => rfl) (physical.get root)
    wholeProgram (Corners.admitted root) sourcePrograms (cell_admitted root)
    (positions.get root) (words.get root) (word_original root) (word_enumeration root)
    (Corners.observations.get root) (fun cell => (observations.get root).get cell) (observedView root)
    (sample_le root)
  have observed := RefinementProgram.whole_word_output_equivalent_ofObservedFold_original wholeProgram
    sourcePrograms (positions.get root) (words.get root) (word_original root)
    (Corners.observations.get root) (fun cell => (observations.get root).get cell) (observedView root)
    (payment root) (payment_nonnegative root) (sample_le root)
  have original := RefinementProgram.whole_word_output_equivalent_ofObservations_original wholeProgram
    sourcePrograms (positions.get root) (words.get root) (word_original root) (output root) (geometric root)
    (fun cell => ((observations.get root).get cell).output_original)
    (fun cell => ((observations.get root).get cell).geometric_original)
    (Corners.observations.get root).output (folds.get root).1
    (Corners.observations.get root).geometric (folds.get root).2
    (Corners.observations.get root).output_original (Corners.observations.get root).geometric_original
    (output_original root) (geometric_original root)
    (fun cell => ((observations.get root).get cell).comparison)
    (fun cell => ((observations.get root).get cell).comparison_original)
    (Corners.observations.get root).comparison (Corners.observations.get root).comparison_original
    (foldMeanings.get root) (fold_meaning_original root) (payment root) (payment_nonnegative root)
    (sample_le root)
  exact partition.trans (observed.trans original.symm)

/-- Retain each actual paid root-to-cell factor before any canonical source consumer. -/
@[expose] public def meanings : DependentVector Meaning := .ofFn compareAt

/-- The complete paid factor preserves its saved input controllers and true finite source payment. -/
private theorem meaning_original (root : Fin 3) : meanings.get root = compareAt root := DependentVector.ofFn_get _ root

end Coframe.Triangle.Raw.Radial

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
