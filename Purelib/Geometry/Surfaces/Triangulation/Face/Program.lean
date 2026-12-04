module

public import Purelib.Geometry.Surfaces.Triangulation.Face.Observation
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Program
import Purelib.RationalFunctions.Curve.Canonical.Line.Metric
import Purelib.RationalFunctions.Curve.Turning
import Purelib.RationalFunctions.Curve.Turning.Program
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Primitive.Path.Output
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Period
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Turning
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Turning.Composition
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Primitive.Path
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Primitive.Path.Sample
import Purelib.Integration.CertifiedProgram
import Purelib.Approximation.Gaussian.Division.Prepared.Basic
import Purelib.Approximation.Gaussian.Division.Prepared.Quotient
import Purelib.Approximation.Gaussian.Division.Prepared.Quotient.Additive
import Purelib.Approximation.Gaussian.Arithmetic.Add
import Purelib.Approximation.Gaussian.Arithmetic.Mul
import Purelib.Approximation.Gaussian.Arithmetic.Neg
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
import Purelib.Approximation.Gaussian.Coherent.Additive
import Purelib.Geometry.Rational.Plane.Turn.Direction
import Purelib.Geometry.Rational.Plane.Turn.Lifted
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
import Purelib.Geometry.Plane.Metric.Direction
import Purelib.Geometry.Plane.Metric.Gram
import Purelib.Geometry.Triangles.Metric.Direction
import Purelib.Algebra.Quadratic.Pair.Basic
import Purelib.Data.Vector.Basic
import Purelib.Data.Vector.Dependent
import Purelib.Data.List.OfFn.Basic
import Purelib.Topology.Chain.PathBoundary
import Purelib.RationalFunctions.Ascending.Rational.Basic
import Purelib.Polynomial.Ascending.Rational.Basic
import Purelib.Data.Rat.Geometric.Contraction
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Equivalence

/-!
# Actual radial source programs of original metric face corners

The same original face rays determine each metric-image segment. Its actual
axis partition retains all bounded radial cells. Restricted preparations
adopt the supplied whole derivative, while each cell's rational source uses
shared original Gram norm bounds and once-retained reciprocal/schedule data.
-/

public section

namespace Purelib.Geometry.Surfaces.Triangulation.Face

open Purelib.Topology.Polygon
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Integration
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
open Purelib.Data.List.Map
open Purelib.Data.List.OfFn.Basic
open Purelib.Topology.Chain
open Purelib.Geometry.Rectangle (AxisPartition)
open Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions (Interval)
open Purelib.Geometry.Projective.Homography
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Curve.Canonical.Line
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.Polynomial.Ascending.Rational.Basic (CoefficientPolynomial)
open Purelib.Polynomial.Ascending.Rational
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence (coherentAdd_respects)
open Purelib.Approximation.Gaussian.Arithmetic
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {index : Fin faceCount} {data : FaceData}

/-- Read the actual original corner image's first endpoint from its same retained outgoing vector. -/
@[expose] def cornerImageStart (face : Face owner index data) (position : Fin 3) : Canonical :=
  let left := face.triangle.edgeVectorAt position
  Line.metricPoint data.form left ⟨left.x, left.y⟩

/-- Read the same original corner image's last endpoint from its retained outgoing and incoming vectors. -/
@[expose] def cornerImageFinish (face : Face owner index data) (position : Fin 3) : Canonical :=
  let left := face.triangle.edgeVectorAt position
  let right := face.triangle.rightVectorAt position
  Line.metricPoint data.form left ⟨right.x, right.y⟩

/-- The original image curve is exactly the affine segment of its same two retained image endpoints. -/
theorem cornerCurve_eq_segment (face : Face owner index data) (position : Fin 3) :
    face.cornerCurve position = Line.segment (face.cornerImageStart position) (face.cornerImageFinish position) := rfl

/-- The original outgoing metric-turn endpoint is nonzero in the same retained determinant parameter. -/
theorem cornerImageStart_nonzero (face : Face owner index data) (position : Fin 3) :
    (⟨(face.cornerImageStart position).re, (face.cornerImageStart position).im⟩ :
      Pair Rational data.form.determinant) ≠ 0 :=
  data.form.turn_ne_zero face.positive _ _ (face.triangle.edgeVectorAt_nonzero position)
    (face.triangle.edgeVectorAt_nonzero position)

/-- The same original incoming metric-turn endpoint is nonzero without replacing either retained face ray. -/
theorem cornerImageFinish_nonzero (face : Face owner index data) (position : Fin 3) :
    (⟨(face.cornerImageFinish position).re, (face.cornerImageFinish position).im⟩ :
      Pair Rational data.form.determinant) ≠ 0 :=
  data.form.turn_ne_zero face.positive _ _ (face.triangle.edgeVectorAt_nonzero position)
    (face.triangle.rightVectorAt_nonzero position)

/-- The same raw outgoing endpoint normalizes to the original included positive-real direction. -/
theorem cornerImageStart_direction (face : Face owner index data) (position : Fin 3) :
    (Direction.one : Direction data.form.determinant).value =
      Direction.normalizedPair ⟨(face.cornerImageStart position).re, (face.cornerImageStart position).im⟩ :=
  (congrArg Direction.value (data.form.direction_self face.positive _
    (face.triangle.edgeVectorAt_nonzero position))).symm

/-- The same raw incoming endpoint normalizes to the actual original cached corner direction. -/
theorem cornerImageFinish_direction (face : Face owner index data) (position : Fin 3) :
    (face.cornerTurn position).direction.value =
      Direction.normalizedPair ⟨(face.cornerImageFinish position).re, (face.cornerImageFinish position).im⟩ := by
  change (face.directions position).value = _
  rewrite [face.direction_eq position, face.triangle.directionAt_eq face.positive position]
  rfl

/-- The original axis partition family retains the same bounded face corner and its actual two image endpoints. -/
abbrev CornerPartition (face : Face owner index data) (position : Fin 3) :=
  AxisPartition 0 1 (Radial.cuts (face.cornerImageStart position) (face.cornerImageFinish position))

/-- Compute the actual original corner image's complete coordinate-axis partition once. -/
def cornerPartition (face : Face owner index data) (position : Fin 3) : face.CornerPartition position :=
  Radial.partition (face.cornerImageStart position) (face.cornerImageFinish position)

/-- Actual radial-cell caches retain their original face, whole preparation, bounded cell and formal source admission.

This exact tuple uses the original Prepared, matrix, rational expression,
polynomial and refinement-program owners. The independent radial matrix
and floor certificates retain their original cell formulas; no source or
scanner comparison is a field.
-/
abbrev CornerCellPrograms (face : Face owner index data) (position : Fin 3)
    (actual : face.CornerPartition position) :=
  Radial.CellPrograms (face.cornerCurve position) (face.cornerImageStart position) (face.cornerImageFinish position)
    data.form.determinant actual

/-- Construct the actual radial-cell source bank from supplied original whole preparation and shared scalar caches.

The original Gram floor/ceiling, reciprocal and block remain supplied
actual values with literal construction provenance. Every cell restricts
the same original whole derivative, materializes its radial matrices and
projected preparation once, and adopts its once-computed expression tables
into the original rational program builder. Genuine norm bounds derive the
formal admission on that same physical image cell.
-/
def cornerCellProgramsOfBounds (face : Face owner index data) (position : Fin 3)
    (actual : face.CornerPartition position)
    (curve : {value : RationalCurve // value = face.cornerCurve position})
    (whole : Prepared (face.cornerCurve position) 0 1)
    (lower upper reciprocal : Rational) (block : Nat)
    (lower_original : lower = data.form.quadrance (face.triangle.edgeVectorAt position) *
      data.form.segmentLowerBound (face.triangle.edgeVectorAt position) (face.triangle.rightVectorAt position))
    (upper_original : upper = data.form.quadrance (face.triangle.edgeVectorAt position) *
      (data.form.quadrance (face.triangle.edgeVectorAt position) +
        data.form.quadrance (face.triangle.rightVectorAt position)))
    (reciprocal_original : reciprocal = upper⁻¹)
    (block_original : block = Purelib.Data.Rat.Geometric.Contraction.block lower upper) :
    face.CornerCellPrograms position actual :=
  Radial.CellPrograms.ofBounds (face.cornerCurve position) (face.cornerImageStart position)
    (face.cornerImageFinish position) (face.cornerCurve_eq_segment position) data.form.determinant actual curve whole
    lower upper reciprocal block (lower_original.trans_gt (face.corner_norm_floor_pos position))
    (fun time initial terminal => by
      rewrite [lower_original, upper_original]
      exact face.corner_norm_bounds position whole time ⟨initial, terminal⟩)
    reciprocal_original block_original

variable (face : Face owner index data) (position : Fin 3) {actual : face.CornerPartition position}
  (cells : face.CornerCellPrograms position actual)

/-- Read the stored original physical-image cell preparation without reconstructing its differential bank. -/
def cornerCellPhysical (entry : Fin actual.count) :
    Prepared (face.cornerCurve position) (Radial.cellAt actual entry).lower (Radial.cellAt actual entry).upper :=
  (cells.get entry).1

/-- Read the stored original source program of the same bounded physical-image cell. -/
def cornerCellProgram (entry : Fin actual.count) : RefinementProgram :=
  (cells.get entry).2.2.2.2.2.2.2.2.2.1.val

/-- The stored original cell source has its genuine formal admission on the same original preparation. -/
theorem cornerCellProgram_admitted (entry : Fin actual.count) :
    (face.cornerCellProgram position cells entry).Admits
      ((face.cornerCellPhysical position cells entry).turningCoefficient data.form.determinant) :=
  (cells.get entry).2.2.2.2.2.2.2.2.2.1.property

/-- Read the same completed original cell source's retained output head without invoking its output factory. -/
def cornerCellHead (entry : Fin actual.count) : CoherentNamed :=
  (cells.get entry).2.2.2.2.2.2.2.2.2.2.val

/-- The retained cell head belongs to that exact stored original cell program. -/
theorem cornerCellHead_original (entry : Fin actual.count) :
    face.cornerCellHead position cells entry = (face.cornerCellProgram position cells entry).output :=
  (cells.get entry).2.2.2.2.2.2.2.2.2.2.property

/-- Read the actual original radial parameter matrix retained beside the same physical cell. -/
def cornerCellMatrix (entry : Fin actual.count) : Matrix2 Rational := (cells.get entry).2.1.val

/-- The same retained cell matrix has its exact original quadrant and endpoint construction. -/
theorem cornerCellMatrix_original (entry : Fin actual.count) :
    face.cornerCellMatrix position cells entry = Radial.parameterMatrix
      (Radial.quadrant (face.cornerImageStart position) (face.cornerImageFinish position) (Radial.cellAt actual entry))
      (face.cornerImageStart position) (face.cornerImageFinish position) := (cells.get entry).2.1.property

/-- Read the stored affine restriction of that same actual radial matrix. -/
def cornerCellRestricted (entry : Fin actual.count) : Matrix2 Rational := (cells.get entry).2.2.1.val

/-- The restricted matrix consumes the same original matrix and original bounded cell endpoints. -/
theorem cornerCellRestricted_original (entry : Fin actual.count) :
    face.cornerCellRestricted position cells entry = Parameter.restrict (face.cornerCellMatrix position cells entry)
      (Radial.cellAt actual entry).lower (Radial.cellAt actual entry).upper := (cells.get entry).2.2.1.property

/-- Read the actual radial denominator floor retained for that same bounded cell. -/
def cornerCellMinimum (entry : Fin actual.count) : Rational := (cells.get entry).2.2.2.1.val

/-- The stored denominator floor uses the same original quadrant, image endpoints and closed cell. -/
theorem cornerCellMinimum_original (entry : Fin actual.count) :
    face.cornerCellMinimum position cells entry = Radial.floor
      (Radial.quadrant (face.cornerImageStart position) (face.cornerImageFinish position) (Radial.cellAt actual entry))
      (face.cornerImageStart position) (face.cornerImageFinish position) (Radial.cellAt actual entry) :=
  (cells.get entry).2.2.2.1.property

/-- Read the same original projected preparation through the named retained matrix view.

The equality cast changes only the displayed matrix index. It adopts the
complete stored preparation and its actual differential/edge caches, with
no projected curve or preparation factory replay.
-/
def cornerCellProjected (entry : Fin actual.count) :
    Prepared (Radial.project (face.cornerCurve position) (face.cornerCellMatrix position cells entry))
      (Radial.cellAt actual entry).lower (Radial.cellAt actual entry).upper :=
  ((cells.get entry).2.2.2.2.2.1).cast (cells.get entry).2.2.2.2.1.property

/-- The named projected preparation adopts the complete original stored preparation under its exact curve index. -/
theorem cornerCellProjected_original (entry : Fin actual.count) :
    HEq (face.cornerCellProjected position cells entry) (cells.get entry).2.2.2.2.2.1 :=
  ((cells.get entry).2.2.2.2.2.1).cast_original (cells.get entry).2.2.2.2.1.property

/-- Reassemble the same actual corner's whole source observation from its exhaustive admitted radial cells.

The original whole program, actual whole head/geometric observation and
stored per-cell heads/programs remain supplied objects. The complete
original AxisPartition and genuine coefficient admissions derive the
finite sample payment through the original partition telescope. Both
whole folds are adopted; no output equality or scanner count is a premise.
-/
def cornerPartitionOutput (whole : Prepared (face.cornerCurve position) 0 1)
    (source : RefinementProgram) (admitted : source.Admits (whole.turningCoefficient data.form.determinant))
    (word : List RefinementProgram)
    (word_original : word = List.ofFn (face.cornerCellProgram position cells))
    (sourceOutput cellOutput : CoherentNamed) (source_original : sourceOutput = source.output)
    (cell_original : cellOutput = RefinementProgram.outputSum word)
    (before after : GeometricApproximation) (before_original : before = source.geometric)
    (after_original : after = RefinementProgram.geometricSum word) :
    NamedEquivalent sourceOutput.name cellOutput.name :=
  let physical := DependentVector.ofFn fun entry => face.cornerCellPhysical position cells entry
  have physical_admitted (entry : Fin actual.count) :
      (face.cornerCellProgram position cells entry).Admits
        ((physical.get entry).turningCoefficient data.form.determinant) := by
    dsimp only [physical]
    rewrite [DependentVector.ofFn_get]
    exact face.cornerCellProgram_admitted position cells entry
  whole.partition_output_equivalent_ofObservations data.form.determinant actual (Radial.cellAt actual)
    (fun _ => rfl) physical source admitted (fun entry => face.cornerCellProgram position cells entry)
    physical_admitted
    word word_original (fun entry => face.cornerCellHead position cells entry)
    (face.cornerCellHead_original position cells)
    sourceOutput cellOutput source_original cell_original before after before_original after_original

/-- Derive an actual corner's radial-source meaning from its original endpoints and retained canonical observations.

The finite original word is the same single physical image segment with
its exhaustive bounded-cell inventory. Its independently supplied scan
derives zero complete cut crossings. Original common primitives compare
that actual source fold with the two retained endpoint folds and the same
period bank; no source, carry or output identity is an input.
-/
def cornerRadialOutput
    {canonical : Diamond.Source data.form.determinant} {originalWord : List RefinementProgram}
    {comparison : RefinementProgram.OutputSumComparison originalWord canonical.word}
    {outputs : VectorData CoherentNamed 4} {period : CoherentNamed × GeometricApproximation}
    {denominator : Purelib.Approximation.Gaussian.Division.Prepared comparison.first}
    (periodProgram : CertifiedProgram.Program Diamond.Source.periodOperations)
    (period_original : periodProgram = canonical.periodProgram)
    (initial : canonical.TurnObservation (Lifted.zero canonical.positive) comparison outputs period denominator)
    (terminal : canonical.TurnObservation (face.cornerTurn position) comparison outputs period denominator)
    (whole : Prepared (face.cornerCurve position) 0 1)
    (scan : Path.Winding.Comparison whole.edge data.form.determinant)
    (word : List RefinementProgram)
    (word_original : word = List.ofFn (face.cornerCellProgram position cells))
    (cellOutput : CoherentNamed) (cell_original : cellOutput = RefinementProgram.outputSum word)
    (geometric : GeometricApproximation) (geometric_original : geometric = RefinementProgram.geometricSum word) :
    NamedEquivalent cellOutput.name
      (CoherentNamed.add
        (Purelib.Approximation.Gaussian.Coherent.Additive.subtractName terminal.endpoint.1 initial.endpoint.1)
        (CoherentNamed.mul (CoherentNamed.Coherence.exact 0) period.1)).name := by
  let first := face.cornerImageStart position
  let last := face.cornerImageFinish position
  let point : Bool → Canonical := fun selected => if selected then last else first
  let starts : Fin 1 → Bool := fun _ => false
  let finishes : Fin 1 → Bool := fun _ => true
  let curves : VectorData RationalCurve 1 := .cons (face.cornerCurve position) .nil
  let wholeData : DependentVector fun entry : Fin 1 => Prepared (curves entry) 0 1 := .cons whole .nil
  let scans : DependentVector fun entry : Fin 1 =>
      Path.Winding.Comparison (wholeData.get entry).edge data.form.determinant := .cons scan .nil
  let partitions : DependentVector fun _ : Fin 1 => face.CornerPartition position := .cons actual .nil
  let matrices : DependentVector fun entry : Fin 1 => VectorData (Matrix2 Rational)
      (partitions.get entry).count :=
    .cons (vectorOfFn fun cell => face.cornerCellMatrix position cells cell) .nil
  let restricted : DependentVector fun entry : Fin 1 => VectorData (Matrix2 Rational)
      (partitions.get entry).count :=
    .cons (vectorOfFn fun cell => face.cornerCellRestricted position cells cell) .nil
  let minimum : DependentVector fun entry : Fin 1 => VectorData Rational (partitions.get entry).count :=
    .cons (vectorOfFn fun cell => face.cornerCellMinimum position cells cell) .nil
  let physical : DependentVector fun entry : Fin 1 => DependentVector fun cell : Fin (partitions.get entry).count =>
      Prepared (curves entry) (Radial.cellAt (partitions.get entry) cell).lower
        (Radial.cellAt (partitions.get entry) cell).upper :=
    .cons (DependentVector.ofFn fun cell => face.cornerCellPhysical position cells cell) .nil
  let projected : DependentVector fun entry : Fin 1 => DependentVector fun cell : Fin (partitions.get entry).count =>
      Prepared (Radial.project (curves entry) ((matrices.get entry) cell))
        (Radial.cellAt (partitions.get entry) cell).lower (Radial.cellAt (partitions.get entry) cell).upper :=
    .cons (DependentVector.ofFn fun cell =>
      (face.cornerCellProjected position cells cell).cast
        (congrArg (Radial.project (face.cornerCurve position)) (vectorOfFn_apply _ cell)).symm) .nil
  let programs : DependentVector fun entry : Fin 1 => VectorData RefinementProgram (partitions.get entry).count :=
    .cons (vectorOfFn fun cell => face.cornerCellProgram position cells cell) .nil
  have only : ∀ entry : Fin 1, entry = 0 := by decide
  have curves_original (entry : Fin 1) :
      curves entry = Line.segment (point (starts entry)) (point (finishes entry)) := by
    cases only entry
    exact face.cornerCurve_eq_segment position
  have matrices_original (entry : Fin 1) (cell : Fin (partitions.get entry).count) :
      (matrices.get entry) cell = Radial.parameterMatrix
        (Radial.quadrant (point (starts entry)) (point (finishes entry))
          (Radial.cellAt (partitions.get entry) cell)) (point (starts entry)) (point (finishes entry)) := by
    cases only entry
    change (vectorOfFn fun cell => face.cornerCellMatrix position cells cell) cell = _
    rewrite (config := {transparency := .default}) [vectorOfFn_apply]
    exact face.cornerCellMatrix_original position cells cell
  have restricted_original (entry : Fin 1) (cell : Fin (partitions.get entry).count) :
      (restricted.get entry) cell = Parameter.restrict ((matrices.get entry) cell)
        (Radial.cellAt (partitions.get entry) cell).lower (Radial.cellAt (partitions.get entry) cell).upper := by
    cases only entry
    change (vectorOfFn fun cell => face.cornerCellRestricted position cells cell) cell =
      Parameter.restrict ((vectorOfFn fun cell => face.cornerCellMatrix position cells cell) cell) _ _
    rewrite (config := {transparency := .default}) [vectorOfFn_apply, vectorOfFn_apply]
    exact face.cornerCellRestricted_original position cells cell
  have minimum_original (entry : Fin 1) (cell : Fin (partitions.get entry).count) :
      (minimum.get entry) cell = Radial.floor
        (Radial.quadrant (point (starts entry)) (point (finishes entry))
          (Radial.cellAt (partitions.get entry) cell))
        (point (starts entry)) (point (finishes entry)) (Radial.cellAt (partitions.get entry) cell) := by
    cases only entry
    change (vectorOfFn fun cell => face.cornerCellMinimum position cells cell) cell = _
    rewrite (config := {transparency := .default}) [vectorOfFn_apply]
    exact face.cornerCellMinimum_original position cells cell
  have admitted (entry : Fin 1) (cell : Fin (partitions.get entry).count) :
      ((programs.get entry) cell).Admits
        (((physical.get entry).get cell).turningCoefficient data.form.determinant) := by
    cases only entry
    change ((vectorOfFn fun cell => face.cornerCellProgram position cells cell) cell).Admits
      (((DependentVector.ofFn fun cell => face.cornerCellPhysical position cells cell).get cell).turningCoefficient _)
    rewrite (config := {transparency := .default}) [vectorOfFn_apply, DependentVector.ofFn_get]
    exact face.cornerCellProgram_admitted position cells cell
  let occurrences := Primitive.wordCells (point := point) (starts := starts) (finishes := finishes) partitions [0]
  have inventory : occurrences.map (fun occurrence => (programs.get occurrence.1) occurrence.2) = word := by
    rewrite [word_original]
    dsimp only [occurrences]
    rewrite [Primitive.wordCells_eq]
    change ((List.ofFn fun cell : Fin actual.count =>
      (⟨(0 : Fin 1), cell⟩ : Primitive.CellOccurrence (point := point) (starts := starts)
        (finishes := finishes) partitions)) ++ []).map
        (fun occurrence : Primitive.CellOccurrence (point := point) (starts := starts)
          (finishes := finishes) partitions => (programs.get occurrence.1) occurrence.2) = _
    rewrite [List.append_nil, map_ofFn]
    apply ofFn_congr
    intro cell
    exact vectorOfFn_apply _ cell
  let cellIndex (occurrence : Primitive.CellOccurrence (point := point) (starts := starts)
      (finishes := finishes) partitions) : Fin actual.count :=
    Eq.ndrec (motive := fun entry => Fin (partitions.get entry).count) occurrence.2 (only occurrence.1)
  have heads_original (occurrence : Primitive.CellOccurrence (point := point) (starts := starts)
      (finishes := finishes) partitions) :
      face.cornerCellHead position cells (cellIndex occurrence) =
        ((programs.get occurrence.1) occurrence.2).output := by
    rcases occurrence with ⟨entry, cell⟩
    cases only entry
    change face.cornerCellHead position cells cell =
      ((vectorOfFn fun cell => face.cornerCellProgram position cells cell) cell).output
    rewrite (config := {transparency := .default}) [vectorOfFn_apply]
    exact face.cornerCellHead_original position cells cell
  let relation := Primitive.word_output_equivalent_of_prefixes canonical periodProgram period_original
    point starts finishes curves curves_original wholeData scans partitions matrices restricted minimum
    matrices_original restricted_original minimum_original physical projected programs admitted
    (PathBoundary.PathEndpoints.cons (edge := (0 : Fin 1)) (PathBoundary.PathEndpoints.nil true))
    occurrences rfl geometric (geometric_original.trans (congrArg RefinementProgram.geometricSum inventory).symm)
    Direction.one (face.cornerTurn position).direction initial.arc terminal.arc
    (face.cornerImageStart_nonzero position) (face.cornerImageFinish_nonzero position)
    (face.cornerImageStart_direction position) (face.cornerImageFinish_direction position)
    initial.raw terminal.raw period initial.endpoint terminal.endpoint initial.raw_geometric_eq
    terminal.raw_geometric_eq terminal.period_geometric_eq initial.endpoint_eq terminal.endpoint_eq
    (fun occurrence => face.cornerCellHead position cells (cellIndex occurrence)) heads_original
    outputs terminal.outputs_eq initial.prefixOutput terminal.prefixOutput initial.prefixOutput_eq
    terminal.prefixOutput_eq
    cellOutput (cell_original.trans (congrArg RefinementProgram.outputSum inventory).symm)
    initial.raw_output_eq terminal.raw_output_eq (terminal.period_output_eq.trans comparison.target_eq)
  have crossings : Primitive.wordCrossings scans [0] = 0 := by
    rewrite [Primitive.wordCrossings_eq]
    change scan.traversal.crossings + 0 = 0
    rewrite [face.cornerComparison_crossings position whole scan]
    rfl
  rewrite [crossings] at relation
  exact relation

/-- Normalize a genuine corner residual through its three supplied quotients and an already-derived zero phase.

The original source relation has zero crossing correction. The supplied
initial quotient is already geometrically zero; finite distributivity and
paid-denominator cancellation retain all three completed quotient objects.
-/
private def cornerQuotientResidual {head first last channel : CoherentNamed}
    (value : Division.Prepared.Quotient head channel)
    (initial : Division.Prepared.Quotient first channel)
    (terminal : Division.Prepared.Quotient last channel)
    (period : CoherentNamed)
    (residual : NamedEquivalent head.name
      (CoherentNamed.add (Coherent.Additive.subtractName last first)
        (CoherentNamed.mul (CoherentNamed.Coherence.exact 0) period)).name)
    (zero : NamedEquivalent initial.output.name (CoherentNamed.Coherence.exact 0).name) :
    NamedEquivalent value.output.name terminal.output.name := by
  let exactZero := CoherentNamed.Coherence.exact 0
  let difference := Coherent.Additive.subtractName last first
  let quotientDifference := Coherent.Additive.subtractName terminal.output initial.output
  let reading := CoherentNamed.add quotientDifference exactZero
  have productZero := (Mul.coherentMul_zero_left period).trans
    (Mul.coherentMul_zero_left channel).symm
  have numerators := residual.trans
    (coherentAdd_respects difference difference
      (CoherentNamed.mul exactZero period) (CoherentNamed.mul exactZero channel)
      (NamedEquivalent.refl difference.name) productZero)
  have normalized := value.affine initial terminal 0 numerators reading rfl
  have negativeZero : NamedEquivalent (CoherentNamed.neg initial.output).name exactZero.name :=
    (Coherent.Additive.coherentNeg_respects initial.output exactZero zero).trans (Neg.exactNeg 0)
  have removeInitial : NamedEquivalent quotientDifference.name terminal.output.name :=
    (coherentAdd_respects terminal.output terminal.output (CoherentNamed.neg initial.output) exactZero
      (NamedEquivalent.refl terminal.output.name) negativeZero).trans
      (Add.coherentAdd_zero_right terminal.output)
  exact normalized.trans ((Add.coherentAdd_zero_right quotientDifference).trans removeInitial)

/-- The same paid physical corner quotients read the original canonical corner observations.

The supplied residual bank is the actual whole-source endpoint comparison.
One genuine zero reading is derived from the retained quarter geometry and
shared by all three corners. Finite quotient cancellation then consumes the
supplied completed physical and endpoint quotients. The original geometric
zero-reading producer is run once; all supplied physical sources, folds,
observations and paid period preparations are reused.
-/
def cornerQuotientOutputs (face : Face owner index data)
    {canonical : Diamond.Source data.form.determinant} {originalWord : List RefinementProgram}
    {comparison : RefinementProgram.OutputSumComparison originalWord canonical.word}
    {outputs : VectorData CoherentNamed 4} {period : CoherentNamed × GeometricApproximation}
    {denominator : Division.Prepared comparison.first}
    (corners : face.CornerSources (canonical := canonical) (comparison := comparison)
      (outputs := outputs) (period := period) (denominator := denominator))
    (initial : canonical.TurnObservation (Lifted.zero canonical.positive) comparison outputs period denominator)
    (form : Gram Rational)
    (diagonal : form.matrix = ⟨1, 0, 0, data.form.determinant⟩)
    (quarters : DependentVector fun entry : Fin 4 =>
      Path.Winding.Comparison (canonical.preparations.get entry).edge data.form.determinant)
    (periodProgram : CertifiedProgram.Program Diamond.Source.periodOperations)
    (period_original : periodProgram = canonical.periodProgram)
    (heads : VectorData CoherentNamed 3)
    (quotients : DependentVector fun position : Fin 3 => Division.Prepared.Quotient (heads position) comparison.first)
    (residuals : DependentVector fun position : Fin 3 => NamedEquivalent (heads position).name
      (CoherentNamed.add (Coherent.Additive.subtractName (corners.get position).endpoint.1 initial.endpoint.1)
        (CoherentNamed.mul (CoherentNamed.Coherence.exact 0) period.1)).name) :
    NamedEquivalent initial.reading.name (CoherentNamed.Coherence.exact 0).name ×
      DependentVector fun position : Fin 3 =>
        NamedEquivalent (quotients.get position).output.name (corners.get position).reading.name := by
  let zeroMeaning := initial.zero_reading form diagonal quarters periodProgram period_original
  have initialForm : initial.reading = CoherentNamed.add initial.quotient.output
      (CoherentNamed.Coherence.exact 0) := initial.reading_eq
  have zeroQuotient : NamedEquivalent initial.quotient.output.name (CoherentNamed.Coherence.exact 0).name :=
    (Add.coherentAdd_zero_right initial.quotient.output).symm.trans
      (Eq.ndrec (motive := fun reading : CoherentNamed =>
        NamedEquivalent reading.name (CoherentNamed.Coherence.exact 0).name) zeroMeaning initialForm)
  refine (zeroMeaning, DependentVector.ofFn fun position => ?_)
  let terminal := corners.get position
  have terminalForm : terminal.reading = CoherentNamed.add terminal.quotient.output
      (CoherentNamed.Coherence.exact 0) := terminal.reading_eq
  have quotientReading : NamedEquivalent terminal.quotient.output.name terminal.reading.name :=
    Eq.ndrec (motive := fun reading : CoherentNamed =>
      NamedEquivalent terminal.quotient.output.name reading.name)
      (Add.coherentAdd_zero_right terminal.quotient.output).symm terminalForm.symm
  exact (cornerQuotientResidual (quotients.get position) initial.quotient terminal.quotient period.1
    (residuals.get position) zeroQuotient).trans quotientReading

/-- Three paid physical quotients retain their original corner readings and one shared geometric zero witness.

This exact tuple uses the existing quotient and dependent-vector owners.
Its preparation identities identify the actual supplied denominator in
every completed quotient, while the comparisons retain the original
physical heads and canonical corner observations as indices.
-/
@[expose] def CornerQuotients (face : Face owner index data)
    {canonical : Diamond.Source data.form.determinant} {originalWord : List RefinementProgram}
    {comparison : RefinementProgram.OutputSumComparison originalWord canonical.word}
    {outputs : VectorData CoherentNamed 4} {period : CoherentNamed × GeometricApproximation}
    {denominator : Division.Prepared comparison.first}
    (corners : face.CornerSources (canonical := canonical) (comparison := comparison)
      (outputs := outputs) (period := period) (denominator := denominator))
    (initial : canonical.TurnObservation (Lifted.zero canonical.positive) comparison outputs period denominator)
    (heads : VectorData CoherentNamed 3) :=
  (values : {bank : DependentVector fun position : Fin 3 =>
    Division.Prepared.Quotient (heads position) comparison.first //
    ∀ position, (bank.get position).prepared = denominator}) ×
  NamedEquivalent initial.reading.name (CoherentNamed.Coherence.exact 0).name ×
  DependentVector fun position : Fin 3 =>
    NamedEquivalent (values.val.get position).output.name (corners.get position).reading.name

namespace CornerQuotients

variable {face : Face owner index data}
  {canonical : Diamond.Source data.form.determinant} {originalWord : List RefinementProgram}
  {comparison : RefinementProgram.OutputSumComparison originalWord canonical.word}
  {outputs : VectorData CoherentNamed 4} {period : CoherentNamed × GeometricApproximation}
  {denominator : Division.Prepared comparison.first}
  {corners : face.CornerSources (canonical := canonical) (comparison := comparison)
    (outputs := outputs) (period := period) (denominator := denominator)}
  {initial : canonical.TurnObservation (Lifted.zero canonical.positive) comparison outputs period denominator}
  {heads : VectorData CoherentNamed 3}

/-- Read the complete stored quotient vector with its same original physical heads and period channel. -/
def quotients (actual : face.CornerQuotients corners initial heads) :
    DependentVector fun position : Fin 3 => Division.Prepared.Quotient (heads position) comparison.first :=
  actual.1.val

/-- Every stored physical quotient retains the exact same supplied paid period preparation. -/
theorem preparation_eq (actual : face.CornerQuotients corners initial heads) (position : Fin 3) :
    (actual.quotients.get position).prepared = denominator := actual.1.property position

/-- Read the already-derived shared zero-reading witness of the same original zero observation. -/
def zero_reading (actual : face.CornerQuotients corners initial heads) :
    NamedEquivalent initial.reading.name (CoherentNamed.Coherence.exact 0).name := actual.2.1

/-- Read the stored physical-to-canonical comparison for the same original corner and completed quotient. -/
def reading_equivalent (actual : face.CornerQuotients corners initial heads) (position : Fin 3) :
    NamedEquivalent (actual.quotients.get position).output.name (corners.get position).reading.name :=
  actual.2.2.get position

/-- Materialize the same three completed physical quotient outputs as an ordered original-corner head bank. -/
def headBank (actual : face.CornerQuotients corners initial heads) : VectorData CoherentNamed 3 :=
  vectorOfFn fun position => (actual.quotients.get position).output

/-- Every materialized head reads the original completed quotient at that same bounded corner position. -/
theorem headBank_original (actual : face.CornerQuotients corners initial heads) (position : Fin 3) :
    actual.headBank position = (actual.quotients.get position).output := vectorOfFn_apply _ position

/-- The same physical corner quotient sum reads one half in its original face's own source units.

The materialized sum retains its actual three completed physical heads.
Their stored comparisons identify the same original canonical corners;
the supplied triangle cache already contains the genuine geometric
half-unit comparison of those three original observations.
-/
def half_reading (actual : face.CornerQuotients corners initial heads)
    (triangle : face.TriangleSources corners) (reading : CoherentNamed)
    (original : reading = CoherentNamed.add
      (CoherentNamed.add (actual.quotients.get 0).output (actual.quotients.get 1).output)
      (actual.quotients.get 2).output) :
    NamedEquivalent reading.name (CoherentNamed.Coherence.exact (1 / 2)).name := by
  let left := CoherentNamed.add (actual.quotients.get 0).output (actual.quotients.get 1).output
  let canonicalLeft := CoherentNamed.add (corners.get 0).reading (corners.get 1).reading
  have first := coherentAdd_respects (actual.quotients.get 0).output (corners.get 0).reading
    (actual.quotients.get 1).output (corners.get 1).reading
    (actual.reading_equivalent 0) (actual.reading_equivalent 1)
  have joined := coherentAdd_respects left canonicalLeft
    (actual.quotients.get 2).output (corners.get 2).reading first (actual.reading_equivalent 2)
  have half : NamedEquivalent (CoherentNamed.add canonicalLeft (corners.get 2).reading).name
      (CoherentNamed.Coherence.exact (1 / 2)).name :=
    Eq.ndrec (motive := fun value : CoherentNamed =>
      NamedEquivalent value.name (CoherentNamed.Coherence.exact (1 / 2)).name)
      triangle.half_unit triangle.reading_eq
  exact Eq.ndrec (motive := fun value : CoherentNamed =>
    NamedEquivalent value.name (CoherentNamed.Coherence.exact (1 / 2)).name)
    (joined.trans half) original.symm

/-- A physical corner reading retains its exact three-head sum and derived original triangle source unit.

The existing completed quotient and triangle banks remain indices. The
value is materialized once, with its exact sum equation and the genuine
half-unit comparison stored beside it.
-/
@[expose] def Reading (actual : face.CornerQuotients corners initial heads)
    (_triangle : face.TriangleSources corners) :=
  (value : CoherentNamed) ×
  {_meaning : NamedEquivalent value.name (CoherentNamed.Coherence.exact (1 / 2)).name //
    value = CoherentNamed.add
      (CoherentNamed.add (actual.quotients.get 0).output (actual.quotients.get 1).output)
      (actual.quotients.get 2).output}

/-- Materialize the same three original physical heads once and derive their source half-unit comparison. -/
def reading (actual : face.CornerQuotients corners initial heads) (triangle : face.TriangleSources corners) :
    actual.Reading triangle :=
  let values := actual.quotients
  let value := CoherentNamed.add (CoherentNamed.add (values.get 0).output (values.get 1).output)
    (values.get 2).output
  ⟨value, ⟨actual.half_reading triangle value rfl, rfl⟩⟩

namespace Reading

variable {actual : face.CornerQuotients corners initial heads} {triangle : face.TriangleSources corners}

/-- Read the same materialized physical corner-source sum without invoking an observer or source constructor. -/
def value (stored : actual.Reading triangle) : CoherentNamed := stored.1

/-- The stored reading is the exact ordered sum of the same three completed physical quotient heads. -/
theorem original (stored : actual.Reading triangle) :
    stored.value = CoherentNamed.add
      (CoherentNamed.add (actual.quotients.get 0).output (actual.quotients.get 1).output)
      (actual.quotients.get 2).output := stored.2.property

/-- Read the already-derived half-unit comparison of the same original physical corner sum. -/
def half_unit (stored : actual.Reading triangle) :
    NamedEquivalent stored.value.name (CoherentNamed.Coherence.exact (1 / 2)).name := stored.2.val

/-- A supplied literal head bank inherits the already-derived half unit of the same original reading.

The equality identifies the retained materialized bank, rather than a
source balance or a new observation. Scalar addition congruence transports
the original reading equation and its stored genuine half-unit comparison.
-/
def headBank_half (stored : actual.Reading triangle) (heads : VectorData CoherentNamed 3)
    (original : heads = actual.headBank) :
    NamedEquivalent (CoherentNamed.add (CoherentNamed.add (heads 0) (heads 1)) (heads 2)).name
      (CoherentNamed.Coherence.exact (1 / 2)).name := by
  have first := (congrArg (fun values : VectorData CoherentNamed 3 => values 0) original).trans
    (actual.headBank_original 0)
  have second := (congrArg (fun values : VectorData CoherentNamed 3 => values 1) original).trans
    (actual.headBank_original 1)
  have third := (congrArg (fun values : VectorData CoherentNamed 3 => values 2) original).trans
    (actual.headBank_original 2)
  have sumOriginal := congrArg₂ CoherentNamed.add (congrArg₂ CoherentNamed.add first second) third
  have readingOriginal := stored.original.trans sumOriginal.symm
  exact Eq.ndrec (motive := fun value : CoherentNamed =>
    NamedEquivalent value.name (CoherentNamed.Coherence.exact (1 / 2)).name)
    stored.half_unit readingOriginal

end Reading

end CornerQuotients

/-- Construct each original physical quotient once from its supplied head and already-paid face period.

The original head bank and genuine endpoint residuals are supplied. The
cache-adopting operation derives the readings from retained quarter
geometry; all resulting quotients share the same original preparation.
-/
def cornerQuotients (face : Face owner index data)
    {canonical : Diamond.Source data.form.determinant} {originalWord : List RefinementProgram}
    {comparison : RefinementProgram.OutputSumComparison originalWord canonical.word}
    {outputs : VectorData CoherentNamed 4} {period : CoherentNamed × GeometricApproximation}
    {denominator : Division.Prepared comparison.first}
    (corners : face.CornerSources (canonical := canonical) (comparison := comparison)
      (outputs := outputs) (period := period) (denominator := denominator))
    (initial : canonical.TurnObservation (Lifted.zero canonical.positive) comparison outputs period denominator)
    (form : Gram Rational)
    (diagonal : form.matrix = ⟨1, 0, 0, data.form.determinant⟩)
    (quarters : DependentVector fun entry : Fin 4 =>
      Path.Winding.Comparison (canonical.preparations.get entry).edge data.form.determinant)
    (periodProgram : CertifiedProgram.Program Diamond.Source.periodOperations)
    (period_original : periodProgram = canonical.periodProgram)
    (heads : VectorData CoherentNamed 3)
    (residuals : DependentVector fun position : Fin 3 => NamedEquivalent (heads position).name
      (CoherentNamed.add (Coherent.Additive.subtractName (corners.get position).endpoint.1 initial.endpoint.1)
        (CoherentNamed.mul (CoherentNamed.Coherence.exact 0) period.1)).name) :
    face.CornerQuotients corners initial heads := by
  let values : DependentVector fun position : Fin 3 => Division.Prepared.Quotient (heads position) comparison.first :=
    DependentVector.ofFn fun position => Division.Prepared.Quotient.quotient (heads position) denominator
  have shared (position : Fin 3) : (values.get position).prepared = denominator := by
    dsimp only [values]
    rewrite [DependentVector.ofFn_get]
    rfl
  let meanings := face.cornerQuotientOutputs corners initial form diagonal quarters periodProgram period_original
    heads values residuals
  exact ⟨⟨values, shared⟩, meanings⟩

section ConstructionReadback

variable (actual : face.CornerPartition position)
  (curve : {value : RationalCurve // value = face.cornerCurve position})
  (whole : Prepared (face.cornerCurve position) 0 1)
  (lower upper reciprocal : Rational) (block : Nat)
  (lower_original : lower = data.form.quadrance (face.triangle.edgeVectorAt position) *
    data.form.segmentLowerBound (face.triangle.edgeVectorAt position) (face.triangle.rightVectorAt position))
  (upper_original : upper = data.form.quadrance (face.triangle.edgeVectorAt position) *
    (data.form.quadrance (face.triangle.edgeVectorAt position) +
      data.form.quadrance (face.triangle.rightVectorAt position)))
  (reciprocal_original : reciprocal = upper⁻¹)
  (block_original : block = Purelib.Data.Rat.Geometric.Contraction.block lower upper)

/-- The actual cell constructor adopts the complete original restricted whole preparation literally. -/
theorem cornerCellProgramsOfBounds_physical (entry : Fin actual.count) :
    face.cornerCellPhysical position
      (face.cornerCellProgramsOfBounds position actual curve whole lower upper reciprocal block
        lower_original upper_original reciprocal_original block_original) entry =
      whole.restrict (Radial.cellAt actual entry).lower (Radial.cellAt actual entry).upper := by
  dsimp only [cornerCellPhysical, cornerCellProgramsOfBounds]
  apply Radial.CellPrograms.ofBounds_physical

end ConstructionReadback

end Purelib.Geometry.Surfaces.Triangulation.Face
