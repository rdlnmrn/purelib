module

import Purelib.Algebra.Quadratic.Pair.Parameter
public import Purelib.Geometry.Triangles.Metric.Sector.Observation.Parameter
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Turning.Composition
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Turning
import Purelib.Integration.Partition.Interval.Bisection
import Purelib.Integration.Program.Gaussian.Combination
import Purelib.RationalFunctions.Curve.Turning.HalfPlane.Sources.Cover
public import Purelib.RationalFunctions.Curve.Turning.HalfPlane
public import Purelib.RationalFunctions.Curve.Turning.HalfPlane.Sources.Cover.Chords
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Primitive.Path.Output
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Program
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Observation
public import Purelib.RationalFunctions.Curve.Turning.Program
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.List.Map
import Purelib.Data.Vector.Basic
import Purelib.Data.Vector.Dependent
import Purelib.LinearAlgebra.Coordinates2.Matrix
import Purelib.Geometry.Projective.Homography.Parameter
import Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions
import Purelib.Topology.Chain.PathBoundary
import Purelib.Integration.CertifiedProgram
import Purelib.Geometry.Rational.Plane.Turn.Path.Cover
import Purelib.Integration.Partition.Affine.Normalization
import Purelib.Data.Rat.Interval.Partition

/-!
# Physical source words and their canonical endpoint-period meaning

Genuine physical-source and chord constructor equations supply both local
admissions. Stored radial cell programs supply the remaining admissions.
The operation adopts three already-completed comparisons, retaining their
original heads, whole folds, path, independent scans and endpoint prefixes.
It composes those controllers without repeating any source or comparison
constructor. Its period coefficient is the original ordered scanner fold.
-/

public section

namespace Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared

open Purelib
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational.Plane
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.Polynomial.Dense.Rational.Bounds
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.Integration
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Coherent
open Purelib.Geometry.Rectangle (AxisPartition)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Projective.Homography
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.Topology.Chain
open Line.Radial.Diamond (Source)

section PhysicalWords

open Purelib.Geometry.Rational
open Purelib.Polynomial.Ascending.Rational
open Purelib.Polynomial.Ascending.Rational.Basic renaming CoefficientPolynomial → ScalarPolynomial
open Purelib.Data.Rat.Geometric

set_option genInjectivity false in
/-- Retained executable vertex map, radial chord curves, whole preparations and chord programs for a word. -/
structure RadialWordVerticesData (count : Nat) (Vertex : Type) where
  /-- The physical point map on abstract path vertices. -/
  point : Vertex → Canonical
  /-- The starting vertex of each indexed word occurrence. -/
  starts : Fin count → Vertex
  /-- The finishing vertex of each indexed word occurrence. -/
  finishes : Fin count → Vertex
  /-- The retained radial endpoint-segment curve vector. -/
  radialCurves : VectorData RationalCurve count
  /-- The retained unit-interval preparations for each radial chord curve. -/
  radialWhole : DependentVector fun index : Fin count => Prepared (radialCurves index) 0 1
  /-- The retained vector of whole-chord refinement programs. -/
  chordPrograms : VectorData RefinementProgram count

set_option genInjectivity false in
/-- Defining endpoint, line-segment and chord-program readback laws for `RadialWordVerticesData`. -/
structure RadialWordVerticesLaws {count : Nat} {Vertex : Type} (segments : Fin count → SegmentOccurrence)
    (data : RadialWordVerticesData count Vertex) : Prop where
  /-- Exact initial-endpoint agreement between each occurrence and its starting vertex. -/
  pointFirst_eq : ∀ index, (segments index).endpoints.firstPoint = data.point (data.starts index)
  /-- Exact terminal-endpoint agreement between each occurrence and its finishing vertex. -/
  pointLast_eq : ∀ index, (segments index).endpoints.lastPoint = data.point (data.finishes index)
  /-- Exact line-segment provenance for each retained radial curve. -/
  radialCurves_eq : ∀ index, data.radialCurves index =
    Line.segment (data.point (data.starts index)) (data.point (data.finishes index))
  /-- Exact readback identifying each chord program with the occurrence's target-side program. -/
  chordPrograms_eq : ∀ index, data.chordPrograms index = (segments index).programs.programs 1

set_option genInjectivity false in
/-- Retained vertex map, chord curves, whole preparations, scans and chord programs for a physical word. -/
structure RadialWordVertices {count : Nat} {Vertex : Type} (segments : Fin count → SegmentOccurrence) where
  /-- The retained executable vertex map, radial chord curves, preparations and chord programs. -/
  data : RadialWordVerticesData count Vertex
  /-- The defining endpoint, line-segment and chord-program readback laws. -/
  laws : RadialWordVerticesLaws segments data

namespace RadialWordVertices

/-- Read the physical point map on abstract path vertices. -/
abbrev point {count : Nat} {Vertex : Type} {segments : Fin count → SegmentOccurrence}
    (vertices : RadialWordVertices (Vertex := Vertex) segments) : Vertex → Canonical := vertices.data.point

/-- Read the starting vertex of each indexed word occurrence. -/
abbrev starts {count : Nat} {Vertex : Type} {segments : Fin count → SegmentOccurrence}
    (vertices : RadialWordVertices (Vertex := Vertex) segments) : Fin count → Vertex := vertices.data.starts

/-- Read the finishing vertex of each indexed word occurrence. -/
abbrev finishes {count : Nat} {Vertex : Type} {segments : Fin count → SegmentOccurrence}
    (vertices : RadialWordVertices (Vertex := Vertex) segments) : Fin count → Vertex := vertices.data.finishes

/-- Exact initial-endpoint agreement between each occurrence and its starting vertex. -/
theorem pointFirstOriginal {count : Nat} {Vertex : Type} {segments : Fin count → SegmentOccurrence}
    (vertices : RadialWordVertices (Vertex := Vertex) segments) :
    ∀ index, (segments index).endpoints.firstPoint = vertices.point (vertices.starts index) :=
  vertices.laws.pointFirst_eq

/-- Exact terminal-endpoint agreement between each occurrence and its finishing vertex. -/
theorem pointLastOriginal {count : Nat} {Vertex : Type} {segments : Fin count → SegmentOccurrence}
    (vertices : RadialWordVertices (Vertex := Vertex) segments) :
    ∀ index, (segments index).endpoints.lastPoint = vertices.point (vertices.finishes index) :=
  vertices.laws.pointLast_eq

/-- Read the retained radial endpoint-segment curve vector. -/
abbrev radialCurves {count : Nat} {Vertex : Type} {segments : Fin count → SegmentOccurrence}
    (vertices : RadialWordVertices (Vertex := Vertex) segments) : VectorData RationalCurve count :=
  vertices.data.radialCurves

/-- Exact line-segment provenance for each retained radial curve. -/
theorem radialCurvesOriginal {count : Nat} {Vertex : Type} {segments : Fin count → SegmentOccurrence}
    (vertices : RadialWordVertices (Vertex := Vertex) segments) :
    ∀ index, vertices.radialCurves index =
      Line.segment (vertices.point (vertices.starts index)) (vertices.point (vertices.finishes index)) :=
  vertices.laws.radialCurves_eq

/-- Read the retained unit-interval preparations for each radial chord curve. -/
abbrev radialWhole {count : Nat} {Vertex : Type} {segments : Fin count → SegmentOccurrence}
    (vertices : RadialWordVertices (Vertex := Vertex) segments) :
    DependentVector fun index : Fin count => Prepared (vertices.radialCurves index) 0 1 :=
  vertices.data.radialWhole

/-- Read the retained vector of whole-chord refinement programs. -/
abbrev chordPrograms {count : Nat} {Vertex : Type} {segments : Fin count → SegmentOccurrence}
    (vertices : RadialWordVertices (Vertex := Vertex) segments) : VectorData RefinementProgram count :=
  vertices.data.chordPrograms

/-- Exact readback identifying each chord program with the occurrence's target-side program. -/
theorem chordProgramsOriginal {count : Nat} {Vertex : Type} {segments : Fin count → SegmentOccurrence}
    (vertices : RadialWordVertices (Vertex := Vertex) segments) :
    ∀ index, vertices.chordPrograms index = (segments index).programs.programs 1 :=
  vertices.laws.chordPrograms_eq

end RadialWordVertices

set_option genInjectivity false in
/-- Retained radial axis partitions, cell-program banks, physical cell preparations and programs for a word. -/
structure RadialCellBank {count : Nat} {Vertex : Type} (point : Vertex → Canonical)
    (starts finishes : Fin count → Vertex) (radialCurves : VectorData RationalCurve count) where
  /-- The retained radial axis partitions on `[0, 1]` for each chord. -/
  radialPartitions : DependentVector fun index : Fin count =>
    AxisPartition 0 1 (Line.Radial.cuts (point (starts index)) (point (finishes index)))
  /-- The retained `CellPrograms` banks certifying each chord's radial partition cells. -/
  radialBanks : DependentVector fun index : Fin count =>
    Line.Radial.CellPrograms (radialCurves index) (point (starts index)) (point (finishes index)) 1
      (radialPartitions.get index)
  /-- The retained physical cell preparations for each radial partition cell. -/
  radialPhysical : DependentVector fun index : Fin count =>
    DependentVector fun cell : Fin (radialPartitions.get index).count =>
      Prepared (radialCurves index) (Line.Radial.cellAt (radialPartitions.get index) cell).lower
        (Line.Radial.cellAt (radialPartitions.get index) cell).upper
  /-- Exact readback identifying each physical cell preparation with its `CellPrograms` entry. -/
  radialPhysicalOriginal : ∀ index cell, (radialPhysical.get index).get cell =
    Line.Radial.CellPrograms.physical (radialBanks.get index) cell
  /-- The retained refinement programs for each radial partition cell. -/
  radialPrograms : DependentVector fun index : Fin count =>
    VectorData RefinementProgram (radialPartitions.get index).count
  /-- Exact readback identifying each radial cell program with its `CellPrograms` entry. -/
  radialProgramsOriginal : ∀ index cell, (radialPrograms.get index) cell =
    Line.Radial.CellPrograms.program (radialBanks.get index) cell

set_option genInjectivity false in
/-- Retained independent chord scans, homography matrices, affine restrictions, floors and projected preparations. -/
structure RadialProjectionBank {count : Nat} {Vertex : Type} {segments : Fin count → SegmentOccurrence}
    (vertices : RadialWordVertices (Vertex := Vertex) segments)
    (bank : RadialCellBank vertices.point vertices.starts vertices.finishes vertices.radialCurves) where
  /-- The retained independent winding scans for each radial chord curve. -/
  radialScans : DependentVector fun index : Fin count =>
    Turn.Path.Winding.Comparison (vertices.radialWhole.get index).edge 1
  /-- The retained radial parameter matrices for each partition cell. -/
  radialMatrices : DependentVector fun index : Fin count =>
    VectorData (Matrix2 Rational) (bank.radialPartitions.get index).count
  /-- The retained cell-restricted parameter matrices for each partition cell. -/
  radialRestricted : DependentVector fun index : Fin count =>
    VectorData (Matrix2 Rational) (bank.radialPartitions.get index).count
  /-- The retained positive denominator floors for each partition cell. -/
  radialMinimum : DependentVector fun index : Fin count =>
    VectorData Rational (bank.radialPartitions.get index).count
  /-- Exact radial parameter-matrix provenance for each partition cell. -/
  radialMatricesOriginal : ∀ index cell, (radialMatrices.get index) cell = Line.Radial.parameterMatrix
    (Line.Radial.quadrant (vertices.point (vertices.starts index)) (vertices.point (vertices.finishes index))
      (Line.Radial.cellAt (bank.radialPartitions.get index) cell))
    (vertices.point (vertices.starts index)) (vertices.point (vertices.finishes index))
  /-- Exact affine-restriction provenance for each cell matrix. -/
  radialRestrictedOriginal : ∀ index cell, (radialRestricted.get index) cell =
    Parameter.restrict ((radialMatrices.get index) cell)
      (Line.Radial.cellAt (bank.radialPartitions.get index) cell).lower
      (Line.Radial.cellAt (bank.radialPartitions.get index) cell).upper
  /-- Exact denominator-floor provenance for each partition cell. -/
  radialMinimumOriginal : ∀ index cell, (radialMinimum.get index) cell = Line.Radial.floor
    (Line.Radial.quadrant (vertices.point (vertices.starts index)) (vertices.point (vertices.finishes index))
      (Line.Radial.cellAt (bank.radialPartitions.get index) cell))
    (vertices.point (vertices.starts index)) (vertices.point (vertices.finishes index))
    (Line.Radial.cellAt (bank.radialPartitions.get index) cell)
  /-- The retained projected cell preparations for each radial partition cell. -/
  radialProjected : DependentVector fun index : Fin count =>
    DependentVector fun cell : Fin (bank.radialPartitions.get index).count =>
      Prepared (Line.Radial.project (vertices.radialCurves index) ((radialMatrices.get index) cell))
        (Line.Radial.cellAt (bank.radialPartitions.get index) cell).lower
        (Line.Radial.cellAt (bank.radialPartitions.get index) cell).upper

set_option genInjectivity false in
/-- Retained word index list, flattened radial cell inventory and complete output folds for a physical word. -/
structure WordFoldOutputs {count : Nat} {Vertex : Type} (segments : Fin count → SegmentOccurrence)
    (vertices : RadialWordVertices (Vertex := Vertex) segments)
    (bank : RadialCellBank vertices.point vertices.starts vertices.finishes vertices.radialCurves) where
  /-- The ordered list of occurrence indices forming the word. -/
  word : List (Fin count)
  /-- The retained complete source-side output fold. -/
  sourceOutput : CoherentNamed
  /-- The retained complete chord-side output fold. -/
  chordOutput : CoherentNamed
  /-- The retained complete radial-cell output fold. -/
  radialOutput : CoherentNamed
  /-- Exact source-word output-fold provenance. -/
  sourceOutputOriginal : sourceOutput = RefinementProgram.outputSum
    (word.map (fun index => (segments index).programs.programs 0))
  /-- Exact chord-word output-fold provenance. -/
  chordOutputOriginal : chordOutput = RefinementProgram.outputSum
    (word.map (fun index => (segments index).programs.programs 1))
  /-- The flattened list of radial cell occurrences along the word. -/
  radialOccurrences : List (Source.Primitive.CellOccurrence bank.radialPartitions)
  /-- Exact radial word-cell inventory readback. -/
  radialInventory : radialOccurrences = Source.Primitive.wordCells bank.radialPartitions word
  /-- Exact radial-cell output-fold provenance. -/
  radialOutputOriginal : radialOutput = RefinementProgram.outputSum
    (radialOccurrences.map (fun occurrence => (bank.radialPrograms.get occurrence.1) occurrence.2))

set_option genInjectivity false in
/-- Retained executable chord/radial head banks, row lists and whole geometric folds for a physical word. -/
structure WordFoldHeadsData {count : Nat} {Vertex : Type} {segments : Fin count → SegmentOccurrence}
    (vertices : RadialWordVertices (Vertex := Vertex) segments)
    (bank : RadialCellBank vertices.point vertices.starts vertices.finishes vertices.radialCurves) where
  /-- The retained chord-program output head vector. -/
  chordHeads : VectorData CoherentNamed count
  /-- The retained radial-cell output head table. -/
  radialHeads : DependentVector fun index : Fin count =>
    VectorData CoherentNamed (bank.radialPartitions.get index).count
  /-- The retained per-chord list of radial cell programs. -/
  radialRows : VectorData (List RefinementProgram) count
  /-- The retained whole geometric fold of the chord word. -/
  chordGeometric : GeometricApproximation
  /-- The retained whole geometric fold of the radial cell word. -/
  radialGeometric : GeometricApproximation

set_option genInjectivity false in
/-- Defining head, row-list and geometric-fold readback laws for `WordFoldHeadsData`. -/
structure WordFoldHeadsLaws {count : Nat} {Vertex : Type} {segments : Fin count → SegmentOccurrence}
    (vertices : RadialWordVertices (Vertex := Vertex) segments)
    (bank : RadialCellBank vertices.point vertices.starts vertices.finishes vertices.radialCurves)
    (folds : WordFoldOutputs segments vertices bank) (data : WordFoldHeadsData vertices bank) : Prop where
  /-- Exact chord-head readbacks. -/
  chordHeads_eq : ∀ index, data.chordHeads index = (vertices.chordPrograms index).output
  /-- Exact radial-head readbacks. -/
  radialHeads_eq : ∀ index cell,
    (data.radialHeads.get index) cell = ((bank.radialPrograms.get index) cell).output
  /-- Exact radial-row list readbacks. -/
  radialRows_eq : ∀ index, data.radialRows index = List.ofFn (fun cell => (bank.radialPrograms.get index) cell)
  /-- Exact chord-word geometric-fold provenance. -/
  chordGeometric_eq : data.chordGeometric = RefinementProgram.geometricSum (folds.word.map vertices.chordPrograms)
  /-- Exact radial-cell geometric-fold provenance. -/
  radialGeometric_eq : data.radialGeometric = RefinementProgram.geometricSum
    (folds.radialOccurrences.map (fun occurrence => (bank.radialPrograms.get occurrence.1) occurrence.2))

set_option genInjectivity false in
/-- Retained chord/radial head banks, row lists and whole geometric folds for a physical word. -/
structure WordFoldHeads {count : Nat} {Vertex : Type} {segments : Fin count → SegmentOccurrence}
    (vertices : RadialWordVertices (Vertex := Vertex) segments)
    (bank : RadialCellBank vertices.point vertices.starts vertices.finishes vertices.radialCurves)
    (folds : WordFoldOutputs segments vertices bank) where
  /-- The retained executable head banks, row lists and whole geometric folds. -/
  data : WordFoldHeadsData vertices bank
  /-- The defining head, row-list and geometric-fold readback laws. -/
  laws : WordFoldHeadsLaws vertices bank folds data

namespace WordFoldHeads

/-- Read the retained chord-program output head vector. -/
abbrev chordHeads {count : Nat} {Vertex : Type} {segments : Fin count → SegmentOccurrence}
    {vertices : RadialWordVertices (Vertex := Vertex) segments}
    {bank : RadialCellBank vertices.point vertices.starts vertices.finishes vertices.radialCurves}
    {folds : WordFoldOutputs segments vertices bank} (heads : WordFoldHeads vertices bank folds) :
    VectorData CoherentNamed count := heads.data.chordHeads

/-- Exact chord-head readbacks. -/
theorem chordHeadsOriginal {count : Nat} {Vertex : Type} {segments : Fin count → SegmentOccurrence}
    {vertices : RadialWordVertices (Vertex := Vertex) segments}
    {bank : RadialCellBank vertices.point vertices.starts vertices.finishes vertices.radialCurves}
    {folds : WordFoldOutputs segments vertices bank} (heads : WordFoldHeads vertices bank folds) :
    ∀ index, heads.chordHeads index = (vertices.chordPrograms index).output := heads.laws.chordHeads_eq

/-- Read the retained radial-cell output head table. -/
abbrev radialHeads {count : Nat} {Vertex : Type} {segments : Fin count → SegmentOccurrence}
    {vertices : RadialWordVertices (Vertex := Vertex) segments}
    {bank : RadialCellBank vertices.point vertices.starts vertices.finishes vertices.radialCurves}
    {folds : WordFoldOutputs segments vertices bank} (heads : WordFoldHeads vertices bank folds) :
    DependentVector fun index : Fin count => VectorData CoherentNamed (bank.radialPartitions.get index).count :=
  heads.data.radialHeads

/-- Exact radial-head readbacks. -/
theorem radialHeadsOriginal {count : Nat} {Vertex : Type} {segments : Fin count → SegmentOccurrence}
    {vertices : RadialWordVertices (Vertex := Vertex) segments}
    {bank : RadialCellBank vertices.point vertices.starts vertices.finishes vertices.radialCurves}
    {folds : WordFoldOutputs segments vertices bank} (heads : WordFoldHeads vertices bank folds) :
    ∀ index cell, (heads.radialHeads.get index) cell = ((bank.radialPrograms.get index) cell).output :=
  heads.laws.radialHeads_eq

/-- Read the retained per-chord list of radial cell programs. -/
abbrev radialRows {count : Nat} {Vertex : Type} {segments : Fin count → SegmentOccurrence}
    {vertices : RadialWordVertices (Vertex := Vertex) segments}
    {bank : RadialCellBank vertices.point vertices.starts vertices.finishes vertices.radialCurves}
    {folds : WordFoldOutputs segments vertices bank} (heads : WordFoldHeads vertices bank folds) :
    VectorData (List RefinementProgram) count := heads.data.radialRows

/-- Exact radial-row list readbacks. -/
theorem radialRowsOriginal {count : Nat} {Vertex : Type} {segments : Fin count → SegmentOccurrence}
    {vertices : RadialWordVertices (Vertex := Vertex) segments}
    {bank : RadialCellBank vertices.point vertices.starts vertices.finishes vertices.radialCurves}
    {folds : WordFoldOutputs segments vertices bank} (heads : WordFoldHeads vertices bank folds) :
    ∀ index, heads.radialRows index = List.ofFn (fun cell => (bank.radialPrograms.get index) cell) :=
  heads.laws.radialRows_eq

/-- Read the retained whole geometric fold of the chord word. -/
abbrev chordGeometric {count : Nat} {Vertex : Type} {segments : Fin count → SegmentOccurrence}
    {vertices : RadialWordVertices (Vertex := Vertex) segments}
    {bank : RadialCellBank vertices.point vertices.starts vertices.finishes vertices.radialCurves}
    {folds : WordFoldOutputs segments vertices bank} (heads : WordFoldHeads vertices bank folds) :
    GeometricApproximation := heads.data.chordGeometric

/-- Read the retained whole geometric fold of the radial cell word. -/
abbrev radialGeometric {count : Nat} {Vertex : Type} {segments : Fin count → SegmentOccurrence}
    {vertices : RadialWordVertices (Vertex := Vertex) segments}
    {bank : RadialCellBank vertices.point vertices.starts vertices.finishes vertices.radialCurves}
    {folds : WordFoldOutputs segments vertices bank} (heads : WordFoldHeads vertices bank folds) :
    GeometricApproximation := heads.data.radialGeometric

/-- Exact chord-word geometric-fold provenance. -/
theorem chordGeometricOriginal {count : Nat} {Vertex : Type} {segments : Fin count → SegmentOccurrence}
    {vertices : RadialWordVertices (Vertex := Vertex) segments}
    {bank : RadialCellBank vertices.point vertices.starts vertices.finishes vertices.radialCurves}
    {folds : WordFoldOutputs segments vertices bank} (heads : WordFoldHeads vertices bank folds) :
    heads.chordGeometric = RefinementProgram.geometricSum (folds.word.map vertices.chordPrograms) :=
  heads.laws.chordGeometric_eq

/-- Exact radial-cell geometric-fold provenance. -/
theorem radialGeometricOriginal {count : Nat} {Vertex : Type} {segments : Fin count → SegmentOccurrence}
    {vertices : RadialWordVertices (Vertex := Vertex) segments}
    {bank : RadialCellBank vertices.point vertices.starts vertices.finishes vertices.radialCurves}
    {folds : WordFoldOutputs segments vertices bank} (heads : WordFoldHeads vertices bank folds) :
    heads.radialGeometric = RefinementProgram.geometricSum
      (folds.radialOccurrences.map (fun occurrence => (bank.radialPrograms.get occurrence.1) occurrence.2)) :=
  heads.laws.radialGeometric_eq

end WordFoldHeads

set_option genInjectivity false in
/-- Retained unit-parameter canonical diamond source, period program and quarter output heads. -/
structure CanonicalPeriodSource where
  /-- The retained unit-parameter canonical diamond source. -/
  canonical : Source 1
  /-- The retained certified canonical period program. -/
  period : CertifiedProgram.Program Source.periodOperations
  /-- Exact period-program provenance on the canonical source. -/
  periodOriginal : period = canonical.periodProgram
  /-- The retained four quarter-program output heads. -/
  quarterHeads : VectorData CoherentNamed 4
  /-- Exact quarter-head readbacks on the canonical source. -/
  quarterHeadsOriginal : ∀ index, quarterHeads index = (canonical.programs index).output

set_option genInjectivity false in
/-- Nonzero endpoint evidence and normalized-pair readback laws for `CanonicalPathEndpoints`. -/
structure CanonicalPathEndpointLaws {count : Nat} {Vertex : Type} {segments : Fin count → SegmentOccurrence}
    (vertices : RadialWordVertices (Vertex := Vertex) segments) (firstVertex lastVertex : Vertex)
    (firstPhase lastPhase : Turn.Direction 1) : Type where
  /-- Nonzero evidence for the physical initial endpoint. -/
  firstNonzero : (⟨(vertices.point firstVertex).re, (vertices.point firstVertex).im⟩ : Pair Rational 1) ≠ 0
  /-- Nonzero evidence for the physical terminal endpoint. -/
  lastNonzero : (⟨(vertices.point lastVertex).re, (vertices.point lastVertex).im⟩ : Pair Rational 1) ≠ 0
  /-- Exact normalized-pair readback for the initial phase. -/
  firstOriginal : firstPhase.value = Turn.Direction.normalizedPair
    ⟨(vertices.point firstVertex).re, (vertices.point firstVertex).im⟩
  /-- Exact normalized-pair readback for the terminal phase. -/
  lastOriginal : lastPhase.value = Turn.Direction.normalizedPair
    ⟨(vertices.point lastVertex).re, (vertices.point lastVertex).im⟩

set_option genInjectivity false in
/-- Retained path-endpoint incidence, normalized directions, prefixes and nonzero evidence for a word. -/
structure CanonicalPathEndpoints {count : Nat} {Vertex : Type} {segments : Fin count → SegmentOccurrence}
    (vertices : RadialWordVertices (Vertex := Vertex) segments)
    {bank : RadialCellBank vertices.point vertices.starts vertices.finishes vertices.radialCurves}
    (folds : WordFoldOutputs segments vertices bank) (canonical : Source 1) where
  /-- The initial abstract path vertex. -/
  firstVertex : Vertex
  /-- The terminal abstract path vertex. -/
  lastVertex : Vertex
  /-- Path-endpoint incidence along the word from `firstVertex` to `lastVertex`. -/
  path : PathBoundary.PathEndpoints vertices.starts vertices.finishes folds.word firstVertex lastVertex
  /-- The retained normalized direction at the initial endpoint. -/
  firstPhase : Turn.Direction 1
  /-- The retained normalized direction at the terminal endpoint. -/
  lastPhase : Turn.Direction 1
  /-- The retained canonical endpoint prefix at the initial direction. -/
  initial : Source.Endpoint.Prefix canonical firstPhase
  /-- The retained canonical endpoint prefix at the terminal direction. -/
  terminal : Source.Endpoint.Prefix canonical lastPhase
  /-- Nonzero evidence and normalized-pair readbacks for both physical endpoints. -/
  laws : CanonicalPathEndpointLaws vertices firstVertex lastVertex firstPhase lastPhase

namespace CanonicalPathEndpoints

/-- Nonzero evidence for the physical initial endpoint. -/
theorem firstNonzero {count : Nat} {Vertex : Type} {segments : Fin count → SegmentOccurrence}
    {vertices : RadialWordVertices (Vertex := Vertex) segments}
    {bank : RadialCellBank vertices.point vertices.starts vertices.finishes vertices.radialCurves}
    {folds : WordFoldOutputs segments vertices bank} {canonical : Source 1}
    (endpoints : CanonicalPathEndpoints vertices folds canonical) :
    (⟨(vertices.point endpoints.firstVertex).re, (vertices.point endpoints.firstVertex).im⟩ : Pair Rational 1) ≠ 0 :=
  endpoints.laws.firstNonzero

/-- Nonzero evidence for the physical terminal endpoint. -/
theorem lastNonzero {count : Nat} {Vertex : Type} {segments : Fin count → SegmentOccurrence}
    {vertices : RadialWordVertices (Vertex := Vertex) segments}
    {bank : RadialCellBank vertices.point vertices.starts vertices.finishes vertices.radialCurves}
    {folds : WordFoldOutputs segments vertices bank} {canonical : Source 1}
    (endpoints : CanonicalPathEndpoints vertices folds canonical) :
    (⟨(vertices.point endpoints.lastVertex).re, (vertices.point endpoints.lastVertex).im⟩ : Pair Rational 1) ≠ 0 :=
  endpoints.laws.lastNonzero

/-- Exact normalized-pair readback for the initial phase. -/
theorem firstOriginal {count : Nat} {Vertex : Type} {segments : Fin count → SegmentOccurrence}
    {vertices : RadialWordVertices (Vertex := Vertex) segments}
    {bank : RadialCellBank vertices.point vertices.starts vertices.finishes vertices.radialCurves}
    {folds : WordFoldOutputs segments vertices bank} {canonical : Source 1}
    (endpoints : CanonicalPathEndpoints vertices folds canonical) :
    endpoints.firstPhase.value = Turn.Direction.normalizedPair
      ⟨(vertices.point endpoints.firstVertex).re, (vertices.point endpoints.firstVertex).im⟩ :=
  endpoints.laws.firstOriginal

/-- Exact normalized-pair readback for the terminal phase. -/
theorem lastOriginal {count : Nat} {Vertex : Type} {segments : Fin count → SegmentOccurrence}
    {vertices : RadialWordVertices (Vertex := Vertex) segments}
    {bank : RadialCellBank vertices.point vertices.starts vertices.finishes vertices.radialCurves}
    {folds : WordFoldOutputs segments vertices bank} {canonical : Source 1}
    (endpoints : CanonicalPathEndpoints vertices folds canonical) :
    endpoints.lastPhase.value = Turn.Direction.normalizedPair
      ⟨(vertices.point endpoints.lastVertex).re, (vertices.point endpoints.lastVertex).im⟩ :=
  endpoints.laws.lastOriginal

end CanonicalPathEndpoints

set_option genInjectivity false in
/-- Retained executable raw endpoint/period geometric folds and assembled endpoint fold pairs. -/
structure CanonicalPrefixGeometricData where
  /-- The retained raw output and geometric fold for the initial endpoint prefix. -/
  firstRaw : CoherentNamed × GeometricApproximation
  /-- The retained raw output and geometric fold for the terminal endpoint prefix. -/
  lastRaw : CoherentNamed × GeometricApproximation
  /-- The retained output and geometric fold for the canonical period word. -/
  periodFold : CoherentNamed × GeometricApproximation
  /-- The assembled initial endpoint fold pair. -/
  firstFold : CoherentNamed × GeometricApproximation
  /-- The assembled terminal endpoint fold pair. -/
  lastFold : CoherentNamed × GeometricApproximation

set_option genInjectivity false in
/-- Defining raw geometric-sum and assembled-fold readback laws for `CanonicalPrefixGeometricData`. -/
structure CanonicalPrefixGeometricLaws {canonical : Source 1} {firstPhase lastPhase : Turn.Direction 1}
    (initial : Source.Endpoint.Prefix canonical firstPhase)
    (terminal : Source.Endpoint.Prefix canonical lastPhase) (data : CanonicalPrefixGeometricData) : Prop where
  /-- Exact geometric-sum readback for the initial raw prefix. -/
  firstRaw_eq : data.firstRaw.2 = RefinementProgram.geometricSum
    ((Source.Endpoint.occurrences initial.quadrant).map (Source.Endpoint.program canonical initial.program))
  /-- Exact geometric-sum readback for the terminal raw prefix. -/
  lastRaw_eq : data.lastRaw.2 = RefinementProgram.geometricSum
    ((Source.Endpoint.occurrences terminal.quadrant).map (Source.Endpoint.program canonical terminal.program))
  /-- Exact geometric-sum readback for the canonical period word. -/
  periodGeometric_eq : data.periodFold.2 = RefinementProgram.geometricSum canonical.word
  /-- Exact assembled-fold readback for the initial endpoint. -/
  firstFold_eq : data.firstFold =
    Source.Endpoint.ofFolds initial.quadrant initial.time data.firstRaw data.periodFold
  /-- Exact assembled-fold readback for the terminal endpoint. -/
  lastFold_eq : data.lastFold =
    Source.Endpoint.ofFolds terminal.quadrant terminal.time data.lastRaw data.periodFold

set_option genInjectivity false in
/-- Retained raw endpoint/period geometric folds and assembled endpoint fold pairs. -/
structure CanonicalPrefixGeometric {canonical : Source 1} {firstPhase lastPhase : Turn.Direction 1}
    (initial : Source.Endpoint.Prefix canonical firstPhase)
    (terminal : Source.Endpoint.Prefix canonical lastPhase) where
  /-- The retained executable raw and assembled endpoint/period geometric folds. -/
  data : CanonicalPrefixGeometricData
  /-- The defining geometric-sum and assembled-fold readback laws. -/
  laws : CanonicalPrefixGeometricLaws initial terminal data

namespace CanonicalPrefixGeometric

/-- Read the retained raw output and geometric fold for the initial endpoint prefix. -/
abbrev firstRaw {canonical : Source 1} {firstPhase lastPhase : Turn.Direction 1}
    {initial : Source.Endpoint.Prefix canonical firstPhase}
    {terminal : Source.Endpoint.Prefix canonical lastPhase}
    (geometric : CanonicalPrefixGeometric initial terminal) : CoherentNamed × GeometricApproximation :=
  geometric.data.firstRaw

/-- Read the retained raw output and geometric fold for the terminal endpoint prefix. -/
abbrev lastRaw {canonical : Source 1} {firstPhase lastPhase : Turn.Direction 1}
    {initial : Source.Endpoint.Prefix canonical firstPhase}
    {terminal : Source.Endpoint.Prefix canonical lastPhase}
    (geometric : CanonicalPrefixGeometric initial terminal) : CoherentNamed × GeometricApproximation :=
  geometric.data.lastRaw

/-- Read the retained output and geometric fold for the canonical period word. -/
abbrev periodFold {canonical : Source 1} {firstPhase lastPhase : Turn.Direction 1}
    {initial : Source.Endpoint.Prefix canonical firstPhase}
    {terminal : Source.Endpoint.Prefix canonical lastPhase}
    (geometric : CanonicalPrefixGeometric initial terminal) : CoherentNamed × GeometricApproximation :=
  geometric.data.periodFold

/-- Read the assembled initial endpoint fold pair. -/
abbrev firstFold {canonical : Source 1} {firstPhase lastPhase : Turn.Direction 1}
    {initial : Source.Endpoint.Prefix canonical firstPhase}
    {terminal : Source.Endpoint.Prefix canonical lastPhase}
    (geometric : CanonicalPrefixGeometric initial terminal) : CoherentNamed × GeometricApproximation :=
  geometric.data.firstFold

/-- Read the assembled terminal endpoint fold pair. -/
abbrev lastFold {canonical : Source 1} {firstPhase lastPhase : Turn.Direction 1}
    {initial : Source.Endpoint.Prefix canonical firstPhase}
    {terminal : Source.Endpoint.Prefix canonical lastPhase}
    (geometric : CanonicalPrefixGeometric initial terminal) : CoherentNamed × GeometricApproximation :=
  geometric.data.lastFold

/-- Exact geometric-sum readback for the initial raw prefix. -/
theorem firstRawOriginal {canonical : Source 1} {firstPhase lastPhase : Turn.Direction 1}
    {initial : Source.Endpoint.Prefix canonical firstPhase}
    {terminal : Source.Endpoint.Prefix canonical lastPhase}
    (geometric : CanonicalPrefixGeometric initial terminal) :
    geometric.firstRaw.2 = RefinementProgram.geometricSum
      ((Source.Endpoint.occurrences initial.quadrant).map (Source.Endpoint.program canonical initial.program)) :=
  geometric.laws.firstRaw_eq

/-- Exact geometric-sum readback for the terminal raw prefix. -/
theorem lastRawOriginal {canonical : Source 1} {firstPhase lastPhase : Turn.Direction 1}
    {initial : Source.Endpoint.Prefix canonical firstPhase}
    {terminal : Source.Endpoint.Prefix canonical lastPhase}
    (geometric : CanonicalPrefixGeometric initial terminal) :
    geometric.lastRaw.2 = RefinementProgram.geometricSum
      ((Source.Endpoint.occurrences terminal.quadrant).map (Source.Endpoint.program canonical terminal.program)) :=
  geometric.laws.lastRaw_eq

/-- Exact geometric-sum readback for the canonical period word. -/
theorem periodGeometricOriginal {canonical : Source 1} {firstPhase lastPhase : Turn.Direction 1}
    {initial : Source.Endpoint.Prefix canonical firstPhase}
    {terminal : Source.Endpoint.Prefix canonical lastPhase}
    (geometric : CanonicalPrefixGeometric initial terminal) :
    geometric.periodFold.2 = RefinementProgram.geometricSum canonical.word :=
  geometric.laws.periodGeometric_eq

/-- Exact assembled-fold readback for the initial endpoint. -/
theorem firstFoldOriginal {canonical : Source 1} {firstPhase lastPhase : Turn.Direction 1}
    {initial : Source.Endpoint.Prefix canonical firstPhase}
    {terminal : Source.Endpoint.Prefix canonical lastPhase}
    (geometric : CanonicalPrefixGeometric initial terminal) :
    geometric.firstFold =
      Source.Endpoint.ofFolds initial.quadrant initial.time geometric.firstRaw geometric.periodFold :=
  geometric.laws.firstFold_eq

/-- Exact assembled-fold readback for the terminal endpoint. -/
theorem lastFoldOriginal {canonical : Source 1} {firstPhase lastPhase : Turn.Direction 1}
    {initial : Source.Endpoint.Prefix canonical firstPhase}
    {terminal : Source.Endpoint.Prefix canonical lastPhase}
    (geometric : CanonicalPrefixGeometric initial terminal) :
    geometric.lastFold =
      Source.Endpoint.ofFolds terminal.quadrant terminal.time geometric.lastRaw geometric.periodFold :=
  geometric.laws.lastFold_eq

end CanonicalPrefixGeometric

set_option genInjectivity false in
/-- Retained endpoint prefix head outputs and raw/period output-sum readbacks. -/
structure CanonicalPrefixOutputs {canonical : Source 1} {firstPhase lastPhase : Turn.Direction 1}
    {initial : Source.Endpoint.Prefix canonical firstPhase}
    {terminal : Source.Endpoint.Prefix canonical lastPhase}
    (geometric : CanonicalPrefixGeometric initial terminal) where
  /-- The retained output head of the initial endpoint prefix program. -/
  firstHead : CoherentNamed
  /-- The retained output head of the terminal endpoint prefix program. -/
  lastHead : CoherentNamed
  /-- Exact initial prefix-head readback. -/
  firstHeadOriginal : firstHead = initial.program.output
  /-- Exact terminal prefix-head readback. -/
  lastHeadOriginal : lastHead = terminal.program.output
  /-- Exact output-sum readback for the initial raw prefix. -/
  firstRawOutput : geometric.firstRaw.1 = RefinementProgram.outputSum
    ((Source.Endpoint.occurrences initial.quadrant).map (Source.Endpoint.program canonical initial.program))
  /-- Exact output-sum readback for the terminal raw prefix. -/
  lastRawOutput : geometric.lastRaw.1 = RefinementProgram.outputSum
    ((Source.Endpoint.occurrences terminal.quadrant).map (Source.Endpoint.program canonical terminal.program))
  /-- Exact output-sum readback for the canonical period word. -/
  periodOutputOriginal : geometric.periodFold.1 = RefinementProgram.outputSum canonical.word

set_option genInjectivity false in
/-- Bundled canonical period source, path endpoints, prefix geometric folds and prefix outputs. -/
structure CanonicalEndpointContext {count : Nat} {Vertex : Type} {segments : Fin count → SegmentOccurrence}
    (vertices : RadialWordVertices (Vertex := Vertex) segments)
    {bank : RadialCellBank vertices.point vertices.starts vertices.finishes vertices.radialCurves}
    (folds : WordFoldOutputs segments vertices bank) where
  /-- The retained canonical period source and quarter heads. -/
  periodSource : CanonicalPeriodSource
  /-- The retained path-endpoint incidence, phases and endpoint prefixes. -/
  endpoints : CanonicalPathEndpoints vertices folds periodSource.canonical
  /-- The retained raw and assembled endpoint/period geometric folds. -/
  geometric : CanonicalPrefixGeometric endpoints.initial endpoints.terminal
  /-- The retained endpoint prefix head outputs and output-sum readbacks. -/
  outputs : CanonicalPrefixOutputs geometric

variable {count : Nat} {Vertex : Type} (segments : Fin count → SegmentOccurrence)
variable (readbacks : ∀ index,
  SegmentOccurrenceCellReadback (segments index).charts (segments index).laws (segments index).endpoints)
variable (sources : ∀ index, SegmentOccurrenceSourceBundle
  (segments index).charts (segments index).laws (segments index).endpoints (segments index).programs)
variable (vertices : RadialWordVertices (Vertex := Vertex) segments)
variable (bank : RadialCellBank vertices.point vertices.starts vertices.finishes vertices.radialCurves)

include sources in
/-- Genuine original chord constructors admit the same independently prepared physical chord bank.

Only scalar curve and endpoint equations transport the coefficients. The
original source, chord preparations and materialized programs stay distinct
retained inputs; no admission or source comparison is assumed.
-/
theorem canonicalChordAdmissions (index : Fin count) :
    (vertices.chordPrograms index).Admits ((vertices.radialWhole.get index).turningCoefficient 1) := by
  let entry := segments index
  let chordSrc := (sources index).chordSource
  rewrite [vertices.chordProgramsOriginal index]
  have actual := halfPlane_segment_program_admitted (entry.charts.preparations 0) entry.endpoints.cell
    chordSrc.core chordSrc.bounds chordSrc.caches (entry.programs.programs 1) chordSrc.programOriginal
  have sameCurve : entry.charts.curves 1 = vertices.radialCurves index :=
    entry.endpoints.chord_original.trans ((congrArg₂ Line.segment (vertices.pointFirstOriginal index)
      (vertices.pointLastOriginal index)).trans (vertices.radialCurvesOriginal index).symm)
  exact actual.congr (fun time _ _ => chordSrc.chord.turningCoefficient_congr
    (vertices.radialWhole.get index) sameCurve rfl rfl 1 time)

/-- Each retained radial program admits its same saved physical cell preparation.

The two supplied views are tied entrywise to the original CellPrograms
bank. Transport uses those exact original equations and reads its retained
admission certificate; it constructs no program, preparation or model.
-/
theorem canonicalCellAdmissions {count : Nat} {Vertex : Type} {point : Vertex → Canonical}
    {starts finishes : Fin count → Vertex} {radialCurves : VectorData RationalCurve count}
    (bank : RadialCellBank point starts finishes radialCurves)
    (index : Fin count) (cell : Fin (bank.radialPartitions.get index).count) :
    ((bank.radialPrograms.get index) cell).Admits
      (((bank.radialPhysical.get index).get cell).turningCoefficient 1) := by
  rewrite [bank.radialProgramsOriginal index cell, bank.radialPhysicalOriginal index cell]
  exact Line.Radial.CellPrograms.admitted (bank.radialBanks.get index) cell

variable (folds : WordFoldOutputs segments vertices bank)

/-- The same supplied chord fold retains its genuine whole-program vector provenance. -/
theorem canonicalChordOutputOriginal :
    folds.chordOutput = RefinementProgram.outputSum (folds.word.map vertices.chordPrograms) := by
  apply folds.chordOutputOriginal.trans
  apply congrArg RefinementProgram.outputSum
  apply Data.List.Map.map_congr_left
  intro index _
  exact (vertices.chordProgramsOriginal index).symm

set_option genInjectivity false in
/-- Retained completed source, radial and canonical stage comparisons with radial/canonical constructor provenance. -/
structure PhysicalWordComparisons {count : Nat} {Vertex : Type} (segments : Fin count → SegmentOccurrence)
    (sources : ∀ index, SegmentOccurrenceSourceBundle
      (segments index).charts (segments index).laws (segments index).endpoints (segments index).programs)
    (vertices : RadialWordVertices (Vertex := Vertex) segments)
    (bank : RadialCellBank vertices.point vertices.starts vertices.finishes vertices.radialCurves)
    (projections : RadialProjectionBank vertices bank) (folds : WordFoldOutputs segments vertices bank)
    (heads : WordFoldHeads vertices bank folds)
    (endpointContext : CanonicalEndpointContext vertices folds) where
  /-- The retained completed source-to-chord output-sum comparison. -/
  sourceComparison : RefinementProgram.OutputSumComparison
    (folds.word.map (fun index => (segments index).programs.programs 0))
    (folds.word.map (fun index => (segments index).programs.programs 1))
  /-- The retained completed chord-to-radial output-sum comparison. -/
  radialComparison : RefinementProgram.OutputSumComparison (folds.word.map vertices.chordPrograms)
    (folds.radialOccurrences.map (fun occurrence => (bank.radialPrograms.get occurrence.1) occurrence.2))
  /-- Exact constructor provenance identifying `radialComparison` with `partition_word_compare`. -/
  radialComparisonOriginal : radialComparison = partition_word_compare vertices.radialCurves
    (fun index => Line.Radial.cuts (vertices.point (vertices.starts index)) (vertices.point (vertices.finishes index)))
    bank.radialPartitions (fun index => Line.Radial.cellAt (bank.radialPartitions.get index)) (fun _ _ => rfl)
    vertices.radialWhole bank.radialPhysical vertices.chordPrograms bank.radialPrograms 1
    (canonicalChordAdmissions segments sources vertices) (canonicalCellAdmissions bank)
    heads.radialRows heads.radialRowsOriginal folds.word folds.radialOccurrences
    (folds.radialInventory.trans (Source.Primitive.wordCells_eq _ _))
    heads.chordHeads heads.chordHeadsOriginal heads.radialHeads heads.radialHeadsOriginal
    folds.chordOutput folds.radialOutput heads.chordGeometric heads.radialGeometric
    (canonicalChordOutputOriginal segments vertices bank folds) folds.radialOutputOriginal
    heads.chordGeometricOriginal heads.radialGeometricOriginal
  /-- The retained completed radial-to-canonical named equivalence. -/
  canonicalComparison : NamedEquivalent folds.radialOutput.name
    (CoherentNamed.add
      (Additive.subtractName endpointContext.geometric.lastFold.1 endpointContext.geometric.firstFold.1)
      (CoherentNamed.mul (CoherentNamed.Coherence.exact
        (Source.Primitive.wordCrossings projections.radialScans folds.word : Canonical))
        endpointContext.geometric.periodFold.1)).name
  /-- Exact constructor provenance identifying `canonicalComparison` with `word_output_equivalent_of_prefixes`. -/
  canonicalComparisonOriginal : canonicalComparison =
    Source.Primitive.word_output_equivalent_of_prefixes
      endpointContext.periodSource.canonical endpointContext.periodSource.period
      endpointContext.periodSource.periodOriginal
      vertices.point vertices.starts vertices.finishes vertices.radialCurves vertices.radialCurvesOriginal
      vertices.radialWhole projections.radialScans bank.radialPartitions
      projections.radialMatrices projections.radialRestricted projections.radialMinimum
      projections.radialMatricesOriginal projections.radialRestrictedOriginal projections.radialMinimumOriginal
      bank.radialPhysical projections.radialProjected bank.radialPrograms (canonicalCellAdmissions bank)
      endpointContext.endpoints.path
      folds.radialOccurrences folds.radialInventory heads.radialGeometric heads.radialGeometricOriginal
      endpointContext.endpoints.firstPhase endpointContext.endpoints.lastPhase
      endpointContext.endpoints.initial endpointContext.endpoints.terminal
      endpointContext.endpoints.firstNonzero endpointContext.endpoints.lastNonzero
      endpointContext.endpoints.firstOriginal endpointContext.endpoints.lastOriginal
      endpointContext.geometric.firstRaw endpointContext.geometric.lastRaw endpointContext.geometric.periodFold
      endpointContext.geometric.firstFold endpointContext.geometric.lastFold
      endpointContext.geometric.firstRawOriginal endpointContext.geometric.lastRawOriginal
      endpointContext.geometric.periodGeometricOriginal endpointContext.geometric.firstFoldOriginal
      endpointContext.geometric.lastFoldOriginal
      (fun occurrence => (heads.radialHeads.get occurrence.1) occurrence.2)
      (fun occurrence => heads.radialHeadsOriginal occurrence.1 occurrence.2)
      endpointContext.periodSource.quarterHeads endpointContext.periodSource.quarterHeadsOriginal
      endpointContext.outputs.firstHead endpointContext.outputs.lastHead
      endpointContext.outputs.firstHeadOriginal endpointContext.outputs.lastHeadOriginal
      folds.radialOutput folds.radialOutputOriginal
      endpointContext.outputs.firstRawOutput endpointContext.outputs.lastRawOutput
      endpointContext.outputs.periodOutputOriginal

variable (projections : RadialProjectionBank vertices bank) (heads : WordFoldHeads vertices bank folds)
variable (endpointContext : CanonicalEndpointContext vertices folds)
variable (stages : PhysicalWordComparisons segments sources vertices bank projections folds heads endpointContext)

/-- Compose the retained canonical word controllers from their exact original source-output readbacks.

The radial reassembly and endpoint/period stages keep their original
constructor provenance and saved observations. Source constructors derive
the two actual output-field equations before entering this private shared
branch; no source comparison, program, head or fold is constructed here.
-/
private def segmentWordCanonical
    (sourceRetained : stages.sourceComparison.first = folds.sourceOutput ∧
      stages.sourceComparison.last = folds.chordOutput) :
    NamedEquivalent folds.sourceOutput.name
      (CoherentNamed.add
        (Additive.subtractName endpointContext.geometric.lastFold.1 endpointContext.geometric.firstFold.1)
        (CoherentNamed.mul (CoherentNamed.Coherence.exact
          (Source.Primitive.wordCrossings projections.radialScans folds.word : Canonical))
          endpointContext.geometric.periodFold.1)).name := by
  let retainedCanonical := Eq.ndrec (motive := fun _ => NamedEquivalent folds.radialOutput.name
    (CoherentNamed.add
      (Additive.subtractName endpointContext.geometric.lastFold.1 endpointContext.geometric.firstFold.1)
      (CoherentNamed.mul (CoherentNamed.Coherence.exact
        (Source.Primitive.wordCrossings projections.radialScans folds.word : Canonical))
        endpointContext.geometric.periodFold.1)).name)
    stages.canonicalComparison stages.canonicalComparisonOriginal
  have radialRetained := partition_word_compare_original vertices.radialCurves
    (fun index => Line.Radial.cuts (vertices.point (vertices.starts index)) (vertices.point (vertices.finishes index)))
    bank.radialPartitions (fun index => Line.Radial.cellAt (bank.radialPartitions.get index)) (fun _ _ => rfl)
    vertices.radialWhole bank.radialPhysical vertices.chordPrograms bank.radialPrograms 1
    (canonicalChordAdmissions segments sources vertices) (canonicalCellAdmissions bank)
    heads.radialRows heads.radialRowsOriginal folds.word folds.radialOccurrences
    (folds.radialInventory.trans (Source.Primitive.wordCells_eq _ _))
    heads.chordHeads heads.chordHeadsOriginal heads.radialHeads heads.radialHeadsOriginal
    folds.chordOutput folds.radialOutput heads.chordGeometric heads.radialGeometric
    (canonicalChordOutputOriginal segments vertices bank folds) folds.radialOutputOriginal
    heads.chordGeometricOriginal heads.radialGeometricOriginal
  rewrite [← stages.radialComparisonOriginal] at radialRetained
  exact (stages.sourceComparison.onOutputs folds.sourceOutput folds.chordOutput
    sourceRetained.1 sourceRetained.2).trans
    ((stages.radialComparison.onOutputs folds.chordOutput folds.radialOutput
      radialRetained.1 radialRetained.2).trans retainedCanonical)

/-- Compose the actual physical source word, radial reassembly and canonical primitive controllers.

Each completed stage is constrained to its genuine original constructor.
Its exact supplied output fields are read once, and only the stored
controllers are composed. Chord and radial admissions follow from their
retained source constructors and cell certificates. The resulting period
coefficient is the independently scanned ordered chord word; an exhaustive
original physical cover identifies that coefficient with its own scanner.
-/
def segment_word_canonical_ofObservations
    (geometrics : ∀ index, SegmentOccurrenceGeometrics (segments index).programs)
    (sourceComparisonOriginal : stages.sourceComparison =
      segment_word_compare_ofSources segments readbacks geometrics sources folds.word folds.sourceOutput
        folds.chordOutput folds.sourceOutputOriginal folds.chordOutputOriginal) :
    NamedEquivalent folds.sourceOutput.name
      (CoherentNamed.add
        (Additive.subtractName endpointContext.geometric.lastFold.1 endpointContext.geometric.firstFold.1)
        (CoherentNamed.mul (CoherentNamed.Coherence.exact
          (Source.Primitive.wordCrossings projections.radialScans folds.word : Canonical))
          endpointContext.geometric.periodFold.1)).name := by
  have sourceRetained := segment_word_compare_ofSources_original segments readbacks geometrics sources
    folds.word folds.sourceOutput folds.chordOutput folds.sourceOutputOriginal folds.chordOutputOriginal
  rewrite [← sourceComparisonOriginal] at sourceRetained
  exact segmentWordCanonical segments sources vertices bank folds projections heads endpointContext stages
    sourceRetained

/-- Identify the genuine physical cover's canonical period coefficient with its same original scanner.

The source and chord comparisons retain their original nominal owners.
Every source scan is the specified cast of an actual exhaustive original
compared leaf. Its strict certificate and physical endpoint equations
identify the independently scanned chord. The exact original inventory,
including zero or repeated signed counts, determines the integer before
the retained source controllers are composed.
-/
def cover_segment_canonical_ofObservations
    (geometrics : ∀ index, SegmentOccurrenceGeometrics (segments index).programs)
    (sourceComparisonOriginal : stages.sourceComparison =
      segment_word_compare_ofSources segments readbacks geometrics sources folds.word folds.sourceOutput
        folds.chordOutput folds.sourceOutputOriginal folds.chordOutputOriginal)
    {rootCurve : RationalCurve} {rootStart rootStop : Rational}
    (root : Prepared rootCurve rootStart rootStop) (rootScan : Turn.Path.Winding.Comparison root.edge 1)
    (entries : Fin count → Turn.Path.Winding.Resolution.LeafComparison root.edge 1)
    (entriesOriginal : List.ofFn entries = rootScan.resolution.comparedLeaves rootScan.traversal.positive
      rootScan.traversal.initial rootScan.traversal.terminal)
    (scanStarts scanStops : Fin count → Rational)
    (sourceScanPreparations : DependentVector fun index =>
      Prepared ((segments index).charts.curves 0) (scanStarts index) (scanStops index))
    (sourceScanEdges : ∀ index, root.edge.restrict (entries index).1.1.lower (entries index).1.1.upper =
      (sourceScanPreparations.get index).edge)
    (sourceScans : DependentVector fun index => Turn.Path.Winding.Comparison
      (sourceScanPreparations.get index).edge 1)
    (sourceScansOriginal : ∀ index, sourceScans.get index = (entries index).2.cast (sourceScanEdges index))
    (sourceScanCells : DependentVector fun index => Turn.Path.HalfPlane
      (sourceScanPreparations.get index).edge (sourceScans.get index).interval)
    (sourceScanDefined : ∀ index time, (sourceScans.get index).interval.Contains time →
      ((segments index).charts.curves 0).denominatorAt time ≠ 0)
    (sourceScanFirst : ∀ index, (segments index).endpoints.firstPoint =
      ((segments index).charts.curves 0).point (sourceScans.get index).interval.lower)
    (sourceScanLast : ∀ index, (segments index).endpoints.lastPoint =
      ((segments index).charts.curves 0).point (sourceScans.get index).interval.upper)
    (wordOriginal : folds.word = List.ofFn (fun index : Fin count => index))
    (scanReading : CoherentNamed)
    (scanReadingOriginal : scanReading = CoherentNamed.add
      (Additive.subtractName endpointContext.geometric.lastFold.1 endpointContext.geometric.firstFold.1)
      (CoherentNamed.mul (CoherentNamed.Coherence.exact (rootScan.traversal.crossings : Canonical))
        endpointContext.geometric.periodFold.1)) : NamedEquivalent folds.sourceOutput.name scanReading.name := by
  have reading := segment_word_canonical_ofObservations segments readbacks sources vertices bank folds projections
    heads endpointContext stages geometrics sourceComparisonOriginal
  have originalCount := cover_segment_crossings root rootScan entries entriesOriginal
    (fun index => (segments index).charts.curves 0) scanStarts scanStops sourceScanPreparations sourceScanEdges
    sourceScans sourceScansOriginal sourceScanCells sourceScanDefined
    (fun index => (segments index).endpoints.firstPoint) (fun index => (segments index).endpoints.lastPoint)
    sourceScanFirst sourceScanLast (fun index => vertices.radialCurves index)
    (fun index => (vertices.radialCurvesOriginal index).trans
      (congrArg₂ Line.segment (vertices.pointFirstOriginal index).symm (vertices.pointLastOriginal index).symm))
    vertices.radialWhole projections.radialScans
  have fold (positions : List (Fin count)) :
      positions.foldr (fun index total => (projections.radialScans.get index).traversal.crossings + total) 0 =
        (positions.map (fun index => (projections.radialScans.get index).traversal.crossings)).foldr Int.add 0 := by
    induction positions with
    | nil => rfl
    | cons index remaining retained =>
        change (projections.radialScans.get index).traversal.crossings + _ =
          (projections.radialScans.get index).traversal.crossings + _
        exact congrArg (fun total => (projections.radialScans.get index).traversal.crossings + total) retained
  have coefficient := (Source.Primitive.wordCrossings_eq projections.radialScans folds.word).trans (fold folds.word)
  have displayed : (folds.word.map (fun index => (projections.radialScans.get index).traversal.crossings)).foldr
      Int.add 0 = rootScan.traversal.crossings := by
    rewrite [wordOriginal]
    exact originalCount
  have same := coefficient.trans displayed
  have counted := Eq.ndrec (motive := fun integer : Int => NamedEquivalent folds.sourceOutput.name
    (CoherentNamed.add
      (Additive.subtractName endpointContext.geometric.lastFold.1 endpointContext.geometric.firstFold.1)
      (CoherentNamed.mul (CoherentNamed.Coherence.exact (integer : Canonical))
        endpointContext.geometric.periodFold.1)).name) reading same
  exact Eq.ndrec (motive := fun retained : CoherentNamed => NamedEquivalent folds.sourceOutput.name retained.name)
    counted scanReadingOriginal.symm

/-- Adopt the genuine whole-cover and canonical leaf controllers on their same retained intermediate output.

Both completed comparisons retain their original constructors, source
programs, heads, whole observations and independent scanner. The original
physical cover derives admissions and the ordered source fold; the
canonical leaf operation derives its coefficient from that same scanner.
Only the two saved controllers are composed. No source, program, head,
whole fold, scan or admission factory is repeated, and no desired source
relation or integer coefficient is supplied. The physical outer span is
strictly increasing; stationary and descending operations retain their
separate original source and reversal contracts.
-/
def cover_whole_canonical_ofObservations
    (geometrics : ∀ index, SegmentOccurrenceGeometrics (segments index).programs)
    (sourceComparisonOriginal : stages.sourceComparison =
      segment_word_compare_ofSources segments readbacks geometrics sources folds.word folds.sourceOutput
        folds.chordOutput folds.sourceOutputOriginal folds.chordOutputOriginal)
    {rootCurve : RationalCurve} {rootStart rootStop : Rational}
    (root : Prepared rootCurve rootStart rootStop) (rootScan : Turn.Path.Winding.Comparison root.edge 1)
    (entries : Fin count → Turn.Path.Winding.Resolution.LeafComparison root.edge 1)
    (entriesOriginal : List.ofFn entries = rootScan.resolution.comparedLeaves rootScan.traversal.positive
      rootScan.traversal.initial rootScan.traversal.terminal)
    (scanStarts scanStops : Fin count → Rational)
    (sourceScanPreparations : DependentVector fun index =>
      Prepared ((segments index).charts.curves 0) (scanStarts index) (scanStops index))
    (sourceScanEdges : ∀ index, root.edge.restrict (entries index).1.1.lower (entries index).1.1.upper =
      (sourceScanPreparations.get index).edge)
    (sourceScans : DependentVector fun index => Turn.Path.Winding.Comparison
      (sourceScanPreparations.get index).edge 1)
    (sourceScansOriginal : ∀ index, sourceScans.get index = (entries index).2.cast (sourceScanEdges index))
    (sourceScanCells : DependentVector fun index => Turn.Path.HalfPlane
      (sourceScanPreparations.get index).edge (sourceScans.get index).interval)
    (sourceScanDefined : ∀ index time, (sourceScans.get index).interval.Contains time →
      ((segments index).charts.curves 0).denominatorAt time ≠ 0)
    (sourceScanFirst : ∀ index, (segments index).endpoints.firstPoint =
      ((segments index).charts.curves 0).point (sourceScans.get index).interval.lower)
    (sourceScanLast : ∀ index, (segments index).endpoints.lastPoint =
      ((segments index).charts.curves 0).point (sourceScans.get index).interval.upper)
    (wordOriginal : folds.word = List.ofFn (fun index : Fin count => index))
    (scanReading : CoherentNamed)
    (scanReadingOriginal : scanReading = CoherentNamed.add
      (Additive.subtractName endpointContext.geometric.lastFold.1 endpointContext.geometric.firstFold.1)
      (CoherentNamed.mul (CoherentNamed.Coherence.exact (rootScan.traversal.crossings : Canonical))
        endpointContext.geometric.periodFold.1))
    (wholeProper : rootStart < rootStop)
    (wholeLeaves : List (Turn.Path.Cover.Leaf root.edge))
    (wholeLeavesOriginal : wholeLeaves = rootScan.traversal.cover.leaves)
    (wholePhysical : Fin wholeLeaves.length → Partition.Interval)
    (wholePhysicalOriginal : ∀ index,
      wholePhysical index = (wholeLeaves[index.val]'index.isLt).interval)
    (wholePieces : (index : Fin wholeLeaves.length) →
      Prepared rootCurve (wholePhysical index).start (wholePhysical index).finish)
    (wholePartials : VectorData CoordinatePolynomial 2)
    (wholePartialsOriginal : wholePartials = root.edge.derivatives)
    (wholeRaw : RationalPolynomial) (wholeRawOriginal : wholeRaw = root.turningExpression wholePartials 1)
    (wholeLower wholeUpper wholeBound : Rational)
    (wholeSource : RefinementProgram.AffineSource wholeRaw ⟨rootStart, rootStop⟩ wholeLower wholeUpper wholeBound)
    (wholeDefined : ∀ time, 0 ≤ time → time ≤ 1 →
      rootCurve.denominatorAt (rootStart + (rootStop - rootStart) * time) ≠ 0)
    (wholeLeafLower wholeLeafUpper wholeLeafBound : Fin wholeLeaves.length → Rational)
    (wholeSources : (index : Fin wholeLeaves.length) → RefinementProgram.AffineSource wholeRaw
      (wholePhysical index) (wholeLeafLower index) (wholeLeafUpper index) (wholeLeafBound index))
    (wholeReciprocal : Rational) (wholeReciprocalOriginal : wholeReciprocal = (rootStop - rootStart)⁻¹)
    (wholeItems : List (Fin wholeLeaves.length))
    (wholeItemsOriginal : wholeItems = List.ofFn (fun index => index))
    (wholeNormalized : List Partition.Interval)
    (wholeOccurrences : Fin wholeNormalized.length → Fin wholeLeaves.length)
    (wholeInventory : wholeItems = List.ofFn wholeOccurrences)
    (wholeNormalizedOriginal : ∀ index : Fin wholeNormalized.length,
      wholeNormalized[index.val]'index.isLt = Partition.Affine.normalize ⟨rootStart, rootStop⟩
        wholeReciprocal wholeReciprocalOriginal (wholePhysical (wholeOccurrences index)))
    (wholeWord : List RefinementProgram)
    (wholeWordOriginal : wholeWord = wholeItems.map (fun index => (wholeSources index).program))
    (wholeSourceWordOriginal : wholeWord = folds.word.map (fun index => (segments index).programs.programs 0))
    (wholeHeads : Fin wholeLeaves.length → CoherentNamed)
    (wholeHeadsOriginal : ∀ index, wholeHeads index = (wholeSources index).program.output)
    (wholeOutput : CoherentNamed) (wholeOutputOriginal : wholeOutput = wholeSource.program.output)
    (wholeGeometric sourceFoldGeometric : GeometricApproximation)
    (wholeGeometricOriginal : wholeGeometric = wholeSource.program.geometric)
    (sourceFoldGeometricOriginal : sourceFoldGeometric = RefinementProgram.geometricSum wholeWord)
    (wholeMeaning : NamedEquivalent wholeOutput.name folds.sourceOutput.name)
    (wholeMeaningOriginal : wholeMeaning = root.cover_affineSources_output_equivalent_ofObservations
      (positive := Data.Rat.Fraction.Cast.Order.natCast_pos_direct (n := 1) (Nat.zero_lt_succ 0))
      rootScan.interval rootScan.traversal.cover wholeLeaves wholePhysical wholePieces wholePartials wholeRaw
      wholeLower wholeUpper wholeBound wholeSource wholeLeafLower wholeLeafUpper wholeLeafBound wholeSources
      wholeReciprocal wholeItems wholeNormalized wholeOccurrences wholeWord wholeHeads
      wholeOutput folds.sourceOutput wholeGeometric sourceFoldGeometric
      (rootScan.start_eq.trans root.edge_start) (rootScan.stop_eq.trans root.edge_stop)
      wholeProper wholeLeavesOriginal wholePhysicalOriginal wholePartialsOriginal wholeRawOriginal wholeDefined
      wholeReciprocalOriginal wholeItemsOriginal wholeInventory wholeNormalizedOriginal
      wholeWordOriginal wholeHeadsOriginal wholeOutputOriginal
      (folds.sourceOutputOriginal.trans (congrArg RefinementProgram.outputSum wholeSourceWordOriginal).symm)
      wholeGeometricOriginal sourceFoldGeometricOriginal)
    (leafMeaning : NamedEquivalent folds.sourceOutput.name scanReading.name)
    (leafMeaningOriginal : leafMeaning =
      cover_segment_canonical_ofObservations segments readbacks sources vertices bank folds projections heads
        endpointContext stages geometrics sourceComparisonOriginal root rootScan entries entriesOriginal
        scanStarts scanStops sourceScanPreparations sourceScanEdges sourceScans sourceScansOriginal
        sourceScanCells sourceScanDefined sourceScanFirst sourceScanLast wordOriginal scanReading
        scanReadingOriginal) :
    NamedEquivalent wholeOutput.name scanReading.name := by
  let retainedWhole := Eq.ndrec (motive := fun _ => NamedEquivalent wholeOutput.name folds.sourceOutput.name)
    wholeMeaning wholeMeaningOriginal
  let retainedLeaves := Eq.ndrec (motive := fun _ => NamedEquivalent folds.sourceOutput.name scanReading.name)
    leafMeaning leafMeaningOriginal
  exact retainedWhole.trans retainedLeaves

/-- Compose the physical whole source with its genuine whole-geometric chord comparison and canonical scan.

The supplied source comparison is the original whole-sample constructor,
which derives its admissions and local estimates from the retained source,
chord and common-kernel caches. Its two whole geometric observations and
saved output heads are adopted directly. The original exhaustive physical
cover identifies the canonical coefficient with its independent scanner;
only the saved whole, source, radial and canonical controllers are composed.
No per-head geometric observation, source factory, scan or whole fold is
repeated, and no desired source relation or integer is assumed.
-/
def cover_whole_canonical_ofWholeObservations {rootCurve : RationalCurve} {rootStart rootStop : Rational}
    (root : Prepared rootCurve rootStart rootStop) (rootScan : Turn.Path.Winding.Comparison root.edge 1)
    (entries : Fin count → Turn.Path.Winding.Resolution.LeafComparison root.edge 1)
    (entriesOriginal : List.ofFn entries = rootScan.resolution.comparedLeaves rootScan.traversal.positive
      rootScan.traversal.initial rootScan.traversal.terminal)
    (scanStarts scanStops : Fin count → Rational)
    (sourceScanPreparations : DependentVector fun index =>
      Prepared ((segments index).charts.curves 0) (scanStarts index) (scanStops index))
    (sourceScanEdges : ∀ index, root.edge.restrict (entries index).1.1.lower (entries index).1.1.upper =
      (sourceScanPreparations.get index).edge)
    (sourceScans : DependentVector fun index => Turn.Path.Winding.Comparison
      (sourceScanPreparations.get index).edge 1)
    (sourceScansOriginal : ∀ index, sourceScans.get index = (entries index).2.cast (sourceScanEdges index))
    (sourceScanCells : DependentVector fun index => Turn.Path.HalfPlane
      (sourceScanPreparations.get index).edge (sourceScans.get index).interval)
    (sourceScanDefined : ∀ index time, (sourceScans.get index).interval.Contains time →
      ((segments index).charts.curves 0).denominatorAt time ≠ 0)
    (sourceScanFirst : ∀ index, (segments index).endpoints.firstPoint =
      ((segments index).charts.curves 0).point (sourceScans.get index).interval.lower)
    (sourceScanLast : ∀ index, (segments index).endpoints.lastPoint =
      ((segments index).charts.curves 0).point (sourceScans.get index).interval.upper)
    (wordOriginal : folds.word = List.ofFn (fun index : Fin count => index))
    (scanReading : CoherentNamed)
    (scanReadingOriginal : scanReading = CoherentNamed.add
      (Additive.subtractName endpointContext.geometric.lastFold.1 endpointContext.geometric.firstFold.1)
      (CoherentNamed.mul (CoherentNamed.Coherence.exact (rootScan.traversal.crossings : Canonical))
        endpointContext.geometric.periodFold.1))
    (wholeProper : rootStart < rootStop)
    (wholeLeaves : List (Turn.Path.Cover.Leaf root.edge))
    (wholeLeavesOriginal : wholeLeaves = rootScan.traversal.cover.leaves)
    (wholePhysical : Fin wholeLeaves.length → Partition.Interval)
    (wholePhysicalOriginal : ∀ index,
      wholePhysical index = (wholeLeaves[index.val]'index.isLt).interval)
    (wholePieces : (index : Fin wholeLeaves.length) →
      Prepared rootCurve (wholePhysical index).start (wholePhysical index).finish)
    (wholePartials : VectorData CoordinatePolynomial 2)
    (wholePartialsOriginal : wholePartials = root.edge.derivatives)
    (wholeRaw : RationalPolynomial) (wholeRawOriginal : wholeRaw = root.turningExpression wholePartials 1)
    (wholeLower wholeUpper wholeBound : Rational)
    (wholeSource : RefinementProgram.AffineSource wholeRaw ⟨rootStart, rootStop⟩ wholeLower wholeUpper wholeBound)
    (wholeDefined : ∀ time, 0 ≤ time → time ≤ 1 →
      rootCurve.denominatorAt (rootStart + (rootStop - rootStart) * time) ≠ 0)
    (wholeLeafLower wholeLeafUpper wholeLeafBound : Fin wholeLeaves.length → Rational)
    (wholeSources : (index : Fin wholeLeaves.length) → RefinementProgram.AffineSource wholeRaw
      (wholePhysical index) (wholeLeafLower index) (wholeLeafUpper index) (wholeLeafBound index))
    (wholeReciprocal : Rational) (wholeReciprocalOriginal : wholeReciprocal = (rootStop - rootStart)⁻¹)
    (wholeItems : List (Fin wholeLeaves.length))
    (wholeItemsOriginal : wholeItems = List.ofFn (fun index => index))
    (wholeNormalized : List Partition.Interval)
    (wholeOccurrences : Fin wholeNormalized.length → Fin wholeLeaves.length)
    (wholeInventory : wholeItems = List.ofFn wholeOccurrences)
    (wholeNormalizedOriginal : ∀ index : Fin wholeNormalized.length,
      wholeNormalized[index.val]'index.isLt = Partition.Affine.normalize ⟨rootStart, rootStop⟩
        wholeReciprocal wholeReciprocalOriginal (wholePhysical (wholeOccurrences index)))
    (wholeWord : List RefinementProgram)
    (wholeWordOriginal : wholeWord = wholeItems.map (fun index => (wholeSources index).program))
    (wholeSourceWordOriginal : wholeWord = folds.word.map (fun index => (segments index).programs.programs 0))
    (wholeHeads : Fin wholeLeaves.length → CoherentNamed)
    (wholeHeadsOriginal : ∀ index, wholeHeads index = (wholeSources index).program.output)
    (wholeOutput : CoherentNamed) (wholeOutputOriginal : wholeOutput = wholeSource.program.output)
    (wholeGeometric sourceFoldGeometric : GeometricApproximation)
    (wholeGeometricOriginal : wholeGeometric = wholeSource.program.geometric)
    (sourceFoldGeometricOriginal : sourceFoldGeometric = RefinementProgram.geometricSum wholeWord)
    (wholeMeaning : NamedEquivalent wholeOutput.name folds.sourceOutput.name)
    (wholeMeaningOriginal : wholeMeaning = root.cover_affineSources_output_equivalent_ofObservations
      (positive := Data.Rat.Fraction.Cast.Order.natCast_pos_direct (n := 1) (Nat.zero_lt_succ 0))
      rootScan.interval rootScan.traversal.cover wholeLeaves wholePhysical wholePieces wholePartials wholeRaw
      wholeLower wholeUpper wholeBound wholeSource wholeLeafLower wholeLeafUpper wholeLeafBound wholeSources
      wholeReciprocal wholeItems wholeNormalized wholeOccurrences wholeWord wholeHeads
      wholeOutput folds.sourceOutput wholeGeometric sourceFoldGeometric
      (rootScan.start_eq.trans root.edge_start) (rootScan.stop_eq.trans root.edge_stop)
      wholeProper wholeLeavesOriginal wholePhysicalOriginal wholePartialsOriginal wholeRawOriginal wholeDefined
      wholeReciprocalOriginal wholeItemsOriginal wholeInventory wholeNormalizedOriginal
      wholeWordOriginal wholeHeadsOriginal wholeOutputOriginal
      (folds.sourceOutputOriginal.trans (congrArg RefinementProgram.outputSum wholeSourceWordOriginal).symm)
      wholeGeometricOriginal sourceFoldGeometricOriginal)
    (sourceChordGeometricOriginal : heads.chordGeometric = RefinementProgram.geometricSum
      (folds.word.map (fun index => (segments index).programs.programs 1)))
    (sourceComparisonWholeOriginal : stages.sourceComparison =
      segment_word_compare_ofSourcesAndWholeObservations segments readbacks sources folds.word
        folds.sourceOutput folds.chordOutput folds.sourceOutputOriginal folds.chordOutputOriginal
        sourceFoldGeometric heads.chordGeometric
        (sourceFoldGeometricOriginal.trans (congrArg RefinementProgram.geometricSum wholeSourceWordOriginal))
        sourceChordGeometricOriginal) :
    NamedEquivalent wholeOutput.name scanReading.name := by
  have sourceRetained := segment_word_compare_ofSourcesAndWholeObservations_original segments readbacks sources
    folds.word folds.sourceOutput folds.chordOutput folds.sourceOutputOriginal folds.chordOutputOriginal
    sourceFoldGeometric heads.chordGeometric
    (sourceFoldGeometricOriginal.trans (congrArg RefinementProgram.geometricSum wholeSourceWordOriginal))
    sourceChordGeometricOriginal
  rewrite [← sourceComparisonWholeOriginal] at sourceRetained
  have reading := segmentWordCanonical segments sources vertices bank folds projections heads endpointContext stages
    sourceRetained
  have originalCount := cover_segment_crossings root rootScan entries entriesOriginal
    (fun index => (segments index).charts.curves 0) scanStarts scanStops sourceScanPreparations sourceScanEdges
    sourceScans sourceScansOriginal sourceScanCells sourceScanDefined
    (fun index => (segments index).endpoints.firstPoint) (fun index => (segments index).endpoints.lastPoint)
    sourceScanFirst sourceScanLast (fun index => vertices.radialCurves index)
    (fun index => (vertices.radialCurvesOriginal index).trans
      (congrArg₂ Line.segment (vertices.pointFirstOriginal index).symm (vertices.pointLastOriginal index).symm))
    vertices.radialWhole projections.radialScans
  have fold (positions : List (Fin count)) :
      positions.foldr (fun index total => (projections.radialScans.get index).traversal.crossings + total) 0 =
        (positions.map (fun index => (projections.radialScans.get index).traversal.crossings)).foldr Int.add 0 := by
    induction positions with
    | nil => rfl
    | cons index remaining retained =>
        change (projections.radialScans.get index).traversal.crossings + _ =
          (projections.radialScans.get index).traversal.crossings + _
        exact congrArg (fun total => (projections.radialScans.get index).traversal.crossings + total) retained
  have coefficient := (Source.Primitive.wordCrossings_eq projections.radialScans folds.word).trans (fold folds.word)
  have displayed : (folds.word.map (fun index => (projections.radialScans.get index).traversal.crossings)).foldr
      Int.add 0 = rootScan.traversal.crossings := by
    rewrite [wordOriginal]
    exact originalCount
  have same := coefficient.trans displayed
  have counted := Eq.ndrec (motive := fun integer : Int => NamedEquivalent folds.sourceOutput.name
    (CoherentNamed.add
      (Additive.subtractName endpointContext.geometric.lastFold.1 endpointContext.geometric.firstFold.1)
      (CoherentNamed.mul (CoherentNamed.Coherence.exact (integer : Canonical))
        endpointContext.geometric.periodFold.1)).name) reading same
  have leafReading := Eq.ndrec (motive := fun retained : CoherentNamed =>
      NamedEquivalent folds.sourceOutput.name retained.name)
    counted scanReadingOriginal.symm
  let retainedWhole := Eq.ndrec (motive := fun _ => NamedEquivalent wholeOutput.name folds.sourceOutput.name)
    wholeMeaning wholeMeaningOriginal
  exact retainedWhole.trans leafReading

end PhysicalWords

namespace CoverSources.Chords

open Line.Radial (CellPrograms)

open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Integration.Partition.Interval (Chain)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source

variable {rootCurve : RationalCurve} {rootStart rootStop : Rational} {root : Prepared rootCurve rootStart rootStop}
variable {rootInterval : Interval.Bounds} {rootCover : Path.Cover root.edge rootInterval}
variable {leaves : List (Path.Cover.Leaf root.edge)} {physical : Fin leaves.length → Partition.Interval}
variable {raw : RationalPolynomial} {lower upper numeratorBound parameter : Rational}
variable {bank : CoverSources root rootInterval rootCover leaves physical raw lower upper numeratorBound}
variable (actual : Chords bank parameter)

/-- Map only the vertices of the retained chord-index path through its same saved physical point table. -/
private theorem points_path : PathBoundary.PathEndpoints actual.first actual.last actual.positions
    (actual.points 0) (actual.points (Fin.last actual.word.length)) := by
  have mapped {word : List (Fin leaves.length)} {first last : Fin (actual.word.length + 1)}
      (path : PathBoundary.PathEndpoints actual.starts actual.finishes word first last) :
      PathBoundary.PathEndpoints actual.first actual.last word (actual.points first) (actual.points last) := by
    induction path with
    | nil point => exact .nil (actual.points point)
    | @cons edge remaining finish tail previous =>
        exact (PathBoundary.PathEndpoints.cons
          (previous.castStart (actual.last_original edge).symm)).castStart (actual.first_original edge)
  exact mapped actual.path

/-- The first saved physical cut is the same original curve point at the root cover's initial parameter. -/
private theorem points_initial : actual.points 0 = rootCurve.point rootInterval.lower :=
  (actual.points_original _).trans (congrArg rootCurve.point (Chain.endpoint_initial actual.chain))

/-- The last saved physical cut is the same original curve point at the root cover's terminal parameter. -/
private theorem points_terminal : actual.points (Fin.last actual.word.length) = rootCurve.point rootInterval.upper :=
  (actual.points_original _).trans (congrArg rootCurve.point (Chain.endpoint_last actual.word rootInterval.upper))

/-- The original primitive word coefficient equals the same exhaustive physical cover's independent scanner count. -/
theorem canonical_count (whole : Path.Winding.Comparison root.edge parameter)
    (intervalOriginal : whole.interval = rootInterval)
    (coverOriginal : rootCover = Eq.ndrec (motive := fun span => Path.Cover root.edge span)
      whole.traversal.cover intervalOriginal)
    (domain : ∀ index : Fin leaves.length, ∀ time,
      (leaves[index.val]'index.isLt).1.Contains time → rootCurve.denominatorAt time ≠ 0) :
    Primitive.wordCrossings actual.comparisons actual.positions = whole.traversal.crossings := by
  have fold (items : List (Fin leaves.length)) :
      items.foldr (fun index total => (actual.comparisons.get index).traversal.crossings + total) 0 =
        (items.map (fun index => (actual.comparisons.get index).traversal.crossings)).foldr Int.add 0 := by
    induction items with
    | nil => rfl
    | cons index remaining previous =>
        change (actual.comparisons.get index).traversal.crossings + _ =
          (actual.comparisons.get index).traversal.crossings + _
        exact congrArg (fun total => (actual.comparisons.get index).traversal.crossings + total) previous
  exact (Primitive.wordCrossings_eq _ _).trans
    ((fold _).trans (actual.crossings whole intervalOriginal coverOriginal domain))

/-- Adopt the two supplied endpoint values in the same mapped original chord-index path. -/
private theorem canonical_path (firstPoint lastPoint : Canonical)
    (firstPointOriginal : firstPoint = actual.points 0)
    (lastPointOriginal : lastPoint = actual.points (Fin.last actual.word.length)) :
    PathBoundary.PathEndpoints actual.first actual.last actual.positions firstPoint lastPoint :=
  ((points_path actual).castStart firstPointOriginal.symm).castFinish lastPointOriginal.symm

/-- The supplied first endpoint is the original independently scanned physical initial point. -/
private theorem initial_point (whole : Path.Winding.Comparison root.edge parameter)
    (intervalOriginal : whole.interval = rootInterval) (firstPoint : Canonical)
    (firstPointOriginal : firstPoint = actual.points 0) :
    firstPoint = rootCurve.point whole.interval.lower :=
  firstPointOriginal.trans ((points_initial actual).trans
    (congrArg rootCurve.point (congrArg Interval.Bounds.lower intervalOriginal.symm)))

/-- The supplied final endpoint is the original independently scanned physical terminal point. -/
private theorem terminal_point (whole : Path.Winding.Comparison root.edge parameter)
    (intervalOriginal : whole.interval = rootInterval) (lastPoint : Canonical)
    (lastPointOriginal : lastPoint = actual.points (Fin.last actual.word.length)) :
    lastPoint = rootCurve.point whole.interval.upper :=
  lastPointOriginal.trans ((points_terminal actual).trans
    (congrArg rootCurve.point (congrArg Interval.Bounds.upper intervalOriginal.symm)))

/-- Positive denominator clearing identifies the saved initial scanner phase at its same original physical cut. -/
theorem first_phase (whole : Path.Winding.Comparison root.edge parameter)
    (intervalOriginal : whole.interval = rootInterval) (firstPoint : Canonical)
    (firstPointOriginal : firstPoint = actual.points 0)
    (firstDefined : rootCurve.denominatorAt whole.interval.lower ≠ 0) :
    whole.traversal.initial.direction.value = Direction.normalizedPair
      (⟨firstPoint.re, firstPoint.im⟩ : Pair Rational parameter) := by
  have original := congrArg Direction.value whole.traversal.initial.direction_eq
  change Direction.normalizedPair _ = whole.traversal.initial.direction.value at original
  have endpoint := initial_point actual whole intervalOriginal firstPoint firstPointOriginal
  have value : root.position parameter whole.interval.lower =
      (⟨firstPoint.re, firstPoint.im⟩ : Pair Rational parameter) :=
    Pair.ext (congrArg Canonical.re endpoint).symm (congrArg Canonical.im endpoint).symm
  exact original.symm.trans ((root.normalized_sample parameter _ whole.traversal.initial firstDefined).trans
    (congrArg Direction.normalizedPair value))

/-- Positive denominator clearing identifies the saved terminal scanner phase at its same original physical cut. -/
theorem last_phase (whole : Path.Winding.Comparison root.edge parameter)
    (intervalOriginal : whole.interval = rootInterval) (lastPoint : Canonical)
    (lastPointOriginal : lastPoint = actual.points (Fin.last actual.word.length))
    (lastDefined : rootCurve.denominatorAt whole.interval.upper ≠ 0) :
    whole.traversal.terminal.direction.value = Direction.normalizedPair
      (⟨lastPoint.re, lastPoint.im⟩ : Pair Rational parameter) := by
  have original := congrArg Direction.value whole.traversal.terminal.direction_eq
  change Direction.normalizedPair _ = whole.traversal.terminal.direction.value at original
  have endpoint := terminal_point actual whole intervalOriginal lastPoint lastPointOriginal
  have value : root.position parameter whole.interval.upper =
      (⟨lastPoint.re, lastPoint.im⟩ : Pair Rational parameter) :=
    Pair.ext (congrArg Canonical.re endpoint).symm (congrArg Canonical.im endpoint).symm
  exact original.symm.trans ((root.normalized_sample parameter _ whole.traversal.terminal lastDefined).trans
    (congrArg Direction.normalizedPair value))

/-- The original root geometry and true quotient domain exclude zero at the supplied initial physical endpoint. -/
theorem first_nonzero (whole : Path.Winding.Comparison root.edge parameter)
    (intervalOriginal : whole.interval = rootInterval) (firstPoint : Canonical)
    (firstPointOriginal : firstPoint = actual.points 0)
    (firstDefined : rootCurve.denominatorAt whole.interval.lower ≠ 0) :
    (⟨firstPoint.re, firstPoint.im⟩ : Pair Rational parameter) ≠ 0 := by
  have inside : root.edge.start ≤ whole.interval.lower ∧ whole.interval.lower ≤ root.edge.stop := by
    rewrite [← whole.start_eq, ← whole.stop_eq]
    exact ⟨Data.Rat.Fraction.Order.Basic.le_refl _, whole.interval.valid⟩
  have nonzero := root.point_nonzero_of_comparison parameter whole _ inside firstDefined
  intro zero
  apply nonzero
  have real := congrArg Pair.re zero
  have imaginary := congrArg Pair.im zero
  change firstPoint.re = 0 at real
  change firstPoint.im = 0 at imaginary
  have pointZero : firstPoint = 0 := Data.Gaussian.Basic.ext real imaginary
  exact (initial_point actual whole intervalOriginal firstPoint firstPointOriginal).symm.trans pointZero

/-- The same original geometry and quotient domain exclude zero at the supplied terminal physical endpoint. -/
theorem last_nonzero (whole : Path.Winding.Comparison root.edge parameter)
    (intervalOriginal : whole.interval = rootInterval) (lastPoint : Canonical)
    (lastPointOriginal : lastPoint = actual.points (Fin.last actual.word.length))
    (lastDefined : rootCurve.denominatorAt whole.interval.upper ≠ 0) :
    (⟨lastPoint.re, lastPoint.im⟩ : Pair Rational parameter) ≠ 0 := by
  have inside : root.edge.start ≤ whole.interval.upper ∧ whole.interval.upper ≤ root.edge.stop := by
    rewrite [← whole.start_eq, ← whole.stop_eq]
    exact ⟨whole.interval.valid, Data.Rat.Fraction.Order.Basic.le_refl _⟩
  have nonzero := root.point_nonzero_of_comparison parameter whole _ inside lastDefined
  intro zero
  apply nonzero
  have real := congrArg Pair.re zero
  have imaginary := congrArg Pair.im zero
  change lastPoint.re = 0 at real
  change lastPoint.im = 0 at imaginary
  have pointZero : lastPoint = 0 := Data.Gaussian.Basic.ext real imaginary
  exact (terminal_point actual whole intervalOriginal lastPoint lastPointOriginal).symm.trans pointZero

set_option genInjectivity false in
/-- Retained radial partitions, cell-program banks, matrices, restrictions and floors for a chord bank. -/
structure ChordsRadialTables where
  /-- The retained radial axis partitions for each chord leaf. -/
  partitions : DependentVector fun index : Fin leaves.length =>
    AxisPartition 0 1 (Line.Radial.cuts (actual.first index) (actual.last index))
  /-- The retained `CellPrograms` banks certifying each chord's radial partition cells. -/
  radial : DependentVector fun index : Fin leaves.length =>
    CellPrograms (actual.curves index) (actual.first index) (actual.last index) parameter (partitions.get index)
  /-- The retained parameter matrices for each radial partition cell. -/
  matrices : DependentVector fun index : Fin leaves.length =>
    VectorData (Matrix2 Rational) (partitions.get index).count
  /-- The retained affine-restricted parameter matrices for each radial partition cell. -/
  restricted : DependentVector fun index : Fin leaves.length =>
    VectorData (Matrix2 Rational) (partitions.get index).count
  /-- The retained denominator floors for each radial partition cell. -/
  minimum : DependentVector fun index : Fin leaves.length => VectorData Rational (partitions.get index).count
  /-- Exact matrix-table readbacks on the retained `CellPrograms` banks. -/
  matrixOriginal : ∀ index, matrices.get index = CellPrograms.matrices (radial.get index)
  /-- Exact restriction-table readbacks on the retained `CellPrograms` banks. -/
  restrictedOriginal : ∀ index, restricted.get index = CellPrograms.restrictions (radial.get index)
  /-- Exact floor-table readbacks on the retained `CellPrograms` banks. -/
  minimumOriginal : ∀ index, minimum.get index = CellPrograms.minima (radial.get index)

set_option genInjectivity false in
/-- Retained physical preparations, projected preparations and programs for a chord bank's radial tables. -/
structure ChordsRadialPrograms (tables : ChordsRadialTables actual) where
  /-- The retained physical cell preparations for each radial partition cell. -/
  physicalRows : DependentVector fun index : Fin leaves.length =>
    DependentVector fun cell : Fin (tables.partitions.get index).count =>
      Prepared (actual.curves index) (Line.Radial.cellAt (tables.partitions.get index) cell).lower
        (Line.Radial.cellAt (tables.partitions.get index) cell).upper
  /-- Exact physical-row readbacks on the retained `CellPrograms` banks. -/
  physicalOriginal : ∀ index, physicalRows.get index = CellPrograms.physicals (tables.radial.get index)
  /-- The retained projected cell preparations for each radial partition cell. -/
  projectedRows : DependentVector fun index : Fin leaves.length =>
    DependentVector fun cell : Fin (tables.partitions.get index).count =>
      Prepared (Line.Radial.project (actual.curves index) ((tables.matrices.get index) cell))
        (Line.Radial.cellAt (tables.partitions.get index) cell).lower
        (Line.Radial.cellAt (tables.partitions.get index) cell).upper
  /-- The retained radial cell refinement programs. -/
  programs : DependentVector fun index : Fin leaves.length =>
    VectorData RefinementProgram (tables.partitions.get index).count
  /-- Exact program-row readbacks on the retained `CellPrograms` banks. -/
  programsOriginal : ∀ index, programs.get index = CellPrograms.programs (tables.radial.get index)

set_option genInjectivity false in
/-- Bundled radial tables and cell programs for a chord bank. -/
structure ChordsRadialBank where
  /-- The retained radial partitions, cell-program banks, matrices, restrictions and floors. -/
  tables : ChordsRadialTables actual
  /-- The retained physical/projected cell preparations and radial refinement programs. -/
  programs : ChordsRadialPrograms actual tables

/-- Each supplied matrix table reads the same genuine radial endpoint and quadrant parameters. -/
theorem saved_matrices (radialBank : ChordsRadialBank actual) (index : Fin leaves.length)
    (cell : Fin (radialBank.tables.partitions.get index).count) :
    (radialBank.tables.matrices.get index) cell = Line.Radial.parameterMatrix
      (Line.Radial.quadrant (actual.first index) (actual.last index)
        (Line.Radial.cellAt (radialBank.tables.partitions.get index) cell))
      (actual.first index) (actual.last index) := by
  rewrite [radialBank.tables.matrixOriginal index]
  exact CellPrograms.matrices_original (radialBank.tables.radial.get index) cell

/-- Each supplied restriction table retains the same original matrix and actual partition-cell endpoints. -/
theorem saved_restricted (radialBank : ChordsRadialBank actual) (index : Fin leaves.length)
    (cell : Fin (radialBank.tables.partitions.get index).count) :
    (radialBank.tables.restricted.get index) cell = Parameter.restrict ((radialBank.tables.matrices.get index) cell)
      (Line.Radial.cellAt (radialBank.tables.partitions.get index) cell).lower
      (Line.Radial.cellAt (radialBank.tables.partitions.get index) cell).upper := by
  rewrite [radialBank.tables.matrixOriginal index, radialBank.tables.restrictedOriginal index]
  exact CellPrograms.restrictions_original (radialBank.tables.radial.get index) cell

/-- Each supplied floor table is the genuine same-cell radial denominator floor. -/
theorem saved_minimum (radialBank : ChordsRadialBank actual) (index : Fin leaves.length)
    (cell : Fin (radialBank.tables.partitions.get index).count) :
    (radialBank.tables.minimum.get index) cell = Line.Radial.floor
      (Line.Radial.quadrant (actual.first index) (actual.last index)
        (Line.Radial.cellAt (radialBank.tables.partitions.get index) cell))
      (actual.first index) (actual.last index) (Line.Radial.cellAt (radialBank.tables.partitions.get index) cell) := by
  rewrite [radialBank.tables.minimumOriginal index]
  exact CellPrograms.minima_original (radialBank.tables.radial.get index) cell

/-- The supplied programme and physical tables inherit admission from the same retained radial source cells. -/
theorem saved_admitted (radialBank : ChordsRadialBank actual) (index : Fin leaves.length)
    (cell : Fin (radialBank.tables.partitions.get index).count) :
    ((radialBank.programs.programs.get index) cell).Admits
      (((radialBank.programs.physicalRows.get index).get cell).turningCoefficient parameter) := by
  rewrite [radialBank.programs.programsOriginal index, radialBank.programs.physicalOriginal index]
  exact CellPrograms.programs_admitted (radialBank.tables.radial.get index) cell

/-- Adopt the supplied original occurrence list in the same saved physical-cut path. -/
theorem saved_path (firstPoint lastPoint : Canonical)
    (firstPointOriginal : firstPoint = actual.points 0)
    (lastPointOriginal : lastPoint = actual.points (Fin.last actual.word.length))
    (word : List (Fin leaves.length)) (wordOriginal : word = actual.positions) :
    PathBoundary.PathEndpoints actual.first actual.last word firstPoint lastPoint :=
  Eq.ndrec (motive := fun items => PathBoundary.PathEndpoints actual.first actual.last items firstPoint lastPoint)
    (canonical_path actual firstPoint lastPoint firstPointOriginal lastPointOriginal) wordOriginal.symm

set_option genInjectivity false in
/-- Retained whole-root winding comparison, cover provenance and leaf denominator domain for a chord bank. -/
structure ChordsWholeContext (_actual : Chords bank parameter) where
  /-- The retained independent whole-root winding comparison. -/
  whole : Path.Winding.Comparison root.edge parameter
  /-- Exact interval readback tying the whole comparison to the root interval. -/
  intervalOriginal : whole.interval = rootInterval
  /-- Exact cover provenance tying the root cover to the whole comparison's cover. -/
  coverOriginal : rootCover = Eq.ndrec (motive := fun span => Path.Cover root.edge span)
    whole.traversal.cover intervalOriginal
  /-- Nonzero denominator evidence across every covered leaf interval. -/
  domain : ∀ index : Fin leaves.length, ∀ time,
    (leaves[index.val]'index.isLt).1.Contains time → rootCurve.denominatorAt time ≠ 0

set_option genInjectivity false in
/-- Retained physical endpoints, cut-table readbacks and endpoint denominator evidence for a chord bank. -/
structure ChordsEndpointsContext (whole : Path.Winding.Comparison root.edge parameter) where
  /-- The retained initial physical cut point. -/
  firstPoint : Canonical
  /-- The retained terminal physical cut point. -/
  lastPoint : Canonical
  /-- Exact initial cut-point readback. -/
  firstPointOriginal : firstPoint = actual.points 0
  /-- Exact terminal cut-point readback. -/
  lastPointOriginal : lastPoint = actual.points (Fin.last actual.word.length)
  /-- Nonzero denominator evidence at the whole comparison's lower endpoint. -/
  firstDefined : rootCurve.denominatorAt whole.interval.lower ≠ 0
  /-- Nonzero denominator evidence at the whole comparison's upper endpoint. -/
  lastDefined : rootCurve.denominatorAt whole.interval.upper ≠ 0

set_option genInjectivity false in
/-- Retained executable word, canonical source, period program, cell inventory, geometric fold and endpoint prefixes. -/
structure ChordsPrefixWordData (wholeCtx : ChordsWholeContext actual) (radialBank : ChordsRadialBank actual) where
  /-- The retained ordered leaf-position word. -/
  word : List (Fin leaves.length)
  /-- The retained canonical diamond source in the same parameter. -/
  canonical : Source parameter
  /-- The retained certified period program. -/
  period : CertifiedProgram.Program periodOperations
  /-- The flattened list of radial cell occurrences along the word. -/
  occurrences : List (Primitive.CellOccurrence (point := fun point : Canonical => point)
    (starts := actual.first) (finishes := actual.last) radialBank.tables.partitions)
  /-- The retained whole geometric fold of the radial cell occurrences. -/
  geometric : GeometricApproximation
  /-- The retained initial endpoint prefix on the canonical source. -/
  initial : Endpoint.Prefix canonical wholeCtx.whole.traversal.initial.direction
  /-- The retained terminal endpoint prefix on the canonical source. -/
  terminal : Endpoint.Prefix canonical wholeCtx.whole.traversal.terminal.direction

set_option genInjectivity false in
/-- Defining position-word, period, cell-inventory and geometric-fold laws for `ChordsPrefixWordData`. -/
structure ChordsPrefixWordLaws (wholeCtx : ChordsWholeContext actual) (radialBank : ChordsRadialBank actual)
    (data : ChordsPrefixWordData actual wholeCtx radialBank) : Type where
  /-- Exact position-list readback. -/
  word_eq : data.word = actual.positions
  /-- Exact period-program provenance. -/
  period_eq : data.period = data.canonical.periodProgram
  /-- Exact word-cell inventory readback. -/
  occurrences_eq : data.occurrences = Primitive.wordCells (point := fun point : Canonical => point)
    (starts := actual.first) (finishes := actual.last) radialBank.tables.partitions data.word
  /-- Exact radial geometric-sum provenance. -/
  geometric_eq : data.geometric = RefinementProgram.geometricSum
    (data.occurrences.map (fun occurrence => (radialBank.programs.programs.get occurrence.1) occurrence.2))

set_option genInjectivity false in
/-- Retained word index list, canonical source, flattened cell inventory, geometric fold and endpoint prefixes. -/
structure ChordsPrefixWord (wholeCtx : ChordsWholeContext actual) (radialBank : ChordsRadialBank actual) where
  /-- The retained executable word, canonical source, period, occurrences, geometric fold and endpoint prefixes. -/
  data : ChordsPrefixWordData actual wholeCtx radialBank
  /-- The defining word, period, inventory and geometric-fold provenance laws. -/
  laws : ChordsPrefixWordLaws actual wholeCtx radialBank data

namespace ChordsPrefixWord

variable {actual}

/-- Read the retained ordered leaf-position word. -/
abbrev word {wholeCtx : ChordsWholeContext actual} {radialBank : ChordsRadialBank actual}
    (wordCtx : ChordsPrefixWord actual wholeCtx radialBank) : List (Fin leaves.length) := wordCtx.data.word

/-- Exact position-list readback. -/
theorem wordOriginal {wholeCtx : ChordsWholeContext actual} {radialBank : ChordsRadialBank actual}
    (wordCtx : ChordsPrefixWord actual wholeCtx radialBank) : wordCtx.word = actual.positions :=
  wordCtx.laws.word_eq

/-- Read the retained canonical diamond source in the same parameter. -/
abbrev canonical {wholeCtx : ChordsWholeContext actual} {radialBank : ChordsRadialBank actual}
    (wordCtx : ChordsPrefixWord actual wholeCtx radialBank) : Source parameter := wordCtx.data.canonical

/-- Read the retained certified period program. -/
abbrev period {wholeCtx : ChordsWholeContext actual} {radialBank : ChordsRadialBank actual}
    (wordCtx : ChordsPrefixWord actual wholeCtx radialBank) : CertifiedProgram.Program periodOperations :=
  wordCtx.data.period

/-- Exact period-program provenance. -/
theorem periodOriginal {wholeCtx : ChordsWholeContext actual} {radialBank : ChordsRadialBank actual}
    (wordCtx : ChordsPrefixWord actual wholeCtx radialBank) : wordCtx.period = wordCtx.canonical.periodProgram :=
  wordCtx.laws.period_eq

/-- Read the flattened list of radial cell occurrences along the word. -/
abbrev occurrences {wholeCtx : ChordsWholeContext actual} {radialBank : ChordsRadialBank actual}
    (wordCtx : ChordsPrefixWord actual wholeCtx radialBank) :
    List (Primitive.CellOccurrence (point := fun point : Canonical => point)
      (starts := actual.first) (finishes := actual.last) radialBank.tables.partitions) :=
  wordCtx.data.occurrences

/-- Exact word-cell inventory readback. -/
theorem occurrencesOriginal {wholeCtx : ChordsWholeContext actual} {radialBank : ChordsRadialBank actual}
    (wordCtx : ChordsPrefixWord actual wholeCtx radialBank) :
    wordCtx.occurrences = Primitive.wordCells (point := fun point : Canonical => point)
      (starts := actual.first) (finishes := actual.last) radialBank.tables.partitions wordCtx.word :=
  wordCtx.laws.occurrences_eq

/-- Read the retained whole geometric fold of the radial cell occurrences. -/
abbrev geometric {wholeCtx : ChordsWholeContext actual} {radialBank : ChordsRadialBank actual}
    (wordCtx : ChordsPrefixWord actual wholeCtx radialBank) : GeometricApproximation := wordCtx.data.geometric

/-- Exact radial geometric-sum provenance. -/
theorem geometricOriginal {wholeCtx : ChordsWholeContext actual} {radialBank : ChordsRadialBank actual}
    (wordCtx : ChordsPrefixWord actual wholeCtx radialBank) :
    wordCtx.geometric = RefinementProgram.geometricSum
      (wordCtx.occurrences.map (fun occurrence => (radialBank.programs.programs.get occurrence.1) occurrence.2)) :=
  wordCtx.laws.geometric_eq

/-- Read the retained initial endpoint prefix on the canonical source. -/
abbrev initial {wholeCtx : ChordsWholeContext actual} {radialBank : ChordsRadialBank actual}
    (wordCtx : ChordsPrefixWord actual wholeCtx radialBank) :
    Endpoint.Prefix wordCtx.canonical wholeCtx.whole.traversal.initial.direction := wordCtx.data.initial

/-- Read the retained terminal endpoint prefix on the canonical source. -/
abbrev terminal {wholeCtx : ChordsWholeContext actual} {radialBank : ChordsRadialBank actual}
    (wordCtx : ChordsPrefixWord actual wholeCtx radialBank) :
    Endpoint.Prefix wordCtx.canonical wholeCtx.whole.traversal.terminal.direction := wordCtx.data.terminal

end ChordsPrefixWord

set_option genInjectivity false in
/-- Retained executable raw endpoint/period geometric folds and assembled endpoint fold pairs. -/
structure ChordsPrefixFoldsData where
  /-- The retained raw output and geometric fold for the initial endpoint prefix. -/
  firstRaw : CoherentNamed × GeometricApproximation
  /-- The retained raw output and geometric fold for the terminal endpoint prefix. -/
  lastRaw : CoherentNamed × GeometricApproximation
  /-- The retained output and geometric fold for the canonical period word. -/
  periodFold : CoherentNamed × GeometricApproximation
  /-- The assembled initial endpoint fold pair. -/
  firstFold : CoherentNamed × GeometricApproximation
  /-- The assembled terminal endpoint fold pair. -/
  lastFold : CoherentNamed × GeometricApproximation

set_option genInjectivity false in
/-- Defining raw geometric-sum and assembled-fold readback laws for `ChordsPrefixFoldsData`. -/
structure ChordsPrefixFoldsLaws (wholeCtx : ChordsWholeContext actual) (radialBank : ChordsRadialBank actual)
    (wordCtx : ChordsPrefixWord actual wholeCtx radialBank) (data : ChordsPrefixFoldsData) : Type where
  /-- Exact geometric-sum readback for the initial raw prefix. -/
  firstRaw_eq : data.firstRaw.2 = RefinementProgram.geometricSum
    ((Endpoint.occurrences wordCtx.initial.quadrant).map
      (Endpoint.program wordCtx.canonical wordCtx.initial.program))
  /-- Exact geometric-sum readback for the terminal raw prefix. -/
  lastRaw_eq : data.lastRaw.2 = RefinementProgram.geometricSum
    ((Endpoint.occurrences wordCtx.terminal.quadrant).map
      (Endpoint.program wordCtx.canonical wordCtx.terminal.program))
  /-- Exact geometric-sum readback for the canonical period word. -/
  periodGeometric_eq : data.periodFold.2 = RefinementProgram.geometricSum wordCtx.canonical.word
  /-- Exact assembled-fold readback for the initial endpoint. -/
  firstFold_eq : data.firstFold =
    Endpoint.ofFolds wordCtx.initial.quadrant wordCtx.initial.time data.firstRaw data.periodFold
  /-- Exact assembled-fold readback for the terminal endpoint. -/
  lastFold_eq : data.lastFold =
    Endpoint.ofFolds wordCtx.terminal.quadrant wordCtx.terminal.time data.lastRaw data.periodFold

set_option genInjectivity false in
/-- Retained raw endpoint/period geometric folds and assembled endpoint fold pairs for a prefix comparison. -/
structure ChordsPrefixFolds (wholeCtx : ChordsWholeContext actual) (radialBank : ChordsRadialBank actual)
    (wordCtx : ChordsPrefixWord actual wholeCtx radialBank) where
  /-- The retained executable raw and assembled endpoint/period geometric folds. -/
  data : ChordsPrefixFoldsData
  /-- The defining geometric-sum and assembled-fold readback laws. -/
  laws : ChordsPrefixFoldsLaws actual wholeCtx radialBank wordCtx data

namespace ChordsPrefixFolds

variable {actual}

/-- Read the retained raw output and geometric fold for the initial endpoint prefix. -/
abbrev firstRaw {wholeCtx : ChordsWholeContext actual} {radialBank : ChordsRadialBank actual}
    {wordCtx : ChordsPrefixWord actual wholeCtx radialBank}
    (folds : ChordsPrefixFolds actual wholeCtx radialBank wordCtx) : CoherentNamed × GeometricApproximation :=
  folds.data.firstRaw

/-- Read the retained raw output and geometric fold for the terminal endpoint prefix. -/
abbrev lastRaw {wholeCtx : ChordsWholeContext actual} {radialBank : ChordsRadialBank actual}
    {wordCtx : ChordsPrefixWord actual wholeCtx radialBank}
    (folds : ChordsPrefixFolds actual wholeCtx radialBank wordCtx) : CoherentNamed × GeometricApproximation :=
  folds.data.lastRaw

/-- Read the retained output and geometric fold for the canonical period word. -/
abbrev periodFold {wholeCtx : ChordsWholeContext actual} {radialBank : ChordsRadialBank actual}
    {wordCtx : ChordsPrefixWord actual wholeCtx radialBank}
    (folds : ChordsPrefixFolds actual wholeCtx radialBank wordCtx) : CoherentNamed × GeometricApproximation :=
  folds.data.periodFold

/-- Read the assembled initial endpoint fold pair. -/
abbrev firstFold {wholeCtx : ChordsWholeContext actual} {radialBank : ChordsRadialBank actual}
    {wordCtx : ChordsPrefixWord actual wholeCtx radialBank}
    (folds : ChordsPrefixFolds actual wholeCtx radialBank wordCtx) : CoherentNamed × GeometricApproximation :=
  folds.data.firstFold

/-- Read the assembled terminal endpoint fold pair. -/
abbrev lastFold {wholeCtx : ChordsWholeContext actual} {radialBank : ChordsRadialBank actual}
    {wordCtx : ChordsPrefixWord actual wholeCtx radialBank}
    (folds : ChordsPrefixFolds actual wholeCtx radialBank wordCtx) : CoherentNamed × GeometricApproximation :=
  folds.data.lastFold

/-- Exact geometric-sum readback for the initial raw prefix. -/
theorem firstRawOriginal {wholeCtx : ChordsWholeContext actual} {radialBank : ChordsRadialBank actual}
    {wordCtx : ChordsPrefixWord actual wholeCtx radialBank}
    (folds : ChordsPrefixFolds actual wholeCtx radialBank wordCtx) :
    folds.firstRaw.2 = RefinementProgram.geometricSum
      ((Endpoint.occurrences wordCtx.initial.quadrant).map
        (Endpoint.program wordCtx.canonical wordCtx.initial.program)) :=
  folds.laws.firstRaw_eq

/-- Exact geometric-sum readback for the terminal raw prefix. -/
theorem lastRawOriginal {wholeCtx : ChordsWholeContext actual} {radialBank : ChordsRadialBank actual}
    {wordCtx : ChordsPrefixWord actual wholeCtx radialBank}
    (folds : ChordsPrefixFolds actual wholeCtx radialBank wordCtx) :
    folds.lastRaw.2 = RefinementProgram.geometricSum
      ((Endpoint.occurrences wordCtx.terminal.quadrant).map
        (Endpoint.program wordCtx.canonical wordCtx.terminal.program)) :=
  folds.laws.lastRaw_eq

/-- Exact geometric-sum readback for the canonical period word. -/
theorem periodGeometricOriginal {wholeCtx : ChordsWholeContext actual} {radialBank : ChordsRadialBank actual}
    {wordCtx : ChordsPrefixWord actual wholeCtx radialBank}
    (folds : ChordsPrefixFolds actual wholeCtx radialBank wordCtx) :
    folds.periodFold.2 = RefinementProgram.geometricSum wordCtx.canonical.word :=
  folds.laws.periodGeometric_eq

/-- Exact assembled-fold readback for the initial endpoint. -/
theorem firstFoldOriginal {wholeCtx : ChordsWholeContext actual} {radialBank : ChordsRadialBank actual}
    {wordCtx : ChordsPrefixWord actual wholeCtx radialBank}
    (folds : ChordsPrefixFolds actual wholeCtx radialBank wordCtx) :
    folds.firstFold =
      Endpoint.ofFolds wordCtx.initial.quadrant wordCtx.initial.time folds.firstRaw folds.periodFold :=
  folds.laws.firstFold_eq

/-- Exact assembled-fold readback for the terminal endpoint. -/
theorem lastFoldOriginal {wholeCtx : ChordsWholeContext actual} {radialBank : ChordsRadialBank actual}
    {wordCtx : ChordsPrefixWord actual wholeCtx radialBank}
    (folds : ChordsPrefixFolds actual wholeCtx radialBank wordCtx) :
    folds.lastFold =
      Endpoint.ofFolds wordCtx.terminal.quadrant wordCtx.terminal.time folds.lastRaw folds.periodFold :=
  folds.laws.lastFold_eq

end ChordsPrefixFolds

set_option genInjectivity false in
/-- Retained executable cell heads, canonical quarter heads and endpoint prefix head outputs. -/
structure ChordsPrefixHeadsData (radialBank : ChordsRadialBank actual) where
  /-- The retained output head for every radial cell occurrence. -/
  heads : Primitive.CellOccurrence (point := fun point : Canonical => point)
    (starts := actual.first) (finishes := actual.last) radialBank.tables.partitions → CoherentNamed
  /-- The retained four canonical quarter output heads. -/
  quarters : VectorData CoherentNamed 4
  /-- The retained output head of the initial endpoint prefix program. -/
  initialOutput : CoherentNamed
  /-- The retained output head of the terminal endpoint prefix program. -/
  terminalOutput : CoherentNamed

set_option genInjectivity false in
/-- Defining cell-head, quarter-head and prefix-head readback laws for `ChordsPrefixHeadsData`. -/
structure ChordsPrefixHeadsLaws (wholeCtx : ChordsWholeContext actual) (radialBank : ChordsRadialBank actual)
    (wordCtx : ChordsPrefixWord actual wholeCtx radialBank)
    (data : ChordsPrefixHeadsData actual radialBank) : Type where
  /-- Exact cell-head readbacks. -/
  heads_eq : ∀ occurrence,
    data.heads occurrence = ((radialBank.programs.programs.get occurrence.1) occurrence.2).output
  /-- Exact quarter-head readbacks. -/
  quarters_eq : ∀ index, data.quarters index = (wordCtx.canonical.programs index).output
  /-- Exact initial prefix-head readback. -/
  initialOutput_eq : data.initialOutput = wordCtx.initial.program.output
  /-- Exact terminal prefix-head readback. -/
  terminalOutput_eq : data.terminalOutput = wordCtx.terminal.program.output

set_option genInjectivity false in
/-- Retained cell heads, canonical quarter heads and endpoint prefix head outputs for a prefix comparison. -/
structure ChordsPrefixHeads (wholeCtx : ChordsWholeContext actual) (radialBank : ChordsRadialBank actual)
    (wordCtx : ChordsPrefixWord actual wholeCtx radialBank) where
  /-- The retained executable cell heads, canonical quarter heads and endpoint prefix head outputs. -/
  data : ChordsPrefixHeadsData actual radialBank
  /-- The defining head readback laws. -/
  laws : ChordsPrefixHeadsLaws actual wholeCtx radialBank wordCtx data

namespace ChordsPrefixHeads

variable {actual}

/-- Read the retained output head for every radial cell occurrence. -/
abbrev heads {wholeCtx : ChordsWholeContext actual} {radialBank : ChordsRadialBank actual}
    {wordCtx : ChordsPrefixWord actual wholeCtx radialBank}
    (prefixHeads : ChordsPrefixHeads actual wholeCtx radialBank wordCtx) :
    Primitive.CellOccurrence (point := fun point : Canonical => point)
      (starts := actual.first) (finishes := actual.last) radialBank.tables.partitions → CoherentNamed :=
  prefixHeads.data.heads

/-- Exact cell-head readbacks. -/
theorem headsOriginal {wholeCtx : ChordsWholeContext actual} {radialBank : ChordsRadialBank actual}
    {wordCtx : ChordsPrefixWord actual wholeCtx radialBank}
    (prefixHeads : ChordsPrefixHeads actual wholeCtx radialBank wordCtx) :
    ∀ occurrence,
      prefixHeads.heads occurrence = ((radialBank.programs.programs.get occurrence.1) occurrence.2).output :=
  prefixHeads.laws.heads_eq

/-- Read the retained four canonical quarter output heads. -/
abbrev quarters {wholeCtx : ChordsWholeContext actual} {radialBank : ChordsRadialBank actual}
    {wordCtx : ChordsPrefixWord actual wholeCtx radialBank}
    (prefixHeads : ChordsPrefixHeads actual wholeCtx radialBank wordCtx) : VectorData CoherentNamed 4 :=
  prefixHeads.data.quarters

/-- Exact quarter-head readbacks. -/
theorem quartersOriginal {wholeCtx : ChordsWholeContext actual} {radialBank : ChordsRadialBank actual}
    {wordCtx : ChordsPrefixWord actual wholeCtx radialBank}
    (prefixHeads : ChordsPrefixHeads actual wholeCtx radialBank wordCtx) :
    ∀ index, prefixHeads.quarters index = (wordCtx.canonical.programs index).output :=
  prefixHeads.laws.quarters_eq

/-- Read the retained output head of the initial endpoint prefix program. -/
abbrev initialOutput {wholeCtx : ChordsWholeContext actual} {radialBank : ChordsRadialBank actual}
    {wordCtx : ChordsPrefixWord actual wholeCtx radialBank}
    (prefixHeads : ChordsPrefixHeads actual wholeCtx radialBank wordCtx) : CoherentNamed :=
  prefixHeads.data.initialOutput

/-- Read the retained output head of the terminal endpoint prefix program. -/
abbrev terminalOutput {wholeCtx : ChordsWholeContext actual} {radialBank : ChordsRadialBank actual}
    {wordCtx : ChordsPrefixWord actual wholeCtx radialBank}
    (prefixHeads : ChordsPrefixHeads actual wholeCtx radialBank wordCtx) : CoherentNamed :=
  prefixHeads.data.terminalOutput

/-- Exact initial prefix-head readback. -/
theorem initialOutputOriginal {wholeCtx : ChordsWholeContext actual} {radialBank : ChordsRadialBank actual}
    {wordCtx : ChordsPrefixWord actual wholeCtx radialBank}
    (prefixHeads : ChordsPrefixHeads actual wholeCtx radialBank wordCtx) :
    prefixHeads.initialOutput = wordCtx.initial.program.output := prefixHeads.laws.initialOutput_eq

/-- Exact terminal prefix-head readback. -/
theorem terminalOutputOriginal {wholeCtx : ChordsWholeContext actual} {radialBank : ChordsRadialBank actual}
    {wordCtx : ChordsPrefixWord actual wholeCtx radialBank}
    (prefixHeads : ChordsPrefixHeads actual wholeCtx radialBank wordCtx) :
    prefixHeads.terminalOutput = wordCtx.terminal.program.output := prefixHeads.laws.terminalOutput_eq

end ChordsPrefixHeads

set_option genInjectivity false in
/-- Retained radial output fold and raw/period output-sum readbacks for a prefix comparison. -/
structure ChordsPrefixOutputs (wholeCtx : ChordsWholeContext actual) (radialBank : ChordsRadialBank actual)
    (wordCtx : ChordsPrefixWord actual wholeCtx radialBank)
    (folds : ChordsPrefixFolds actual wholeCtx radialBank wordCtx) where
  /-- The retained complete output fold of the radial cell occurrences. -/
  sourceOutput : CoherentNamed
  /-- Exact radial output-sum provenance. -/
  sourceOutputOriginal : sourceOutput = RefinementProgram.outputSum
    (wordCtx.occurrences.map (fun occurrence => (radialBank.programs.programs.get occurrence.1) occurrence.2))
  /-- Exact output-sum readback for the initial raw prefix. -/
  firstRawOutput : folds.firstRaw.1 = RefinementProgram.outputSum
    ((Endpoint.occurrences wordCtx.initial.quadrant).map
      (Endpoint.program wordCtx.canonical wordCtx.initial.program))
  /-- Exact output-sum readback for the terminal raw prefix. -/
  lastRawOutput : folds.lastRaw.1 = RefinementProgram.outputSum
    ((Endpoint.occurrences wordCtx.terminal.quadrant).map
      (Endpoint.program wordCtx.canonical wordCtx.terminal.program))
  /-- Exact output-sum readback for the canonical period word. -/
  periodOutputOriginal : folds.periodFold.1 = RefinementProgram.outputSum wordCtx.canonical.word

set_option genInjectivity false in
/-- Bundled prefix-comparison word, folds, heads, outputs and completed controller provenance. -/
structure ChordsPrefixContext (wholeCtx : ChordsWholeContext actual)
    (endpoints : ChordsEndpointsContext actual wholeCtx.whole) (radialBank : ChordsRadialBank actual) where
  /-- The retained word, canonical source, cell inventory, geometric fold and endpoint prefixes. -/
  wordCtx : ChordsPrefixWord actual wholeCtx radialBank
  /-- The retained raw and assembled endpoint/period geometric folds. -/
  folds : ChordsPrefixFolds actual wholeCtx radialBank wordCtx
  /-- The retained cell heads, quarter heads and endpoint prefix heads. -/
  heads : ChordsPrefixHeads actual wholeCtx radialBank wordCtx
  /-- The retained radial output fold and raw/period output-sum readbacks. -/
  outputs : ChordsPrefixOutputs actual wholeCtx radialBank wordCtx folds
  /-- The retained completed radial-to-canonical named equivalence at the chord-scan crossing count. -/
  controller : NamedEquivalent outputs.sourceOutput.name
    (CoherentNamed.add (Additive.subtractName folds.lastFold.1 folds.firstFold.1)
      (CoherentNamed.mul (CoherentNamed.Coherence.exact
        (Primitive.wordCrossings actual.comparisons wordCtx.word : Canonical)) folds.periodFold.1)).name
  /-- Exact constructor provenance identifying `controller` with `word_output_equivalent_of_prefixes`. -/
  controllerOriginal : controller = Primitive.word_output_equivalent_of_prefixes
    wordCtx.canonical wordCtx.period wordCtx.periodOriginal
    (fun point : Canonical => point) actual.first actual.last actual.curves actual.curves_original
    actual.preparations actual.comparisons radialBank.tables.partitions radialBank.tables.matrices
    radialBank.tables.restricted radialBank.tables.minimum
    (saved_matrices actual radialBank) (saved_restricted actual radialBank) (saved_minimum actual radialBank)
    radialBank.programs.physicalRows radialBank.programs.projectedRows radialBank.programs.programs
    (saved_admitted actual radialBank)
    (saved_path actual endpoints.firstPoint endpoints.lastPoint endpoints.firstPointOriginal
      endpoints.lastPointOriginal wordCtx.word wordCtx.wordOriginal)
    wordCtx.occurrences wordCtx.occurrencesOriginal wordCtx.geometric wordCtx.geometricOriginal
    wholeCtx.whole.traversal.initial.direction wholeCtx.whole.traversal.terminal.direction
    wordCtx.initial wordCtx.terminal
    (first_nonzero actual wholeCtx.whole wholeCtx.intervalOriginal endpoints.firstPoint
      endpoints.firstPointOriginal endpoints.firstDefined)
    (last_nonzero actual wholeCtx.whole wholeCtx.intervalOriginal endpoints.lastPoint
      endpoints.lastPointOriginal endpoints.lastDefined)
    (first_phase actual wholeCtx.whole wholeCtx.intervalOriginal endpoints.firstPoint
      endpoints.firstPointOriginal endpoints.firstDefined)
    (last_phase actual wholeCtx.whole wholeCtx.intervalOriginal endpoints.lastPoint
      endpoints.lastPointOriginal endpoints.lastDefined)
    folds.firstRaw folds.lastRaw folds.periodFold folds.firstFold folds.lastFold
    folds.firstRawOriginal folds.lastRawOriginal folds.periodGeometricOriginal
    folds.firstFoldOriginal folds.lastFoldOriginal heads.heads heads.headsOriginal
    heads.quarters heads.quartersOriginal heads.initialOutput heads.terminalOutput
    heads.initialOutputOriginal heads.terminalOutputOriginal outputs.sourceOutput outputs.sourceOutputOriginal
    outputs.firstRawOutput outputs.lastRawOutput outputs.periodOutputOriginal

/-- Adopt a genuine completed radial-prefix comparison with its same exhaustive physical cover and independent scan.

The retained chord-index path supplies physical incidence. Original root
samples, true endpoint quotient domains and zero exclusion derive both
canonical prefix phases. Original radial cache readbacks derive admissions,
matrices, restrictions and floors; the actual cover and chord scans derive
the complete signed period count. The supplied comparison is retained by
its exact original constructor equation, preserving every whole/head/fold
observation and controller without replaying a programme or comparison.
-/
def output_equivalent_ofPrefixComparison (wholeCtx : ChordsWholeContext actual)
    (endpoints : ChordsEndpointsContext actual wholeCtx.whole) (radialBank : ChordsRadialBank actual)
    (prefixCtx : ChordsPrefixContext actual wholeCtx endpoints radialBank) :
    NamedEquivalent prefixCtx.outputs.sourceOutput.name
      (CoherentNamed.add (Additive.subtractName prefixCtx.folds.lastFold.1 prefixCtx.folds.firstFold.1)
        (CoherentNamed.mul (CoherentNamed.Coherence.exact (wholeCtx.whole.traversal.crossings : Canonical))
          prefixCtx.folds.periodFold.1)).name := by
  let retained := Eq.ndrec (motive := fun _ => NamedEquivalent prefixCtx.outputs.sourceOutput.name
    (CoherentNamed.add (Additive.subtractName prefixCtx.folds.lastFold.1 prefixCtx.folds.firstFold.1)
      (CoherentNamed.mul (CoherentNamed.Coherence.exact
        (Primitive.wordCrossings actual.comparisons prefixCtx.wordCtx.word : Canonical))
        prefixCtx.folds.periodFold.1)).name)
    prefixCtx.controller prefixCtx.controllerOriginal
  have coefficient := (congrArg (Primitive.wordCrossings actual.comparisons) prefixCtx.wordCtx.wordOriginal).trans
    (canonical_count actual wholeCtx.whole wholeCtx.intervalOriginal wholeCtx.coverOriginal wholeCtx.domain)
  exact Eq.ndrec (motive := fun count : Int => NamedEquivalent prefixCtx.outputs.sourceOutput.name
    (CoherentNamed.add (Additive.subtractName prefixCtx.folds.lastFold.1 prefixCtx.folds.firstFold.1)
      (CoherentNamed.mul (CoherentNamed.Coherence.exact (count : Canonical))
        prefixCtx.folds.periodFold.1)).name) retained coefficient

/-- Scalar count transport agrees with the exact target-name transport on the same comparison value. -/
private theorem count_cast (source : CoherentNamed) (reading : Int → CoherentNamed) {first last : Int}
    (controller : NamedEquivalent source.name (reading first).name) (equal : first = last) :
    Eq.ndrec (motive := fun count => NamedEquivalent source.name (reading count).name) controller equal =
      Eq.mp (congrArg (fun target : CoherentNamed => NamedEquivalent source.name target.name)
        (congrArg reading equal)) controller := by
  cases equal
  rfl

/-- The general cover adopter retains the complete prior target-transport value of its supplied prefix controller.

The scalar equality parameter identifies an already retained old transport;
the operation itself derives its count from original cover geometry. This
law compares complete controller values and does not supply a desired
source or scanner relation to the construction.
-/
theorem output_equivalent_ofPrefixComparison_original (wholeCtx : ChordsWholeContext actual)
    (endpoints : ChordsEndpointsContext actual wholeCtx.whole) (radialBank : ChordsRadialBank actual)
    (prefixCtx : ChordsPrefixContext actual wholeCtx endpoints radialBank)
    (countOriginal : Primitive.wordCrossings actual.comparisons prefixCtx.wordCtx.word =
      wholeCtx.whole.traversal.crossings) :
    output_equivalent_ofPrefixComparison actual wholeCtx endpoints radialBank prefixCtx =
      Eq.mp (congrArg (fun target : CoherentNamed => NamedEquivalent prefixCtx.outputs.sourceOutput.name target.name)
        (congrArg (fun count : Int => CoherentNamed.add
          (Additive.subtractName prefixCtx.folds.lastFold.1 prefixCtx.folds.firstFold.1)
          (CoherentNamed.mul (CoherentNamed.Coherence.exact (count : Canonical)) prefixCtx.folds.periodFold.1))
          countOriginal))
        prefixCtx.controller := by
  rcases prefixCtx with ⟨wordCtx, folds, heads, outputs, controller, controllerOriginal⟩
  cases controllerOriginal
  dsimp only [output_equivalent_ofPrefixComparison]
  exact count_cast outputs.sourceOutput (fun count : Int => CoherentNamed.add
    (Additive.subtractName folds.lastFold.1 folds.firstFold.1)
    (CoherentNamed.mul (CoherentNamed.Coherence.exact (count : Canonical)) folds.periodFold.1)) _ countOriginal

open Purelib.Riemann.Periods

/-- Complete original scan provenance retains its actual signed integer through a displayed edge owner. -/
private theorem comparison_count {first last : Polynomial.Dense.Rational.Pair.Path.Basic.PolynomialEdge}
    (source : Path.Winding.Comparison first parameter) (target : Path.Winding.Comparison last parameter)
    (edgeOriginal : first = last) (original : HEq source target) :
    source.traversal.crossings = target.traversal.crossings := by
  cases edgeOriginal
  exact congrArg (fun value => value.traversal.crossings) (eq_of_heq original)

/-- The displayed original chord scans have the independent whole scanner's actual retained integer.

Complete comparison provenance retains every resolution, cover and endpoint
cache. The original exhaustive cover supplies the integer; no scalar count
or winding identity is accepted as an input.
-/
theorem canonical_count_ofComparisons (whole : Path.Winding.Comparison root.edge parameter)
    (intervalOriginal : whole.interval = rootInterval)
    (coverOriginal : rootCover = Eq.ndrec (motive := fun span => Path.Cover root.edge span)
      whole.traversal.cover intervalOriginal)
    (domain : ∀ index : Fin leaves.length, ∀ time,
      (leaves[index.val]'index.isLt).1.Contains time → rootCurve.denominatorAt time ≠ 0)
    {displayCurves : VectorData RationalCurve leaves.length}
    {displayWhole : DependentVector fun index : Fin leaves.length => Prepared (displayCurves index) 0 1}
    (displayScans : DependentVector fun index : Fin leaves.length =>
      Path.Winding.Comparison (displayWhole.get index).edge parameter)
    (edgesOriginal : ∀ index, (actual.preparations.get index).edge = (displayWhole.get index).edge)
    (scanOriginal : ∀ index, HEq (displayScans.get index) (actual.comparisons.get index))
    (items : List (Fin leaves.length)) (itemsOriginal : items = actual.positions) :
    Primitive.wordCrossings displayScans items = whole.traversal.crossings := by
  have same (word : List (Fin leaves.length)) :
      word.foldr (fun index total => (displayScans.get index).traversal.crossings + total) 0 =
        word.foldr (fun index total => (actual.comparisons.get index).traversal.crossings + total) 0 := by
    induction word with
    | nil => rfl
    | cons index remaining retained =>
      change (displayScans.get index).traversal.crossings + _ =
        (actual.comparisons.get index).traversal.crossings + _
      exact congrArg₂ Int.add (comparison_count _ _ (edgesOriginal index).symm (scanOriginal index)) retained
  exact (Primitive.wordCrossings_eq displayScans items).trans ((same items).trans
    ((Primitive.wordCrossings_eq actual.comparisons items).symm.trans
      ((congrArg (Primitive.wordCrossings actual.comparisons) itemsOriginal).trans
        (canonical_count actual whole intervalOriginal coverOriginal domain))))

/-- The independently computed whole raw winding retains both endpoint cuts and the genuine displayed chord count. -/
theorem canonical_raw_ofComparisons (whole : Path.Winding.Comparison root.edge parameter)
    (intervalOriginal : whole.interval = rootInterval)
    (coverOriginal : rootCover = Eq.ndrec (motive := fun span => Path.Cover root.edge span)
      whole.traversal.cover intervalOriginal)
    (domain : ∀ index : Fin leaves.length, ∀ time,
      (leaves[index.val]'index.isLt).1.Contains time → rootCurve.denominatorAt time ≠ 0)
    {displayCurves : VectorData RationalCurve leaves.length}
    {displayWhole : DependentVector fun index : Fin leaves.length => Prepared (displayCurves index) 0 1}
    (displayScans : DependentVector fun index : Fin leaves.length =>
      Path.Winding.Comparison (displayWhole.get index).edge parameter)
    (edgesOriginal : ∀ index, (actual.preparations.get index).edge = (displayWhole.get index).edge)
    (scanOriginal : ∀ index, HEq (displayScans.get index) (actual.comparisons.get index))
    (items : List (Fin leaves.length)) (itemsOriginal : items = actual.positions) :
    root.edge.doubledWinding = Path.Winding.quarterPhase root.edge root.edge.stop -
      Path.Winding.quarterPhase root.edge root.edge.start +
      4 * Primitive.wordCrossings displayScans items := by
  rewrite [canonical_count_ofComparisons actual whole intervalOriginal coverOriginal domain
    displayScans edgesOriginal scanOriginal items itemsOriginal]
  exact whole.raw_eq

/-- The original chord count retains the whole displacement winding and its actual endpoint cut carry. -/
theorem canonical_cut_ofComparisons (whole : Path.Winding.Comparison root.edge parameter)
    (intervalOriginal : whole.interval = rootInterval)
    (coverOriginal : rootCover = Eq.ndrec (motive := fun span => Path.Cover root.edge span)
      whole.traversal.cover intervalOriginal)
    (domain : ∀ index : Fin leaves.length, ∀ time,
      (leaves[index.val]'index.isLt).1.Contains time → rootCurve.denominatorAt time ≠ 0)
    {displayCurves : VectorData RationalCurve leaves.length}
    {displayWhole : DependentVector fun index : Fin leaves.length => Prepared (displayCurves index) 0 1}
    (displayScans : DependentVector fun index : Fin leaves.length =>
      Path.Winding.Comparison (displayWhole.get index).edge parameter)
    (edgesOriginal : ∀ index, (actual.preparations.get index).edge = (displayWhole.get index).edge)
    (scanOriginal : ∀ index, HEq (displayScans.get index) (actual.comparisons.get index))
    (items : List (Fin leaves.length)) (itemsOriginal : items = actual.positions) :
    Primitive.wordCrossings displayScans items = whole.traversal.turn.winding +
      Direction.branchCarry whole.traversal.initial.direction whole.traversal.terminal.direction :=
  (canonical_count_ofComparisons actual whole intervalOriginal coverOriginal domain
    displayScans edgesOriginal scanOriginal items itemsOriginal).trans whole.crossings_eq_winding_add_cut

/-- An original defined physical point identifies its retained sample's normalized ray coordinates. -/
private theorem sample_phase (time : Rational) (sample : Path.Sample root.edge parameter time)
    (point : Canonical) (original : point = rootCurve.point time)
    (defined : rootCurve.denominatorAt time ≠ 0) :
    sample.direction.value = Direction.normalizedPair (⟨point.re, point.im⟩ : Pair Rational parameter) := by
  have physical : root.position parameter time = (⟨point.re, point.im⟩ : Pair Rational parameter) :=
    Pair.ext (congrArg Canonical.re original).symm (congrArg Canonical.im original).symm
  have normalized := congrArg Direction.value sample.direction_eq
  exact normalized.symm.trans ((root.normalized_sample parameter time sample defined).trans
    (congrArg Direction.normalizedPair physical))

/-- The same original sample and actual denominator domain exclude a zero physical endpoint. -/
private theorem sample_point_nonzero (time : Rational) (sample : Path.Sample root.edge parameter time)
    (point : Canonical) (original : point = rootCurve.point time)
    (defined : rootCurve.denominatorAt time ≠ 0) : (⟨point.re, point.im⟩ : Pair Rational parameter) ≠ 0 := by
  intro zero
  apply sample.nonzero
  have physical : root.position parameter time = (⟨point.re, point.im⟩ : Pair Rational parameter) :=
    Pair.ext (congrArg Canonical.re original).symm (congrArg Canonical.im original).symm
  rewrite [root.value_eq parameter time defined, physical, zero]
  apply Pair.ext
  · change _ * (0 : Rational) = 0
    exact Fraction.Field.mul_zero_direct _
  · change _ * (0 : Rational) = 0
    exact Fraction.Field.mul_zero_direct _

/-- Derive the whole-scanner reading from the retained physical cell word and endpoint observations.

Actual radial admissions pay the original finite-sample comparison. Both
supplied endpoint observations and all four completed fold controllers are
consumed directly. Whole sample/domain geometry derives their endpoint
normalizations, while complete chord-scan provenance and the original
cover derive the signed coefficient. Neither a source balance nor a
phase/count/period identity is an input.
-/
def output_equivalent_ofPrefixObservations (whole : Path.Winding.Comparison root.edge parameter)
    (intervalOriginal : whole.interval = rootInterval)
    (coverOriginal : rootCover = Eq.ndrec (motive := fun span => Path.Cover root.edge span)
      whole.traversal.cover intervalOriginal)
    (domain : ∀ index : Fin leaves.length, ∀ time,
      (leaves[index.val]'index.isLt).1.Contains time → rootCurve.denominatorAt time ≠ 0)
    {Vertex : Type}
    (point : Vertex → Canonical) (starts finishes : Fin leaves.length → Vertex)
    (displayCurves : VectorData RationalCurve leaves.length)
    (displayCurvesOriginal : ∀ index, displayCurves index =
      Line.segment (point (starts index)) (point (finishes index)))
    (displayWhole : DependentVector fun index : Fin leaves.length => Prepared (displayCurves index) 0 1)
    (displayScans : DependentVector fun index : Fin leaves.length =>
      Path.Winding.Comparison (displayWhole.get index).edge parameter)
    (edgesOriginal : ∀ index, (actual.preparations.get index).edge = (displayWhole.get index).edge)
    (scanOriginal : ∀ index, HEq (displayScans.get index) (actual.comparisons.get index))
    (parts : DependentVector fun index : Fin leaves.length =>
      AxisPartition 0 1 (Line.Radial.cuts (point (starts index)) (point (finishes index))))
    (maps restrictions : DependentVector fun index : Fin leaves.length => VectorData (Matrix2 Rational)
      (parts.get index).count)
    (floors : DependentVector fun index : Fin leaves.length => VectorData Rational (parts.get index).count)
    (mapsOriginal : ∀ index cell, (maps.get index) cell = Line.Radial.parameterMatrix
      (Line.Radial.quadrant (point (starts index)) (point (finishes index)) (Line.Radial.cellAt (parts.get index) cell))
      (point (starts index)) (point (finishes index)))
    (restrictionsOriginal : ∀ index cell, (restrictions.get index) cell = Parameter.restrict ((maps.get index) cell)
      (Line.Radial.cellAt (parts.get index) cell).lower (Line.Radial.cellAt (parts.get index) cell).upper)
    (floorsOriginal : ∀ index cell, (floors.get index) cell = Line.Radial.floor
      (Line.Radial.quadrant (point (starts index)) (point (finishes index)) (Line.Radial.cellAt (parts.get index) cell))
      (point (starts index)) (point (finishes index)) (Line.Radial.cellAt (parts.get index) cell))
    (physicalCells : DependentVector fun index : Fin leaves.length =>
      DependentVector fun cell : Fin (parts.get index).count =>
      Prepared (displayCurves index) (Line.Radial.cellAt (parts.get index) cell).lower
        (Line.Radial.cellAt (parts.get index) cell).upper)
    (projectedCells : DependentVector fun index : Fin leaves.length =>
      DependentVector fun cell : Fin (parts.get index).count =>
      Prepared (Line.Radial.project (displayCurves index) ((maps.get index) cell))
        (Line.Radial.cellAt (parts.get index) cell).lower (Line.Radial.cellAt (parts.get index) cell).upper)
    (cellPrograms : DependentVector fun index : Fin leaves.length =>
      VectorData RefinementProgram (parts.get index).count)
    (cellAdmitted : ∀ index cell, ((cellPrograms.get index) cell).Admits
      (((physicalCells.get index).get cell).turningCoefficient parameter))
    (items : List (Fin leaves.length)) (itemsOriginal : items = actual.positions)
    (first last : Vertex) (incidence : PathBoundary.PathEndpoints starts finishes items first last)
    (initialPoint : point first = rootCurve.point whole.interval.lower)
    (terminalPoint : point last = rootCurve.point whole.interval.upper)
    (initialDefined : rootCurve.denominatorAt whole.interval.lower ≠ 0)
    (terminalDefined : rootCurve.denominatorAt whole.interval.upper ≠ 0)
    (canonical : Source parameter) (periodProgram : CertifiedProgram.Program periodOperations)
    (periodProgramOriginal : periodProgram = canonical.periodProgram)
    (cells : List (Primitive.CellOccurrence parts)) (cellsOriginal : cells = Primitive.wordCells parts items)
    (cellGeometric : GeometricApproximation) (cellGeometricOriginal : cellGeometric =
      RefinementProgram.geometricSum (cells.map (fun cell => (cellPrograms.get cell.1) cell.2)))
    (periodView : CoherentNamed × GeometricApproximation)
    (periodGeometricOriginal : periodView.2 = RefinementProgram.geometricSum canonical.word)
    (periodOutputOriginal : periodView.1 = RefinementProgram.outputSum canonical.word)
    (initialObservation : Endpoint.Observation canonical periodView whole.traversal.initial.direction)
    (terminalObservation : Endpoint.Observation canonical periodView whole.traversal.terminal.direction)
    (cellOutput : CoherentNamed) (cellOutputOriginal : cellOutput =
      RefinementProgram.outputSum (cells.map (fun cell => (cellPrograms.get cell.1) cell.2)))
    (cellCompared : NamedEquivalent cellOutput.name (PeriodMatrix.geometricNamed cellGeometric).name)
    (initialCompared : NamedEquivalent initialObservation.fold.1.name
      (PeriodMatrix.geometricNamed initialObservation.fold.2).name)
    (terminalCompared : NamedEquivalent terminalObservation.fold.1.name
      (PeriodMatrix.geometricNamed terminalObservation.fold.2).name)
    (periodCompared : NamedEquivalent periodView.1.name (PeriodMatrix.geometricNamed periodView.2).name) :
    Endpoint.Reading cellOutput initialObservation.fold.1 terminalObservation.fold.1 periodView.1
      whole.traversal.crossings := by
  let retained := Primitive.word_output_equivalent_ofPrefixComparisons canonical periodProgram periodProgramOriginal
    point starts finishes displayCurves displayCurvesOriginal displayWhole displayScans parts maps restrictions floors
    mapsOriginal restrictionsOriginal floorsOriginal physicalCells projectedCells cellPrograms cellAdmitted incidence
    cells cellsOriginal cellGeometric cellGeometricOriginal
    whole.traversal.initial.direction whole.traversal.terminal.direction
    initialObservation.initial terminalObservation.initial
    (sample_point_nonzero whole.interval.lower whole.traversal.initial (point first) initialPoint initialDefined)
    (sample_point_nonzero whole.interval.upper whole.traversal.terminal (point last) terminalPoint terminalDefined)
    (sample_phase whole.interval.lower whole.traversal.initial (point first) initialPoint initialDefined)
    (sample_phase whole.interval.upper whole.traversal.terminal (point last) terminalPoint terminalDefined)
    initialObservation.raw terminalObservation.raw periodView initialObservation.fold terminalObservation.fold
    initialObservation.raw_geometric terminalObservation.raw_geometric periodGeometricOriginal
    initialObservation.fold_eq terminalObservation.fold_eq cellOutput cellOutputOriginal
    initialObservation.raw_output terminalObservation.raw_output periodOutputOriginal
    cellCompared initialCompared terminalCompared periodCompared
  exact Eq.ndrec (motive := fun count => Endpoint.Reading cellOutput initialObservation.fold.1
    terminalObservation.fold.1 periodView.1 count) retained
    (canonical_count_ofComparisons actual whole intervalOriginal coverOriginal domain
      displayScans edgesOriginal scanOriginal items itemsOriginal)

end CoverSources.Chords

end Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared

namespace Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared.CoverSources.Chords

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat (Interval)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rectangle (AxisPartition)
open Purelib.Integration
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond (Source)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Riemann.Periods

open Purelib.Data.List
open Purelib.Data.List.OfFn.Basic (map_ofFn)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.Polynomial.Dense.Rational.Bounds
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)

open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Approximation.Gaussian

open Purelib.Geometry.Plane.Point.Vector (transform opposite)
open Purelib.Geometry.Triangles.Metric (Sector)

/-- A genuine generated cover retains its word count at another original comparison of the same edge.

The first comparison supplies the actual cover factory provenance. The
second retains its own resolution and endpoint samples; equality of both
raw-normalized original indices derives the signed count compatibility.
-/
theorem canonical_count_ofComparison
    {rootCurve : RationalCurve} {rootStart rootStop : Rational}
    {root : Prepared rootCurve rootStart rootStop} {rootInterval : Interval.Bounds}
    {rootCover : Path.Cover root.edge rootInterval} {leaves : List (Path.Cover.Leaf root.edge)}
    {physical : Fin leaves.length → Partition.Interval} {raw : RationalPolynomial}
    {lower upper numeratorBound parameter : Rational}
    {bank : CoverSources root rootInterval rootCover leaves physical raw lower upper numeratorBound}
    (actual : Chords bank parameter)
    (coverScan : Path.Winding.Comparison root.edge parameter)
    (coverInterval : coverScan.interval = rootInterval)
    (coverOriginal : rootCover = Eq.ndrec (motive := fun span => Path.Cover root.edge span)
      coverScan.traversal.cover coverInterval)
    (whole : Path.Winding.Comparison root.edge parameter)
    (domain : ∀ index : Fin leaves.length, ∀ time,
      (leaves[index.val]'index.isLt).1.Contains time → rootCurve.denominatorAt time ≠ 0) :
    Primitive.wordCrossings actual.comparisons actual.positions = whole.traversal.crossings :=
  (actual.canonical_count coverScan coverInterval coverOriginal domain).trans (coverScan.crossings_eq whole)

/-- The saved covered cell word has its canonical reading at an independently retained original scanner.

The generating comparison supplies only the actual cover and interval
factory equations. Both comparisons keep the same prepared edge; its true
endpoints and raw-normalized crossing law derive their compatibility.
Original cell tables, observations, saved fold and endpoint/period factors
feed the existing primitive engine without constructing another cache.
-/
def reading_ofObservations
    {rootCurve : RationalCurve} {rootStart rootStop : Rational}
    {root : Prepared rootCurve rootStart rootStop} {rootInterval : Interval.Bounds}
    {rootCover : Path.Cover root.edge rootInterval} {leaves : List (Path.Cover.Leaf root.edge)}
    {physical : Fin leaves.length → Partition.Interval} {raw : RationalPolynomial}
    {lower upper numeratorBound parameter : Rational}
    {bank : CoverSources root rootInterval rootCover leaves physical raw lower upper numeratorBound}
    (actual : Chords bank parameter)
    (coverScan : Path.Winding.Comparison root.edge parameter)
    (coverInterval : coverScan.interval = rootInterval)
    (coverOriginal : rootCover = Eq.ndrec (motive := fun span => Path.Cover root.edge span)
      coverScan.traversal.cover coverInterval)
    (whole : Path.Winding.Comparison root.edge parameter)
    (defined : ∀ time, whole.interval.Contains time → rootCurve.denominatorAt time ≠ 0)
    (parts : DependentVector fun index : Fin leaves.length =>
      AxisPartition 0 1 (cuts (actual.first index) (actual.last index)))
    (radial : DependentVector fun index : Fin leaves.length =>
      CellPrograms (actual.curves index) (actual.first index) (actual.last index) parameter (parts.get index))
    (tables : CellPrograms.Tables radial)
    (programs : DependentVector fun index : Fin leaves.length =>
      VectorData RefinementProgram (parts.get index).count)
    (programsOriginal : ∀ index, programs.get index = (CellPrograms.Tables.programs radial tables).get index)
    (cells : List (Primitive.CellOccurrence (point := fun point : Canonical => point)
      (starts := actual.first) (finishes := actual.last) parts))
    (cellsOriginal : cells = Primitive.wordCells (point := fun point : Canonical => point)
      (starts := actual.first) (finishes := actual.last) parts actual.positions)
    (observations : ∀ cell : Primitive.CellOccurrence (point := fun point : Canonical => point)
      (starts := actual.first) (finishes := actual.last) parts, ((programs.get cell.1) cell.2).Observation)
    (fold : Sum.ObservedFold (fun cell => (observations cell).output)
      (fun cell => (observations cell).geometric) cells)
    (canonical : Source parameter) (periodProgram : CertifiedProgram.Program periodOperations)
    (periodOriginal : periodProgram = canonical.periodProgram)
    (periodView : CoherentNamed × GeometricApproximation)
    (periodOutput : periodView.1 = RefinementProgram.outputSum canonical.word)
    (periodGeometric : periodView.2 = RefinementProgram.geometricSum canonical.word)
    (initial : Endpoint.Observation canonical periodView whole.traversal.initial.direction)
    (terminal : Endpoint.Observation canonical periodView whole.traversal.terminal.direction)
    (initialCompared : NamedEquivalent initial.fold.1.name (PeriodMatrix.geometricNamed initial.fold.2).name)
    (terminalCompared : NamedEquivalent terminal.fold.1.name (PeriodMatrix.geometricNamed terminal.fold.2).name)
    (periodCompared : NamedEquivalent periodView.1.name (PeriodMatrix.geometricNamed periodView.2).name) :
    Endpoint.Reading fold.value initial.fold.1 terminal.fold.1 periodView.1 whole.traversal.crossings := by
  have bounds_equal (left right : Interval.Bounds) (first : left.lower = right.lower)
      (last : left.upper = right.upper) : left = right := by
    cases left
    cases right
    cases first
    cases last
    rfl
  have wholeInterval : whole.interval = rootInterval :=
    (bounds_equal whole.interval coverScan.interval (whole.start_eq.trans coverScan.start_eq.symm)
      (whole.stop_eq.trans coverScan.stop_eq.symm)).trans coverInterval
  have firstDefined := defined whole.interval.lower ⟨Basic.le_refl _, whole.interval.valid⟩
  have lastDefined := defined whole.interval.upper ⟨whole.interval.valid, Basic.le_refl _⟩
  let first := actual.points 0
  let last := actual.points (Fin.last actual.word.length)
  have path := actual.saved_path first last rfl rfl actual.positions rfl
  let reading := Primitive.word_output_equivalent_ofObservations canonical periodProgram periodOriginal
    (fun point : Canonical => point) actual.first actual.last actual.curves actual.curves_original
    actual.preparations actual.comparisons parts radial tables programs programsOriginal
    path cells cellsOriginal observations fold
    whole.traversal.initial.direction whole.traversal.terminal.direction
    (actual.first_nonzero whole wholeInterval first rfl firstDefined)
    (actual.last_nonzero whole wholeInterval last rfl lastDefined)
    (actual.first_phase whole wholeInterval first rfl firstDefined)
    (actual.last_phase whole wholeInterval last rfl lastDefined)
    periodView periodOutput periodGeometric initial terminal initialCompared terminalCompared periodCompared
  have domain (index : Fin leaves.length) time
      (inside : (leaves[index.val]'index.isLt).1.Contains time) : rootCurve.denominatorAt time ≠ 0 := by
    have member : leaves[index.val]'index.isLt ∈ rootCover.leaves :=
      Eq.mp (congrArg (fun values => leaves[index.val]'index.isLt ∈ values) bank.leaves_original)
        (List.getElem_mem index.isLt)
    have bounds := rootCover.leaves_bounds _ member
    have coverInside : rootInterval.Contains time := ⟨bounds.1.trans inside.1, inside.2.trans bounds.2⟩
    exact defined time (Eq.mp (congrArg (fun span : Interval.Bounds => span.Contains time) wholeInterval.symm)
      coverInside)
  have scanned := actual.canonical_count_ofComparison coverScan coverInterval coverOriginal whole domain
  exact Eq.ndrec (motive := fun count => Endpoint.Reading fold.value initial.fold.1 terminal.fold.1 periodView.1 count)
    reading scanned

/-- The complete cover-reading factory retains its original primitive controller at the proved count index.

The two extra proofs name genuine interval/domain readbacks for the factory
equation. The constructor itself derives them from the original comparison
endpoints and cover; no count or source reading is accepted as evidence.
-/
theorem reading_ofObservations_original
    {rootCurve : RationalCurve} {rootStart rootStop : Rational}
    {root : Prepared rootCurve rootStart rootStop} {rootInterval : Interval.Bounds}
    {rootCover : Path.Cover root.edge rootInterval} {leaves : List (Path.Cover.Leaf root.edge)}
    {physical : Fin leaves.length → Partition.Interval} {raw : RationalPolynomial}
    {lower upper numeratorBound parameter : Rational}
    {bank : CoverSources root rootInterval rootCover leaves physical raw lower upper numeratorBound}
    (actual : Chords bank parameter)
    (coverScan : Path.Winding.Comparison root.edge parameter)
    (coverInterval : coverScan.interval = rootInterval)
    (coverOriginal : rootCover = Eq.ndrec (motive := fun span => Path.Cover root.edge span)
      coverScan.traversal.cover coverInterval)
    (whole : Path.Winding.Comparison root.edge parameter)
    (defined : ∀ time, whole.interval.Contains time → rootCurve.denominatorAt time ≠ 0)
    (parts : DependentVector fun index : Fin leaves.length =>
      AxisPartition 0 1 (cuts (actual.first index) (actual.last index)))
    (radial : DependentVector fun index : Fin leaves.length =>
      CellPrograms (actual.curves index) (actual.first index) (actual.last index) parameter (parts.get index))
    (tables : CellPrograms.Tables radial)
    (programs : DependentVector fun index : Fin leaves.length =>
      VectorData RefinementProgram (parts.get index).count)
    (programsOriginal : ∀ index, programs.get index = (CellPrograms.Tables.programs radial tables).get index)
    (cells : List (Primitive.CellOccurrence (point := fun point : Canonical => point)
      (starts := actual.first) (finishes := actual.last) parts))
    (cellsOriginal : cells = Primitive.wordCells (point := fun point : Canonical => point)
      (starts := actual.first) (finishes := actual.last) parts actual.positions)
    (observations : ∀ cell : Primitive.CellOccurrence (point := fun point : Canonical => point)
      (starts := actual.first) (finishes := actual.last) parts, ((programs.get cell.1) cell.2).Observation)
    (fold : Sum.ObservedFold (fun cell => (observations cell).output)
      (fun cell => (observations cell).geometric) cells)
    (canonical : Source parameter) (periodProgram : CertifiedProgram.Program periodOperations)
    (periodOriginal : periodProgram = canonical.periodProgram)
    (periodView : CoherentNamed × GeometricApproximation)
    (periodOutput : periodView.1 = RefinementProgram.outputSum canonical.word)
    (periodGeometric : periodView.2 = RefinementProgram.geometricSum canonical.word)
    (initial : Endpoint.Observation canonical periodView whole.traversal.initial.direction)
    (terminal : Endpoint.Observation canonical periodView whole.traversal.terminal.direction)
    (initialCompared : NamedEquivalent initial.fold.1.name (PeriodMatrix.geometricNamed initial.fold.2).name)
    (terminalCompared : NamedEquivalent terminal.fold.1.name (PeriodMatrix.geometricNamed terminal.fold.2).name)
    (periodCompared : NamedEquivalent periodView.1.name (PeriodMatrix.geometricNamed periodView.2).name)
    (wholeInterval : whole.interval = rootInterval)
    (domain : ∀ index : Fin leaves.length, ∀ time,
      (leaves[index.val]'index.isLt).1.Contains time → rootCurve.denominatorAt time ≠ 0) :
    reading_ofObservations actual coverScan coverInterval coverOriginal whole defined parts radial tables programs
      programsOriginal cells cellsOriginal observations fold canonical periodProgram periodOriginal periodView
      periodOutput periodGeometric initial terminal initialCompared terminalCompared periodCompared =
        Eq.ndrec (motive := fun count =>
          Endpoint.Reading fold.value initial.fold.1 terminal.fold.1 periodView.1 count)
          (Primitive.word_output_equivalent_ofObservations canonical periodProgram periodOriginal
            (fun point : Canonical => point) actual.first actual.last actual.curves actual.curves_original
            actual.preparations actual.comparisons parts radial tables programs programsOriginal
            (actual.saved_path (actual.points 0) (actual.points (Fin.last actual.word.length))
              rfl rfl actual.positions rfl)
            cells cellsOriginal observations fold
            whole.traversal.initial.direction whole.traversal.terminal.direction
            (actual.first_nonzero whole wholeInterval (actual.points 0) rfl
              (defined whole.interval.lower ⟨Basic.le_refl _, whole.interval.valid⟩))
            (actual.last_nonzero whole wholeInterval (actual.points (Fin.last actual.word.length)) rfl
              (defined whole.interval.upper ⟨whole.interval.valid, Basic.le_refl _⟩))
            (actual.first_phase whole wholeInterval (actual.points 0) rfl
              (defined whole.interval.lower ⟨Basic.le_refl _, whole.interval.valid⟩))
            (actual.last_phase whole wholeInterval (actual.points (Fin.last actual.word.length)) rfl
              (defined whole.interval.upper ⟨whole.interval.valid, Basic.le_refl _⟩))
            periodView periodOutput periodGeometric initial terminal initialCompared terminalCompared periodCompared)
          (actual.canonical_count_ofComparison coverScan coverInterval coverOriginal whole domain) := by rfl

set_option genInjectivity false in
/-- A positive symmetric range for the original slope and its observed common integrand.

The physical span and selected polynomial tables determine the slope
being bounded. The retained programme admits the canonical comparison
coefficient rescaled to that exact range.
-/
structure SlopeRange (parameter : Rational) (interval : Interval.Bounds)
    (pivot transverse : CoordinatePolynomial) where
  /-- Radius of the symmetric comparison interval. -/
  radius : Rational
  /-- The comparison interval is proper. -/
  positive : 0 < radius
  /-- Every value of the original physical slope belongs to the comparison interval. -/
  bounds : ∀ time, interval.Contains time →
    -radius ≤ transverse.eval time / pivot.eval time ∧ transverse.eval time / pivot.eval time ≤ radius
  /-- The scale of the original slope in the normalized interval. -/
  factor : Rational
  /-- The normalization uses exactly the width of the retained comparison interval. -/
  factor_original : factor = 1 / (2 * radius)
  /-- The retained common programme for the bounded slope. -/
  program : RefinementProgram
  /-- The programme admits the common coefficient on the corresponding normalized interval. -/
  admitted : program.Admits (fun time =>
    (⟨2 * radius / (1 + parameter * (-radius + 2 * radius * time) ^ 2), 0⟩ : Canonical))

/-- Genuine source, chord and cell observations give the original whole programme its independently scanned reading.

The retained cover derives the source chain and denominator restrictions.
Actual paired derivative and quotient caches pay each physical-leaf/chord
comparison; the original radial tables pay each chord/cell comparison.
Existing ordered-fold constructors adopt all saved wholes. The same
canonical endpoint and period observations supply both open anchors at
the original scanner's computed signed count. A retained range can replace
the conservative bound for a paired row. No source comparison, per-entry
reading, prescribed count or period identity is an input.
-/
@[noinline] def admitted_reading_ofObservationsWithRanges
    {curve : RationalCurve} {start stop parameter : Rational} {root : Prepared curve start stop}
    {interval : Interval.Bounds} {cover : Path.Cover root.edge interval}
    {leaves : List (Path.Cover.Leaf root.edge)} {physical : Fin leaves.length → Partition.Interval}
    {raw : RationalPolynomial} {floor upper numeratorFactor : Rational}
    {bank : CoverSources root interval cover leaves physical raw floor upper numeratorFactor}
    (actual : Chords bank parameter) (positive : 0 < parameter)
    (coverScan : Comparison root.edge parameter) (coverInterval : coverScan.interval = interval)
    (coverOriginal : cover = Eq.ndrec (motive := fun span => Path.Cover root.edge span)
      coverScan.traversal.cover coverInterval)
    (scan : Comparison root.edge parameter)
    (defined : ∀ time, scan.interval.Contains time → curve.denominatorAt time ≠ 0)
    (proper : start < stop)
    (rootPartials : VectorData CoordinatePolynomial 2) (rootPartialsOriginal : rootPartials = root.edge.derivatives)
    (rawOriginal : raw = root.turningExpression rootPartials parameter)
    (source : RefinementProgram) (sourceAdmitted : source.Admits (root.turningCoefficient parameter))
    (whole : source.Observation) (observations : ∀ leaf, (bank.sources.get leaf).program.Observation)
    (chordPrograms : Fin leaves.length → RefinementProgram)
    (chordAdmitted : ∀ leaf, (chordPrograms leaf).Admits
      ((actual.preparations.get leaf).turningCoefficient parameter))
    (chordObservations : ∀ leaf, (chordPrograms leaf).Observation)
    (partials : Fin leaves.length → Fin 2 → VectorData CoordinatePolynomial 2)
    (partialsOriginal : ∀ leaf side, partials leaf side = (actual.pairedPreparations leaf side).edge.derivatives)
    (pivots transverses pivotDerivatives transverseDerivatives : Fin leaves.length → Fin 2 → CoordinatePolynomial)
    (pivotsOriginal : ∀ leaf side, pivots leaf side = if (actual.cell leaf).axis then
      (actual.pairedPreparations leaf side).edge.imagPart else (actual.pairedPreparations leaf side).edge.realPart)
    (transversesOriginal : ∀ leaf side, transverses leaf side = if (actual.cell leaf).axis then
      DensePolynomial.scale (-1 / parameter) (actual.pairedPreparations leaf side).edge.realPart else
        (actual.pairedPreparations leaf side).edge.imagPart)
    (pivotDerivativesOriginal : ∀ leaf side,
      pivotDerivatives leaf side = Dense.Derivative.derivative (pivots leaf side))
    (transverseDerivativesOriginal : ∀ leaf side,
      transverseDerivatives leaf side = Dense.Derivative.derivative (transverses leaf side))
    (values : ∀ leaf side, Quotient.Values (transverses leaf side) (pivots leaf side)
      (transverseDerivatives leaf side) (pivotDerivatives leaf side) (actual.pairedIntervals leaf side))
    (radii factors : Fin leaves.length → Rational)
    (radiiOriginal : ∀ leaf, radii leaf =
      (values leaf 0).numeratorBounds.value / (actual.cell leaf).pivotCertificate.squaredFloor + 1)
    (factorsOriginal : ∀ leaf, factors leaf = 1 / (2 * radii leaf))
    (common : Fin leaves.length → RefinementProgram)
    (commonAdmitted : ∀ leaf, (common leaf).Admits (fun time =>
      (⟨2 * radii leaf / (1 + parameter * (-radii leaf + 2 * radii leaf * time) ^ 2), 0⟩ : Canonical)))
    (positions : List (Fin leaves.length)) (positionsOriginal : positions = actual.positions)
    (leafFold : Sum.ObservedFold (fun leaf => (observations leaf).output)
      (fun leaf => (observations leaf).geometric) positions)
    (chordFold : Sum.ObservedFold (fun leaf => (chordObservations leaf).output)
      (fun leaf => (chordObservations leaf).geometric) positions)
    (reciprocal : Rational) (reciprocalOriginal : reciprocal = (stop - start)⁻¹)
    (normalized : List Partition.Interval) (occurrences : Fin normalized.length → Fin leaves.length)
    (inventory : positions = List.ofFn occurrences)
    (normalizedOriginal : ∀ leaf : Fin normalized.length, normalized[leaf.val]'leaf.isLt =
      Partition.Affine.normalize ⟨start, stop⟩ reciprocal reciprocalOriginal (physical (occurrences leaf)))
    (word : List RefinementProgram)
    (wordOriginal : word = positions.map (fun leaf => (bank.sources.get leaf).program))
    (parts : DependentVector fun leaf : Fin leaves.length =>
      AxisPartition 0 1 (cuts (actual.first leaf) (actual.last leaf)))
    (radial : DependentVector fun leaf : Fin leaves.length =>
      CellPrograms (actual.curves leaf) (actual.first leaf) (actual.last leaf) parameter (parts.get leaf))
    (tables : CellPrograms.Tables radial)
    (programs : DependentVector fun leaf : Fin leaves.length => VectorData RefinementProgram (parts.get leaf).count)
    (programsOriginal : ∀ leaf, programs.get leaf = (CellPrograms.Tables.programs radial tables).get leaf)
    (cellObservations : ∀ cell : Primitive.CellOccurrence (point := fun point : Canonical => point)
      (starts := actual.first) (finishes := actual.last) parts, ((programs.get cell.1) cell.2).Observation)
    (rowWords : Fin leaves.length → List RefinementProgram)
    (rowWordsOriginal : ∀ leaf, rowWords leaf = List.ofFn (programs.get leaf))
    (rowFolds : ∀ leaf, Sum.ObservedFold (fun cell => (cellObservations ⟨leaf, cell⟩).output)
      (fun cell => (cellObservations ⟨leaf, cell⟩).geometric)
      (List.ofFn fun cell : Fin (parts.get leaf).count => cell))
    (cells : List (Primitive.CellOccurrence (point := fun point : Canonical => point)
      (starts := actual.first) (finishes := actual.last) parts))
    (cellsOriginal : cells = Primitive.wordCells (point := fun point : Canonical => point)
      (starts := actual.first) (finishes := actual.last) parts actual.positions)
    (cellFold : Sum.ObservedFold (fun cell => (cellObservations cell).output)
      (fun cell => (cellObservations cell).geometric) cells)
    (canonical : Source parameter) (periodProgram : CertifiedProgram.Program periodOperations)
    (periodOriginal : periodProgram = canonical.periodProgram)
    (periodView : CoherentNamed × GeometricApproximation)
    (periodOutput : periodView.1 = RefinementProgram.outputSum canonical.word)
    (periodGeometric : periodView.2 = RefinementProgram.geometricSum canonical.word)
    (initial : Endpoint.Observation canonical periodView scan.traversal.initial.direction)
    (terminal : Endpoint.Observation canonical periodView scan.traversal.terminal.direction)
    (initialCompared : NamedEquivalent initial.fold.1.name (PeriodMatrix.geometricNamed initial.fold.2).name)
    (terminalCompared : NamedEquivalent terminal.fold.1.name (PeriodMatrix.geometricNamed terminal.fold.2).name)
    (periodCompared : NamedEquivalent periodView.1.name (PeriodMatrix.geometricNamed periodView.2).name)
    (commonRanges : Option (∀ leaf, SlopeRange parameter (actual.pairedIntervals leaf 0)
      (pivots leaf 0) (transverses leaf 0))) :
    Endpoint.Reading whole.output initial.fold.1 terminal.fold.1 periodView.1 scan.traversal.crossings := by
  have first : interval.lower = start := (congrArg Interval.Bounds.lower coverInterval).symm.trans
    (coverScan.start_eq.trans root.edge_start)
  have last : interval.upper = stop := (congrArg Interval.Bounds.upper coverInterval).symm.trans
    (coverScan.stop_eq.trans root.edge_stop)
  have aligned : scan.interval = interval := by
    apply (Interval.Bounds.mk.injEq _ _ _ _ _ _).mpr
    exact ⟨(scan.start_eq.trans root.edge_start).trans first.symm,
      (scan.stop_eq.trans root.edge_stop).trans last.symm⟩
  have leafWithin (leaf : Fin leaves.length) : (physical leaf).Within interval.lower interval.upper := by
    have member : leaves[leaf.val]'leaf.isLt ∈ cover.leaves :=
      Eq.mp (congrArg (fun entries => leaves[leaf.val]'leaf.isLt ∈ entries) bank.leaves_original)
        (List.getElem_mem leaf.isLt)
    have bound := cover.leaves_bounds _ member
    rewrite [bank.physical_original leaf]
    exact ⟨bound.1, (leaves[leaf.val]'leaf.isLt).1.valid, bound.2⟩
  have leafDomain (leaf : Fin leaves.length) (time : Rational)
      (inside : (leaves[leaf.val]'leaf.isLt).1.Contains time) : curve.denominatorAt time ≠ 0 := by
    have original := leafWithin leaf
    rewrite [bank.physical_original leaf] at original
    have insideCover : interval.Contains time := ⟨original.1.trans inside.1, inside.2.trans original.2.2⟩
    exact defined time (Eq.mpr (congrArg (fun span : Interval.Bounds => span.Contains time) aligned) insideCover)
  have leafDefined (leaf : Fin leaves.length) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
      curve.denominatorAt ((physical leaf).start + ((physical leaf).finish - (physical leaf).start) * time) ≠ 0 := by
    have inside := (leafWithin leaf).sourceParameter_bounds time lower upper
    apply leafDomain leaf _
    rewrite [bank.physical_original leaf] at inside
    rewrite [bank.physical_original leaf]
    exact inside
  let sourceCompared := bank.output_equivalent_ofObservedFold rootPartials source whole observations positions
    leafFold reciprocal normalized occurrences word rootPartialsOriginal rawOriginal first last proper leafDefined
    positive sourceAdmitted (positionsOriginal.trans actual.positions_original) reciprocalOriginal inventory
    normalizedOriginal wordOriginal
  let pairedComparisons := DependentVector.ofFn fun leaf : Fin leaves.length =>
    let pairPrograms : Fin 2 → RefinementProgram :=
      Fin.cases (bank.sources.get leaf).program (fun _ => chordPrograms leaf)
    let admitted : ∀ side, (pairPrograms side).Admits
        ((actual.pairedPreparations leaf side).turningCoefficient parameter) :=
      Fin.cases (actual.source_admitted rootPartials rootPartialsOriginal rawOriginal leafDefined positive leaf)
        (fun _ => chordAdmitted leaf)
    let floors : Fin 2 → Rational := Fin.cases (actual.cell leaf).pivotCertificate.squaredFloor
      (fun _ => actual.minima leaf)
    match commonRanges with
    | none =>
        quadratic_segment_output_equivalent_ofObservationCaches parameter positive (actual.pairedCurves leaf)
          (actual.pairedIntervals leaf) (actual.pairedPreparations leaf) (actual.cell leaf).axis
          (partials leaf) (partialsOriginal leaf) (pivots leaf) (transverses leaf) (pivotDerivatives leaf)
          (transverseDerivatives leaf) (pivotsOriginal leaf) (transversesOriginal leaf)
          (pivotDerivativesOriginal leaf) (transverseDerivativesOriginal leaf)
          (radii leaf) (factors leaf) (factorsOriginal leaf) (actual.cell leaf) rfl
          (actual.first leaf) (actual.last leaf) (actual.first_point leaf) (actual.last_point leaf)
          (leafDomain leaf) (actual.curves_original leaf) rfl (values leaf) floors rfl (actual.minima_source leaf)
          (radiiOriginal leaf) pairPrograms admitted (common leaf) (commonAdmitted leaf)
          (observations leaf) (chordObservations leaf)
    | some ranges =>
        let range := ranges leaf
        quadratic_segment_output_equivalent_ofSourceRange parameter positive (actual.pairedCurves leaf)
          (actual.pairedIntervals leaf) (actual.pairedPreparations leaf) (actual.cell leaf).axis
          (partials leaf) (partialsOriginal leaf) (pivots leaf) (transverses leaf) (pivotDerivatives leaf)
          (transverseDerivatives leaf) (pivotsOriginal leaf) (transversesOriginal leaf)
          (pivotDerivativesOriginal leaf) (transverseDerivativesOriginal leaf)
          range.radius range.factor range.factor_original (actual.cell leaf) rfl
          (actual.first leaf) (actual.last leaf) (actual.first_point leaf) (actual.last_point leaf)
          (leafDomain leaf) (actual.curves_original leaf) rfl (values leaf) floors rfl (actual.minima_source leaf)
          range.positive range.bounds pairPrograms admitted range.program range.admitted
          (observations leaf) (chordObservations leaf)
  let leafPrograms := fun leaf => (bank.sources.get leaf).program
  have leafOriginal := RefinementProgram.observedFold_output leafPrograms observations positions leafFold
  have chordOriginal := RefinementProgram.observedFold_output chordPrograms chordObservations positions chordFold
  let chordCompared := RefinementProgram.outputSum_map_compare_ofObservations leafPrograms chordPrograms
    (fun leaf => (observations leaf).output) (fun leaf => (chordObservations leaf).output)
    (fun leaf => (observations leaf).output_original) (fun leaf => (chordObservations leaf).output_original)
    (fun leaf => pairedComparisons.get leaf) positions leafFold.value chordFold.value leafOriginal chordOriginal
  have chordOutputs := RefinementProgram.outputSum_map_compare_ofObservations_original leafPrograms chordPrograms
    (fun leaf => (observations leaf).output) (fun leaf => (chordObservations leaf).output)
    (fun leaf => (observations leaf).output_original) (fun leaf => (chordObservations leaf).output_original)
    (fun leaf => pairedComparisons.get leaf) positions leafFold.value chordFold.value leafOriginal chordOriginal
  let cellProgram (cell : Primitive.CellOccurrence (point := fun point : Canonical => point)
      (starts := actual.first) (finishes := actual.last) parts) := (programs.get cell.1) cell.2
  let cellRows (leaf : Fin leaves.length) := List.ofFn fun cell : Fin (parts.get leaf).count =>
    (⟨leaf, cell⟩ : Primitive.CellOccurrence (point := fun point : Canonical => point)
      (starts := actual.first) (finishes := actual.last) parts)
  let rowComparisons := DependentVector.ofFn fun leaf : Fin leaves.length => by
    have admitted (cell : Fin (parts.get leaf).count) : ((programs.get leaf) cell).Admits
        ((((CellPrograms.Tables.physicals radial tables).get leaf).get cell).turningCoefficient parameter) :=
      Eq.mpr (congrArg (fun program : RefinementProgram => program.Admits
        ((((CellPrograms.Tables.physicals radial tables).get leaf).get cell).turningCoefficient parameter))
        (congrArg (fun entries : VectorData RefinementProgram (parts.get leaf).count => entries cell)
          (programsOriginal leaf))) (CellPrograms.Tables.programs_admitted radial tables leaf cell)
    have mapped : (List.ofFn fun cell : Fin (parts.get leaf).count => cell).map (programs.get leaf) = rowWords leaf :=
      (map_ofFn (function := fun cell : Fin (parts.get leaf).count => cell)
        (transform := programs.get leaf)).trans (rowWordsOriginal leaf).symm
    exact (actual.preparations.get leaf).partition_output_equivalent_ofObservedFold parameter (parts.get leaf)
      (cellAt (parts.get leaf)) (fun _ => rfl) ((CellPrograms.Tables.physicals radial tables).get leaf)
      (chordPrograms leaf) (chordAdmitted leaf) (programs.get leaf) admitted
      (List.ofFn fun cell : Fin (parts.get leaf).count => cell) (rowWords leaf) mapped (rowWordsOriginal leaf)
      (chordObservations leaf) (fun cell => cellObservations ⟨leaf, cell⟩) (rowFolds leaf)
  have rowOriginal (leaf : Fin leaves.length) :
      (rowFolds leaf).value = RefinementProgram.outputSum ((cellRows leaf).map cellProgram) := by
    have kept := RefinementProgram.observedFold_output (programs.get leaf)
      (fun cell => cellObservations ⟨leaf, cell⟩)
      (List.ofFn fun cell : Fin (parts.get leaf).count => cell) (rowFolds leaf)
    have mapped : (List.ofFn fun cell : Fin (parts.get leaf).count => cell).map (programs.get leaf) =
        (cellRows leaf).map cellProgram :=
      (map_ofFn (function := fun cell : Fin (parts.get leaf).count => cell) (transform := programs.get leaf)).trans
        (map_ofFn (function := fun cell : Fin (parts.get leaf).count =>
          (⟨leaf, cell⟩ : Primitive.CellOccurrence (point := fun point : Canonical => point)
            (starts := actual.first) (finishes := actual.last) parts)) (transform := cellProgram)).symm
    exact kept.trans (congrArg RefinementProgram.outputSum mapped)
  have cellsMapped : cells = positions.flatMap cellRows :=
    cellsOriginal.trans ((congrArg (Primitive.wordCells (point := fun point : Canonical => point)
      (starts := actual.first) (finishes := actual.last) parts) positionsOriginal.symm).trans
        (Primitive.wordCells_eq (point := fun point : Canonical => point)
          (starts := actual.first) (finishes := actual.last) parts positions))
  have cellsOutput := (RefinementProgram.observedFold_output cellProgram cellObservations cells cellFold).trans
    (congrArg (fun entries => RefinementProgram.outputSum (entries.map cellProgram)) cellsMapped)
  let flattened := RefinementProgram.outputSum_flatMap_compare_ofObservations chordPrograms cellRows cellProgram
    (fun leaf => (chordObservations leaf).output) (fun cell => (cellObservations cell).output)
    (fun leaf => (chordObservations leaf).output_original) (fun cell => (cellObservations cell).output_original)
    (fun leaf => (rowFolds leaf).value) rowOriginal (fun leaf => rowComparisons.get leaf) positions
    chordFold.value cellFold.value chordOriginal cellsOutput
  have flatOutputs := RefinementProgram.outputSum_flatMap_compare_ofObservations_original
    chordPrograms cellRows cellProgram (fun leaf => (chordObservations leaf).output)
    (fun cell => (cellObservations cell).output) (fun leaf => (chordObservations leaf).output_original)
    (fun cell => (cellObservations cell).output_original) (fun leaf => (rowFolds leaf).value) rowOriginal
    (fun leaf => rowComparisons.get leaf) positions chordFold.value cellFold.value chordOriginal cellsOutput
  let sourceCells := sourceCompared.trans
    ((chordCompared.onOutputs leafFold.value chordFold.value chordOutputs.1 chordOutputs.2).trans
      (flattened.onOutputs chordFold.value cellFold.value flatOutputs.1 flatOutputs.2))
  exact sourceCells.trans (actual.reading_ofObservations coverScan coverInterval coverOriginal scan defined
    parts radial tables programs programsOriginal cells cellsOriginal cellObservations cellFold canonical
    periodProgram periodOriginal periodView periodOutput periodGeometric initial terminal
    initialCompared terminalCompared periodCompared)

/-- Genuine source, chord and cell observations give the original whole programme its independently scanned reading.

The retained cover derives the source chain and denominator restrictions.
Actual paired derivative and quotient caches pay each physical-leaf/chord
comparison; the original radial tables pay each chord/cell comparison.
Existing ordered-fold constructors adopt all saved wholes. The same
canonical endpoint and period observations supply both open anchors at
the original scanner's computed signed count. No source comparison,
per-entry reading, prescribed count or period identity is an input.
-/
@[noinline] def admitted_reading_ofObservations
    {curve : RationalCurve} {start stop parameter : Rational} {root : Prepared curve start stop}
    {interval : Interval.Bounds} {cover : Path.Cover root.edge interval}
    {leaves : List (Path.Cover.Leaf root.edge)} {physical : Fin leaves.length → Partition.Interval}
    {raw : RationalPolynomial} {floor upper numeratorFactor : Rational}
    {bank : CoverSources root interval cover leaves physical raw floor upper numeratorFactor}
    (actual : Chords bank parameter) (positive : 0 < parameter)
    (coverScan : Comparison root.edge parameter) (coverInterval : coverScan.interval = interval)
    (coverOriginal : cover = Eq.ndrec (motive := fun span => Path.Cover root.edge span)
      coverScan.traversal.cover coverInterval)
    (scan : Comparison root.edge parameter)
    (defined : ∀ time, scan.interval.Contains time → curve.denominatorAt time ≠ 0)
    (proper : start < stop)
    (rootPartials : VectorData CoordinatePolynomial 2) (rootPartialsOriginal : rootPartials = root.edge.derivatives)
    (rawOriginal : raw = root.turningExpression rootPartials parameter)
    (source : RefinementProgram) (sourceAdmitted : source.Admits (root.turningCoefficient parameter))
    (whole : source.Observation) (observations : ∀ leaf, (bank.sources.get leaf).program.Observation)
    (chordPrograms : Fin leaves.length → RefinementProgram)
    (chordAdmitted : ∀ leaf, (chordPrograms leaf).Admits
      ((actual.preparations.get leaf).turningCoefficient parameter))
    (chordObservations : ∀ leaf, (chordPrograms leaf).Observation)
    (partials : Fin leaves.length → Fin 2 → VectorData CoordinatePolynomial 2)
    (partialsOriginal : ∀ leaf side, partials leaf side = (actual.pairedPreparations leaf side).edge.derivatives)
    (pivots transverses pivotDerivatives transverseDerivatives : Fin leaves.length → Fin 2 → CoordinatePolynomial)
    (pivotsOriginal : ∀ leaf side, pivots leaf side = if (actual.cell leaf).axis then
      (actual.pairedPreparations leaf side).edge.imagPart else (actual.pairedPreparations leaf side).edge.realPart)
    (transversesOriginal : ∀ leaf side, transverses leaf side = if (actual.cell leaf).axis then
      DensePolynomial.scale (-1 / parameter) (actual.pairedPreparations leaf side).edge.realPart else
        (actual.pairedPreparations leaf side).edge.imagPart)
    (pivotDerivativesOriginal : ∀ leaf side,
      pivotDerivatives leaf side = Dense.Derivative.derivative (pivots leaf side))
    (transverseDerivativesOriginal : ∀ leaf side,
      transverseDerivatives leaf side = Dense.Derivative.derivative (transverses leaf side))
    (values : ∀ leaf side, Quotient.Values (transverses leaf side) (pivots leaf side)
      (transverseDerivatives leaf side) (pivotDerivatives leaf side) (actual.pairedIntervals leaf side))
    (radii factors : Fin leaves.length → Rational)
    (radiiOriginal : ∀ leaf, radii leaf =
      (values leaf 0).numeratorBounds.value / (actual.cell leaf).pivotCertificate.squaredFloor + 1)
    (factorsOriginal : ∀ leaf, factors leaf = 1 / (2 * radii leaf))
    (common : Fin leaves.length → RefinementProgram)
    (commonAdmitted : ∀ leaf, (common leaf).Admits (fun time =>
      (⟨2 * radii leaf / (1 + parameter * (-radii leaf + 2 * radii leaf * time) ^ 2), 0⟩ : Canonical)))
    (positions : List (Fin leaves.length)) (positionsOriginal : positions = actual.positions)
    (leafFold : Sum.ObservedFold (fun leaf => (observations leaf).output)
      (fun leaf => (observations leaf).geometric) positions)
    (chordFold : Sum.ObservedFold (fun leaf => (chordObservations leaf).output)
      (fun leaf => (chordObservations leaf).geometric) positions)
    (reciprocal : Rational) (reciprocalOriginal : reciprocal = (stop - start)⁻¹)
    (normalized : List Partition.Interval) (occurrences : Fin normalized.length → Fin leaves.length)
    (inventory : positions = List.ofFn occurrences)
    (normalizedOriginal : ∀ leaf : Fin normalized.length, normalized[leaf.val]'leaf.isLt =
      Partition.Affine.normalize ⟨start, stop⟩ reciprocal reciprocalOriginal (physical (occurrences leaf)))
    (word : List RefinementProgram)
    (wordOriginal : word = positions.map (fun leaf => (bank.sources.get leaf).program))
    (parts : DependentVector fun leaf : Fin leaves.length =>
      AxisPartition 0 1 (cuts (actual.first leaf) (actual.last leaf)))
    (radial : DependentVector fun leaf : Fin leaves.length =>
      CellPrograms (actual.curves leaf) (actual.first leaf) (actual.last leaf) parameter (parts.get leaf))
    (tables : CellPrograms.Tables radial)
    (programs : DependentVector fun leaf : Fin leaves.length => VectorData RefinementProgram (parts.get leaf).count)
    (programsOriginal : ∀ leaf, programs.get leaf = (CellPrograms.Tables.programs radial tables).get leaf)
    (cellObservations : ∀ cell : Primitive.CellOccurrence (point := fun point : Canonical => point)
      (starts := actual.first) (finishes := actual.last) parts, ((programs.get cell.1) cell.2).Observation)
    (rowWords : Fin leaves.length → List RefinementProgram)
    (rowWordsOriginal : ∀ leaf, rowWords leaf = List.ofFn (programs.get leaf))
    (rowFolds : ∀ leaf, Sum.ObservedFold (fun cell => (cellObservations ⟨leaf, cell⟩).output)
      (fun cell => (cellObservations ⟨leaf, cell⟩).geometric)
      (List.ofFn fun cell : Fin (parts.get leaf).count => cell))
    (cells : List (Primitive.CellOccurrence (point := fun point : Canonical => point)
      (starts := actual.first) (finishes := actual.last) parts))
    (cellsOriginal : cells = Primitive.wordCells (point := fun point : Canonical => point)
      (starts := actual.first) (finishes := actual.last) parts actual.positions)
    (cellFold : Sum.ObservedFold (fun cell => (cellObservations cell).output)
      (fun cell => (cellObservations cell).geometric) cells)
    (canonical : Source parameter) (periodProgram : CertifiedProgram.Program periodOperations)
    (periodOriginal : periodProgram = canonical.periodProgram)
    (periodView : CoherentNamed × GeometricApproximation)
    (periodOutput : periodView.1 = RefinementProgram.outputSum canonical.word)
    (periodGeometric : periodView.2 = RefinementProgram.geometricSum canonical.word)
    (initial : Endpoint.Observation canonical periodView scan.traversal.initial.direction)
    (terminal : Endpoint.Observation canonical periodView scan.traversal.terminal.direction)
    (initialCompared : NamedEquivalent initial.fold.1.name (PeriodMatrix.geometricNamed initial.fold.2).name)
    (terminalCompared : NamedEquivalent terminal.fold.1.name (PeriodMatrix.geometricNamed terminal.fold.2).name)
    (periodCompared : NamedEquivalent periodView.1.name (PeriodMatrix.geometricNamed periodView.2).name) :
    Endpoint.Reading whole.output initial.fold.1 terminal.fold.1 periodView.1 scan.traversal.crossings :=
  admitted_reading_ofObservationsWithRanges actual positive coverScan coverInterval coverOriginal scan defined proper
    rootPartials rootPartialsOriginal rawOriginal source sourceAdmitted whole observations chordPrograms chordAdmitted
    chordObservations partials partialsOriginal pivots transverses pivotDerivatives transverseDerivatives pivotsOriginal
    transversesOriginal pivotDerivativesOriginal transverseDerivativesOriginal values radii factors radiiOriginal
    factorsOriginal common commonAdmitted positions positionsOriginal leafFold chordFold reciprocal reciprocalOriginal
    normalized occurrences inventory normalizedOriginal word wordOriginal parts radial tables programs programsOriginal
    cellObservations rowWords rowWordsOriginal rowFolds cells cellsOriginal cellFold canonical periodProgram
    periodOriginal periodView periodOutput periodGeometric initial terminal initialCompared terminalCompared
    periodCompared none

/-- Actual admitted source and cover caches interpret the original whole output in its same retained period.

The original physical open reading is derived by the canonical endpoint
engine. Supplied complete endpoint and turn observations retain their
literal cache equations and paid quotients; genuine quarter composition
and the independent scanner then normalize the same output. No source,
normalized quotient, integer count or output relation is an input.
-/
@[noinline] def admitted_turn_ofObservations
    {curve : RationalCurve} {start stop parameter : Rational} {root : Prepared curve start stop}
    {interval : Interval.Bounds} {cover : Path.Cover root.edge interval}
    {leaves : List (Path.Cover.Leaf root.edge)} {physical : Fin leaves.length → Partition.Interval}
    {raw : RationalPolynomial} {floor upper numeratorFactor : Rational}
    {bank : CoverSources root interval cover leaves physical raw floor upper numeratorFactor}
    (actual : Chords bank parameter) (positive : 0 < parameter)
    (coverScan : Comparison root.edge parameter) (coverInterval : coverScan.interval = interval)
    (coverOriginal : cover = Eq.ndrec (motive := fun span => Path.Cover root.edge span)
      coverScan.traversal.cover coverInterval)
    (scan : Comparison root.edge parameter)
    (defined : ∀ time, scan.interval.Contains time → curve.denominatorAt time ≠ 0)
    (proper : start < stop)
    (rootPartials : VectorData CoordinatePolynomial 2) (rootPartialsOriginal : rootPartials = root.edge.derivatives)
    (rawOriginal : raw = root.turningExpression rootPartials parameter)
    (source : RefinementProgram) (sourceAdmitted : source.Admits (root.turningCoefficient parameter))
    (whole : source.Observation) (observations : ∀ leaf, (bank.sources.get leaf).program.Observation)
    (chordPrograms : Fin leaves.length → RefinementProgram)
    (chordAdmitted : ∀ leaf, (chordPrograms leaf).Admits
      ((actual.preparations.get leaf).turningCoefficient parameter))
    (chordObservations : ∀ leaf, (chordPrograms leaf).Observation)
    (partials : Fin leaves.length → Fin 2 → VectorData CoordinatePolynomial 2)
    (partialsOriginal : ∀ leaf side, partials leaf side = (actual.pairedPreparations leaf side).edge.derivatives)
    (pivots transverses pivotDerivatives transverseDerivatives : Fin leaves.length → Fin 2 → CoordinatePolynomial)
    (pivotsOriginal : ∀ leaf side, pivots leaf side = if (actual.cell leaf).axis then
      (actual.pairedPreparations leaf side).edge.imagPart else (actual.pairedPreparations leaf side).edge.realPart)
    (transversesOriginal : ∀ leaf side, transverses leaf side = if (actual.cell leaf).axis then
      DensePolynomial.scale (-1 / parameter) (actual.pairedPreparations leaf side).edge.realPart else
        (actual.pairedPreparations leaf side).edge.imagPart)
    (pivotDerivativesOriginal : ∀ leaf side,
      pivotDerivatives leaf side = Dense.Derivative.derivative (pivots leaf side))
    (transverseDerivativesOriginal : ∀ leaf side,
      transverseDerivatives leaf side = Dense.Derivative.derivative (transverses leaf side))
    (values : ∀ leaf side, Quotient.Values (transverses leaf side) (pivots leaf side)
      (transverseDerivatives leaf side) (pivotDerivatives leaf side) (actual.pairedIntervals leaf side))
    (radii factors : Fin leaves.length → Rational)
    (radiiOriginal : ∀ leaf, radii leaf =
      (values leaf 0).numeratorBounds.value / (actual.cell leaf).pivotCertificate.squaredFloor + 1)
    (factorsOriginal : ∀ leaf, factors leaf = 1 / (2 * radii leaf))
    (common : Fin leaves.length → RefinementProgram)
    (commonAdmitted : ∀ leaf, (common leaf).Admits (fun time =>
      (⟨2 * radii leaf / (1 + parameter * (-radii leaf + 2 * radii leaf * time) ^ 2), 0⟩ : Canonical)))
    (positions : List (Fin leaves.length)) (positionsOriginal : positions = actual.positions)
    (leafFold : Sum.ObservedFold (fun leaf => (observations leaf).output)
      (fun leaf => (observations leaf).geometric) positions)
    (chordFold : Sum.ObservedFold (fun leaf => (chordObservations leaf).output)
      (fun leaf => (chordObservations leaf).geometric) positions)
    (reciprocal : Rational) (reciprocalOriginal : reciprocal = (stop - start)⁻¹)
    (normalized : List Partition.Interval) (occurrences : Fin normalized.length → Fin leaves.length)
    (inventory : positions = List.ofFn occurrences)
    (normalizedOriginal : ∀ leaf : Fin normalized.length, normalized[leaf.val]'leaf.isLt =
      Partition.Affine.normalize ⟨start, stop⟩ reciprocal reciprocalOriginal (physical (occurrences leaf)))
    (word : List RefinementProgram)
    (wordOriginal : word = positions.map (fun leaf => (bank.sources.get leaf).program))
    (parts : DependentVector fun leaf : Fin leaves.length =>
      AxisPartition 0 1 (cuts (actual.first leaf) (actual.last leaf)))
    (radial : DependentVector fun leaf : Fin leaves.length =>
      CellPrograms (actual.curves leaf) (actual.first leaf) (actual.last leaf) parameter (parts.get leaf))
    (tables : CellPrograms.Tables radial)
    (programs : DependentVector fun leaf : Fin leaves.length => VectorData RefinementProgram (parts.get leaf).count)
    (programsOriginal : ∀ leaf, programs.get leaf = (CellPrograms.Tables.programs radial tables).get leaf)
    (cellObservations : ∀ cell : Primitive.CellOccurrence (point := fun point : Canonical => point)
      (starts := actual.first) (finishes := actual.last) parts, ((programs.get cell.1) cell.2).Observation)
    (rowWords : Fin leaves.length → List RefinementProgram)
    (rowWordsOriginal : ∀ leaf, rowWords leaf = List.ofFn (programs.get leaf))
    (rowFolds : ∀ leaf, Sum.ObservedFold (fun cell => (cellObservations ⟨leaf, cell⟩).output)
      (fun cell => (cellObservations ⟨leaf, cell⟩).geometric)
      (List.ofFn fun cell : Fin (parts.get leaf).count => cell))
    (cells : List (Primitive.CellOccurrence (point := fun point : Canonical => point)
      (starts := actual.first) (finishes := actual.last) parts))
    (cellsOriginal : cells = Primitive.wordCells (point := fun point : Canonical => point)
      (starts := actual.first) (finishes := actual.last) parts actual.positions)
    (cellFold : Sum.ObservedFold (fun cell => (cellObservations cell).output)
      (fun cell => (cellObservations cell).geometric) cells)
    (canonical : Source parameter) (periodProgram : CertifiedProgram.Program periodOperations)
    (periodOriginal : periodProgram = canonical.periodProgram)
    (periodView : CoherentNamed × GeometricApproximation)
    (periodOutput : periodView.1 = RefinementProgram.outputSum canonical.word)
    (periodGeometric : periodView.2 = RefinementProgram.geometricSum canonical.word)
    (initial : Endpoint.Observation canonical periodView scan.traversal.initial.direction)
    (terminal : Endpoint.Observation canonical periodView scan.traversal.terminal.direction)
    (initialCompared : NamedEquivalent initial.fold.1.name (PeriodMatrix.geometricNamed initial.fold.2).name)
    (terminalCompared : NamedEquivalent terminal.fold.1.name (PeriodMatrix.geometricNamed terminal.fold.2).name)
    (periodCompared : NamedEquivalent periodView.1.name (PeriodMatrix.geometricNamed periodView.2).name)
    {originalWord : List RefinementProgram}
    (comparison : RefinementProgram.OutputSumComparison originalWord canonical.word)
    (outputs : VectorData CoherentNamed 4) (denominator : Division.Prepared comparison.first)
    (first : TurnObservation canonical (Lifted.positiveTurn canonical.positive scan.traversal.initial.direction)
      comparison outputs periodView denominator)
    (motion : TurnObservation canonical scan.traversal.turn comparison outputs periodView denominator)
    (product : TurnObservation canonical
      (Lifted.compose (Lifted.positiveTurn canonical.positive scan.traversal.initial.direction) scan.traversal.turn)
      comparison outputs periodView denominator)
    (quotient : Division.Prepared.Quotient whole.output comparison.first)
    (initialOriginal : first.endpoint = initial.fold) (terminalOriginal : product.endpoint = terminal.fold)
    (form : Gram Rational) (diagonal : form.matrix = ⟨1, 0, 0, parameter⟩)
    (quarters : DependentVector fun entry : Quadrant =>
      Path.Winding.Comparison (canonical.preparations.get entry).edge parameter) :
    NamedEquivalent whole.output.name (CoherentNamed.mul periodView.1 motion.reading).name := by
  let reading := admitted_reading_ofObservations
    actual positive coverScan coverInterval coverOriginal
    scan defined proper rootPartials rootPartialsOriginal
    rawOriginal source sourceAdmitted whole observations
    chordPrograms chordAdmitted chordObservations partials partialsOriginal
    pivots transverses pivotDerivatives transverseDerivatives pivotsOriginal
    transversesOriginal pivotDerivativesOriginal transverseDerivativesOriginal values radii
    factors radiiOriginal factorsOriginal common commonAdmitted
    positions positionsOriginal leafFold chordFold reciprocal
    reciprocalOriginal normalized occurrences inventory normalizedOriginal
    word wordOriginal parts radial tables
    programs programsOriginal cellObservations rowWords rowWordsOriginal
    rowFolds cells cellsOriginal cellFold canonical
    periodProgram periodOriginal periodView periodOutput periodGeometric
    initial terminal initialCompared terminalCompared periodCompared
  have adopted : Endpoint.Reading whole.output first.endpoint.1 product.endpoint.1 periodView.1
      scan.traversal.crossings :=
    Eq.mpr (congrArg₂ (fun before after : CoherentNamed × GeometricApproximation =>
      Endpoint.Reading whole.output before.1 after.1 periodView.1 scan.traversal.crossings)
      initialOriginal terminalOriginal) reading
  exact TurnObservation.physical_reading scan first motion product source whole quotient adopted
    form diagonal quarters periodProgram periodOriginal

/-- Genuine admitted exterior caches give the literal half-minus-exterior head its original metric corner meaning.

The original programme Reading is derived from the retained cover, chord
and cell Observations. Actual framed affine geometry fixes the complete
exterior complement; genuine canonical half/full observations and the
original twice-half controller retain the same physical units. The corner
meaning and its signed coefficient are derived from those original caches.
-/
@[noinline] def admitted_corner_ofObservations
    {curve : RationalCurve} {start stop parameter : Rational} {root : Prepared curve start stop}
    {interval : Interval.Bounds} {cover : Path.Cover root.edge interval}
    {leaves : List (Path.Cover.Leaf root.edge)} {physical : Fin leaves.length → Partition.Interval}
    {raw : RationalPolynomial} {floor upper numeratorFactor : Rational}
    {bank : CoverSources root interval cover leaves physical raw floor upper numeratorFactor}
    (actual : Chords bank parameter) (positive : 0 < parameter)
    (coverScan : Comparison root.edge parameter) (coverInterval : coverScan.interval = interval)
    (coverOriginal : cover = Eq.ndrec (motive := fun span => Path.Cover root.edge span)
      coverScan.traversal.cover coverInterval)
    (scan : Comparison root.edge parameter)
    (defined : ∀ time, scan.interval.Contains time → curve.denominatorAt time ≠ 0)
    (proper : start < stop)
    (rootPartials : VectorData CoordinatePolynomial 2) (rootPartialsOriginal : rootPartials = root.edge.derivatives)
    (rawOriginal : raw = root.turningExpression rootPartials parameter)
    (source : RefinementProgram) (sourceAdmitted : source.Admits (root.turningCoefficient parameter))
    (whole : source.Observation) (observations : ∀ leaf, (bank.sources.get leaf).program.Observation)
    (chordPrograms : Fin leaves.length → RefinementProgram)
    (chordAdmitted : ∀ leaf, (chordPrograms leaf).Admits
      ((actual.preparations.get leaf).turningCoefficient parameter))
    (chordObservations : ∀ leaf, (chordPrograms leaf).Observation)
    (partials : Fin leaves.length → Fin 2 → VectorData CoordinatePolynomial 2)
    (partialsOriginal : ∀ leaf side, partials leaf side = (actual.pairedPreparations leaf side).edge.derivatives)
    (pivots transverses pivotDerivatives transverseDerivatives : Fin leaves.length → Fin 2 → CoordinatePolynomial)
    (pivotsOriginal : ∀ leaf side, pivots leaf side = if (actual.cell leaf).axis then
      (actual.pairedPreparations leaf side).edge.imagPart else (actual.pairedPreparations leaf side).edge.realPart)
    (transversesOriginal : ∀ leaf side, transverses leaf side = if (actual.cell leaf).axis then
      DensePolynomial.scale (-1 / parameter) (actual.pairedPreparations leaf side).edge.realPart else
        (actual.pairedPreparations leaf side).edge.imagPart)
    (pivotDerivativesOriginal : ∀ leaf side,
      pivotDerivatives leaf side = Dense.Derivative.derivative (pivots leaf side))
    (transverseDerivativesOriginal : ∀ leaf side,
      transverseDerivatives leaf side = Dense.Derivative.derivative (transverses leaf side))
    (values : ∀ leaf side, Quotient.Values (transverses leaf side) (pivots leaf side)
      (transverseDerivatives leaf side) (pivotDerivatives leaf side) (actual.pairedIntervals leaf side))
    (radii factors : Fin leaves.length → Rational)
    (radiiOriginal : ∀ leaf, radii leaf =
      (values leaf 0).numeratorBounds.value / (actual.cell leaf).pivotCertificate.squaredFloor + 1)
    (factorsOriginal : ∀ leaf, factors leaf = 1 / (2 * radii leaf))
    (common : Fin leaves.length → RefinementProgram)
    (commonAdmitted : ∀ leaf, (common leaf).Admits (fun time =>
      (⟨2 * radii leaf / (1 + parameter * (-radii leaf + 2 * radii leaf * time) ^ 2), 0⟩ : Canonical)))
    (positions : List (Fin leaves.length)) (positionsOriginal : positions = actual.positions)
    (leafFold : Sum.ObservedFold (fun leaf => (observations leaf).output)
      (fun leaf => (observations leaf).geometric) positions)
    (chordFold : Sum.ObservedFold (fun leaf => (chordObservations leaf).output)
      (fun leaf => (chordObservations leaf).geometric) positions)
    (reciprocal : Rational) (reciprocalOriginal : reciprocal = (stop - start)⁻¹)
    (normalized : List Partition.Interval) (occurrences : Fin normalized.length → Fin leaves.length)
    (inventory : positions = List.ofFn occurrences)
    (normalizedOriginal : ∀ leaf : Fin normalized.length, normalized[leaf.val]'leaf.isLt =
      Partition.Affine.normalize ⟨start, stop⟩ reciprocal reciprocalOriginal (physical (occurrences leaf)))
    (word : List RefinementProgram)
    (wordOriginal : word = positions.map (fun leaf => (bank.sources.get leaf).program))
    (parts : DependentVector fun leaf : Fin leaves.length =>
      AxisPartition 0 1 (cuts (actual.first leaf) (actual.last leaf)))
    (radial : DependentVector fun leaf : Fin leaves.length =>
      CellPrograms (actual.curves leaf) (actual.first leaf) (actual.last leaf) parameter (parts.get leaf))
    (tables : CellPrograms.Tables radial)
    (programs : DependentVector fun leaf : Fin leaves.length => VectorData RefinementProgram (parts.get leaf).count)
    (programsOriginal : ∀ leaf, programs.get leaf = (CellPrograms.Tables.programs radial tables).get leaf)
    (cellObservations : ∀ cell : Primitive.CellOccurrence (point := fun point : Canonical => point)
      (starts := actual.first) (finishes := actual.last) parts, ((programs.get cell.1) cell.2).Observation)
    (rowWords : Fin leaves.length → List RefinementProgram)
    (rowWordsOriginal : ∀ leaf, rowWords leaf = List.ofFn (programs.get leaf))
    (rowFolds : ∀ leaf, Sum.ObservedFold (fun cell => (cellObservations ⟨leaf, cell⟩).output)
      (fun cell => (cellObservations ⟨leaf, cell⟩).geometric)
      (List.ofFn fun cell : Fin (parts.get leaf).count => cell))
    (cells : List (Primitive.CellOccurrence (point := fun point : Canonical => point)
      (starts := actual.first) (finishes := actual.last) parts))
    (cellsOriginal : cells = Primitive.wordCells (point := fun point : Canonical => point)
      (starts := actual.first) (finishes := actual.last) parts actual.positions)
    (cellFold : Sum.ObservedFold (fun cell => (cellObservations cell).output)
      (fun cell => (cellObservations cell).geometric) cells)
    (canonical : Source parameter) (periodProgram : CertifiedProgram.Program periodOperations)
    (periodOriginal : periodProgram = canonical.periodProgram)
    (periodView : CoherentNamed × GeometricApproximation)
    (periodOutput : periodView.1 = RefinementProgram.outputSum canonical.word)
    (periodGeometric : periodView.2 = RefinementProgram.geometricSum canonical.word)
    (initial : Endpoint.Observation canonical periodView scan.traversal.initial.direction)
    (terminal : Endpoint.Observation canonical periodView scan.traversal.terminal.direction)
    (initialCompared : NamedEquivalent initial.fold.1.name (PeriodMatrix.geometricNamed initial.fold.2).name)
    (terminalCompared : NamedEquivalent terminal.fold.1.name (PeriodMatrix.geometricNamed terminal.fold.2).name)
    (periodCompared : NamedEquivalent periodView.1.name (PeriodMatrix.geometricNamed periodView.2).name)
    {originalWord : List RefinementProgram}
    (comparison : RefinementProgram.OutputSumComparison originalWord canonical.word)
    (outputs : VectorData CoherentNamed 4) (denominator : Division.Prepared comparison.first)
    (first : TurnObservation canonical (Lifted.positiveTurn canonical.positive scan.traversal.initial.direction)
      comparison outputs periodView denominator)
    (motion : TurnObservation canonical scan.traversal.turn comparison outputs periodView denominator)
    (product : TurnObservation canonical
      (Lifted.compose (Lifted.positiveTurn canonical.positive scan.traversal.initial.direction) scan.traversal.turn)
      comparison outputs periodView denominator)
    (quotient : Division.Prepared.Quotient whole.output comparison.first)
    (initialOriginal : first.endpoint = initial.fold) (terminalOriginal : product.endpoint = terminal.fold)
    (form : Gram Rational) (diagonal : form.matrix = ⟨1, 0, 0, parameter⟩)
    (quarters : DependentVector fun entry : Quadrant =>
      Path.Winding.Comparison (canonical.preparations.get entry).edge parameter)
    {metricForm : Gram Rational} (metricPositive : metricForm.Positive)
    (sector : Sector metricForm)
    (change : Pair.ParameterMap Rational metricForm.determinant parameter) (changePositive : 0 < change.factor)
    (axis : Point Rational) (frame : Gram.Frame metricForm change axis)
    (startOriginal : root.edge.start = 0) (stopOriginal : root.edge.stop = 1)
    (framedPositions : ∀ time, scan.interval.Contains time → root.position parameter time =
      let first := transform frame.map.matrix (opposite sector.corner.right)
      let last := transform frame.map.matrix sector.corner.left
      ⟨first.x + time * (last.x - first.x), first.y + time * (last.y - first.y)⟩)
    (corner : TurnObservation canonical (Lifted.transport change changePositive canonical.positive
      (sector.lifted metricPositive)) comparison outputs periodView denominator)
    (half : TurnObservation canonical (Lifted.halfTurn canonical.positive)
      comparison outputs periodView denominator)
    (full : TurnObservation canonical (Lifted.integerTurns canonical.positive 1)
      comparison outputs periodView denominator)
    (halfUnit head : CoherentNamed)
    (twiceHalf : NamedEquivalent (CoherentNamed.add halfUnit halfUnit).name periodView.1.name)
    (headOriginal : head = Coherent.Additive.subtractName halfUnit whole.output)
    {sectorCanonical : Source metricForm.determinant} {sectorWord : List RefinementProgram}
    {sectorComparison : RefinementProgram.OutputSumComparison sectorWord sectorCanonical.word}
    {sectorOutputs : VectorData CoherentNamed 4} {sectorPeriod : CoherentNamed × GeometricApproximation}
    {sectorDenominator : Division.Prepared sectorComparison.first}
    (observed : Sector.Observation metricPositive sector sectorCanonical sectorComparison
      sectorOutputs sectorPeriod sectorDenominator)
    (parameterImages : Diamond.Source.ParameterImages change sectorCanonical)
    (parameterPrefix : Diamond.Source.ParameterImages.Prefix parameterImages observed.source.arc)
    (parameterQuarterWord : List Quadrant) (parameterQuarterWordOriginal : parameterQuarterWord = [0, 1, 2, 3])
    (parameterPrefixWord : List (Option Quadrant))
    (parameterPrefixWordOriginal : parameterPrefixWord = Endpoint.occurrences observed.source.arc.quadrant) :
    NamedEquivalent head.name (CoherentNamed.mul periodView.1 observed.source.reading).name := by
  let reading := admitted_reading_ofObservations
    actual positive coverScan coverInterval coverOriginal
    scan defined proper rootPartials rootPartialsOriginal
    rawOriginal source sourceAdmitted whole observations
    chordPrograms chordAdmitted chordObservations partials partialsOriginal
    pivots transverses pivotDerivatives transverseDerivatives pivotsOriginal
    transversesOriginal pivotDerivativesOriginal transverseDerivativesOriginal values radii
    factors radiiOriginal factorsOriginal common commonAdmitted
    positions positionsOriginal leafFold chordFold reciprocal
    reciprocalOriginal normalized occurrences inventory normalizedOriginal
    word wordOriginal parts radial tables
    programs programsOriginal cellObservations rowWords rowWordsOriginal
    rowFolds cells cellsOriginal cellFold canonical
    periodProgram periodOriginal periodView periodOutput periodGeometric
    initial terminal initialCompared terminalCompared periodCompared
  have adopted : Endpoint.Reading whole.output first.endpoint.1 product.endpoint.1 periodView.1
      scan.traversal.crossings :=
    Eq.mpr (congrArg₂ (fun before after : CoherentNamed × GeometricApproximation =>
      Endpoint.Reading whole.output before.1 after.1 periodView.1 scan.traversal.crossings)
      initialOriginal terminalOriginal) reading
  let clearing := fun time => (curve.denominatorAt time).normSq
  have clearingPositive (time : Rational) (inside : scan.interval.Contains time) : 0 < clearing time :=
    root.scale_positive time (defined time inside)
  have framedValues (time : Rational) (inside : scan.interval.Contains time) :
      Path.value root.edge parameter time =
        let first := transform frame.map.matrix (opposite sector.corner.right)
        let last := transform frame.map.matrix sector.corner.left
        Pair.scale (clearing time)
          ⟨first.x + time * (last.x - first.x), first.y + time * (last.y - first.y)⟩ :=
    (root.value_eq parameter time (defined time inside)).trans
      (congrArg (Pair.scale (clearing time)) (framedPositions time inside))
  exact Sector.Observation.physical_corner metricPositive sector change
    changePositive axis frame scan startOriginal stopOriginal clearing clearingPositive framedValues
    first motion product
    corner half full source whole quotient adopted halfUnit head twiceHalf headOriginal form diagonal quarters
    periodProgram periodOriginal observed parameterImages parameterPrefix
    parameterQuarterWord parameterQuarterWordOriginal parameterPrefixWord parameterPrefixWordOriginal

end Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared.CoverSources.Chords
