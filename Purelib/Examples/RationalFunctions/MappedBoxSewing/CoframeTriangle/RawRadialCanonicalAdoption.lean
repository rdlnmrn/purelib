module

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Coframe.Triangle.Raw
import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeTriangle.RawNormalized
import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeTriangle.RawAnchors
import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeTriangle.RawRadial
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeTriangle.RawRadialCanonical
import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeTriangle.RawAggregate

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Coframe.Triangle

import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceReference.Triangle

import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.ComponentSources

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Base
import Purelib.Examples.RationalFunctions.MappedBoxSewing.Traces.SourcesChordsAnchors
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.SurfaceReference
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.RelativeScans

import Purelib.Approximation.Gaussian.Coherent.Additive
import Purelib.Approximation.Gaussian.Arithmetic.Neg
import Purelib.Geometry.Surfaces.Triangulation.Face.Planar
import Purelib.Topology.Surface.Triangulation.Quadrilateral
import Purelib.Approximation.Gaussian.Arithmetic.Mul
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Observation
import Purelib.RationalFunctions.Curve.Turning
import Purelib.Data.Rat.Interval.Basic
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Primitive.Path.Output
import Purelib.RationalFunctions.Curve.Basic
public import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
import Purelib.Integration.Program.Comparison
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Coherent.Additive.Sum
public import Purelib.Data.Vector.Dependent
import Purelib.Data.Vector.Basic
import Purelib.Approximation.Gaussian.Arithmetic.Add
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Geometry.Plane.Metric.Gram
import Purelib.Geometry.Plane.Point.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement
import Purelib.Geometry.Surfaces.Triangulation.Face
import Purelib.Approximation.Gaussian.Coherent.Additive.Sum.Observation
import Purelib.Algebra.Quadratic.Pair.Basic
public import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Data.Gaussian.Basic
import Purelib.Integration.Program.Gaussian.Cached.Basic
public import Purelib.Approximation.Gaussian.Equivalence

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

namespace Coframe.Triangle.Raw.Radial.Canonical

open Purelib.Data.Vector (DependentVector)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial
open Purelib.Geometry.Surfaces.Triangulation.Turning.CommonParameter
open Purelib.Topology.Surface.Triangulation (Corner)

/-- The same original bank family is the exact parent of its retained outer matrix column. -/
private def Matrices : Type _ := CellPrograms.MatrixColumns (sources := Corners.curves)
  (firsts := point) (lasts := fun root => point (Corner.nextPosition root)) (parts := partitions) banks

/-- The same original bank family is the exact parent of its retained outer restriction column. -/
private def Restrictions : Type _ := CellPrograms.RestrictionColumns (sources := Corners.curves)
  (firsts := point) (lasts := fun root => point (Corner.nextPosition root)) (parts := partitions) banks

/-- The same original bank family is the exact parent of its retained outer floor column. -/
private def Minima : Type _ := CellPrograms.MinimumColumns (sources := Corners.curves)
  (firsts := point) (lasts := fun root => point (Corner.nextPosition root)) (parts := partitions) banks

/-- The same original bank family is the exact parent of its retained physical preparation column. -/
private def Physical : Type _ := CellPrograms.PhysicalColumns (sources := Corners.curves)
  (firsts := point) (lasts := fun root => point (Corner.nextPosition root)) (parts := partitions) banks

/-- The same original bank family is the exact parent of its retained programme column. -/
private def Programs : Type _ := CellPrograms.ProgramColumns (sources := Corners.curves)
  (firsts := point) (lasts := fun root => point (Corner.nextPosition root)) (parts := partitions) banks

/-- Adopt the complete old matrix outer array without materializing any getter. -/
private def matrixColumn : Matrices := ⟨maps, fun root => by
  dsimp only [maps]
  exact DependentVector.ofFn_get _ root⟩

/-- Adopt the complete old restriction outer array without materializing any getter. -/
private def restrictedColumn : Restrictions := ⟨restrictions, fun root => by
  dsimp only [restrictions]
  exact DependentVector.ofFn_get _ root⟩

/-- Adopt the complete old floor outer array without materializing any getter. -/
private def minimumColumn : Minima := ⟨minima, fun root => by
  dsimp only [minima]
  exact DependentVector.ofFn_get _ root⟩

/-- Adopt the complete old physical outer array without materializing any preparation. -/
private def physicalColumn : Physical := ⟨physical, fun root => by
  dsimp only [physical]
  exact DependentVector.ofFn_get _ root⟩

/-- Adopt the complete old programme outer array and its original observation indices. -/
private def programColumn : Programs := ⟨programs, fun root => by
  dsimp only [programs]
  exact DependentVector.ofFn_get _ root⟩

/-- The projected column type keeps the actual retained old matrix column as its index. -/
private def Projected : Type _ := CellPrograms.ProjectionColumns banks matrixColumn

/-- Adopt the complete old projected outer array through only its genuine original matrix provenance. -/
private def projectedColumn : Projected := ⟨projected, fun root => by
  dsimp only [projected]
  exact DependentVector.ofFn_get _ root⟩

/-- The complete view type retains the same original three coframe bank parents. -/
private def View : Type _ := CellPrograms.Tables banks

/-- Cache only the new typed view tuple while retaining all six old outer array objects. -/
private def tableColumns : View := CellPrograms.Tables.ofCaches banks matrixColumn restrictedColumn minimumColumn
  physicalColumn projectedColumn programColumn

/-- The actual complete old columns and programme indices survive the new named adopter. -/
private theorem tableColumns_retained : CellPrograms.Tables.matrices banks tableColumns = maps ∧
    CellPrograms.Tables.restrictions banks tableColumns = restrictions ∧
      CellPrograms.Tables.minima banks tableColumns = minima ∧
        CellPrograms.Tables.physicals banks tableColumns = physical ∧
          HEq (CellPrograms.Tables.projections banks tableColumns) projected ∧
            CellPrograms.Tables.programs banks tableColumns = programs :=
  CellPrograms.Tables.ofCaches_retained banks matrixColumn restrictedColumn minimumColumn physicalColumn
    projectedColumn programColumn

/-- An actual existing coframe view is returned before any missing-column callback can run. -/
private def adopted
    (matrixSaved : Unit → Option (CellPrograms.MatrixColumns banks))
    (restrictedSaved : Unit → Option (CellPrograms.RestrictionColumns banks))
    (minimumSaved : Unit → Option (CellPrograms.MinimumColumns banks))
    (physicalSaved : Unit → Option (CellPrograms.PhysicalColumns banks))
    (projectedSaved : (matrix : CellPrograms.MatrixColumns banks) →
      Option (CellPrograms.ProjectionColumns banks matrix))
    (programsSaved : Unit → Option (CellPrograms.ProgramColumns banks)) : View :=
  CellPrograms.Tables.prepare banks (some tableColumns) matrixSaved restrictedSaved minimumSaved physicalSaved
    projectedSaved programsSaved

/-- Whole-cache adoption retains the exact existing tuple for all supplied missing-column callbacks. -/
private theorem adopted_original
    (matrixSaved : Unit → Option (CellPrograms.MatrixColumns banks))
    (restrictedSaved : Unit → Option (CellPrograms.RestrictionColumns banks))
    (minimumSaved : Unit → Option (CellPrograms.MinimumColumns banks))
    (physicalSaved : Unit → Option (CellPrograms.PhysicalColumns banks))
    (projectedSaved : (matrix : CellPrograms.MatrixColumns banks) →
      Option (CellPrograms.ProjectionColumns banks matrix))
    (programsSaved : Unit → Option (CellPrograms.ProgramColumns banks)) :
    adopted matrixSaved restrictedSaved minimumSaved physicalSaved projectedSaved programsSaved = tableColumns :=
  CellPrograms.Tables.prepare_some banks tableColumns matrixSaved restrictedSaved minimumSaved physicalSaved
    projectedSaved programsSaved

end Coframe.Triangle.Raw.Radial.Canonical

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain

namespace Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain

namespace Coframe.Triangle.Raw.Radial.Canonical

open Purelib.Data renaming Vector → VectorData
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Topology.Surface.Triangulation (Corner)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Riemann.Periods
open Jacobian.Boundary
open Traces.Sources

/-- The actual first and last nominal ray is nonzero by its original retained East-axis equation. -/
private theorem endpointNonzero : (⟨(point 0).re, (point 0).im⟩ : Pair Rational 1) ≠ 0 := by
  rewrite [point_zero]
  change (⟨1, 0⟩ : Pair Rational 1) ≠ 0
  decide

/-- The genuine original endpoint ray has the unit positive-cut phase, with its cut retained. -/
private theorem endpointPhase : (Direction.one : Direction 1).value =
    Direction.normalizedPair (⟨(point 0).re, (point 0).im⟩ : Pair Rational 1) := by
  rewrite [point_zero]
  change (⟨1, 0⟩ : Pair Rational 1) = Direction.normalizedPair ⟨1, 0⟩
  decide

/-- Adopt the complete old global fold and its direct saved relation without a fold or controller factory. -/
private def canonicalObservedFold : Sum.ObservedFold
    (fun cell : Cell => ((observations.get cell.1).get cell.2).output)
    (fun cell : Cell => ((observations.get cell.1).get cell.2).geometric) cells :=
  ⟨folds.1, folds.2, ⟨foldCompared, rfl, rfl⟩⟩

/-- The adopted global cell fold retains both complete original folds and their same original controller. -/
private theorem canonicalObservedFold_retained : canonicalObservedFold.1 = folds.1 ∧
    canonicalObservedFold.2.1 = folds.2 ∧ canonicalObservedFold.2.2.val = foldCompared := ⟨rfl, rfl, rfl⟩

/-- The actual original coframe word admits supplied genuine endpoint caches without dropping either cut term.

The existing original three corner scans and all old cell observations,
arrays and fold/period controllers remain retained. Endpoint observations
and their compared factors are explicit additional caches. Their two
folds remain separate operands even on the same positive-cut ray.
-/
private def endpointReadings
    (initial terminal : Endpoint.Observation canonical period (Direction.one : Direction 1))
    (initialCompared : NamedEquivalent initial.fold.1.name (PeriodMatrix.geometricNamed initial.fold.2).name)
    (terminalCompared : NamedEquivalent terminal.fold.1.name (PeriodMatrix.geometricNamed terminal.fold.2).name) :
    Endpoint.Reading folds.1 initial.fold.1 terminal.fold.1 period.1
      (Primitive.wordCrossings Normalized.scans word) :=
  Primitive.word_output_equivalent_ofObservations canonical periodProgram rfl point
    (fun root : Fin 3 => root) Corner.nextPosition Corners.curves curve_original Corners.preparations
    Normalized.scans partitions banks tableColumns programs
    (fun root => congrArg (fun column => column.get root) tableColumns_retained.2.2.2.2.2.symm)
    path cells cells_original
    (fun cell => (observations.get cell.1).get cell.2) canonicalObservedFold
    Direction.one Direction.one endpointNonzero endpointNonzero endpointPhase endpointPhase
    period Chords.Anchors.canonicalOutput_original rfl initial terminal initialCompared terminalCompared periodCompared

/-- The paid original coframe reading uses the independently derived crossing one and retains both endpoint folds. -/
public def endpointReadings_count
    (initial terminal : Endpoint.Observation canonical period (Direction.one : Direction 1))
    (initialCompared : NamedEquivalent initial.fold.1.name (PeriodMatrix.geometricNamed initial.fold.2).name)
    (terminalCompared : NamedEquivalent terminal.fold.1.name (PeriodMatrix.geometricNamed terminal.fold.2).name) :
    Endpoint.Reading folds.1 initial.fold.1 terminal.fold.1 period.1 1 :=
  Eq.ndrec (motive := fun count => Endpoint.Reading folds.1 initial.fold.1 terminal.fold.1 period.1 count)
    (endpointReadings initial terminal initialCompared terminalCompared) crossings

end Coframe.Triangle.Raw.Radial.Canonical

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain

namespace Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain

namespace Coframe.Triangle.Raw.Radial.Canonical

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Approximation.Gaussian.Arithmetic
open Purelib.Riemann.Periods
open Jacobian.Boundary
open Jacobian.Boundary.PhysicalSources
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum

/-- The retained original East sample has exactly the positive-cut unit direction. -/
public theorem eastPhase : (Relative.Scans.lineScans.get 0).traversal.initial.direction =
    (Direction.one : Direction (1 : Rational)) := by
  apply Direction.ext
  have normalized := congrArg Direction.value (Relative.Scans.lineScans.get 0).traversal.initial.direction_eq
  change Direction.normalizedPair
    (Path.value (Relative.Scans.linePreparations.get 0).edge 1
      (Relative.Scans.lineScans.get 0).interval.lower) = _ at normalized
  have value := Raw.Anchors.old_initial_value 0
  change Path.value (Relative.Scans.linePreparations.get 0).edge 1
    (Relative.Scans.lineScans.get 0).interval.lower =
      (⟨(sourceRay 0).x, (sourceRay 0).y⟩ : Pair Rational 1) at value
  have ray := SurfaceReference.Triangle.ray_zero
  change sourceRay 0 = ⟨1, 0⟩ at ray
  rewrite [value, ray] at normalized
  exact normalized.symm.trans (by change Direction.normalizedPair (⟨1, 0⟩ : Pair Rational 1) = ⟨1, 0⟩; decide)

/-- Adopt the complete original East endpoint once with only its genuinely proved phase index transported. -/
@[expose] public def east : Endpoint.Observation canonical period (Direction.one : Direction (1 : Rational)) :=
  (Relative.Scans.firstAnchors.get 0).cast eastPhase

/-- The complete endpoint adoption is exactly the original cached observation's phase cast. -/
private theorem east_original : east = (Relative.Scans.firstAnchors.get 0).cast eastPhase := by rfl

/-- All original prefix, programme, head, raw and normalized fields survive the phase-index adoption. -/
private theorem east_retained : HEq east (Relative.Scans.firstAnchors.get 0) := by
  have original {first last : Direction (1 : Rational)} (same : first = last)
      (actual : Endpoint.Observation canonical period first) : HEq (actual.cast same) actual := by
    cases same
    exact heq_of_eq (Endpoint.Observation.cast_rfl actual)
  exact original eastPhase (Relative.Scans.firstAnchors.get 0)

/-- Both folded endpoint fields remain the same complete original saved pair. -/
private theorem east_fold : east.fold = (Relative.Scans.firstAnchors.get 0).fold :=
  Endpoint.Observation.cast_fold _ _

/-- The old completed East controller is transported through only the exact retained-fold equation. -/
public def eastCompared : NamedEquivalent east.fold.1.name (PeriodMatrix.geometricNamed east.fold.2).name :=
  Eq.mp (congrArg (fun pair : CoherentNamed × GeometricApproximation =>
    NamedEquivalent pair.1.name (PeriodMatrix.geometricNamed pair.2).name) east_fold.symm)
    ComponentSources.relativeAnchorCompared

/-- The complete adopted controller remains the original saved factor with only its fold index transported. -/
private theorem eastCompared_original : eastCompared =
    Eq.mp (congrArg (fun pair : CoherentNamed × GeometricApproximation =>
      NamedEquivalent pair.1.name (PeriodMatrix.geometricNamed pair.2).name) east_fold.symm)
      ComponentSources.relativeAnchorCompared := by rfl

/-- Both actual endpoint slots consume the same complete retained endpoint and controller. -/
@[expose] public def closedReadings : Endpoint.Reading folds.1 east.fold.1 east.fold.1 period.1 1 :=
  endpointReadings_count east east eastCompared eastCompared

/-- The complete observed-cell reading retains both endpoint terms before paid cancellation. -/
private theorem closedReadings_original : closedReadings =
    endpointReadings_count east east eastCompared eastCompared := by rfl

/-- The same actual retained endpoint head cancels by paid additive inversion, leaving the original period. -/
public def endpointPeriod : NamedEquivalent folds.1.name period.1.name := by
  have reading := closedReadings
  dsimp only [Endpoint.Reading] at reading
  rewrite [show ((1 : Int) : Canonical) = 1 by decide] at reading
  change NamedEquivalent folds.1.name
    (CoherentNamed.add (CoherentNamed.add east.fold.1 (CoherentNamed.neg east.fold.1))
      (CoherentNamed.mul (CoherentNamed.Coherence.exact (1 : Canonical)) period.1)).name at reading
  exact reading.trans
    ((Congruence.coherentAdd_respects
      (CoherentNamed.add east.fold.1 (CoherentNamed.neg east.fold.1)) (CoherentNamed.Coherence.exact 0)
      (CoherentNamed.mul (CoherentNamed.Coherence.exact (1 : Canonical)) period.1) period.1
      (Neg.coherentAdd_neg_right east.fold.1) (Mul.coherentMul_one_left period.1)).trans
        (Add.coherentAdd_zero_left period.1))

/-- The original six source observations reach their same period through the actual saved cell and endpoint payments. -/
private def sourcePeriodFromEndpoints : NamedEquivalent Aggregate.output.name period.1.name :=
  Aggregate.cellsCompared.trans endpointPeriod

/-- The actual whole-source comparison retains its original source-to-cell payment before endpoint cancellation. -/
private theorem sourcePeriodFromEndpoints_original : sourcePeriodFromEndpoints =
    Aggregate.cellsCompared.trans endpointPeriod := by rfl

end Coframe.Triangle.Raw.Radial.Canonical

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
