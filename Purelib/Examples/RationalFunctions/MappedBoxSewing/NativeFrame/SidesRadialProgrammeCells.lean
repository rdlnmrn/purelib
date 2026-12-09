module

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.SidesRadialCore
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.SidesRadialProgramme

import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.Source

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.Connectors
import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.Core

public import Purelib.Geometry.Rational.Polygon.Turning.Realization
public import Purelib.Geometry.Rational.Polygon.Turning.Realization.Source.Observation
import Purelib.RationalFunctions.Curve.Turning
import Purelib.Data.Rat.Interval.Basic
public import Purelib.Geometry.Rational.Polygon.Turning.Realization.Source
import Purelib.RationalFunctions.Curve.Turning.Program
import Purelib.RationalFunctions.Curve.Basic
public import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
import Purelib.Integration.Program.Gaussian.Admission
public import Purelib.Integration.Program.Comparison
public import Purelib.Approximation.Gaussian.Geometric
import Purelib.Polynomial.Bounds.Horner
import Purelib.Integration.Program.Gaussian.Rational.Affine
import Purelib.Data.List.OfFn.Basic
import Purelib.Integration.Program.Gaussian.Combination
public import Purelib.Data.Vector.Dependent
import Purelib.Data.Vector.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.RationalFunctions.Ascending.Rational.Basic
public import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Data.Gaussian.Basic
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
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary (Family)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane.Metric.Field (DeterminantFactor Differential)
open Purelib.Geometry.Plane.Metric.Connection (Scaled)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Polygon.Turning (Segment Realization)
open Purelib.Geometry.Rational.Polygon.Turning.Realization (Sources)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning renaming Prepared → CurvePrepared
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Polygon.Turning (Segment Realization Chain)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Traces.Sources.Chords
namespace Jacobian.Boundary.SurfaceReference.NativeFrame.Sides.Radial.Programme.Cells

/-- The original one-segment realization retains the same supplied shifted side segment and its full turn. -/
@[expose] public def original (entry : Fin 2) : Realization (by decide : (0 : Rational) < 1)
    (fun _ : Unit => (Sides.Radial.scans.get entry).traversal.turn)
      (Sides.Radial.scans.get entry).traversal.initial.direction [()] :=
  .cons (segments.get entry) (.nil (segments.get entry).product)

/-- Adopt the complete retained shifted radial source tuple as the same original realization's source spine. -/
public def sourceSpine (entry : Fin 2) : Realization.Sources (original entry) :=
  ⟨actual entry, PUnit.unit⟩

section

attribute [local irreducible] Sides.Radial.scans Lifted.positiveTurn Lifted.inverse Lifted.compose

set_option genInjectivity false in
/-- The exact original cache retains its same one-segment realization, radial source and complete fourteen tables. -/
public structure Input (entry : Fin 2) where
  /-- The retained original one-segment turning realization. -/
  original : Realization (by decide : (0 : Rational) < 1)
    (fun _ : Unit => (Sides.Radial.scans.get entry).traversal.turn)
      (Sides.Radial.scans.get entry).traversal.initial.direction [()]
  /-- The retained source spine over that realization. -/
  source : Sources original
  /-- The retained completed fourteen-table radial observation over that realization and source spine. -/
  observation : Sources.Observation original source 1 rfl

end

/-- Build only the missing typed radial views and whole folds, retaining both path/spine wrappers once beside them. -/
@[expose] public def inputs : DependentVector Input := .ofFn fun entry =>
  let path := original entry
  let source := sourceSpine entry
  ⟨path, source, Sources.Observation.prepare path source 1 rfl⟩

/-- Read the same completed fourteen-table observation without rebuilding any path, source, head or fold. -/
public abbrev observed (entry : Fin 2) := (inputs.get entry).observation

/-- The retained original path is the same genuine one-segment constructor. -/
public theorem input_original (entry : Fin 2) : (inputs.get entry).original = original entry :=
  congrArg (fun actual : Input entry => actual.original) (DependentVector.ofFn_get _ entry)

/-- Read the same actual original source curve at the retained dependent cache. -/
private def inputCurve (entry : Fin 2) (actual : Input entry) := Sources.curve actual.original actual.source (0 : Fin 1)

/-- The sole retained whole-curve row is exactly the supplied normalized source curve. -/
private theorem observed_curve (entry : Fin 2) : (observed entry).chords.curves 0 = (actual entry).curve := by
  have clause {base : Direction (1 : Rational)} {lift : Lifted (1 : Rational)}
      (segment : Segment base lift) (source : Segment.Sources segment) :
      Realization.Sources.curve
        (@Realization.cons (1 : Rational) Unit (by decide) (fun _ => lift) base () []
          segment (.nil segment.product))
          (show Realization.Sources (@Realization.cons (1 : Rational) Unit (by decide) (fun _ => lift)
            base () [] segment (.nil segment.product)) from by
            dsimp only [Realization.Sources]
            exact ⟨source, PUnit.unit⟩) (0 : Fin 1) = source.curve := rfl
  exact ((observed entry).chords.curves_eq 0).trans
    ((congrArg (inputCurve entry) (DependentVector.ofFn_get _ entry)).trans
      (clause (segments.get entry) (actual entry)))

/-- The original table retains the complete supplied preparation under erased curve-index transport. -/
private theorem observed_prepared (entry : Fin 2) : HEq ((observed entry).chords.whole.get 0) (prepared entry) := by
  have clause {base : Direction (1 : Rational)} {lift : Lifted (1 : Rational)}
      (segment : Segment base lift) (source : Segment.Sources segment) :
      HEq (Realization.Sources.prepared
        (@Realization.cons (1 : Rational) Unit (by decide) (fun _ => lift) base () []
          segment (.nil segment.product))
          (show Realization.Sources (@Realization.cons (1 : Rational) Unit (by decide) (fun _ => lift)
            base () [] segment (.nil segment.product)) from by
            dsimp only [Realization.Sources]
            exact ⟨source, PUnit.unit⟩) (0 : Fin 1)) source.prepared := HEq.rfl
  have reader {first last : Input entry} (same : first = last) :
      HEq (Sources.prepared first.original first.source (0 : Fin 1))
        (Sources.prepared last.original last.source (0 : Fin 1)) := by
    cases same
    rfl
  exact (heq_of_eq ((observed entry).chords.whole_eq 0)).trans
    ((CurvePrepared.cast_original _ _).trans
      ((reader (DependentVector.ofFn_get _ entry)).trans (clause (segments.get entry) (actual entry))))

/-- Genuine normalized whole admission concerns that same retained table preparation. -/
private theorem observed_admitted (entry : Fin 2) : (sources.get entry).program.Admits
    (((observed entry).chords.whole.get 0).turningCoefficient 1) :=
  (admitted entry).congr fun time _ _ =>
    (CurvePrepared.turningCoefficient_heq (observed_curve entry) ((observed entry).chords.whole.get 0)
      (prepared entry) (observed_prepared entry) 1 time).symm

/-- Retain only the missing one-row list spine over the same already saved radial cell programmes. -/
private def rowWords : VectorData (List RefinementProgram) 2 := vectorOfFn fun entry =>
  List.ofFn ((observed entry).programRows.programs.get 0)

/-- The saved row word uses those same bounded cell programmes in their original order. -/
private theorem rowWord_original (entry : Fin 2) : rowWords.get entry =
    List.ofFn ((observed entry).programRows.programs.get 0) := vectorOfFn_apply _ entry

/-- The original radial occurrence type retains its sole row and genuine partition bounds. -/
private abbrev Cell (entry : Fin 2) := (row : Fin 1) × Fin ((observed entry).chords.partitions.get row).count

/-- The original one-segment realization has exactly its sole bounded row occurrence. -/
private theorem positions (entry : Fin 2) : (original entry).positions = [0] :=
  (original entry).positions_eq.trans rfl

/-- The complete original radial programme word is exactly its same saved sole row word. -/
private theorem cell_word (entry : Fin 2) :
    (observed entry).summary.occurrences.map (fun cell => ((observed entry).programRows.programs.get cell.1) cell.2) =
      rowWords.get entry := by
  let rows (row : Fin 1) : List (Cell entry) := List.ofFn fun cell => ⟨row, cell⟩
  let program (cell : Cell entry) := ((observed entry).programRows.programs.get cell.1) cell.2
  have cells : (observed entry).summary.occurrences = (original entry).positions.flatMap rows :=
    (observed entry).summary.occurrences_eq.trans
      ((Primitive.wordCells_eq (observed entry).chords.partitions (inputs.get entry).original.positions).trans
        (congrArg (fun path => path.positions.flatMap rows) (input_original entry)))
  have single {Item : Type} (row : Fin 1 → List Item) : ([0] : List (Fin 1)).flatMap row = row 0 := by
    change row 0 ++ [] = row 0
    exact List.append_nil _
  have ordered : (observed entry).summary.occurrences = rows 0 := cells.trans
    ((congrArg (fun word : List (Fin 1) => word.flatMap rows) (positions entry)).trans (single rows))
  exact (congrArg (List.map program) ordered).trans
    (Purelib.Data.List.OfFn.Basic.map_ofFn.trans (rowWord_original entry).symm)

/-- The supplied whole radial output is that same saved row's original programme fold. -/
private theorem radial_output_original (entry : Fin 2) : (observed entry).summary.folds.1 =
    RefinementProgram.outputSum (rowWords.get entry) :=
  (observed entry).summary.folds_output.trans
    (congrArg RefinementProgram.outputSum (cell_word entry))

/-- The supplied whole radial geometry is the same row's original geometric fold. -/
private theorem radial_geometric_original (entry : Fin 2) : (observed entry).summary.folds.2 =
    RefinementProgram.geometricSum (rowWords.get entry) :=
  (observed entry).summary.folds_geometric.trans
    (congrArg RefinementProgram.geometricSum (cell_word entry))

/-- Genuine partition admission compares both supplied normalized whole and retained radial observations. -/
private def compared (entry : Fin 2) : NamedEquivalent
    (Programme.observations.get entry).output.name (observed entry).summary.folds.1.name :=
  ((observed entry).chords.whole.get 0).partition_output_equivalent_ofObservations 1
    ((observed entry).chords.partitions.get 0)
    (Line.Radial.cellAt ((observed entry).chords.partitions.get 0)) (fun _ => rfl)
    ((observed entry).programRows.physical.get 0) (sources.get entry).program (observed_admitted entry)
    ((observed entry).programRows.programs.get 0) (fun cell => (observed entry).admitted 0 cell)
    (rowWords.get entry) (rowWord_original entry) ((observed entry).programRows.heads.get 0)
    (fun cell => (observed entry).heads_original 0 cell)
    (Programme.observations.get entry).output (observed entry).summary.folds.1
    (Programme.observations.get entry).output_original (radial_output_original entry)
    (Programme.observations.get entry).geometric (observed entry).summary.folds.2
    (Programme.observations.get entry).geometric_original (radial_geometric_original entry)

/-- Cache each same supplied radial whole fold beside its once-completed partition controller. -/
public def comparisons : DependentVector fun entry : Fin 2 =>
    (CoherentNamed × GeometricApproximation) ×
      NamedEquivalent (Programme.observations.get entry).output.name (observed entry).summary.folds.1.name :=
  .ofFn fun entry => ((observed entry).summary.folds, compared entry)

/-- Read the genuine physical-side to same radial-cell output comparison with both retained controllers. -/
@[expose] public def physical_meaning (entry : Fin 2) : NamedEquivalent
    (originalObservation entry).output.name (observed entry).summary.folds.1.name :=
  (whole_meaning entry).trans (comparisons.get entry).2

end Jacobian.Boundary.SurfaceReference.NativeFrame.Sides.Radial.Programme.Cells

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
