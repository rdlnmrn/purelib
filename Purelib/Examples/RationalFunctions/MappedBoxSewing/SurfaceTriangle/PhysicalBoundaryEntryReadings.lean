module

import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.CurvesBoundaryWord

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.Physical

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceReference.Triangle

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.RadialFaceOne

import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.CornersRadialCore

import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.Source
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.Scans

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.Traces.SourcesChordsAnchors
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.Connectors
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.SurfaceReference
import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.Core
import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.Affine
import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.Side
import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.Normalized

import Purelib.Geometry.Surfaces.Triangulation.Face.Planar
import Purelib.Topology.Surface.Triangulation.Quadrilateral
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Scale
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Observation
import Purelib.RationalFunctions.Curve.Turning
import Purelib.RationalFunctions.Curve.Canonical.Line.Segment
import Purelib.Data.Rat.Interval.Basic
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange
import Purelib.RationalFunctions.Curve.Basic
public import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
public import Purelib.Integration.Program.Comparison
import Purelib.Approximation.Gaussian.Geometric
public import Purelib.Data.Vector.Dependent
public import Purelib.Data.Vector.Basic
import Purelib.Geometry.Plane.Metric.Gram
import Purelib.Polynomial.Multivariate.Sparse
import Purelib.Data.Rat.Fraction.Field
import Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement
import Purelib.Geometry.Surfaces.Triangulation.Face
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
import Purelib.Algebra.Quadratic.Pair.Basic
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Data.Gaussian.Basic
import Purelib.Polynomial.Dense.Basic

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
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Integration
open Purelib.Data.Rat (Interval)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Plane.Turn.Path
open Purelib.Geometry.Rational.Plane.Turn.Path.Filling
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
open Jacobian.Boundary.PhysicalSources
open Purelib.Geometry.Surfaces.Triangulation.Turning.CommonParameter
open Traces.Sources.Chords
open Jacobian.Boundary.SurfaceReference.NativeFrame

namespace EntryReadings

/-- The two early physical side occurrences retain their actual six-word positions. -/
@[expose] public def sideCodes : VectorData (Fin 6) 2 := .cons 0 (.cons 2 .nil)

/-- Their original source sides keep the same indices zero and one. -/
@[expose] public def sourceSides : VectorData (Fin 4) 2 := .cons 0 (.cons 1 .nil)

/-- Both actual triangle edges are the original retained physical side operands. -/
private theorem side_edges (index : Fin 2) : (whole.get (sideCodes.get index)).edges 1 =
    PhysicalSources.edge false (sourceSides.get index) := by
  refine Fin.cases ?_ (fun last => Fin.cases ?_ (fun empty => Fin.elim0 empty) last) index
  · exact Physical.first_edge
  · exact Physical.second_edge

/-- Actual positive clearing relates both endpoint samples of the original physical and affine-side scans. -/
private theorem side_physical_phases (side : Fin 4) :
    ((Connectors.whole false side).comparisons.get 1).traversal.initial.direction =
      (Normalized.sides.get side).traversal.initial.direction ∧
    ((Connectors.whole false side).comparisons.get 1).traversal.terminal.direction =
      (Normalized.sides.get side).traversal.terminal.direction := by
  let first := Normalized.sides.get side
  let last := (Connectors.whole false side).comparisons.get 1
  have start : last.interval.lower = first.interval.lower :=
    (Connectors.interval_unit false side 1).1.trans
      (congrArg Interval.Bounds.lower (Normalized.side_interval side)).symm
  have finish : last.interval.upper = first.interval.upper :=
    (Connectors.interval_unit false side 1).2.trans
      (congrArg Interval.Bounds.upper (Normalized.side_interval side)).symm
  constructor
  · apply Sample.direction_eq_of_positive_scale first.traversal.initial last.traversal.initial
      ((Side.factors.get side).eval last.interval.lower) (Side.factor_positive side last.interval.lower)
    exact (Side.values side last.interval.lower).trans
      (congrArg (Pair.scale _) (congrArg (value (Side.edge side) (1 : Rational)) start))
  · apply Sample.direction_eq_of_positive_scale first.traversal.terminal last.traversal.terminal
      ((Side.factors.get side).eval last.interval.upper) (Side.factor_positive side last.interval.upper)
    exact (Side.values side last.interval.upper).trans
      (congrArg (Pair.scale _) (congrArg (value (Side.edge side) (1 : Rational)) finish))

/-- Genuine whole source geometry identifies both saved physical side endpoint phases with the old native readings. -/
public theorem side_phases (index : Fin 2) :
    ((compared.get (sideCodes.get index)).get 1).traversal.initial.direction =
      (Scans.scans.get (sourceSides.get index)).traversal.initial.direction ∧
    ((compared.get (sideCodes.get index)).get 1).traversal.terminal.direction =
      (Scans.scans.get (sourceSides.get index)).traversal.terminal.direction := by
  let actual := (compared.get (sideCodes.get index)).get 1
  let adopted := actual.cast (side_edges index)
  let old := (Connectors.whole false (sourceSides.get index)).comparisons.get 1
  have selected := Comparison.directions_eq adopted old
  have physical := side_physical_phases (sourceSides.get index)
  have native := Radial.FaceOne.side_directions index
  exact ⟨(Comparison.cast_initial_direction actual (side_edges index)).symm.trans
      (selected.1.trans (physical.1.trans native.1.symm)),
    (Comparison.cast_terminal_direction actual (side_edges index)).symm.trans
      (selected.2.trans (physical.2.trans native.2.symm))⟩

/-- Actual whole-path normalization identifies the two independently computed early physical side counts. -/
private theorem side_counts (index : Fin 2) :
    ((compared.get (sideCodes.get index)).get 1).traversal.crossings =
      (Scans.scans.get (sourceSides.get index)).traversal.crossings := by
  let actual := (compared.get (sideCodes.get index)).get 1
  have selected := Comparison.crossings_eq (actual.cast (side_edges index))
    ((Connectors.whole false (sourceSides.get index)).comparisons.get 1)
  exact (Comparison.cast_crossings actual (side_edges index)).symm.trans
    (selected.trans ((Normalized.side_readings (sourceSides.get index)).1.trans
      (Radial.FaceOne.side_crossings index).symm))

/-- Earlier readings retain their original bounded first-face row indices. -/
@[expose] public def earlyIndex (index : Fin 3) : Fin 4 := index.castLE (by decide)

/-- Earlier physical occurrences keep their original positions zero through two. -/
@[expose] public def earlyCode (index : Fin 3) : Fin 6 := index.castLE (by decide)

/-- Genuine whole-edge and affine-corner relations retain the first corner's independent physical count. -/
private theorem corner_count : ((compared.get 1).get 1).traversal.crossings =
    (Corners.Radial.scans.get 0).traversal.crossings := by
  let actual := (compared.get 1).get 1
  have selected := Comparison.crossings_eq (actual.cast Physical.corner_edge)
    ((Connectors.whole true 0).comparisons.get 1)
  exact (Comparison.cast_crossings actual Physical.corner_edge).symm.trans
    (selected.trans ((Normalized.corner_readings 0).1.trans
      (Radial.FaceOne.old_corner_crossings 0).symm))

/-- All three old source readings retain the independently computed actual triangle occurrence counts. -/
private theorem early_counts (index : Fin 3) :
    ((compared.get (earlyCode index)).get 1).traversal.crossings = Radial.FaceOne.counts.get (earlyIndex index) := by
  refine Fin.cases ?_ (fun next => Fin.cases ?_ (fun last =>
    Fin.cases ?_ (fun empty => Fin.elim0 empty) last) next) index
  · exact side_counts 0
  · exact corner_count
  · exact side_counts 1

/-- Actual shared physical samples identify the three old initial phases without replacing their endpoint owners. -/
public theorem early_initial (index : Fin 3) :
    ((compared.get (earlyCode index)).get 1).traversal.initial.direction =
      Radial.FaceOne.initial (Radial.FaceOne.rows.get (earlyIndex index)) := by
  refine Fin.cases ?_ (fun next => Fin.cases ?_ (fun last =>
    Fin.cases ?_ (fun empty => Fin.elim0 empty) last) next) index
  · exact (side_phases 0).1.trans (Radial.FaceOne.first_phase 0).symm
  · exact (Curves.Perimeter.Word.directions_meet 0).symm.trans
      ((side_phases 0).2.trans (Radial.FaceOne.first_phase 1).symm)
  · exact (side_phases 1).1.trans (Radial.FaceOne.first_phase 2).symm

/-- Actual shared physical samples identify all three old terminal phases, including the varying northwest endpoint. -/
public theorem early_terminal (index : Fin 3) :
    ((compared.get (earlyCode index)).get 1).traversal.terminal.direction =
      Radial.FaceOne.terminal (Radial.FaceOne.rows.get (earlyIndex index)) := by
  refine Fin.cases ?_ (fun next => Fin.cases ?_ (fun last =>
    Fin.cases ?_ (fun empty => Fin.elim0 empty) last) next) index
  · exact (side_phases 0).2.trans (Radial.FaceOne.last_phase 0).symm
  · exact (Curves.Perimeter.Word.directions_meet 1).trans
      ((side_phases 1).1.trans (Radial.FaceOne.last_phase 1).symm)
  · exact (side_phases 1).2.trans (Radial.FaceOne.last_phase 2).symm

/-- Each earlier initial observation is the same old complete bank at its genuine physical phase. -/
@[expose] public def earlyFirst : DependentVector fun index : Fin 3 =>
    Endpoint.Observation Anchors.canonical Anchors.canonicalFolds
      ((compared.get (earlyCode index)).get 1).traversal.initial.direction :=
  .ofFn fun index => (Radial.FaceOne.firsts.get (earlyIndex index)).cast (early_initial index).symm

/-- Each earlier terminal adopts the same complete old bank, retaining the actual northwest prefix. -/
@[expose] public def earlyLast : DependentVector fun index : Fin 3 =>
    Endpoint.Observation Anchors.canonical Anchors.canonicalFolds
      ((compared.get (earlyCode index)).get 1).traversal.terminal.direction :=
  .ofFn fun index => (Radial.FaceOne.lasts.get (earlyIndex index)).cast (early_terminal index).symm

/-- Both complete earlier endpoint folds remain their original supplied cache pairs. -/
public theorem early_folds (index : Fin 3) :
    (earlyFirst.get index).fold = (Radial.FaceOne.firsts.get (earlyIndex index)).fold ∧
    (earlyLast.get index).fold = (Radial.FaceOne.lasts.get (earlyIndex index)).fold := by
  have first : earlyFirst.get index = (Radial.FaceOne.firsts.get (earlyIndex index)).cast
      (early_initial index).symm := DependentVector.ofFn_get _ index
  have last : earlyLast.get index = (Radial.FaceOne.lasts.get (earlyIndex index)).cast
      (early_terminal index).symm := DependentVector.ofFn_get _ index
  exact ⟨(congrArg Endpoint.Observation.fold first).trans (Endpoint.Observation.cast_fold _ _),
    (congrArg Endpoint.Observation.fold last).trans (Endpoint.Observation.cast_fold _ _)⟩

/-- The same complete earlier programme observations are the original retained first-face source heads. -/
private theorem early_output (index : Fin 3) :
    (observations.get (earlyCode index)).output = Radial.FaceOne.physicalOutputs.get (earlyIndex index) := by
  refine Fin.cases ?_ (fun next => Fin.cases ?_ (fun last =>
    Fin.cases ?_ (fun empty => Fin.elim0 empty) last) next) index
  all_goals rfl

/-- Actual early source readings retain both physical endpoints and their own independent original crossing count. -/
public def earlyReading (index : Fin 3) : Endpoint.Reading (observations.get (earlyCode index)).output
    (earlyFirst.get index).fold.1 (earlyLast.get index).fold.1 Anchors.canonicalFolds.1
    ((compared.get (earlyCode index)).get 1).traversal.crossings := by
  have original := Radial.FaceOne.source_reading (earlyIndex index)
  have head := Eq.mpr (congrArg (fun value => Endpoint.Reading value
      (Radial.FaceOne.firsts.get (earlyIndex index)).fold.1 (Radial.FaceOne.lasts.get (earlyIndex index)).fold.1
      Anchors.canonicalFolds.1 (Radial.FaceOne.counts.get (earlyIndex index)))
    (early_output index)) original
  have endpoints := Eq.mpr (congrArg₂ (fun first last => Endpoint.Reading
      (observations.get (earlyCode index)).output first last Anchors.canonicalFolds.1
      (Radial.FaceOne.counts.get (earlyIndex index)))
    (congrArg Prod.fst (early_folds index).1) (congrArg Prod.fst (early_folds index).2)) head
  exact Eq.mpr (congrArg (fun count => Endpoint.Reading (observations.get (earlyCode index)).output
      (earlyFirst.get index).fold.1 (earlyLast.get index).fold.1 Anchors.canonicalFolds.1 count)
    (early_counts index)) endpoints

end EntryReadings

end Jacobian.Boundary.SurfaceReference.Triangle.Physical.Perimeter

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain

end
