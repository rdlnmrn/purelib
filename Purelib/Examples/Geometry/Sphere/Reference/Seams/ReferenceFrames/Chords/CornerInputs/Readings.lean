module

import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
import Purelib.Algebra.Field.ExplicitField
import Purelib.Algebra.Quadratic.Pair.Scale
import Purelib.Topology.Surface.Triangulation.Preparation

import Purelib.RationalFunctions.Curve.Canonical.Line.Radial
import Purelib.Topology.Surface.Triangulation.Link.Path
import Purelib.Topology.Surface.Triangulation.Corners
import Purelib.LinearAlgebra.Coordinates2.Matrix

import Purelib.Integration.Program.Gaussian.Admission.Reparameterization
import Purelib.Geometry.Surfaces.Triangulation.Turning.Expression
import Purelib.Integration.Program.Gaussian.Rational
import Purelib.Integration.Program.Comparison
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Topology.Surface.Triangulation.Incidence.Permutation
import Purelib.LinearAlgebra.Coordinates2.Invertible
import Purelib.Data.Int.Arithmetic
import Purelib.Algebra.Quadratic.Pair.Norm.Positive
import Purelib.Algebra.Quadratic.Pair.Norm
import Purelib.Polynomial.Clearance.Pair.Basic
import Purelib.RationalFunctions.Curve.Turning
import Purelib.Integration.Program.Gaussian.Combination
import Purelib.Data.List.Map
import Purelib.Data.Vector.Dependent
import Purelib.Data.Vector.Basic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Tactic.Ring
import Purelib.Integration.Program.Gaussian.Admission.Reparameterization.Chain
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.List.OfFn.Basic
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Geometry.Rational.Polygon.Turning.Realization.Source
import Purelib.RationalFunctions.Curve.Canonical.Line.Segment
import Purelib.Algebra.Quadratic.Pair.Basic
import Purelib.Geometry.Rational.Polygon.Turning.Realization.Source.Observation
import Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement.Source
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
import Purelib.RationalFunctions.Curve.Turning.Restriction
import Purelib.Approximation.Gaussian.Arithmetic.Neg
import Purelib.Approximation.Gaussian.Arithmetic.Add
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Riemann.Periods.PeriodMatrix
import Purelib.Data.List.Path
import Purelib.Approximation.Gaussian.Coherent.Additive.Multiple
import Purelib.Geometry.Space.Sphere.Stereographic.Cells
import Purelib.Geometry.Surfaces.Triangulation.Turning.Expression.Source.Path
import Purelib.Geometry.Plane.Point.Vector
import Purelib.Polynomial.Ascending.Rational.Evaluation
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Angular
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Data.Gaussian.Basic
import Purelib.Geometry.Rational.Plane.Turn.Differential
import Purelib.Integration.Program.Gaussian.Admission
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Filling.Source
import Purelib.Topology.Surface.Triangulation.Boundary.Components
import Purelib.Approximation.Gaussian.Coherent.Additive
import Purelib.Approximation.Gaussian.Coherent.Additive.Sum
import Purelib.RationalFunctions.Curve.Canonical.Line.Program
import Purelib.Geometry.Plane.Quadrant
import Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions
import Purelib.Data.Rat.Interval.ConvexCombination
import Purelib.RationalFunctions.Curve.Canonical.Line.Weights
import Purelib.Geometry.Projective.Homography.Parameter
import Purelib.Geometry.Rational.Plane.Turn.Lifted.Sum
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Contraction

import Purelib.Approximation.Gaussian.Coherent.Additive.Sum.Observation
import Purelib.Geometry.Surfaces.Triangulation.Turning.Expression.Source
import Purelib.Topology.Surface.Triangulation.Octahedron
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Path
import Purelib.Topology.Surface.Triangulation.Incidence
import Purelib.Integration.Program.Gaussian.Basic
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.RationalFunctions.Ascending.Rational.Evaluation

public import Purelib.Examples.Geometry.Sphere.Ordinary.Balance
public import Purelib.Examples.Geometry.Sphere.Reference.Seams.ReferenceFrames.Chords.CornerInputs

/-!
# Reference Seams ReferenceFrames Chords CornerInputs Readings on the original stereographic sphere

The original maps, curves, source programmes and retained caches remain
parents of these constructions and their exact geometric/source readbacks.
-/

open Purelib.Data.Rat.Fraction.Cast.Order (natCast_pos_direct)

namespace Purelib.Examples.Geometry.Sphere.Reference.Seams.ReferenceFrames.Chords.CornerInputs.Readings

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Topology.Surface.Triangulation
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Plane.Turn.Path.Filling
open Purelib.Data.List

/-- The original corner-indexed connector word retains every corresponding original incidence-slot scan. -/
private theorem connector_word (boundary : Fin 4) :
    Lifted.sum Reference.common.positive
      (fun corner : Corner Octahedron.owner =>
        (comparison (Occurrences.comparisonsAt corner) (.boundary boundary)).traversal.turn)
      Reference.enumeration.faces =
    Lifted.sum Reference.common.positive
      (fun corner : Corner Octahedron.owner =>
        (Occurrences.scan (Octahedron.surface.incidence.slot corner) boundary).traversal.turn)
      Reference.enumeration.faces :=
  Lifted.sum_congr Reference.common.positive Reference.enumeration.faces _ _ (fun corner _ =>
    PhysicalSides.turn_retained _ _
      (congrArg (fun paths : Paths Quadrilateral.disk => path paths (.boundary boundary))
        (Occurrences.paths_corner corner)).symm
      (Occurrences.scan_original _ _ (Occurrences.paths_corner corner)
        (Occurrences.comparisons_corner corner) boundary).symm)

/-- The true cyclic previous-corner permutation preserves the entire retained terminal connector word. -/
private theorem previous_fold :
    Lifted.sum Reference.common.positive
      (fun corner : Corner Octahedron.owner =>
        (comparison (Occurrences.comparisonsAt corner.previous) (.boundary ⟨0, by decide⟩)).traversal.turn)
      Reference.enumeration.faces =
    Lifted.sum Reference.common.positive
      (fun corner : Corner Octahedron.owner =>
        (comparison (Occurrences.comparisonsAt corner) (.boundary ⟨0, by decide⟩)).traversal.turn)
      Reference.enumeration.faces :=
  (Lifted.sum_map Reference.common.positive
    (fun corner : Corner Octahedron.owner =>
      (comparison (Occurrences.comparisonsAt corner) (.boundary ⟨0, by decide⟩)).traversal.turn)
    Corner.previous Reference.enumeration.faces).symm.trans
      (Lifted.sum_permutation Reference.common.positive _ Reference.enumeration.previous_permutation)

/-- The actual independently scanned negative tops retain the same full previous connector word and its cyclic order. -/
private theorem top_fold :
    Lifted.sum Reference.common.positive (fun corner => (topComparison corner).traversal.turn)
      Reference.enumeration.faces =
    Lifted.sum Reference.common.positive
      (fun corner : Corner Octahedron.owner =>
        (comparison (Occurrences.comparisonsAt corner) (.boundary ⟨0, by decide⟩)).traversal.turn)
      Reference.enumeration.faces := by
  have actual := Lifted.sum_congr Reference.common.positive Reference.enumeration.faces
    (fun corner => (topComparison corner).traversal.turn)
    (fun corner : Corner Octahedron.owner =>
      (comparison (Occurrences.comparisonsAt corner.previous) (.boundary ⟨0, by decide⟩)).traversal.turn)
    (fun corner _ => (top_readings corner).1.trans
      (PhysicalSides.turn_retained _ _ (previous_original corner).1 (previous_original corner).2))
  exact actual.trans previous_fold

/-- The six saved raw reversals read the inverse of the entire original raw corner word without another scan. -/
private theorem backward_fold :
    Lifted.sum Reference.common.positive
      (fun corner : Corner Octahedron.owner => (backward corner).turn) Reference.enumeration.faces =
      (Lifted.sum Reference.common.positive
        (fun corner : Corner Octahedron.owner =>
          (rawComparison (entry corner.face).2 corner.position).traversal.turn)
        Reference.enumeration.faces).inverse :=
  (Lifted.sum_congr Reference.common.positive Reference.enumeration.faces
    (fun corner : Corner Octahedron.owner => (backward corner).turn)
    (fun corner : Corner Octahedron.owner =>
      (rawComparison (entry corner.face).2 corner.position).traversal.turn.inverse)
    (fun corner _ => (raw_reversal_readings (entry corner.face).2 corner.position).1)).trans
      (Lifted.inverse_sum Reference.common.positive
        (fun corner : Corner Octahedron.owner =>
          (rawComparison (entry corner.face).2 corner.position).traversal.turn)
        Reference.enumeration.faces).symm

/-- The same original corner-indexed connectors retain the independently derived physical-side two-turn residual.

The actual incidence word and its cyclic previous permutation identify
both complete connector sums. Only the separately proved physical-side
fold supplies the two full turns; no corner filling or corner sum is used.
-/
private theorem corner_connector_inventory :
    Lifted.compose
      (Lifted.sum Reference.common.positive
        (fun corner : Corner Octahedron.owner =>
          (comparison (Occurrences.comparisonsAt corner) (.boundary ⟨2, by decide⟩)).traversal.turn)
        Reference.enumeration.faces)
      (Lifted.integerTurns Reference.common.positive 2) =
      (Lifted.sum Reference.common.positive
        (fun corner : Corner Octahedron.owner =>
          (comparison (Occurrences.comparisonsAt corner.previous) (.boundary ⟨0, by decide⟩)).traversal.turn)
        Reference.enumeration.faces).inverse := by
  have actual := PhysicalSides.face_connector_inventory
  have word : Reference.enumeration.faces = List.ofFn (Corner.ofCode Octahedron.owner) :=
    Reference.enumeration.faces_eq
  rewrite [← word] at actual
  rewrite [previous_fold]
  have first := congrArg (fun turn => Lifted.compose turn (Lifted.integerTurns Reference.common.positive 2))
    (connector_word ⟨2, by decide⟩)
  have last := congrArg Lifted.inverse (connector_word ⟨0, by decide⟩)
  exact first.trans (actual.trans last.symm)

/-- Each original connector word is exactly the full face-side occurrence word in the retained checked incidence. -/
private theorem connector_occurrences (boundary : Fin 4) :
    Lifted.sum Reference.common.positive
      (fun corner : Corner Octahedron.owner =>
        (comparison (Occurrences.comparisonsAt corner) (.boundary boundary)).traversal.turn)
      Reference.enumeration.faces =
    Lifted.sum Reference.common.positive (fun slot => (Occurrences.scan slot boundary).traversal.turn)
      Octahedron.surface.incidence.faceOccurrences := by
  have word : Reference.enumeration.faces = List.ofFn (Corner.ofCode Octahedron.owner) :=
    Reference.enumeration.faces_eq
  have original := Lifted.sum_map Reference.common.positive
    (fun slot => (Occurrences.scan slot boundary).traversal.turn) Octahedron.surface.incidence.slot
    (List.ofFn (Corner.ofCode Octahedron.owner))
  rewrite [OfFn.Basic.map_ofFn, ← word] at original
  exact (connector_word boundary).trans original.symm

/-- Original strip telescoping retains the complete internal phase word beside both actual connector words.

The physical-side pairing theorem derives that same phase word from the
actual two physical scans on each original internal cell. This inventory
keeps those supplied phase comparisons before any integer normalization.
-/
private theorem corner_phase_inventory :
    Lifted.compose
      (Lifted.sum Reference.common.positive
        (fun corner : Corner Octahedron.owner =>
          (comparison (Occurrences.comparisonsAt corner) (.boundary ⟨2, by decide⟩)).traversal.turn)
        Reference.enumeration.faces)
      (Lifted.sum Reference.common.positive
        (fun original => (InternalPhases.comparison original).traversal.turn)
        (List.ofFn (fun original : Fin Octahedron.owner.internalEdges.length => original))) =
      (Lifted.sum Reference.common.positive
        (fun corner : Corner Octahedron.owner =>
          (comparison (Occurrences.comparisonsAt corner.previous) (.boundary ⟨0, by decide⟩)).traversal.turn)
        Reference.enumeration.faces).inverse := by
  rewrite [previous_fold]
  let phase := Lifted.sum Reference.common.positive
    (fun original => (InternalPhases.comparison original).traversal.turn)
    (List.ofFn (fun original : Fin Octahedron.owner.internalEdges.length => original))
  have first := congrArg (fun turn => Lifted.compose turn phase) (connector_occurrences ⟨2, by decide⟩)
  have last := congrArg Lifted.inverse (connector_occurrences ⟨0, by decide⟩)
  have phases := congrArg (Lifted.compose
    (Lifted.sum Reference.common.positive (fun slot => (Occurrences.scan slot 2).traversal.turn)
      Octahedron.surface.incidence.faceOccurrences)) PhysicalSides.phase_fold
  exact first.trans (phases.symm.trans (PhysicalSides.connector_fold.trans last.symm))

/-- The actual filled corner word differs from the original raw corner word by the retained internal phase word.

All original corner fillings supply the local balance. Their exact
initial and previous connector controllers meet the independently proved
strip inventory, which retains the original twelve phase comparisons.
No corner total, phase cancellation or projected identity is an input.
-/
private theorem physical_phase_fold :
    Lifted.sum Reference.common.positive
      (fun corner : Corner Octahedron.owner => (physicalComparison corner).traversal.turn)
      Reference.enumeration.faces =
    Lifted.compose
      (Lifted.sum Reference.common.positive
        (fun corner : Corner Octahedron.owner =>
          (rawComparison (entry corner.face).2 corner.position).traversal.turn)
        Reference.enumeration.faces)
      (Lifted.sum Reference.common.positive
        (fun original => (InternalPhases.comparison original).traversal.turn)
        (List.ofFn (fun original : Fin Octahedron.owner.internalEdges.length => original))) := by
  have first := Lifted.sum_congr Reference.common.positive Reference.enumeration.faces
    (fun corner => (Fillings.initialComparison corner).traversal.turn)
    (fun corner : Corner Octahedron.owner =>
      (comparison (Occurrences.comparisonsAt corner) (.boundary ⟨2, by decide⟩)).traversal.turn)
    (fun corner _ => PhysicalSides.turn_retained _ _ rfl (heq_of_eq (Fillings.initial_original corner)))
  have last := Lifted.sum_congr Reference.common.positive Reference.enumeration.faces
    (fun corner => (Fillings.previousComparison corner).traversal.turn)
    (fun corner : Corner Octahedron.owner =>
      (comparison (Occurrences.comparisonsAt corner.previous) (.boundary ⟨0, by decide⟩)).traversal.turn)
    (fun corner _ => PhysicalSides.turn_retained _ _ rfl (heq_of_eq (Fillings.previous_original corner)))
  have actual := Fillings.corner_inventory
  rewrite [first, last] at actual
  exact Lifted.connector_balance _ _ _ _ _ actual corner_phase_inventory

/-- The actual physical-minus-raw corner word retains the full signed lift of the original internal phase fold. -/
private theorem physical_phase_residual :
    Lifted.compose
      (Lifted.sum Reference.common.positive
        (fun corner : Corner Octahedron.owner => (physicalComparison corner).traversal.turn)
        Reference.enumeration.faces)
      (Lifted.sum Reference.common.positive
        (fun corner : Corner Octahedron.owner =>
          (rawComparison (entry corner.face).2 corner.position).traversal.turn)
        Reference.enumeration.faces).inverse =
      Lifted.sum Reference.common.positive
        (fun original => (InternalPhases.comparison original).traversal.turn)
        (List.ofFn (fun original : Fin Octahedron.owner.internalEdges.length => original)) := by
  let raw := Lifted.sum Reference.common.positive
    (fun corner : Corner Octahedron.owner =>
      (rawComparison (entry corner.face).2 corner.position).traversal.turn) Reference.enumeration.faces
  let phase := Lifted.sum Reference.common.positive
    (fun original => (InternalPhases.comparison original).traversal.turn)
    (List.ofFn (fun original : Fin Octahedron.owner.internalEdges.length => original))
  have actual := physical_phase_fold
  change _ = Lifted.compose raw phase at actual
  change Lifted.compose _ raw.inverse = phase
  rewrite [actual, Lifted.compose_comm raw phase, Lifted.compose_assoc,
    Lifted.compose_inverse, Lifted.compose_zero]
  rfl

/-- The actual physical corner and cached raw descending word retain the same geometric internal phase residual. -/
private theorem physical_backward_residual :
    Lifted.compose
      (Lifted.sum Reference.common.positive
        (fun corner : Corner Octahedron.owner => (physicalComparison corner).traversal.turn)
        Reference.enumeration.faces)
      (Lifted.sum Reference.common.positive
        (fun corner : Corner Octahedron.owner => (backward corner).turn) Reference.enumeration.faces) =
      Lifted.sum Reference.common.positive
        (fun original => (InternalPhases.comparison original).traversal.turn)
        (List.ofFn (fun original : Fin Octahedron.owner.internalEdges.length => original)) := by
  rewrite [backward_fold]
  exact physical_phase_residual

/-- The same filled physical-minus-raw corner word is the actual original physical-side occurrence fold. -/
private theorem physical_side_residual :
    Lifted.compose
      (Lifted.sum Reference.common.positive
        (fun corner : Corner Octahedron.owner => (physicalComparison corner).traversal.turn)
        Reference.enumeration.faces)
      (Lifted.sum Reference.common.positive
        (fun corner : Corner Octahedron.owner =>
          (rawComparison (entry corner.face).2 corner.position).traversal.turn)
        Reference.enumeration.faces).inverse =
      Lifted.sum Reference.common.positive (fun slot => (Occurrences.scan slot 3).traversal.turn)
        Octahedron.surface.incidence.faceOccurrences :=
  physical_phase_residual.trans PhysicalSides.phase_fold.symm

/-- The retained filled corner residual reads two full turns from the original independently scanned phase word. -/
private theorem physical_residual_turns :
    Lifted.compose
      (Lifted.sum Reference.common.positive
        (fun corner : Corner Octahedron.owner => (physicalComparison corner).traversal.turn)
        Reference.enumeration.faces)
      (Lifted.sum Reference.common.positive
        (fun corner : Corner Octahedron.owner =>
          (rawComparison (entry corner.face).2 corner.position).traversal.turn)
        Reference.enumeration.faces).inverse = Lifted.integerTurns Reference.common.positive 2 :=
  physical_phase_residual.trans InternalPhases.ordered_turn

/-- The independently computed original Euler count reads the same geometrically derived filled corner residual. -/
private theorem physical_residual_euler :
    Lifted.compose
      (Lifted.sum Reference.common.positive
        (fun corner : Corner Octahedron.owner => (physicalComparison corner).traversal.turn)
        Reference.enumeration.faces)
      (Lifted.sum Reference.common.positive
        (fun corner : Corner Octahedron.owner =>
          (rawComparison (entry corner.face).2 corner.position).traversal.turn)
        Reference.enumeration.faces).inverse =
      Lifted.integerTurns Reference.common.positive Octahedron.owner.eulerCharacteristic :=
  physical_phase_residual.trans InternalPhases.ordered_euler

open Purelib.Geometry.Surfaces.Triangulation.Turning (Expression)
open Purelib.Examples.Geometry.Sphere.Reference.Curved.Corners.Scans

/-- The original empty outer boundary retains a zero physical-side fold. -/
private theorem physical_outer_zero :
    Lifted.sum Reference.common.positive (fun slot => (Occurrences.scan slot 3).traversal.turn)
      (Slot.boundaryOccurrences Octahedron.owner) = Lifted.zero Reference.common.positive := by
  rewrite [PhysicalSides.boundary_empty]
  rfl

/-- The total defect expression retains its vertex units and the same raw reference sector word. -/
private theorem raw_expression :
    (Expression.totalContribution (realization := Reference.realization.bank)
        (orders := Octahedron.orders)).evaluate Reference.common =
      Lifted.compose
        (Lifted.multiple (Lifted.halfTurn Reference.common.positive)
          (2 * (Octahedron.surface.interiorVertices.length : Int) +
            (Octahedron.surface.boundaryVertices.length : Int)))
        (Lifted.sum Reference.common.positive
          (fun corner : Corner Octahedron.owner =>
            (rawComparison (entry corner.face).2 corner.position).traversal.turn)
          Reference.enumeration.faces).inverse := by
  have actual := Reference.common.vertex_sum Reference.enumeration
  rewrite [← raw_fold] at actual
  exact actual

/-- True corner fillings identify the original native endpoint-phase word with the actual internal-edge phase word.

Both independently retained phase banks act on the same original raw
corner word and give the same actual physical corner scans. Cancellation
uses that geometric correspondence; their integer normalizations are
not compared or used to identify the words.
-/
private theorem native_internal_phase :
    Lifted.sum Reference.common.positive (fun corner : Corner Octahedron.owner =>
      Lifted.positiveTurn Reference.common.positive
        (Direction.ofPair
          ⟨(Curved.Corners.phaseFactor corner.position).re, (Curved.Corners.phaseFactor corner.position).im⟩
          (Native.correction_nonzero corner.position))) Reference.enumeration.faces =
      Lifted.sum Reference.common.positive
        (fun original => (InternalPhases.comparison original).traversal.turn)
        (List.ofFn (fun original : Fin Octahedron.owner.internalEdges.length => original)) :=
  Lifted.compose_left_cancel _ _ _ (physical_raw_fold.symm.trans physical_phase_fold)

/-- The physical corner defect retains the total expression with the inverse internal phase residual. -/
private theorem physical_expression_defect :
    Lifted.compose
      (Lifted.multiple (Lifted.halfTurn Reference.common.positive)
        (2 * (Octahedron.surface.interiorVertices.length : Int) +
          (Octahedron.surface.boundaryVertices.length : Int)))
      (Lifted.sum Reference.common.positive
        (fun corner : Corner Octahedron.owner => (physicalComparison corner).traversal.turn)
        Reference.enumeration.faces).inverse =
      Lifted.compose
        ((Expression.totalContribution (realization := Reference.realization.bank)
        (orders := Octahedron.orders)).evaluate Reference.common)
        (Lifted.sum Reference.common.positive
          (fun original => (InternalPhases.comparison original).traversal.turn)
          (List.ofFn (fun original : Fin Octahedron.owner.internalEdges.length => original))).inverse := by
  rewrite [physical_phase_fold, Lifted.inverse_compose_eq, ← Lifted.compose_assoc, ← raw_expression]
  rfl

/-- The outer boundary and physical corner defect retain the reference expression and phase. -/
private theorem physical_reference_expression :
    Lifted.compose
      (Lifted.sum Reference.common.positive (fun slot => (Occurrences.scan slot 3).traversal.turn)
        (Slot.boundaryOccurrences Octahedron.owner))
      (Lifted.compose
        (Lifted.multiple (Lifted.halfTurn Reference.common.positive)
          (2 * (Octahedron.surface.interiorVertices.length : Int) +
            (Octahedron.surface.boundaryVertices.length : Int)))
        (Lifted.sum Reference.common.positive
          (fun corner : Corner Octahedron.owner => (physicalComparison corner).traversal.turn)
          Reference.enumeration.faces).inverse) =
      Lifted.compose
        ((Expression.totalContribution (realization := Reference.realization.bank)
        (orders := Octahedron.orders)).evaluate Reference.common)
        (Lifted.sum Reference.common.positive
          (fun original => (InternalPhases.comparison original).traversal.turn)
          (List.ofFn (fun original : Fin Octahedron.owner.internalEdges.length => original))).inverse := by
  rewrite [physical_outer_zero, Lifted.zero_compose]
  exact physical_expression_defect

/-- The genuine retained phase restores the actual physical boundary and corner defect to the original expression.

This is the supported sphere instance of the varying-frame physical
reference balance. The phase remains the same independently scanned
internal-cell word; the original vertex-unit convention and actual
physical corner word are kept before any Euler normalization.
-/
private theorem physical_total_expression :
    Lifted.compose
      (Lifted.sum Reference.common.positive
        (fun original => (InternalPhases.comparison original).traversal.turn)
        (List.ofFn (fun original : Fin Octahedron.owner.internalEdges.length => original)))
      (Lifted.compose
        (Lifted.sum Reference.common.positive (fun slot => (Occurrences.scan slot 3).traversal.turn)
          (Slot.boundaryOccurrences Octahedron.owner))
        (Lifted.compose
          (Lifted.multiple (Lifted.halfTurn Reference.common.positive)
            (2 * (Octahedron.surface.interiorVertices.length : Int) +
              (Octahedron.surface.boundaryVertices.length : Int)))
          (Lifted.sum Reference.common.positive
            (fun corner : Corner Octahedron.owner => (physicalComparison corner).traversal.turn)
            Reference.enumeration.faces).inverse)) =
      (Expression.totalContribution (realization := Reference.realization.bank)
        (orders := Octahedron.orders)).evaluate Reference.common := by
  let phase := Lifted.sum Reference.common.positive
    (fun original => (InternalPhases.comparison original).traversal.turn)
    (List.ofFn (fun original : Fin Octahedron.owner.internalEdges.length => original))
  let expression := (Expression.totalContribution (realization := Reference.realization.bank)
        (orders := Octahedron.orders)).evaluate Reference.common
  rewrite [physical_reference_expression]
  change Lifted.compose phase (Lifted.compose expression phase.inverse) = expression
  rewrite [← Lifted.compose_assoc, Lifted.compose_comm phase expression, Lifted.compose_assoc,
    Lifted.compose_inverse, Lifted.compose_zero]
  rfl

/-- The retained original reference path reads that same total expression without constructing another path or scan. -/
private theorem reference_path_expression :
    Reference.actual.path.original.turn =
      (Expression.totalContribution (realization := Reference.realization.bank)
        (orders := Octahedron.orders)).evaluate Reference.common :=
  Reference.actual.path.turn_eq.trans
    (congrArg (fun expression : Expression Reference.realization.bank => expression.evaluate Reference.common)
      Reference.actual.2.property.1)

/-- The geometric physical boundary, corners and phase retain the full lift of the same independent reference path. -/
private theorem physical_reference_path :
    Lifted.compose
      (Lifted.sum Reference.common.positive
        (fun original => (InternalPhases.comparison original).traversal.turn)
        (List.ofFn (fun original : Fin Octahedron.owner.internalEdges.length => original)))
      (Lifted.compose
        (Lifted.sum Reference.common.positive (fun slot => (Occurrences.scan slot 3).traversal.turn)
          (Slot.boundaryOccurrences Octahedron.owner))
        (Lifted.compose
          (Lifted.multiple (Lifted.halfTurn Reference.common.positive)
            (2 * (Octahedron.surface.interiorVertices.length : Int) +
              (Octahedron.surface.boundaryVertices.length : Int)))
          (Lifted.sum Reference.common.positive
            (fun corner : Corner Octahedron.owner => (physicalComparison corner).traversal.turn)
            Reference.enumeration.faces).inverse)) = Reference.actual.path.original.turn :=
  physical_total_expression.trans reference_path_expression.symm

/-- The same physical boundary-corner expression has the independent geometric Euler reading. -/
private theorem physical_expression_euler :
    Lifted.compose
      (Lifted.sum Reference.common.positive
        (fun original => (InternalPhases.comparison original).traversal.turn)
        (List.ofFn (fun original : Fin Octahedron.owner.internalEdges.length => original)))
      (Lifted.compose
        (Lifted.sum Reference.common.positive (fun slot => (Occurrences.scan slot 3).traversal.turn)
          (Slot.boundaryOccurrences Octahedron.owner))
        (Lifted.compose
          (Lifted.multiple (Lifted.halfTurn Reference.common.positive)
            (2 * (Octahedron.surface.interiorVertices.length : Int) +
              (Octahedron.surface.boundaryVertices.length : Int)))
          (Lifted.sum Reference.common.positive
            (fun corner : Corner Octahedron.owner => (physicalComparison corner).traversal.turn)
            Reference.enumeration.faces).inverse)) =
      Lifted.multiple (Lifted.fullTurn Reference.common.positive) Octahedron.owner.eulerCharacteristic :=
  physical_total_expression.trans (Reference.common.gaussBonnet Reference.enumeration)

namespace UnitSources

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Data.Rat
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Topology.Surface.Triangulation
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Plane.Turn.Path
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Polynomial.Ascending.Rational
open Purelib.Algebra.Quadratic (Pair)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.Integration
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Rat.Fraction.Order
open Purelib.Polynomial.Clearance.Pair.Basic (Certificate)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)

/-- Read the same saved physical endpoint pair, including the original shared raw pole pair. -/
@[expose] public def endpoints (corner : Corner Octahedron.owner) : Point Rational × Point Rational :=
  if corner.position.val = 0 then rawRay (entry corner.face).2 corner.position
  else physicalRay (entry corner.face).2 (Quadrant.reflected (Cells.quadrant corner.face))
    (innerIndex corner.position)

/-- The cached endpoint getter is the actual same pair of original physical matrix actions. -/
private theorem endpoints_original (corner : Corner Octahedron.owner) : endpoints corner = physical corner := by
  dsimp only [endpoints]
  split
  · rename_i pole
    exact (raw_ray_original corner).trans (physical_zero corner pole).symm
  · rename_i nonzero
    exact physical_ray_selected corner nonzero

/-- Original edge equality transports the entire supplied comparison tuple. -/
private theorem physical_cast_tuple {first last : PolynomialEdge} (same : first = last)
    (actual : Comparison last (1 : Rational)) :
    (⟨first, Eq.mpr (congrArg (fun edge => Comparison edge (1 : Rational)) same) actual⟩ :
      (edge : PolynomialEdge) × Comparison edge (1 : Rational)) = ⟨last, actual⟩ := by
  cases same
  rfl

/-- The physical tuple follows its original pole or nonpole branch without changing either cached operand. -/
private theorem physical_data (corner : Corner Octahedron.owner) :
    (⟨physicalEdge corner, physicalComparison corner⟩ : (edge : PolynomialEdge) × Comparison edge (1 : Rational)) =
      if corner.position.val = 0 then
        ⟨rawEdge (entry corner.face).2 corner.position, rawComparison (entry corner.face).2 corner.position⟩
      else ⟨innerPhysicalEdge (entry corner.face).2 (Quadrant.reflected (Cells.quadrant corner.face))
        (innerIndex corner.position),
        innerPhysicalComparison (entry corner.face).2 (Quadrant.reflected (Cells.quadrant corner.face))
          (innerIndex corner.position)⟩ := by
  dsimp only [physicalEdge, physicalComparison]
  by_cases pole : corner.position.val = 0
  · simp only [dite_eq_left pole, ite_eq_left pole, id_eq, -eq_self, -iff_self]
    exact physical_cast_tuple (ite_eq_left pole) _
  · simp only [dite_eq_right pole, ite_eq_right pole, id_eq, -eq_self, -iff_self]
    exact physical_cast_tuple (ite_eq_right pole) _

/-- The original twelve-family selector retains the complete same physical edge and comparison. -/
private theorem family_retained (corner : Corner Octahedron.owner) :
    (⟨physicalEdge (Fillings.corners (Fillings.family corner)),
      physicalComparison (Fillings.corners (Fillings.family corner))⟩ :
        (edge : PolynomialEdge) × Comparison edge (1 : Rational)) =
      ⟨physicalEdge corner, physicalComparison corner⟩ := by
  by_cases pole : corner.position.val = 0
  · have position := Fillings.family_position corner
    have side := Fillings.family_side corner
    rewrite [physical_data, physical_data, position, side]
    repeat rewrite [ite_eq_left pole]
    rfl
  · by_cases primary : corner.face.val < 4
    · rewrite [Fillings.family_primary corner primary]
      rewrite [physical_data, physical_data]
      repeat rewrite [ite_eq_right pole]
      rewrite [native_side corner.face, ite_eq_left primary, native_side (sourceFace 0),
        ite_eq_left representative_primary]
      rfl
    · rewrite [Fillings.family_opposite corner primary pole]
      rfl

/-- Sharing the existing physical family preserves its actual saved endpoint pair. -/
private theorem family_endpoints (corner : Corner Octahedron.owner) :
    endpoints (Fillings.corners (Fillings.family corner)) = endpoints corner := by
  by_cases pole : corner.position.val = 0
  · dsimp only [endpoints]
    rewrite [Fillings.family_position, Fillings.family_side]
    repeat rewrite [ite_eq_left pole]
    rfl
  · by_cases primary : corner.face.val < 4
    · rewrite [Fillings.family_primary corner primary]
      dsimp only [endpoints]
      repeat rewrite [ite_eq_right pole]
      rewrite [native_side corner.face, ite_eq_left primary, native_side (sourceFace 0),
        ite_eq_left representative_primary]
      rfl
    · rewrite [Fillings.family_opposite corner primary pole]
      rfl

/-- Retain the twelve genuine canonical endpoint views of the same cached original physical rays. -/
public def canonicalEndpoints : VectorData (Canonical × Canonical) 12 := vectorOfFn fun index =>
  let pair := endpoints (Fillings.corners index)
  (⟨pair.1.x, pair.1.y⟩, ⟨pair.2.x, pair.2.y⟩)

/-- Each new canonical view reads its same original saved physical endpoint pair. -/
private theorem canonical_endpoints_original (index : Fin 12) : canonicalEndpoints index =
    ((⟨(endpoints (Fillings.corners index)).1.x, (endpoints (Fillings.corners index)).1.y⟩ : Canonical),
      (⟨(endpoints (Fillings.corners index)).2.x, (endpoints (Fillings.corners index)).2.y⟩ : Canonical)) :=
  vectorOfFn_apply _ _

/-- Cache each genuinely missing physical unit expression once from those same saved endpoint views. -/
public def expressions : VectorData RationalPolynomial 12 := vectorOfFn fun index =>
  Line.turningExpression (canonicalEndpoints index).1 (canonicalEndpoints index).2 1 0 1

/-- Each actual expression retains its exact original affine turning constructor. -/
private theorem expression_original_at (index : Fin 12) : expressions index =
    Line.turningExpression (canonicalEndpoints index).1 (canonicalEndpoints index).2 1 0 1 :=
  vectorOfFn_apply _ _

/-- Retain each original physical comparison's actual positive cover clearance once. -/
private def clearances : DependentVector (fun index : Fin 12 =>
    Certificate (physicalEdge (Fillings.corners index)).realPart (physicalEdge (Fillings.corners index)).imagPart
      (physicalComparison (Fillings.corners index)).interval) :=
  .ofFn fun index => (physicalComparison (Fillings.corners index)).retained_clearance

/-- Each saved clearance is the complete original physical-comparison cover readback. -/
private theorem clearance_original_at (index : Fin 12) : clearances.get index =
    (physicalComparison (Fillings.corners index)).retained_clearance := by
  dsimp only [clearances]
  exact DependentVector.ofFn_get _ _

/-- Cache the genuine endpoint norm sums used as the original denominator ceilings. -/
private def ceilings : VectorData Rational 12 := vectorOfFn fun index =>
  let first : Pair Rational 1 := ⟨(canonicalEndpoints index).1.re, (canonicalEndpoints index).1.im⟩
  let last : Pair Rational 1 := ⟨(canonicalEndpoints index).2.re, (canonicalEndpoints index).2.im⟩
  first.norm + last.norm

/-- Cache the actual constant determinant squares used by the rational numerator payment. -/
private def numeratorBounds : VectorData Rational 12 := vectorOfFn fun index =>
  ((canonicalEndpoints index).1.re * (canonicalEndpoints index).2.im -
    (canonicalEndpoints index).1.im * (canonicalEndpoints index).2.re) ^ 2

/-- The same original denominator reads precisely the retained whole physical edge's norm. -/
private theorem denominator_at (index : Fin 12) (time : Rational) :
    Evaluation.scalarEval time (expressions index).denominator =
      (Path.value (physicalEdge (Fillings.corners index)) 1 time).norm := by
  rewrite [expression_original_at, Line.turningExpression_denominator, Evaluation.scalarEval_add,
    Evaluation.scalarEval_scale, Evaluation.scalarEval_pow, Evaluation.scalarEval_pow,
    Evaluation.scalarEval_linear, Evaluation.scalarEval_linear, canonical_endpoints_original,
    endpoints_original, physical_value_edge]
  dsimp only [Pair.norm]
  ring1

/-- Genuine original whole-edge clearance and endpoint norm bounds certify the actual unit source expression. -/
private theorem bounds (index : Fin 12) :
    RefinementProgram.RationalBounds (expressions index) (clearances.get index).bound (ceilings index)
      (numeratorBounds index) := by
  refine ⟨(clearances.get index).positive, ?_, ?_⟩
  · rewrite [numeratorBounds, vectorOfFn_apply]
    exact Arithmetic.sq_nonneg_direct _
  · intro time lower upper
    have contained : (physicalComparison (Fillings.corners index)).interval.Contains time := by
      change (physicalComparison _).interval.lower ≤ time ∧ time ≤ (physicalComparison _).interval.upper
      rewrite [(physicalComparison _).start_eq, (physicalComparison _).stop_eq,
        (physical_unit _).1, (physical_unit _).2]
      exact ⟨lower, upper⟩
    have floor := (clearances.get index).lower time contained
    rewrite [denominator_at]
    have norm (value : Pair Rational 1) : value.norm = value.re ^ 2 + value.im ^ 2 := by
      dsimp only [Pair.norm]
      ring1
    refine ⟨floor.trans_eq (norm (Path.value (physicalEdge (Fillings.corners index)) 1 time)).symm, ?_, ?_⟩
    · have actual := Pair.norm_affine_le_endpoints (by decide : (0 : Rational) ≤ 1)
        (⟨(canonicalEndpoints index).1.re, (canonicalEndpoints index).1.im⟩ : Pair Rational 1)
        (⟨(canonicalEndpoints index).2.re, (canonicalEndpoints index).2.im⟩ : Pair Rational 1) time lower upper
      have point : Path.value (physicalEdge (Fillings.corners index)) 1 time =
          Pair.scale (1 - time) (⟨(canonicalEndpoints index).1.re, (canonicalEndpoints index).1.im⟩ : Pair Rational 1) +
            Pair.scale time (⟨(canonicalEndpoints index).2.re, (canonicalEndpoints index).2.im⟩ : Pair Rational 1) := by
        rewrite [canonical_endpoints_original, endpoints_original, physical_value_edge]
        apply Pair.ext <;> dsimp only [Pair.scale, Pair.add_re, Pair.add_im] <;> ring1
      rewrite [point, ceilings, vectorOfFn_apply]
      exact actual
    · rewrite [expression_original_at, Line.turningExpression_numerator, Evaluation.scalarEval_constant,
        numeratorBounds, vectorOfFn_apply]
      have same (value : Rational) : ((1 - 0) * value) ^ 2 = value ^ 2 := by ring1
      rewrite [same]
      exact Basic.le_refl _

/-- Construct only the twelve missing actual physical unit programmes through the original rational factory. -/
public def programs : VectorData RefinementProgram 12 := vectorOfFn fun index =>
  RefinementProgram.ofRational (expressions index) (clearances.get index).bound (ceilings index)
    (numeratorBounds index) (bounds index)

/-- Every selected programme is the complete original rational construction at its same saved finite tables. -/
private theorem program_original_at (index : Fin 12) : programs index =
    RefinementProgram.ofRational (expressions index) (clearances.get index).bound (ceilings index)
      (numeratorBounds index) (bounds index) := vectorOfFn_apply _ _

/-- Every original physical unit programme admits its actual affine rational coefficient on the whole unit interval. -/
private theorem admitted_at (index : Fin 12) :
    (programs index).Admits (fun time => (expressions index).eval ⟨time, 0⟩) := by
  rewrite [program_original_at]
  exact RefinementProgram.ofRational_admits _ _ _ _ _

/-- Complete each genuinely missing original physical unit head, geometric stream and paid controller once. -/
public def observations : DependentVector (fun index : Fin 12 => RefinementProgram.Observation (programs index)) :=
  .ofFn fun index => RefinementProgram.Observation.prepare (programs index)

/-- Every saved physical source observation retains the complete original preparation value. -/
private theorem observation_original_at (index : Fin 12) : observations.get index =
    RefinementProgram.Observation.prepare (programs index) := by
  dsimp only [observations]
  exact DependentVector.ofFn_get _ _

/-- Complete original physical tuple identity preserves its actual cover clearance. -/
private theorem clearance_congr
    {first last : (edge : PolynomialEdge) × Comparison edge (1 : Rational)} (same : first = last) :
    HEq first.2.retained_clearance last.2.retained_clearance := by
  cases same
  rfl

/-- Every original occurrence retains the complete same physical comparison clearance through the shared family. -/
private theorem clearance_original (corner : Corner Octahedron.owner) :
    HEq (clearances.get (Fillings.family corner)) (physicalComparison corner).retained_clearance :=
  (heq_of_eq (clearance_original_at _)).trans (clearance_congr (family_retained corner))

/-- Read the same completed physical unit expression through the original occurrence's existing family. -/
@[expose] public def expression (corner : Corner Octahedron.owner) : RationalPolynomial :=
  expressions (Fillings.family corner)

/-- Each occurrence's unit expression uses its actual original physical matrix-action endpoints. -/
public theorem expression_original (corner : Corner Octahedron.owner) : expression corner =
    Line.turningExpression ⟨(physical corner).1.x, (physical corner).1.y⟩
      ⟨(physical corner).2.x, (physical corner).2.y⟩ 1 0 1 := by
  dsimp only [expression]
  rewrite [expression_original_at, canonical_endpoints_original, family_endpoints, endpoints_original]
  rfl

/-- Read the same already computed unit source programme without constructing another reciprocal schedule or model. -/
@[expose] public def program (corner : Corner Octahedron.owner) : RefinementProgram := programs (Fillings.family corner)

/-- The actual unit programme genuinely admits this same original physical affine expression. -/
public theorem admitted (corner : Corner Octahedron.owner) :
    (program corner).Admits (fun time => (expression corner).eval ⟨time, 0⟩) := admitted_at _

/-- Read the already completed original unit head, geometric stream and paid comparison tuple. -/
@[expose] public def observation (corner : Corner Octahedron.owner) : RefinementProgram.Observation (program corner) :=
  observations.get (Fillings.family corner)

/-- The complete selected unit observation keeps its exact original preparation factory value. -/
private theorem observation_original (corner : Corner Octahedron.owner) : observation corner =
    RefinementProgram.Observation.prepare (program corner) := observation_original_at _

/-- Read the same stored productive head of the original physical unit source. -/
public def head (corner : Corner Octahedron.owner) : CoherentNamed := (observation corner).output

/-- The stored unit head has its exact original programme provenance. -/
private theorem head_original (corner : Corner Octahedron.owner) : head corner = (program corner).output :=
  (observation corner).output_original

/-- Read the same stored geometric stream rather than reconstructing a programme observation. -/
private def geometric (corner : Corner Octahedron.owner) : GeometricApproximation := (observation corner).geometric

/-- The stored geometric stream retains its actual original programme's sample sequence. -/
private theorem geometric_original (corner : Corner Octahedron.owner) :
    geometric corner = (program corner).geometric := (observation corner).geometric_original

/-- Read the same paid operational controller between the original physical unit head and its geometric samples. -/
private def compared (corner : Corner Octahedron.owner) :
    NamedEquivalent (head corner).name (geometric corner).toApproximation.toNamed := (observation corner).comparison

/-- The complete unit controller retains the exact original saved-observation comparison factory equation. -/
private theorem compared_original (corner : Corner Octahedron.owner) : compared corner =
    Program.Comparison.output_equivalent_geometric_ofObservations (program corner)
      (head corner) (geometric corner) (head_original corner) (geometric_original corner) :=
  (observation corner).comparison_original

/-- Read the actual cached positive denominator floor supplied by the same original physical comparison. -/
private def floor (corner : Corner Octahedron.owner) : Rational := (clearances.get (Fillings.family corner)).bound

/-- Every physical unit source retains its true original positive denominator floor. -/
private theorem floor_positive (corner : Corner Octahedron.owner) : 0 < floor corner :=
  (clearances.get (Fillings.family corner)).positive

/-- The actual rational constructor computes its finite source payment from the same determinant and clearance. -/
private theorem error_scale (corner : Corner Octahedron.owner) :
    (program corner).errorScale =
      4 * (numeratorBounds (Fillings.family corner) * (floor corner)⁻¹ ^ 2) := by
  dsimp only [program]
  rewrite [program_original_at]
  exact RefinementProgram.ofRational_errorScale _ _ _ _ _

/-- The same true unit expression denominator is the norm of the retained physical path at every actual parameter. -/
public theorem denominator (corner : Corner Octahedron.owner) (time : Rational) :
    Evaluation.scalarEval time (expression corner).denominator = (Path.value (physicalEdge corner) 1 time).norm := by
  dsimp only [expression]
  have actual := denominator_at (Fillings.family corner) time
  have paths := congrArg (fun value : (edge : PolynomialEdge) × Comparison edge (1 : Rational) => value.1)
    (family_retained corner)
  exact actual.trans (congrArg (fun edge => (Path.value edge 1 time).norm) paths)

/-- Genuine original denominator clearance gives the actual affine path's turning coefficient.

The tangent is the exact endpoint displacement of that original affine
path. The original rational numerator and denominator tables derive the
coefficient; no angle, source output or reparameterized head is assigned.
-/
private theorem coefficient (corner : Corner Octahedron.owner) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    (expression corner).eval ⟨time, 0⟩ =
      (⟨Differential.eta (Path.value (physicalEdge corner) 1 time)
        ⟨(physical corner).2.x - (physical corner).1.x,
          (physical corner).2.y - (physical corner).1.y⟩, 0⟩ : Canonical) := by
  have positive := (floor_positive corner).trans_le ((bounds (Fillings.family corner)).2.2 time lower upper).1
  have domain : Evaluation.scalarEval time (expression corner).denominator ≠ 0 := positive.ne'
  have numerator : Evaluation.scalarEval time (expression corner).numerator =
      (Path.value (physicalEdge corner) 1 time).re * ((physical corner).2.y - (physical corner).1.y) -
        (Path.value (physicalEdge corner) 1 time).im * ((physical corner).2.x - (physical corner).1.x) := by
    rewrite [expression_original, Line.turningExpression_numerator, Evaluation.scalarEval_constant, physical_value_edge]
    ring1
  rewrite [(expression corner).eval_scalar time domain, denominator, numerator]
  rfl

/-- The same admitted physical unit programme admits its actual original affine turning differential. -/
private theorem physical_admitted (corner : Corner Octahedron.owner) :
    (program corner).Admits (fun time =>
      (⟨Differential.eta (Path.value (physicalEdge corner) 1 time)
        ⟨(physical corner).2.x - (physical corner).1.x,
          (physical corner).2.y - (physical corner).1.y⟩, 0⟩ : Canonical)) :=
  (admitted corner).congr (fun time lower upper => coefficient corner time lower upper)

end UnitSources

open Purelib.Data
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn_apply)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Projective.Homography
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Integration.Program
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Reference.Curved.Corners.Scans
open QuotientTrace.Sources.Radial.Realized.Canonical

/-- The original canonical quarter programme indexes its exact retained observation tuple. -/
@[expose] public def CanonicalObservation (quarter : Quadrant) : Type 1 :=
  (canonical.programs quarter).Observation

/-- Adopt the saved canonical head and geometric stream, completing only their missing controller.

Each original cache is read once from its retained four-quarter bank.
The programme remains the original canonical source entry; the only new
comparison factor is stored in the original Observation container.
-/
public def canonicalObservation (quarter : Quadrant) : CanonicalObservation quarter :=
  let head := canonicalHeads quarter
  let view := Radial.Readings.canonicalGeometries quarter
  let compared := Comparison.output_equivalent_geometric_ofObservations
    (canonical.programs quarter) head view (vectorOfFn_apply _ _) (vectorOfFn_apply _ _)
  RefinementProgram.Observation.ofCaches (canonical.programs quarter) head view
    (vectorOfFn_apply _ _) (vectorOfFn_apply _ _) compared rfl

/-- Complete the four missing canonical controllers once, shared by every original corner occurrence. -/
@[expose] public def canonicalObservations : DependentVector CanonicalObservation :=
  .ofFn canonicalObservation

/-- Each observed quarter is the complete original supplied-cache adoption value. -/
private theorem canonicalObservations_original (quarter : Quadrant) :
    canonicalObservations.get quarter = canonicalObservation quarter :=
  DependentVector.ofFn_get _ quarter

/-- Canonical adoption retains the exact original saved quarter head. -/
public theorem canonicalObservations_output (quarter : Quadrant) :
    (canonicalObservations.get quarter).output = canonicalHeads quarter := by
  rewrite [canonicalObservations_original]
  dsimp only [canonicalObservation]
  exact RefinementProgram.Observation.ofCaches_output _ _ _ _ _ _ _

/-- Canonical adoption retains the exact original saved quarter geometric stream. -/
public theorem canonicalObservations_geometric (quarter : Quadrant) :
    (canonicalObservations.get quarter).geometric = Radial.Readings.canonicalGeometries quarter := by
  rewrite [canonicalObservations_original]
  dsimp only [canonicalObservation]
  exact RefinementProgram.Observation.ofCaches_geometric _ _ _ _ _ _ _

/-- The stored quarter controller has the exact supplied-head and supplied-stream factory provenance. -/
private theorem canonicalObservations_comparison (quarter : Quadrant) :
    HEq (canonicalObservations.get quarter).comparison
      (Comparison.output_equivalent_geometric_ofObservations (canonical.programs quarter)
        (canonicalHeads quarter) (Radial.Readings.canonicalGeometries quarter)
        (vectorOfFn_apply _ _) (vectorOfFn_apply _ _)) := by
  rewrite [canonicalObservations_original]
  dsimp only [canonicalObservation]
  exact RefinementProgram.Observation.ofCaches_comparison _ _ _ _ _ _ _

/-- Every original corner selects the same observed quarter through its genuine canonical sector. -/
private def canonicalObservationAt (corner : Corner Octahedron.owner) :
    (Radial.canonicalProgram (Cells.quadrant corner.face) corner.position).Observation :=
  canonicalObservations.get (Radial.sector (Cells.quadrant corner.face) corner.position)

/-- Occurrence adoption preserves the complete saved quarter observation pointer and certificates. -/
private theorem canonicalObservationAt_original (corner : Corner Octahedron.owner) :
    HEq (canonicalObservationAt corner)
      (canonicalObservations.get (Radial.sector (Cells.quadrant corner.face) corner.position)) := HEq.rfl

/-- Every selected observation reads the same original canonical head at its true sector. -/
private theorem canonicalObservationAt_output (corner : Corner Octahedron.owner) :
    (canonicalObservationAt corner).output =
      canonicalHeads (Radial.sector (Cells.quadrant corner.face) corner.position) :=
  canonicalObservations_output _

/-- Every selected observation reads the same original canonical geometric stream at its true sector. -/
private theorem canonicalObservationAt_geometric (corner : Corner Octahedron.owner) :
    (canonicalObservationAt corner).geometric =
      Radial.Readings.canonicalGeometries (Radial.sector (Cells.quadrant corner.face) corner.position) :=
  canonicalObservations_geometric _

/-- The genuine physical unit head and original canonical head remain the two comparison owners. -/
private def UnitMeaning (corner : Corner Octahedron.owner) : Type :=
  NamedEquivalent (UnitSources.head corner).name
    (canonicalHeads (Radial.sector (Cells.quadrant corner.face) corner.position)).name

/-- Actual endpoint weights derive a comparison between the physical unit source and its retained canonical pullback.

The original positive homography supplies its true whole-cell range,
derivative, displacement and remainder bounds. Both admitted programmes
and their saved observations stay distinct. Only the missing paid
comparison is constructed; no source or output identity is a premise.
-/
private def physical_unit_meaning (corner : Corner Octahedron.owner) : UnitMeaning corner := by
  let weights := (Radial.weights (Cells.quadrant corner.face)) corner.position
  let initial := weights.1 / initialWeight corner
  let terminal := weights.2 / terminalWeight corner
  let matrix := Parameter.endpointWeights initial terminal
  let floor := min initial terminal
  let tangentBound := matrix.determinant ^ 2 / floor ^ 4
  let remainderBound := (matrix.determinant * matrix.c) ^ 2 / floor ^ 6
  have oldPositive := Radial.weights_positive (Cells.quadrant corner.face) corner.position
  have initialPositive : 0 < initial := Field.div_pos_direct oldPositive.1 (initialWeight_positive corner)
  have terminalPositive : 0 < terminal := Field.div_pos_direct oldPositive.2 (terminalWeight_positive corner)
  have floorPositive : 0 < floor := Basic.lt_min initialPositive terminalPositive
  have floorAt (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
      floor ≤ Parameter.denominator matrix time := Parameter.endpointWeights_floor _ _ _ ⟨lower, upper⟩
  have endpoints := map_orientation corner
  have range (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
      0 ≤ Parameter.value matrix time ∧ Parameter.value matrix time ≤ 1 :=
    (source_map corner time ⟨lower, upper⟩).2
  have tangentNonnegative : 0 ≤ tangentBound := Field.div_nonneg_direct
    (Arithmetic.sq_nonneg_direct matrix.determinant) (Arithmetic.pow_nonneg_direct floorPositive.le 4)
  have remainderNonnegative : 0 ≤ remainderBound := Field.div_nonneg_direct
    (Arithmetic.sq_nonneg_direct (matrix.determinant * matrix.c))
      (Arithmetic.pow_nonneg_direct floorPositive.le 6)
  have tangentAt (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
      Parameter.derivative matrix time ^ 2 ≤ tangentBound :=
    Parameter.derivative_square_le matrix time floor floorPositive (floorAt time lower upper)
  have displacement (first last : Rational) (firstLower : 0 ≤ first) (firstUpper : first ≤ 1)
      (lastLower : 0 ≤ last) (lastUpper : last ≤ 1) :
      (Parameter.value matrix first - Parameter.value matrix last) ^ 2 ≤
        tangentBound * (first - last) ^ 2 :=
    Parameter.displacement_square_le matrix first last floor floorPositive
      (floorAt first firstLower firstUpper) (floorAt last lastLower lastUpper)
  have remainder (first last : Rational) (firstLower : 0 ≤ first) (firstUpper : first ≤ 1)
      (lastLower : 0 ≤ last) (lastUpper : last ≤ 1) :
      (Parameter.value matrix first - Parameter.value matrix last -
        Parameter.derivative matrix last * (first - last)) ^ 2 ≤
          remainderBound * (first - last) ^ 4 :=
    Parameter.remainder_square_le matrix first last floor floorPositive
      (floorAt first firstLower firstUpper) (floorAt last lastLower lastUpper)
  have pulled : (Radial.canonicalProgram (Cells.quadrant corner.face) corner.position).Admits
      (fun time => (UnitSources.expression corner).eval ⟨Parameter.value matrix time, 0⟩ *
        (⟨Parameter.derivative matrix time, 0⟩ : Canonical)) := by
    apply (source_admitted corner).congr
    intro time _lower _upper
    rewrite [UnitSources.expression_original]
    rfl
  let actual := (UnitSources.admitted corner).reparameterization_output_equivalent_ofObservations pulled
    (Parameter.value matrix) (Parameter.derivative matrix) endpoints.1 endpoints.2.1 range
    tangentBound tangentBound remainderBound tangentNonnegative remainderNonnegative tangentAt displacement remainder
    (fun _time _lower _upper => rfl) (UnitSources.observation corner) (canonicalObservationAt corner)
  exact Eq.ndrec (motive := fun head : CoherentNamed => NamedEquivalent (UnitSources.head corner).name head.name)
    actual (canonicalObservationAt_output corner)

/-- Retain each genuine physical-unit versus canonical-pullback controller once in original face-major order. -/
private def physical_unit_meanings :
    DependentVector (fun face : Fin 8 => DependentVector (fun position : Fin 3 => UnitMeaning ⟨face, position⟩)) :=
  .ofFn fun face => .ofFn fun position => physical_unit_meaning ⟨face, position⟩

/-- Every occurrence reads the exact completed controller rather than reconstructing its parameter comparison. -/
private theorem physical_unit_meanings_original (corner : Corner Octahedron.owner) :
    (physical_unit_meanings.get corner.face).get corner.position = physical_unit_meaning corner := by
  dsimp only [physical_unit_meanings]
  rewrite [DependentVector.ofFn_get, DependentVector.ofFn_get]
  rfl

/-- Every requested canonical comparison keeps the same starts, tolerance and complete cached result. -/
private theorem physical_unit_compare_original (corner : Corner Octahedron.owner)
    (leftStart rightStart : Nat) (target : Rational) (positive : 0 < target) :
    ((physical_unit_meanings.get corner.face).get corner.position).compare leftStart rightStart target positive =
      (physical_unit_meaning corner).compare leftStart rightStart target positive :=
  congrArg (fun value : UnitMeaning corner => value.compare leftStart rightStart target positive)
    (physical_unit_meanings_original corner)

/-- The physical unit head and original chronological cell fold remain distinct comparison operands. -/
private def CellMeaning (corner : Corner Octahedron.owner) : Type :=
  NamedEquivalent (UnitSources.head corner).name
    (((Radial.Readings.outputs.get (Cells.quadrant corner.face)) corner.position)).name

/-- The true parameter comparison composes with the same saved canonical-to-cell controller. -/
private def physical_cell_meaning (corner : Corner Octahedron.owner) : CellMeaning corner :=
  ((physical_unit_meanings.get corner.face).get corner.position).trans (physical_meaning corner)

/-- Cache each physical-to-chronological-cell comparison once without rebuilding either original source output. -/
private def physical_cell_meanings :
    DependentVector (fun face : Fin 8 => DependentVector (fun position : Fin 3 => CellMeaning ⟨face, position⟩)) :=
  .ofFn fun face => .ofFn fun position => physical_cell_meaning ⟨face, position⟩

/-- Each stored chronological comparison retains its exact two original completed factors. -/
private theorem physical_cell_meanings_original (corner : Corner Octahedron.owner) :
    (physical_cell_meanings.get corner.face).get corner.position =
      ((physical_unit_meanings.get corner.face).get corner.position).trans (physical_meaning corner) := by
  dsimp only [physical_cell_meanings]
  rewrite [DependentVector.ofFn_get, DependentVector.ofFn_get]
  rfl

/-- Every chronological-cell request keeps the actual cached factors and complete paid comparison. -/
private theorem physical_cell_compare_original (corner : Corner Octahedron.owner)
    (leftStart rightStart : Nat) (target : Rational) (positive : 0 < target) :
    ((physical_cell_meanings.get corner.face).get corner.position).compare leftStart rightStart target positive =
      (((physical_unit_meanings.get corner.face).get corner.position).trans
        (physical_meaning corner)).compare leftStart rightStart target positive :=
  congrArg (fun value : CellMeaning corner => value.compare leftStart rightStart target positive)
    (physical_cell_meanings_original corner)

namespace Cuts

open Purelib.Data.Rat
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point.Vector (scale)
open Purelib.Geometry.Rational.Plane.Turn.Path
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Polynomial.Ascending.Rational
open Purelib.Data.Gaussian
open Purelib.Algebra.Quadratic (Pair)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Reference.Curved.Corners.Scans.Radial.Readings.ReferenceHalves.Incidence
open Reference.Seams.Links.Rows.Weights

/-- The first nonradial corner reaches its actual outgoing native ray at this retained endpoint-weight cut. -/
private def initial (corner : Corner Octahedron.owner) : Rational :=
  (2 * initialWeight corner) / (1 + 2 * initialWeight corner)

/-- The last nonradial corner reaches its actual incoming native ray at this independent endpoint-weight cut. -/
private def terminal (corner : Corner Octahedron.owner) : Rational :=
  1 / (1 + terminalWeight corner)

/-- Genuine positive endpoint scales place both actual cuts strictly inside the original unit interval. -/
private theorem inside (corner : Corner Octahedron.owner) :
    (0 < initial corner ∧ initial corner < 1) ∧ (0 < terminal corner ∧ terminal corner < 1) := by
  have twice := Arithmetic.mul_pos_direct (by decide : (0 : Rational) < 2) (initialWeight_positive corner)
  have firstDen := Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide : (0 : Rational) < 1) twice.le
  have lastDen := Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide : (0 : Rational) < 1)
    (terminalWeight_positive corner).le
  refine ⟨⟨Field.div_pos_direct twice firstDen, (Field.div_lt_iff_pos firstDen).mpr ?_⟩,
    ⟨Field.div_pos_direct (by decide) lastDen, (Field.div_lt_iff_pos lastDen).mpr ?_⟩⟩
  · have shifted := Arithmetic.add_lt_add_right_direct (by decide : (0 : Rational) < 1)
      (2 * initialWeight corner)
    exact (show 2 * initialWeight corner = 0 + 2 * initialWeight corner by ring1).trans_lt
      (shifted.trans_eq (by ring1))
  · have shifted := Arithmetic.add_lt_add_left_direct (terminalWeight_positive corner) (1 : Rational)
    exact (show (1 : Rational) = 1 + 0 by ring1).trans_lt (shifted.trans_eq (by ring1))

/-- The actual initial cut retains the exact affine cancellation determined by its own positive scale. -/
private theorem initial_balance (corner : Corner Octahedron.owner) :
    2 * initialWeight corner * (1 - initial corner) = initial corner := by
  have nonzero := (Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide : (0 : Rational) < 1)
    (Arithmetic.mul_pos_direct (by decide : (0 : Rational) < 2) (initialWeight_positive corner)).le).ne'
  have original := Fraction.Field.div_mul_cancel_of_ne (2 * initialWeight corner)
    (1 + 2 * initialWeight corner) nonzero
  change initial corner * (1 + 2 * initialWeight corner) = 2 * initialWeight corner at original
  calc
    _ = 2 * initialWeight corner - initial corner * (1 + 2 * initialWeight corner) + initial corner := by ring1
    _ = initial corner := by rewrite [original]; ring1

/-- The actual terminal cut keeps the independently retained terminal scale cancellation. -/
private theorem terminal_balance (corner : Corner Octahedron.owner) :
    terminalWeight corner * terminal corner = 1 - terminal corner := by
  have nonzero := (Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide : (0 : Rational) < 1)
    (terminalWeight_positive corner).le).ne'
  have original := Fraction.Field.div_mul_cancel_of_ne (1 : Rational) (1 + terminalWeight corner) nonzero
  change terminal corner * (1 + terminalWeight corner) = 1 at original
  calc
    _ = terminal corner * (1 + terminalWeight corner) - terminal corner := by ring1
    _ = 1 - terminal corner := by rewrite [original]; rfl

/-- The first nonradial physical endpoints retain the genuine outgoing native ray and preceding phase ray. -/
private theorem initial_endpoints (corner : Corner Octahedron.owner) (position : corner.position.val = 1) :
    physical corner =
      (⟨2 * initialWeight corner * ((nativeRays corner).1.x - (nativeRays corner).2.x),
        2 * initialWeight corner * ((nativeRays corner).1.y - (nativeRays corner).2.y)⟩,
        (nativeRays corner).2) := by
  rewrite [physical_value, native_values, native_side]
  dsimp only [initialWeight]
  rewrite [ite_eq_left position]
  by_cases primary : corner.face.val < 4
  · simp only [ite_eq_left primary, ite_eq_right (show ¬corner.position.val = 0 from by omega0),
      ite_eq_left position, -eq_self, -iff_self]
    apply Prod.ext <;> apply Point.ext <;> decide
  · simp only [ite_eq_right primary, ite_eq_right (show ¬corner.position.val = 0 from by omega0),
      ite_eq_left position, ite_eq_left (show true = true from rfl), -eq_self, -iff_self]
    apply Prod.ext <;> apply Point.ext <;> dsimp only [scale] <;> ring1

/-- The last nonradial physical endpoints retain the genuine incoming native ray and its terminal phase ray. -/
private theorem terminal_endpoints (corner : Corner Octahedron.owner) (position : corner.position.val = 2) :
    physical corner =
      ((nativeRays corner).1,
        ⟨terminalWeight corner * ((nativeRays corner).2.x - (nativeRays corner).1.x),
          terminalWeight corner * ((nativeRays corner).2.y - (nativeRays corner).1.y)⟩) := by
  rewrite [physical_value, native_values, native_side]
  dsimp only [terminalWeight]
  rewrite [ite_eq_left position]
  by_cases primary : corner.face.val < 4
  · simp only [ite_eq_left primary, ite_eq_right (show ¬corner.position.val = 0 from by omega0),
      ite_eq_right (show ¬corner.position.val = 1 from by omega0), -eq_self, -iff_self]
    apply Prod.ext <;> apply Point.ext <;> decide
  · simp only [ite_eq_right primary, ite_eq_right (show ¬corner.position.val = 0 from by omega0),
      ite_eq_right (show ¬corner.position.val = 1 from by omega0),
      ite_eq_left (show true = true from rfl), -eq_self, -iff_self]
    apply Prod.ext <;> apply Point.ext <;> dsimp only [scale] <;> ring1

/-- The actual first cut lies on its original outgoing native ray with the derived positive radial factor. -/
private theorem initial_point (corner : Corner Octahedron.owner) (position : corner.position.val = 1) :
    Path.value (physicalEdge corner) 1 (initial corner) =
      ⟨initial corner * (nativeRays corner).1.x, initial corner * (nativeRays corner).1.y⟩ := by
  rewrite [physical_value_edge, initial_endpoints corner position]
  apply Purelib.Algebra.Quadratic.Pair.ext
  · change 2 * initialWeight corner * (_ - _) + initial corner *
      (_ - 2 * initialWeight corner * (_ - _)) = initial corner * _
    calc
      _ = (2 * initialWeight corner * (1 - initial corner)) * (nativeRays corner).1.x +
          (initial corner - 2 * initialWeight corner * (1 - initial corner)) * (nativeRays corner).2.x := by ring1
      _ = _ := by rewrite [initial_balance]; ring1
  · change 2 * initialWeight corner * (_ - _) + initial corner *
      (_ - 2 * initialWeight corner * (_ - _)) = initial corner * _
    calc
      _ = (2 * initialWeight corner * (1 - initial corner)) * (nativeRays corner).1.y +
          (initial corner - 2 * initialWeight corner * (1 - initial corner)) * (nativeRays corner).2.y := by ring1
      _ = _ := by rewrite [initial_balance]; ring1

/-- The actual last cut lies on its original incoming native ray with its own positive radial factor. -/
private theorem terminal_point (corner : Corner Octahedron.owner) (position : corner.position.val = 2) :
    Path.value (physicalEdge corner) 1 (terminal corner) =
      ⟨(1 - terminal corner) * (nativeRays corner).2.x,
        (1 - terminal corner) * (nativeRays corner).2.y⟩ := by
  rewrite [physical_value_edge, terminal_endpoints corner position]
  apply Purelib.Algebra.Quadratic.Pair.ext
  · change _ + terminal corner * (terminalWeight corner * (_ - _) - _) = (1 - terminal corner) * _
    calc
      _ = (1 - terminal corner - terminalWeight corner * terminal corner) * (nativeRays corner).1.x +
          (terminalWeight corner * terminal corner) * (nativeRays corner).2.x := by ring1
      _ = _ := by rewrite [terminal_balance]; ring1
  · change _ + terminal corner * (terminalWeight corner * (_ - _) - _) = (1 - terminal corner) * _
    calc
      _ = (1 - terminal corner - terminalWeight corner * terminal corner) * (nativeRays corner).1.y +
          (terminalWeight corner * terminal corner) * (nativeRays corner).2.y := by ring1
      _ = _ := by rewrite [terminal_balance]; ring1

/-- Both actual affine endpoint values remain the same original physical matrix-action operands. -/
private theorem endpoints (corner : Corner Octahedron.owner) :
    Path.value (physicalEdge corner) 1 0 = ⟨(physical corner).1.x, (physical corner).1.y⟩ ∧
      Path.value (physicalEdge corner) 1 1 = ⟨(physical corner).2.x, (physical corner).2.y⟩ := by
  constructor <;> rewrite [physical_value_edge] <;>
    apply Purelib.Algebra.Quadratic.Pair.ext <;> dsimp only <;> ring1

/-- Actual whole affine restriction retains both original path readings at its two signed interval endpoints. -/
private theorem restrict (corner : Corner Octahedron.owner) (first last time : Rational) :
    Path.value (physicalEdge corner) 1 (first + (last - first) * time) =
      ⟨(Path.value (physicalEdge corner) 1 first).re + time *
        ((Path.value (physicalEdge corner) 1 last).re - (Path.value (physicalEdge corner) 1 first).re),
        (Path.value (physicalEdge corner) 1 first).im + time *
          ((Path.value (physicalEdge corner) 1 last).im - (Path.value (physicalEdge corner) 1 first).im)⟩ := by
  simp only [physical_value_edge, -eq_self, -iff_self]
  apply Purelib.Algebra.Quadratic.Pair.ext <;> dsimp only <;> ring1

/-- The first corner's entire native part joins its actual outgoing native ray to its saved incoming ray. -/
private theorem initial_native (corner : Corner Octahedron.owner) (position : corner.position.val = 1)
    (time : Rational) :
    Path.value (physicalEdge corner) 1 (initial corner + (1 - initial corner) * time) =
      ⟨initial corner * (nativeRays corner).1.x + time *
        ((nativeRays corner).2.x - initial corner * (nativeRays corner).1.x),
        initial corner * (nativeRays corner).1.y + time *
          ((nativeRays corner).2.y - initial corner * (nativeRays corner).1.y)⟩ := by
  have actual := restrict corner (initial corner) 1 time
  rewrite [initial_point corner position, (endpoints corner).2, initial_endpoints corner position] at actual
  exact actual

/-- The complementary first part retains the physical endpoint and its actual scaled native intermediate ray. -/
private theorem initial_phase (corner : Corner Octahedron.owner) (position : corner.position.val = 1)
    (time : Rational) :
    Path.value (physicalEdge corner) 1 (initial corner * time) =
      ⟨(physical corner).1.x + time * (initial corner * (nativeRays corner).1.x - (physical corner).1.x),
        (physical corner).1.y + time * (initial corner * (nativeRays corner).1.y - (physical corner).1.y)⟩ := by
  have actual := restrict corner 0 (initial corner) time
  have timeOriginal : (0 : Rational) + (initial corner - 0) * time = initial corner * time := by ring1
  rewrite [timeOriginal, (endpoints corner).1, initial_point corner position] at actual
  exact actual

/-- The last corner's entire native part joins its saved outgoing ray to the independently scaled incoming ray. -/
private theorem terminal_native (corner : Corner Octahedron.owner) (position : corner.position.val = 2)
    (time : Rational) :
    Path.value (physicalEdge corner) 1 (terminal corner * time) =
      ⟨(nativeRays corner).1.x + time *
        ((1 - terminal corner) * (nativeRays corner).2.x - (nativeRays corner).1.x),
        (nativeRays corner).1.y + time *
          ((1 - terminal corner) * (nativeRays corner).2.y - (nativeRays corner).1.y)⟩ := by
  have actual := restrict corner 0 (terminal corner) time
  have timeOriginal : (0 : Rational) + (terminal corner - 0) * time = terminal corner * time := by ring1
  rewrite [timeOriginal, (endpoints corner).1, terminal_point corner position,
    terminal_endpoints corner position] at actual
  exact actual

/-- The complementary last part retains its actual native intermediate ray and original physical terminal endpoint. -/
private theorem terminal_phase (corner : Corner Octahedron.owner) (position : corner.position.val = 2)
    (time : Rational) :
    Path.value (physicalEdge corner) 1 (terminal corner + (1 - terminal corner) * time) =
      ⟨(1 - terminal corner) * (nativeRays corner).2.x + time *
        ((physical corner).2.x - (1 - terminal corner) * (nativeRays corner).2.x),
        (1 - terminal corner) * (nativeRays corner).2.y + time *
          ((physical corner).2.y - (1 - terminal corner) * (nativeRays corner).2.y)⟩ := by
  have actual := restrict corner (terminal corner) 1 time
  rewrite [terminal_point corner position, (endpoints corner).2] at actual
  exact actual

/-- The retained unit programme's original floor proves its actual scalar table denominator nonzero. -/
private theorem defined (corner : Corner Octahedron.owner) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    Evaluation.scalarEval time (UnitSources.expression corner).denominator ≠ 0 := by
  have positive := (UnitSources.floor_positive corner).trans_le
    ((UnitSources.bounds (Fillings.family corner)).2.2 time lower upper).1
  exact positive.ne'

/-- Read the true original oriented interval table on the same two saved physical endpoints. -/
private def expression (corner : Corner Octahedron.owner) (first last : Rational) :=
  let endpoints := UnitSources.canonicalEndpoints (Fillings.family corner)
  Line.turningExpression endpoints.1 endpoints.2 1 first last

/-- Each interval table retains the actual same cached physical endpoint pair. -/
private theorem expression_original (corner : Corner Octahedron.owner) (first last : Rational) :
    expression corner first last =
      Line.turningExpression ⟨(physical corner).1.x, (physical corner).1.y⟩
        ⟨(physical corner).2.x, (physical corner).2.y⟩ 1 first last := by
  dsimp only [expression]
  rewrite [UnitSources.canonical_endpoints_original, UnitSources.family_endpoints, UnitSources.endpoints_original]
  rfl

/-- Whole restricted coefficients use the same retained physical unit table at its actual signed affine time.

The genuine old denominator floor pays exclusion at that same physical
time. Neither an interval programme nor a new physical preparation is
assigned or reconstructed.
-/
private theorem coefficient (corner : Corner Octahedron.owner) (first last time : Rational)
    (lower : 0 ≤ first + (last - first) * time) (upper : first + (last - first) * time ≤ 1) :
    (expression corner first last).eval ⟨time, 0⟩ =
      (UnitSources.expression corner).eval ⟨first + (last - first) * time, 0⟩ *
        (⟨last - first, 0⟩ : Canonical) := by
  have domain := defined corner (first + (last - first) * time) lower upper
  rewrite [UnitSources.expression_original] at domain
  rewrite [expression_original, UnitSources.expression_original]
  exact Line.turningExpression_restrict_eval _ _ 1 first last time domain

/-- The actual first primary nonradial occurrence keeps its derived two-thirds physical cut. -/
private theorem first_cut : initial (⟨0, 1⟩ : Corner Octahedron.owner) = 2 / 3 := by decide

/-- The normalized native part of the actual first primary physical corner is nonzero for every parameter. -/
private theorem first_native_nonzero (time : Rational) :
    (⟨(4 / 3 : Rational) + time * (1 - 4 / 3), time⟩ : Pair Rational 1) ≠ 0 := by
  intro zero
  have vertical := congrArg Pair.im zero
  change time = 0 at vertical
  have horizontal := congrArg Pair.re zero
  rewrite [vertical] at horizontal
  exact (by decide : ¬(4 / 3 : Rational) = 0)
    ((show (4 / 3 : Rational) = 4 / 3 + 0 * (1 - 4 / 3) by ring1).trans horizontal)

/-- The genuine original physical interval table keeps its true nonzero denominator on the whole affine parameter. -/
private theorem first_interval_defined (time : Rational) :
    Evaluation.scalarEval time (Line.turningExpression (⟨2, -2⟩ : Canonical) ⟨1, 1⟩ 1 (2 / 3) 1).denominator ≠ 0 := by
  have actual : Evaluation.scalarEval time
      (Line.turningExpression (⟨2, -2⟩ : Canonical) ⟨1, 1⟩ 1 (2 / 3) 1).denominator =
      (⟨(4 / 3 : Rational) + time * (1 - 4 / 3), time⟩ : Pair Rational 1).norm := by
    rewrite [Line.turningExpression_denominator, Evaluation.scalarEval_add, Evaluation.scalarEval_scale,
      Evaluation.scalarEval_pow, Evaluation.scalarEval_pow, Evaluation.scalarEval_linear, Evaluation.scalarEval_linear]
    have horizontal : (2 : Rational) + (2 / 3) * (1 - 2) = 4 / 3 := by decide
    have horizontalSlope : ((1 : Rational) - 2 / 3) * (1 - 2) = 1 - 4 / 3 := by decide
    have vertical : (-2 : Rational) + (2 / 3) * (1 - -2) = 0 := by decide
    have verticalSlope : ((1 : Rational) - 2 / 3) * (1 - -2) = 1 := by decide
    rewrite [horizontal, horizontalSlope, vertical, verticalSlope]
    dsimp only [Pair.norm]
    ring1
  exact fun zero => (Pair.norm_pos (by decide) _ (first_native_nonzero time)).ne' (actual.symm.trans zero)

/-- The actual retained first corner interval is exactly the unit table on its proved native endpoints. -/
private theorem first_interval (time : Rational) :
    (expression (⟨0, 1⟩ : Corner Octahedron.owner) (initial ⟨0, 1⟩) 1).eval ⟨time, 0⟩ =
      (Line.turningExpression (⟨4 / 3, 0⟩ : Canonical) ⟨1, 1⟩ 1 0 1).eval ⟨time, 0⟩ := by
  rewrite [expression_original, physical_value, first_cut]
  change (Line.turningExpression (⟨2, -2⟩ : Canonical) ⟨1, 1⟩ 1 (2 / 3) 1).eval ⟨time, 0⟩ = _
  exact Line.turningExpression_interval_eval (⟨2, -2⟩ : Canonical) ⟨1, 1⟩ 1 (2 / 3) 1
    ⟨4 / 3, 0⟩ ⟨1, 1⟩
    (by rewrite [Line.segment_point]; apply Basic.ext <;> decide)
    (by rewrite [Line.segment_point]; apply Basic.ext <;> decide)
    time (first_interval_defined time)

/-- The saved first-half programme admits its normalized endpoint table with the same original preparation. -/
private theorem first_half_admitted :
    (Reference.Curved.Corners.Scans.Radial.Readings.ReferenceHalves.Sources.programs
      0 (halfIndex 0)).Admits
      (fun time => (Line.turningExpression (⟨1, 0⟩ : Canonical) ⟨1 / 2, 1 / 2⟩ 1 0 1).eval ⟨time, 0⟩) := by
  apply (half_admitted 0).congr
  intro time _ _
  have argument : (0 : Rational) + (1 - 0) * time = time := by ring1
  have norm : ((halfPreparations.get 0).position 1 (0 + (1 - 0) * time)).norm ≠ 0 := by
    rewrite [argument]
    exact (Pair.norm_pos (by decide) _ (firstHalf_nonzero time)).ne'
  exact (Line.turningExpression_coefficient
    (Line.segment (halfFirst 0) (halfLast 0)) (halfFirst 0) (halfLast 0) rfl (halfPreparations.get 0) 1
    (Line.turningExpression (halfFirst 0) (halfLast 0) 1 0 1) rfl time norm).symm

/-- Genuine unequal endpoint factors give the original native programme its physical subinterval admission.

The original first-half programme, head and formal preparation stay
unchanged. The actual physical corner interval has endpoints four-thirds
and one-plus-i, so its endpoint-weight map is three-quarters/one-half.
No unit-head equality, native output balance or new source factory is an
input or conclusion.
-/
private theorem first_native_admitted :
    (Reference.Curved.Corners.Scans.Radial.Readings.ReferenceHalves.Sources.programs
      0 (halfIndex 0)).Admits
      (fun time =>
        (expression (⟨0, 1⟩ : Corner Octahedron.owner) (initial ⟨0, 1⟩) 1).eval
          ⟨Parameter.value (Parameter.endpointWeights (3 / 4) (1 / 2)) time, 0⟩ *
        (⟨Parameter.derivative (Parameter.endpointWeights (3 / 4) (1 / 2)) time, 0⟩ : Canonical)) := by
  apply first_half_admitted.congr
  intro time lower upper
  have sourceNorm : ((halfPreparations.get 0).position 1 (0 + (1 - 0) * time)).norm ≠ 0 := by
    have argument : (0 : Rational) + (1 - 0) * time = time := by ring1
    rewrite [argument]
    exact (Pair.norm_pos (by decide) _ (firstHalf_nonzero time)).ne'
  have sourceDefined : Evaluation.scalarEval time
      (Line.turningExpression (⟨1, 0⟩ : Canonical) ⟨1 / 2, 1 / 2⟩ 1 0 1).denominator ≠ 0 := by
    have actual := Line.turningExpression_norm
      (Line.segment (halfFirst 0) (halfLast 0)) (halfFirst 0) (halfLast 0) rfl (halfPreparations.get 0) 1
      (Line.turningExpression (halfFirst 0) (halfLast 0) 1 0 1) rfl time
    exact fun zero => sourceNorm (actual.symm.trans zero)
  have defined := (Parameter.endpointWeights_positive (3 / 4) (1 / 2) time
    (by decide) (by decide) ⟨lower, upper⟩).ne'
  have first : (⟨1, 0⟩ : Pair Rational 1) =
      Pair.scale (3 / 4) ((⟨1, 0⟩ : Pair Rational 1) * ⟨4 / 3, 0⟩) := by decide
  have last : (⟨1 / 2, 1 / 2⟩ : Pair Rational 1) =
      Pair.scale (1 / 2) ((⟨1, 0⟩ : Pair Rational 1) * ⟨1, 1⟩) := by decide
  have nonzero :
      (⟨(4 / 3 : Rational) + Parameter.value (Parameter.endpointWeights (3 / 4) (1 / 2)) time * (1 - 4 / 3),
        (0 : Rational) + Parameter.value (Parameter.endpointWeights (3 / 4) (1 / 2)) time * (1 - 0)⟩ :
          Pair Rational 1) ≠ 0 := by
    have scalar (value : Rational) : (0 : Rational) + value * (1 - 0) = value := by ring1
    rewrite [scalar]
    exact first_native_nonzero _
  rewrite [first_interval]
  exact Line.turningExpression_weighted_eval
    (⟨1, 0⟩ : Canonical) ⟨1 / 2, 1 / 2⟩ ⟨4 / 3, 0⟩ ⟨1, 1⟩ (3 / 4) (1 / 2)
    (⟨1, 0⟩ : Pair Rational 1) first last (Parameter.endpointWeights (3 / 4) (1 / 2)) rfl
    (by decide) (by decide) time sourceDefined defined nonzero

/-- Every actual occurrence retains both independent endpoint weights through its original shared family. -/
private theorem family_weights (corner : Corner Octahedron.owner) :
    initialWeight (Fillings.corners (Fillings.family corner)) = initialWeight corner ∧
      terminalWeight (Fillings.corners (Fillings.family corner)) = terminalWeight corner := by
  by_cases source : corner.face.val < 4
  · rewrite [Fillings.family_primary corner source]
    constructor
    · dsimp only [initialWeight]
      by_cases middle : corner.position.val = 1
      · repeat rewrite [ite_eq_left middle]
        rewrite [ite_eq_left source, ite_eq_left (show (sourceFace 0).val < 4 from by decide)]
        rfl
      · repeat rewrite [ite_eq_right middle]
        rfl
    · dsimp only [terminalWeight]
      by_cases last : corner.position.val = 2
      · repeat rewrite [ite_eq_left last]
        rewrite [ite_eq_left source, ite_eq_left (show (sourceFace 0).val < 4 from by decide)]
        rfl
      · repeat rewrite [ite_eq_right last]
        rfl
  · by_cases pole : corner.position.val = 0
    · have middle : corner.position.val ≠ 1 := by omega0
      have last : corner.position.val ≠ 2 := by omega0
      constructor
      · dsimp only [initialWeight]
        rewrite [Fillings.family_position]
        repeat rewrite [ite_eq_right middle]
        rfl
      · dsimp only [terminalWeight]
        rewrite [Fillings.family_position]
        repeat rewrite [ite_eq_right last]
        rfl
    · rewrite [Fillings.family_opposite corner source pole]
      exact ⟨rfl, rfl⟩

/-- The actual positive cut pair keeps its full original-family scalar values for all twenty-four occurrences. -/
private theorem family_cuts (corner : Corner Octahedron.owner) :
    initial (Fillings.corners (Fillings.family corner)) = initial corner ∧
      terminal (Fillings.corners (Fillings.family corner)) = terminal corner := by
  dsimp only [initial, terminal]
  rewrite [(family_weights corner).1, (family_weights corner).2]
  exact ⟨rfl, rfl⟩

/-- Each original occurrence retains its genuine native pair through the exact same family selector. -/
private theorem family_native (corner : Corner Octahedron.owner) :
    nativeRays (Fillings.corners (Fillings.family corner)) = nativeRays corner := by
  rewrite [native_values, native_values, Fillings.family_side, Fillings.family_position]
  rfl

/-- The actual physical endpoint pair keeps its saved family value independently of either cut. -/
private theorem family_physical (corner : Corner Octahedron.owner) :
    physical (Fillings.corners (Fillings.family corner)) = physical corner :=
  (UnitSources.endpoints_original _).symm.trans
    ((UnitSources.family_endpoints corner).trans (UnitSources.endpoints_original corner))

/-- Each occurrence adopts its family interval table with its original path and endpoint witnesses. -/
private theorem family_expression (corner : Corner Octahedron.owner) (first last : Rational) :
    expression (Fillings.corners (Fillings.family corner)) first last = expression corner first last := by
  rewrite [expression_original, expression_original, family_physical]
  rfl

/-- All four primary first nonradial corners retain the same genuine original native-half admission.

Only the existing shared source programme is selected. The occurrence,
physical interval table and positive cut remain the original ones; no
opposite-family clearing or complementary phase admission is inferred.
-/
private theorem primary_native_admitted (corner : Corner Octahedron.owner)
    (source : corner.face.val < 4) (position : corner.position.val = 1) :
    (Reference.Curved.Corners.Scans.Radial.Readings.ReferenceHalves.Sources.programs
      0 (halfIndex 0)).Admits
      (fun time => (expression corner (initial corner) 1).eval
        ⟨Parameter.value (Parameter.endpointWeights (3 / 4) (1 / 2)) time, 0⟩ *
        (⟨Parameter.derivative (Parameter.endpointWeights (3 / 4) (1 / 2)) time, 0⟩ : Canonical)) := by
  have occurrence : Fillings.corners (Fillings.family corner) = (⟨0, 1⟩ : Corner Octahedron.owner) := by
    rewrite [Fillings.family_primary corner source]
    exact Corner.ext (show sourceFace 0 = (0 : Fin 8) from by decide) (Fin.ext position)
  have cut : initial corner = initial (⟨0, 1⟩ : Corner Octahedron.owner) :=
    (family_cuts corner).1.symm.trans (congrArg initial occurrence)
  have table : expression corner (initial corner) 1 =
      expression (⟨0, 1⟩ : Corner Octahedron.owner) (initial ⟨0, 1⟩) 1 := by
    rewrite [← family_expression corner, occurrence, cut]
    rfl
  apply first_native_admitted.congr
  intro time _ _
  rewrite [table]
  rfl

namespace Pieces

open Purelib.Geometry.Rational (Box)
open Reference.Curved.Corners.Scans.Radial
open Reference.Curved.Corners.Scans.Radial.Readings
open Reference.Curved.Corners.Scans.Radial.Readings.ReferenceHalves
open Reference.Seams.Links.Rows
open Purelib.Integration
open Purelib.Approximation.Gaussian
open Purelib.Data.Rat.Geometric.QuarterRadius

/-- The actual nonradial position selects its original positive native-ray cut. -/
private def cut (corner : Corner Octahedron.owner) : Rational :=
  if corner.position.val = 1 then initial corner else terminal corner

/-- Both original independently paid cut formulas lie strictly inside the same physical unit interval. -/
private theorem cut_inside (corner : Corner Octahedron.owner) : 0 < cut corner ∧ cut corner < 1 := by
  dsimp only [cut]
  split
  · exact (Cuts.inside corner).1
  · exact (Cuts.inside corner).2

/-- Read the missing intermediate value solely from the retained physical endpoint cache and its actual cut. -/
public def middle (corner : Corner Octahedron.owner) : Canonical :=
  let points := UnitSources.canonicalEndpoints (Fillings.family corner)
  ⟨points.1.re + cut corner * (points.2.re - points.1.re),
    points.1.im + cut corner * (points.2.im - points.1.im)⟩

/-- The first piece retains the old initial endpoint and the second the actual intermediate value. -/
@[expose] public def first (corner : Corner Octahedron.owner) (index : Fin 2) : Canonical :=
  if index.val = 0 then (UnitSources.canonicalEndpoints (Fillings.family corner)).1 else middle corner

/-- The first piece terminates at the actual intermediate value and the second at the old physical endpoint. -/
@[expose] public def last (corner : Corner Octahedron.owner) (index : Fin 2) : Canonical :=
  if index.val = 0 then middle corner else (UnitSources.canonicalEndpoints (Fillings.family corner)).2

/-- Actual cached endpoints read the same original physical matrix actions without reconstructing them. -/
private theorem endpoint_values (corner : Corner Octahedron.owner) :
    UnitSources.canonicalEndpoints (Fillings.family corner) =
      ((⟨(physical corner).1.x, (physical corner).1.y⟩ : Canonical),
        ⟨(physical corner).2.x, (physical corner).2.y⟩) := by
  rewrite [UnitSources.canonical_endpoints_original, UnitSources.family_endpoints, UnitSources.endpoints_original]
  rfl

/-- The intermediate value is the original physical path reading at the same retained cut. -/
private theorem middle_original (corner : Corner Octahedron.owner) : middle corner =
    ⟨(Path.value (physicalEdge corner) 1 (cut corner)).re,
      (Path.value (physicalEdge corner) 1 (cut corner)).im⟩ := by
  dsimp only [middle]
  rewrite [endpoint_values, physical_value_edge]
  rfl

/-- The actual first nonradial intermediate value is its genuinely scaled outgoing native ray. -/
private theorem middle_initial (corner : Corner Octahedron.owner) (position : corner.position.val = 1) :
    middle corner = ⟨initial corner * (nativeRays corner).1.x, initial corner * (nativeRays corner).1.y⟩ := by
  rewrite [middle_original]
  dsimp only [cut]
  rewrite [ite_eq_left position, initial_point corner position]
  rfl

/-- The last nonradial intermediate value keeps its independent incoming native-ray scale. -/
private theorem middle_terminal (corner : Corner Octahedron.owner) (position : corner.position.val = 2) :
    middle corner =
      ⟨(1 - terminal corner) * (nativeRays corner).2.x, (1 - terminal corner) * (nativeRays corner).2.y⟩ := by
  rewrite [middle_original]
  dsimp only [cut]
  have other : corner.position.val ≠ 1 := by omega0
  rewrite [ite_eq_right other, terminal_point corner position]
  rfl

/-- The two actual positive denominator pairs retain the distinct endpoint scales of each chronological piece. -/
private def denominators (corner : Corner Octahedron.owner) (index : Fin 2) : Rational × Rational :=
  if corner.position.val = 1 then
    if index.val = 0 then (4 * initialWeight corner, 4 * initial corner) else (4 * initial corner, 2)
  else if index.val = 0 then (2, 4 * (1 - terminal corner))
    else (4 * (1 - terminal corner), 2 * terminalWeight corner)

/-- Genuine original endpoint and cut positivity proves both selected denominator factors strictly positive. -/
private theorem denominators_positive (corner : Corner Octahedron.owner) (index : Fin 2) :
    0 < (denominators corner index).1 ∧ 0 < (denominators corner index).2 := by
  have initialPositive := (Cuts.inside corner).1.1
  have terminalPositive := Arithmetic.sub_pos_direct (Cuts.inside corner).2.2
  dsimp only [denominators]
  split
  · split
    · exact ⟨Arithmetic.mul_pos_direct (by decide) (initialWeight_positive corner),
        Arithmetic.mul_pos_direct (by decide) initialPositive⟩
    · exact ⟨Arithmetic.mul_pos_direct (by decide) initialPositive, show (0 : Rational) < 2 from by decide⟩
  · split
    · exact ⟨show (0 : Rational) < 2 from by decide, Arithmetic.mul_pos_direct (by decide) terminalPositive⟩
    · exact ⟨Arithmetic.mul_pos_direct (by decide) terminalPositive,
        Arithmetic.mul_pos_direct (by decide) (terminalWeight_positive corner)⟩

/-- The original native frame sign and corner position select the actual fixed half-table factor. -/
private def factor (corner : Corner Octahedron.owner) : Pair Rational 1 :=
  if corner.position.val = 1 then
    if (Chords.entry corner.face).2 then ⟨-1, -1⟩ else ⟨1, 1⟩
  else if (Chords.entry corner.face).2 then ⟨1, 1⟩ else ⟨-1, -1⟩

/-- Both genuine signed half-table factors are nonzero independently of a source or turn conclusion. -/
private theorem factor_nonzero (corner : Corner Octahedron.owner) : factor corner ≠ 0 := by
  dsimp only [factor]
  split <;> split <;> decide

/-- Twice the saved normalized half endpoints has the exact original integral coordinate readback. -/
private theorem half_doubled (index : Fin 2) :
    Pair.scale 2 (⟨(halfFirst index).re, (halfFirst index).im⟩ : Pair Rational 1) =
      (if index.val = 0 then ⟨2, 0⟩ else ⟨1, 1⟩) ∧
    Pair.scale 2 (⟨(halfLast index).re, (halfLast index).im⟩ : Pair Rational 1) =
      (if index.val = 0 then ⟨1, 1⟩ else ⟨0, 2⟩) := by
  have indices : index = 0 ∨ index = 1 := (by decide : ∀ index : Fin 2, index = 0 ∨ index = 1) index
  rcases indices with rfl | rfl <;> constructor <;> apply Pair.ext <;> decide

/-- Actual physical piece endpoints clear to the same saved normalized half endpoints in their original signed frame.

Only the two nonradial positions and two half indices are distinguished.
All quadrants retain their original frame sign and independent physical
clearings; no endpoint source, scan or lift equality is assumed.
-/
private theorem endpoints_cleared (corner : Corner Octahedron.owner) (nonradial : corner.position.val ≠ 0)
    (index : Fin 2) :
    Pair.scale 2 (factor corner * ⟨(first corner index).re, (first corner index).im⟩) =
      Pair.scale (denominators corner index).1
        (Pair.scale 2 (⟨(halfFirst index).re, (halfFirst index).im⟩ : Pair Rational 1)) ∧
    Pair.scale 2 (factor corner * ⟨(last corner index).re, (last corner index).im⟩) =
      Pair.scale (denominators corner index).2
        (Pair.scale 2 (⟨(halfLast index).re, (halfLast index).im⟩ : Pair Rational 1)) := by
  rewrite [(half_doubled index).1, (half_doubled index).2]
  have positions : corner.position.val = 1 ∨ corner.position.val = 2 := by
    have bounded := corner.position.isLt
    omega0
  have indices : index = 0 ∨ index = 1 := (by decide : ∀ index : Fin 2, index = 0 ∨ index = 1) index
  rcases positions with position | position
  · rcases indices with rfl | rfl
    · dsimp only [first, last, factor, denominators]
      repeat rewrite [ite_eq_left (show ((0 : Fin 2).val = 0) from by decide)]
      rewrite [ite_eq_left position, endpoint_values, middle_initial corner position,
        initial_endpoints corner position, native_values, native_side]
      by_cases primary : corner.face.val < 4
      · simp only [ite_eq_left primary, ite_eq_left position,
          ite_eq_right (show ¬corner.position.val = 0 from nonradial),
          ite_eq_right (show ¬(false = true) from by decide), -eq_self, -iff_self]
        constructor <;> apply Pair.ext <;> dsimp only [Pair.scale, Pair.mul_re, Pair.mul_im] <;> ring1
      · simp only [ite_eq_right primary, ite_eq_left position,
          ite_eq_right (show ¬corner.position.val = 0 from nonradial), ite_eq_left (show true = true from rfl),
          -eq_self, -iff_self]
        constructor <;> apply Pair.ext <;> dsimp only [Pair.scale, Pair.mul_re, Pair.mul_im] <;> ring1
    · dsimp only [first, last, factor, denominators]
      repeat rewrite [ite_eq_right (show ¬((1 : Fin 2).val = 0) from by decide)]
      rewrite [ite_eq_left position, endpoint_values, middle_initial corner position,
        initial_endpoints corner position, native_values, native_side]
      by_cases primary : corner.face.val < 4
      · simp only [ite_eq_left primary, ite_eq_left position,
          ite_eq_right (show ¬corner.position.val = 0 from nonradial),
          ite_eq_right (show ¬(false = true) from by decide), -eq_self, -iff_self]
        constructor <;> apply Pair.ext <;> dsimp only [Pair.scale, Pair.mul_re, Pair.mul_im] <;> ring1
      · simp only [ite_eq_right primary, ite_eq_left position,
          ite_eq_right (show ¬corner.position.val = 0 from nonradial), ite_eq_left (show true = true from rfl),
          -eq_self, -iff_self]
        constructor <;> apply Pair.ext <;> dsimp only [Pair.scale, Pair.mul_re, Pair.mul_im] <;> ring1
  · have other : corner.position.val ≠ 1 := by omega0
    rcases indices with rfl | rfl
    · dsimp only [first, last, factor, denominators]
      repeat rewrite [ite_eq_left (show ((0 : Fin 2).val = 0) from by decide)]
      rewrite [ite_eq_right other, endpoint_values, middle_terminal corner position,
        terminal_endpoints corner position, native_values, native_side]
      by_cases primary : corner.face.val < 4
      · simp only [ite_eq_left primary, ite_eq_right other, ite_eq_right nonradial,
          ite_eq_right (show ¬(false = true) from by decide), -eq_self, -iff_self]
        constructor <;> apply Pair.ext <;> dsimp only [Pair.scale, Pair.mul_re, Pair.mul_im] <;> ring1
      · simp only [ite_eq_right primary, ite_eq_right other, ite_eq_right nonradial,
        ite_eq_left (show true = true from rfl),
          -eq_self, -iff_self]
        constructor <;> apply Pair.ext <;> dsimp only [Pair.scale, Pair.mul_re, Pair.mul_im] <;> ring1
    · dsimp only [first, last, factor, denominators]
      repeat rewrite [ite_eq_right (show ¬((1 : Fin 2).val = 0) from by decide)]
      rewrite [ite_eq_right other, endpoint_values, middle_terminal corner position,
        terminal_endpoints corner position, native_values, native_side]
      by_cases primary : corner.face.val < 4
      · simp only [ite_eq_left primary, ite_eq_right other, ite_eq_right nonradial,
          ite_eq_right (show ¬(false = true) from by decide), -eq_self, -iff_self]
        constructor <;> apply Pair.ext <;> dsimp only [Pair.scale, Pair.mul_re, Pair.mul_im] <;> ring1
      · simp only [ite_eq_right primary, ite_eq_right other, ite_eq_right nonradial,
        ite_eq_left (show true = true from rfl),
          -eq_self, -iff_self]
        constructor <;> apply Pair.ext <;> dsimp only [Pair.scale, Pair.mul_re, Pair.mul_im] <;> ring1

/-- An actual doubled endpoint clearing restores the genuine reciprocal endpoint weight. -/
private theorem restore (source image : Pair Rational 1) (denominator : Rational)
    (positive : 0 < denominator)
    (doubled : Pair.scale 2 image = Pair.scale denominator (Pair.scale 2 source)) :
    source = Pair.scale (1 / denominator) image := by
  have cleared : image = Pair.scale denominator source := by
    apply Pair.ext
    · apply Fraction.Field.mul_right_cancel_of_ne (by decide : (2 : Rational) ≠ 0)
      have original := congrArg Pair.re doubled
      change 2 * image.re = denominator * (2 * source.re) at original
      change image.re * 2 = (denominator * source.re) * 2
      exact (show image.re * 2 = 2 * image.re by ring1).trans (original.trans (by ring1))
    · apply Fraction.Field.mul_right_cancel_of_ne (by decide : (2 : Rational) ≠ 0)
      have original := congrArg Pair.im doubled
      change 2 * image.im = denominator * (2 * source.im) at original
      change image.im * 2 = (denominator * source.im) * 2
      exact (show image.im * 2 = 2 * image.im by ring1).trans (original.trans (by ring1))
  rewrite [cleared, Pair.scale_scale,
    Fraction.Field.div_mul_cancel_of_ne (1 : Rational) denominator positive.ne', Pair.scale_one]
  rfl

/-- The two endpoint weights are the reciprocals of their actual separately retained positive factors. -/
private def weights (corner : Corner Octahedron.owner) (index : Fin 2) : Rational × Rational :=
  (1 / (denominators corner index).1, 1 / (denominators corner index).2)

/-- Both original endpoint weights of each chronological piece are strictly positive. -/
private theorem weights_positive (corner : Corner Octahedron.owner) (index : Fin 2) :
    0 < (weights corner index).1 ∧ 0 < (weights corner index).2 :=
  ⟨Field.div_pos_direct (by decide) (denominators_positive corner index).1,
    Field.div_pos_direct (by decide) (denominators_positive corner index).2⟩

/-- Actual endpoint clearings give both original half-table weighted factor identities. -/
private theorem endpoints_weighted (corner : Corner Octahedron.owner) (nonradial : corner.position.val ≠ 0)
    (index : Fin 2) :
    (⟨(halfFirst index).re, (halfFirst index).im⟩ : Pair Rational 1) =
      Pair.scale (weights corner index).1 (factor corner * ⟨(first corner index).re, (first corner index).im⟩) ∧
    (⟨(halfLast index).re, (halfLast index).im⟩ : Pair Rational 1) =
      Pair.scale (weights corner index).2 (factor corner * ⟨(last corner index).re, (last corner index).im⟩) :=
  ⟨restore _ _ _ (denominators_positive corner index).1 (endpoints_cleared corner nonradial index).1,
    restore _ _ _ (denominators_positive corner index).2 (endpoints_cleared corner nonradial index).2⟩

/-- The first physical subinterval starts at zero and the second at the genuine intermediate cut. -/
public def lower (corner : Corner Octahedron.owner) (index : Fin 2) : Rational :=
  if index.val = 0 then 0 else cut corner

/-- The first physical subinterval ends at the genuine cut and the second at the retained unit endpoint. -/
public def upper (corner : Corner Octahedron.owner) (index : Fin 2) : Rational :=
  if index.val = 0 then cut corner else 1

/-- Each actual subinterval endpoint belongs to the original physical unit domain. -/
private theorem bounds (corner : Corner Octahedron.owner) (index : Fin 2) :
    (0 ≤ lower corner index ∧ lower corner index ≤ 1) ∧
      (0 ≤ upper corner index ∧ upper corner index ≤ 1) := by
  dsimp only [lower, upper]
  split
  · exact ⟨⟨by decide, by decide⟩, ⟨(cut_inside corner).1.le, (cut_inside corner).2.le⟩⟩
  · exact ⟨⟨(cut_inside corner).1.le, (cut_inside corner).2.le⟩, ⟨by decide, by decide⟩⟩

/-- Both physical subinterval widths are strictly positive by the actual native-ray cut. -/
private theorem width_positive (corner : Corner Octahedron.owner) (index : Fin 2) :
    0 < upper corner index - lower corner index := by
  dsimp only [lower, upper]
  split
  · exact (cut_inside corner).1.trans_eq (by ring1)
  · exact Arithmetic.sub_pos_direct (cut_inside corner).2

/-- The saved first piece endpoint is the original whole physical path's reading at its true lower endpoint. -/
private theorem first_original (corner : Corner Octahedron.owner) (index : Fin 2) :
    (⟨(first corner index).re, (first corner index).im⟩ : Pair Rational 1) =
      Path.value (physicalEdge corner) 1 (lower corner index) := by
  dsimp only [first, lower]
  split
  · rewrite [endpoint_values, (Cuts.endpoints corner).1]
    rfl
  · rewrite [middle_original]
    rfl

/-- The saved last piece endpoint is the same original physical path's reading at its true upper endpoint. -/
private theorem last_original (corner : Corner Octahedron.owner) (index : Fin 2) :
    (⟨(last corner index).re, (last corner index).im⟩ : Pair Rational 1) =
      Path.value (physicalEdge corner) 1 (upper corner index) := by
  dsimp only [last, upper]
  split
  · rewrite [middle_original]
    rfl
  · rewrite [endpoint_values, (Cuts.endpoints corner).2]
    rfl

/-- Both whole chronological piece curves are genuine affine restrictions of the same original physical edge. -/
private theorem point (corner : Corner Octahedron.owner) (index : Fin 2) (time : Rational) :
    Path.value (physicalEdge corner) 1
      (lower corner index + (upper corner index - lower corner index) * time) =
      ⟨(first corner index).re + time * ((last corner index).re - (first corner index).re),
        (first corner index).im + time * ((last corner index).im - (first corner index).im)⟩ := by
  have actual := Cuts.restrict corner (lower corner index) (upper corner index) time
  rewrite [← first_original, ← last_original] at actual
  exact actual

/-- True original endpoint bounds keep the whole physical subinterval map in its retained unit domain. -/
private theorem interval_inside (corner : Corner Octahedron.owner) (index : Fin 2) (time : Rational)
    (inside : 0 ≤ time ∧ time ≤ 1) :
    0 ≤ lower corner index + (upper corner index - lower corner index) * time ∧
      lower corner index + (upper corner index - lower corner index) * time ≤ 1 := by
  have actual := Box.coordinate_between (bounds corner index).1 (bounds corner index).2 inside
  have order : lower corner index + time * (upper corner index - lower corner index) =
      lower corner index + (upper corner index - lower corner index) * time := by ring1
  rewrite [order] at actual
  exact actual

/-- The retained physical unit clearance excludes zero throughout each actual piece without a new scan. -/
private theorem nonzero (corner : Corner Octahedron.owner) (index : Fin 2) (time : Rational)
    (inside : 0 ≤ time ∧ time ≤ 1) :
    (⟨(first corner index).re + time * ((last corner index).re - (first corner index).re),
      (first corner index).im + time * ((last corner index).im - (first corner index).im)⟩ : Pair Rational 1) ≠ 0 := by
  have within := interval_inside corner index time inside
  have domain := Cuts.defined corner _ within.1 within.2
  rewrite [UnitSources.denominator] at domain
  intro zero
  exact domain ((congrArg Pair.norm ((point corner index time).trans zero)).trans (by decide))

/-- Read the genuine same-parameter endpoint-weight homography of each existing chronological half source. -/
public def matrix (corner : Corner Octahedron.owner) (index : Fin 2) : Matrix2 Rational :=
  Parameter.endpointWeights (weights corner index).1 (weights corner index).2

/-- Actual positive endpoint weights prove the retained homography denominator and whole unit range. -/
private theorem map_inside (corner : Corner Octahedron.owner) (index : Fin 2) (time : Rational)
    (inside : 0 ≤ time ∧ time ≤ 1) :
    Parameter.denominator (matrix corner index) time ≠ 0 ∧
      0 ≤ Parameter.value (matrix corner index) time ∧ Parameter.value (matrix corner index) time ≤ 1 := by
  refine ⟨(Parameter.endpointWeights_positive _ _ time (weights_positive corner index).1
    (weights_positive corner index).2 inside).ne', ?_⟩
  exact Parameter.endpointWeights_inside _ _ time (weights_positive corner index).1
    (weights_positive corner index).2 inside

/-- Each same saved normalized half preparation excludes zero on its entire original affine line. -/
private theorem half_nonzero (index : Fin 2) (time : Rational) :
    (halfPreparations.get index).position 1 time ≠ 0 := by
  have sums : (halfFirst index).re + (halfFirst index).im = 1 ∧
      (halfLast index).re + (halfLast index).im = 1 := by
    have indices : index = 0 ∨ index = 1 := (by decide : ∀ index : Fin 2, index = 0 ∨ index = 1) index
    rcases indices with rfl | rfl <;> exact ⟨by decide, by decide⟩
  intro zero
  have actual := congrArg (fun value : Pair Rational 1 => value.re + value.im) zero
  change ((Line.segment (halfFirst index) (halfLast index)).point time).re +
    ((Line.segment (halfFirst index) (halfLast index)).point time).im = 0 + 0 at actual
  rewrite [Line.segment_point] at actual
  have value : (halfFirst index).re + time * ((halfLast index).re - (halfFirst index).re) +
      ((halfFirst index).im + time * ((halfLast index).im - (halfFirst index).im)) = 1 := by
    calc
      _ = ((halfFirst index).re + (halfFirst index).im) + time *
          (((halfLast index).re + (halfLast index).im) - ((halfFirst index).re + (halfFirst index).im)) := by ring1
      _ = 1 := by rewrite [sums.1, sums.2]; ring1
  exact (by decide : ¬(1 : Rational) = 0) (value.symm.trans actual)

/-- The original normalized half table has its true denominator exclusion from the same retained preparation. -/
private theorem half_defined (index : Fin 2) (time : Rational) :
    Evaluation.scalarEval time
      (Line.turningExpression (halfFirst index) (halfLast index) 1 0 1).denominator ≠ 0 := by
  have argument : (0 : Rational) + (1 - 0) * time = time := by ring1
  have actual := Line.turningExpression_norm (Line.segment (halfFirst index) (halfLast index))
    (halfFirst index) (halfLast index) rfl (halfPreparations.get index) 1
    (Line.turningExpression (halfFirst index) (halfLast index) 1 0 1) rfl time
  rewrite [argument] at actual
  exact fun zero => (Pair.norm_pos (by decide) _ (half_nonzero index time)).ne' (actual.symm.trans zero)

/-- Every original quarter's same-index half programme admits the same normalized half-table coefficient. -/
private theorem half_table_admitted (quarter : Quadrant) (index : Fin 2) :
    (ReferenceHalves.Sources.programs quarter (halfIndex index)).Admits
      (fun time => (Line.turningExpression (halfFirst index) (halfLast index) 1 0 1).eval ⟨time, 0⟩) := by
  apply (ReferenceHalves.Sources.admitted quarter (halfIndex index)).congr
  intro time lower upper
  have across := Sources.Phase.coefficient quarter 0 (halfIndex index) time lower upper
  have argument : (0 : Rational) + (1 - 0) * time = time := by ring1
  have norm : ((halfPreparations.get index).position 1 (0 + (1 - 0) * time)).norm ≠ 0 := by
    rewrite [argument]
    exact (Pair.norm_pos (by decide) _ (half_nonzero index time)).ne'
  have expression := Line.turningExpression_coefficient
    (Line.segment (halfFirst index) (halfLast index)) (halfFirst index) (halfLast index) rfl
    (halfPreparations.get index) 1 (Line.turningExpression (halfFirst index) (halfLast index) 1 0 1) rfl time norm
  exact across.trans ((half_coefficient index time).symm.trans expression.symm)

/-- The original physical interval table reads the same retained whole-path norm at its signed affine time. -/
private theorem interval_denominator (corner : Corner Octahedron.owner) (index : Fin 2) (time : Rational) :
    Evaluation.scalarEval time
      (Cuts.expression corner (lower corner index) (upper corner index)).denominator =
      (Path.value (physicalEdge corner) 1
        (lower corner index + (upper corner index - lower corner index) * time)).norm := by
  rewrite [Cuts.expression_original, Line.turningExpression_denominator,
    Evaluation.scalarEval_add,
    Evaluation.scalarEval_scale,
    Evaluation.scalarEval_pow,
    Evaluation.scalarEval_pow,
    Evaluation.scalarEval_linear,
    Evaluation.scalarEval_linear, physical_value_edge]
  dsimp only [Pair.norm]
  ring1

/-- Actual point and denominator data identify each physical interval table with its endpoint-unit table. -/
private theorem interval_table (corner : Corner Octahedron.owner) (index : Fin 2) (time : Rational)
    (inside : 0 ≤ time ∧ time ≤ 1) :
    (Cuts.expression corner (lower corner index) (upper corner index)).eval ⟨time, 0⟩ =
      (Line.turningExpression (first corner index) (last corner index) 1 0 1).eval ⟨time, 0⟩ := by
  let originalFirst : Canonical := ⟨(physical corner).1.x, (physical corner).1.y⟩
  let originalLast : Canonical := ⟨(physical corner).2.x, (physical corner).2.y⟩
  have atFirst : first corner index =
      (Line.segment originalFirst originalLast).point (lower corner index) := by
    have actual := first_original corner index
    rewrite [physical_value_edge] at actual
    rewrite [Line.segment_point]
    exact Basic.ext (congrArg Pair.re actual) (congrArg Pair.im actual)
  have atLast : last corner index =
      (Line.segment originalFirst originalLast).point (upper corner index) := by
    have actual := last_original corner index
    rewrite [physical_value_edge] at actual
    rewrite [Line.segment_point]
    exact Basic.ext (congrArg Pair.re actual) (congrArg Pair.im actual)
  have domain : Evaluation.scalarEval time
      (Cuts.expression corner (lower corner index) (upper corner index)).denominator ≠ 0 := by
    have within := interval_inside corner index time inside
    have actual := Cuts.defined corner _ within.1 within.2
    rewrite [UnitSources.denominator] at actual
    exact fun zero => actual ((interval_denominator corner index time).symm.trans zero)
  rewrite [Cuts.expression_original] at domain ⊢
  exact Line.turningExpression_interval_eval originalFirst originalLast 1 (lower corner index) (upper corner index)
    (first corner index) (last corner index) atFirst atLast time domain

/-- Read the existing half programme in its actual original corner sector and bounded chronological slot. -/
@[expose] public def program (corner : Corner Octahedron.owner) (index : Fin 2) : RefinementProgram :=
  ReferenceHalves.Sources.programs (sector (Cells.quadrant corner.face) corner.position) (halfIndex index)

/-- The actual normalized endpoint-weight map is followed by the true physical subinterval affine map. -/
@[expose] public def map (corner : Corner Octahedron.owner) (index : Fin 2) (time : Rational) : Rational :=
  lower corner index + (upper corner index - lower corner index) * Parameter.value (matrix corner index) time

/-- The genuine parameter derivative retains both the actual physical span and the same homography derivative. -/
private def tangent (corner : Corner Octahedron.owner) (index : Fin 2) (time : Rational) : Rational :=
  (upper corner index - lower corner index) * Parameter.derivative (matrix corner index) time

/-- Multiplying two original scalar derivative factors preserves the full complex coefficient. -/
private theorem scalar_product (value : Canonical) (first last : Rational) :
    (value * ⟨first, 0⟩) * ⟨last, 0⟩ = value * ⟨first * last, 0⟩ := by
  apply Basic.ext <;> dsimp only [Basic.mul_re, Basic.mul_im] <;> ring1

/-- Every genuine nonradial half programme admits the same physical unit coefficient under its actual local map.

The first/second old half programmes remain their exact original owners.
At position one the order is phase then native, and at position two native
then phase. Endpoint identities, true physical clearance and retained
homography domains derive all admissions; no head or source balance is a
premise, and no programme, preparation or observation is reconstructed.
-/
private theorem admitted (corner : Corner Octahedron.owner) (nonradial : corner.position.val ≠ 0) (index : Fin 2) :
    (program corner index).Admits (fun time => (UnitSources.expression corner).eval ⟨map corner index time, 0⟩ *
      (⟨tangent corner index time, 0⟩ : Canonical)) := by
  apply (half_table_admitted (sector (Cells.quadrant corner.face) corner.position) index).congr
  intro time lowerBound upperBound
  have actualMap := map_inside corner index time ⟨lowerBound, upperBound⟩
  have chain := Line.turningExpression_weighted_eval
    (halfFirst index) (halfLast index) (first corner index) (last corner index)
    (weights corner index).1 (weights corner index).2 (factor corner)
    (endpoints_weighted corner nonradial index).1 (endpoints_weighted corner nonradial index).2
    (matrix corner index) rfl (by decide) (factor_nonzero corner) time
    (half_defined index time) actualMap.1 (nonzero corner index _ actualMap.2)
  have interval := interval_table corner index (Parameter.value (matrix corner index) time) actualMap.2
  have within := interval_inside corner index _ actualMap.2
  have original := Cuts.coefficient corner (lower corner index) (upper corner index)
    (Parameter.value (matrix corner index) time) within.1 within.2
  have evaluated := interval.symm.trans original
  exact chain.trans ((congrArg (fun value : Canonical => value *
    (⟨Parameter.derivative (matrix corner index) time, 0⟩ : Canonical)) evaluated).trans
      (scalar_product _ _ _))

/-- The first nonradial native occurrence uses its exact original phase-half then reference-half owners. -/
private theorem initial_owners (corner : Corner Octahedron.owner) (position : corner.position.val = 1) :
    program corner 0 = Sources.Phase.program (Cells.quadrant corner.face) (halfIndex 0) ∧
    program corner 1 = Weights.referenceProgram
      (sector (Cells.quadrant corner.face) corner.position) corner.position := by
  have selected : corner.position = 1 := Fin.ext position
  constructor
  · dsimp only [program, Sources.Phase.program]
    rewrite [selected]
    rfl
  · dsimp only [program, Weights.referenceProgram]
    have other : corner.position.val ≠ 0 := by omega0
    rewrite [ite_eq_right other]
    dsimp only [referenceHalf]
    rewrite [ite_eq_left position]
    rfl

/-- The last nonradial occurrence uses its exact reference-half then complementary phase-half owners. -/
private theorem terminal_owners (corner : Corner Octahedron.owner) (position : corner.position.val = 2) :
    program corner 0 = Weights.referenceProgram
      (sector (Cells.quadrant corner.face) corner.position) corner.position ∧
    program corner 1 = Sources.Phase.program (Cells.quadrant corner.face) (halfIndex 1) := by
  have selected : corner.position = 2 := Fin.ext position
  constructor
  · dsimp only [program, Weights.referenceProgram]
    have other : corner.position.val ≠ 0 := by omega0
    have middle : corner.position.val ≠ 1 := by omega0
    rewrite [ite_eq_right other]
    dsimp only [referenceHalf]
    rewrite [ite_eq_right middle]
    rfl
  · dsimp only [program, Sources.Phase.program]
    rewrite [selected]
    rfl

/-- Retain the original two-half word in the same actual corner sector. -/
@[expose] public def word (corner : Corner Octahedron.owner) : List RefinementProgram :=
  ReferenceHalves.Sources.words (sector (Cells.quadrant corner.face) corner.position)

/-- The genuine old word has exactly the two chronological programme pointers proved above. -/
public theorem word_original (corner : Corner Octahedron.owner) :
    word corner = ([0, 1] : List (Fin 2)).map (program corner) := by
  have table := OfFn.Basic.ofFn_congr_size ReferenceHalves.Sources.division_count
    (ReferenceHalves.Sources.programs (sector (Cells.quadrant corner.face) corner.position))
    (fun index : Fin 2 => program corner index)
    (fun first last same => congrArg
      (ReferenceHalves.Sources.programs (sector (Cells.quadrant corner.face) corner.position)) (Fin.ext same))
  exact (ReferenceHalves.Sources.words_original _).trans table

/-- Read the same original per-half head without another output factory. -/
private def head (corner : Corner Octahedron.owner) (index : Fin 2) :=
  ReferenceHalves.Sources.heads (sector (Cells.quadrant corner.face) corner.position) (halfIndex index)

/-- Every selected head retains the complete original programme's productive output. -/
private theorem head_original (corner : Corner Octahedron.owner) (index : Fin 2) :
    head corner index = (program corner index).output := ReferenceHalves.Sources.heads_original _ _

/-- Read the same already retained whole two-half output rather than folding its heads again. -/
public def output (corner : Corner Octahedron.owner) :=
  ReferenceHalves.Sources.outputs (sector (Cells.quadrant corner.face) corner.position)

/-- The saved original whole output retains its exact original word equation. -/
private theorem output_original (corner : Corner Octahedron.owner) :
    output corner = RefinementProgram.outputSum (word corner) :=
  ReferenceHalves.Sources.outputs_original _

/-- Read the same already retained chronological geometric fold. -/
private def geometric (corner : Corner Octahedron.owner) :=
  ReferenceHalves.Sources.geometries (sector (Cells.quadrant corner.face) corner.position)

/-- The saved whole geometric stream retains its complete original word provenance. -/
private theorem geometric_original (corner : Corner Octahedron.owner) :
    geometric corner = RefinementProgram.geometricSum (word corner) := by
  dsimp only [geometric, ReferenceHalves.Sources.geometries]
  rewrite [vectorOfFn_apply]
  rfl

/-- The actual positive endpoint-weight map fixes zero and one before the physical subinterval action. -/
private theorem endpoints (corner : Corner Octahedron.owner) (index : Fin 2) :
    map corner index 0 = lower corner index ∧ map corner index 1 = upper corner index := by
  have actual := Parameter.endpointWeights_endpoints (weights corner index).1 (weights corner index).2
    (weights_positive corner index).1 (weights_positive corner index).2
  dsimp only [map, matrix]
  rewrite [actual.1, actual.2]
  constructor <;> ring1

/-- The actual two local homographies telescope through the same physical cut in original occurrence order. -/
private theorem chain (corner : Corner Octahedron.owner) :
    Partition.Interval.Chain 0 1 (([0, 1] : List (Fin 2)).map
      (fun index => ⟨map corner index 0, map corner index 1⟩)) := by
  dsimp only [List.map]
  rewrite [(endpoints corner 0).1, (endpoints corner 0).2,
    (endpoints corner 1).1, (endpoints corner 1).2]
  change Partition.Interval.Chain 0 1 [⟨0, cut corner⟩, ⟨cut corner, 1⟩]
  exact .cons (.cons (.nil 1))

/-- Both whole local homographies map to their true retained subintervals inside the original physical unit domain. -/
private theorem inside (corner : Corner Octahedron.owner) (index : Fin 2) (time : Rational)
    (lowerBound : 0 ≤ time) (upperBound : time ≤ 1) :
    0 ≤ map corner index time ∧ map corner index time ≤ 1 :=
  interval_inside corner index _ (map_inside corner index time ⟨lowerBound, upperBound⟩).2

/-- The same positive endpoint weights give a true retained homography denominator floor. -/
private def floor (corner : Corner Octahedron.owner) (index : Fin 2) : Rational :=
  min (weights corner index).1 (weights corner index).2

/-- Both original endpoint factors make the actual denominator floor strictly positive. -/
private theorem floor_positive (corner : Corner Octahedron.owner) (index : Fin 2) : 0 < floor corner index :=
  Fraction.Order.Basic.lt_min (weights_positive corner index).1 (weights_positive corner index).2

/-- The actual denominator retains its same positive whole-unit lower bound. -/
private theorem floor_le (corner : Corner Octahedron.owner) (index : Fin 2) (time : Rational)
    (inside : 0 ≤ time ∧ time ≤ 1) : floor corner index ≤ Parameter.denominator (matrix corner index) time :=
  Parameter.endpointWeights_floor _ _ time inside

/-- The genuine local derivative payment retains both the true physical span and original map determinant. -/
private def tangentBound (corner : Corner Octahedron.owner) (index : Fin 2) : Rational :=
  (upper corner index - lower corner index) ^ 2 *
    ((matrix corner index).determinant ^ 2 / (floor corner index) ^ 4)

/-- The genuine local remainder payment retains the same physical span and map determinant/coefficient. -/
private def remainderBound (corner : Corner Octahedron.owner) (index : Fin 2) : Rational :=
  (upper corner index - lower corner index) ^ 2 *
    (((matrix corner index).determinant * (matrix corner index).c) ^ 2 / (floor corner index) ^ 6)

/-- Both computed local source payments are nonnegative by their actual squared quantities and positive floors. -/
private theorem payments_nonnegative (corner : Corner Octahedron.owner) (index : Fin 2) :
    0 ≤ tangentBound corner index ∧ 0 ≤ remainderBound corner index :=
  ⟨Arithmetic.mul_nonneg_direct (Arithmetic.sq_nonneg_direct _)
    (Field.div_nonneg_direct (Arithmetic.sq_nonneg_direct _)
      (Arithmetic.pow_nonneg_direct (floor_positive corner index).le 4)),
    Arithmetic.mul_nonneg_direct (Arithmetic.sq_nonneg_direct _)
      (Field.div_nonneg_direct (Arithmetic.sq_nonneg_direct _)
        (Arithmetic.pow_nonneg_direct (floor_positive corner index).le 6))⟩

/-- The original retained derivative-square estimate pays the same actual local physical parameter derivative. -/
private theorem tangent_le (corner : Corner Octahedron.owner) (index : Fin 2) (time : Rational)
    (lowerBound : 0 ≤ time) (upperBound : time ≤ 1) :
    tangent corner index time ^ 2 ≤ tangentBound corner index := by
  have actual := Parameter.derivative_square_le (matrix corner index) time (floor corner index)
    (floor_positive corner index) (floor_le corner index time ⟨lowerBound, upperBound⟩)
  have paid := Arithmetic.mul_le_mul_of_nonneg_left_direct actual
    (Arithmetic.sq_nonneg_direct (upper corner index - lower corner index))
  have identity (width derivative : Rational) : (width * derivative) ^ 2 = width ^ 2 * derivative ^ 2 := by ring1
  change ((upper corner index - lower corner index) * Parameter.derivative (matrix corner index) time) ^ 2 ≤ _
  rewrite [identity]
  exact paid

/-- The actual same-map secant payment controls the whole physical parameter displacement. -/
private theorem displacement_le (corner : Corner Octahedron.owner) (index : Fin 2) (first last : Rational)
    (firstLower : 0 ≤ first) (firstUpper : first ≤ 1) (lastLower : 0 ≤ last) (lastUpper : last ≤ 1) :
    (map corner index first - map corner index last) ^ 2 ≤ tangentBound corner index * (first - last) ^ 2 := by
  have actual := Parameter.displacement_square_le (matrix corner index) first last (floor corner index)
    (floor_positive corner index) (floor_le corner index first ⟨firstLower, firstUpper⟩)
    (floor_le corner index last ⟨lastLower, lastUpper⟩)
  have paid := Arithmetic.mul_le_mul_of_nonneg_left_direct actual
    (Arithmetic.sq_nonneg_direct (upper corner index - lower corner index))
  have identity (initial width before after : Rational) :
      (initial + width * before - (initial + width * after)) ^ 2 = width ^ 2 * (before - after) ^ 2 := by ring1
  dsimp only [map]
  rewrite [identity]
  exact paid.trans_eq (by dsimp only [tangentBound]; ring1)

/-- The true same-map Taylor remainder pays the complete local physical affine-after-homography parameter. -/
private theorem remainder_le (corner : Corner Octahedron.owner) (index : Fin 2) (first last : Rational)
    (firstLower : 0 ≤ first) (firstUpper : first ≤ 1) (lastLower : 0 ≤ last) (lastUpper : last ≤ 1) :
    (map corner index first - map corner index last - tangent corner index last * (first - last)) ^ 2 ≤
      remainderBound corner index * (first - last) ^ 4 := by
  have actual := Parameter.remainder_square_le (matrix corner index) first last (floor corner index)
    (floor_positive corner index) (floor_le corner index first ⟨firstLower, firstUpper⟩)
    (floor_le corner index last ⟨lastLower, lastUpper⟩)
  have paid := Arithmetic.mul_le_mul_of_nonneg_left_direct actual
    (Arithmetic.sq_nonneg_direct (upper corner index - lower corner index))
  have identity (initial width before after derivative difference : Rational) :
      (initial + width * before - (initial + width * after) - (width * derivative) * difference) ^ 2 =
        width ^ 2 * (before - after - derivative * difference) ^ 2 := by ring1
  dsimp only [map, tangent]
  rewrite [identity]
  exact paid.trans_eq (by dsimp only [remainderBound]; ring1)

/-- Compute the ordered source scale from the actual piece error scales and derivative payments. -/
private def errorScale (corner : Corner Octahedron.owner) : Rational :=
  RefinementProgram.Admits.reparameterizationScale (UnitSources.program corner).errorScale
    (program corner) (tangentBound corner) [0, 1]

/-- The original Chain compares the saved physical unit samples with the retained chronological half-word samples.

Both actual subinterval maps and original half admissions are derived above.
The original finite Chain telescope supplies the complete paid sample bound
with its retained error scales and stopping semantics. No integral, output,
phase, native or Euler balance is accepted as a premise.
-/
private theorem sample_le (corner : Corner Octahedron.owner)
    (nonradial : corner.position.val ≠ 0) (stage : Nat) :
    Norm.Basic.normSq ((UnitSources.geometric corner).sample stage - (geometric corner).sample stage) ≤
      quarterRadius (errorScale corner) stage := by
  have actual := RefinementProgram.Admits.chain_reparameterization_sample_le (UnitSources.admitted corner)
    (program corner) [0, 1] (map corner) (tangent corner) (chain corner)
    (tangentBound corner) (tangentBound corner) (remainderBound corner) (admitted corner nonradial)
    (inside corner) (fun index => (payments_nonnegative corner index).1)
    (fun index => (payments_nonnegative corner index).2) (tangent_le corner)
    (displacement_le corner) (remainder_le corner) stage
  rewrite [UnitSources.geometric_original, RefinementProgram.geometric_sample, geometric_original, word_original]
  exact actual

/-- The initial occurrence retains the exact original phase-half and reference-half head values. -/
private theorem initial_heads (corner : Corner Octahedron.owner) (position : corner.position.val = 1) :
    head corner 0 = Sources.Phase.head (Cells.quadrant corner.face) (halfIndex 0) ∧
    head corner 1 = Weights.referenceHead
      (sector (Cells.quadrant corner.face) corner.position) corner.position := by
  have selected : corner.position = 1 := Fin.ext position
  constructor
  · dsimp only [head, Sources.Phase.head]
    rewrite [selected]
    rfl
  · dsimp only [head, Weights.referenceHead]
    have other : corner.position.val ≠ 0 := by omega0
    rewrite [ite_eq_right other]
    dsimp only [referenceHalf]
    rewrite [ite_eq_left position]
    rfl

/-- The terminal occurrence retains the exact original reference-half and complementary phase-half heads. -/
private theorem terminal_heads (corner : Corner Octahedron.owner) (position : corner.position.val = 2) :
    head corner 0 = Weights.referenceHead
      (sector (Cells.quadrant corner.face) corner.position) corner.position ∧
    head corner 1 = Sources.Phase.head (Cells.quadrant corner.face) (halfIndex 1) := by
  have selected : corner.position = 2 := Fin.ext position
  constructor
  · dsimp only [head, Weights.referenceHead]
    have other : corner.position.val ≠ 0 := by omega0
    have middle : corner.position.val ≠ 1 := by omega0
    rewrite [ite_eq_right other]
    dsimp only [referenceHalf]
    rewrite [ite_eq_right middle]
    rfl
  · dsimp only [head, Sources.Phase.head]
    rewrite [selected]
    rfl

/-- The physical unit head compares with the same saved half-word through its two original completed controllers.

The first factor is the stored physical-to-canonical comparison; the second
is the original canonical-to-half-word comparison. No hidden head/geometric
factor or Chain output constructor is rerun. This head interpretation stays
distinct from the newly derived geometric sample bound.
-/
public def meaning (corner : Corner Octahedron.owner) :
    NamedEquivalent (UnitSources.head corner).name (output corner).name :=
  ((physical_unit_meanings.get corner.face).get corner.position).trans
    (ReferenceHalves.Sources.meanings.get (sector (Cells.quadrant corner.face) corner.position))

/-- The complete adopted meaning retains both actual saved controller values and their original association. -/
private theorem meaning_original (corner : Corner Octahedron.owner) : meaning corner =
    ((physical_unit_meanings.get corner.face).get corner.position).trans
      (ReferenceHalves.Sources.meanings.get (sector (Cells.quadrant corner.face) corner.position)) := rfl

/-- The same controller adoption preserves the full request result, starts and tolerance. -/
private theorem compare_original (corner : Corner Octahedron.owner) (first last : Nat)
    (target : Rational) (positive : 0 < target) :
    (meaning corner).compare first last target positive =
      (((physical_unit_meanings.get corner.face).get corner.position).trans
        (ReferenceHalves.Sources.meanings.get
          (sector (Cells.quadrant corner.face) corner.position))).compare first last target positive := rfl

section PhysicalCells

open Purelib.Geometry.Rational.Polygon
open Purelib.Geometry.Rational.Polygon.Turning (Realization Segment)
open Purelib.Geometry.Rational.Polygon.Turning.Realization renaming Sources → OriginalSources
open Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement renaming Sources → SignedSources
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial (CellPrograms)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Reference.Seams.Links
open QuotientTrace.Sources.Radial
open ReferenceHalves.Sources

/-- Each original half coefficient reads its genuine physical subpiece under the saved positive homography.

The two endpoint clearings, constant frame factor and formal weighted
segment law retain the complete physical coefficient and its signed
parameter speed. Both source programmes remain unchanged.
-/
private theorem half_physical_coefficient (corner : Corner Octahedron.owner)
    (nonradial : corner.position.val ≠ 0) (index : Fin 2) (time : Rational)
    (inside : 0 ≤ time ∧ time ≤ 1) :
    (Line.turningExpression (halfFirst index) (halfLast index) 1 0 1).eval ⟨time, 0⟩ =
      (UnitSources.expression corner).eval ⟨map corner index time, 0⟩ *
        (⟨tangent corner index time, 0⟩ : Canonical) := by
  have actualMap := map_inside corner index time inside
  have chain := Line.turningExpression_weighted_eval
    (halfFirst index) (halfLast index) (first corner index) (last corner index)
    (weights corner index).1 (weights corner index).2 (factor corner)
    (endpoints_weighted corner nonradial index).1 (endpoints_weighted corner nonradial index).2
    (matrix corner index) rfl (by decide) (factor_nonzero corner) time
    (half_defined index time) actualMap.1 (nonzero corner index _ actualMap.2)
  have interval := interval_table corner index (Parameter.value (matrix corner index) time) actualMap.2
  have within := interval_inside corner index _ actualMap.2
  have original := Cuts.coefficient corner (lower corner index) (upper corner index)
    (Parameter.value (matrix corner index) time) within.1 within.2
  exact chain.trans ((congrArg (fun value : Canonical => value *
    (⟨Parameter.derivative (matrix corner index) time, 0⟩ : Canonical))
      (interval.symm.trans original)).trans (scalar_product _ _ _))

/-- The original first-half table is the actual closed canonical half with its retained span factor. -/
private theorem canonical_first_half (time : Rational) :
    (Realized.Canonical.canonical.preparations.get 0).turningCoefficient 1
        ((0 : Rational) + (1 / 2 - 0) * time) * (⟨1 / 2 - 0, 0⟩ : Canonical) =
      (Line.turningExpression (halfFirst 0) (halfLast 0) 1 0 1).eval ⟨time, 0⟩ := by
  have same := (Realized.Canonical.canonical.preparations.get 0).turningCoefficient_restrict
    0 (1 / 2) 1 time
  have endpoints := half_bounds 0
  let prepared := (ReferenceHalves.Sources.pieces.get 0).get (halfIndex 0)
  have actual := prepared.turningCoefficient_congr
    ((Realized.Canonical.canonical.preparations.get 0).restrict 0 (1 / 2))
    rfl
    (by rewrite [endpoints.1, ite_eq_left (show (0 : Fin 2).val = 0 from rfl)]; ring1)
    (by rewrite [endpoints.2, ite_eq_left (show (0 : Fin 2).val = 0 from rfl)]; ring1) 1 time
  have argument : (0 : Rational) + (1 - 0) * time = time := by ring1
  have norm : ((halfPreparations.get 0).position 1 (0 + (1 - 0) * time)).norm ≠ 0 := by
    rewrite [argument]
    exact (Pair.norm_pos (by decide) _ (firstHalf_nonzero time)).ne'
  have table := Line.turningExpression_coefficient
    (Line.segment (halfFirst 0) (halfLast 0)) (halfFirst 0) (halfLast 0) rfl
    (halfPreparations.get 0) 1 (Line.turningExpression (halfFirst 0) (halfLast 0) 1 0 1) rfl time norm
  exact same.symm.trans (actual.symm.trans ((half_coefficient 0 time).symm.trans table.symm))

/-- A supplied nominal cell preparation reads the same physical native subpiece at its actual cell parameter.

The original row preparation and weighted reference cache are retained.
The actual cell may be traversed in either direction: its span enters
both the homography derivative and the physical coefficient factor.
-/
private theorem last_cell_coefficient (corner : Corner Octahedron.owner)
    (position : corner.position.val = 2) {base : Direction 1}
    (segment : Segment base (common.corner corner)) (source : Segment.Sources segment)
    (reference : Prepared (referenceLine base corner.position) 0 1)
    (rowMatrix : Matrix2 Rational)
    (rowOriginal : rowMatrix = Parameter.endpointWeights 1 (Rows.terminalWeight base corner.position))
    {start stop : Rational} (piece : Prepared source.curve start stop) (time : Rational)
    (inside : 0 ≤ start + (stop - start) * time ∧ start + (stop - start) * time ≤ 1) :
    piece.turningCoefficient 1 time =
      (UnitSources.expression corner).eval
        ⟨map corner 0 (Parameter.value rowMatrix (start + (stop - start) * time)), 0⟩ *
      (⟨tangent corner 0 (Parameter.value rowMatrix (start + (stop - start) * time)) *
        (Parameter.derivative rowMatrix (start + (stop - start) * time) * (stop - start)), 0⟩ : Canonical) := by
  have nonradial : corner.position.val ≠ 0 := by omega0
  have positive := Parameter.endpointWeights_positive 1 (Rows.terminalWeight base corner.position)
    (start + (stop - start) * time) (by decide) (Rows.terminalWeight_positive base corner.position) inside
  have domain : Parameter.denominator rowMatrix (start + (stop - start) * time) ≠ 0 := by
    rewrite [rowOriginal]
    exact positive.ne'
  have within : 0 ≤ Parameter.value rowMatrix (start + (stop - start) * time) ∧
      Parameter.value rowMatrix (start + (stop - start) * time) ≤ 1 := by
    rewrite [rowOriginal]
    exact Parameter.endpointWeights_inside _ _ _ (by decide)
      (Rows.terminalWeight_positive base corner.position) inside
  have nominal := based_interval_coefficient corner segment source reference rowMatrix rowOriginal piece time domain
  have size : endpoint corner.position = 1 / 2 := by
    dsimp only [endpoint]
    rewrite [ite_eq_right nonradial]
    rfl
  rewrite [size] at nominal
  have half := canonical_first_half (Parameter.value rowMatrix (start + (stop - start) * time))
  have physical := half_physical_coefficient corner nonradial 0
    (Parameter.value rowMatrix (start + (stop - start) * time)) within
  have split (coefficient : Canonical) (span speed width : Rational) :
      coefficient * (⟨(span * speed) * width, 0⟩ : Canonical) =
        (coefficient * ⟨span, 0⟩) * ⟨speed * width, 0⟩ := by
    rewrite [scalar_product]
    apply congrArg (fun factor : Rational => coefficient * (⟨factor, 0⟩ : Canonical))
    ring1
  have factor := split
    ((Realized.Canonical.canonical.preparations.get 0).turningCoefficient 1
      (0 + (1 / 2 - 0) * Parameter.value rowMatrix (start + (stop - start) * time)))
    (1 / 2 - 0) (Parameter.derivative rowMatrix (start + (stop - start) * time)) (stop - start)
  exact nominal.trans (factor.trans ((congrArg (fun coefficient : Canonical => coefficient *
    (⟨Parameter.derivative rowMatrix (start + (stop - start) * time) * (stop - start), 0⟩ : Canonical))
      (half.trans physical)).trans (scalar_product _ _ _)))

/-- The same retained observation curve is the original bounded row curve. -/
private theorem observation_curve {base : Direction 1} {entries : List (Corner Octahedron.owner)}
    {original : Realization common.positive common.corner base entries}
    (actual : SignedSources.Original true original) (row : Fin entries.length) :
    actual.observation.chords.curves row = (OriginalSources.segment original actual.sources row).curve :=
  (actual.observation.chords.curves_eq row).trans
    (OriginalSources.segment_curve original actual.sources row).symm

/-- A cast of a supplied cell preparation changes only its exact original curve index. -/
private theorem cell_cast_coefficient {curve other : RationalCurve}
    {start stop : Rational} (piece : Prepared curve start stop) (same : curve = other) (time : Rational) :
    (piece.cast same).turningCoefficient 1 time = piece.turningCoefficient 1 time := by
  cases same
  rfl

/-- The actual old bounded cell interval remains in its same original closed unit domain. -/
private theorem observation_cell_inside {base : Direction 1} {entries : List (Corner Octahedron.owner)}
    {original : Realization common.positive common.corner base entries}
    (actual : SignedSources.Original true original) (row : Fin entries.length)
    (cell : Fin (actual.observation.chords.partitions.get row).count) (time : Rational)
    (inside : 0 ≤ time ∧ time ≤ 1) :
    let interval := Line.Radial.cellAt (actual.observation.chords.partitions.get row) cell
    0 ≤ interval.lower + (interval.upper - interval.lower) * time ∧
      interval.lower + (interval.upper - interval.lower) * time ≤ 1 := by
  let partition := actual.observation.chords.partitions.get row
  let interval := Line.Radial.cellAt partition cell
  have bounds := partition.interval_bounds (Line.Radial.cellAt_mem partition cell)
  have first : 0 ≤ interval.lower ∧ interval.lower ≤ 1 := ⟨bounds.1, interval.ordered.le.trans bounds.2⟩
  have last : 0 ≤ interval.upper ∧ interval.upper ≤ 1 := ⟨bounds.1.trans interval.ordered.le, bounds.2⟩
  have result := Box.coordinate_between first last inside
  have order : interval.lower + time * (interval.upper - interval.lower) =
      interval.lower + (interval.upper - interval.lower) * time := by ring1
  rewrite [order] at result
  exact result

/-- A negative original cell reads the true physical native coefficient with its swapped interval and sign.

The bounded row and cell belong to the supplied original signed source
observation. Its swapped preparation and reversed programme stay retained;
the physical native map uses the same row endpoint weights and corner
piece matrix. The complementary phase half is a separate operand.
-/
private theorem negative_cell_coefficient {base : Direction 1} {entries : List (Corner Octahedron.owner)}
    {original : Realization common.positive common.corner base entries}
    (actual : SignedSources.Original true original) (row : Fin entries.length)
    (cell : Fin (actual.observation.chords.partitions.get row).count)
    (position : (entries[row.val]'row.isLt).position.val = 2)
    (cached : Weights.OriginalRow original actual.sources row) (time : Rational)
    (inside : 0 ≤ time ∧ time ≤ 1) :
    let corner := entries[row.val]'row.isLt
    let interval := Line.Radial.cellAt (actual.observation.chords.partitions.get row) cell
    let parameter :=  interval.upper + (interval.lower - interval.upper) * time
    actual.coefficient ⟨row, cell⟩ time =
      (UnitSources.expression corner).eval ⟨map corner 0 (Parameter.value cached.matrix parameter), 0⟩ *
        (⟨tangent corner 0 (Parameter.value cached.matrix parameter) *
          (Parameter.derivative cached.matrix parameter * (interval.lower - interval.upper)), 0⟩ : Canonical) := by
  let interval := Line.Radial.cellAt (actual.observation.chords.partitions.get row) cell
  have reversedInside : 0 ≤ 1 - time ∧ 1 - time ≤ 1 :=
    ⟨Arithmetic.sub_nonneg_direct inside.2, (Arithmetic.sub_le_sub_left_direct inside.1 1).trans_eq (by ring1)⟩
  have positive := last_cell_coefficient (entries[row.val]'row.isLt) position
    (Realization.segment original row).2 (OriginalSources.segment original actual.sources row)
    cached.prepared cached.matrix cached.matrix_eq
    (((actual.observation.programRows.physical.get row).get cell).cast (observation_curve actual row))
    (1 - time) (observation_cell_inside actual row cell (1 - time) reversedInside)
  have same := cell_cast_coefficient ((actual.observation.programRows.physical.get row).get cell)
    (observation_curve actual row) (1 - time)
  have reversed := OriginalSources.Observation.Reversed.coefficient_reverse actual.backwards row cell time
  have forward := OriginalSources.Observation.coefficient_apply actual.observation row cell (1 - time)
  have value : interval.lower + (interval.upper - interval.lower) * (1 - time) =
      interval.upper + (interval.lower - interval.upper) * time := by ring1
  have forwardPhysical := forward.trans (same.symm.trans positive)
  have parameterTransport := congrArg (fun parameter : Rational =>
    (UnitSources.expression (entries[row.val]'row.isLt)).eval
      ⟨map (entries[row.val]'row.isLt) 0 (Parameter.value cached.matrix parameter), 0⟩ *
      (⟨tangent (entries[row.val]'row.isLt) 0 (Parameter.value cached.matrix parameter) *
        (Parameter.derivative cached.matrix parameter * (interval.upper - interval.lower)), 0⟩ : Canonical)) value
  have sign (coefficient : Canonical) (speed derivative lower upper : Rational) :
      -(coefficient * (⟨speed * (derivative * (upper - lower)), 0⟩ : Canonical)) =
        coefficient * ⟨speed * (derivative * (lower - upper)), 0⟩ := by
    apply Basic.ext <;> dsimp only [Basic.neg_re, Basic.neg_im, Basic.mul_re, Basic.mul_im] <;> ring1
  have negated := congrArg (fun coefficient : Canonical => -coefficient)
    (forwardPhysical.trans parameterTransport)
  have signed := sign
    ((UnitSources.expression (entries[row.val]'row.isLt)).eval
      ⟨map (entries[row.val]'row.isLt) 0 (Parameter.value cached.matrix
        (interval.upper + (interval.lower - interval.upper) * time)), 0⟩)
    (tangent (entries[row.val]'row.isLt) 0 (Parameter.value cached.matrix
      (interval.upper + (interval.lower - interval.upper) * time)))
    (Parameter.derivative cached.matrix (interval.upper + (interval.lower - interval.upper) * time))
    interval.lower interval.upper
  exact reversed.trans (negated.trans signed)

/-- The exact retained negative programme admits its physical native pullback with both original cell bounds. -/
private def NegativeCellAdmission {base : Direction 1} {entries : List (Corner Octahedron.owner)}
    {original : Realization common.positive common.corner base entries}
    (actual : SignedSources.Original true original) (row : Fin entries.length)
    (cell : Fin (actual.observation.chords.partitions.get row).count)
    (cached : Weights.OriginalRow original actual.sources row) : Prop :=
    (actual.program ⟨row, cell⟩).Admits (fun time =>
      let corner := entries[row.val]'row.isLt
      let interval := Line.Radial.cellAt (actual.observation.chords.partitions.get row) cell
      let parameter :=  interval.upper + (interval.lower - interval.upper) * time
      (UnitSources.expression corner).eval ⟨map corner 0 (Parameter.value cached.matrix parameter), 0⟩ *
        (⟨tangent corner 0 (Parameter.value cached.matrix parameter) *
          (Parameter.derivative cached.matrix parameter * (interval.lower - interval.upper)), 0⟩ : Canonical))

/-- The original reversed cell programme admits that same physical native pullback without any new source cache. -/
private theorem negative_cell_admitted {base : Direction 1} {entries : List (Corner Octahedron.owner)}
    {original : Realization common.positive common.corner base entries}
    (actual : SignedSources.Original true original) (row : Fin entries.length)
    (cell : Fin (actual.observation.chords.partitions.get row).count)
    (position : (entries[row.val]'row.isLt).position.val = 2)
    (cached : Weights.OriginalRow original actual.sources row) :
    NegativeCellAdmission actual row cell cached :=
  (actual.admitted ⟨row, cell⟩).congr (fun time lower upper =>
    negative_cell_coefficient actual row cell position cached time ⟨lower, upper⟩)

/-- A fixed quadratic multiplier preserves the two original affine coordinates. -/
private theorem affine_product_value (factor first last : Pair Rational 1) (time : Rational) :
    (⟨(factor * first).re + time * ((factor * last).re - (factor * first).re),
      (factor * first).im + time * ((factor * last).im - (factor * first).im)⟩ : Pair Rational 1) =
      factor * ⟨first.re + time * (last.re - first.re), first.im + time * (last.im - first.im)⟩ := by
  apply Pair.ext <;> dsimp only [Pair.mul_re, Pair.mul_im] <;> ring1

/-- Cleared endpoint weights preserve the complete affine pair under a fixed quadratic action. -/
private theorem weighted_affine_pair (first last initial terminal factor : Pair Rational 1)
    (beforeWeight afterWeight time image clearing : Rational)
    (before : (1 - image) * clearing = beforeWeight * (1 - time))
    (after : image * clearing = afterWeight * time)
    (firstOriginal : first = Pair.scale beforeWeight (factor * initial))
    (lastOriginal : last = Pair.scale afterWeight (factor * terminal)) :
    (⟨first.re + time * (last.re - first.re), first.im + time * (last.im - first.im)⟩ : Pair Rational 1) =
      Pair.scale clearing
        (factor * ⟨initial.re + image * (terminal.re - initial.re),
          initial.im + image * (terminal.im - initial.im)⟩) := by
  have scalar (a b x y : Rational) (a_eq : a = beforeWeight * x) (b_eq : b = afterWeight * y) :
      a + time * (b - a) = clearing * (x + image * (y - x)) := by
    calc
      _ = x * (beforeWeight * (1 - time)) + y * (afterWeight * time) := by rewrite [a_eq, b_eq]; ring1
      _ = x * ((1 - image) * clearing) + y * (image * clearing) :=
        congrArg₂ (fun p q : Rational => x * p + y * q) before.symm after.symm
      _ = _ := by ring1
  have coordinates :
      (⟨first.re + time * (last.re - first.re), first.im + time * (last.im - first.im)⟩ : Pair Rational 1) =
      Pair.scale clearing
        ⟨(factor * initial).re + image * ((factor * terminal).re - (factor * initial).re),
          (factor * initial).im + image * ((factor * terminal).im - (factor * initial).im)⟩ :=
    Pair.ext (scalar _ _ _ _ (congrArg Pair.re firstOriginal) (congrArg Pair.re lastOriginal))
      (scalar _ _ _ _ (congrArg Pair.im firstOriginal) (congrArg Pair.im lastOriginal))
  exact coordinates.trans (congrArg (Pair.scale clearing) (affine_product_value factor initial terminal image))

/-- The original half affine pair reads its physical subpiece using its actual retained endpoint weights. -/
private theorem physical_half_affine (corner : Corner Octahedron.owner)
    (nonradial : corner.position.val ≠ 0) (index : Fin 2) (time : Rational)
    (inside : 0 ≤ time ∧ time ≤ 1) :
    (⟨(halfFirst index).re + time * ((halfLast index).re - (halfFirst index).re),
      (halfFirst index).im + time * ((halfLast index).im - (halfFirst index).im)⟩ : Pair Rational 1) =
      Pair.scale (Parameter.denominator (matrix corner index) time)
        (factor corner * Path.value (physicalEdge corner) 1 (map corner index time)) := by
  have positive := Parameter.endpointWeights_positive (weights corner index).1 (weights corner index).2
    time (weights_positive corner index).1 (weights_positive corner index).2 inside
  have before := Parameter.endpointWeights_scaled_complement
    (weights corner index).1 (weights corner index).2 time positive.ne'
  have after := Parameter.endpointWeights_scaled_value
    (weights corner index).1 (weights corner index).2 time positive.ne'
  have endpoints := endpoints_weighted corner nonradial index
  have pointOriginal := point corner index (Parameter.value (matrix corner index) time)
  change Path.value (physicalEdge corner) 1 (map corner index time) = _ at pointOriginal
  have affine := weighted_affine_pair
    ⟨(halfFirst index).re, (halfFirst index).im⟩ ⟨(halfLast index).re, (halfLast index).im⟩
    ⟨(first corner index).re, (first corner index).im⟩ ⟨(last corner index).re, (last corner index).im⟩
    (factor corner) (weights corner index).1 (weights corner index).2 time
    (Parameter.value (matrix corner index) time) (Parameter.denominator (matrix corner index) time)
    before after endpoints.1 endpoints.2
  exact affine.trans (congrArg (fun value : Pair Rational 1 =>
    Pair.scale (Parameter.denominator (matrix corner index) time) (factor corner * value)) pointOriginal.symm)

/-- The same supplied normalized half preparation reads its actual affine endpoint coordinates. -/
private theorem half_position (index : Fin 2) (time : Rational) :
    (halfPreparations.get index).position 1 time =
      (⟨(halfFirst index).re + time * ((halfLast index).re - (halfFirst index).re),
        (halfFirst index).im + time * ((halfLast index).im - (halfFirst index).im)⟩ : Pair Rational 1) := by
  change (⟨((Line.segment (halfFirst index) (halfLast index)).point time).re,
    ((Line.segment (halfFirst index) (halfLast index)).point time).im⟩ : Pair Rational 1) = _
  rewrite [Line.segment_point]
  rfl

/-- The retained physical subpiece has the same original half ray with its true positive clearing and fixed frame. -/
private theorem physical_half_ray (corner : Corner Octahedron.owner)
    (nonradial : corner.position.val ≠ 0) (index : Fin 2) (time : Rational)
    (inside : 0 ≤ time ∧ time ≤ 1) :
    0 < Parameter.denominator (matrix corner index) time ∧
      (halfPreparations.get index).position 1 time =
        Pair.scale (Parameter.denominator (matrix corner index) time)
          (factor corner * Path.value (physicalEdge corner) 1 (map corner index time)) :=
  ⟨Parameter.endpointWeights_positive _ _ time
      (weights_positive corner index).1 (weights_positive corner index).2 inside,
    (half_position index time).trans (physical_half_affine corner nonradial index time inside)⟩

/-- The same actual nominal preparation is the fixed based action on its retained normalized reference line. -/
private theorem row_position_product (corner : Corner Octahedron.owner) {base : Direction 1}
    (segment : Segment base (common.corner corner)) (source : Segment.Sources segment)
    (reference : Prepared (referenceLine base corner.position) 0 1) (time : Rational) :
    source.prepared.position 1 time = base.value * reference.position 1 time := by
  let terminal : Pair Rational 1 :=
    ⟨Rows.terminalWeight base corner.position * (phasePoint corner.position).re,
      Rows.terminalWeight base corner.position * (phasePoint corner.position).im⟩
  have first : (⟨(Turning.point base).re, (Turning.point base).im⟩ : Pair Rational 1) =
      base.value * ⟨1, 0⟩ := by
    apply Pair.ext <;> dsimp only [Pair.mul_re, Pair.mul_im, Turning.point] <;> ring1
  have last := product_endpoint corner segment
  have sourcePosition : source.prepared.position 1 time =
      (⟨(Turning.point base).re + time * ((Turning.point segment.product).re - (Turning.point base).re),
        (Turning.point base).im + time * ((Turning.point segment.product).im - (Turning.point base).im)⟩ :
          Pair Rational 1) := by
    change (⟨(source.curve.point time).re, (source.curve.point time).im⟩ : Pair Rational 1) = _
    rewrite [source.curve_original, Line.segment_point]
    rfl
  have referencePosition : reference.position 1 time =
      (⟨1 + time * (terminal.re - 1), 0 + time * (terminal.im - 0)⟩ : Pair Rational 1) := by
    change (⟨((referenceLine base corner.position).point time).re,
      ((referenceLine base corner.position).point time).im⟩ : Pair Rational 1) = _
    rewrite [Line.segment_point]
    rfl
  have endpoints := congrArg₂ (fun first last : Pair Rational 1 =>
    (⟨first.re + time * (last.re - first.re), first.im + time * (last.im - first.im)⟩ : Pair Rational 1))
      first last
  exact sourcePosition.trans (endpoints.trans
    ((affine_product_value base.value ⟨1, 0⟩ terminal time).trans
      (congrArg (fun value : Pair Rational 1 => base.value * value) referencePosition.symm)))

/-- The same retained position is unchanged by a curve-index transport. -/
private theorem cell_cast_position {curve other : RationalCurve}
    {start stop : Rational} (piece : Prepared curve start stop) (same : curve = other) (time : Rational) :
    (piece.cast same).position 1 time = piece.position 1 time := by
  cases same
  rfl

/-- A last-corner reference line is the actual weighted first half with its retained nominal terminal norm. -/
private theorem last_reference_ray (corner : Corner Octahedron.owner)
    (position : corner.position.val = 2) (base : Direction 1)
    (reference : Prepared (referenceLine base corner.position) 0 1)
    (rowMatrix : Matrix2 Rational)
    (rowOriginal : rowMatrix = Parameter.endpointWeights 1 (Rows.terminalWeight base corner.position))
    (time : Rational) (domain : Parameter.denominator rowMatrix time ≠ 0) :
    reference.position 1 time = Pair.scale (Parameter.denominator rowMatrix time)
      ((halfPreparations.get 0).position 1 (Parameter.value rowMatrix time)) := by
  have selected : corner.position = 2 := Fin.ext position
  have phase : phasePoint corner.position = halfLast 0 := by rewrite [selected]; decide
  have curve : referenceLine base corner.position =
      Line.segment ⟨1 * (halfFirst 0).re, 1 * (halfFirst 0).im⟩
        ⟨Rows.terminalWeight base corner.position * (halfLast 0).re,
          Rows.terminalWeight base corner.position * (halfLast 0).im⟩ := by
    change Line.segment (⟨1, 0⟩ : Canonical)
      ⟨Rows.terminalWeight base corner.position * (phasePoint corner.position).re,
        Rows.terminalWeight base corner.position * (phasePoint corner.position).im⟩ = _
    rewrite [phase]
    exact congrArg₂ Line.segment (by apply Basic.ext <;> decide) rfl
  have weighted := Line.weighted_position (parameter := 1) (halfFirst 0) (halfLast 0)
    1 (Rows.terminalWeight base corner.position) (halfPreparations.get 0)
    (reference.cast curve) rowMatrix rowOriginal time domain
  exact (cell_cast_position reference curve time).symm.trans weighted

/-- Positive radial clearings compose without changing either original fixed frame action. -/
private theorem based_clearing (base factor value : Pair Rational 1) (first last : Rational) :
    base * Pair.scale first (Pair.scale last (factor * value)) =
      Pair.scale (first * last) ((base * factor) * value) := by
  apply Pair.ext <;> dsimp only [Pair.scale, Pair.mul_re, Pair.mul_im] <;> ring1

/-- A nominal last-corner source ray is the true physical native ray in its actual constant based frame.

The product of the two original positive denominator clearings is
retained explicitly. Neither a normalization, endpoint anchor, phase
source nor scan is manufactured by this point correspondence.
-/
private theorem last_row_physical_ray (corner : Corner Octahedron.owner)
    (position : corner.position.val = 2) {base : Direction 1}
    (segment : Segment base (common.corner corner)) (source : Segment.Sources segment)
    (reference : Prepared (referenceLine base corner.position) 0 1)
    (rowMatrix : Matrix2 Rational)
    (rowOriginal : rowMatrix = Parameter.endpointWeights 1 (Rows.terminalWeight base corner.position))
    (time : Rational) (inside : 0 ≤ time ∧ time ≤ 1) :
    0 < Parameter.denominator rowMatrix time *
      Parameter.denominator (matrix corner 0) (Parameter.value rowMatrix time) ∧
    source.prepared.position 1 time =
      Pair.scale (Parameter.denominator rowMatrix time *
        Parameter.denominator (matrix corner 0) (Parameter.value rowMatrix time))
        ((base.value * factor corner) * Path.value (physicalEdge corner) 1
          (map corner 0 (Parameter.value rowMatrix time))) := by
  have nonradial : corner.position.val ≠ 0 := by omega0
  have rowPositive : 0 < Parameter.denominator rowMatrix time := by
    rewrite [rowOriginal]
    exact Parameter.endpointWeights_positive _ _ _ (by decide)
      (Rows.terminalWeight_positive base corner.position) inside
  have rowInside : 0 ≤ Parameter.value rowMatrix time ∧ Parameter.value rowMatrix time ≤ 1 := by
    rewrite [rowOriginal]
    exact Parameter.endpointWeights_inside _ _ _ (by decide)
      (Rows.terminalWeight_positive base corner.position) inside
  have half := physical_half_ray corner nonradial 0 (Parameter.value rowMatrix time) rowInside
  have referenceRay := last_reference_ray corner position base reference rowMatrix rowOriginal time rowPositive.ne'
  have physicalReference := referenceRay.trans
    (congrArg (Pair.scale (Parameter.denominator rowMatrix time)) half.2)
  exact ⟨Arithmetic.mul_pos_direct rowPositive half.1,
    (row_position_product corner segment source reference time).trans
      ((congrArg (fun value : Pair Rational 1 => base.value * value) physicalReference).trans
        (based_clearing base.value (factor corner)
          (Path.value (physicalEdge corner) 1 (map corner 0 (Parameter.value rowMatrix time)))
          (Parameter.denominator rowMatrix time)
          (Parameter.denominator (matrix corner 0) (Parameter.value rowMatrix time))))⟩

/-- The negative original cell's physical parameter is closed-domain and retains both exact homography exclusions. -/
private theorem negative_cell_domain {base : Direction 1} {entries : List (Corner Octahedron.owner)}
    {original : Realization common.positive common.corner base entries}
    (actual : SignedSources.Original true original) (row : Fin entries.length)
    (cell : Fin (actual.observation.chords.partitions.get row).count)
    (cached : Weights.OriginalRow original actual.sources row) (time : Rational)
    (inside : 0 ≤ time ∧ time ≤ 1) :
    let corner := entries[row.val]'row.isLt
    let interval := Line.Radial.cellAt (actual.observation.chords.partitions.get row) cell
    let parameter := interval.upper + (interval.lower - interval.upper) * time
    0 < Parameter.denominator cached.matrix parameter ∧
      0 ≤ Parameter.value cached.matrix parameter ∧ Parameter.value cached.matrix parameter ≤ 1 ∧
      0 < Parameter.denominator (matrix corner 0) (Parameter.value cached.matrix parameter) ∧
      0 ≤ map corner 0 (Parameter.value cached.matrix parameter) ∧
      map corner 0 (Parameter.value cached.matrix parameter) ≤ 1 := by
  let interval := Line.Radial.cellAt (actual.observation.chords.partitions.get row) cell
  have reversedInside : 0 ≤ 1 - time ∧ 1 - time ≤ 1 :=
    ⟨Arithmetic.sub_nonneg_direct inside.2,
      (Arithmetic.sub_le_sub_left_direct inside.1 1).trans_eq (by ring1)⟩
  have within := observation_cell_inside actual row cell (1 - time) reversedInside
  have parameter : interval.lower + (interval.upper - interval.lower) * (1 - time) =
      interval.upper + (interval.lower - interval.upper) * time := by ring1
  change 0 ≤ interval.lower + (interval.upper - interval.lower) * (1 - time) ∧
    interval.lower + (interval.upper - interval.lower) * (1 - time) ≤ 1 at within
  rewrite [parameter] at within
  have rowPositive : 0 < Parameter.denominator cached.matrix
      (interval.upper + (interval.lower - interval.upper) * time) := by
    rewrite [cached.matrix_eq]
    exact Parameter.endpointWeights_positive _ _ _ (by decide)
      (Rows.terminalWeight_positive (Realization.segment original row).1 (entries[row.val]'row.isLt).position) within
  have rowInside : 0 ≤ Parameter.value cached.matrix
      (interval.upper + (interval.lower - interval.upper) * time) ∧
      Parameter.value cached.matrix (interval.upper + (interval.lower - interval.upper) * time) ≤ 1 := by
    rewrite [cached.matrix_eq]
    exact Parameter.endpointWeights_inside _ _ _ (by decide)
      (Rows.terminalWeight_positive (Realization.segment original row).1 (entries[row.val]'row.isLt).position) within
  have piecePositive := Parameter.endpointWeights_positive _ _ _
    (weights_positive (entries[row.val]'row.isLt) 0).1 (weights_positive (entries[row.val]'row.isLt) 0).2 rowInside
  have pieceInside := map_inside (entries[row.val]'row.isLt) 0 _ rowInside
  have physicalInside := interval_inside (entries[row.val]'row.isLt) 0 _ pieceInside.2
  exact ⟨rowPositive, rowInside.1, rowInside.2, piecePositive, physicalInside⟩

/-- The actual reversed cell parameter starts at its old upper endpoint and ends at its old lower endpoint. -/
private theorem negative_cell_endpoints {base : Direction 1} {entries : List (Corner Octahedron.owner)}
    {original : Realization common.positive common.corner base entries}
    (actual : SignedSources.Original true original) (row : Fin entries.length)
    (cell : Fin (actual.observation.chords.partitions.get row).count)
    (cached : Weights.OriginalRow original actual.sources row) :
    let corner := entries[row.val]'row.isLt
    let interval := Line.Radial.cellAt (actual.observation.chords.partitions.get row) cell
    map corner 0 (Parameter.value cached.matrix (interval.upper + (interval.lower - interval.upper) * 0)) =
      map corner 0 (Parameter.value cached.matrix interval.upper) ∧
    map corner 0 (Parameter.value cached.matrix (interval.upper + (interval.lower - interval.upper) * 1)) =
      map corner 0 (Parameter.value cached.matrix interval.lower) := by
  constructor
  · apply congrArg (fun parameter => map _ 0 (Parameter.value cached.matrix parameter))
    ring1
  · apply congrArg (fun parameter => map _ 0 (Parameter.value cached.matrix parameter))
    ring1

/-- The exact negative cell ray keeps its swapped preparation, based factor and both denominator clearings. -/
private def NegativeCellRay {base : Direction 1} {entries : List (Corner Octahedron.owner)}
    {original : Realization common.positive common.corner base entries}
    (actual : SignedSources.Original true original) (row : Fin entries.length)
    (cell : Fin (actual.observation.chords.partitions.get row).count)
    (cached : Weights.OriginalRow original actual.sources row) (time : Rational) : Prop :=
  let corner := entries[row.val]'row.isLt
  let interval := Line.Radial.cellAt (actual.observation.chords.partitions.get row) cell
  let parameter := interval.upper + (interval.lower - interval.upper) * time
  let scale := Parameter.denominator cached.matrix parameter *
    Parameter.denominator (matrix corner 0) (Parameter.value cached.matrix parameter)
  0 < scale ∧ ((actual.backwards.physical.get row).get cell).position 1 parameter =
    Pair.scale scale (((Realization.segment original row).1.value * factor corner) *
      Path.value (physicalEdge corner) 1 (map corner 0 (Parameter.value cached.matrix parameter)))

/-- The actual negative cell has the same true physical native ray throughout its closed interval.

The prepared position is evaluated at its genuine descending global
parameter. In particular the two closed endpoints retain the old upper
and lower readings in that order, while the constant based frame factor
and varying positive radial multiplier remain explicit.
-/
private theorem negative_cell_ray {base : Direction 1} {entries : List (Corner Octahedron.owner)}
    {original : Realization common.positive common.corner base entries}
    (actual : SignedSources.Original true original) (row : Fin entries.length)
    (cell : Fin (actual.observation.chords.partitions.get row).count)
    (position : (entries[row.val]'row.isLt).position.val = 2)
    (cached : Weights.OriginalRow original actual.sources row) (time : Rational)
    (inside : 0 ≤ time ∧ time ≤ 1) : NegativeCellRay actual row cell cached time := by
  let interval := Line.Radial.cellAt (actual.observation.chords.partitions.get row) cell
  let parameter := interval.upper + (interval.lower - interval.upper) * time
  have reverseInside : 0 ≤ 1 - time ∧ 1 - time ≤ 1 :=
    ⟨Arithmetic.sub_nonneg_direct inside.2,
      (Arithmetic.sub_le_sub_left_direct inside.1 1).trans_eq (by ring1)⟩
  have within := observation_cell_inside actual row cell (1 - time) reverseInside
  have order : interval.lower + (interval.upper - interval.lower) * (1 - time) = parameter := by
    dsimp only [parameter]
    ring1
  change 0 ≤ interval.lower + (interval.upper - interval.lower) * (1 - time) ∧
    interval.lower + (interval.upper - interval.lower) * (1 - time) ≤ 1 at within
  rewrite [order] at within
  have ray := last_row_physical_ray (entries[row.val]'row.isLt) position
    (Realization.segment original row).2 (OriginalSources.segment original actual.sources row)
    cached.prepared cached.matrix cached.matrix_eq parameter within
  have same : ((actual.backwards.physical.get row).get cell).position 1 parameter =
      (OriginalSources.segment original actual.sources row).prepared.position 1 parameter :=
    congrArg (fun curve : RationalCurve =>
      (⟨(curve.point parameter).re, (curve.point parameter).im⟩ : Pair Rational 1)) (observation_curve actual row)
  exact ⟨ray.1, same.trans ray.2⟩

/-- The complementary last-corner programme remains the same original phase half with its own physical admission. -/
private theorem last_complementary_admitted (corner : Corner Octahedron.owner)
    (position : corner.position.val = 2) :
    program corner 1 = Phase.program (Cells.quadrant corner.face) (halfIndex 1) ∧
      (program corner 1).Admits (fun time =>
        (UnitSources.expression corner).eval ⟨map corner 1 time, 0⟩ * (⟨tangent corner 1 time, 0⟩ : Canonical)) :=
  ⟨(terminal_owners corner position).2, admitted corner (by omega0) 1⟩

open Reference.Seams.Links.Based.Boundary

/-- The actual negative star leaf adopts its physical native cell meaning through the same saved row cache. -/
private theorem selected_negative_admitted (vertex : Fin 6)
    (index : ((Selected.banks.get vertex).cornersLeaf.2).Index)
    (position : let path := (Octahedron.surface.links vertex).closedPath (Links.closed vertex)
      (path.targets[index.1.val]'index.1.isLt).position.val = 2) :
    NegativeCellAdmission (Selected.banks.get vertex).cornersLeaf.2 index.1 index.2
      ((Selected.Weighted.completed.get vertex).2.rows.get index.1) :=
  negative_cell_admitted (original := (Selected.banks.get vertex).cornersLeaf.1.val)
    (Selected.banks.get vertex).cornersLeaf.2 index.1 index.2 position
    ((Selected.Weighted.completed.get vertex).2.rows.get index.1)

/-- The selected negative star source carries its full physical ray readback at every bounded cell parameter. -/
private theorem selected_negative_ray (vertex : Fin 6)
    (index : ((Selected.banks.get vertex).cornersLeaf.2).Index)
    (position : let path := (Octahedron.surface.links vertex).closedPath (Links.closed vertex)
      (path.targets[index.1.val]'index.1.isLt).position.val = 2)
    (time : Rational) (inside : 0 ≤ time ∧ time ≤ 1) :
    NegativeCellRay (Selected.banks.get vertex).cornersLeaf.2 index.1 index.2
      ((Selected.Weighted.completed.get vertex).2.rows.get index.1) time :=
  negative_cell_ray (original := (Selected.banks.get vertex).cornersLeaf.1.val)
    (Selected.banks.get vertex).cornersLeaf.2 index.1 index.2 position
    ((Selected.Weighted.completed.get vertex).2.rows.get index.1) time inside

/-- Both original reversed cell endpoints retain their actual framed physical rays and positive clearings. -/
private theorem selected_negative_endpoint_rays (vertex : Fin 6)
    (index : ((Selected.banks.get vertex).cornersLeaf.2).Index)
    (position : let path := (Octahedron.surface.links vertex).closedPath (Links.closed vertex)
      (path.targets[index.1.val]'index.1.isLt).position.val = 2) :
    NegativeCellRay (Selected.banks.get vertex).cornersLeaf.2 index.1 index.2
        ((Selected.Weighted.completed.get vertex).2.rows.get index.1) 0 ∧
      NegativeCellRay (Selected.banks.get vertex).cornersLeaf.2 index.1 index.2
        ((Selected.Weighted.completed.get vertex).2.rows.get index.1) 1 :=
  ⟨selected_negative_ray vertex index position 0 ⟨by decide, by decide⟩,
    selected_negative_ray vertex index position 1 ⟨by decide, by decide⟩⟩

/-- The same actual selected corner keeps its complementary phase programme and physical admission separately. -/
private theorem selected_complementary_admitted (vertex : Fin 6)
    (index : ((Selected.banks.get vertex).cornersLeaf.2).Index)
    (position : let path := (Octahedron.surface.links vertex).closedPath (Links.closed vertex)
      (path.targets[index.1.val]'index.1.isLt).position.val = 2) :
    let path := (Octahedron.surface.links vertex).closedPath (Links.closed vertex)
    let corner := path.targets[index.1.val]'index.1.isLt
    program corner 1 = Phase.program (Cells.quadrant corner.face) (halfIndex 1) ∧
      (program corner 1).Admits (fun time =>
        (UnitSources.expression corner).eval ⟨map corner 1 time, 0⟩ * (⟨tangent corner 1 time, 0⟩ : Canonical)) :=
  last_complementary_admitted _ position

/-- Retain the genuinely missing inverse half parameter once from the original saved matrix. -/
private def halfInverse : Matrix2 Rational := Weights.halfMatrix.adjugate

/-- The inverse cache is the exact original adjugate construction on the same retained half matrix. -/
private theorem halfInverse_original : halfInverse = Weights.halfMatrix.adjugate := rfl

/-- The retained adjugate has the actual exchanged positive endpoint weights. -/
private theorem halfInverse_weights : halfInverse = Parameter.endpointWeights 2 1 :=
  Parameter.endpointWeights_adjugate 1 2

/-- Applying the same adjugate operation twice recovers the complete original half matrix. -/
private theorem halfInverse_adjugate : halfInverse.adjugate = Weights.halfMatrix := by
  rewrite [halfInverse_weights, Parameter.endpointWeights_adjugate]
  rfl

/-- Both actual half maps have positive denominators, closed unit ranges and positive formal derivatives. -/
private theorem halfInverse_domain (time : Rational) (inside : 0 ≤ time ∧ time ≤ 1) :
    0 < Parameter.denominator halfInverse time ∧
      0 ≤ Parameter.value halfInverse time ∧ Parameter.value halfInverse time ≤ 1 ∧
      0 < Parameter.derivative halfInverse time := by
  rewrite [halfInverse_weights]
  have positive := Parameter.endpointWeights_positive 2 1 time (by decide) (by decide) inside
  have bounded := Parameter.endpointWeights_inside 2 1 time (by decide) (by decide) inside
  exact ⟨positive, bounded.1, bounded.2,
    Parameter.endpointWeights_derivative_positive 2 1 time (by decide) (by decide) inside⟩

/-- Both retained parameter maps recover their actual original closed unit inputs. -/
private theorem halfInverse_values (time : Rational) (inside : 0 ≤ time ∧ time ≤ 1) :
    Parameter.value Weights.halfMatrix (Parameter.value halfInverse time) = time ∧
      Parameter.value halfInverse (Parameter.value Weights.halfMatrix time) = time := by
  have positive := Parameter.endpointWeights_positive 1 2 time (by decide) (by decide) inside
  have inversePositive := (halfInverse_domain time inside).1
  have determinant : Weights.halfMatrix.determinant ≠ 0 := by
    change (Parameter.endpointWeights 1 2).determinant ≠ 0
    rewrite [Parameter.endpointWeights_determinant]
    decide
  exact ⟨Parameter.value_adjugate Weights.halfMatrix time determinant inversePositive.ne',
    Parameter.adjugate_value Weights.halfMatrix time determinant positive.ne'⟩

/-- The actual nonzero denominator products cancel both retained reciprocal derivative factors. -/
private theorem inverse_derivative_scalar (left right determinant : Rational)
    (leftNonzero : left ≠ 0) (rightNonzero : right ≠ 0) (cleared : left * right = determinant) :
    (determinant / left ^ 2) * (determinant / right ^ 2) = 1 := by
  have first : left ^ 2 ≠ 0 := by
    intro zero
    exact Fraction.Field.mul_ne_zero_direct leftNonzero leftNonzero
      ((show left * left = left ^ 2 by ring1).trans zero)
  have last : right ^ 2 ≠ 0 := by
    intro zero
    exact Fraction.Field.mul_ne_zero_direct rightNonzero rightNonzero
      ((show right * right = right ^ 2 by ring1).trans zero)
  apply Fraction.Field.mul_right_cancel_of_ne (Fraction.Field.mul_ne_zero_direct first last)
  calc
    _ = ((determinant / left ^ 2) * left ^ 2) * ((determinant / right ^ 2) * right ^ 2) := by ring1
    _ = determinant * determinant := by
      rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ first, Fraction.Field.div_mul_cancel_of_ne _ _ last]
      rfl
    _ = (left * right) * (left * right) := congrArg (fun value : Rational => value * value) cleared.symm
    _ = _ := by ring1

/-- The original inverse and forward formal derivatives have exact product one on the same closed unit domain. -/
private theorem halfInverse_derivative (time : Rational) (inside : 0 ≤ time ∧ time ≤ 1) :
    Parameter.derivative Weights.halfMatrix (Parameter.value halfInverse time) *
      Parameter.derivative halfInverse time = 1 := by
  have domain := halfInverse_domain time inside
  have forwardPositive := Parameter.endpointWeights_positive 1 2 (Parameter.value halfInverse time)
    (by decide) (by decide) ⟨domain.2.1, domain.2.2.1⟩
  have relation := Parameter.adjugate_denominator halfInverse time domain.1.ne'
  rewrite [halfInverse_adjugate] at relation
  have cleared : Parameter.denominator Weights.halfMatrix (Parameter.value halfInverse time) *
      Parameter.denominator halfInverse time = Weights.halfMatrix.determinant :=
    (congrArg (fun value : Rational => value * Parameter.denominator halfInverse time) relation).trans
      ((Fraction.Field.div_mul_cancel_of_ne _ _ domain.1.ne').trans
        (Matrix2.determinant_adjugate Weights.halfMatrix))
  change (Weights.halfMatrix.determinant / _ ^ 2) * (halfInverse.determinant / _ ^ 2) = _
  rewrite [show halfInverse.determinant = Weights.halfMatrix.determinant from
    Matrix2.determinant_adjugate Weights.halfMatrix]
  exact inverse_derivative_scalar _ _ _ forwardPositive.ne' domain.1.ne' cleared

/-- Multiplying by the actual inverse derivative recovers the original complete complex coefficient. -/
private theorem inverse_coefficient_scalar (source target : Canonical) (forward backward : Rational)
    (coefficient : target = source * (⟨forward, 0⟩ : Canonical)) (inverse : forward * backward = 1) :
    source = target * (⟨backward, 0⟩ : Canonical) := by
  have scalar (value : Canonical) : value * (⟨1, 0⟩ : Canonical) = value := by
    apply Basic.ext <;> dsimp only [Basic.mul_re, Basic.mul_im] <;> ring1
  exact (scalar source).symm.trans
    ((congrArg (fun factor : Rational => source * (⟨factor, 0⟩ : Canonical)) inverse.symm).trans
      ((scalar_product source forward backward).symm.trans
        (congrArg (fun value : Canonical => value * (⟨backward, 0⟩ : Canonical)) coefficient.symm)))

/-- The same two original half preparations have their true inverse-parameter coefficient correspondence. -/
private theorem halfInverse_coefficient (time : Rational) (inside : 0 ≤ time ∧ time ≤ 1) :
    (halfPreparations.get 0).turningCoefficient 1 time =
      (halfPreparations.get 1).turningCoefficient 1 (Parameter.value halfInverse time) *
        (⟨Parameter.derivative halfInverse time, 0⟩ : Canonical) := by
  have domain := halfInverse_domain time inside
  have forwardPositive := Parameter.endpointWeights_positive 1 2 (Parameter.value halfInverse time)
    (by decide) (by decide) ⟨domain.2.1, domain.2.2.1⟩
  have chain := Line.weighted_coefficient (parameter := 1) (halfFirst 0) (halfLast 0) 1 2
    (halfPreparations.get 0) weightedHalf Weights.halfMatrix rfl common.positive
    (Parameter.value halfInverse time) forwardPositive.ne' (firstHalf_nonzero _)
  have coefficient := (half_product_coefficient (Parameter.value halfInverse time)).trans chain
  have recovered :=  (halfInverse_values time inside).1
  have transported := congrArg (fun value : Rational =>
    (halfPreparations.get 0).turningCoefficient 1 value *
      (⟨Parameter.derivative Weights.halfMatrix (Parameter.value halfInverse time), 0⟩ : Canonical)) recovered
  exact inverse_coefficient_scalar _ _ _ _ (coefficient.trans transported) (halfInverse_derivative time inside)

/-- The retained weighted-half preparation reads its original whole affine point. -/
private theorem weighted_half_position (time : Rational) :
    weightedHalf.position 1 time = (⟨1, time⟩ : Pair Rational 1) := by
  change (⟨((Line.segment (⟨1, 0⟩ : Canonical) ⟨1, 1⟩).point time).re,
    ((Line.segment (⟨1, 0⟩ : Canonical) ⟨1, 1⟩).point time).im⟩ : Pair Rational 1) = _
  rewrite [Line.segment_point]
  apply Pair.ext <;> dsimp only <;> ring1

/-- The actual second half retains its original fixed diagonal action on that same weighted preparation. -/
private theorem second_half_position (time : Rational) :
    (halfPreparations.get 1).position 1 time =
      (⟨1 / 2, 1 / 2⟩ : Pair Rational 1) * weightedHalf.position 1 time := by
  rewrite [half_position, weighted_half_position]
  change (⟨1 / 2 + time * (0 - 1 / 2), 1 / 2 + time * (1 - 1 / 2)⟩ : Pair Rational 1) = _
  apply Pair.ext
  · dsimp only [Pair.mul_re, Pair.mul_im]
    ring1
  · change 1 / 2 + time * (1 - 1 / 2) = (1 / 2 : Rational) * time + 1 / 2 * 1
    have twice : (1 / 2 : Rational) + 1 / 2 = 1 := by decide
    calc
      _ = 1 / 2 + time * ((1 / 2 + 1 / 2) - 1 / 2) :=
        congrArg (fun value : Rational => 1 / 2 + time * (value - 1 / 2)) twice.symm
      _ = _ := by ring1

/-- The actual inverse diagonal factor cancels the same original half-frame action. -/
private theorem inverse_half_action (value : Pair Rational 1) :
    (⟨1, -1⟩ : Pair Rational 1) * ((⟨1 / 2, 1 / 2⟩ : Pair Rational 1) * value) = value := by
  have twice : (1 / 2 : Rational) * 2 = 1 := by decide
  apply Pair.ext
  · change 1 * (1 / 2 * value.re - 1 * (1 / 2) * value.im) -
      1 * (-1) * (1 / 2 * value.im + 1 / 2 * value.re) = value.re
    calc
      _ = (1 / 2 * 2) * value.re := by ring1
      _ = value.re := by rewrite [twice]; ring1
  · change 1 * (1 / 2 * value.im + 1 / 2 * value.re) +
      (-1) * (1 / 2 * value.re - 1 * (1 / 2) * value.im) = value.im
    calc
      _ = (1 / 2 * 2) * value.im := by ring1
      _ = value.im := by rewrite [twice]; ring1

/-- A nonzero original radial factor cancels through its retained reciprocal without choosing a new ray. -/
private theorem reciprocal_scale (scale : Rational) (nonzero : scale ≠ 0) (value : Pair Rational 1) :
    Pair.scale scale⁻¹ (Pair.scale scale value) = value := by
  rewrite [Pair.scale_scale, Fraction.Field.inv_mul_cancel _ nonzero, Pair.scale_one]
  rfl

/-- The original first-half point is the positive inverse-cleared fixed action on the retained second half. -/
private theorem halfInverse_position (time : Rational) (inside : 0 ≤ time ∧ time ≤ 1) :
    (halfPreparations.get 0).position 1 time =
      Pair.scale (Parameter.denominator Weights.halfMatrix (Parameter.value halfInverse time))⁻¹
        ((⟨1, -1⟩ : Pair Rational 1) * (halfPreparations.get 1).position 1 (Parameter.value halfInverse time)) := by
  have domain := halfInverse_domain time inside
  have forwardPositive := Parameter.endpointWeights_positive 1 2 (Parameter.value halfInverse time)
    (by decide) (by decide) ⟨domain.2.1, domain.2.2.1⟩
  have weighted := Line.weighted_position (parameter := 1) (halfFirst 0) (halfLast 0) 1 2
    (halfPreparations.get 0) weightedHalf Weights.halfMatrix rfl (Parameter.value halfInverse time) forwardPositive.ne'
  have recovered :=  (halfInverse_values time inside).1
  have weightedActual := weighted.trans (congrArg (fun value : Rational =>
    Pair.scale (Parameter.denominator Weights.halfMatrix (Parameter.value halfInverse time))
      ((halfPreparations.get 0).position 1 value)) recovered)
  have inverse := congrArg (fun value : Pair Rational 1 => (⟨1, -1⟩ : Pair Rational 1) * value)
    (second_half_position (Parameter.value halfInverse time))
  have restored := inverse.trans (inverse_half_action (weightedHalf.position 1 (Parameter.value halfInverse time)))
  exact (reciprocal_scale _ forwardPositive.ne' ((halfPreparations.get 0).position 1 time)).symm.trans
    (congrArg (Pair.scale (Parameter.denominator Weights.halfMatrix (Parameter.value halfInverse time))⁻¹)
      (restored.trans weightedActual).symm)

/-- Each same saved half preparation reads its own endpoint-unit angular table. -/
private theorem half_table_coefficient (index : Fin 2) (time : Rational) :
    (halfPreparations.get index).turningCoefficient 1 time =
      (Line.turningExpression (halfFirst index) (halfLast index) 1 0 1).eval ⟨time, 0⟩ := by
  have argument : (0 : Rational) + (1 - 0) * time = time := by ring1
  have norm : ((halfPreparations.get index).position 1 (0 + (1 - 0) * time)).norm ≠ 0 := by
    rewrite [argument]
    exact (Pair.norm_pos (by decide) _ (half_nonzero index time)).ne'
  exact (Line.turningExpression_coefficient
    (Line.segment (halfFirst index) (halfLast index)) (halfFirst index) (halfLast index) rfl
    (halfPreparations.get index) 1 (Line.turningExpression (halfFirst index) (halfLast index) 1 0 1)
    rfl time norm).symm

/-- The first-half coefficient maps to the actual first-corner native piece through the retained inverse half map. -/
private theorem first_half_physical_coefficient (corner : Corner Octahedron.owner)
    (position : corner.position.val = 1) (time : Rational) (inside : 0 ≤ time ∧ time ≤ 1) :
    (Line.turningExpression (halfFirst 0) (halfLast 0) 1 0 1).eval ⟨time, 0⟩ =
      (UnitSources.expression corner).eval ⟨map corner 1 (Parameter.value halfInverse time), 0⟩ *
        (⟨tangent corner 1 (Parameter.value halfInverse time) * Parameter.derivative halfInverse time, 0⟩ :
          Canonical) := by
  have nonradial : corner.position.val ≠ 0 := by omega0
  have domain := halfInverse_domain time inside
  have table := half_table_coefficient 1 (Parameter.value halfInverse time)
  have physical := half_physical_coefficient corner nonradial 1 (Parameter.value halfInverse time)
    ⟨domain.2.1, domain.2.2.1⟩
  have transported := (half_table_coefficient 0 time).symm.trans (halfInverse_coefficient time inside)
  exact transported.trans ((congrArg (fun value : Canonical => value *
    (⟨Parameter.derivative halfInverse time, 0⟩ : Canonical)) (table.trans physical)).trans
      (scalar_product _ _ _))
/-- A supplied nominal cell preparation reads the same physical native subpiece at its actual cell parameter.

The original row preparation and weighted reference cache are retained.
The actual cell may be traversed in either direction: its span enters
both the homography derivative and the physical coefficient factor.
-/
private theorem first_cell_coefficient (corner : Corner Octahedron.owner)
    (position : corner.position.val = 1) {base : Direction 1}
    (segment : Segment base (common.corner corner)) (source : Segment.Sources segment)
    (reference : Prepared (referenceLine base corner.position) 0 1)
    (rowMatrix : Matrix2 Rational)
    (rowOriginal : rowMatrix = Parameter.endpointWeights 1 (Rows.terminalWeight base corner.position))
    {start stop : Rational} (piece : Prepared source.curve start stop) (time : Rational)
    (inside : 0 ≤ start + (stop - start) * time ∧ start + (stop - start) * time ≤ 1) :
    piece.turningCoefficient 1 time =
      (UnitSources.expression corner).eval
        ⟨map corner 1 (Parameter.value halfInverse
          (Parameter.value rowMatrix (start + (stop - start) * time))), 0⟩ *
      (⟨(tangent corner 1
        (Parameter.value halfInverse (Parameter.value rowMatrix (start + (stop - start) * time))) *
        Parameter.derivative halfInverse (Parameter.value rowMatrix (start + (stop - start) * time))) *
        (Parameter.derivative rowMatrix (start + (stop - start) * time) * (stop - start)), 0⟩ : Canonical) := by
  have nonradial : corner.position.val ≠ 0 := by omega0
  have positive := Parameter.endpointWeights_positive 1 (Rows.terminalWeight base corner.position)
    (start + (stop - start) * time) (by decide) (Rows.terminalWeight_positive base corner.position) inside
  have domain : Parameter.denominator rowMatrix (start + (stop - start) * time) ≠ 0 := by
    rewrite [rowOriginal]
    exact positive.ne'
  have within : 0 ≤ Parameter.value rowMatrix (start + (stop - start) * time) ∧
      Parameter.value rowMatrix (start + (stop - start) * time) ≤ 1 := by
    rewrite [rowOriginal]
    exact Parameter.endpointWeights_inside _ _ _ (by decide)
      (Rows.terminalWeight_positive base corner.position) inside
  have nominal := based_interval_coefficient corner segment source reference rowMatrix rowOriginal piece time domain
  have size : endpoint corner.position = 1 / 2 := by
    dsimp only [endpoint]
    rewrite [ite_eq_right nonradial]
    rfl
  rewrite [size] at nominal
  have half := canonical_first_half (Parameter.value rowMatrix (start + (stop - start) * time))
  have physical := first_half_physical_coefficient corner position
    (Parameter.value rowMatrix (start + (stop - start) * time)) within
  have split (coefficient : Canonical) (span speed width : Rational) :
      coefficient * (⟨(span * speed) * width, 0⟩ : Canonical) =
        (coefficient * ⟨span, 0⟩) * ⟨speed * width, 0⟩ := by
    rewrite [scalar_product]
    apply congrArg (fun factor : Rational => coefficient * (⟨factor, 0⟩ : Canonical))
    ring1
  have factor := split
    ((Realized.Canonical.canonical.preparations.get 0).turningCoefficient 1
      (0 + (1 / 2 - 0) * Parameter.value rowMatrix (start + (stop - start) * time)))
    (1 / 2 - 0) (Parameter.derivative rowMatrix (start + (stop - start) * time)) (stop - start)
  exact nominal.trans (factor.trans ((congrArg (fun coefficient : Canonical => coefficient *
    (⟨Parameter.derivative rowMatrix (start + (stop - start) * time) * (stop - start), 0⟩ : Canonical))
      (half.trans physical)).trans (scalar_product _ _ _)))

/-- The original swapped cell interval stays in the same closed unit domain. -/
private theorem descending_cell_inside {base : Direction 1} {entries : List (Corner Octahedron.owner)}
    {original : Realization common.positive common.corner base entries}
    (actual : SignedSources.Original true original) (row : Fin entries.length)
    (cell : Fin (actual.observation.chords.partitions.get row).count) (time : Rational)
    (inside : 0 ≤ time ∧ time ≤ 1) :
    let interval := Line.Radial.cellAt (actual.observation.chords.partitions.get row) cell
    0 ≤ interval.upper + (interval.lower - interval.upper) * time ∧
      interval.upper + (interval.lower - interval.upper) * time ≤ 1 := by
  let partition := actual.observation.chords.partitions.get row
  let interval := Line.Radial.cellAt partition cell
  have bounds := partition.interval_bounds (Line.Radial.cellAt_mem partition cell)
  have first : 0 ≤ interval.lower ∧ interval.lower ≤ 1 := ⟨bounds.1, interval.ordered.le.trans bounds.2⟩
  have last : 0 ≤ interval.upper ∧ interval.upper ≤ 1 := ⟨bounds.1.trans interval.ordered.le, bounds.2⟩
  have result := Box.coordinate_between last first inside
  have order : interval.upper + time * (interval.lower - interval.upper) =
      interval.upper + (interval.lower - interval.upper) * time := by ring1
  rewrite [order] at result
  exact result

/-- The original swapped preparation reads the first-corner physical coefficient through the inverse half map. -/
private theorem negative_first_coefficient {base : Direction 1} {entries : List (Corner Octahedron.owner)}
    {original : Realization common.positive common.corner base entries}
    (actual : SignedSources.Original true original) (row : Fin entries.length)
    (cell : Fin (actual.observation.chords.partitions.get row).count)
    (position : (entries[row.val]'row.isLt).position.val = 1)
    (cached : Weights.OriginalRow original actual.sources row) (time : Rational)
    (inside : 0 ≤ time ∧ time ≤ 1) :
    let corner := entries[row.val]'row.isLt
    let interval := Line.Radial.cellAt (actual.observation.chords.partitions.get row) cell
    let parameter := interval.upper + (interval.lower - interval.upper) * time
    let half := Parameter.value cached.matrix parameter
    actual.coefficient ⟨row, cell⟩ time =
      (UnitSources.expression corner).eval ⟨map corner 1 (Parameter.value halfInverse half), 0⟩ *
        (⟨(tangent corner 1 (Parameter.value halfInverse half) * Parameter.derivative halfInverse half) *
          (Parameter.derivative cached.matrix parameter * (interval.lower - interval.upper)), 0⟩ : Canonical) := by
  have coefficient := first_cell_coefficient (entries[row.val]'row.isLt) position
    (Realization.segment original row).2 (OriginalSources.segment original actual.sources row)
    cached.prepared cached.matrix cached.matrix_eq
    (((actual.backwards.physical.get row).get cell).cast (observation_curve actual row))
    time (descending_cell_inside actual row cell time inside)
  have same := cell_cast_coefficient ((actual.backwards.physical.get row).get cell)
    (observation_curve actual row) time
  exact same.symm.trans coefficient

/-- The old negative programme admits its first-corner physical pullback with both original cell bounds. -/
private def NegativeFirstAdmission {base : Direction 1} {entries : List (Corner Octahedron.owner)}
    {original : Realization common.positive common.corner base entries}
    (actual : SignedSources.Original true original) (row : Fin entries.length)
    (cell : Fin (actual.observation.chords.partitions.get row).count)
    (cached : Weights.OriginalRow original actual.sources row) : Prop :=
  (actual.program ⟨row, cell⟩).Admits (fun time =>
    let corner := entries[row.val]'row.isLt
    let interval := Line.Radial.cellAt (actual.observation.chords.partitions.get row) cell
    let parameter := interval.upper + (interval.lower - interval.upper) * time
    let half := Parameter.value cached.matrix parameter
    (UnitSources.expression corner).eval ⟨map corner 1 (Parameter.value halfInverse half), 0⟩ *
      (⟨(tangent corner 1 (Parameter.value halfInverse half) * Parameter.derivative halfInverse half) *
        (Parameter.derivative cached.matrix parameter * (interval.lower - interval.upper)), 0⟩ : Canonical))

/-- The same old reversed programme receives its physical meaning from the actual swapped preparation. -/
private theorem negative_first_admitted {base : Direction 1} {entries : List (Corner Octahedron.owner)}
    {original : Realization common.positive common.corner base entries}
    (actual : SignedSources.Original true original) (row : Fin entries.length)
    (cell : Fin (actual.observation.chords.partitions.get row).count)
    (position : (entries[row.val]'row.isLt).position.val = 1)
    (cached : Weights.OriginalRow original actual.sources row) : NegativeFirstAdmission actual row cell cached :=
  (actual.admitted ⟨row, cell⟩).congr (fun time lower upper =>
    negative_first_coefficient actual row cell position cached time ⟨lower, upper⟩)
/-- A last-corner reference line is the actual weighted first half with its retained nominal terminal norm. -/
private theorem first_reference_ray (corner : Corner Octahedron.owner)
    (position : corner.position.val = 1) (base : Direction 1)
    (reference : Prepared (referenceLine base corner.position) 0 1)
    (rowMatrix : Matrix2 Rational)
    (rowOriginal : rowMatrix = Parameter.endpointWeights 1 (Rows.terminalWeight base corner.position))
    (time : Rational) (domain : Parameter.denominator rowMatrix time ≠ 0) :
    reference.position 1 time = Pair.scale (Parameter.denominator rowMatrix time)
      ((halfPreparations.get 0).position 1 (Parameter.value rowMatrix time)) := by
  have selected : corner.position = 1 := Fin.ext position
  have phase : phasePoint corner.position = halfLast 0 := by rewrite [selected]; decide
  have curve : referenceLine base corner.position =
      Line.segment ⟨1 * (halfFirst 0).re, 1 * (halfFirst 0).im⟩
        ⟨Rows.terminalWeight base corner.position * (halfLast 0).re,
          Rows.terminalWeight base corner.position * (halfLast 0).im⟩ := by
    change Line.segment (⟨1, 0⟩ : Canonical)
      ⟨Rows.terminalWeight base corner.position * (phasePoint corner.position).re,
        Rows.terminalWeight base corner.position * (phasePoint corner.position).im⟩ = _
    rewrite [phase]
    exact congrArg₂ Line.segment (by apply Basic.ext <;> decide) rfl
  have weighted := Line.weighted_position (parameter := 1) (halfFirst 0) (halfLast 0)
    1 (Rows.terminalWeight base corner.position) (halfPreparations.get 0)
    (reference.cast curve) rowMatrix rowOriginal time domain
  exact (cell_cast_position reference curve time).symm.trans weighted

/-- The three original positive clearings preserve both fixed half-frame factors in the based action. -/
private theorem first_based_clearing (base factor value : Pair Rational 1) (row inverse half : Rational) :
    base * Pair.scale row (Pair.scale inverse ((⟨1, -1⟩ : Pair Rational 1) * Pair.scale half (factor * value))) =
      Pair.scale (row * inverse * half) (((base * (⟨1, -1⟩ : Pair Rational 1)) * factor) * value) := by
  apply Pair.ext <;> dsimp only [Pair.scale, Pair.mul_re, Pair.mul_im] <;> ring1

/-- The first-corner nominal ray keeps its true physical native point and the actual inverse diagonal frame factor. -/
private theorem first_row_physical_ray (corner : Corner Octahedron.owner)
    (position : corner.position.val = 1) {base : Direction 1}
    (segment : Segment base (common.corner corner)) (source : Segment.Sources segment)
    (reference : Prepared (referenceLine base corner.position) 0 1)
    (rowMatrix : Matrix2 Rational)
    (rowOriginal : rowMatrix = Parameter.endpointWeights 1 (Rows.terminalWeight base corner.position))
    (time : Rational) (inside : 0 ≤ time ∧ time ≤ 1) :
    let half := Parameter.value rowMatrix time
    let restored := Parameter.value halfInverse half
    let scale := Parameter.denominator rowMatrix time *
      (Parameter.denominator Weights.halfMatrix restored)⁻¹ * Parameter.denominator (matrix corner 1) restored
    0 < scale ∧ source.prepared.position 1 time = Pair.scale scale
      (((base.value * (⟨1, -1⟩ : Pair Rational 1)) * factor corner) *
        Path.value (physicalEdge corner) 1 (map corner 1 restored)) := by
  have nonradial : corner.position.val ≠ 0 := by omega0
  have rowPositive : 0 < Parameter.denominator rowMatrix time := by
    rewrite [rowOriginal]
    exact Parameter.endpointWeights_positive _ _ _ (by decide)
      (Rows.terminalWeight_positive base corner.position) inside
  have rowInside : 0 ≤ Parameter.value rowMatrix time ∧ Parameter.value rowMatrix time ≤ 1 := by
    rewrite [rowOriginal]
    exact Parameter.endpointWeights_inside _ _ _ (by decide)
      (Rows.terminalWeight_positive base corner.position) inside
  have inverseDomain := halfInverse_domain (Parameter.value rowMatrix time) rowInside
  have inverseInside : 0 ≤ Parameter.value halfInverse (Parameter.value rowMatrix time) ∧
      Parameter.value halfInverse (Parameter.value rowMatrix time) ≤ 1 :=
    ⟨inverseDomain.2.1, inverseDomain.2.2.1⟩
  have forwardPositive := Parameter.endpointWeights_positive 1 2 _ (by decide) (by decide) inverseInside
  have native := physical_half_ray corner nonradial 1 _ inverseInside
  have ref := first_reference_ray corner position base reference rowMatrix rowOriginal time rowPositive.ne'
  have restored := halfInverse_position (Parameter.value rowMatrix time) rowInside
  have physicalHalf := restored.trans (congrArg (fun value : Pair Rational 1 =>
    Pair.scale (Parameter.denominator Weights.halfMatrix
      (Parameter.value halfInverse (Parameter.value rowMatrix time)))⁻¹
        ((⟨1, -1⟩ : Pair Rational 1) * value)) native.2)
  have physicalReference := ref.trans (congrArg (Pair.scale (Parameter.denominator rowMatrix time)) physicalHalf)
  exact ⟨Arithmetic.mul_pos_direct (Arithmetic.mul_pos_direct rowPositive
      (Fraction.Order.Field.inv_pos_direct forwardPositive)) native.1,
    (row_position_product corner segment source reference time).trans
      ((congrArg (fun value : Pair Rational 1 => base.value * value) physicalReference).trans
        (first_based_clearing base.value (factor corner)
          (Path.value (physicalEdge corner) 1
            (map corner 1 (Parameter.value halfInverse (Parameter.value rowMatrix time))))
          (Parameter.denominator rowMatrix time)
          (Parameter.denominator Weights.halfMatrix
            (Parameter.value halfInverse (Parameter.value rowMatrix time)))⁻¹
          (Parameter.denominator (matrix corner 1)
            (Parameter.value halfInverse (Parameter.value rowMatrix time)))))⟩

/-- The actual first-corner negative ray preserves its original swapped preparation and both fixed frame factors. -/
private def NegativeFirstRay {base : Direction 1} {entries : List (Corner Octahedron.owner)}
    {original : Realization common.positive common.corner base entries}
    (actual : SignedSources.Original true original) (row : Fin entries.length)
    (cell : Fin (actual.observation.chords.partitions.get row).count)
    (cached : Weights.OriginalRow original actual.sources row) (time : Rational) : Prop :=
  let corner := entries[row.val]'row.isLt
  let interval := Line.Radial.cellAt (actual.observation.chords.partitions.get row) cell
  let parameter := interval.upper + (interval.lower - interval.upper) * time
  let half := Parameter.value cached.matrix parameter
  let restored := Parameter.value halfInverse half
  let scale := Parameter.denominator cached.matrix parameter *
    (Parameter.denominator Weights.halfMatrix restored)⁻¹ * Parameter.denominator (matrix corner 1) restored
  0 < scale ∧ ((actual.backwards.physical.get row).get cell).position 1 parameter = Pair.scale scale
    ((((Realization.segment original row).1.value * (⟨1, -1⟩ : Pair Rational 1)) * factor corner) *
      Path.value (physicalEdge corner) 1 (map corner 1 restored))

/-- The original negative cell has its full first-corner physical ray correspondence on the closed domain. -/
private theorem negative_first_ray {base : Direction 1} {entries : List (Corner Octahedron.owner)}
    {original : Realization common.positive common.corner base entries}
    (actual : SignedSources.Original true original) (row : Fin entries.length)
    (cell : Fin (actual.observation.chords.partitions.get row).count)
    (position : (entries[row.val]'row.isLt).position.val = 1)
    (cached : Weights.OriginalRow original actual.sources row) (time : Rational)
    (inside : 0 ≤ time ∧ time ≤ 1) : NegativeFirstRay actual row cell cached time := by
  let interval := Line.Radial.cellAt (actual.observation.chords.partitions.get row) cell
  let parameter := interval.upper + (interval.lower - interval.upper) * time
  have ray := first_row_physical_ray (entries[row.val]'row.isLt) position
    (Realization.segment original row).2 (OriginalSources.segment original actual.sources row)
    cached.prepared cached.matrix cached.matrix_eq parameter (descending_cell_inside actual row cell time inside)
  have same : ((actual.backwards.physical.get row).get cell).position 1 parameter =
      (OriginalSources.segment original actual.sources row).prepared.position 1 parameter :=
    congrArg (fun curve : RationalCurve =>
      (⟨(curve.point parameter).re, (curve.point parameter).im⟩ : Pair Rational 1)) (observation_curve actual row)
  exact ⟨ray.1, same.trans ray.2⟩

/-- The complementary first-corner programme keeps its original phase half at index zero and physical admission. -/
private theorem first_complementary_admitted (corner : Corner Octahedron.owner)
    (position : corner.position.val = 1) :
    program corner 0 = Phase.program (Cells.quadrant corner.face) (halfIndex 0) ∧
      (program corner 0).Admits (fun time =>
        (UnitSources.expression corner).eval ⟨map corner 0 time, 0⟩ * (⟨tangent corner 0 time, 0⟩ : Canonical)) :=
  ⟨(initial_owners corner position).1, admitted corner (by omega0) 0⟩

/-- The actual pole endpoints have their original nonzero constant frame multiplier to the full canonical quarter. -/
private theorem pole_endpoints (corner : Corner Octahedron.owner) (position : corner.position.val = 0) :
    let action : Pair Rational 1 :=
      if (Chords.entry corner.face).2 then ⟨1 / 2, -1 / 2⟩ else ⟨-1 / 2, 1 / 2⟩
    (⟨1, 0⟩ : Pair Rational 1) = action * ⟨(physical corner).1.x, (physical corner).1.y⟩ ∧
      (⟨0, 1⟩ : Pair Rational 1) = action * ⟨(physical corner).2.x, (physical corner).2.y⟩ ∧ action ≠ 0 := by
  rewrite [physical_zero corner position, native_values]
  cases chosen : (Chords.entry corner.face).2
  all_goals
    simp only [ite_eq_left position, ite_eq_left rfl, ite_eq_right (show ¬(false = true) from by decide),
      -eq_self, -iff_self]
    decide

/-- The original full east preparation reads its same actual endpoint-unit angular table. -/
private theorem east_table_coefficient (time : Rational) :
    (Realized.Canonical.canonical.preparations.get 0).turningCoefficient 1 time =
      (Line.turningExpression (⟨1, 0⟩ : Canonical) ⟨0, 1⟩ 1 0 1).eval ⟨time, 0⟩ := by
  have argument : (0 : Rational) + (1 - 0) * time = time := by ring1
  have norm : ((Realized.Canonical.canonical.preparations.get 0).position 1
      (0 + (1 - 0) * time)).norm ≠ 0 := by
    rewrite [argument]
    exact (Pair.norm_pos common.positive _ (ReferenceHalves.Coefficients.canonical_nonzero 0 time)).ne'
  exact (Line.turningExpression_coefficient (Realized.Canonical.canonical.curves 0)
    (⟨1, 0⟩ : Canonical) ⟨0, 1⟩ east_curve (Realized.Canonical.canonical.preparations.get 0) 1
    (Line.turningExpression (⟨1, 0⟩ : Canonical) ⟨0, 1⟩ 1 0 1) rfl time norm).symm

/-- The same full canonical table has its genuine whole-line denominator exclusion from its retained preparation. -/
private theorem east_table_defined (time : Rational) :
    Purelib.Polynomial.Ascending.Rational.Evaluation.scalarEval time
      (Line.turningExpression (⟨1, 0⟩ : Canonical) ⟨0, 1⟩ 1 0 1).denominator ≠ 0 := by
  have argument : (0 : Rational) + (1 - 0) * time = time := by ring1
  have norm := Line.turningExpression_norm (Realized.Canonical.canonical.curves 0)
    (⟨1, 0⟩ : Canonical) ⟨0, 1⟩ east_curve (Realized.Canonical.canonical.preparations.get 0) 1
    (Line.turningExpression (⟨1, 0⟩ : Canonical) ⟨0, 1⟩ 1 0 1) rfl time
  rewrite [argument] at norm
  exact fun zero => (Pair.norm_pos common.positive _
    (ReferenceHalves.Coefficients.canonical_nonzero 0 time)).ne' (norm.symm.trans zero)

/-- The identity endpoint-weight matrix has its exact denominator, parameter and formal derivative. -/
private theorem identity_parameter (time : Rational) :
    Parameter.denominator (Parameter.endpointWeights 1 1) time = 1 ∧
      Parameter.value (Parameter.endpointWeights 1 1) time = time ∧
      Parameter.derivative (Parameter.endpointWeights 1 1) time = 1 := by
  have denominator : Parameter.denominator (Parameter.endpointWeights 1 1) time = 1 := by
    rewrite [Parameter.endpointWeights_denominator]
    ring1
  have numerator : Parameter.numerator (Parameter.endpointWeights 1 1) time = time := by
    dsimp only [Parameter.numerator, Parameter.endpointWeights]
    ring1
  have determinant : (Parameter.endpointWeights (1 : Rational) 1).determinant = 1 := by
    rewrite [Parameter.endpointWeights_determinant]
    decide
  refine ⟨denominator, ?_, ?_⟩
  · change Parameter.numerator _ time / Parameter.denominator _ time = _
    rewrite [numerator, denominator]
    rewrite [Fraction.Field.div_eq_mul_inv_direct, (show (1 : Rational)⁻¹ = 1 from by decide)]
    ring1
  · change (Parameter.endpointWeights (1 : Rational) 1).determinant /
      Parameter.denominator _ time ^ 2 = _
    rewrite [determinant, denominator]
    decide

/-- The actual pole source table is its same full quarter in the derived original constant frame. -/
private theorem pole_physical_coefficient (corner : Corner Octahedron.owner)
    (position : corner.position.val = 0) (time : Rational) (inside : 0 ≤ time ∧ time ≤ 1) :
    (Realized.Canonical.canonical.preparations.get 0).turningCoefficient 1 time =
      (UnitSources.expression corner).eval ⟨time, 0⟩ := by
  let action : Pair Rational 1 :=
    if (Chords.entry corner.face).2 then ⟨1 / 2, -1 / 2⟩ else ⟨-1 / 2, 1 / 2⟩
  have endpoints := pole_endpoints corner position
  have first : (⟨1, 0⟩ : Pair Rational 1) =
      Pair.scale 1 (action * ⟨(physical corner).1.x, (physical corner).1.y⟩) := by
    rewrite [Pair.scale_one]
    exact endpoints.1
  have last : (⟨0, 1⟩ : Pair Rational 1) =
      Pair.scale 1 (action * ⟨(physical corner).2.x, (physical corner).2.y⟩) := by
    rewrite [Pair.scale_one]
    exact endpoints.2.1
  have identity := identity_parameter time
  have physicalNonzero :
      (⟨(physical corner).1.x + time * ((physical corner).2.x - (physical corner).1.x),
        (physical corner).1.y + time * ((physical corner).2.y - (physical corner).1.y)⟩ : Pair Rational 1) ≠ 0 := by
    have actual := Cuts.defined corner time inside.1 inside.2
    rewrite [UnitSources.denominator, physical_value_edge] at actual
    intro zero
    exact actual ((congrArg Pair.norm zero).trans (by decide))
  have coefficient := Line.turningExpression_weighted_eval
    (⟨1, 0⟩ : Canonical) ⟨0, 1⟩ ⟨(physical corner).1.x, (physical corner).1.y⟩
    ⟨(physical corner).2.x, (physical corner).2.y⟩ 1 1 action first last
    (Parameter.endpointWeights 1 1) rfl common.positive endpoints.2.2 time
    (east_table_defined time) (identity.1.trans_ne (by decide))
    (identity.2.1.symm ▸ physicalNonzero)
  rewrite [identity.2.1, identity.2.2] at coefficient
  have scalar (value : Canonical) : value * (⟨1, 0⟩ : Canonical) = value := by
    apply Basic.ext <;> dsimp only [Basic.mul_re, Basic.mul_im] <;> ring1
  have table := coefficient.trans (scalar _)
  exact (east_table_coefficient time).trans (table.trans
    (congrArg (fun expression : Purelib.RationalFunctions.Ascending.Rational.Basic.RationalPolynomial =>
      expression.eval ⟨time, 0⟩) (UnitSources.expression_original corner).symm))

/-- The same physical pole path is the full canonical ray in its actual original nonzero frame. -/
private theorem pole_physical_ray (corner : Corner Octahedron.owner)
    (position : corner.position.val = 0) (time : Rational) :
    let action : Pair Rational 1 :=
      if (Chords.entry corner.face).2 then ⟨1 / 2, -1 / 2⟩ else ⟨-1 / 2, 1 / 2⟩
    (Realized.Canonical.canonical.preparations.get 0).position 1 time =
      action * Path.value (physicalEdge corner) 1 time := by
  let action : Pair Rational 1 :=
    if (Chords.entry corner.face).2 then ⟨1 / 2, -1 / 2⟩ else ⟨-1 / 2, 1 / 2⟩
  have endpoints := pole_endpoints corner position
  have before := congrArg₂ (fun first last : Pair Rational 1 =>
    (⟨first.re + time * (last.re - first.re), first.im + time * (last.im - first.im)⟩ : Pair Rational 1))
      endpoints.1 endpoints.2.1
  have actionAt := affine_product_value action
    ⟨(physical corner).1.x, (physical corner).1.y⟩ ⟨(physical corner).2.x, (physical corner).2.y⟩ time
  have canonical : (Realized.Canonical.canonical.preparations.get 0).position 1 time =
      (⟨1 + time * (0 - 1), 0 + time * (1 - 0)⟩ : Pair Rational 1) := by
    change (⟨((Realized.Canonical.canonical.curves 0).point time).re,
      ((Realized.Canonical.canonical.curves 0).point time).im⟩ : Pair Rational 1) = _
    rewrite [east_curve, Line.segment_point]
    rfl
  exact canonical.trans (before.trans (actionAt.trans
    (congrArg (fun value : Pair Rational 1 => action * value) (physical_value_edge corner time).symm)))

/-- The actual pole cell coefficient uses its original based homography without an artificial phase half. -/
private theorem pole_cell_coefficient (corner : Corner Octahedron.owner)
    (position : corner.position.val = 0) {base : Direction 1}
    (segment : Segment base (common.corner corner)) (source : Segment.Sources segment)
    (reference : Prepared (referenceLine base corner.position) 0 1)
    (rowMatrix : Matrix2 Rational)
    (rowOriginal : rowMatrix = Parameter.endpointWeights 1 (Rows.terminalWeight base corner.position))
    {start stop : Rational} (piece : Prepared source.curve start stop) (time : Rational)
    (inside : 0 ≤ start + (stop - start) * time ∧ start + (stop - start) * time ≤ 1) :
    piece.turningCoefficient 1 time =
      (UnitSources.expression corner).eval ⟨Parameter.value rowMatrix (start + (stop - start) * time), 0⟩ *
        (⟨Parameter.derivative rowMatrix (start + (stop - start) * time) * (stop - start), 0⟩ : Canonical) := by
  have rowPositive : 0 < Parameter.denominator rowMatrix (start + (stop - start) * time) := by
    rewrite [rowOriginal]
    exact Parameter.endpointWeights_positive _ _ _ (by decide)
      (Rows.terminalWeight_positive base corner.position) inside
  have rowInside : 0 ≤ Parameter.value rowMatrix (start + (stop - start) * time) ∧
      Parameter.value rowMatrix (start + (stop - start) * time) ≤ 1 := by
    rewrite [rowOriginal]
    exact Parameter.endpointWeights_inside _ _ _ (by decide)
      (Rows.terminalWeight_positive base corner.position) inside
  have original := based_interval_coefficient corner segment source reference rowMatrix rowOriginal piece time
    rowPositive.ne'
  have size : endpoint corner.position = 1 := ite_eq_left position
  rewrite [size] at original
  have parameter (value : Rational) : (0 : Rational) + (1 - 0) * value = value := by ring1
  have speed (derivative width : Rational) : ((1 : Rational) - 0) * derivative * width = derivative * width := by
    ring1
  have normalized := congrArg₂ (fun argument scale : Rational =>
    (Realized.Canonical.canonical.preparations.get 0).turningCoefficient 1 argument *
      (⟨scale, 0⟩ : Canonical))
    (parameter (Parameter.value rowMatrix (start + (stop - start) * time)))
    (speed (Parameter.derivative rowMatrix (start + (stop - start) * time)) (stop - start))
  have physical := pole_physical_coefficient corner position
    (Parameter.value rowMatrix (start + (stop - start) * time)) rowInside
  exact original.trans (normalized.trans (congrArg (fun value : Canonical => value *
    (⟨Parameter.derivative rowMatrix (start + (stop - start) * time) * (stop - start), 0⟩ : Canonical)) physical))

/-- The same old pole programme admits its actual full-quarter physical coefficient on the retained negative cell. -/
private def NegativePoleAdmission {base : Direction 1} {entries : List (Corner Octahedron.owner)}
    {original : Realization common.positive common.corner base entries}
    (actual : SignedSources.Original true original) (row : Fin entries.length)
    (cell : Fin (actual.observation.chords.partitions.get row).count)
    (cached : Weights.OriginalRow original actual.sources row) : Prop :=
  (actual.program ⟨row, cell⟩).Admits (fun time =>
    let corner := entries[row.val]'row.isLt
    let interval := Line.Radial.cellAt (actual.observation.chords.partitions.get row) cell
    let parameter := interval.upper + (interval.lower - interval.upper) * time
    (UnitSources.expression corner).eval ⟨Parameter.value cached.matrix parameter, 0⟩ *
      (⟨Parameter.derivative cached.matrix parameter * (interval.lower - interval.upper), 0⟩ : Canonical))

/-- The actual original swapped pole preparation supplies its true signed physical coefficient. -/
private theorem negative_pole_coefficient {base : Direction 1} {entries : List (Corner Octahedron.owner)}
    {original : Realization common.positive common.corner base entries}
    (actual : SignedSources.Original true original) (row : Fin entries.length)
    (cell : Fin (actual.observation.chords.partitions.get row).count)
    (position : (entries[row.val]'row.isLt).position.val = 0)
    (cached : Weights.OriginalRow original actual.sources row) (time : Rational)
    (inside : 0 ≤ time ∧ time ≤ 1) :
    let corner := entries[row.val]'row.isLt
    let interval := Line.Radial.cellAt (actual.observation.chords.partitions.get row) cell
    let parameter := interval.upper + (interval.lower - interval.upper) * time
    actual.coefficient ⟨row, cell⟩ time =
      (UnitSources.expression corner).eval ⟨Parameter.value cached.matrix parameter, 0⟩ *
        (⟨Parameter.derivative cached.matrix parameter * (interval.lower - interval.upper), 0⟩ : Canonical) := by
  have coefficient := pole_cell_coefficient (entries[row.val]'row.isLt) position
    (Realization.segment original row).2 (OriginalSources.segment original actual.sources row)
    cached.prepared cached.matrix cached.matrix_eq
    (((actual.backwards.physical.get row).get cell).cast (observation_curve actual row))
    time (descending_cell_inside actual row cell time inside)
  have same := cell_cast_coefficient ((actual.backwards.physical.get row).get cell)
    (observation_curve actual row) time
  exact same.symm.trans coefficient

/-- The original negative pole programme retains its physical whole-quarter admission without a new source cache. -/
private theorem negative_pole_admitted {base : Direction 1} {entries : List (Corner Octahedron.owner)}
    {original : Realization common.positive common.corner base entries}
    (actual : SignedSources.Original true original) (row : Fin entries.length)
    (cell : Fin (actual.observation.chords.partitions.get row).count)
    (position : (entries[row.val]'row.isLt).position.val = 0)
    (cached : Weights.OriginalRow original actual.sources row) : NegativePoleAdmission actual row cell cached :=
  (actual.admitted ⟨row, cell⟩).congr (fun time lower upper =>
    negative_pole_coefficient actual row cell position cached time ⟨lower, upper⟩)

/-- The pole reference line retains its original weighted full-quarter point and actual homography. -/
private theorem pole_reference_ray (corner : Corner Octahedron.owner)
    (position : corner.position.val = 0) (base : Direction 1)
    (reference : Prepared (referenceLine base corner.position) 0 1)
    (rowMatrix : Matrix2 Rational)
    (rowOriginal : rowMatrix = Parameter.endpointWeights 1 (Rows.terminalWeight base corner.position))
    (time : Rational) (domain : Parameter.denominator rowMatrix time ≠ 0) :
    reference.position 1 time = Pair.scale (Parameter.denominator rowMatrix time)
      ((Realized.Canonical.canonical.preparations.get 0).position 1 (Parameter.value rowMatrix time)) := by
  have selected : corner.position = 0 := Fin.ext position
  have phase : phasePoint corner.position = (⟨0, 1⟩ : Canonical) := by rewrite [selected]; decide
  have curve : referenceLine base corner.position =
      Line.segment (⟨1 * 1, 1 * 0⟩ : Canonical)
        ⟨Rows.terminalWeight base corner.position * 0, Rows.terminalWeight base corner.position * 1⟩ := by
    change Line.segment (⟨1, 0⟩ : Canonical)
      ⟨Rows.terminalWeight base corner.position * (phasePoint corner.position).re,
        Rows.terminalWeight base corner.position * (phasePoint corner.position).im⟩ = _
    rewrite [phase]
    exact congrArg₂ Line.segment (by apply Basic.ext <;> decide) rfl
  have original := (Realized.Canonical.canonical.preparations.get 0).cast east_curve
  have weighted := Line.weighted_position (parameter := 1) (⟨1, 0⟩ : Canonical) ⟨0, 1⟩
    1 (Rows.terminalWeight base corner.position) original (reference.cast curve) rowMatrix rowOriginal time domain
  exact (cell_cast_position reference curve time).symm.trans
    (weighted.trans (congrArg (Pair.scale (Parameter.denominator rowMatrix time))
      (cell_cast_position (Realized.Canonical.canonical.preparations.get 0) east_curve
        (Parameter.value rowMatrix time))))

/-- The pole's single positive clearing preserves the actual fixed original frame action. -/
private theorem pole_based_clearing (base factor value : Pair Rational 1) (scale : Rational) :
    base * Pair.scale scale (factor * value) = Pair.scale scale ((base * factor) * value) := by
  apply Pair.ext <;> dsimp only [Pair.scale, Pair.mul_re, Pair.mul_im] <;> ring1

/-- The nominal pole row is its true whole physical quarter with the original positive clearing and fixed frame. -/
private theorem pole_row_physical_ray (corner : Corner Octahedron.owner)
    (position : corner.position.val = 0) {base : Direction 1}
    (segment : Segment base (common.corner corner)) (source : Segment.Sources segment)
    (reference : Prepared (referenceLine base corner.position) 0 1)
    (rowMatrix : Matrix2 Rational)
    (rowOriginal : rowMatrix = Parameter.endpointWeights 1 (Rows.terminalWeight base corner.position))
    (time : Rational) (inside : 0 ≤ time ∧ time ≤ 1) :
    let action : Pair Rational 1 :=
      if (Chords.entry corner.face).2 then ⟨1 / 2, -1 / 2⟩ else ⟨-1 / 2, 1 / 2⟩
    0 < Parameter.denominator rowMatrix time ∧ source.prepared.position 1 time =
      Pair.scale (Parameter.denominator rowMatrix time)
        ((base.value * action) * Path.value (physicalEdge corner) 1 (Parameter.value rowMatrix time)) := by
  have positive : 0 < Parameter.denominator rowMatrix time := by
    rewrite [rowOriginal]
    exact Parameter.endpointWeights_positive _ _ _ (by decide)
      (Rows.terminalWeight_positive base corner.position) inside
  have referenceRay := pole_reference_ray corner position base reference rowMatrix rowOriginal time positive.ne'
  have physical := referenceRay.trans (congrArg (Pair.scale (Parameter.denominator rowMatrix time))
    (pole_physical_ray corner position (Parameter.value rowMatrix time)))
  exact ⟨positive, (row_position_product corner segment source reference time).trans
    ((congrArg (fun value : Pair Rational 1 => base.value * value) physical).trans
      (pole_based_clearing base.value _ _ (Parameter.denominator rowMatrix time)))⟩

/-- The exact original negative pole ray retains its whole physical quarter, signed parameter and original frame. -/
private def NegativePoleRay {base : Direction 1} {entries : List (Corner Octahedron.owner)}
    {original : Realization common.positive common.corner base entries}
    (actual : SignedSources.Original true original) (row : Fin entries.length)
    (cell : Fin (actual.observation.chords.partitions.get row).count)
    (cached : Weights.OriginalRow original actual.sources row) (time : Rational) : Prop :=
  let corner := entries[row.val]'row.isLt
  let interval := Line.Radial.cellAt (actual.observation.chords.partitions.get row) cell
  let parameter := interval.upper + (interval.lower - interval.upper) * time
  let action : Pair Rational 1 :=
    if (Chords.entry corner.face).2 then ⟨1 / 2, -1 / 2⟩ else ⟨-1 / 2, 1 / 2⟩
  0 < Parameter.denominator cached.matrix parameter ∧
    ((actual.backwards.physical.get row).get cell).position 1 parameter =
      Pair.scale (Parameter.denominator cached.matrix parameter)
        (((Realization.segment original row).1.value * action) *
          Path.value (physicalEdge corner) 1 (Parameter.value cached.matrix parameter))

/-- Every actual original negative pole cell has its full physical ray readback on the same closed domain. -/
private theorem negative_pole_ray {base : Direction 1} {entries : List (Corner Octahedron.owner)}
    {original : Realization common.positive common.corner base entries}
    (actual : SignedSources.Original true original) (row : Fin entries.length)
    (cell : Fin (actual.observation.chords.partitions.get row).count)
    (position : (entries[row.val]'row.isLt).position.val = 0)
    (cached : Weights.OriginalRow original actual.sources row) (time : Rational)
    (inside : 0 ≤ time ∧ time ≤ 1) : NegativePoleRay actual row cell cached time := by
  let interval := Line.Radial.cellAt (actual.observation.chords.partitions.get row) cell
  let parameter := interval.upper + (interval.lower - interval.upper) * time
  have ray := pole_row_physical_ray (entries[row.val]'row.isLt) position
    (Realization.segment original row).2 (OriginalSources.segment original actual.sources row)
    cached.prepared cached.matrix cached.matrix_eq parameter (descending_cell_inside actual row cell time inside)
  have same : ((actual.backwards.physical.get row).get cell).position 1 parameter =
      (OriginalSources.segment original actual.sources row).prepared.position 1 parameter :=
    congrArg (fun curve : RationalCurve =>
      (⟨(curve.point parameter).re, (curve.point parameter).im⟩ : Pair Rational 1)) (observation_curve actual row)
  exact ⟨ray.1, same.trans ray.2⟩

open Reference.Seams.Links.Based.Boundary

/-- All three actual negative-star corner cases retain their same bounded programme and saved weighted row cache. -/
private theorem selected_case_admissions (vertex : Fin 6)
    (index : ((Selected.banks.get vertex).cornersLeaf.2).Index) :
    let path := (Octahedron.surface.links vertex).closedPath (Links.closed vertex)
    let corner := path.targets[index.1.val]'index.1.isLt
    let actual := (Selected.banks.get vertex).cornersLeaf.2
    let cached := (Selected.Weighted.completed.get vertex).2.rows.get index.1
    (corner.position.val = 0 → NegativePoleAdmission actual index.1 index.2 cached) ∧
      (corner.position.val = 1 → NegativeFirstAdmission actual index.1 index.2 cached) ∧
      (corner.position.val = 2 → NegativeCellAdmission actual index.1 index.2 cached) :=
  ⟨fun position => negative_pole_admitted (original := (Selected.banks.get vertex).cornersLeaf.1.val)
      (Selected.banks.get vertex).cornersLeaf.2 index.1 index.2 position
      ((Selected.Weighted.completed.get vertex).2.rows.get index.1),
    fun position => negative_first_admitted (original := (Selected.banks.get vertex).cornersLeaf.1.val)
      (Selected.banks.get vertex).cornersLeaf.2 index.1 index.2 position
      ((Selected.Weighted.completed.get vertex).2.rows.get index.1),
    fun position => negative_cell_admitted (original := (Selected.banks.get vertex).cornersLeaf.1.val)
      (Selected.banks.get vertex).cornersLeaf.2 index.1 index.2 position
      ((Selected.Weighted.completed.get vertex).2.rows.get index.1)⟩

/-- Each actual negative-star case has its true full physical ray at every closed original cell parameter. -/
private theorem selected_case_rays (vertex : Fin 6)
    (index : ((Selected.banks.get vertex).cornersLeaf.2).Index) (time : Rational) (inside : 0 ≤ time ∧ time ≤ 1) :
    let path := (Octahedron.surface.links vertex).closedPath (Links.closed vertex)
    let corner := path.targets[index.1.val]'index.1.isLt
    let actual := (Selected.banks.get vertex).cornersLeaf.2
    let cached := (Selected.Weighted.completed.get vertex).2.rows.get index.1
    (corner.position.val = 0 → NegativePoleRay actual index.1 index.2 cached time) ∧
      (corner.position.val = 1 → NegativeFirstRay actual index.1 index.2 cached time) ∧
      (corner.position.val = 2 → NegativeCellRay actual index.1 index.2 cached time) :=
  ⟨fun position => negative_pole_ray (original := (Selected.banks.get vertex).cornersLeaf.1.val)
      (Selected.banks.get vertex).cornersLeaf.2 index.1 index.2 position
      ((Selected.Weighted.completed.get vertex).2.rows.get index.1) time inside,
    fun position => negative_first_ray (original := (Selected.banks.get vertex).cornersLeaf.1.val)
      (Selected.banks.get vertex).cornersLeaf.2 index.1 index.2 position
      ((Selected.Weighted.completed.get vertex).2.rows.get index.1) time inside,
    fun position => negative_cell_ray (original := (Selected.banks.get vertex).cornersLeaf.1.val)
      (Selected.banks.get vertex).cornersLeaf.2 index.1 index.2 position
      ((Selected.Weighted.completed.get vertex).2.rows.get index.1) time inside⟩

/-- Both actual negative-star cell endpoints retain every corner case's old physical ray and explicit frame factors. -/
private theorem selected_case_endpoint_rays (vertex : Fin 6)
    (index : ((Selected.banks.get vertex).cornersLeaf.2).Index) :
    let path := (Octahedron.surface.links vertex).closedPath (Links.closed vertex)
    let corner := path.targets[index.1.val]'index.1.isLt
    let actual := (Selected.banks.get vertex).cornersLeaf.2
    let cached := (Selected.Weighted.completed.get vertex).2.rows.get index.1
    (corner.position.val = 0 → NegativePoleRay actual index.1 index.2 cached 0 ∧
      NegativePoleRay actual index.1 index.2 cached 1) ∧
    (corner.position.val = 1 → NegativeFirstRay actual index.1 index.2 cached 0 ∧
      NegativeFirstRay actual index.1 index.2 cached 1) ∧
    (corner.position.val = 2 → NegativeCellRay actual index.1 index.2 cached 0 ∧
      NegativeCellRay actual index.1 index.2 cached 1) := by
  have initial := selected_case_rays vertex index 0 ⟨by decide, by decide⟩
  have terminal := selected_case_rays vertex index 1 ⟨by decide, by decide⟩
  exact ⟨fun position => ⟨initial.1 position, terminal.1 position⟩,
    fun position => ⟨initial.2.1 position, terminal.2.1 position⟩,
    fun position => ⟨initial.2.2 position, terminal.2.2 position⟩⟩

/-- The first-corner selected source keeps its complementary phase-half programme separate from the native cell. -/
private theorem selected_first_complementary (vertex : Fin 6)
    (index : ((Selected.banks.get vertex).cornersLeaf.2).Index)
    (position : let path := (Octahedron.surface.links vertex).closedPath (Links.closed vertex)
      (path.targets[index.1.val]'index.1.isLt).position.val = 1) :
    let path := (Octahedron.surface.links vertex).closedPath (Links.closed vertex)
    let corner := path.targets[index.1.val]'index.1.isLt
    program corner 0 = Phase.program (Cells.quadrant corner.face) (halfIndex 0) ∧
      (program corner 0).Admits (fun time =>
        (UnitSources.expression corner).eval ⟨map corner 0 time, 0⟩ * (⟨tangent corner 0 time, 0⟩ : Canonical)) :=
  first_complementary_admitted _ position

namespace NativeWord

open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum

/-- The actual native physical reading keeps the original pole quarter or the selected nonpole half map. -/
private def coefficient (corner : Corner Octahedron.owner) (time : Rational) : Canonical :=
  if corner.position.val = 0 then (UnitSources.expression corner).eval ⟨time, 0⟩
  else (UnitSources.expression corner).eval ⟨map corner (referenceHalf corner.position) time, 0⟩ *
    (⟨tangent corner (referenceHalf corner.position) time, 0⟩ : Canonical)

/-- The original native programme admits its actual physical coefficient without changing its source owner. -/
private theorem admitted (corner : Corner Octahedron.owner) :
    (referenceProgram (sector (Cells.quadrant corner.face) corner.position) corner.position).Admits
      (coefficient corner) := by
  by_cases pole : corner.position.val = 0
  · dsimp only [referenceProgram]
    rewrite [ite_eq_left pole]
    apply (Realized.Canonical.canonical.admitted
      (sector (Cells.quadrant corner.face) corner.position)).congr
    intro time lowerBound upperBound
    have first := (Realized.Canonical.canonical.unit_coefficient
      (sector (Cells.quadrant corner.face) corner.position) time lowerBound upperBound).trans
      (Realized.Canonical.canonical.unit_coefficient 0 time lowerBound upperBound).symm
    exact first.trans ((pole_physical_coefficient corner pole time ⟨lowerBound, upperBound⟩).trans
      (ite_eq_left pole).symm)
  · have physical := Pieces.admitted corner pole (referenceHalf corner.position)
    dsimp only [Pieces.program] at physical
    change (referenceProgram _ _).Admits _
    dsimp only [referenceProgram]
    rewrite [ite_eq_right pole]
    exact physical.congr (fun time _ _ => (ite_eq_right pole).symm)

/-- The native target reuses the same already retained quarter or half geometric stream. -/
private def geometric (corner : Corner Octahedron.owner) : GeometricApproximation :=
  if corner.position.val = 0 then canonicalGeometries (sector (Cells.quadrant corner.face) corner.position)
  else halfGeometries (sector (Cells.quadrant corner.face) corner.position) (referenceHalf corner.position)

/-- The selected geometric target retains the complete same original programme provenance. -/
private theorem geometric_original (corner : Corner Octahedron.owner) : geometric corner =
    (referenceProgram (sector (Cells.quadrant corner.face) corner.position) corner.position).geometric := by
  dsimp only [geometric, referenceProgram]
  split
  · exact vectorOfFn_apply _ _
  · exact halfGeometries_original _ _

/-- A signed original cell keeps its actual physical parameter and nonlinear signed speed in every corner case. -/
private def cellCoefficient (corner : Corner Octahedron.owner) (rowMatrix : Matrix2 Rational)
    (lower upper time : Rational) : Canonical :=
  let parameter := upper + (lower - upper) * time
  let half := Parameter.value rowMatrix parameter
  if corner.position.val = 0 then
    (UnitSources.expression corner).eval ⟨half, 0⟩ *
      (⟨Parameter.derivative rowMatrix parameter * (lower - upper), 0⟩ : Canonical)
  else if corner.position.val = 1 then
    (UnitSources.expression corner).eval ⟨map corner 1 (Parameter.value halfInverse half), 0⟩ *
      (⟨(tangent corner 1 (Parameter.value halfInverse half) * Parameter.derivative halfInverse half) *
        (Parameter.derivative rowMatrix parameter * (lower - upper)), 0⟩ : Canonical)
  else
    (UnitSources.expression corner).eval ⟨map corner 0 half, 0⟩ *
      (⟨tangent corner 0 half * (Parameter.derivative rowMatrix parameter * (lower - upper)), 0⟩ : Canonical)

/-- The physical native target parameter retains the old row map and the necessary first-corner inverse. -/
private def parameter (corner : Corner Octahedron.owner) (rowMatrix : Matrix2 Rational)
    (lower upper time : Rational) : Rational :=
  let value := Parameter.value rowMatrix (upper + (lower - upper) * time)
  if corner.position.val = 1 then Parameter.value halfInverse value else value

/-- The native target speed retains the true descending cell span and both nonlinear formal derivative factors. -/
private def derivative (corner : Corner Octahedron.owner) (rowMatrix : Matrix2 Rational)
    (lower upper time : Rational) : Rational :=
  let value := upper + (lower - upper) * time
  let speed := Parameter.derivative rowMatrix value * (lower - upper)
  if corner.position.val = 1 then Parameter.derivative halfInverse (Parameter.value rowMatrix value) * speed
  else speed

/-- Every physical cell coefficient is the signed pullback of its actual native target coefficient.

The retained first-corner inverse is used only in its genuine geometric
case. The descending original cell span remains in the formal derivative;
neither a programme equality nor a positive traversal sign is assumed.
-/
private theorem cell_pullback (corner : Corner Octahedron.owner) (rowMatrix : Matrix2 Rational)
    (lower upper time : Rational) :
    cellCoefficient corner rowMatrix lower upper time =
      coefficient corner (parameter corner rowMatrix lower upper time) *
        (⟨derivative corner rowMatrix lower upper time, 0⟩ : Canonical) := by
  by_cases pole : corner.position.val = 0
  · have nonfirst : corner.position.val ≠ 1 := by omega0
    dsimp only [cellCoefficient, coefficient, parameter, derivative]
    rewrite [ite_eq_left pole, ite_eq_left pole, ite_eq_right nonfirst, ite_eq_right nonfirst]
    rfl
  · by_cases first : corner.position.val = 1
    · dsimp only [cellCoefficient, coefficient, parameter, derivative, referenceHalf]
      rewrite [ite_eq_right pole, ite_eq_right pole, ite_eq_left first, ite_eq_left first, ite_eq_left first,
        ite_eq_left first]
      apply Basic.ext <;> dsimp only [Basic.mul_re, Basic.mul_im] <;> ring1
    · dsimp only [cellCoefficient, coefficient, parameter, derivative, referenceHalf]
      rewrite [ite_eq_right pole, ite_eq_right pole, ite_eq_right first, ite_eq_right first,
        ite_eq_right first, ite_eq_right first]
      exact (scalar_product _ _ _).symm

/-- Each same signed original cell has its genuine physical coefficient through the actual retained row cache. -/
private theorem cell_coefficient {base : Direction 1} {entries : List (Corner Octahedron.owner)}
    {original : Realization common.positive common.corner base entries}
    (actual : SignedSources.Original true original) (row : Fin entries.length)
    (cell : Fin (actual.observation.chords.partitions.get row).count)
    (cached : Weights.OriginalRow original actual.sources row) (time : Rational)
    (inside : 0 ≤ time ∧ time ≤ 1) :
    actual.coefficient ⟨row, cell⟩ time =
      cellCoefficient (entries[row.val]'row.isLt) cached.matrix
        (Line.Radial.cellAt (actual.observation.chords.partitions.get row) cell).lower
        (Line.Radial.cellAt (actual.observation.chords.partitions.get row) cell).upper time := by
  have cases : ∀ side : Fin 3, side.val = 0 ∨ side.val = 1 ∨ side.val = 2 := by decide
  rcases cases (entries[row.val]'row.isLt).position with pole | first | last
  · dsimp only [cellCoefficient]
    rewrite [ite_eq_left pole]
    exact negative_pole_coefficient actual row cell pole cached time inside
  · have nonpole : (entries[row.val]'row.isLt).position.val ≠ 0 := by omega0
    dsimp only [cellCoefficient]
    rewrite [ite_eq_right nonpole, ite_eq_left first]
    exact negative_first_coefficient actual row cell first cached time inside
  · have nonpole : (entries[row.val]'row.isLt).position.val ≠ 0 := by omega0
    have nonfirst : (entries[row.val]'row.isLt).position.val ≠ 1 := by omega0
    dsimp only [cellCoefficient]
    rewrite [ite_eq_right nonpole, ite_eq_right nonfirst]
    exact negative_cell_coefficient actual row cell last cached time inside

/-- The same original reversed programme admits the actual physical common-refinement coefficient in every case. -/
private def CellAdmission {base : Direction 1} {entries : List (Corner Octahedron.owner)}
    {original : Realization common.positive common.corner base entries}
    (actual : SignedSources.Original true original) (row : Fin entries.length)
    (cell : Fin (actual.observation.chords.partitions.get row).count)
    (cached : Weights.OriginalRow original actual.sources row) : Prop :=
  (actual.program ⟨row, cell⟩).Admits (cellCoefficient (entries[row.val]'row.isLt) cached.matrix
      (Line.Radial.cellAt (actual.observation.chords.partitions.get row) cell).lower
      (Line.Radial.cellAt (actual.observation.chords.partitions.get row) cell).upper)

/-- The original reversed programme receives the derived exact physical common-refinement admission. -/
private theorem cell_admitted {base : Direction 1} {entries : List (Corner Octahedron.owner)}
    {original : Realization common.positive common.corner base entries}
    (actual : SignedSources.Original true original) (row : Fin entries.length)
    (cell : Fin (actual.observation.chords.partitions.get row).count)
    (cached : Weights.OriginalRow original actual.sources row) : CellAdmission actual row cell cached :=
  (actual.admitted ⟨row, cell⟩).congr (fun time lowerBound upperBound =>
    cell_coefficient actual row cell cached time ⟨lowerBound, upperBound⟩)

/-- The selected programme is the same saved reversed occurrence, retaining its original factory. -/
private theorem selected_program (vertex : Fin 6) (index : ((Selected.banks.get vertex).cornersLeaf.2).Index) :
    ((Selected.banks.get vertex).cornersLeaf.2).program index =
      (((Selected.banks.get vertex).cornersLeaf.2).backwards.programs.get index.1) index.2 := rfl

/-- The selected head retains its exact original reversed programme provenance. -/
private theorem selected_head (vertex : Fin 6) (index : ((Selected.banks.get vertex).cornersLeaf.2).Index) :
    ((Selected.banks.get vertex).cornersLeaf.2).head index =
      (((Selected.banks.get vertex).cornersLeaf.2).program index).output :=
  ((Selected.banks.get vertex).cornersLeaf.2).head_original index

/-- Every original selected cell keeps its actual physical admission, original signed index and weighted row data. -/
private theorem selected_admitted (vertex : Fin 6) (index : ((Selected.banks.get vertex).cornersLeaf.2).Index) :
    CellAdmission (Selected.banks.get vertex).cornersLeaf.2 index.1 index.2
      ((Selected.Weighted.completed.get vertex).2.rows.get index.1) :=
  cell_admitted (original := (Selected.banks.get vertex).cornersLeaf.1.val)
    (Selected.banks.get vertex).cornersLeaf.2 index.1 index.2
    ((Selected.Weighted.completed.get vertex).2.rows.get index.1)

/-- The complete selected negative occurrence word is the same retained reverse of its original forward word. -/
private theorem selected_word (vertex : Fin 6) :
    ((Selected.banks.get vertex).cornersLeaf.2).word =
      ((Selected.banks.get vertex).cornersLeaf.2).observation.summary.occurrences.reverse :=
  ((Selected.banks.get vertex).cornersLeaf.2).backwards.occurrences_eq

/-- The saved signed output retains the exact original ordered programme word, including every repeated cell. -/
private theorem selected_output (vertex : Fin 6) :
    ((Selected.banks.get vertex).cornersLeaf.2).folds.1 = RefinementProgram.outputSum
      (((Selected.banks.get vertex).cornersLeaf.2).word.map ((Selected.banks.get vertex).cornersLeaf.2).program) :=
  ((Selected.banks.get vertex).cornersLeaf.2).folds_output

/-- The saved signed geometric fold belongs to that same ordered word and original programme bank. -/
private theorem selected_geometric (vertex : Fin 6) :
    ((Selected.banks.get vertex).cornersLeaf.2).folds.2 = RefinementProgram.geometricSum
      (((Selected.banks.get vertex).cornersLeaf.2).word.map ((Selected.banks.get vertex).cornersLeaf.2).program) :=
  ((Selected.banks.get vertex).cornersLeaf.2).folds_geometric

/-- The native reference output keeps the original forward corner order and its exact programmes. -/
public theorem native_output (vertex : Fin 6) :
    ((Selected.Weighted.completed.get vertex).2.output) = RefinementProgram.outputSum
      (((Selected.banks.get vertex).cornersLeaf.1.val).positions.map (fun row =>
        referenceProgram (selectedQuarter row)
          (((Octahedron.surface.links vertex).closedPath (Links.closed vertex)).targets[row.val]'row.isLt).position)) :=
  ((Selected.Weighted.completed.get vertex).2.output_eq).trans
    (referenceOutput_original (Selected.banks.get vertex).cornersLeaf.1.val)

/-- Every actual selected native-row target admits its genuine original physical quarter or half reading. -/
private theorem selected_native_admitted (vertex : Fin 6)
    (row : Fin ((Octahedron.surface.links vertex).closedPath (Links.closed vertex)).targets.length) :
    let corner := ((Octahedron.surface.links vertex).closedPath (Links.closed vertex)).targets[row.val]'row.isLt
    (referenceProgram (selectedQuarter row) corner.position).Admits (coefficient corner) :=
  admitted _

/-- The actual native row head is the output of its same original canonical-quarter or half programme. -/
private theorem selected_native_head (vertex : Fin 6)
    (row : Fin ((Octahedron.surface.links vertex).closedPath (Links.closed vertex)).targets.length) :
    let corner := ((Octahedron.surface.links vertex).closedPath (Links.closed vertex)).targets[row.val]'row.isLt
    referenceHead (selectedQuarter row) corner.position =
      (referenceProgram (selectedQuarter row) corner.position).output :=
  referenceHead_original _ _

/-- The selected native-row geometry is its same retained original target programme stream. -/
private theorem selected_native_geometric (vertex : Fin 6)
    (row : Fin ((Octahedron.surface.links vertex).closedPath (Links.closed vertex)).targets.length) :
    let corner := ((Octahedron.surface.links vertex).closedPath (Links.closed vertex)).targets[row.val]'row.isLt
    geometric corner = (referenceProgram (selectedQuarter row) corner.position).geometric :=
  geometric_original _

/-- Read the paid native-to-row controller from the same completed weighted row cache without rerunning it. -/
private def row_meaning (vertex : Fin 6)
    (row : Fin ((Octahedron.surface.links vertex).closedPath (Links.closed vertex)).targets.length) :
    NamedEquivalent
      (referenceHead (selectedQuarter row)
        (((Octahedron.surface.links vertex).closedPath (Links.closed vertex)).targets[row.val]'row.isLt).position).name
      (((Selected.Weighted.completed.get vertex).2.rows.get row).output).name :=
  (Selected.Weighted.completed.get vertex).2.comparisons.get row

/-- Signed source transport keeps the actual reversed-source and native-reference comparisons distinct. -/
private def compare (negative forward native : CoherentNamed)
    (reversed : NamedEquivalent negative.name (CoherentNamed.neg forward).name)
    (weighted : NamedEquivalent forward.name native.name) :
    NamedEquivalent negative.name (CoherentNamed.neg native).name :=
  reversed.trans (coherentNeg_respects forward native weighted)

/-- The signed comparison is precisely the two supplied paid controllers and original additive transport. -/
private theorem compare_original (negative forward native : CoherentNamed)
    (reversed : NamedEquivalent negative.name (CoherentNamed.neg forward).name)
    (weighted : NamedEquivalent forward.name native.name) : compare negative forward native reversed weighted =
      reversed.trans (coherentNeg_respects forward native weighted) := rfl

/-- The original negative cell word compares with the distinct signed native-reference fold through genuine reversal.

The target is the negation of the original forward native word, not a
new programme bank. Both paid source controllers remain the original
ones; every physical cell admission is derived above from retained jets.
-/
public def meaning (vertex : Fin 6) :
    NamedEquivalent ((Selected.banks.get vertex).cornersLeaf.2).folds.1.name
      (CoherentNamed.neg ((Selected.Weighted.completed.get vertex).2.output)).name :=
  compare ((Selected.banks.get vertex).cornersLeaf.2).folds.1
    ((Selected.banks.get vertex).cornersLeaf.2).observation.summary.folds.1
    ((Selected.Weighted.completed.get vertex).2.output)
    ((Selected.banks.get vertex).cornersLeaf.2).backwards.output
    (Selected.Weighted.completed.get vertex).2.meaning

end NativeWord

end PhysicalCells

end Pieces

end Cuts

namespace SourceWords

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector.Basic (vectorOfFn)
open Purelib.Geometry.Surfaces.Triangulation.Turning
open Purelib.Geometry.Surfaces.Triangulation.Turning.Seam (Filling)
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence (coherentAdd_respects)
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Approximation.Gaussian.Arithmetic
open Reference.Seams
open Reference.Seams.Links.Rows.Weights
open Ordinary

/-- Every original occurrence reads its same saved physical unit source head. -/
@[expose] public def unitHead (corner : Corner Octahedron.owner) := UnitSources.head corner

/-- Every original occurrence reads its same original canonical quarter source head. -/
private def canonicalHead (corner : Corner Octahedron.owner) :=
  canonicalHeads (Radial.sector (Cells.quadrant corner.face) corner.position)

/-- Every original occurrence reads its same chronological radial cell-source output. -/
private def cellHead (corner : Corner Octahedron.owner) :=
  (Radial.Readings.outputs.get (Cells.quadrant corner.face)) corner.position

/-- The retained face occurrence word has the original checked permutation to cyclic face blocks. -/
public theorem face_word : List.Perm Reference.enumeration.faces
    Euler.faceWord := by
  have original := Corner.enumeration_faceBlocks Octahedron.owner
  rewrite [← Reference.enumeration.faces_eq] at original
  exact original

/-- The missing chronological face fold reads only the same original saved head bank. -/
private def cellFaces := Sum.sumList (Reference.enumeration.faces.map Incidence.Total.heads)

/-- The chronological face fold retains each complete original old-cell output operand. -/
private theorem cell_faces_original : cellFaces = Sum.sumList (Reference.enumeration.faces.map cellHead) :=
  congrArg Sum.sumList (Map.map_congr_left (fun corner _ =>
    Incidence.Total.heads_selected corner))

/-- The same saved canonical samplers retain their original exhaustive face occurrence order. -/
private def cellFaceGeometric := Sum.geometricList
  (Reference.enumeration.faces.map Incidence.Total.views)

/-- The checked face permutation adopts both actual old-cell folds and their retained original samplers. -/
private def cellReordered := Sum.reordering_ofObservations Incidence.Total.heads
  Incidence.Total.views Incidence.Total.views_original face_word cellFaces
  Incidence.Total.folds.2 cellFaceGeometric Incidence.Total.geometries.2 rfl rfl rfl rfl

/-- The chronological vertex fold retains the independent original vertex occurrence order. -/
private theorem cell_vertices_original : Incidence.Total.folds.1 =
    Sum.sumList (Reference.enumeration.vertices.map cellHead) :=
  congrArg Sum.sumList (Map.map_congr_left (fun corner _ =>
    Incidence.Total.heads_selected corner))

/-- Singleton rows retain the original executable corner code and its exact inverse. -/
private def rows : VectorData (List (Corner Octahedron.owner)) 24 :=
  vectorOfFn fun index => [Corner.ofCode Octahedron.owner index]

/-- The same coded row word recovers each complete original occurrence in order. -/
private theorem row_word : ∀ word : List (Corner Octahedron.owner),
    (word.map Corner.code).flatMap (fun index => rows index) = word
  | [] => rfl
  | corner :: remaining => by
      change rows corner.code ++ (remaining.map Corner.code).flatMap (fun index => rows index) = _
      dsimp only [rows]
      rewrite [vectorOfFn_apply, Corner.ofCode_code]
      exact congrArg (List.cons corner) (row_word remaining)

/-- One saved local controller compares its original singleton source words with their explicit zero tails. -/
private def row (target : Corner Octahedron.owner → CoherentNamed)
    (compare : ∀ corner, NamedEquivalent (unitHead corner).name (target corner).name) (index : Fin 24) :
    Sum.OutputComparison ((rows index).map unitHead) ((rows index).map target) := by
  let corner := Corner.ofCode Octahedron.owner index
  let zero := CoherentNamed.Coherence.exact 0
  refine ⟨CoherentNamed.add (unitHead corner) zero, CoherentNamed.add (target corner) zero,
    coherentAdd_respects _ _ _ _ (compare corner) (NamedEquivalent.refl zero.name), ?_, ?_⟩
  · dsimp only [rows]
    rewrite [vectorOfFn_apply]
    rfl
  · dsimp only [rows]
    rewrite [vectorOfFn_apply]
    rfl

/-- Canonical row comparisons read the same twenty-four completed parameter-change controllers. -/
private def canonicalRows := DependentVector.ofFn (row canonicalHead fun corner =>
  (physical_unit_meanings.get corner.face).get corner.position)

/-- Chronological row comparisons retain both saved local factors and the original old-cell controller. -/
private def cellRows := DependentVector.ofFn (row cellHead fun corner =>
  (physical_cell_meanings.get corner.face).get corner.position)

/-- Every canonical row reads the exact completed local controller and its explicit arithmetic tails. -/
private theorem canonicalRows_original (index : Fin 24) : canonicalRows.get index =
    row canonicalHead (fun corner => (physical_unit_meanings.get corner.face).get corner.position) index :=
  DependentVector.ofFn_get _ index

/-- Every chronological row reads the same completed two-factor local comparison. -/
private theorem cellRows_original (index : Fin 24) : cellRows.get index =
    row cellHead (fun corner => (physical_cell_meanings.get corner.face).get corner.position) index :=
  DependentVector.ofFn_get _ index

/-- The only new physical whole source is its arithmetic fold in the original face order. -/
public def unitFaces := Sum.sumList (Reference.enumeration.faces.map unitHead)

/-- The canonical occurrence fold reads only the same original four canonical source heads. -/
private def canonicalFaces := Sum.sumList (Reference.enumeration.faces.map canonicalHead)

/-- The physical vertex fold keeps the original independent link occurrence order. -/
@[expose] public def unitVertices := Sum.sumList (Reference.enumeration.vertices.map unitHead)

/-- The genuine local parameter controllers compare both supplied original face-ordered whole words. -/
private def canonicalFold := Sum.flatMap_ofObservations rows rows unitHead canonicalHead canonicalRows
  (Reference.enumeration.faces.map (fun corner : Corner Octahedron.owner => corner.code)) unitFaces canonicalFaces
  (congrArg (fun word : List (Corner Octahedron.owner) => Sum.sumList (word.map unitHead))
    (row_word Reference.enumeration.faces)).symm
  (congrArg (fun word : List (Corner Octahedron.owner) => Sum.sumList (word.map canonicalHead))
    (row_word Reference.enumeration.faces)).symm

/-- Both supplied canonical comparison operands remain exactly their retained complete whole values. -/
private theorem canonicalFold_original : canonicalFold.first = unitFaces ∧ canonicalFold.last = canonicalFaces :=
  Sum.flatMap_ofObservations_original rows rows unitHead canonicalHead canonicalRows
    (Reference.enumeration.faces.map (fun corner : Corner Octahedron.owner => corner.code)) unitFaces canonicalFaces _ _

/-- The chronological face comparison adopts the existing old-cell whole without observing it again. -/
private def cellFaceFold := Sum.flatMap_ofObservations rows rows unitHead cellHead cellRows
  (Reference.enumeration.faces.map (fun corner : Corner Octahedron.owner => corner.code)) unitFaces cellFaces
  (congrArg (fun word : List (Corner Octahedron.owner) => Sum.sumList (word.map unitHead))
    (row_word Reference.enumeration.faces)).symm
  (cell_faces_original.trans (congrArg (fun word : List (Corner Octahedron.owner) => Sum.sumList (word.map cellHead))
    (row_word Reference.enumeration.faces)).symm)

/-- The retained chronological face operands are the physical fold and the same original old-cell fold. -/
private theorem cellFaceFold_original : cellFaceFold.first = unitFaces ∧
    cellFaceFold.last = cellFaces :=
  Sum.flatMap_ofObservations_original rows rows unitHead cellHead cellRows
    (Reference.enumeration.faces.map (fun corner : Corner Octahedron.owner => corner.code)) unitFaces cellFaces _ _

/-- The same saved local factors also compare the original vertex-ordered source folds. -/
private def cellVertexFold := Sum.flatMap_ofObservations rows rows unitHead cellHead cellRows
  (Reference.enumeration.vertices.map (fun corner : Corner Octahedron.owner => corner.code))
  unitVertices Incidence.Total.folds.1
  (congrArg (fun word : List (Corner Octahedron.owner) => Sum.sumList (word.map unitHead))
    (row_word Reference.enumeration.vertices)).symm
  (cell_vertices_original.trans (congrArg (fun word : List (Corner Octahedron.owner) => Sum.sumList (word.map cellHead))
    (row_word Reference.enumeration.vertices)).symm)

/-- The retained chronological vertex operands keep both original completed whole owners. -/
private theorem cellVertexFold_original : cellVertexFold.first = unitVertices ∧
    cellVertexFold.last = Incidence.Total.folds.1 :=
  Sum.flatMap_ofObservations_original rows rows unitHead cellHead cellRows
    (Reference.enumeration.vertices.map (fun corner : Corner Octahedron.owner => corner.code))
    unitVertices Incidence.Total.folds.1 _ _

/-- Physical unit sources have their genuine face-ordered canonical-source meaning through retained local payments. -/
private def canonical_meaning : NamedEquivalent unitFaces.name canonicalFaces.name := by
  have retained := canonicalFold.comparison
  rewrite [canonicalFold_original.2, canonicalFold_original.1] at retained
  exact retained

/-- The physical face word compares to the same original chronological cell word with all local factors retained. -/
private def cell_face_meaning : NamedEquivalent unitFaces.name Incidence.Total.folds.2.name := by
  have retained := cellFaceFold.comparison
  rewrite [cellFaceFold_original.2, cellFaceFold_original.1] at retained
  exact retained.trans cellReordered

/-- The physical vertex word compares to the original old-cell link word through those same local controllers. -/
private def cell_vertex_meaning : NamedEquivalent unitVertices.name Incidence.Total.folds.1.name := by
  have retained := cellVertexFold.comparison
  rewrite [cellVertexFold_original.2, cellVertexFold_original.1] at retained
  exact retained

/-- The two physical source words have their genuine checked ordering through both saved chronological folds. -/
public def ordered : NamedEquivalent unitVertices.name unitFaces.name :=
  cell_vertex_meaning.trans (Incidence.Total.reordered.trans cell_face_meaning.symm)

/-- The original vertex expression reads the same physical unit heads and retained half-period owner. -/
@[expose] public def output := Expression.sourceReading (realization := Reference.realization.bank)
  Euler.half unitHead (Expression.totalContribution (orders := Octahedron.orders))

/-- The physical expression normalizes to its actual face-ordered source word and retained half-period owner. -/
private def normalized : NamedEquivalent output.name
    (CoherentNamed.add (Multiple.intMultiple
      (2 * (Octahedron.surface.interiorVertices.length : Int) + (Octahedron.surface.boundaryVertices.length : Int))
      Euler.half) (CoherentNamed.neg unitFaces)).name :=
  (Incidence.Total.normalized unitHead unitVertices rfl).trans
    (coherentAdd_respects _ _ _ _ (NamedEquivalent.refl _) (coherentNeg_respects _ _ ordered))

/-- Actual local source correspondences identify the physical expression with the saved chronological expression.

Both independent vertex words and the original half-period remain operands.
The existing source normalization transports their genuine paid comparison;
no winding count, output equality or curvature identity is a premise.
-/
public def meaning : NamedEquivalent output.name Incidence.Total.output.name :=
  (Incidence.Total.normalized unitHead unitVertices rfl).trans
    ((coherentAdd_respects _ _ _ _ (NamedEquivalent.refl _)
      (coherentNeg_respects _ _ cell_vertex_meaning)).trans
        (Incidence.Total.normalized Incidence.Total.heads
          Incidence.Total.folds.1 rfl).symm)

/-- The existing curvature source adopts the same physical unit expression while retaining its ordinary source. -/
public def curvature : NamedEquivalent Reference.Curved.Curvature.Surface.output.name
    (CoherentNamed.add output Incidence.Total.ordinaryWhole).name :=
  Incidence.Balance.curvature.trans
    (coherentAdd_respects _ _ _ _ meaning.symm (NamedEquivalent.refl _))

/-- The new source reading retains the complete original canonical-minus-filled interior correction. -/
@[expose] public def residual := Sum.sumList [Links.balance.folds.1,
  CoherentNamed.neg (CoherentNamed.add output Incidence.Total.ordinaryWhole),
  Incidence.Balance.negativeInterior]

/-- The original source balance has the genuine physical unit-source word and its full retained residual.

Only the corner-source reading is transported through actual cached local
substitution controllers. Boundary, ordinary source, developed/interior
and canonical-minus-filled operands retain their complete original values.
-/
public def source_balance : NamedEquivalent Links.balance.output.name residual.name := by
  let before := Incidence.Balance.negativeContribution
  let after := CoherentNamed.neg (CoherentNamed.add output Incidence.Total.ordinaryWhole)
  let tail := CoherentNamed.add Incidence.Balance.negativeInterior (CoherentNamed.Coherence.exact 0)
  have middle : NamedEquivalent before.name after.name := coherentNeg_respects _ _
    (coherentAdd_respects _ _ _ _ meaning.symm (NamedEquivalent.refl _))
  have changed := coherentAdd_respects before after tail tail middle (NamedEquivalent.refl _)
  exact Incidence.Balance.source_balance.trans
    (coherentAdd_respects _ _ _ _ (NamedEquivalent.refl _) changed)

/-- The complete physical source residual keeps the original independently computed coefficient and canonical period. -/
private def residual_reading : NamedEquivalent residual.name
    (CoherentNamed.mul (CoherentNamed.Coherence.exact
      (Filling.physicalSourceResidual Links.cached Links.observed
        Links.components Links.componentObserved : Canonical)) canonicalFolds.1).name :=
  source_balance.symm.trans Links.reading

namespace Native

open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Reference.Curved.Corners.Scans.Radial
open Reference.Curved.Corners.Scans.Radial.Readings.ReferenceHalves
open Reference.Curved.Corners.Scans.Radial.Readings.ReferenceHalves.Incidence (halfIndex)
open Ordinary.Incidence

/-- Each actual pole keeps the zero source while a nonradial corner selects its saved complementary half head. -/
@[expose] public def phaseHead (corner : Corner Octahedron.owner) : CoherentNamed :=
  if corner.position.val = 0 then CoherentNamed.Coherence.exact 0
  else Sources.Phase.head (Cells.quadrant corner.face)
    (halfIndex (if corner.position.val = 1 then 0 else 1))

/-- The first nonradial source word retains its original phase then native-reference programme owners. -/
private theorem initial_word (corner : Corner Octahedron.owner) (position : corner.position.val = 1) :
    Cuts.Pieces.word corner = [Sources.Phase.program (Cells.quadrant corner.face) (halfIndex 0),
      referenceProgram (sector (Cells.quadrant corner.face) corner.position) corner.position] := by
  rewrite [Cuts.Pieces.word_original]
  change [Cuts.Pieces.program corner 0, Cuts.Pieces.program corner 1] = _
  rewrite [(Cuts.Pieces.initial_owners corner position).1, (Cuts.Pieces.initial_owners corner position).2]
  rfl

/-- The last actual nonradial word retains native reference first and complementary phase second. -/
private theorem terminal_word (corner : Corner Octahedron.owner) (position : corner.position.val = 2) :
    Cuts.Pieces.word corner = [referenceProgram (sector (Cells.quadrant corner.face) corner.position) corner.position,
      Sources.Phase.program (Cells.quadrant corner.face) (halfIndex 1)] := by
  rewrite [Cuts.Pieces.word_original]
  change [Cuts.Pieces.program corner 0, Cuts.Pieces.program corner 1] = _
  rewrite [(Cuts.Pieces.terminal_owners corner position).1, (Cuts.Pieces.terminal_owners corner position).2]
  rfl

/-- The actual two-piece source splits into its native and complementary head at every retained occurrence.

The supplied physical-unit controller and original exhaustive half-word
controller remain the same two completed observations. Actual piece maps
and their paid Chain bound remain separately retained by the piece owner.
-/
public def localMeaning (corner : Corner Octahedron.owner) : NamedEquivalent (unitHead corner).name
    (CoherentNamed.add (Euler.heads corner) (phaseHead corner)).name := by
  rcases corner with ⟨face, position⟩
  refine Fin.cases ?_ (fun second => Fin.cases ?_
    (fun last => Fin.cases ?_ (fun empty => Fin.elim0 empty) last) second) position
  · rewrite [Euler.heads_selected]
    exact ((physical_unit_meanings.get face).get 0).trans (Add.coherentAdd_zero_right _).symm
  · have same := Cuts.Pieces.meaning (⟨face, 1⟩ : Corner Octahedron.owner)
    rewrite [Euler.heads_selected]
    have expanded := halves_original (sector (Cells.quadrant face) 1)
    have trimmed := coherentAdd_respects
      (Sources.heads (sector (Cells.quadrant face) 1) (halfIndex 0))
      (Sources.heads (sector (Cells.quadrant face) 1) (halfIndex 0))
      (CoherentNamed.add (Sources.heads (sector (Cells.quadrant face) 1) (halfIndex 1))
        (CoherentNamed.Coherence.exact 0))
      (Sources.heads (sector (Cells.quadrant face) 1) (halfIndex 1))
      (NamedEquivalent.refl _) (Add.coherentAdd_zero_right _)
    have actual := Eq.ndrec (motive := fun target : CoherentNamed =>
      NamedEquivalent (unitHead (⟨face, 1⟩ : Corner Octahedron.owner)).name target.name) same expanded
    exact actual.trans (trimmed.trans (Add.coherentAdd_comm _ _))
  · have same := Cuts.Pieces.meaning (⟨face, 2⟩ : Corner Octahedron.owner)
    rewrite [Euler.heads_selected]
    have expanded := halves_original (sector (Cells.quadrant face) 2)
    have trimmed := coherentAdd_respects
      (Sources.heads (sector (Cells.quadrant face) 2) (halfIndex 0))
      (Sources.heads (sector (Cells.quadrant face) 2) (halfIndex 0))
      (CoherentNamed.add (Sources.heads (sector (Cells.quadrant face) 2) (halfIndex 1))
        (CoherentNamed.Coherence.exact 0))
      (Sources.heads (sector (Cells.quadrant face) 2) (halfIndex 1))
      (NamedEquivalent.refl _) (Add.coherentAdd_zero_right _)
    have actual := Eq.ndrec (motive := fun target : CoherentNamed =>
      NamedEquivalent (unitHead (⟨face, 2⟩ : Corner Octahedron.owner)).name target.name) same expanded
    exact actual.trans trimmed

/-- The same retained local source decomposition derives the complementary source as a genuine difference. -/
@[expose] public def localDifference (corner : Corner Octahedron.owner) : NamedEquivalent (phaseHead corner).name
    (CoherentNamed.add (unitHead corner) (CoherentNamed.neg (Euler.heads corner))).name := by
  let reference := Euler.heads corner
  let phase := phaseHead corner
  let opposite := CoherentNamed.neg reference
  have replaced := coherentAdd_respects (unitHead corner) (CoherentNamed.add reference phase)
    opposite opposite (localMeaning corner) (NamedEquivalent.refl _)
  have swapped := coherentAdd_respects (CoherentNamed.add reference phase) (CoherentNamed.add phase reference)
    opposite opposite (Add.coherentAdd_comm reference phase) (NamedEquivalent.refl _)
  have cancel := coherentAdd_respects phase phase (CoherentNamed.add reference opposite)
    (CoherentNamed.Coherence.exact 0) (NamedEquivalent.refl _) (Neg.coherentAdd_neg_right reference)
  exact (replaced.trans (swapped.trans ((Add.coherentAdd_assoc phase reference opposite).trans
    (cancel.trans (Add.coherentAdd_zero_right phase))))).symm

/-- Retain the native reference heads in the same original face word as the physical unit sources. -/
public def nativeFaces := Sum.sumList (Reference.enumeration.faces.map Euler.heads)

/-- Retain the actual complementary heads in that same original face occurrence order, including its zero pole slots. -/
public def phaseFaces := Sum.sumList (Reference.enumeration.faces.map phaseHead)

/-- The geometric fold reads only the original saved native-head samplers in the retained face order. -/
public def nativeGeometric := Sum.geometricList (Reference.enumeration.faces.map Euler.views)

/-- The checked original face permutation identifies the native fold with its same saved cyclic-face whole. -/
public def nativeReordered := Sum.reordering_ofObservations Euler.heads Euler.views Euler.views_original
  face_word nativeFaces Euler.folds.2 nativeGeometric Euler.geometries.2 rfl rfl rfl rfl

/-- Genuine local source decompositions determine the ordered physical-minus-native source fold before calibration. -/
public def difference : NamedEquivalent phaseFaces.name
    (CoherentNamed.add unitFaces (CoherentNamed.neg nativeFaces)).name :=
  Sum.difference_ofObservations unitHead Euler.heads phaseHead
    (fun corner first last phase firstOriginal lastOriginal phaseOriginal => by
      cases firstOriginal
      cases lastOriginal
      cases phaseOriginal
      exact localDifference corner)
    Reference.enumeration.faces unitFaces nativeFaces phaseFaces rfl rfl rfl

/-- The original cached source correspondences identify the complementary word with its saved nonlinear ordinary source.

Both complete source operands and the original face word remain retained.
Local native-half and complementary-half choices are resolved before these
actual source-fold transports; no period, winding total or residual balance
is used to identify the two source words.
-/
public def ordinaryMeaning : NamedEquivalent phaseFaces.name Total.ordinaryWhole.name :=
  difference.trans ((coherentAdd_respects _ _ _ _
    (cell_face_meaning.trans (Total.reordered.symm.trans Total.curved_order))
    (coherentNeg_respects _ _ (nativeReordered.trans
      (Total.referenceReordered.symm.trans Total.reference_order)))).trans Total.difference.symm)

/-- Genuine half-source calibration identifies the ordered complementary word with the retained signed internal phase.

The prior word comparison retains each actual native and complementary
half. Original exhaustive half and quarter partitions and saved nonlinear
frame-source controllers calibrate their common period. The independently
scanned phase winding is not used, and no full filling residual is set zero.
-/
private def phaseMeaning : NamedEquivalent phaseFaces.name InternalPhases.Source.output.name :=
  ordinaryMeaning.trans (Sources.Phase.native_source_fold.trans
    (InternalPhases.Source.period_reading.trans
      (Multiple.intMultiple_mul Links.Frame.period 2)).symm)

/-- Actual physical and native corner-source folds differ by the same retained twelve-cell phase source. -/
private def phaseDifference : NamedEquivalent
    (CoherentNamed.add unitFaces (CoherentNamed.neg nativeFaces)).name InternalPhases.Source.output.name :=
  difference.symm.trans phaseMeaning

/-- The physical-minus-native source correction retains its genuine opposite original frame-programme interpretation. -/
private def frameMeaning : NamedEquivalent
    (CoherentNamed.add unitFaces (CoherentNamed.neg nativeFaces)).name
      (CoherentNamed.neg QuotientTrace.quotientOutput).name :=
  phaseDifference.trans InternalPhases.Source.frame_reading

end Native

end SourceWords

end Purelib.Examples.Geometry.Sphere.Reference.Seams.ReferenceFrames.Chords.CornerInputs.Readings
