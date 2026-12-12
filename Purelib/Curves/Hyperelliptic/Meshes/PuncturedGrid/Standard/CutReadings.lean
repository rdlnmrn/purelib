module
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Data.Rat.Fraction
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Gaussian.Norm.Sum.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Rational.Box.Basic
import Purelib.LinearAlgebra.Alternating.Handle.Basic
import Purelib.LinearAlgebra.Alternating.NormalForm.Basic
import Purelib.Polynomial.Geometry.ClearPath

import Purelib.Curves.Hyperelliptic.Branches.BranchCellBank
import Purelib.Curves.Hyperelliptic.Branches.BranchConfiguration
import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.MeshEdgeContainment
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.MeshPathWalks
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Standard.BoundaryReadings
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Standard.TourIntersection
import Purelib.Curves.Hyperelliptic.Integration.PreparedRefinementPrograms
import Purelib.Curves.Hyperelliptic.Meshes.FramedPuncturedGrid
import Purelib.Curves.Hyperelliptic.Meshes.GridLiftedMesh
import Purelib.Curves.Hyperelliptic.Meshes.LiftedPuncturedGrid
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces
import Purelib.Curves.Hyperelliptic.Periods.PreparedRootClosedPeriodBank
import Purelib.Roots.SquareRoot.Grid.LiftedVertices
import Purelib.Roots.SquareRoot.Grid.RootEdgeBank
import Purelib.Roots.SquareRoot.Grid.RootFrames
import Purelib.Topology.Polygon.Stokes
import Purelib.Topology.Surface.Boundary.BoundaryCoordinates
import Purelib.Topology.Surface.Cut.IntegralPairing
import Purelib.Topology.Surface.Sewing.SewingRetraction
import Purelib.Topology.Surface.Sewing.VertexSewing
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Standard.GroupedBoundary
import Init.Prelude
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Purelib.Approximation.Rational.Budget.Aggregate
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Curves.Hyperelliptic.Branches.FramedBranchCellBank
import Purelib.Curves.Hyperelliptic.Integration.Algebraic.Period
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Cut.BoundaryWord
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Cut.Forest
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.ScalarBudgets
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.RequestedStandardPeriods
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Standard.PeriodReadback
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Standard.SharedPeriods
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Standard.TourCoordinates
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Standard.TourFaces
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Standard.TourRetraction
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Standard.TourSpanning
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.TriangleCornerSources
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.TrianglePrimitiveReadings
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.WalkFaceAssignments
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Vector.Basic
import Purelib.Geometry.Path.Gaussian.Lifted.Family
import Purelib.Geometry.Rational.Box.Sample
import Purelib.Integration.Polynomial.Gaussian.Path.Basic
import Purelib.Integration.Program.Gaussian.Basic
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Geometry.Grid.Walks
import Purelib.Curves.Hyperelliptic.Integration.PreparedOwnerClosedBridges
import Purelib.Approximation.InverseRootPolynomial
import Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix
import Purelib.Curves.Hyperelliptic.Readings.PreparedBoundaryClosure
import Purelib.Curves.Hyperelliptic.Readings.PreparedBoundaryGluing
import Purelib.Curves.Hyperelliptic.Topology.PreparedCycleModels
import Purelib.Roots.State.WindingOne.Basic
import Purelib.Topology.Surface.Cut.BoundaryWord
import Purelib.Topology.Surface.Cut.Patch
import Purelib.Topology.Surface.Cut.Spanning
import Purelib.Topology.Surface.Sewing.PrimitiveSewing
import Purelib.Topology.Surface.Sewing.SewingConnected
import Purelib.Topology.Surface.Sewing.SewingTree
import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts
import Purelib.Tactic.Ring

open Purelib.Data.Gaussian.Norm

open Purelib

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Standard

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Standard.TourIntersection

open Purelib.Data.Rat

open Purelib.Curves.Hyperelliptic.Integration

open Purelib.Curves.Hyperelliptic.Meshes.GridLiftedMesh

open Purelib.Topology.Polygon

open Purelib.Topology.Surface.Boundary.BoundaryCoordinates

open Purelib.Topology.Surface.Sewing

open Purelib.Topology.Surface.Sewing.VertexSewing

public section

/-! Standard period samples read in the actual cut coordinates. Physical,
signed-face and chart-change terms remain separate executable caches.
Chart-change charges record the actual retained occurrences; they are not
assumed to vanish when a coordinate path closes. -/

namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Standard.CutReadings.PathFaces

open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open _root_.Purelib.Polynomial.Geometry (ClearPath)
open Purelib.Topology.Polygon.Stokes (OrientedEdge)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Topology.Surface.Sewing.SewingRetraction (wordValue)
open Purelib.Curves.Hyperelliptic.Branches (BranchCellBank)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces (PuncturedFaces)
open Purelib.Curves.Hyperelliptic.Meshes.GridLiftedMesh (LiftedMesh)
open Purelib.Curves.Hyperelliptic.Meshes.GridLiftedMesh.LiftedMesh (PathFaces)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.MeshPathWalks (EdgeRoute)
open _root_.Purelib.Data.Gaussian.Norm.Sum.Basic (gaussianSum)

variable {genus : Nat} {curve : HyperellipticCurve genus} {branches :
  Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchCellBank curve branches
    higher}
  {frames : Roots.SquareRoot.Grid.RootFrames bank.grid} {vertices :
    Roots.SquareRoot.Grid.LiftedVertices.VertexBank bank.grid} {edges :
    Roots.SquareRoot.Grid.RootEdgeBank frames}
  {faces : PuncturedFaces bank} {mesh :
    LiftedMesh vertices edges faces}
  {ambient : Geometry.Rational.Box} {start finish : Canonical} {path
    : ClearPath curve.polynomial ambient start finish}

/-- The finite sum of retained route discrepancies is the reading sum minus the indexed edge-word value. -/
theorem valuation_difference (assigned : LiftedMesh.PathFaces mesh path)
    (reading : (edge : Stokes.OrientedEdge vertices.count) → EdgeRoute mesh edge →
      Canonical)
    (value : Stokes.OrientedEdge vertices.count → Canonical) :
    Sum.Basic.gaussianSum (assigned.values fun edge route => reading edge route - value edge) =
      Sum.Basic.gaussianSum (assigned.values reading) - SewingRetraction.wordValue value
        assigned.indexed := by
  induction assigned with
  | nil => change (0 : Canonical) = 0 - 0; ring1
  | cons first rest ih =>
      change (_ - _) + _ = (_ + _) - (_ + _)
      rw [ih]
      ring1

end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Standard.CutReadings.PathFaces

namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Standard.CutReadings.IntersectionRow

open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic renaming Canonical -> Gaussian
open Purelib.Curves.Hyperelliptic.Meshes (FramedPuncturedGrid LiftedPuncturedGrid)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks (FaceDomainBank)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Standard.TourIntersection (IntersectionRow)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Standard.BoundaryReadings (StandardBoundaryReadings)
open Purelib.Topology.Polygon.Stokes
open Purelib.LinearAlgebra.Gaussian.QuadraticForm (GaussianMatrix)
open Purelib.Topology.Surface.Sewing.SewingRetraction (wordValue faceValue)
open Purelib.Topology.Surface.Boundary.BoundaryCoordinates (WordCoordinates)
open _root_.Purelib.Data.Gaussian.Norm.Sum.Basic (gaussianSum)
open Purelib.Data.Gaussian.Norm.Sum.Basic (gaussianNormSqSum)
open _root_.Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Curves.Hyperelliptic.Integration.PreparedRefinementPrograms (rawPeriodDataOfData)
open Purelib.Curves.Hyperelliptic.Periods.PreparedRootClosedPeriodBank
open Purelib.Topology.Surface.Sewing.VertexSewing.OrientedEdge (map)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Standard.GroupedBoundary (a_boundary_error_ofPeriod
  b_boundary_error_ofPeriod)

variable {genus : Nat} {curve : HyperellipticCurve genus} {branches :
  Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree}
  {base : FramedPuncturedGrid curve
    (Branches.BranchConfiguration.configurationOfData curve branches).branches higher}
  {lifted : LiftedPuncturedGrid base}
  {integral : Topology.Surface.Cut.IntegralPairing.CutBoundaryWord lifted.cutBoundaryWord}
  {index differential : Fin genus} {row :
    IntersectionRow lifted integral index}
  {minimum : Nat} {target : Rational} {domains :
    FaceDomainBank lifted.frames base.faces.regulars}
  {extraPoints : List Gaussian}

/-- Exact chart-change, charge, total and expected-value laws for `CutReading`. -/
structure CutReadingLaws (handle physical faces : Gaussian) (increments : List Gaussian)
    (expected : Gaussian) (changes : List Gaussian) (correction : Gaussian)
    (charge : Rational) (total : Gaussian) : Prop where
  /-- The retained changes are exactly the supplied increments. -/
  changes_eq : changes = increments
  /-- The correction is the Gaussian sum of the retained changes. -/
  correction_eq : correction = gaussianSum changes
  /-- The charge is the occurrence count times the sum of squared increment norms. -/
  charge_eq : charge = (changes.length : Rational) * gaussianNormSqSum changes
  /-- The squared norm of the correction is at most its retained finite charge. -/
  correction_bound : Basic.normSq correction ≤ charge
  /-- The total retains handle, physical, signed-face and chart-change contributions separately. -/
  total_eq : total = handle + physical + faces + correction
  /-- The complete corrected value equals the original expected reading. -/
  expected_eq : total = expected

/-- One corrected cut-coordinate reading. The full occurrence list and its finite Cauchy--Schwarz charge are retained
for the subsequent seam budget. -/
structure CutReading (handle physical faces : Gaussian) (increments : List Gaussian)
    (expected : Gaussian) where
  /-- The retained chart-change increments in their original occurrence order. -/
  changes : List Gaussian
  /-- The cached total chart-change correction. -/
  correction : Gaussian
  /-- The cached finite squared-norm charge for the chart changes. -/
  charge : Rational
  /-- The cached complete corrected cut-coordinate value. -/
  total : Gaussian
  /-- Exact chart-change, charge, total and expected-value laws for this cut reading. -/
  laws : CutReadingLaws handle physical faces increments expected changes correction charge total

constructive_injectivity CutReading

namespace CutReading

/-- The retained changes are exactly the supplied increments. -/
theorem changes_eq {handle physical faces expected : Gaussian} {increments : List Gaussian}
    (reading : CutReading handle physical faces increments expected) :
    reading.changes = increments :=
  reading.laws.changes_eq

/-- The correction is the Gaussian sum of the retained changes. -/
theorem correction_eq {handle physical faces expected : Gaussian} {increments : List Gaussian}
    (reading : CutReading handle physical faces increments expected) :
    reading.correction = gaussianSum reading.changes :=
  reading.laws.correction_eq

/-- The charge is the occurrence count times the sum of squared increment norms. -/
theorem charge_eq {handle physical faces expected : Gaussian} {increments : List Gaussian}
    (reading : CutReading handle physical faces increments expected) :
    reading.charge = (reading.changes.length : Rational) * gaussianNormSqSum reading.changes :=
  reading.laws.charge_eq

/-- The squared norm of the correction is at most its retained finite charge. -/
theorem correction_bound {handle physical faces expected : Gaussian} {increments : List Gaussian}
    (reading : CutReading handle physical faces increments expected) :
    Basic.normSq reading.correction ≤ reading.charge :=
  reading.laws.correction_bound

/-- The total retains handle, physical, signed-face and chart-change contributions separately. -/
theorem total_eq {handle physical faces expected : Gaussian} {increments : List Gaussian}
    (reading : CutReading handle physical faces increments expected) :
    reading.total = handle + physical + faces + reading.correction :=
  reading.laws.total_eq

/-- The complete corrected value equals the original expected reading. -/
theorem expected_eq {handle physical faces expected : Gaussian} {increments : List Gaussian}
    (reading : CutReading handle physical faces increments expected) :
    reading.total = expected :=
  reading.laws.expected_eq

end CutReading

/-- Removing the chart correction costs its retained finite charge. The physical and signed-face terms are still part of
the cut expression. -/
theorem CutReading.comparison_bound {handle physical faces expected sample : Gaussian}
    {increments : List Gaussian} (reading :
      CutReading handle physical faces
      increments expected)
    {target : Rational} (accurate : Basic.normSq (expected - sample) < target) :
    Basic.normSq (handle + physical + faces - sample) < 2 * (reading.charge + target) := by
  have equal : handle + physical + faces - sample =
      -reading.correction + (expected - sample) := by
    calc
      _ = -reading.correction + (handle + physical + faces + reading.correction - sample) := by ring1
      _ = _ := congrArg (fun scalar => -reading.correction + (scalar - sample))
        (reading.total_eq.symm.trans reading.expected_eq)
  rw [equal]
  have correction := reading.correction_bound
  have bounded := Bounds.normSq_add_le_two
    (-reading.correction) (expected - sample)
  rw [Basic.normSq_neg] at bounded
  apply bounded.trans_lt
  apply Fraction.Order.Arithmetic.mul_lt_mul_of_pos_left_direct (by decide : (0 : Rational) < 2)
  exact (Fraction.Order.Arithmetic.add_le_add_right_direct correction _).trans_lt
    (Fraction.Order.Arithmetic.add_lt_add_left_direct accurate reading.charge)

namespace StandardBoundaryReadings

variable (readings :
  StandardBoundaryReadings row differential
  minimum target domains extraPoints)
  (value : Stokes.OrientedEdge lifted.vertices.count → Gaussian)
  (anti : ∀ edge, value edge.reverse = -value edge)

/-- Read the actual A spanning coefficients, physical row and signed face correction together with the retained
primitive-chart changes. -/
@[expose] def a_cutReading :
    CutReading
      (WordCoordinates.combine row.span.a.coefficients (fun index => WordCoordinates.combine (integral.paired index)
        (fun column => value (OrientedEdge.map lifted.cutPolygon.patch.cut.vertexLabels
          (lifted.cutBoundaryWord.alphabet.generators column)))))
      (WordCoordinates.combine row.span.a.physical
        (fun column => value (OrientedEdge.map lifted.cutPolygon.patch.cut.vertexLabels
          (lifted.cutBoundaryWord.alphabet.generators column))))
      (SewingRetraction.faceValue lifted.mesh.triangulation.faces value row.coordinates.routes.a.correction)
      (row.pair.aFaces.geometry.values fun edge route => route.sourceEdge.increment readings.triangles.values - value
        edge)
      (Sum.Basic.gaussianSum (row.pair.aFaces.geometry.values fun _ route =>
        route.sourceEdge.increment readings.triangles.values)) := by
  let changes := row.pair.aFaces.geometry.values fun edge route => route.sourceEdge.increment readings.triangles.values
    - value edge
  let correction := Sum.Basic.gaussianSum changes
  refine ⟨changes, correction,
    (changes.length : Rational) * Sum.Basic.gaussianNormSqSum changes, _,
    ⟨rfl, rfl, rfl, (by
        simpa only [Basic.normSq_eq_canonical]
          using Sum.Basic.normSq_gaussianSum_le changes), rfl, ?_⟩⟩
  rw [← row.span.a_value value anti]
  have equal := PathFaces.valuation_difference
    row.pair.aFaces.geometry
    (fun _ route => route.sourceEdge.increment readings.triangles.values) value
  change SewingRetraction.wordValue value row.pair.aFaces.geometry.indexed +
    Sum.Basic.gaussianSum changes = _
  change Sum.Basic.gaussianSum changes = _ at equal
  rw [equal]
  ring1

/-- Read the actual B spanning coefficients, physical row and signed face correction together with the retained
primitive-chart changes. -/
@[expose] def b_cutReading :
    CutReading
      (WordCoordinates.combine row.span.b.coefficients (fun index => WordCoordinates.combine (integral.paired index)
        (fun column => value (OrientedEdge.map lifted.cutPolygon.patch.cut.vertexLabels
          (lifted.cutBoundaryWord.alphabet.generators column)))))
      (WordCoordinates.combine row.span.b.physical
        (fun column => value (OrientedEdge.map lifted.cutPolygon.patch.cut.vertexLabels
          (lifted.cutBoundaryWord.alphabet.generators column))))
      (SewingRetraction.faceValue lifted.mesh.triangulation.faces value row.coordinates.routes.b.correction)
      (row.pair.bFaces.geometry.values fun edge route => route.sourceEdge.increment readings.triangles.values - value
        edge)
      (Sum.Basic.gaussianSum (row.pair.bFaces.geometry.values fun _ route =>
        route.sourceEdge.increment readings.triangles.values)) := by
  let changes := row.pair.bFaces.geometry.values fun edge route => route.sourceEdge.increment readings.triangles.values
    - value edge
  let correction := Sum.Basic.gaussianSum changes
  refine ⟨changes, correction,
    (changes.length : Rational) * Sum.Basic.gaussianNormSqSum changes, _,
    ⟨rfl, rfl, rfl, (by
        simpa only [Basic.normSq_eq_canonical]
          using Sum.Basic.normSq_gaussianSum_le changes), rfl, ?_⟩⟩
  rw [← row.span.b_value value anti]
  have equal := PathFaces.valuation_difference
    row.pair.bFaces.geometry
    (fun _ route => route.sourceEdge.increment readings.triangles.values) value
  change SewingRetraction.wordValue value row.pair.bFaces.geometry.indexed +
    Sum.Basic.gaussianSum changes = _
  change Sum.Basic.gaussianSum changes = _ at equal
  rw [equal]
  ring1

variable
  {raw : List (LinearAlgebra.Alternating.Handle.Basic.PivotIndices lifted.cutBoundaryWord.alphabet.count)}
  (normal : LinearAlgebra.Alternating.NormalForm integral.paired raw)
  (period : PreparedCycleModels.RootClosedPeriodRow curve)
  (periodEq : period =
    (PreparedCycleModels.RootClosedPeriodBank.ofData curve
    branches).rows index)

/-- The complete corrected cut expression approximates the original standard A program on every later stage. No
transport equality is requested. -/
theorem a_cutReading_accurate
    (readings : BoundaryReadings.StandardBoundaryReadings (IntersectionRow.ofPeriod lifted integral normal index period
      periodEq)
      differential minimum target domains extraPoints)
    (stage : Nat) (later : readings.original.comparison.stage ≤ stage) :
    Basic.normSq
      ((a_cutReading
      readings value anti).total -
      (((PreparedRefinementPrograms.rawPeriodDataOfData curve branches).aProgram differential index).integral.model
        stage).integralSample) < target := by
  rw
    [(a_cutReading
    readings value anti).expected_eq]
  exact GroupedBoundary.a_boundary_error_ofPeriod normal period periodEq readings stage later

/-- The complete corrected cut expression approximates the original standard B program on every later stage. No
transport equality is requested. -/
theorem b_cutReading_accurate
    (readings : BoundaryReadings.StandardBoundaryReadings (IntersectionRow.ofPeriod lifted integral normal index period
      periodEq)
      differential minimum target domains extraPoints)
    (stage : Nat) (later : readings.original.comparison.stage ≤ stage) :
    Basic.normSq
      ((b_cutReading
      readings value anti).total -
      (((PreparedRefinementPrograms.rawPeriodDataOfData curve branches).bProgram differential index).integral.model
        stage).integralSample) < target := by
  rw
    [(b_cutReading
    readings value anti).expected_eq]
  exact GroupedBoundary.b_boundary_error_ofPeriod normal period periodEq readings stage later

end StandardBoundaryReadings
end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Standard.CutReadings.IntersectionRow
