module

public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Period.Winding.Boundary
public import Purelib.RationalFunctions.Curve.Turning.HalfPlane.Canonical.Word
import Purelib.RationalFunctions.Curve.Turning.HalfPlane.Canonical.Word.Closed
import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.Winding

/-! # Signed period readings of the original calibrated exterior components -/

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.BoundaryJets

open Purelib.Approximation.Gaussian.Coherent
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Fin.Bijection (Component)
open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Field Connection)
open Purelib.Geometry.Rational.Plane.Turn (Lifted)
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Integration
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
open Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared.CoverSources.Chords (WordInputs)
open Purelib.Riemann.Periods
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)

variable {bankCount vertexCount : Nat}
  {strips : Fin bankCount → GraphStrip} {cuts : Fin bankCount → List Rational}
  {points : Fin vertexCount → Point Rational} {layout : Sewing strips cuts points}
  {identifications : layout.Identifications} {prepared : layout.Preparation identifications}
  {accepted : prepared.Accepted} {metric : Field} {partials : Field.Expressions metric}
  {saved : BoundaryJets prepared accepted} {grid : QuarterPeriod.Quadrature}

/-- Every actual component retains at least its original side and following corner. -/
private theorem calibratedComponent_nonempty (component : Component saved.boundary.traversal) :
    0 < (saved.calibratedComponentWord component).length := by
  have nodesPositive : 0 < component.nodes.length :=
    component.orbit.nodes_length.symm ▸ component.orbit.positive
  unfold calibratedComponentWord
  cases nodes : component.nodes with
  | nil =>
    rw [nodes] at nodesPositive
    exact False.elim (Nat.not_lt_zero _ nodesPositive)
  | cons first rest => exact Nat.zero_lt_succ _

/-- Calibrate the original closed component from source observations on its own listed occurrences.

The word inputs use the original indexed calibrated preparations and scans.
The actual path provides the directed first and last anchors and every
adjacent meeting. The supplied lifted charge may be positive, negative
or zero, and is transported from the same ordered source list.
-/
public def calibratedComponent_period_multiple (connection : Connection.Expressions metric partials)
    (admitted : ∀ index : Fin layout.triangulation.boundary.length, ∀ time : Rational, 0 ≤ time → time ≤ 1 →
      metric.Admitted ((layout.edgeMap (layout.incidence.property.boundaryCorner index)).eval ⟨time, 0⟩))
    (scans : ∀ item, Comparison (saved.calibratedSource metric grid item).2.edge 1)
    (component : Component saved.boundary.traversal)
    {programs : Fin (saved.calibratedComponentWord component).length → RefinementProgram}
    {observations : ∀ index, (programs index).Observation}
    {canonical : Source 1} {periodProgram : CertifiedProgram.Program periodOperations}
    {periodView : CoherentNamed × GeometricApproximation}
    {whole : Additive.Sum.ObservedFold (fun index => (observations index).output)
      (fun index => (observations index).geometric)
      (List.ofFn fun index : Fin (saved.calibratedComponentWord component).length => index)}
    (input : WordInputs
      (fun index => (saved.calibratedSource metric grid ((saved.calibratedComponentWord component).get index)).2)
      (fun index => scans ((saved.calibratedComponentWord component).get index))
      programs observations canonical periodProgram periodView whole)
    (winding : Int)
    (charge : Lifted.sum (by decide +kernel : (0 : Rational) < 1) (fun item => (scans item).traversal.turn)
       (saved.calibratedComponentWord component) = Lifted.integerTurns (by decide +kernel) winding) :
    NamedEquivalent whole.value.name (Additive.Multiple.intMultiple winding periodView.1).name := by
  exact WordInputs.period_multiple_of_list (saved.calibratedComponentWord component)
    (calibratedComponent_nonempty component) (fun item => (saved.calibratedSource metric grid item).2)
    scans (calibratedComponent_path connection admitted scans component) input winding charge

/-- Construct coherent observations from the real calibrated side and corner scans of one component.

The existing source factory consumes the original closed chronological
word and its retained covers. Each component uses the same canonical
period cache, including its original four quarter observations.
-/
@[noinline] public def calibratedComponent_sources (connection : Connection.Expressions metric partials)
    (admitted : ∀ index : Fin layout.triangulation.boundary.length, ∀ time : Rational, 0 ≤ time → time ≤ 1 →
      metric.Admitted ((layout.edgeMap (layout.incidence.property.boundaryCorner index)).eval ⟨time, 0⟩))
    (scans : ∀ item, Comparison (saved.calibratedSource metric grid item).2.edge 1)
    (component : Component saved.boundary.traversal)
    (canonical : Source 1) (heads : VectorData CoherentNamed 4)
    (headsOriginal : ∀ index, heads index = (canonical.programs index).output)
    (period : CoherentNamed × GeometricApproximation)
    (periodOutput : period.1 = RefinementProgram.outputSum canonical.word)
    (periodGeometric : period.2 = RefinementProgram.geometricSum canonical.word) :
    let word := saved.calibratedComponentWord component
    (actual : WordInputs.Preparation
      (fun index => (saved.calibratedSource metric grid (word.get index)).2)
      (fun index => scans (word.get index)) canonical period) ×
    NamedEquivalent actual.whole.value.name (Additive.Multiple.intMultiple
      ((word.map fun item => (scans item).traversal.crossings).foldl Int.add 0) period.1).name := by
  let source (item) := (saved.calibratedSource metric grid item).2
  have defined (item) (time : Rational) (inside : (scans item).interval.Contains time) := by
    have endpoints := Boundary.comparison_unit (source item) (scans item)
    exact saved.calibratedSource_defined connection grid admitted item time
      (endpoints.1 ▸ inside.1) (endpoints.2 ▸ inside.2)
  exact WordInputs.ofClosedUnitScansEnclosed (saved.calibratedComponentWord component)
    (calibratedComponent_nonempty component) source scans defined
    (calibratedComponent_path connection admitted scans component) canonical heads headsOriginal period
    periodOutput periodGeometric

end Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.BoundaryJets
