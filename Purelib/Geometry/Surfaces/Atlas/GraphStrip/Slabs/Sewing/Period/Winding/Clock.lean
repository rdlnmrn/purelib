module

public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Period.Winding.Word
public import Purelib.RationalFunctions.Curve.Turning.HalfPlane.Canonical.Word.Components

/-! # One tagged clock for the actual original exterior cycles -/

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.BoundaryJets

open Purelib.Approximation.Gaussian.Coherent
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Fin.Bijection (Component)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Field Connection)
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Integration.Partition renaming Interval → Cell
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond
open Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared.CoverSources.Chords (WordInputs)

variable {bankCount vertexCount : Nat}
  {strips : Fin bankCount → GraphStrip} {cuts : Fin bankCount → List Rational}
  {points : Fin vertexCount → Point Rational} {layout : Sewing strips cuts points}
  {identifications : layout.Identifications} {prepared : layout.Preparation identifications}
  {accepted : prepared.Accepted} {metric : Field} {partials : Field.Expressions metric}
  {saved : BoundaryJets prepared accepted} {grid : QuarterPeriod.Quadrature}

/-- One common quadrature depth for all signed exterior components.

The original component counts and shared canonical period determine this
depth before any approximate metric coframe or scan is constructed.
-/
public def exteriorPeriodDepth (saved : BoundaryJets prepared accepted) (canonical : Source 1)
    (charge : Component saved.boundary.traversal → Int) (radius : Rational) : Nat :=
  WordInputs.componentsPeriodDepth saved.boundary.decomposition.components canonical charge radius

/-- Select the shared tag clock for the actual calibrated exterior, paying every original cycle.

The source construction keeps the original side-and-corner order and the
same canonical period cache. The supplied integer charges agree with the
actual scans and can be transported from the unframed geometry.
-/
@[noinline] public def exteriorClockCutoff (connection : Connection.Expressions metric partials)
    (admitted : ∀ index : Fin layout.triangulation.boundary.length, ∀ time : Rational, 0 ≤ time → time ≤ 1 →
      metric.Admitted ((layout.edgeMap (layout.incidence.property.boundaryCorner index)).eval ⟨time, 0⟩))
    (scans : ∀ item, Comparison (saved.calibratedSource metric grid item).2.edge 1)
    (canonical : Source 1) (heads : VectorData CoherentNamed 4)
    (headsOriginal : ∀ index, heads index = (canonical.programs index).output)
    (period : CoherentNamed × GeometricApproximation)
    (periodOutput : period.1 = RefinementProgram.outputSum canonical.word)
    (periodGeometric : period.2 = RefinementProgram.geometricSum canonical.word)
    (charge : Component saved.boundary.traversal → Int)
    (chargeOriginal : ∀ component, ((saved.calibratedComponentWord component).map
      fun item => (scans item).traversal.crossings).foldl Int.add 0 = charge component)
    (radius : Rational) (positive : 0 < radius)
    (periodFiner : saved.exteriorPeriodDepth canonical charge radius ≤ grid.depth) :
    {depth : Nat // ∀ clock : QuarterPeriod.Quadrature, depth ≤ clock.depth →
      let components := saved.boundary.decomposition.components
      let exterior := components.flatMap saved.calibratedComponentWord
      Fraction.abs ((exterior.map (fun item => Cell.taggedReading clock.cells
        (fun time => ((saved.calibratedSource metric grid item).2.turningCoefficient 1 time).re))).sum -
        (((components.map charge).foldl Int.add 0 : Int) : Rational) * (4 * grid.read 1)) ≤ radius} := by
  let components := saved.boundary.decomposition.components
  let roots (item) := (saved.calibratedSource metric grid item).2
  let entry (component : Component saved.boundary.traversal) :
      (actual : WordInputs.Preparation (fun index => roots ((saved.calibratedComponentWord component).get index))
        (fun index => scans ((saved.calibratedComponentWord component).get index)) canonical period) ×
      NamedEquivalent actual.whole.1.name (Additive.Multiple.intMultiple (charge component) period.1).name := by
    let actual := saved.calibratedComponent_sources connection admitted scans component canonical heads headsOriginal
      period periodOutput periodGeometric
    exact ⟨actual.1, chargeOriginal component ▸ actual.2⟩
  exact WordInputs.componentsClockCutoff components saved.calibratedComponentWord roots scans canonical
    period charge entry grid radius positive periodFiner

end Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.BoundaryJets
