module

public import Purelib.Geometry.Rational.Polygon.Vertical.Period.Rate
public import Purelib.RationalFunctions.Curve.Turning.HalfPlane.Canonical.Word.Components
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Observation
import Purelib.RationalFunctions.Curve.Turning.HalfPlane.Canonical.Word.Closed
import Purelib.Data.List.Flatten
import Purelib.Data.List.Fold
import Purelib.Data.List.Map
import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.Winding
import Purelib.Topology.Chain.PathBoundary.Cycle

/-! # One checked tagged clock for the original polygon's oriented boundary components -/

public section

namespace Purelib.Geometry.Rational.Polygon.Vertical.Region.PeriodSources

open Purelib.Approximation.Gaussian.Coherent
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Fin.Bijection (Component)
open Purelib.Data.List
open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Field)
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary (comparison_unit)
open Purelib.Integration.Partition renaming Interval → Cell
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond (Source)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared.CoverSources.Chords (WordInputs)
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)
open Triangles.Surface
open SquareBoundaryJets (AnglePiece angleWord componentWord componentWords_eq slotWord)

variable {loops : List (List (Point Rational))} {region : Region loops} {metric : Field} {metricDepth : Nat}
variable {sources : PeriodSources region metric metricDepth}

/-- The original component winding computed directly from its actual native corner scans. -/
def AngularBank.componentCharge (bank : AngularBank sources) (component : Component region.surface.boundary.traversal) :
    Int :=
  (((componentWord region.surface component).map bank.nativeCrossings).foldl Int.add 0)

/-- Every original occurrence at the selected period stage is prepared and scanned exactly once. -/
abbrev CalibratedBank (sources : PeriodSources region metric metricDepth) (native : AngularBank sources)
    (grid : Quadrature) :=
  DependentVector (fun slot : Fin region.triangles.mesh.triangulation.boundary.length =>
    CalibratedPiece sources native grid (.inl (slot, false)) ×
    CalibratedPiece sources native grid (.inl (slot, true)) × CalibratedPiece sources native grid (.inr slot))

namespace CalibratedBank

variable {native : AngularBank sources} {grid : Quadrature}

/-- Materialize the selected frame and scan of all original exterior occurrences. -/
@[noinline] def ofGrid (sources : PeriodSources region metric metricDepth) (native : AngularBank sources)
    (grid : Quadrature) : CalibratedBank sources native grid :=
  DependentVector.ofFn fun slot => ⟨sources.calibratedPiece native grid (.inl (slot, false)),
    sources.calibratedPiece native grid (.inl (slot, true)), sources.calibratedPiece native grid (.inr slot)⟩

/-- Look up the selected mathematical occurrence at its exact original polygon slot. -/
def piece (bank : CalibratedBank sources native grid) (item : AnglePiece region.triangles) :
    CalibratedPiece sources native grid item :=
  match item with
  | .inl (slot, false) => (bank.get slot).1
  | .inl (slot, true) => (bank.get slot).2.1
  | .inr slot => (bank.get slot).2.2

/-- The original anchored closure uses the exact retained calibrated scan cache. -/
private theorem cached_path (bank : CalibratedBank sources native grid)
    (component : Component region.surface.boundary.traversal) :
    let original := fun piece => (bank.piece piece).originalScan
    PathEndpoints (fun item => (bank.piece item).scan.traversal.initial.direction)
      (fun item => (bank.piece item).scan.traversal.terminal.direction) (componentWord region.surface component)
      (original (.inl (component.start, false))).traversal.initial.direction
      (original (.inl (component.start, false))).traversal.initial.direction := by
  let original := fun piece => (bank.piece piece).originalScan
  let path := sources.jets.calibratedComponent_path sources.admission sources.connection grid original component
  exact path.congrEdges
    (fun item => (bank.piece item).scan.cast_initial_direction _)
    (fun item => (bank.piece item).scan.cast_terminal_direction _)

/-- Every component's original exterior orbit supplies at least a first half-side. -/
private theorem component_nonempty (component : Component region.surface.boundary.traversal) :
    0 < (componentWord region.surface component).length := by
  have someNode : 0 < component.nodes.length := component.orbit.nodes_length.symm ▸ component.orbit.positive
  unfold componentWord
  cases nodes : component.nodes with
  | nil =>
    rw [nodes] at someNode
    exact False.elim (Nat.not_lt_zero _ someNode)
  | cons slot rest => exact Nat.zero_lt_succ _

/-- The cached selections have the exact original frame comparison charge on every chronological component. -/
private theorem cached_charge (bank : CalibratedBank sources native grid)
    (component : Component region.surface.boundary.traversal) :
    (((componentWord region.surface component).map
      fun item => (bank.piece item).scan.traversal.crossings).foldl Int.add 0) = native.componentCharge component :=
  congrArg (fun values : List Int => values.foldl Int.add 0) (Map.map_congr_left (fun item _ =>
    (bank.piece item).crossings_eq))

/-- An ordered signed flat fold adds its same unchanged component folds. -/
private theorem foldl_flatMap_crossings {Label Item : Type}
    (word : Label → List Item) (signed : Item → Int) (components : List Label) :
    (((components.flatMap word).map signed).foldl Int.add 0) =
      ((components.map fun component => (((word component).map signed).foldl Int.add 0)).foldl Int.add 0) := by
  have step (values : List Int) (initial : Int) :
      values.foldl Int.add initial = initial + values.foldl Int.add 0 := by
    rw [Fold.int_foldl_add values initial, Fold.int_foldl_add values 0, Int.zero_add]
  induction components with
  | nil => rfl
  | cons first rest retained =>
    rw [Flatten.flatMap_cons, Map.map_append, Fold.foldl_append, step, retained]
    let head := ((word first).map signed).foldl Int.add 0
    let tail := rest.map fun component => ((word component).map signed).foldl Int.add 0
    change head + tail.foldl Int.add 0 = tail.foldl Int.add (0 + head)
    rw [Int.zero_add]
    exact (step tail head).symm

/-- The original component counts add to the independent Euler count of this polygon with its holes. -/
theorem charge_euler (bank : CalibratedBank sources native grid) :
    ((region.surface.boundary.decomposition.components.map native.componentCharge).foldl Int.add 0) =
      region.triangles.mesh.triangulation.eulerCharacteristic := by
  let components := region.surface.boundary.decomposition.components
  let scans := fun item => (bank.piece item).originalScan
  let counted := fun item => (scans item).traversal.crossings
  have exactCount := calibratedCrossings_euler sources.jets metric sources.admission grid sources.winding
    sources.windingPaid native.corners.get native.corner_turn scans (fun slot side =>
      (bank.piece (.inl (slot, side))).originalScan_crossings)
  have allComponents := foldl_flatMap_crossings (componentWord region.surface) counted components
  have each (component : Component region.surface.boundary.traversal) :
      (((componentWord region.surface component).map counted).foldl Int.add 0) = native.componentCharge component :=
    congrArg (fun values : List Int => values.foldl Int.add 0) (Map.map_congr_left (fun item _ =>
      (bank.piece item).originalScan_crossings))
  change (((components.flatMap (componentWord region.surface)).map counted).foldl Int.add 0) =
    region.triangles.mesh.triangulation.eulerCharacteristic at exactCount
  rw [allComponents, Map.map_congr_left (fun component _ => each component)] at exactCount
  exact exactCount

/-- Derive literal denominator validity of the same retained calibrated bank on its original scan. -/
private theorem defined (bank : CalibratedBank sources native grid) (item : AnglePiece region.triangles)
    (time : Rational) (inside : (bank.piece item).scan.interval.Contains time) :
    (bank.piece item).source.1.denominatorAt time ≠ 0 := by
  let original := (bank.piece item).originalScan
  let equal := congrArg (fun entry => entry.2.edge) (bank.piece item).source_eq
  have interval := (bank.piece item).scan.cast_interval equal
  have retained : original.interval.Contains time := interval.symm ▸ inside
  have endpoints := comparison_unit (sources.jets.calibratedSource metric grid item).2 original
  have paid := sources.jets.calibratedSource_defined sources.admission sources.connection grid item time
    (endpoints.1 ▸ retained.1) (endpoints.2 ▸ retained.2)
  rw [congrArg Sigma.fst (bank.piece item).source_eq]
  exact paid

/-- The selected frame cache supplies the tagged clock for the entire original exterior. -/
@[noinline] def clockCutoff (bank : CalibratedBank sources native grid) (canonical : Source 1)
    (period : (heads : VectorData CoherentNamed 4) × {value : CoherentNamed × GeometricApproximation //
      (∀ index, heads index = (canonical.programs index).output) ∧
      value.1 = RefinementProgram.outputSum canonical.word ∧ value.2 = RefinementProgram.geometricSum canonical.word})
    (radius : Rational) (positive : 0 < radius)
    (finer : WordInputs.componentsPeriodDepth region.surface.boundary.decomposition.components canonical
      native.componentCharge radius ≤ grid.depth) :
    {depth : Nat // ∀ clock : Quadrature, depth ≤ clock.depth →
      Fraction.abs (((angleWord region.surface).map fun item => Cell.taggedReading clock.cells
        (fun time => ((sources.jets.calibratedSource metric grid item).2.turningCoefficient 1 time).re)).sum -
        (region.triangles.mesh.triangulation.eulerCharacteristic : Rational) * (4 * grid.read 1)) ≤ radius} := by
  let components := region.surface.boundary.decomposition.components
  let roots := fun item => (bank.piece item).source.2
  let scans := fun item => (bank.piece item).scan
  let entry (component : Component region.surface.boundary.traversal) :
      (actual : WordInputs.Preparation (fun index => roots ((componentWord region.surface component).get index))
        (fun index => scans ((componentWord region.surface component).get index)) canonical period.2.val) ×
      NamedEquivalent actual.whole.value.name
        (Additive.Multiple.intMultiple (native.componentCharge component) period.2.val.1).name := by
    let checked := WordInputs.ofClosedUnitScansEnclosed (componentWord region.surface component)
      (component_nonempty (region := region) component) roots scans bank.defined
      (bank.cached_path component) canonical period.1 period.2.property.1 period.2.val period.2.property.2.1
      period.2.property.2.2
    exact ⟨checked.1, bank.cached_charge component ▸ checked.2⟩
  let cutoff := WordInputs.componentsClockCutoff components (componentWord region.surface) roots scans canonical
    period.2.val native.componentCharge entry grid radius positive finer
  refine ⟨cutoff.val, ?_⟩
  intro clock adequate
  have paid := cutoff.property clock adequate
  change Fraction.abs ((((components.flatMap (componentWord region.surface)).map fun item =>
    Cell.taggedReading clock.cells (fun time => ((roots item).turningCoefficient 1 time).re))).sum -
      (((components.map native.componentCharge).foldl Int.add 0 : Int) : Rational) * (4 * grid.read 1)) ≤ radius at paid
  rw [componentWords_eq, bank.charge_euler] at paid
  have readEq : (((angleWord region.surface).map fun item => Cell.taggedReading clock.cells
      (fun time => ((roots item).turningCoefficient 1 time).re))).sum =
      (((angleWord region.surface).map fun item => Cell.taggedReading clock.cells
        (fun time => ((sources.jets.calibratedSource metric grid item).2.turningCoefficient 1 time).re))).sum := by
    apply congrArg List.sum
    apply Map.map_congr_left
    intro item _
    apply Cell.taggedReading_congr
    intro cell _
    exact congrArg (fun entry => (entry.2.turningCoefficient 1 cell.start).re) (bank.piece item).source_eq
  rw [readEq] at paid
  exact paid

end CalibratedBank

end Purelib.Geometry.Rational.Polygon.Vertical.Region.PeriodSources

end
