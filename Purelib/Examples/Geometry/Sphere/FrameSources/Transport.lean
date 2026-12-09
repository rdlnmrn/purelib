module

public import Purelib.Examples.Geometry.Sphere.FrameSources.ChordPrograms
public import Purelib.Examples.Geometry.Sphere.Reference.Seams.CutMaps
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Observation
import Purelib.RationalFunctions.Curve.Product
import Purelib.RationalFunctions.Curve.Turning.Scale
public import Purelib.Geometry.Space.Sphere.Equator.TransportWinding
import Purelib.Geometry.Rational.Plane.Turn.Path.Branch
import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
import Purelib.Geometry.Space.Sphere.Stereographic.Transition.Frame
import Purelib.Geometry.Space.Sphere.Stereographic.Transition.Path.Trace
import Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange.Curve
import Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange.Source.Bank
import Purelib.Geometry.Plane.Metric.Connection.Geodesic.Sewing
import Purelib.Integration.Program.Gaussian.Combination
import Purelib.Approximation.Gaussian.Arithmetic.Add
import Purelib.Approximation.Gaussian.Coherent.Additive
import Purelib.Data.List.Map
import Purelib.Data.List.OfFn.Basic
import Purelib.Geometry.Space.Sphere.Stereographic.Cells
import Purelib.RationalFunctions.Curve.Turning.RationalMapProduct
import Purelib.Data.Rat.Interval.Basic
import Purelib.Data.Rat.Fraction.Field.Finite
import Purelib.Geometry.Space.Face.Chart
import Purelib.Tactic.Ring

/-!
# Chart continuation of an original equatorial transported field

The primary field curves are the exact ambient sphere transport. The
opposite chart reads those same physical vectors using the retained overlap
Jacobian and frame phase, with a separately scanned target curve.
-/

public section

namespace Purelib.Examples.Geometry.Sphere.QuotientTrace

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat (Interval)
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Point.Vector (transform)
open Purelib.Geometry.Plane.Metric (Field Gram)
open Purelib.Geometry.Rational.Plane
open Purelib.Geometry.Space.Face (Chart)
open Purelib.Geometry.Space.Sphere
open Stereographic
open Equator.TransportWinding (fieldCurve startVector basePoint Preparations Comparisons)
open Transition
open Purelib.Data.Rat.Fraction.Field.Finite (rational_div_one)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Turn.Path.Winding (Comparison)
open Purelib.Polynomial.Clearance.Pair.Basic (Certificate)

variable (vector : Vector3 Rational)

/-- The opposite chart's representative of the original equatorial transported field. -/
@[expose] def oppositeField (index : Quadrant) : RationalCurve :=
  (traces.get index).output.outputCurve.mul (fieldCurve boundaries vector index)

/-- Retain the target derivative and cleared edge of the original transformed field. -/
@[expose] def oppositePrepared (index : Quadrant) : Prepared (oppositeField vector index) 0 1 :=
  Prepared.ofCurve (oppositeField vector index) 0 1

/-- The original equatorial field has the same actual denominator as its source arc. -/
private theorem native_defined (index : Quadrant) (time : Rational) :
    (fieldCurve boundaries vector index).denominatorAt time ≠ 0 := by
  change (Equator.transportCurve (boundaries.curve index 1) 0 (startVector boundaries vector index)).denominator.eval
    _ ≠ 0
  rewrite [Equator.transportCurve_denominator]
  exact boundaries.defined index 1 time

/-- The retained phase curve is defined on the entire original rational parameter line. -/
private theorem phase_defined (index : Quadrant) (time : Rational) :
    (traces.get index).output.outputCurve.denominatorAt time ≠ 0 := by
  intro zero
  have floor := output_denominator_one_le index time
  rewrite [zero, (show (0 : Canonical).normSq = 0 by decide)] at floor
  exact (by decide : ¬ ((1 : Rational) ≤ 0)) floor

/-- On each original equatorial arc the target field is the Jacobian image of the primary field.

The retained phase curve reads the original target frame of the sphere
transition. On the unit equator its coordinates are the first column of
the same original Jacobian, and the second original column gives its action
on the complete transported vector.
-/
theorem oppositeField_jacobian (index : Quadrant) (time : Rational) :
    let original := Equator.chartPoint (fieldCurve boundaries vector index) time
    Equator.chartPoint (oppositeField vector index) time = transform (data index time).jacobian original := by
  let point := boundaries.point index 1 time
  let datum := data index time
  let trace := traces.get index
  let targetFrame := frames index time
  let first := trace.output.outputPrepared
  let second := (Equator.TransportWinding.preparations boundaries vector).get index
  let product := oppositePrepared vector index
  let sourceVector := Equator.chartPoint (fieldCurve boundaries vector index) time
  have domain := change.coordinates_defined (factor := densityFactor) datum (metric_admitted datum.image)
  have phase := trace.position time (boundaries.defined index 1 time) domain
  have coordinates := Transition.frame_coordinates_unit datum targetFrame change (boundaries.arc_radius index time)
  have phasePair : first.position 1 time =
      (⟨point.y * point.y - point.x * point.x, 2 * point.x * point.y⟩ : Pair Rational 1) :=
    phase.trans (congrArg (fun p : Point Rational => (⟨p.x, p.y⟩ : Pair Rational 1)) coordinates)
  have value := Prepared.product_position first second product time (phase_defined index time)
    (native_defined vector index time)
  have matrix := Transition.jacobian_cached datum (boundaries.arc_overlap index time)
  have unit := boundaries.arc_radius index time
  rewrite [Stereographic.radiusSquared_eval] at unit
  change point.x * point.x + point.y * point.y = 1 at unit
  dsimp only at matrix
  rewrite [unit, (show (1 : Rational) * 1 = 1 by decide)] at matrix
  simp only [rational_div_one] at matrix
  change Equator.chartPoint (oppositeField vector index) time = transform datum.jacobian sourceVector
  rewrite [matrix]
  apply Point.ext
  · refine (congrArg Pair.re value).trans ?_
    rewrite [phasePair]
    dsimp only [transform, Pair.mul_re, Prepared.position, sourceVector, Equator.chartPoint]
    ring1
  · refine (congrArg Pair.im value).trans ?_
    rewrite [phasePair]
    dsimp only [transform, Pair.mul_im, Prepared.position, sourceVector, Equator.chartPoint]
    ring1

/-- Both charts evaluate to the same actual ambient transported vector on the original overlap. -/
theorem oppositeField_ambient (index : Quadrant) (time : Rational) :
    let image := (data index time).image
    Chart.coordinates (Opposite.tangent image 0) (Opposite.tangent image 1)
      (Equator.chartPoint (oppositeField vector index) time) =
      Equator.transport (basePoint boundaries) (boundaries.point index 1 time) vector := by
  dsimp only
  rewrite [oppositeField_jacobian]
  calc
    _ = Stereographic.pushforward (boundaries.point index 1 time)
        (Equator.chartPoint (fieldCurve boundaries vector index) time) :=
      Transition.tangent_chain (data index time) (boundaries.arc_overlap index time) _
    _ = Equator.transport (boundaries.point index 1 0) (boundaries.point index 1 time)
        (startVector boundaries vector index) :=
      Equator.transportCurve_value (boundaries.curve index 1) 0 time
        (startVector boundaries vector index) (boundaries.arc_radius index time)
    _ = _ := Equator.transport_compose (basePoint boundaries) (boundaries.point index 1 0)
      (boundaries.point index 1 time) vector (boundaries.arc_radius index 0)

open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)

/-- Any scan of a unit-interval edge shares the same retained phase interval. -/
private theorem scan_interval (index : Quadrant) {edge : PolynomialEdge} (scan : Comparison edge 1)
    (start : edge.start = 0) (stop : edge.stop = 1) :
    scan.interval = (quotientComparisons.get index).interval := by
  let phase := quotientComparisons.get index
  have ends := FramePath.quotient_interval (preparations.get index) (traces.get index) phase
  exact (Interval.Bounds.mk.injEq _ _ _ _ _ _).mpr
    ⟨(scan.start_eq.trans start).trans ends.1.symm, (scan.stop_eq.trans stop).trans ends.2.symm⟩

variable {primary : Preparations boundaries vector}

/-- Every original primary scanner interval agrees with the corresponding retained phase interval. -/
private theorem native_interval (native : Comparisons primary) (index : Quadrant) :
    (native.get index).interval = (quotientComparisons.get index).interval :=
  let prepared := primary.get index
  scan_interval index (native.get index) prepared.edge_start prepared.edge_stop

/-- Independently scan the transformed field with the product of both original clearance payments. -/
def oppositeScan (native : Comparisons primary) (index : Quadrant)
    (product : Prepared (oppositeField vector index) 0 1) : Comparison product.edge 1 := by
  let phase := quotientComparisons.get index
  let source := native.get index
  have proper : product.edge.start < product.edge.stop := by
    rewrite [product.edge_start, product.edge_stop]
    decide
  let interval : Interval.Bounds := ⟨product.edge.start, product.edge.stop, proper.le⟩
  have ends := FramePath.quotient_interval (preparations.get index) (traces.get index) phase
  have same : phase.interval = interval := (Interval.Bounds.mk.injEq _ _ _ _ _ _).mpr
    ⟨ends.1.trans product.edge_start.symm, ends.2.trans product.edge_stop.symm⟩
  let nativeClearance : Certificate _ _ phase.interval :=
    native_interval vector native index ▸ source.retained_clearance
  let sourcePrepared := primary.get index
  let clearance := Prepared.productClearance (traces.get index).output.outputPrepared sourcePrepared
    product phase.retained_clearance nativeClearance
    (phase_defined index) (native_defined vector index)
  let targetClearance : Certificate product.edge.realPart product.edge.imagPart interval := same ▸ clearance
  exact Comparison.scan product.edge (by decide) proper targetClearance

/-- Continue the original ambient transported field through a genuine equatorial chart change.

The incoming branch is on the actual primary field. The target preparation
and independently paid scan represent the same physical vector in the
opposite chart on the next quarter. Their initial lift retains the anchored
transition phase and the complete incoming terminal lift.
-/
def transportAcross (native : Comparisons primary)
    (index : Quadrant) {initial : Turn.Lifted 1}
    (incoming : Turn.Path.Branch (native.get index).traversal initial) :
    (product : Prepared (oppositeField vector (Quadrant.next index)) 0 1) ×
      (scan : Comparison product.edge 1) × Turn.Path.Branch scan.traversal
        (Turn.Lifted.compose (anchoredPhaseWalk.get index).2.final incoming.final) := by
  let next := Quadrant.next index
  let product := oppositePrepared vector next
  let target := oppositeScan vector native next product
  let phase := quotientComparisons.get next
  let source := native.get next
  have interval := scan_interval next target product.edge_start product.edge_stop
  have directions := Prepared.product_directions (traces.get next).output.outputPrepared
    (primary.get next) product phase source target
    (native_interval vector native next) interval
    (fun time _ => phase_defined next time) (fun time _ => native_defined vector next time)
  have phaseMeets := FramePath.Traces.Comparisons.meeting quotientComparisons index
  have fieldMeets := Equator.TransportWinding.comparisons_meet boundaries vector primary native index
  have projected : target.traversal.initial.direction = Turn.Direction.multiply (by decide : (0 : Rational) < 1)
      (quotientComparisons.get index).traversal.terminal.direction (native.get index).traversal.terminal.direction :=
    directions.1.trans (congrArg₂ (Turn.Direction.multiply (by decide : (0 : Rational) < 1))
      phaseMeets.symm fieldMeets.symm)
  let time := (quotientComparisons.get index).interval.upper
  let point := boundaries.point index 1 time
  let sourceData := Field.Differential.ofPoint metricPartials point (metric_admitted point)
  let sourceFrame := densityFactor.frame sourceData
  exact ⟨product, target, continueAcrossPhase index sourceData sourceFrame incoming target projected⟩

/-- The original opposite scan retains the full signed product of phase and ambient-field displacements.

All three scans retain their own path and samples. The exact product of
their cleared values identifies the complete signed turns, including the
two actual endpoint carries.
-/
theorem oppositeScan_turn (native : Comparisons primary) (index : Quadrant)
    (product : Prepared (oppositeField vector index) 0 1) :
    (oppositeScan vector native index product).traversal.turn = Turn.Lifted.compose
      (quotientComparisons.get index).traversal.turn (native.get index).traversal.turn := by
  let phase := quotientComparisons.get index
  let source := native.get index
  let target := oppositeScan vector native index product
  have ends := FramePath.quotient_interval (preparations.get index) (traces.get index) phase
  have proper : phase.interval.lower < phase.interval.upper := by
    rewrite [ends.1, ends.2]
    decide
  refine (phase.complex_product_turn source target (native_interval vector native index)
    (scan_interval index target product.edge_start product.edge_stop) proper (fun _ => 1)
    (fun _ _ => by decide) ?_).symm
  intro time _
  have productValue := Prepared.product_value (traces.get index).output.outputPrepared
    (primary.get index) product time
    (phase_defined index time) (native_defined vector index time)
  exact productValue.trans (Pair.scale_one _).symm

/-- The actual target branch combines the full anchored phase with the original field's next signed turn. -/
theorem transportAcross_final (native : Comparisons primary)
    (index : Quadrant) {initial : Turn.Lifted 1}
    (incoming : Turn.Path.Branch (native.get index).traversal initial) :
    (transportAcross vector native index incoming).2.2.final =
      Turn.Lifted.compose
        (Turn.Lifted.compose (anchoredPhaseWalk.get index).2.final incoming.final)
        (Turn.Lifted.compose (quotientComparisons.get (Quadrant.next index)).traversal.turn
          (native.get (Quadrant.next index)).traversal.turn) := by
  let across := transportAcross vector native index incoming
  refine across.2.2.final_eq.trans (congrArg _ ?_)
  exact oppositeScan_turn vector native (Quadrant.next index) (oppositePrepared vector (Quadrant.next index))

section PaidPhase

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
open Reference.Curved.Curvature.Signed
open Sources.Radial.Realized.Canonical (canonicalFolds initials terminals)
open Sources.ChordPrograms.Weighted.Readings

/-- The true opposite-field derivative adds the original phase and primary-field turning coefficients.

The derivative caches of the two retained factors and their actual product
supply the equality. Both original factors remain nonzero on the same
unit interval, independently of the scanner's integer carry.
-/
theorem oppositeTurning (index : Quadrant)
    (tangent : Tangent.Contains (Stereographic.position (basePoint boundaries)) vector)
    (nonzero : vector ≠ Vector3.zero) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (oppositePrepared vector index).turningCoefficient 1 time = Windows.coefficient index time +
      ((Equator.TransportWinding.preparations boundaries vector).get index).turningCoefficient 1 time := by
  let phase := (traces.get index).output.outputPrepared
  let primary := (Equator.TransportWinding.preparations boundaries vector).get index
  let target := oppositePrepared vector index
  have phaseNonzero : (traces.get index).output.outputCurve.point time ≠ 0 := by
    intro zero
    apply Windows.position_nonzero index time lower upper
    apply Pair.ext
    · exact congrArg Canonical.re zero
    · exact congrArg Canonical.im zero
  have fieldNonzero : (fieldCurve boundaries vector index).point time ≠ 0 := by
    intro zero
    exact Equator.TransportWinding.fieldCurve_nonzero boundaries vector tangent nonzero index time
      (congrArg (fun point : Canonical => (⟨point.re, point.im⟩ : Point Rational)) zero)
  exact phase.turningCoefficient_mul_unit primary target time
    (phase_defined index time) (native_defined vector index time) phaseNonzero fieldNonzero

/-- Retain the two original physical side heads at their shared equatorial transition. -/
def pairedPhaseHead (index : Quadrant) : CoherentNamed :=
  CoherentNamed.add (PhysicalSources.sideHead (PhysicalSources.arcOccurrence (Cells.primaryFace index)))
    (PhysicalSources.sideHead (PhysicalSources.arcOccurrence (Cells.oppositeFace (Quadrant.reflected index))))

/-- The paired physical arcs read the same original phase branch that continues the transported field.

Original source and target physical coefficients compare their saved side
heads to the same transition window. The endpoint anchors and signed
winding change come from the retained overlap phase used by
`transportAcross`; no winding is inferred from a projected direction.
-/
def pairedPhaseReading (index : Quadrant) :
    Endpoint.Reading (pairedPhaseHead index) (initials.get index).fold.1 (terminals.get index).fold.1
      canonicalFolds.1 ((anchoredPhaseWalk.get index).2.final.winding - (anchoredPhaseWalk.get index).1.winding) :=
  (PhysicalSources.frame_arc_meaning index).trans (Closed.branch_reading index)

open Purelib.Data.List
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum
open Reference.Seams
open RadialStrips.Chords.Pairs

/-- The two sides of a retained quarter distinguish primary and opposite chart occurrences. -/
private abbrev ChartArc := Quadrant × Bool

/-- The actual transition's two oriented chart occurrences in primary-then-opposite order. -/
private def chartPair (quarter : Quadrant) : ChartArc × ChartArc :=
  ((quarter, false), (quarter, true))

/-- Keep the original four transition occurrences in the same phase-programme order. -/
private def chartPairs := Windows.Observations.quarters.map chartPair

/-- Both native face-arc occurrences retain their same original physical programme. -/
private def chartProgram (_ : ChartArc) := SideSources.arcProgram

/-- The primary side uses its actual pulled-target kernel, and the opposite side keeps its native programme. -/
private def commonProgram (side : ChartArc) :=
  if side.2 then chartProgram side else Phase.Readings.kernelProgram

/-- The positive-kernel and opposite native heads are the same original saved fields of this chart comparison. -/
private def commonHead (side : ChartArc) :=
  if side.2 then SideSources.arcHead else Phase.Readings.kernelHead

/-- Only the chart-change side uses the original varying angular programme; the identity side uses zero. -/
private def angularProgram (side : ChartArc) :=
  if side.2 then Phases.Source.program else Windows.Observations.source side.1

/-- The two angular heads are the original zero or actual completed chart-frame-source observation. -/
private def angularHead (side : ChartArc) :=
  if side.2 then Phases.Source.output else (Sources.banks.get side.1).output

/-- The whole original angular source and the identity side both keep their exact programme pointers. -/
private theorem angularHead_original (side : ChartArc) : angularHead side = (angularProgram side).output := by
  rcases side with ⟨quarter, side⟩
  cases side
  · exact (Sources.banks.get quarter).output_original
  · rfl

/-- The actual retained angular coefficient for each chart side is in the common original unit parameter. -/
private def angularCoefficient (side : ChartArc) :=
  if side.2 then fun _ => (0 : Canonical) else Windows.coefficient side.1

/-- Both sides admit their actual retained angular coefficient through the same planned programme. -/
private theorem angularAdmitted (side : ChartArc) : (angularProgram side).Admits (angularCoefficient side) := by
  rcases side with ⟨quarter, side⟩
  cases side
  · exact Sources.whole_admitted quarter
  · exact Phases.Source.zero_admitted

/-- The bank uses the actual nonlinear chart source comparison and the exact identity correction on the other side. -/
private def chartReading (side : ChartArc) : Equivalence.NamedEquivalent SideSources.arcHead.name
    (CoherentNamed.add (commonHead side) (angularHead side)).name := by
  rcases side with ⟨quarter, side⟩
  cases side
  · exact CutMaps.Source.reading quarter
  · exact (Arithmetic.Add.coherentAdd_zero_right SideSources.arcHead).symm.trans
      (Congruence.coherentAdd_respects SideSources.arcHead SideSources.arcHead
        (CoherentNamed.Coherence.exact 0) Phases.Source.output (Equivalence.NamedEquivalent.refl _)
        Phases.Source.output_reading.symm)

/-- Adopt the two genuine chart-source readings on every displayed transition, with their original whole heads. -/
private def angularAddition (word : List ChartArc) :
    RefinementProgram.OutputSumAddition chartProgram commonProgram angularProgram word :=
  RefinementProgram.outputSum_add_ofObservations chartProgram commonProgram angularProgram
    (fun _ => SideSources.arcHead) commonHead angularHead (fun _ => rfl)
    (fun side => by
      rcases side with ⟨quarter, side⟩
      cases side <;> rfl) angularHead_original word (fun side _ => chartReading side)

/-- Every original pair selects the whole admitted phase programme of its primary quarter. -/
private def phaseProgram (pair : ChartArc × ChartArc) := Windows.Observations.source pair.1.1

/-- Every original pair reads its already saved phase head. -/
private def phaseHead (pair : ChartArc × ChartArc) := (Sources.banks.get pair.1.1).output

/-- The original paired phase word retains the same ordered source outputs. -/
private theorem phaseFold : Windows.Observations.output = Sum.sumList (chartPairs.map phaseHead) := by
  unfold Windows.Observations.output chartPairs
  rewrite [Map.map_map, Windows.Observations.quarters, OfFn.Basic.map_ofFn]
  rfl

/-- The opposite identity term vanishes in the same primary signed transition coefficient. -/
private theorem phaseCoefficient (pair : ChartArc × ChartArc) (member : pair ∈ chartPairs) (time : Rational) :
    Windows.coefficient pair.1.1 time = angularCoefficient pair.1 time + angularCoefficient pair.2 time := by
  obtain ⟨quarter, _, same⟩ := Map.mem_map.mp member
  cases same
  exact (Purelib.Data.Gaussian.Basic.add_zero (Windows.coefficient quarter time)).symm

/-- The full bank uses both original face arcs at all four equatorial transitions. -/
@[noinline] private def fullAngularAddition :=
  angularAddition (chartPairs.flatMap fun pair => [pair.1, pair.2])

/-- Retain the actual exterior-minus-full angular output of the complete paired equatorial arc bank.

There is no exterior arc in this paired inventory. The full bank uses the
actual positive pulled-target kernel and original varying primary-chart
correction, with the genuine zero identity correction in the opposite chart.
-/
def exteriorFrameCharge : CoherentNamed :=
  CoherentNamed.add (angularAddition []).third (CoherentNamed.neg fullAngularAddition.third)

/-- The actual paired bank retains the zero unpaired fold and the same four original phase sources. -/
private def pairedFrameCharge : Equivalence.NamedEquivalent exteriorFrameCharge.name
    (CoherentNamed.neg (CoherentNamed.add (CoherentNamed.Coherence.exact 0) Windows.Observations.output)).name :=
  let zero := CoherentNamed.Coherence.exact 0
  let phases := Windows.Observations.output
  Source.angular_charge_ofObservations (pairs := chartPairs) (unpaired := [])
    fullAngularAddition (angularAddition []) (List.Perm.refl _)
    angularCoefficient angularAdmitted angularHead angularHead_original
    phaseProgram (fun pair => Windows.coefficient pair.1.1)
    (fun pair _ => Sources.whole_admitted pair.1.1) phaseHead
    (fun pair => (Sources.banks.get pair.1.1).output_original)
    (fun pair member time _ _ => phaseCoefficient pair member time) zero phases rfl phaseFold

/-- The actual paired frame correction is the operational negative of the same four original phase sources. -/
def exteriorFrameCharge_reading : Equivalence.NamedEquivalent exteriorFrameCharge.name
    (CoherentNamed.neg Windows.Observations.output).name :=
  let zero := CoherentNamed.Coherence.exact 0
  let phases := Windows.Observations.output
  pairedFrameCharge.trans (coherentNeg_respects (CoherentNamed.add zero phases) phases
    (Arithmetic.Add.coherentAdd_zero_left phases))

/-- The original signed sphere area reads the period of the actual closed anchored frame phase.

The paired chart arc comparison comes from the genuine nonlinear reverse
parameter and original side incidence. Its total charge keeps the signed
change of the same anchored overlap branch used at each field seam.
-/
def areaPhaseReading :
    Equivalence.NamedEquivalent PhysicalSources.output.name
      (CoherentNamed.mul (CoherentNamed.Coherence.exact
        ((anchoredPhaseWalk.final.winding - (FramePath.Traces.Comparisons.anchor quotientComparisons).winding :
          Int) : Canonical)) canonicalFolds.1).name :=
  Reference.Seams.CutMaps.Source.Descending.area_windows.trans
    (Windows.Observations.source_meaning.symm.trans Closed.anchored_source)

/-- The positive-area convention reads the actual exterior-minus-full angular correction.

The sixteen saved area programmes use genuine reverse chart incidence
to reach the same original transition source that the paired frame
comparison recovers from the angular programme bank.
-/
def areaFrameCharge : Equivalence.NamedEquivalent (CoherentNamed.neg PhysicalSources.output).name
    exteriorFrameCharge.name :=
  (coherentNeg_respects PhysicalSources.output Windows.Observations.output
    (Reference.Seams.CutMaps.Source.Descending.area_windows.trans Windows.Observations.source_meaning.symm)).trans
    exteriorFrameCharge_reading.symm

/-- The retained exterior-minus-full correction reads the negative signed change of the exact anchored phase walk. -/
def frameChargePhaseReading :=
  exteriorFrameCharge_reading.trans (coherentNeg_respects _ _ Closed.anchored_source)

open Purelib.Geometry.Plane.Metric.Connection.Geodesic.Source (frame_reading_ofPhase)

/-- The same positive area has its signed phase reading with both original endpoint observations retained.

The sphere has no exterior arc contribution. The paired frame charge
and the original complete phase branch provide the same reading before
cyclic cancellation removes the endpoint discrepancy.
-/
def areaPhaseEndpointReading :=
  let zero := CoherentNamed.Coherence.exact 0
  let noExterior := (angularAddition []).third
  let retained := areaFrameCharge.trans (Arithmetic.Add.coherentAdd_zero_left exteriorFrameCharge).symm
  frame_reading_ofPhase (CoherentNamed.neg PhysicalSources.output) zero noExterior fullAngularAddition.third
    zero Windows.Observations.output (Closed.anchors 0) (Closed.anchors (Fin.last 4)) canonicalFolds.1
    (anchoredPhaseWalk.final.winding - (FramePath.Traces.Comparisons.anchor quotientComparisons).winding)
    retained pairedFrameCharge Closed.anchored_reading

/-- Pay the requested accuracy from the original positive area through the actual frame charge to its signed phase. -/
def compareAreaPhase (leftStart rightStart : Nat) (epsilon : Rational) (positive : 0 < epsilon) :=
  (areaFrameCharge.trans frameChargePhaseReading).compare leftStart rightStart epsilon positive

end PaidPhase

end Purelib.Examples.Geometry.Sphere.QuotientTrace
