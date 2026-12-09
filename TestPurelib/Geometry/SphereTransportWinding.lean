module

import Purelib.Geometry.Space.Sphere.Equator.TransportWinding
import Purelib.Examples.Geometry.Sphere.FrameSources.Transport
import Purelib.Examples.Geometry.Sphere.ParallelHolonomy.Chart
import Purelib.Examples.Geometry.Sphere.ParallelHolonomy.Filling
import Purelib.Geometry.Space.Sphere.Stereographic.Transition.Path.Trace
import Purelib.Examples.Geometry.Sphere.Reference.Curved.Boundary
import Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange.Source
import Purelib.RationalFunctions.Curve.Canonical.Circle.Quarter
import Purelib.Tactic.Ring

/-!
# Arbitrary-vector equatorial transport winding

The original hemisphere boundary and source comparisons are retained while
an ambient vector with two nonzero tangent components produces its own
four field scans and its computed filled-hemisphere correction.
-/

namespace TestPurelib.Geometry.SphereTransportWinding

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Space.Sphere
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Geometry.Rational.Plane
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Equator.TransportWinding

/-- Both the longitude and latitude components of this original tangent vector are nonzero. -/
private def vector : Vector3 Rational := ⟨0, 1, 1⟩

/-- The original boundary starts at the positive first axis. -/
private theorem base_eq : basePoint Cells.Integral.boundaries = (⟨1, 0⟩ : Point Rational) := by
  exact (Cells.Integral.boundaries.arc_endpoints 0).1

/-- The supplied mixed vector is tangent at the actual original starting point. -/
private theorem tangent : Tangent.Contains (Stereographic.position (basePoint Cells.Integral.boundaries)) vector := by
  rewrite [base_eq, Stereographic.position_on_circle _ (by decide)]
  change (1 : Rational) * 0 + 0 * 1 + 0 * 1 = 0
  decide

/-- The mixed vector is not the zero ambient vector. -/
private theorem nonzero : vector ≠ Vector3.zero := by decide

/-- Each independently prepared transported field has its actual nonzero chart value. -/
example (index : Quadrant) (time : Rational) :
    Equator.chartPoint (fieldCurve Cells.Integral.boundaries vector index) time ≠ ⟨0, 0⟩ :=
  fieldCurve_nonzero Cells.Integral.boundaries vector tangent nonzero index time

/-- The actual neighboring transported curves meet at every original quarter boundary. -/
example (index : Quadrant) :
    (fieldCurve Cells.Integral.boundaries vector index).point 1 =
      (fieldCurve Cells.Integral.boundaries vector (Quadrant.next index)).point 0 :=
  fieldCurve_meets Cells.Integral.boundaries vector index

/-- The original source scan and the independently scanned mixed field have equal complete local lifts. -/
example (index : Quadrant) :
    ((comparisons Cells.Integral.boundaries Cells.Integral.preparations vector tangent nonzero).get
      index).traversal.turn =
      (Equator.Winding.comparisons.get index).traversal.turn :=
  comparison_turn Cells.Integral.boundaries Cells.Integral.preparations Equator.Winding.comparisons
    vector tangent nonzero index

/-- The actual closed field lift has signed winding one. -/
example : (wholeTurn Cells.Integral.boundaries Cells.Integral.preparations vector tangent nonzero).winding = 1 :=
  winding_eq Cells.Integral.boundaries Cells.Integral.preparations Equator.Winding.comparisons vector tangent nonzero

/-- The actual four field edge programs retain the factor-four normalization. -/
example :
    (word.map (fun index => ((preparations Cells.Integral.boundaries vector).get index).edge.doubledWinding)).foldl
        Int.add 0 =
      4 * (wholeTurn Cells.Integral.boundaries Cells.Integral.preparations vector tangent nonzero).winding :=
  raw_eq_four_mul Cells.Integral.boundaries Cells.Integral.preparations vector tangent nonzero

/-- The return correction is computed from the actual mixed-field lift. -/
example : (correction Cells.Integral.boundaries Cells.Integral.preparations Equator.Winding.comparisons
    vector tangent nonzero).value = -1 :=
  correction_value Cells.Integral.boundaries Cells.Integral.preparations Equator.Winding.comparisons
    vector tangent nonzero

/-- The computed mixed-field correction balances the original independently integrated hemisphere. -/
example := filled_balance vector tangent nonzero

/-- Each descending scan adopts the actual mixed-field comparison and reverses its complete lift. -/
example (index : Quadrant) :
    ((reversals Cells.Integral.boundaries Cells.Integral.preparations vector tangent nonzero).get index).turn =
      ((comparisons Cells.Integral.boundaries Cells.Integral.preparations vector tangent nonzero).get
        index).traversal.turn.inverse :=
  reversal_turn Cells.Integral.boundaries Cells.Integral.preparations vector tangent nonzero index

/-- The descending mixed-field scans meet at the original quarter endpoints. -/
example (index : Quadrant) :=
  reversal_meets Cells.Integral.boundaries Cells.Integral.preparations vector tangent nonzero index

/-- The actual descending mixed-field path closes in reverse quarter order. -/
example := reverseClosedPath Cells.Integral.boundaries Cells.Integral.preparations vector tangent nonzero

/-- The complete descending lift is the inverse of the independently scanned field lift. -/
example : reverseWholeTurn Cells.Integral.boundaries Cells.Integral.preparations vector tangent nonzero =
    (wholeTurn Cells.Integral.boundaries Cells.Integral.preparations vector tangent nonzero).inverse :=
  reverseWholeTurn_eq Cells.Integral.boundaries Cells.Integral.preparations vector tangent nonzero

/-- The raw index of the actual reversed mixed-field edges is minus four. -/
example : reverseRaw Cells.Integral.boundaries vector = -4 := by
  have raw := reverseRaw_eq_four_mul Cells.Integral.boundaries Cells.Integral.preparations
    Equator.Winding.comparisons vector tangent nonzero
  rewrite [reverseWholeTurn_eq_negative Cells.Integral.boundaries Cells.Integral.preparations
    Equator.Winding.comparisons vector tangent nonzero] at raw
  exact raw

/-- The actual descending lift computes a positive return correction. -/
example : (reverseCorrection Cells.Integral.boundaries Cells.Integral.preparations Equator.Winding.comparisons
    vector tangent nonzero).value = 1 :=
  reverseCorrection_value Cells.Integral.boundaries Cells.Integral.preparations Equator.Winding.comparisons
    vector tangent nonzero

/-- The correction balances the negative retained original hemisphere output. -/
example := reverse_filled_balance vector tangent nonzero

open Purelib.Examples.Geometry.Sphere in
/-- The existing mixed vector is tangent at the original frame-source's starting point. -/
private theorem frameSourceTangent :
    Tangent.Contains (Stereographic.position (basePoint boundaries)) vector := by
  have base : basePoint boundaries = (⟨1, 0⟩ : Point Rational) :=
    (boundaries.arc_endpoints 0).1
  rewrite [base, Stereographic.position_on_circle _ (by decide)]
  change (1 : Rational) * 0 + 0 * 1 + 0 * 1 = 0
  decide

open Purelib.Examples.Geometry.Sphere in
/-- The same mixed vector continues across the original first equatorial chart seam with its signed lift. -/
example :
    let primary := Equator.TransportWinding.preparations boundaries vector
    let native := Equator.TransportWinding.comparisonsOfPreparations boundaries
      Purelib.Examples.Geometry.Sphere.preparations vector frameSourceTangent nonzero primary
    let first := native.get 0
    let anchor := Turn.Lifted.positiveTurn first.traversal.positive first.traversal.initial.direction
    let incoming := Turn.Path.Branch.ofComparison first anchor rfl
    let across := QuotientTrace.transportAcross vector native 0 incoming
    across.2.2.final =
      Turn.Lifted.compose
        (Turn.Lifted.compose (QuotientTrace.anchoredPhaseWalk.get 0).2.final incoming.final)
        (Turn.Lifted.compose (Turn.Lifted.halfTurn (by decide : (0 : Rational) < 1)).inverse
          (native.get (Quadrant.next 0)).traversal.turn) := by
  dsimp only
  rewrite [QuotientTrace.transportAcross_final]
  rewrite [Transition.FramePath.quotient_quarter_turn _ (QuotientTrace.traces.get (Quadrant.next 0))
    (QuotientTrace.quotientComparisons.get (Quadrant.next 0))]
  rfl

open Purelib.Examples.Geometry.Sphere in
open QuotientTrace.Sources.Radial.Realized.Canonical (initials terminals canonicalFolds) in
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source in
/-- A genuine paired transition has the same nonzero signed charge as the phase branch used in continuation. -/
example : Endpoint.Reading (QuotientTrace.pairedPhaseHead 1)
    (initials.get 1).fold.1 (terminals.get 1).fold.1 canonicalFolds.1 (-1) := by
  let phase := QuotientTrace.anchoredPhaseWalk.get 1
  let scan := QuotientTrace.quotientComparisons.get 1
  have crossing : scan.traversal.crossings = -1 := by
    have read := Transition.FramePath.quotient_crossings
      (Purelib.Examples.Geometry.Sphere.preparations.get 1) (QuotientTrace.traces.get 1) scan
    exact read.trans (by decide)
  have change : phase.2.final.winding - phase.1.winding = -1 := by
    rewrite [phase.2.winding_eq, Int.add_comm phase.1.winding, Int.add_sub_cancel]
    exact crossing
  exact Eq.ndrec (motive := fun count : Int => Endpoint.Reading (QuotientTrace.pairedPhaseHead 1)
    (initials.get 1).fold.1 (terminals.get 1).fold.1 canonicalFolds.1 count)
    (QuotientTrace.pairedPhaseReading 1) change

open Purelib.Examples.Geometry.Sphere in
/-- The actual positive area comparison retains both original requested floors. -/
example :
    let paid := QuotientTrace.compareAreaPhase 1 2 1 (by decide)
    1 ≤ paid.leftIndex ∧ 2 ≤ paid.rightIndex :=
  let paid := QuotientTrace.compareAreaPhase 1 2 1 (by decide)
  ⟨paid.left_ge, paid.right_ge⟩

open Purelib.Examples.Geometry.Sphere in
/-- The same original positive area has a paid comparison retaining both normalized phase anchors. -/
example :
    let paid := QuotientTrace.areaPhaseEndpointReading.compare 1 2 1 (by decide)
    1 ≤ paid.leftIndex ∧ 2 ≤ paid.rightIndex :=
  let paid := QuotientTrace.areaPhaseEndpointReading.compare 1 2 1 (by decide)
  ⟨paid.left_ge, paid.right_ge⟩

section SeamCocycle

open Purelib.Examples.Geometry.Sphere
open QuotientTrace
open QuotientTrace.Sources.Radial.Realized.Canonical (initials terminals canonicalFolds)
open QuotientTrace.Sources.ChordPrograms.Weighted.Readings
open Reference.Seams
open RadialStrips.Chords.Pairs
open Reference.Curved.Curvature.Signed
open Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange.Source (sewn_corrections_ofObservations)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Data.Vector.Basic (vectorOfFn_apply)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Integration.Program
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source

/-- Adopt the original varying frame source and its saved sphere geometry. -/
private def seamPhaseObservation : (Windows.Observations.source 1).Observation :=
  let source := Windows.Observations.source 1
  let head := (Sources.banks.get 1).output
  let geometric := Windows.Observations.sourceGeometries.get 1
  let headOriginal := (Sources.banks.get 1).output_original
  let geometryOriginal : geometric = source.geometric := vectorOfFn_apply _ _
  let compared := Comparison.output_equivalent_geometric_ofObservations source head geometric
    headOriginal geometryOriginal
  RefinementProgram.Observation.ofCaches source head geometric headOriginal geometryOriginal compared rfl

/-- Completing the geometric comparison retains the original saved phase head. -/
private theorem seamPhaseObservation_output : seamPhaseObservation.output = (Sources.banks.get 1).output := by
  unfold seamPhaseObservation
  exact RefinementProgram.Observation.ofCaches_output _ _ _ _ _ _ _

/-- The identity chart occurrence keeps its already established zero observation. -/
private def seamIdentityObservation : Phases.Source.program.Observation :=
  PhysicalSources.Intrinsic.zeroObservation none

/-- The varying sphere seam keeps its original phase anchors after comparing its two paid corrections. -/
example : Endpoint.Reading (CoherentNamed.add seamPhaseObservation.output seamIdentityObservation.output)
    (initials.get 1).fold.1 (terminals.get 1).fold.1 canonicalFolds.1
    ((anchoredPhaseWalk.get 1).2.final.winding - (anchoredPhaseWalk.get 1).1.winding) := by
  let primary (time : Rational) := (PhysicalSources.faceCoefficient (Cells.primaryFace 1) time).re
  let opposite (time : Rational) := (CutMaps.Source.coefficient 1 time).re
  let gauge (time : Rational) := (Windows.coefficient 1 time).re
  have residual (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
      primary time = opposite time + gauge time := by
    have read := congrArg Canonical.re (CutMaps.Source.residual 1 time lower upper)
    change primary time - opposite time = gauge time at read
    have moved := congrArg (fun value : Rational => value + opposite time) read
    exact (show primary time = (primary time - opposite time) + opposite time by ring1).trans
      (moved.trans (by ring1))
  have phase_admission : (Windows.Observations.source 1).Admits (fun time => (⟨gauge time, 0⟩ : Canonical)) := by
    apply (Sources.whole_admitted 1).congr
    intro time _ _
    change Windows.coefficient 1 time = _
    apply Basic.ext
    · rfl
    · change ((traces.get 1).output.outputPrepared.turningCoefficient 1 time).im = _
      rewrite [(traces.get 1).output.outputPrepared.turningCoefficient_unit]
      rfl
  let compared := sewn_corrections_ofObservations 1 1 1 1
    opposite opposite primary opposite (fun time => -gauge time) (fun _ => 0) (fun _ => 0) gauge
    (by decide)
    (fun time lower upper => by rewrite [residual time lower upper]; ring1)
    (fun _ _ _ => by ring1)
    (fun _ _ _ => by ring1)
    (fun time lower upper => by rewrite [residual time lower upper]; ring1)
    (phase_admission.congr (fun time _ _ => by
      apply Basic.ext
      · change gauge time = -(1 : Rational) * -gauge time
        ring1
      · rfl))
    Phases.Source.zero_admitted
    (Phases.Source.zero_admitted.congr (fun _ _ _ => by decide))
    (phase_admission.congr (fun time _ _ => by
      apply Basic.ext
      · change gauge time = (1 : Rational) * 1 * gauge time - 1 * 0
        ring1
      · rfl))
    Circle.reverseQuarter (fun time => -2 / (1 + time) ^ 2)
    Circle.reverseQuarter_endpoints.1 Circle.reverseQuarter_endpoints.2
    Circle.reverseQuarter_bounds 4 4 4 (by decide) (by decide)
    Circle.reverseQuarter_tangent_bound Circle.reverseQuarter_displacement_bound Circle.reverseQuarter_remainder_bound
    (fun time _ _ => by
      change (0 : Canonical) = (0 : Canonical) * ⟨-2 / (1 + time) ^ 2, 0⟩
      exact (Basic.zero_mul _).symm)
    seamPhaseObservation seamIdentityObservation seamIdentityObservation seamPhaseObservation
  let branch := (Windows.Observations.meanings.get 1).trans (Closed.branch_reading 1)
  exact compared.trans (branch.transport (congrArg CoherentNamed.name seamPhaseObservation_output.symm) rfl)

end SeamCocycle

open Purelib.Examples.Geometry.Sphere.ParallelHolonomy in
/-- The actual opposite-chart equator and original radial return pay the covered sector with their full lift. -/
example (endpointStart : Nat) :
    let compared := Chart.compare 1 (by decide) endpointStart
    Int.neg compared.1.val.winding = 0 ∧ endpointStart ≤ compared.2.2.rightIndex := by
  let compared := Chart.compare 1 (by decide) endpointStart
  have reading := congrArg (fun lift : Turn.Lifted (1 : Rational) => -lift.winding) compared.1.property
  exact ⟨reading.trans (Chart.count_original.trans count_zero), compared.2.2.right_ge⟩

open Purelib.Examples.Geometry.Sphere.ParallelHolonomy in
/-- Both original sphere comparisons use the retained passage and pay their independent start floors. -/
example :
    let saved := Chart.passageComparisons signed
    let arc := saved.2.1.compare 1 2 1 (by decide)
    let phase := saved.2.2.compare 2 3 1 (by decide)
    1 ≤ arc.leftIndex ∧ 2 ≤ arc.rightIndex ∧ 2 ≤ phase.leftIndex ∧ 3 ≤ phase.rightIndex :=
  let saved := Chart.passageComparisons signed
  let arc := saved.2.1.compare 1 2 1 (by decide)
  let phase := saved.2.2.compare 2 3 1 (by decide)
  ⟨arc.left_ge, arc.right_ge, phase.left_ge, phase.right_ge⟩

open Purelib.Examples.Geometry.Sphere.ParallelHolonomy in
/-- The two independent units pay the actual chronological join, signed arc and paired interior phase. -/
example :
    let actual := Chart.mixedReturning signed
    let joint := actual.join.compare 1 2 1 (by decide)
    let signedArc := actual.signedArc.compare 2 3 1 (by decide)
    let phase := actual.pairedPhase.compare 3 4 1 (by decide)
    actual.terminal.winding = Chart.originalLift.winding ∧
      1 ≤ joint.leftIndex ∧ 2 ≤ joint.rightIndex ∧
      2 ≤ signedArc.leftIndex ∧ 3 ≤ signedArc.rightIndex ∧ 3 ≤ phase.leftIndex ∧ 4 ≤ phase.rightIndex :=
  let actual := Chart.mixedReturning signed
  let joint := actual.join.compare 1 2 1 (by decide)
  let signedArc := actual.signedArc.compare 2 3 1 (by decide)
  let phase := actual.pairedPhase.compare 3 4 1 (by decide)
  ⟨congrArg Turn.Lifted.winding actual.terminalOriginal, joint.left_ge, joint.right_ge,
    signedArc.left_ge, signedArc.right_ge, phase.left_ge, phase.right_ge⟩

open Purelib.Examples.Geometry.Sphere.ParallelHolonomy in
/-- Both actual sphere fillings use the same paid endpoint stage and original mixed lift. -/
example :
    let result := Chart.compareMixedWithFillings 1 (by decide) 1 2
    1 ≤ result.refined.leftIndex ∧ 2 ≤ result.original.rightIndex ∧
      result.original.rightIndex = result.refined.rightIndex ∧
      result.walk.terminal.winding = Chart.originalLift.winding := by
  let result := Chart.compareMixedWithFillings 1 (by decide) 1 2
  exact ⟨result.refined.left_ge, result.original.right_ge, result.endpointSame,
    congrArg Turn.Lifted.winding result.walk.terminalOriginal⟩

end TestPurelib.Geometry.SphereTransportWinding
