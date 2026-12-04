module

public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Connection.AngularFrameChordLiftSharedClocks
public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Loop.GreenSharedConnectors
public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Loop.PolygonSharedWindingAffine
import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Loop.GreenFillingConnection
-- The exact Euler readback unfolds the already retained signed Green row and its shared correction.
import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Loop.GreenFillingRead
import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Connection.AngularFrameChordLiftRaw
import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Loop.Tangent
-- The original raw scan proof reads the exact directed tangent arc comparison.
import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Loop.PolygonSharedWinding
import Purelib.Algebra.Ring.IntCast
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Tactic.Ring

/-! # The measured shared contact angle and its checked affine Euler comparison -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.ContactLoop

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs (abs_add_le_direct)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh
open Purelib.Geometry.Rational.Polygon.Vertical (Region)
open Purelib.Geometry.Rational.Plane.Turn (Lifted)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

variable {root : Box} {mesh : Mesh root} {height : Sparse Rational 2} {normal : Fin 3} {ambient : Sparse Rational 3}
variable {grid : Quadrature} {original : Observation mesh (graphGaussianPeriodSource height grid)} {depth : Nat}
variable {clip : ClipObservation original (ambientTrimPolynomial height normal ambient)} {bank : PieceBank clip depth}
variable {order : List (Fin bank.rows.length)} {cycle : PieceBank.SharedCycle order}
variable {clockDepth rootDepth overlayDepth : Nat} {spatial : Quadrature}
variable {saved : Filling (sharedOrderedContact cycle) clockDepth rootDepth}
variable (read : Filling.GreenReading saved spatial overlayDepth)

/-- The Green contact word and the shared arc order have the same original indices. -/
private theorem sharedWordLength (cycle : PieceBank.SharedCycle order) :
    (sharedOrderedContact cycle).word.length = order.length := by
  change cycle.word.length = order.length
  rw [cycle.word_eq, Purelib.Data.List.OfFn.Basic.length_ofFn]

/-- Read the chronological interior tags of the same measured original arc at its shared position. -/
public def sharedAngularTags (index : Fin order.length) : List Canonical :=
  (read.arcs (Fin.cast (sharedWordLength cycle).symm index)).centralSchedule.chordInteriorTags

/-- Keep the original weighted central angular samples recorded by the measured Green rows. -/
public def sharedMeasuredAngle : Rational := (read.rows.map Filling.GreenRow.angular).sum

/-- The positively traversed root rectangle contributes one exterior turn when it is present. -/
public def rootExteriorTurns (withRoot : Bool) : Int := if withRoot then 1 else 0

variable {steps : Nat} {withRoot : Bool}
variable {region : Region (cycle.polygonLoops steps withRoot)}
variable (winding : region.WindingCheck)

/-- Every shared frame sample lies in its corresponding original cut leaf. -/
private theorem sharedAngularTags_inside (index : Fin order.length) {tag : Canonical}
    (member : tag ∈ sharedAngularTags read index) : (cycle.arc index).1.sample.box.Contains tag := by
  let selected := Fin.cast (sharedWordLength cycle).symm index
  have location := (read.arcs selected).centralSchedule.chordInteriorTags_inside member
  have same : (sharedOrderedContact cycle).word.get selected = cycle.arc index :=
    cycle.word_at index selected.isLt
  change ((sharedOrderedContact cycle).word.get selected).1.sample.box.Contains tag at location
  exact (congrArg (fun arc => arc.1.sample.box.Contains tag) same).mp location

/-- Read the original uncalibrated level tangent chords at the same actual shared leaf points. -/
@[expose] public def sharedOriginalTangentTurn (cycle : PieceBank.SharedCycle order)
    (steps : Nat) : Lifted (1 : Rational) :=
  cycle.tangentTurn steps

attribute [local irreducible] contactFrameJet in
/-- The original tangent turns equal the complete calibrated integer lift on the same measured original samples.

Every intermediate sample lies in its actual original cell. Its original
nonzero pivot gives a common strict half-plane, so the interior raw
turns compose to the two actual shared endpoint tangents.
-/
public theorem sharedOriginalTangentTurn_eq (words : SharedFrameWords cycle steps (sharedAngularTags read) grid) :
    sharedOriginalTangentTurn cycle steps =
      Lifted.integerTurns ContactChordRow.unitPositive (sharedFrameWinding words) := by
  have exactArc (index : Fin order.length) :
      ContactChordWord.rawTurn (words.get index) = cycle.tangentArcTurn index steps := by
    let piece := (cycle.arc index).2
    let endpoints := cycle.tangentEndpoints_forward index steps
    exact ContactChordWord.rawTurn_eq (words.get index) (piece.port false).axis.other piece.forwardClock
      endpoints.1 (fun tag member => contactTangent_entry_pos piece tag (sharedAngularTags_inside read index member))
      endpoints.2
  have original := Lifted.sum_congr ContactChordRow.unitPositive (List.ofFn fun index : Fin order.length => index)
    (fun index => ContactChordWord.rawTurn (words.get index))
    (fun index => cycle.tangentArcTurn index steps) (fun index _ => exactArc index)
  exact original.symm.trans ((sharedFrameRows_eq_raw words).symm.trans (sharedFrameRows_turn words))

/-- After the finite winding comparison, the original level tangents give the accepted affine exterior lift.

The optional positive original root rectangle supplies one extra turn.
The counted trim turn uses the actual shared level tangent chords,
whose equality with the calibrated reading comes from the frame squares.
-/
public theorem sharedOriginalTangent_exterior (accepted : winding.fans.Accepted)
    (words : SharedFrameWords cycle steps (sharedAngularTags read) grid)
    (same : sharedFrameWinding words + rootExteriorTurns withRoot =
      region.triangles.mesh.triangulation.eulerCharacteristic) :
    Lifted.compose (sharedOriginalTangentTurn cycle steps)
      (Lifted.integerTurns ContactChordRow.unitPositive (rootExteriorTurns withRoot)) =
      Lifted.sum ContactChordRow.unitPositive winding.exteriorTurn
        (region.surface.boundary.decomposition.components.flatMap (fun component => component.nodes)) := by
  rw [sharedOriginalTangentTurn_eq read words, Lifted.integerTurns_compose, same]
  exact (winding.exteriorWinding accepted).symm

/-- Exact original flow geometry determines the accepted affine Euler count.

The retained shared-wall half-planes identify the original calibrated
and uncalibrated turns with their own directed polygon. The accepted
root sides certify both positive widths and supply one full extra turn.
-/
public theorem sharedFrameWinding_eq_euler (accepted : winding.fans.Accepted)
    (words : SharedFrameWords cycle steps (sharedAngularTags read) grid) :
    sharedFrameWinding words + rootExteriorTurns withRoot =
      region.triangles.mesh.triangulation.eulerCharacteristic := by
  have original := sharedOriginalTangentTurn_eq read words
  cases withRoot with
  | false =>
    have source := cycle.tangentTurn_eq_euler steps region winding accepted
    have same := congrArg Lifted.winding (original.symm.trans source)
    exact (Int.add_zero _).trans same
  | true =>
    have source := cycle.tangentTurn_add_root_eq_euler steps region winding accepted
    change Lifted.compose (sharedOriginalTangentTurn cycle steps) (Lifted.integerTurns ContactChordRow.unitPositive 1) =
      _ at source
    rw [original, Lifted.integerTurns_compose] at source
    exact congrArg Lifted.winding source

/-- The normalized calibrated angle on the same chronological samples and actual shared endpoints. -/
public def sharedCalibratedAngle (words : SharedFrameWords cycle steps (sharedAngularTags read) grid)
    (chordClock : Quadrature) : Rational :=
  ContactChordRow.normalizedReading (sharedFrameRows words) chordClock

/-- The separate absolute transfer from the measured original angular word to the calibrated tags. -/
public def sharedAngleRetagCharge (words : SharedFrameWords cycle steps (sharedAngularTags read) grid)
    (chordClock : Quadrature) : Rational :=
  Fraction.abs (sharedMeasuredAngle read - sharedCalibratedAngle read words chordClock)

/-- The absolute signed period discrepancy at the supplied independent chord grid. -/
public def sharedAnglePeriodCharge (words : SharedFrameWords cycle steps (sharedAngularTags read) grid)
    (chordClock : Quadrature) : Rational :=
  Fraction.abs (sharedCalibratedAngle read words chordClock - (sharedFrameWinding words : Rational))

/-- The complete measured contact angle with the optional original affine root rectangle turn. -/
public def sharedAngleWithRoot (withRoot : Bool) : Rational :=
  sharedMeasuredAngle read + (rootExteriorTurns withRoot : Rational)

set_option genInjectivity false in
/-- The original angular attempt retains separate frame, exact winding, retag and integral failures.

The winding equality is checked on the original computed integer and
the checked affine region's independently counted Euler characteristic.
Successful finite numerical comparison charges the actual replacement
of the measured angular word by the calibrated affine frame. It also
checks the original signed numerical period against its own exact
winding at the supplied chord clock.
-/
public inductive SharedAngularOutcome (accepted : winding.fans.Accepted) (chordClock : Quadrature)
    (retagBudget periodBudget : Rational)
  /-- An original framed arc is unresolved at the supplied period. -/
  | frameUnresolved (attempts : SharedFrameAttempts cycle steps (sharedAngularTags read) grid)
      (index : Fin order.length)
      (failed : ¬ (ContactChordWord.ready? (attempts.get index)).isSome = true)
  /-- The exact signed framed word and the checked affine exterior counts disagree. -/
  | windingUnresolved (words : SharedFrameWords cycle steps (sharedAngularTags read) grid)
      (different : sharedFrameWinding words + rootExteriorTurns withRoot ≠
        region.triangles.mesh.triangulation.eulerCharacteristic)
  /-- The actual transfer from the original measured angle exceeds its own budget. -/
  | retagUnresolved (words : SharedFrameWords cycle steps (sharedAngularTags read) grid)
      (exceeds : retagBudget < sharedAngleRetagCharge read words chordClock)
  /-- The measured calibrated angular period at the supplied chord clock exceeds its own budget. -/
  | periodUnresolved (words : SharedFrameWords cycle steps (sharedAngularTags read) grid)
      (retagWithin : sharedAngleRetagCharge read words chordClock ≤ retagBudget)
      (exceeds : periodBudget < sharedAnglePeriodCharge read words chordClock)
  /-- The original measured angle, same frame observations and affine Euler comparison all have checked payments. -/
  | paid (words : SharedFrameWords cycle steps (sharedAngularTags read) grid)
      (same : sharedFrameWinding words + rootExteriorTurns withRoot =
        region.triangles.mesh.triangulation.eulerCharacteristic)
      (lifted : Lifted.compose
        (Lifted.sum ContactChordRow.unitPositive (fun row => (ContactChordRow.scan row).traversal.turn)
          (sharedFrameRows words))
        (Lifted.integerTurns ContactChordRow.unitPositive (rootExteriorTurns withRoot)) =
          Lifted.sum ContactChordRow.unitPositive winding.exteriorTurn
            (region.surface.boundary.decomposition.components.flatMap (fun component => component.nodes)))
      (retagWithin : sharedAngleRetagCharge read words chordClock ≤ retagBudget)
      (periodWithin : sharedAnglePeriodCharge read words chordClock ≤ periodBudget)
      (within : Fraction.abs (sharedAngleWithRoot read withRoot -
        (region.triangles.mesh.triangulation.eulerCharacteristic : Rational)) ≤ retagBudget + periodBudget)

/-- Apply the chosen exact winding evidence before paying the same measured angular comparisons. -/
private def checkSharedAngularBy (accepted : winding.fans.Accepted) (chordClock : Quadrature)
    (retagBudget periodBudget : Rational)
    (compare : ∀ words : SharedFrameWords cycle steps (sharedAngularTags read) grid,
      Decidable (sharedFrameWinding words + rootExteriorTurns withRoot =
        region.triangles.mesh.triangulation.eulerCharacteristic)) :
    SharedAngularOutcome read winding accepted chordClock retagBudget periodBudget := by
  match readSharedFrame cycle steps (sharedAngularTags read) grid with
  | .unresolved attempts index failed => exact .frameUnresolved attempts index failed
  | .ready _ words _ =>
    let observed := sharedFrameWinding words
    let expected := region.triangles.mesh.triangulation.eulerCharacteristic
    letI : Decidable (observed + rootExteriorTurns withRoot = expected) := compare words
    if same : observed + rootExteriorTurns withRoot = expected then
      let calibrated := sharedCalibratedAngle read words chordClock
      if retag : Fraction.abs (sharedMeasuredAngle read - calibrated) ≤ retagBudget then
        if period : Fraction.abs (calibrated - (observed : Rational)) ≤ periodBudget then
          exact .paid words same (by
            rw [sharedFrameRows_turn words, Lifted.integerTurns_compose, same]
            exact (winding.exteriorWinding accepted).symm) retag period (by
              change Fraction.abs (sharedAngleWithRoot read withRoot - (expected : Rational)) ≤ _
              rw [← same, Purelib.Algebra.Ring.IntCast.add, sharedAngleWithRoot]
              rw [show sharedMeasuredAngle read + (rootExteriorTurns withRoot : Rational) -
                    ((observed : Rational) + (rootExteriorTurns withRoot : Rational)) =
                    (sharedMeasuredAngle read - calibrated) + (calibrated - (observed : Rational)) by ring1]
              exact (abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct retag period))
        else exact .periodUnresolved words retag (Arithmetic.lt_of_not_ge_direct period)
      else exact .retagUnresolved words (Arithmetic.lt_of_not_ge_direct retag)
    else exact .windingUnresolved words same

/-- Check the actual measured angular displacement and period resolution on the accepted original polygon. -/
public def checkSharedAngular (accepted : winding.fans.Accepted) (chordClock : Quadrature)
    (retagBudget periodBudget : Rational) :
    SharedAngularOutcome read winding accepted chordClock retagBudget periodBudget :=
  checkSharedAngularBy read winding accepted chordClock retagBudget periodBudget (fun _ => inferInstance)

/-- Transport winding from the checked directed geometry before paying the same numerical budgets. -/
public def checkSharedAngularOfGeometry (accepted : winding.fans.Accepted) (chordClock : Quadrature)
    (retagBudget periodBudget : Rational) :
    SharedAngularOutcome read winding accepted chordClock retagBudget periodBudget :=
  checkSharedAngularBy read winding accepted chordClock retagBudget periodBudget (fun words =>
    .isTrue (sharedFrameWinding_eq_euler read winding accepted words))

/-- The original finite surface and boundary reading after the separate shared and angular comparisons.

The whole retained Gaussian area, physical exterior side flux, actual
curved geodesic samples, signed terminal chords, and shared seam chords
keep their original values. The optional affine rectangle supplies its
single positive exterior turn separately from the measured curved terms.
-/
public def sharedEulerReading (steps : Nat) (withRoot : Bool) : Rational :=
  maskedArea height normal ambient original + rootExposedFlux cycle read +
    (read.rows.map fun row => row.geodesic + row.connector).sum +
    sharedPortTotal cycle spatial steps + (rootExteriorTurns withRoot : Rational)

/-- Restoring the exact subtracted angular word recovers the same original curved and terminal terms. -/
private theorem curve_add_angles : ∀ rows : List Filling.GreenRow,
    (rows.map Filling.GreenRow.curve).sum + (rows.map Filling.GreenRow.angular).sum =
      (rows.map fun row => row.geodesic + row.connector).sum
  | [] => rfl
  | row :: rows => by
    have rest := curve_add_angles rows
    let angle := (rows.map Filling.GreenRow.angular).sum
    let curve := (rows.map Filling.GreenRow.curve).sum
    change (row.geodesic - row.angular + row.connector + curve) + (row.angular + angle) =
      row.geodesic + row.connector + (rows.map fun row => row.geodesic + row.connector).sum
    rw [← rest]
    ring1

/-- Add the measured original angular word on exactly the shared Green reading that removed it. -/
public theorem sharedEulerReading_eq (steps : Nat) (withRoot : Bool) :
    sharedEulerReading read steps withRoot = sharedGreenValue cycle read steps + sharedAngleWithRoot read withRoot := by
  unfold sharedEulerReading sharedGreenValue sharedAngleWithRoot sharedMeasuredAngle Filling.GreenReading.curve
  rw [← curve_add_angles]
  ring1

/-- The separate original Green, shared seam, angular transfer, and period fees pay the same finite Euler reading. -/
public theorem sharedEulerReading_sub_euler_le
    (greenBudget connectorBudget retagBudget periodBudget : Rational)
    (greenPaid : Fraction.abs (sharedGreenValue cycle read steps) ≤ greenBudget + connectorBudget)
    (angularPaid : Fraction.abs (sharedAngleWithRoot read withRoot -
      (region.triangles.mesh.triangulation.eulerCharacteristic : Rational)) ≤ retagBudget + periodBudget) :
    Fraction.abs (sharedEulerReading read steps withRoot -
      (region.triangles.mesh.triangulation.eulerCharacteristic : Rational)) ≤
      (greenBudget + connectorBudget) + (retagBudget + periodBudget) := by
  rw [sharedEulerReading_eq]
  rw [show sharedGreenValue cycle read steps + sharedAngleWithRoot read withRoot -
        (region.triangles.mesh.triangulation.eulerCharacteristic : Rational) =
        sharedGreenValue cycle read steps + (sharedAngleWithRoot read withRoot -
          (region.triangles.mesh.triangulation.eulerCharacteristic : Rational)) by ring1]
  exact (abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct greenPaid angularPaid)

end Purelib.Geometry.Surfaces.Implicit.Graph.ContactLoop
