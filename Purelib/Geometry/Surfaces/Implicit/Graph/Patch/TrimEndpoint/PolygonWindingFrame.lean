module
import Purelib.Data.Vector.Dependent.Subtype

public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.TrimEndpoint.PolygonWinding
public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Frame.Direction
public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Loop.TangentHalfPlane
import Purelib.Geometry.Rational.Plane.Turn.Lifted.Sum.Reindex
import Purelib.Data.Fin.Cyclic.Predecessor

/-! # Exact frame transport of the original implicit trim wall rays -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.ChartArc.ClosedBank

open Purelib.Data.Fin (Check)
open Purelib.Data.Fin.Bijection (Orbit)
open Purelib.Data.Fin.Cyclic.Predecessor (cyclicBijection cyclicBijection_forward cyclicPredecessor_successor)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Rational.Plane.Turn (Lifted)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

variable {equation trim : Sparse Rational 3} {count : Nat} {bank : Fin count → ChartArc equation trim}
variable {attempts : FaceAttempts bank} (closed : ClosedBank attempts) {start : Fin count}
variable (orbit : Orbit closed.permutation start) {depth : Nat}
variable (walls : closed.WallReadings orbit depth) (grid : Quadrature)

/-- Calibrate the exact original ambient tangent at the retained shared wall observation. -/
public def wallFrameTangent (position : Fin orbit.length) : Canonical :=
  let normal := (bank (orbit.node position)).normal
  let point := (walls.get position).val.point
  let axes := graphAxes normal
  let derivative := fun axis => (equation.coordinateDerivative axis).eval point
  calibratedDirection ⟨derivative axes.t, derivative axes.r, derivative normal⟩ grid
    (closed.wallTangent orbit walls position)

/-- The original calibrated wall ray uses the same gradient as a jet on this original exit chart. -/
public theorem wallFrameTangent_gradient (position : Fin orbit.length)
    (first : DerivativeRanges equation (bank (orbit.node position)).box) :
    closed.wallFrameTangent orbit walls grid position =
      calibratedDirection
        (PolynomialJet.gradient first (bank (orbit.node position)).normal (walls.get position).val.point) grid
        (closed.wallTangent orbit walls position) := by
  rw [PolynomialJet.gradient_original]
  rfl

/-- The same calibrated wall ray is retained once for both incidences of every original join. -/
public abbrev WallFrameReadings :=
  DependentVector fun position : Fin orbit.length =>
    { ray : Canonical // ray = closed.wallFrameTangent orbit walls grid position }

/-- The original incoming chart clock checks both calibrated endpoint rays of this actual arc. -/
@[expose] public def FrameForward (position : Fin orbit.length) (first last : Canonical) : Prop :=
  let endpoint := (bank (orbit.node position)).entry
  0 < endpoint.signedClock first ∧ 0 < endpoint.signedClock last

/-- The two exact directed inequalities are finite rational comparisons. -/
public instance (position : Fin orbit.length) (first last : Canonical) :
    Decidable (closed.FrameForward orbit position first last) := by
  unfold FrameForward
  infer_instance

set_option genInjectivity false in
/-- The finite frame check retains its original rays even when an original signed clock fails. -/
public inductive FrameOutcome
  /-- The original calibrated endpoint rays both use the original strict local clock. -/
  | ready (frames : closed.WallFrameReadings orbit walls grid)
      (forward : ∀ position, closed.FrameForward orbit position
        (frames.get (orbit.previousIndex position)).val (frames.get position).val)
  /-- One original row has an unpaid calibrated endpoint in its original strict clock. -/
  | unresolved (frames : closed.WallFrameReadings orbit walls grid) (position : Fin orbit.length)
      (failed : ¬ closed.FrameForward orbit position (frames.get (orbit.previousIndex position)).val
        (frames.get position).val)

/-- Retain the original calibrated wall rays and check their original directed charts in finite order.

The second axis of the frame is a positive rescaling. A horizontal
clock can change sign under the actual first-axis shear and the
unresolved outcome retains the original row and both calibrated rays.
-/
public def checkWallFrame : closed.FrameOutcome orbit walls grid :=
  let frames := DependentVector.ofFnWithEq (closed.wallFrameTangent orbit walls grid)
  match Check.check (fun position => closed.FrameForward orbit position
    (frames.get (orbit.previousIndex position)).val (frames.get position).val) with
  | .valid forward => .ready frames forward
  | .invalid position failed => .unresolved frames position failed

variable {grid : Quadrature} (frames : closed.WallFrameReadings orbit walls grid)
variable (frameForward : ∀ position, closed.FrameForward orbit position
  (frames.get (orbit.previousIndex position)).val (frames.get position).val)
variable (chords : closed.ChordReadings orbit)
variable (forward : ∀ position, closed.ChordForward orbit position (chords.get position).val)

/-- Retain this original arc's incoming shared wall frame in its checked local clock. -/
public def frameEntryPort (position : Fin orbit.length) :
    let entry := (bank (orbit.node position)).entry
    PortRay entry.planarClock entry.clockAscending :=
  ⟨(frames.get (orbit.previousIndex position)).val, (frameForward position).1⟩

/-- Retain this original arc's outgoing shared wall frame in its checked local clock. -/
public def frameExitPort (position : Fin orbit.length) :
    let entry := (bank (orbit.node position)).entry
    PortRay entry.planarClock entry.clockAscending :=
  ⟨(frames.get position).val, (frameForward position).2⟩

/-- The incoming port reads the original predecessor's retained wall ray. -/
public theorem frameEntryPort_read (position : Fin orbit.length) :
    (closed.frameEntryPort orbit walls frames frameForward position).val =
      (frames.get (orbit.previousIndex position)).val := (rfl)

/-- The outgoing port reads this original position's retained wall ray. -/
public theorem frameExitPort_read (position : Fin orbit.length) :
    (closed.frameExitPort orbit walls frames frameForward position).val = (frames.get position).val := (rfl)

/-- Lift the affine calibrated ray transition in the original arc's strict chart clock. -/
public def frameArcTurn (position : Fin orbit.length) : Lifted (1 : Rational) :=
  let endpoint := (bank (orbit.node position)).entry
  (portComparison endpoint.planarClock endpoint.clockAscending (frames.get (orbit.previousIndex position)).val
    (frames.get position).val (frameForward position).1 (frameForward position).2).val.traversal.turn

/-- The direct scan of the retained two wall ports reads this original calibrated arc turn. -/
public theorem frameArcTurn_between (position : Fin orbit.length) :
    (PortSegment.between (closed.frameEntryPort orbit walls frames frameForward position)
      (closed.frameExitPort orbit walls frames frameForward position)).turn =
      closed.frameArcTurn orbit walls frames frameForward position := by
  rw [PortSegment.between_turn]
  rfl

/-- Attach the actual local frame word to its two retained shared-wall rays.

The finite interior word retains every original affine scan. The two
additional turns are its actual trimmed endpoint-to-wall connectors.
-/
public theorem frameArcTurn_attach (position : Fin orbit.length) :
    let endpoint := (bank (orbit.node position)).entry
    let ray := PortRay endpoint.planarClock endpoint.clockAscending
    ∀ (first last : ray) (inside : List ray),
      let entry := (frames.get (orbit.previousIndex position)).val
      let exit := (frames.get position).val
      Lifted.compose
        (portComparison endpoint.planarClock endpoint.clockAscending entry first.val
          (frameForward position).1 first.property).val.traversal.turn
        (Lifted.compose (portWordTurn first last inside)
          (portComparison endpoint.planarClock endpoint.clockAscending last.val exit
            last.property (frameForward position).2).val.traversal.turn) =
        closed.frameArcTurn orbit walls frames frameForward position := by
  intro endpoint ray first last inside entry exit
  exact portWordTurn_attach ⟨entry, (frameForward position).1⟩
    ⟨exit, (frameForward position).2⟩ first last inside

/-- Sum the calibrated affine ray turns in the unchanged original directed arc order. -/
public def frameTurn : Lifted (1 : Rational) :=
  Lifted.sum (by decide +kernel) (closed.frameArcTurn orbit walls frames frameForward) (List.ofFn id)

/-- The complete framed winding composes every original arc turn in orbit order. -/
public theorem frameTurn_read :
    closed.frameTurn orbit walls frames frameForward =
      Lifted.sum (by decide +kernel) (closed.frameArcTurn orbit walls frames frameForward) (List.ofFn id) := (rfl)

/-- The incoming connector calibrates the actual shared tangent in this original arc's clock. -/
private def frameEntryTurn (position : Fin orbit.length) : Lifted (1 : Rational) :=
  let endpoint := (bank (orbit.node position)).entry
  let strict := closed.arcHalfPlane orbit walls position (chords.get position).val (forward position)
  let incoming := orbit.previousIndex position
  (portComparison endpoint.planarClock endpoint.clockAscending
    (closed.wallTangent orbit walls incoming) (frames.get incoming).val
    strict.1 (frameForward position).1).val.traversal.turn

/-- The outgoing connector calibrates the actual shared tangent in this original arc's clock. -/
private def frameExitTurn (position : Fin orbit.length) : Lifted (1 : Rational) :=
  let endpoint := (bank (orbit.node position)).entry
  let strict := closed.arcHalfPlane orbit walls position (chords.get position).val (forward position)
  (portComparison endpoint.planarClock endpoint.clockAscending
    (closed.wallTangent orbit walls position) (frames.get position).val
    strict.2.2 (frameForward position).2).val.traversal.turn

/-- The two exact ways around one calibrated ray square have the same signed lift. -/
private theorem frameArcSquare (position : Fin orbit.length) :
    Lifted.compose (closed.frameEntryTurn orbit walls frames frameForward chords forward position)
      (closed.frameArcTurn orbit walls frames frameForward position) =
    Lifted.compose (closed.tangentArcTurn orbit chords forward walls position)
      (closed.frameExitTurn orbit walls frames frameForward chords forward position) := by
  rw [closed.tangentArcTurn_read orbit chords forward walls position]
  unfold frameEntryTurn frameArcTurn frameExitTurn
  let endpoint := (bank (orbit.node position)).entry
  let strict := closed.arcHalfPlane orbit walls position (chords.get position).val (forward position)
  let incoming := orbit.previousIndex position
  let a := closed.wallTangent orbit walls incoming
  let b := closed.wallTangent orbit walls position
  let c := (frames.get incoming).val
  let d := (frames.get position).val
  let transport := frameForward position
  exact (portComparison_compose endpoint.planarClock endpoint.clockAscending a c d
    strict.1 transport.1 transport.2).trans
      (portComparison_compose endpoint.planarClock endpoint.clockAscending a b d
        strict.1 strict.2.2 transport.2).symm

/-- The shared original observation gives the same calibration connector in either adjacent clock. -/
private theorem frameExitTurn_eq_next (position : Fin orbit.length) :
    closed.frameExitTurn orbit walls frames frameForward chords forward position =
      closed.frameEntryTurn orbit walls frames frameForward chords forward (orbit.nextIndex position) := by
  let next := orbit.nextIndex position
  let here := (bank (orbit.node position)).entry
  let after := (bank (orbit.node next)).entry
  let nowHalf := closed.arcHalfPlane orbit walls position (chords.get position).val (forward position)
  let nextHalf := closed.arcHalfPlane orbit walls next (chords.get next).val (forward next)
  have same : orbit.previousIndex next = position :=
    cyclicPredecessor_successor orbit.positive position
  exact portComparison_turn_eq here.planarClock after.planarClock here.clockAscending after.clockAscending
    (congrArg (closed.wallTangent orbit walls) same.symm) (congrArg (fun i => (frames.get i).val) same.symm)
    nowHalf.2.2 (frameForward position).2 nextHalf.1 (frameForward next).1

/-- The total original calibrated affine frame lift equals the total original ambient tangent lift.

The original strict clock produces one exact ray square per arc. The
entry and exit connectors are the identical original wall rays and
cancel across the cyclic occurrence permutation.
-/
public theorem frameTurn_eq_tangentTurn :
    closed.frameTurn orbit walls frames frameForward = closed.tangentTurn orbit chords forward walls := by
  have one : (0 : Rational) < 1 := by decide +kernel
  let rows := List.ofFn (id : Fin orbit.length → Fin orbit.length)
  let entry := closed.frameEntryTurn orbit walls frames frameForward chords forward
  let exit := closed.frameExitTurn orbit walls frames frameForward chords forward
  let framed := closed.frameArcTurn orbit walls frames frameForward
  let raw := closed.tangentArcTurn orbit chords forward walls
  have squares := Lifted.sum_congr one rows (fun i => Lifted.compose (entry i) (framed i))
    (fun i => Lifted.compose (raw i) (exit i)) (fun i _ =>
      closed.frameArcSquare orbit walls frames frameForward chords forward i)
  rw [Lifted.sum_compose, Lifted.sum_compose] at squares
  have exits := Lifted.sum_congr one rows exit
    (fun i => entry ((cyclicBijection orbit.positive).forward i)) (fun i _ => by
      rw [cyclicBijection_forward]
      exact closed.frameExitTurn_eq_next orbit walls frames frameForward chords forward i)
  have exits_eq : Lifted.sum one exit rows = Lifted.sum one entry rows :=
    exits.trans (Lifted.sum_bijection one (cyclicBijection orbit.positive) entry)
  rw [exits_eq, Lifted.compose_comm (Lifted.sum one raw rows) (Lifted.sum one entry rows)] at squares
  rw [closed.tangentTurn_read orbit chords forward walls]
  exact Lifted.compose_left_cancel (Lifted.sum one entry rows)
    (Lifted.sum one framed rows) (Lifted.sum one raw rows) squares

end Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.ChartArc.ClosedBank
