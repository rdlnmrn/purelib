module

import Purelib.Data.List.OfFn.Basic

public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Loop.GreenSharedSeams
import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Connection.ChordConnectorPort
import Purelib.Data.List.Rat.Sum
import Purelib.Data.List.Rat.Linear
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Tactic.Ring

/-! # Signed flux of the original shared wall connectors -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.ContactLoop

open Purelib.Data.Fin (Check)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List.Rat (sum_sub_le)
open Purelib.Data.Rat.Bounds.Abs (abs_add_le_direct abs_neg_direct)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Boundary.Curve (Axis)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)
open Purelib.Topology.BranchedCover.Double.Attachment (cyclicSucc)

variable {root : Box} {mesh : Mesh root} {height : Sparse Rational 2} {normal : Fin 3} {ambient : Sparse Rational 3}
variable {grid : Quadrature} {original : Observation mesh (graphGaussianPeriodSource height grid)} {depth : Nat}
variable {clip : ClipObservation original (ambientTrimPolynomial height normal ambient)} {bank : PieceBank clip depth}
variable {order : List (Fin bank.rows.length)} (cycle : PieceBank.SharedCycle order)

/-- A named interior side is supported on the original common physical wall of two retained arcs. -/
@[expose] public def OnSharedWall (side : FillingSide.Occurrence) (index : Fin order.length) : Prop :=
  let first := cycle.arc index
  let last := cycle.arc (cyclicSucc cycle.nonempty index)
  let outgoing := first.2.port true
  let incoming := last.2.port false
  axisIndex side.2.axis = axisIndex outgoing.axis ∧ side.2.clock = outgoing.clock ∧
    side.2.span.Refines (axisSpan outgoing.axis first.1.sample.box) ∧
      side.2.span.Refines (axisSpan incoming.axis last.1.sample.box)

/-- Equality of the two original finite coordinate indices determines their axes. -/
private theorem sameAxis {first last : Axis} (same : axisIndex first = axisIndex last) : first = last := by
  cases first <;> cases last
  · rfl
  · exact False.elim ((by decide +kernel : (0 : Fin 2) ≠ 1) same)
  · exact False.elim ((by decide +kernel : (1 : Fin 2) ≠ 0) same)
  · rfl

/-- All points of the retained exposed subinterval lie in both original shared-wall leaves. -/
public theorem onSharedWall_point_inside {side : FillingSide.Occurrence} {index : Fin order.length}
    (supported : OnSharedWall cycle side index) {parameter : Rational} (within : side.2.span.Contains parameter) :
    (cycle.arc index).1.sample.box.Contains (side.2.point parameter) ∧
      (cycle.arc (cyclicSucc cycle.nonempty index)).1.sample.box.Contains (side.2.point parameter) := by
  let outgoing := (cycle.arc index).2.port true
  let incoming := (cycle.arc (cyclicSucc cycle.nonempty index)).2.port false
  have firstAxis : side.2.axis = outgoing.axis := sameAxis supported.1
  have firstClock : side.2.clock = outgoing.clock := supported.2.1
  have seam := cycle.seam index
  have lastAxis : side.2.axis = incoming.axis := firstAxis.trans seam.aligned.1
  have lastClock : side.2.clock = incoming.clock := firstClock.trans seam.aligned.2.1
  unfold FillingSide.point
  constructor
  · rw [firstAxis, firstClock]
    exact fiberPoint_mem outgoing.clock_inside ⟨supported.2.2.1.1.trans within.1,
      within.2.trans supported.2.2.1.2⟩
  · rw [lastAxis, lastClock]
    exact fiberPoint_mem incoming.clock_inside ⟨supported.2.2.2.1.trans within.1,
      within.2.trans supported.2.2.2.2⟩

/-- Every exposed side belongs to the original root boundary or a checked common contact wall. -/
@[expose] public def ExposedSupported (side : FillingSide.Occurrence) : Prop :=
  FillingSide.OnRoot root side ∨ ∃ index, OnSharedWall cycle side index

/-- Search the actual original shared walls if the side is not already on the original root. -/
private def decideExposedSupported (side : FillingSide.Occurrence) : Decidable (ExposedSupported cycle side) :=
  letI : DecidablePred (OnSharedWall cycle side) := fun index => by
    unfold OnSharedWall
    infer_instance
  if exterior : FillingSide.OnRoot root side then isTrue (.inl exterior)
  else
    match Check.check (fun index => ¬ OnSharedWall cycle side index) with
    | .valid away => isFalse (fun found => found.elim exterior (fun ⟨index, inside⟩ => away index inside))
    | .invalid index failed =>
      if selected : OnSharedWall cycle side index then isTrue (.inr ⟨index, selected⟩)
      else False.elim (failed selected)

/-- The exact two original directed connector chords between retained midpoint tags. -/
public def sharedPortFlux (spatial : Quadrature) (steps : Nat) (index : Fin order.length) : Rational :=
  let outgoing := (cycle.arc index).2.port true
  let incoming := (cycle.arc (cyclicSucc cycle.nonempty index)).2.port false
  let parameter := cycle.parameter index steps
  periodChordReading height grid spatial outgoing.tag (outgoing.point parameter) +
    periodChordReading height grid spatial (incoming.point parameter) incoming.tag

/-- Each connector uses its own actual original root ribbon and signed direction. -/
public def sharedPortAllowance (steps : Nat) (index : Fin order.length) : Rational :=
  let outgoing := (cycle.arc index).2.port true
  let incoming := (cycle.arc (cyclicSucc cycle.nonempty index)).2.port false
  let parameter := cycle.parameter index steps
  periodConnectorAllowance height grid outgoing.rootRibbon outgoing.tag (outgoing.point parameter) +
    periodConnectorAllowance height grid incoming.rootRibbon (incoming.point parameter) incoming.tag

/-- Retain the literal same joining point together with the certified signed connector charge. -/
public theorem sharedPortFlux_abs_le (spatial : Quadrature) (steps : Nat) (index : Fin order.length) :
    Fraction.abs (sharedPortFlux cycle spatial steps index) ≤ sharedPortAllowance cycle steps index :=
  let outgoing := (cycle.arc index).2.port true
  let incoming := (cycle.arc (cyclicSucc cycle.nonempty index)).2.port false
  let seam := cycle.seam index
  let inside := cycle.parameter_in_brackets index steps
  (periodPortConnectors_abs_le outgoing incoming height grid spatial seam.aligned.1 seam.aligned.2.1
    (cycle.parameter index steps) inside.1 inside.2).2

/-- Read the actual signed connector sum over precisely the original cyclic occurrences. -/
public def sharedPortTotal (spatial : Quadrature) (steps : Nat) : Rational :=
  (List.ofFn fun index => sharedPortFlux cycle spatial steps index).sum

/-- Sum the original connector allowances on the same retained directed wall inventory. -/
public def sharedPortBudget (steps : Nat) : Rational :=
  (List.ofFn fun index => sharedPortAllowance cycle steps index).sum

/-- The complete signed original wall connector sum fits the total paid ribbon bound. -/
public theorem sharedPortTotal_abs_le (spatial : Quadrature) (steps : Nat) :
    Fraction.abs (sharedPortTotal cycle spatial steps) ≤ sharedPortBudget cycle steps := by
  let indices := List.ofFn fun index : Fin order.length => index
  have paid := sum_sub_le (sharedPortFlux cycle spatial steps) (fun _ => 0) (sharedPortAllowance cycle steps)
    indices (fun index _ => by
      rw [show sharedPortFlux cycle spatial steps index - 0 = sharedPortFlux cycle spatial steps index by ring1]
      exact sharedPortFlux_abs_le cycle spatial steps index)
  unfold sharedPortTotal sharedPortBudget
  rw [Purelib.Data.List.Rat.Linear.sum_zero] at paid
  rw [show (indices.map (sharedPortFlux cycle spatial steps)).sum - 0 =
    (indices.map (sharedPortFlux cycle spatial steps)).sum by ring1] at paid
  unfold indices at paid
  rw [Purelib.Data.List.OfFn.Basic.map_ofFn, Purelib.Data.List.OfFn.Basic.map_ofFn] at paid
  exact paid

variable {clockDepth rootDepth overlayDepth : Nat} {spatial : Quadrature}
variable {saved : Filling (sharedOrderedContact cycle) clockDepth rootDepth}
variable (read : Filling.GreenReading saved spatial overlayDepth)

/-- Read only actual physical root sides of the already measured original overlay. -/
public def rootExposedFlux : Rational :=
  FillingSide.fluxSum (read.sewn.exposed.filter (fun side => decide (FillingSide.OnRoot root side)))
    overlayDepth (axisConnection height grid)

/-- The actual unmatched interior flux is the signed difference of the displayed exterior sums. -/
public def interiorExposedFlux : Rational := read.exposedFlux - rootExposedFlux cycle read

/-- Replace displayed interior Cartesian flux by the two measured directed port connectors at every shared join. -/
@[expose] public def sharedGreenValue (steps : Nat) : Rational :=
  maskedArea height normal ambient original + rootExposedFlux cycle read + read.curve +
    sharedPortTotal cycle spatial steps

/-- Pay the exact removed interior flux and the separately bounded new seam flux.

The removed part uses the full actual sampled side word. Its tagged
endpoints can extend beyond the narrower original bisection brackets.
-/
public def sharedGreenConnectorBudget (steps : Nat) : Rational :=
  Fraction.abs (interiorExposedFlux cycle read) + sharedPortBudget cycle steps

/-- The actual finite change replaces the removed signed flux by the same measured seam chords. -/
public def sharedGreenTransfer (steps : Nat) : Rational :=
  -interiorExposedFlux cycle read + sharedPortTotal cycle spatial steps

/-- The fixed finite connector request uses the observed change of precisely these signed terms. -/
public def sharedGreenMeasuredCharge (steps : Nat) : Rational :=
  Fraction.abs (sharedGreenTransfer cycle read steps)

/-- The exact finite charge lies within the retained interval estimates of the original connectors. -/
public theorem sharedGreenMeasuredCharge_le (steps : Nat) :
    sharedGreenMeasuredCharge cycle read steps ≤ sharedGreenConnectorBudget cycle read steps := by
  unfold sharedGreenMeasuredCharge sharedGreenTransfer sharedGreenConnectorBudget
  exact (abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct
    ((abs_neg_direct _).le) (sharedPortTotal_abs_le cycle spatial steps))

/-- The corrected measured value uses the same original area and arc terms with paid changes of sides. -/
public theorem sharedGreenValue_abs_le_measured (steps : Nat) :
    Fraction.abs (sharedGreenValue cycle read steps) ≤
      read.allowance + sharedGreenMeasuredCharge cycle read steps := by
  have split : sharedGreenValue cycle read steps = read.value + sharedGreenTransfer cycle read steps := by
    unfold sharedGreenValue sharedGreenTransfer interiorExposedFlux
    rw [read.value_eq_original]
    ring1
  rw [split]
  exact (abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct read.value_abs_le le_rfl)

/-- The same Green value is bounded by the original measured allowance and the retained connector bounds. -/
public theorem sharedGreenValue_abs_le (steps : Nat) :
    Fraction.abs (sharedGreenValue cycle read steps) ≤
      read.allowance + sharedGreenConnectorBudget cycle read steps :=
  (sharedGreenValue_abs_le_measured cycle read steps).trans
    (Arithmetic.add_le_add_direct le_rfl (sharedGreenMeasuredCharge_le cycle read steps))

set_option genInjectivity false in
/-- The original measured Green and shared seam budgets have separate checked outcomes. -/
public inductive SharedGreenOutcome (steps : Nat) (greenBudget connectorBudget : Rational)
  /-- A retained interior side still has no checked original shared-wall owner. -/
  | exposedUnresolved (index : Fin read.sewn.exposed.length)
      (missing : ¬ ExposedSupported cycle (read.sewn.exposed.get index))
  /-- The independently measured original Green budget is insufficient. -/
  | greenUnresolved (exceeds : greenBudget < read.allowance)
  /-- The original Green payment fits but the changed side charge exceeds its separate budget. -/
  | connectorUnresolved (greenWithin : read.allowance ≤ greenBudget)
      (exceeds : connectorBudget < sharedGreenMeasuredCharge cycle read steps)
  /-- The actual measured value fits both original requests. -/
  | paid (support : ∀ index : Fin read.sewn.exposed.length, ExposedSupported cycle (read.sewn.exposed.get index))
      (greenWithin : read.allowance ≤ greenBudget)
      (connectorWithin : sharedGreenMeasuredCharge cycle read steps ≤ connectorBudget)
      (paid : Fraction.abs (sharedGreenValue cycle read steps) ≤ greenBudget + connectorBudget)

/-- Check original source support and both budgets without repeating the already measured Green filling. -/
public def checkSharedGreen (steps : Nat) (greenBudget connectorBudget : Rational) :
    SharedGreenOutcome cycle read steps greenBudget connectorBudget :=
  match @Check.check _ (fun index => ExposedSupported cycle (read.sewn.exposed.get index))
      (fun index => decideExposedSupported cycle (read.sewn.exposed.get index)) with
  | .invalid index failed => .exposedUnresolved index failed
  | .valid support =>
    if greenWithin : read.allowance ≤ greenBudget then
      if connectorWithin : sharedGreenMeasuredCharge cycle read steps ≤ connectorBudget then
        .paid support greenWithin connectorWithin ((sharedGreenValue_abs_le_measured cycle read steps).trans
          (Arithmetic.add_le_add_direct greenWithin connectorWithin))
      else .connectorUnresolved greenWithin (Arithmetic.lt_of_not_ge_direct connectorWithin)
    else .greenUnresolved (Arithmetic.lt_of_not_ge_direct greenWithin)

end Purelib.Geometry.Surfaces.Implicit.Graph.ContactLoop
