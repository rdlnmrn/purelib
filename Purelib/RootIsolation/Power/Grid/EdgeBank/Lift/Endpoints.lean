module

import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Transport
import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Trace
import Purelib.RootIsolation.Power.Frame.Preparation.Budget
public import Purelib.RootIsolation.Power.Grid.EdgeBank.Lift
import Purelib.RootIsolation.Power.Grid.EdgeBank
import Purelib.RootIsolation.Power.Grid.FrameBank
import Purelib.RootIsolation.Power.Grid.Edge
import Purelib.RootIsolation.Power.Frame.Preparation.Segment.Trace
import Purelib.RootIsolation.Power.Frame.SegmentLift
import Purelib.RootIsolation.Power.Frame.Preparation.Segment.Transport
import Purelib.RootIsolation.Power.Frame.Preparation.Segment.Transport.Lift
import Purelib.Polynomial.Geometry.Grid.Walks
import Purelib.Polynomial.Geometry.Grid.FromStates
import Purelib.Geometry.Rational.Polygon.Chain
import Purelib.Geometry.Rational.Polygon.Chain.Reverse
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Data.Gaussian.Basic

/-! Signed endpoint views retain the original prepared fibres and selected
labels of the same raw transport. Their program comparisons read its stored
preparation and terminal classification rows at the actual signed endpoints.
-/

public section

namespace Purelib.RootIsolation.Power.Grid.EdgeBank.Connection

open Purelib.RootIsolation.Power.Frame
open Purelib
open Purelib.Data
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Purelib.Polynomial.Geometry.Grid
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Riemann.Branches
open Frame.Preparation.Segment

variable {polynomial : Geometry.ClearPath.GaussianPolynomial} {ambient : Box}
  {grid : ClearGrid polynomial ambient} {degree : Nat.Positive.RootDegree}
  {frames : FrameBank grid degree} {start finish : Gaussian.Basic.Canonical}

/-- Read the original forward segment parameter at the signed connection's start. -/
@[expose] def initialParameter (connection : Connection frames start finish) :
    ClearSheetContinuation.Subdivision.Endpoint :=
  match connection with
  | .forward _ _ => Budget.startParameter
  | .backward _ _ => Budget.finishParameter

/-- Read the original forward segment parameter at the signed connection's finish. -/
@[expose] def finalParameter (connection : Connection frames start finish) :
    ClearSheetContinuation.Subdivision.Endpoint :=
  match connection with
  | .forward _ _ => Budget.finishParameter
  | .backward _ _ => Budget.startParameter

/-- The original segment coordinate at the signed initial parameter is the requested starting vertex. -/
theorem initial_point (connection : Connection frames start finish) :
    connection.entry.edge.segment.pointAt connection.initialParameter.parameter = start := by
  cases connection with
  | forward entry same => exact entry.edge.segment.pointAt_zero.trans (congrArg Prod.fst same)
  | backward entry same => exact entry.edge.segment.pointAt_one.trans (congrArg Prod.snd same)

/-- The original segment coordinate at the signed final parameter is the requested finishing vertex. -/
theorem final_point (connection : Connection frames start finish) :
    connection.entry.edge.segment.pointAt connection.finalParameter.parameter = finish := by
  cases connection with
  | forward entry same => exact entry.edge.segment.pointAt_one.trans (congrArg Prod.snd same)
  | backward entry same => exact entry.edge.segment.pointAt_zero.trans (congrArg Prod.fst same)

/-- Both signed endpoints retain membership in the same original grid vertex bank. -/
theorem vertices (connection : Connection frames start finish) :
    FromStates.ContainsVertex grid start ∧ FromStates.ContainsVertex grid finish := by
  cases connection with
  | forward entry same =>
      exact ⟨(congrArg (FromStates.ContainsVertex grid) (congrArg Prod.fst same)).mp entry.edge.vertices.1,
        (congrArg (FromStates.ContainsVertex grid) (congrArg Prod.snd same)).mp entry.edge.vertices.2⟩
  | backward entry same =>
      exact ⟨(congrArg (FromStates.ContainsVertex grid) (congrArg Prod.snd same)).mp entry.edge.vertices.2,
        (congrArg (FromStates.ContainsVertex grid) (congrArg Prod.fst same)).mp entry.edge.vertices.1⟩

namespace Lift

variable {sheet : Fin degree.value}

/-- Read the same original prepared fibre at the actual signed starting endpoint without another preparation. -/
@[expose] def source : (connection : Connection frames start finish) → (lifted : Lift connection sheet) →
    Budget.Fibre connection.entry.transport.budget connection.initialParameter
  | .forward entry _, _ => entry.transport.transport.source
  | .backward _ _, lifted => lifted.raw.terminal

/-- Read the same original prepared fibre at the actual signed finishing endpoint without following the trace again. -/
@[expose] def terminal : (connection : Connection frames start finish) → (lifted : Lift connection sheet) →
    Budget.Fibre connection.entry.transport.budget connection.finalParameter
  | .forward _ _, lifted => lifted.raw.terminal
  | .backward entry _, _ => entry.transport.transport.source

/-- Read the actual starting fibre's retained index from the same original signed lift. -/
@[expose] def sourceIndex (connection : Connection frames start finish) (lifted : Lift connection sheet) :
    Fin degree.value :=
  match connection with
  | .forward _ _ => lifted.forwardLabel
  | .backward _ _ => lifted.raw.samples.finish

/-- Read the actual finishing fibre's retained index from the same original signed lift. -/
@[expose] def terminalIndex (connection : Connection frames start finish) (lifted : Lift connection sheet) :
    Fin degree.value :=
  match connection with
  | .forward _ _ => lifted.raw.samples.finish
  | .backward _ _ => lifted.forwardLabel

/-- The actual signed root polygon starts at its same retained endpoint fibre and index. -/
theorem base_eq (connection : Connection frames start finish) (lifted : Lift connection sheet) :
    lifted.base = Preparation.Budget.FibreAt.center (source connection lifted) (sourceIndex connection lifted) := by
  rcases lifted with ⟨⟨forward, sameForward⟩, raw, readings, sameReadings⟩
  cases sameReadings
  cases connection with
  | forward entry same => exact raw.samples.base_eq
  | backward entry same => rfl

/-- The actual signed root polygon ends at its same retained endpoint fibre and index. -/
theorem endpoint (connection : Connection frames start finish) (lifted : Lift connection sheet) :
    Polygon.Chain.terminal lifted.base lifted.vertices =
      Preparation.Budget.FibreAt.center (terminal connection lifted) (terminalIndex connection lifted) := by
  rcases lifted with ⟨⟨forward, sameForward⟩, raw, readings, sameReadings⟩
  cases sameReadings
  cases connection with
  | forward entry same => exact raw.endpoint
  | backward entry same =>
      exact ((congrArg (fun base => Polygon.Chain.terminal base
        (Polygon.Chain.reverseVertices raw.samples.base raw.samples.vertices)) raw.endpoint).symm.trans
          (Polygon.Chain.terminal_reverseVertices _ _)).trans raw.samples.base_eq

/-- The starting prepared root agrees with the same incoming label of the original cached grid vertex frame.

Forward orientation reads the original preparation row. Reverse orientation
reads the retained terminal classification at its original intermediate
label; the cached inverse law identifies its actual incoming grid label.
-/
def source_equivalent (connection : Connection frames start finish) (lifted : Lift connection sheet) :
    NamedEquivalent
      ((((source connection lifted).frame.owners (sourceIndex connection lifted)).value
        (source connection lifted).original.1).name)
      ((((frames.rootFrame start connection.vertices.1).owners sheet).value
        (frames.nonzero start connection.vertices.1)).name) := by
  cases connection with
  | forward entry same =>
      have label : lifted.forwardLabel = sheet := lifted.forwardLabel_eq
      have vertex := frames.rootFrame_name_congr (congrArg Prod.fst same)
        entry.edge.vertices.1 (Connection.vertices (.forward entry same)).1 lifted.forwardLabel
      have labelName := congrArg (fun index : Fin degree.value =>
        (((frames.rootFrame start (Connection.vertices (.forward entry same)).1).owners index).value
          (frames.nonzero start (Connection.vertices (.forward entry same)).1)).name) label
      exact (entry.transport.transport.source_equivalent lifted.forwardLabel).symm.transport rfl
        ((frames.initialFrame_name entry.edge lifted.forwardLabel).trans (vertex.trans labelName))
  | backward entry same =>
      have label : lifted.raw.target = sheet := lifted.raw.target_eq.trans
        ((congrArg (fun matching => matching.forward lifted.forwardLabel) entry.matching_eq.symm).trans
          ((congrArg entry.matching.forward lifted.forwardLabel_eq).trans (entry.matching.forward_backward sheet)))
      have vertex := frames.rootFrame_name_congr (congrArg Prod.snd same)
        entry.edge.vertices.2 (Connection.vertices (.backward entry same)).1 lifted.raw.target
      have labelName := congrArg (fun index : Fin degree.value =>
        (((frames.rootFrame start (Connection.vertices (.backward entry same)).1).owners index).value
          (frames.nonzero start (Connection.vertices (.backward entry same)).1)).name) label
      exact (Budget.Transport.Lift.terminal_equivalent entry.transport.transport lifted.raw).transport rfl
        ((frames.finalFrame_name entry.edge lifted.raw.target).trans (vertex.trans labelName))

/-- The finishing prepared root agrees with the cached final label in the original signed target grid frame.

Forward orientation retains its original terminal classification. Reverse
orientation retains the original preparation row and the same cached
forward source label; neither branch selects another occurrence.
-/
def terminal_equivalent (connection : Connection frames start finish) (lifted : Lift connection sheet) :
    NamedEquivalent
      ((((terminal connection lifted).frame.owners (terminalIndex connection lifted)).value
        (terminal connection lifted).original.1).name)
      ((((frames.rootFrame finish connection.vertices.2).owners lifted.target).value
        (frames.nonzero finish connection.vertices.2)).name) := by
  cases connection with
  | forward entry same =>
      have label : lifted.raw.target = lifted.target := (congrArg Readings.target lifted.2.2.property).symm
      have vertex := frames.rootFrame_name_congr (congrArg Prod.snd same)
        entry.edge.vertices.2 (Connection.vertices (.forward entry same)).2 lifted.raw.target
      have labelName := congrArg (fun index : Fin degree.value =>
        (((frames.rootFrame finish (Connection.vertices (.forward entry same)).2).owners index).value
          (frames.nonzero finish (Connection.vertices (.forward entry same)).2)).name) label
      exact (Budget.Transport.Lift.terminal_equivalent entry.transport.transport lifted.raw).transport rfl
        ((frames.finalFrame_name entry.edge lifted.raw.target).trans (vertex.trans labelName))
  | backward entry same =>
      have label : lifted.forwardLabel = lifted.target := (congrArg Readings.target lifted.2.2.property).symm
      have vertex := frames.rootFrame_name_congr (congrArg Prod.fst same)
        entry.edge.vertices.1 (Connection.vertices (.backward entry same)).2 lifted.forwardLabel
      have labelName := congrArg (fun index : Fin degree.value =>
        (((frames.rootFrame finish (Connection.vertices (.backward entry same)).2).owners index).value
          (frames.nonzero finish (Connection.vertices (.backward entry same)).2)).name) label
      exact (entry.transport.transport.source_equivalent lifted.forwardLabel).symm.transport rfl
        ((frames.initialFrame_name entry.edge lifted.forwardLabel).trans (vertex.trans labelName))

end Lift

end Purelib.RootIsolation.Power.Grid.EdgeBank.Connection
