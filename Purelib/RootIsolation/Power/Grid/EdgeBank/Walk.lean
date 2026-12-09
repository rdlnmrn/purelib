module

public import Purelib.Data.Rat.Fraction
public import Purelib.RootIsolation.Power.Grid.FrameBank
public import Purelib.RootIsolation.Power.Frame.Preparation.Budget
import Purelib.RootIsolation.Power.Grid.EdgeBank.Lift.Corner
public import Purelib.RootIsolation.Power.Grid.EdgeBank
public import Purelib.RootIsolation.Power.Grid.EdgeBank.Lift
public import Purelib.RootIsolation.Power.Grid.EdgeBank.Lift.Endpoints
public import Purelib.RootIsolation.Power.Frame.Preparation.Segment.Trace
import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Clearance
public import Purelib.Polynomial.Geometry.Grid.Walks
import Purelib.Polynomial.Dense.Gaussian.Power.Coordinate
import Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate
import Purelib.Polynomial.Dense.Gaussian.Path.Components
import Purelib.Polynomial.Winding.Polygon.Comparison
import Purelib.Polynomial.Winding.Polygon.Phase
import Purelib.Geometry.Rational.Affine
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Geometry.Rational.Polygon.Chain
public import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction.Order.Basic

/-! A nonempty original grid walk retains each cached signed connection
and its actual sampled lift. A second structural fold consumes those saved
steps, retaining the original terminal lift and joining their ordered words
with the same certified corner connectors and one common positive floor.
-/

public section

namespace Purelib.RootIsolation.Power.Grid.EdgeBank

open Purelib.RootIsolation.Power.Frame
open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Purelib.Polynomial.Geometry.Grid
open Frame.Preparation.Segment
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Polynomial.Dense.Gaussian.Power
open Purelib.Polynomial.Winding.Polygon

variable {polynomial : Geometry.ClearPath.GaussianPolynomial} {ambient : Box}
  {grid : ClearGrid polynomial ambient} {degree : Nat.Positive.RootDegree} {frames : FrameBank grid degree}

namespace Lift

/-- One original walk edge's same cached connection and its sampled original incoming sheet. -/
@[expose] def Head (bank : EdgeBank frames) {start finish : Gaussian.Basic.Canonical}
    (edge : Walks.Edge grid start finish) (sheet : Fin degree.value) : Type 1 :=
  (connection : {value : Connection frames start finish // value = bank.edge edge}) ×
    Connection.Lift connection.val sheet

namespace Head

variable {bank : EdgeBank frames} {start finish : Gaussian.Basic.Canonical}
  {edge : Walks.Edge grid start finish} {sheet : Fin degree.value}

/-- Read the retained connection without looking up the original edge again. -/
@[expose] def connection (head : Head bank edge sheet) : Connection frames start finish := head.1.val

/-- Read the original signed samples and cached target label of the same retained connection. -/
@[expose] def samples (head : Head bank edge sheet) : Connection.Lift head.connection sheet := head.2

/-- The retained connection is the original edge bank's same selected entry and orientation. -/
theorem connection_eq (head : Head bank edge sheet) : head.connection = bank.edge edge := head.1.property

/-- The saved step's target is the same original bank-selected edge action on its retained incoming label. -/
theorem target_eq (head : Head bank edge sheet) :
    head.samples.target = (bank.edge edge).matching.forward sheet :=
  head.samples.target_eq.trans (congrArg (fun connection => connection.matching.forward sheet) head.connection_eq)

/-- Select and sample the original edge once using the same retained bank and its cached endpoint action. -/
def ofEdge (bank : EdgeBank frames) (edge : Walks.Edge grid start finish) (sheet : Fin degree.value) :
    Head bank edge sheet :=
  let connection := bank.edge edge
  let samples := Connection.Lift.ofConnection connection sheet
  ⟨⟨connection, rfl⟩, samples⟩

end Head

/-- Original signed samples at every edge occurrence of the same endpoint-indexed grid walk.

Each stored head keeps its original bank selection. Its cached target label
is the retained incoming index of the unchanged original tail.
-/
@[expose] def Steps (bank : EdgeBank frames) : {start finish : Gaussian.Basic.Canonical} →
    Walks.Walk grid start finish → Fin degree.value → Type 1
  | _, _, .nil _, _ => PUnit
  | _, _, .cons edge tail, sheet =>
      (head : Head bank edge sheet) × Steps bank tail head.samples.target

/-- Sample each original grid-walk occurrence once at the preceding saved step's actual cached target label.

Each bank selection and signed lift is retained at its original position.
The unchanged tail receives that stored target, without composing another
endpoint map or rebuilding the original transport.
-/
def Steps.ofWalk (bank : EdgeBank frames) : {start finish : Gaussian.Basic.Canonical} →
    (walk : Walks.Walk grid start finish) → (sheet : Fin degree.value) → Steps bank walk sheet
  | _, _, .nil _, _ => PUnit.unit
  | _, _, .cons edge tail, sheet =>
      let head := Head.ofEdge bank edge sheet
      ⟨head, ofWalk bank tail head.samples.target⟩

set_option genInjectivity false in
/-- A terminal retains its original signed connection, incoming index and complete same sampled lift. -/
structure Terminal (frames : FrameBank grid degree) (finish : Gaussian.Basic.Canonical) : Type 1 where
  /-- The starting coordinate of the terminal signed connection. -/
  start : Gaussian.Basic.Canonical
  /-- The same original signed connection ending at the retained requested coordinate. -/
  connection : Connection frames start finish
  /-- The terminal connection's retained incoming original grid label. -/
  sheet : Fin degree.value
  /-- The same retained terminal signed lift without another walk or trace traversal. -/
  samples : Connection.Lift connection sheet

namespace Terminal

variable {finish : Gaussian.Basic.Canonical}

/-- Read the original endpoint frame's same cached final label. -/
@[expose] def target (last : Terminal frames finish) : Fin degree.value := last.samples.target

/-- Read the same original prepared fibre at the walk's retained finishing coordinate. -/
@[expose] def fibre (last : Terminal frames finish) :
    Budget.Fibre last.connection.entry.transport.budget last.connection.finalParameter :=
  Connection.Lift.terminal last.connection last.samples

/-- Read the prepared terminal fibre's original selected label. -/
@[expose] def index (last : Terminal frames finish) : Fin degree.value :=
  Connection.Lift.terminalIndex last.connection last.samples

/-- Read the retained terminal root centre without reconstructing its original preparation. -/
@[expose] def point (last : Terminal frames finish) : Gaussian.Basic.Canonical :=
  Preparation.Budget.FibreAt.center last.fibre last.index

end Terminal

set_option genInjectivity false in
/-- The final original signed lift, joined root and base words and cached common positive coordinate floor. -/
structure Readings (frames : FrameBank grid degree) (finish : Gaussian.Basic.Canonical) : Type 1 where
  /-- The same retained last original connection and sampled lift. -/
  terminal : Terminal frames finish
  /-- The joined original root target word with its actual corner occurrences. -/
  vertices : List Gaussian.Basic.Canonical
  /-- The synchronized joined original base word, including its stationary corner occurrences. -/
  baseVertices : List Gaussian.Basic.Canonical
  /-- The cached common positive coordinate floor and its positivity proof. -/
  floorData : {floor : Fraction.Rational // 0 < floor}

namespace Readings

variable {finish : Gaussian.Basic.Canonical}

/-- Read the cached common coordinate floor without folding the original edge budgets again. -/
@[expose] def floor (readings : Readings frames finish) : Fraction.Rational := readings.floorData.val

/-- The retained common coordinate floor is positive. -/
theorem floor_positive (readings : Readings frames finish) : 0 < readings.floor := readings.floorData.property

end Readings

/-- Join saved signed step words once while retaining the same last original lift and numerical floor.

Only the already materialized heads are consumed. Each recursive result is
shared by its terminal, both joined words and the minimum floor; the same
original tail is neither sampled nor matched again.
-/
@[expose] def read (bank : EdgeBank frames) {start middle finish : Gaussian.Basic.Canonical}
    (edge : Walks.Edge grid start middle) (walk : Walks.Walk grid middle finish) (sheet : Fin degree.value)
    (head : Head bank edge sheet) (steps : Steps bank walk head.samples.target) : Readings frames finish :=
  match walk with
  | .nil _ =>
      ⟨⟨start, head.connection, sheet, head.samples⟩, head.samples.vertices, head.samples.baseVertices,
        ⟨head.connection.entry.transport.budget.rootQuadranceFloor,
          head.connection.entry.transport.budget.rootQuadranceFloor_positive⟩⟩
  | .cons next tail =>
      let remaining := read bank next tail head.samples.target steps.1 steps.2
      ⟨remaining.terminal, head.samples.vertices ++ steps.1.samples.base :: remaining.vertices,
        head.samples.baseVertices ++ steps.1.samples.basePoint :: remaining.baseVertices,
        ⟨min head.connection.entry.transport.budget.rootQuadranceFloor remaining.floor,
          Fraction.Order.Basic.lt_min head.connection.entry.transport.budget.rootQuadranceFloor_positive
            remaining.floor_positive⟩⟩

/-- The saved step fold follows the original walk's same cached endpoint action. -/
private theorem read_target_eq (bank : EdgeBank frames) :
    {start middle finish : Gaussian.Basic.Canonical} → (edge : Walks.Edge grid start middle) →
    (walk : Walks.Walk grid middle finish) → (sheet : Fin degree.value) →
    (head : Head bank edge sheet) → (steps : Steps bank walk head.samples.target) →
      (read bank edge walk sheet head steps).terminal.target = (bank.along (.cons edge walk)).forward sheet
  | _, _, _, _, .nil _, _, head, _ => head.target_eq
  | _, _, _, _, .cons next tail, _, head, steps => by
      exact (read_target_eq bank next tail head.samples.target steps.1 steps.2).trans
        (congrArg (bank.along (.cons next tail)).forward head.target_eq)

/-- The joined original root word ends at the retained last step's same actual root centre. -/
private theorem read_endpoint (bank : EdgeBank frames) :
    {start middle finish : Gaussian.Basic.Canonical} → (edge : Walks.Edge grid start middle) →
    (walk : Walks.Walk grid middle finish) → (sheet : Fin degree.value) →
    (head : Head bank edge sheet) → (steps : Steps bank walk head.samples.target) →
      Polygon.Chain.terminal head.samples.base (read bank edge walk sheet head steps).vertices =
        (read bank edge walk sheet head steps).terminal.point
  | _, _, _, _, .nil _, _, head, _ => Connection.Lift.endpoint head.connection head.samples
  | _, _, _, _, .cons next tail, _, head, steps => by
      change Polygon.Chain.terminal head.samples.base
        (head.samples.vertices ++ steps.1.samples.base ::
          (read bank next tail head.samples.target steps.1 steps.2).vertices) = _
      rewrite [Polygon.Chain.terminal_append]
      exact read_endpoint bank next tail head.samples.target steps.1 steps.2

/-- The joined original base word ends at the walk's actual requested finishing coordinate. -/
private theorem read_base_endpoint (bank : EdgeBank frames) :
    {start middle finish : Gaussian.Basic.Canonical} → (edge : Walks.Edge grid start middle) →
    (walk : Walks.Walk grid middle finish) → (sheet : Fin degree.value) →
    (head : Head bank edge sheet) → (steps : Steps bank walk head.samples.target) →
      Polygon.Chain.terminal head.samples.basePoint (read bank edge walk sheet head steps).baseVertices = finish
  | _, _, _, _, .nil _, _, head, _ => head.samples.base_endpoint
  | _, _, _, _, .cons next tail, _, head, steps => by
      change Polygon.Chain.terminal head.samples.basePoint
        (head.samples.baseVertices ++ steps.1.samples.basePoint ::
          (read bank next tail head.samples.target steps.1 steps.2).baseVertices) = _
      rewrite [Polygon.Chain.terminal_append]
      exact read_base_endpoint bank next tail head.samples.target steps.1 steps.2

/-- The folded common coordinate floor pays the original first step's same retained budget. -/
private theorem read_floor_le_head (bank : EdgeBank frames) :
    {start middle finish : Gaussian.Basic.Canonical} → (edge : Walks.Edge grid start middle) →
    (walk : Walks.Walk grid middle finish) → (sheet : Fin degree.value) →
    (head : Head bank edge sheet) → (steps : Steps bank walk head.samples.target) →
      (read bank edge walk sheet head steps).floor ≤ head.connection.entry.transport.budget.rootQuadranceFloor
  | _, _, _, _, .nil _, _, _, _ => Fraction.Order.Basic.le_refl _
  | _, _, _, _, .cons _ _, _, _, _ => Fraction.Order.Basic.min_le_left _ _

/-- The folded common coordinate floor pays the original last step's same retained budget. -/
private theorem read_floor_le_terminal (bank : EdgeBank frames) :
    {start middle finish : Gaussian.Basic.Canonical} → (edge : Walks.Edge grid start middle) →
    (walk : Walks.Walk grid middle finish) → (sheet : Fin degree.value) →
    (head : Head bank edge sheet) → (steps : Steps bank walk head.samples.target) →
      (read bank edge walk sheet head steps).floor ≤
        (read bank edge walk sheet head steps).terminal.connection.entry.transport.budget.rootQuadranceFloor
  | _, _, _, _, .nil _, _, _, _ => Fraction.Order.Basic.le_refl _
  | _, _, _, _, .cons next tail, _, head, steps =>
      (Fraction.Order.Basic.min_le_right _ _).trans
        (read_floor_le_terminal bank next tail head.samples.target steps.1 steps.2)

/-- The original signed steps and their retained corner comparisons construct the whole joined polynomial homotopy. -/
private theorem read_homotopy (bank : EdgeBank frames) :
    {start middle finish : Gaussian.Basic.Canonical} → (edge : Walks.Edge grid start middle) →
    (walk : Walks.Walk grid middle finish) → (sheet : Fin degree.value) →
    (head : Head bank edge sheet) → (steps : Steps bank walk head.samples.target) →
      Comparison.ChainHomotopyFormula (Coordinate.coordinatePositivePower (degree.value - 1)) polynomial
        head.samples.base (read bank edge walk sheet head steps).vertices
        head.samples.basePoint (read bank edge walk sheet head steps).baseVertices
  | _, _, _, _, .nil _, _, head, _ => head.samples.homotopy
  | _, _, _, _, .cons next tail, _, head, steps =>
      Connection.Lift.prepend_homotopy head.connection steps.1.connection head.samples steps.1.samples
        (read_homotopy bank next tail head.samples.target steps.1 steps.2)

/-- Every original step and inserted corner shares the same folded positive coordinate floor.

The current original budget and retained tail minimum pay their common
corner. The same tail proof covers all remaining original occurrences,
using the already saved steps and their unchanged numerical floors.
-/
private theorem read_edge_normSq_lower (bank : EdgeBank frames) :
    {start middle finish : Gaussian.Basic.Canonical} → (edge : Walks.Edge grid start middle) →
    (walk : Walks.Walk grid middle finish) → (sheet : Fin degree.value) →
    (head : Head bank edge sheet) → (steps : Steps bank walk head.samples.target) →
    (rootEdge : Gaussian.Basic.Canonical × Gaussian.Basic.Canonical) →
    rootEdge ∈ Polygon.Chain.edges head.samples.base (read bank edge walk sheet head steps).vertices →
    ∀ time : Fraction.Rational, 0 ≤ time ∧ time ≤ 1 →
      (read bank edge walk sheet head steps).floor ≤
        Gaussian.Norm.Basic.normSq (Affine.line rootEdge.1 (rootEdge.2 - rootEdge.1) time)
  | _, _, _, _, .nil _, _, head, _, rootEdge, member, _, inside =>
      head.samples.edge_normSq_lower rootEdge member inside
  | _, _, _, _, .cons next tail, _, head, steps, rootEdge, member, _, inside =>
      Connection.Lift.prepend_edge_normSq_lower head.connection steps.1.connection head.samples steps.1.samples
         (Fraction.Order.Basic.min_le_left _ _)
        ((Fraction.Order.Basic.min_le_right _ _).trans
          (read_floor_le_head bank next tail head.samples.target steps.1 steps.2))
        (fun rootEdge member time inside => (Fraction.Order.Basic.min_le_right _ _).trans
          (read_edge_normSq_lower bank next tail head.samples.target steps.1 steps.2
            rootEdge member time inside)) rootEdge member inside

end Lift

/-- Cached rational sampling of a nonempty original grid walk and its same retained signed step family.

The original first edge and tail remain parameters. Every saved head keeps
its bank receipt, original selected labels and complete raw transport.
The joined readings retain those same steps and their original final lift.
-/
@[expose] def Lift (bank : EdgeBank frames) {start middle finish : Gaussian.Basic.Canonical}
    (edge : Walks.Edge grid start middle) (walk : Walks.Walk grid middle finish) (sheet : Fin degree.value) : Type 1 :=
  (head : Lift.Head bank edge sheet) × (steps : Lift.Steps bank walk head.samples.target) ×
    {readings : Lift.Readings frames finish // readings = Lift.read bank edge walk sheet head steps}

namespace Lift

/-- Materialize the original signed steps once and cache their same joined readings and terminal lift.

The first original edge supplies the initial retained root. The original
tail is sampled once, and one fold over those saved steps joins its words
and retains its actual final lift and common positive coordinate floor.
-/
def ofWalk (bank : EdgeBank frames) {start middle finish : Gaussian.Basic.Canonical}
    (edge : Walks.Edge grid start middle) (walk : Walks.Walk grid middle finish) (sheet : Fin degree.value) :
    Lift bank edge walk sheet :=
  let head := Head.ofEdge bank edge sheet
  let steps := Steps.ofWalk bank walk head.samples.target
  let readings := read bank edge walk sheet head steps
  ⟨head, steps, readings, rfl⟩

variable {bank : EdgeBank frames} {start middle finish : Gaussian.Basic.Canonical}
  {edge : Walks.Edge grid start middle} {walk : Walks.Walk grid middle finish} {sheet : Fin degree.value}

/-- Read the same saved first connection and signed lift of the original nonempty walk. -/
@[expose] def head (lifted : Lift bank edge walk sheet) : Head bank edge sheet := lifted.1

/-- Read the unchanged retained signed tail steps without sampling or following them again. -/
@[expose] def steps (lifted : Lift bank edge walk sheet) : Steps bank walk lifted.head.samples.target := lifted.2.1

/-- Read the cached original terminal lift, joined words and positive floor. -/
@[expose] def readings (lifted : Lift bank edge walk sheet) : Readings frames finish := lifted.2.2.val

/-- The cached readings come from the same retained head and original tail steps. -/
theorem readings_eq (lifted : Lift bank edge walk sheet) :
    lifted.readings = read bank edge walk sheet lifted.head lifted.steps := lifted.2.2.property

/-- Read the actual cached last original connection and sampled lift without scanning the walk. -/
@[expose] def terminal (lifted : Lift bank edge walk sheet) : Terminal frames finish := lifted.readings.terminal

/-- Read the walk's same final cached original-frame label. -/
@[expose] def target (lifted : Lift bank edge walk sheet) : Fin degree.value := lifted.terminal.target

/-- Read the actual first retained root centre of the joined original word. -/
@[expose] def base (lifted : Lift bank edge walk sheet) : Gaussian.Basic.Canonical := lifted.head.samples.base

/-- Read the actual joined root targets without concatenating the saved step words again. -/
@[expose] def vertices (lifted : Lift bank edge walk sheet) : List Gaussian.Basic.Canonical := lifted.readings.vertices

/-- Read the original base starting coordinate of the first saved step. -/
@[expose] def basePoint (lifted : Lift bank edge walk sheet) : Gaussian.Basic.Canonical := lifted.head.samples.basePoint

/-- Read the cached synchronized original base targets without another step fold. -/
@[expose] def baseVertices (lifted : Lift bank edge walk sheet) : List Gaussian.Basic.Canonical :=
  lifted.readings.baseVertices

/-- Read the cached common positive coordinate floor without rescanning the original budgets. -/
@[expose] def floor (lifted : Lift bank edge walk sheet) : Fraction.Rational := lifted.readings.floor

/-- The same retained common coordinate floor remains positive. -/
theorem floor_positive (lifted : Lift bank edge walk sheet) : 0 < lifted.floor := lifted.readings.floor_positive

/-- The cached final label agrees with the same original nonempty grid walk's retained endpoint action. -/
theorem target_eq (lifted : Lift bank edge walk sheet) :
    lifted.target = (bank.along (.cons edge walk)).forward sheet :=
  (congrArg (fun readings : Readings frames finish => readings.terminal.target) lifted.readings_eq).trans
    (read_target_eq bank edge walk sheet lifted.head lifted.steps)

/-- The joined base polygon starts at the original first grid vertex. -/
theorem basePoint_eq (lifted : Lift bank edge walk sheet) : lifted.basePoint = start := lifted.head.samples.basePoint_eq

/-- The joined base polygon ends at the original requested last grid vertex. -/
theorem base_endpoint (lifted : Lift bank edge walk sheet) :
    Polygon.Chain.terminal lifted.basePoint lifted.baseVertices = finish :=
  (congrArg (fun readings : Readings frames finish =>
    Polygon.Chain.terminal lifted.basePoint readings.baseVertices) lifted.readings_eq).trans
      (read_base_endpoint bank edge walk sheet lifted.head lifted.steps)

/-- The joined root word ends at the same cached original terminal fibre and selected label. -/
theorem endpoint (lifted : Lift bank edge walk sheet) :
    Polygon.Chain.terminal lifted.base lifted.vertices = lifted.terminal.point :=
  (congrArg (fun readings : Readings frames finish =>
    Polygon.Chain.terminal lifted.base readings.vertices = readings.terminal.point) lifted.readings_eq).mpr
      (read_endpoint bank edge walk sheet lifted.head lifted.steps)

/-- The cached common floor pays the original first preparation's same numerical budget. -/
theorem floor_le_head (lifted : Lift bank edge walk sheet) :
    lifted.floor ≤ lifted.head.connection.entry.transport.budget.rootQuadranceFloor :=
  (congrArg Readings.floor lifted.readings_eq).trans_le
    (read_floor_le_head bank edge walk sheet lifted.head lifted.steps)

/-- The cached common floor pays the retained original terminal preparation's same numerical budget. -/
theorem floor_le_terminal (lifted : Lift bank edge walk sheet) :
    lifted.floor ≤ lifted.terminal.connection.entry.transport.budget.rootQuadranceFloor :=
  (congrArg (fun readings : Readings frames finish => readings.floor ≤
    readings.terminal.connection.entry.transport.budget.rootQuadranceFloor) lifted.readings_eq).mpr
      (read_floor_le_terminal bank edge walk sheet lifted.head lifted.steps)

/-- The complete cached root word compares with the polynomial on its same ordered original base word.

Each saved signed step consumes its original homotopy. The retained corner
comparisons prepend those original words without a supplied global
homotopy or further preparation of any root or endpoint frame.
-/
theorem homotopy (lifted : Lift bank edge walk sheet) :
    Comparison.ChainHomotopyFormula (Coordinate.coordinatePositivePower (degree.value - 1)) polynomial
      lifted.base lifted.vertices lifted.basePoint lifted.baseVertices :=
  (congrArg (fun readings : Readings frames finish =>
    Comparison.ChainHomotopyFormula (Coordinate.coordinatePositivePower (degree.value - 1)) polynomial
      lifted.base readings.vertices lifted.basePoint readings.baseVertices) lifted.readings_eq).mpr
        (read_homotopy bank edge walk sheet lifted.head lifted.steps)

/-- Every edge of the complete saved root word retains its cached positive common coordinate floor.

Each original signed step and inserted corner is covered. The proof
transports only the scalar vertex-word and floor readbacks, retaining the
original sampled step owners and their membership certificates.
-/
theorem edge_normSq_lower (lifted : Lift bank edge walk sheet)
    (rootEdge : Gaussian.Basic.Canonical × Gaussian.Basic.Canonical)
    (member : rootEdge ∈ Polygon.Chain.edges lifted.base lifted.vertices)
    {time : Fraction.Rational} (inside : 0 ≤ time ∧ time ≤ 1) :
    lifted.floor ≤ Gaussian.Norm.Basic.normSq (Affine.line rootEdge.1 (rootEdge.2 - rootEdge.1) time) := by
  have sameVertices := congrArg Readings.vertices lifted.readings_eq
  have retained := (congrArg (fun vertices =>
    rootEdge ∈ Polygon.Chain.edges lifted.base vertices) sameVertices).mp member
  exact (congrArg Readings.floor lifted.readings_eq).trans_le
    (read_edge_normSq_lower bank edge walk sheet lifted.head lifted.steps rootEdge retained time inside)

/-- Construct the complete retained grid walk's finite phase telescope on its same actual root polygon.

The common positive floor and joined root word are read from the same
stored aggregate. The edge family reuses them without sampling a step,
joining a word or folding the original numerical budgets again.
-/
def phase (lifted : Lift bank edge walk sheet) :
    Phase.ChainPhaseFormula Monomial.Coordinate.coordinatePolynomial lifted.base lifted.vertices :=
  let floor := lifted.floor
  Phase.ChainPhaseFormula.ofEdges Monomial.Coordinate.coordinatePolynomial lifted.base lifted.vertices
    (fun edge member =>
      { bound := floor
        positive := lifted.floor_positive
        lower := by
          intro time inside
          have lower := lifted.edge_normSq_lower edge member inside
          simpa only [-eq_self, -iff_self, Path.Components.eval_pathReal, Path.Components.eval_pathImag,
            Monomial.Coordinate.coordinatePolynomial_eval, Gaussian.Norm.Basic.normSq] using lower })

end Lift

end Purelib.RootIsolation.Power.Grid.EdgeBank
