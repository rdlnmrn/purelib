module

public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Contact.Discover
public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Contact.PortsSeam
import Purelib.Data.Fin.Check
import Purelib.Data.List.OfFn.Basic
public import Purelib.Topology.BranchedCover.Double.Attachment

/-! # Closed original contact words with independently enclosed shared walls -/

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.PieceBank

open Purelib.Data.Fin (Check)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Interval.Bisection (Bracket)
open Interval.Bisection renaming midpoint → rootMidpoint
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.BranchedCover.Double.Attachment (cyclicSucc)

variable {root : Box} {mesh : Mesh root} {model : Sparse Rational 2}
variable {source : Canonical → Rational} {original : Observation mesh source} {depth : Nat}
variable {saved : ClipObservation original model} (bank : PieceBank saved depth)

/-- Project the actual admitted arc behind a cached original endpoint row. -/
public def Endpoints.piece (endpoint : bank.Endpoints) := (bank.rows.get endpoint.index).piece endpoint.ready

/-- Find actual forward candidates by common original wall enclosure on the cached endpoint bank. -/
public def sharedEntries (table : List bank.Endpoints) (departure : bank.Endpoints) : List bank.Endpoints :=
  table.filter fun arrival =>
    match departure.piece.2.checkWall arrival.piece.2 with
    | .shared _ => true
    | _ => false

/-- Find actual returning candidates on the same cached original endpoint bank. -/
public def sharedExits (table : List bank.Endpoints) (arrival : bank.Endpoints) : List bank.Endpoints :=
  table.filter fun departure =>
    match departure.piece.2.checkWall arrival.piece.2 with
    | .shared _ => true
    | _ => false

variable {bank} (order : List (Fin bank.rows.length))

/-- The original pieces at consecutive cyclic positions really enclose a common signed wall. -/
@[expose] public def WallJoin (ready : ∀ slot : Fin order.length, (bank.rowAt order slot).Ready)
    (nonempty : 0 < order.length) (slot : Fin order.length) : Prop :=
  let next := cyclicSucc nonempty slot
  let before := ((bank.rowAt order slot).piece (ready slot)).2
  let after := ((bank.rowAt order next).piece (ready next)).2
  before.SameWall after ∧ before.WallPlaced after

/-- Decide the join by inspecting the original pieces and the exact same finite wall checker. -/
private def decideWallJoin (ready : ∀ slot : Fin order.length, (bank.rowAt order slot).Ready)
    (nonempty : 0 < order.length) (slot : Fin order.length) : Decidable (WallJoin order ready nonempty slot) :=
  let next := cyclicSucc nonempty slot
  let before := ((bank.rowAt order slot).piece (ready slot)).2
  let after := ((bank.rowAt order next).piece (ready next)).2
  match before.checkWall after with
  | .different failed => isFalse (fun candidate => failed candidate.1)
  | .unseparated _ failed => isFalse (fun candidate => failed candidate.2)
  | .shared seam => isTrue ⟨seam.aligned, seam.placed⟩

set_option genInjectivity false in
/-- A closed directed word of original pieces with a common enclosure at each cyclic join.

The same original row indices and their retained observations supply all
arcs. Only each joining representative is read from the common bracket.
-/
public structure SharedCycle where
  /-- The original cycle has at least one occurrence. -/
  nonempty : 0 < order.length
  /-- No original contour row is reused. -/
  distinct : order.Nodup
  /-- Every indexed original local row has actual admitted geometry. -/
  ready : ∀ slot : Fin order.length, (bank.rowAt order slot).Ready
  /-- Every original arc is interior to the input rectangle. -/
  interior : ∀ slot, ContactWord.Interior root ((bank.rowAt order slot).piece (ready slot))
  /-- The final original exit also joins the initial original entry. -/
  joined : ∀ slot, WallJoin order ready nonempty slot

namespace SharedCycle

variable {order} (cycle : SharedCycle order)

/-- Read the actual original source cell and arc at a retained cyclic position. -/
public def arc (slot : Fin order.length) := (bank.rowAt order slot).piece (cycle.ready slot)

/-- The original cyclic sequence in the actual supplied indexed order. -/
public def word : ContactWord model source depth := List.ofFn cycle.arc

/-- The retained word is exactly the original pieces in the displayed indexed order. -/
public theorem word_eq : cycle.word =
    List.ofFn (fun slot => (bank.rowAt order slot).piece (cycle.ready slot)) := (rfl)

/-- Reading the complete shared word at its actual finite position returns the same admitted piece. -/
public theorem word_at (slot : Fin order.length) (inside : slot.val < cycle.word.length) :
    cycle.word[slot.val]'inside = cycle.arc slot :=
  (getElem_congr cycle.word_eq rfl inside).trans
    (Purelib.Data.List.OfFn.Basic.getElem_ofFn (fun index => (bank.rowAt order index).piece (cycle.ready index))
      slot _)

/-- The actual signed wall certificate retains the displayed exit and successor entry. -/
public theorem seam (slot : Fin order.length) :
    ContactPiece.SharedWall (cycle.arc slot).2 (cycle.arc (cyclicSucc cycle.nonempty slot)).2 :=
  ⟨(cycle.joined slot).1, (cycle.joined slot).2⟩

/-- A rational seam coordinate is computed from the exact shared enclosure of both original brackets. -/
public def parameter (slot : Fin order.length) (steps : Nat) : Rational :=
  rootMidpoint (Bracket.latest ((cycle.seam slot).bracket.refine steps)).interval

/-- The chosen seam coordinate stays in both original arc brackets at every finite refinement depth. -/
public theorem parameter_in_brackets (slot : Fin order.length) (steps : Nat) :
    ((cycle.arc slot).2.port true).bracket.interval.Contains (cycle.parameter slot steps) ∧
      ((cycle.arc (cyclicSucc cycle.nonempty slot)).2.port false).bracket.interval.Contains
        (cycle.parameter slot steps) :=
  (cycle.seam slot).midpoint_within steps

/-- The computed seam stays strictly inside each of the two actual original transverse faces. -/
public theorem parameter_strict (slot : Fin order.length) (steps : Nat) :
    let first := cycle.arc slot
    let last := cycle.arc (cyclicSucc cycle.nonempty slot)
    let firstSpan := axisSpan (first.2.port true).axis first.1.sample.box
    let lastSpan := axisSpan (last.2.port false).axis last.1.sample.box
    (firstSpan.lower < cycle.parameter slot steps ∧ cycle.parameter slot steps < firstSpan.upper) ∧
      (lastSpan.lower < cycle.parameter slot steps ∧ cycle.parameter slot steps < lastSpan.upper) :=
  (cycle.seam slot).midpoint_strict steps

/-- The same seam coordinate gives literally equal exit and entry points in the original directed word. -/
public theorem seam_point_eq (slot : Fin order.length) (steps : Nat) :
    ((cycle.arc slot).2.port true).point (cycle.parameter slot steps) =
      ((cycle.arc (cyclicSucc cycle.nonempty slot)).2.port false).point (cycle.parameter slot steps) :=
  (cycle.seam slot).point_eq (cycle.parameter slot steps)

end SharedCycle

set_option genInjectivity false in
/-- The original proposed word retains the checked cycle or its actual failed local obligation. -/
public inductive SharedOrderOutcome
  /-- A single closed component must have an actual original piece. -/
  | empty (failed : ¬ 0 < order.length)
  /-- The requested cycle reuses an original occurrence. -/
  | repeated (failed : ¬ order.Nodup)
  /-- Some actual original row is still unresolved at the checked contact resolution. -/
  | localUnresolved (slot : Fin order.length) (failed : ¬ (bank.rowAt order slot).Ready)
  /-- A named actual piece reaches an outer edge of the input rectangle. -/
  | outer (ready : ∀ slot : Fin order.length, (bank.rowAt order slot).Ready)
      (slot : Fin order.length) (failed : ¬ ContactWord.Interior root ((bank.rowAt order slot).piece (ready slot)))
  /-- A named original exit and its cyclic successor have unresolved common wall alignment or placement. -/
  | unresolved (ready : ∀ slot : Fin order.length, (bank.rowAt order slot).Ready)
      (nonempty : 0 < order.length) (slot : Fin order.length) (failed : ¬ WallJoin order ready nonempty slot)
  /-- The same original requested order is a checked closed oriented word. -/
  | checked (cycle : SharedCycle order)

/-- Check a closed order of actual original pieces using the common enclosure at every original seam. -/
public def checkSharedOrder : SharedOrderOutcome order :=
  if nonempty : 0 < order.length then
    if distinct : order.Nodup then
      match Check.check (fun slot : Fin order.length => (bank.rowAt order slot).Ready) with
      | .invalid slot unresolved => .localUnresolved slot unresolved
      | .valid ready =>
        match Check.check (fun slot => ContactWord.Interior root ((bank.rowAt order slot).piece (ready slot))) with
        | .invalid slot outside => .outer ready slot outside
        | .valid interior =>
          match @Check.check _ (WallJoin order ready nonempty) (decideWallJoin order ready nonempty) with
          | .invalid slot unresolved => .unresolved ready nonempty slot unresolved
          | .valid joined => .checked ⟨nonempty, distinct, ready, interior, joined⟩
    else .repeated distinct
  else .empty nonempty

end Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.PieceBank
