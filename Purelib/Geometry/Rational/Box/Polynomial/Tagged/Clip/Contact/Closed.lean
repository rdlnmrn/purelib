module

public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Contact.Seam
public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Contact.Turn
public import Purelib.Topology.Chain.PathBoundary
public import Purelib.Data.Fin.Check

/-! # Closed ordered words of original sweep and turn contacts -/

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Fin (Check)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Interval (Bounds)
open Purelib.Data.Rat.Interval.Bisection (Bracket)
open Purelib.Geometry.Rational.Box.Boundary.Curve (Axis)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)

set_option genInjectivity false in
/-- An original contact leaf admits either an opposite-face sweep or an adjacent-face turn. -/
public inductive ContactPiece {model : Sparse Rational 2} {source} (cell : ClipCell model source) (depth : Nat)
  | sweep (axis : Axis) (arc : ContactArc cell axis depth)
  | turn (arc : ContactTurn.AtDepth cell depth)

set_option genInjectivity false in
/-- A boundary request retains the local attempts when neither supported configuration succeeds. -/
public inductive PieceOutcome {model : Sparse Rational 2} {source} (cell : ClipCell model source) (depth : Nat)
  | admitted (piece : ContactPiece cell depth)
  | unresolved (sweep : ContactOutcome cell depth) (turn : TurnOutcome cell)
      (sweepFailed : ∀ axis arc, sweep ≠ .admitted axis arc)
      (turnFailed : ∀ arc, turn ≠ .admitted arc)

/-- Inspect the alternate original turn after the sweep attempt has failed. -/
private def tryTurn {model : Sparse Rational 2} {source} {cell : ClipCell model source} {depth : Nat}
    (sweep : ContactOutcome cell depth) (failed : ∀ axis arc, sweep ≠ .admitted axis arc) :
    PieceOutcome cell depth :=
  match cell.inspectTurn with
  | .admitted arc => .admitted (.turn (arc.atDepth depth))
  | .resolved separate => .unresolved sweep (.resolved separate) failed (fun _ same => by cases same)
  | .collapsed contact invalid =>
    .unresolved sweep (.collapsed contact invalid) failed (fun _ same => by cases same)
  | .horizontalUnresolved ranges contains =>
    .unresolved sweep (.horizontalUnresolved ranges contains) failed (fun _ same => by cases same)
  | .verticalUnresolved xSign ranges contains =>
    .unresolved sweep (.verticalUnresolved xSign ranges contains) failed (fun _ same => by cases same)
  | .cornersUnresolved xSign ySign values unproved opposite oppositeUnproved =>
    .unresolved sweep (.cornersUnresolved xSign ySign values unproved opposite oppositeUnproved)
      failed (fun _ same => by cases same)

/-- Prefer the already checked sweep and try a turn on the same original leaf if needed. -/
public def ClipCell.inspectPiece {model : Sparse Rational 2} {source} (cell : ClipCell model source) (depth : Nat) :
    PieceOutcome cell depth :=
  match cell.inspectContact depth with
  | .admitted axis arc => .admitted (.sweep axis arc)
  | .resolved separate => tryTurn (.resolved separate) (fun _ _ same => by cases same)
  | .collapsed contact invalid => tryTurn (.collapsed contact invalid) (fun _ _ same => by cases same)
  | .unresolved contact xFailure yFailure =>
    tryTurn (.unresolved contact xFailure yFailure) (fun _ _ same => by cases same)

/-- Inspect all original retained contacts in their original cut-tree order. -/
@[expose] public def ClipObservation.inspectPieces {root : Box} {mesh : Mesh root} {source} {model : Sparse Rational 2}
    {original : Observation mesh source} (saved : ClipObservation original model) (depth : Nat) :
    List (Σ cell : ClipCell model source, PieceOutcome cell depth) :=
  saved.unresolvedCells.map fun cell => ⟨cell, cell.inspectPiece depth⟩

set_option genInjectivity false in
/-- A selected side and its exact original bracket, shared by both local boundary shapes. -/
public structure ContactPort (model : Sparse Rational 2) (box : Box) where
  /-- The actual pivot varying along this original side. -/
  axis : Axis
  /-- True when the original side is the upper transverse face. -/
  upper : Bool
  /-- True when the original level increases along the pivot. -/
  rising : Bool
  /-- The original bracket on that precise polynomial fiber. -/
  bracket : Bracket (fiberValue model axis rising (faceCoordinate axis.other box upper)) 0

namespace ContactPort

variable {model : Sparse Rational 2} {box : Box}

set_option genInjectivity false in
/-- An exact common endpoint word keeps its original pivot, direction, clock and bracket endpoints. -/
public structure Key where
  /-- Index of the original pivot axis (`0` for `x`, `1` for `y`). -/
  axisIndex : Fin 2
  /-- True when the original level increases along the pivot. -/
  rising : Bool
  /-- Coordinate of the transverse face. -/
  clock : Rational
  /-- Lower endpoint of the original bracket interval. -/
  lower : Rational
  /-- Upper endpoint of the original bracket interval. -/
  upper : Rational
deriving @[expose] DecidableEq

/-- The matching key identifies the literal signed map and two original bracket tags. -/
@[expose] public def key (port : ContactPort model box) : Key :=
  ⟨axisIndex port.axis, port.rising, faceCoordinate port.axis.other box port.upper,
    port.bracket.interval.lower, port.bracket.interval.upper⟩

/-- Exact connection avoids an unresolved corner of either original side. -/
@[expose] public def Placed (port : ContactPort model box) : Prop :=
  ContactArc.StrictlyInside port.bracket.interval (axisSpan port.axis box)

/-- The exact original side corners are separated by two rational comparisons. -/
public instance (port : ContactPort model box) : Decidable port.Placed :=
  inferInstanceAs (Decidable (ContactArc.StrictlyInside port.bracket.interval (axisSpan port.axis box)))

/-- The original transverse coordinate is at an outer side of the input rectangle. -/
@[expose] public def Outer (root : Box) (port : ContactPort model box) : Prop :=
  let clock := faceCoordinate port.axis.other box port.upper
  let whole := axisSpan port.axis.other root
  clock = whole.lower ∨ clock = whole.upper

/-- Check the original clock against the two outer coordinate values. -/
public instance (root : Box) (port : ContactPort model box) : Decidable (Outer root port) := by
  unfold Outer
  infer_instance

end ContactPort

namespace ContactPiece

variable {model : Sparse Rational 2} {source} {cell : ClipCell model source} {depth : Nat}

/-- Read the actual directed side of either admitted original boundary piece. -/
@[expose] public def port (piece : ContactPiece cell depth) (exit : Bool) : ContactPort model cell.sample.box :=
  match piece with
  | .sweep axis arc =>
    let chosen := arc.directedSide exit
    ⟨axis, chosen, arc.sweep.rising, arc.sideBracket chosen⟩
  | .turn observed =>
    let arc := observed.turn
    let axis := if exit then arc.exitAxis else arc.entryAxis
    match axis with
    | .x => ⟨.x, arc.sideUpper .x, arc.horizontal.rising, observed.horizontal⟩
    | .y => ⟨.y, arc.sideUpper .y, arc.vertical.rising, observed.vertical⟩

end ContactPiece

/-- A directed word retains every original contact occurrence and chosen local realization. -/
public abbrev ContactWord (model : Sparse Rational 2) (source : Canonical → Rational) (depth : Nat) :=
  List (Σ cell : ClipCell model source, ContactPiece cell depth)

namespace ContactWord

variable {model : Sparse Rational 2} {source : Canonical → Rational} {depth : Nat}

/-- The original entering side demands the opposite geometric side of the previous exit. -/
@[expose] public def start (arc : Σ cell : ClipCell model source, ContactPiece cell depth) :
    ContactPort.Key × Bool :=
  let port := arc.2.port false
  (port.key, !port.upper)

/-- The original leaving side supplies its own actual geometric side. -/
@[expose] public def finish (arc : Σ cell : ClipCell model source, ContactPiece cell depth) :
    ContactPort.Key × Bool :=
  let port := arc.2.port true
  (port.key, port.upper)

/-- Check exact incidence in the supplied original order. -/
private def checkPath (word : ContactWord model source depth) (first last : ContactPort.Key × Bool) :
    Decidable (PathEndpoints start finish word first last) :=
  match word with
  | [] =>
    if same : first = last then isTrue (same ▸ PathEndpoints.nil first)
    else isFalse (fun path => same path.nil_eq)
  | head :: tail =>
    if same : start head = first then
      match checkPath tail (finish head) last with
      | isTrue next => isTrue ((PathEndpoints.cons next).castStart same)
      | isFalse away =>
        isFalse (fun path => by
          cases path with
          | cons retained => exact away retained)
    else isFalse (fun path => same path.cons_start.symm)

/-- Exact local endpoint placement prevents joining through a leaf corner. -/
@[expose] public def Placed (arc : Σ cell : ClipCell model source, ContactPiece cell depth) : Prop :=
  (arc.2.port false).Placed ∧ (arc.2.port true).Placed

/-- The original word needs two checked endpoint placements per original arc. -/
public instance (arc : Σ cell : ClipCell model source, ContactPiece cell depth) : Decidable (Placed arc) :=
  inferInstanceAs (Decidable ((arc.2.port false).Placed ∧ (arc.2.port true).Placed))

/-- An actual side of this original piece reaches the original root rectangle. -/
@[expose] public def OnOuter (root : Box) (arc : Σ cell : ClipCell model source, ContactPiece cell depth) : Prop :=
  (arc.2.port false).Outer root ∨ (arc.2.port true).Outer root

/-- The exact coordinate values decide outer endpoint placement. -/
public instance (root : Box) (arc : Σ cell : ClipCell model source, ContactPiece cell depth) :
    Decidable (OnOuter root arc) := by
  unfold OnOuter
  infer_instance

/-- Neither actual original side in this piece is a side of the root rectangle. -/
@[expose] public def Interior (root : Box) (arc : Σ cell : ClipCell model source, ContactPiece cell depth) : Prop :=
  ¬ OnOuter root arc

/-- The exact outer-side decision also certifies interior placement. -/
public instance (root : Box) (arc : Σ cell : ClipCell model source, ContactPiece cell depth) :
    Decidable (Interior root arc) :=
  inferInstanceAs (Decidable (¬ OnOuter root arc))

set_option genInjectivity false in
/-- The exact ordered-word result retains the closed directed path or the first failed geometric obligation. -/
public inductive CycleCheck (root : Box) (word : ContactWord model source depth)
  | empty (original : word = [])
  | outer (index : Fin word.length) (onRoot : OnOuter root (word.get index))
  | corner (index : Fin word.length) (unseparated : ¬ Placed (word.get index))
  | openWord (anchor : ContactPort.Key × Bool)
      (failed : ¬ PathEndpoints start finish word anchor anchor)
  | closed (anchor : ContactPort.Key × Bool) (original : word ≠ [])
      (interior : ∀ index : Fin word.length, Interior root (word.get index))
      (placed : ∀ index : Fin word.length, Placed (word.get index))
      (path : PathEndpoints start finish word anchor anchor)

/-- Check the actual ordered contact arcs for a closed original exact-incidence path. -/
public def checkCycle (root : Box) (word : ContactWord model source depth) : CycleCheck root word :=
  match word with
  | [] => .empty rfl
  | first :: rest =>
    let anchor := start first
    match Check.check (fun index : Fin (first :: rest).length => Interior root ((first :: rest).get index)) with
    | .invalid index failed =>
      if outer : OnOuter root ((first :: rest).get index) then .outer index outer
      else False.elim (failed outer)
    | .valid interior =>
      match Check.check (fun index : Fin (first :: rest).length => Placed ((first :: rest).get index)) with
      | .invalid index unseparated => .corner index unseparated
      | .valid placed =>
        match checkPath (first :: rest) anchor anchor with
        | isFalse failed => .openWord anchor failed
        | isTrue path => .closed anchor (fun impossible => by cases impossible) interior placed path

end ContactWord

/-- One original retained boundary row with its actual local outcome. -/
public abbrev PieceRow (model : Sparse Rational 2) (source : Canonical → Rational) (depth : Nat) :=
  Σ cell : ClipCell model source, PieceOutcome cell depth

namespace PieceRow

variable {model : Sparse Rational 2} {source : Canonical → Rational} {depth : Nat}

/-- Both kinds of original admitted local arcs may appear in the ordered word. -/
@[expose] public def Ready (row : PieceRow model source depth) : Prop :=
  match row.2 with
  | .admitted _ => True
  | .unresolved .. => False

/-- Inspect the original local result without recomputing its geometry. -/
public instance (row : PieceRow model source depth) : Decidable row.Ready :=
  match row with
  | ⟨_, .admitted _⟩ => isTrue True.intro
  | ⟨_, .unresolved ..⟩ => isFalse id

/-- Read the original exact piece on a successfully checked row. -/
@[expose] public def piece (row : PieceRow model source depth) (admitted : row.Ready) :
    Σ cell : ClipCell model source, ContactPiece cell depth :=
  match row, admitted with
  | ⟨cell, .admitted original⟩, _ => ⟨cell, original⟩
  | ⟨_, .unresolved ..⟩, impossible => False.elim impossible

end PieceRow

set_option genInjectivity false in
/-- A mixed local-piece bank keeps the original ordered contact observations and their checked outcomes. -/
public structure PieceBank {root : Box} {mesh : Mesh root} {model : Sparse Rational 2}
    {source : Canonical → Rational} {original : Observation mesh source}
    (saved : ClipObservation original model) (depth : Nat) where
  /-- The actual checked local outcomes in their original order. -/
  rows : List (PieceRow model source depth)
  /-- Every original outcome was acquired from the same retained area contact. -/
  rows_eq : rows = saved.inspectPieces depth

/-- Observe the actual original local boundary bank once. -/
public def ClipObservation.pieceBank {root : Box} {mesh : Mesh root} {model : Sparse Rational 2}
    {source : Canonical → Rational} {original : Observation mesh source}
    (saved : ClipObservation original model) (depth : Nat) : PieceBank saved depth :=
  ⟨saved.inspectPieces depth, rfl⟩

namespace PieceBank

variable {root : Box} {mesh : Mesh root} {model : Sparse Rational 2}
variable {source : Canonical → Rational} {original : Observation mesh source} {depth : Nat}
variable {saved : ClipObservation original model} (bank : PieceBank saved depth)

/-- The requested position indexes one actual original occurrence of the retained contact bank. -/
@[expose] public def rowAt (order : List (Fin bank.rows.length)) (index : Fin order.length) :
    PieceRow model source depth :=
  bank.rows.get (order.get index)

set_option genInjectivity false in
/-- The checked cycle request retains its exact original proposed order and every detected obstruction. -/
public inductive OrderedOutcome (order : List (Fin bank.rows.length))
  | repeated (notDistinct : ¬ order.Nodup)
  | localUnresolved (slot : Fin order.length) (unresolved : ¬ (bank.rowAt order slot).Ready)
  | checked (admitted : ∀ slot : Fin order.length, (bank.rowAt order slot).Ready)
      (word : ContactWord model source depth)
      (original : word = List.ofFn (fun slot => (bank.rowAt order slot).piece (admitted slot)))
      (result : ContactWord.CycleCheck root word)

/-- Read and verify the requested ordered original occurrences directly from their retained bank. -/
@[expose] public def checkOrder (order : List (Fin bank.rows.length)) : bank.OrderedOutcome order :=
  if distinct : order.Nodup then
    match Check.check (fun slot : Fin order.length => (bank.rowAt order slot).Ready) with
    | .invalid slot unresolved => .localUnresolved slot unresolved
    | .valid admitted =>
      let word := List.ofFn (fun slot => (bank.rowAt order slot).piece (admitted slot))
      .checked admitted word rfl (ContactWord.checkCycle root word)
  else .repeated distinct

end PieceBank

end Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh
