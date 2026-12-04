module

public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.ContactSweep.PivotCutKeptWallTracePreparation
public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Contact.Ports
import Purelib.Topology.Surface.Word.Selection
import Purelib.Data.List.Permutation

/-! # Exact contact chord occurrences of a prepared moved boundary -/

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.ContactArc.PivotCut.KeptWall.WallTrace

namespace PreparedMotion

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.List
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)
open Purelib.Geometry.Rational.Box.Boundary.Curve (Axis)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Polygon.Stokes (Triangulation)
open Purelib.Topology.Surface.Triangulation
open Purelib.Topology.Surface.Word.Selection (findFinite)

variable {model : Sparse Rational 2} {source}
variable {cell lowCell highCell : ClipCell model source} {axis : Axis} {depth childDepth : Nat}
variable {parent : ContactArc cell axis depth}
variable {low : ContactTurn.AtDepth lowCell childDepth} {high : ContactTurn.AtDepth highCell childDepth}
variable {cut : parent.PivotCut low high} {wall : cut.KeptWall}
variable {vertices faces : Nat} {original : Triangulation vertices faces} {current : Fan.State original}
variable {entry exit : Fin current.owner.boundary.length}
variable {trace : wall.WallTrace current.checked current.points.get entry exit}
variable (saved : PreparedMotion current trace)

/-- The selected original pivot child in parent contour direction. -/
public def child (cut : parent.PivotCut low high) (later : Bool) :
    Σ leaf : ClipCell model source, ContactPiece leaf childDepth :=
  if later then cut.last else cut.first

/-- The two literal final endpoint tags of a prepared original boundary occurrence. -/
public def edgeTags (slot : Fin saved.target.owner.boundary.length) : Canonical × Canonical :=
  let edge := saved.target.owner.boundary.get slot
  (saved.target.points.get edge.start, saved.target.points.get edge.finish)

/-- A checked original edge has both exact tags of the selected child and the literal moved vertex. -/
public def ContactEdgeFits (later : Bool) (slot : Fin saved.target.owner.boundary.length) : Prop :=
  let edge := saved.target.owner.boundary.get slot
  let arc := child cut later
  (if later then edge.start.val else edge.finish.val) = saved.chord.last.val ∧
    saved.edgeTags slot = (ContactWord.tag false arc, ContactWord.tag true arc)

private def decideContactEdge (later : Bool) (slot : Fin saved.target.owner.boundary.length) :
    Decidable (saved.ContactEdgeFits later slot) := by
  unfold ContactEdgeFits
  dsimp only
  exact inferInstance

set_option genInjectivity false in
/-- The two actual prepared exterior occurrences coincide exactly with the two directed child chords. -/
public structure ContactEdges where
  /-- The directed original boundary occurrence arriving at the moved representative. -/
  incoming : Fin saved.target.owner.boundary.length
  /-- The directed original boundary occurrence leaving the moved representative. -/
  outgoing : Fin saved.target.owner.boundary.length
  /-- The incoming edge reads the first exact child chord. -/
  firstFits : saved.ContactEdgeFits false incoming
  /-- The outgoing edge reads the last exact child chord. -/
  lastFits : saved.ContactEdgeFits true outgoing

namespace ContactEdges

variable {saved} (edges : saved.ContactEdges)

/-- Read the selected directed edge without rebuilding the original boundary bank. -/
public def slot (later : Bool) : Fin saved.target.owner.boundary.length :=
  if later then edges.outgoing else edges.incoming

/-- The selected original slot is an actual occurrence in the retained boundary words. -/
public theorem slot_mem (later : Bool) : edges.slot later ∈ saved.chord.boundarySlots :=
  (Permutation.mem_iff saved.boundary.inventory (edges.slot later)).mp
    (Permutation.ofFn_mem (fun index : Fin saved.target.owner.boundary.length => index) (edges.slot later))

/-- The actual incoming and outgoing original occurrences share the literal moved vertex. -/
public theorem shared :
    BoundaryWord.finish saved.target.owner edges.incoming =
      BoundaryWord.start saved.target.owner edges.outgoing :=
  Fin.ext (edges.firstFits.1.trans edges.lastFits.1.symm)

/-- The exact directed endpoint coefficient pair reads the same child bracket tags. -/
public theorem tags (later : Bool) :
    saved.edgeTags (edges.slot later) =
      (ContactWord.tag false (child cut later), ContactWord.tag true (child cut later)) :=
  match later with
  | false => edges.firstFits.2
  | true => edges.lastFits.2

end ContactEdges

set_option genInjectivity false in
/-- A local wall may need further contour subdivision before its original child chords are both present. -/
public inductive ContactEdgesCheck
  | ready (edges : saved.ContactEdges)
  | incomingUnmatched (absent : ∀ slot, ¬saved.ContactEdgeFits false slot)
  | outgoingUnmatched (incoming : Fin saved.target.owner.boundary.length)
      (matched : saved.ContactEdgeFits false incoming) (absent : ∀ slot, ¬saved.ContactEdgeFits true slot)

/-- Locate both original exterior occurrences using the literal moved vertex and exact directed tags. -/
public def checkContactEdges : saved.ContactEdgesCheck :=
  match @findFinite _ (saved.ContactEdgeFits false) (saved.decideContactEdge false) with
  | .absent absent => .incomingUnmatched absent
  | .found incoming first =>
    match @findFinite _ (saved.ContactEdgeFits true) (saved.decideContactEdge true) with
    | .absent absent => .outgoingUnmatched incoming first absent
    | .found outgoing last => .ready ⟨incoming, outgoing, first, last⟩

variable {otherSource : Canonical → Rational} {otherDepth : Nat}

/-- A contact occurrence has the same actual child rectangle and both signed original port keys. -/
public def ContactPieceFits (cut : parent.PivotCut low high) (later : Bool)
    (actual : Σ leaf : ClipCell model otherSource, ContactPiece leaf otherDepth) : Prop :=
  let original := child cut later
  let a := actual.1.sample.box
  let b := original.1.sample.box
  (a.xLower = b.xLower ∧ a.xUpper = b.xUpper ∧ a.yLower = b.yLower ∧ a.yUpper = b.yUpper) ∧
    ContactWord.start actual = ContactWord.start original ∧ ContactWord.finish actual = ContactWord.finish original

/-- Compare the actual rectangle and original proof-bearing keys without comparing analytic witnesses. -/
public def decideContactPiece (cut : parent.PivotCut low high) (later : Bool)
    (actual : Σ leaf : ClipCell model otherSource, ContactPiece leaf otherDepth) :
    Decidable (ContactPieceFits cut later actual) := by
  unfold ContactPieceFits
  dsimp only
  infer_instance

/-- A matching original occurrence retains both actual bracket tags of the selected child. -/
public theorem ContactPieceFits.tags {later : Bool}
    {actual : Σ leaf : ClipCell model otherSource, ContactPiece leaf otherDepth}
    (matched : ContactPieceFits cut later actual) :
    (ContactWord.tag false actual, ContactWord.tag true actual) =
      (ContactWord.tag false (child cut later), ContactWord.tag true (child cut later)) :=
  let original := child cut later
  congrArg₂ Prod.mk
    ((actual.2.port false).tag_eq_of_key_eq (original.2.port false) (congrArg Prod.fst matched.2.1))
    ((actual.2.port true).tag_eq_of_key_eq (original.2.port true) (congrArg Prod.fst matched.2.2))

/-- The prepared directed edge and any matching original piece have the exact same two endpoint tags. -/
public theorem ContactEdges.tags_of_piece {saved : PreparedMotion current trace} (edges : saved.ContactEdges)
    {later : Bool} {actual : Σ leaf : ClipCell model otherSource, ContactPiece leaf otherDepth}
    (matched : ContactPieceFits cut later actual) :
    saved.edgeTags (edges.slot later) = (ContactWord.tag false actual, ContactWord.tag true actual) :=
  (edges.tags later).trans matched.tags.symm

variable {meshRoot : Box} {mesh : Mesh meshRoot} {observed : Observation mesh otherSource}
variable {clipped : ClipObservation observed model} (bank : PieceBank clipped otherDepth)

/-- An actual original admitted row fits the selected child rectangle and both signed endpoint keys. -/
public def ContactRowFits (cut : parent.PivotCut low high) (later : Bool) (index : Fin bank.rows.length) : Prop :=
  ∃ admitted : (bank.rows.get index).Ready,
    ContactPieceFits cut later ((bank.rows.get index).piece admitted)

private def decideContactRow (cut : parent.PivotCut low high) (later : Bool) (index : Fin bank.rows.length) :
    Decidable (ContactRowFits bank cut later index) :=
  let row := bank.rows.get index
  if admitted : row.Ready then
    match decideContactPiece cut later (row.piece admitted) with
    | isTrue fits => isTrue ⟨admitted, fits⟩
    | isFalse fails => isFalse (fun ⟨_, fits⟩ => fails fits)
  else isFalse (fun ⟨ready, _⟩ => admitted ready)

set_option genInjectivity false in
/-- Both refined child pieces are exact original admitted rows of one original contact bank. -/
public structure ContactRows (cut : parent.PivotCut low high) where
  /-- The bank's original first child index in contour direction. -/
  first : Fin bank.rows.length
  /-- The bank's original last child index in contour direction. -/
  last : Fin bank.rows.length
  /-- The first literal original local construction succeeded. -/
  firstAdmitted : (bank.rows.get first).Ready
  /-- The last literal original local construction succeeded. -/
  lastAdmitted : (bank.rows.get last).Ready
  /-- First original rectangle and both original signed endpoint keys. -/
  firstFits : ContactPieceFits cut false ((bank.rows.get first).piece firstAdmitted)
  /-- Last original rectangle and both original signed endpoint keys. -/
  lastFits : ContactPieceFits cut true ((bank.rows.get last).piece lastAdmitted)

namespace ContactRows

variable {bank} (rows : ContactRows bank cut)

/-- The two actual original bank rows meet at their exact common directed incidence key. -/
public theorem shared :
    ContactWord.finish ((bank.rows.get rows.first).piece rows.firstAdmitted) =
      ContactWord.start ((bank.rows.get rows.last).piece rows.lastAdmitted) :=
  rows.firstFits.2.2.trans (cut.joint_key.trans rows.lastFits.2.1.symm)

/-- Both actual retained exterior slots read their corresponding original admitted bank rows. -/
public theorem edgeTags {saved : PreparedMotion current trace} (edges : saved.ContactEdges) :
    let incoming := (bank.rows.get rows.first).piece rows.firstAdmitted
    let outgoing := (bank.rows.get rows.last).piece rows.lastAdmitted
    saved.edgeTags edges.incoming = (ContactWord.tag false incoming, ContactWord.tag true incoming) ∧
    saved.edgeTags edges.outgoing = (ContactWord.tag false outgoing, ContactWord.tag true outgoing) :=
  ⟨edges.tags_of_piece rows.firstFits, edges.tags_of_piece rows.lastFits⟩

end ContactRows

set_option genInjectivity false in
/-- Failure retains which actual refined child is absent from the supplied original bank. -/
public inductive ContactRowsCheck (cut : parent.PivotCut low high)
  | ready (rows : ContactRows bank cut)
  | firstUnmatched (absent : ∀ index, ¬ContactRowFits bank cut false index)
  | lastUnmatched (first : Fin bank.rows.length) (fitted : ContactRowFits bank cut false first)
      (absent : ∀ index, ¬ContactRowFits bank cut true index)

/-- Look up the two exact original child rows without needing the whole contact bank to be closed. -/
public def checkContactRows (cut : parent.PivotCut low high) : ContactRowsCheck bank cut :=
  match @findFinite _ (ContactRowFits bank cut false) (decideContactRow bank cut false) with
  | .absent absent => .firstUnmatched absent
  | .found first fitted =>
    match @findFinite _ (ContactRowFits bank cut true) (decideContactRow bank cut true) with
    | .absent absent => .lastUnmatched first fitted absent
    | .found last fits =>
      have firstAdmitted : (bank.rows.get first).Ready := fitted.elim (fun ready _ => ready)
      have lastAdmitted : (bank.rows.get last).Ready := fits.elim (fun ready _ => ready)
      .ready ⟨first, last, firstAdmitted, lastAdmitted, fitted.elim (fun _ fit => fit), fits.elim (fun _ fit => fit)⟩

end PreparedMotion

end Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.ContactArc.PivotCut.KeptWall.WallTrace
