module

public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.ContactSweep.Refinement
public import Purelib.Geometry.Rational.Box.Subdivision.Coordinate
-- The open path conversion reads the original retained key and midpoint observations.
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Contact.Ports

/-! # Ordered original turn children on a bisected sweep pivot -/

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.ContactArc

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Interval.Bisection (Bracket lower_le_midpoint midpoint_le_upper)
open Interval.Bisection renaming midpoint → rootMidpoint
open Purelib.Geometry.Rational.Box (CoordinateCut)
open Purelib.Geometry.Rational.Box.Boundary.Curve (Axis)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)

variable {model : Sparse Rational 2} {source} {cell lowCell highCell : ClipCell model source}
variable {axis : Axis} {depth childDepth : Nat}
/-- Cut the actual original pivot interval at its midpoint, keeping the full original transverse span. -/
public def pivotDivider (_parent : ContactArc cell axis depth) : CoordinateCut cell.sample.box := by
  let span := axisSpan axis cell.sample.box
  let middle := rootMidpoint span
  have inside := And.intro (lower_le_midpoint span) (midpoint_le_upper span)
  cases axis
  · exact .vertical middle inside
  · exact .horizontal middle inside

variable (parent : ContactArc cell axis depth)
variable (low : ContactTurn.AtDepth lowCell childDepth) (high : ContactTurn.AtDepth highCell childDepth)

/-- The original ordered children have exactly the owned boxes of the literal pivot divider. -/
@[expose] public def PivotBoxes (_low : ContactTurn.AtDepth lowCell childDepth)
    (_high : ContactTurn.AtDepth highCell childDepth) : Prop :=
  lowCell.sample.box = parent.pivotDivider.child 0 ∧ highCell.sample.box = parent.pivotDivider.child 1

/-- Equality of two exact box endpoints determines the original coordinate rectangle. -/
private def compareBoxes (first last : Box) : Decidable (first = last) :=
  if coordinates : first.xLower = last.xLower ∧ first.xUpper = last.xUpper ∧
      first.yLower = last.yLower ∧ first.yUpper = last.yUpper then
    isTrue (Box.ext coordinates.1 coordinates.2.1 coordinates.2.2.1 coordinates.2.2.2)
  else isFalse (fun equal => coordinates
    ⟨congrArg Box.xLower equal, congrArg Box.xUpper equal, congrArg Box.yLower equal, congrArg Box.yUpper equal⟩)

/-- The actual pivot-cut box comparison retains both original children. -/
private def decidePivotBoxes : Decidable (parent.PivotBoxes low high) :=
  letI := compareBoxes lowCell.sample.box (parent.pivotDivider.child 0)
  letI := compareBoxes highCell.sample.box (parent.pivotDivider.child 1)
  inferInstanceAs (Decidable
    (lowCell.sample.box = parent.pivotDivider.child 0 ∧ highCell.sample.box = parent.pivotDivider.child 1))

/-- A retained child turn keeps its original nominal observed cell. -/
private abbrev TurnOccurrence :=
  Σ child : ClipCell model source, ContactPiece child childDepth

/-- The parent's original sweep occurrence shares the same boundary-key format as the child turns. -/
@[expose] public def sweepOccurrence :
    Σ original : ClipCell model source, ContactPiece original depth :=
  ⟨cell, .sweep axis parent⟩

/-- The genuine first child is the one whose entering axis is the parent sweep's original pivot. -/
private def pivotPair : TurnOccurrence (model := model) (source := source) (childDepth := childDepth) ×
    TurnOccurrence (model := model) (source := source) (childDepth := childDepth) :=
  let earlier := (⟨lowCell, .turn low⟩ : TurnOccurrence (childDepth := childDepth))
  let later := (⟨highCell, .turn high⟩ : TurnOccurrence (childDepth := childDepth))
  if axisIndex (earlier.2.port false).axis = axisIndex axis then (earlier, later) else (later, earlier)

/-- The directed turns retain both original exterior keys and meet on the literal pivot wall. -/
public def PivotPorts : Prop :=
  let original := parent.sweepOccurrence
  let pair := pivotPair (axis := axis) low high
  let common := pair.1.2.port true
  ContactWord.start pair.1 = ContactWord.start original ∧
    ContactWord.finish pair.1 = ContactWord.start pair.2 ∧
    ContactWord.finish pair.2 = ContactWord.finish original ∧
    axisIndex common.axis = axisIndex axis.other ∧
    common.clock = rootMidpoint (axisSpan axis cell.sample.box) ∧
    ContactWord.Placed pair.1 ∧ ContactWord.Placed pair.2

/-- Check the actual directed keys, wall axis and strict original port placements. -/
private def decidePivotPorts : Decidable (parent.PivotPorts low high) := by
  unfold PivotPorts
  dsimp only
  infer_instance

set_option genInjectivity false in
/-- A checked pivot subdivision retains the actual two original turn children of the admitted sweep. -/
public structure PivotCut where
  /-- The child boxes are the two original exact coordinate cuts of the same parent. -/
  boxes : parent.PivotBoxes low high
  /-- The genuine oriented child endpoints preserve the original outer keys and their common wall. -/
  ports : parent.PivotPorts low high

set_option genInjectivity false in
/-- The attempted pivot subdivision retains the original child owners and the failed relation. -/
public inductive PivotCutCheck
  | ready (cut : parent.PivotCut low high)
  | boxesUnresolved (failed : ¬ parent.PivotBoxes low high)
  | portsUnresolved (boxes : parent.PivotBoxes low high) (failed : ¬ parent.PivotPorts low high)

/-- Check a pivot cut of an admitted sweep into actual adjacent-turn children. -/
public def checkPivotCut : parent.PivotCutCheck low high :=
  letI := decidePivotBoxes parent low high
  letI := decidePivotPorts parent low high
  if boxes : parent.PivotBoxes low high then
    if ports : parent.PivotPorts low high then .ready ⟨boxes, ports⟩
    else .portsUnresolved boxes ports
  else .boxesUnresolved boxes

namespace PivotCut

variable {parent low high} (cut : parent.PivotCut low high)

/-- Read the first actual original turn in the direction of this parent's sweep. -/
public def first (_cut : parent.PivotCut low high) : Σ child : ClipCell model source, ContactPiece child childDepth :=
  (pivotPair (axis := axis) low high).1

/-- Read the last actual original turn in the direction of this parent's sweep. -/
public def last (_cut : parent.PivotCut low high) : Σ child : ClipCell model source, ContactPiece child childDepth :=
  (pivotPair (axis := axis) low high).2

/-- Read both actual original child arcs in their directed order. -/
public def word : ContactWord model source childDepth := [cut.first, cut.last]

/-- The original parent point lies in one exact child without changing its parameter. -/
public def locate {point : Canonical} (inside : cell.sample.box.Contains point) :
    {i : Bool // if i then highCell.sample.box.Contains point else lowCell.sample.box.Contains point} := by
  let selected := parent.pivotDivider.locate point inside
  refine Fin.cases ?_ (Fin.cases ?_ (fun impossible => Fin.elim0 impossible)) selected.1 selected.2
  · intro left
    exact ⟨false, cut.boxes.1.symm ▸ left⟩
  · intro right
    exact ⟨true, cut.boxes.2.symm ▸ right⟩

/-- The two independently observed original arcs replace exactly the parent's original directed incidence. -/
public theorem path :
    PathEndpoints ContactWord.start ContactWord.finish cut.word
      (ContactWord.start parent.sweepOccurrence) (ContactWord.finish parent.sweepOccurrence) := by
  let pair := pivotPair (axis := axis) low high
  change PathEndpoints ContactWord.start ContactWord.finish [pair.1, pair.2]
    (ContactWord.start parent.sweepOccurrence) (ContactWord.finish parent.sweepOccurrence)
  have trailing : PathEndpoints ContactWord.start ContactWord.finish [pair.2]
      (ContactWord.start pair.2) (ContactWord.finish pair.2) := .cons (.nil _)
  exact ((PathEndpoints.cons (trailing.castStart cut.ports.2.1.symm)).castStart cut.ports.1).castFinish
    cut.ports.2.2.1

/-- All three exact old and new directed port readings lift the same certified original key path. -/
public theorem tagPath :
    PathEndpoints (ContactWord.tag false) (ContactWord.tag true) cut.word
      (ContactWord.tag false parent.sweepOccurrence) (ContactWord.tag true parent.sweepOccurrence) :=
  ((ContactWord.tags cut.path).castStart (ContactPort.keyTag_eq _)).castFinish (ContactPort.keyTag_eq _)

/-- The new original wall tag is the exit tag of the actual first retained turn. -/
public def joint : Canonical := ContactWord.tag true cut.first

/-- The two original child occurrences retain the same signed port key at the internal join. -/
public theorem joint_key : ContactWord.finish cut.first = ContactWord.start cut.last := cut.ports.2.1

/-- The single internal tag comes from the exact same original polynomial fiber for both children. -/
public theorem joint_eq : cut.joint = ContactWord.tag false cut.last :=
  (cut.first.2.port true).tag_eq_of_key_eq (cut.last.2.port false) (congrArg Prod.fst cut.ports.2.1)

/-- The internal join is the original polynomial fiber along the literal coordinate-cut wall. -/
public theorem joint_wall :
    axisIndex (cut.first.2.port true).axis = axisIndex axis.other ∧
      (cut.first.2.port true).clock = rootMidpoint (axisSpan axis cell.sample.box) :=
  ⟨cut.ports.2.2.2.1, cut.ports.2.2.2.2.1⟩

end PivotCut
end Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.ContactArc
