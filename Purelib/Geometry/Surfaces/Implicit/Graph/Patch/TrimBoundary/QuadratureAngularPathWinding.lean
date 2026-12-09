module

public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.TrimBoundary.QuadratureAngularPath
public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Loop.TangentHalfPlane

/-! # The directed affine ray word of an original trim angular path -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Boundary.Reading

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Interval (Bounds)
open Purelib.Geometry.Rational.Box.Boundary.Curve (Axis)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh (orientedValue)
open Purelib.Geometry.Rational.Plane.Turn (Lifted)
open Purelib.Geometry.Space (Box)
open Purelib.Integration.Partition renaming Interval → ClockCell
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

variable {equation trim : Sparse Rational 3} {box : Box} {normal : Fin 3}
variable {patch : Patch equation box normal} {firstClock : Bool}
variable {direction : SolveDirection patch trim firstClock} {request : ReadingRequest patch trim} {solve : Bounds}

/-- Orient a cached calibrated ray by the original arc's direction of travel in this clock. -/
@[expose] public def AngularNode.directedRay {time : Rational}
    (node : AngularNode direction request solve time)
    (ascending : Bool) : Canonical :=
  let ray : Canonical := ⟨node.frame.1.re, node.frame.1.im⟩
  if ascending then ray else -ray

namespace AngularPath

variable {finish : Rational} {last : AngularNode direction request solve finish} {chordGrid : Quadrature}

/-- Read every original tagged node before the last, in increasing clock order.

The tags and calibrated frames are read from the original shared node cache.
The final supplied node is kept separately by the original angular path.
-/
@[expose] public def beforeLastRays (ascending : Bool) : {cells : List ClockCell} →
    {reading : Reading direction request solve cells} →
    {first : AngularNode direction request solve (firstClockOf finish cells)} →
    AngularPath last chordGrid reading first → List (Rational × Canonical)
  | _, _, _, .done => []
  | _, _, _, .next (cell := cell) node _ _ _ later =>
    (cell.start, node.directedRay ascending) :: beforeLastRays ascending later

variable {cells : List ClockCell} {reading : Reading direction request solve cells}
variable {first : AngularNode direction request solve (firstClockOf finish cells)}
variable (path : AngularPath last chordGrid reading first)

/-- Read the original interior rays in the original directed order, with actual clock tags. -/
@[expose] public def directedInside (ascending : Bool) : List (Rational × Canonical) :=
  let interior := (path.beforeLastRays ascending).tail
  if ascending then interior else interior.reverse

/-- The actual first directed frame ray at the original physical clock end. -/
@[expose] public def firstRay (_path : AngularPath last chordGrid reading first) (ascending : Bool) : Canonical :=
  if ascending then first.directedRay ascending else last.directedRay ascending

/-- The actual final directed frame ray at the original physical clock end. -/
@[expose] public def lastRay (_path : AngularPath last chordGrid reading first) (ascending : Bool) : Canonical :=
  if ascending then last.directedRay ascending else first.directedRay ascending

/-- The empty original angular path has one ray and no affine scans. -/
@[expose] public def frameSegments {axis : Axis} {forward : Bool} (cells : List ClockCell)
    (source target : PortRay axis forward) (inside : List (PortRay axis forward)) : List (PortSegment axis forward) :=
  match cells with
  | [] => []
  | _ :: _ => portWordSegments source target inside

/-- The empty original clock path starts and finishes at the same retained frame. -/
private theorem firstRay_eq_lastRay_of_empty (ascending : Bool) (empty : cells = []) :
    path.firstRay ascending = path.lastRay ascending := by
  cases path with
  | done =>
    cases ascending <;> rfl
  | next => cases empty

set_option genInjectivity false in
/-- The specification equalities retained by a `FrameWord`. -/
public structure FrameWordLaws (axis : Axis) (forward ascending : Bool)
    (source target : PortRay axis forward) (inside : List (PortRay axis forward))
    (scans : List (PortSegment axis forward)) : Prop where
  /-- The exact scans use the retained source, target, and every original inner ray. -/
  scans_eq : scans = frameSegments cells source target inside
  /-- The source is the original directed cached endpoint. -/
  source_eq : source.val = path.firstRay ascending
  /-- The target is the original directed cached endpoint. -/
  target_eq : target.val = path.lastRay ascending
  /-- No original finite interior observation was added or removed. -/
  inside_eq : inside.map Subtype.val = (path.directedInside ascending).map Prod.snd

set_option genInjectivity false in
/-- A checked directed original angular path in one strict coordinate half-plane. -/
public structure FrameWord (axis : Axis) (forward ascending : Bool) where
  /-- The source ray is the actual directed cached frame at the original source clock. -/
  source : PortRay axis forward
  /-- The target ray is the actual directed cached frame at the original target clock. -/
  target : PortRay axis forward
  /-- The inner rays retain exactly the original directed order in the path. -/
  inside : List (PortRay axis forward)
  /-- The actual affine scans of the consecutive directed original nodes. -/
  scans : List (PortSegment axis forward)
  /-- The retained specification equalities for the directed frame word. -/
  laws : path.FrameWordLaws axis forward ascending source target inside scans

variable {path}

/-- The exact scans use the retained source, target, and every original inner ray. -/
public theorem FrameWord.scans_eq {axis : Axis} {forward ascending : Bool}
    (word : path.FrameWord axis forward ascending) :
    word.scans = frameSegments cells word.source word.target word.inside :=
  word.laws.scans_eq

/-- The source is the original directed cached endpoint. -/
public theorem FrameWord.source_eq {axis : Axis} {forward ascending : Bool}
    (word : path.FrameWord axis forward ascending) :
    word.source.val = path.firstRay ascending :=
  word.laws.source_eq

/-- The target is the original directed cached endpoint. -/
public theorem FrameWord.target_eq {axis : Axis} {forward ascending : Bool}
    (word : path.FrameWord axis forward ascending) :
    word.target.val = path.lastRay ascending :=
  word.laws.target_eq

/-- No original finite interior observation was added or removed. -/
public theorem FrameWord.inside_eq {axis : Axis} {forward ascending : Bool}
    (word : path.FrameWord axis forward ascending) :
    word.inside.map Subtype.val = (path.directedInside ascending).map Prod.snd :=
  word.laws.inside_eq

/-- An empty original angular path retains no internal affine scan. -/
public theorem FrameWord.scans_empty {axis : Axis} {forward ascending : Bool}
    (word : path.FrameWord axis forward ascending) (empty : cells = []) : word.scans = [] := by
  cases empty
  exact word.scans_eq

/-- A nonempty original angular path retains its complete ordered adjacent-ray word. -/
public theorem FrameWord.scans_nonempty {axis : Axis} {forward ascending : Bool}
    (word : path.FrameWord axis forward ascending) (nonempty : cells ≠ []) :
    word.scans = portWordSegments word.source word.target word.inside := by
  rw [word.scans_eq]
  cases cells with
  | nil => exact (nonempty rfl).elim
  | cons _ _ => rfl

/-- The exact signed lift of the checked word composed from its original adjacent ray scans. -/
public def FrameWord.turn {axis : Axis} {forward ascending : Bool}
    (word : path.FrameWord axis forward ascending) : Lifted (1 : Rational) :=
  Lifted.sum (by decide +kernel) PortSegment.turn word.scans

/-- The affine turn cache uses exactly the original directed node word. -/
public theorem FrameWord.turn_read {axis : Axis} {forward ascending : Bool}
    (word : path.FrameWord axis forward ascending) :
    word.turn = portWordTurn word.source word.target word.inside := by
  rw [FrameWord.turn, word.scans_eq]
  cases cells with
  | nil =>
    have same : word.source.val = word.target.val :=
      word.source_eq.trans ((path.firstRay_eq_lastRay_of_empty ascending rfl).trans word.target_eq.symm)
    have samePort : word.source = word.target := Subtype.ext same
    rw [portWordTurn_eq, ← samePort, ← PortSegment.between_turn, PortSegment.between_self]
    rfl
  | cons _ _ =>
    exact (portWordTurn_read word.source word.target word.inside).symm

/-- Retain the original two physical endpoint connector scans with the unchanged inner scans. -/
public def FrameWord.attachedScans {axis : Axis} {forward ascending : Bool}
    (word : path.FrameWord axis forward ascending) (entry exit : PortRay axis forward) :
    List (PortSegment axis forward) :=
  [PortSegment.between entry word.source] ++ (word.scans ++ [PortSegment.between word.target exit])

/-- The attached scan inventory adds only the two actual wall connectors. -/
public theorem FrameWord.attachedScans_read {axis : Axis} {forward ascending : Bool}
    (word : path.FrameWord axis forward ascending) (entry exit : PortRay axis forward) :
    word.attachedScans entry exit =
      [PortSegment.between entry word.source] ++ (word.scans ++ [PortSegment.between word.target exit]) := (rfl)

/-- With both actual endpoint connectors, the scan word reads the exact shared wall-to-wall lift. -/
public theorem FrameWord.attachedScans_turn {axis : Axis} {forward ascending : Bool}
    (word : path.FrameWord axis forward ascending) (entry exit : PortRay axis forward) :
    Lifted.sum (by decide +kernel) PortSegment.turn (word.attachedScans entry exit) =
      (PortSegment.between entry exit).turn := by
  rw [attachedScans, Lifted.sum_append, Lifted.sum_append, Lifted.sum_singleton, Lifted.sum_singleton]
  change Lifted.compose ((PortSegment.between entry word.source).turn)
    (Lifted.compose word.turn ((PortSegment.between word.target exit).turn)) = _
  rw [word.turn_read, PortSegment.between_turn, PortSegment.between_turn, PortSegment.between_turn]
  exact portWordTurn_attach entry exit word.source word.target word.inside

variable (path)

set_option genInjectivity false in
/-- The directed original frame word or the original cache entry whose clock sign is unpaid. -/
public inductive FrameWordOutcome (axis : Axis) (forward ascending : Bool) where
  /-- The original directed first endpoint fails the retained strict coordinate. -/
  | sourceUnresolved (failed : ¬ 0 < orientedValue forward (axis.read (path.firstRay ascending)))
  /-- The original directed last endpoint fails the retained strict coordinate. -/
  | targetUnresolved (failed : ¬ 0 < orientedValue forward (axis.read (path.lastRay ascending)))
  /-- A particular original clock and cached calibrated interior ray fails the retained strict coordinate. -/
  | insideUnresolved (tag : Rational × Canonical) (original : tag ∈ path.directedInside ascending)
      (failed : ¬ 0 < orientedValue forward (axis.read tag.2))
  /-- The path's exact original frame rays admit every affine scan in the same half-plane. -/
  | ready (word : path.FrameWord axis forward ascending)

/-- Check the actual clock-tagged interior ray list without reading its original polynomial again. -/
private def inspectInside (axis : Axis) (forward : Bool) (rows : List (Rational × Canonical)) :
    {checked : List (PortRay axis forward) // checked.map Subtype.val = rows.map Prod.snd} ⊕
      {tag : Rational × Canonical // tag ∈ rows ∧ ¬ 0 < orientedValue forward (axis.read tag.2)} :=
  match rows with
  | [] => .inl ⟨[], rfl⟩
  | tag :: tail =>
    if paid : 0 < orientedValue forward (axis.read tag.2) then
      match inspectInside axis forward tail with
      | .inl saved => .inl ⟨⟨tag.2, paid⟩ :: saved.val, congrArg (List.cons tag.2) saved.property⟩
      | .inr ⟨failed, member, unpaid⟩ => .inr ⟨failed, List.Mem.tail tag member, unpaid⟩
    else .inr ⟨tag, List.Mem.head tail, paid⟩

/-- Check and retain the actual angular path's directed affine ray word in the selected half-plane. -/
public def checkFrameWord (axis : Axis) (forward ascending : Bool) : path.FrameWordOutcome axis forward ascending :=
  let a := path.firstRay ascending
  let b := path.lastRay ascending
  if source : 0 < orientedValue forward (axis.read a) then
    if target : 0 < orientedValue forward (axis.read b) then
      match inspectInside axis forward (path.directedInside ascending) with
      | .inl interior =>
        let left : PortRay axis forward := ⟨a, source⟩
        let right : PortRay axis forward := ⟨b, target⟩
        let scans := frameSegments cells left right interior.val
        .ready ⟨left, right, interior.val, scans, ⟨rfl, rfl, rfl, interior.property⟩⟩
      | .inr ⟨tag, original, failed⟩ => .insideUnresolved tag original failed
    else .targetUnresolved target
  else .sourceUnresolved source

end AngularPath

end Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Boundary.Reading
