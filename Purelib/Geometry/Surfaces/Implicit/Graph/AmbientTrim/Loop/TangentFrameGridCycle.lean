module

public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Loop.TangentFrameGrid
-- The raw comparison uses the original tangent edge's coordinate-segment constructor.
import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Loop.Tangent
import Purelib.Algebra.Quadratic.Pair.Scale
import Purelib.Data.Fin.Check
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Rat.List.Minimum
import Purelib.Data.Vector.Dependent
import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Contact.Discover
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Contact.Ports
import Purelib.Geometry.Rational.Plane.Turn.Direction
import Purelib.Geometry.Rational.Plane.Turn.Lifted.Sum
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Reparameterization
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Scale
import Purelib.Polynomial.Dense.Gaussian.Path.Segment.Coordinate
import Purelib.Topology.Chain.PathBoundary
import Purelib.Tactic.Ring

/-! # Winding transfer on the original closed contact cycle -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph

open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data
open Gaussian
open Gaussian.Basic (Canonical)
open Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Data.Fin (Check)
open Interval (Bounds)
open Purelib.Data.Rat.List
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged
open Mesh
open Purelib.Geometry.Rational.Plane.Turn (Direction Lifted)
open Purelib.Geometry.Rational.Plane.Turn.Path (Cover Sample value)
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Geometry.Rational.Plane.Turn.Path.Filling
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Polynomial.Dense.Gaussian.Path.Segment (coordinate_parameters)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)
open Purelib.Data.List
open Purelib.Data.Vector (DependentVector)

variable {level : Sparse Rational 2} {source : Canonical → Rational}
  {cell nextCell : ClipCell level source} {depth nextDepth : Nat}

/-- The upper original grid side visits the outgoing port in descending frame time. -/
private theorem frameExitTag (time : Rational) :
    Affine.line (Grid.WholeSides.start Box.unit 2)
      (Grid.WholeSides.finish Box.unit 2 - Grid.WholeSides.start Box.unit 2) time = ⟨1 - time, 1⟩ := by
  have endpoints := Grid.WholeSides.unit_parameters
  rw [endpoints.2.2.2.2.1, endpoints.2.2.2.2.2.1]
  apply Gaussian.Basic.ext
  · change 1 + (time * (0 - 1) - 0 * (1 - 1)) = 1 - time
    ring1
  · change 1 + (time * (1 - 1) + 0 * (0 - 1)) = (1 : Rational)
    ring1

/-- The lower original grid side visits the entering port in ascending frame time. -/
private theorem frameEntryTag (time : Rational) :
    Affine.line (Grid.WholeSides.start Box.unit 0)
      (Grid.WholeSides.finish Box.unit 0 - Grid.WholeSides.start Box.unit 0) time = ⟨time, 0⟩ := by
  have endpoints := Grid.WholeSides.unit_parameters
  rw [endpoints.1, endpoints.2.1]
  apply Gaussian.Basic.ext
  · change 0 + (time * (1 - 0) - 0 * (0 - 0)) = time
    ring1
  · change 0 + (time * (0 - 0) + 0 * (1 - 0)) = (0 : Rational)
    ring1

/-- The complete lifted turns of the two actual connector scans cancel on a matched original port.

The earlier cell exits along the same cleared coordinate pair with
reflected frame time. Both scans and their independent phase and cut
data are preserved by the whole-path reflection theorem.
-/
public theorem contactFrameGrid_seam_turn (first : ContactPiece cell depth) (last : ContactPiece nextCell nextDepth)
    (same : (first.port true).tag = (last.port false).tag) (height : Sparse Rational 2) (grid : Quadrature)
    (before : ContactFrameGrid first height grid) (after : ContactFrameGrid last height grid)
    (outgoing : Grid.FilledBoundary before.prepared.val contactFrameGridProper before.prepared.property)
    (incoming : Grid.FilledBoundary after.prepared.val contactFrameGridProper after.prepared.property) :
    (outgoing.whole.comparisons.get 2).traversal.turn = (incoming.whole.comparisons.get 0).traversal.turn.inverse := by
  let exit := outgoing.whole.comparisons.get 2
  let entry := incoming.whole.comparisons.get 0
  apply entry.turn_eq_inverse_of_reflected_scale exit 1 (fun _ => 1)
  · rw [exit.start_eq, (outgoing.whole.unit 2).1, entry.stop_eq, (incoming.whole.unit 0).2]
    decide +kernel
  · rw [exit.stop_eq, (outgoing.whole.unit 2).2, entry.start_eq, (incoming.whole.unit 0).1]
    decide +kernel
  · intro _ _
    decide +kernel
  · intro time _
    rw [Pair.scale_one]
    have firstRead := outgoing.whole.value 2 time
    have lastRead := incoming.whole.value 0 (1 - time)
    dsimp only at firstRead lastRead
    rw [frameExitTag] at firstRead
    rw [frameEntryTag] at lastRead
    have sameImage := contactFrameGrid_ports_eq first last true false same height grid (1 - time)
    dsimp only at sameImage
    exact firstRead.trans ((congrArg (fun point : Point Rational => (⟨point.x, point.y⟩ : Pair Rational 1))
      (show Grid.image before.tables.val.2.1 before.tables.val.2.2 ⟨1 - time, 1⟩ =
        Grid.image after.tables.val.2.1 after.tables.val.2.2 ⟨1 - time, 0⟩ by
          rw [before.tables.property, after.tables.property]
          exact sameImage)).trans lastRead.symm)

/-- Read both actual endpoints of the original raw tangent edge. -/
private theorem contactTangentUnit (piece : ContactPiece cell depth) :
    (contactTangentEdge piece).start = 0 ∧ (contactTangentEdge piece).stop = 1 :=
  coordinate_parameters _ _

/-- An interval with endpoints zero and one is the original unit clock. -/
private theorem frameUnitBounds (clock : Bounds) (low : clock.lower = 0) (high : clock.upper = 1) :
    clock = ⟨0, 1, by decide +kernel⟩ := by
  rcases clock with ⟨left, right, valid⟩
  change left = 0 at low
  change right = 1 at high
  cases low
  cases high
  rfl

/-- Read an original cover unchanged after replacing only its proof-bearing interval index. -/
private theorem frameCoverCast_crossings {clock next : Bounds} {piece : ContactPiece cell depth}
    (cover : Cover (contactTangentEdge piece) clock) (same : clock = next) :
    (show Cover (contactTangentEdge piece) next from same ▸ cover).crossings = cover.crossings := by
  cases same
  rfl

/-- Adopt the original raw half-plane cover and its same signed crossing reading.

The actual native port chord, original strict derivative sign and
original ordered cover supply the signed lifted traversal.
-/
public def contactTangentComparison (piece : ContactPiece cell depth) :
    {scan : Comparison (contactTangentEdge piece) (1 : Rational) //
      scan.traversal.crossings = (contactTangentCover piece).crossings} := by
  let edge := contactTangentEdge piece
  have unit := contactTangentUnit piece
  have proper : edge.start < edge.stop := by
    change (contactTangentEdge piece).start < (contactTangentEdge piece).stop
    rw [unit.1, unit.2]
    decide +kernel
  let clock : Bounds := ⟨edge.start, edge.stop, proper.le⟩
  have same := frameUnitBounds clock unit.1 unit.2
  let original := contactTangentCover piece
  let cover : Cover edge clock := same.symm ▸ original
  let floors := cover.leaves.map (fun leaf => leaf.2.pivotCertificate.squaredFloor)
  let clearance : Purelib.Polynomial.Clearance.Pair.Basic.Certificate edge.realPart edge.imagPart clock :=
    ⟨Minimum.positiveMinimum floors, cover.leaves_floor_positive floors rfl, by
      intro time inside
      have paid := cover.norm_one_lower floors rfl inside
      exact paid.trans_eq (by dsimp only [value, Pair.norm]; ring1)⟩
  let positive : (0 : Rational) < 1 := by decide +kernel
  let scan := Comparison.ofCoordinateCover positive proper cover clearance
  exact ⟨scan, (Comparison.ofCoordinateCover_crossings positive proper cover clearance).trans
    (frameCoverCast_crossings original same.symm)⟩

/-- The forward raw original grid side follows its unreflected physical chord clock. -/
private theorem frameRawTag (time : Rational) :
    Affine.line (Grid.WholeSides.start Box.unit 3)
      (Grid.WholeSides.finish Box.unit 3 - Grid.WholeSides.start Box.unit 3) time = ⟨0, time⟩ := by
  have endpoints := Grid.WholeSides.unit_parameters
  rw [endpoints.2.2.2.2.2.2.1, endpoints.2.2.2.2.2.2.2]
  apply Gaussian.Basic.ext
  · change 0 + (time * (0 - 0) - 0 * (1 - 0)) = (0 : Rational)
    ring1
  · change 0 + (time * (1 - 0) + 0 * (0 - 0)) = time
    ring1

/-- The right grid side follows the original physical chord clock in the calibrated frame. -/
private theorem frameCalibratedTag (time : Rational) :
    Affine.line (Grid.WholeSides.start Box.unit 1)
      (Grid.WholeSides.finish Box.unit 1 - Grid.WholeSides.start Box.unit 1) time = ⟨1, time⟩ := by
  have endpoints := Grid.WholeSides.unit_parameters
  rw [endpoints.2.2.1, endpoints.2.2.2.1]
  apply Gaussian.Basic.ext
  · change 1 + (time * (1 - 1) - 0 * (1 - 0)) = (1 : Rational)
    ring1
  · change 0 + (time * (1 - 0) + 0 * (1 - 1)) = time
    ring1

/-- Read the actual framed-side scan against the original chord at its same directed clock.

The positive factor is the same original denominator square used in the
two retained coefficient tables and all matched frame connectors.
-/
public theorem contactFrameGrid_framed_value (piece : ContactPiece cell depth) (height : Sparse Rational 2)
    (grid : Quadrature) (prepared : ContactFrameGrid piece height grid)
    (filled : Grid.FilledBoundary prepared.prepared.val contactFrameGridProper prepared.prepared.property)
    (time : Rational) :
    let tables := contactFrameGridCoefficients piece height grid
    let factor := tables.1.eval (⟨1, time⟩ : Point Rational).environment
    let direction := contactTangentFrameInterpolation piece height grid time 1
    0 < factor ∧ value (filled.whole.edges 1) (1 : Rational) time =
      Pair.scale factor (⟨direction.x, direction.y⟩ : Pair Rational 1) := by
  have actual := contactFrameGrid_value piece height grid prepared filled 1 time
  dsimp only at actual
  rw [frameCalibratedTag] at actual
  exact actual

/-- The cleared forward raw scan preserves the original tangent-cover full turn and signed cuts. -/
private theorem frameGrid_rawRead (piece : ContactPiece cell depth) (height : Sparse Rational 2) (grid : Quadrature)
    (prepared : ContactFrameGrid piece height grid)
    (filled : Grid.FilledBoundary prepared.prepared.val contactFrameGridProper prepared.prepared.property) :
    let actual := filled.whole.comparisons.get 3
    let original := (contactTangentComparison piece).val
    actual.traversal.turn = original.traversal.turn := by
  let actual := filled.whole.comparisons.get 3
  let original := (contactTangentComparison piece).val
  let factor (time : Rational) := (contactFrameGridCoefficients piece height grid).1.eval
    (⟨0, time⟩ : Point Rational).environment
  have actualClock : actual.interval = ⟨0, 1, by decide +kernel⟩ :=
    frameUnitBounds _ (actual.start_eq.trans (filled.whole.unit 3).1)
      (actual.stop_eq.trans (filled.whole.unit 3).2)
  have originalClock : original.interval = ⟨0, 1, by decide +kernel⟩ :=
    frameUnitBounds _ (original.start_eq.trans (contactTangentUnit piece).1)
      (original.stop_eq.trans (contactTangentUnit piece).2)
  have read (time : Rational) : 0 < factor time ∧
      value (filled.whole.edges 3) (1 : Rational) time =
        Pair.scale (factor time) (value (contactTangentEdge piece) (1 : Rational) time) := by
    have result := contactFrameGrid_value piece height grid prepared filled 3 time
    dsimp only at result
    rw [frameRawTag] at result
    dsimp only at result
    rw [contactTangentFrameInterpolation_zero] at result
    dsimp only at result
    refine ⟨result.1, ?_⟩
    exact result.2
  exact original.turn_eq_of_positive_scale actual (originalClock.trans actualClock.symm) factor
    (fun time _ => (read time).1) (fun time _ => (read time).2)

/-- The initial and terminal frame connectors telescope along the same exact finite path.

The final endpoint is read by the supplied continuation occurrence.
Its entering connector is the inverse of the last outgoing connector.
-/
private theorem frameConnectors_open {Item Vertex : Type} {start finish : Item → Vertex}
    (positive : (0 : Rational) < 1) (entering exiting : Item → Lifted (1 : Rational))
    (joined : ∀ left right, finish left = start right → exiting left = (entering right).inverse)
    {head continuation : Item} {tail : List Item} {origin : Vertex}
    (path : PathEndpoints start finish (head :: tail) origin (start continuation)) :
    Lifted.compose (Lifted.sum positive entering (head :: tail)) (Lifted.sum positive exiting (head :: tail)) =
      Lifted.compose (entering head) (entering continuation).inverse := by
  induction tail generalizing head origin with
  | nil =>
    rw [Lifted.sum_singleton, Lifted.sum_singleton, joined head continuation path.cons_tail.nil_eq]
  | cons next remaining retained =>
    have seam := joined head next path.cons_tail.cons_start
    have rest := retained path.cons_tail
    let entryTail := Lifted.sum positive entering (next :: remaining)
    let exitTail := Lifted.sum positive exiting (next :: remaining)
    change Lifted.compose (Lifted.compose (entering head) entryTail)
      (Lifted.compose (exiting head) exitTail) = _
    calc
      _ = Lifted.compose (entering head) (Lifted.compose (exiting head) (Lifted.compose entryTail exitTail)) := by
        rw [Lifted.compose_interchange, Lifted.compose_assoc]
      _ = _ := by
        rw [show Lifted.compose entryTail exitTail = _ from rest, seam,
          ← Lifted.compose_assoc (entering next).inverse (entering next), Lifted.inverse_compose,
          Lifted.zero_compose]

/-- A closed path cancels all original frame connectors, including the closing occurrence pair. -/
public theorem frameConnectors_close {Item Vertex : Type} {start finish : Item → Vertex}
    (positive : (0 : Rational) < 1) (entering exiting : Item → Lifted (1 : Rational))
    (joined : ∀ left right, finish left = start right → exiting left = (entering right).inverse)
    {items : List Item} {origin : Vertex}
    (path : PathEndpoints start finish items origin origin) :
    Lifted.compose (Lifted.sum positive entering items) (Lifted.sum positive exiting items) =
      Lifted.zero positive := by
  cases items with
  | nil =>
    rw [Lifted.sum_nil, Lifted.sum_nil, Lifted.zero_compose]
  | cons first remaining =>
    have opened := path.castFinish path.cons_start
    exact (frameConnectors_open positive entering exiting joined (continuation := first) opened).trans
      (Lifted.compose_inverse _)

/-- Transport an exact endpoint path through one function of the actual endpoint values. -/
public theorem framePath_mapVertices {Item Vertex Target : Type} {start finish : Item → Vertex}
    (read : Vertex → Target) {first last : Item → Target} {items : List Item} {origin endpoint : Vertex}
    (path : PathEndpoints start finish items origin endpoint)
    (initial : ∀ item, first item = read (start item)) (terminal : ∀ item, last item = read (finish item)) :
    PathEndpoints first last items (read origin) (read endpoint) := by
  induction path with
  | nil vertex => exact .nil _
  | @cons item tail finish rest retained =>
    exact (PathEndpoints.cons (retained.castStart (terminal item).symm)).castStart (initial item)

/-- Interpret a nonzero raw endpoint pair by its exact canonical direction. -/
@[expose] public def frameRawDirection (point : Pair Rational 1) : Direction (1 : Rational) :=
  if zero : point = 0 then Direction.ofPair 1 (by decide +kernel)
  else Direction.ofPair point zero

/-- The original retained sample reads precisely its raw endpoint direction. -/
public theorem frameRawDirection_sample {edge : PolynomialEdge} {time : Rational}
    (sample : Sample edge 1 time) : frameRawDirection (value edge 1 time) = sample.direction := by
  unfold frameRawDirection
  rw [dite_eq_right sample.nonzero]
  exact sample.direction_eq

namespace ContactFrameGridAttempt

/-- Project the same original ready contact grid, preserving the unresolved attempt in its parent. -/
public def prepared? {piece : ContactPiece cell depth} {height : Sparse Rational 2}
    {grid : Quadrature} {budget : Nat} :
    ContactFrameGridAttempt piece height grid budget → Option (ContactFrameGrid piece height grid)
  | .prepared actual => some actual
  | .unresolved .. => none

end ContactFrameGridAttempt

namespace ContactLoop.Cycle

variable {root : Box} {mesh : Mesh root} {height : Sparse Rational 2} {normal : Fin 3} {ambient : Sparse Rational 3}
variable {original : Observation mesh source} {boundaryDepth : Nat}
variable {clip : ClipObservation original (ambientTrimPolynomial height normal ambient)}
variable {bank : PieceBank clip boundaryDepth} {seed : Fin bank.rows.length} {table : List bank.Endpoints}
variable {seen : bank.Discovery seed table} (cycle : Cycle seen) (grid : Quadrature)

/-- Every original ordered occurrence keeps its own bounded contact-frame preparation attempt. -/
public abbrev FrameAttempts (maxUniformDepth : Nat) :=
  DependentVector (fun index : Fin cycle.word.length =>
    ContactFrameGridAttempt (cycle.word.get index).2 height grid maxUniformDepth)

/-- A filled frame for each original contact occurrence, with its same canonical preparation and whole-side bank. -/
public abbrev FrameFillings :=
  DependentVector (fun index : Fin cycle.word.length =>
    (actual : ContactFrameGrid (cycle.word.get index).2 height grid) ×
      Grid.FilledBoundary actual.prepared.val contactFrameGridProper actual.prepared.property)

/-- Read the signed lifted turn of all the original calibrated side scans in cycle order. -/
public def framedTurn (frames : cycle.FrameFillings grid) : Lifted (1 : Rational) :=
  Lifted.sum (by decide +kernel) (fun index => ((frames.get index).2.whole.comparisons.get 1).traversal.turn)
    (List.ofFn fun index : Fin cycle.word.length => index)

/-- The complete signed sum of the exact native tangent chord scans in the original contact order. -/
@[expose] public def tangentTurn : Lifted (1 : Rational) :=
  Lifted.sum (by decide +kernel) (fun index : Fin cycle.word.length =>
    (contactTangentComparison (cycle.word.get index).2).val.traversal.turn)
    (List.ofFn fun index : Fin cycle.word.length => index)

/-- The original raw tangent chord scans have the signed complete turns of the same physical cycle. -/
public theorem tangentTurn_eq_winding :
    cycle.tangentTurn = Lifted.integerTurns (by decide +kernel) cycle.tangentWinding := by
  let positive : (0 : Rational) < 1 := by decide +kernel
  let Item := Fin cycle.word.length
  let items := List.ofFn (fun index : Item => index)
  let arc (index : Item) := cycle.word.get index
  let edges (index : Item) := contactTangentEdge (arc index).2
  let comparisons (index : Item) : Comparison (edges index) 1 := (contactTangentComparison (arc index).2).val
  obtain ⟨ray, rays⟩ := cycle.tangentPath (1 : Rational)
  have directionPath : PathEndpoints
      (fun index : Item => (comparisons index).traversal.initial.direction)
      (fun index : Item => (comparisons index).traversal.terminal.direction)
      items (frameRawDirection ray) (frameRawDirection ray) := by
    apply framePath_mapVertices frameRawDirection rays.indexed
    · intro index
      let scan := comparisons index
      have parameter := scan.start_eq.trans (contactTangentUnit (arc index).2).1
      exact (frameRawDirection_sample scan.traversal.initial).symm.trans
        (congrArg frameRawDirection (congrArg (value (edges index) 1) parameter))
    · intro index
      let scan := comparisons index
      have parameter := scan.stop_eq.trans (contactTangentUnit (arc index).2).2
      exact (frameRawDirection_sample scan.traversal.terminal).symm.trans
        (congrArg frameRawDirection (congrArg (value (edges index) 1) parameter))
  have total := Comparison.sum_initial_compose_turn comparisons positive items directionPath
  have rawCycles := Lifted.compose_left_cancel _ _ _ total
  have counts : items.map (fun index => (comparisons index).traversal.crossings) =
      cycle.word.map (fun item => (contactTangentCover item.2).crossings) := by
    rw [OfFn.Basic.map_ofFn]
    refine (OfFn.Basic.ofFn_congr fun index => (contactTangentComparison (arc index).2).property).trans ?_
    exact (OfFn.Basic.map_ofFn (function := arc)).symm.trans
      (congrArg (List.map fun item => (contactTangentCover item.2).crossings) (OfFn.Basic.ofFn_getElem cycle.word))
  have winding : ((items.map (fun index => (comparisons index).traversal.crossings)).foldl Int.add 0) =
      cycle.tangentWinding := by
    rw [counts]
    rfl
  exact rawCycles.trans (congrArg (Lifted.integerTurns positive) winding)

/-- The original calibrated winding equals the actual raw tangent count on the same closed cycle.

Every contact uses the same four original whole-side scans of the retained
filled grid. Actual closed incidence cancels the two frame connectors at
each matched port. Positive scale identifies the forward raw side with
the original tangent half-plane cover and preserves its full lifted turn.
-/
public theorem framedTurn_eq_tangentWinding (frames : cycle.FrameFillings grid) :
    cycle.framedTurn grid frames = Lifted.integerTurns (by decide +kernel) cycle.tangentWinding := by
  let positive : (0 : Rational) < 1 := by decide +kernel
  let Item := Fin cycle.word.length
  let items := List.ofFn (fun index : Item => index)
  let arc (index : Item) := cycle.word.get index
  let entry (index : Item) := ((frames.get index).2.whole.comparisons.get 0).traversal.turn
  let framed (index : Item) := ((frames.get index).2.whole.comparisons.get 1).traversal.turn
  let exit (index : Item) := ((frames.get index).2.whole.comparisons.get 2).traversal.turn
  let raw (index : Item) := ((frames.get index).2.whole.comparisons.get 3).traversal.turn
  let edges (index : Item) := contactTangentEdge (arc index).2
  let comparisons (index : Item) : Comparison (edges index) 1 := (contactTangentComparison (arc index).2).val
  obtain ⟨anchor, keyPath⟩ := seen.closedWord_path cycle.closed
  obtain ⟨tag, tagPath⟩ := ContactWord.tagCycle keyPath
  have closed := tagPath.indexed
  have seam (left right : Item) (same : ContactWord.tag true (arc left) = ContactWord.tag false (arc right)) :
      exit left = (entry right).inverse :=
    contactFrameGrid_seam_turn (arc left).2 (arc right).2 same height grid (frames.get left).1 (frames.get right).1
      (frames.get left).2 (frames.get right).2
  have cancelled := frameConnectors_close positive entry exit seam closed
  have localTurn (index : Item) (_ : index ∈ items) :
      Lifted.compose (entry index) (Lifted.compose (framed index) (exit index)) = raw index :=
    contactFrameGrid_connector_turn (arc index).2 height grid (frames.get index).1 (frames.get index).2
  have outer := Lifted.sum_congr positive items
    (fun index => Lifted.compose (entry index) (Lifted.compose (framed index) (exit index))) raw localTurn
  rw [Lifted.sum_compose, Lifted.sum_compose] at outer
  have cancel :
      Lifted.compose (Lifted.sum positive entry items)
        (Lifted.compose (Lifted.sum positive framed items) (Lifted.sum positive exit items)) =
        Lifted.sum positive framed items := by
    rw [Lifted.compose_comm (Lifted.sum positive framed items), ← Lifted.compose_assoc, cancelled,
      Lifted.zero_compose]
  have scales := Lifted.sum_congr positive items raw (fun index => (comparisons index).traversal.turn)
    (fun index _ => frameGrid_rawRead (arc index).2 height grid (frames.get index).1 (frames.get index).2)
  have sameTurns := cancel.symm.trans (outer.trans scales)
  exact sameTurns.trans cycle.tangentTurn_eq_winding

set_option genInjectivity false in
/-- A bounded whole-cycle result keeps every original attempt and each same adopted successful filling. -/
public inductive FrameWindingOutcome (maxUniformDepth : Nat)
  | unresolved (attempts : cycle.FrameAttempts grid maxUniformDepth)
      (original : ∀ index, attempts.get index = prepareContactFrameGrid (cycle.word.get index).2 height grid
        maxUniformDepth)
      (index : Fin cycle.word.length) (failed : ¬ (attempts.get index).prepared?.isSome = true)
  | ready (attempts : cycle.FrameAttempts grid maxUniformDepth)
      (original : ∀ index, attempts.get index = prepareContactFrameGrid (cycle.word.get index).2 height grid
        maxUniformDepth)
      (frames : cycle.FrameFillings grid)
      (adopted : ∀ index, (attempts.get index).prepared? = some (frames.get index).1)

/-- Run every original bounded attempt and fill the same accepted banks when the entire cycle is ready. -/
public def readFrameWinding (maxUniformDepth : Nat) : cycle.FrameWindingOutcome grid maxUniformDepth :=
  let attempts : cycle.FrameAttempts grid maxUniformDepth :=
    DependentVector.ofFn fun index => prepareContactFrameGrid (cycle.word.get index).2 height grid maxUniformDepth
  have original := DependentVector.ofFn_get
    (fun index : Fin cycle.word.length => prepareContactFrameGrid (cycle.word.get index).2 height grid maxUniformDepth)
  match Check.check (fun index : Fin cycle.word.length => (attempts.get index).prepared?.isSome = true) with
  | .invalid index failed => .unresolved attempts original index failed
  | .valid complete =>
    let produce (index : Fin cycle.word.length) :=
      let actual := (attempts.get index).prepared?.get (complete index)
      ⟨actual, fillContactFrameGrid (cycle.word.get index).2 height grid actual⟩
    let frames : cycle.FrameFillings grid := DependentVector.ofFn produce
    .ready attempts original frames (by
      intro index
      have readback := DependentVector.ofFn_get produce index
      rw [readback]
      exact (Option.some_get (complete index)).symm)

end ContactLoop.Cycle

end Purelib.Geometry.Surfaces.Implicit.Graph
