module

public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.TrimEndpoint.PolygonWindingFrame
public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.TrimBoundary.QuadratureAngularPathWinding
public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.TrimBoundary.QuadratureCycleAngularTotal
import Purelib.Data.Fin.Cyclic.Predecessor
import Purelib.Data.Fin.Check
import Purelib.Data.List.Chain
import Purelib.Data.List.Flatten
import Purelib.Data.List.GetD
import Purelib.Data.List.OfFn.Basic
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Segment.HalfPlane
import Purelib.Integration.Partition.Interval.Dyadic.Refinement
import Purelib.Topology.Chain.PathBoundary

/-! # Attached calibrated affine scans of an original closed trim orbit -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.ChartArc.ClosedBank

open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Fin (Check)
open Purelib.Data.Fin.Bijection (Orbit)
open Purelib.Data.Fin.Cyclic.Predecessor (cyclicPredecessor_successor)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Rational.Plane.Turn
open Path.Winding (Comparison)
open Purelib.Integration.Partition renaming Interval → ClockCell
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)
open Boundary (ReadingRequest)

variable {equation trim : Sparse Rational 3} {count : Nat} {bank : Fin count → ChartArc equation trim}
variable {attempts : FaceAttempts bank} {closed : ClosedBank attempts} {start : Fin count}
variable {orbit : Orbit closed.permutation start}
variable {requests : ∀ position : Fin orbit.length, ReadingRequest (bank (orbit.node position)).patch trim}
variable {observed : BoundaryObservation orbit requests} {grid : Quadrature}

/-- The original ascending or descending direction of an arc's stored angular clock. -/
@[expose] public def frameClockAscending (arc : ChartArc equation trim) : Bool :=
  Orientation.clockAscending arc.patch (solvingAxis arc.normal arc.readingClock) arc.readingDirection.signed

variable {arc : ChartArc equation trim} {request : ReadingRequest arc.patch trim}
variable {original : ChartArc.Observation arc request}

/-- The strict-half-plane word type of this actual arc's cached angular observation. -/
public abbrev FrameArcWord (sampled : Observation.AngularObservation original grid) :=
  sampled.path.FrameWord arc.entry.planarClock arc.entry.clockAscending (frameClockAscending arc)

set_option genInjectivity false in
/-- A ready local word retains the exact angular observation supplied at this original position. -/
public structure FrameArcReading (outcome : Observation.AngularOutcome original grid) where
  /-- The original cached angular path. -/
  sampled : Observation.AngularObservation original grid
  /-- This is the angular path in the supplied original outcome. -/
  sampled_eq : outcome = .observed sampled
  /-- The original directed frame word in the actual entry half-plane. -/
  word : FrameArcWord sampled
  /-- The local checker returned exactly the retained frame word. -/
  word_eq : sampled.path.checkFrameWord arc.entry.planarClock arc.entry.clockAscending (frameClockAscending arc) =
    .ready word

set_option genInjectivity false in
/-- A local refusal locates the original cached obstruction or the exact offending frame ray. -/
public inductive FrameArcObstruction (outcome : Observation.AngularOutcome original grid) where
  /-- The prior angular observation did not reach an observed path. -/
  | path (failed : ∀ sampled, outcome ≠ .observed sampled)
  /-- A strict original half-plane check failed on the actual cached path. -/
  | clock (sampled : Observation.AngularObservation original grid) (read : outcome = .observed sampled)
      (failure : sampled.path.FrameWordOutcome arc.entry.planarClock arc.entry.clockAscending
        (frameClockAscending arc))
      (checked : sampled.path.checkFrameWord arc.entry.planarClock arc.entry.clockAscending
        (frameClockAscending arc) = failure)
      (unresolved : ∀ word : FrameArcWord sampled, failure ≠ .ready word)

/-- Check a retained original angular outcome without resampling its clocks or frames. -/
private def inspectFrameArc (outcome : Observation.AngularOutcome original grid) :
    Except (FrameArcObstruction outcome) (FrameArcReading outcome) :=
  match outcome with
  | .originalUnresolved _ => .error (.path fun _ same => nomatch same)
  | .finalUnresolved _ _ => .error (.path fun _ same => nomatch same)
  | .observed sampled =>
    match checked : sampled.path.checkFrameWord arc.entry.planarClock arc.entry.clockAscending
        (frameClockAscending arc) with
    | .ready word => .ok ⟨sampled, rfl, word, checked⟩
    | .sourceUnresolved failed =>
      .error (.clock sampled rfl (.sourceUnresolved failed) checked fun _ same => nomatch same)
    | .targetUnresolved failed =>
      .error (.clock sampled rfl (.targetUnresolved failed) checked fun _ same => nomatch same)
    | .insideUnresolved tag member failed =>
      .error (.clock sampled rfl (.insideUnresolved tag member failed) checked fun _ same => nomatch same)

/-- The attempted local strict-half-plane checks at the actual original orbit positions. -/
public abbrev FrameArcAttempts (angles : AngularAttempts observed grid) :=
  DependentVector fun position : Fin orbit.length =>
    Except (FrameArcObstruction (angles.get position).val) (FrameArcReading (angles.get position).val)

set_option genInjectivity false in
/-- A complete original orbit has a ready local frame word at every occurrence. -/
public structure FrameWord (angles : AngularAttempts observed grid) where
  /-- The same original indexed frame attempts used for success or refusal. -/
  attempted : FrameArcAttempts angles
  /-- Each retained attempt contains its original successful reading. -/
  complete : ∀ position, (attempted.get position).toOption.isSome = true

set_option genInjectivity false in
/-- The frame scan check either retains every word or records one exact obstructed original arc. -/
public inductive FrameWordOutcome (angles : AngularAttempts observed grid) where
  /-- The actual original arc and its typed failure belong to the retained attempt table. -/
  | unresolved (attempted : FrameArcAttempts angles) (position : Fin orbit.length)
      (failure : FrameArcObstruction (angles.get position).val)
      (read : attempted.get position = .error failure)
  /-- All original angular attempts provide directed strict-half-plane scans. -/
  | ready (word : FrameWord angles)

/-- Check every exact cached angular observation once in the original orbit order. -/
public def checkFrameWords (angles : AngularAttempts observed grid) : FrameWordOutcome angles :=
  let attempted := DependentVector.ofFn fun position : Fin orbit.length =>
    inspectFrameArc (angles.get position).val
  match Check.check (fun position => (attempted.get position).toOption.isSome = true) with
  | .valid complete => .ready ⟨attempted, complete⟩
  | .invalid position unpaid =>
    match read : attempted.get position with
    | .error failure => .unresolved attempted position failure read
    | .ok _ => (unpaid (congrArg (fun result => result.toOption.isSome) read)).elim

/-- The original place of an attached scan within the directed arc. -/
public inductive FrameScanRole where
  /-- The entry wall ray to the original first central frame ray. -/
  | entry
  /-- An original central angular interval in its directed clock order. -/
  | central
  /-- The original last central frame ray to the exit wall ray. -/
  | exit

/-- One actual affine scan and its position and role in the original trim orbit. -/
public abbrev FrameScan (orbit : Orbit closed.permutation start) :=
  (position : Fin orbit.length) × FrameScanRole ×
    PortSegment (bank (orbit.node position)).entry.planarClock (bank (orbit.node position)).entry.clockAscending

namespace FrameScan

/-- The exact physical frame ray at the original directed beginning of this scan. -/
public def first (row : FrameScan orbit) : Canonical := row.2.2.first.val

/-- The exact physical frame ray at the original directed end of this scan. -/
public def last (row : FrameScan orbit) : Canonical := row.2.2.last.val

/-- The two exact original affine ray pairs, in the directed order of the retained scan. -/
public def ends (row : FrameScan orbit) : Pair Rational 1 × Pair Rational 1 :=
  (⟨row.first.re, row.first.im⟩, ⟨row.last.re, row.last.im⟩)

/-- The directed affine endpoint pairs belong to this original retained scan row. -/
public theorem ends_read (row : FrameScan orbit) :
    row.ends = (⟨row.2.2.first.val.re, row.2.2.first.val.im⟩, ⟨row.2.2.last.val.re, row.2.2.last.val.im⟩) := (rfl)

/-- Recover the cached mathematical scan on the exact original affine endpoint pairs. -/
public def scan (row : FrameScan orbit) :
    Comparison (Comparison.raySegment row.ends.1 row.ends.2) 1 :=
  row.2.2.scan

/-- The exact lifted turn of the retained directed affine scan. -/
public def turn (row : FrameScan orbit) : Lifted (1 : Rational) := row.2.2.turn

/-- The signed lift reads the exact cached comparison without an independent scan. -/
public theorem turn_read (row : FrameScan orbit) : row.turn = row.scan.traversal.turn :=
  row.2.2.turn_read

/-- The original comparison's two traversals sample exactly these two retained rays. -/
private theorem endpoints (row : FrameScan orbit) :
    (row.scan.traversal.initial.direction.value = Direction.normalizedPair row.ends.1) ∧
      (row.scan.traversal.terminal.direction.value = Direction.normalizedPair row.ends.2) := by
  let saved := row.scan
  let sourceRay := row.ends.1
  let targetRay := row.ends.2
  let edge := Comparison.raySegment sourceRay targetRay
  have sourceTime : saved.interval.lower = 0 :=
    saved.start_eq.trans (Comparison.raySegment_unit sourceRay targetRay).1
  have targetTime : saved.interval.upper = 1 :=
    saved.stop_eq.trans (Comparison.raySegment_unit sourceRay targetRay).2
  have sourceRead : Path.value edge 1 saved.interval.lower = sourceRay :=
    (congrArg (Path.value edge 1) sourceTime).trans (Comparison.raySegment_start_value sourceRay targetRay)
  have targetRead : Path.value edge 1 saved.interval.upper = targetRay :=
    (congrArg (Path.value edge 1) targetTime).trans (Comparison.raySegment_finish_value sourceRay targetRay)
  exact ⟨(congrArg Direction.value saved.traversal.initial.direction_eq).symm.trans
      (congrArg Direction.normalizedPair sourceRead),
    (congrArg Direction.value saved.traversal.terminal.direction_eq).symm.trans
      (congrArg Direction.normalizedPair targetRead)⟩

/-- Exact equality of original adjoining raw rays implies equality of the two retained directions. -/
private theorem direction_join (left right : FrameScan orbit) (same : left.last = right.first) :
    left.scan.traversal.terminal.direction = right.scan.traversal.initial.direction := by
  have rays : left.ends.2 = right.ends.1 := congrArg (fun ray : Canonical => (⟨ray.re, ray.im⟩ : Pair Rational 1)) same
  exact Direction.ext (left.endpoints.2.trans
    ((congrArg Direction.normalizedPair rays).trans right.endpoints.1.symm))

/-- Central scans use their original clock direction; the wall connectors use directed starting tags. -/
public def ascending (row : FrameScan orbit) : Bool :=
  match row.2.1 with
  | .central => frameClockAscending (bank (orbit.node row.1))
  | .entry | .exit => true

/-- The phase uses the physical clock for each central row and the directed phase at each wall. -/
public theorem ascending_read (row : FrameScan orbit) :
    row.ascending = (match row.2.1 with
      | .central => frameClockAscending (bank (orbit.node row.1))
      | .entry | .exit => true) := (rfl)

end FrameScan

namespace FrameWord

variable {angles : AngularAttempts observed grid} (word : FrameWord angles)
variable {depth : Nat} {walls : closed.WallReadings orbit depth}
variable {frameGrid : Quadrature} (frames : closed.WallFrameReadings orbit walls frameGrid)
variable (frameForward : ∀ position, closed.FrameForward orbit position
  (frames.get (orbit.previousIndex position)).val (frames.get position).val)

/-- Recover the exact successful word from the retained local attempt. -/
public def readAt (position : Fin orbit.length) : FrameArcReading (angles.get position).val :=
  ((word.attempted.get position).toOption).get (word.complete position)

/-- Appending consecutive original scans between two specified connectors preserves exact ray agreement. -/
private theorem attachedChain {Item : Type} {axis forward}
    (firstRay lastRay : Item → Canonical) (render : PortSegment axis forward → Item)
    (readsFirst : ∀ scan, firstRay (render scan) = scan.first.val)
    (readsLast : ∀ scan, lastRay (render scan) = scan.last.val)
    (source target : PortRay axis forward) (inside : List (PortRay axis forward))
    (entry exit : Item) (starts : lastRay entry = source.val) (ends : firstRay exit = target.val) :
    (entry :: ((portWordSegments source target inside).map render ++ [exit])).IsChain
      (fun left right => lastRay left = firstRay right) := by
  induction inside generalizing entry source with
  | nil =>
      let scan := PortSegment.between source target
      rw [portWordSegments_nil]
      change (entry :: render scan :: [exit]).IsChain _
      exact .cons_cons (starts.trans ((readsFirst scan).trans
        (congrArg Subtype.val (PortSegment.between_first source target))).symm)
        (.cons_cons (((readsLast scan).trans
          (congrArg Subtype.val (PortSegment.between_last source target))).trans ends.symm) (.singleton exit))
  | cons next inside retain =>
      let scan := PortSegment.between source next
      rw [portWordSegments_cons]
      change (entry :: render scan ::
        ((portWordSegments next target inside).map render ++ [exit])).IsChain _
      exact .cons_cons (starts.trans ((readsFirst scan).trans
        (congrArg Subtype.val (PortSegment.between_first source next))).symm)
        (retain next (render scan) ((readsLast scan).trans
          (congrArg Subtype.val (PortSegment.between_last source next))))

/-- The original entry attachment scan with its original orbit position. -/
private def entryScan (position : Fin orbit.length) : FrameScan orbit :=
  ⟨position, .entry, PortSegment.between (closed.frameEntryPort orbit walls frames frameForward position)
    (word.readAt position).word.source⟩

/-- The original exit attachment scan with its original orbit position. -/
private def exitScan (position : Fin orbit.length) : FrameScan orbit :=
  ⟨position, .exit, PortSegment.between (word.readAt position).word.target
    (closed.frameExitPort orbit walls frames frameForward position)⟩

/-- The original attached local scans, tagged with their central or wall role. -/
public def rowsAt (position : Fin orbit.length) : List (FrameScan orbit) :=
  let read := word.readAt position
  word.entryScan frames frameForward position ::
    (read.word.scans.map (fun scan => ⟨position, .central, scan⟩) ++ [word.exitScan frames frameForward position])

/-- Read every central occurrence and only the two supplied wall attachments in this original arc. -/
public theorem rowsAt_read (position : Fin orbit.length) :
    let read := word.readAt position
    let entry := closed.frameEntryPort orbit walls frames frameForward position
    let exit := closed.frameExitPort orbit walls frames frameForward position
    word.rowsAt frames frameForward position =
      ⟨position, .entry, PortSegment.between entry read.word.source⟩ ::
        (read.word.scans.map (fun scan => ⟨position, .central, scan⟩) ++
          [⟨position, .exit, PortSegment.between read.word.target exit⟩]) := (rfl)

/-- The exact local attached scan list with its original homogeneous half-plane type. -/
public def attachedAt (position : Fin orbit.length) :
    List (PortSegment (bank (orbit.node position)).entry.planarClock
      (bank (orbit.node position)).entry.clockAscending) :=
  (word.readAt position).word.attachedScans
    (closed.frameEntryPort orbit walls frames frameForward position)
    (closed.frameExitPort orbit walls frames frameForward position)

/-- The single oriented scan word in the exact original cycle order. -/
public def rows : List (FrameScan orbit) :=
  (List.ofFn id : List (Fin orbit.length)).flatMap (word.rowsAt frames frameForward)

/-- Every role-tagged original scan is read exactly in the finite orbit order. -/
public theorem rows_read :
    word.rows frames frameForward =
      (List.ofFn id : List (Fin orbit.length)).flatMap (word.rowsAt frames frameForward) := (rfl)

/-- The first scan of this arc starts at the exact incoming shared wall ray. -/
private theorem rowsAt_head (position : Fin orbit.length) :
    (word.rowsAt frames frameForward position).head? = some (word.entryScan frames frameForward position) := (rfl)

/-- The last scan of this arc finishes at the exact outgoing shared wall ray. -/
private theorem rowsAt_last (position : Fin orbit.length) (fallback : FrameScan orbit) :
    (word.rowsAt frames frameForward position).getLastD fallback = word.exitScan frames frameForward position := by
  unfold rowsAt
  rw [List.getLastD_cons, getLastD_append_cons]
  rfl

/-- The exact outgoing wall endpoint is the following arc's exact incoming wall endpoint. -/
private theorem seam (position : Fin orbit.length) :
    (word.exitScan frames frameForward position).last =
      (word.entryScan frames frameForward (orbit.nextIndex position)).first := by
  unfold exitScan entryScan FrameScan.first FrameScan.last
  rw [PortSegment.between_first, PortSegment.between_last,
    closed.frameEntryPort_read, closed.frameExitPort_read]
  have same : orbit.previousIndex (orbit.nextIndex position) = position :=
    cyclicPredecessor_successor orbit.positive position
  exact congrArg (fun index => (frames.get index).val) same.symm

/-- Each retained arc's two wall connectors and all central scans share their exact adjacent rays. -/
public theorem rowsAt_chain (position : Fin orbit.length) :
    (word.rowsAt frames frameForward position).IsChain
      (fun (first last : FrameScan orbit) => first.last = last.first) := by
  let read := word.readAt position
  have nonempty : ClockCell.dyadic (bank (orbit.node position)).readingSpan (requests position).clockDepth ≠ [] := by
    intro empty
    have size := ClockCell.dyadic_count (bank (orbit.node position)).readingSpan (requests position).clockDepth
    rw [empty] at size
    exact Nat.ne_of_gt (Nat.two_pow_pos (requests position).clockDepth) size.symm
  have scans := read.word.scans_nonempty nonempty
  change (word.entryScan frames frameForward position ::
    (read.word.scans.map (fun scan => ⟨position, .central, scan⟩) ++
      [word.exitScan frames frameForward position])).IsChain _
  rw [scans]
  apply attachedChain FrameScan.first FrameScan.last (fun scan => ⟨position, .central, scan⟩)
    (fun _ => rfl) (fun _ => rfl)
  · exact congrArg Subtype.val (PortSegment.between_last _ _)
  · exact congrArg Subtype.val (PortSegment.between_first _ _)

/-- The complete original scan word has equal physical endpoint rays at every successive occurrence. -/
public theorem rows_chain :
    (word.rows frames frameForward).IsChain (fun (first last : FrameScan orbit) => first.last = last.first) := by
  unfold rows
  apply Chain.flatMap (sourceRelation := fun first last : Fin orbit.length => orbit.nextIndex first = last)
    (word.rowsAt frames frameForward) (word.entryScan frames frameForward) (word.exitScan frames frameForward)
    (word.rowsAt_head frames frameForward) (word.rowsAt_last frames frameForward)
    (word.rowsAt_chain frames frameForward)
  · intro first last follows
    rw [← follows]
    exact word.seam frames frameForward first
  · apply Chain.of_steps
    intro index bound
    have size := OfFn.Basic.length_ofFn (function := (id : Fin orbit.length → Fin orbit.length))
    have firstBound : index.val < orbit.length := Nat.lt_of_lt_of_eq index.isLt size
    have nextBound : index.val + 1 < orbit.length := Nat.lt_of_lt_of_eq bound size
    let first : Fin orbit.length := ⟨index.val, firstBound⟩
    let next : Fin orbit.length := ⟨index.val + 1, nextBound⟩
    have firstRead := OfFn.Basic.getElem_ofFn id first index.isLt
    have nextRead := OfFn.Basic.getElem_ofFn id next bound
    rw [firstRead, nextRead]
    change orbit.nextIndex first = next
    unfold Orbit.nextIndex
    rw [dite_eq_left nextBound]

/-- A nonempty ordered finite index word reads its first original fiber's first entry. -/
private theorem flatMap_ofFn_head {Item : Type} {size : Nat} (positive : 0 < size)
    (fibers : Fin size → List Item) (heads : Fin size → Item)
    (reads : ∀ position, (fibers position).head? = some (heads position)) :
    ((List.ofFn id : List (Fin size)).flatMap fibers).head? = some (heads ⟨0, positive⟩) := by
  cases size with
  | zero => exact (Nat.not_lt_zero _ positive).elim
  | succ size =>
    rw [OfFn.Basic.ofFn_succ]
    change (fibers 0 ++ (List.ofFn Fin.succ).flatMap fibers).head? = some (heads 0)
    have read := reads 0
    cases readFiber : fibers 0 with
    | nil => rw [readFiber] at read; cases read
    | cons head rest => rw [readFiber] at read; exact read

/-- The final bounded original index reads its own nonempty fiber's exact final entry. -/
private theorem flatMap_ofFn_last {Item : Type} {size : Nat} (fibers : Fin size → List Item)
    (heads lasts : Fin size → Item) (readsHead : ∀ position, (fibers position).head? = some (heads position))
    (readsLast : ∀ position fallback, (fibers position).getLastD fallback = lasts position)
    (terminal : Fin size) (final : terminal.val + 1 = size) (fallback : Item) :
    ((List.ofFn id : List (Fin size)).flatMap fibers).getLastD fallback = lasts terminal := by
  cases size with
  | zero => exact Fin.elim0 terminal
  | succ size =>
    have right : terminal = Fin.last size := Fin.ext (Nat.succ.inj final)
    cases right
    rw [OfFn.Basic.ofFn_succ_last, Flatten.flatMap_append]
    let front := (List.ofFn fun index : Fin size => index.castSucc).flatMap fibers
    change (front ++ (fibers (Fin.last size) ++ [])).getLastD fallback = lasts (Fin.last size)
    rw [List.append_nil]
    have head := readsHead (Fin.last size)
    have last := readsLast (Fin.last size) fallback
    cases readFiber : fibers (Fin.last size) with
    | nil => rw [readFiber] at head; cases head
    | cons first rest =>
      rw [getLastD_append_cons]
      rw [readFiber, List.getLastD_cons] at last
      exact last

/-- The closing scan endpoint is the exact initial shared wall ray of the original orbit. -/
public theorem rows_closes (fallback : FrameScan orbit) :
    ((word.rows frames frameForward).getLastD fallback).last =
      ((word.rows frames frameForward).headD fallback).first := by
  let terminal : Fin orbit.length := ⟨orbit.length - 1,
    Nat.sub_lt orbit.positive (Nat.zero_lt_succ 0)⟩
  have final : terminal.val + 1 = orbit.length := Nat.sub_add_cancel orbit.positive
  let initial : Fin orbit.length := ⟨0, orbit.positive⟩
  have wrap : orbit.nextIndex terminal = initial := by
    unfold Orbit.nextIndex
    rw [dite_eq_right (fun before => Nat.lt_irrefl _ (final ▸ before))]
  have first := flatMap_ofFn_head orbit.positive (word.rowsAt frames frameForward)
    (word.entryScan frames frameForward) (word.rowsAt_head frames frameForward)
  have last := flatMap_ofFn_last (word.rowsAt frames frameForward) (word.entryScan frames frameForward)
    (word.exitScan frames frameForward) (word.rowsAt_head frames frameForward) (word.rowsAt_last frames frameForward)
    terminal final fallback
  change (word.rows frames frameForward).head? = some (word.entryScan frames frameForward initial) at first
  change (word.rows frames frameForward).getLastD fallback = word.exitScan frames frameForward terminal at last
  have initial_eq : (word.rows frames frameForward).headD fallback = word.entryScan frames frameForward initial := by
    rw [List.headD_eq_head?, first]
    rfl
  rw [initial_eq, last, ← wrap]
  exact word.seam frames frameForward terminal

/-- The exact adjacent physical rays give the original scans' direction path. -/
private theorem scanDirectionPath (head : FrameScan orbit) (tail : List (FrameScan orbit))
    (continuous : (head :: tail).IsChain (fun first last => first.last = last.first)) :
    PathEndpoints (fun row => row.scan.traversal.initial.direction)
      (fun row => row.scan.traversal.terminal.direction) (head :: tail) head.scan.traversal.initial.direction
      (tail.getLastD head).scan.traversal.terminal.direction := by
  induction tail generalizing head with
  | nil => exact .cons (.nil _)
  | cons next tail retain =>
    cases continuous with
    | cons_cons same continuous =>
      rw [List.getLastD_cons]
      exact .cons ((retain next continuous).castStart (head.direction_join next same).symm)

/-- The exact retained scan comparisons form a closed direction path on the original orbit. -/
public theorem rows_direction_path :
    ∃ anchor, PathEndpoints (fun row : FrameScan orbit => row.scan.traversal.initial.direction)
      (fun row : FrameScan orbit => row.scan.traversal.terminal.direction) (word.rows frames frameForward)
      anchor anchor := by
  have chain := word.rows_chain frames frameForward
  cases retained : word.rows frames frameForward with
  | nil => exact ⟨Direction.one, .nil _⟩
  | cons head tail =>
    rw [retained] at chain
    have closedRays := word.rows_closes frames frameForward head
    rw [retained, List.getLastD_cons] at closedRays
    exact ⟨head.scan.traversal.initial.direction,
      (scanDirectionPath head tail chain).castFinish ((tail.getLastD head).direction_join head closedRays)⟩

/-- The attached scan word reads the exact original calibrated frame lift. -/
public theorem rows_turn :
    Lifted.sum (by decide +kernel) FrameScan.turn (word.rows frames frameForward) =
      closed.frameTurn orbit walls frames frameForward := by
  have positive : (0 : Rational) < 1 := by decide +kernel
  let positions := List.ofFn (id : Fin orbit.length → Fin orbit.length)
  let attached := word.rowsAt frames frameForward
  let arcTurn := closed.frameArcTurn orbit walls frames frameForward
  rw [closed.frameTurn_read orbit walls frames frameForward]
  change Lifted.sum positive FrameScan.turn (positions.flatMap attached) = Lifted.sum positive arcTurn positions
  refine (Lifted.sum_flatMap positive FrameScan.turn attached positions).trans
    (Lifted.sum_congr positive positions _ arcTurn ?_)
  intro position _
  let read := word.readAt position
  let entry := closed.frameEntryPort orbit walls frames frameForward position
  let exit := closed.frameExitPort orbit walls frames frameForward position
  let scans := read.word.scans
  let middle := fun scan : PortSegment _ _ => (⟨position, .central, scan⟩ : FrameScan orbit)
  have central : Lifted.sum positive FrameScan.turn (scans.map middle) =
      Lifted.sum positive PortSegment.turn scans :=
    Lifted.sum_map positive FrameScan.turn middle scans
  have same := read.word.attachedScans_turn entry exit
  rw [read.word.attachedScans_read, Lifted.sum_append, Lifted.sum_append,
    Lifted.sum_singleton, Lifted.sum_singleton] at same
  change Lifted.compose (PortSegment.between entry read.word.source).turn
    (Lifted.sum positive FrameScan.turn (scans.map middle ++ [word.exitScan frames frameForward position])) = _
  rw [Lifted.sum_append, central, Lifted.sum_singleton]
  exact same.trans (closed.frameArcTurn_between orbit walls frames frameForward position)

/-- The original scan turns compose to the actual calibrated orbit's integer winding. -/
public theorem rows_integer_turn :
    Lifted.sum (by decide +kernel) (fun row : FrameScan orbit => row.scan.traversal.turn)
      (word.rows frames frameForward) =
      Lifted.integerTurns (by decide +kernel) (closed.frameTurn orbit walls frames frameForward).winding := by
  have positive : (0 : Rational) < 1 := by decide +kernel
  let rows := word.rows frames frameForward
  have same := Lifted.sum_congr positive rows FrameScan.turn
    (fun row => row.scan.traversal.turn) (fun row _ => row.turn_read)
  have framed := same.symm.trans (word.rows_turn frames frameForward)
  obtain ⟨anchor, path⟩ := word.rows_direction_path frames frameForward
  have compose := Comparison.sum_initial_compose_turn (fun row : FrameScan orbit => row.scan) positive rows path
  have counted := Lifted.compose_left_cancel (Lifted.positiveTurn positive anchor) _ _ compose
  exact counted.trans (congrArg (Lifted.integerTurns positive)
    ((congrArg Lifted.winding counted).symm.trans (congrArg Lifted.winding framed)))

end FrameWord
end Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.ChartArc.ClosedBank
