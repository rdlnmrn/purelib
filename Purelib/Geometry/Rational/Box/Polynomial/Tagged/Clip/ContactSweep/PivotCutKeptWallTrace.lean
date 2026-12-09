module

public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.ContactSweep.PivotCutKeptWall
public import Purelib.Geometry.Surfaces.Triangulation.AffineCut.Edge
public import Purelib.Topology.Chain.PathBoundary
public import Purelib.Data.List.Sort.RationalKey.Basic
import Purelib.Data.List.Sort.RationalKey.Permutation
import Purelib.Data.List.Membership
import Purelib.Data.List.Permutation
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Fin.Check
import Purelib.Tactic.Ring

/-! # Exact original-edge and face traversal of a retained cut wall -/

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.ContactArc.PivotCut.KeptWall

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Field (mul_right_cancel_of_ne)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational.Box.Boundary.Curve (Axis)
open Purelib.Geometry.Rational.Affine (line)
open Purelib.Geometry.Surfaces.Triangulation.AffineCut (EdgeRoot checkEdgeRoot rise_ne)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Polygon.Stokes (Triangulation)
open Purelib.Topology.Surface.Triangulation
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)
open Purelib.Data.Fin (Check)
open Purelib.Data.List.Sort.RationalKey.Basic
open Purelib.Data.List.Sort.RationalKey.Permutation (sort_perm_of_length_eq)
open Purelib.Data.List

variable {model : Sparse Rational 2} {source}
variable {cell lowCell highCell : ClipCell model source} {axis : Axis} {depth childDepth : Nat}
variable {parent : ContactArc cell axis depth}
variable {low : ContactTurn.AtDepth lowCell childDepth} {high : ContactTurn.AtDepth highCell childDepth}
variable {cut : parent.PivotCut low high} (wall : cut.KeptWall)
variable {vertices faces : Nat} {owner : Triangulation vertices faces}
variable {gluing : Gluing owner} (checked : Incidence gluing) (points : Fin vertices → Canonical)

/-- Read the supporting level of the actual retained pivot wall. -/
@[expose] public def wallLevel (_wall : cut.KeptWall) (point : Canonical) : Rational :=
  axis.read point - axis.read cut.wallBase

/-- Interpolating the physical segment gives the same exact original affine wall level. -/
public theorem wallLevel_line (first last : Canonical) (time : Rational) :
    wall.wallLevel (line first (last - first) time) =
      wall.wallLevel first + time * (wall.wallLevel last - wall.wallLevel first) := by
  cases axis
  · change (first.re + (time * (last.re - first.re) - 0 * (last.im - first.im))) - cut.wallBase.re =
      first.re - cut.wallBase.re + time * ((last.re - cut.wallBase.re) - (first.re - cut.wallBase.re))
    ring1
  · change (first.im + (time * (last.im - first.im) + 0 * (last.re - first.re))) - cut.wallBase.im =
      first.im - cut.wallBase.im + time * ((last.im - cut.wallBase.im) - (first.im - cut.wallBase.im))
    ring1

set_option genInjectivity false in
/-- One exact strict intersection retains its literal original edge and affine clock. -/
public structure WallHit (slot : Slot owner) where
  /-- The strict parameter on the actual directed source edge. -/
  time : Rational
  /-- Both actual endpoints remain outside the open edge clock. -/
  inside : 0 < time ∧ time < 1
  /-- The actual endpoint levels are distinct. -/
  nonconstant : wall.wallLevel (points slot.edge.start) ≠ wall.wallLevel (points slot.edge.finish)
  /-- The exact affine point on the original edge. -/
  point : Canonical
  /-- The retained evaluation uses the same original endpoints and clock. -/
  point_eq : point = line (points slot.edge.start) (points slot.edge.finish - points slot.edge.start) time
  /-- The evaluated point has exactly the retained wall level. -/
  zero : wall.wallLevel point = 0

/-- Check all affine cases of the actual original edge endpoints. -/
public def originalRoot (slot : Slot owner) : EdgeRoot
    (wall.wallLevel (points slot.edge.start)) (wall.wallLevel (points slot.edge.finish)) :=
  checkEdgeRoot _ _

/-- Evaluate the exact original edge hit when its original affine root is strict. -/
public def wallHit (slot : Slot owner) : Option (wall.WallHit points slot) :=
  match wall.originalRoot points slot with
  | .crossing time inside different zero =>
    let a := points slot.edge.start
    let b := points slot.edge.finish
    some ⟨time, inside, different, line a (b - a) time, rfl, (wall.wallLevel_line a b time).trans zero⟩
  | .constant _ | .outside .. => none

/-- The exact wall zero is unique on a strict original directed edge. -/
public theorem WallHit.point_unique {slot : Slot owner} {wall : cut.KeptWall} {points : Fin vertices → Canonical}
    (first last : wall.WallHit points slot) : first.point = last.point := by
  let a := points slot.edge.start
  let b := points slot.edge.finish
  let rise := wall.wallLevel b - wall.wallLevel a
  have scaled (hit : wall.WallHit points slot) : hit.time * rise = 0 - wall.wallLevel a := by
    have affine := (wall.wallLevel_line a b hit.time).symm.trans
      ((congrArg wall.wallLevel hit.point_eq).symm.trans hit.zero)
    calc
      _ = (wall.wallLevel a + hit.time * rise) - wall.wallLevel a := by dsimp only [rise]; ring1
      _ = _ := by rw [affine]
  have clock : first.time = last.time :=
    mul_right_cancel_of_ne (rise_ne first.nonconstant) ((scaled first).trans (scaled last).symm)
  exact first.point_eq.trans (clock ▸ last.point_eq.symm)

/-- Each paired edge is always sampled in its original forward orientation. -/
public abbrev PairedHit :=
  Σ pair : Fin owner.internalEdges.length, wall.WallHit points (.interior pair false)

/-- This boundary hit's support stays the same as the original kept-wall segment direction. -/
public def wallClock (_wall : cut.KeptWall) (point : Canonical) : Rational :=
  orientedValue (decide (axis.other.read cut.wallBase ≤ axis.other.read cut.joint)) (axis.other.read point)

/-- The directed wall coordinate interpolates along the same physical affine segment. -/
public theorem wallClock_line (first last : Canonical) (time : Rational) :
    wall.wallClock (line first (last - first) time) =
      wall.wallClock first + time * (wall.wallClock last - wall.wallClock first) := by
  have interpolate :
      axis.other.read (line first (last - first) time) =
        axis.other.read first + time * (axis.other.read last - axis.other.read first) := by
    cases axis <;> simp only [Axis.other, Axis.read, line, Basic.add_re, Basic.add_im, Basic.mul_re,
      Basic.mul_im, Basic.sub_re, Basic.sub_im, Cast.ofCoordinate_re, Cast.ofCoordinate_im] <;> ring1
  unfold wallClock
  rw [interpolate]
  generalize (decide (axis.other.read cut.wallBase ≤ axis.other.read cut.joint)) = rising
  cases rising with
  | false =>
    change -(axis.other.read first + time * (axis.other.read last - axis.other.read first)) =
      -axis.other.read first + time * (-axis.other.read last - -axis.other.read first)
    ring1
  | true => rfl

/-- Check interior crossings in increasing actual wall order, without changing their original pairs. -/
public abbrev OrientedHit :=
  wall.PairedHit (owner := owner) points × Bool

/-- The original incident face from which the actual radial is crossed. -/
public def hitStart (hit : wall.OrientedHit (owner := owner) points) : Fin faces :=
  (checked.corner (.interior hit.1.1 hit.2)).face

/-- The actual opposite original incident face of the same original radial. -/
public def hitFinish (hit : wall.OrientedHit (owner := owner) points) : Fin faces :=
  (checked.corner (.interior hit.1.1 (!hit.2))).face

set_option genInjectivity false in
/-- Traverse the actual original ordered edge sequence, or retain the exact failed incident face. -/
public inductive WallWalk (geometry : cut.KeptWall) (incidence : Incidence gluing)
    (read : Fin vertices → Canonical) :
    List (geometry.PairedHit (owner := owner) read) → Fin faces → Fin faces → Type
  | done (face : Fin faces) : WallWalk geometry incidence read [] face face
  | wrongExit (first last : Fin faces) (failed : first ≠ last) : WallWalk geometry incidence read [] first last
  | sideways (hit : geometry.PairedHit (owner := owner) read) (rest : List (geometry.PairedHit (owner := owner) read))
      (first last : Fin faces)
      (missing : ∀ direction, first ≠ geometry.hitStart incidence read (hit, direction)) :
      WallWalk geometry incidence read (hit :: rest) first last
  | cross (hit : geometry.PairedHit (owner := owner) read) (rest : List (geometry.PairedHit (owner := owner) read))
      (direction : Bool)
      (first last : Fin faces) (source : first = geometry.hitStart incidence read (hit, direction))
      (tail : WallWalk geometry incidence read rest (geometry.hitFinish incidence read (hit, direction)) last) :
      WallWalk geometry incidence read (hit :: rest) first last

/-- Follow a sorted original radial sequence, retaining the actual mate at each accepted crossing. -/
public def walk (last : Fin faces) : (hits : List (wall.PairedHit (owner := owner) points)) → (first : Fin faces) →
    wall.WallWalk checked points hits first last
  | [], first =>
    if equal : first.val = last.val then
      have same : first = last := Fin.ext equal
      same ▸ .done first
    else .wrongExit first last (fun same => equal (congrArg Fin.val same))
  | hit :: rest, first =>
    if here : first.val = (wall.hitStart checked points (hit, false)).val then
      .cross hit rest false first last (Fin.ext here)
        (walk last rest (wall.hitFinish checked points (hit, false)))
    else if there : first.val = (wall.hitStart checked points (hit, true)).val then
      .cross hit rest true first last (Fin.ext there)
        (walk last rest (wall.hitFinish checked points (hit, true)))
    else .sideways hit rest first last fun direction same =>
      match direction with
      | false => here (congrArg Fin.val same)
      | true => there (congrArg Fin.val same)

namespace WallWalk

variable {wall checked points}

/-- Only a traversal that reaches the actual requested final face is complete. -/
@[expose] public def Complete : {hits : List (wall.PairedHit (owner := owner) points)} →
    {first last : Fin faces} → wall.WallWalk checked points hits first last → Prop
  | _, _, _, .done _ => True
  | _, _, _, .wrongExit .. | _, _, _, .sideways .. => False
  | _, _, _, .cross _ _ _ _ _ _ tail => Complete tail

/-- The constructive decision follows the exact original accepted walk. -/
public def completeDecision : {hits : List (wall.PairedHit (owner := owner) points)} →
    {first last : Fin faces} → (walk : wall.WallWalk checked points hits first last) → Decidable walk.Complete
  | _, _, _, .done _ => isTrue True.intro
  | _, _, _, .wrongExit .. | _, _, _, .sideways .. => isFalse id
  | _, _, _, .cross _ _ _ _ _ _ tail => completeDecision tail

/-- A completed traversal retains every hit, its exact directed pair and the original face path. -/
public def path : {hits : List (wall.PairedHit (owner := owner) points)} → {first last : Fin faces} →
    (result : wall.WallWalk checked points hits first last) → result.Complete →
    {word : List (wall.OrientedHit (owner := owner) points) // word.map Prod.fst = hits ∧
      PathEndpoints (wall.hitStart checked points) (wall.hitFinish checked points) word first last}
  | _, _, _, .done face, _ => ⟨[], rfl, .nil face⟩
  | _, _, _, .wrongExit .., complete | _, _, _, .sideways .., complete => False.elim complete
  | _, _, _, .cross hit _ direction _ _ source tail, complete =>
    let next := path tail complete
    ⟨(hit, direction) :: next.1, congrArg (List.cons hit) next.2.1,
      (PathEndpoints.cons next.2.2).castStart source.symm⟩

end WallWalk

/-- Compute every strict intersection once, in its original paired index order. -/
public def pairedHits (wall : cut.KeptWall) (points : Fin vertices → Canonical) :
    List (wall.PairedHit (owner := owner) points) :=
  (List.ofFn fun pair : Fin owner.internalEdges.length =>
    (wall.wallHit points (.interior pair false)).map fun hit => (⟨pair, hit⟩ : wall.PairedHit (owner := owner) points)
  ).filterMap id

/-- Read the directed position of an exact intersection on its original paired edge. -/
public def hitClock (hit : wall.PairedHit (owner := owner) points) : Rational := wall.wallClock hit.2.point

/-- Read the supporting wall's exact strict intersection with the original parent contour chord. -/
public def contourHit (wall : cut.KeptWall) : Option Canonical :=
  let first := ContactWord.tag false parent.sweepOccurrence
  let last := ContactWord.tag true parent.sweepOccurrence
  match checkEdgeRoot (wall.wallLevel first) (wall.wallLevel last) with
  | .crossing time .. => some (line first (last - first) time)
  | .constant _ | .outside .. => none

/-- The supporting wall has a strict directed span for the actual old and new endpoints. -/
public def spans (first last : Canonical) : Prop :=
  first = cut.wallBase ∧ wall.contourHit = some last ∧ wall.wallLevel cut.joint = 0 ∧
    wall.wallClock first < wall.wallClock last ∧ wall.wallClock first < wall.wallClock cut.joint

set_option genInjectivity false in
/-- The original wall attachment retains both old boundary hits and the new actual trim representative. -/
public structure WallSpan (entry exit : Fin owner.boundary.length) where
  /-- The exact old transverse side hit. -/
  first : wall.WallHit points (.boundary entry)
  /-- The old sampled contour's exact wall intersection. -/
  last : wall.WallHit points (.boundary exit)
  /-- The original boundary hits belong to distinct directed occurrences. -/
  distinct : entry ≠ exit
  /-- The first hit is the actual kept endpoint and the other endpoints lie forward on the same wall. -/
  supported : wall.spans first.point last.point

namespace WallSpan

variable {wall points} {entry exit : Fin owner.boundary.length} (span : wall.WallSpan points entry exit)

/-- The point is outside the union of the two supported directed wall spans. -/
public def outside (point : Canonical) : Prop :=
  wall.wallClock point < wall.wallClock span.first.point ∨
    (wall.wallClock span.last.point < wall.wallClock point ∧ wall.wallClock cut.joint < wall.wallClock point)

private def decideOutside (point : Canonical) : Decidable (span.outside point) := by
  unfold outside
  exact inferInstance

/-- An original vertex cannot coincide with either retained wall span in a transverse replay. -/
public def vertexClear (index : Fin vertices) : Prop :=
  wall.wallLevel (points index) ≠ 0 ∨ span.outside (points index)

private def decideVertexClear (index : Fin vertices) : Decidable (span.vertexClear index) := by
  letI := span.decideOutside (points index)
  unfold vertexClear
  exact inferInstance

/-- Any other boundary occurrence may meet the supporting line only outside the retained wall. -/
public def boundaryClear (index : Fin owner.boundary.length) : Prop :=
  index.val = entry.val ∨ index.val = exit.val ∨
    match wall.wallHit points (.boundary index) with
    | none => True
    | some hit => span.outside hit.point

private def decideBoundaryClear (index : Fin owner.boundary.length) : Decidable (span.boundaryClear index) := by
  unfold boundaryClear
  split
  · exact inferInstance
  · rename_i hit _
    letI := span.decideOutside hit.point
    exact inferInstance

/-- An original paired crossing cannot lie between the old chord and new representative, including either endpoint. -/
public def terminalClear (hit : wall.PairedHit (owner := owner) points) : Prop :=
  wall.hitClock points hit < wall.wallClock span.first.point ∨
    (wall.hitClock points hit < wall.wallClock span.last.point ∧
      wall.hitClock points hit < wall.wallClock cut.joint) ∨
    (wall.wallClock span.last.point < wall.hitClock points hit ∧
      wall.wallClock cut.joint < wall.hitClock points hit)

private def decideTerminalClear (hit : wall.PairedHit (owner := owner) points) :
    Decidable (span.terminalClear hit) := by
  unfold terminalClear
  exact inferInstance

/-- Select the original paired-edge crossings strictly inside the supported old wall span. -/
public def select (original : List (wall.PairedHit (owner := owner) points)) :
    List (wall.PairedHit (owner := owner) points) :=
  original.filter fun hit =>
    decide (wall.wallClock span.first.point < wall.hitClock points hit ∧
      wall.hitClock points hit < wall.wallClock span.last.point)

end WallSpan

namespace WallTrace

set_option genInjectivity false in
/-- Non-incidence clearance of vertices and non-endpoint boundary occurrences along the retained wall span. -/
public structure Clearance {entry exit : Fin owner.boundary.length}
    (span : wall.WallSpan points entry exit) : Prop where
  /-- The original vertex bank is clear of both supported wall spans. -/
  verticesClear : ∀ index, span.vertexClear index
  /-- The other original boundary occurrences have no hits on either wall span. -/
  boundariesClear : ∀ index, span.boundaryClear index

set_option genInjectivity false in
/-- Retained paired-edge crossings, wall selection and sorted physical-order cache for one wall span. -/
public structure Hits {entry exit : Fin owner.boundary.length}
    (span : wall.WallSpan points entry exit) where
  /-- All original paired crossings, computed once by their original affine edge clocks. -/
  original : List (wall.PairedHit (owner := owner) points)
  /-- The bank uses exactly the original paired affine intersections. -/
  original_eq : original = wall.pairedHits points
  /-- No original crossed pair is lost or gained when the old endpoint is moved to its new representative. -/
  terminalsClear : ∀ index : Fin original.length, span.terminalClear (original.get index)
  /-- The original paired crossings on the old supported wall segment. -/
  selected : List (wall.PairedHit (owner := owner) points)
  /-- The retained selection uses the same original bank. -/
  selected_eq : selected = span.select original
  /-- The selected original edges in exact physical wall order. -/
  ordered : List (wall.PairedHit (owner := owner) points)
  /-- The exact cached result of rational sorting by wall coordinate. -/
  ordered_eq : ordered = sort (wall.hitClock points) selected
  /-- Every occurrence is retained, including the original multiplicity. -/
  count_eq : ordered.length = selected.length

end WallTrace

set_option genInjectivity false in
/-- A checked traversal of one actual kept wall through any number of original paired edges.

The old and new wall endpoints can differ inside the terminal face. The
retained finite banks certify that this difference passes no additional
original crossing and that the complete ordered face traversal uses the
actual original directed incidences.
-/
public structure WallTrace (entry exit : Fin owner.boundary.length) where
  /-- Exact old supporting-wall endpoints and actual new representative. -/
  span : wall.WallSpan points entry exit
  /-- Non-incidence clearance of original vertices and other boundary occurrences. -/
  clearance : WallTrace.Clearance wall points span
  /-- Retained paired crossings, wall-span selection and sorted physical-order cache. -/
  hits : WallTrace.Hits wall points span
  /-- The exact original face traversal of every paired occurrence. -/
  walked : wall.WallWalk checked points hits.ordered (checked.corner (.boundary entry)).face
    (checked.corner (.boundary exit)).face
  /-- The traversal reaches the requested original terminal face. -/
  complete : walked.Complete

namespace WallTrace

variable {wall checked points} {entry exit : Fin owner.boundary.length}
  (trace : wall.WallTrace checked points entry exit)

/-- The original vertex bank is clear of both supported wall spans. -/
public theorem verticesClear (index : Fin vertices) : trace.span.vertexClear index :=
  trace.clearance.verticesClear index

/-- The other original boundary occurrences have no hits on either wall span. -/
public theorem boundariesClear (index : Fin owner.boundary.length) : trace.span.boundaryClear index :=
  trace.clearance.boundariesClear index

/-- All original paired crossings, computed once by their original affine edge clocks. -/
public abbrev original : List (wall.PairedHit (owner := owner) points) :=
  trace.hits.original

/-- The bank uses exactly the original paired affine intersections. -/
public theorem original_eq : trace.original = wall.pairedHits points :=
  trace.hits.original_eq

/-- No original crossed pair is lost or gained when the old endpoint is moved to its new representative. -/
public theorem terminalsClear (index : Fin trace.original.length) :
    trace.span.terminalClear (trace.original.get index) :=
  trace.hits.terminalsClear index

/-- The original paired crossings on the old supported wall segment. -/
public abbrev selected : List (wall.PairedHit (owner := owner) points) :=
  trace.hits.selected

/-- The retained selection uses the same original bank. -/
public theorem selected_eq : trace.selected = trace.span.select trace.original :=
  trace.hits.selected_eq

/-- The selected original edges in exact physical wall order. -/
public abbrev ordered : List (wall.PairedHit (owner := owner) points) :=
  trace.hits.ordered

/-- The exact cached result of rational sorting by wall coordinate. -/
public theorem ordered_eq : trace.ordered = sort (wall.hitClock points) trace.selected :=
  trace.hits.ordered_eq

/-- Every occurrence is retained, including the original multiplicity. -/
public theorem count_eq : trace.ordered.length = trace.selected.length :=
  trace.hits.count_eq

/-- The actual ordered original paired indices strictly increase in physical wall position. -/
public theorem increasing :
    trace.ordered.Pairwise (fun first last => wall.hitClock points first < wall.hitClock points last) :=
  trace.ordered_eq.symm ▸ pairwise_sort (wall.hitClock points) trace.selected

/-- The exact sorted crossings retain every occurrence of the selected original edge bank. -/
public theorem ordered_perm : List.Perm trace.ordered trace.selected :=
  trace.ordered_eq.symm ▸
    sort_perm_of_length_eq (wall.hitClock points) trace.selected (trace.ordered_eq ▸ trace.count_eq)

/-- Read the exact oriented word witnessing the complete path through the original face positions. -/
public def path :
    {word : List (wall.OrientedHit (owner := owner) points) // word.map Prod.fst = trace.ordered ∧
      PathEndpoints (wall.hitStart checked points) (wall.hitFinish checked points) word
        (checked.corner (.boundary entry)).face (checked.corner (.boundary exit)).face} :=
  trace.walked.path trace.complete

private def selectPoint (index : Fin owner.internalEdges.length)
    (hits : List (wall.PairedHit (owner := owner) points)) : Option Canonical :=
  hits.findSome? fun hit => if hit.1.val = index.val then some hit.2.point else none

private theorem selectPoint_member {hits : List (wall.PairedHit (owner := owner) points)}
    (hit : wall.PairedHit (owner := owner) points) (member : hit ∈ hits) :
    selectPoint hit.1 hits = some hit.2.point := by
  induction hits with
  | nil => nomatch member
  | cons head tail ih =>
    by_cases equal : head.1.val = hit.1.val
    · rw [selectPoint, List.findSome?, ite_eq_left equal]
      change some head.2.point = some hit.2.point
      congr 1
      rcases head with ⟨index, first⟩
      rcases hit with ⟨other, last⟩
      have same : index = other := Fin.ext equal
      cases same
      exact first.point_unique last
    · rw [selectPoint, List.findSome?, ite_eq_right equal]
      apply ih
      rcases Membership.mem_cons.mp member with head_eq | later
      · exact (equal (congrArg (fun saved : wall.PairedHit (owner := owner) points => saved.1.val) head_eq.symm)).elim
      · exact later

/-- Select the retained exact point for an original pair when it is crossed by the actual wall. -/
public def request (index : Fin owner.internalEdges.length) : Option Canonical := selectPoint index trace.selected

/-- Every ordered original crossing submits its own exact affine evaluation to the paired subdivision. -/
public theorem request_read (hit : wall.PairedHit (owner := owner) points) (member : hit ∈ trace.ordered) :
    trace.request hit.1 = some hit.2.point :=
  selectPoint_member hit ((Permutation.mem_iff trace.ordered_perm hit).mp member)

end WallTrace

set_option genInjectivity false in
/-- The bounded original wall checker retains either its completed traversal or a geometric/incidence obstruction.

Unresolved vertices, extra boundary hits, terminal crossings and tied pair
hits refer to the literal original vertex or edge banks.
-/
public inductive WallTraceCheck (entry exit : Fin owner.boundary.length) where
  | checked (trace : wall.WallTrace checked points entry exit)
  | entryUnresolved (failed : wall.wallHit points (.boundary entry) = none)
  | exitUnresolved (first : wall.WallHit points (.boundary entry))
      (failed : wall.wallHit points (.boundary exit) = none)
  | sameBoundary (first : wall.WallHit points (.boundary entry)) (last : wall.WallHit points (.boundary exit))
      (same : entry.val = exit.val)
  | unsupported (first : wall.WallHit points (.boundary entry)) (last : wall.WallHit points (.boundary exit))
      (failed : ¬wall.spans first.point last.point)
  | vertexUnresolved (span : wall.WallSpan points entry exit) (index : Fin vertices)
      (failed : ¬span.vertexClear index)
  | boundaryUnresolved (span : wall.WallSpan points entry exit) (index : Fin owner.boundary.length)
      (failed : ¬span.boundaryClear index)
  | terminalUnresolved (span : wall.WallSpan points entry exit)
      (hit : wall.PairedHit (owner := owner) points) (failed : ¬span.terminalClear hit)
  | tied (span : wall.WallSpan points entry exit) (original : List (wall.PairedHit (owner := owner) points))
      (reads : original = wall.pairedHits points)
      (failed : (sort (wall.hitClock points) (span.select original)).length ≠ (span.select original).length)
  | incidenceUnresolved (span : wall.WallSpan points entry exit)
      (ordered : List (wall.PairedHit (owner := owner) points))
      (walked : wall.WallWalk checked points ordered (checked.corner (.boundary entry)).face
        (checked.corner (.boundary exit)).face)
      (failed : ¬walked.Complete)

/-- Compute and check the actual retained wall traversal through the complete original incidence bank.

The exterior indices identify the old wall entry and the old contour
exit. Every internal pair is tested once for a strict original affine
crossing. The sort, completeness checks and accepted path all consume
the resulting retained intersections.
-/
public def checkWallTrace (entry exit : Fin owner.boundary.length) : wall.WallTraceCheck checked points entry exit :=
  match entryRead : wall.wallHit points (.boundary entry) with
  | none => .entryUnresolved entryRead
  | some first =>
    match exitRead : wall.wallHit points (.boundary exit) with
    | none => .exitUnresolved first exitRead
    | some last => by
      exact if same : entry.val = exit.val then .sameBoundary first last same else
        haveI supported : Decidable (wall.spans first.point last.point) := by unfold spans; exact inferInstance
        if support : wall.spans first.point last.point then
          let span : wall.WallSpan points entry exit :=
            ⟨first, last, fun equal => same (congrArg Fin.val equal), support⟩
          letI := span.decideVertexClear
          match Check.check span.vertexClear with
          | .invalid index failed => .vertexUnresolved span index failed
          | .valid verticesClear =>
            letI := span.decideBoundaryClear
            match Check.check span.boundaryClear with
            | .invalid index failed => .boundaryUnresolved span index failed
            | .valid boundariesClear =>
              let original := wall.pairedHits points
              letI : DecidablePred (fun index : Fin original.length => span.terminalClear (original.get index)) :=
                fun index => span.decideTerminalClear (original.get index)
              match Check.check (fun index : Fin original.length => span.terminalClear (original.get index)) with
              | .invalid index failed => .terminalUnresolved span (original.get index) failed
              | .valid terminalsClear =>
                let selected := span.select original
                let ordered := sort (wall.hitClock points) selected
                if sameCount : ordered.length = selected.length then
                  let walked := wall.walk checked points (checked.corner (.boundary exit)).face ordered
                    (checked.corner (.boundary entry)).face
                  letI := walked.completeDecision
                  if complete : walked.Complete then
                    .checked ⟨span, ⟨verticesClear, boundariesClear⟩,
                      ⟨original, rfl, terminalsClear, selected, rfl, ordered, rfl, sameCount⟩,
                      walked, complete⟩
                  else .incidenceUnresolved span ordered walked complete
                else .tied span original rfl sameCount
        else .unsupported first last support

end Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.ContactArc.PivotCut.KeptWall
