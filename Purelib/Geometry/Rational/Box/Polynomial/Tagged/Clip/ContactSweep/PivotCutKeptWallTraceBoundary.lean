module

public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.ContactSweep.PivotCutKeptWallTraceSubdivision
public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.ContactSweep.PivotCutKeptWallFanSchedule
import Purelib.Data.Fin
import Purelib.Data.Fin.Check
public import Purelib.Data.List.Path
import Purelib.Data.Vector.Basic

/-! # Exact old-wall subdivision and boundary words -/

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.ContactArc.PivotCut.KeptWall.WallTrace

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List
open Purelib.Data.Fin (Check)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Geometry.Rational.Box.Boundary.Curve (Axis)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Polygon.Stokes (OrientedEdge Triangulation)
open Purelib.Topology.Surface.Triangulation
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)
open EdgeSplit.Interior (Schedule)
open Insertion (oldVertex newVertex)

variable {model : Sparse Rational 2} {source}
variable {cell lowCell highCell : ClipCell model source} {axis : Axis} {depth childDepth : Nat}
variable {parent : ContactArc cell axis depth}
variable {low : ContactTurn.AtDepth lowCell childDepth} {high : ContactTurn.AtDepth highCell childDepth}
variable {cut : parent.PivotCut low high} {wall : cut.KeptWall}
variable {vertices faces : Nat} {original : Triangulation vertices faces}

private def retainedBoundary {v f : Nat} {owner : Triangulation v f}
    {gluing : Gluing owner} {checked : Incidence gluing} {points : Fin v → Canonical}
    {request : Fin owner.internalEdges.length → Option Canonical} (saved : Schedule.Whole checked points request)
    (loop : BoundaryWord.Closed owner) : BoundaryWord.Closed saved.triangulation.2.2 :=
  let mesh := saved.triangulation.2.2
  let keep (slot : Fin owner.boundary.length) := [saved.boundaryIndex slot]
  let lifted := loop.2.2.flatMap saved.oldVertex keep fun slot =>
    let edge := saved.boundary_read slot
    have starts : BoundaryWord.start mesh (saved.boundaryIndex slot) =
        saved.oldVertex (BoundaryWord.start owner slot) :=
      congrArg OrientedEdge.start edge
    have ends : BoundaryWord.finish mesh (saved.boundaryIndex slot) =
        saved.oldVertex (BoundaryWord.finish owner slot) :=
      congrArg OrientedEdge.finish edge
    ((PathEndpoints.cons (PathEndpoints.nil _)).castStart starts).castFinish ends
  ⟨loop.1.flatMap keep, ⟨saved.oldVertex loop.2.1, lifted⟩⟩

private def attachOldWall (current : Fan.State original) {entry exit : Fin current.owner.boundary.length}
    (trace : wall.WallTrace current.checked current.points.get entry exit)
    (saved : Schedule.Whole current.checked current.points.get trace.request) : Fan.State original :=
  let first := saved.boundaryIndex entry
  let other := saved.boundaryIndex exit
  have separate : other ≠ first := fun same =>
    trace.span.distinct (Fin.ext (congrArg Fin.val same).symm)
  let middle := EdgeSplit.incidence saved.incidence first
  let terminal := EdgeSplit.oldBoundaryIndex saved.incidence first other separate
  let endpoint := EdgeSplit.incidence middle terminal
  let points := Purelib.Data.Fin.lastCases trace.span.last.point
    (Purelib.Data.Fin.lastCases trace.span.first.point saved.point)
  let loops := current.loops.map fun loop =>
    BoundaryWord.splitBoundary middle terminal
      (BoundaryWord.splitBoundary saved.incidence first (retainedBoundary saved loop))
  let radial := current.subdivision.append saved.path
  let path := (radial.splitBoundary saved.incidence first).splitBoundary middle terminal
  ⟨_, _, _, _, endpoint, vectorOfFn points, loops, path⟩

/-- Subdivide the entire original wall span and transport all original boundary words.

Both exterior points are inserted on their checked original affine
edges. The new nonlinear root representative remains available in the
original cut.
-/
public def subdivideOriginal (current : Fan.State original)
    {entry exit : Fin current.owner.boundary.length}
    (trace : wall.WallTrace current.checked current.points.get entry exit) : Fan.State original :=
  attachOldWall current trace trace.splitPairs

set_option genInjectivity false in
/-- Retain the exact ordered wall vertices in the actual subdivided original triangulation. -/
public structure OriginalChord (current : Fan.State original) {entry exit : Fin current.owner.boundary.length}
    (trace : wall.WallTrace current.checked current.points.get entry exit) where
  /-- The actual subdivision with both checked original exterior endpoints. -/
  state : Fan.State original
  /-- The inserted endpoint on the kept side. -/
  first : Fin state.vertexCount
  /-- The original paired-edge inserted vertices in exact wall order. -/
  interior : List (Fin state.vertexCount)
  /-- The inserted endpoint on the original contour. -/
  last : Fin state.vertexCount
  /-- The two exterior vertices read the exact original affine intersections. -/
  ends : state.points.get first = trace.span.first.point ∧ state.points.get last = trace.span.last.point
  /-- Every interior vertex reads the exact original paired-edge sample at the same position. -/
  reads : interior.map state.points.get = trace.ordered.map (fun hit => hit.2.point)

private def chordVertices (current : Fan.State original) {entry exit : Fin current.owner.boundary.length}
    (trace : wall.WallTrace current.checked current.points.get entry exit)
    (saved : Schedule.Whole current.checked current.points.get trace.request) :
    (hits : List (wall.PairedHit (owner := current.owner) current.points.get)) →
    (∀ hit ∈ hits, hit ∈ trace.ordered) →
    {interior : List (Fin (attachOldWall current trace saved).vertexCount) //
      interior.map (attachOldWall current trace saved).points.get = hits.map (fun hit => hit.2.point)}
  | [], _ => ⟨[], rfl⟩
  | hit :: rest, covered => by
    let vertex := trace.placed saved hit (covered hit (.head _))
    let lifted := oldVertex (oldVertex vertex.val)
    let tail := chordVertices current trace saved rest (fun next member => covered next (.tail _ member))
    have readLifted : (attachOldWall current trace saved).points.get lifted = hit.2.point := by
      unfold attachOldWall
      rw [vectorOfFn_apply]
      exact (Purelib.Data.Fin.lastCases_castSucc ..).trans
        ((Purelib.Data.Fin.lastCases_castSucc ..).trans vertex.property.2)
    exact ⟨lifted :: tail.val, congrArg₂ List.cons readLifted tail.property⟩

/-- Locate both original exterior points and every intermediate hit in the same produced mesh. -/
public def subdividedChord (current : Fan.State original) {entry exit : Fin current.owner.boundary.length}
    (trace : wall.WallTrace current.checked current.points.get entry exit) : OriginalChord current trace := by
  let saved := trace.splitPairs
  let state := attachOldWall current trace saved
  let first := oldVertex (newVertex saved.triangulation.1)
  let last := newVertex (saved.triangulation.1 + 1)
  let middle := chordVertices current trace saved trace.ordered (fun _ member => member)
  refine ⟨state, first, middle.val, last, ⟨?_, ?_⟩, middle.property⟩
  · unfold state attachOldWall
    rw [vectorOfFn_apply]
    exact (Purelib.Data.Fin.lastCases_castSucc ..).trans (Purelib.Data.Fin.lastCases_last ..)
  · unfold state attachOldWall
    rw [vectorOfFn_apply]
    exact Purelib.Data.Fin.lastCases_last ..

namespace OriginalChord

variable {v f : Nat}

/-- An actual directed paired occurrence in the same endpoint triangulation. -/
public abbrev DirectedPair (owner : Triangulation v f) := Fin owner.internalEdges.length × Bool

/-- A directed paired occurrence has the two actual retained vertex labels. -/
public def Fits (owner : Triangulation v f) (first last : Fin v) (pair : DirectedPair owner) : Prop :=
  let edge := (Slot.interior pair.1 pair.2 : Slot owner).edge
  edge.start.val = first.val ∧ edge.finish.val = last.val

/-- Read both bounded endpoint labels of a retained exact directed pair. -/
public theorem endpoints {owner : Triangulation v f} {first last : Fin v} {pair : DirectedPair owner}
    (fit : Fits owner first last pair) :
    (Slot.interior pair.1 pair.2 : Slot owner).edge = ⟨first, last⟩ := by
  unfold Fits at fit
  generalize (Slot.interior pair.1 pair.2 : Slot owner).edge = edge at fit ⊢
  cases edge
  exact congrArg₂ OrientedEdge.mk (Fin.ext fit.1) (Fin.ext fit.2)

private def decideFits (owner : Triangulation v f) (first last : Fin v) (pair : DirectedPair owner) :
    Decidable (Fits owner first last pair) := by
  unfold Fits
  dsimp only
  exact inferInstance

/-- The checked step retains one actual internal side and its directed endpoint labels. -/
public abbrev Side (owner : Triangulation v f) (first last : Fin v) :=
  { pair : DirectedPair owner // Fits owner first last pair }

private def locateSide (owner : Triangulation v f) (first last : Fin v) :
    Sum (PLift (∀ pair, ¬ Fits owner first last pair)) (Side owner first last) :=
  letI (pair : Fin owner.internalEdges.length) : Decidable
      (¬ Fits owner first last (pair, false) ∧ ¬ Fits owner first last (pair, true)) :=
    haveI := decideFits owner first last (pair, false)
    haveI := decideFits owner first last (pair, true)
    inferInstance
  match Check.check (fun pair => ¬ Fits owner first last (pair, false) ∧ ¬ Fits owner first last (pair, true)) with
  | .valid clear => .inl ⟨fun
    | (pair, false) => (clear pair).1
    | (pair, true) => (clear pair).2⟩
  | .invalid pair failed =>
    letI := decideFits owner first last (pair, false)
    if firstSide : Fits owner first last (pair, false) then .inr ⟨(pair, false), firstSide⟩
    else
      letI := decideFits owner first last (pair, true)
      if lastSide : Fits owner first last (pair, true) then .inr ⟨(pair, true), lastSide⟩
      else (failed ⟨firstSide, lastSide⟩).elim

set_option genInjectivity false in
/-- A wall word obstruction retains the actual first missing link and its checked prefix. -/
public inductive Obstruction (owner : Triangulation v f) : Fin v → List (Fin v) → Type
  | missing (first next : Fin v) (rest : List (Fin v)) (absent : ∀ pair, ¬ Fits owner first next pair) :
      Obstruction owner first (next :: rest)
  | later (first next : Fin v) (rest : List (Fin v)) (here : Side owner first next)
      (blocked : Obstruction owner next rest) : Obstruction owner first (next :: rest)

private def readSides (owner : Triangulation v f) :
    (first : Fin v) → (rest : List (Fin v)) →
      Sum (Obstruction owner first rest) (Path (Side owner) (fun _ => True) first rest)
  | first, [] => .inr (.nil first True.intro)
  | first, next :: rest =>
    match locateSide owner first next with
    | .inl absent => .inl (.missing first next rest absent.down)
    | .inr here =>
      match readSides owner next rest with
      | .inl blocked => .inl (.later first next rest here blocked)
      | .inr tail => .inr (.cons here tail)

/-- Verify the whole original kept wall as an actual directed side word of its produced subdivision.

The first and last vertices are the actual exterior insertions.
Every intermediate vertex is the exact retained original paired
intersection in wall order. Failure identifies a missing directed
side with its already checked prefix.
-/
public def checkSides {current : Fan.State original} {entry exit : Fin current.owner.boundary.length}
    {trace : wall.WallTrace current.checked current.points.get entry exit} (chord : OriginalChord current trace) :
    Sum (Obstruction chord.state.owner chord.first (chord.interior ++ [chord.last]))
      (Path (Side chord.state.owner) (fun _ => True) chord.first (chord.interior ++ [chord.last])) :=
  readSides chord.state.owner chord.first (chord.interior ++ [chord.last])

end OriginalChord

end Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.ContactArc.PivotCut.KeptWall.WallTrace
