module

public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.ContactSweep.PivotCutKeptWallTraceRetag
public import Purelib.Data.Rat.Interval.Basic
import Purelib.Data.Rat.Interval.Arithmetic
import Purelib.Data.Rat.Interval.ConvexCombination
import Purelib.Data.Fin.Check
import Purelib.Data.Fin.Product.Code
import Purelib.Data.Vector.Basic
import Purelib.Geometry.Rational.Affine.Segment
import Purelib.Geometry.Triangles.AffineCut

/-! # Separation of the original boundary during the retained wall motion -/

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.ContactArc.PivotCut.KeptWall.WallTrace

namespace OriginalChord

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Interval (Bounds)
open Purelib.Data.Rat.Interval.Arithmetic (constant hull hull_contains_left hull_contains_right)
open Purelib.Data.Fin (Check)
open Purelib.Data.Fin.Product
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data renaming Vector → VertexVector
open Purelib.Geometry.Rational.Box.Boundary.Curve (Axis)
open Purelib.Geometry.Rational.Affine (line)
open Purelib.Geometry.Rational.Affine.Segment (line_self)
open Purelib.Geometry.Rational.Box (coordinate_between)
open Purelib.Geometry.Triangles.AffineCut (level reading_affine reading_true)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Polygon.Stokes (Triangulation)
open Purelib.Topology.Surface.Triangulation

variable {model : Sparse Rational 2} {source}
variable {cell lowCell highCell : ClipCell model source} {axis : Axis} {depth childDepth : Nat}
variable {parent : ContactArc cell axis depth}
variable {low : ContactTurn.AtDepth lowCell childDepth} {high : ContactTurn.AtDepth highCell childDepth}
variable {cut : parent.PivotCut low high} {wall : cut.KeptWall}
variable {vertices faces : Nat} {original : Triangulation vertices faces}
variable {current : Fan.State original} {entry exit : Fin current.owner.boundary.length}
variable {trace : wall.WallTrace current.checked current.points.get entry exit}

/-- The actual original boundary occurrences share no vertex label. -/
@[expose] public def Nonadjacent (chord : OriginalChord current trace)
    (first last : Fin chord.state.owner.boundary.length) : Prop :=
  let a := chord.state.owner.boundary.get first
  let b := chord.state.owner.boundary.get last
  a.start.val ≠ b.start.val ∧ a.start.val ≠ b.finish.val ∧
    a.finish.val ≠ b.start.val ∧ a.finish.val ≠ b.finish.val

/-- The actual line segment of an original boundary occurrence at a motion clock. -/
@[expose] public def edgeAt (chord : OriginalChord current trace) (edge : Fin chord.state.owner.boundary.length)
    (clock parameter : Rational) : Canonical :=
  let endpoints := chord.state.owner.boundary.get edge
  let first := chord.pointAt clock endpoints.start
  let last := chord.pointAt clock endpoints.finish
  line first (last - first) parameter

namespace Motion

variable {chord : OriginalChord current trace} {sides : chord.SidePath} (moved : chord.Motion sides)

set_option genInjectivity false in
/-- The endpoint controls of a directed edge, before and after the same one-vertex motion. -/
private structure EdgeSweep where
  /-- The first vertex at the start of the motion. -/
  startOld : Canonical
  /-- The first vertex at the end of the motion. -/
  startNew : Canonical
  /-- The last vertex at the start of the motion. -/
  finishOld : Canonical
  /-- The last vertex at the end of the motion. -/
  finishNew : Canonical

private def edgeSweep (index : Fin chord.state.owner.boundary.length) : EdgeSweep :=
  let edge := chord.state.owner.boundary.get index
  ⟨chord.state.points.get edge.start, moved.points.get edge.start,
    chord.state.points.get edge.finish, moved.points.get edge.finish⟩

private def project (direction point : Canonical) : Rational := level 0 direction point

private theorem project_line (direction first last : Canonical) (time : Rational) :
    project direction (line first (last - first) time) =
      project direction first + time * (project direction last - project direction first) := by
  have affine := reading_affine true 0 direction first last time
  simp only [reading_true] at affine
  exact affine

private def EdgeSweep.tangents (edge : EdgeSweep) : List Canonical :=
  [edge.finishOld - edge.startOld, edge.finishNew - edge.startNew, edge.startNew - edge.startOld,
    edge.finishNew - edge.finishOld, edge.finishNew - edge.startOld, edge.finishOld - edge.startNew]

private def separatorDirections (first last : EdgeSweep) : List Canonical :=
  ⟨0, -1⟩ :: ⟨1, 0⟩ :: (first.tangents ++ last.tangents)

private def EdgeSweep.projected (direction : Canonical) (edge : EdgeSweep) : Bounds :=
  hull (hull (constant (project direction edge.startOld)) (constant (project direction edge.startNew)))
    (hull (constant (project direction edge.finishOld)) (constant (project direction edge.finishNew)))

/-- The tested projections use the coordinate axes and the actual endpoint control directions from both edges. -/
public def boundaryDirections (first last : Fin chord.state.owner.boundary.length) : List Canonical :=
  separatorDirections (moved.edgeSweep first) (moved.edgeSweep last)

/-- The rational projection interval of all endpoint controls of the actual original edge. -/
public def boundaryProjection (direction : Canonical) (edge : Fin chord.state.owner.boundary.length) : Bounds :=
  (moved.edgeSweep edge).projected direction

private def ProjectedGap (first last : EdgeSweep) (direction : Canonical) : Prop :=
  let a := first.projected direction
  let b := last.projected direction
  a.upper < b.lower ∨ b.upper < a.lower

private def HasSeparator (first last : EdgeSweep) : Prop :=
  let dirs := separatorDirections first last
  ∃ index : Fin dirs.length, ProjectedGap first last (dirs.get index)

/-- Some checked original projection direction keeps the two swept support intervals strictly apart. -/
public def BoundarySeparated (first last : Fin chord.state.owner.boundary.length) : Prop :=
  HasSeparator (moved.edgeSweep first) (moved.edgeSweep last)

private theorem pointAt_line (clock : Rational) (vertex : Fin chord.state.vertexCount) :
    let old := chord.state.points.get vertex
    chord.pointAt clock vertex = line old (moved.points.get vertex - old) clock := by
  dsimp only
  by_cases same : vertex = chord.last
  · have target : moved.points.get chord.last = cut.joint := moved.joint_read
    rw [same, chord.pointAt_terminal, target, chord.ends.2]
  · have target : moved.points.get vertex = chord.state.points.get vertex := moved.other_read vertex same
    rw [chord.pointAt_other clock vertex same, target, line_self]

private theorem EdgeSweep.projected_contains (direction : Canonical) (sweep : EdgeSweep)
    {clock parameter : Rational} (timeInside : 0 ≤ clock ∧ clock ≤ 1)
    (edgeInside : 0 ≤ parameter ∧ parameter ≤ 1) :
    let first := line sweep.startOld (sweep.startNew - sweep.startOld) clock
    let last := line sweep.finishOld (sweep.finishNew - sweep.finishOld) clock
    (sweep.projected direction).Contains (project direction (line first (last - first) parameter)) := by
  let a := constant (project direction sweep.startOld)
  let b := constant (project direction sweep.startNew)
  let c := constant (project direction sweep.finishOld)
  let d := constant (project direction sweep.finishNew)
  let first := line sweep.startOld (sweep.startNew - sweep.startOld) clock
  let last := line sweep.finishOld (sweep.finishNew - sweep.finishOld) clock
  have near : (hull a b).Contains (project direction first) := by
    dsimp only [first]
    rw [project_line]
    exact coordinate_between (hull_contains_left a b ⟨le_rfl, le_rfl⟩)
      (hull_contains_right a b ⟨le_rfl, le_rfl⟩) timeInside
  have far : (hull c d).Contains (project direction last) := by
    dsimp only [last]
    rw [project_line]
    exact coordinate_between (hull_contains_left c d ⟨le_rfl, le_rfl⟩)
      (hull_contains_right c d ⟨le_rfl, le_rfl⟩) timeInside
  change (hull (hull a b) (hull c d)).Contains (project direction (line first (last - first) parameter))
  rw [project_line]
  exact coordinate_between (hull_contains_left _ _ near) (hull_contains_right _ _ far) edgeInside

private theorem edgeAt_projection (direction : Canonical) (edge : Fin chord.state.owner.boundary.length)
    {clock parameter : Rational} (timeInside : 0 ≤ clock ∧ clock ≤ 1)
    (edgeInside : 0 ≤ parameter ∧ parameter ≤ 1) :
    (moved.boundaryProjection direction edge).Contains (project direction (edgeAt chord edge clock parameter)) := by
  unfold edgeAt
  dsimp only
  rw [moved.pointAt_line clock (chord.state.owner.boundary.get edge).start,
    moved.pointAt_line clock (chord.state.owner.boundary.get edge).finish]
  exact (moved.edgeSweep edge).projected_contains direction timeInside edgeInside

/-- Exact separation of the two swept projections excludes every intersection of the original closed segments. -/
public theorem BoundarySeparated.disjoint {first last : Fin chord.state.owner.boundary.length}
    (separated : moved.BoundarySeparated first last) {clock a b : Rational}
    (timeInside : 0 ≤ clock ∧ clock ≤ 1) (firstInside : 0 ≤ a ∧ a ≤ 1) (lastInside : 0 ≤ b ∧ b ≤ 1) :
    edgeAt chord first clock a ≠ edgeAt chord last clock b := by
  rcases separated with ⟨index, proof⟩
  let direction := (moved.boundaryDirections first last).get index
  have firstBound := moved.edgeAt_projection direction first timeInside firstInside
  have lastBound := moved.edgeAt_projection direction last timeInside lastInside
  intro same
  have equal := congrArg (project direction) same
  change (moved.boundaryProjection direction first).upper < (moved.boundaryProjection direction last).lower ∨
    (moved.boundaryProjection direction last).upper < (moved.boundaryProjection direction first).lower at proof
  rcases proof with earlier | earlier
  · exact lt_irrefl _ (firstBound.2.trans_lt (earlier.trans_le (lastBound.1.trans_eq equal.symm)))
  · exact lt_irrefl _ (lastBound.2.trans_lt (earlier.trans_le (firstBound.1.trans_eq equal)))

private def decideGap (first last : EdgeSweep) (direction : Canonical) :
    Decidable (ProjectedGap first last direction) := by
  unfold ProjectedGap
  dsimp only
  exact inferInstance

private def decideSeparator (first last : EdgeSweep) : Decidable (HasSeparator first last) :=
  let directions := separatorDirections first last
  let candidate (index : Fin directions.length) := ProjectedGap first last (directions.get index)
  letI (index : Fin directions.length) : Decidable (candidate index) := decideGap first last (directions.get index)
  match Check.check (fun index => ¬ candidate index) with
  | .valid absent => isFalse (fun ⟨index, fits⟩ => absent index fits)
  | .invalid index rejected =>
    if positive : candidate index then isTrue ⟨index, positive⟩
    else (rejected positive).elim

private def decideNonadjacent (first last : Fin chord.state.owner.boundary.length) :
    Decidable (chord.Nonadjacent first last) := by
  unfold Nonadjacent
  dsimp only
  exact inferInstance

private def allowed (controls : VertexVector EdgeSweep chord.state.owner.boundary.length)
    (first last : Fin chord.state.owner.boundary.length) : Prop :=
  ¬chord.Nonadjacent first last ∨ HasSeparator (controls.get first) (controls.get last)

private def decideAllowed (controls : VertexVector EdgeSweep chord.state.owner.boundary.length)
    (first last : Fin chord.state.owner.boundary.length) : Decidable (allowed (chord := chord) controls first last) :=
  letI := decideNonadjacent (chord := chord) first last
  if apart : chord.Nonadjacent first last then
    match decideSeparator (controls.get first) (controls.get last) with
    | isTrue proof => isTrue (.inr proof)
    | isFalse proof => isFalse (fun h => h.elim (fun touches => touches apart) proof)
  else isTrue (.inl apart)

set_option genInjectivity false in
/-- Certified separation of all nonadjacent original boundary occurrences throughout the move. -/
public structure BoundaryCertificate where
  /-- Every nonadjacent pair of the same original boundary bank has an exact swept projection separator. -/
  separated : ∀ first last, chord.Nonadjacent first last → moved.BoundarySeparated first last

namespace BoundaryCertificate

variable {moved} (saved : moved.BoundaryCertificate)

include saved in
/-- Two nonadjacent original boundary segments do not meet at any rational clock during the move.

Both segment parameters include the original endpoints. The statement
uses the actual moving vertex bank and keeps the literal edge indices.
-/
public theorem disjoint (first last : Fin chord.state.owner.boundary.length)
    (apart : chord.Nonadjacent first last) {clock a b : Rational}
    (timeInside : 0 ≤ clock ∧ clock ≤ 1) (firstInside : 0 ≤ a ∧ a ≤ 1) (lastInside : 0 ≤ b ∧ b ≤ 1) :
    edgeAt chord first clock a ≠ edgeAt chord last clock b :=
  (saved.separated first last apart).disjoint moved timeInside firstInside lastInside

end BoundaryCertificate

set_option genInjectivity false in
/-- The boundary checker either separates all nonadjacent segments or retains an unresolved original pair. -/
public inductive BoundaryCheck
  | clear (saved : moved.BoundaryCertificate)
  | unresolved (first last : Fin chord.state.owner.boundary.length) (apart : chord.Nonadjacent first last)
      (noSeparator : ¬ moved.BoundarySeparated first last)

/-- Check every bounded original boundary pair against the same cached swept endpoint controls.

The checker scans the original boundary bank, including pairs from
different components. Failure identifies the exact nonadjacent pair
for which none of the retained candidate projections separates the swept hulls.
-/
public def checkBoundary : moved.BoundaryCheck :=
  let controls := vectorOfFn moved.edgeSweep
  let n := chord.state.owner.boundary.length
  let valid (index : Fin (n * n)) := allowed controls (chord := chord) (Code.left index) (Code.right index)
  letI (index : Fin (n * n)) : Decidable (valid index) :=
    decideAllowed controls (chord := chord) (Code.left index) (Code.right index)
  match Check.check valid with
  | .valid completed => .clear ⟨fun first last apart => by
      let accepted := completed (Code.encodePair (first, last))
      change allowed controls (chord := chord) _ _ at accepted
      rw [Code.left_encode (first, last), Code.right_encode (first, last)] at accepted
      rcases accepted with touches | clear
      · exact (touches apart).elim
      · unfold BoundarySeparated
        rwa [vectorOfFn_apply moved.edgeSweep first, vectorOfFn_apply moved.edgeSweep last] at clear⟩
  | .invalid index failed => by
    let first := Code.left index
    let last := Code.right index
    letI := decideNonadjacent (chord := chord) first last
    exact if apart : chord.Nonadjacent first last then .unresolved first last apart (fun clear => by
      unfold BoundarySeparated at clear
      have cached : HasSeparator (controls.get first) (controls.get last) := by
        change HasSeparator ((vectorOfFn moved.edgeSweep).get first) ((vectorOfFn moved.edgeSweep).get last)
        rw [vectorOfFn_apply, vectorOfFn_apply]
        exact clear
      exact failed (.inr cached))
    else (failed (.inl apart)).elim

end Motion

end OriginalChord

end Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.ContactArc.PivotCut.KeptWall.WallTrace
