module

public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.ContactSweep.PivotCutKeptWallTraceRetagSeparation
import Purelib.Geometry.Surfaces.Triangulation.AffineCut.Edge
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Fin.Check
import Purelib.Data.Fin.Product.Code
public import Purelib.Data.List.Permutation
import Purelib.Tactic.Ring
import Purelib.Data.List.Flatten
import Purelib.Data.List.Map
import Purelib.Topology.Chain.PathBoundary.Cycle

/-! # Consistent adjacent boundary incidence during the original wall motion -/

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.ContactArc.PivotCut.KeptWall.WallTrace

namespace OriginalChord

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Field (mul_right_cancel_of_ne)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Fin (Check)
open Purelib.Data.Fin.Product
open Purelib.Data.List
open Purelib.Geometry.Rational.Affine (line line_reverse line_zero)
open Purelib.Geometry.Rational.Box.Boundary.Curve (Axis)
open Purelib.Geometry.Surfaces.Triangulation.AffineCut (EdgeRoot checkEdgeRoot rise_ne)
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
variable (chord : OriginalChord current trace)

local notation "Sides" => Fin chord.state.owner.boundary.length
local notation "atStart" => BoundaryWord.start chord.state.owner
local notation "atFinish" => BoundaryWord.finish chord.state.owner

/-- The first directed boundary occurrence ends at the next one's start, sharing exactly one vertex label. -/
public def DirectedJoin (first last : Sides) : Prop :=
  (atFinish first).val = (atStart last).val ∧
    (atStart first).val ≠ (atFinish first).val ∧
    (atFinish first).val ≠ (atFinish last).val ∧
    (atStart first).val ≠ (atFinish last).val

private def decideJoin (first last : Sides) : Decidable (chord.DirectedJoin first last) := by
  unfold DirectedJoin
  exact inferInstance

/-- The oriented area of both original boundary rays away from the shared endpoint. -/
public def joinArea (first last : Sides) (clock : Rational) : Rational :=
  chord.areaAt clock (atFinish first) (atStart first) (atFinish last)

/-- The dot product of both original boundary rays away from the shared endpoint. -/
public def joinDot (first last : Sides) (clock : Rational) : Rational :=
  chord.dotAt clock (atFinish first) (atStart first) (atFinish last)

/-- At every collinear clock the two rays are strictly opposite. -/
public def JoinSafe (first last : Sides) : Prop :=
  ∀ clock : Rational, 0 ≤ clock ∧ clock ≤ 1 →
    chord.joinArea first last clock = 0 → chord.joinDot first last clock < 0

private theorem joinArea_affine (first last : Sides) (clock : Rational) :
    chord.joinArea first last clock = chord.joinArea first last 0 +
      clock * (chord.joinArea first last 1 - chord.joinArea first last 0) :=
  chord.areaAt_affine clock _ _ _

set_option genInjectivity false in
/-- The adjacent ray check retains the original obstruction clock and both exact sign tests. -/
public inductive JoinCheck (first last : Sides)
  | safe (verified : chord.JoinSafe first last)
  | unresolvedAt (clock : Rational) (inside : 0 ≤ clock ∧ clock ≤ 1)
      (collinear : chord.joinArea first last clock = 0) (failed : ¬ (chord.joinDot first last clock < 0))

private def checkRoot (first last : Sides) (clock : Rational)
    (different : chord.joinArea first last 0 ≠ chord.joinArea first last 1)
    (zero : chord.joinArea first last 0 +
      clock * (chord.joinArea first last 1 - chord.joinArea first last 0) = 0) : chord.JoinCheck first last :=
  have uniqueness (time : Rational) (collinear : chord.joinArea first last time = 0) : time = clock := by
    have root := (chord.joinArea_affine first last time).symm.trans collinear
    apply mul_right_cancel_of_ne (rise_ne different)
    let base := chord.joinArea first last 0
    let slope := chord.joinArea first last 1 - base
    calc
      time * slope = (base + time * slope) - base := by ring1
      _ = (base + clock * slope) - base := congrArg (fun value => value - base) (root.trans zero.symm)
      _ = _ := by ring1
  if inside : 0 ≤ clock ∧ clock ≤ 1 then
    if opposite : chord.joinDot first last clock < 0 then
      .safe (fun time _ collinear => (uniqueness time collinear).symm ▸ opposite)
    else .unresolvedAt clock inside ((chord.joinArea_affine first last clock).trans zero) opposite
  else .safe (fun time here collinear => (inside (uniqueness time collinear ▸ here)).elim)

/-- Check the sole possible collinear clock, or the two endpoint dot signs for an identically collinear join. -/
public def checkJoin (first last : Sides) : chord.JoinCheck first last :=
  match checkEdgeRoot (chord.joinArea first last 0) (chord.joinArea first last 1) with
  | .crossing clock _ different zero | .outside clock different zero _ =>
    chord.checkRoot first last clock different zero
  | .constant same =>
    have constant (clock : Rational) : chord.joinArea first last clock = chord.joinArea first last 0 := by
      rw [chord.joinArea_affine first last clock, ← same]
      ring1
    if zero : chord.joinArea first last 0 = 0 then
      if old : chord.joinDot first last 0 < 0 then
        if fresh : chord.joinDot first last 1 < 0 then
          .safe (fun clock inside _ => by
            have upper := chord.dotAt_ceiling clock inside (atFinish first) (atStart first) (atFinish last)
            exact upper.trans_lt (Basic.max_lt old fresh))
        else .unresolvedAt 1 (by decide +kernel) (same.symm.trans zero) fresh
      else .unresolvedAt 0 (by decide +kernel) zero old
    else .safe (fun clock _ collinear => (zero ((constant clock).symm.trans collinear)).elim)

private def decideJoinSafe (first last : Sides) : Decidable (chord.JoinSafe first last) :=
  match chord.checkJoin first last with
  | .safe verified => isTrue verified
  | .unresolvedAt clock inside zero failed => isFalse (fun verified => failed (verified clock inside zero))

/-- Two correctly joined directed edges meet only at their named shared endpoint throughout the motion. -/
public theorem adjacent_meet {first last : Sides} (joined : chord.DirectedJoin first last)
    (safe : chord.JoinSafe first last) {clock u v : Rational} (inside : 0 ≤ clock ∧ clock ≤ 1)
    (incoming : 0 ≤ u ∧ u ≤ 1) (outgoing : 0 ≤ v ∧ v ≤ 1)
    (same : chord.edgeAt first clock u = chord.edgeAt last clock v) : u = 1 ∧ v = 0 := by
  let pivot := atFinish first
  let a := chord.pointAt clock (atStart first)
  let p := chord.pointAt clock pivot
  let b := chord.pointAt clock (atFinish last)
  have shared : atStart last = pivot := Fin.ext joined.1.symm
  unfold edgeAt at same
  dsimp only at same
  change
    line a (p - a) u =
      line (chord.pointAt clock (atStart last))
        (b - chord.pointAt clock (atStart last)) v at same
  rw [shared, line_reverse p a u] at same
  have apart : chord.joinArea first last clock ≠ 0 ∨ chord.joinDot first last clock < 0 :=
    if cross : chord.joinArea first last clock = 0 then .inr (safe clock inside cross) else .inl cross
  have zeros := chord.rays_meet_at_center clock pivot (atStart first) (atFinish last)
    apart (Arithmetic.sub_nonneg_direct incoming.2) outgoing.1 same
  have one : u = 1 := by
    calc
      _ = 1 - (1 - u) := by ring1
      _ = 1 - 0 := congrArg (fun value : Rational => 1 - value) zeros.1
      _ = _ := by ring1
  exact ⟨one, zeros.2⟩

/-- The literal original boundary word occurrences, in component and directed path order. -/
public def boundarySlots : List Sides := chord.state.loops.flatMap (fun word => word.1)

/-- A pair is a proper single occurrence, disjoint by label, or joined in one consistent directed order. -/
public def PairReady (first last : Sides) : Prop :=
  (first.val = last.val ∧ (atStart first).val ≠ (atFinish first).val) ∨
    chord.Nonadjacent first last ∨
      (chord.DirectedJoin first last ∧ chord.JoinSafe first last) ∨
        (chord.DirectedJoin last first ∧ chord.JoinSafe last first)

private def decideTurn (first last : Sides) :
    Decidable (chord.DirectedJoin first last ∧ chord.JoinSafe first last) :=
  letI := chord.decideJoin first last
  if joins : chord.DirectedJoin first last then
    match chord.decideJoinSafe first last with
    | .isTrue safe => isTrue ⟨joins, safe⟩
    | .isFalse failedCorner => isFalse (fun pair => failedCorner pair.2)
  else isFalse (fun pair => joins pair.1)

private def decideNonadjacent (first last : Sides) : Decidable (chord.Nonadjacent first last) := by
  unfold Nonadjacent
  dsimp only
  exact inferInstance

private def decidePair (first last : Sides) : Decidable (chord.PairReady first last) :=
  letI := chord.decideNonadjacent first last
  if same : first.val = last.val ∧ (atStart first).val ≠ (atFinish first).val then isTrue (.inl same)
  else if apart : chord.Nonadjacent first last then isTrue (.inr (.inl apart))
  else
    match chord.decideTurn first last with
    | .isTrue forward => isTrue (.inr (.inr (.inl forward)))
    | .isFalse forward =>
      match chord.decideTurn last first with
      | .isTrue backward => isTrue (.inr (.inr (.inr backward)))
      | .isFalse backward =>
        isFalse (fun proof => proof.elim same (fun rest => rest.elim apart (fun turns => turns.elim forward backward)))

namespace Motion

variable {chord} {sides : chord.SidePath} (moved : chord.Motion sides)

set_option genInjectivity false in
/-- One checked moving boundary retains its exact words, local joins, and nonadjacent separation. -/
public structure ClosedBoundary where
  /-- The original directed words contain each original slot exactly once. -/
  inventory : List.Perm (List.ofFn (fun side : Sides => side)) chord.boundarySlots
  /-- Every touching pair has an exact consistent neighbor or is the same proper occurrence. -/
  pairs : ∀ first last, chord.PairReady first last
  /-- Nonadjacent original occurrences retain the already accepted swept separation. -/
  separation : moved.BoundaryCertificate

namespace ClosedBoundary

variable {moved} (saved : moved.ClosedBoundary)

include saved in
/-- Distinct original occurrences can meet only at the common vertex of a properly directed join. -/
public theorem meet (first last : Sides) (distinct : first ≠ last) {clock u v : Rational}
    (inside : 0 ≤ clock ∧ clock ≤ 1) (firstInside : 0 ≤ u ∧ u ≤ 1) (lastInside : 0 ≤ v ∧ v ≤ 1)
    (coincide : chord.edgeAt first clock u = chord.edgeAt last clock v) :
    (chord.DirectedJoin first last ∧ u = 1 ∧ v = 0) ∨
      (chord.DirectedJoin last first ∧ v = 1 ∧ u = 0) := by
  rcases saved.pairs first last with same | apart | forward | backward
  · exact (distinct (Fin.ext same.1)).elim
  · exact (saved.separation.disjoint first last apart inside firstInside lastInside coincide).elim
  · exact .inl ⟨forward.1, chord.adjacent_meet forward.1 forward.2 inside firstInside lastInside coincide⟩
  · exact .inr ⟨backward.1, chord.adjacent_meet backward.1 backward.2 inside lastInside firstInside coincide.symm⟩

include saved in
/-- Every original boundary occurrence has physically distinct endpoints at every clock. -/
public theorem endpoints_ne (first : Sides) (clock : Rational) (inside : 0 ≤ clock ∧ clock ≤ 1) :
    chord.pointAt clock (atStart first) ≠ chord.pointAt clock (atFinish first) := by
  have proper : (atStart first).val ≠ (atFinish first).val := by
    rcases saved.pairs first first with same | apart | forward | backward
    · exact same.2
    · exact (apart.1 rfl).elim
    · exact forward.1.2.1
    · exact backward.1.2.1
  have occurs := (Permutation.mem_iff saved.inventory first).mp
    (Permutation.ofFn_mem (fun edge : Sides => edge) first)
  unfold boundarySlots at occurs
  rcases Flatten.mem_flatMap.mp occurs with ⟨loop, _, firstOn⟩
  have endMember : atFinish first ∈ loop.1.map atFinish := Map.mem_map.mpr ⟨first, firstOn, rfl⟩
  have startMember := (Permutation.mem_iff loop.2.2.closed_endpointPerm (atFinish first)).mpr endMember
  rcases Map.mem_map.mp startMember with ⟨next, _, shares⟩
  have different : first ≠ next := fun equal =>
    proper (congrArg Fin.val ((congrArg atStart equal).trans shares))
  intro equal
  have same : chord.edgeAt first clock 0 = chord.edgeAt next clock 0 := by
    unfold edgeAt
    dsimp only
    rw [line_zero, line_zero]
    change chord.pointAt clock (atStart first) = chord.pointAt clock (atStart next)
    rw [shares]
    exact equal
  have unit : (0 : Rational) ≤ 0 ∧ (0 : Rational) ≤ 1 := by decide +kernel
  rcases saved.meet first next different inside unit unit same with label | label
  · exact (by decide +kernel : ¬ (0 : Rational) = 1) label.2.1
  · exact (by decide +kernel : ¬ (0 : Rational) = 1) label.2.1

end ClosedBoundary

set_option genInjectivity false in
/-- The remaining boundary checks retain their exact occurrence obstruction or the entire accepted boundary. -/
public inductive ClosedBoundaryCheck
  | ready (saved : moved.ClosedBoundary)
  | inventoryUnresolved (obstruction : Permutation.Invalid (List.ofFn (fun side : Sides => side)) chord.boundarySlots)
  | pairUnresolved (first last : Sides) (obstruction : ¬chord.PairReady first last)

/-- Complete the original moving boundary without recomputing already accepted nonadjacent separation. -/
public def checkClosedBoundary (separation : moved.BoundaryCertificate) : moved.ClosedBoundaryCheck :=
  letI : DecidableEq Sides := fun first last =>
    if same : first.val = last.val then isTrue (Fin.ext same)
    else isFalse (fun equal => same (congrArg Fin.val equal))
  match Permutation.certify (List.ofFn (fun side : Sides => side)) chord.boundarySlots with
  | .error obstruction => .inventoryUnresolved obstruction
  | .ok exactWords =>
    let count := chord.state.owner.boundary.length
    let tests (index : Fin (count * count)) := chord.PairReady (Code.left index) (Code.right index)
    letI (index : Fin (count * count)) : Decidable (tests index) :=
      chord.decidePair (Code.left index) (Code.right index)
    match Check.check tests with
    | .invalid index failure => .pairUnresolved (Code.left index) (Code.right index) failure
    | .valid allPairs => by
      have pairwise (first last : Sides) : chord.PairReady first last := by
        have checked := allPairs (Code.encodePair (first, last))
        change chord.PairReady _ _ at checked
        rwa [Code.left_encode (first, last), Code.right_encode (first, last)] at checked
      exact .ready ⟨exactWords.permutation, pairwise, separation⟩

end Motion

end OriginalChord

end Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.ContactArc.PivotCut.KeptWall.WallTrace
