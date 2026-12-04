module

public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.TrimEndpoint.PolygonTangent
public import Purelib.Geometry.Rational.Plane.Turn.Lifted.Sum
import Purelib.Geometry.Rational.Plane.Turn.Lifted.Sum.Reindex
public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Loop.TangentHalfPlane
import Purelib.Data.Fin.Cyclic.Predecessor
import Purelib.Tactic.Ring

/-! # Exact lifted winding of shared original ambient trim tangents and projected chords -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.ChartArc.ClosedBank

open Purelib.Data.Fin (Bijection)
open Purelib.Data.Fin.Bijection (Orbit)
open Purelib.Data.Gaussian
open Basic (Canonical)
open Purelib.Data.Fin.Cyclic.Predecessor (cyclicBijection cyclicBijection_forward cyclicPredecessor_successor)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational.Box.Boundary.Curve (Axis)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh (orientedValue)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Rational.Plane.Turn (Lifted)
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Polynomial.Multivariate (Sparse)

variable {equation trim : Sparse Rational 3} {count : Nat} {bank : Fin count → ChartArc equation trim}
variable {attempts : FaceAttempts bank} (closed : ClosedBank attempts) {start : Fin count}
variable (orbit : Orbit closed.permutation start)
variable (chords : closed.ChordReadings orbit)
variable (forward : ∀ position, closed.ChordForward orbit position (chords.get position).val)

/-- A unit rational plane specifies the original signed lift parameter. -/
private theorem unitPositive : (0 : Rational) < 1 := by decide +kernel

/-- The next original directed chord also advances in this original exit's identical common wall clock. -/
private theorem next_forward (position : Fin orbit.length)
    (advance : closed.ChordForward orbit (orbit.nextIndex position) (chords.get (orbit.nextIndex position)).val) :
    0 < (bank (orbit.node position)).exit.signedClock (chords.get (orbit.nextIndex position)).val :=
  ((closed.cycleJoin orbit position).signedClock_eq _).symm ▸ advance.1

/-- The projected directed polygon corner uses the original strict physical wall clock. -/
public def chordCornerTurn (position : Fin orbit.length) : Lifted (1 : Rational) :=
  let endpoint := (bank (orbit.node position)).exit
  (portComparison endpoint.planarClock endpoint.clockAscending (chords.get position).val
    (chords.get (orbit.nextIndex position)).val (forward position).2
    (closed.next_forward orbit chords position (forward (orbit.nextIndex position)))).val.traversal.turn

/-- The signed affine corner total follows the actual original directed chord occurrences. -/
public def chordTurn : Lifted (1 : Rational) :=
  Lifted.sum unitPositive (closed.chordCornerTurn orbit chords forward) (List.ofFn fun position => position)

/-- The directed chord total is the exact lifted sum on the owned original cyclic positions. -/
public theorem chordTurn_eq_sum :
    closed.chordTurn orbit chords forward =
      Lifted.sum (by decide +kernel) (closed.chordCornerTurn orbit chords forward)
        (List.ofFn fun position => position) :=
  (rfl)

variable {depth : Nat} (walls : closed.WallReadings orbit depth)

/-- The original local tangent variation uses the strict incoming clock of its retained chart. -/
public def tangentArcTurn (position : Fin orbit.length) : Lifted (1 : Rational) :=
  let endpoint := (bank (orbit.node position)).entry
  let half := closed.arcHalfPlane orbit walls position (chords.get position).val (forward position)
  (portComparison endpoint.planarClock endpoint.clockAscending
    (closed.wallTangent orbit walls (orbit.previousIndex position))
    (closed.wallTangent orbit walls position) half.1 half.2.2).val.traversal.turn

/-- The retained tangent arc uses the two original wall rays in its original incoming half-plane. -/
public theorem tangentArcTurn_read (position : Fin orbit.length) :
    let endpoint := (bank (orbit.node position)).entry
    let half := closed.arcHalfPlane orbit walls position (chords.get position).val (forward position)
    closed.tangentArcTurn orbit chords forward walls position =
      (portComparison endpoint.planarClock endpoint.clockAscending
        (closed.wallTangent orbit walls (orbit.previousIndex position))
        (closed.wallTangent orbit walls position) half.1 half.2.2).val.traversal.turn := (rfl)

/-- The original signed ambient tangent lift around the closed chart orbit. -/
public def tangentTurn : Lifted (1 : Rational) :=
  Lifted.sum unitPositive (closed.tangentArcTurn orbit chords forward walls) (List.ofFn fun position => position)

/-- Read the exact tangent lift as the sum over the original chart orbit order. -/
public theorem tangentTurn_read :
    closed.tangentTurn orbit chords forward walls =
      Lifted.sum (by decide +kernel) (closed.tangentArcTurn orbit chords forward walls)
        (List.ofFn fun position => position) := (rfl)

/-- Turn from the original entry's retained tangent ray to this original chord. -/
private def entryConnector (position : Fin orbit.length) : Lifted (1 : Rational) :=
  let endpoint := (bank (orbit.node position)).entry
  let half := closed.arcHalfPlane orbit walls position (chords.get position).val (forward position)
  (portComparison endpoint.planarClock endpoint.clockAscending
    (closed.wallTangent orbit walls (orbit.previousIndex position)) (chords.get position).val
    half.1 half.2.1).val.traversal.turn

/-- Turn from this original chord to its retained outgoing tangent ray. -/
private def exitConnector (position : Fin orbit.length) : Lifted (1 : Rational) :=
  let endpoint := (bank (orbit.node position)).entry
  let half := closed.arcHalfPlane orbit walls position (chords.get position).val (forward position)
  (portComparison endpoint.planarClock endpoint.clockAscending (chords.get position).val
    (closed.wallTangent orbit walls position) half.2.1 half.2.2).val.traversal.turn

/-- Factoring the same original arc tangent variation through its chord preserves its exact lifted turn. -/
private theorem tangentArc_eq (position : Fin orbit.length) :
    closed.tangentArcTurn orbit chords forward walls position =
      Lifted.compose (closed.entryConnector orbit chords forward walls position)
        (closed.exitConnector orbit chords forward walls position) := by
  let endpoint := (bank (orbit.node position)).entry
  let half := closed.arcHalfPlane orbit walls position (chords.get position).val (forward position)
  exact (portComparison_compose endpoint.planarClock endpoint.clockAscending
    (closed.wallTangent orbit walls (orbit.previousIndex position)) (chords.get position).val
    (closed.wallTangent orbit walls position) half.1 half.2.1 half.2.2).symm

/-- The identical original two connectors rebuild the actual directed polygon corner. -/
private theorem chordCorner_eq (position : Fin orbit.length) :
    closed.chordCornerTurn orbit chords forward position =
      Lifted.compose (closed.exitConnector orbit chords forward walls position)
        (closed.entryConnector orbit chords forward walls (orbit.nextIndex position)) := by
  let next := orbit.nextIndex position
  let here := (bank (orbit.node position)).entry
  let after := (bank (orbit.node next)).entry
  let endpoint := (bank (orbit.node position)).exit
  let first := (chords.get position).val
  let last := (chords.get next).val
  let ray := closed.wallTangent orbit walls position
  let shared := closed.wallHalfPlane orbit walls position first last (forward position) (forward next)
  let left := closed.arcHalfPlane orbit walls position first (forward position)
  let right := closed.arcHalfPlane orbit walls next last (forward next)
  have previous : orbit.previousIndex next = position := cyclicPredecessor_successor orbit.positive position
  have same := congrArg (closed.wallTangent orbit walls) previous.symm
  have lead := portComparison_turn_eq endpoint.planarClock here.planarClock
    endpoint.clockAscending here.clockAscending (a := first) (b := ray) rfl rfl
    shared.1 shared.2.1 left.2.1 left.2.2
  have follow := portComparison_turn_eq endpoint.planarClock after.planarClock
    endpoint.clockAscending after.clockAscending (a := ray) (b := last) same rfl
    shared.2.1 shared.2.2 right.1 right.2.1
  exact (portComparison_compose endpoint.planarClock endpoint.clockAscending
    first ray last shared.1 shared.2.1 shared.2.2).symm.trans (congrArg₂ Lifted.compose lead follow)

/-- The original rational wall-tangent lift is exactly the directed polygon chord lift.

The original chart half-planes first insert a chord into each smooth
tangent transition. The shared physical face half-planes then attach
those same connectors at consecutive projected polygon corners.
-/
public theorem tangentTurn_eq_chordTurn :
    closed.tangentTurn orbit chords forward walls = closed.chordTurn orbit chords forward := by
  exact Lifted.sum_reconnect unitPositive (cyclicBijection orbit.positive)
    (closed.entryConnector orbit chords forward walls) (closed.exitConnector orbit chords forward walls)
    (closed.tangentArcTurn orbit chords forward walls) (closed.chordCornerTurn orbit chords forward)
    (closed.tangentArc_eq orbit chords forward walls) (fun position => by
      rw [cyclicBijection_forward]
      exact closed.chordCorner_eq orbit chords forward walls position)

/-- Any two finite original rational wall observations yield the same complete tangent winding. -/
public theorem tangentTurn_depth_eq {nextDepth : Nat} (other : closed.WallReadings orbit nextDepth) :
    closed.tangentTurn orbit chords forward walls = closed.tangentTurn orbit chords forward other :=
  (closed.tangentTurn_eq_chordTurn orbit chords forward walls).trans
    (closed.tangentTurn_eq_chordTurn orbit chords forward other).symm

/-- Convert the signed ambient boundary lift to the positive chart orientation of the retained planar polygon. -/
public def normalizeTurn (turn : Lifted (1 : Rational)) : Lifted (1 : Rational) :=
  if (bank start).projectionFrame.2 then turn else turn.inverse

/-- The original projection frame selects the signed orientation of the exact lift. -/
public theorem normalizeTurn_read (turn : Lifted (1 : Rational)) :
    normalizeTurn (bank := bank) (start := start) turn =
      (if (bank start).projectionFrame.2 then turn else turn.inverse) := (rfl)

/-- The equality of the two complete winding lifts is preserved when the original graph normal reverses. -/
public theorem normalizedTangentTurn_eq_chordTurn :
    normalizeTurn (bank := bank) (start := start) (closed.tangentTurn orbit chords forward walls) =
      normalizeTurn (bank := bank) (start := start) (closed.chordTurn orbit chords forward) :=
  congrArg (normalizeTurn (bank := bank) (start := start))
    (closed.tangentTurn_eq_chordTurn orbit chords forward walls)

/-- Carry normal orientation through the exact sum of original signed corner turns. -/
public theorem normalizeTurn_sum (values : Fin orbit.length → Lifted (1 : Rational)) :
    let indices := List.ofFn fun position : Fin orbit.length => position
    Lifted.sum (by decide +kernel) (fun position => normalizeTurn (bank := bank) (start := start) (values position))
      indices = normalizeTurn (bank := bank) (start := start) (Lifted.sum (by decide +kernel) values indices) := by
  let indices := List.ofFn fun position : Fin orbit.length => position
  let normalize := normalizeTurn (bank := bank) (start := start)
  by_cases positive : (bank start).projectionFrame.2 = true
  · have constant (turn : Lifted (1 : Rational)) : normalize turn = turn := by
      unfold normalize normalizeTurn
      rw [positive]
      exact ite_eq_left rfl
    exact (Lifted.sum_congr unitPositive indices _ values (fun position _ => constant (values position))).trans
      ((constant (Lifted.sum unitPositive values indices)).symm)
  · have opposite (turn : Lifted (1 : Rational)) : normalize turn = turn.inverse := by
      unfold normalize normalizeTurn
      exact ite_eq_right positive
    exact (Lifted.sum_congr unitPositive indices _ (fun position => (values position).inverse)
      (fun position _ => opposite (values position))).trans
      ((Lifted.inverse_sum unitPositive values indices).symm.trans
        (opposite (Lifted.sum unitPositive values indices)).symm)

/-- The exact displacement of one edge in the retained normalized planar polygon. -/
public def keptChord (position : Fin orbit.length) : Canonical :=
  let entry := closed.keptVertex orbit position
  let exit := closed.keptVertex orbit (orbit.nextIndex position)
  ⟨exit.x - entry.x, exit.y - entry.y⟩

/-- The kept chord reads the displacement between its two consecutive actual polygon vertices. -/
public theorem keptChord_eq (position : Fin orbit.length) :
    let first := closed.keptVertex orbit position
    let last := closed.keptVertex orbit (orbit.nextIndex position)
    closed.keptChord orbit position = ⟨last.x - first.x, last.y - first.y⟩ := (rfl)

/-- A positive graph normal uses the same actual original directed chord. -/
public theorem keptChord_forward (position : Fin orbit.length)
    (positive : (bank start).projectionFrame.2 = true) :
    closed.keptChord orbit position = (chords.get position).val := by
  have vertices := closed.keptVertex_forward orbit position positive
  unfold keptChord
  dsimp only
  rw [vertices.1, vertices.2, (chords.get position).property, closed.chord_eq]

/-- A negative graph normal reverses the same actual original directed chord at its retained position. -/
public theorem keptChord_reverse (position : Fin orbit.length)
    (negative : (bank start).projectionFrame.2 = false) :
    closed.keptChord orbit position = -(chords.get (closed.reversePosition orbit position)).val := by
  let original := closed.reversePosition orbit position
  have vertices := closed.keptVertex_reverse orbit position negative
  have saved : (chords.get original).val = closed.chord orbit original := (chords.get original).property
  unfold keptChord
  dsimp only
  rw [vertices.1, vertices.2, saved, closed.chord_eq]
  apply Basic.ext
  · change (closed.entryVertex orbit original).x - (closed.exitVertex orbit original).x =
      -((closed.exitVertex orbit original).x - (closed.entryVertex orbit original).x)
    ring1
  · change (closed.entryVertex orbit original).y - (closed.exitVertex orbit original).y =
      -((closed.exitVertex orbit original).y - (closed.entryVertex orbit original).y)
    ring1

/-- The original signed corner attending each normalized polygon corner is an exact finite permutation. -/
public def keptCornerPermutation : Bijection orbit.length orbit.length :=
  if (bank start).projectionFrame.2 then Bijection.identity orbit.length
  else
    let turn : Bijection orbit.length orbit.length :=
      ⟨closed.reversePosition orbit, closed.reversePosition orbit,
        closed.reversePosition_involutive orbit, closed.reversePosition_involutive orbit⟩
    turn.comp (cyclicBijection orbit.positive)

/-- Positive normal retains the same original corner positions. -/
public theorem keptCornerPermutation_forward (position : Fin orbit.length)
    (positive : (bank start).projectionFrame.2 = true) :
    (closed.keptCornerPermutation orbit).forward position = position := by
  unfold keptCornerPermutation
  rw [positive]
  exact Bijection.identity_forward orbit.length position

/-- Negative normal retains the corresponding opposite-order original corner positions. -/
public theorem keptCornerPermutation_reverse (position : Fin orbit.length)
    (negative : (bank start).projectionFrame.2 = false) :
    (closed.keptCornerPermutation orbit).forward position =
      closed.reversePosition orbit (orbit.nextIndex position) := by
  unfold keptCornerPermutation
  rw [negative, ite_eq_right (by decide +kernel : (false : Bool) ≠ true),
    Bijection.comp_forward, cyclicBijection_forward]
  rfl

set_option genInjectivity false in
/-- A normalized polygon corner retains both actual strict rays and its original comparison value. -/
public structure KeptCorner (position : Fin orbit.length) where
  /-- The projected coordinate of the same original physical wall. -/
  axis : Axis
  /-- The actual directed sign in the planar kept orientation. -/
  ascending : Bool
  /-- The first kept chord advances strictly in this original half-plane. -/
  firstPositive : 0 < orientedValue ascending (axis.read (closed.keptChord orbit position))
  /-- The next actual kept chord advances in the same original half-plane. -/
  lastPositive : 0 < orientedValue ascending (axis.read (closed.keptChord orbit (orbit.nextIndex position)))
  /-- The two actual affine scans read the correct original corner lift in positive planar orientation. -/
  turn_eq :
    (portComparison axis ascending (closed.keptChord orbit position)
      (closed.keptChord orbit (orbit.nextIndex position)) firstPositive lastPositive).val.traversal.turn =
    normalizeTurn (bank := bank) (start := start)
      (closed.chordCornerTurn orbit chords forward ((closed.keptCornerPermutation orbit).forward position))

namespace KeptCorner

variable {closed orbit chords forward} {position : Fin orbit.length}

/-- Read the strict original affine scan of the two actual kept velocities. -/
public def scan (corner : closed.KeptCorner orbit chords forward position) :
    let first := closed.keptChord orbit position
    let last := closed.keptChord orbit (orbit.nextIndex position)
    Comparison (Comparison.raySegment (⟨first.re, first.im⟩ : Pair Rational 1) ⟨last.re, last.im⟩) 1 :=
  (portComparison corner.axis corner.ascending (closed.keptChord orbit position)
    (closed.keptChord orbit (orbit.nextIndex position)) corner.firstPositive corner.lastPositive).val

/-- The retained affine scan reads the same normalized original signed corner. -/
public theorem scan_turn (corner : closed.KeptCorner orbit chords forward position) :
    corner.scan.traversal.turn = normalizeTurn (bank := bank) (start := start)
      (closed.chordCornerTurn orbit chords forward ((closed.keptCornerPermutation orbit).forward position)) :=
  corner.turn_eq

end KeptCorner

/-- Orient the actual projected chord corner while retaining its original signed comparison.

The positive surface orientation retains the same rays. The negative
orientation reads both opposite rays in the reversed chronological order
and uses the proved inverse affine scan.
-/
public def keptCorner (position : Fin orbit.length) : closed.KeptCorner orbit chords forward position := by
  let next := orbit.nextIndex position
  let first := closed.keptChord orbit position
  let last := closed.keptChord orbit next
  let sign := (bank start).projectionFrame.2
  if positive : sign = true then
    let endpoint := (bank (orbit.node position)).exit
    have firstOriginal := (forward position).2
    have lastOriginal := closed.next_forward orbit chords position (forward next)
    have firstEq := closed.keptChord_forward orbit chords position positive
    have lastEq := closed.keptChord_forward orbit chords next positive
    have firstPos : 0 < endpoint.signedClock first := (congrArg (fun ray => 0 < endpoint.signedClock ray) firstEq).mpr
      firstOriginal
    have lastPos : 0 < endpoint.signedClock last := (congrArg (fun ray => 0 < endpoint.signedClock ray) lastEq).mpr
      lastOriginal
    refine ⟨endpoint.planarClock, endpoint.clockAscending, firstPos, lastPos, ?_⟩
    rw [closed.keptCornerPermutation_forward orbit position positive]
    unfold normalizeTurn
    rw [show (bank start).projectionFrame.2 = true from positive]
    exact portComparison_turn_eq _ _ _ _ firstEq lastEq firstPos lastPos firstOriginal lastOriginal
  else
    have negative : (bank start).projectionFrame.2 = false := by
      change sign = false
      cases read : sign
      · rfl
      · exact (positive read).elim
    let original := closed.reversePosition orbit next
    let following := orbit.nextIndex original
    let endpoint := (bank (orbit.node original)).exit
    let before := (chords.get original).val
    let after := (chords.get following).val
    have afterOriginal : following = closed.reversePosition orbit position := by
      change orbit.nextIndex (closed.reversePosition orbit (orbit.nextIndex position)) = _
      rw [closed.reversePosition_next orbit position, orbit.next_previousIndex]
    have firstEq : first = -after := (closed.keptChord_reverse orbit chords position negative).trans
      (congrArg (fun index => -(chords.get index).val) afterOriginal.symm)
    have lastEq : last = -before := closed.keptChord_reverse orbit chords next negative
    have beforePos := (forward original).2
    have afterPos := closed.next_forward orbit chords original (forward following)
    let enters := endpoint.clockAscending
    let axis := endpoint.planarClock
    have negFirst := portComparison_neg_pos axis enters after afterPos
    have negLast := portComparison_neg_pos axis enters before beforePos
    have firstPos : 0 < orientedValue (!enters) (axis.read first) :=
      (congrArg (fun ray => 0 < orientedValue (!enters) (axis.read ray)) firstEq).mpr negFirst
    have lastPos : 0 < orientedValue (!enters) (axis.read last) :=
      (congrArg (fun ray => 0 < orientedValue (!enters) (axis.read ray)) lastEq).mpr negLast
    refine ⟨axis, !enters, firstPos, lastPos, ?_⟩
    rw [closed.keptCornerPermutation_reverse orbit position negative]
    unfold normalizeTurn
    rw [negative, ite_eq_right (by decide +kernel : (false : Bool) ≠ true)]
    exact (portComparison_turn_eq axis axis (!enters) (!enters) firstEq lastEq firstPos lastPos negFirst negLast).trans
      (portComparison_reverse_neg axis enters before after beforePos afterPos)

end Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.ChartArc.ClosedBank
