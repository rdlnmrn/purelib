module

public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Endpoint.Cycle
public import Purelib.Geometry.Rational.Polygon.Vertical.Winding
import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Orientation
import Purelib.Data.Rat.Interval.Bisection
import Purelib.Data.Bool.Decide
import Purelib.Data.Fin.Cyclic.Predecessor
import Purelib.Data.List.OfFn.Basic
import Purelib.Tactic.QuotientFreeOmega

/-! # Affine polygons of checked original implicit trim cycles -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.FaceEndpoint

open Purelib.Data.Bool
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval.Bisection (midpoint lower_le_midpoint midpoint_le_upper)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate (Sparse)

variable {equation trim : Sparse Rational 3} {box nextBox : Box} {normal nextNormal : Fin 3}
variable {patch : Patch equation box normal} {nextPatch : Patch equation nextBox nextNormal}
variable {exit : FaceEndpoint patch trim} {entry : FaceEndpoint nextPatch trim}

namespace Join

variable (joined : Join exit entry)

/-- The rational connector uses the exact midpoint of the retained common transverse enclosure. -/
public def parameter : Rational := midpoint joined.span

/-- The same connector parameter stays in both retained original transverse brackets. -/
public theorem parameter_in_brackets :
    exit.span.Contains joined.parameter ∧ entry.span.Contains joined.parameter := by
  have lower := lower_le_midpoint joined.span
  have upper := midpoint_le_upper joined.span
  have refine := joined.refines
  exact ⟨⟨refine.1.1.trans lower, upper.trans refine.1.2⟩, ⟨refine.2.1.trans lower, upper.trans refine.2.2⟩⟩

/-- Reading a parameter in an original endpoint bracket stays on that endpoint's physical wall. -/
private theorem point_on_face {box : Box} {normal : Fin 3} {patch : Patch equation box normal}
    (endpoint : FaceEndpoint patch trim) {time : Rational} (inside : endpoint.span.Contains time) :
    endpoint.face.Contains (endpoint.fiber.point time) := by
  have inAxis := endpoint.bracket.in_axis
  exact (box.face_contains_iff endpoint.clock endpoint.upper _).mpr
    ⟨endpoint.fiber.point_inside ⟨inAxis.1.trans inside.1, inside.2.trans inAxis.2⟩,
      (endpoint.fiber.point_transverse time _ endpoint.clock_ne_trim).trans endpoint.clock_eq⟩

/-- The two rational lifts of the projected connector use their respective actual original physical walls. -/
public theorem parameter_on_faces :
    exit.face.Contains (exit.fiber.point joined.parameter) ∧
      entry.face.Contains (entry.fiber.point joined.parameter) :=
  ⟨point_on_face exit joined.parameter_in_brackets.1, point_on_face entry joined.parameter_in_brackets.2⟩

/-- The connector projected from the original directed departure. -/
public def projectedExit : Point Rational := patch.project (exit.fiber.point joined.parameter)

/-- The connector projected from the original directed arrival. -/
public def projectedEntry : Point Rational := nextPatch.project (entry.fiber.point joined.parameter)

/-- Evaluate the original departure graph fiber at the shared transverse midpoint and bounded height depth. -/
public def sample (depth : Nat) : exit.slice.Reading joined.parameter :=
  let this := joined.parameter_in_brackets.1
  let whole := exit.bracket.in_axis
  exit.slice.read joined.parameter ⟨whole.1.trans this.1, this.2.trans whole.2⟩ depth

/-- The original rational observation belongs to both actual physical faces of its retained join. -/
public theorem sample_on_faces (depth : Nat) :
    exit.face.Contains (joined.sample depth).point ∧ entry.face.Contains (joined.sample depth).point :=
  let before := exit.reading_on_face (joined.sample depth)
  ⟨before, joined.wall.inside_entry before⟩

/-- The actual height observation projects to the same rational connector of the outgoing chord. -/
public theorem sample_projectedExit (depth : Nat) :
    patch.project (joined.sample depth).point = joined.projectedExit := by
  let reading := joined.sample depth
  apply Point.ext
  · exact exit.slice.height_transverse joined.parameter reading.inside reading.height.interval.lower
      (graphAxes normal).t (graphAxes_distinct normal).2.1
  · exact exit.slice.height_transverse joined.parameter reading.inside reading.height.interval.lower
      (graphAxes normal).r (graphAxes_distinct normal).2.2

/-- The same rational wall parameter gives identical ambient coordinates outside the solving height. -/
private theorem coordinate_eq (coordinate : Fin 3) (offHeight : coordinate ≠ normal) :
    exit.fiber.point joined.parameter coordinate = entry.fiber.point joined.parameter coordinate := by
  if along : coordinate = exit.fiber.direction then
    have arriving := along.trans joined.wall.trim_eq
    exact (congrArg (exit.fiber.point joined.parameter) along).trans
      ((exit.fiber.point_direction _).trans
        ((entry.fiber.point_direction _).symm.trans (congrArg (entry.fiber.point joined.parameter) arriving.symm)))
  else
    have fixed := exit.eq_clock_of_off_axes coordinate along offHeight
    have keyAxis := congrArg Prod.fst joined.wall.key_eq
    have arriving := fixed.trans keyAxis
    have firstRead := (box.face_contains_iff exit.clock exit.upper _).mp joined.parameter_on_faces.1
    have lastRead := (nextBox.face_contains_iff entry.clock entry.upper _).mp joined.parameter_on_faces.2
    exact (congrArg (exit.fiber.point joined.parameter) fixed).trans
      (firstRead.2.trans ((congrArg Prod.snd joined.wall.key_eq).trans
        (lastRead.2.symm.trans (congrArg (entry.fiber.point joined.parameter) arriving.symm))))

/-- The two original projected endpoints give the identical rational connector in their common cyclic axes. -/
public theorem projected_eq : joined.projectedExit = joined.projectedEntry := by
  apply Point.ext
  · exact (joined.coordinate_eq (graphAxes normal).t (graphAxes_distinct normal).2.1).trans
      (congrArg (entry.fiber.point joined.parameter) (congrArg (fun axis => (graphAxes axis).t) joined.wall.normal_eq))
  · exact (joined.coordinate_eq (graphAxes normal).r (graphAxes_distinct normal).2.2).trans
      (congrArg (entry.fiber.point joined.parameter) (congrArg (fun axis => (graphAxes axis).r) joined.wall.normal_eq))

/-- The common projected connector lies in both actual original graph bases. -/
public theorem projected_inside : patch.Contains joined.projectedExit ∧ nextPatch.Contains joined.projectedEntry :=
  ⟨patch.project_inside ((box.face_contains_iff exit.clock exit.upper _).mp joined.parameter_on_faces.1).1,
    nextPatch.project_inside ((nextBox.face_contains_iff entry.clock entry.upper _).mp joined.parameter_on_faces.2).1⟩

include joined in
/-- The original normal orientation is the same on both retained charts of a shared physical wall. -/
public theorem normalPositive_eq :
    Orientation.positive patch.orientation = Orientation.positive nextPatch.orientation := by
  let source := exit.fiber.point joined.parameter
  have actual := joined.parameter_on_faces.1
  have first := (box.face_contains_iff exit.clock exit.upper source).mp actual
  have last := (nextBox.face_contains_iff entry.clock entry.upper source).mp (joined.wall.inside_entry actual)
  have firstSign := Orientation.positive_iff patch.orientation
    ((patch.tests.secants normal).derivative_contains first.1)
  have lastSign := Orientation.positive_iff nextPatch.orientation
    ((nextPatch.tests.secants nextNormal).derivative_contains last.1)
  have value := congrArg (fun axis => (equation.coordinateDerivative axis).eval source) joined.wall.normal_eq
  rw [← value] at lastSign
  exact Decide.eq_of_true_iff (firstSign.trans lastSign.symm)

end Join
end Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.FaceEndpoint

namespace Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.ChartArc

open Purelib.Data.Fin.Bijection (iterateForward Orbit)
open Purelib.Data.Fin.Cyclic.Predecessor (cyclicPredecessor cyclicPredecessor_successor)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational.Polygon.Vertical (Region)
open Purelib.Polynomial.Multivariate (Sparse)

variable {equation trim : Sparse Rational 3} {count : Nat} {bank : Fin count → ChartArc equation trim}
variable {attempts : FaceAttempts bank}

/-- An original arc projects in its cyclic graph axes and records the actual normal polarity. -/
@[expose] public def projectionFrame (arc : ChartArc equation trim) : Fin 3 × Bool :=
  (arc.normal, Orientation.positive arc.patch.orientation)

namespace ClosedBank

variable (closed : ClosedBank attempts) {start : Fin count} (orbit : Orbit closed.permutation start)

/-- Every original indexed arc in the closed component uses the starting chart's axes and normal sign. -/
public theorem projectionFrame_eq (position : Fin orbit.length) :
    (bank (orbit.node position)).projectionFrame = (bank start).projectionFrame := by
  have stable (steps : Nat) : (bank (iterateForward closed.permutation steps start)).projectionFrame =
      (bank start).projectionFrame := by
    induction steps with
    | zero => rfl
    | succ steps earlier =>
      let joined := closed.join (iterateForward closed.permutation steps start)
      exact (Prod.ext joined.wall.normal_eq joined.normalPositive_eq).symm.trans earlier
  rw [orbit.node_eq]
  exact stable position.val

/-- The outgoing vertex uses the original directed exit and the next arc's retained shared wall. -/
public def exitVertex (position : Fin orbit.length) : Point Rational := (closed.cycleJoin orbit position).projectedExit

/-- The incoming vertex uses the original directed entry and the preceding arc's retained shared wall. -/
public def entryVertex (position : Fin orbit.length) : Point Rational :=
  (closed.cycleJoin orbit (orbit.previousIndex position)).projectedEntry

/-- Every actual directed chord has both rational endpoints in the base of its original chart. -/
public theorem vertices_inside (position : Fin orbit.length) :
    (bank (orbit.node position)).patch.Contains (closed.entryVertex orbit position) ∧
      (bank (orbit.node position)).patch.Contains (closed.exitVertex orbit position) := by
  constructor
  · have inside := (closed.cycleJoin orbit (orbit.previousIndex position)).projected_inside.2
    change (bank (orbit.node (orbit.nextIndex (orbit.previousIndex position)))).patch.Contains
      (closed.entryVertex orbit position) at inside
    rw [orbit.next_previousIndex] at inside
    exact inside
  · exact (closed.cycleJoin orbit position).projected_inside.1

/-- Successive chords meet at the identical projected connector on the actual common wall. -/
public theorem exit_eq_next_entry (position : Fin orbit.length) :
    closed.exitVertex orbit position = closed.entryVertex orbit (orbit.nextIndex position) := by
  have predecessor : orbit.previousIndex (orbit.nextIndex position) = position :=
    cyclicPredecessor_successor orbit.positive position
  unfold exitVertex entryVertex
  rw [predecessor]
  exact (closed.cycleJoin orbit position).projected_eq

/-- The original directed polygon visits the exact retained entry of each original arc in cyclic order. -/
public def directedPolygon : List (Point Rational) := List.ofFn (closed.entryVertex orbit)

/-- Reverse the retained cyclic coordinate about its original zero anchor. -/
public def reversePosition (position : Fin orbit.length) : Fin orbit.length :=
  if anchor : position.val = 0 then position
  else ⟨orbit.length - position.val, by omega0⟩

/-- Reversing the original cyclic coordinate twice recovers that same occurrence. -/
public theorem reversePosition_involutive (position : Fin orbit.length) :
    closed.reversePosition orbit (closed.reversePosition orbit position) = position := by
  have within := position.isLt
  have remainder : orbit.length - position.val ≠ 0 := by omega0
  unfold reversePosition
  by_cases anchor : position.val = 0
  · rw [dite_eq_left anchor, dite_eq_left anchor]
  · rw [dite_eq_right anchor, dite_eq_right (show (⟨orbit.length - position.val, by omega0⟩ :
      Fin orbit.length).val ≠ 0 from remainder)]
    apply Fin.ext
    dsimp only
    omega0

/-- Reversing a cyclic advance gives the original retreat, including at the anchored wrap. -/
public theorem reversePosition_next (position : Fin orbit.length) :
    closed.reversePosition orbit (orbit.nextIndex position) =
      orbit.previousIndex (closed.reversePosition orbit position) := by
  have size := orbit.positive
  have within := position.isLt
  have remainder : orbit.length - position.val ≠ 0 := by omega0
  apply Fin.ext
  unfold reversePosition Orbit.nextIndex Orbit.previousIndex cyclicPredecessor
  split
  · dsimp only
    rw [dite_eq_right (Nat.succ_ne_zero position.val)]
    split
    · dsimp only
      omega0
    · dsimp only
      omega0
  · dsimp only
    rw [dite_eq_left rfl]
    split
    · dsimp only
      omega0
    · dsimp only
      omega0

/-- Select the original directed entrance or the reverse-order exit in the kept planar orientation. -/
public def keptVertex (position : Fin orbit.length) : Point Rational :=
  if (bank start).projectionFrame.2 then closed.entryVertex orbit position
  else closed.exitVertex orbit (closed.reversePosition orbit position)

/-- For a positive normal, a kept edge is precisely the original incoming-to-outgoing chord. -/
public theorem keptVertex_forward (position : Fin orbit.length)
    (positive : (bank start).projectionFrame.2 = true) :
    closed.keptVertex orbit position = closed.entryVertex orbit position ∧
      closed.keptVertex orbit (orbit.nextIndex position) = closed.exitVertex orbit position := by
  unfold keptVertex
  rw [positive]
  exact ⟨rfl, (closed.exit_eq_next_entry orbit position).symm⟩

/-- For a negative normal, a kept edge is precisely the reversed original chord at that position. -/
public theorem keptVertex_reverse (position : Fin orbit.length)
    (negative : (bank start).projectionFrame.2 = false) :
    let original := closed.reversePosition orbit position
    closed.keptVertex orbit position = closed.exitVertex orbit original ∧
      closed.keptVertex orbit (orbit.nextIndex position) = closed.entryVertex orbit original := by
  dsimp only
  unfold keptVertex
  rw [negative, closed.reversePosition_next orbit position]
  refine ⟨rfl, ?_⟩
  have joined := closed.exit_eq_next_entry orbit (orbit.previousIndex (closed.reversePosition orbit position))
  rw [orbit.next_previousIndex] at joined
  exact joined

/-- The retained planar polygon uses the same kept orientation for either original graph normal polarity.

The same anchored chart starts both choices of cyclic order. Each edge
retains the two original bracket connectors of its actual source arc.
-/
public def keptPolygon : List (Point Rational) := List.ofFn (closed.keptVertex orbit)

/-- The retained polygon materializes the exact normalized vertex word. -/
public theorem keptPolygon_eq :
    closed.keptPolygon orbit = List.ofFn (closed.keptVertex orbit) := (rfl)

/-- The planar polygon keeps exactly one vertex for each original arc of the component. -/
public theorem keptPolygon_length : (closed.keptPolygon orbit).length = orbit.length :=
  Purelib.Data.List.OfFn.Basic.length_ofFn

/-- Reading the planar polygon at its bounded position returns the same original connector. -/
public theorem keptPolygon_vertex (position : Fin orbit.length) :
    (closed.keptPolygon orbit)[position.val]'((closed.keptPolygon_length orbit).symm ▸ position.isLt) =
      closed.keptVertex orbit position :=
  Purelib.Data.List.OfFn.Basic.getElem_ofFn _ position _

/-- Prepare the independent rational affine region on this exact original loop.

The region's own check retains the first malformed polygon, incompatible
winding or exterior incidence. A single hole can be supplied with its
other components through the same rational region interface.
-/
public def preparePolygon : Region.Preparation [closed.keptPolygon orbit] :=
  Region.prepare [closed.keptPolygon orbit]

end ClosedBank
end Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.ChartArc
