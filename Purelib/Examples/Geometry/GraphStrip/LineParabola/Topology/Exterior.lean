module

public import Purelib.Examples.Geometry.GraphStrip.LineParabola.Topology
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Geometry.Plane.Point.Affine
import Purelib.Tactic.Ring

/-! # Oriented exterior of the transported line–parabola disk -/

namespace Purelib.Examples.Geometry.GraphStrip.LineParabola.Topology

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Data.Rat.Interval
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point
open Purelib.Geometry.Triangles
open Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary
open UpperCrossing (Cut)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation

/-- The transported vertex retains the actual original reference vertex. -/
public def vertex (candidate : Cut crossing) (index : Fin 5) : Canonical :=
  let reference := UpperEnvelope.referenceVertex 0 index
  lift candidate ⟨reference.x, reference.y⟩

/-- Transport the actual ordered original reference edge clock. -/
public def edge (candidate : Cut crossing) (original : Stokes.OrientedEdge 5) (time : Rational) : Canonical :=
  let reference := Affine.affineCombination (1 - time) (UpperEnvelope.referenceVertex 0 original.start)
    time (UpperEnvelope.referenceVertex 0 original.finish)
  lift candidate ⟨reference.x, reference.y⟩

/-- At the retained crossing occurrence the physical point stays in the original bracket enclosure. -/
public theorem crossing_vertex (candidate : Cut crossing) :
    (ordinateModulus.enclosure crossing candidate.depth).Contains (vertex candidate 3) := by
  have original := candidate.basepoints ordinateModulus
  change (ordinateModulus.enclosure crossing candidate.depth).Contains
    (lift candidate ⟨UpperEnvelope.cut 0, 1⟩)
  unfold lift
  dsimp only
  rw [SplitTransport.split_point (UpperEnvelope.cut_interior 0).1, Fraction.Field.one_mul]
  change (ordinateModulus.enclosure crossing candidate.depth).Contains
    ⟨candidate.marker, max (ordinate line candidate.marker) (ordinate parabola candidate.marker)⟩
  rcases Basic.le_total (ordinate line candidate.marker) (ordinate parabola candidate.marker) with forward | reverse
  · rw [Basic.max_eq_right forward]
    exact original.2
  · rw [Basic.max_eq_left reverse]
    exact original.1

/-- The transported edge starts at its own transported original vertex. -/
public theorem edge_start (candidate : Cut crossing) (original : Stokes.OrientedEdge 5) :
    edge candidate original 0 = vertex candidate original.start := by
  unfold edge vertex
  apply congrArg (lift candidate)
  apply Purelib.Data.Gaussian.Basic.ext <;> dsimp only [Affine.affineCombination] <;> ring1

/-- The transported edge finishes at its own transported original vertex. -/
public theorem edge_finish (candidate : Cut crossing) (original : Stokes.OrientedEdge 5) :
    edge candidate original 1 = vertex candidate original.finish := by
  unfold edge vertex
  apply congrArg (lift candidate)
  apply Purelib.Data.Gaussian.Basic.ext <;> dsimp only [Affine.affineCombination] <;> ring1

/-- Reversing the original edge and reversing the clock preserve the same physical point. -/
public theorem edge_reverse (candidate : Cut crossing) (original : Stokes.OrientedEdge 5) (time : Rational) :
    edge candidate original.reverse (1 - time) = edge candidate original time := by
  unfold edge
  rw [Stokes.OrientedEdge.reverse_start, Stokes.OrientedEdge.reverse_finish]
  apply congrArg (lift candidate)
  apply Purelib.Data.Gaussian.Basic.ext <;> dsimp only [Affine.affineCombination] <;> ring1

/-- The retained affine edge clock stays in its own original reference triangle. -/
private theorem reference_edge_inside (original : Corner UpperEnvelope.triangulation)
    (time : Rational) (inside : extent.Contains time) :
    let point := Affine.affineCombination (1 - time) (UpperEnvelope.referenceVertex 0 original.edge.start)
      time (UpperEnvelope.referenceVertex 0 original.edge.finish)
    UpperEnvelope.InReferenceFace 0 original.face ⟨point.x, point.y⟩ := by
  let triangle := UpperEnvelope.triangulation.faces original.face
  let a := UpperEnvelope.referenceVertex 0 triangle.first
  let b := UpperEnvelope.referenceVertex 0 triangle.second
  let c := UpperEnvelope.referenceVertex 0 triangle.third
  have contained (position : Fin 3) :
      LiesOnTriangle (UpperEnvelope.referenceVertex 0 (Corner.vertex
        (⟨original.face, position⟩ : Corner UpperEnvelope.triangulation))) a b c := by
    have cases : ∀ position : Fin 3, position = 0 ∨ position = 1 ∨ position = 2 := by decide +kernel
    rcases cases position with rfl | rfl | rfl
    · change LiesOnTriangle a a b c
      refine ⟨1, 0, 0, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
      apply Point.ext <;> dsimp only [Affine.affineCombinationThree] <;> ring1
    · change LiesOnTriangle b a b c
      refine ⟨0, 1, 0, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
      apply Point.ext <;> dsimp only [Affine.affineCombinationThree] <;> ring1
    · change LiesOnTriangle c a b c
      refine ⟨0, 0, 1, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
      apply Point.ext <;> dsimp only [Affine.affineCombinationThree] <;> ring1
  exact LiesOnTriangle.segment time inside.1 inside.2
    (contained original.position) (contained original.next.position)

/-- Every transported edge point belongs to the actual face of its original corner occurrence. -/
public theorem edge_in_face (candidate : Cut crossing) (original : Corner UpperEnvelope.triangulation)
    (time : Rational) (inside : extent.Contains time) :
    InPhysicalFace candidate original.face (edge candidate original.edge time) := by
  let reference := Affine.affineCombination (1 - time) (UpperEnvelope.referenceVertex 0 original.edge.start)
    time (UpperEnvelope.referenceVertex 0 original.edge.finish)
  let point : Canonical := ⟨reference.x, reference.y⟩
  have referenceFace : UpperEnvelope.InReferenceFace 0 original.face point :=
    reference_edge_inside original time inside
  have contained := UpperEnvelope.referenceFace_inside (depth := 0) (face := original.face) referenceFace
  change UpperEnvelope.InReferenceFace 0 original.face (lower candidate (lift candidate point))
  rw [lower_lift candidate contained]
  exact referenceFace

/-- The actual paired interior occurrences agree along the full physical seam. -/
public theorem seam (candidate : Cut crossing) (first last : Corner UpperEnvelope.triangulation)
    (paired : UpperEnvelope.incidence.mate first = some last) (time : Rational) :
    edge candidate last.edge (1 - time) = edge candidate first.edge time := by
  rw [UpperEnvelope.incidence.mate_edge first last paired, edge_reverse]

/-- Read the original exterior occurrence at the transported physical edge. -/
public def exterior (candidate : Cut crossing) (slot : Fin UpperEnvelope.triangulation.boundary.length)
    (time : Rational) : Canonical :=
  edge candidate (UpperEnvelope.triangulation.boundary[slot.val]'slot.isLt) time

/-- Consecutive original exterior occurrences meet at the same physical vertex. -/
public theorem exterior_join (candidate : Cut crossing) (slot : Fin UpperEnvelope.triangulation.boundary.length) :
    exterior candidate slot 1 = exterior candidate (UpperEnvelope.boundary.traversal.forward slot) 0 := by
  unfold exterior
  rw [edge_finish, edge_start, UpperEnvelope.boundary.traversal_endpoints]

/-- Physical bottom-wall points are read in increasing order along the original bottom occurrence. -/
public theorem bottom_edge (candidate : Cut crossing) (x : Rational) (inside : extent.Contains x) :
    let time := SplitTransport.map candidate.marker (UpperEnvelope.cut 0) x
    extent.Contains time ∧ edge candidate ⟨0, 1⟩ time = ⟨x, 0⟩ := by
  let time := SplitTransport.map candidate.marker (UpperEnvelope.cut 0) x
  have marker := marker_interior candidate
  have reference := UpperEnvelope.cut_interior 0
  have visited := SplitTransport.inside marker.1 marker.2 reference.1 reference.2 inside.1 inside.2
  refine ⟨visited, ?_⟩
  unfold edge
  change lift candidate ⟨(1 - time) * 0 + time * 1, (1 - time) * 0 + time * 0⟩ = ⟨x, 0⟩
  rw [show (1 - time) * 0 + time * 1 = time by ring1,
    show (1 - time) * 0 + time * 0 = (0 : Rational) by ring1]
  unfold lift
  dsimp only
  have round : SplitTransport.map (UpperEnvelope.cut 0) candidate.marker time = x :=
    SplitTransport.reverse_map marker.1 marker.2 reference.1 reference.2
  rw [round]
  exact Purelib.Data.Gaussian.Basic.ext rfl (Fraction.Field.zero_mul_direct _)

/-- The actual right wall is oriented upwards. -/
public theorem right_wall (candidate : Cut crossing) (time : Rational) :
    edge candidate ⟨1, 2⟩ time = ⟨1, time * (3 / 4)⟩ := by
  unfold edge
  change lift candidate ⟨(1 - time) * 1 + time * 1, (1 - time) * 0 + time * 1⟩ =
    ⟨1, time * (3 / 4)⟩
  rw [show (1 - time) * 1 + time * 1 = (1 : Rational) by ring1,
    show (1 - time) * 0 + time * 1 = time by ring1]
  unfold lift
  dsimp only
  have ends := SplitTransport.endpoints (b := candidate.marker)
    (UpperEnvelope.cut_interior 0).1 (UpperEnvelope.cut_interior 0).2
  rw [ends.2, height_endpoints.2]

/-- The actual left wall is oriented downwards. -/
public theorem left_wall (candidate : Cut crossing) (time : Rational) :
    edge candidate ⟨4, 0⟩ time = ⟨0, (1 - time) * (3 / 4)⟩ := by
  unfold edge
  change lift candidate ⟨(1 - time) * 0 + time * 0, (1 - time) * 1 + time * 0⟩ =
    ⟨0, (1 - time) * (3 / 4)⟩
  rw [show (1 - time) * 0 + time * 0 = (0 : Rational) by ring1,
    show (1 - time) * 1 + time * 0 = 1 - time by ring1]
  unfold lift
  dsimp only
  have ends := SplitTransport.endpoints (b := candidate.marker)
    (UpperEnvelope.cut_interior 0).1 (UpperEnvelope.cut_interior 0).2
  rw [ends.1, height_endpoints.1]

/-- The first top occurrence travels towards the retained split with its exact reverse affine clock. -/
public theorem right_top (candidate : Cut crossing) {time : Rational} (atMostOne : time ≤ 1) :
    let x := 1 - time * (1 - candidate.marker)
    edge candidate ⟨2, 3⟩ time = ⟨x, height x⟩ := by
  unfold edge
  change lift candidate ⟨(1 - time) * 1 + time * UpperEnvelope.cut 0, (1 - time) * 1 + time * 1⟩ = _
  rw [show (1 - time) * 1 + time * UpperEnvelope.cut 0 = 1 - time * (1 - UpperEnvelope.cut 0) by ring1,
    show (1 - time) * 1 + time * 1 = (1 : Rational) by ring1]
  unfold lift
  dsimp only
  have reference := UpperEnvelope.cut_interior 0
  rw [SplitTransport.right_affine reference.1 reference.2 atMostOne, Fraction.Field.one_mul]

/-- The second top occurrence travels from the retained split towards the left wall. -/
public theorem left_top (candidate : Cut crossing) {time : Rational} (nonnegative : 0 ≤ time) :
    let x := (1 - time) * candidate.marker
    edge candidate ⟨3, 4⟩ time = ⟨x, height x⟩ := by
  unfold edge
  change lift candidate ⟨(1 - time) * UpperEnvelope.cut 0 + time * 0, (1 - time) * 1 + time * 1⟩ = _
  rw [show (1 - time) * UpperEnvelope.cut 0 + time * 0 = (1 - time) * UpperEnvelope.cut 0 by ring1,
    show (1 - time) * 1 + time * 1 = (1 : Rational) by ring1]
  unfold lift
  dsimp only
  have reverse : 1 - time ≤ (1 : Rational) :=
    (Arithmetic.sub_le_sub_left_direct nonnegative 1).trans_eq (by ring1)
  rw [SplitTransport.left_affine (UpperEnvelope.cut_interior 0).1 reverse, Fraction.Field.one_mul]

/-- The original parabola controls the exact envelope on and beyond the upper bracket endpoint. -/
public theorem height_after (depth : Nat) {x : Rational} (inside : extent.Contains x)
    (after : (crossing.bracket depth).interval.upper ≤ x) : height x = ordinate parabola x := by
  unfold height UpperCrossing.upper
  apply Basic.max_eq_right
  rcases lt_trichotomy (crossing.bracket depth).interval.upper x with later | equal | earlier
  · exact (crossing.second_above depth inside later).le
  · rw [← equal]
    have observed := (crossing.bracket depth).above
    rw [(crossing.bracket depth).upper_eq] at observed
    exact Arithmetic.le_of_sub_nonneg_direct observed
  · exact False.elim (earlier.2 after)

/-- The original line controls the exact envelope on and before the lower bracket endpoint. -/
public theorem height_before (depth : Nat) {x : Rational} (inside : extent.Contains x)
    (before : x ≤ (crossing.bracket depth).interval.lower) : height x = ordinate line x := by
  unfold height UpperCrossing.upper
  apply Basic.max_eq_left
  rcases lt_trichotomy x (crossing.bracket depth).interval.lower with earlier | equal | later
  · exact (crossing.first_above depth inside earlier).le
  · rw [equal]
    have observed := (crossing.bracket depth).below
    rw [(crossing.bracket depth).lower_eq] at observed
    exact (Fraction.Order.Boundary.sub_nonpositive_iff).mp observed
  · exact False.elim (later.2 before)

/-- Each safe parabola point occurs on the original right-to-left top edge. -/
public theorem parabola_edge (candidate : Cut crossing) (x : Rational) (inside : extent.Contains x)
    (after : (crossing.bracket candidate.depth).interval.upper ≤ x) :
    let time := (1 - x) / (1 - candidate.marker)
    extent.Contains time ∧ edge candidate ⟨2, 3⟩ time = ⟨x, ordinate parabola x⟩ := by
  let time := (1 - x) / (1 - candidate.marker)
  have width := Arithmetic.sub_pos_direct (marker_interior candidate).2
  have relative := candidate.inside.2.trans after
  have timeIn : extent.Contains time :=
    ⟨Field.div_nonneg_direct (Arithmetic.sub_nonneg_direct inside.2) width.le,
      (Field.div_le_iff_pos width).mpr ((Arithmetic.sub_le_sub_left_direct relative 1).trans_eq
        (Fraction.Field.one_mul _).symm)⟩
  have paid : time * (1 - candidate.marker) = 1 - x := Fraction.Field.div_mul_cancel_of_ne _ _ width.ne'
  have horizontal : 1 - time * (1 - candidate.marker) = x := by rw [paid]; ring1
  refine ⟨timeIn, (right_top candidate timeIn.2).trans ?_⟩
  rw [horizontal, height_after candidate.depth inside after]

/-- Each safe line point occurs on the original right-to-left top edge. -/
public theorem line_edge (candidate : Cut crossing) (x : Rational) (inside : extent.Contains x)
    (before : x ≤ (crossing.bracket candidate.depth).interval.lower) :
    let time := (candidate.marker - x) / candidate.marker
    extent.Contains time ∧ edge candidate ⟨3, 4⟩ time = ⟨x, ordinate line x⟩ := by
  let time := (candidate.marker - x) / candidate.marker
  have width := (marker_interior candidate).1
  have relative := before.trans candidate.inside.1
  have timeIn : extent.Contains time := by
    change 0 ≤ time ∧ time ≤ 1
    refine ⟨Field.div_nonneg_direct (Arithmetic.sub_nonneg_direct relative) width.le, ?_⟩
    exact (Field.div_le_iff_pos width).mpr
      ((Arithmetic.sub_le_sub_left_direct (show 0 ≤ x from inside.1) candidate.marker).trans_eq (by ring1))
  have paid : time * candidate.marker = candidate.marker - x := Fraction.Field.div_mul_cancel_of_ne _ _ width.ne'
  have horizontal : (1 - time) * candidate.marker = x := by
    calc
      _ = candidate.marker - time * candidate.marker := by ring1
      _ = x := by rw [paid]; ring1
  refine ⟨timeIn, (left_top candidate timeIn.1).trans ?_⟩
  rw [horizontal, height_before candidate.depth inside before]

end Purelib.Examples.Geometry.GraphStrip.LineParabola.Topology
