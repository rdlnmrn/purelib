module

public import Purelib.Examples.Geometry.GraphStrip.UpperEnvelope.Corner
public import Purelib.Topology.Surface.Triangulation.Boundary.Components
public import Purelib.Topology.Surface.Triangulation.Euler
import Purelib.Topology.Surface.Triangulation.Preparation
import Purelib.Topology.Mesh.EdgeCancellation
import Purelib.Data.Vector.Basic
import Purelib.Tactic.Ring

/-! # Original exterior occurrences of the isolated upper-envelope region -/

namespace Purelib.Examples.Geometry.GraphStrip.UpperEnvelope

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Vector.Basic (vectorOfFn)
open Purelib.Topology.Mesh
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation
open Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary

/-- The three original positively oriented reference faces of the five-vertex disk. -/
private def faces (face : Fin 3) : Stokes.OrientedTriangle 5 :=
  if face.val = 0 then ⟨0, 1, 2⟩ else if face.val = 1 then ⟨0, 2, 3⟩ else ⟨0, 3, 4⟩

/-- The reference triangulation carries the original five exterior vertices in cyclic order. -/
public def triangulation : Stokes.Triangulation 5 3 := EdgeCancellation.triangulateFaces faces

/-- The retained triangulation reads its own original three indexed face tuples. -/
public theorem face_indices (face : Fin 3) :
    triangulation.faces face = (if face.val = 0 then ⟨0, 1, 2⟩ else
      if face.val = 1 then ⟨0, 2, 3⟩ else ⟨0, 3, 4⟩) :=
  EdgeCancellation.triangulateFaces_faces faces face

/-- The original face-edge occurrences keep the five exterior and four interior slots. -/
public def gluing : Gluing triangulation :=
  let toSlot (index : Fin 9) : Fin 9 :=
    if index.val = 2 then 5 else if index.val = 3 then 6 else if index.val = 4 then 2
      else if index.val = 5 then 7 else if index.val = 6 then 8 else if index.val = 7 then 3
      else if index.val = 8 then 4 else index
  let toCorner (index : Fin 9) : Fin 9 :=
    if index.val = 2 then 4 else if index.val = 3 then 7 else if index.val = 4 then 8
      else if index.val = 5 then 2 else if index.val = 6 then 3 else if index.val = 7 then 5
      else if index.val = 8 then 6 else index
  let size : slotCount triangulation = 9 := by decide +kernel
  Gluing.ofMaps (fun index => (toSlot index).cast size.symm) (fun index => toCorner (index.cast size))

/-- The original face slots have inverse occurrence tables and preserve their original ordered endpoints. -/
public theorem incidence : Incidence gluing :=
  Incidence.ofConditions (by unfold Corner.DistinctFaces; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The finite link preparation computes the open link order at each original exterior vertex. -/
private def prepared := Manifold.prepareFromIncidence incidence

/-- The computed original manifold has valid links at every original exterior vertex. -/
private theorem accepted : prepared.Accepted := by
  change True
  exact True.intro

/-- The owner records the same original metric-independent incidence for every refinement of the root bracket. -/
public theorem manifold : Manifold gluing (vectorOfFn incidence.linkOrder) := prepared.value accepted

/-- The genuine exterior traversal of these original face occurrences. -/
public def boundary : BoundaryComponents manifold := BoundaryComponents.ofManifold manifold

/-- The retained topology has exactly one exterior cycle and Euler characteristic one. -/
public theorem topology :
    boundary.decomposition.components.length = 1 ∧ triangulation.eulerCharacteristic = 1 := by
  decide +kernel

/-- The original discrete edge clock has exactly five exterior positions. -/
public theorem boundary_length : triangulation.boundary.length = 5 := by decide +kernel

/-- The retained original boundary slot list reads all five actual original directed edges. -/
public theorem boundary_edges :
    triangulation.boundary = [⟨0, 1⟩, ⟨1, 2⟩, ⟨2, 3⟩, ⟨3, 4⟩, ⟨4, 0⟩] := by
  decide +kernel

/-- The image of the original retained boundary slots keeps the original cyclic endpoint order. -/
public theorem boundary_order :
    (triangulation.boundary.map fun edge => (edge.start.val, edge.finish.val)) =
      [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)] := by
  rw [boundary_edges]
  decide +kernel

/-- The checked open link of the isolated vertex is incident to the original parabola and horizontal arcs. -/
public theorem crossing_order :
    let join := manifold.links 3
    (vectorOfFn incidence.linkOrder 3).closed = false ∧
      join.first.previous = Corner.ofCode triangulation 4 ∧ join.last = Corner.ofCode triangulation 7 := by
  decide +kernel

/-- Read the unchanged original exterior arcs, truncating only the two unresolved clock tails.

The two top arcs run towards decreasing horizontal coordinates, as forced
by the checked exterior cycle. The curved arc ends at the upper bracket
endpoint and the horizontal arc starts at the lower bracket endpoint.
-/
public def arcPoint (depth : Nat) (edge : Fin 5) (time : Rational) : Canonical :=
  let saved := (crossing.bracket depth).interval
  if edge.val = 0 then ⟨time, 0⟩
  else if edge.val = 1 then ⟨1, time⟩
  else if edge.val = 2 then
    let x := saved.upper + (1 - saved.upper) * (1 - time)
    ⟨x, ordinate parabola x⟩
  else if edge.val = 3 then
    let x := saved.lower * (1 - time)
    ⟨x, ordinate horizontal x⟩
  else ⟨0, (1 / 2) * (1 - time)⟩

/-- The only retained partial join has both original boundary endpoints in the same shrinking physical box. -/
public theorem crossing_endpoints_enclosed (depth : Nat) :
    (enclosure depth).Contains (arcPoint depth 2 1) ∧ (enclosure depth).Contains (arcPoint depth 3 0) := by
  let saved := (crossing.bracket depth).interval
  have right := (arcs_enclosed depth (x := saved.upper) ⟨saved.valid, Basic.le_refl _⟩).2
  have left := (arcs_enclosed depth (x := saved.lower) ⟨Basic.le_refl _, saved.valid⟩).1
  have rightX : saved.upper + (1 - saved.upper) * (1 - 1) = saved.upper := by ring1
  have leftX : saved.lower * (1 - 0) = saved.lower := by ring1
  constructor
  · change (enclosure depth).Contains ⟨_, ordinate parabola _⟩
    rwa [rightX]
  · change (enclosure depth).Contains ⟨_, ordinate horizontal _⟩
    rwa [leftX]

/-- The two retained top arcs are genuine portions of the original upper boundary.

Their horizontal coordinates approach the unresolved interval from its
opposite sides. At the retained endpoints themselves, the strict original
endpoint signs give the same envelope branches.
-/
public theorem top_arcs_original (depth : Nat) {time : Rational} (clock : extent.Contains time) :
    let first := arcPoint depth 2 time
    let last := arcPoint depth 3 time
    first.im = UpperCrossing.upper horizontal parabola first.re ∧
      last.im = UpperCrossing.upper horizontal parabola last.re := by
  let b := (crossing.bracket depth).interval
  let right := b.upper + (1 - b.upper) * (1 - time)
  let left := b.lower * (1 - time)
  have original := crossing.bracket_inside depth
  have leftNonnegative : 0 ≤ b.lower := original.1
  have rightAtMostOne : b.upper ≤ 1 := original.2
  have reverseNonnegative := Arithmetic.sub_nonneg_direct clock.2
  have reverseAtMostOne : (1 : Rational) - time ≤ 1 :=
    (Arithmetic.sub_le_sub_left_direct clock.1 1).trans_eq (by decide +kernel)
  have rightAfter : b.upper ≤ right := by
    exact (show b.upper = b.upper + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct (Basic.le_refl _) (Arithmetic.mul_nonneg_direct
        (Arithmetic.sub_nonneg_direct rightAtMostOne) reverseNonnegative))
  have rightInside : extent.Contains right := by
    refine ⟨(leftNonnegative.trans b.valid).trans rightAfter, ?_⟩
    have productLe := Arithmetic.mul_le_mul_of_nonneg_left_direct reverseAtMostOne
      (Arithmetic.sub_nonneg_direct rightAtMostOne)
    have bounded : right ≤ (1 : Rational) :=
      (Arithmetic.add_le_add_direct (Basic.le_refl b.upper) productLe).trans_eq (by ring1)
    exact bounded
  have leftBefore : left ≤ b.lower :=
    (Arithmetic.mul_le_mul_of_nonneg_left_direct reverseAtMostOne leftNonnegative).trans_eq (by ring1)
  have leftInside : extent.Contains left :=
    ⟨Arithmetic.mul_nonneg_direct leftNonnegative reverseNonnegative,
      leftBefore.trans (b.valid.trans rightAtMostOne)⟩
  have parabolaTop : ordinate horizontal right ≤ ordinate parabola right := by
    rcases lt_trichotomy b.upper right with later | equal | earlier
    · exact (crossing.second_above depth rightInside later).le
    · rw [← equal]
      exact (stageSigns depth).2.le
    · exact False.elim (earlier.2 rightAfter)
  have horizontalTop : ordinate parabola left ≤ ordinate horizontal left := by
    rcases lt_trichotomy left b.lower with earlier | equal | later
    · exact (crossing.first_above depth leftInside earlier).le
    · rw [equal]
      exact (stageSigns depth).1.le
    · exact False.elim (later.2 leftBefore)
  change ordinate parabola right = UpperCrossing.upper horizontal parabola right ∧
    ordinate horizontal left = UpperCrossing.upper horizontal parabola left
  exact ⟨(Basic.max_eq_right parabolaTop).symm, (Basic.max_eq_left horizontalTop).symm⟩

/-- The exact exterior arcs meet at every original vertex other than the enclosed join. -/
public theorem other_endpoints_join (depth : Nat) :
    arcPoint depth 0 1 = arcPoint depth 1 0 ∧
      arcPoint depth 1 1 = arcPoint depth 2 0 ∧
      arcPoint depth 3 1 = arcPoint depth 4 0 ∧
      arcPoint depth 4 1 = arcPoint depth 0 0 := by
  let b := (crossing.bracket depth).interval
  have right : b.upper + (1 - b.upper) * (1 - 0) = 1 := by ring1
  have left : b.lower * (1 - 1) = 0 := by ring1
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (⟨1, 0⟩ : Canonical) = ⟨1, 0⟩
    rfl
  · change (⟨1, 1⟩ : Canonical) =
      ⟨b.upper + (1 - b.upper) * (1 - 0), ordinate parabola (b.upper + (1 - b.upper) * (1 - 0))⟩
    rw [right, parabola_ordinate]
    decide +kernel
  · change (⟨b.lower * (1 - 1), ordinate horizontal (b.lower * (1 - 1))⟩ : Canonical) =
      ⟨0, (1 / 2) * (1 - 0)⟩
    rw [left, horizontal_ordinate]
    decide +kernel
  · change (⟨0, (1 / 2) * (1 - 1)⟩ : Canonical) = ⟨0, 0⟩
    decide +kernel

end Purelib.Examples.Geometry.GraphStrip.UpperEnvelope
