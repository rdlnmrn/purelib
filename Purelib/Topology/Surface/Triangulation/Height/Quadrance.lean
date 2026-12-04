module

public import Purelib.Topology.Surface.Triangulation.Height.Runs
public import Purelib.Geometry.Plane.Metric.DiagonalBasis
import Purelib.Data.List.Filter
import Purelib.Data.List.Chain
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Topology.Surface.Triangulation.Link.Endpoints
import Purelib.Tactic.Ring

/-! # Quadratic height signs on an original checked link -/

namespace Purelib.Topology.Surface.Triangulation.VertexLink

open Purelib.Topology.Polygon
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction renaming abs → ratAbs
open Purelib.Data.Rat.Bounds.Abs (abs_of_nonnegative abs_of_nonpositive)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.List
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Plane.Point.Vector (scale)

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Gluing owner} {checked : Incidence gluing}
  {vertex : Fin vertexCount} {order : LinkOrder owner}

/-- Exact nonzero samples of a definite form give index one on an original closed link. -/
public theorem heightIndex_eq_one_of_definiteQuadrance
    (link : VertexLink checked vertex order) (closed : order.closed = true)
    (height : Fin vertexCount → Rational) (strict : Function.Injective height)
    (form : Gram Rational) (definite : 0 < form.determinant)
    (direction : Corner owner → Point Rational)
    (nonzero : ∀ corner ∈ order.corners, direction corner ≠ ⟨0, 0⟩)
    (reading : ∀ corner ∈ order.corners,
      height corner.next.vertex - height vertex = form.quadrance (direction corner)) :
    owner.heightIndex height vertex = 1 := by
  apply link.heightIndex_eq_one_of_definite closed height strict
  rcases form.quadrance_definite definite with positive | negative
  · exact Or.inl fun corner member => Arithmetic.lt_of_sub_pos_direct
      ((reading corner member).symm ▸ positive (direction corner) (nonzero corner member))
  · exact Or.inr fun corner member => Arithmetic.lt_of_sub_neg_direct
      ((reading corner member).symm ▸ negative (direction corner) (nonzero corner member))

/-- A strict absolute error below a positive predicted value preserves positivity. -/
private theorem positive_of_paid {actual predicted : Rational} (positive : 0 < predicted)
    (paid : ratAbs (actual - predicted) < ratAbs predicted) : 0 < actual := by
  rw [abs_of_nonnegative positive.le] at paid
  have below : -(actual - predicted) < predicted :=
    (Basic.le_max_right (actual - predicted) (-(actual - predicted))).trans_lt paid
  have translated := Arithmetic.add_lt_add_left_direct below (actual - predicted)
  rwa [show actual - predicted + -(actual - predicted) = 0 by ring1,
    show actual - predicted + predicted = actual by ring1] at translated

/-- A strict absolute error below a negative predicted magnitude preserves negativity. -/
private theorem negative_of_paid {actual predicted : Rational} (negative : predicted < 0)
    (paid : ratAbs (actual - predicted) < ratAbs predicted) : actual < 0 := by
  rw [abs_of_nonpositive negative.le] at paid
  have below : actual - predicted < -predicted :=
    (Basic.le_max_left (actual - predicted) (-(actual - predicted))).trans_lt paid
  have translated := Arithmetic.add_lt_add_right_direct below predicted
  rwa [show actual - predicted + predicted = actual by ring1, show -predicted + predicted = 0 by ring1] at translated

/-- Paid errors in a scaled definite quadratic model give index one on an original closed link.

Every actual outgoing link height differs from the scaled quadratic
prediction by strictly less than its magnitude. Reversing the nonzero
common factor interchanges the two possible definite signs.
-/
public theorem heightIndex_eq_one_of_definiteApproximation
    (link : VertexLink checked vertex order) (closed : order.closed = true)
    (height : Fin vertexCount → Rational) (strict : Function.Injective height)
    (form : Gram Rational) (definite : 0 < form.determinant) (factor : Rational) (nonzeroFactor : factor ≠ 0)
    (direction : Corner owner → Point Rational)
    (nonzero : ∀ corner ∈ order.corners, direction corner ≠ ⟨0, 0⟩)
    (paid : ∀ corner ∈ order.corners,
      ratAbs (height corner.next.vertex - height vertex - factor * form.quadrance (direction corner)) <
        ratAbs (factor * form.quadrance (direction corner))) :
    owner.heightIndex height vertex = 1 := by
  let model := fun corner => factor * form.quadrance (direction corner)
  have above (positive : ∀ corner ∈ order.corners, 0 < model corner) :
      ∀ corner ∈ order.corners, height vertex < height corner.next.vertex :=
    fun corner member => Arithmetic.lt_of_sub_pos_direct
      (positive_of_paid (positive corner member) (paid corner member))
  have below (negative : ∀ corner ∈ order.corners, model corner < 0) :
      ∀ corner ∈ order.corners, height corner.next.vertex < height vertex :=
    fun corner member => Arithmetic.lt_of_sub_neg_direct
      (negative_of_paid (negative corner member) (paid corner member))
  apply link.heightIndex_eq_one_of_definite closed height strict
  rcases lt_trichotomy factor 0 with negativeFactor | zeroFactor | positiveFactor
  · rcases form.quadrance_definite definite with positive | negative
    · exact Or.inr (below (fun corner member =>
        Arithmetic.mul_neg_of_neg_of_pos_direct negativeFactor (positive _ (nonzero corner member))))
    · exact Or.inl (above (fun corner member =>
        Arithmetic.mul_pos_of_neg_of_neg_direct negativeFactor (negative _ (nonzero corner member))))
  · exact (nonzeroFactor zeroFactor).elim
  · rcases form.quadrance_definite definite with positive | negative
    · exact Or.inl (above (fun corner member =>
        Arithmetic.mul_pos_direct positiveFactor (positive _ (nonzero corner member))))
    · exact Or.inr (below (fun corner member =>
        Arithmetic.mul_neg_of_pos_of_neg_direct positiveFactor (negative _ (nonzero corner member))))

/-- Two successive original corners read the same vertex at their shared link endpoint. -/
private theorem previousRead {first second : Corner owner} (step : checked.successor first = some second) :
    first.next.vertex = second.previous.vertex :=
  congrArg Stokes.OrientedEdge.finish
    (checked.mate_edge second.previous first (checked.predecessor_successor first second step))

/-- Both alternating four-ray sign patterns start two lower runs on the same checked cyclic link. -/
private theorem lowerRunStarts_alternating
    (link : VertexLink checked vertex order) (closed : order.closed = true) (height : Fin vertexCount → Rational)
    (corner : Fin 4 → Corner owner)
    (ordered : order.corners = [corner 0, corner 1, corner 2, corner 3])
    (pattern :
      (height vertex < height (corner 0).next.vertex ∧ height (corner 1).next.vertex < height vertex ∧
        height vertex < height (corner 2).next.vertex ∧ height (corner 3).next.vertex < height vertex) ∨
      (height (corner 0).next.vertex < height vertex ∧ height vertex < height (corner 1).next.vertex ∧
        height (corner 2).next.vertex < height vertex ∧ height vertex < height (corner 3).next.vertex)) :
    (lowerRunStarts order height vertex).length = 2 := by
  have actual := link.chain
  rw [ordered] at actual
  have step01 : checked.successor (corner 0) = some (corner 1) :=
    Chain.step actual (0 : Fin 4) (by change 1 < 4; decide +kernel)
  have step12 : checked.successor (corner 1) = some (corner 2) :=
    Chain.step actual (1 : Fin 4) (by change 2 < 4; decide +kernel)
  have step23 : checked.successor (corner 2) = some (corner 3) :=
    Chain.step actual (2 : Fin 4) (by change 3 < 4; decide +kernel)
  have step30 : checked.successor (corner 3) = some (corner 0) := by
    have begins : link.first = corner 0 := List.getElem_of_eq (i := 0) ordered link.length_pos
    have finishes : link.last = corner 3 := by
      rw [link.last_eq_getLastD (corner 0), ordered]
      rfl
    have step := link.successor_last_of_closed closed
    rw [begins, finishes] at step
    exact step
  let below (item : Corner owner) := decide (height item.next.vertex < height vertex)
  let start (item : Corner owner) := !decide (height item.previous.vertex < height vertex)
  have reject (item : Corner owner) (above : height vertex < height item.next.vertex) :
      ¬ below item = true :=
    fun selected => above.2 (of_decide_eq_true selected).le
  have accept (item : Corner owner) (lower : height item.next.vertex < height vertex) :
      below item = true := decide_eq_true lower
  have enters (first second : Corner owner) (step : checked.successor first = some second)
      (above : height vertex < height first.next.vertex) : start second = true := by
    have incoming : height vertex < height second.previous.vertex := previousRead step ▸ above
    change (!decide (height second.previous.vertex < height vertex)) = true
    rw [decide_eq_false (fun lower : height second.previous.vertex < height vertex => incoming.2 lower.le)]
    rfl
  change ((order.corners.filter below).filter start).length = 2
  rw [ordered]
  rcases pattern with ⟨first, second, third, fourth⟩ | ⟨first, second, third, fourth⟩
  · rw [Filter.filter_cons_of_neg (reject _ first), Filter.filter_cons_of_pos (accept _ second),
      Filter.filter_cons_of_neg (reject _ third), Filter.filter_cons_of_pos (accept _ fourth)]
    change (([corner 1, corner 3] : List (Corner owner)).filter start).length = 2
    rw [Filter.filter_cons_of_pos (enters _ _ step01 first), Filter.filter_cons_of_pos (enters _ _ step23 third)]
    rfl
  · rw [Filter.filter_cons_of_pos (accept _ first), Filter.filter_cons_of_neg (reject _ second),
      Filter.filter_cons_of_pos (accept _ third), Filter.filter_cons_of_neg (reject _ fourth)]
    change (([corner 0, corner 2] : List (Corner owner)).filter start).length = 2
    rw [Filter.filter_cons_of_pos (enters _ _ step30 fourth), Filter.filter_cons_of_pos (enters _ _ step12 second)]
    rfl

/-- Four ordered positive-radius samples of the exact saddle basis give index negative one.

The original outgoing vertex of each retained corner samples the
corresponding signed basis ray. Positive rational radii preserve the four
quadratic signs while allowing distinct heights on opposite rays.
-/
public theorem heightIndex_eq_neg_one_of_saddleQuadrance
    (link : VertexLink checked vertex order) (closed : order.closed = true)
    (height : Fin vertexCount → Rational) (strict : Function.Injective height)
    (form : Gram Rational) (indefinite : form.determinant < 0)
    (corner : Fin 4 → Corner owner)
    (ordered : order.corners = [corner 0, corner 1, corner 2, corner 3])
    (radius : Fin 4 → Rational) (positive : ∀ index, 0 < radius index)
    (reading : ∀ index, height (corner index).next.vertex - height vertex =
      form.quadrance (scale (radius index) ((form.saddleBasis indefinite).val.ray index))) :
    owner.heightIndex height vertex = -1 := by
  apply link.heightIndex_eq_neg_one_of_saddle closed height strict
  apply lowerRunStarts_alternating link closed height corner ordered
  refine Or.inl ⟨?_, ?_, ?_, ?_⟩
  · exact Arithmetic.lt_of_sub_pos_direct
      ((reading 0).symm ▸ (form.saddleRay_sign indefinite (radius 0) (positive 0)).1)
  · exact Arithmetic.lt_of_sub_neg_direct
      ((reading 1).symm ▸ (form.saddleRay_sign indefinite (radius 1) (positive 1)).2.1)
  · exact Arithmetic.lt_of_sub_pos_direct
      ((reading 2).symm ▸ (form.saddleRay_sign indefinite (radius 2) (positive 2)).2.2.1)
  · exact Arithmetic.lt_of_sub_neg_direct
      ((reading 3).symm ▸ (form.saddleRay_sign indefinite (radius 3) (positive 3)).2.2.2)

/-- Paid errors at the four ordered saddle rays give index negative one on the original closed link.

The positive rational radii keep the original ray signs. A negative
common factor reverses all four signs and retains two lower runs in the
same checked cyclic corner order.
-/
public theorem heightIndex_eq_neg_one_of_saddleApproximation
    (link : VertexLink checked vertex order) (closed : order.closed = true)
    (height : Fin vertexCount → Rational) (strict : Function.Injective height)
    (form : Gram Rational) (indefinite : form.determinant < 0) (factor : Rational) (nonzeroFactor : factor ≠ 0)
    (corner : Fin 4 → Corner owner)
    (ordered : order.corners = [corner 0, corner 1, corner 2, corner 3])
    (radius : Fin 4 → Rational) (positive : ∀ index, 0 < radius index)
    (paid : ∀ index,
      let model := factor * form.quadrance (scale (radius index) ((form.saddleBasis indefinite).val.ray index))
      ratAbs (height (corner index).next.vertex - height vertex - model) < ratAbs model) :
    owner.heightIndex height vertex = -1 := by
  let read := fun index => form.quadrance (scale (radius index) ((form.saddleBasis indefinite).val.ray index))
  have ray0 : 0 < read 0 := (form.saddleRay_sign indefinite (radius 0) (positive 0)).1
  have ray1 : read 1 < 0 := (form.saddleRay_sign indefinite (radius 1) (positive 1)).2.1
  have ray2 : 0 < read 2 := (form.saddleRay_sign indefinite (radius 2) (positive 2)).2.2.1
  have ray3 : read 3 < 0 := (form.saddleRay_sign indefinite (radius 3) (positive 3)).2.2.2
  have above (index : Fin 4) (sign : 0 < factor * read index) :
      height vertex < height (corner index).next.vertex :=
    Arithmetic.lt_of_sub_pos_direct (positive_of_paid sign (paid index))
  have below (index : Fin 4) (sign : factor * read index < 0) :
      height (corner index).next.vertex < height vertex :=
    Arithmetic.lt_of_sub_neg_direct (negative_of_paid sign (paid index))
  apply link.heightIndex_eq_neg_one_of_saddle closed height strict
  apply lowerRunStarts_alternating link closed height corner ordered
  rcases lt_trichotomy factor 0 with negativeFactor | zeroFactor | positiveFactor
  · exact Or.inr ⟨below 0 (Arithmetic.mul_neg_of_neg_of_pos_direct negativeFactor ray0),
      above 1 (Arithmetic.mul_pos_of_neg_of_neg_direct negativeFactor ray1),
      below 2 (Arithmetic.mul_neg_of_neg_of_pos_direct negativeFactor ray2),
      above 3 (Arithmetic.mul_pos_of_neg_of_neg_direct negativeFactor ray3)⟩
  · exact (nonzeroFactor zeroFactor).elim
  · exact Or.inl ⟨above 0 (Arithmetic.mul_pos_direct positiveFactor ray0),
      below 1 (Arithmetic.mul_neg_of_pos_of_neg_direct positiveFactor ray1),
      above 2 (Arithmetic.mul_pos_direct positiveFactor ray2),
      below 3 (Arithmetic.mul_neg_of_pos_of_neg_direct positiveFactor ray3)⟩

end Purelib.Topology.Surface.Triangulation.VertexLink
