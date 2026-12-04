module

import Purelib.Geometry.Triangles.Metric.Reversal
import Purelib.Geometry.Surfaces.Triangulation.Face.Reversal
import Purelib.Topology.Polygon.Stokes.OrientedTriangle
import Purelib.Topology.Mesh.EdgeCancellation
import Purelib.Data.Rat.Fraction.Field

/-!
# Original metric-triangle reversal regressions

An obtuse triangle in a nonidentity Gram chart distinguishes signed cyclic
reversal from chart reflection followed by cyclic reversal. The signed view
adopts its existing direction cache and retains the negative complete-turn
branch; the admitted reflected triangle retains the original positive pairs.
-/

namespace TestPurelib.Geometry.MetricReversals

open Purelib.Geometry
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Plane.Metric
open Purelib.Geometry.Rational.Plane.Turn (Direction Lifted)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Topology.Polygon.Stokes (OrientedTriangle)

/-- The original nonidentity chart retains its nonzero off-diagonal metric coefficient. -/
private def form : Gram Rational := Gram.ofCoefficients 2 1 3

/-- The original retained chart has positive leading minors. -/
private theorem positive : form.Positive := by
  constructor <;> decide

/-- The original first vertex. -/
private def first : Point Rational := ⟨0, 0⟩

/-- The original second vertex. -/
private def second : Point Rational := ⟨1, 0⟩

/-- The original third vertex. -/
private def third : Point Rational := ⟨1, 2⟩

/-- The original actual obtuse triangle is built from its vertices and retained metric. -/
private def triangle : Triangles.Metric.Dissection form first second third :=
  Triangles.Metric.Dissection.ofVertices form positive first second third (by decide)

/-- The original normalized corner directions are materialized once. -/
private def directions := vectorOfFn triangle.directionAt

/-- The signed cyclic reversal adopts that same original triangle and existing direction cache. -/
private def signed := Triangles.Metric.Dissection.Reversal.ofDirections positive triangle directions
  (vectorOfFn_apply triangle.directionAt)

/-- The reversal retains the complete original dissection and its supplied direction cache literally. -/
theorem original_caches : signed.original = triangle ∧ signed.directions = directions := ⟨rfl, rfl⟩

/-- The same original triangle distinguishes its acute and obtuse actual corner pairings. -/
theorem acute_and_obtuse : triangle.first.turn.re = 4 ∧ triangle.second.turn.re = -2 := by
  constructor <;> decide

/-- Reversing the actual first corner preserves its pairing and negates its original oriented area. -/
theorem signed_original_pair : (signed.turnAt 0).re = 4 ∧ (signed.turnAt 0).im = -2 := by
  constructor <;> decide

/-- The actual reversed pair reads back using the original normalization factor six and cached signed direction. -/
theorem signed_normalization : signed.turnAt 0 =
    Purelib.Algebra.Quadratic.Pair.scale (triangle.turnAt 0).l1Norm (signed.lifts 0).direction.value :=
  signed.lift_readback 0

/-- The original normalization factor is six in the original parameter five. -/
theorem original_parameter_and_scale : form.determinant = 5 ∧ (triangle.turnAt 0).l1Norm = 6 := by
  constructor <;> decide

/-- The signed inverse of the actual acute corner retains its negative complete-turn branch. -/
theorem signed_corner_winding : (signed.lifts 0).winding = -1 := by decide

/-- The actual original reversed triangle sum is the inverse half turn, rather than the positive half turn. -/
theorem signed_half_turn : signed.liftedSum = (Lifted.halfTurn positive.2).inverse :=
  signed.liftedSum_eq_negative_halfTurn

/-- The actual signed negative half turn has winding negative one. -/
theorem signed_half_turn_winding : signed.liftedSum.winding = -1 := by
  rewrite [signed_half_turn]
  decide

/-- A positive-only corner cannot be claimed for the unchanged chart's negatively reversed original order. -/
theorem reversed_orientation_rejected (value : Triangles.Metric.Corner form first third second) : False :=
  triangle.first.reversed_not_positive value

/-- Combining the original chart reflection with the actual vertex-order reversal restores admission. -/
private def reflected := triangle.reflectedReverse positive

/-- The reflected form retains the original Gram determinant cache and negates its off-diagonal coefficient. -/
theorem reflected_metric_cache : form.reflected.determinant = form.determinant ∧ form.reflected.matrix.b = -1 :=
  ⟨rfl, by decide⟩

/-- The admitted reflected reversal keeps the same original three actual corner-pair caches in reversed order. -/
theorem reflected_original_pairs : reflected.first.turn = triangle.first.turn ∧
    reflected.second.turn = triangle.third.turn ∧ reflected.third.turn = triangle.second.turn := ⟨rfl, rfl, rfl⟩

/-- The admitted reflection and cyclic reversal preserve the actual original positive lifted sum. -/
theorem reflected_original_sum : reflected.liftedSum (form.reflected_positive positive) =
    triangle.liftedSum positive := triangle.reflectedReverse_liftedSum positive

/-- The admitted reflected actual triangle has its derived positive half-turn sum. -/
theorem reflected_half_turn : reflected.liftedSum (form.reflected_positive positive) =
    Lifted.halfTurn positive.2 := reflected.liftedSum_eq_halfTurn (form.reflected_positive positive)

/-- The original topological triangle keeps three distinct ordered original vertex occurrences. -/
private def owner : OrientedTriangle 3 := ⟨0, 1, 2⟩

/-- The actual original reversed topological word has vertex order zero, two, one. -/
theorem original_vertex_word : owner.reverse.first = 0 ∧ owner.reverse.second = 2 ∧ owner.reverse.third = 1 :=
  ⟨rfl, rfl, rfl⟩

/-- The reversed triangle keeps every original edge occurrence in the actual inverse traversal order. -/
theorem original_edge_word : owner.reverse.boundary = owner.boundary.reverse.map
    Purelib.Topology.Polygon.Stokes.OrientedEdge.reverse := owner.reverse_boundary

/-- The original topology parent is built from the retained one-face bank. -/
private def topology := Purelib.Topology.Mesh.EdgeCancellation.triangulateFaces (fun _ : Fin 1 => owner)

/-- The supplied target topology parent has the actual reversed original face. -/
private def reversedTopology :=
  Purelib.Topology.Mesh.EdgeCancellation.triangulateFaces (fun _ : Fin 1 => owner.reverse)

/-- The original metric input retains its actual original form and ordered three-coordinate bank. -/
private def data : Surfaces.Triangulation.FaceData :=
  ⟨form, .cons first (.cons second (.cons third .nil))⟩

/-- The original face adopts the already retained actual triangle before materializing its face caches. -/
private def face : Surfaces.Triangulation.Face topology 0 data :=
  Surfaces.Triangulation.Face.ofTriangle positive (by decide) triangle

/-- The admitted target face adopts the exact original face and actual reversed target topology parent. -/
private def reversedFace := Surfaces.Triangulation.Face.Reversal.ofFace face reversedTopology 0 rfl

/-- The target topology correspondence names the actual original reversed cyclic face. -/
theorem face_original_parent : reversedTopology.faces 0 = (topology.faces 0).reverse := reversedFace.parent_eq

/-- The admitted reversal reads all three same original materialized direction entries in reversed corner order. -/
theorem face_direction_caches : reversedFace.face.directions 0 = face.directions 0 ∧
    reversedFace.face.directions 1 = face.directions 2 ∧ reversedFace.face.directions 2 = face.directions 1 := by
  constructor
  · exact reversedFace.direction_eq 0
  · constructor
    · exact reversedFace.direction_eq 1
    · exact reversedFace.direction_eq 2

/-- The admitted reversal reads the same original materialized quadrances in actual reversed edge order. -/
theorem face_quadrance_caches : reversedFace.face.quadrances 0 = face.quadrances 2 ∧
    reversedFace.face.quadrances 1 = face.quadrances 1 ∧ reversedFace.face.quadrances 2 = face.quadrances 0 := by
  constructor
  · exact reversedFace.quadrance_eq 0
  · constructor
    · exact reversedFace.quadrance_eq 1
    · exact reversedFace.quadrance_eq 2

/-- The target first original edge has the same actual retained quadrance eighteen after reflection and reversal. -/
theorem target_actual_quadrance : reversedFace.face.quadrances 0 = 18 := by
  have source := face.quadrance_eq 2
  have computed : data.form.quadrance (face.triangle.edgeVectorAt 2) = 18 := by
    change (2 : Rational) * (-1) * (-1) + 1 * (-1) * (-2) + 1 * (-2) * (-1) + 3 * (-2) * (-2) = 18
    decide
  exact (reversedFace.quadrance_eq 0).trans (source.trans computed)

/-- The admitted target corner lift is the exact original cached lift at its reversed vertex occurrence. -/
theorem face_corner_transport (position : Fin 3) : reversedFace.face.cornerTurn position =
    face.cornerTurn (Triangles.Metric.Dissection.reversedCorner position) := reversedFace.cornerTurn position

/-- The same original Face direction bank is adopted by its unchanged-chart signed reversal view. -/
theorem face_signed_cache : (Surfaces.Triangulation.Face.Reversal.signed face).directions = face.directions := rfl

/-- The admitted target face retains the actual derived positive half-turn sum. -/
theorem target_face_half_turn :
    Lifted.compose (Lifted.compose (reversedFace.face.cornerTurn 0) (reversedFace.face.cornerTurn 1))
      (reversedFace.face.cornerTurn 2) = Lifted.halfTurn reversedFace.face.positive.2 :=
  reversedFace.face.cornerTurns_halfTurn

/-- The unchanged original chart with swapped vertices is a distinct negatively oriented input. -/
private def negativeData : Surfaces.Triangulation.FaceData :=
  ⟨form, .cons first (.cons third (.cons second .nil))⟩

/-- Original face preparation reports the actual reversed-area violation before any positive face is built. -/
theorem negative_face_rejected :
    (match Surfaces.Triangulation.Face.prepare reversedTopology 0 negativeData with
    | .orientation area _ _ => area = -2
    | _ => False) := by
  rfl

end TestPurelib.Geometry.MetricReversals
