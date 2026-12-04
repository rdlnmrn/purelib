module

public import Purelib.Geometry.Surfaces.Triangulation.Turning.Evaluation
import Purelib.Geometry.Surfaces.Triangulation.Face.Sector
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring
import Purelib.Data.List.Map
import Purelib.Data.List.Nodup
import Purelib.Data.List.Permutation
import Purelib.Geometry.Rational.Plane.Turn.Lifted.Sum

/-! # Complete corner turns from the actual intrinsic edge quadrances -/

public section

namespace Purelib.Geometry.Surfaces.Triangulation.Turning.CommonParameter

open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Plane.Point.Vector (displacement)
open Purelib.Geometry.Rational.Plane.Turn (Direction Lifted)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Corner)

/-- The cached raw turn reads its scalar pairing and norm from the three original metric edges. -/
private theorem turn_quadrances {vertexCount faceCount : Nat}
    {owner : Stokes.Triangulation vertexCount faceCount} {index : Fin faceCount} {data : FaceData}
    (face : Face owner index data) (position : Fin 3) :
    let turn := (face.sector position).corner.turn
    let first := face.quadrances position
    let middle := face.quadrances (Corner.nextPosition position)
    let last := face.quadrances (Corner.previousPosition position)
    turn.re * 2 = first + last - middle ∧ turn.norm = first * last := by
  dsimp only
  rewrite [(face.sector position).corner.turn_eq, face.sector_left_readback, face.sector_right_readback]
  rewrite [face.quadrance_readback position, face.quadrance_readback (Corner.nextPosition position),
    face.quadrance_readback (Corner.previousPosition position), Corner.next_next_position,
    Corner.next_previous_position]
  constructor
  · unfold Gram.turn Gram.quadrance Gram.pairing displacement
    rewrite [data.form.symmetric]
    ring0
  · rewrite [Gram.turn_norm]
    unfold Gram.quadrance Gram.pairing displacement
    ring0

/-- A quadratic pair's real coordinate, norm and positive imaginary sign fix both of its coordinates. -/
private theorem positive_pair_eq {parameter : Rational} (positive : 0 < parameter)
    {source target : Pair Rational parameter} (sourcePositive : 0 < source.im) (targetPositive : 0 < target.im)
    (real : source.re = target.re) (norm : source.norm = target.norm) : source = target := by
  have factored : (source.im - target.im) * (source.im + target.im) * parameter = 0 := by
    calc
      _ = source.norm - target.norm := by
        unfold Pair.norm
        rewrite [real]
        ring0
      _ = 0 := by rewrite [norm]; ring0
  have withoutParameter : (source.im - target.im) * (source.im + target.im) = 0 :=
    Purelib.Data.Rat.Fraction.Field.mul_right_cancel_of_ne positive.ne'
      (factored.trans (by ring0))
  have sumPositive := Arithmetic.add_pos_of_pos_of_nonneg_direct sourcePositive targetPositive.le
  have difference : source.im - target.im = 0 :=
    Purelib.Data.Rat.Fraction.Field.mul_right_cancel_of_ne sumPositive.ne'
      (withoutParameter.trans (by ring0))
  apply Pair.ext real
  calc
    source.im = (source.im - target.im) + target.im := by ring0
    _ = target.im := by rewrite [difference]; ring0

/-- Matching all three actual squared edge lengths preserves the full lifted turn of two positive corners.

The original cached corner data and the positive maps into one common
turning parameter remain operands. Polarization gives the real coordinate
and the product of quadrances gives its quadratic norm. Positivity then
determines the imaginary coordinate in that common field without computing
a root, and both original proper corner lifts have the same zero winding.
-/
theorem corner_eq_of_quadrances {vertexCount sourceCount targetCount : Nat}
    {source : Stokes.Triangulation vertexCount sourceCount} {target : Stokes.Triangulation vertexCount targetCount}
    {sourceInputs : VectorData FaceData sourceCount} {targetInputs : VectorData FaceData targetCount}
    {sourceBank : FaceBank source sourceInputs} {targetBank : FaceBank target targetInputs} {parameter : Rational}
    (left : CommonParameter sourceBank parameter) (right : CommonParameter targetBank parameter)
    (sourceCorner : Corner source) (into : Corner target)
    (first : Realization.edgeQuadrance sourceBank sourceCorner = Realization.edgeQuadrance targetBank into)
    (middle : Realization.edgeQuadrance sourceBank sourceCorner.next = Realization.edgeQuadrance targetBank into.next)
    (last : Realization.edgeQuadrance sourceBank sourceCorner.previous =
      Realization.edgeQuadrance targetBank into.previous) :
    left.corner sourceCorner = right.corner into := by
  let leftFace := sourceBank.get sourceCorner.face
  let rightFace := targetBank.get into.face
  let leftSector := leftFace.sector sourceCorner.position
  let rightSector := rightFace.sector into.position
  let leftMap := left.maps.get sourceCorner.face
  let rightMap := right.maps.get into.face
  let leftValue := leftMap.apply leftSector.corner.turn
  let rightValue := rightMap.apply rightSector.corner.turn
  have leftRead := turn_quadrances leftFace sourceCorner.position
  have rightRead := turn_quadrances rightFace into.position
  change leftFace.quadrances sourceCorner.position = rightFace.quadrances into.position at first
  change leftFace.quadrances (Corner.nextPosition sourceCorner.position) =
    rightFace.quadrances (Corner.nextPosition into.position) at middle
  change leftFace.quadrances (Corner.previousPosition sourceCorner.position) =
    rightFace.quadrances (Corner.previousPosition into.position) at last
  have real : leftValue.re = rightValue.re := by
    change leftSector.corner.turn.re = rightSector.corner.turn.re
    apply Purelib.Data.Rat.Fraction.Field.mul_right_cancel_of_ne (show (2 : Rational) ≠ 0 by decide)
    calc
      _ = _ := leftRead.1
      _ = _ := by rewrite [first, middle, last]; rfl
      _ = _ := rightRead.1.symm
  have norm : leftValue.norm = rightValue.norm := by
    change (leftMap.apply leftSector.corner.turn).norm = (rightMap.apply rightSector.corner.turn).norm
    rewrite [leftMap.apply_norm, rightMap.apply_norm]
    calc
      _ = _ := leftRead.2
      _ = _ := by rewrite [first, last]; rfl
      _ = _ := rightRead.2.symm
  have leftPositive : 0 < leftValue.im :=
    Arithmetic.mul_pos_direct (left.factor_positive sourceCorner.face) leftSector.corner.oriented
  have rightPositive : 0 < rightValue.im :=
    Arithmetic.mul_pos_direct (right.factor_positive into.face) rightSector.corner.oriented
  have pairs := positive_pair_eq left.positive leftPositive rightPositive real norm
  apply Lifted.ext
  · change (Lifted.transport leftMap (left.factor_positive sourceCorner.face) left.positive
        (leftFace.cornerTurn sourceCorner.position)).direction =
      (Lifted.transport rightMap (right.factor_positive into.face) right.positive
        (rightFace.cornerTurn into.position)).direction
    rewrite [← leftFace.sector_lifted, ← rightFace.sector_lifted]
    change Direction.transport leftMap leftSector.corner.direction =
      Direction.transport rightMap rightSector.corner.direction
    change Direction.transport leftMap (Direction.ofPair leftSector.corner.turn leftSector.corner.turn_ne_zero) =
      Direction.transport rightMap (Direction.ofPair rightSector.corner.turn rightSector.corner.turn_ne_zero)
    rewrite [Direction.transport_ofPair, Direction.transport_ofPair]
    exact Direction.ext (congrArg Direction.normalizedPair pairs)
  · exact (left.corner_winding sourceCorner).trans (right.corner_winding into).symm

end Purelib.Geometry.Surfaces.Triangulation.Turning.CommonParameter

namespace Purelib.Geometry.Surfaces.Triangulation.Turning.Expression

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational.Plane.Turn (Lifted)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Corner Gluing LinkOrder Manifold)

/-- A cyclic metric corner correspondence preserves the actual contribution at a checked vertex.

The actual mapped corner occurrences have the same vertex labels and cyclic
successors, and their three original squared lengths therefore agree.
The checked vertex links supply both exhaustive corner inventories. An
explicit permutation of the two lists preserves the complete signed sum,
and the common boundary convention gives the same half-turn count.
-/
theorem vertexContribution_eq_of_metric {vertexCount sourceCount targetCount : Nat}
    {source : Stokes.Triangulation vertexCount sourceCount} {target : Stokes.Triangulation vertexCount targetCount}
    {sourceInputs : VectorData FaceData sourceCount} {targetInputs : VectorData FaceData targetCount}
    {sourceBank : FaceBank source sourceInputs} {targetBank : FaceBank target targetInputs}
    {sourceGluing : Gluing source} {targetGluing : Gluing target}
    {sourceOrders : VectorData (LinkOrder source) vertexCount}
    {targetOrders : VectorData (LinkOrder target) vertexCount}
    (sourceSurface : Manifold sourceGluing sourceOrders) (targetSurface : Manifold targetGluing targetOrders)
    {parameter : Rational} (left : CommonParameter sourceBank parameter) (right : CommonParameter targetBank parameter)
    (map : Corner source → Corner target) (inverse : Corner target → Corner source)
    (leftInverse : ∀ corner, inverse (map corner) = corner)
    (rightInverse : ∀ corner, map (inverse corner) = corner)
    (mapsVertex : ∀ corner, (map corner).vertex = corner.vertex)
    (mapsNext : ∀ corner, map corner.next = (map corner).next)
    (metric : ∀ corner, Realization.edgeQuadrance sourceBank corner = Realization.edgeQuadrance targetBank (map corner))
    (vertex : Fin vertexCount) (closed : (sourceOrders vertex).closed = (targetOrders vertex).closed) :
    (vertexContribution (realization := sourceBank) (orders := sourceOrders) vertex).evaluate left =
      (vertexContribution (realization := targetBank) (orders := targetOrders) vertex).evaluate right := by
  let sourceLink := sourceSurface.links vertex
  let targetLink := targetSurface.links vertex
  have injective (first second : Corner source) (same : map first = map second) : first = second :=
    (leftInverse first).symm.trans ((congrArg inverse same).trans (leftInverse second))
  have ordering : List.Perm ((sourceOrders vertex).corners.map map) (targetOrders vertex).corners := by
    apply Purelib.Data.List.Permutation.of_nodup_mem_iff
      (Purelib.Data.List.Nodup.nodup_map_of_injective injective sourceLink.unique) targetLink.unique
    intro corner
    constructor
    · intro member
      obtain ⟨original, originalMember, same⟩ := Purelib.Data.List.Map.mem_map.mp member
      exact targetLink.member_of_vertex corner
        ((congrArg Corner.vertex same).symm.trans
          ((mapsVertex original).trans (sourceLink.member_vertex original originalMember)))
    · intro member
      have originalVertex : (inverse corner).vertex = vertex :=
        (mapsVertex (inverse corner)).symm.trans
          ((congrArg Corner.vertex (rightInverse corner)).trans (targetLink.member_vertex corner member))
      exact Purelib.Data.List.Map.mem_map.mpr
        ⟨inverse corner, sourceLink.member_of_vertex _ originalVertex, rightInverse corner⟩
  have pointwise (corner : Corner source) : left.corner corner = right.corner (map corner) := by
    have previous : map corner.previous = (map corner).previous := by
      rewrite [← Corner.next_next, ← Corner.next_next, mapsNext, mapsNext]
      rfl
    apply left.corner_eq_of_quadrances right corner (map corner) (metric corner)
    · exact (metric corner.next).trans (congrArg (Realization.edgeQuadrance targetBank) (mapsNext corner))
    · exact (metric corner.previous).trans (congrArg (Realization.edgeQuadrance targetBank) previous)
  have sums : Lifted.sum left.positive left.corner (sourceOrders vertex).corners =
      Lifted.sum right.positive right.corner (targetOrders vertex).corners :=
    (Lifted.sum_congr left.positive _ _ _ (fun corner _ => pointwise corner)).trans
      ((Lifted.sum_map left.positive right.corner map (sourceOrders vertex).corners).symm.trans
        (Lifted.sum_permutation right.positive right.corner ordering))
  have weights : unitWeight (orders := sourceOrders) vertex = unitWeight (orders := targetOrders) vertex :=
    congrArg (fun value : Bool => if value then (2 : Int) else 1) closed
  exact (evaluate_vertexContribution (orders := sourceOrders) left vertex).trans
    ((congrArg₂ Lifted.compose (congrArg (Lifted.multiple (Lifted.halfTurn left.positive)) weights)
       (congrArg Lifted.inverse sums)).trans (evaluate_vertexContribution (orders := targetOrders) right vertex).symm)

end Purelib.Geometry.Surfaces.Triangulation.Turning.Expression
