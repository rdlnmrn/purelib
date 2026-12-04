module

public import Purelib.Geometry.Triangles.Metric.Lifted
public import Purelib.Geometry.Triangles.InteriorPoint
import Purelib.Geometry.Plane.Metric.Lifted
import Purelib.Geometry.Rational.Plane.Turn.Lifted.Sum
import Purelib.Data.List.Permutation
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Rational insertion into an original metric triangle

The three new triangles retain the original Gram form and the same supplied
barycentric point. Their computed corner caches split each original vertex
sector, including its integer lift, without changing any old metric chart.
-/

public section

namespace Purelib.Geometry.Triangles.Metric

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.List
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Rational.Plane.Turn (Direction Lifted)
open Point.Vector (displacement)
open Point.Determinant (positionDeterminant)

variable {form : Gram Rational} {a b c p : Point Rational}

namespace Corner

/-- Two actual oriented subcorners with the same internal endpoint split the original lifted corner.

Their common base and indexed vertices identify the actual three rays. The
strict orientations resolve the branch carry through the metric order laws.
-/
theorem lifted_split (positive : form.Positive) (original : Corner form a b c)
    (first : Corner form a b p) (second : Corner form a p c) :
    Lifted.compose (first.lifted positive) (second.lifted positive) = original.lifted positive := by
  have originalOrientation := original.oriented
  rewrite [original.turn_readback] at originalOrientation
  change 0 < positionDeterminant (displacement a b) (displacement a c) at originalOrientation
  have firstOrientation := first.oriented
  rewrite [first.turn_readback] at firstOrientation
  change 0 < positionDeterminant (displacement a b) (displacement a p) at firstOrientation
  have secondOrientation := second.oriented
  rewrite [second.turn_readback] at secondOrientation
  change 0 < positionDeterminant (displacement a p) (displacement a c) at secondOrientation
  have originalNonzero := corner_vectors_nonzero a b c originalOrientation
  have firstNonzero := corner_vectors_nonzero a b p firstOrientation
  have originalDirection : original.direction = form.direction positive
      (displacement a b) (displacement a c) originalNonzero.1 originalNonzero.2 := by
    apply Direction.ext
    change Direction.normalizedPair original.turn = Direction.normalizedPair (corner form a b c)
    rewrite [original.turn_readback]
    rfl
  have firstDirection : first.direction = form.direction positive
      (displacement a b) (displacement a p) originalNonzero.1 firstNonzero.2 := by
    apply Direction.ext
    change Direction.normalizedPair first.turn = Direction.normalizedPair (corner form a b p)
    rewrite [first.turn_readback]
    rfl
  have secondDirection : second.direction = form.direction positive
      (displacement a p) (displacement a c) firstNonzero.2 originalNonzero.2 := by
    apply Direction.ext
    change Direction.normalizedPair second.turn = Direction.normalizedPair (corner form a p c)
    rewrite [second.turn_readback]
    rfl
  unfold lifted
  rewrite [firstDirection, secondDirection, originalDirection]
  exact form.positiveTurn_split positive _ _ _ originalNonzero.1 firstNonzero.2 originalNonzero.2
    firstOrientation secondOrientation originalOrientation

end Corner

set_option genInjectivity false in
/-- The cached metric triangles of an insertion into one retained original triangle.

Each target uses the original Gram form and the same retained interior point.
The original dissection remains an index, so its caches are adopted directly.
-/
structure Insertion (original : Dissection form a b c) (interior : InteriorPoint a b c) where
  /-- The first old edge and its computed triangle to the retained interior point. -/
  first : Dissection form a b interior.point
  /-- The second old edge and its computed triangle to the retained interior point. -/
  second : Dissection form b c interior.point
  /-- The third old edge and its computed triangle to the retained interior point. -/
  third : Dissection form c a interior.point

constructive_injectivity Insertion

namespace Insertion

variable {original : Dissection form a b c} {interior : InteriorPoint a b c}

/-- Compute the three new corner banks from the retained positive barycentric point. -/
@[expose] def ofInterior (positive : form.Positive) (original : Dissection form a b c)
    (interior : InteriorPoint a b c) : Insertion original interior :=
  let orientation : 0 < positionDeterminant (displacement a b) (displacement a c) := by
    have orientation := original.first.oriented
    rewrite [original.first.turn_readback] at orientation
    exact orientation
  let orientations := interior.oriented orientation
  ⟨Dissection.ofVertices form positive a b interior.point orientations.1,
    Dissection.ofVertices form positive b c interior.point orientations.2.1,
    Dissection.ofVertices form positive c a interior.point orientations.2.2⟩

/-- The two new sectors at the original first vertex preserve its complete lifted corner. -/
theorem first_corner (positive : form.Positive) (value : Insertion original interior) :
    Lifted.compose (value.first.first.lifted positive) (value.third.second.lifted positive) =
      original.first.lifted positive :=
  Corner.lifted_split positive original.first value.first.first value.third.second

/-- The two new sectors at the original second vertex preserve its complete lifted corner. -/
theorem second_corner (positive : form.Positive) (value : Insertion original interior) :
    Lifted.compose (value.second.first.lifted positive) (value.first.second.lifted positive) =
      original.second.lifted positive :=
  Corner.lifted_split positive original.second value.second.first value.first.second

/-- The two new sectors at the original third vertex preserve its complete lifted corner. -/
theorem third_corner (positive : form.Positive) (value : Insertion original interior) :
    Lifted.compose (value.third.first.lifted positive) (value.second.second.lifted positive) =
      original.third.lifted positive :=
  Corner.lifted_split positive original.third value.third.first value.second.second

/-- The three actual child sectors meeting at the inserted point, in their retained face order. -/
@[expose] def interiorSum (positive : form.Positive) (value : Insertion original interior) :
    Lifted form.determinant :=
  Lifted.compose (Lifted.compose (value.first.third.lifted positive) (value.second.third.lifted positive))
    (value.third.third.lifted positive)

/-- The actual nine child corner occurrences regroup into the retained old corners and inserted sectors. -/
private theorem corner_regroup (positive : form.Positive) (value : Insertion original interior) :
    Lifted.compose (Lifted.compose (value.first.liftedSum positive) (value.second.liftedSum positive))
        (value.third.liftedSum positive) =
      Lifted.compose (original.liftedSum positive) (value.interiorSum positive) := by
  let corners : Fin 9 → Lifted form.determinant := fun index => match index.val with
    | 0 => value.first.first.lifted positive
    | 1 => value.first.second.lifted positive
    | 2 => value.first.third.lifted positive
    | 3 => value.second.first.lifted positive
    | 4 => value.second.second.lifted positive
    | 5 => value.second.third.lifted positive
    | 6 => value.third.first.lifted positive
    | 7 => value.third.second.lifted positive
    | _ => value.third.third.lifted positive
  let source : List (Fin 9) := [0, 1, 2, 3, 4, 5, 6, 7, 8]
  let target : List (Fin 9) := [0, 7, 3, 1, 6, 4, 2, 5, 8]
  have ordering : List.Perm source target := by
    apply List.Perm.cons 0
    apply List.Perm.trans
      (Permutation.symm (Permutation.move_head 7 [1, 2, 3, 4, 5, 6] [8]))
    apply List.Perm.cons 7
    apply List.Perm.trans
      (Permutation.symm (Permutation.move_head 3 [1, 2] [4, 5, 6, 8]))
    apply List.Perm.cons 3
    apply List.Perm.cons 1
    apply List.Perm.trans
      (Permutation.symm (Permutation.move_head 6 [2, 4, 5] [8]))
    apply List.Perm.cons 6
    exact Permutation.symm (Permutation.move_head 4 [2] [5, 8])
  have ordered := Lifted.sum_permutation positive.2 corners ordering
  have sourceGrouping : Lifted.sum positive.2 corners source =
      Lifted.compose (Lifted.compose (value.first.liftedSum positive) (value.second.liftedSum positive))
        (value.third.liftedSum positive) := by
    dsimp only [source, Lifted.sum, corners, Dissection.liftedSum]
    rewrite [Lifted.compose_zero]
    simp only [Lifted.compose_assoc, -eq_self, -iff_self]
    rfl
  have targetGrouping : Lifted.sum positive.2 corners target =
      Lifted.compose
        (Lifted.compose
          (Lifted.compose (value.first.first.lifted positive) (value.third.second.lifted positive))
          (Lifted.compose (value.second.first.lifted positive) (value.first.second.lifted positive)))
        (Lifted.compose
          (Lifted.compose (value.third.first.lifted positive) (value.second.second.lifted positive))
          (value.interiorSum positive)) := by
    dsimp only [target, Lifted.sum, corners, interiorSum]
    rewrite [Lifted.compose_zero]
    simp only [Lifted.compose_assoc, -eq_self, -iff_self]
    rfl
  rewrite [sourceGrouping, targetGrouping, value.first_corner positive, value.second_corner positive,
    value.third_corner positive] at ordered
  exact ordered.trans (Lifted.compose_assoc _ _ _).symm

/-- The inserted interior star has one complete turn, including its winding.

The nine actual child corners give three half turns. Their preserved old
corners give one half turn, so cancellation leaves precisely one full turn
at the inserted point. This uses local splitting rather than a surface total.
-/
theorem interiorSum_eq_fullTurn (positive : form.Positive) (value : Insertion original interior) :
    value.interiorSum positive = Lifted.fullTurn positive.2 := by
  have regrouped := value.corner_regroup positive
  rewrite [value.first.liftedSum_eq_halfTurn positive, value.second.liftedSum_eq_halfTurn positive,
    value.third.liftedSum_eq_halfTurn positive, original.liftedSum_eq_halfTurn positive] at regrouped
  apply Lifted.compose_left_cancel (Lifted.halfTurn positive.2)
  calc
    _ = Lifted.compose (Lifted.compose (Lifted.halfTurn positive.2) (Lifted.halfTurn positive.2))
        (Lifted.halfTurn positive.2) := regrouped.symm
    _ = Lifted.compose (Lifted.halfTurn positive.2)
        (Lifted.compose (Lifted.halfTurn positive.2) (Lifted.halfTurn positive.2)) :=
      Lifted.compose_assoc _ _ _
    _ = _ := by rewrite [Lifted.halfTurn_compose]; rfl

/-- The new interior vertex's full-turn defect is zero in the original metric parameter. -/
theorem interiorDefect_eq_zero (positive : form.Positive) (value : Insertion original interior) :
    Lifted.compose (Lifted.fullTurn positive.2) (value.interiorSum positive).inverse =
      Lifted.zero positive.2 := by
  rewrite [value.interiorSum_eq_fullTurn positive]
  exact Lifted.compose_inverse _

end Insertion

end Purelib.Geometry.Triangles.Metric
