module

public import Purelib.Geometry.Triangles.Metric.Direction
public import Purelib.Geometry.Rational.Plane.Turn.Lifted
import Purelib.Tactic.Ring
public import Purelib.Geometry.Plane.Metric.Frame.Segment
public import Purelib.Geometry.Plane.Metric.Euclidean
import Purelib.Geometry.Plane.Metric.Lifted
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Scale
import Purelib.Geometry.Rational.Plane.Turn.Lifted.Sum

/-!
# Lifted metric corner sums from actual triangle seams

The positive corners use their original cached turns and the original Gram
determinant. The dissection's two internal seams remain strictly ordered in
the actual metric half plane. Successive normalized products follow those
same seams without a cut crossing, establishing a lifted half turn.
-/

public section

namespace Purelib.Geometry.Triangles.Metric

open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Rational.Plane.Turn (Direction Lifted)
open Purelib.Data.Rat.Fraction (Rational)
open Point.Vector (opposite)
open Point.Determinant (positionDeterminant)

variable {form : Gram Rational} {a b c : Point Rational}

namespace Corner

/-- The canonical positive lifted turn of the original cached corner in its own positive Gram parameter. -/
@[expose] def lifted (positive : form.Positive) (corner : Corner form a b c) : Lifted form.determinant :=
  Lifted.positiveTurn positive.2 corner.direction

end Corner

namespace Dissection

/-- The three original cached corner occurrences compose in their retained cyclic vertex order. -/
@[expose] def liftedSum (positive : form.Positive) (value : Dissection form a b c) : Lifted form.determinant :=
  let first := value.first.lifted positive
  let second := value.second.lifted positive
  let third := value.third.lifted positive
  Lifted.compose (Lifted.compose first second) third

/-- The actual triangle corner sum is a lifted half turn, resolved by the two original dissection seams.

Metric turns from the initial ray preserve the oriented determinant of the
two internal seams. Their strict order makes both actual branch carries zero;
the terminal opposite ray therefore has winding zero rather than an extra
complete turn. No triangle-angle sum is supplied as an input certificate.
-/
theorem liftedSum_eq_halfTurn (positive : form.Positive) (value : Dissection form a b c) :
    value.liftedSum positive = Lifted.halfTurn positive.2 := by
  have firstNonzero := value.first.vectors_nonzero
  have secondNonzero := value.second.vectors_nonzero
  have orientation := value.first.oriented
  rewrite [value.first.turn_eq] at orientation
  change 0 < positionDeterminant value.first.left value.first.right at orientation
  have middleOrientation := value.third.oriented
  rewrite [value.third_turn] at middleOrientation
  change 0 < positionDeterminant value.first.right value.second.left at middleOrientation
  have partialOrientation : 0 < positionDeterminant value.first.left value.second.left := by
    have same : positionDeterminant value.first.left value.second.left =
        positionDeterminant value.first.left value.first.right := by
      rewrite [value.middle_side]
      unfold positionDeterminant
      ring1
    exact same.symm ▸ orientation
  let initial := form.direction positive value.first.left value.first.right firstNonzero.1 firstNonzero.2
  let secondSeam := form.direction positive value.first.left value.second.left firstNonzero.1 secondNonzero.1
  let middle := form.direction positive value.first.right value.second.left firstNonzero.2 secondNonzero.1
  have firstDirection : value.first.direction = initial := value.first.direction_eq positive
  have thirdDirection : value.third.direction = middle :=
    Direction.ext (congrArg Direction.normalizedPair value.third_turn)
  have initialUpper : initial.Upper := .inl
    (form.direction_im_pos positive _ _ firstNonzero.1 firstNonzero.2 orientation)
  have partialUpper : secondSeam.Upper := .inl
    (form.direction_im_pos positive _ _ firstNonzero.1 secondNonzero.1 partialOrientation)
  have firstBeforePartial : Direction.Before initial secondSeam := .inr
    ⟨⟨fun _ => partialUpper, fun _ => initialUpper⟩,
      form.direction_cross_pos positive _ _ _ firstNonzero.1 firstNonzero.2 secondNonzero.1 middleOrientation⟩
  have firstProduct : Direction.multiply positive.2 initial middle = secondSeam :=
    form.direction_compose positive _ _ _ firstNonzero.1 firstNonzero.2 secondNonzero.1
  have firstCarry : Direction.carry positive.2 initial middle = 0 := by
    unfold Direction.carry
    rewrite [firstProduct]
    exact Direction.branchCarry_of_not_before initial secondSeam
      (Direction.before_asymm initial secondSeam firstBeforePartial)
  have endpointNonzero : opposite value.first.left ≠ ⟨0, 0⟩ := by
    rewrite [← value.seams.2.2]
    exact secondNonzero.2
  have secondDirection : value.second.direction = form.direction positive value.second.left
      (opposite value.first.left) secondNonzero.1 endpointNonzero := by
    apply Direction.ext
    change Direction.normalizedPair value.second.turn =
      Direction.normalizedPair (form.turn value.second.left (opposite value.first.left))
    rewrite [value.second.turn_eq, value.seams.2.2]
    rfl
  have lastProduct : Direction.multiply positive.2 secondSeam value.second.direction = Direction.one.opposite := by
    rewrite [secondDirection]
    exact (form.direction_compose positive _ _ _ firstNonzero.1 secondNonzero.1 endpointNonzero).trans
      (form.direction_opposite positive value.first.left firstNonzero.1 endpointNonzero)
  have partialBeforeEnd : Direction.Before secondSeam Direction.one.opposite :=
    .inl ⟨partialUpper, Direction.not_upper_opposite_one⟩
  have lastCarry : Direction.carry positive.2 secondSeam value.second.direction = 0 := by
    unfold Direction.carry
    rewrite [lastProduct]
    exact Direction.branchCarry_of_not_before secondSeam Direction.one.opposite
      (Direction.before_asymm secondSeam Direction.one.opposite partialBeforeEnd)
  unfold liftedSum
  rewrite [Lifted.compose_assoc, Lifted.compose_comm (value.second.lifted positive) (value.third.lifted positive),
    ← Lifted.compose_assoc]
  apply Lifted.ext
  · change Direction.multiply positive.2
      (Direction.multiply positive.2 value.first.direction value.third.direction) value.second.direction =
      Direction.one.opposite
    rewrite [firstDirection, thirdDirection, firstProduct]
    exact lastProduct
  · change 0 + 0 + Direction.carry positive.2 value.first.direction value.third.direction + 0 +
      Direction.carry positive.2 (Direction.multiply positive.2 value.first.direction value.third.direction)
        value.second.direction = 0
    rewrite [firstDirection, thirdDirection, firstProduct, firstCarry, lastCarry]
    rfl

end Dissection

end Purelib.Geometry.Triangles.Metric

namespace Purelib.Geometry.Triangles.Metric.Dissection

open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane.Point.Vector (opposite transform)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)

variable {a b c : Point Rational}
  {change : Pair.ParameterMap Rational Gram.euclidean.determinant 1} {axis : Point Rational}

/-- An actual independently scanned exterior segment is the half-turn complement of its retained Euclidean corner. -/
private theorem exterior_scan_turn (triangle : Dissection Gram.euclidean a b c)
    (frame : Gram.Frame Gram.euclidean change axis) (changePositive : 0 < change.factor)
    (position : Fin 3) (factor : Rational) (factorPositive : 0 < factor)
    {edge : PolynomialEdge} (comparison : Comparison edge 1) (start : edge.start = 0) (stop : edge.stop = 1)
    (value : ∀ time, Path.value edge 1 time =
      let first := transform frame.map.matrix (opposite (triangle.rightVectorAt position))
      let last := transform frame.map.matrix (triangle.edgeVectorAt position)
      Pair.scale factor ⟨first.x + time * (last.x - first.x), first.y + time * (last.y - first.y)⟩) :
    comparison.traversal.turn =
      Lifted.compose (Lifted.halfTurn (by decide : (0 : Rational) < 1))
        (Lifted.positiveTurn Gram.euclidean_positive.2 (triangle.directionAt position)).inverse := by
  let left := opposite (triangle.rightVectorAt position)
  let right := triangle.edgeVectorAt position
  have leftNonzero : left ≠ ⟨0, 0⟩ := by
    intro zero
    apply triangle.rightVectorAt_nonzero position
    have actual := congrArg opposite zero
    exact (Point.Vector.opposite_opposite (triangle.rightVectorAt position)).symm.trans actual
  have rightNonzero : right ≠ ⟨0, 0⟩ := triangle.edgeVectorAt_nonzero position
  have opposed : opposite left ≠ ⟨0, 0⟩ := by
    rewrite [show opposite left = triangle.rightVectorAt position from Point.Vector.opposite_opposite _]
    exact triangle.rightVectorAt_nonzero position
  have oriented : 0 < positionDeterminant left right :=
    (triangle.edge_orientation position).trans_eq (by
      dsimp only [left, right, opposite, positionDeterminant]
      ring1)
  have actual := Gram.Frame.affine_turn Gram.euclidean_positive (by decide) changePositive
    frame left right leftNonzero rightNonzero oriented factor factorPositive comparison start stop value
  have sector := actual.trans (Lifted.transport_same_parameter change changePositive (by decide) _)
  have cornerReading :
      Lifted.positiveTurn Gram.euclidean_positive.2
        (Gram.euclidean.direction Gram.euclidean_positive right (opposite left) rightNonzero opposed) =
      Lifted.positiveTurn Gram.euclidean_positive.2 (triangle.directionAt position) := by
    apply congrArg (Lifted.positiveTurn Gram.euclidean_positive.2)
    apply Direction.ext
    have original := congrArg Direction.value (triangle.directionAt_eq Gram.euclidean_positive position)
    change (triangle.directionAt position).value = Direction.normalizedPair
      (Gram.euclidean.turn right (triangle.rightVectorAt position)) at original
    have vectors := congrArg (Gram.euclidean.turn right)
      (Point.Vector.opposite_opposite (triangle.rightVectorAt position))
    change Direction.normalizedPair (Gram.euclidean.turn right (opposite left)) =
      (triangle.directionAt position).value
    exact (congrArg Direction.normalizedPair vectors).trans original.symm
  have half := Gram.euclidean.positiveTurn_half Gram.euclidean_positive left right
    leftNonzero rightNonzero opposed oriented
  let corner : Lifted (1 : Rational) :=
    Lifted.positiveTurn Gram.euclidean_positive.2 (triangle.directionAt position)
  have composition : Lifted.compose comparison.traversal.turn corner =
        Lifted.halfTurn (by decide : (0 : Rational) < 1) :=
    (congrArg₂ Lifted.compose sector cornerReading.symm).trans half
  have retained := congrArg (fun turn : Lifted (1 : Rational) => Lifted.compose turn corner.inverse) composition
  rewrite [Lifted.compose_assoc comparison.traversal.turn corner corner.inverse,
    Lifted.compose_inverse corner, Lifted.compose_zero] at retained
  exact retained

/-- Six original constant-side and affine-exterior scans derive a full reference turn from the same Euclidean triangle.

The supplied dissection retains its original three points and corner
caches and the same original corner-lift views; the separate retained
frame acts on those exact rays. Every edge,
comparison, positive scale and unit parameter remains supplied. Exterior
occurrences use their actual vertex order one, two, zero after sides zero,
one, two. The geometric half-plane dissection derives the complete lift,
including branch carries, without a proposed turn or crossing count.
-/
theorem reference_scan_sum {Item : Type} {edges : Item → PolynomialEdge}
    (triangle : Dissection Gram.euclidean a b c)
    (frame : Gram.Frame Gram.euclidean change axis) (changePositive : 0 < change.factor)
    (corners : Fin 3 → Lifted (1 : Rational))
    (cornerOriginal : ∀ position, corners position =
      Lifted.positiveTurn Gram.euclidean_positive.2 (triangle.directionAt position))
    (comparisons : ∀ item, Comparison (edges item) 1) (side exterior : Fin 3 → Item)
    (unit : ∀ item, (edges item).start = 0 ∧ (edges item).stop = 1)
    (sideFactor exteriorFactor : Fin 3 → Rational)
    (sidePositive : ∀ position, 0 < sideFactor position)
    (exteriorPositive : ∀ position, 0 < exteriorFactor position)
    (sideValue : ∀ position time, Path.value (edges (side position)) 1 time =
      let vector := transform frame.map.matrix (triangle.edgeVectorAt position)
      Pair.scale (sideFactor position) ⟨vector.x, vector.y⟩)
    (exteriorValue : ∀ position time, Path.value (edges (exterior position)) 1 time =
      let first := transform frame.map.matrix (opposite (triangle.rightVectorAt position))
      let last := transform frame.map.matrix (triangle.edgeVectorAt position)
      Pair.scale (exteriorFactor position)
        ⟨first.x + time * (last.x - first.x), first.y + time * (last.y - first.y)⟩) :
    Lifted.sum (by decide : (0 : Rational) < 1) (fun item => (comparisons item).traversal.turn)
      [side 0, exterior 1, side 1, exterior 2, side 2, exterior 0] =
        Lifted.fullTurn (by decide : (0 : Rational) < 1) := by
  have sideTurn (position : Fin 3) : (comparisons (side position)).traversal.turn =
      Lifted.zero (by decide : (0 : Rational) < 1) := by
    apply (comparisons (side position)).turn_of_positive_ray
      (let vector := transform frame.map.matrix (triangle.edgeVectorAt position);
        (⟨vector.x, vector.y⟩ : Pair Rational 1))
      (fun _ => sideFactor position) (fun _ _ => sidePositive position)
    intro time _inside
    exact sideValue position time
  have exteriorTurn (position : Fin 3) : (comparisons (exterior position)).traversal.turn =
      Lifted.compose (Lifted.halfTurn (by decide : (0 : Rational) < 1)) (corners position).inverse :=
    (exterior_scan_turn triangle frame changePositive position
      (exteriorFactor position) (exteriorPositive position) (comparisons (exterior position))
      (unit (exterior position)).1 (unit (exterior position)).2 (exteriorValue position)).trans
        (congrArg (fun turn : Lifted (1 : Rational) =>
          Lifted.compose (Lifted.halfTurn (by decide)) turn.inverse) (cornerOriginal position).symm)
  have first := sideTurn 0
  have second := sideTurn 1
  have third := sideTurn 2
  have firstExterior := exteriorTurn 1
  have secondExterior := exteriorTurn 2
  have thirdExterior := exteriorTurn 0
  have half : Lifted.compose (Lifted.compose (corners 0) (corners 1)) (corners 2) =
      Lifted.halfTurn (by decide : (0 : Rational) < 1) := by
    rewrite [cornerOriginal 0, cornerOriginal 1, cornerOriginal 2]
    change Lifted.compose
      (Lifted.compose (Lifted.positiveTurn Gram.euclidean_positive.2 (triangle.directionAt 0))
        (Lifted.positiveTurn Gram.euclidean_positive.2 (triangle.directionAt 1)))
      (Lifted.positiveTurn Gram.euclidean_positive.2 (triangle.directionAt 2)) = _
    rewrite [triangle.directionAt_first, triangle.directionAt_second, triangle.directionAt_third]
    exact triangle.liftedSum_eq_halfTurn Gram.euclidean_positive
  have cyclic : Lifted.compose (Lifted.compose (corners 1) (corners 2)) (corners 0) =
      Lifted.halfTurn (by decide : (0 : Rational) < 1) :=
    (Lifted.compose_comm (Lifted.compose (corners 1) (corners 2)) (corners 0)).trans
      ((Lifted.compose_assoc (corners 0) (corners 1) (corners 2)).symm.trans half)
  change Lifted.compose (comparisons (side 0)).traversal.turn
    (Lifted.compose (comparisons (exterior 1)).traversal.turn
      (Lifted.compose (comparisons (side 1)).traversal.turn
        (Lifted.compose (comparisons (exterior 2)).traversal.turn
          (Lifted.compose (comparisons (side 2)).traversal.turn
            (Lifted.compose (comparisons (exterior 0)).traversal.turn (Lifted.zero (by decide))))))) = _
  rewrite [first, second, third, firstExterior, secondExterior, thirdExterior,
    Lifted.zero_compose, Lifted.zero_compose, Lifted.zero_compose, Lifted.compose_zero]
  exact Lifted.three_complements (by decide) _ _ _ cyclic

end Purelib.Geometry.Triangles.Metric.Dissection

namespace Purelib.Geometry.Triangles.Metric.Corner

open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane.Point.Vector (opposite transform)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)

variable {form : Gram Rational} {a b c : Point Rational} {parameter : Rational}
  {change : Pair.ParameterMap Rational form.determinant parameter} {axis : Point Rational}

/-- An independently scanned framed exterior segment complements its original metric corner.

The whole affine value law uses the retained corner vectors and frame.
Positive parameter transport retains the full original corner lift,
including its cut and endpoints, in the scan's actual quadratic parameter.
The source and target positive parameters need not coincide.
-/
theorem exterior_scan_turn (positive : form.Positive) (targetPositive : 0 < parameter)
    (changePositive : 0 < change.factor) (frame : Gram.Frame form change axis)
    (corner : Corner form a b c) (factor : Rational) (factorPositive : 0 < factor)
    {edge : PolynomialEdge} (comparison : Comparison edge parameter)
    (start : edge.start = 0) (stop : edge.stop = 1)
    (value : ∀ time, Path.value edge parameter time =
      let first := transform frame.map.matrix (opposite corner.right)
      let last := transform frame.map.matrix corner.left
      Pair.scale factor ⟨first.x + time * (last.x - first.x), first.y + time * (last.y - first.y)⟩) :
    comparison.traversal.turn =
      Lifted.compose (Lifted.halfTurn targetPositive)
        (Lifted.transport change changePositive targetPositive (corner.lifted positive)).inverse := by
  let left := opposite corner.right
  let right := corner.left
  have leftNonzero : left ≠ ⟨0, 0⟩ := by
    intro zero
    apply corner.vectors_nonzero.2
    have actual := congrArg opposite zero
    exact (Point.Vector.opposite_opposite corner.right).symm.trans actual
  have rightNonzero : right ≠ ⟨0, 0⟩ := corner.vectors_nonzero.1
  have oppositeLeft : opposite left = corner.right := Point.Vector.opposite_opposite corner.right
  have opposed : opposite left ≠ ⟨0, 0⟩ := by
    rewrite [oppositeLeft]
    exact corner.vectors_nonzero.2
  have orientation := corner.oriented
  rewrite [corner.turn_eq] at orientation
  change 0 < positionDeterminant corner.left corner.right at orientation
  have oriented : 0 < positionDeterminant left right := orientation.trans_eq (by
    dsimp only [left, right, opposite, positionDeterminant]
    ring1)
  have actual := Gram.Frame.affine_turn positive targetPositive changePositive frame
    left right leftNonzero rightNonzero oriented factor factorPositive comparison start stop value
  have cornerReading :
      Lifted.positiveTurn positive.2
        (form.direction positive right (opposite left) rightNonzero opposed) = corner.lifted positive := by
    apply congrArg (Lifted.positiveTurn positive.2)
    apply Direction.ext
    change Direction.normalizedPair (form.turn right (opposite left)) =
      Direction.normalizedPair corner.turn
    exact congrArg Direction.normalizedPair
      ((congrArg (form.turn corner.left) oppositeLeft).trans corner.turn_eq.symm)
  have half := form.positiveTurn_half positive left right leftNonzero rightNonzero opposed oriented
  have transported := congrArg (Lifted.transport change changePositive targetPositive) half
  rewrite [Lifted.transport_compose, cornerReading, Lifted.transport_halfTurn] at transported
  let retained := Lifted.transport change changePositive targetPositive (corner.lifted positive)
  have composition : Lifted.compose comparison.traversal.turn retained = Lifted.halfTurn targetPositive :=
    (congrArg (fun turn => Lifted.compose turn retained) actual).trans transported
  have result := congrArg (fun turn : Lifted parameter => Lifted.compose turn retained.inverse) composition
  rewrite [Lifted.compose_assoc comparison.traversal.turn retained retained.inverse,
    Lifted.compose_inverse retained, Lifted.compose_zero] at result
  exact result

end Purelib.Geometry.Triangles.Metric.Corner

public section

namespace Purelib.Geometry.Triangles.Metric.Dissection

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Plane.Point.Vector (opposite transform)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Algebra.Quadratic (Pair)

/-- A retained triangle and its actual frame calibrate six independent scans in their positive target parameter.

The three constant-side and affine-exterior occurrences use the original
dissection vectors. Each exterior scan complements its same transported
corner. The original half-turn partition and parameter transport derive
one complete lift, with no turn, count or boundary-source premise.
-/
theorem reference_scan_sum_of_parameter
    {form : Gram Rational} {a b c : Point Rational} {parameter : Rational}
    {change : Pair.ParameterMap Rational form.determinant parameter} {axis : Point Rational}
    {Item : Type} {edges : Item → PolynomialEdge}
    (positive : form.Positive) (targetPositive : 0 < parameter)
    (triangle : Dissection form a b c) (frame : Gram.Frame form change axis)
    (changePositive : 0 < change.factor)
    (comparisons : ∀ item, Comparison (edges item) parameter) (side exterior : Fin 3 → Item)
    (unit : ∀ item, (edges item).start = 0 ∧ (edges item).stop = 1)
    (sideFactor : Fin 3 → Rational → Rational) (exteriorFactor : Fin 3 → Rational)
    (sidePositive : ∀ position time, (comparisons (side position)).interval.Contains time →
      0 < sideFactor position time)
    (exteriorPositive : ∀ position, 0 < exteriorFactor position)
    (sideValue : ∀ position time, Path.value (edges (side position)) parameter time =
      let vector := transform frame.map.matrix (triangle.edgeVectorAt position)
      Pair.scale (sideFactor position time) ⟨vector.x, vector.y⟩)
    (exteriorValue : ∀ position time, Path.value (edges (exterior position)) parameter time =
      let first := transform frame.map.matrix (opposite (triangle.rightVectorAt position))
      let last := transform frame.map.matrix (triangle.edgeVectorAt position)
      Pair.scale (exteriorFactor position)
        ⟨first.x + time * (last.x - first.x), first.y + time * (last.y - first.y)⟩) :
    Lifted.sum targetPositive (fun item => (comparisons item).traversal.turn)
      [side 0, exterior 1, side 1, exterior 2, side 2, exterior 0] = Lifted.fullTurn targetPositive := by
  let corners := fun position : Fin 3 => Lifted.transport change changePositive targetPositive
    (Lifted.positiveTurn positive.2 (triangle.directionAt position))
  have sideTurn (position : Fin 3) : (comparisons (side position)).traversal.turn =
      Lifted.zero targetPositive := by
    apply (comparisons (side position)).turn_of_positive_ray
      (let vector := transform frame.map.matrix (triangle.edgeVectorAt position);
        (⟨vector.x, vector.y⟩ : Pair Rational parameter))
      (sideFactor position) (sidePositive position)
    intro time _inside
    exact sideValue position time
  have exteriorTurn (position : Fin 3) : (comparisons (exterior position)).traversal.turn =
      Lifted.compose (Lifted.halfTurn targetPositive) (corners position).inverse := by
    rcases (by decide : ∀ selected : Fin 3, selected = 0 ∨ selected = 1 ∨ selected = 2) position with
      rfl | rfl | rfl
    · have actual := Corner.exterior_scan_turn positive targetPositive changePositive frame triangle.first
        (exteriorFactor 0) (exteriorPositive 0) (comparisons (exterior 0))
        (unit (exterior 0)).1 (unit (exterior 0)).2 (exteriorValue 0)
      dsimp only [corners]
      rewrite [triangle.directionAt_first]
      exact actual
    · have actual := Corner.exterior_scan_turn positive targetPositive changePositive frame triangle.second
        (exteriorFactor 1) (exteriorPositive 1) (comparisons (exterior 1))
        (unit (exterior 1)).1 (unit (exterior 1)).2 (exteriorValue 1)
      dsimp only [corners]
      rewrite [triangle.directionAt_second]
      exact actual
    · have actual := Corner.exterior_scan_turn positive targetPositive changePositive frame triangle.third
        (exteriorFactor 2) (exteriorPositive 2) (comparisons (exterior 2))
        (unit (exterior 2)).1 (unit (exterior 2)).2 (exteriorValue 2)
      dsimp only [corners]
      rewrite [triangle.directionAt_third]
      exact actual
  have sourceHalf := triangle.liftedSum_eq_halfTurn positive
  change Lifted.compose (Lifted.compose (Corner.lifted positive triangle.first)
      (Corner.lifted positive triangle.second)) (Corner.lifted positive triangle.third) =
    Lifted.halfTurn positive.2 at sourceHalf
  have half := congrArg (Lifted.transport change changePositive targetPositive) sourceHalf
  rewrite [Lifted.transport_compose, Lifted.transport_compose, Lifted.transport_halfTurn] at half
  have cornerFirst : corners 0 = Lifted.transport change changePositive targetPositive
      (Corner.lifted positive triangle.first) := by
    dsimp only [corners]
    rewrite [triangle.directionAt_first]
    rfl
  have cornerSecond : corners 1 = Lifted.transport change changePositive targetPositive
      (Corner.lifted positive triangle.second) := by
    dsimp only [corners]
    rewrite [triangle.directionAt_second]
    rfl
  have cornerThird : corners 2 = Lifted.transport change changePositive targetPositive
      (Corner.lifted positive triangle.third) := by
    dsimp only [corners]
    rewrite [triangle.directionAt_third]
    rfl
  have transportedHalf : Lifted.compose (Lifted.compose (corners 0) (corners 1)) (corners 2) =
      Lifted.halfTurn targetPositive := by
    rewrite [cornerFirst, cornerSecond, cornerThird]
    exact half
  have cyclic : Lifted.compose (Lifted.compose (corners 1) (corners 2)) (corners 0) =
      Lifted.halfTurn targetPositive :=
    (Lifted.compose_comm (Lifted.compose (corners 1) (corners 2)) (corners 0)).trans
      ((Lifted.compose_assoc (corners 0) (corners 1) (corners 2)).symm.trans transportedHalf)
  change Lifted.compose (comparisons (side 0)).traversal.turn
    (Lifted.compose (comparisons (exterior 1)).traversal.turn
      (Lifted.compose (comparisons (side 1)).traversal.turn
        (Lifted.compose (comparisons (exterior 2)).traversal.turn
          (Lifted.compose (comparisons (side 2)).traversal.turn
            (Lifted.compose (comparisons (exterior 0)).traversal.turn (Lifted.zero targetPositive)))))) = _
  rewrite [sideTurn 0, sideTurn 1, sideTurn 2, exteriorTurn 1, exteriorTurn 2, exteriorTurn 0,
    Lifted.zero_compose, Lifted.zero_compose, Lifted.zero_compose, Lifted.compose_zero]
  exact Lifted.three_complements targetPositive _ _ _ cyclic

end Purelib.Geometry.Triangles.Metric.Dissection

end

public section

namespace Purelib.Geometry.Triangles.Metric.Corner

open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane.Point.Vector (opposite transform)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)

variable {form : Gram Rational} {a b c : Point Rational} {parameter : Rational}
  {change : Pair.ParameterMap Rational form.determinant parameter} {axis : Point Rational}

/-- A pointwise positively cleared exterior scan retains its original corner's complete half-turn complement.

The actual interval, original cover and endpoint samples remain operands.
The clearing may vary with the retained denominator; positivity only on
that same interval suffices. No constant representation, new scan or
prescribed lift is required.
-/
theorem exterior_scan_turn_of_positive_scale (positive : form.Positive) (targetPositive : 0 < parameter)
    (changePositive : 0 < change.factor) (frame : Gram.Frame form change axis)
    (corner : Corner form a b c) {edge : PolynomialEdge} (comparison : Comparison edge parameter)
    (factor : Rational → Rational)
    (factorPositive : ∀ time, comparison.interval.Contains time → 0 < factor time)
    (start : edge.start = 0) (stop : edge.stop = 1)
    (value : ∀ time, comparison.interval.Contains time → Path.value edge parameter time =
      let first := transform frame.map.matrix (opposite corner.right)
      let last := transform frame.map.matrix corner.left
      Pair.scale (factor time) ⟨first.x + time * (last.x - first.x), first.y + time * (last.y - first.y)⟩) :
    comparison.traversal.turn =
      Lifted.compose (Lifted.halfTurn targetPositive)
        (Lifted.transport change changePositive targetPositive (corner.lifted positive)).inverse := by
  let left := opposite corner.right
  let right := corner.left
  have leftNonzero : left ≠ ⟨0, 0⟩ := by
    intro zero
    apply corner.vectors_nonzero.2
    have actual := congrArg opposite zero
    exact (Point.Vector.opposite_opposite corner.right).symm.trans actual
  have rightNonzero : right ≠ ⟨0, 0⟩ := corner.vectors_nonzero.1
  have oppositeLeft : opposite left = corner.right := Point.Vector.opposite_opposite corner.right
  have opposed : opposite left ≠ ⟨0, 0⟩ := by
    rewrite [oppositeLeft]
    exact corner.vectors_nonzero.2
  have orientation := corner.oriented
  rewrite [corner.turn_eq] at orientation
  change 0 < positionDeterminant corner.left corner.right at orientation
  have oriented : 0 < positionDeterminant left right := orientation.trans_eq (by
    dsimp only [left, right, opposite, positionDeterminant]
    ring1)
  have actual := Gram.Frame.affine_turn_of_positive_scale positive targetPositive changePositive frame
    left right leftNonzero rightNonzero oriented comparison start stop factor factorPositive value
  have cornerReading :
      Lifted.positiveTurn positive.2
        (form.direction positive right (opposite left) rightNonzero opposed) = corner.lifted positive := by
    apply congrArg (Lifted.positiveTurn positive.2)
    apply Direction.ext
    change Direction.normalizedPair (form.turn right (opposite left)) =
      Direction.normalizedPair corner.turn
    exact congrArg Direction.normalizedPair
      ((congrArg (form.turn corner.left) oppositeLeft).trans corner.turn_eq.symm)
  have half := form.positiveTurn_half positive left right leftNonzero rightNonzero opposed oriented
  have transported := congrArg (Lifted.transport change changePositive targetPositive) half
  rewrite [Lifted.transport_compose, cornerReading, Lifted.transport_halfTurn] at transported
  let retained := Lifted.transport change changePositive targetPositive (corner.lifted positive)
  have composition : Lifted.compose comparison.traversal.turn retained = Lifted.halfTurn targetPositive :=
    (congrArg (fun turn => Lifted.compose turn retained) actual).trans transported
  have result := congrArg (fun turn : Lifted parameter => Lifted.compose turn retained.inverse) composition
  rewrite [Lifted.compose_assoc comparison.traversal.turn retained retained.inverse,
    Lifted.compose_inverse retained, Lifted.compose_zero] at result
  exact result

end Purelib.Geometry.Triangles.Metric.Corner

end
