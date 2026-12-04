module

public import Purelib.Geometry.Triangles.Metric.Lifted
public import Purelib.Geometry.Plane.Metric.Isometry
public import Purelib.Geometry.Rational.Plane.Turn.Lifted.Parameter
public import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
import Purelib.Data.Gaussian.Basic
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Segment
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.LinearAlgebra.Coordinates2.Invertible
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-!
# Isometric transport of actual retained triangle corners

The original oriented chart isometry maps the cached vectors and cached turn
of each original corner. The transported corner remains indexed by the actual
mapped vertices. Normalized directions and lifted sums commute with the same
retained parameter map, including their signed integer winding.
-/

public section

namespace Purelib.Geometry.Triangles.Metric

open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.Geometry.Rational.Plane.Turn (Direction Lifted)
open Purelib.Algebra.Quadratic
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Point.Vector (transform displacement)
open Point.Determinant (positionDeterminant)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Geometry.Rational.Plane.Turn.Path (value)
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)

variable {source target : Gram Rational} {map : Matrix2.Invertible Rational} {a b c : Point Rational}

namespace Corner

/-- Transport the original cached vectors and turn to the actual isometric images of its three vertices. -/
@[expose] def transport (isometry : Gram.Isometry source target map) (corner : Corner source a b c) :
    Corner target (transform map.matrix a) (transform map.matrix b) (transform map.matrix c) :=
  let left := transform map.matrix corner.left
  let right := transform map.matrix corner.right
  let turn := isometry.parameterMap.apply corner.turn
  { left
    left_eq := (congrArg (transform map.matrix) corner.left_eq).trans
      (Point.Vector.transform_displacement map.matrix a b).symm
    right
    right_eq := (congrArg (transform map.matrix) corner.right_eq).trans
      (Point.Vector.transform_displacement map.matrix a c).symm
    turn
    turn_eq := (congrArg isometry.parameterMap.apply corner.turn_eq).trans
      (isometry.turn corner.left corner.right).symm
    oriented := Arithmetic.mul_pos_direct isometry.positive corner.oriented }

/-- The transported left vector is the actual matrix image of that same original cached vector. -/
theorem transport_left (isometry : Gram.Isometry source target map) (corner : Corner source a b c) :
    (transport isometry corner).left = transform map.matrix corner.left := rfl

/-- The transported right vector is the actual matrix image of that same original cached vector. -/
theorem transport_right (isometry : Gram.Isometry source target map) (corner : Corner source a b c) :
    (transport isometry corner).right = transform map.matrix corner.right := rfl

/-- The transported turn consumes the original cached turn through the isometry's retained parameter factor. -/
theorem transport_turn (isometry : Gram.Isometry source target map) (corner : Corner source a b c) :
    (transport isometry corner).turn = isometry.parameterMap.apply corner.turn := rfl

/-- The transported corner direction is the image of the original cache under the same parameter map. -/
theorem transport_direction (isometry : Gram.Isometry source target map) (corner : Corner source a b c) :
    (transport isometry corner).direction = Direction.transport isometry.parameterMap corner.direction :=
  (Direction.transport_ofPair isometry.parameterMap corner.turn corner.turn_ne_zero).symm

/-- Isometric transport of the actual positive lifted corner preserves its zero winding and retained direction image. -/
theorem transport_lifted (isometry : Gram.Isometry source target map)
    (sourcePositive : source.Positive) (targetPositive : target.Positive) (corner : Corner source a b c) :
    (transport isometry corner).lifted targetPositive =
      Lifted.transport isometry.parameterMap isometry.positive targetPositive.2 (corner.lifted sourcePositive) :=
  Lifted.ext (transport_direction isometry corner) rfl


/-- A signed metric pullback identifies the full turn of an independently scanned affine corner.

The original metric corner, coordinate matrix and positive parameter map
remain supplied. Actual pullback, determinant and endpoint coordinate
readbacks derive the strict whole-segment sector, including reversal for
a negative determinant. The original scan determines the complete lift;
no endpoint-only winding or desired turn equation is assumed.
-/
theorem pullback_comparison_turn (sourcePositive : source.Positive) (targetPositive : target.Positive)
    (canonical : target.matrix = ⟨1, 0, 0, target.determinant⟩)
    (matrixOriginal : source.matrix = (target.pullback map.matrix).matrix)
    (change : Pair.ParameterMap Rational source.determinant target.determinant)
    (changePositive : 0 < change.factor) (reversed : Bool)
    (factorOriginal : change.factor = if reversed then -map.matrix.determinant else map.matrix.determinant)
    (corner : Corner source a b c) (first last : Canonical)
    (firstOriginal : (⟨first.re, first.im⟩ : Point Rational) = transform map.matrix corner.left)
    (lastOriginal : (⟨last.re, last.im⟩ : Point Rational) = transform map.matrix corner.right)
    (edge : PolynomialEdge) (comparison : Comparison edge target.determinant)
    (real : ∀ time, edge.realPart.eval time = first.re + time * (last.re - first.re))
    (imaginary : ∀ time, edge.imagPart.eval time = first.im + time * (last.im - first.im))
    (start : edge.start = 0) (stop : edge.stop = 1) :
    comparison.traversal.turn = if reversed then
      (Lifted.transport change changePositive targetPositive.2 (corner.lifted sourcePositive)).inverse
    else Lifted.transport change changePositive targetPositive.2 (corner.lifted sourcePositive) := by
  have sourceOriginal : source = target.pullback map.matrix :=
    Gram.eq_of_matrix_eq source (target.pullback map.matrix) matrixOriginal
  have pairing : target.pairing ⟨first.re, first.im⟩ ⟨last.re, last.im⟩ = corner.turn.re := by
    rewrite [firstOriginal, lastOriginal, ← target.pullback_pairing, ← sourceOriginal, corner.turn_eq]
    rfl
  have determinant : first.re * last.im - first.im * last.re =
      map.matrix.determinant * corner.turn.im := by
    calc
      _ = positionDeterminant (⟨first.re, first.im⟩ : Point Rational) ⟨last.re, last.im⟩ := by
        dsimp only [positionDeterminant]
        ring1
      _ = _ := by
        rewrite [firstOriginal, lastOriginal, Point.Vector.transform_determinant, corner.turn_eq]
        rfl
  have realProduct : first.re * last.re + target.determinant * first.im * last.im = corner.turn.re := by
    change target.matrix.a * first.re * last.re + target.matrix.b * first.re * last.im +
      target.matrix.c * first.im * last.re + target.matrix.d * first.im * last.im = _ at pairing
    rewrite [canonical] at pairing
    exact (show first.re * last.re + target.determinant * first.im * last.im =
      1 * first.re * last.re + 0 * first.re * last.im + 0 * first.im * last.re +
        target.determinant * first.im * last.im by ring1).trans pairing
  have initialTime : comparison.interval.lower = 0 := comparison.start_eq.trans start
  have terminalTime : comparison.interval.upper = 1 := comparison.stop_eq.trans stop
  have initial : value edge target.determinant comparison.interval.lower = ⟨first.re, first.im⟩ := by
    rewrite [initialTime]
    apply Pair.ext
    · change edge.realPart.eval 0 = _
      exact (real 0).trans (by ring1)
    · change edge.imagPart.eval 0 = _
      exact (imaginary 0).trans (by ring1)
  have terminal : value edge target.determinant comparison.interval.upper = ⟨last.re, last.im⟩ := by
    rewrite [terminalTime]
    apply Pair.ext
    · change edge.realPart.eval 1 = _
      exact (real 1).trans (by ring1)
    · change edge.imagPart.eval 1 = _
      exact (imaginary 1).trans (by ring1)
  have transported : Lifted.transport change changePositive targetPositive.2 (corner.lifted sourcePositive) =
      Lifted.positiveTurn comparison.traversal.positive
        (Direction.ofPair (change.apply corner.turn) (change.apply_nonzero corner.turn corner.turn_ne_zero)) := by
    change Lifted.positiveTurn targetPositive.2 (Direction.transport change corner.direction) = _
    exact congrArg (Lifted.positiveTurn targetPositive.2)
      (Direction.transport_ofPair change corner.turn corner.turn_ne_zero)
  cases reversed with
  | false =>
      change change.factor = map.matrix.determinant at factorOriginal
      have product : (⟨first.re, first.im⟩ : Pair Rational target.determinant).conjugate * ⟨last.re, last.im⟩ =
          change.apply corner.turn := by
        apply Pair.ext
        · change first.re * last.re - target.determinant * (-first.im) * last.im = corner.turn.re
          exact (show first.re * last.re - target.determinant * (-first.im) * last.im =
            first.re * last.re + target.determinant * first.im * last.im by ring1).trans realProduct
        · change first.re * last.im + (-first.im) * last.re = change.factor * corner.turn.im
          exact (show first.re * last.im + (-first.im) * last.re =
            first.re * last.im - first.im * last.re by ring1).trans
            (determinant.trans (congrArg (fun factor => factor * corner.turn.im) factorOriginal.symm))
      have raw := congrArg₂ (fun left right : Pair Rational target.determinant => left.conjugate * right)
        initial terminal
      have actual := raw.trans product
      have nonzero := fun zero => change.apply_nonzero corner.turn corner.turn_ne_zero (actual.symm.trans zero)
      have relative := comparison.traversal.initial.relative_direction comparison.traversal.terminal
        comparison.traversal.positive nonzero
      have direction : Direction.multiply comparison.traversal.positive
          comparison.traversal.initial.direction.conjugate comparison.traversal.terminal.direction =
          Direction.ofPair (change.apply corner.turn) (change.apply_nonzero corner.turn corner.turn_ne_zero) :=
        relative.trans (Direction.ext (congrArg Direction.normalizedPair actual))
      have orientation : 0 < first.re * last.im - first.im * last.re := by
        rewrite [determinant, ← factorOriginal]
        exact Arithmetic.mul_pos_direct changePositive corner.oriented
      exact (Comparison.turn_of_affine edge first last real imaginary start stop comparison orientation).trans
        ((congrArg (Lifted.positiveTurn comparison.traversal.positive) direction).trans transported.symm)
  | true =>
      change change.factor = -map.matrix.determinant at factorOriginal
      have reverseDeterminant : last.re * first.im - last.im * first.re = change.factor * corner.turn.im := by
        calc
          _ = -(first.re * last.im - first.im * last.re) := by ring1
          _ = -(map.matrix.determinant * corner.turn.im) := congrArg Neg.neg determinant
          _ = change.factor * corner.turn.im := by rewrite [factorOriginal]; ring1
      have product : (⟨last.re, last.im⟩ : Pair Rational target.determinant).conjugate * ⟨first.re, first.im⟩ =
          change.apply corner.turn := by
        apply Pair.ext
        · change last.re * first.re - target.determinant * (-last.im) * first.im = corner.turn.re
          exact (show last.re * first.re - target.determinant * (-last.im) * first.im =
            first.re * last.re + target.determinant * first.im * last.im by ring1).trans realProduct
        · change last.re * first.im + (-last.im) * first.re = change.factor * corner.turn.im
          exact (show last.re * first.im + (-last.im) * first.re =
            last.re * first.im - last.im * first.re by ring1).trans reverseDeterminant
      have raw := congrArg₂ (fun left right : Pair Rational target.determinant => left.conjugate * right)
        terminal initial
      have actual := raw.trans product
      have nonzero := fun zero => change.apply_nonzero corner.turn corner.turn_ne_zero (actual.symm.trans zero)
      have relative := comparison.traversal.terminal.relative_direction comparison.traversal.initial
        comparison.traversal.positive nonzero
      have direction : Direction.multiply comparison.traversal.positive
          comparison.traversal.terminal.direction.conjugate comparison.traversal.initial.direction =
          Direction.ofPair (change.apply corner.turn) (change.apply_nonzero corner.turn corner.turn_ne_zero) :=
        relative.trans (Direction.ext (congrArg Direction.normalizedPair actual))
      have orientation : first.re * last.im - first.im * last.re < 0 := by
        have positive : 0 < change.factor * corner.turn.im := Arithmetic.mul_pos_direct changePositive corner.oriented
        have negative := Arithmetic.neg_lt_neg_direct positive
        exact (show first.re * last.im - first.im * last.re = -(change.factor * corner.turn.im) by
          rewrite [← reverseDeterminant]; ring1).trans_lt negative
      exact (Comparison.turn_of_affine_negative edge first last real imaginary start stop comparison orientation).trans
        (congrArg Lifted.inverse
          ((congrArg (Lifted.positiveTurn comparison.traversal.positive) direction).trans transported.symm))

end Corner

namespace Dissection

/-- Transport the original corner caches and derive the half-open partition at their actual mapped vertices. -/
@[expose] def transport (isometry : Gram.Isometry source target map) (targetPositive : target.Positive)
    (value : Dissection source a b c) :
    Dissection target (transform map.matrix a) (transform map.matrix b) (transform map.matrix c) :=
  let first := value.first.transport isometry
  let second := value.second.transport isometry
  let third := value.third.transport isometry
  { first, second, third
    partition := by
      have orientation := first.oriented
      rewrite [first.turn_readback] at orientation
      change 0 < positionDeterminant (displacement (transform map.matrix a) (transform map.matrix b))
        (displacement (transform map.matrix a) (transform map.matrix c)) at orientation
      intro vector
      rewrite [first.left_eq, first.right_eq, second.left_eq, second.right_eq, third.left_eq, third.right_eq]
      exact corner_partition target targetPositive _ _ _ vector orientation }

/-- Every selected transported outgoing vector is the original map's image of the same retained source occurrence. -/
theorem transport_edgeVectorAt (isometry : Gram.Isometry source target map) (targetPositive : target.Positive)
    (value : Dissection source a b c) (position : Fin 3) :
    (transport isometry targetPositive value).edgeVectorAt position =
      transform map.matrix (value.edgeVectorAt position) := by
  dsimp only [edgeVectorAt, transport]
  by_cases first : position.val = 0
  · rewrite [ite_eq_left first, ite_eq_left first]
    rfl
  · rewrite [ite_eq_right first, ite_eq_right first]
    by_cases second : position.val = 1
    · rewrite [ite_eq_left second, ite_eq_left second]
      rfl
    · rewrite [ite_eq_right second, ite_eq_right second]
      rfl

/-- Every selected transported turn reads the same source pair through the retained isometry parameter map. -/
theorem transport_turnAt (isometry : Gram.Isometry source target map) (targetPositive : target.Positive)
    (value : Dissection source a b c) (position : Fin 3) :
    (transport isometry targetPositive value).turnAt position =
      isometry.parameterMap.apply (value.turnAt position) := by
  dsimp only [turnAt, transport]
  by_cases first : position.val = 0
  · rewrite [ite_eq_left first, ite_eq_left first]
    rfl
  · rewrite [ite_eq_right first, ite_eq_right first]
    by_cases second : position.val = 1
    · rewrite [ite_eq_left second, ite_eq_left second]
      rfl
    · rewrite [ite_eq_right second, ite_eq_right second]
      rfl

/-- Every transported direction reads the same original corner occurrence through the retained parameter map. -/
theorem transport_directionAt (isometry : Gram.Isometry source target map) (targetPositive : target.Positive)
    (value : Dissection source a b c) (position : Fin 3) :
    (transport isometry targetPositive value).directionAt position =
      Direction.transport isometry.parameterMap (value.directionAt position) := by
  apply Direction.ext
  change Direction.normalizedPair ((transport isometry targetPositive value).turnAt position) = _
  rewrite [transport_turnAt isometry targetPositive value position]
  exact congrArg Direction.value
    (Direction.transport_ofPair isometry.parameterMap (value.turnAt position) (value.turnAt_nonzero position)).symm

/-- Isometric transport of the actual three-corner sum commutes with its retained lifted parameter transport. -/
theorem transport_liftedSum (isometry : Gram.Isometry source target map)
    (sourcePositive : source.Positive) (targetPositive : target.Positive) (value : Dissection source a b c) :
    (transport isometry targetPositive value).liftedSum targetPositive =
      Lifted.transport isometry.parameterMap isometry.positive targetPositive.2 (value.liftedSum sourcePositive) := by
  unfold liftedSum
  change Lifted.compose
      (Lifted.compose ((value.first.transport isometry).lifted targetPositive)
        ((value.second.transport isometry).lifted targetPositive))
      ((value.third.transport isometry).lifted targetPositive) = _
  let first := value.first.lifted sourcePositive
  let second := value.second.lifted sourcePositive
  let third := value.third.lifted sourcePositive
  let turnMap := Lifted.transport isometry.parameterMap isometry.positive targetPositive.2
  have first_eq := Corner.transport_lifted isometry sourcePositive targetPositive value.first
  have second_eq := Corner.transport_lifted isometry sourcePositive targetPositive value.second
  have third_eq := Corner.transport_lifted isometry sourcePositive targetPositive value.third
  have corners := congrArg₂ Lifted.compose (congrArg₂ Lifted.compose first_eq second_eq) third_eq
  have firstTwo := Lifted.transport_compose isometry.parameterMap isometry.positive
    targetPositive.2 first second
  have allThree := Lifted.transport_compose isometry.parameterMap isometry.positive
    targetPositive.2 (Lifted.compose first second) third
  exact corners.trans ((congrArg (fun sum => Lifted.compose sum (turnMap third)) firstTwo.symm).trans
    allThree.symm)

end Dissection

end Purelib.Geometry.Triangles.Metric
