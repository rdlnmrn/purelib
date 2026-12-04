module

public import Purelib.Geometry.Triangles.InteriorPoint
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-!
# Strict points of bounded edge children

The ordered children use the original endpoints and the same interpolated
point. Strict parent membership needs a positive child fraction, including
when the other child is degenerate at an endpoint.
-/

public section

namespace Purelib.Geometry.Triangles.InteriorPoint

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane
open Point.Vector (displacement)
open Point.Determinant (positionDeterminant)

attribute [local instance high] Purelib.Algebra.Group.Negation.subNegZeroMonoid

variable {a b c middle : Point Rational}

/-- Transport a strict point of the first ordered edge child to the parent.

The split fraction must be positive: at zero this child collapses to the
first endpoint and can have strict coordinates without being parent-interior.
The original point is retained literally.
-/
def edgeFirstParent (time : Rational) (upper : time ≤ 1)
    (positive : 0 < time)
    (middle_eq : middle = Point.Affine.affineCombination (1 - time) a time b)
    (child : InteriorPoint a middle c) : InteriorPoint a b c where
  firstWeight := child.firstWeight + child.secondWeight * (1 - time)
  secondWeight := child.secondWeight * time
  thirdWeight := child.thirdWeight
  firstPositive := Arithmetic.add_pos_of_pos_of_nonneg_direct child.firstPositive
    (Arithmetic.mul_nonneg_direct child.secondPositive.le (Arithmetic.sub_nonneg_direct upper))
  secondPositive := Arithmetic.mul_pos_direct child.secondPositive positive
  thirdPositive := child.thirdPositive
  normalized := by
    calc
      _ = child.firstWeight + child.secondWeight + child.thirdWeight := by ring1
      _ = 1 := child.normalized
  point := child.point
  point_eq := child.point_eq.trans
    ((congrArg (fun p => Point.Affine.affineCombinationThree child.firstWeight a
      child.secondWeight p child.thirdWeight c) middle_eq).trans (by
        apply Point.ext <;> dsimp only [Point.Affine.affineCombinationThree,
          Point.Affine.affineCombination] <;> ring1))

/-- Transport a strict point of the second ordered edge child to the parent.

The complementary fraction must be positive: at one this child collapses to
the second endpoint. The original point is retained literally.
-/
def edgeSecondParent (time : Rational) (lower : 0 ≤ time)
    (positive : 0 < 1 - time)
    (middle_eq : middle = Point.Affine.affineCombination (1 - time) a time b)
    (child : InteriorPoint middle b c) : InteriorPoint a b c where
  firstWeight := child.firstWeight * (1 - time)
  secondWeight := child.firstWeight * time + child.secondWeight
  thirdWeight := child.thirdWeight
  firstPositive := Arithmetic.mul_pos_direct child.firstPositive positive
  secondPositive := Arithmetic.add_pos_of_nonneg_of_pos_direct
    (Arithmetic.mul_nonneg_direct child.firstPositive.le lower) child.secondPositive
  thirdPositive := child.thirdPositive
  normalized := by
    calc
      _ = child.firstWeight + child.secondWeight + child.thirdWeight := by ring1
      _ = 1 := child.normalized
  point := child.point
  point_eq := child.point_eq.trans
    ((congrArg (fun p => Point.Affine.affineCombinationThree child.firstWeight p
      child.secondWeight b child.thirdWeight c) middle_eq).trans (by
        apply Point.ext <;> dsimp only [Point.Affine.affineCombinationThree,
          Point.Affine.affineCombination] <;> ring1))

/-- First-child transport preserves its point and composed parent weights. -/
theorem edgeFirstParent_readback (time : Rational) (upper : time ≤ 1)
    (positive : 0 < time)
    (middle_eq : middle = Point.Affine.affineCombination (1 - time) a time b)
    (child : InteriorPoint a middle c) :
    (edgeFirstParent time upper positive middle_eq child).point = child.point ∧
    (edgeFirstParent time upper positive middle_eq child).firstWeight =
      child.firstWeight + child.secondWeight * (1 - time) ∧
    (edgeFirstParent time upper positive middle_eq child).secondWeight = child.secondWeight * time ∧
    (edgeFirstParent time upper positive middle_eq child).thirdWeight = child.thirdWeight :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Second-child transport preserves its point and composed parent weights. -/
theorem edgeSecondParent_readback (time : Rational) (lower : 0 ≤ time)
    (positive : 0 < 1 - time)
    (middle_eq : middle = Point.Affine.affineCombination (1 - time) a time b)
    (child : InteriorPoint middle b c) :
    (edgeSecondParent time lower positive middle_eq child).point = child.point ∧
    (edgeSecondParent time lower positive middle_eq child).firstWeight = child.firstWeight * (1 - time) ∧
    (edgeSecondParent time lower positive middle_eq child).secondWeight =
      child.firstWeight * time + child.secondWeight ∧
    (edgeSecondParent time lower positive middle_eq child).thirdWeight = child.thirdWeight :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The two strict edge children cannot have the same point in a nondegenerate parent.

The bounded interpolation includes both endpoints. A degenerate endpoint
child may itself have strict coordinates, so neither child is assumed
nondegenerate; coordinate uniqueness is applied to the original parent.
-/
theorem edgeChildren_disjoint (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1)
    (middle_eq : middle = Point.Affine.affineCombination (1 - time) a time b)
    (first : InteriorPoint a middle c) (second : InteriorPoint middle b c)
    (nonzero : positionDeterminant (displacement a b) (displacement a c) ≠ 0) :
    first.point ≠ second.point := by
  intro same
  have firstNormalized : (first.firstWeight + first.secondWeight * (1 - time)) +
      first.secondWeight * time + first.thirdWeight = 1 := by
    calc
      _ = first.firstWeight + first.secondWeight + first.thirdWeight := by ring1
      _ = 1 := first.normalized
  have secondNormalized : second.firstWeight * (1 - time) +
      (second.firstWeight * time + second.secondWeight) + second.thirdWeight = 1 := by
    calc
      _ = second.firstWeight + second.secondWeight + second.thirdWeight := by ring1
      _ = 1 := second.normalized
  have firstCoordinates : Point.Affine.affineCombinationThree
      (first.firstWeight + first.secondWeight * (1 - time)) a
      (first.secondWeight * time) b first.thirdWeight c = first.point := by
    apply Eq.trans _ first.point_eq.symm
    apply Eq.trans _ (congrArg (fun p => Point.Affine.affineCombinationThree
      first.firstWeight a first.secondWeight p first.thirdWeight c) middle_eq).symm
    apply Point.ext <;> dsimp only [Point.Affine.affineCombinationThree,
      Point.Affine.affineCombination] <;> ring1
  have secondCoordinates : Point.Affine.affineCombinationThree
      (second.firstWeight * (1 - time)) a
      (second.firstWeight * time + second.secondWeight) b second.thirdWeight c = second.point := by
    apply Eq.trans _ second.point_eq.symm
    apply Eq.trans _ (congrArg (fun p => Point.Affine.affineCombinationThree
      second.firstWeight p second.secondWeight b second.thirdWeight c) middle_eq).symm
    apply Point.ext <;> dsimp only [Point.Affine.affineCombinationThree,
      Point.Affine.affineCombination] <;> ring1
  have complementNonnegative : 0 ≤ 1 - time := Arithmetic.sub_nonneg_direct upper
  have positiveSum : 0 < time * first.firstWeight + (1 - time) * second.secondWeight := by
    by_cases zero : time = 0
    · have complementPositive : 0 < 1 - time := by
        rewrite [zero]
        decide
      exact Arithmetic.add_pos_of_nonneg_of_pos_direct
        (Arithmetic.mul_nonneg_direct lower first.firstPositive.le)
        (Arithmetic.mul_pos_direct complementPositive second.secondPositive)
    · have timePositive : 0 < time := lt_of_le_of_ne lower (Ne.symm zero)
      exact Arithmetic.add_pos_of_pos_of_nonneg_direct
        (Arithmetic.mul_pos_direct timePositive first.firstPositive)
        (Arithmetic.mul_nonneg_direct complementNonnegative second.secondPositive.le)
  have equations :
      first.firstWeight + first.secondWeight * (1 - time) = second.firstWeight * (1 - time) ∧
      first.secondWeight * time = second.firstWeight * time + second.secondWeight := by
    by_cases zero : time = 0
    · have complementPositive : 0 < 1 - time := by
        rewrite [zero]
        decide
      let parent := edgeSecondParent time lower complementPositive middle_eq second
      have result := parent.weights_eq _ _ _ nonzero firstNormalized (firstCoordinates.trans same)
      exact ⟨result.1, result.2.1⟩
    · have timePositive : 0 < time := lt_of_le_of_ne lower (Ne.symm zero)
      let parent := edgeFirstParent time upper timePositive middle_eq first
      have result := parent.weights_eq _ _ _ nonzero secondNormalized (secondCoordinates.trans same.symm)
      exact ⟨result.1.symm, result.2.1.symm⟩
  have vanished : time * first.firstWeight + (1 - time) * second.secondWeight = 0 := by
    calc
      _ = time * (first.firstWeight + first.secondWeight * (1 - time) -
            second.firstWeight * (1 - time)) +
          (1 - time) * (second.secondWeight - first.secondWeight * time +
            second.firstWeight * time) := by ring1
      _ = 0 := by rewrite [equations.1, equations.2]; ring1
  exact positiveSum.ne' vanished

end Purelib.Geometry.Triangles.InteriorPoint
