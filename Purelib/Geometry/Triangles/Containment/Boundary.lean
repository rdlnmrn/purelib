module

public import Purelib.Geometry.Triangles.Containment.Decision
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Supporting lines of rational triangles -/

public section

namespace Purelib.Geometry.Triangles.LiesOnTriangle

open Purelib.Algebra.Field (ExplicitField)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point
open Purelib.Geometry.Plane.Point.Vector (displacement)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)
open Purelib.Geometry.Triangles.Crossing (side)

/-- A zero sum of three nonnegative rational numbers has three zero terms. -/
private theorem nonnegative_terms_zero {a b c : Rational}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (sum : a + b + c = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have ab : 0 ≤ a + b := by
    have h := Arithmetic.add_le_add_direct ha hb
    exact (show (0 : Rational) + 0 = 0 by ring1) ▸ h
  have bc : 0 ≤ b + c := by
    have h := Arithmetic.add_le_add_direct hb hc
    exact (show (0 : Rational) + 0 = 0 by ring1) ▸ h
  have az : a ≤ 0 := by
    have h := Arithmetic.add_le_add_direct (show a ≤ a from le_refl a) bc
    have eq : a + (b + c) = 0 := by calc
      _ = a + b + c := by ring1
      _ = 0 := sum
    exact (show a + 0 = a by ring1) ▸ (eq ▸ h)
  have bz : b ≤ 0 := by
    have h := Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct ha
      (show b ≤ b from le_refl b)) hc
    exact (show (0 : Rational) + b + 0 = b by ring1) ▸ (sum ▸ h)
  have cz : c ≤ 0 := by
    have h := Arithmetic.add_le_add_direct ab (show c ≤ c from le_refl c)
    exact (show (0 : Rational) + c = c by ring1) ▸ (sum ▸ h)
  exact ⟨Fraction.Order.Basic.le_antisymm _ _ az ha,
    Fraction.Order.Basic.le_antisymm _ _ bz hb,
    Fraction.Order.Basic.le_antisymm _ _ cz hc⟩

/-- On a supporting line, each positive original barycentric weight belongs to a vertex on the line.

The scalar selects either orientation of the line reading. The point and all
three vertex readings refer to the original vertices and the supplied witness.
-/
theorem Weights.supporting_readings {point first second third lineFirst lineLast : Point Rational}
    (weights : Weights point first second third) (orientation : Rational)
    (pointOn : side point lineFirst lineLast = 0)
    (firstSide : 0 ≤ orientation * side first lineFirst lineLast)
    (secondSide : 0 ≤ orientation * side second lineFirst lineLast)
    (thirdSide : 0 ≤ orientation * side third lineFirst lineLast) :
    (weights.firstWeight = 0 ∨ orientation * side first lineFirst lineLast = 0) ∧
    (weights.secondWeight = 0 ∨ orientation * side second lineFirst lineLast = 0) ∧
    (weights.thirdWeight = 0 ∨ orientation * side third lineFirst lineLast = 0) := by
  have firstEq : weights.firstWeight = 1 - weights.secondWeight - weights.thirdWeight := by
    calc
      _ = (weights.firstWeight + weights.secondWeight + weights.thirdWeight) -
          weights.secondWeight - weights.thirdWeight := by ring1
      _ = _ := by rewrite [weights.normalized]; rfl
  have reading : weights.firstWeight * (orientation * side first lineFirst lineLast) +
      weights.secondWeight * (orientation * side second lineFirst lineLast) +
      weights.thirdWeight * (orientation * side third lineFirst lineLast) = 0 := by
    have affine : side point lineFirst lineLast =
        weights.firstWeight * side first lineFirst lineLast +
        weights.secondWeight * side second lineFirst lineLast +
        weights.thirdWeight * side third lineFirst lineLast := by
      calc
        _ = side (Affine.affineCombinationThree weights.firstWeight first
            weights.secondWeight second weights.thirdWeight third) lineFirst lineLast :=
          congrArg (fun p => side p lineFirst lineLast) weights.readback.symm
        _ = _ := by
          rewrite [firstEq]
          dsimp only [side, positionDeterminant, displacement, Affine.affineCombinationThree]
          ring1
    calc
      _ = orientation * side point lineFirst lineLast := by rewrite [affine]; ring1
      _ = 0 := by rewrite [pointOn]; ring1
  have zeros := nonnegative_terms_zero
    (Arithmetic.mul_nonneg_direct weights.firstNonnegative firstSide)
    (Arithmetic.mul_nonneg_direct weights.secondNonnegative secondSide)
    (Arithmetic.mul_nonneg_direct weights.thirdNonnegative thirdSide) reading
  have split {a b : Rational} (zero : a * b = 0) : a = 0 ∨ b = 0 := by
    by_cases az : a = 0
    · exact Or.inl az
    · exact Or.inr (ExplicitField.eq_zero_of_mul_eq_zero_left az zero)
  exact ⟨split zeros.1, split zeros.2.1, split zeros.2.2⟩

/-- A nondegenerate triangle on one side of a nonzero line has an original zero weight.

The point is on the supporting line and the orientation scalar is nonzero.
All three zero alternatives refer to the supplied barycentric witness.
-/
theorem Weights.zero_of_supporting_line
    {point first second third lineFirst lineLast : Point Rational}
    (weights : Weights point first second third) (orientation : Rational)
    (orientationNonzero : orientation ≠ 0) (lineNonzero : lineFirst ≠ lineLast)
    (areaNonzero : side third first second ≠ 0)
    (pointOn : side point lineFirst lineLast = 0)
    (firstSide : 0 ≤ orientation * side first lineFirst lineLast)
    (secondSide : 0 ≤ orientation * side second lineFirst lineLast)
    (thirdSide : 0 ≤ orientation * side third lineFirst lineLast) :
    weights.firstWeight = 0 ∨ weights.secondWeight = 0 ∨ weights.thirdWeight = 0 := by
  have readings := weights.supporting_readings orientation pointOn firstSide secondSide thirdSide
  by_cases firstZero : weights.firstWeight = 0
  · exact Or.inl firstZero
  by_cases secondZero : weights.secondWeight = 0
  · exact Or.inr (Or.inl secondZero)
  by_cases thirdZero : weights.thirdWeight = 0
  · exact Or.inr (Or.inr thirdZero)
  have firstOn : side first lineFirst lineLast = 0 :=
    ExplicitField.eq_zero_of_mul_eq_zero_left orientationNonzero
      (readings.1.resolve_left firstZero)
  have secondOn : side second lineFirst lineLast = 0 :=
    ExplicitField.eq_zero_of_mul_eq_zero_left orientationNonzero
      (readings.2.1.resolve_left secondZero)
  have thirdOn : side third lineFirst lineLast = 0 :=
    ExplicitField.eq_zero_of_mul_eq_zero_left orientationNonzero
      (readings.2.2.resolve_left thirdZero)
  have xProduct : side third first second * (lineLast.x - lineFirst.x) = 0 := by
    calc
      _ = (second.x - first.x) * side third lineFirst lineLast -
          (third.x - first.x) * side second lineFirst lineLast +
          (third.x - second.x) * side first lineFirst lineLast := by
        dsimp only [side, positionDeterminant, displacement]
        ring1
      _ = 0 := by rewrite [firstOn, secondOn, thirdOn]; ring1
  have yProduct : side third first second * (lineLast.y - lineFirst.y) = 0 := by
    calc
      _ = (second.y - first.y) * side third lineFirst lineLast -
          (third.y - first.y) * side second lineFirst lineLast +
          (third.y - second.y) * side first lineFirst lineLast := by
        dsimp only [side, positionDeterminant, displacement]
        ring1
      _ = 0 := by rewrite [firstOn, secondOn, thirdOn]; ring1
  have xZero := ExplicitField.eq_zero_of_mul_eq_zero_left
    areaNonzero xProduct
  have yZero := ExplicitField.eq_zero_of_mul_eq_zero_left
    areaNonzero yProduct
  apply False.elim
  apply lineNonzero
  apply Point.ext
  · calc
      lineFirst.x = lineLast.x - (lineLast.x - lineFirst.x) := by ring1
      _ = lineLast.x := by rewrite [xZero]; ring1
  · calc
      lineFirst.y = lineLast.y - (lineLast.y - lineFirst.y) := by ring1
      _ = lineLast.y := by rewrite [yZero]; ring1

/-- A strict point of an original directed segment on a specified line.

Both endpoints are distinct and on that line; the retained rational parameter
and coordinatewise affine equation use the displayed direction.
-/
def StrictSide (point first second lineFirst lineLast : Point Rational) : Prop :=
  first ≠ second ∧ side first lineFirst lineLast = 0 ∧
    side second lineFirst lineLast = 0 ∧
    ∃ t : Rational, 0 < t ∧ t < 1 ∧
      Affine.affineCombination (1 - t) first t second = point

/-- A strict side has distinct original endpoints. -/
theorem StrictSide.distinct {point first second lineFirst lineLast : Point Rational}
    (segment : StrictSide point first second lineFirst lineLast) : first ≠ second := segment.1

/-- The initial endpoint lies on the specified original line. -/
theorem StrictSide.first_on {point first second lineFirst lineLast : Point Rational}
    (segment : StrictSide point first second lineFirst lineLast) :
    side first lineFirst lineLast = 0 := segment.2.1

/-- The final endpoint lies on the specified original line. -/
theorem StrictSide.second_on {point first second lineFirst lineLast : Point Rational}
    (segment : StrictSide point first second lineFirst lineLast) :
    side second lineFirst lineLast = 0 := segment.2.2.1

/-- Recover the strict rational parameter in the displayed direction. -/
theorem StrictSide.parameter {point first second lineFirst lineLast : Point Rational}
    (segment : StrictSide point first second lineFirst lineLast) :
    ∃ t : Rational, 0 < t ∧ t < 1 ∧
      Affine.affineCombination (1 - t) first t second = point := segment.2.2.2

/-- Reverse the original endpoints and complement the same strict parameter. -/
theorem StrictSide.reverse {point first second lineFirst lineLast : Point Rational}
    (segment : StrictSide point first second lineFirst lineLast) :
    StrictSide point second first lineFirst lineLast := by
  obtain ⟨distinct, firstOn, secondOn, t, positive, upper, reading⟩ := segment
  refine ⟨Ne.symm distinct, secondOn, firstOn, 1 - t,
    Arithmetic.sub_pos_direct upper, ?_, ?_⟩
  · apply Arithmetic.lt_of_sub_pos_direct
    exact positive.trans_eq (by ring1)
  · apply Eq.trans _ reading
    apply Point.ext <;> dsimp only [Affine.affineCombination] <;> ring1

/-- Two nonnegative normalized original weights give a strict segment away from both vertices. -/
private theorem strict_of_weights {point first second lineFirst lineLast : Point Rational}
    (a b : Rational) (ha : 0 ≤ a) (hb : 0 ≤ b) (sum : a + b = 1)
    (reading : Affine.affineCombination a first b second = point)
    (notFirst : point ≠ first) (notSecond : point ≠ second)
    (firstOn : side first lineFirst lineLast = 0)
    (secondOn : side second lineFirst lineLast = 0) :
    StrictSide point first second lineFirst lineLast := by
  have aEq : a = 1 - b := by calc
    _ = (a + b) - b := by ring1
    _ = _ := by rewrite [sum]; rfl
  have aNonzero : a ≠ 0 := by
    intro az
    apply notSecond
    have bz : b = 1 := by calc
      b = a + b := by rewrite [az]; ring1
      _ = 1 := sum
    apply Eq.trans reading.symm
    apply Point.ext <;> dsimp only [Affine.affineCombination] <;> rewrite [az, bz] <;> ring1
  have bNonzero : b ≠ 0 := by
    intro bz
    apply notFirst
    have az : a = 1 := by calc
      a = a + b := by rewrite [bz]; ring1
      _ = 1 := sum
    apply Eq.trans reading.symm
    apply Point.ext <;> dsimp only [Affine.affineCombination] <;> rewrite [az, bz] <;> ring1
  have ap : 0 < a := lt_of_le_of_ne ha (Ne.symm aNonzero)
  have bp : 0 < b := lt_of_le_of_ne hb (Ne.symm bNonzero)
  have bu : b < 1 := Arithmetic.lt_of_sub_pos_direct (aEq ▸ ap)
  have distinct : first ≠ second := by
    intro same
    apply notFirst
    apply Eq.trans reading.symm
    apply Point.ext <;> dsimp only [Affine.affineCombination] <;>
      rewrite [same, aEq] <;> ring1
  refine ⟨distinct, firstOn, secondOn, b, bp, bu, ?_⟩
  exact (congrArg (fun v => Affine.affineCombination v first b second) aEq.symm).trans reading

/-- Nonzero original segment weights force both endpoint readings onto the supporting line. -/
private theorem strict_of_supporting_weights
    {point first second lineFirst lineLast : Point Rational}
    (a b orientation : Rational) (ha : 0 ≤ a) (hb : 0 ≤ b) (sum : a + b = 1)
    (reading : Affine.affineCombination a first b second = point)
    (notFirst : point ≠ first) (notSecond : point ≠ second)
    (orientationNonzero : orientation ≠ 0)
    (firstReading : a = 0 ∨ orientation * side first lineFirst lineLast = 0)
    (secondReading : b = 0 ∨ orientation * side second lineFirst lineLast = 0) :
    StrictSide point first second lineFirst lineLast := by
  have aNonzero : a ≠ 0 := by
    intro az
    apply notSecond
    have bz : b = 1 := by calc
      b = a + b := by rewrite [az]; ring1
      _ = 1 := sum
    apply Eq.trans reading.symm
    apply Point.ext <;> dsimp only [Affine.affineCombination] <;> rewrite [az, bz] <;> ring1
  have bNonzero : b ≠ 0 := by
    intro bz
    apply notFirst
    have az : a = 1 := by calc
      a = a + b := by rewrite [bz]; ring1
      _ = 1 := sum
    apply Eq.trans reading.symm
    apply Point.ext <;> dsimp only [Affine.affineCombination] <;> rewrite [az, bz] <;> ring1
  exact strict_of_weights a b ha hb sum reading notFirst notSecond
    (ExplicitField.eq_zero_of_mul_eq_zero_left orientationNonzero
      (firstReading.resolve_left aNonzero))
    (ExplicitField.eq_zero_of_mul_eq_zero_left orientationNonzero
      (secondReading.resolve_left bNonzero))

/-- A nonvertex member on a supporting line lies strictly on an original cyclic side.

The witness uses the original three nonnegative barycentric weights and the
nonzero original area. Each alternative records the original directed pair;
`StrictSide.reverse` supplies its opposite direction with the same point.
-/
theorem Weights.strict_side_of_supporting_line
    {point first second third lineFirst lineLast : Point Rational}
    (weights : Weights point first second third) (orientation : Rational)
    (orientationNonzero : orientation ≠ 0) (lineNonzero : lineFirst ≠ lineLast)
    (areaNonzero : side third first second ≠ 0)
    (pointOn : side point lineFirst lineLast = 0)
    (firstSide : 0 ≤ orientation * side first lineFirst lineLast)
    (secondSide : 0 ≤ orientation * side second lineFirst lineLast)
    (thirdSide : 0 ≤ orientation * side third lineFirst lineLast)
    (notFirst : point ≠ first) (notSecond : point ≠ second) (notThird : point ≠ third) :
    StrictSide point first second lineFirst lineLast ∨
      StrictSide point second third lineFirst lineLast ∨
      StrictSide point third first lineFirst lineLast := by
  have readings := weights.supporting_readings orientation pointOn firstSide secondSide thirdSide
  have zero := weights.zero_of_supporting_line orientation orientationNonzero lineNonzero
    areaNonzero pointOn firstSide secondSide thirdSide
  rcases zero with firstZero | secondZero | thirdZero
  · have sum : weights.secondWeight + weights.thirdWeight = 1 := by
      calc
        _ = weights.firstWeight + weights.secondWeight + weights.thirdWeight := by
          rewrite [firstZero]; ring1
        _ = 1 := weights.normalized
    have reading : Affine.affineCombination weights.secondWeight second
        weights.thirdWeight third = point := by
      apply Eq.trans _ weights.readback
      dsimp only [Weights.firstWeight] at firstZero
      apply Point.ext <;> dsimp only [Affine.affineCombination, Affine.affineCombinationThree] <;>
        rewrite [firstZero] <;> ring1
    exact Or.inr (Or.inl (strict_of_supporting_weights weights.secondWeight weights.thirdWeight
      orientation weights.secondNonnegative weights.thirdNonnegative sum reading notSecond notThird
      orientationNonzero readings.2.1 readings.2.2))
  · have sum : weights.thirdWeight + weights.firstWeight = 1 := by
      calc
        _ = weights.firstWeight + weights.secondWeight + weights.thirdWeight := by
          rewrite [secondZero]; ring1
        _ = 1 := weights.normalized
    have reading : Affine.affineCombination weights.thirdWeight third
        weights.firstWeight first = point := by
      apply Eq.trans _ weights.readback
      dsimp only [Weights.secondWeight] at secondZero
      apply Point.ext <;> dsimp only [Affine.affineCombination, Affine.affineCombinationThree] <;>
        rewrite [secondZero] <;> ring1
    exact Or.inr (Or.inr (strict_of_supporting_weights weights.thirdWeight weights.firstWeight
      orientation weights.thirdNonnegative weights.firstNonnegative sum reading notThird notFirst
      orientationNonzero readings.2.2 readings.1))
  · have sum : weights.firstWeight + weights.secondWeight = 1 := by
      calc
        _ = weights.firstWeight + weights.secondWeight + weights.thirdWeight := by
          rewrite [thirdZero]; ring1
        _ = 1 := weights.normalized
    have reading : Affine.affineCombination weights.firstWeight first
        weights.secondWeight second = point := by
      apply Eq.trans _ weights.readback
      dsimp only [Weights.thirdWeight] at thirdZero
      apply Point.ext <;> dsimp only [Affine.affineCombination, Affine.affineCombinationThree] <;>
        rewrite [thirdZero] <;> ring1
    exact Or.inl (strict_of_supporting_weights weights.firstWeight weights.secondWeight
      orientation weights.firstNonnegative weights.secondNonnegative sum reading notFirst notSecond
      orientationNonzero readings.1 readings.2.1)

end Purelib.Geometry.Triangles.LiesOnTriangle
