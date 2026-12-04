module
import Purelib.Data.Fin.Cases
import Purelib.Geometry.Plane.Point.Determinant
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Order.PositiveMul

public import Purelib.Geometry.Plane.Metric.Positive
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Algebra.Group.Negation
import Purelib.Algebra.Ring.Normalization
import Purelib.Tactic.Ring

/-!
# Half-open oriented sectors and triangle dissection

Determinant tests include the initial ray and exclude the terminal ray. Three
successive sectors from `u` through `v` and `v-u` to `-u` partition the actual
metric half plane. The partition uses the original positive Gram form and
holds for every tested vector, including seam rays and the zero vector.
-/

namespace Purelib.Geometry.Plane.Sector

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane.Metric
open Point.Determinant (positionDeterminant)

attribute [local instance high] Purelib.Algebra.Group.Negation.subNegZeroMonoid

/-- The three displayed coordinate sectors exhaust exactly the half-open upper plane. -/
private theorem coordinate_partition (x y : Rational) :
    (0 < y ∨ y = 0 ∧ 0 < x) ↔
      (0 < x ∧ 0 ≤ y) ∨ (x ≤ 0 ∧ 0 < x + y) ∨ (x + y ≤ 0 ∧ 0 < y) := by
  constructor
  · intro halfPlane
    rcases halfPlane with upper | ⟨onAxis, initial⟩
    · by_cases first : 0 < x
      · exact .inl ⟨first, upper.le⟩
      · have nonpositive := Arithmetic.le_of_not_gt_direct first
        by_cases second : 0 < x + y
        · exact .inr (.inl ⟨nonpositive, second⟩)
        · exact .inr (.inr ⟨Arithmetic.le_of_not_gt_direct second, upper⟩)
    · exact .inl ⟨initial, onAxis ▸ Basic.le_refl 0⟩
  · intro sector
    rcases sector with first | second | third
    · by_cases onAxis : y = 0
      · exact .inr ⟨onAxis, first.1⟩
      · exact .inl ⟨first.2, fun reverse => onAxis (Basic.le_antisymm _ _ reverse first.2)⟩
    · have bound := Arithmetic.add_le_add_right_direct second.1 y
      rewrite [zero_add] at bound
      exact .inl (second.2.trans_le bound)
    · exact .inl third.2

public section

/-- A sector of less than a half turn includes its initial ray and excludes its terminal ray.

The intended domain has positive determinant between the bounding vectors.
Both scalar tests use the actual vectors, without angle evaluation.
-/
@[expose] def Contains (initial terminal vector : Point Rational) : Prop :=
  0 ≤ positionDeterminant initial vector ∧ 0 < positionDeterminant vector terminal

/-- The positive metric half plane includes the initial ray and excludes its opposite.

A vector on the bounding line belongs precisely when its metric pairing with
the original initial vector is positive. In particular the zero vector is excluded.
-/
@[expose] def HalfTurnContains (form : Gram Rational) (initial vector : Point Rational) : Prop :=
  0 < positionDeterminant initial vector ∨
    positionDeterminant initial vector = 0 ∧ 0 < form.pairing initial vector

/-- On the initial line, determinant coordinates and metric pairing have the same positive sign. -/
theorem initial_ray_iff (form : Gram Rational) (positive : form.Positive)
    (first second vector : Point Rational) (orientation : 0 < positionDeterminant first second)
    (onLine : positionDeterminant first vector = 0) :
    0 < form.pairing first vector ↔ 0 < positionDeterminant vector second := by
  have firstNonzero : first ≠ ⟨0, 0⟩ := by
    intro zero
    rewrite [zero] at orientation
    change (0 : Rational) < 0 * second.y - second.x * 0 at orientation
    rewrite [zero_mul, mul_zero, sub_self] at orientation
    exact orientation.false
  have quadrancePositive := form.quadrance_pos positive first firstNonzero
  have identity := form.pairing_basis first second vector
  rewrite [onLine, mul_zero, add_zero] at identity
  constructor
  · intro pairingPositive
    have product := Arithmetic.mul_pos_direct orientation pairingPositive
    rewrite [← identity] at product
    exact Arithmetic.pos_of_mul_pos_right_direct product quadrancePositive.le
  · intro coordinatePositive
    have product := Arithmetic.mul_pos_direct quadrancePositive coordinatePositive
    rewrite [identity] at product
    exact Arithmetic.pos_of_mul_pos_right_direct product orientation.le

/-- A positive oriented basis gives the determinant description of the same metric half plane. -/
theorem halfTurn_basis_iff (form : Gram Rational) (positive : form.Positive)
    (first second vector : Point Rational) (orientation : 0 < positionDeterminant first second) :
    HalfTurnContains form first vector ↔
      (0 < positionDeterminant first vector ∨
        positionDeterminant first vector = 0 ∧ 0 < positionDeterminant vector second) := by
  constructor
  · intro halfPlane
    rcases halfPlane with upper | ⟨onLine, initial⟩
    · exact .inl upper
    · exact .inr ⟨onLine, (initial_ray_iff form positive first second vector orientation onLine).mp initial⟩
  · intro halfPlane
    rcases halfPlane with upper | ⟨onLine, initial⟩
    · exact .inl upper
    · exact .inr ⟨onLine, (initial_ray_iff form positive first second vector orientation onLine).mpr initial⟩

/-- The three actual triangle sectors partition the original positive metric half plane.

The last corner is moved by the rational half-turn map and the occurrences
are ordered `u -> v -> v-u -> -u`. No metric angle-sum premise is supplied.
-/
theorem triangle_partition (form : Gram Rational) (positive : form.Positive)
    (u v vector : Point Rational) (orientation : 0 < positionDeterminant u v) :
    HalfTurnContains form u vector ↔
      Contains u v vector ∨
        Contains v ⟨v.x - u.x, v.y - u.y⟩ vector ∨
          Contains ⟨v.x - u.x, v.y - u.y⟩ ⟨-u.x, -u.y⟩ vector := by
  have firstCoordinate : positionDeterminant v vector = -positionDeterminant vector v := by
    unfold positionDeterminant
    ring1
  have sumCoordinate : positionDeterminant vector ⟨v.x - u.x, v.y - u.y⟩ =
      positionDeterminant vector v + positionDeterminant u vector := by
    unfold positionDeterminant
    ring1
  have reverseSum : positionDeterminant ⟨v.x - u.x, v.y - u.y⟩ vector =
      -(positionDeterminant vector v + positionDeterminant u vector) := by
    unfold positionDeterminant
    ring1
  have terminalCoordinate : positionDeterminant vector ⟨-u.x, -u.y⟩ =
      positionDeterminant u vector := by
    unfold positionDeterminant
    ring1
  have negateNonnegative (value : Rational) : 0 ≤ -value ↔ value ≤ 0 := by
    constructor
    · intro bound
      have reversed := Arithmetic.neg_le_neg_direct bound
      rewrite [neg_neg, neg_zero] at reversed
      exact reversed
    · intro bound
      have reversed := Arithmetic.neg_le_neg_direct bound
      rewrite [neg_zero] at reversed
      exact reversed
  constructor
  · intro halfPlane
    have coordinates := (halfTurn_basis_iff form positive u v vector orientation).mp halfPlane
    have partition := (coordinate_partition _ _).mp coordinates
    rcases partition with first | second | third
    · exact .inl ⟨first.2, first.1⟩
    · apply Or.inr
      apply Or.inl
      constructor
      · rewrite [firstCoordinate]
        exact (negateNonnegative _).mpr second.1
      · rewrite [sumCoordinate]
        exact second.2
    · apply Or.inr
      apply Or.inr
      constructor
      · rewrite [reverseSum]
        exact (negateNonnegative _).mpr third.1
      · rewrite [terminalCoordinate]
        exact third.2
  · intro partition
    apply (halfTurn_basis_iff form positive u v vector orientation).mpr
    apply (coordinate_partition _ _).mpr
    rcases partition with first | second | third
    · exact .inl ⟨first.2, first.1⟩
    · unfold Contains at second
      rewrite [firstCoordinate, sumCoordinate] at second
      exact .inr (.inl ⟨(negateNonnegative _).mp second.1, second.2⟩)
    · unfold Contains at third
      rewrite [reverseSum, terminalCoordinate] at third
      exact .inr (.inr ⟨(negateNonnegative _).mp third.1, third.2⟩)

/-- Negating the sector and test vector preserves half-open membership exactly. -/
theorem contains_halfTurn (initial terminal vector : Point Rational) :
    Contains ⟨-initial.x, -initial.y⟩ ⟨-terminal.x, -terminal.y⟩ ⟨-vector.x, -vector.y⟩ ↔
      Contains initial terminal vector := by
  have first : positionDeterminant ⟨-initial.x, -initial.y⟩ ⟨-vector.x, -vector.y⟩ =
      positionDeterminant initial vector := by unfold positionDeterminant; ring1
  have second : positionDeterminant ⟨-vector.x, -vector.y⟩ ⟨-terminal.x, -terminal.y⟩ =
      positionDeterminant vector terminal := by unfold positionDeterminant; ring1
  unfold Contains
  rewrite [first, second]
  exact Iff.rfl

/-- Successive half-open sectors with a shared seam never overlap. -/
theorem adjacent_disjoint (initial middle terminal vector : Point Rational) :
    ¬ (Contains initial middle vector ∧ Contains middle terminal vector) := by
  intro both
  have reverse : positionDeterminant middle vector = -positionDeterminant vector middle := by
    unfold positionDeterminant
    ring1
  have bound := both.2.1
  rewrite [reverse] at bound
  have nonpositive := Arithmetic.neg_le_neg_direct bound
  rewrite [neg_zero, neg_neg] at nonpositive
  exact both.1.2.not_ge nonpositive

/-- The first and second pieces of the triangle dissection never overlap. -/
theorem triangle_first_second_disjoint (u v vector : Point Rational) :
    ¬ (Contains u v vector ∧ Contains v ⟨v.x - u.x, v.y - u.y⟩ vector) :=
  adjacent_disjoint u v ⟨v.x - u.x, v.y - u.y⟩ vector

/-- The second and third pieces of the triangle dissection never overlap. -/
theorem triangle_second_third_disjoint (u v vector : Point Rational) :
    ¬ (Contains v ⟨v.x - u.x, v.y - u.y⟩ vector ∧
      Contains ⟨v.x - u.x, v.y - u.y⟩ ⟨-u.x, -u.y⟩ vector) := by
  exact adjacent_disjoint v ⟨v.x - u.x, v.y - u.y⟩ ⟨-u.x, -u.y⟩ vector

/-- The first and third pieces of the triangle dissection never overlap. -/
theorem triangle_first_third_disjoint (u v vector : Point Rational) :
    ¬ (Contains u v vector ∧ Contains ⟨v.x - u.x, v.y - u.y⟩ ⟨-u.x, -u.y⟩ vector) := by
  intro both
  have sumPositive := Arithmetic.add_pos_of_pos_of_nonneg_direct both.1.2 both.1.1
  have reverse : positionDeterminant ⟨v.x - u.x, v.y - u.y⟩ vector =
      -(positionDeterminant vector v + positionDeterminant u vector) := by
    unfold positionDeterminant
    ring1
  have bound := both.2.1
  rewrite [reverse] at bound
  have nonpositive := Arithmetic.neg_le_neg_direct bound
  rewrite [neg_zero, neg_neg] at nonpositive
  exact sumPositive.not_ge nonpositive

/-- The zero vector belongs to no half-open sector. -/
theorem zero_excluded (initial terminal : Point Rational) :
    ¬ Contains initial terminal ⟨0, 0⟩ := by
  intro membership
  have positive := membership.2
  change (0 : Rational) < 0 * terminal.y - terminal.x * 0 at positive
  rewrite [zero_mul, mul_zero, sub_self] at positive
  exact positive.false

/-- A positively oriented sector includes its initial vector. -/
theorem initial_included (initial terminal : Point Rational)
    (orientation : 0 < positionDeterminant initial terminal) :
    Contains initial terminal initial := by
  constructor
  · change (0 : Rational) ≤ initial.x * initial.y - initial.x * initial.y
    rewrite [sub_self]
    exact Basic.le_refl 0
  · exact orientation

/-- Every half-open sector excludes its terminal vector. -/
theorem terminal_excluded (initial terminal : Point Rational) :
    ¬ Contains initial terminal terminal := by
  intro membership
  have positive := membership.2
  change (0 : Rational) < terminal.x * terminal.y - terminal.x * terminal.y at positive
  rewrite [sub_self] at positive
  exact positive.false

open Purelib.Data.Rat

/-- A genuine inward covector vanishing on the initial ray determines its positive determinant factor.

The original covector, both original rays and the tested vector remain
operands. Proper orientation and the strict inward value exclude the actual
scalar denominator; no cone-membership or turn equality is assumed.
-/
theorem initial_gate_factor (first last coefficients vector : Point Rational)
    (orientation : 0 < positionDeterminant first last)
    (vanishes : coefficients.x * first.x + coefficients.y * first.y = 0)
    (inward : 0 < coefficients.x * last.x + coefficients.y * last.y) :
    0 < positionDeterminant first last / (coefficients.x * last.x + coefficients.y * last.y) ∧
      positionDeterminant first vector =
        (positionDeterminant first last / (coefficients.x * last.x + coefficients.y * last.y)) *
          (coefficients.x * vector.x + coefficients.y * vector.y) := by
  have original := Point.Determinant.linear_basis first last coefficients vector
  rewrite [vanishes, zero_mul, zero_add] at original
  refine ⟨Fraction.Order.Field.div_pos_direct orientation inward, ?_⟩
  apply Fraction.mul_left_cancel_of_nonzero inward.ne'
  calc
    (coefficients.x * last.x + coefficients.y * last.y) * positionDeterminant first vector =
        positionDeterminant first last * (coefficients.x * vector.x + coefficients.y * vector.y) := original.symm
    _ = ((positionDeterminant first last / (coefficients.x * last.x + coefficients.y * last.y)) *
        (coefficients.x * last.x + coefficients.y * last.y)) *
          (coefficients.x * vector.x + coefficients.y * vector.y) :=
      congrArg (fun value => value * (coefficients.x * vector.x + coefficients.y * vector.y))
        (Fraction.Field.div_mul_cancel_of_ne (positionDeterminant first last) _ inward.ne').symm
    _ = _ := by ring1

/-- A genuine inward covector vanishing on the terminal ray determines its positive determinant factor.

The original proper sector and strict value on its other ray determine the
factor explicitly. The true terminal determinant keeps its original sign.
-/
theorem terminal_gate_factor (first last coefficients vector : Point Rational)
    (orientation : 0 < positionDeterminant first last)
    (vanishes : coefficients.x * last.x + coefficients.y * last.y = 0)
    (inward : 0 < coefficients.x * first.x + coefficients.y * first.y) :
    0 < positionDeterminant first last / (coefficients.x * first.x + coefficients.y * first.y) ∧
      positionDeterminant vector last =
        (positionDeterminant first last / (coefficients.x * first.x + coefficients.y * first.y)) *
          (coefficients.x * vector.x + coefficients.y * vector.y) := by
  have original := Point.Determinant.linear_basis first last coefficients vector
  rewrite [vanishes, zero_mul, add_zero] at original
  refine ⟨Fraction.Order.Field.div_pos_direct orientation inward, ?_⟩
  apply Fraction.mul_left_cancel_of_nonzero inward.ne'
  calc
    (coefficients.x * first.x + coefficients.y * first.y) * positionDeterminant vector last =
        positionDeterminant first last * (coefficients.x * vector.x + coefficients.y * vector.y) := original.symm
    _ = ((positionDeterminant first last / (coefficients.x * first.x + coefficients.y * first.y)) *
        (coefficients.x * first.x + coefficients.y * first.y)) *
          (coefficients.x * vector.x + coefficients.y * vector.y) :=
      congrArg (fun value => value * (coefficients.x * vector.x + coefficients.y * vector.y))
        (Fraction.Field.div_mul_cancel_of_ne (positionDeterminant first last) _ inward.ne').symm
    _ = _ := by ring1

/-- The actual initial determinant has both the weak and strict signs of its genuine inward first jet. -/
theorem initial_gate_signs (first last coefficients vector : Point Rational)
    (orientation : 0 < positionDeterminant first last)
    (vanishes : coefficients.x * first.x + coefficients.y * first.y = 0)
    (inward : 0 < coefficients.x * last.x + coefficients.y * last.y) :
    (0 ≤ positionDeterminant first vector ↔ 0 ≤ coefficients.x * vector.x + coefficients.y * vector.y) ∧
      (0 < positionDeterminant first vector ↔ 0 < coefficients.x * vector.x + coefficients.y * vector.y) := by
  have factor := initial_gate_factor first last coefficients vector orientation vanishes inward
  constructor
  · rewrite [factor.2]
    exact Fraction.Order.PositiveMul.nonnegative_mul_iff_of_positive _ _ factor.1
  · rewrite [factor.2]
    exact Fraction.Order.PositiveMul.positive_mul_iff_of_positive _ _ factor.1

/-- The actual terminal determinant retains both the weak and strict signs of its genuine inward first jet. -/
theorem terminal_gate_signs (first last coefficients vector : Point Rational)
    (orientation : 0 < positionDeterminant first last)
    (vanishes : coefficients.x * last.x + coefficients.y * last.y = 0)
    (inward : 0 < coefficients.x * first.x + coefficients.y * first.y) :
    (0 ≤ positionDeterminant vector last ↔ 0 ≤ coefficients.x * vector.x + coefficients.y * vector.y) ∧
      (0 < positionDeterminant vector last ↔ 0 < coefficients.x * vector.x + coefficients.y * vector.y) := by
  have factor := terminal_gate_factor first last coefficients vector orientation vanishes inward
  constructor
  · rewrite [factor.2]
    exact Fraction.Order.PositiveMul.nonnegative_mul_iff_of_positive _ _ factor.1
  · rewrite [factor.2]
    exact Fraction.Order.PositiveMul.positive_mul_iff_of_positive _ _ factor.1

end

end Purelib.Geometry.Plane.Sector

public section

namespace Purelib.Geometry.Plane.Sector

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Algebra.Ring
open Point.Determinant (positionDeterminant)

/-- Three actual rays with positive cyclic determinants cover every nonzero direction by their half-open sectors.

The original vectors determine the three tests in cyclic order. Each seam
belongs to its following sector, and the zero vector is excluded. No
metric, covering selector, lifted turn or winding value is supplied.
-/
theorem three_cover (first middle last vector : Point Rational)
    (firstPositive : 0 < positionDeterminant first middle)
    (middlePositive : 0 < positionDeterminant middle last)
    (lastPositive : 0 < positionDeterminant last first)
    (nonzero : vector ≠ ⟨0, 0⟩) :
    Contains first middle vector ∨ Contains middle last vector ∨ Contains last first vector := by
  let initial := positionDeterminant first vector
  let terminal := positionDeterminant vector middle
  let final := positionDeterminant last vector
  let area := positionDeterminant first middle
  let before := positionDeterminant middle last
  let after := positionDeterminant last first
  have relation : area * final = after * terminal - before * initial := by
    dsimp only [area, final, after, terminal, before, initial, positionDeterminant]
    ring1
  have reverse (a b : Point Rational) : positionDeterminant b a = -positionDeterminant a b := by
    dsimp only [positionDeterminant]
    ring1
  have separates (initialZero : initial = 0) (terminalZero : terminal = 0) : False := by
    change positionDeterminant first vector = 0 at initialZero
    change positionDeterminant vector middle = 0 at terminalZero
    apply nonzero
    apply Point.ext
    · apply Fraction.mul_left_cancel_of_nonzero firstPositive.ne'
      have reading := Point.Determinant.linear_basis first middle (⟨1, 0⟩ : Point Rational) vector
      rewrite [initialZero, terminalZero] at reading
      simp only [one_mul, mul_zero, zero_mul, add_zero] at reading
      exact reading.trans (mul_zero _).symm
    · apply Fraction.mul_left_cancel_of_nonzero firstPositive.ne'
      have reading := Point.Determinant.linear_basis first middle (⟨0, 1⟩ : Point Rational) vector
      rewrite [initialZero, terminalZero] at reading
      simp only [one_mul, mul_zero, zero_mul, add_zero, zero_add] at reading
      exact reading.trans (mul_zero _).symm
  have cancelNegative {factor value : Rational} (positive : 0 < factor) (negative : factor * value < 0) :
      value < 0 := by
    apply Arithmetic.lt_of_mul_lt_mul_right_direct (c := factor) ?_ positive
    rewrite [mul_comm value factor, zero_mul]
    exact negative
  have reversePositive (a b : Point Rational) (negative : positionDeterminant a b < 0) :
      0 < positionDeterminant b a := by
    have positive := Arithmetic.neg_lt_neg_direct negative
    rewrite [neg_zero] at positive
    exact positive.trans_eq (reverse a b).symm
  by_cases initialNonnegative : 0 ≤ initial
  · by_cases terminalPositive : 0 < terminal
    · exact Or.inl ⟨initialNonnegative, terminalPositive⟩
    · have terminalNonpositive := Arithmetic.le_of_not_gt_direct terminalPositive
      have finalNegative : final < 0 := by
        by_cases initialZero : initial = 0
        · have terminalNegative : terminal < 0 := by
            refine ⟨terminalNonpositive, ?_⟩
            intro reverseBound
            exact separates initialZero (Basic.le_antisymm _ _ terminalNonpositive reverseBound)
          have negative := Arithmetic.mul_neg_of_pos_of_neg_direct lastPositive terminalNegative
          have reading : area * final = after * terminal := by
            rewrite [initialZero, mul_zero, Normalization.sub_zero] at relation
            exact relation
          exact cancelNegative firstPositive (reading.symm ▸ negative)
        · have initialPositive : 0 < initial := by
            refine ⟨initialNonnegative, ?_⟩
            intro reverseBound
            exact initialZero (Basic.le_antisymm _ _ reverseBound initialNonnegative)
          have bound := Arithmetic.mul_le_mul_of_nonneg_left_direct terminalNonpositive lastPositive.le
          rewrite [mul_zero] at bound
          have positive := Arithmetic.mul_pos_direct middlePositive initialPositive
          have negative := Arithmetic.sub_neg_direct (bound.trans_lt positive)
          exact cancelNegative firstPositive (relation.symm ▸ negative)
      apply Or.inr
      apply Or.inl
      constructor
      · have bound := Arithmetic.neg_le_neg_direct terminalNonpositive
        rewrite [neg_zero] at bound
        exact bound.trans_eq (reverse vector middle).symm
      · exact reversePositive last vector finalNegative
  · have initialNegative := Arithmetic.lt_of_not_ge_direct initialNonnegative
    by_cases finalNonnegative : 0 ≤ final
    · exact Or.inr (Or.inr ⟨finalNonnegative, reversePositive first vector initialNegative⟩)
    · have finalNegative := Arithmetic.lt_of_not_ge_direct finalNonnegative
      have firstNegative := Arithmetic.mul_neg_of_pos_of_neg_direct firstPositive finalNegative
      have secondNegative := Arithmetic.mul_neg_of_pos_of_neg_direct middlePositive initialNegative
      have sumNegative : area * final + before * initial < 0 := by
        have bound := Arithmetic.add_lt_add_right_direct firstNegative (before * initial)
        rewrite [zero_add] at bound
        exact bound.trans secondNegative
      have reading : after * terminal = area * final + before * initial := by
        calc
          _ = (after * terminal - before * initial) + before * initial := by ring1
          _ = _ := congrArg (fun value => value + before * initial) relation.symm
      have terminalNegative := cancelNegative lastPositive (reading.symm ▸ sumNegative)
      exact Or.inr (Or.inl ⟨(reversePositive vector middle terminalNegative).le,
        reversePositive last vector finalNegative⟩)

end Purelib.Geometry.Plane.Sector

end

public section

namespace Purelib.Geometry.Plane.Sector

open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Fin

/-- Strict membership in a proper sector makes both original inward gate covectors positive.

Each gate annihilates its own boundary ray and is strictly positive on
the opposite ray. Those conditions force the two original gate indices
to differ, so the conclusion keeps the original ordered zero/one gate
values without assuming an additional side permutation.
-/
theorem strict_gate_values (first last : Point Rational) (coefficients : Fin 2 → Point Rational)
    (firstSide lastSide : Fin 2) (vector : Point Rational)
    (orientation : 0 < positionDeterminant first last)
    (firstZero : (coefficients firstSide).x * first.x + (coefficients firstSide).y * first.y = 0)
    (firstInward : 0 < (coefficients firstSide).x * last.x + (coefficients firstSide).y * last.y)
    (lastZero : (coefficients lastSide).x * last.x + (coefficients lastSide).y * last.y = 0)
    (lastInward : 0 < (coefficients lastSide).x * first.x + (coefficients lastSide).y * first.y)
    (strict : 0 < positionDeterminant first vector ∧ 0 < positionDeterminant vector last) :
    0 < (coefficients 0).x * vector.x + (coefficients 0).y * vector.y ∧
      0 < (coefficients 1).x * vector.x + (coefficients 1).y * vector.y := by
  have initial := (initial_gate_signs first last (coefficients firstSide) vector
    orientation firstZero firstInward).2.mp strict.1
  have terminal := (terminal_gate_signs first last (coefficients lastSide) vector
    orientation lastZero lastInward).2.mp strict.2
  have different : firstSide ≠ lastSide := by
    intro same
    have zero := (congrArg (fun side : Fin 2 => (coefficients side).x * first.x +
      (coefficients side).y * first.y) same.symm).trans firstZero
    exact lastInward.ne' zero
  let reading (side : Fin 2) := (coefficients side).x * vector.x + (coefficients side).y * vector.y
  rcases Cases.bBackwardSampleFinTwoCases firstSide with first | first
  · rcases Cases.bBackwardSampleFinTwoCases lastSide with last | last
    · exact (different (first.trans last.symm)).elim
    · exact ⟨initial.trans_eq (congrArg reading first), terminal.trans_eq (congrArg reading last)⟩
  · rcases Cases.bBackwardSampleFinTwoCases lastSide with last | last
    · exact ⟨terminal.trans_eq (congrArg reading last), initial.trans_eq (congrArg reading first)⟩
    · exact (different (first.trans last.symm)).elim

end Purelib.Geometry.Plane.Sector

end
