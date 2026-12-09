module

public import Purelib.Algebra.Galois.OrderedExtension.RationalRoot
public import Purelib.Algebra.Galois.PolyNorm
public import Purelib.Data.Rat.Interval.Width
public import Purelib.Polynomial.Dense.Rational.CauchyIndex.Events.Residual
public import Purelib.Polynomial.Dense.Rational.CauchyIndex.SignQuery.Local
import Purelib.Algebra.Galois.RealRadical
import Purelib.Polynomial.Dense.Rational.CauchyIndex.Events.Signs.Neutral
import Purelib.Tactic.Ring

/-! Exact Cauchy contributions at ordered algebraic poles. -/

namespace Purelib.Polynomial.Dense.Rational.CauchyIndex

open Purelib.Algebra.Galois
open ArchimedeanOrderedField
  (rationalArchimedeanOrderedField rationalArchimedeanOrderedField_le_iff
   rationalArchimedeanOrderedField_lt_iff rationalArchimedeanOrderedField_nonneg_iff)
open Purelib.Data.Rat (Interval)
open Purelib.Data.Rat.Fraction (Rational)
open Dense.Rational.Basic (CoordinatePolynomial)
open Dense.Derivative (derivative)
open Events.Resolution.Basic (CauchyEventResolution)
open Basic.Sturm (cauchyIndex2)
open Purelib.Data.Rat.Sign.Jump (signJump_eq_two_of_mul_neg signJump_eq_zero_of_mul_pos)

local notation "ℚord" => rationalArchimedeanOrderedField

/-- A rational absolute coordinate bound on the ambient interval. -/
public def poleRadius (ambient : Interval.Bounds) : Rational :=
  max ((ℚord).abs ambient.lower) ((ℚord).abs ambient.upper)

/-- The ambient coordinate bound is nonnegative. -/
public theorem poleRadius_nonneg (ambient : Interval.Bounds) : 0 ≤ poleRadius ambient :=
  ((rationalArchimedeanOrderedField_nonneg_iff _).mp ((ℚord).abs_nonneg ambient.lower)).trans
    (Purelib.Data.Rat.Fraction.Order.Basic.le_max_left _ _)

/-- Any point inside the ambient interval has absolute value bounded by `poleRadius`. -/
private theorem coordinate_bound {D : CoordinatePolynomial} {cell ambient : Interval.Bounds}
    (root : RationalOrderedRoot D cell.lower cell.upper)
    {x : AlgElem root.field.toFinAlgebra}
    (lower : root.order.Le (AlgElem.scalar ambient.lower) x)
    (upper : root.order.Le x (AlgElem.scalar ambient.upper)) :
    root.order.Le (root.order.abs x) (AlgElem.scalar (poleRadius ambient)) := by
  let order := root.order
  have upperAbs := root.embedding.le ((ℚord).le_abs ambient.upper)
  have lowerAbs := root.embedding.le ((ℚord).neg_le_abs ambient.lower)
  have capUpper := root.embedding.le ((rationalArchimedeanOrderedField_le_iff _ _).mpr
    (Purelib.Data.Rat.Fraction.Order.Basic.le_max_right ((ℚord).abs ambient.lower) ((ℚord).abs ambient.upper)))
  have capLower := root.embedding.le ((rationalArchimedeanOrderedField_le_iff _ _).mpr
    (Purelib.Data.Rat.Fraction.Order.Basic.le_max_left ((ℚord).abs ambient.lower) ((ℚord).abs ambient.upper)))
  have negated : order.Le (-x) (AlgElem.scalar (-ambient.lower)) := by
    rw [AlgElem.scalar_neg]
    exact order.neg_le_neg lower
  exact order.abs_le_of_bounds (order.le_trans upper (order.le_trans upperAbs capUpper))
    (order.le_trans negated (order.le_trans lowerAbs capLower))

public section

/-- Every nonzero resolved event with clear endpoints yields an exact ordered pole. -/
def rootOfNonzeroIndex {N D : CoordinatePolynomial} {cut : Interval.Bounds}
    (resolution : CauchyEventResolution N D cut)
    (lowerClear : D.eval cut.lower ≠ 0) (upperClear : D.eval cut.upper ≠ 0)
    (nonzero : cauchyIndex2 N D cut.lower cut.upper ≠ 0) :
    RationalOrderedRoot D cut.lower cut.upper := by
  have product := resolution.denominator_endpoint_mul_nonpos_of_index_ne_zero nonzero
  have negative : D.eval cut.lower * D.eval cut.upper < 0 := by
    rcases lt_trichotomy (D.eval cut.lower * D.eval cut.upper) 0 with neg | zero | pos
    · exact neg
    · exact (Purelib.Data.Rat.Fraction.Field.mul_ne_zero_direct lowerClear upperClear zero).elim
    · exact (not_lt_of_ge product pos).elim
  exact RationalOrderedRoot.of_crossing D cut.valid negative

/-- Two zeros of the squarefree denominator in the same sufficiently narrow cut
coincide in the original ordered field. -/
theorem pole_unique {N D : CoordinatePolynomial} {cell ambient : Interval.Bounds}
    (root : RationalOrderedRoot D cell.lower cell.upper) (refines : cell.Refines ambient)
    (numerator : Bezout.Basic.CoprimeCertificate D N)
    (denominator : Bezout.Basic.CoprimeCertificate D (derivative D))
    (width : cell.width < poleWidth numerator denominator (poleRadius ambient))
    (y : AlgElem root.field.toFinAlgebra) (zero : evalPolyRing root.embedding.ringMap D y = 0)
    (above : root.order.Lt (root.embedding.ringMap.toFun cell.lower) y)
    (below : root.order.Lt y (root.embedding.ringMap.toFun cell.upper)) : y = root.point := by
  let ord := root.order
  let φ := root.embedding.ringMap
  let x := root.point
  let l := φ.toFun cell.lower
  let u := φ.toFun cell.upper
  have lo := root.embedding.le ((rationalArchimedeanOrderedField_le_iff _ _).mpr refines.1)
  have hi := root.embedding.le ((rationalArchimedeanOrderedField_le_iff _ _).mpr refines.2)
  have boundX := coordinate_bound root (ord.le_trans lo (ord.le_of_lt root.above))
    (ord.le_trans (ord.le_of_lt root.below) hi)
  have boundY := coordinate_bound root (ord.le_trans lo (ord.le_of_lt above)) (ord.le_trans (ord.le_of_lt below) hi)
  have distance : ord.Le (ord.abs (y - x)) (φ.toFun cell.width) := by
    change ord.Le (ord.abs (y - x)) (φ.toFun (cell.upper - cell.lower))
    rw [φ.map_sub]
    apply ord.abs_le_of_bounds
    · apply ord.le_of_lt
      change ord.Pos (u - l - (y - x))
      rw [show u - l - (y - x) = (u - y) + (x - l) by ring1]
      exact ord.pos_add below root.above
    · apply ord.le_of_lt
      change ord.Pos (u - l - -(y - x))
      rw [show u - l - -(y - x) = (u - x) + (y - l) by ring1]
      exact ord.pos_add root.below above
  by_cases same : y = root.point
  · exact same
  · have impossible := (pole_signs_near root.embedding numerator denominator boundX boundY root.is_root same
        (ord.lt_of_le_of_lt distance (root.embedding.lt ((rationalArchimedeanOrderedField_lt_iff _ _).mpr width)))).2
    dsimp only at impossible
    rw [zero, zero_mul] at impossible
    exact (ord.not_pos_zero impossible).elim

/-- The sign of the exact residue gives the doubled Cauchy index on a sufficiently small resolved cut. -/
theorem index_at_pole {N D : CoordinatePolynomial} {cell ambient : Interval.Bounds}
    (root : RationalOrderedRoot D cell.lower cell.upper)
    (refines : cell.Refines ambient)
    (numerator : Bezout.Basic.CoprimeCertificate D N)
    (denominator : Bezout.Basic.CoprimeCertificate D (derivative D))
    (width : cell.width < poleWidth numerator denominator (poleRadius ambient))
    (resolution : CauchyEventResolution N D cell) :
    let eval p := evalPolyRing root.embedding.ringMap p root.point
    let product := eval N * eval (derivative D)
    (root.order.Pos product → cauchyIndex2 N D cell.lower cell.upper = 2) ∧
      (root.order.Pos (-product) → cauchyIndex2 N D cell.lower cell.upper = -2) := by
  let ord := root.order
  let φ := root.embedding.ringMap
  let eval (p : CoordinatePolynomial) := evalPolyRing φ p root.point
  let α := root.point
  let l := φ.toFun cell.lower
  let u := φ.toFun cell.upper
  let slope := eval (derivative D)
  let model₁ := slope * (l - α)
  let model₂ := slope * (u - α)
  have lowStrict : ord.Pos (α - l) := root.above
  have highStrict : ord.Pos (u - α) := root.below
  have gap : ord.Le l u := ord.le_trans (ord.le_of_lt root.above) (ord.le_of_lt root.below)
  have ambientLower : ord.Le (φ.toFun ambient.lower) l :=
    root.embedding.le ((rationalArchimedeanOrderedField_le_iff _ _).mpr refines.1)
  have ambientUpper : ord.Le u (φ.toFun ambient.upper) :=
    root.embedding.le ((rationalArchimedeanOrderedField_le_iff _ _).mpr refines.2)
  have boundRoot := coordinate_bound root (ord.le_trans ambientLower (ord.le_of_lt root.above))
    (ord.le_trans (ord.le_of_lt root.below) ambientUpper)
  have boundLower := coordinate_bound root ambientLower (ord.le_trans gap ambientUpper)
  have boundUpper := coordinate_bound root (ord.le_trans ambientLower gap) ambientUpper
  have below : ord.Pos (-(l - α)) := by
    rw [show -(l - α) = α - l by ring1]
    exact lowStrict
  have nearLower : ord.Lt (ord.abs (l - α)) (φ.toFun (poleWidth numerator denominator (poleRadius ambient))) := by
    rw [ord.abs_of_not_pos (fun positive => ord.not_pos_neg_of_pos positive below)]
    apply ord.lt_trans _ (root.embedding.lt ((rationalArchimedeanOrderedField_lt_iff _ _).mpr width))
    change ord.Pos (φ.toFun (cell.upper - cell.lower) - -(l - α))
    rw [φ.map_sub, show u - l - -(l - α) = u - α by ring1]
    exact highStrict
  have nearUpper : ord.Lt (ord.abs (u - α)) (φ.toFun (poleWidth numerator denominator (poleRadius ambient))) := by
    rw [ord.abs_of_pos highStrict]
    apply ord.lt_trans _ (root.embedding.lt ((rationalArchimedeanOrderedField_lt_iff _ _).mpr width))
    change ord.Pos (φ.toFun (cell.upper - cell.lower) - (u - α))
    rw [φ.map_sub, show u - l - (u - α) = α - l by ring1]
    exact lowStrict
  have left := pole_signs_near root.embedding numerator denominator
    boundRoot boundLower root.is_root (fun same => ord.pos_ne_zero below (by rw [same]; ring1)) nearLower
  have right := pole_signs_near root.embedding numerator denominator
    boundRoot boundUpper root.is_root (fun same => ord.pos_ne_zero highStrict (by rw [same]; ring1)) nearUpper
  dsimp only at left right
  rw [evalPolyRing_at_scalar, evalPolyRing_at_scalar] at left right
  have simple : slope ≠ 0 := by
    intro zero
    have positive := left.2
    change ord.Pos (φ.toFun (D.eval cell.lower) * (slope * (l - α))) at positive
    rw [zero, zero_mul, mul_zero] at positive
    exact ord.not_pos_zero positive
  have denominatorSign : D.eval cell.lower * D.eval cell.upper < 0 := by
    have same := ord.pos_mul left.2 right.2
    have marked : ord.Pos (φ.toFun (D.eval cell.lower * D.eval cell.upper) * (model₁ * model₂)) := by
      rw [φ.map_mul]
      have product :
          (φ.toFun (D.eval cell.lower) * model₁) * (φ.toFun (D.eval cell.upper) * model₂) =
            (φ.toFun (D.eval cell.lower) * φ.toFun (D.eval cell.upper)) * (model₁ * model₂) := by ring1
      exact product ▸ same
    have negative : ord.Pos (-(model₁ * model₂)) := by
      have positive := ord.pos_mul (ord.pos_sq simple) (ord.pos_mul below highStrict)
      have equality : slope * slope * (-(l - α) * (u - α)) = -(model₁ * model₂) := by
        dsimp only [model₁, model₂]
        ring1
      exact equality ▸ positive
    exact (root.scalar_neg_lt _).mp (ord.neg_of_pos_mul_right negative marked)
  have pairPos (x : Rational) {model : AlgElem root.field.toFinAlgebra}
      (evidence : ord.Pos (φ.toFun (N.eval x) * eval N) ∧ ord.Pos (φ.toFun (D.eval x) * model)) :
      ord.Pos (φ.toFun (D.eval x * N.eval x) * (eval N * model)) := by
    have combined := ord.pos_mul evidence.1 evidence.2
    rw [φ.map_mul]
    exact (show φ.toFun (N.eval x) * eval N * (φ.toFun (D.eval x) * model) =
      φ.toFun (D.eval x) * φ.toFun (N.eval x) * (eval N * model) by ring1) ▸ combined
  have pairLeft := pairPos cell.lower (model := model₁) left
  have pairRight := pairPos cell.upper (model := model₂) right
  change (ord.Pos (eval N * slope) → _) ∧ (ord.Pos (-(eval N * slope)) → _)
  cases resolution with
  | neutral stable _ => exact (lt_asymm stable.endpoint_stable denominatorSign).elim
  | numerator stable tail =>
    rw [Events.Signs.Neutral.cauchyIndex2_eq_firstJumps_of_neutralTail stable.polynomial_nonzero tail]
    constructor
    · intro pos
      have low := ord.pos_mul pos below
      rw [show (eval N * slope) * -(l - α) = -(eval N * model₁) by dsimp only [model₁]; ring1] at low
      have high := ord.pos_mul pos highStrict
      rw [show (eval N * slope) * (u - α) = eval N * model₂ by dsimp only [model₂]; ring1] at high
      rw [signJump_eq_two_of_mul_neg ((root.scalar_neg_lt _).mp (ord.neg_of_pos_mul_right low pairLeft)),
        signJump_eq_zero_of_mul_pos ((root.scalar_pos_iff _).mp (ord.pos_of_pos_mul_right high pairRight))]
      rfl
    · intro neg
      have low := ord.pos_mul neg below
      rw [show -(eval N * slope) * -(l - α) = eval N * model₁ by dsimp only [model₁]; ring1] at low
      have high := ord.pos_mul neg highStrict
      rw [show -(eval N * slope) * (u - α) = -(eval N * model₂) by dsimp only [model₂]; ring1] at high
      rw [signJump_eq_zero_of_mul_pos ((root.scalar_pos_iff _).mp (ord.pos_of_pos_mul_right low pairLeft)),
        signJump_eq_two_of_mul_neg ((root.scalar_neg_lt _).mp (ord.neg_of_pos_mul_right high pairRight))]
      rfl

end

end Purelib.Polynomial.Dense.Rational.CauchyIndex
