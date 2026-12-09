module

public import Purelib.Algebra.Galois.OrderedExtension.Taylor
public import Purelib.Data.Rat.Fraction.Order.Basic
public import Purelib.Polynomial.Dense.Derivative
public import Purelib.Polynomial.Dense.Rational.Basic
public import Purelib.Polynomial.Dense.Rational.Bezout.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Field
import Purelib.Polynomial.Dense.Rational.Bezout.Evaluation
import Purelib.Tactic.Ring

/-! Uniform bounds for the endpoint signs around a simple reduced pole. -/

namespace Purelib.Polynomial.Dense.Rational.CauchyIndex

open Purelib.Algebra.Field (ExplicitField)
open Purelib.Algebra.Galois
open ArchimedeanOrderedField
  (OrderEmbedding TaylorBounds rationalArchimedeanOrderedField rationalArchimedeanOrderedField_pos_iff
   rationalArchimedeanOrderedField_le_iff rationalArchimedeanOrderedField_nonneg_iff)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order.Arithmetic
  (add_pos_of_pos_of_nonneg_direct mul_pos_direct add_le_add_right_direct)
open Purelib.Data.Rat.Fraction.Order.Basic
  renaming lt_min → rat_min_pos, min_le_left → rat_min_left, min_le_right → rat_min_right
open Purelib.Data.Rat.Fraction.Order.Field (div_pos_direct)
open Purelib.Data.Rat.Fraction.Field (div_mul_cancel_of_ne)
open Dense.Rational.Basic (CoordinatePolynomial)
open Dense.Derivative (derivative)

local notation "ℚord" => rationalArchimedeanOrderedField

/-- The rational unit `1` is strictly positive. -/
private theorem rat_zero_lt_one : (0 : Rational) < 1 :=
  (rationalArchimedeanOrderedField_pos_iff 1).mp (ℚord).pos_one

/-- Bounding the right Bézout coefficient at a displayed zero gives a reciprocal lower bound. -/
private theorem lower_at_root {K : Type*} [ExplicitField K] {ord : ArchimedeanOrderedField K}
    (embedding : OrderEmbedding ℚord ord) {D A : CoordinatePolynomial}
    (certificate : Bezout.Basic.CoprimeCertificate D A) {radius : Rational}
    {point : K} (pointBound : ord.Le (ord.abs point) (embedding.ringMap.toFun radius))
    (root : evalPolyRing embedding.ringMap D point = 0) :
    let B := (TaylorBounds.ofPolynomial ℚord radius certificate.right).value
    ord.Le 1 (embedding.ringMap.toFun B * ord.abs (evalPolyRing embedding.ringMap A point)) := by
  let φ := embedding.ringMap
  have identity := certificate.evalPolyRing_identity φ point
  rw [root, mul_zero, zero_add] at identity
  have absolute := congrArg ord.abs identity
  rw [ord.abs_of_pos ord.pos_one, ord.abs_mul] at absolute
  rw [absolute]
  exact ord.mul_le_mul_of_nonneg_right
    (TaylorBounds.eval_bounds embedding certificate.right pointBound pointBound).1
    (ord.abs_nonneg _)

/-- Width paid by a coefficient bound and an error rate. -/
private def localWidth (bound rate : Rational) : Rational := min 1 (1 / ((1 + bound) * (1 + rate)))

/-- The local width is strictly positive for nonnegative coefficient and error bounds. -/
private theorem localWidth_pos {bound rate : Rational} (hB : 0 ≤ bound) (hE : 0 ≤ rate) :
    0 < localWidth bound rate :=
  rat_min_pos rat_zero_lt_one (div_pos_direct rat_zero_lt_one
    (mul_pos_direct
      (add_pos_of_pos_of_nonneg_direct rat_zero_lt_one hB)
      (add_pos_of_pos_of_nonneg_direct rat_zero_lt_one hE)))

/-- Steps shorter than `localWidth` keep the error strictly below the lower-bounded reference value. -/
private theorem error_lt_abs {K : Type*} [ExplicitField K] {ord : ArchimedeanOrderedField K}
    (embedding : OrderEmbedding ℚord ord) {bound rate : Rational}
    (hB : 0 ≤ bound) (hE : 0 ≤ rate) {step value : K}
    (small : ord.Lt (ord.abs step) (embedding.ringMap.toFun (localWidth bound rate)))
    (lower : ord.Le 1 (embedding.ringMap.toFun bound * ord.abs value)) :
    ord.Lt (embedding.ringMap.toFun rate * ord.abs step) (ord.abs value) := by
  let φ := embedding.ringMap
  have boundPositive : 0 < 1 + bound :=
    add_pos_of_pos_of_nonneg_direct rat_zero_lt_one hB
  have ratePositive : 0 < 1 + rate :=
    add_pos_of_pos_of_nonneg_direct rat_zero_lt_one hE
  have costPositive := mul_pos_direct boundPositive ratePositive
  have cutoff := embedding.le ((rationalArchimedeanOrderedField_le_iff _ _).mpr
    (rat_min_right 1 (1 / ((1 + bound) * (1 + rate)))))
  have cost := embedding.map_pos ((rationalArchimedeanOrderedField_pos_iff _).mpr costPositive)
  have scaled := ord.mul_lt_left (ord.lt_of_lt_of_le small cutoff) cost
  have one : φ.toFun ((1 + bound) * (1 + rate)) * φ.toFun (1 / ((1 + bound) * (1 + rate))) = 1 := by
    rw [← φ.map_mul, mul_comm, div_mul_cancel_of_ne _ _ costPositive.ne', φ.map_one]
  rw [one, φ.map_mul] at scaled
  have leOneAdd (q : Rational) : q ≤ 1 + q := by
    have step := add_le_add_right_direct rat_zero_lt_one.le q
    rwa [zero_add] at step
  have paid : ord.Le (φ.toFun (1 + bound) * (φ.toFun rate * ord.abs step))
      (φ.toFun (1 + bound) * φ.toFun (1 + rate) * ord.abs step) := by
    rw [mul_assoc]
    have factor := embedding.nonneg (.inr ((rationalArchimedeanOrderedField_pos_iff _).mpr boundPositive))
    exact ord.mul_le_mul_of_nonneg_left factor
      (ord.mul_le_mul_of_nonneg_right
        (embedding.le ((rationalArchimedeanOrderedField_le_iff _ _).mpr (leOneAdd rate)))
        (ord.abs_nonneg step))
  have covered : ord.Le (φ.toFun bound * ord.abs value) (φ.toFun (1 + bound) * ord.abs value) :=
    ord.mul_le_mul_of_nonneg_right
      (embedding.le ((rationalArchimedeanOrderedField_le_iff _ _).mpr (leOneAdd bound)))
      (ord.abs_nonneg value)
  have comparison := ord.lt_of_lt_of_le (ord.lt_of_le_of_lt paid scaled) (ord.le_trans lower covered)
  exact ord.lt_of_mul_lt_left comparison
    (embedding.map_pos ((rationalArchimedeanOrderedField_pos_iff _).mpr boundPositive))

public section

/-- Width small enough to read an ordinary or weighted reduced pair at its simple pole. -/
def poleWidth {N D : CoordinatePolynomial} (numerator : Bezout.Basic.CoprimeCertificate D N)
    (denominator : Bezout.Basic.CoprimeCertificate D (derivative D)) (radius : Rational) : Rational :=
  let Nb := TaylorBounds.ofPolynomial ℚord radius N
  let Db := TaylorBounds.ofPolynomial ℚord radius D
  min (localWidth (TaylorBounds.ofPolynomial ℚord radius numerator.right).value (Nb.slope + Nb.remainder))
    (localWidth (TaylorBounds.ofPolynomial ℚord radius denominator.right).value Db.remainder)

/-- The root-independent pole width is strictly positive. -/
theorem poleWidth_pos {N D : CoordinatePolynomial} (numerator : Bezout.Basic.CoprimeCertificate D N)
    (denominator : Bezout.Basic.CoprimeCertificate D (derivative D)) {radius : Rational}
    (radiusNonneg : 0 ≤ radius) : 0 < poleWidth numerator denominator radius := by
  have hR := (rationalArchimedeanOrderedField_nonneg_iff _).mpr radiusNonneg
  have Nbound := TaylorBounds.nonnegative ℚord hR N
  exact rat_min_pos
    (localWidth_pos
      ((rationalArchimedeanOrderedField_nonneg_iff _).mp
        (TaylorBounds.nonnegative ℚord hR numerator.right).1)
      ((rationalArchimedeanOrderedField_nonneg_iff _).mp ((ℚord).nonneg_add Nbound.2.1 Nbound.2.2)))
    (localWidth_pos
      ((rationalArchimedeanOrderedField_nonneg_iff _).mp
        (TaylorBounds.nonnegative ℚord hR denominator.right).1)
      ((rationalArchimedeanOrderedField_nonneg_iff _).mp (TaylorBounds.nonnegative ℚord hR D).2.2))

/-- At any nearby argument, the numerator agrees in sign with its value at the
pole, and the denominator agrees in sign with its linear part at the pole. -/
theorem pole_signs_near {K : Type*} [ExplicitField K] {ord : ArchimedeanOrderedField K}
    (embedding : OrderEmbedding ℚord ord) {N D : CoordinatePolynomial}
    (numerator : Bezout.Basic.CoprimeCertificate D N)
    (denominator : Bezout.Basic.CoprimeCertificate D (derivative D)) {radius : Rational}
    {root point : K}
    (rootBound : ord.Le (ord.abs root) (embedding.ringMap.toFun radius))
    (pointBound : ord.Le (ord.abs point) (embedding.ringMap.toFun radius))
    (zero : evalPolyRing embedding.ringMap D root = 0)
    (distinct : point ≠ root)
    (near : ord.Lt (ord.abs (point - root)) (embedding.ringMap.toFun (poleWidth numerator denominator radius))) :
    let eval p x := evalPolyRing embedding.ringMap p x
    ord.Pos (eval N point * eval N root) ∧
      ord.Pos (eval D point * (eval (derivative D) root * (point - root))) := by
  let φ := embedding.ringMap
  let eval (p : CoordinatePolynomial) (x : K) := evalPolyRing φ p x
  let Nb := TaylorBounds.ofPolynomial ℚord radius N
  let Db := TaylorBounds.ofPolynomial ℚord radius D
  let BN := (TaylorBounds.ofPolynomial ℚord radius numerator.right).value
  let BD := (TaylorBounds.ofPolynomial ℚord radius denominator.right).value
  let NW := localWidth BN (Nb.slope + Nb.remainder)
  let DW := localWidth BD Db.remainder
  let z := ord.abs (point - root)
  have radiusNonnegative : (ℚord).Nonneg radius := by
    have h := ord.le_trans (show ord.Le 0 (ord.abs root) by
      change ord.Nonneg (ord.abs root - 0)
      rw [show ord.abs root - 0 = ord.abs root by ring1]
      exact ord.abs_nonneg root) rootBound
    change ord.Nonneg (φ.toFun radius - 0) at h
    rw [show φ.toFun radius - 0 = φ.toFun radius by ring1] at h
    exact (embedding.nonneg_iff radius).mp h
  have nearNum := ord.lt_of_lt_of_le near
    (embedding.le ((rationalArchimedeanOrderedField_le_iff _ _).mpr (rat_min_left NW DW)))
  have nearDen := ord.lt_of_lt_of_le near
    (embedding.le ((rationalArchimedeanOrderedField_le_iff _ _).mpr (rat_min_right NW DW)))
  have unit : ord.Le z 1 := by
    have capped := embedding.le ((rationalArchimedeanOrderedField_le_iff _ _).mpr
      (rat_min_left 1 (1 / ((1 + BN) * (1 + (Nb.slope + Nb.remainder))))))
    rw [φ.map_one] at capped
    exact ord.le_of_lt (ord.lt_of_lt_of_le nearNum capped)
  have nbNonneg := TaylorBounds.nonnegative ℚord radiusNonnegative N
  have dbNonneg := TaylorBounds.nonnegative ℚord radiusNonnegative D
  have sqLe : ord.Le (z ^ 2) z := by
    have paid := ord.mul_le_mul_of_nonneg_right unit (ord.abs_nonneg (point - root))
    rw [one_mul] at paid
    rw [pow_two]
    exact paid
  have numTaylor := TaylorBounds.eval_bounds embedding N rootBound pointBound
  have denTaylor := (TaylorBounds.eval_bounds embedding D rootBound pointBound).2.2
  have numSmall := error_lt_abs embedding
    ((rationalArchimedeanOrderedField_nonneg_iff _).mp
      (TaylorBounds.nonnegative ℚord radiusNonnegative numerator.right).1)
    ((rationalArchimedeanOrderedField_nonneg_iff _).mp ((ℚord).nonneg_add nbNonneg.2.1 nbNonneg.2.2))
    nearNum (lower_at_root embedding numerator rootBound zero)
  have denSmall := error_lt_abs embedding
    ((rationalArchimedeanOrderedField_nonneg_iff _).mp
      (TaylorBounds.nonnegative ℚord radiusNonnegative denominator.right).1)
    ((rationalArchimedeanOrderedField_nonneg_iff _).mp dbNonneg.2.2)
    nearDen (lower_at_root embedding denominator rootBound zero)
  have numError : ord.Le (ord.abs (eval N point - eval N root)) (φ.toFun (Nb.slope + Nb.remainder) * z) := by
    let linear := eval (derivative N) root * (point - root)
    rw [show eval N point - eval N root =
        (eval N point - eval N root - linear) + linear by ring1, φ.map_add, add_mul]
    apply ord.le_trans (ord.abs_add_le _ _)
    have rest := ord.le_trans numTaylor.2.2
      (ord.mul_le_mul_of_nonneg_left (embedding.nonneg nbNonneg.2.2) sqLe)
    have first : ord.Le (ord.abs linear) (φ.toFun Nb.slope * z) := by
      dsimp only [linear, z]
      rw [ord.abs_mul]
      exact ord.mul_le_mul_of_nonneg_right numTaylor.2.1 (ord.abs_nonneg _)
    rw [add_comm (φ.toFun Nb.slope * z)]
    exact ord.add_le_add rest first
  have displacement : point - root ≠ 0 := fun vanished => distinct (by
    calc point = (point - root) + root := by ring1
         _ = root := by rw [vanished, zero_add])
  have zPositive := ord.abs_pos displacement
  have denError : ord.Le (ord.abs (eval D point - eval (derivative D) root * (point - root)))
      (φ.toFun Db.remainder * z ^ 2) := by
    change ord.Le (ord.abs (eval D point - eval D root - eval (derivative D) root * (point - root))) _ at denTaylor
    rw [show eval D root = 0 from zero, show eval D point - 0 = eval D point by ring1] at denTaylor
    exact denTaylor
  refine ⟨ord.same_sign_of_error (ord.lt_of_le_of_lt numError numSmall), ord.same_sign_of_error ?_⟩
  apply ord.lt_of_le_of_lt denError
  rw [ord.abs_mul, pow_two, ← mul_assoc]
  have paid := ord.mul_lt_left denSmall zPositive
  rw [mul_comm z (φ.toFun Db.remainder * z), mul_comm z (ord.abs (eval (derivative D) root))] at paid
  exact paid

end

end Purelib.Polynomial.Dense.Rational.CauchyIndex
