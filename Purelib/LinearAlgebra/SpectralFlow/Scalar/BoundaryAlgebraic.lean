module

public import Purelib.LinearAlgebra.SpectralFlow.Scalar.Algebraic
public import Purelib.Polynomial.Dense.Rational.Roots.Extension
import Purelib.Polynomial.Dense.Map.Ring
import Purelib.Polynomial.Dense.Rational.Linear.Translated
import Purelib.Polynomial.Dense.Power
import Purelib.Data.Rat.Sign.Products
import Purelib.Data.Int.Arithmetic
import Purelib.Data.List.Map
import Purelib.Data.List.Membership
import Purelib.Tactic.Ring
import Purelib.Tactic.QuotientFreeOmega
meta import Purelib.Elab.ConstructiveInjectivity

/-! Scalar algebraic crossings after removal of the two boundary factors. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Scalar

open Purelib.Algebra.Galois
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order.Arithmetic (sub_neg_direct sub_pos_direct)
open Sign.Basic (sign sign_of_pos sign_of_neg sign_mul)
open Sign.Products (sign_power)
open Purelib.Polynomial.Dense
open Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.Polynomial.Dense.Rational.Linear.Translated (affineVariable affineVariable_eval)
open Purelib.Polynomial.Dense.Rational.Roots
open FactorAt (negativeInertia)

set_option genInjectivity false in
/-- Two successive full linear-factor extractions, at the lower and then the upper endpoint. -/
structure BoundaryDeflation (p : CoordinatePolynomial) (cell : Interval.Proper.Cell) where
  /-- Factor of the original polynomial at the lower endpoint. -/
  lowerFactor : FactorAt p cell.interval.lower
  /-- Factor at the upper endpoint after removing the lower factor. -/
  upperAfterLower : FactorAt lowerFactor.cofactor cell.interval.upper

constructive_injectivity BoundaryDeflation

/-- Remove both boundary powers. With two regular endpoints the residual is the original coefficient table. -/
def deflateEndpoints (p : CoordinatePolynomial) (nz : p.isZero = false) (cell : Interval.Proper.Cell) :
    BoundaryDeflation p cell :=
  if clear : p.eval cell.interval.lower ≠ 0 ∧ p.eval cell.interval.upper ≠ 0 then
    ⟨FactorAt.ofRegular clear.1, FactorAt.ofRegular clear.2⟩
  else
    let lower := factorAt p nz cell.interval.lower
    ⟨lower, factorAt lower.cofactor (DensePolynomial.isZero_false_of_eval_ne lower.regular) cell.interval.upper⟩

namespace BoundaryDeflation

variable {p : CoordinatePolynomial} {cell : Interval.Proper.Cell} (d : BoundaryDeflation p cell)

/-- Polynomial remaining after both extractions. -/
abbrev residual := d.upperAfterLower.cofactor

/-- The two retained extractions in their original order. -/
def removed : Removal p [cell.interval.lower, cell.interval.upper] d.residual :=
  .cons d.lowerFactor (.cons d.upperAfterLower (.nil _))

/-- The second extraction preserves regularity at the distinct lower endpoint. -/
theorem lowerClear : d.residual.eval cell.interval.lower ≠ 0 :=
  fun z => d.lowerFactor.regular ((d.upperAfterLower.cofactor_zero_iff cell.proper.ne).mp z)

/-- The residual is regular at the point of its last extraction. -/
theorem upperClear : d.residual.eval cell.interval.upper ≠ 0 := d.upperAfterLower.regular

/-- Restore the lower power in the upper cofactor to express the upper factor on the original polynomial. -/
def upperFactor : FactorAt p cell.interval.upper where
  order := d.upperAfterLower.order
  cofactor := d.residual * Power.power (affineVariable cell.interval.lower) d.lowerFactor.order
  factor t := by
    rw [d.lowerFactor.factor t, d.upperAfterLower.factor t, DensePolynomial.eval_mul, Power.eval_power,
      affineVariable_eval]
    exact mul_right_comm _ _ _
  regular := by
    rw [DensePolynomial.eval_mul, Power.eval_power,
      affineVariable_eval]
    exact Fraction.Field.mul_ne_zero_direct d.upperClear
      (Fraction.Field.pow_ne_zero_direct _ (sub_pos_direct cell.proper).ne' _)

/-- Throughout the open interval, only the parity of the upper order affects the sign of the residual. -/
theorem interior_sign_eq {t : Rational} (lo : cell.interval.lower < t) (hi : t < cell.interval.upper) :
    sign (p.eval t) = sign (d.residual.eval t) * (-1 : Int) ^ d.upperFactor.order := by
  rw [d.lowerFactor.factor t, sign_mul, sign_power, sign_of_pos (sub_pos_direct lo), one_pow, mul_one,
    d.upperAfterLower.factor t, sign_mul, sign_power, sign_of_neg (sub_neg_direct hi)]
  rfl

/-- The same parity twist gives both inward signs, even at singular endpoints. -/
theorem inward_signs_eq :
    d.lowerFactor.rightSign = sign (d.residual.eval cell.interval.lower) * (-1 : Int) ^ d.upperFactor.order ∧
    d.upperFactor.leftSign = sign (d.residual.eval cell.interval.upper) * (-1 : Int) ^ d.upperFactor.order := by
  constructor
  · rw [FactorAt.rightSign_eq, d.upperAfterLower.factor, sign_mul, sign_power, sign_of_neg (sub_neg_direct cell.proper)]
    rfl
  · rw [FactorAt.leftSign_eq, FactorAt.rightSign_eq]
    change sign ((d.residual * Power.power (affineVariable cell.interval.lower) d.lowerFactor.order).eval
      cell.interval.upper) * _ = _
    rw [DensePolynomial.eval_mul, Power.eval_power, affineVariable_eval, sign_mul, sign_power,
      sign_of_pos (sub_pos_direct cell.proper), one_pow, mul_one]

/-- Deflation keeps the original field and point of an interior root. -/
@[expose] def residualRoot (root : RationalOrderedRoot p cell.interval.lower cell.interval.upper) :
    RationalOrderedRoot d.residual cell.interval.lower cell.interval.upper :=
  root.of_equation ((d.removed.eval_zero_iff root.embedding.ringMap _ (fun r m => by
    rcases Purelib.Data.List.Membership.mem_cons.mp m with eq | rest
    · exact eq ▸ root.ne_endpoints.1
    · exact (Purelib.Data.List.Membership.mem_singleton.mp rest) ▸ root.ne_endpoints.2)).mpr root.is_root)

/-- The original and residual polynomials have exactly the same order at each strict interior root. -/
theorem hasRootOrder_iff (root : RationalOrderedRoot p cell.interval.lower cell.interval.upper) (m : Nat) :
    HasRootOrder (Map.map root.embedding.ringMap.toFun p) root.point m ↔
      HasRootOrder (Map.map root.embedding.ringMap.toFun d.residual) root.point m :=
  (d.lowerFactor.order_away_iff root.order.charZero _ root.ne_endpoints.1 m).trans
    (d.upperAfterLower.order_away_iff root.order.charZero _ root.ne_endpoints.2 m)

end BoundaryDeflation

set_option genInjectivity false in
/-- All interior algebraic events together with the two original boundary contributions. -/
structure FullAlgebraicInventory (p : CoordinatePolynomial) (cell : Interval.Proper.Cell) where
  /-- The exact boundary factors. -/
  boundary : BoundaryDeflation p cell
  /-- Complete inventory of the regular-endpoint residual. -/
  interior : AlgebraicInventory boundary.residual cell

constructive_injectivity FullAlgebraicInventory

/-- Compute all crossings on a nonzero scalar interval, including when either endpoint vanishes. -/
def fullAlgebraicInventory (p : CoordinatePolynomial) (nz : p.isZero = false) (cell : Interval.Proper.Cell) :
    FullAlgebraicInventory p cell :=
  let d := deflateEndpoints p nz cell
  ⟨d, algebraicInventory d.residual cell d.lowerClear d.upperClear⟩

namespace FullAlgebraicInventory

variable {p : CoordinatePolynomial} {cell : Interval.Proper.Cell} (inv : FullAlgebraicInventory p cell)

/-- Translate a residual jump into the orientation of the original polynomial. -/
def eventJump (e : AlgebraicEvent inv.boundary.residual) : Int := e.jump * (-1 : Int) ^ inv.boundary.upperFactor.order

/-- Sum the translated jumps in the order of the isolating cuts. -/
def interiorTotal : Int := (inv.interior.events.map inv.eventJump).sum

/-- Readback of `interiorTotal` as the sum of translated event jumps. -/
theorem interiorTotal_eq_sum : inv.interiorTotal = (inv.interior.events.map inv.eventJump).sum := by rfl

private theorem neg_one_pow_unit (k : Nat) : (-1 : Int) ^ k = 1 ∨ (-1 : Int) ^ k = -1 := by
  induction k with
  | zero => exact .inl rfl
  | succ k ih => rw [pow_succ]; rcases ih with h | h <;> rw [h] <;> decide

/-- Every translated interior event jump lies in `{-1, 0, 1}`. -/
theorem eventJump_cases (e : AlgebraicEvent inv.boundary.residual) :
    inv.eventJump e = -1 ∨ inv.eventJump e = 0 ∨ inv.eventJump e = 1 := by
  unfold eventJump
  rcases neg_one_pow_unit inv.boundary.upperFactor.order with h | h <;>
    rcases e.jump_cases with j | j | j <;> rw [h, j] <;> decide

/-- A translated interior event jump vanishes precisely when the isolated root has even order. -/
theorem eventJump_eq_zero_iff (e : AlgebraicEvent inv.boundary.residual) :
    inv.eventJump e = 0 ↔ e.order % 2 = 0 := by
  have eqZero : inv.eventJump e = 0 ↔ e.jump = 0 := by
    unfold eventJump
    rcases neg_one_pow_unit inv.boundary.upperFactor.order with h | h <;> rw [h]
    · exact ⟨fun z => by omega0, fun z => by omega0⟩
    · exact ⟨fun z => by omega0, fun z => by omega0⟩
  exact eqZero.trans e.jump_eq_zero_iff

/-- If every interior algebraic root has even order (tangency), the interior flow vanishes and
both inward boundary signs agree. -/
theorem even_orders_zero_flow (allEven : ∀ e ∈ inv.interior.events, e.order % 2 = 0) :
    inv.interiorTotal = 0 ∧ inv.boundary.lowerFactor.rightSign = inv.boundary.upperFactor.leftSign := by
  have res := inv.interior.even_orders_zero_flow inv.boundary.lowerClear inv.boundary.upperClear allEven
  have sumZero : inv.interiorTotal = 0 := by
    suffices go : ∀ (es : List (AlgebraicEvent inv.boundary.residual)),
        (∀ e ∈ es, e.order % 2 = 0) → (es.map inv.eventJump).sum = 0 from go inv.interior.events allEven
    intro es
    induction es with
    | nil => intro _; rfl
    | cons a rest ih =>
      intro h
      rw [List.map_cons, List.sum_cons, (inv.eventJump_eq_zero_iff a).mpr (h a (.head _)),
        ih (fun e m => h e (.tail _ m))]
      rfl
  exact ⟨sumZero, by rw [inv.boundary.inward_signs_eq.1, inv.boundary.inward_signs_eq.2, res.2]⟩

/-- Each listed interior order is a positive, degree-bounded order of the original polynomial. -/
theorem order_spec {e : AlgebraicEvent inv.boundary.residual} (mem : e ∈ inv.interior.events)
    (root : RationalOrderedRoot p e.cell.interval.lower e.cell.interval.upper) :
    0 < e.order ∧ e.order ≤ p.natDegree ∧ HasRootOrder (Map.map root.embedding.ringMap.toFun p) root.point e.order := by
  have fits := inv.interior.refines e mem
  let whole := root.widen fits.1 fits.2
  let rr := inv.boundary.residualRoot whole
  let localRoot : RationalOrderedRoot inv.boundary.residual e.cell.interval.lower e.cell.interval.upper :=
    { rr with above := root.above, below := root.below }
  have h := (inv.boundary.hasRootOrder_iff whole _).mpr (e.factor localRoot).2.2
  let φ := root.embedding.ringMap
  have nz := (Map.map_isZero φ.toFun φ.map_zero root.embedding_injective p).trans inv.boundary.lowerFactor.nonzero
  obtain ⟨k, bound, hk⟩ := factor_at_point _ root.point nz
  rw [Map.map_natDegree φ.toFun φ.map_zero root.embedding_injective] at bound
  exact ⟨e.order_bounds.1, (h.unique root.order.charZero hk).symm ▸ bound, h⟩

/-- Every interior root of the original polynomial lies in a listed cut in its original field. -/
theorem covers (root : RationalOrderedRoot p cell.interval.lower cell.interval.upper) :
    ∃ e ∈ inv.interior.events, root.order.Lt (root.embedding.ringMap.toFun e.cell.interval.lower) root.point ∧
      root.order.Lt root.point (root.embedding.ringMap.toFun e.cell.interval.upper) :=
  inv.interior.covers (inv.boundary.residualRoot root)

/-- The listed cut containing a given interior root is unique. -/
theorem covers_unique (root : RationalOrderedRoot p cell.interval.lower cell.interval.upper)
    {e f : AlgebraicEvent inv.boundary.residual} (me : e ∈ inv.interior.events) (mf : f ∈ inv.interior.events)
    (he : root.order.Lt (root.embedding.ringMap.toFun e.cell.interval.lower) root.point ∧
      root.order.Lt root.point (root.embedding.ringMap.toFun e.cell.interval.upper))
    (hf : root.order.Lt (root.embedding.ringMap.toFun f.cell.interval.lower) root.point ∧
      root.order.Lt root.point (root.embedding.ringMap.toFun f.cell.interval.upper)) : e = f :=
  inv.interior.covers_unique (inv.boundary.residualRoot root) me mf he hf

private theorem twist (a b : Int) (n : Nat) (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    (negativeInertia a - negativeInertia b) * (-1 : Int) ^ n =
      negativeInertia (a * (-1 : Int) ^ n) - negativeInertia (b * (-1 : Int) ^ n) := by
  rcases neg_one_pow_unit n with h | h <;> rw [h] <;> rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide

/-- Interior jumps telescope to the difference of the original inward negative inertias. -/
theorem interiorTotal_eq :
    inv.interiorTotal = negativeInertia inv.boundary.lowerFactor.rightSign -
      negativeInertia inv.boundary.upperFactor.leftSign := by
  let k := (-1 : Int) ^ inv.boundary.upperFactor.order
  have scale (es : List (AlgebraicEvent inv.boundary.residual)) :
      (es.map inv.eventJump).sum = (es.map AlgebraicEvent.jump).sum * k := by
    induction es with
    | nil => exact (Purelib.Data.Int.Arithmetic.zero_mul _).symm
    | cons e es ih =>
      rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ih, Purelib.Data.Int.Arithmetic.add_mul]
      rfl
  rw [interiorTotal, scale, inv.interior.total, inv.boundary.inward_signs_eq.1, inv.boundary.inward_signs_eq.2]
  apply twist
  · have f := FactorAt.ofRegular inv.boundary.lowerClear
    exact (f.signs_of_regular inv.boundary.lowerClear).2 ▸ f.sign_cases.2
  · have f := FactorAt.ofRegular inv.boundary.upperClear
    exact (f.signs_of_regular inv.boundary.upperClear).2 ▸ f.sign_cases.2

/-- Boundary half-jumps and the full interior inventory recover the endpoint inertia drop. -/
theorem total_with_endpoints_eq :
    inv.boundary.lowerFactor.initialJump + inv.interiorTotal + inv.boundary.upperFactor.terminalJump =
      negativeInertia (sign (p.eval cell.interval.lower)) - negativeInertia (sign (p.eval cell.interval.upper)) := by
  rw [inv.interiorTotal_eq]
  unfold FactorAt.initialJump FactorAt.terminalJump
  omega0

/-- At regular endpoints the two inventories have identical ordered cuts, multiplicities and jumps. -/
theorem events_of_regular (cell : Interval.Proper.Cell)
    (lo : p.eval cell.interval.lower ≠ 0) (hi : p.eval cell.interval.upper ≠ 0) :
    let inv := fullAlgebraicInventory p (DensePolynomial.isZero_false_of_eval_ne lo) cell
    let reg := algebraicInventory p cell lo hi
    inv.interior.events.map (fun e => (e.cell, e.order, inv.eventJump e)) =
      reg.events.map (fun e => (e.cell, e.order, e.jump)) := by
  let read (d : BoundaryDeflation p cell) :=
    let inv : FullAlgebraicInventory p cell := ⟨d, algebraicInventory d.residual cell d.lowerClear d.upperClear⟩
    inv.interior.events.map (fun e => (e.cell, e.order, inv.eventJump e))
  have clear : p.eval cell.interval.lower ≠ 0 ∧ p.eval cell.interval.upper ≠ 0 := ⟨lo, hi⟩
  have same : deflateEndpoints p (DensePolynomial.isZero_false_of_eval_ne lo) cell =
      (⟨FactorAt.ofRegular lo, FactorAt.ofRegular hi⟩ : BoundaryDeflation p cell) := by
    unfold deflateEndpoints
    rw [dite_eq_left clear]
  refine (congrArg read same).trans ?_
  apply Purelib.Data.List.Map.map_congr_left
  intro e _
  change (_, _, e.jump * (1 : Int)) = (_, _, e.jump)
  rw [Purelib.Data.Int.Arithmetic.mul_one]

/-- At regular endpoints the event count and total jump agree with the regular inventory. -/
theorem eq_algebraicInventory_of_regular (cell : Interval.Proper.Cell)
    (lo : p.eval cell.interval.lower ≠ 0) (hi : p.eval cell.interval.upper ≠ 0) :
    let inv := fullAlgebraicInventory p (DensePolynomial.isZero_false_of_eval_ne lo) cell
    let reg := algebraicInventory p cell lo hi
    inv.interior.events.length = reg.events.length ∧ inv.interiorTotal = (reg.events.map AlgebraicEvent.jump).sum := by
  intro inv reg
  have len := congrArg List.length (events_of_regular cell lo hi)
  rw [Purelib.Data.List.Map.length_map, Purelib.Data.List.Map.length_map] at len
  exact ⟨len, by
    rw [inv.interiorTotal_eq, reg.total, (inv.boundary.lowerFactor.signs_of_regular lo).2,
      (inv.boundary.upperFactor.signs_of_regular hi).1]⟩

end FullAlgebraicInventory

end Purelib.LinearAlgebra.SpectralFlow.Scalar

end
