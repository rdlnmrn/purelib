module

public import Purelib.Polynomial.Dense.Rational.Roots.Removal
public import Purelib.Algebra.Galois.OrderedExtension.RationalRoot
import Purelib.Polynomial.Dense.Rational.Extensionality
import Purelib.Polynomial.Dense.Division.Synthetic
import Purelib.Polynomial.Dense.GCD
import Purelib.Algebra.Galois.PolyNorm
public import Purelib.Polynomial.Dense.LogarithmicResidue
public import Purelib.Polynomial.Dense.Map.Basic
import Purelib.Algebra.Galois.SolvableSeries
public import Purelib.Polynomial.Dense.Rational.Linear.Translated
import Purelib.Polynomial.Dense.Map.Ring
import Purelib.Algebra.Group.Basic
import Purelib.Polynomial.Dense.Power
import Purelib.Tactic.Ring

/-! Readback of rational linear-factor removal at a point in an explicit extension. -/

public section

namespace Purelib.Polynomial.Dense.Rational.Roots

open Purelib.Algebra.Galois
open Purelib.Algebra.Field (ExplicitField)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Linear.Translated (affineVariable affineVariable_eval)

/-- An identity on a proper rational interval holds at every argument in any scalar extension. -/
theorem eval_over_of_eq_on_interval {K : Type*} [CommRing K] (φ : RingMap Rational K)
    {p q : CoordinatePolynomial} {l u : Rational} (proper : l < u)
    (same : ∀ t, l < t → t < u → p.eval t = q.eval t) (x : K) :
    evalPolyRing φ p x = evalPolyRing φ q x := by
  have eq := Extensionality.rational_normalized_eq_of_eval_eq_on_interval
    (DensePolynomial.normalize_normalize p) (DensePolynomial.normalize_normalize q) proper (fun t a b => by
      rw [DensePolynomial.eval_normalize, DensePolynomial.eval_normalize, same t a b])
  rw [← evalPolyRing_normalize φ p, ← evalPolyRing_normalize φ q, eq]

/-- Evaluation in a scalar extension commutes with every finite rational polynomial power. -/
theorem eval_power_over {K : Type*} [CommRing K] (φ : RingMap Rational K) (p : CoordinatePolynomial)
    (x : K) (n : Nat) : evalPolyRing φ (Power.power p n) x = (evalPolyRing φ p x) ^ n := by
  induction n with
  | zero => rw [Power.power, evalPolyRing_constant, φ.map_one, pow_zero]
  | succ n ih => rw [Power.power, evalPolyRing_mul charZero_rational, ih, pow_succ]

/-- The translated linear polynomial evaluates to subtraction of the embedded rational center. -/
theorem eval_affine {K : Type*} [CommRing K] (φ : RingMap Rational K) (r : Rational) (x : K) :
    evalPolyRing φ (affineVariable r) x = x - φ.toFun r := by
  change (0 * x + φ.toFun 1) * x + φ.toFun (-r) = _
  rw [φ.map_one, φ.map_neg]
  ring1

/-- The rational factorization evaluates identically after any scalar ring map. -/
theorem FactorAt.eval_over {K : Type*} [CommRing K] {p : CoordinatePolynomial} {r : Rational}
    (f : FactorAt p r) (φ : RingMap Rational K) (x : K) :
    evalPolyRing φ p x = evalPolyRing φ f.cofactor x * (x - φ.toFun r) ^ f.order := by
  have h := evalPolyRing_eval_congr charZero_rational φ (p := p)
    (q := f.cofactor * Power.power (affineVariable r) f.order) x (fun t => by
      rw [DensePolynomial.eval_mul, Power.eval_power, affineVariable_eval, f.factor])
  rwa [evalPolyRing_mul charZero_rational, eval_power_over, eval_affine] at h

/-- An injective coefficient map preserves the certified order at a rational coordinate.

The mapped cofactor itself witnesses the order, including order zero at a regular point. -/
theorem FactorAt.hasRootOrder_map {K : Type*} [ExplicitField K] [DecidableEq K] {p : CoordinatePolynomial}
    {r : Rational} (f : FactorAt p r) (φ : RingMap Rational K) (injective : Function.Injective φ.toFun) :
    HasRootOrder (Map.map φ.toFun p) (φ.toFun r) f.order := by
  refine ⟨Map.map φ.toFun f.cofactor, ?_, fun x => (f.eval_over φ x).trans (mul_comm _ _)⟩
  exact fun zero => f.regular ((evalPolyRing_at_scalar_zero_iff φ injective f.cofactor r).mp zero)

/-- Removing a rational linear power preserves every multiplicity away from its coordinate. -/
theorem FactorAt.order_away_iff {K : Type*} [ExplicitField K] [DecidableEq K] (charZero : CharZeroField K)
    {p : CoordinatePolynomial} {r : Rational} (f : FactorAt p r) (φ : RingMap Rational K) {x : K}
    (away : x ≠ φ.toFun r) (m : Nat) :
    HasRootOrder (Map.map φ.toFun p) x m ↔ HasRootOrder (Map.map φ.toFun f.cofactor) x m := by
  let power := Map.map φ.toFun (Power.power (affineVariable r) f.order)
  have read (t : K) : power.eval t = (t - φ.toFun r) ^ f.order :=
    (eval_power_over φ _ t _).trans (congrArg (· ^ f.order) (eval_affine φ r t))
  have regular : power.eval x ≠ 0 := by
    rw [read]
    exact ExplicitField.pow_ne_zero_of_ne_zero (fun z => away (Purelib.Algebra.Group.eq_of_sub_eq_zero z)) _
  have lift {k} (h : HasRootOrder (Map.map φ.toFun f.cofactor) x k) : HasRootOrder (Map.map φ.toFun p) x k := by
    obtain ⟨q, nz, fact⟩ := h
    refine ⟨q * power, ?_, fun t => ?_⟩
    · rw [DensePolynomial.eval_mul]
      exact ExplicitField.mul_ne_zero nz regular
    · change evalPolyRing φ p t = _
      rw [f.eval_over, show evalPolyRing φ f.cofactor t = _ from fact t, DensePolynomial.eval_mul, read, mul_assoc]
  refine ⟨fun h => ?_, lift⟩
  have inj : Function.Injective φ.toFun := fun _ _ h => φ.injective_of_field (one_ne_zero_of_charZero charZero) h
  have nz := (Map.map_isZero φ.toFun φ.map_zero inj f.cofactor).trans
    (DensePolynomial.isZero_false_of_eval_ne f.regular)
  obtain ⟨k, _, hk⟩ := factor_at_point _ x nz
  exact (h.unique charZero (lift hk)).symm ▸ hk

/-- At every point distinct from the removed rational coordinates, the same extension
element is a zero of the residual exactly when it is a zero of the original. -/
theorem Removal.eval_zero_iff {K : Type*} [ExplicitField K] [DecidableEq K]
    {p q : CoordinatePolynomial} {rs : List Rational} (removed : Removal p rs q)
    (φ : RingMap Rational K) (x : K) (away : ∀ r ∈ rs, x ≠ φ.toFun r) :
    evalPolyRing φ q x = 0 ↔ evalPolyRing φ p x = 0 := by
  induction removed with
  | nil => exact Iff.rfl
  | @cons p r rs q f rest ih =>
    refine (ih (fun t h => away t (.tail _ h))).trans ?_
    rw [f.eval_over φ x]
    constructor
    · intro h
      rw [h, zero_mul]
    · intro h
      by_cases zero : evalPolyRing φ f.cofactor x = 0
      · exact zero
      · have offset : x - φ.toFun r ≠ 0 := fun z => away r (.head _) (calc
          x = (x - φ.toFun r) + φ.toFun r := by ring1
          _ = φ.toFun r := by rw [z, zero_add])
        exact (ExplicitField.mul_ne_zero zero (ExplicitField.pow_ne_zero_of_ne_zero offset _) h).elim

/-- Removing the listed factors leaves exactly the ordered roots outside their rational coordinates.

The witness in either direction retains its field, point and interval. -/
theorem Removal.orderedRoot_iff {p q : CoordinatePolynomial} {rs : List Rational} (removed : Removal p rs q)
    (a b : Rational) : Nonempty (RationalOrderedRoot q a b) ↔
      ∃ root : RationalOrderedRoot p a b, ∀ r ∈ rs, root.point ≠ root.embedding.ringMap.toFun r := by
  constructor
  · rintro ⟨root⟩
    let φ := root.embedding.ringMap
    have away (r : Rational) (member : r ∈ rs) : root.point ≠ φ.toFun r := by
      intro same
      have zero : evalPolyRing φ q root.point = 0 := root.is_root
      rw [same] at zero
      exact ((removed.zero_iff r).mp ((evalPolyRing_at_scalar_zero_iff φ root.embedding_injective q r).mp zero)).2
        member
    exact ⟨root.of_equation ((removed.eval_zero_iff φ _ away).mp root.is_root), away⟩
  · rintro ⟨root, away⟩
    exact ⟨root.of_equation ((removed.eval_zero_iff _ _ away).mpr root.is_root)⟩

/-- A rational polynomial containing the nth power of a vanishing factor has root order at least n
at any point in a characteristic-zero scalar extension. The residual may vanish there as well. -/
theorem le_order_of_power_factor_over {K : Type*} [ExplicitField K] [DecidableEq K]
    (charZero : CharZeroField K) (φ : RingMap Rational K) {p g h : CoordinatePolynomial}
    {x : K} {m n : Nat}
    (exactOrder : HasRootOrder (Map.map φ.toFun p) x m)
    (zero : evalPolyRing φ g x = 0)
    (identity : ∀ t, p.eval t = (g.eval t) ^ n * h.eval t) : n ≤ m := by
  let division := Division.Synthetic.divide (Map.map φ.toFun g) x
  have divided (y : K) :
      evalPolyRing φ g y = (y - x) * division.quotient.eval y := by
    have d := division.eval_eq y
    rw [division.remainder_eval, show (Map.map φ.toFun g).eval x = 0 from zero, add_zero] at d
    exact d
  apply exactOrder.le_of_factorization charZero (Power.power division.quotient n * Map.map φ.toFun h)
  intro y
  have id := evalPolyRing_eval_congr charZero_rational φ (p := p) (q := Power.power g n * h) y (fun t => by
    rw [DensePolynomial.eval_mul, Power.eval_power, identity t])
  change evalPolyRing φ p y = _
  rw [id, evalPolyRing_mul charZero_rational, eval_power_over, divided, DensePolynomial.eval_mul, Power.eval_power]
  have expand (a b : K) (k : Nat) : (a * b) ^ k = a ^ k * b ^ k := by
    induction k with
    | zero => rw [pow_zero, pow_zero, pow_zero, one_mul]
    | succ k ih => rw [pow_succ, pow_succ, pow_succ, ih]; ring1
  rw [expand, mul_assoc]
  rfl

/-- A rational polynomial containing the nth power of a vanishing factor has root order at least n
in the chosen ordered realization. The residual is allowed to vanish at that point as well. -/
theorem le_order_of_power_factor {p g h : CoordinatePolynomial} {l u : Rational}
    (root : RationalOrderedRoot p l u) {m n : Nat}
    (exactOrder : HasRootOrder (Map.map root.embedding.ringMap.toFun p) root.point m)
    (zero : evalPolyRing root.embedding.ringMap g root.point = 0)
    (identity : ∀ t, p.eval t = (g.eval t) ^ n * h.eval t) : n ≤ m :=
  le_order_of_power_factor_over root.order.charZero root.embedding.ringMap exactOrder zero identity

/-- A finite family vanishing at one point in a scalar extension has a common rational polynomial
factor vanishing there, seeded by any nonzero rational polynomial vanishing at that point. -/
theorem commonFactor_at_point {K : Type*} [CommRing K] (φ : RingMap Rational K) (x : K)
    {p : CoordinatePolynomial} (nz : p.isZero = false) (pZero : evalPolyRing φ p x = 0)
    (polys : List CoordinatePolynomial) (zeros : ∀ q ∈ polys, evalPolyRing φ q x = 0) :
    ∃ (g : CoordinatePolynomial) (cofactor : CoordinatePolynomial → CoordinatePolynomial),
      g.isZero = false ∧ evalPolyRing φ g x = 0 ∧
      ∀ q ∈ polys, ∀ t, q.eval t = g.eval t * (cofactor q).eval t := by
  induction polys with
  | nil => exact ⟨p, fun _ => 0, nz, pZero, fun _ m => nomatch m⟩
  | cons q qs ih =>
    obtain ⟨g, cofactor, gnz, gz, fact⟩ := ih (fun f m => zeros f (.tail _ m))
    let b := GCD.extendedGCD q g
    let next := fun f => if f = q then b.pFactor else b.qFactor * cofactor f
    refine ⟨b.gcd, next, b.nonzero (.inr gnz), ?_, ?_⟩
    · have id := evalPolyRing_eval_congr charZero_rational φ (p := b.gcd) (q := b.left * q + b.right * g)
        x (fun t => by
          rw [DensePolynomial.eval_add, DensePolynomial.eval_mul, DensePolynomial.eval_mul]
          exact b.identity t)
      change evalPolyRing φ b.gcd x = 0
      rw [id, evalPolyRing_add charZero_rational, evalPolyRing_mul charZero_rational,
        evalPolyRing_mul charZero_rational, zeros q (.head _), gz, mul_zero, mul_zero, add_zero]
    · intro f m t
      by_cases same : f = q
      · subst f
        unfold next
        rw [ite_eq_left rfl]
        exact b.pIdentity t
      · have tail : f ∈ qs := by
          cases m with
          | head => exact (same rfl).elim
          | tail _ h => exact h
        unfold next
        rw [ite_eq_right same, DensePolynomial.eval_mul, ← mul_assoc, ← b.qIdentity, ← fact f tail]

/-- A finite family vanishing at one algebraic point has a common rational polynomial factor vanishing there.

A nonzero defining polynomial seeds finite extended Euclid, including for an empty family. The returned
cofactor function reconstructs each original family member on the whole rational axis. -/
theorem commonFactor_at_root {p : CoordinatePolynomial} {l u : Rational} (root : RationalOrderedRoot p l u)
    (nz : p.isZero = false) (polys : List CoordinatePolynomial)
    (zeros : ∀ q ∈ polys, evalPolyRing root.embedding.ringMap q root.point = 0) :
    ∃ (g : CoordinatePolynomial) (cofactor : CoordinatePolynomial → CoordinatePolynomial),
      g.isZero = false ∧ evalPolyRing root.embedding.ringMap g root.point = 0 ∧
      ∀ q ∈ polys, ∀ t, q.eval t = g.eval t * (cofactor q).eval t :=
  commonFactor_at_point root.embedding.ringMap root.point nz root.is_root polys zeros

end Purelib.Polynomial.Dense.Rational.Roots

end
