module

public import Purelib.Algebra.Galois.OrderedExtension
public import Purelib.Polynomial.Dense.Derivative
public import Purelib.Polynomial.Dense.Rational.Basic
import Purelib.Polynomial.Piecewise.Basic
import Purelib.Algebra.Galois.OrderedExtension.Taylor
import Purelib.Polynomial.Dense.Division.Synthetic
import Purelib.Polynomial.Dense.Power
import Purelib.Polynomial.Dense.Map.Ring
import Purelib.Data.List.Map
import Purelib.Data.List.Membership
import Purelib.Tactic.Ring
import Purelib.Tactic.QuotientFreeOmega

/-! Algebraic Rolle's theorem, Mean Value Theorem, and monotonicity over explicit finite ordered extensions. -/

public section

namespace Purelib.Polynomial.Piecewise

open Purelib.Algebra.Field (ExplicitField)
open Purelib.Algebra.Galois
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Derivative
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)

/-- Mapping a polynomial along a ring homomorphism commutes with taking the formal derivative. -/
private theorem eval_derivative_map_eq {K L : Type*} [ExplicitField K] [DecidableEq K]
    [ExplicitField L] [DecidableEq L] (charZero : CharZeroField K) (φ : RingMap K L)
    (p : DensePolynomial K) (x : L) :
    (derivative (Map.map φ.toFun p)).eval x = evalPolyRing φ (derivative p) x := by
  have foldlEq : ∀ (cs : List K) (v d : DensePolynomial K),
      (cs.map φ.toFun).foldl (evalDerivativeStep x) (evalPolyRing φ v x, evalPolyRing φ d x) =
        (evalPolyRing φ (cs.foldl derivativeStep (v, d)).1 x,
         evalPolyRing φ (cs.foldl derivativeStep (v, d)).2 x) := by
    intro cs
    induction cs with
    | nil => intro _ _; rfl
    | cons c cs ih =>
      intro v d
      simp only [List.map_cons, List.foldl_cons, evalDerivativeStep, derivativeStep]
      have hv : evalPolyRing φ v x * x + φ.toFun c =
          evalPolyRing φ (DensePolynomial.shift 1 v + DensePolynomial.constant c) x := by
        rw [evalPolyRing_add charZero, evalPolyRing_constant]
        have hs : evalPolyRing φ (DensePolynomial.shift 1 v) x = evalPolyRing φ v x * x := by
          have eq := evalPolyRing_eval_congr charZero φ (p := DensePolynomial.shift 1 v)
            (q := v * ⟨[1, 0]⟩) x (fun t => by
              rw [DensePolynomial.eval_shift, pow_one, DensePolynomial.eval_mul]
              change _ = v.eval t * ((0 * t + 1) * t + 0)
              ring1)
          rw [eq, evalPolyRing_mul charZero]
          congr 1
          change (0 * x + φ.toFun 1) * x + φ.toFun 0 = x
          rw [φ.map_one, φ.map_zero]
          ring1
        rw [hs]
      have hd : evalPolyRing φ d x * x + evalPolyRing φ v x =
          evalPolyRing φ (DensePolynomial.shift 1 d + v) x := by
        rw [evalPolyRing_add charZero]
        have hs : evalPolyRing φ (DensePolynomial.shift 1 d) x = evalPolyRing φ d x * x := by
          have eq := evalPolyRing_eval_congr charZero φ (p := DensePolynomial.shift 1 d)
            (q := d * ⟨[1, 0]⟩) x (fun t => by
              rw [DensePolynomial.eval_shift, pow_one, DensePolynomial.eval_mul]
              change _ = d.eval t * ((0 * t + 1) * t + 0)
              ring1)
          rw [eq, evalPolyRing_mul charZero]
          congr 1
          change (0 * x + φ.toFun 1) * x + φ.toFun 0 = x
          rw [φ.map_one, φ.map_zero]
          ring1
        rw [hs]
      rw [hv, hd]
      exact ih _ _
  have h := congrArg Prod.snd (foldlEq p.coeffs 0 0)
  rw [evalPolyRing_zero] at h
  rw [eval_derivative]
  exact h

/-- Evaluation of the monic linear polynomial `X - c` over any field. -/
private theorem eval_monicLinear {K : Type*} [ExplicitField K] [DecidableEq K] (c x : K) :
    (⟨[1, -c]⟩ : DensePolynomial K).eval x = x - c := by
  change (0 * x + 1) * x + -c = x - c
  ring1

/-- Derivative of the monic linear polynomial `X - c` evaluates to `1`. -/
private theorem eval_derivative_monicLinear {K : Type*} [ExplicitField K] [DecidableEq K] (c x : K) :
    (derivative (⟨[1, -c]⟩ : DensePolynomial K)).eval x = 1 := by
  rw [eval_derivative]
  change ((0 * x + 0) * x + (0 * x + 1)) = 1
  ring1

/-- Derivative of `(X - c)^m` evaluates to `m * (x - c)^(m - 1)` for `m ≥ 1`. -/
private theorem eval_derivative_monicLinear_power_succ {K : Type*} [ExplicitField K] [DecidableEq K]
    (c x : K) (m : Nat) :
    (derivative (Power.power (⟨[1, -c]⟩ : DensePolynomial K) (m + 1))).eval x =
      ((m + 1 : Nat) : K) * (x - c) ^ m := by
  rw [Power.eval_derivative_power_succ, eval_monicLinear, eval_derivative_monicLinear, mul_one, Nat.cast_succ]

/-- Synthetic factorization at a point returning a cofactor with exact degree drop. -/
private theorem factor_at_point_degree {K : Type*} [ExplicitField K] [DecidableEq K]
    (p : DensePolynomial K) (point : K) (nonzero : p.isZero = false) :
    ∃ (order : Nat) (residual : DensePolynomial K),
      order + residual.natDegree ≤ p.natDegree ∧
      residual.eval point ≠ 0 ∧
      ∀ x, p.eval x = (x - point) ^ order * residual.eval x := by
  suffices bounded : ∀ fuel (poly : DensePolynomial K), poly.natDegree ≤ fuel → poly.isZero = false →
      ∃ (order : Nat) (residual : DensePolynomial K),
        order + residual.natDegree ≤ poly.natDegree ∧
        residual.eval point ≠ 0 ∧
        ∀ x, poly.eval x = (x - point) ^ order * residual.eval x from
    bounded p.natDegree p (Nat.le_refl _) nonzero
  intro fuel
  induction fuel with
  | zero =>
    intro poly deg nz
    have d0 : poly.natDegree = 0 := Nat.eq_zero_of_le_zero deg
    have clear : poly.eval point ≠ 0 := by
      have c := DensePolynomial.normalize_eq_constant_leadingCoeff_of_degree_zero nz d0
      rw [← DensePolynomial.eval_normalize, c, DensePolynomial.eval_constant]
      exact DensePolynomial.leadingCoeff_ne_zero nz
    exact ⟨0, poly, by omega0, clear, fun x => by rw [pow_zero, one_mul]⟩
  | succ fuel ih =>
    intro poly deg nz
    by_cases zero : poly.eval point = 0
    · let orig := poly.normalize
      have norm : orig.normalize = orig := DensePolynomial.normalize_normalize _
      have origNz : orig.isZero = false := (DensePolynomial.isZero_normalize _).trans nz
      have pos : 0 < orig.natDegree := by
        apply Nat.pos_of_ne_zero
        intro d0
        have c := DensePolynomial.normalize_eq_constant_leadingCoeff_of_degree_zero origNz d0
        have h : orig.eval point ≠ 0 := by
          rw [← DensePolynomial.eval_normalize, c, DensePolynomial.eval_constant]
          exact DensePolynomial.leadingCoeff_ne_zero origNz
        exact h ((DensePolynomial.eval_normalize _ _).trans zero)
      let div := Division.Synthetic.divide orig point
      have lead := DensePolynomial.leadingCoeff_ne_zero origNz
      have qNz : div.quotient.isZero = false := by
        cases qz : div.quotient.isZero with
        | false => rfl
        | true =>
          have head := div.quotient_leadingCoeff norm pos lead
          have coll := DensePolynomial.normalize_eq_zero_of_isZero qz
          change div.quotient.normalize.coeffs.headD 0 = orig.leadingCoeff at head
          rw [coll] at head
          exact (lead head.symm).elim
      have qDeg := div.quotient_degree norm pos lead
      have origDeg : orig.natDegree = poly.natDegree := DensePolynomial.natDegree_normalize _
      have qBound : div.quotient.natDegree ≤ fuel := by omega0
      obtain ⟨ord, res, hDeg, hClear, hFact⟩ := ih div.quotient qBound qNz
      have remZero := div.remainder_eval.trans ((DensePolynomial.eval_normalize _ _).trans zero)
      refine ⟨ord + 1, res, by omega0, hClear, fun x => ?_⟩
      rw [← DensePolynomial.eval_normalize, div.eval_eq, remZero, hFact x, pow_succ]
      generalize (x - point) ^ ord = pw
      ring1
    · exact ⟨0, poly, by omega0, zero, fun x => by rw [pow_zero, one_mul]⟩

/-- Product of linear factors `∏ (X - c)^e` over a field. -/
private def linearFactorProd {K : Type*} [ExplicitField K] [DecidableEq K] : List (K × Nat) → DensePolynomial K
  | [] => DensePolynomial.constant 1
  | (c, e) :: rest => Power.power ⟨[1, -c]⟩ e * linearFactorProd rest

/-- Evaluating `linearFactorProd` multiplies the factor powers. -/
private theorem eval_linearFactorProd_cons {K : Type*} [ExplicitField K] [DecidableEq K]
    (c : K) (e : Nat) (rest : List (K × Nat)) (x : K) :
    (linearFactorProd ((c, e) :: rest)).eval x = (x - c) ^ e * (linearFactorProd rest).eval x := by
  change (Power.power (⟨[1, -c]⟩ : DensePolynomial K) e * linearFactorProd rest).eval x = _
  rw [DensePolynomial.eval_mul, Power.eval_power, eval_monicLinear]

/-- Mapping `linearFactorProd` along a ring homomorphism preserves evaluations. -/
private theorem evalPolyRing_linearFactorProd {K L : Type*} [ExplicitField K] [DecidableEq K]
    [ExplicitField L] [DecidableEq L] (charZero : CharZeroField K) (φ : RingMap K L)
    (factors : List (K × Nat)) (x : L) :
    evalPolyRing φ (linearFactorProd factors) x =
      (linearFactorProd (factors.map fun p => (φ.toFun p.1, p.2))).eval x := by
  induction factors with
  | nil =>
    change evalPolyRing φ (DensePolynomial.constant 1) x = (DensePolynomial.constant 1).eval x
    rw [evalPolyRing_constant, φ.map_one, DensePolynomial.eval_constant]
  | cons ce rest ih =>
    rcases ce with ⟨c, e⟩
    change evalPolyRing φ (Power.power ⟨[1, -c]⟩ e * linearFactorProd rest) x = _
    rw [evalPolyRing_mul charZero, ih, List.map_cons, eval_linearFactorProd_cons]
    congr 1
    induction e with
    | zero =>
      rw [Power.power, evalPolyRing_constant, φ.map_one, pow_zero]
    | succ k ihk =>
      rw [Power.power, evalPolyRing_mul charZero, ihk, pow_succ]
      congr 1
      change (0 * x + φ.toFun 1) * x + φ.toFun (-c) = x - φ.toFun c
      rw [φ.map_one, φ.map_neg]
      ring1

/-- Every factor `(t - c)^e` with `c < u` or `v < c` has the same sign at `u` and `v`. -/
private theorem linearFactorProd_same_sign {K : Type*} [ExplicitField K] [DecidableEq K]
    (ord : ArchimedeanOrderedField K) {u v : K} (uv : ord.Lt u v)
    (factors : List (K × Nat)) (outside : ∀ ce ∈ factors, ord.Lt ce.1 u ∨ ord.Lt v ce.1) :
    ord.Pos ((linearFactorProd factors).eval u * (linearFactorProd factors).eval v) := by
  induction factors with
  | nil =>
    change ord.Pos ((DensePolynomial.constant 1).eval u * (DensePolynomial.constant 1).eval v)
    rw [DensePolynomial.eval_constant, DensePolynomial.eval_constant, mul_one]
    exact ord.pos_one
  | cons ce rest ih =>
    rcases ce with ⟨c, e⟩
    rw [eval_linearFactorProd_cons, eval_linearFactorProd_cons]
    have hPair : ord.Pos ((u - c) ^ e * (v - c) ^ e) := by
      have hBase : ord.Pos ((u - c) * (v - c)) := by
        rcases outside (c, e) (.head _) with hLeft | hRight
        · exact ord.pos_mul hLeft (ord.lt_trans hLeft uv)
        · have h1 : ord.Pos (-(u - c)) := by
            rw [show -(u - c) = c - u by ring1]
            exact ord.lt_trans uv hRight
          have h2 : ord.Pos (-(v - c)) := by
            rw [show -(v - c) = c - v by ring1]
            exact hRight
          have hProd := ord.pos_mul h1 h2
          rwa [show -(u - c) * -(v - c) = (u - c) * (v - c) by ring1] at hProd
      have eqPow : ∀ k, (u - c) ^ k * (v - c) ^ k = ((u - c) * (v - c)) ^ k := by
        intro k
        induction k with
        | zero => rw [pow_zero, pow_zero, pow_zero, one_mul]
        | succ k ihk =>
          rw [pow_succ, pow_succ, pow_succ, ← ihk]
          generalize (u - c) ^ k = uk
          generalize (v - c) ^ k = vk
          ring1
      rw [eqPow]
      exact ord.pos_pow hBase e
    have hRest := ih (fun x m => outside x (.tail _ m))
    have rearr : (u - c) ^ e * (linearFactorProd rest).eval u * ((v - c) ^ e * (linearFactorProd rest).eval v) =
        ((u - c) ^ e * (v - c) ^ e) * ((linearFactorProd rest).eval u * (linearFactorProd rest).eval v) := by
      generalize (u - c) ^ e = ue
      generalize (v - c) ^ e = ve
      ring1
    rw [rearr]
    exact ord.pos_mul hPair hRest

/-- Helper: positive sign of `a * b` when `a` and `b` are nonzero and have the same sign, or negative otherwise. -/
private theorem prod_sign_cases {K : Type*} [ExplicitField K] (ord : ArchimedeanOrderedField K)
    {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    ord.Pos (a * b) ∨ ord.Pos (-(a * b)) := by
  rcases ord.trichotomy a with za | haPos | haNeg
  · exact (ha za).elim
  · rcases ord.trichotomy b with zb | hbPos | hbNeg
    · exact (hb zb).elim
    · exact .inl (ord.pos_mul haPos hbPos)
    · right
      have h := ord.pos_mul haPos hbNeg
      rwa [show a * -b = -(a * b) by ring1] at h
  · rcases ord.trichotomy b with zb | hbPos | hbNeg
    · exact (hb zb).elim
    · right
      have h := ord.pos_mul haNeg hbPos
      rwa [show -a * b = -(a * b) by ring1] at h
    · left
      have h := ord.pos_mul haNeg hbNeg
      rwa [show -a * -b = a * b by ring1] at h

/-- Base step of weighted Rolle when the cofactor `h` has the same sign at `u` and `v`. -/
private theorem rolle_same_sign {dim : Nat} (field : FinFieldExt Rational dim)
    (ord : ArchimedeanOrderedField (AlgElem field.toFinAlgebra))
    (q h : DensePolynomial (AlgElem field.toFinAlgebra))
    (factors : List (AlgElem field.toFinAlgebra × Nat))
    (u v : AlgElem field.toFinAlgebra) (m k : Nat)
    (uv : ord.Lt u v)
    (outside : ∀ ce ∈ factors, ord.Lt ce.1 u ∨ ord.Lt v ce.1)
    (hSame : ord.Pos (h.eval u * h.eval v))
    (hFact : ∀ x, q.eval x = (x - u) ^ (m + 1) * (x - v) ^ (k + 1) * (linearFactorProd factors).eval x * h.eval x) :
    ∃ (dim' : Nat) (field' : FinFieldExt Rational dim')
      (ord' : ArchimedeanOrderedField (AlgElem field'.toFinAlgebra))
      (incl : AlgHom field.toFinAlgebra field'.toFinAlgebra),
      (∀ x, ord.Pos x → ord'.Pos (incl.toFun x)) ∧
      ∃ ξ : AlgElem field'.toFinAlgebra,
        ord'.Lt (incl.toFun u) ξ ∧ ord'.Lt ξ (incl.toFun v) ∧
        evalPolyRing incl.ringMap (derivative q) ξ = 0 := by
  let L := AlgElem field.toFinAlgebra
  let R := linearFactorProd factors
  let linU : DensePolynomial L := ⟨[1, -u]⟩
  let linV : DensePolynomial L := ⟨[1, -v]⟩
  let Rh := R * h
  let g : DensePolynomial L :=
    DensePolynomial.scale ((m + 1 : Nat) : L) (linV * Rh) +
    DensePolynomial.scale ((k + 1 : Nat) : L) (linU * Rh) +
    linU * linV * derivative Rh
  have qDeriv : ∀ x : L, (derivative q).eval x = (x - u) ^ m * (x - v) ^ k * g.eval x := by
    let factoredPoly : DensePolynomial L :=
      Power.power linU (m + 1) * Power.power linV (k + 1) * Rh
    have diffZero : (q - factoredPoly).isZero = true := by
      apply charZero_isZero_of_eval_zero ord.charZero
      intro x
      rw [DensePolynomial.eval_sub, hFact x]
      dsimp only [factoredPoly, Rh, R]
      rw [DensePolynomial.eval_mul, DensePolynomial.eval_mul, DensePolynomial.eval_mul,
        Power.eval_power, Power.eval_power, eval_monicLinear, eval_monicLinear]
      generalize (x - u) ^ (m + 1) = xuP
      generalize (x - v) ^ (k + 1) = xvP
      ring1
    intro x
    rw [eval_derivative_eq_of_sub_isZero diffZero x]
    dsimp only [factoredPoly, g, linU, linV]
    simp only [eval_derivative_mul, eval_derivative_monicLinear_power_succ,
      Power.eval_power, DensePolynomial.eval_add, DensePolynomial.eval_scale,
      DensePolynomial.eval_mul, eval_monicLinear]
    rw [pow_succ (x - u) m, pow_succ (x - v) k]
    generalize (x - u) ^ m = xuM
    generalize (x - v) ^ k = xvK
    generalize R.eval x = rV
    generalize h.eval x = hV
    generalize (derivative Rh).eval x = drhV
    ring1
  have gAtU : g.eval u = ((m + 1 : Nat) : L) * (u - v) * (R.eval u * h.eval u) := by
    dsimp only [g, Rh, linU, linV]
    rw [DensePolynomial.eval_add, DensePolynomial.eval_add,
      DensePolynomial.eval_scale, DensePolynomial.eval_scale,
      DensePolynomial.eval_mul, DensePolynomial.eval_mul,
      DensePolynomial.eval_mul, DensePolynomial.eval_mul,
      DensePolynomial.eval_mul, DensePolynomial.eval_mul,
      eval_monicLinear, eval_monicLinear]
    ring1
  have gAtV : g.eval v = ((k + 1 : Nat) : L) * (v - u) * (R.eval v * h.eval v) := by
    dsimp only [g, Rh, linU, linV]
    rw [DensePolynomial.eval_add, DensePolynomial.eval_add,
      DensePolynomial.eval_scale, DensePolynomial.eval_scale,
      DensePolynomial.eval_mul, DensePolynomial.eval_mul,
      DensePolynomial.eval_mul, DensePolynomial.eval_mul,
      DensePolynomial.eval_mul, DensePolynomial.eval_mul,
      eval_monicLinear, eval_monicLinear]
    ring1
  have gOpp : ord.Pos (-(g.eval u * g.eval v)) := by
    rw [gAtU, gAtV]
    have hRearr :
        -(((m + 1 : Nat) : L) * (u - v) * (R.eval u * h.eval u) *
          (((k + 1 : Nat) : L) * (v - u) * (R.eval v * h.eval v))) =
        ((m + 1 : Nat) : L) * ((k + 1 : Nat) : L) * ((v - u) * (v - u)) *
          ((R.eval u * R.eval v) * (h.eval u * h.eval v)) := by ring1
    rw [hRearr]
    have hm := ord.pos_natCast_succ m
    have hk := ord.pos_natCast_succ k
    have hR := linearFactorProd_same_sign ord uv factors outside
    exact ord.pos_mul (ord.pos_mul (ord.pos_mul hm hk) (ord.pos_mul uv uv)) (ord.pos_mul hR hSame)
  have gNz : g.isZero = false := DensePolynomial.isZero_false_of_eval_ne fun z => by
    rw [z, zero_mul, neg_zero] at gOpp
    exact ord.not_pos_zero gOpp
  let ext := adjoinOrderedRoot field ord g gNz u v uv gOpp
  refine ⟨ext.dim, ext.field, ext.ord, ext.incl, fun x hx => ext.incl_pos hx,
    ext.root, ext.gt_lower, ext.lt_upper, ?_⟩
  have liftId := evalPolyRing_eval_congr ord.charZero ext.incl.ringMap
    (p := derivative q) (q := Power.power linU m * Power.power linV k * g) ext.root (fun x => by
      rw [DensePolynomial.eval_mul, DensePolynomial.eval_mul, Power.eval_power, Power.eval_power,
        eval_monicLinear, eval_monicLinear]
      exact qDeriv x)
  rw [liftId, evalPolyRing_mul ord.charZero, ext.is_root, mul_zero]

/-- Core weighted algebraic Rolle theorem by structural induction on cofactor degree `fuel`. -/
private theorem rolle_weighted :
    ∀ (fuel : Nat) {dim : Nat} (field : FinFieldExt Rational dim)
      (ord : ArchimedeanOrderedField (AlgElem field.toFinAlgebra)),
      ∀ (q h : DensePolynomial (AlgElem field.toFinAlgebra))
      (factors : List (AlgElem field.toFinAlgebra × Nat))
      (u v : AlgElem field.toFinAlgebra) (m k : Nat),
      ord.Lt u v →
      (∀ ce ∈ factors, ord.Lt ce.1 u ∨ ord.Lt v ce.1) →
      h.natDegree ≤ fuel →
      h.eval u ≠ 0 → h.eval v ≠ 0 →
      (∀ x, q.eval x = (x - u) ^ (m + 1) * (x - v) ^ (k + 1) * (linearFactorProd factors).eval x * h.eval x) →
      ∃ (dim' : Nat) (field' : FinFieldExt Rational dim')
        (ord' : ArchimedeanOrderedField (AlgElem field'.toFinAlgebra))
        (incl : AlgHom field.toFinAlgebra field'.toFinAlgebra),
        (∀ x, ord.Pos x → ord'.Pos (incl.toFun x)) ∧
        ∃ ξ : AlgElem field'.toFinAlgebra,
          ord'.Lt (incl.toFun u) ξ ∧ ord'.Lt ξ (incl.toFun v) ∧
          evalPolyRing incl.ringMap (derivative q) ξ = 0 := by
  intro fuel
  induction fuel with
  | zero =>
    intro dim field ord q h factors u v m k uv outside hDeg hu _ hFact
    have hNz : h.isZero = false := DensePolynomial.isZero_false_of_eval_ne hu
    have hConst : h.eval u = h.eval v := by
      have c := DensePolynomial.normalize_eq_constant_leadingCoeff_of_degree_zero hNz (Nat.eq_zero_of_le_zero hDeg)
      rw [← DensePolynomial.eval_normalize h u, ← DensePolynomial.eval_normalize h v, c,
        DensePolynomial.eval_constant, DensePolynomial.eval_constant]
    have hSame : ord.Pos (h.eval u * h.eval v) := by
      rw [← hConst]
      exact ord.pos_sq hu
    exact rolle_same_sign field ord q h factors u v m k uv outside hSame hFact
  | succ fuel' ih =>
    intro dim field ord q h factors u v m k uv outside hDeg hu hv hFact
    let L := AlgElem field.toFinAlgebra
    let R := linearFactorProd factors
    let linU : DensePolynomial L := ⟨[1, -u]⟩
    let linV : DensePolynomial L := ⟨[1, -v]⟩
    rcases prod_sign_cases ord hu hv with hSame | hOpp
    · exact rolle_same_sign field ord q h factors u v m k uv outside hSame hFact
    · have hNz : h.isZero = false := DensePolynomial.isZero_false_of_eval_ne hu
      let ext := adjoinOrderedRoot field ord h hNz u v uv hOpp
      let hMapped := Map.map ext.incl.ringMap.toFun h
      have hMappedNz : hMapped.isZero = false :=
        (Map.map_isZero ext.incl.ringMap.toFun ext.incl.ringMap.map_zero
          (fun _ _ eq => ext.incl.ringMap.injective_of_field (one_ne_zero_of_charZero ext.ord.charZero) eq) h).trans hNz
      have hMappedDeg : hMapped.natDegree = h.natDegree :=
        Map.map_natDegree ext.incl.ringMap.toFun ext.incl.ringMap.map_zero
          (fun _ _ eq => ext.incl.ringMap.injective_of_field (one_ne_zero_of_charZero ext.ord.charZero) eq) h
      obtain ⟨j, h1, hjDeg, h1ClearW, h1Fact⟩ := factor_at_point_degree hMapped ext.root hMappedNz
      have jPos : 0 < j := by
        cases j with
        | zero =>
          have hz := h1Fact ext.root
          rw [pow_zero, one_mul] at hz
          have hr : hMapped.eval ext.root = 0 := ext.is_root
          exact (h1ClearW (hz.symm.trans hr)).elim
        | succ _ => exact Nat.succ_pos _
      let j' := j - 1
      have hjEq : j = j' + 1 := (Nat.sub_add_cancel jPos).symm
      have h1Deg : h1.natDegree ≤ fuel' := by omega0
      have h1ClearV : h1.eval (ext.incl.toFun v) ≠ 0 := by
        intro zero
        have hAtV : hMapped.eval (ext.incl.toFun v) = 0 := by
          rw [h1Fact (ext.incl.toFun v), zero, mul_zero]
        have hAtV' : ext.incl.toFun (h.eval v) = 0 := by
          change evalPolyRing ext.incl.ringMap h (ext.incl.ringMap.toFun v) = 0 at hAtV
          rwa [evalPolyRing_at_scalar] at hAtV
        have hInj : Function.Injective ext.incl.ringMap.toFun :=
          fun _ _ eq => ext.incl.ringMap.injective_of_field (one_ne_zero_of_charZero ext.ord.charZero) eq
        exact hv (hInj (hAtV'.trans ext.incl.ringMap.map_zero.symm))
      let qMapped := Map.map ext.incl.ringMap.toFun q
      let factors' : List (AlgElem ext.field.toFinAlgebra × Nat) :=
        (ext.incl.toFun u, m + 1) :: factors.map fun ce => (ext.incl.toFun ce.1, ce.2)
      have outside' : ∀ ce ∈ factors', ext.ord.Lt ce.1 ext.root ∨ ext.ord.Lt (ext.incl.toFun v) ce.1 := by
        intro ce mem
        rcases Purelib.Data.List.Membership.mem_cons.mp mem with rfl | mTail
        · exact .inl ext.gt_lower
        · obtain ⟨orig, mOrig, rfl⟩ := Purelib.Data.List.Map.mem_map.mp mTail
          rcases outside orig mOrig with hL | hR
          · left
            have hEmb : ext.ord.Lt (ext.incl.toFun orig.1) (ext.incl.toFun u) := by
              have h := ext.incl_pos hL
              change ext.ord.Pos (ext.incl.ringMap.toFun (u - orig.1)) at h
              rwa [ext.incl.ringMap.map_sub] at h
            exact ext.ord.lt_trans hEmb ext.gt_lower
          · right
            have h := ext.incl_pos hR
            change ext.ord.Pos (ext.incl.ringMap.toFun (orig.1 - v)) at h
            rwa [ext.incl.ringMap.map_sub] at h
      have qMappedFact : ∀ x, qMapped.eval x =
          (x - ext.root) ^ (j' + 1) * (x - ext.incl.toFun v) ^ (k + 1) *
            (linearFactorProd factors').eval x * h1.eval x := by
        intro x
        change evalPolyRing ext.incl.ringMap q x = _
        have liftQ := evalPolyRing_eval_congr ord.charZero ext.incl.ringMap
          (p := q) (q := Power.power linU (m + 1) * Power.power linV (k + 1) * R * h) x (fun t => by
            rw [DensePolynomial.eval_mul, DensePolynomial.eval_mul, DensePolynomial.eval_mul,
              Power.eval_power, Power.eval_power, eval_monicLinear, eval_monicLinear]
            exact hFact t)
        rw [liftQ, evalPolyRing_mul ord.charZero, evalPolyRing_mul ord.charZero, evalPolyRing_mul ord.charZero]
        have evalPow (c : L) (e : Nat) :
            evalPolyRing ext.incl.ringMap (Power.power (⟨[1, -c]⟩ : DensePolynomial L) e) x =
              (x - ext.incl.toFun c) ^ e := by
          induction e with
          | zero => rw [Power.power, evalPolyRing_constant, ext.incl.ringMap.map_one, pow_zero]
          | succ e ihe =>
            rw [Power.power, evalPolyRing_mul ord.charZero, ihe, pow_succ]
            congr 1
            change (0 * x + ext.incl.ringMap.toFun 1) * x + ext.incl.ringMap.toFun (-c) =
              x - ext.incl.ringMap.toFun c
            rw [ext.incl.ringMap.map_one, ext.incl.ringMap.map_neg]
            ring1
        rw [evalPow u (m + 1), evalPow v (k + 1),
          evalPolyRing_linearFactorProd ord.charZero ext.incl.ringMap factors x]
        change (x - ext.incl.toFun u) ^ (m + 1) * (x - ext.incl.toFun v) ^ (k + 1) *
          (linearFactorProd (factors.map fun ce => (ext.incl.toFun ce.1, ce.2))).eval x * hMapped.eval x = _
        rw [h1Fact x, hjEq, eval_linearFactorProd_cons]
        generalize (x - ext.incl.toFun u) ^ (m + 1) = pu
        generalize (x - ext.incl.toFun v) ^ (k + 1) = pv
        generalize (x - ext.root) ^ (j' + 1) = pw
        generalize (linearFactorProd (factors.map fun ce => (ext.incl.toFun ce.1, ce.2))).eval x = pr
        generalize h1.eval x = ph
        ring1
      obtain ⟨dim', field', ord', incl2, incl2Pos, ξ, hLo, hHi, hDerivZero⟩ :=
        ih ext.field ext.ord qMapped h1 factors'
          ext.root (ext.incl.toFun v) j' k ext.lt_upper outside' h1Deg h1ClearW h1ClearV qMappedFact
      let comp : AlgHom field.toFinAlgebra field'.toFinAlgebra := AlgHom.comp incl2 ext.incl
      have compPos : ∀ x, ord.Pos x → ord'.Pos (comp.toFun x) := fun x hx => incl2Pos _ (ext.incl_pos hx)
      have hLo' : ord'.Lt (comp.toFun u) ξ := by
        have hEmb : ord'.Lt (comp.toFun u) (incl2.toFun ext.root) := by
          have h := incl2Pos _ ext.gt_lower
          change ord'.Pos (incl2.ringMap.toFun (ext.root - ext.incl.toFun u)) at h
          rwa [incl2.ringMap.map_sub] at h
        exact ord'.lt_trans hEmb hLo
      have hDerivComp : evalPolyRing comp.ringMap (derivative q) ξ = 0 := by
        have mapDeriv : ∀ t, (derivative qMapped).eval t = evalPolyRing ext.incl.ringMap (derivative q) t :=
          eval_derivative_map_eq ord.charZero ext.incl.ringMap q
        have liftEq : evalPolyRing incl2.ringMap (derivative qMapped) ξ =
            evalPolyRing comp.ringMap (derivative q) ξ := by
          have h1 := evalPolyRing_eval_congr ext.ord.charZero incl2.ringMap
            (p := derivative qMapped) (q := Map.map ext.incl.ringMap.toFun (derivative q)) ξ mapDeriv
          rw [h1]
          change evalPolyRing incl2.ringMap (mapDensePoly ext.incl.ringMap.toFun (derivative q)) ξ = _
          rw [evalPolyRing_mapDensePoly ext.incl.ringMap incl2.ringMap (derivative q)]
          rfl
        exact liftEq.symm.trans hDerivZero
      exact ⟨dim', field', ord', comp, compPos, ξ, hLo', hHi, hDerivComp⟩

/-- **Algebraic Rolle's theorem over any explicit finite ordered extension of `ℚ`:**
if a nonzero polynomial `q` over a finite ordered extension `L` vanishes at `u < v`, then some
finite ordered extension `L'` of `L` contains a critical point `ξ ∈ (u, v)` with `q'(ξ) = 0`. -/
theorem rolle_over_extension {dim : Nat} (field : FinFieldExt Rational dim)
    (ord : ArchimedeanOrderedField (AlgElem field.toFinAlgebra))
    (q : DensePolynomial (AlgElem field.toFinAlgebra)) (nz : q.isZero = false)
    {u v : AlgElem field.toFinAlgebra} (uv : ord.Lt u v) (zu : q.eval u = 0) (zv : q.eval v = 0) :
    ∃ (dim' : Nat) (field' : FinFieldExt Rational dim')
      (ord' : ArchimedeanOrderedField (AlgElem field'.toFinAlgebra))
      (incl : AlgHom field.toFinAlgebra field'.toFinAlgebra),
      (∀ x, ord.Pos x → ord'.Pos (incl.toFun x)) ∧
      ∃ ξ : AlgElem field'.toFinAlgebra,
        ord'.Lt (incl.toFun u) ξ ∧ ord'.Lt ξ (incl.toFun v) ∧
        evalPolyRing incl.ringMap (derivative q) ξ = 0 := by
  obtain ⟨m, r1, _, r1ClearU, r1Fact⟩ := factor_at_point_degree q u nz
  have mPos : 0 < m := by
    cases m with
    | zero =>
      have h := r1Fact u
      rw [pow_zero, one_mul] at h
      exact (r1ClearU (h.symm.trans zu)).elim
    | succ _ => exact Nat.succ_pos _
  have r1Nz : r1.isZero = false := DensePolynomial.isZero_false_of_eval_ne r1ClearU
  have r1ZeroV : r1.eval v = 0 := by
    have h := r1Fact v
    rw [zv] at h
    have vNeU : v - u ≠ 0 := ord.pos_ne_zero uv
    have powNz : (v - u) ^ m ≠ 0 := ExplicitField.pow_ne_zero_of_ne_zero vNeU m
    by_cases z : r1.eval v = 0
    · exact z
    · exact (ExplicitField.mul_ne_zero powNz z h.symm).elim
  obtain ⟨k, h, _, hClearV, hFact⟩ := factor_at_point_degree r1 v r1Nz
  have kPos : 0 < k := by
    cases k with
    | zero =>
      have eq := hFact v
      rw [pow_zero, one_mul] at eq
      exact (hClearV (eq.symm.trans r1ZeroV)).elim
    | succ _ => exact Nat.succ_pos _
  have hClearU : h.eval u ≠ 0 := by
    intro zero
    have eq := hFact u
    rw [zero, mul_zero] at eq
    exact r1ClearU eq
  let m' := m - 1
  let k' := k - 1
  have hm : m = m' + 1 := (Nat.sub_add_cancel mPos).symm
  have hk : k = k' + 1 := (Nat.sub_add_cancel kPos).symm
  exact rolle_weighted h.natDegree field ord q h [] u v m' k' uv
    (fun _ mem => nomatch mem) (Nat.le_refl _) hClearU hClearV (fun x => by
      rw [r1Fact x, hFact x, hm, hk]
      change _ = _ * _ * (DensePolynomial.constant 1).eval x * _
      rw [DensePolynomial.eval_constant]
      generalize (x - u) ^ (m' + 1) = xuP
      generalize (x - v) ^ (k' + 1) = xvP
      ring1)

/-- **Algebraic Mean Value Theorem for rational polynomials:**
for any `p ∈ ℚ[X]` and any `u < v` in a finite ordered extension `L`, there is a finite ordered
extension `L'` of `L` and `ξ ∈ (u, v)` with `p'(ξ) * (v - u) = p(v) - p(u)`. -/
theorem mvt_over_extension {dim : Nat} (field : FinFieldExt Rational dim)
    (ord : ArchimedeanOrderedField (AlgElem field.toFinAlgebra))
    (p : CoordinatePolynomial) {u v : AlgElem field.toFinAlgebra} (uv : ord.Lt u v) :
    ∃ (dim' : Nat) (field' : FinFieldExt Rational dim')
      (ord' : ArchimedeanOrderedField (AlgElem field'.toFinAlgebra))
      (incl : AlgHom field.toFinAlgebra field'.toFinAlgebra),
      (∀ x, ord.Pos x → ord'.Pos (incl.toFun x)) ∧
      ∃ ξ : AlgElem field'.toFinAlgebra,
        ord'.Lt (incl.toFun u) ξ ∧ ord'.Lt ξ (incl.toFun v) ∧
        evalPolyRing (AlgElem.scalarRingMap field'.toFinAlgebra) (derivative p) ξ *
          (incl.toFun v - incl.toFun u) =
          evalPolyRing (AlgElem.scalarRingMap field'.toFinAlgebra) p (incl.toFun v) -
            evalPolyRing (AlgElem.scalarRingMap field'.toFinAlgebra) p (incl.toFun u) := by
  let L := AlgElem field.toFinAlgebra
  let φ := AlgElem.scalarRingMap field.toFinAlgebra
  let pL : DensePolynomial L := Map.map φ.toFun p
  have evalPL (x : L) : pL.eval x = evalPolyRing φ p x := rfl
  have slopeNe : v - u ≠ 0 := ord.pos_ne_zero uv
  let secant : L := (pL.eval v - pL.eval u) * (v - u)⁻¹
  let q : DensePolynomial L :=
    pL - DensePolynomial.constant (pL.eval u) - DensePolynomial.scale secant ⟨[1, -u]⟩
  have qEval (x : L) : q.eval x = pL.eval x - pL.eval u - secant * (x - u) := by
    dsimp only [q]
    rw [DensePolynomial.eval_sub, DensePolynomial.eval_sub, DensePolynomial.eval_constant,
      DensePolynomial.eval_scale, eval_monicLinear]
  have zu : q.eval u = 0 := by rw [qEval]; ring1
  have zv : q.eval v = 0 := by
    rw [qEval]
    dsimp only [secant]
    rw [mul_assoc, mul_comm (v - u)⁻¹, ExplicitField.mul_inv_cancel (v - u) slopeNe, mul_one]
    ring1
  have qDeriv (x : L) : (derivative q).eval x = (derivative pL).eval x - secant := by
    dsimp only [q]
    rw [eval_derivative_sub, eval_derivative_sub, derivative_constant, DensePolynomial.eval_zero,
      eval_derivative_scale, eval_derivative_monicLinear]
    ring1
  have pLDeriv (x : L) : (derivative pL).eval x = evalPolyRing φ (derivative p) x :=
    eval_derivative_map_eq charZero_rational φ p x
  by_cases qZero : q.isZero = true
  · let mid : L := (u + v) * (AlgElem.scalar (2 : Rational))⁻¹
    have twoPos : ord.Pos (AlgElem.scalar (2 : Rational)) :=
      orderedField_map_rat_pos ord.toOrderedExplicitField φ (by decide)
    have twoNe : AlgElem.scalar (2 : Rational) ≠ 0 := ord.pos_ne_zero twoPos
    have invTwoPos : ord.Pos (AlgElem.scalar (2 : Rational))⁻¹ := ord.pos_inv twoPos
    have twoEq : AlgElem.scalar (2 : Rational) = (1 : L) + 1 := by
      have h : φ.toFun ((1 : Rational) + 1) = φ.toFun 1 + φ.toFun 1 := φ.map_add 1 1
      rw [φ.map_one] at h
      exact h
    have hMidLo : ord.Lt u mid := by
      change ord.Pos (mid - u)
      have eq : mid - u = (v - u) * (AlgElem.scalar (2 : Rational))⁻¹ := by
        dsimp only [mid]
        have h2 : u * (AlgElem.scalar (2 : Rational) * (AlgElem.scalar (2 : Rational))⁻¹) = u := by
          rw [ExplicitField.mul_inv_cancel _ twoNe, mul_one]
        calc
          (u + v) * (AlgElem.scalar (2 : Rational))⁻¹ - u =
              (u + v) * (AlgElem.scalar (2 : Rational))⁻¹ -
                u * (AlgElem.scalar (2 : Rational) * (AlgElem.scalar (2 : Rational))⁻¹) := by rw [h2]
          _ = (u + v - u * AlgElem.scalar (2 : Rational)) * (AlgElem.scalar (2 : Rational))⁻¹ := by ring1
          _ = (v - u) * (AlgElem.scalar (2 : Rational))⁻¹ := by rw [twoEq]; ring1
      rw [eq]
      exact ord.pos_mul uv invTwoPos
    have hMidHi : ord.Lt mid v := by
      change ord.Pos (v - mid)
      have eq : v - mid = (v - u) * (AlgElem.scalar (2 : Rational))⁻¹ := by
        dsimp only [mid]
        have h2 : v * (AlgElem.scalar (2 : Rational) * (AlgElem.scalar (2 : Rational))⁻¹) = v := by
          rw [ExplicitField.mul_inv_cancel _ twoNe, mul_one]
        calc
          v - (u + v) * (AlgElem.scalar (2 : Rational))⁻¹ =
              v * (AlgElem.scalar (2 : Rational) * (AlgElem.scalar (2 : Rational))⁻¹) -
                (u + v) * (AlgElem.scalar (2 : Rational))⁻¹ := by rw [h2]
          _ = (v * AlgElem.scalar (2 : Rational) - (u + v)) * (AlgElem.scalar (2 : Rational))⁻¹ := by ring1
          _ = (v - u) * (AlgElem.scalar (2 : Rational))⁻¹ := by rw [twoEq]; ring1
      rw [eq]
      exact ord.pos_mul uv invTwoPos
    refine ⟨dim, field, ord, AlgHom.id field.toFinAlgebra, fun _ hx => hx, mid, hMidLo, hMidHi, ?_⟩
    have dZero : (derivative q).eval mid = 0 := by
      rw [← derivative_normalize, DensePolynomial.normalize_eq_zero_of_isZero qZero, derivative_zero,
        DensePolynomial.eval_zero]
    rw [qDeriv, pLDeriv] at dZero
    have eqSec : evalPolyRing φ (derivative p) mid = secant := by
      calc
        evalPolyRing φ (derivative p) mid = (evalPolyRing φ (derivative p) mid - secant) + secant := by ring1
        _ = 0 + secant := by rw [dZero]
        _ = secant := zero_add _
    change evalPolyRing φ (derivative p) mid * (v - u) = evalPolyRing φ p v - evalPolyRing φ p u
    rw [eqSec]
    dsimp only [secant]
    rw [mul_assoc, mul_comm (v - u)⁻¹, ExplicitField.mul_inv_cancel (v - u) slopeNe, mul_one]
    rfl
  · have qNz : q.isZero = false := by
      cases hq : q.isZero with
      | false => rfl
      | true => exact (qZero hq).elim
    obtain ⟨dim', field', ord', incl, inclPos, ξ, hLo, hHi, hZero⟩ :=
      rolle_over_extension field ord q qNz uv zu zv
    refine ⟨dim', field', ord', incl, inclPos, ξ, hLo, hHi, ?_⟩
    let φ' := AlgElem.scalarRingMap field'.toFinAlgebra
    have evalMapped (r : CoordinatePolynomial) (x : AlgElem field'.toFinAlgebra) :
        evalPolyRing incl.ringMap (Map.map φ.toFun r) x = evalPolyRing φ' r x := by
      change evalPolyRing incl.ringMap (mapDensePoly φ.toFun r) x = _
      rw [evalPolyRing_mapDensePoly φ incl.ringMap r]
      change evalRingCoeffs (r.coeffs.map (incl.ringMap.comp φ).toFun) x = _
      rw [show r.coeffs.map (incl.ringMap.comp φ).toFun = r.coeffs.map φ'.toFun from
        Purelib.Data.List.Map.map_congr_left (fun c _ => incl.map_scalar c)]
      rfl
    have liftDeriv : evalPolyRing incl.ringMap (derivative q) ξ =
        evalPolyRing φ' (derivative p) ξ - incl.toFun secant := by
      have hSub : ∀ x, (derivative q).eval x =
          (Map.map φ.toFun (derivative p) - DensePolynomial.constant secant).eval x := fun x => by
        rw [DensePolynomial.eval_sub, DensePolynomial.eval_constant, qDeriv x, pLDeriv x]
        rfl
      have eqPoly := evalPolyRing_eval_congr ord.charZero incl.ringMap
        (p := derivative q) (q := Map.map φ.toFun (derivative p) - DensePolynomial.constant secant) ξ hSub
      rw [eqPoly, evalPolyRing_sub ord.charZero, evalPolyRing_constant, evalMapped (derivative p) ξ]
      rfl
    rw [liftDeriv] at hZero
    have eqSec : evalPolyRing φ' (derivative p) ξ = incl.toFun secant :=
      Purelib.Algebra.Group.eq_of_sub_eq_zero hZero
    have liftEval (t : L) : evalPolyRing φ' p (incl.toFun t) = incl.toFun (pL.eval t) :=
      (evalMapped p (incl.toFun t)).symm.trans (evalPolyRing_at_scalar incl.ringMap pL t)
    rw [eqSec, liftEval v, liftEval u]
    have hSecMul : secant * (v - u) = pL.eval v - pL.eval u := by
      dsimp only [secant]
      rw [mul_assoc, mul_comm (v - u)⁻¹, ExplicitField.mul_inv_cancel (v - u) slopeNe, mul_one]
    calc
      incl.toFun secant * (incl.toFun v - incl.toFun u) =
          incl.ringMap.toFun (secant * (v - u)) := by
        rw [incl.ringMap.map_mul, incl.ringMap.map_sub]; rfl
      _ = incl.ringMap.toFun (pL.eval v - pL.eval u) := congrArg incl.ringMap.toFun hSecMul
      _ = incl.toFun (pL.eval v) - incl.toFun (pL.eval u) := incl.ringMap.map_sub _ _

/-- Shared MVT witness lifted onto an interval `[a, b]` with `u < v`: produces an ordered extension
containing `ξ ∈ (a, b)` where `incl(p(v) - p(u)) = p'(ξ) * incl(v - u)`. -/
private theorem mvt_on_interval_witness {p : CoordinatePolynomial} {a b : Rational}
    {dim : Nat} (field : FinFieldExt Rational dim)
    (ord : ArchimedeanOrderedField (AlgElem field.toFinAlgebra))
    {u v : AlgElem field.toFinAlgebra}
    (hu : ord.Le (AlgElem.scalar a) u) (uv : ord.Lt u v) (hv : ord.Le v (AlgElem.scalar b)) :
    ∃ (dim' : Nat) (field' : FinFieldExt Rational dim')
      (ord' : ArchimedeanOrderedField (AlgElem field'.toFinAlgebra))
      (incl : AlgHom field.toFinAlgebra field'.toFinAlgebra)
      (emb : ArchimedeanOrderedField.OrderEmbedding ord ord'),
      ∃ ξ : AlgElem field'.toFinAlgebra,
        ord'.Lt (AlgElem.scalar a) ξ ∧ ord'.Lt ξ (AlgElem.scalar b) ∧
        ord'.Pos (incl.toFun v - incl.toFun u) ∧
        emb.ringMap.toFun (evalPolyRing (AlgElem.scalarRingMap field.toFinAlgebra) p v -
          evalPolyRing (AlgElem.scalarRingMap field.toFinAlgebra) p u) =
          evalPolyRing (AlgElem.scalarRingMap field'.toFinAlgebra) (derivative p) ξ *
            (incl.toFun v - incl.toFun u) := by
  obtain ⟨dim', field', ord', incl, inclPos, ξ, hLo, hHi, hMvt⟩ :=
    mvt_over_extension field ord p uv
  let φ := AlgElem.scalarRingMap field.toFinAlgebra
  let φ' := AlgElem.scalarRingMap field'.toFinAlgebra
  let emb : ArchimedeanOrderedField.OrderEmbedding ord ord' := ⟨incl.ringMap, fun h => inclPos _ h⟩
  have hAbove : ord'.Lt (AlgElem.scalar a) ξ :=
    ord'.lt_of_le_of_lt (by have h := emb.le hu; rwa [show incl.ringMap.toFun (AlgElem.scalar a) = AlgElem.scalar a
      from incl.map_scalar a] at h) hLo
  have hBelow : ord'.Lt ξ (AlgElem.scalar b) :=
    ord'.lt_of_lt_of_le hHi (by have h := emb.le hv; rwa [show incl.ringMap.toFun (AlgElem.scalar b) = AlgElem.scalar b
      from incl.map_scalar b] at h)
  have diffPos : ord'.Pos (incl.toFun v - incl.toFun u) := by
    have h := inclPos _ uv
    change ord'.Pos (incl.ringMap.toFun (v - u)) at h
    rwa [incl.ringMap.map_sub] at h
  have liftEval (t : AlgElem field.toFinAlgebra) :
      evalPolyRing φ' p (incl.toFun t) = incl.toFun (evalPolyRing φ p t) := by
    have hAt := evalPolyRing_at_scalar incl.ringMap (Map.map φ.toFun p) t
    have hMap : evalPolyRing incl.ringMap (Map.map φ.toFun p) (incl.toFun t) = evalPolyRing φ' p (incl.toFun t) := by
      change evalPolyRing incl.ringMap (mapDensePoly φ.toFun p) (incl.toFun t) = _
      rw [evalPolyRing_mapDensePoly φ incl.ringMap p]
      change evalRingCoeffs (p.coeffs.map (incl.ringMap.comp φ).toFun) (incl.toFun t) = _
      rw [show p.coeffs.map (incl.ringMap.comp φ).toFun = p.coeffs.map φ'.toFun from
        Purelib.Data.List.Map.map_congr_left (fun c _ => incl.map_scalar c)]
      rfl
    exact hMap.symm.trans hAt
  refine ⟨dim', field', ord', incl, emb, ξ, hAbove, hBelow, diffPos, ?_⟩
  rw [emb.ringMap.map_sub]
  change incl.toFun (evalPolyRing φ p v) - incl.toFun (evalPolyRing φ p u) = _
  rw [← liftEval v, ← liftEval u, ← hMvt]

/-- Strictly positive derivative on `(a, b)` across finite ordered extensions forces strict monotonicity
on `[a, b]` in every finite ordered extension. -/
theorem strictlyIncreasing_of_deriv_pos {p : CoordinatePolynomial} {a b : Rational}
    (derivPos : ∀ (dim : Nat) (field : FinFieldExt Rational dim)
      (ord : ArchimedeanOrderedField (AlgElem field.toFinAlgebra)),
      ∀ ξ, ord.Lt (AlgElem.scalar a) ξ → ord.Lt ξ (AlgElem.scalar b) →
        ord.Pos (evalPolyRing (AlgElem.scalarRingMap field.toFinAlgebra) (derivative p) ξ))
    {dim : Nat} (field : FinFieldExt Rational dim)
    (ord : ArchimedeanOrderedField (AlgElem field.toFinAlgebra))
    {u v : AlgElem field.toFinAlgebra}
    (hu : ord.Le (AlgElem.scalar a) u) (uv : ord.Lt u v) (hv : ord.Le v (AlgElem.scalar b)) :
    ord.Lt (evalPolyRing (AlgElem.scalarRingMap field.toFinAlgebra) p u)
      (evalPolyRing (AlgElem.scalarRingMap field.toFinAlgebra) p v) := by
  obtain ⟨dim', field', ord', _, emb, ξ, hAbove, hBelow, diffPos, hEq⟩ :=
    mvt_on_interval_witness field ord hu uv hv
  exact (emb.pos_iff _).mp (hEq.symm ▸ ord'.pos_mul (derivPos dim' field' ord' ξ hAbove hBelow) diffPos)

/-- Strictly negative derivative on `(a, b)` forces strict antitone decay on `[a, b]` in every finite
ordered extension. -/
theorem strictlyDecreasing_of_deriv_neg {p : CoordinatePolynomial} {a b : Rational}
    (derivNeg : ∀ (dim : Nat) (field : FinFieldExt Rational dim)
      (ord : ArchimedeanOrderedField (AlgElem field.toFinAlgebra)),
      ∀ ξ, ord.Lt (AlgElem.scalar a) ξ → ord.Lt ξ (AlgElem.scalar b) →
        ord.Pos (-(evalPolyRing (AlgElem.scalarRingMap field.toFinAlgebra) (derivative p) ξ)))
    {dim : Nat} (field : FinFieldExt Rational dim)
    (ord : ArchimedeanOrderedField (AlgElem field.toFinAlgebra))
    {u v : AlgElem field.toFinAlgebra}
    (hu : ord.Le (AlgElem.scalar a) u) (uv : ord.Lt u v) (hv : ord.Le v (AlgElem.scalar b)) :
    ord.Lt (evalPolyRing (AlgElem.scalarRingMap field.toFinAlgebra) p v)
      (evalPolyRing (AlgElem.scalarRingMap field.toFinAlgebra) p u) := by
  have inc := strictlyIncreasing_of_deriv_pos (p := -p) (a := a) (b := b) (fun d f o ξ ha hb => by
    have h := derivNeg d f o ξ ha hb
    have eq : evalPolyRing (AlgElem.scalarRingMap f.toFinAlgebra) (derivative (-p)) ξ =
        -(evalPolyRing (AlgElem.scalarRingMap f.toFinAlgebra) (derivative p) ξ) := by
      rw [derivative_neg, evalPolyRing_neg charZero_rational]
    rwa [eq]) field ord hu uv hv
  rw [evalPolyRing_neg charZero_rational, evalPolyRing_neg charZero_rational] at inc
  change ord.Pos (-(evalPolyRing (AlgElem.scalarRingMap field.toFinAlgebra) p v) -
    -(evalPolyRing (AlgElem.scalarRingMap field.toFinAlgebra) p u)) at inc
  rwa [show -(evalPolyRing (AlgElem.scalarRingMap field.toFinAlgebra) p v) -
      -(evalPolyRing (AlgElem.scalarRingMap field.toFinAlgebra) p u) =
      evalPolyRing (AlgElem.scalarRingMap field.toFinAlgebra) p u -
      evalPolyRing (AlgElem.scalarRingMap field.toFinAlgebra) p v by ring1] at inc

/-- Nonnegative derivative on `(a, b)` forces monotonicity (`p(u) ≤ p(v)`) on `[a, b]` in every finite
ordered extension. -/
theorem monotone_of_deriv_nonneg {p : CoordinatePolynomial} {a b : Rational}
    (derivNonneg : ∀ (dim : Nat) (field : FinFieldExt Rational dim)
      (ord : ArchimedeanOrderedField (AlgElem field.toFinAlgebra)),
      ∀ ξ, ord.Lt (AlgElem.scalar a) ξ → ord.Lt ξ (AlgElem.scalar b) →
        ord.Nonneg (evalPolyRing (AlgElem.scalarRingMap field.toFinAlgebra) (derivative p) ξ))
    {dim : Nat} (field : FinFieldExt Rational dim)
    (ord : ArchimedeanOrderedField (AlgElem field.toFinAlgebra))
    {u v : AlgElem field.toFinAlgebra}
    (hu : ord.Le (AlgElem.scalar a) u) (uv : ord.Le u v) (hv : ord.Le v (AlgElem.scalar b)) :
    ord.Le (evalPolyRing (AlgElem.scalarRingMap field.toFinAlgebra) p u)
      (evalPolyRing (AlgElem.scalarRingMap field.toFinAlgebra) p v) := by
  rcases uv with hZ | uvLt
  · rw [(Purelib.Algebra.Group.eq_of_sub_eq_zero hZ).symm]
    exact ord.le_refl _
  · obtain ⟨dim', field', ord', _, emb, ξ, hAbove, hBelow, diffPos, hEq⟩ :=
      mvt_on_interval_witness field ord hu uvLt hv
    exact (emb.nonneg_iff _).mp
      (hEq.symm ▸ ord'.nonneg_mul (derivNonneg dim' field' ord' ξ hAbove hBelow) (ord'.nonneg_of_pos diffPos))

/-- Nonpositive derivative on `(a, b)` forces antitone decay (`p(v) ≤ p(u)`) on `[a, b]` in every finite
ordered extension. -/
theorem antitone_of_deriv_nonpos {p : CoordinatePolynomial} {a b : Rational}
    (derivNonpos : ∀ (dim : Nat) (field : FinFieldExt Rational dim)
      (ord : ArchimedeanOrderedField (AlgElem field.toFinAlgebra)),
      ∀ ξ, ord.Lt (AlgElem.scalar a) ξ → ord.Lt ξ (AlgElem.scalar b) →
        ord.Nonneg (-(evalPolyRing (AlgElem.scalarRingMap field.toFinAlgebra) (derivative p) ξ)))
    {dim : Nat} (field : FinFieldExt Rational dim)
    (ord : ArchimedeanOrderedField (AlgElem field.toFinAlgebra))
    {u v : AlgElem field.toFinAlgebra}
    (hu : ord.Le (AlgElem.scalar a) u) (uv : ord.Le u v) (hv : ord.Le v (AlgElem.scalar b)) :
    ord.Le (evalPolyRing (AlgElem.scalarRingMap field.toFinAlgebra) p v)
      (evalPolyRing (AlgElem.scalarRingMap field.toFinAlgebra) p u) := by
  have mono := monotone_of_deriv_nonneg (p := -p) (a := a) (b := b) (fun d f o ξ ha hb => by
    have h := derivNonpos d f o ξ ha hb
    have eq : evalPolyRing (AlgElem.scalarRingMap f.toFinAlgebra) (derivative (-p)) ξ =
        -(evalPolyRing (AlgElem.scalarRingMap f.toFinAlgebra) (derivative p) ξ) := by
      rw [derivative_neg, evalPolyRing_neg charZero_rational]
    rwa [eq]) field ord hu uv hv
  rw [evalPolyRing_neg charZero_rational, evalPolyRing_neg charZero_rational] at mono
  change ord.Nonneg (-(evalPolyRing (AlgElem.scalarRingMap field.toFinAlgebra) p v) -
    -(evalPolyRing (AlgElem.scalarRingMap field.toFinAlgebra) p u)) at mono
  rwa [show -(evalPolyRing (AlgElem.scalarRingMap field.toFinAlgebra) p v) -
      -(evalPolyRing (AlgElem.scalarRingMap field.toFinAlgebra) p u) =
      evalPolyRing (AlgElem.scalarRingMap field.toFinAlgebra) p u -
      evalPolyRing (AlgElem.scalarRingMap field.toFinAlgebra) p v by ring1] at mono

private abbrev baseRatField : FinFieldExt Rational 1 :=
  baseFieldExt Rational Purelib.Data.Rat.Fraction.Field.zero_ne_one.symm

private def baseRatEmb : ArchimedeanOrderedField.OrderEmbedding
    ArchimedeanOrderedField.rationalArchimedeanOrderedField baseRationalArchimedeanField :=
  ⟨AlgElem.scalarRingMap baseRatField.toFinAlgebra, fun h => baseRationalArchimedeanField_scalar_pos h⟩

private theorem base_lt_iff (x y : Rational) :
    baseRationalArchimedeanField.Lt
      (AlgElem.scalar (A := baseRatField.toFinAlgebra) x)
      (AlgElem.scalar (A := baseRatField.toFinAlgebra) y) ↔
      x < y :=
  (baseRatEmb.lt_iff x y).trans (ArchimedeanOrderedField.rationalArchimedeanOrderedField_lt_iff x y)

private theorem base_le_iff (x y : Rational) :
    baseRationalArchimedeanField.Le
      (AlgElem.scalar (A := baseRatField.toFinAlgebra) x)
      (AlgElem.scalar (A := baseRatField.toFinAlgebra) y) ↔
      x ≤ y :=
  (baseRatEmb.le_iff x y).trans (ArchimedeanOrderedField.rationalArchimedeanOrderedField_le_iff x y)

/-- Rational-point specialization of `strictlyIncreasing_of_deriv_pos`. -/
theorem rational_lt_of_deriv_pos {p : CoordinatePolynomial} {a b : Rational}
    (derivPos : ∀ (dim : Nat) (field : FinFieldExt Rational dim)
      (ord : ArchimedeanOrderedField (AlgElem field.toFinAlgebra)),
      ∀ ξ, ord.Lt (AlgElem.scalar a) ξ → ord.Lt ξ (AlgElem.scalar b) →
        ord.Pos (evalPolyRing (AlgElem.scalarRingMap field.toFinAlgebra) (derivative p) ξ))
    {u v : Rational} (hu : a ≤ u) (uv : u < v) (hv : v ≤ b) :
    p.eval u < p.eval v := by
  let φ := AlgElem.scalarRingMap baseRatField.toFinAlgebra
  have h := strictlyIncreasing_of_deriv_pos derivPos baseRatField baseRationalArchimedeanField
    (u := φ.toFun u) (v := φ.toFun v)
    ((base_le_iff _ _).mpr hu) ((base_lt_iff _ _).mpr uv) ((base_le_iff _ _).mpr hv)
  rw [evalPolyRing_at_scalar φ p u, evalPolyRing_at_scalar φ p v] at h
  exact (base_lt_iff _ _).mp h

/-- Rational-point specialization of `monotone_of_deriv_nonneg`. -/
theorem rational_le_of_deriv_nonneg {p : CoordinatePolynomial} {a b : Rational}
    (derivNonneg : ∀ (dim : Nat) (field : FinFieldExt Rational dim)
      (ord : ArchimedeanOrderedField (AlgElem field.toFinAlgebra)),
      ∀ ξ, ord.Lt (AlgElem.scalar a) ξ → ord.Lt ξ (AlgElem.scalar b) →
        ord.Nonneg (evalPolyRing (AlgElem.scalarRingMap field.toFinAlgebra) (derivative p) ξ))
    {u v : Rational} (hu : a ≤ u) (uv : u ≤ v) (hv : v ≤ b) :
    p.eval u ≤ p.eval v := by
  let φ := AlgElem.scalarRingMap baseRatField.toFinAlgebra
  have h := monotone_of_deriv_nonneg derivNonneg baseRatField baseRationalArchimedeanField
    (u := φ.toFun u) (v := φ.toFun v)
    ((base_le_iff _ _).mpr hu) ((base_le_iff _ _).mpr uv) ((base_le_iff _ _).mpr hv)
  rw [evalPolyRing_at_scalar φ p u, evalPolyRing_at_scalar φ p v] at h
  exact (base_le_iff _ _).mp h

/-- Rational-point specialization of `antitone_of_deriv_nonpos`. -/
theorem rational_ge_of_deriv_nonpos {p : CoordinatePolynomial} {a b : Rational}
    (derivNonpos : ∀ (dim : Nat) (field : FinFieldExt Rational dim)
      (ord : ArchimedeanOrderedField (AlgElem field.toFinAlgebra)),
      ∀ ξ, ord.Lt (AlgElem.scalar a) ξ → ord.Lt ξ (AlgElem.scalar b) →
        ord.Nonneg (-(evalPolyRing (AlgElem.scalarRingMap field.toFinAlgebra) (derivative p) ξ)))
    {u v : Rational} (hu : a ≤ u) (uv : u ≤ v) (hv : v ≤ b) :
    p.eval v ≤ p.eval u := by
  let φ := AlgElem.scalarRingMap baseRatField.toFinAlgebra
  have h := antitone_of_deriv_nonpos derivNonpos baseRatField baseRationalArchimedeanField
    (u := φ.toFun u) (v := φ.toFun v)
    ((base_le_iff _ _).mpr hu) ((base_le_iff _ _).mpr uv) ((base_le_iff _ _).mpr hv)
  rw [evalPolyRing_at_scalar φ p u, evalPolyRing_at_scalar φ p v] at h
  exact (base_le_iff _ _).mp h

end Purelib.Polynomial.Piecewise

end
