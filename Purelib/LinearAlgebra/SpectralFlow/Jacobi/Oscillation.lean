module

public import Purelib.LinearAlgebra.SpectralFlow.Jacobi.Energy
public import Purelib.Algebra.Galois.OrderedExtension
import Purelib.LinearAlgebra.SpectralFlow.Algebraic.PrincipalVariation
import Purelib.LinearAlgebra.SpectralFlow.Crossings.Clearance
import Purelib.RootIsolation.Sturm.SignTable.Gaps
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Membership
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-! Discrete Sturm oscillation theorem for irreducible Jacobi matrices: exact algebraic
eigenvector construction in finite ordered field extensions, ordered sign-change variation,
and the triple identity (eigenvector sign-change count = eigenvalue index = spatial Maslov index). -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Jacobi

open Purelib.Data
open Rat
open Rat.Fraction (Rational)
open Rat.Fraction.Order.Arithmetic
open Rat.Fraction.Order.Field
open Rat.Fraction.Cast.Order
open Rat.Sign.Basic (sign sign_of_pos sign_of_neg sign_zero)
open Rat.Sign.Jump (signJump)
open Rat.Sign.Variation (variation2)
open Purelib.Algebra.Field (ExplicitField)
open Purelib.Algebra.Field.ExplicitField (mul_inv_cancel eq_zero_of_mul_eq_zero_left)
open Purelib.Algebra.Galois
open Purelib.Data.List.OfFn.Basic (ofFn_succ ofFn_congr mem_ofFn length_ofFn getElem_ofFn)
open Purelib.LinearAlgebra.Matrix.Hermitian (Diagonalization SignCounts
  leadingPrincipal leadingPrincipal_hermitian leadingPrincipal_nested)
open Purelib.LinearAlgebra.Matrix.Determinant.Laplace (scalarDeterminant)
open Purelib.LinearAlgebra.SpectralFlow.Maslov
open Purelib.LinearAlgebra.SpectralFlow.Branches
open Purelib.LinearAlgebra.SpectralFlow.Algebraic (leadingMinor
  leadingMinor_variation_eq_twice_negative followingMinors)
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.RootIsolation.Sturm
open Purelib.RootIsolation.Sturm.Cut

/-! ## 1. Computable sign and doubled sign-change variation in any ordered field -/

/-- Exact sign (`+1`, `0`, `-1`) of an element in an `ArchimedeanOrderedField`. -/
@[expose] def ordSign {L : Type*} [ExplicitField L] (ord : ArchimedeanOrderedField L) (x : L) : Int :=
  match ord.decPos x with
  | isTrue _ => 1
  | isFalse _ =>
    match ord.decPos (-x) with
    | isTrue _ => -1
    | isFalse _ => 0

/-- `ordSign ord x = 1` whenever `x` is strictly positive in `ord`. -/
theorem ordSign_of_pos {L : Type*} [ExplicitField L] (ord : ArchimedeanOrderedField L) {x : L}
    (hx : ord.Pos x) : ordSign ord x = 1 := by
  unfold ordSign
  match h : ord.decPos x with
  | isTrue _ => rfl
  | isFalse hn => exact (hn hx).elim

/-- `ordSign ord x = -1` whenever `-x` is strictly positive in `ord`. -/
theorem ordSign_of_neg {L : Type*} [ExplicitField L] (ord : ArchimedeanOrderedField L) {x : L}
    (hx : ord.Pos (-x)) : ordSign ord x = -1 := by
  unfold ordSign
  match h1 : ord.decPos x with
  | isTrue hp =>
    have h0 := ord.pos_add hp hx
    rw [show x + -x = 0 by ring1] at h0
    exact (ord.not_pos_zero h0).elim
  | isFalse _ =>
    match h2 : ord.decPos (-x) with
    | isTrue _ => rfl
    | isFalse hn => exact (hn hx).elim

/-- `ordSign ord 0 = 0`. -/
theorem ordSign_zero {L : Type*} [ExplicitField L] (ord : ArchimedeanOrderedField L) :
    ordSign ord 0 = 0 := by
  unfold ordSign
  match h1 : ord.decPos 0 with
  | isTrue hp => exact (ord.not_pos_zero hp).elim
  | isFalse _ =>
    match h2 : ord.decPos (-(0 : L)) with
    | isTrue hn =>
      rw [show -(0 : L) = 0 by ring1] at hn
      exact (ord.not_pos_zero hn).elim
    | isFalse _ => rfl

/-- Negation negates `ordSign`. -/
theorem ordSign_neg {L : Type*} [ExplicitField L] (ord : ArchimedeanOrderedField L) (x : L) :
    ordSign ord (-x) = -ordSign ord x := by
  rcases ord.trichotomy x with rfl | hp | hn
  · rw [show -(0 : L) = 0 by ring1, ordSign_zero]; decide
  · rw [ordSign_of_pos ord hp, ordSign_of_neg ord (by rwa [show -(-x) = x by ring1])]
  · rw [ordSign_of_neg ord hn, ordSign_of_pos ord hn]; decide

/-- `ordSign ord x = 0` iff `x = 0`. -/
theorem ordSign_eq_zero_iff {L : Type*} [ExplicitField L] (ord : ArchimedeanOrderedField L) (x : L) :
    ordSign ord x = 0 ↔ x = 0 := by
  rcases ord.trichotomy x with rfl | hp | hn
  · exact ⟨fun _ => rfl, fun _ => ordSign_zero ord⟩
  · rw [ordSign_of_pos ord hp]
    exact ⟨(fun h => by cases h), fun h => (ord.pos_ne_zero hp h).elim⟩
  · rw [ordSign_of_neg ord hn]
    exact ⟨(fun h => by cases h), fun h => (ord.pos_ne_zero hn (by rw [h]; ring1)).elim⟩

/-- Scaling by a strictly positive factor preserves `ordSign`. -/
theorem ordSign_mul_pos {L : Type*} [ExplicitField L] (ord : ArchimedeanOrderedField L) {s x : L}
    (hs : ord.Pos s) : ordSign ord (s * x) = ordSign ord x := by
  rcases ord.trichotomy x with rfl | hp | hn
  · rw [mul_zero, ordSign_zero]
  · rw [ordSign_of_pos ord (ord.pos_mul hs hp), ordSign_of_pos ord hp]
  · have hNeg : ord.Pos (-(s * x)) := by
      have h := ord.pos_mul hs hn
      rwa [show s * -x = -(s * x) by ring1] at h
    rw [ordSign_of_neg ord hNeg, ordSign_of_neg ord hn]

/-- Doubled sign jump between two consecutive entries in an ordered field (`0`, `1`, or `2`). -/
@[expose] def ordSignJump {L : Type*} [ExplicitField L] (ord : ArchimedeanOrderedField L) (x y : L) : Nat :=
  (ordSign ord x - ordSign ord y).natAbs

/-- Doubled sign-change variation of a finite list in an ordered field:
each sign flip between nonzero entries contributes `2`; an interior zero flanked by opposite signs
contributes `1 + 1 = 2` (one full nodal sign change). -/
@[expose] def orderedVariation2 {L : Type*} [ExplicitField L] (ord : ArchimedeanOrderedField L) : List L → Nat
  | [] => 0
  | [_] => 0
  | x :: y :: rest => ordSignJump ord x y + orderedVariation2 ord (y :: rest)

private theorem orderedVariation2_congr_sign {L : Type*} [ExplicitField L] (ord : ArchimedeanOrderedField L) :
    ∀ {xs ys : List L}, List.Forall₂ (fun a b => ordSign ord a = ordSign ord b) xs ys →
      orderedVariation2 ord xs = orderedVariation2 ord ys
  | [], [], .nil => rfl
  | [_], [_], .cons _ .nil => rfl
  | x :: x' :: xs, y :: y' :: ys, .cons h1 (.cons h2 hRest) => by
    change ordSignJump ord x x' + orderedVariation2 ord (x' :: xs) =
      ordSignJump ord y y' + orderedVariation2 ord (y' :: ys)
    unfold ordSignJump
    rw [h1, h2, orderedVariation2_congr_sign ord (.cons h2 hRest)]

/-- If `xs` and `ys` agree in sign wherever `xs` is nonzero, `xs` has nonzero endpoints, and every
interior zero of `xs` is flanked by opposite nonzero signs, then `orderedVariation2 ord xs = variation2 ys`. -/
private theorem orderedVariation2_eq_variation2_of_interior_zeros {L : Type*} [ExplicitField L]
    (ord : ArchimedeanOrderedField L) :
    ∀ (xs : List L) (ys : List Rational) (hLen : xs.length = ys.length),
      (∀ (i : Nat) (hi : i < xs.length), xs[i]'hi ≠ 0 →
        ordSign ord (xs[i]'hi) = sign (ys[i]'(by omega0))) →
      (∀ (i : Nat) (hi : i < xs.length), xs[i]'hi = 0 →
        ∃ (hPrev : 0 < i) (hNext : i + 1 < xs.length),
          xs[i - 1]'(by omega0) ≠ 0 ∧ xs[i + 1]'hNext ≠ 0 ∧
          ordSign ord (xs[i - 1]'(by omega0)) = -ordSign ord (xs[i + 1]'hNext)) →
      orderedVariation2 ord xs = variation2 ys := by
  intro xs
  suffices aux : ∀ (fuel : Nat) (xs : List L), xs.length ≤ fuel →
      ∀ (ys : List Rational) (hLen : xs.length = ys.length),
        (∀ (i : Nat) (hi : i < xs.length), xs[i]'hi ≠ 0 →
          ordSign ord (xs[i]'hi) = sign (ys[i]'(by omega0))) →
        (∀ (i : Nat) (hi : i < xs.length), xs[i]'hi = 0 →
          ∃ (hPrev : 0 < i) (hNext : i + 1 < xs.length),
            xs[i - 1]'(by omega0) ≠ 0 ∧ xs[i + 1]'hNext ≠ 0 ∧
            ordSign ord (xs[i - 1]'(by omega0)) = -ordSign ord (xs[i + 1]'hNext)) →
        orderedVariation2 ord xs = variation2 ys from
    aux xs.length xs (Nat.le_refl _)
  intro fuel
  induction fuel with
  | zero =>
    intro xs hFuel ys hEqLen _ _
    match xs, ys with
    | [], [] => rfl
    | _ :: _, _ => rw [List.length_cons] at hFuel; omega0
    | [], _ :: _ => rw [List.length_nil, List.length_cons] at hEqLen; omega0
  | succ fuel ih =>
    intro xs hFuel ys hEqLen hMatch hZero
    match xs, ys with
    | [], [] => rfl
    | [_], [_] => rfl
    | x :: x' :: xs', y :: y' :: ys' =>
      have h0Lt : 0 < (x :: x' :: xs').length := by rw [List.length_cons]; exact Nat.zero_lt_succ _
      have h1Lt : 1 < (x :: x' :: xs').length := by
        rw [List.length_cons, List.length_cons]; exact Nat.succ_lt_succ (Nat.zero_lt_succ _)
      have hLen1 : (x' :: xs').length ≤ fuel := by
        rw [List.length_cons] at hFuel; exact Nat.le_of_succ_le_succ hFuel
      have hEqLen1 : (x' :: xs').length = (y' :: ys').length := by
        rw [List.length_cons, List.length_cons] at hEqLen; exact Nat.succ.inj hEqLen
      have hxNz : x ≠ 0 := fun hx0 => Nat.not_lt_zero 0 (hZero 0 h0Lt hx0).1
      have hSx : ordSign ord x = sign y := hMatch 0 h0Lt hxNz
      have hNonzeroStep : x' ≠ 0 →
          orderedVariation2 ord (x :: x' :: xs') = variation2 (y :: y' :: ys') := fun hx'Nz => by
        have hSx' : ordSign ord x' = sign y' := hMatch 1 h1Lt hx'Nz
        have hTail := ih (x' :: xs') hLen1 (y' :: ys') hEqLen1
          (fun i hi hNz => hMatch (i + 1) (by rw [List.length_cons]; exact Nat.succ_lt_succ hi) hNz)
          (fun i hi hZ => by
            cases i with
            | zero => exact (hx'Nz hZ).elim
            | succ j =>
              obtain ⟨_, hNext, hP, hN, hOpp⟩ :=
                hZero (j + 2) (by rw [List.length_cons]; exact Nat.succ_lt_succ hi) hZ
              exact ⟨Nat.succ_pos j, by rw [List.length_cons] at hNext; exact Nat.lt_of_succ_lt_succ hNext,
                hP, hN, hOpp⟩)
        change ordSignJump ord x x' + orderedVariation2 ord (x' :: xs') =
          signJump y y' + variation2 (y' :: ys')
        rw [hTail]; unfold ordSignJump signJump; rw [hSx, hSx']
      rcases ord.trichotomy x' with hx'0 | hp | hn
      · obtain ⟨_, hNext, _, hx''Nz, hOpp⟩ := hZero 1 h1Lt hx'0
        match xs', ys' with
        | [], _ => rw [List.length_cons, List.length_cons, List.length_nil] at hNext; omega0
        | _ :: _, [] => rw [List.length_cons, List.length_cons, List.length_cons, List.length_nil] at hEqLen1; omega0
        | x'' :: xs'', y'' :: ys'' =>
          have h2Lt : 2 < (x :: x' :: x'' :: xs'').length := by
            rw [List.length_cons, List.length_cons, List.length_cons]
            exact Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ _))
          have hLen2 : (x'' :: xs'').length ≤ fuel := by
            rw [List.length_cons] at hLen1; exact Nat.le_of_succ_le hLen1
          have hEqLen2 : (x'' :: xs'').length = (y'' :: ys'').length := by
            rw [List.length_cons, List.length_cons] at hEqLen1; exact Nat.succ.inj hEqLen1
          have hSx'' : ordSign ord x'' = sign y'' := hMatch 2 h2Lt hx''Nz
          have hTail := ih (x'' :: xs'') hLen2 (y'' :: ys'') hEqLen2
            (fun i hi hNz =>
              hMatch (i + 2)
                (by rw [List.length_cons, List.length_cons]; exact Nat.succ_lt_succ (Nat.succ_lt_succ hi)) hNz)
            (fun i hi hZ => by
              cases i with
              | zero => exact (hx''Nz hZ).elim
              | succ j =>
                obtain ⟨_, hNxt, hP, hN, hOp⟩ :=
                  hZero (j + 3)
                    (by rw [List.length_cons, List.length_cons]; exact Nat.succ_lt_succ (Nat.succ_lt_succ hi)) hZ
                exact ⟨Nat.succ_pos j, by
                  rw [List.length_cons, List.length_cons] at hNxt
                  exact Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hNxt), hP, hN, hOp⟩)
          change ordSignJump ord x x' + (ordSignJump ord x' x'' + orderedVariation2 ord (x'' :: xs'')) =
            signJump y y' + (signJump y' y'' + variation2 (y'' :: ys''))
          rw [hTail]
          have hPair : ordSignJump ord x x' + ordSignJump ord x' x'' = signJump y y' + signJump y' y'' := by
            unfold ordSignJump signJump
            rw [hx'0, ordSign_zero, ← hSx, ← hSx'']
            have hSpm : ordSign ord x = 1 ∨ ordSign ord x = -1 := by
              rcases ord.trichotomy x with z | hp' | hn'
              · exact (hxNz z).elim
              · exact .inl (ordSign_of_pos ord hp')
              · exact .inr (ordSign_of_neg ord hn')
            have hOpp' : ordSign ord x'' = -ordSign ord x := by
              change ordSign ord x = -ordSign ord x'' at hOpp; omega0
            rw [hOpp']
            have hSy' : sign y' = 1 ∨ sign y' = 0 ∨ sign y' = -1 := by
              rcases lt_trichotomy y' 0 with hn' | rfl | hp'
              · exact .inr (.inr (sign_of_neg hn'))
              · exact .inr (.inl sign_zero)
              · exact .inl (sign_of_pos hp')
            rcases hSpm with h1 | h1 <;> rcases hSy' with h2 | h2 | h2 <;> rw [h1, h2] <;> decide +kernel
          omega0
      · exact hNonzeroStep (ord.pos_ne_zero hp)
      · exact hNonzeroStep fun z => ord.not_pos_zero (by rwa [z, show -(0 : L) = 0 by ring1] at hn)

/-! ## 2. Explicit algebraic Jacobi eigenvector in any commutative ring extension of `ℚ` -/

/-- Cumulative product `∏_{i < k} (-c_i)` normalizing the continuant eigenvector recurrence (`k < n`). -/
@[expose] def edgeProd {n : Nat} (c : Fin (n - 1) → Rational) : (k : Nat) → k < n → Rational
  | 0, _ => 1
  | k + 1, hk => edgeProd c k (by omega0) * -(c ⟨k, by omega0⟩)

private theorem edgeProd_ne_zero {n : Nat} (c : Fin (n - 1) → Rational) (hc : ∀ i, c i ≠ 0) :
    ∀ (k : Nat) (hk : k < n), edgeProd c k hk ≠ 0
  | 0, _ => by change (1 : Rational) ≠ 0; decide
  | k + 1, hk =>
    Rat.Fraction.mul_ne_zero (edgeProd_ne_zero c hc k (by omega0))
      (fun z => hc ⟨k, by omega0⟩ (Purelib.Algebra.Group.eq_zero_of_neg_eq_zero z))

/-- When all off-diagonal couplings are strictly negative (`c_i < 0`), every `edgeProd` is strictly positive. -/
theorem edgeProd_pos_of_neg {n : Nat} (c : Fin (n - 1) → Rational) (hc : ∀ i, c i < 0) :
    ∀ (k : Nat) (hk : k < n), 0 < edgeProd c k hk
  | 0, _ => by change (0 : Rational) < 1; decide
  | k + 1, hk => by
    have hNegPos : 0 < -(c ⟨k, by omega0⟩) := by
      have h := neg_lt_neg_direct (hc ⟨k, by omega0⟩)
      rwa [show -(0 : Rational) = 0 by decide] at h
    exact mul_pos_direct (edgeProd_pos_of_neg c hc k (by omega0)) hNegPos

/-- Explicit algebraic eigenvector of `jacobiMatrix b c` at eigenvalue `lam` in any commutative
ring extension `L` of `ℚ`, normalized so `u_0 = 1`:
`u_j = P_j(lam) * φ((∏_{i < j} (-c_i))⁻¹)`. -/
def jacobiEigenvector {n : Nat} (b : Fin n → Rational) (c : Fin (n - 1) → Rational)
    {L : Type*} [CommRing L] (φ : RingMap Rational L) (lam : L) (j : Fin n) : L :=
  evalPolyRing φ (jacobiMinorPoly b c j.val j.isLt.le) lam *
    φ.toFun (edgeProd c j.val j.isLt)⁻¹

/-- Gauge-signed algebraic eigenvector whose entries have the exact signs of the leading principal
minors `P_j(lam)` even when off-diagonal couplings have mixed signs. -/
def jacobiGaugeEigenvector {n : Nat} (b : Fin n → Rational) (c : Fin (n - 1) → Rational)
    {L : Type*} [CommRing L] (φ : RingMap Rational L) (lam : L) (j : Fin n) : L :=
  (if 0 < edgeProd c j.val j.isLt then 1 else -1) * jacobiEigenvector b c φ lam j

/-- The `0`-th coordinate of `jacobiEigenvector` is identically `1` (hence the eigenvector is nonzero). -/
theorem jacobiEigenvector_zero {n : Nat} (b : Fin n → Rational) (c : Fin (n - 1) → Rational)
    {L : Type*} [CommRing L] (φ : RingMap Rational L) (lam : L) (hn : 0 < n) :
    jacobiEigenvector b c φ lam ⟨0, hn⟩ = 1 := by
  unfold jacobiEigenvector
  change evalPolyRing φ (jacobiMinorPoly b c 0 _) lam * φ.toFun (edgeProd c 0 _)⁻¹ = 1
  rw [jacobiMinorPoly_zero, edgeProd, evalPolyRing_constant, show (1 : Rational)⁻¹ = 1 by decide +kernel,
    φ.map_one, mul_one]

/-- When all couplings are strictly negative, `jacobiGaugeEigenvector` agrees identically with `jacobiEigenvector`. -/
theorem jacobiGaugeEigenvector_eq_of_neg {n : Nat} (b : Fin n → Rational) (c : Fin (n - 1) → Rational)
    (hc : ∀ i, c i < 0) {L : Type*} [CommRing L] (φ : RingMap Rational L) (lam : L) (j : Fin n) :
    jacobiGaugeEigenvector b c φ lam j = jacobiEigenvector b c φ lam j := by
  unfold jacobiGaugeEigenvector
  rw [ite_eq_left (edgeProd_pos_of_neg c hc j.val j.isLt), one_mul]

/-- **Exact algebraic eigenvector equation:**
whenever `P_n(lam) = 0`, `u = jacobiEigenvector b c φ lam` satisfies the exact three-term
Jacobi eigenvalue equation `(J u)_j = lam * u_j` at every site `j : Fin n`. -/
theorem jacobiEigenvector_equation {n : Nat} (b : Fin n → Rational) (c : Fin (n - 1) → Rational)
    (hc : ∀ i, c i ≠ 0) {L : Type*} [CommRing L] (φ : RingMap Rational L) (lam : L)
    (hRoot : evalPolyRing φ (jacobiMinorPoly b c n (Nat.le_refl n)) lam = 0) (j : Fin n) :
    let u := jacobiEigenvector b c φ lam
    (if hPrev : 0 < j.val then φ.toFun (c ⟨j.val - 1, by have := j.isLt; omega0⟩) * u ⟨j.val - 1, by omega0⟩ else 0) +
    φ.toFun (b j) * u j +
    (if hNext : j.val + 1 < n then φ.toFun (c ⟨j.val, by omega0⟩) * u ⟨j.val + 1, hNext⟩ else 0) =
      lam * u j := by
  intro u
  have hInvStep : ∀ (k : Nat) (hk : k + 1 < n),
      c ⟨k, by omega0⟩ * (edgeProd c (k + 1) hk)⁻¹ = -((edgeProd c k (by omega0))⁻¹) := by
    intro k hk
    have hNeD := edgeProd_ne_zero c hc k (by omega0)
    have hNeN := edgeProd_ne_zero c hc (k + 1) hk
    have hE : edgeProd c (k + 1) hk = edgeProd c k (by omega0) * -(c ⟨k, by omega0⟩) := rfl
    have hMul : (c ⟨k, by omega0⟩ * (edgeProd c (k + 1) hk)⁻¹) * edgeProd c (k + 1) hk =
        (-((edgeProd c k (by omega0))⁻¹)) * edgeProd c (k + 1) hk := by
      rw [mul_assoc, Rat.Fraction.Field.inv_mul_cancel _ hNeN, mul_one, hE]
      calc
        c ⟨k, by omega0⟩ = 1 * c ⟨k, by omega0⟩ := (one_mul _).symm
        _ = ((edgeProd c k (by omega0))⁻¹ * edgeProd c k (by omega0)) * c ⟨k, by omega0⟩ := by
          rw [Rat.Fraction.Field.inv_mul_cancel _ hNeD]
        _ = -((edgeProd c k (by omega0))⁻¹) * (edgeProd c k (by omega0) * -(c ⟨k, by omega0⟩)) := by ring1
    have hC := congrArg (· * (edgeProd c (k + 1) hk)⁻¹) hMul
    rw [mul_assoc (c ⟨k, by omega0⟩ * (edgeProd c (k + 1) hk)⁻¹),
      mul_assoc (-((edgeProd c k (by omega0))⁻¹)),
      Rat.Fraction.Field.mul_inv_cancel _ hNeN, mul_one, mul_one] at hC
    exact hC
  have hPrevStep : ∀ (k : Nat) (hk : k + 1 < n),
      c ⟨k, by omega0⟩ * (edgeProd c k (by omega0))⁻¹ =
        -(c ⟨k, by omega0⟩ * c ⟨k, by omega0⟩) * (edgeProd c (k + 1) hk)⁻¹ := fun k hk => by
    have h := congrArg (fun x => -c ⟨k, by omega0⟩ * x) (hInvStep k hk)
    calc
      c ⟨k, by omega0⟩ * (edgeProd c k (by omega0))⁻¹ =
          -c ⟨k, by omega0⟩ * -((edgeProd c k (by omega0))⁻¹) := by ring1
      _ = -c ⟨k, by omega0⟩ * (c ⟨k, by omega0⟩ * (edgeProd c (k + 1) hk)⁻¹) := h.symm
      _ = -(c ⟨k, by omega0⟩ * c ⟨k, by omega0⟩) * (edgeProd c (k + 1) hk)⁻¹ := by ring1
  rcases j with ⟨jv, hjv⟩
  cases jv with
  | zero =>
    rw [dite_eq_right (Nat.not_lt_zero 0), zero_add]
    have hU0 : u ⟨0, hjv⟩ = 1 := jacobiEigenvector_zero b c φ lam hjv
    by_cases hNext : 1 < n
    · rw [dite_eq_left hNext]
      have hU1 : φ.toFun (c ⟨0, by omega0⟩) * u ⟨1, hNext⟩ = -(φ.toFun (b ⟨0, hjv⟩) - lam) := by
        dsimp only [u, jacobiEigenvector]
        rw [show φ.toFun (c ⟨0, by omega0⟩) * (evalPolyRing φ (jacobiMinorPoly b c 1 (by omega0)) lam *
            φ.toFun (edgeProd c 1 hNext)⁻¹) =
            evalPolyRing φ (jacobiMinorPoly b c 1 (by omega0)) lam *
            (φ.toFun (c ⟨0, by omega0⟩) * φ.toFun (edgeProd c 1 hNext)⁻¹) by ring1]
        rw [← φ.map_mul, hInvStep 0 hNext, edgeProd, show (1 : Rational)⁻¹ = 1 by decide +kernel,
          φ.map_neg, φ.map_one, jacobiMinorPoly_one, evalPolyRing_linearSubX]
        ring1
      rw [hU0, hU1]; ring1
    · rw [dite_eq_right hNext, add_zero, hU0]
      have hP1 : evalPolyRing φ (jacobiMinorPoly b c 1 (by omega0)) lam = 0 := by
        rw [jacobiMinorPoly_congr b c (by omega0) (Nat.le_refl n) (by omega0)]; exact hRoot
      rw [jacobiMinorPoly_one, evalPolyRing_linearSubX] at hP1
      calc
        φ.toFun (b ⟨0, hjv⟩) * 1 = (φ.toFun (b ⟨0, hjv⟩) - lam) + lam := by ring1
        _ = 0 + lam := by rw [hP1]
        _ = lam * 1 := by ring1
  | succ k =>
    rw [dite_eq_left (Nat.succ_pos k)]
    have hPrevEq : φ.toFun (c ⟨k, by omega0⟩) * u ⟨k, by omega0⟩ =
        -(φ.toFun (c ⟨k, by omega0⟩ * c ⟨k, by omega0⟩)) *
          evalPolyRing φ (jacobiMinorPoly b c k (by omega0)) lam *
          φ.toFun (edgeProd c (k + 1) hjv)⁻¹ := by
      dsimp only [u, jacobiEigenvector]
      calc
        φ.toFun (c ⟨k, by omega0⟩) * (evalPolyRing φ (jacobiMinorPoly b c k (by omega0)) lam *
            φ.toFun (edgeProd c k (by omega0))⁻¹) =
            evalPolyRing φ (jacobiMinorPoly b c k (by omega0)) lam *
            (φ.toFun (c ⟨k, by omega0⟩) * φ.toFun (edgeProd c k (by omega0))⁻¹) := by ring1
        _ = evalPolyRing φ (jacobiMinorPoly b c k (by omega0)) lam *
            φ.toFun (-(c ⟨k, by omega0⟩ * c ⟨k, by omega0⟩) * (edgeProd c (k + 1) hjv)⁻¹) := by
          rw [← φ.map_mul, hPrevStep k hjv]
        _ = _ := by rw [φ.map_mul, φ.map_neg]; ring1
    have hRec := evalPolyRing_jacobiMinorPoly_succ_succ b c (by omega0 : k + 2 ≤ n) φ lam
    by_cases hNext : k + 1 + 1 < n
    · rw [dite_eq_left hNext]
      have hNextEq : φ.toFun (c ⟨k + 1, by omega0⟩) * u ⟨k + 1 + 1, hNext⟩ =
          -(evalPolyRing φ (jacobiMinorPoly b c (k + 2) (by omega0)) lam *
            φ.toFun (edgeProd c (k + 1) hjv)⁻¹) := by
        dsimp only [u, jacobiEigenvector]
        calc
          φ.toFun (c ⟨k + 1, by omega0⟩) *
              (evalPolyRing φ (jacobiMinorPoly b c (k + 1 + 1) (by omega0)) lam *
                φ.toFun (edgeProd c (k + 1 + 1) hNext)⁻¹) =
              evalPolyRing φ (jacobiMinorPoly b c (k + 2) (by omega0)) lam *
              (φ.toFun (c ⟨k + 1, by omega0⟩) * φ.toFun (edgeProd c (k + 2) hNext)⁻¹) := by ring1
          _ = evalPolyRing φ (jacobiMinorPoly b c (k + 2) (by omega0)) lam *
              φ.toFun (-((edgeProd c (k + 1) hjv)⁻¹)) := by
            rw [← φ.map_mul, hInvStep (k + 1) hNext]
          _ = _ := by rw [φ.map_neg]; ring1
      dsimp only
      simp only [Nat.add_sub_cancel]
      rw [hPrevEq, hNextEq, hRec]
      dsimp only [u, jacobiEigenvector]
      ring1
    · rw [dite_eq_right hNext, add_zero]
      have hZeroK2 : evalPolyRing φ (jacobiMinorPoly b c (k + 2) (by omega0)) lam = 0 := by
        rw [jacobiMinorPoly_congr b c (by omega0) (Nat.le_refl n) (by omega0)]; exact hRoot
      rw [hZeroK2] at hRec
      dsimp only
      simp only [Nat.add_sub_cancel]
      rw [hPrevEq]
      dsimp only [u, jacobiEigenvector]
      calc
        -(φ.toFun (c ⟨k, by omega0⟩ * c ⟨k, by omega0⟩)) *
            evalPolyRing φ (jacobiMinorPoly b c k (by omega0)) lam *
            φ.toFun (edgeProd c (k + 1) hjv)⁻¹ +
          φ.toFun (b ⟨k + 1, hjv⟩) *
            (evalPolyRing φ (jacobiMinorPoly b c (k + 1) (by omega0)) lam *
              φ.toFun (edgeProd c (k + 1) hjv)⁻¹) =
          ((φ.toFun (b ⟨k + 1, hjv⟩) - lam) *
              evalPolyRing φ (jacobiMinorPoly b c (k + 1) (by omega0)) lam -
            φ.toFun (c ⟨k, by omega0⟩ * c ⟨k, by omega0⟩) *
              evalPolyRing φ (jacobiMinorPoly b c k (by omega0)) lam) *
            φ.toFun (edgeProd c (k + 1) hjv)⁻¹ +
          lam * (evalPolyRing φ (jacobiMinorPoly b c (k + 1) (by omega0)) lam *
            φ.toFun (edgeProd c (k + 1) hjv)⁻¹) := by ring1
        _ = 0 * φ.toFun (edgeProd c (k + 1) hjv)⁻¹ +
          lam * (evalPolyRing φ (jacobiMinorPoly b c (k + 1) (by omega0)) lam *
            φ.toFun (edgeProd c (k + 1) hjv)⁻¹) := by rw [← hRec]
        _ = _ := by ring1

/-! ## 3. Discrete Sturm oscillation theorem: sign-change count = eigenvalue index = Maslov index -/

/-- Archimedean witness: given `φ lo < r` in an ordered field extension, produce a rational `E`
strictly between `lo` and `r`. -/
private theorem exists_rational_between_left {p : CoordinatePolynomial} {a b : Rational}
    (r : RationalOrderedRoot p a b) {lo : Rational}
    (hLo : r.order.Lt (r.embedding.ringMap.toFun lo) r.point) :
    ∃ E : Rational, lo < E ∧ r.order.Lt (r.embedding.ringMap.toFun E) r.point := by
  let φ := r.embedding.ringMap
  have hDiffPos : r.order.Pos (r.point - φ.toFun lo) := hLo
  have hArch := r.order.archimedean ((r.point - φ.toFun lo)⁻¹)
  let N : Nat := hArch.val + 1
  have hNPos : 0 < (N : Rational) := natCast_pos_direct (Nat.succ_pos _)
  let step : Rational := (N : Rational)⁻¹
  have hStepPos : 0 < step := inv_pos_direct hNPos
  let E : Rational := lo + step
  have hLoE : lo < E := (add_zero lo).symm.trans_lt (add_lt_add_left_direct hStepPos lo)
  have hNGt : r.order.Lt (r.point - φ.toFun lo)⁻¹ (N : _) := by
    have hGe : r.order.Le (hArch.val : _) (N : _) := by
      rw [← φ.map_natCast hArch.val, ← φ.map_natCast N]
      exact r.embedding.le ((ArchimedeanOrderedField.rationalArchimedeanOrderedField_le_iff _ _).mpr
        (natCast_le_direct (Nat.le_succ _)))
    exact r.order.lt_of_lt_of_le hArch.property hGe
  have hStepPosL : r.order.Pos (φ.toFun step) := r.scalar_pos hStepPos
  have hNInv : φ.toFun step * (N : _) = 1 := by
    rw [← φ.map_natCast N, ← φ.map_mul, Rat.Fraction.Field.inv_mul_cancel _ hNPos.ne', φ.map_one]
  have hELt : r.order.Lt (φ.toFun E) r.point := by
    have hMul := r.order.pos_mul (r.order.pos_mul hNGt hStepPosL) hDiffPos
    have hDiffNe : r.point - φ.toFun lo ≠ 0 := r.order.pos_ne_zero hDiffPos
    have hEq : ((N : _) - (r.point - φ.toFun lo)⁻¹) * φ.toFun step * (r.point - φ.toFun lo) =
        r.point - φ.toFun E := by
      dsimp only [E]; rw [φ.map_add]
      calc
        ((N : _) - (r.point - φ.toFun lo)⁻¹) * φ.toFun step * (r.point - φ.toFun lo) =
            (φ.toFun step * (N : _)) * (r.point - φ.toFun lo) -
            φ.toFun step * ((r.point - φ.toFun lo) * (r.point - φ.toFun lo)⁻¹) := by ring1
        _ = 1 * (r.point - φ.toFun lo) - φ.toFun step * 1 := by rw [hNInv, mul_inv_cancel _ hDiffNe]
        _ = r.point - (φ.toFun lo + φ.toFun step) := by ring1
    rwa [hEq] at hMul
  exact ⟨E, hLoE, hELt⟩

/-- At any eigenvalue realization `r`, an interior vanishing continuant minor `P_i(r) = 0` (`i < n`)
is strictly interior (`0 < i` and `i + 1 < n`) and flanked by nonzero minors of opposite sign. -/
private theorem jacobiMinorPoly_interior_zero_flanked {n : Nat} (b : Fin n → Rational)
    (c : Fin (n - 1) → Rational) (hc : ∀ i, c i ≠ 0) (k : Fin n)
    (r : (eigenvalueCuts (jacobiMatrix b c) (jacobiMatrix_hermitian b c) k).Root)
    {i : Nat} (hiN : i < n)
    (hZ : evalPolyRing r.embedding.ringMap (jacobiMinorPoly b c i hiN.le) r.point = 0) :
    ∃ (hPosI : 0 < i) (hNextLt : i + 1 < n),
      evalPolyRing r.embedding.ringMap (jacobiMinorPoly b c (i - 1) (by omega0)) r.point ≠ 0 ∧
      evalPolyRing r.embedding.ringMap (jacobiMinorPoly b c (i + 1) (by omega0)) r.point ≠ 0 ∧
      ordSign r.order (evalPolyRing r.embedding.ringMap (jacobiMinorPoly b c (i - 1) (by omega0)) r.point) =
        -ordSign r.order (evalPolyRing r.embedding.ringMap (jacobiMinorPoly b c (i + 1) (by omega0)) r.point) := by
  let φ := r.embedding.ringMap
  have hOneNe := r.order.pos_ne_zero r.order.pos_one
  have hPosI : 0 < i := by
    cases i with
    | zero =>
      rw [jacobiMinorPoly_zero, evalPolyRing_constant, φ.map_one] at hZ
      exact (hOneNe hZ).elim
    | succ _ => exact Nat.succ_pos _
  have hNextLt : i + 1 < n := by
    by_cases hLast : i + 1 = n
    · exfalso
      have hZeroN : evalPolyRing φ (jacobiMinorPoly b c (i + 1) (by omega0)) r.point = 0 := by
        rw [jacobiMinorPoly_congr b c (by omega0) (Nat.le_refl n) hLast]
        exact eigenvalueCuts_vanishes_minor b c k r
      exact jacobi_consecutive_minors_not_both_zero b c hc φ hOneNe r.point i (by omega0) hZeroN hZ
    · omega0
  have hPrevNz : evalPolyRing φ (jacobiMinorPoly b c (i - 1) (by omega0)) r.point ≠ 0 := fun hP0 => by
    have hZ' : evalPolyRing φ (jacobiMinorPoly b c ((i - 1) + 1) (by omega0)) r.point = 0 := by
      rw [jacobiMinorPoly_congr b c (by omega0) hiN.le (Nat.sub_add_cancel hPosI)]; exact hZ
    exact jacobi_consecutive_minors_not_both_zero b c hc φ hOneNe r.point (i - 1) (by omega0) hZ' hP0
  have hRec : evalPolyRing φ (jacobiMinorPoly b c (i + 1) (by omega0)) r.point =
      -(φ.toFun (c ⟨i - 1, by omega0⟩ * c ⟨i - 1, by omega0⟩) *
        evalPolyRing φ (jacobiMinorPoly b c (i - 1) (by omega0)) r.point) := by
    rw [← jacobiMinorPoly_congr b c (m₁ := (i - 1) + 2) (m₂ := i + 1) (by omega0) (by omega0) (by omega0),
      evalPolyRing_jacobiMinorPoly_succ_succ b c (by omega0) φ r.point,
      jacobiMinorPoly_congr b c (m₁ := (i - 1) + 1) (m₂ := i) (by omega0) hiN.le (by omega0), hZ, mul_zero, zero_sub]
  have hSqPos : r.order.Pos (φ.toFun (c ⟨i - 1, by omega0⟩ * c ⟨i - 1, by omega0⟩)) :=
    r.scalar_pos (by have h := exact_rational_sq_pos (hc ⟨i - 1, by omega0⟩); rwa [pow_two] at h)
  have hNextNz : evalPolyRing φ (jacobiMinorPoly b c (i + 1) (by omega0)) r.point ≠ 0 := by
    rw [hRec]
    intro h0
    exact hPrevNz (eq_zero_of_mul_eq_zero_left (r.order.pos_ne_zero hSqPos)
      (Purelib.Algebra.Group.eq_zero_of_neg_eq_zero h0))
  have hOpp : ordSign r.order (evalPolyRing φ (jacobiMinorPoly b c (i - 1) (by omega0)) r.point) =
      -ordSign r.order (evalPolyRing φ (jacobiMinorPoly b c (i + 1) (by omega0)) r.point) := by
    rw [hRec, ordSign_neg, ordSign_mul_pos r.order hSqPos, Int.neg_neg]
  exact ⟨hPosI, hNextLt, hPrevNz, hNextNz, hOpp⟩

/-- Evaluating the first `n` continuant minor polynomials at `E` recovers `1 :: followingMinors (J' - E I)`. -/
private theorem minorEvals_eq_followingMinors {n : Nat} (hnPos : 0 < n) (b : Fin n → Rational)
    (c : Fin (n - 1) → Rational) (E : Rational) :
    (List.ofFn fun j : Fin n => (jacobiMinorPoly b c j.val j.isLt.le).eval E) =
      1 :: followingMinors (shiftHermitian (leadingPrincipal (jacobiMatrix b c) (n - 1) (Nat.sub_le n 1)) E)
        0 (n - 1) (by omega0) := by
  let J := jacobiMatrix b c
  let J' := leadingPrincipal J (n - 1) (Nat.sub_le n 1)
  have hLP : ∀ (m : Nat) (hm : m ≤ n - 1),
      leadingMinor (shiftHermitian J' E) m hm = leadingMinor (shiftHermitian J E) m (hm.trans (Nat.sub_le n 1)) := by
    intro m hm
    unfold leadingMinor
    rw [← leadingPrincipal_shiftHermitian J (Nat.sub_le n 1) E, leadingPrincipal_nested]
  have hFollow : ∀ (start len : Nat) (hb : start + len ≤ n - 1),
      followingMinors (shiftHermitian J' E) start len hb =
      List.ofFn fun i : Fin len => (jacobiMinorPoly b c (start + 1 + i.val) (by have := i.isLt; omega0)).eval E := by
    intro start len
    induction len generalizing start with
    | zero => intro _; rfl
    | succ l ih =>
      intro hb
      rw [followingMinors, ofFn_succ]
      apply congrArg₂ List.cons
      · change leadingMinor (shiftHermitian J' E) (start + 1) _ =
            (jacobiMinorPoly b c (start + 1) (by omega0)).eval E
        rw [hLP (start + 1) (by omega0), jacobiMinorPoly_eval b c (start + 1) (by omega0) E]
      · rw [ih (start + 1) (by omega0)]
        apply ofFn_congr; intro i
        dsimp only [Fin.val_succ]
        rw [jacobiMinorPoly_congr b c (m₁ := start + 1 + 1 + i.val) (m₂ := start + 1 + (i.val + 1)) _ _ (by omega0)]
  cases n with
  | zero => exact (Nat.not_lt_zero 0 hnPos).elim
  | succ m =>
    dsimp only [J', J] at hFollow
    rw [ofFn_succ, hFollow 0 (m + 1 - 1) (by omega0)]
    apply congrArg₂ List.cons
    · rw [jacobiMinorPoly_congr b c (m₁ := (0 : Fin (m + 1)).val) (m₂ := 0) _ (Nat.zero_le _) rfl,
        jacobiMinorPoly_zero, Purelib.Polynomial.Dense.Basic.DensePolynomial.eval_constant]
    · apply ofFn_congr; intro i
      dsimp only [Fin.val_succ]
      rw [jacobiMinorPoly_congr b c (m₁ := i.val + 1) (m₂ := 0 + 1 + i.val) _ _ (by omega0)]

private theorem jacobi_minor_sign_variation_eq_twice_index {n : Nat} (b : Fin n → Rational)
    (c : Fin (n - 1) → Rational) (hc : ∀ i, c i ≠ 0) (k : Fin n)
    (r : (eigenvalueCuts (jacobiMatrix b c) (jacobiMatrix_hermitian b c) k).Root) :
    orderedVariation2 r.order
        (List.ofFn fun j : Fin n => evalPolyRing r.embedding.ringMap (jacobiMinorPoly b c j.val j.isLt.le) r.point) =
      2 * k.val ∧
    ∃ E : Rational,
      scalarDeterminant n (shiftHermitian (jacobiMatrix b c) E) ≠ 0 ∧
      negInertiaAt (jacobiMatrix b c) (jacobiMatrix_hermitian b c) E = k.val ∧
      sturmLiouvilleMaslovTotalAt b c hc E = (k.val : Int) := by
  let J := jacobiMatrix b c
  let hJ := jacobiMatrix_hermitian b c
  let J' := leadingPrincipal J (n - 1) (Nat.sub_le n 1)
  let hJ' := leadingPrincipal_hermitian hJ (Nat.sub_le n 1)
  let ck := eigenvalueCuts J hJ k
  let φ := r.embedding.ringMap
  have hLowerSep : ∃ lo : Rational,
      r.order.Lt (φ.toFun lo) r.point ∧
      (∀ (hk : 0 < k.val), (eigenvalueCuts J hJ ⟨k.val - 1, by omega0⟩).compareRat lo = .lt) ∧
      (∀ (hk : 0 < k.val), (eigenvalueCuts J' hJ' ⟨k.val - 1, by have := k.isLt; omega0⟩).compareRat lo = .lt) := by
    by_cases hk0 : k.val = 0
    · exact ⟨ck.cell.interval.lower, r.above, fun h => (by omega0 : False).elim,
        fun h => (by omega0 : False).elim⟩
    · let k' : Nat := k.val - 1
      have hk'Lt : k' < n - 1 := by have := k.isLt; dsimp only [k']; omega0
      have hInt := jacobi_strict_interlacing b c hc ⟨k', hk'Lt⟩
      have hIdx : (⟨k' + 1, by omega0⟩ : Fin n) = k := Fin.ext (by dsimp only [k']; omega0)
      have hCutLt : CutLt (eigenvalueCuts J' hJ' ⟨k', hk'Lt⟩) ck := by have h2 := hInt.2; rw [hIdx] at h2; exact h2
      obtain ⟨s, hS', hSk⟩ := hCutLt
      exact ⟨s, (ck.compareRat_gt_iff s r).mp hSk, fun _ => CutLe.compareRat_lt (.inl hInt.1) hS', fun _ => hS'⟩
  obtain ⟨lo, hLoLt, hLoJ, hLoJ'⟩ := hLowerSep
  let a : Rational := if ck.cell.interval.lower ≤ lo then lo else ck.cell.interval.lower
  let bHi : Rational := ck.cell.interval.upper
  have haGeLo : lo ≤ a := by
    dsimp only [a]
    match Rat.Fraction.Order.Basic.instDecidableLE ck.cell.interval.lower lo with
    | isTrue h => rw [ite_eq_left h]
    | isFalse h => rw [ite_eq_right h]; exact (lt_of_not_ge h).le
  have haLtR : r.order.Lt (φ.toFun a) r.point := by
    dsimp only [a]
    match Rat.Fraction.Order.Basic.instDecidableLE ck.cell.interval.lower lo with
    | isTrue h => rw [ite_eq_left h]; exact hLoLt
    | isFalse h => rw [ite_eq_right h]; exact r.above
  have hab : a < bHi :=
    (ArchimedeanOrderedField.rationalArchimedeanOrderedField_lt_iff a bHi).mp
      ((r.embedding.lt_iff a bHi).mp (r.order.lt_trans haLtR r.below))
  let cellAB : Interval.Proper.Cell := ⟨⟨a, bHi, hab.le⟩, hab⟩
  let rAB : RationalOrderedRoot ck.poly cellAB.interval.lower cellAB.interval.upper :=
    { r with above := haLtR, below := r.below }
  let signedMinor (j : Fin n) : List CoordinatePolynomial :=
    let pj := jacobiMinorPoly b c j.val j.isLt.le
    match r.order.decPos (evalPolyRing φ pj r.point) with
    | isTrue _ => [pj]
    | isFalse _ =>
      match r.order.decPos (-(evalPolyRing φ pj r.point)) with
      | isTrue _ => [-pj]
      | isFalse _ => []
  let ps : List CoordinatePolynomial := (List.ofFn signedMinor).flatten
  have hPsPos : ∀ q ∈ ps, r.order.Pos (evalPolyRing φ q r.point) := by
    intro q mq
    have hFl : ∀ (ls : List (List CoordinatePolynomial)), q ∈ ls.flatten → ∃ l ∈ ls, q ∈ l := by
      intro ls
      induction ls with
      | nil => intro m; cases m
      | cons l ls ih =>
        intro m
        rcases Purelib.Data.List.Membership.mem_append.mp m with ml | mls
        · exact ⟨l, .head _, ml⟩
        · obtain ⟨l', ml', qm⟩ := ih mls; exact ⟨l', .tail _ ml', qm⟩
    obtain ⟨l, ml, qm⟩ := hFl _ mq
    obtain ⟨j, rfl⟩ := mem_ofFn.mp ml
    dsimp only [signedMinor] at qm
    match h1 : r.order.decPos (evalPolyRing φ (jacobiMinorPoly b c j.val j.isLt.le) r.point) with
    | isTrue hp => rw [h1] at qm; exact (Purelib.Data.List.Membership.mem_singleton.mp qm) ▸ hp
    | isFalse _ =>
      rw [h1] at qm
      match h2 : r.order.decPos (-(evalPolyRing φ (jacobiMinorPoly b c j.val j.isLt.le) r.point)) with
      | isTrue hn =>
        rw [h2] at qm
        rw [Purelib.Data.List.Membership.mem_singleton.mp qm, evalPolyRing_neg charZero_rational]
        exact hn
      | isFalse _ => rw [h2] at qm; cases qm
  obtain ⟨nbhd, hFits, hNbLo, hNbHi, hNbPos⟩ := positive_neighborhood rAB ps hPsPos
  obtain ⟨E, hELo, hELtR⟩ := exists_rational_between_left r hNbLo
  have hEHi : E < nbhd.interval.upper :=
    (ArchimedeanOrderedField.rationalArchimedeanOrderedField_lt_iff E nbhd.interval.upper).mp
      ((r.embedding.lt_iff E nbhd.interval.upper).mp (r.order.lt_trans hELtR hNbHi))
  have hLoLtE : lo < E := lt_of_le_of_lt (haGeLo.trans hFits.1) hELo
  have hSignMatch : ∀ (j : Fin n),
      evalPolyRing φ (jacobiMinorPoly b c j.val j.isLt.le) r.point ≠ 0 →
      ordSign r.order (evalPolyRing φ (jacobiMinorPoly b c j.val j.isLt.le) r.point) =
        sign ((jacobiMinorPoly b c j.val j.isLt.le).eval E) := by
    intro j hNz
    have hMemFl : ∀ q, q ∈ signedMinor j → q ∈ ps := by
      intro q mq
      have hSub : ∀ (ls : List (List CoordinatePolynomial)) (l : List CoordinatePolynomial),
          l ∈ ls → q ∈ l → q ∈ ls.flatten := by
        intro ls l ml
        induction ls with
        | nil => cases ml
        | cons hd tl ih =>
          cases ml with
          | head => intro qm; exact Purelib.Data.List.Membership.mem_append.mpr (.inl qm)
          | tail _ mt => intro qm; exact Purelib.Data.List.Membership.mem_append.mpr (.inr (ih mt qm))
      exact hSub _ (signedMinor j) (mem_ofFn.mpr ⟨j, rfl⟩) mq
    rcases r.order.trichotomy (evalPolyRing φ (jacobiMinorPoly b c j.val j.isLt.le) r.point) with z | hp | hn
    · exact (hNz z).elim
    · have hIn : jacobiMinorPoly b c j.val j.isLt.le ∈ signedMinor j := by
        dsimp only [signedMinor]
        match h1 : r.order.decPos (evalPolyRing φ (jacobiMinorPoly b c j.val j.isLt.le) r.point) with
        | isTrue _ => exact .head _
        | isFalse hF => exact (hF hp).elim
      rw [ordSign_of_pos r.order hp, sign_of_pos (hNbPos E hELo hEHi _ (hMemFl _ hIn))]
    · have hIn : -(jacobiMinorPoly b c j.val j.isLt.le) ∈ signedMinor j := by
        dsimp only [signedMinor]
        match h1 : r.order.decPos (evalPolyRing φ (jacobiMinorPoly b c j.val j.isLt.le) r.point) with
        | isTrue hp =>
          have h0 := r.order.pos_add hp hn
          rw [show evalPolyRing φ (jacobiMinorPoly b c j.val j.isLt.le) r.point +
              -(evalPolyRing φ (jacobiMinorPoly b c j.val j.isLt.le) r.point) = 0 by ring1] at h0
          exact (r.order.not_pos_zero h0).elim
        | isFalse _ =>
          match h2 : r.order.decPos (-(evalPolyRing φ (jacobiMinorPoly b c j.val j.isLt.le) r.point)) with
          | isTrue _ => exact .head _
          | isFalse hF => exact (hF hn).elim
      have hENeg : (jacobiMinorPoly b c j.val j.isLt.le).eval E < 0 := by
        have h := hNbPos E hELo hEHi _ (hMemFl _ hIn)
        rw [Purelib.Polynomial.Dense.Basic.DensePolynomial.eval_neg] at h
        have h2 := neg_lt_neg_direct h
        rwa [neg_neg, show -(0 : Rational) = 0 by decide] at h2
      rw [ordSign_of_neg r.order hn, sign_of_neg hENeg]
  let xs : List _ := List.ofFn fun j : Fin n => evalPolyRing φ (jacobiMinorPoly b c j.val j.isLt.le) r.point
  let ys : List Rational := List.ofFn fun j : Fin n => (jacobiMinorPoly b c j.val j.isLt.le).eval E
  have hXsLen : xs.length = n := length_ofFn
  have hYsLen : ys.length = n := length_ofFn
  have hVarEq : orderedVariation2 r.order xs = variation2 ys := by
    apply orderedVariation2_eq_variation2_of_interior_zeros r.order xs ys (hXsLen.trans hYsLen.symm)
    · intro i hi hNz
      have hiN : i < n := hXsLen ▸ hi
      have hX : xs[i]'hi = evalPolyRing φ (jacobiMinorPoly b c i hiN.le) r.point :=
        getElem_ofFn (fun j : Fin n => evalPolyRing φ (jacobiMinorPoly b c j.val j.isLt.le) r.point) ⟨i, hiN⟩ hi
      have hY : ys[i]'(hYsLen.symm ▸ hiN) = (jacobiMinorPoly b c i hiN.le).eval E :=
        getElem_ofFn (fun j : Fin n => (jacobiMinorPoly b c j.val j.isLt.le).eval E) ⟨i, hiN⟩ (hYsLen.symm ▸ hiN)
      rw [hX, hY]; exact hSignMatch ⟨i, hiN⟩ (hX ▸ hNz)
    · intro i hi hZ
      have hiN : i < n := hXsLen ▸ hi
      have hX : xs[i]'hi = evalPolyRing φ (jacobiMinorPoly b c i hiN.le) r.point :=
        getElem_ofFn (fun j : Fin n => evalPolyRing φ (jacobiMinorPoly b c j.val j.isLt.le) r.point) ⟨i, hiN⟩ hi
      obtain ⟨hPosI, hNextLt, hPrevNz, hNextNz, hOpp⟩ :=
        jacobiMinorPoly_interior_zero_flanked b c hc k r hiN (hX ▸ hZ)
      have hPrevLt : i - 1 < n := by omega0
      have h1 := getElem_ofFn (fun j : Fin n => evalPolyRing φ (jacobiMinorPoly b c j.val j.isLt.le) r.point)
        ⟨i - 1, hPrevLt⟩ (hXsLen.symm ▸ hPrevLt)
      have h2 := getElem_ofFn (fun j : Fin n => evalPolyRing φ (jacobiMinorPoly b c j.val j.isLt.le) r.point)
        ⟨i + 1, hNextLt⟩ (hXsLen.symm ▸ hNextLt)
      exact ⟨hPosI, hXsLen.symm ▸ hNextLt, h1.symm ▸ hPrevNz, h2.symm ▸ hNextNz, h1.symm ▸ h2.symm ▸ hOpp⟩
  have hCkGtE : ck.compareRat E = .gt := (ck.compareRat_gt_iff E r).mpr hELtR
  have hNegJ : negInertiaAt J hJ E = k.val := by
    have hLeK : negInertiaAt J hJ E ≤ k.val := (eigenvalueCuts_ge_rat_iff J hJ k E).mp (by rw [hCkGtE]; decide)
    cases hkVal : k.val with
    | zero => omega0
    | succ k' =>
      have h1 := hLoJ (by omega0)
      have hE : (⟨k.val - 1, by omega0⟩ : Fin n) = ⟨k', by omega0⟩ := Fin.ext (by dsimp only; omega0)
      rw [hE] at h1
      have hGtK' : k' < negInertiaAt J hJ E :=
        (eigenvalueCuts_lt_rat_iff J hJ ⟨k', by omega0⟩ E).mp (SingletonCut.lt_of_le h1 hLoLtE.le)
      omega0
  have hZeroJ : zeroInertiaAt J hJ E = 0 := by
    have hGe := (eigenvalueCuts_gt_rat_iff J hJ k E).mp hCkGtE; omega0
  have hRegJ : scalarDeterminant n (shiftHermitian J E) ≠ 0 :=
    Purelib.LinearAlgebra.SpectralFlow.Crossings.scalarDeterminant_ne_zero_of_zero_eq_zero _ hZeroJ
  have hMaslov : sturmLiouvilleMaslovTotalAt b c hc E = (k.val : Int) := by
    rw [(discrete_morse_maslov_at_energy b c hc E hRegJ).1, hNegJ]
  have hnPos : 0 < n := by have := k.isLt; omega0
  have hNegJ' : negInertiaAt J' hJ' E = k.val := by
    have hLeK : negInertiaAt J' hJ' E ≤ k.val := by
      by_cases hkLast : k.val < n - 1
      · have hGtE := CutLe.compareRat_gt (.inl (jacobi_strict_interlacing b c hc ⟨k.val, hkLast⟩).1) hCkGtE
        have hGe := (eigenvalueCuts_gt_rat_iff J' hJ' ⟨k.val, hkLast⟩ E).mp hGtE
        dsimp only at hGe; omega0
      · have hTot := inertiaAt_total J' hJ' E; omega0
    cases hkVal : k.val with
    | zero => omega0
    | succ k' =>
      have hk'Lt : k' < n - 1 := by have := k.isLt; omega0
      have h1 := hLoJ' (by omega0)
      have hE : (⟨k.val - 1, by have := k.isLt; omega0⟩ : Fin (n - 1)) = ⟨k', hk'Lt⟩ :=
        Fin.ext (by dsimp only; omega0)
      rw [hE] at h1
      have hGtK' : k' < negInertiaAt J' hJ' E :=
        (eigenvalueCuts_lt_rat_iff J' hJ' ⟨k', hk'Lt⟩ E).mp (SingletonCut.lt_of_le h1 hLoLtE.le)
      omega0
  have hRegJ' : scalarDeterminant (n - 1) (shiftHermitian J' E) ≠ 0 := by
    have hNzPrev := eigenvalueCuts_prev_minor_ne_zero b c hc k r
    have hSignP := hSignMatch ⟨n - 1, Nat.sub_lt hnPos Nat.zero_lt_one⟩ hNzPrev
    have hValNe : (jacobiMinorPoly b c (n - 1) (Nat.sub_le n 1)).eval E ≠ 0 := fun z => by
      rw [z, sign_zero] at hSignP
      exact hNzPrev ((ordSign_eq_zero_iff r.order _).mp hSignP)
    rw [jacobiMinorPoly_eval b c (n - 1) (Nat.sub_le n 1) E] at hValNe
    intro z
    apply hValNe
    unfold leadingMinor
    rw [leadingPrincipal_shiftHermitian J (Nat.sub_le n 1) E, z]; rfl
  have hShiftJ' : shiftHermitian J' E =
      jacobiMatrix (fun i : Fin (n - 1) => b (Fin.castLE (Nat.sub_le n 1) i) - E)
        (fun i : Fin ((n - 1) - 1) => c ⟨i.val, by have := i.isLt; omega0⟩) := by
    dsimp only [J']; rw [leadingPrincipal_jacobiMatrix b c (Nat.sub_le n 1), shiftHermitian_jacobiMatrix]
  have hVarJ' : variation2 ys = 2 * negInertiaAt J' hJ' E := by
    dsimp only [ys]
    rw [minorEvals_eq_followingMinors hnPos b c E]
    let b' : Fin (n - 1) → Rational := fun i => b (Fin.castLE (Nat.sub_le n 1) i) - E
    let c' : Fin ((n - 1) - 1) → Rational := fun i => c ⟨i.val, by have := i.isLt; omega0⟩
    have hc' : ∀ i, c' i ≠ 0 := fun i => hc ⟨i.val, by have := i.isLt; omega0⟩
    have hNegEq : (Diagonalization.build (jacobiMatrix b' c') (jacobiMatrix_hermitian b' c')).signCounts.negative =
        negInertiaAt J' hJ' E :=
      congrArg SignCounts.negative
        (Purelib.LinearAlgebra.SpectralFlow.Crossings.signCounts_eq_of_matrix_eq hShiftJ'.symm _ _)
    have hReg' : scalarDeterminant (n - 1) (jacobiMatrix b' c') ≠ 0 := by rwa [← hShiftJ']
    have hIn := leadingMinor_variation_eq_twice_negative (jacobiMatrix_hermitian b' c') hReg'
      (fun _ bound => jacobi_opposite_at_zero b' c' hc' bound)
    rw [hShiftJ', hIn, hNegEq]
  exact ⟨hVarEq.trans (hVarJ'.trans (congrArg (2 * ·) hNegJ')), E, hRegJ, hNegJ, hMaslov⟩

/-- **Discrete Sturm Oscillation Theorem (general nonzero couplings):**
for any irreducible Jacobi matrix (`∀ i, c i ≠ 0`), any eigenvalue index `k : Fin n`, and any
field realization `r` of `λ_k(J)`:
1. The gauge-signed eigenvector `jacobiGaugeEigenvector b c r.embedding.ringMap r.point` has exact
   doubled sign-change variation `2 * k` (i.e. exactly `k` nodal sign changes).
2. There exists a regular rational energy `E` such that:
   `negInertiaAt J E = k`, `sturmLiouvilleMaslovTotalAt b c hc E = k`, and
   `orderedVariation2 r.order (List.ofFn gaugeEigenvector) = 2 * sturmLiouvilleMaslovTotalAt b c hc E`. -/
theorem sturm_oscillation_general {n : Nat} (b : Fin n → Rational)
    (c : Fin (n - 1) → Rational) (hc : ∀ i, c i ≠ 0) (k : Fin n)
    (r : (eigenvalueCuts (jacobiMatrix b c) (jacobiMatrix_hermitian b c) k).Root) :
    let u := jacobiGaugeEigenvector b c r.embedding.ringMap r.point
    orderedVariation2 r.order (List.ofFn u) = 2 * k.val ∧
    ∃ E : Rational,
      scalarDeterminant n (shiftHermitian (jacobiMatrix b c) E) ≠ 0 ∧
      negInertiaAt (jacobiMatrix b c) (jacobiMatrix_hermitian b c) E = k.val ∧
      sturmLiouvilleMaslovTotalAt b c hc E = (k.val : Int) ∧
      (orderedVariation2 r.order (List.ofFn u) : Int) = 2 * sturmLiouvilleMaslovTotalAt b c hc E := by
  intro u
  obtain ⟨hVar, E, hReg, hNeg, hMaslov⟩ := jacobi_minor_sign_variation_eq_twice_index b c hc k r
  have hSameSign : List.Forall₂ (fun a b => ordSign r.order a = ordSign r.order b)
      (List.ofFn u)
      (List.ofFn fun j : Fin n => evalPolyRing r.embedding.ringMap (jacobiMinorPoly b c j.val j.isLt.le) r.point) := by
    have hOfFn : ∀ (m : Nat) (f g : Fin m → _), (∀ i, ordSign r.order (f i) = ordSign r.order (g i)) →
        List.Forall₂ (fun a b => ordSign r.order a = ordSign r.order b) (List.ofFn f) (List.ofFn g) := by
      intro m
      induction m with
      | zero => intro _ _ _; exact .nil
      | succ m ih =>
        intro f g hFg
        rw [ofFn_succ, ofFn_succ]
        exact .cons (hFg 0) (ih (fun j => f j.succ) (fun j => g j.succ) (fun j => hFg j.succ))
    apply hOfFn; intro j
    dsimp only [u, jacobiGaugeEigenvector, jacobiEigenvector]
    let d := edgeProd c j.val j.isLt
    have hdNe : d ≠ 0 := edgeProd_ne_zero c hc j.val j.isLt
    let φ := r.embedding.ringMap
    rcases lt_or_gt_of_ne hdNe with hdNeg | hdPos
    · have hNotPos : ¬ 0 < d := fun hp => hdNeg.2 hp.1
      rw [ite_eq_right hNotPos]
      have hNegPos : 0 < (-d)⁻¹ := inv_pos_direct (by
        have h := neg_lt_neg_direct hdNeg; rwa [show -(0 : Rational) = 0 by decide] at h)
      have hScalePos : r.order.Pos (φ.toFun (-d)⁻¹) := r.scalar_pos hNegPos
      have hEq : (-1) * (evalPolyRing φ (jacobiMinorPoly b c j.val j.isLt.le) r.point * φ.toFun d⁻¹) =
          φ.toFun (-d)⁻¹ * evalPolyRing φ (jacobiMinorPoly b c j.val j.isLt.le) r.point := by
        rw [Rat.Fraction.inv_neg, φ.map_neg]; ring1
      rw [hEq, ordSign_mul_pos r.order hScalePos]
    · rw [ite_eq_left hdPos, one_mul, mul_comm]
      exact ordSign_mul_pos r.order (r.scalar_pos (inv_pos_direct hdPos))
  have hVarU : orderedVariation2 r.order (List.ofFn u) = 2 * k.val :=
    (orderedVariation2_congr_sign r.order hSameSign).trans hVar
  refine ⟨hVarU, E, hReg, hNeg, hMaslov, ?_⟩
  rw [hVarU, hMaslov]; omega0

/-- **Discrete Sturm Oscillation Theorem (negative couplings `∀ i, c i < 0`):**
the raw algebraic eigenvector `jacobiEigenvector` of the `k`-th eigenvalue `λ_k(J)` has exact
doubled sign-change variation `2 * k` (exact nodal count `k` = eigenvalue index `k` = spatial Maslov index). -/
theorem sturm_oscillation_theorem {n : Nat} (b : Fin n → Rational)
    (c : Fin (n - 1) → Rational) (hc : ∀ i, c i < 0) (k : Fin n)
    (r : (eigenvalueCuts (jacobiMatrix b c) (jacobiMatrix_hermitian b c) k).Root) :
    let u := jacobiEigenvector b c r.embedding.ringMap r.point
    orderedVariation2 r.order (List.ofFn u) = 2 * k.val ∧
    ∃ E : Rational,
      scalarDeterminant n (shiftHermitian (jacobiMatrix b c) E) ≠ 0 ∧
      negInertiaAt (jacobiMatrix b c) (jacobiMatrix_hermitian b c) E = k.val ∧
      sturmLiouvilleMaslovTotalAt b c (fun i => (hc i).ne) E = (k.val : Int) ∧
      (orderedVariation2 r.order (List.ofFn u) : Int) =
        2 * sturmLiouvilleMaslovTotalAt b c (fun i => (hc i).ne) E := by
  intro u
  have hEq : List.ofFn u = List.ofFn (jacobiGaugeEigenvector b c r.embedding.ringMap r.point) :=
    ofFn_congr fun j => (jacobiGaugeEigenvector_eq_of_neg b c hc r.embedding.ringMap r.point j).symm
  rw [hEq]
  exact sturm_oscillation_general b c (fun i => (hc i).ne) k r

end Purelib.LinearAlgebra.SpectralFlow.Jacobi

end
