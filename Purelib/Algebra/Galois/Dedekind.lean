module

public import Mathlib.Algebra.Ring.Defs
public import Purelib.Algebra.Field.ExplicitField
public import Purelib.Algebra.Galois.Correspondence
public import Purelib.Algebra.Galois.ExplicitAlgebra
public import Purelib.Algebra.Galois.SolvableSeries
public import Purelib.Algebra.Modular.PrimeField
public import Purelib.Data.Fin.Bijection.Basic
public import Purelib.NumberTheory.Prime.Basic
public import Purelib.Polynomial.Dense.Basic
public import Purelib.Polynomial.Dense.Derivative
public import Purelib.Polynomial.Dense.Division.Basic
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Nat.Divisibility
import Purelib.Data.Nat.GCD.Extended
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Field
import Purelib.Polynomial.Dense.Arithmetic
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-!
# Finite-field polynomial factorization and constructive Dedekind mod-`p` certificates

Provides executable polynomial arithmetic, pure Euclidean GCD, squarefree testing,
distinct-degree factorization (`ddfModP`), and Rabin irreducibility checking over `𝔽_p[X]`;
proves exact Frobenius cycle decomposition on finite-field splitting roots;
establishes the constructive finite Dedekind Frobenius-lift theorem via
single-variable Galois resolvents over `E[Y]`; and certifies mod-`p` cycle types
for `X^5 - X - 1`, `X^5 + 20X + 16`, and `X^5 - 4X + 2`.
-/

public section

namespace Purelib.Algebra.Galois

open Purelib.Algebra.Field (ExplicitField)
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_succ sumFin_congr)
open Purelib.Algebra.Modular.PrimeField
  (primeFinField reducePolyInt add_pow_prime prime_two prime_three prime_seven)
open Purelib.Data.Fin.Bijection.Basic (Permutation)
open Purelib.Data.List.OfFn.Basic (mem_ofFn ofFn_succ)
open Purelib.Data.Nat
open Purelib.Data.Nat.GCD
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Derivative (derivative)

/-! ## Section 1: Executable `𝔽_p[X]` arithmetic, pure GCD, DDF, and Rabin irreducibility check -/

/-- Formal polynomial `X` over a ring `K`. -/
@[expose] def polyX {K : Type*} [CommRing K] : DensePolynomial K := ⟨[1, 0]⟩

/-- Formal constant polynomial `1` over a ring `K`. -/
@[expose] def polyOne {K : Type*} [CommRing K] : DensePolynomial K := ⟨[1]⟩

/-- Product of a list of dense polynomials. -/
@[expose] def polyProd {K : Type*} [ExplicitField K] [DecidableEq K] :
    List (DensePolynomial K) → DensePolynomial K
  | [] => polyOne
  | g :: gs => g * polyProd gs

/-- Scale a nonzero dense polynomial to be monic (returning `0` on `0`). -/
@[expose] def polyMonic {K : Type*} [ExplicitField K] [DecidableEq K] (f : DensePolynomial K) :
    DensePolynomial K :=
  match f.normalize.coeffs with
  | [] => 0
  | c :: _ => DensePolynomial.scale c⁻¹ f.normalize

/-- Fuel-bounded computational polynomial GCD loop (returns monic GCD without carrying proof terms). -/
@[expose] def polyGcdLoop {K : Type*} [ExplicitField K] [DecidableEq K] :
    Nat → DensePolynomial K → DensePolynomial K → DensePolynomial K
  | 0, a, _ => polyMonic a
  | fuel + 1, a, b =>
      if b.isZero then polyMonic a
      else polyGcdLoop fuel b (DensePolynomial.divMod a b).remainder

/-- Computational monic polynomial GCD over any `[ExplicitField K] [DecidableEq K]`. -/
@[expose] def polyGcd {K : Type*} [ExplicitField K] [DecidableEq K]
    (a b : DensePolynomial K) : DensePolynomial K :=
  polyGcdLoop (b.degreeCount + 1) a.normalize b.normalize

/-- Fuel-bounded binary exponentiation of `base ^ exp mod modulus` in `K[X]`. -/
@[expose] def polyPowModLoop {K : Type*} [ExplicitField K] [DecidableEq K]
    (modulus : DensePolynomial K) :
    Nat → DensePolynomial K → DensePolynomial K → Nat → DensePolynomial K
  | 0, acc, _, _ => acc
  | fuel + 1, acc, base, exp =>
      if exp = 0 then acc
      else
        let acc' :=
          if exp % 2 = 1 then (DensePolynomial.divMod (acc * base) modulus).remainder
          else acc
        let base' := (DensePolynomial.divMod (base * base) modulus).remainder
        polyPowModLoop modulus fuel acc' base' (exp / 2)

/-- Compute `base ^ exp mod modulus` in `K[X]` using binary squaring. -/
@[expose] def polyPowMod {K : Type*} [ExplicitField K] [DecidableEq K]
    (base modulus : DensePolynomial K) (exp : Nat) : DensePolynomial K :=
  polyPowModLoop modulus (exp + 1)
    (DensePolynomial.divMod polyOne modulus).remainder
    (DensePolynomial.divMod base modulus).remainder exp

/-- Compute `X ^ (p ^ k) mod modulus` in `𝔽_p[X]` by `k` iterated `p`-th powers. -/
@[expose] def xPowPrimeMod {p : Nat} (hp : Purelib.NumberTheory.Prime p)
    (modulus : DensePolynomial (Fin p)) : Nat → DensePolynomial (Fin p)
  | 0 =>
      letI := primeFinField hp
      (DensePolynomial.divMod polyX modulus).remainder
  | k + 1 =>
      letI := primeFinField hp
      polyPowMod (xPowPrimeMod hp modulus k) modulus p

/-- Squarefree Boolean test in `𝔽_p[X]`: `f ≠ 0` and `deg(gcd(f, f')) = 0`. -/
@[expose] def isSquarefreeModP {p : Nat} (hp : Purelib.NumberTheory.Prime p)
    (f : DensePolynomial (Fin p)) : Bool :=
  letI := primeFinField hp
  !f.isZero && (polyGcd f (derivative f)).natDegree == 0

/-- Distinct-degree factorization loop over `𝔽_p[X]`: returns `(degree, factor)` pairs. -/
@[expose] def ddfLoop {p : Nat} (hp : Purelib.NumberTheory.Prime p) :
    Nat → Nat → DensePolynomial (Fin p) → DensePolynomial (Fin p) →
      List (Nat × DensePolynomial (Fin p))
  | 0, _, _, _ => []
  | fuel + 1, k, cur, h =>
      letI := primeFinField hp
      if cur.natDegree == 0 then []
      else
        let hNext := polyPowMod h cur p
        let diff := hNext - polyX
        let g := if diff.isZero then cur else polyGcd cur diff
        if g.natDegree > 0 then
          let curNext := (DensePolynomial.divMod cur g).quotient
          let hRem := (DensePolynomial.divMod hNext curNext).remainder
          (k, polyMonic g) :: ddfLoop hp fuel (k + 1) curNext hRem
        else
          ddfLoop hp fuel (k + 1) cur hNext

/-- Distinct-degree factorization of a squarefree polynomial over `𝔽_p[X]`. -/
@[expose] def ddfModP {p : Nat} (hp : Purelib.NumberTheory.Prime p)
    (f : DensePolynomial (Fin p)) : List (Nat × DensePolynomial (Fin p)) :=
  letI := primeFinField hp
  let cur := polyMonic f
  ddfLoop hp cur.natDegree 1 cur (DensePolynomial.divMod polyX cur).remainder

/-- Irreducible factor degree multiset (sorted ascending) computed by `ddfModP`. -/
@[expose] def ddfDegrees {p : Nat} (hp : Purelib.NumberTheory.Prime p)
    (f : DensePolynomial (Fin p)) : List Nat :=
  letI := primeFinField hp
  (ddfModP hp f).flatMap fun pair => List.replicate (pair.2.natDegree / pair.1) pair.1

/-- Check all proper positive divisors `1 ≤ r < d` (`r ∣ d`) have `deg(gcd(g, X^{p^r} - X)) = 0`. -/
@[expose] def checkRabinDivisors {p : Nat} (hp : Purelib.NumberTheory.Prime p)
    (g : DensePolynomial (Fin p)) (d : Nat) : Nat → Bool
  | 0 => true
  | r + 1 =>
      letI := primeFinField hp
      let okHere :=
        if r + 1 < d && d % (r + 1) == 0 then
          let rem := xPowPrimeMod hp g (r + 1) - polyX
          !rem.isZero && (polyGcd g rem).natDegree == 0
        else true
      okHere && checkRabinDivisors hp g d r

/-- Executable Rabin irreducibility test for a polynomial `g ∈ 𝔽_p[X]`:
checks `deg g ≥ 1`, `X^{p^d} ≡ X (mod g)`, and `gcd(g, X^{p^r} - X) = 1` for every proper divisor `r ∣ d`. -/
@[expose] def checkRabinIrred {p : Nat} (hp : Purelib.NumberTheory.Prime p)
    (g : DensePolynomial (Fin p)) : Bool :=
  letI := primeFinField hp
  let d := g.natDegree
  !g.isZero && (1 ≤ d) &&
    (xPowPrimeMod hp g d - polyX).isZero &&
    checkRabinDivisors hp g d d

/-! ## Section 2: Frobenius endomorphism in characteristic-`p` algebras and exact Rabin orbit periods -/

/-- In any finite algebra `A` over a characteristic-`p` field `F`, the natural cast of `p` is `0`. -/
theorem alg_natCast_prime {F : Type*} [ExplicitField F] {p : Nat}
    (hChar : (p : F) = 0) {d : Nat} (A : FinAlgebra F d) :
    (p : AlgElem A) = 0 := by
  have hNat : ∀ n : Nat, (n : AlgElem A) = AlgElem.scalar (n : F) := by
    intro n
    induction n with
    | zero => rw [Nat.cast_zero, Nat.cast_zero]; exact (AlgElem.scalar_zero (A := A)).symm
    | succ n ih => rw [Nat.cast_succ, Nat.cast_succ, AlgElem.scalar_add, AlgElem.scalar_one, ih]
  rw [hNat p, hChar, AlgElem.scalar_zero]

/-- **Freshman's Dream in any characteristic-`p` finite algebra**: `(x + y)^p = x^p + y^p`. -/
theorem alg_add_pow_prime {F : Type*} [ExplicitField F] {p : Nat}
    (hp : Purelib.NumberTheory.Prime p) (hChar : (p : F) = 0)
    {d : Nat} {A : FinAlgebra F d} (x y : AlgElem A) :
    (x + y) ^ p = x ^ p + y ^ p :=
  add_pow_prime hp (alg_natCast_prime hChar A) x y

/-- Product power in any commutative ring. -/
private theorem ring_mul_pow {R : Type*} [CommRing R] (x y : R) :
    (k : Nat) → (x * y) ^ k = x ^ k * y ^ k
  | 0 => by rw [pow_zero, pow_zero, pow_zero, mul_one]
  | k + 1 => by rw [pow_succ, pow_succ, pow_succ, ring_mul_pow x y k]; ring1

/-- Iterated Frobenius map `x ↦ x ^ (p ^ k)` in any finite algebra over `F`. -/
@[expose] def frobIter {F : Type*} [ExplicitField F] (p : Nat) {d : Nat}
    {A : FinAlgebra F d} : Nat → AlgElem A → AlgElem A
  | 0, x => x
  | k + 1, x => (frobIter p k x) ^ p

/-- Zero iterations of Frobenius act as the identity. -/
theorem frobIter_zero {F : Type*} [ExplicitField F] (p : Nat) {d : Nat}
    {A : FinAlgebra F d} (x : AlgElem A) : frobIter p 0 x = x := by rfl

/-- Successor unfolding for iterated Frobenius `frobIter`. -/
theorem frobIter_succ {F : Type*} [ExplicitField F] (p : Nat) {d : Nat}
    {A : FinAlgebra F d} (k : Nat) (x : AlgElem A) :
    frobIter p (k + 1) x = (frobIter p k x) ^ p := by rfl

/-- Composition law `frobIter p (a + b) x = frobIter p b (frobIter p a x)`. -/
theorem frobIter_add {F : Type*} [ExplicitField F] (p : Nat) {d : Nat}
    {A : FinAlgebra F d} (a : Nat) :
    (b : Nat) → ∀ x : AlgElem A, frobIter p (a + b) x = frobIter p b (frobIter p a x)
  | 0, _ => rfl
  | b + 1, x => by
      change (frobIter p (a + b) x) ^ p = (frobIter p b (frobIter p a x)) ^ p
      rw [frobIter_add p a b x]

/-- Frobenius fixes all prime-field scalars in any `F`-algebra (when `∀ c : F, c^p = c`). -/
theorem frob_scalar {F : Type*} [ExplicitField F] {p : Nat}
    (hFrobF : ∀ c : F, c ^ p = c) {d : Nat} {A : FinAlgebra F d} (c : F) :
    (AlgElem.scalar (A := A) c) ^ p = AlgElem.scalar c := by
  have hScPow : ∀ (m : Nat), (AlgElem.scalar (A := A) c) ^ m = AlgElem.scalar (c ^ m) := by
    intro m
    induction m with
    | zero => rw [pow_zero, pow_zero, AlgElem.scalar_one]
    | succ m ih => rw [pow_succ, pow_succ, ih, AlgElem.scalar_mul]
  rw [hScPow p, hFrobF c]

/-- Frobenius commutes with polynomial evaluation for every `f ∈ F[X]` and `x ∈ A`. -/
theorem frob_evalPolyAlg {F : Type*} [ExplicitField F] {p : Nat}
    (hp : Purelib.NumberTheory.Prime p) (hChar : (p : F) = 0)
    (hFrobF : ∀ c : F, c ^ p = c) {d : Nat} {A : FinAlgebra F d}
    (f : DensePolynomial F) (x : AlgElem A) :
    (evalPolyAlg f x) ^ p = evalPolyAlg f (x ^ p) := by
  have hFold : ∀ (cs : List F) (acc : AlgElem A),
      (cs.foldl (fun a c => a * x + AlgElem.scalar c) acc) ^ p =
        cs.foldl (fun a c => a * x ^ p + AlgElem.scalar c) (acc ^ p) := by
    intro cs
    induction cs with
    | nil => intro acc; rfl
    | cons c cs ih =>
        intro acc
        change (cs.foldl (fun a c' => a * x + AlgElem.scalar c') (acc * x + AlgElem.scalar c)) ^ p =
          cs.foldl (fun a c' => a * x ^ p + AlgElem.scalar c') (acc ^ p * x ^ p + AlgElem.scalar c)
        rw [ih (acc * x + AlgElem.scalar c), alg_add_pow_prime hp hChar, ring_mul_pow, frob_scalar hFrobF c]
  have h0Pow : (0 : AlgElem A) ^ p = 0 := by
    have hP : ∀ m : Nat, 0 < m → (0 : AlgElem A) ^ m = 0 := fun m hm => by
      cases m with
      | zero => cases hm
      | succ _ => rw [pow_succ, mul_zero]
    exact hP p hp.pos
  change (f.coeffs.foldl (fun a c => a * x + AlgElem.scalar c) 0) ^ p =
    f.coeffs.foldl (fun a c => a * x ^ p + AlgElem.scalar c) 0
  rw [hFold f.coeffs 0, h0Pow]

/-- Iterated Frobenius preserves roots of any polynomial `f ∈ F[X]`. -/
theorem frobIter_root {F : Type*} [ExplicitField F] {p : Nat}
    (hp : Purelib.NumberTheory.Prime p) (hChar : (p : F) = 0)
    (hFrobF : ∀ c : F, c ^ p = c) {d : Nat} {A : FinAlgebra F d}
    (f : DensePolynomial F) {x : AlgElem A}
    (hx : evalPolyAlg f x = 0) :
    (k : Nat) → evalPolyAlg f (frobIter p k x) = 0
  | 0 => hx
  | k + 1 => by
      change evalPolyAlg f ((frobIter p k x) ^ p) = 0
      rw [← frob_evalPolyAlg hp hChar hFrobF f (frobIter p k x), frobIter_root hp hChar hFrobF f hx k]
      have hP : ∀ m : Nat, 0 < m → (0 : AlgElem A) ^ m = 0 := fun m hm => by
        cases m with
        | zero => cases hm
        | succ _ => rw [pow_succ, mul_zero]
      exact hP p hp.pos

/-- If `frobIter p a x = x` and `frobIter p b x = x`, then `frobIter p (gcd a b) x = x`. -/
theorem frobIter_gcd_fix {F : Type*} [ExplicitField F] {p : Nat}
    {d : Nat} {A : FinAlgebra F d} {x : AlgElem A} {a b : Nat}
    (ha : frobIter p a x = x) (hb : frobIter p b x = x) :
    frobIter p (Extended.compute a b).gcd x = x := by
  have hMulFix : ∀ (m k : Nat), frobIter p m x = x → frobIter p (k * m) x = x := by
    intro m k hm
    induction k with
    | zero => rw [Nat.zero_mul]; rfl
    | succ k ih =>
        rw [Nat.mul_comm, Nat.mul_succ, Nat.mul_comm, frobIter_add p (k * m) m, ih, hm]
  have hAddFix : ∀ (r m : Nat), frobIter p m x = x → frobIter p (r + m) x = frobIter p r x := by
    intro r m hm
    rw [Nat.add_comm r m, frobIter_add p m r, hm]
  let res := Extended.compute a b
  have ⟨hBez, _, _⟩ := Extended.compute_spec a b
  cases hL : res.left with
  | ofNat u =>
      cases hR : res.right with
      | ofNat v =>
          rw [hL, hR] at hBez
          have hNat : res.gcd = u * a + v * b := Int.ofNat.inj hBez
          rw [hNat, frobIter_add p (u * a) (v * b), hMulFix a u ha, hMulFix b v hb]
      | negSucc v =>
          rw [hL, hR] at hBez
          have hBez' : (res.gcd : Int) = (u : Int) * (a : Int) + -((v + 1 : Nat) : Int) * (b : Int) := hBez
          have hInt : Int.ofNat (res.gcd + (v + 1) * b) = Int.ofNat (u * a) := by
            change (res.gcd : Int) + ((v + 1 : Nat) : Int) * (b : Int) = (u : Int) * (a : Int)
            rw [hBez']; ring1
          have hNat : res.gcd + (v + 1) * b = u * a := Int.ofNat.inj hInt
          calc frobIter p res.gcd x
              = frobIter p (res.gcd + (v + 1) * b) x := (hAddFix res.gcd ((v + 1) * b) (hMulFix b (v + 1) hb)).symm
            _ = frobIter p (u * a) x := by rw [hNat]
            _ = x := hMulFix a u ha
  | negSucc u =>
      cases hR : res.right with
      | ofNat v =>
          rw [hL, hR] at hBez
          have hBez' : (res.gcd : Int) = -((u + 1 : Nat) : Int) * (a : Int) + (v : Int) * (b : Int) := hBez
          have hInt : Int.ofNat (res.gcd + (u + 1) * a) = Int.ofNat (v * b) := by
            change (res.gcd : Int) + ((u + 1 : Nat) : Int) * (a : Int) = (v : Int) * (b : Int)
            rw [hBez']; ring1
          have hNat : res.gcd + (u + 1) * a = v * b := Int.ofNat.inj hInt
          calc frobIter p res.gcd x
              = frobIter p (res.gcd + (u + 1) * a) x := (hAddFix res.gcd ((u + 1) * a) (hMulFix a (u + 1) ha)).symm
            _ = frobIter p (v * b) x := by rw [hNat]
            _ = x := hMulFix b v hb
      | negSucc v =>
          rw [hL, hR] at hBez
          have hBez' : (res.gcd : Int) =
              -((u + 1 : Nat) : Int) * (a : Int) + -((v + 1 : Nat) : Int) * (b : Int) := hBez
          have hInt : Int.ofNat (res.gcd + (u + 1) * a + (v + 1) * b) = Int.ofNat 0 := by
            change (res.gcd : Int) + ((u + 1 : Nat) : Int) * (a : Int) +
              ((v + 1 : Nat) : Int) * (b : Int) = 0
            rw [hBez']; ring1
          have hNat : res.gcd + (u + 1) * a + (v + 1) * b = 0 := Int.ofNat.inj hInt
          have hG0 : res.gcd = 0 := by omega0
          rw [hG0]; rfl

/-- Exact period criterion for Frobenius on a root `x ∈ E`: if `Frob^[d] x = x` and
`Frob^[r] x ≠ x` for every proper positive divisor `r ∣ d` (`0 < r < d`), then `Frob^[k] x ≠ x`
for every `0 < k < d`, so `{x, Frob x, ..., Frob^[d-1] x}` are `d` pairwise distinct elements! -/
theorem frobIter_exact_period {F : Type*} [ExplicitField F] {p : Nat} {D : Nat}
    {A : FinAlgebra F D} {x : AlgElem A} {d : Nat}
    (hFixD : frobIter p d x = x)
    (hNoProperDiv : ∀ r : Nat, 0 < r → r < d → r ∣ d → frobIter p r x ≠ x) :
    ∀ k : Nat, 0 < k → k < d → frobIter p k x ≠ x := by
  intro k hk0 hkd hFixK
  have ⟨_, hDvdD, hDvdK⟩ := Extended.compute_spec d k
  have hrPos : 0 < (Extended.compute d k).gcd := by
    cases hr0 : (Extended.compute d k).gcd with
    | zero =>
        rw [hr0] at hDvdK
        obtain ⟨q, hq⟩ := hDvdK
        rw [Nat.zero_mul] at hq
        omega0
    | succ _ => exact Nat.zero_lt_succ _
  have hrLeK : (Extended.compute d k).gcd ≤ k := Divisibility.le_of_dvd hk0 hDvdK
  have hrLtD : (Extended.compute d k).gcd < d := Nat.lt_of_le_of_lt hrLeK hkd
  exact hNoProperDiv _ hrPos hrLtD hDvdD (frobIter_gcd_fix hFixD hFixK)

/-- Distinctness of the `d` elements `frobIter p i x` (`i : Fin d`) when `x` has exact Frobenius period `d`. -/
theorem frobIter_orbit_injective {F : Type*} [ExplicitField F] [DecidableEq F] {p : Nat}
    (hp : Purelib.NumberTheory.Prime p) (hChar : (p : F) = 0) {D : Nat}
    {E : FinFieldExt F D} {x : AlgElem E.toFinAlgebra} {d : Nat}
    (hNoSub : ∀ k : Nat, 0 < k → k < d → frobIter p k x ≠ x) :
    ∀ i j : Fin d, frobIter p i.val x = frobIter p j.val x → i = j := by
  have hFrobInj : ∀ u v : AlgElem E.toFinAlgebra, u ^ p = v ^ p → u = v := by
    intro u v huv
    have hDiff0 : (u - v) ^ p = 0 := by
      have hNeg : (-v) ^ p + v ^ p = 0 := by
        rw [← alg_add_pow_prime hp hChar]
        have h0 : -v + v = 0 := by ring1
        rw [h0]
        have hP : ∀ m : Nat, 0 < m → (0 : AlgElem E.toFinAlgebra) ^ m = 0 := fun m hm => by
          cases m with
          | zero => cases hm
          | succ _ => rw [pow_succ, mul_zero]
        exact hP p hp.pos
      have hSub : u - v = u + (-v) := by ring1
      rw [hSub, alg_add_pow_prime hp hChar, huv]
      calc v ^ p + (-v) ^ p = (-v) ^ p + v ^ p := add_comm _ _
        _ = 0 := hNeg
    by_cases hEq : u = v
    · exact hEq
    · exfalso
      have hSubNz : u - v ≠ 0 := fun h0 => hEq (by calc u = (u - v) + v := by ring1
        _ = v := by rw [h0, zero_add])
      have hPowNz : ∀ m : Nat, (u - v) ^ m ≠ 0 := by
        intro m
        induction m with
        | zero =>
            rw [pow_zero]; intro h10
            exact E.one_ne_zero (congrArg AlgElem.val h10)
        | succ m ih =>
            rw [pow_succ]; exact ExplicitField.mul_ne_zero ih hSubNz
      exact hPowNz p hDiff0
  have hIterInj : ∀ (m : Nat) (u v : AlgElem E.toFinAlgebra),
      frobIter p m u = frobIter p m v → u = v := by
    intro m
    induction m with
    | zero => intro u v h; exact h
    | succ m ih =>
        intro u v h
        exact ih u v (hFrobInj _ _ h)
  intro i j hij
  by_cases hEq : i.val = j.val
  · exact Fin.ext hEq
  · exfalso
    by_cases hLt : i.val < j.val
    · have hSum : i.val + (j.val - i.val) = j.val := Nat.add_sub_of_le (Nat.le_of_lt hLt)
      rw [← hSum, frobIter_add p i.val (j.val - i.val)] at hij
      have hFix := hIterInj i.val x (frobIter p (j.val - i.val) x)
        (by rw [← frobIter_add p (j.val - i.val) i.val, Nat.add_comm, frobIter_add p i.val (j.val - i.val)]; exact hij)
      exact hNoSub (j.val - i.val) (by omega0) (by omega0) hFix.symm
    · have hGt : j.val < i.val := by omega0
      have hSum : j.val + (i.val - j.val) = i.val := Nat.add_sub_of_le (Nat.le_of_lt hGt)
      rw [← hSum, frobIter_add p j.val (i.val - j.val)] at hij
      have hFix := hIterInj j.val (frobIter p (i.val - j.val) x) x
        (by rw [← frobIter_add p (i.val - j.val) j.val, Nat.add_comm, frobIter_add p j.val (i.val - j.val)]; exact hij)
      exact hNoSub (i.val - j.val) (by omega0) (by omega0) hFix

/-! ## Section 3: Ascending formal polynomials `AscPoly` and Constructive Dedekind Theorem -/

/-- Formal univariate polynomial in ascending degree order `[c_0, c_1, ...]`. -/
abbrev AscPoly (R : Type*) := List R

/-- Zero check for an ascending formal polynomial: every stored coefficient is `0`. -/
def ascIsZero {R : Type*} [Zero R] (p : AscPoly R) : Prop :=
  ∀ c ∈ p, c = 0

/-- Read the `k`-th coefficient of an ascending polynomial (`0` past the end). -/
def ascCoeff {R : Type*} [Zero R] : AscPoly R → Nat → R
  | [], _ => 0
  | c :: _, 0 => c
  | _ :: cs, k + 1 => ascCoeff cs k

private theorem ascIsZero_iff_coeff {R : Type*} [Zero R] :
    (p : AscPoly R) → (ascIsZero p ↔ ∀ k : Nat, ascCoeff p k = 0)
  | [] => ⟨fun _ _ => rfl, fun _ _ hc => nomatch hc⟩
  | c :: cs => by
      constructor
      · intro h k
        cases k with
        | zero => exact h c List.mem_cons_self
        | succ k =>
            exact (ascIsZero_iff_coeff cs).mp (fun y hy => h y (List.mem_cons_of_mem c hy)) k
      · intro h y hy
        cases hy with
        | head => exact h 0
        | tail _ hy' =>
            exact (ascIsZero_iff_coeff cs).mpr (fun k => h (k + 1)) y hy'

/-- Coefficientwise addition of ascending polynomials. -/
def ascAdd {R : Type*} [Add R] : AscPoly R → AscPoly R → AscPoly R
  | [], qs => qs
  | ps, [] => ps
  | p :: ps, q :: qs => (p + q) :: ascAdd ps qs

/-- Coefficientwise negation of ascending polynomials. -/
def ascNeg {R : Type*} [Neg R] (p : AscPoly R) : AscPoly R :=
  p.map (-·)

/-- Scalar multiplication of an ascending polynomial. -/
def ascScale {R : Type*} [Mul R] (c : R) (p : AscPoly R) : AscPoly R :=
  p.map (c * ·)

/-- Formal Cauchy product of ascending polynomials. -/
def ascMul {R : Type*} [CommRing R] : AscPoly R → AscPoly R → AscPoly R
  | [], _ => []
  | a :: as, bs => ascAdd (ascScale a bs) (0 :: ascMul as bs)

/-- Finite product of a list of ascending polynomials. -/
def ascProd {R : Type*} [CommRing R] : List (AscPoly R) → AscPoly R
  | [] => [1]
  | p :: ps => ascMul p (ascProd ps)

private theorem ascAdd_coeff {R : Type*} [CommRing R] :
    (p q : AscPoly R) → (k : Nat) → ascCoeff (ascAdd p q) k = ascCoeff p k + ascCoeff q k
  | [], qs, k => by change ascCoeff qs k = 0 + ascCoeff qs k; rw [zero_add]
  | p :: ps, [], k => by change ascCoeff (p :: ps) k = ascCoeff (p :: ps) k + 0; rw [add_zero]
  | _ :: _, _ :: _, 0 => rfl
  | _ :: ps, _ :: qs, k + 1 => ascAdd_coeff ps qs k

private theorem ascNeg_coeff {R : Type*} [CommRing R] :
    (p : AscPoly R) → (k : Nat) → ascCoeff (ascNeg p) k = -(ascCoeff p k)
  | [], _ => by change (0 : R) = -0; ring1
  | _ :: _, 0 => rfl
  | _ :: ps, k + 1 => ascNeg_coeff ps k

private theorem ascScale_coeff {R : Type*} [CommRing R] (c : R) :
    (p : AscPoly R) → (k : Nat) → ascCoeff (ascScale c p) k = c * ascCoeff p k
  | [], _ => by change (0 : R) = c * 0; rw [mul_zero]
  | _ :: _, 0 => rfl
  | _ :: ps, k + 1 => ascScale_coeff c ps k

private theorem ascMul_coeff {R : Type*} [CommRing R] :
    (p q : AscPoly R) → (k : Nat) →
      ascCoeff (ascMul p q) k =
        sumFin (fun i : Fin (k + 1) => ascCoeff p i.val * ascCoeff q (k - i.val))
  | [], q, k => by
      change (0 : R) = sumFin (fun i : Fin (k + 1) => (0 : R) * ascCoeff q (k - i.val))
      have hZ : ∀ {m : Nat} (f : Fin m → R), (∀ i, f i = 0) → sumFin f = 0 := by
        intro m f hf
        induction m with
        | zero => rfl
        | succ m ih => rw [sumFin_succ, hf 0, ih (fun i => f i.succ) (fun i => hf i.succ), zero_add]
      exact (hZ _ fun i => zero_mul _).symm
  | a :: as, q, 0 => by
      rw [ascMul, ascAdd_coeff, ascScale_coeff, sumFin_succ]
      change a * ascCoeff q 0 + 0 = a * ascCoeff q 0 + 0; rfl
  | a :: as, q, k + 1 => by
      rw [ascMul, ascAdd_coeff, ascScale_coeff, sumFin_succ]
      change a * ascCoeff q (k + 1) + ascCoeff (ascMul as q) k =
        a * ascCoeff q (k + 1 - 0) +
          sumFin (fun i : Fin (k + 1) => ascCoeff (a :: as) i.succ.val * ascCoeff q (k + 1 - i.succ.val))
      rw [Nat.sub_zero, ascMul_coeff as q k]
      congr 1
      apply sumFin_congr; intro i
      have hSub : k + 1 - i.succ.val = k - i.val := by
        have : i.succ.val = i.val + 1 := rfl; omega0
      rw [hSub]; rfl

/-- **Integral domain property of `AscPoly K` over any `[ExplicitField K]`**:
if `p * q` is identically zero, then either `p` or `q` is identically zero. -/
theorem ascPoly_domain {K : Type*} [ExplicitField K] [DecidableEq K] :
    (p q : AscPoly K) → ascIsZero (ascMul p q) → ascIsZero p ∨ ascIsZero q
  | [], _, _ => Or.inl (fun _ h => nomatch h)
  | a :: as, q, hZero => by
      by_cases ha : a = 0
      · have hTailZero : ascIsZero (ascMul as q) := by
          apply (ascIsZero_iff_coeff _).mpr
          intro k
          have hCk := (ascIsZero_iff_coeff _).mp hZero (k + 1)
          rw [ascMul, ascAdd_coeff, ascScale_coeff, ha, zero_mul, zero_add] at hCk
          exact hCk
        rcases ascPoly_domain as q hTailZero with hAs | hQ
        · left; intro y hy
          cases hy with
          | head => exact ha
          | tail _ hy' => exact hAs y hy'
        · exact Or.inr hQ
      · right
        apply (ascIsZero_iff_coeff q).mpr
        have hStrong : ∀ m k : Nat, k < m → ascCoeff q k = 0 := by
          intro m
          induction m with
          | zero => intro _ hk; omega0
          | succ m ih =>
              intro k hk
              have hCk := (ascIsZero_iff_coeff _).mp hZero k
              rw [ascMul_coeff (a :: as) q k, sumFin_succ] at hCk
              have hRestZero : (sumFin fun i : Fin k =>
                  ascCoeff (a :: as) i.succ.val * ascCoeff q (k - i.succ.val)) = 0 := by
                have hZ : ∀ {n : Nat} (f : Fin n → K), (∀ i, f i = 0) → sumFin f = 0 := by
                  intro n f hf
                  induction n with
                  | zero => rfl
                  | succ n ih' => rw [sumFin_succ, hf 0, ih' (fun i => f i.succ) (fun i => hf i.succ), zero_add]
                apply hZ; intro i
                have hLt : k - i.succ.val < m := by
                  have : i.succ.val = i.val + 1 := rfl; omega0
                rw [ih (k - i.succ.val) hLt, mul_zero]
              change a * ascCoeff q k + (sumFin fun i : Fin k =>
                ascCoeff (a :: as) i.succ.val * ascCoeff q (k - i.succ.val)) = 0 at hCk
              rw [hRestZero, add_zero] at hCk
              have hInv := ExplicitField.mul_inv_cancel a ha
              calc ascCoeff q k = (a * a⁻¹) * ascCoeff q k := by rw [hInv, one_mul]
                _ = a⁻¹ * (a * ascCoeff q k) := by ring1
                _ = 0 := by rw [hCk, mul_zero]
        intro k
        exact hStrong (k + 1) k (Nat.lt_succ_self k)

/-- If a finite product of polynomials in `AscPoly K` is zero (with `1 ≠ 0`), one of the factors is zero. -/
theorem ascPoly_prod_isZero_mem {K : Type*} [ExplicitField K] [DecidableEq K]
    (hOneNeZero : (1 : K) ≠ 0) :
    (ps : List (AscPoly K)) → ascIsZero (ascProd ps) → ∃ p ∈ ps, ascIsZero p
  | [], h0 => False.elim (hOneNeZero (h0 1 List.mem_cons_self))
  | p :: ps, h0 => by
      rcases ascPoly_domain p (ascProd ps) h0 with hp | hps
      · exact ⟨p, List.mem_cons_self, hp⟩
      · obtain ⟨q, hqMem, hq0⟩ := ascPoly_prod_isZero_mem hOneNeZero ps hps
        exact ⟨q, List.mem_cons_of_mem p hqMem, hq0⟩

/-- Lift a map `φ : R → S` coefficientwise to `AscPoly R → AscPoly S`. -/
def ascMap {R S : Type*} (φ : R → S) (p : AscPoly R) : AscPoly S :=
  List.map φ p

private theorem ascMap_add {R S : Type*} [Add R] [Add S] (φ : R → S)
    (hAdd : ∀ a b, φ (a + b) = φ a + φ b) :
    (p q : AscPoly R) → ascMap φ (ascAdd p q) = ascAdd (ascMap φ p) (ascMap φ q)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | a :: as, b :: bs => by
      change φ (a + b) :: ascMap φ (ascAdd as bs) =
        (φ a + φ b) :: ascAdd (ascMap φ as) (ascMap φ bs)
      rw [hAdd, ascMap_add φ hAdd as bs]

private theorem ascMap_scale {R S : Type*} [Mul R] [Mul S] (φ : R → S)
    (hMul : ∀ a b, φ (a * b) = φ a * φ b) (c : R) :
    (p : AscPoly R) → ascMap φ (ascScale c p) = ascScale (φ c) (ascMap φ p)
  | [] => rfl
  | a :: as => by
      change φ (c * a) :: ascMap φ (ascScale c as) =
        (φ c * φ a) :: ascScale (φ c) (ascMap φ as)
      rw [hMul, ascMap_scale φ hMul c as]

private theorem ascMap_mul {R S : Type*} [CommRing R] [CommRing S] (φ : R → S)
    (hZero : φ 0 = 0) (hAdd : ∀ a b, φ (a + b) = φ a + φ b) (hMul : ∀ a b, φ (a * b) = φ a * φ b) :
    (p q : AscPoly R) → ascMap φ (ascMul p q) = ascMul (ascMap φ p) (ascMap φ q)
  | [], _ => rfl
  | a :: as, bs => by
      change ascMap φ (ascAdd (ascScale a bs) (0 :: ascMul as bs)) =
        ascAdd (ascScale (φ a) (ascMap φ bs)) (0 :: ascMul (ascMap φ as) (ascMap φ bs))
      rw [ascMap_add φ hAdd, ascMap_scale φ hMul]
      change ascAdd _ (φ 0 :: ascMap φ (ascMul as bs)) = _
      rw [hZero, ascMap_mul φ hZero hAdd hMul as bs]

/-- Add two lists of ascending polynomials entrywise. -/
def addAscLists {R : Type*} [Add R] : List (AscPoly R) → List (AscPoly R) → List (AscPoly R)
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => ascAdd x y :: addAscLists xs ys

/-- Finite product `∏_{i} (T - a_i)` in `T` as a list of coefficients in `AscPoly R` (ascending in `T`). -/
def monicLinearProd {R : Type*} [CommRing R] : List (AscPoly R) → List (AscPoly R)
  | [] => [[1]]
  | a :: as =>
      let rest := monicLinearProd as
      addAscLists (rest.map (ascMul (ascNeg a))) ([] :: rest)

/-- Evaluate a polynomial in `T` (coefficients in `AscPoly R`, ascending in `T`) at `t : AscPoly R`. -/
def evalAscT {R : Type*} [CommRing R] : List (AscPoly R) → AscPoly R → AscPoly R
  | [], _ => []
  | c :: cs, t => ascAdd c (ascMul t (evalAscT cs t))

/-- Coefficientwise equivalence of ascending polynomials `p ≈ q` (`∀ k, ascCoeff p k = ascCoeff q k`). -/
def ascEquiv {R : Type*} [Zero R] (p q : AscPoly R) : Prop :=
  ∀ k : Nat, ascCoeff p k = ascCoeff q k

private theorem ascEquiv_refl {R : Type*} [Zero R] (p : AscPoly R) : ascEquiv p p :=
  fun _ => rfl

private theorem ascEquiv_trans {R : Type*} [Zero R] {p q r : AscPoly R}
    (h1 : ascEquiv p q) (h2 : ascEquiv q r) : ascEquiv p r :=
  fun k => (h1 k).trans (h2 k)

private theorem ascEquiv_add {R : Type*} [CommRing R] {p1 p2 q1 q2 : AscPoly R}
    (hp : ascEquiv p1 p2) (hq : ascEquiv q1 q2) :
    ascEquiv (ascAdd p1 q1) (ascAdd p2 q2) := fun k => by
  rw [ascAdd_coeff, ascAdd_coeff, hp k, hq k]

private theorem ascEquiv_mul {R : Type*} [CommRing R] {p1 p2 q1 q2 : AscPoly R}
    (hp : ascEquiv p1 p2) (hq : ascEquiv q1 q2) :
    ascEquiv (ascMul p1 q1) (ascMul p2 q2) := fun k => by
  rw [ascMul_coeff, ascMul_coeff]
  apply sumFin_congr; intro i
  rw [hp i.val, hq (k - i.val)]

private theorem ascMul_comm {R : Type*} [CommRing R] (p q : AscPoly R) :
    ascEquiv (ascMul p q) (ascMul q p) := fun k => by
  rw [ascMul_coeff, ascMul_coeff]
  have hRev : ∀ (m : Nat) (f : Fin (m + 1) → R),
      sumFin f = sumFin (fun i : Fin (m + 1) => f ⟨m - i.val, by omega0⟩) := by
    intro m
    induction m with
    | zero => intro f; rw [sumFin_succ, sumFin_succ]; rfl
    | succ m ih =>
        intro f
        have hCast : ∀ {n : Nat} (g : Fin (n + 1) → R),
            sumFin g = sumFin (fun i : Fin n => g i.castSucc) + g ⟨n, Nat.lt_succ_self n⟩ := by
          intro n
          induction n with
          | zero => intro g; rw [sumFin_succ]; change g 0 + 0 = 0 + g 0; ring1
          | succ n ih' =>
              intro g
              rw [sumFin_succ g, sumFin_succ (fun i : Fin (n + 1) => g i.castSucc)]
              have hR := ih' (fun i : Fin (n + 1) => g i.succ)
              have hM : sumFin (fun i : Fin n => g i.castSucc.succ) =
                  sumFin (fun i : Fin n => g i.succ.castSucc) := sumFin_congr fun _ => rfl
              have hLast : g (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)).succ =
                  g ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ := rfl
              change g 0 + sumFin (fun i : Fin (n + 1) => g i.succ) =
                (g 0 + sumFin (fun i : Fin n => g i.succ.castSucc)) + g ⟨n + 1, Nat.lt_succ_self (n + 1)⟩
              rw [hR, hM, hLast]; ring1
        rw [sumFin_succ f, hCast (fun i : Fin (m + 2) => f ⟨m + 1 - i.val, by omega0⟩)]
        have hTail := ih (fun i : Fin (m + 1) => f i.succ)
        rw [hTail]
        have hCon : sumFin (fun i : Fin (m + 1) => f (⟨m - i.val, by omega0⟩ : Fin (m + 1)).succ) =
            sumFin (fun i : Fin (m + 1) => f ⟨m + 1 - i.castSucc.val, by omega0⟩) := by
          apply sumFin_congr; intro i
          congr 1; apply Fin.ext
          change m - i.val + 1 = m + 1 - i.val; omega0
        have h0 : f ⟨m + 1 - (m + 1), by omega0⟩ = f 0 := by
          congr 1; apply Fin.ext; change m + 1 - (m + 1) = 0; omega0
        rw [hCon, h0, add_comm]
  rw [hRev k]
  apply sumFin_congr; intro i
  have hSub : k - (k - i.val) = i.val := by omega0
  change ascCoeff p (k - i.val) * ascCoeff q (k - (k - i.val)) = ascCoeff q i.val * ascCoeff p (k - i.val)
  rw [hSub, mul_comm]

private theorem ascMul_add_left {R : Type*} [CommRing R] (a b c : AscPoly R) :
    ascEquiv (ascMul a (ascAdd b c)) (ascAdd (ascMul a b) (ascMul a c)) := fun k => by
  rw [ascMul_coeff, ascAdd_coeff, ascMul_coeff, ascMul_coeff]
  have hSAdd : ∀ {m : Nat} (f g : Fin m → R),
      sumFin (fun i => f i + g i) = sumFin f + sumFin g := by
    intro m f g
    induction m with
    | zero => change (0 : R) = 0 + 0; ring1
    | succ m ih => rw [sumFin_succ, sumFin_succ, sumFin_succ, ih]; ring1
  rw [← hSAdd]
  apply sumFin_congr; intro i
  rw [ascAdd_coeff, mul_add]

private theorem ascMul_assoc {R : Type*} [CommRing R] (a b c : AscPoly R) :
    ascEquiv (ascMul (ascMul a b) c) (ascMul a (ascMul b c)) := by
  induction a with
  | nil => intro _; rfl
  | cons x xs ih =>
      intro k
      have hScaleMul : ∀ (r : R) (u v : AscPoly R),
          ascEquiv (ascMul (ascScale r u) v) (ascScale r (ascMul u v)) := by
        intro r u v j
        rw [ascMul_coeff, ascScale_coeff, ascMul_coeff]
        have hSM : ∀ {m : Nat} (f : Fin m → R), r * sumFin f = sumFin fun i => r * f i := by
          intro m f
          induction m with
          | zero => exact mul_zero r
          | succ m ih' => rw [sumFin_succ, sumFin_succ, mul_add, ih']
        rw [hSM]
        apply sumFin_congr; intro i
        rw [ascScale_coeff, mul_assoc]
      have hShiftMul : ∀ (u v : AscPoly R),
          ascEquiv (ascMul (0 :: u) v) (0 :: ascMul u v) := by
        intro u v j
        rw [ascMul, ascAdd_coeff, ascScale_coeff, zero_mul, zero_add]
      have hAddMul : ∀ (u1 u2 v : AscPoly R),
          ascEquiv (ascMul (ascAdd u1 u2) v) (ascAdd (ascMul u1 v) (ascMul u2 v)) := fun u1 u2 v j => by
        rw [ascMul_comm (ascAdd u1 u2) v j, ascMul_add_left v u1 u2 j,
          ascAdd_coeff, ascAdd_coeff, ascMul_comm v u1 j, ascMul_comm v u2 j]
      calc ascCoeff (ascMul (ascMul (x :: xs) b) c) k
          = ascCoeff (ascMul (ascAdd (ascScale x b) (0 :: ascMul xs b)) c) k := rfl
        _ = ascCoeff (ascAdd (ascMul (ascScale x b) c) (ascMul (0 :: ascMul xs b) c)) k :=
            hAddMul _ _ _ k
        _ = ascCoeff (ascAdd (ascScale x (ascMul b c)) (0 :: ascMul (ascMul xs b) c)) k :=
            ascEquiv_add (hScaleMul x b c) (hShiftMul _ c) k
        _ = ascCoeff (ascAdd (ascScale x (ascMul b c)) (0 :: ascMul xs (ascMul b c))) k := by
            rw [ascAdd_coeff, ascAdd_coeff]
            congr 1
            cases k with
            | zero => rfl
            | succ k => exact ih k

/-- Evaluating `monicLinearProd as` at `t` equals `∏_{a ∈ as} (t - a)` coefficientwise in `AscPoly R`. -/
theorem evalAscT_monicLinearProd {R : Type*} [CommRing R] :
    (as : List (AscPoly R)) → (t : AscPoly R) →
      ascEquiv (evalAscT (monicLinearProd as) t)
        (ascProd (as.map fun a => ascAdd t (ascNeg a)))
  | [], t => fun k => by
      change ascCoeff (ascAdd [1] (ascMul t [])) k = ascCoeff ([1] : AscPoly R) k
      rw [ascAdd_coeff, ascMul_comm t [] k]
      change ascCoeff ([1] : AscPoly R) k + 0 = ascCoeff ([1] : AscPoly R) k
      rw [add_zero]
  | a :: as, t => by
      have ih := evalAscT_monicLinearProd as t
      have hAddEval : ∀ (xs ys : List (AscPoly R)),
          ascEquiv (evalAscT (addAscLists xs ys) t)
            (ascAdd (evalAscT xs t) (evalAscT ys t)) := by
        intro xs
        induction xs with
        | nil =>
            intro ys k
            change ascCoeff (evalAscT ys t) k = ascCoeff (ascAdd [] (evalAscT ys t)) k
            rfl
        | cons x xs ihx =>
            intro ys
            cases ys with
            | nil =>
                intro k
                change ascCoeff (evalAscT (x :: xs) t) k = ascCoeff (ascAdd (evalAscT (x :: xs) t) []) k
                rw [ascAdd_coeff]; change _ = _ + 0; rw [add_zero]
            | cons y ys =>
                intro k
                change ascCoeff (ascAdd (ascAdd x y) (ascMul t (evalAscT (addAscLists xs ys) t))) k =
                  ascCoeff (ascAdd (ascAdd x (ascMul t (evalAscT xs t)))
                    (ascAdd y (ascMul t (evalAscT ys t)))) k
                rw [ascAdd_coeff, ascAdd_coeff, ascAdd_coeff, ascAdd_coeff, ascAdd_coeff]
                rw [ascEquiv_mul (ascEquiv_refl t) (ihx ys) k, ascMul_add_left t _ _ k, ascAdd_coeff]
                ring1
      have hMapEval : ∀ (u : AscPoly R) (xs : List (AscPoly R)),
          ascEquiv (evalAscT (xs.map (ascMul u)) t) (ascMul u (evalAscT xs t)) := by
        intro u xs
        induction xs with
        | nil =>
            intro k
            change (0 : R) = ascCoeff (ascMul u []) k
            rw [ascMul_comm u [] k]; rfl
        | cons x xs ihx =>
            intro k
            change ascCoeff (ascAdd (ascMul u x) (ascMul t (evalAscT (xs.map (ascMul u)) t))) k =
              ascCoeff (ascMul u (ascAdd x (ascMul t (evalAscT xs t)))) k
            rw [ascMul_add_left u _ _ k, ascAdd_coeff, ascAdd_coeff]
            congr 1
            calc ascCoeff (ascMul t (evalAscT (xs.map (ascMul u)) t)) k
                = ascCoeff (ascMul t (ascMul u (evalAscT xs t))) k :=
                  ascEquiv_mul (ascEquiv_refl t) ihx k
              _ = ascCoeff (ascMul (ascMul t u) (evalAscT xs t)) k :=
                  (ascMul_assoc t u _ k).symm
              _ = ascCoeff (ascMul (ascMul u t) (evalAscT xs t)) k :=
                  ascEquiv_mul (ascMul_comm t u) (ascEquiv_refl _) k
              _ = ascCoeff (ascMul u (ascMul t (evalAscT xs t))) k :=
                  ascMul_assoc u t _ k
      intro k
      change ascCoeff (evalAscT (addAscLists
          ((monicLinearProd as).map (ascMul (ascNeg a))) ([] :: monicLinearProd as)) t) k =
        ascCoeff (ascMul (ascAdd t (ascNeg a))
          (ascProd (as.map fun b => ascAdd t (ascNeg b)))) k
      rw [hAddEval _ _ k, ascAdd_coeff, hMapEval _ _ k]
      have hShift : ascCoeff (evalAscT ([] :: monicLinearProd as) t) k =
          ascCoeff (ascMul t (evalAscT (monicLinearProd as) t)) k := rfl
      rw [hShift]
      have hDist : ascCoeff (ascMul (ascAdd t (ascNeg a)) (evalAscT (monicLinearProd as) t)) k =
          ascCoeff (ascMul (ascNeg a) (evalAscT (monicLinearProd as) t)) k +
            ascCoeff (ascMul t (evalAscT (monicLinearProd as) t)) k := by
        rw [ascMul_comm (ascAdd t (ascNeg a)) _ k,
          ascMul_add_left _ t (ascNeg a) k, ascAdd_coeff,
          ascMul_comm _ t k, ascMul_comm _ (ascNeg a) k, add_comm]
      rw [← hDist]
      exact ascEquiv_mul (ascEquiv_refl _) ih k

-- Small reusable list helpers (top-level to avoid local universe-polymorphic `have` issues)
private theorem list_map_length {α β : Type*} (f : α → β) : (l : List α) → (l.map f).length = l.length
  | [] => rfl
  | _ :: xs => congrArg Nat.succ (list_map_length f xs)

private theorem list_map_ofFn {α β : Type*} {m : Nat} (f : Fin m → α) (φ : α → β) :
    (List.ofFn f).map φ = List.ofFn (fun i => φ (f i)) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [ofFn_succ, ofFn_succ, List.map_cons, ih (fun i => f i.succ)]

private theorem list_ofFn_congr {α : Type*} {m : Nat} (f1 f2 : Fin m → α) (h : ∀ i, f1 i = f2 i) :
    List.ofFn f1 = List.ofFn f2 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [ofFn_succ, ofFn_succ, h 0, ih _ _ (fun i => h i.succ)]

private theorem list_ofFn_nodup {α : Type*} {m : Nat} (f : Fin m → α) (hInj : ∀ i j, f i = f j → i = j) :
    (List.ofFn f).Nodup := by
  induction m with
  | zero => exact List.nodup_nil
  | succ m ih =>
      rw [ofFn_succ]
      refine List.Pairwise.cons (fun y hy hEq => ?_)
        (ih (fun i => f i.succ) (fun i j he =>
          Fin.ext (Nat.succ.inj (congrArg Fin.val (hInj i.succ j.succ he)))))
      obtain ⟨j, hj⟩ := mem_ofFn.mp hy
      exact Nat.noConfusion (congrArg Fin.val (hInj 0 j.succ (hEq.trans hj.symm)))

private theorem list_getD_map_asc {α : Type*} (f : AscPoly α → AscPoly α) :
    (l : List (AscPoly α)) → (idx : Nat) →
      (l.map f).getD idx [] = if idx < l.length then f (l.getD idx []) else []
  | [], idx => by
      change [] = if idx < 0 then f [] else []
      rw [ite_eq_right (Nat.not_lt_zero idx)]
  | x :: xs, 0 => by
      change f x = if 0 < xs.length + 1 then f x else []
      rw [ite_eq_left (Nat.zero_lt_succ _)]
  | _ :: xs, idx + 1 => by
      change (xs.map f).getD idx [] = if idx + 1 < xs.length + 1 then f (xs.getD idx []) else []
      rw [list_getD_map_asc f xs idx]
      by_cases h : idx < xs.length
      · rw [ite_eq_left h, ite_eq_left (Nat.succ_lt_succ h)]
      · rw [ite_eq_right h, ite_eq_right (by omega0)]

private theorem ascCoeff_ofFn {α : Type*} [Zero α] {m : Nat} (f : Fin m → α) (k : Nat) :
    ascCoeff (List.ofFn f) k = if hk : k < m then f ⟨k, hk⟩ else 0 := by
  induction m generalizing k with
  | zero =>
      change (0 : α) = if hk : k < 0 then f ⟨k, hk⟩ else 0
      rw [dite_eq_right (Nat.not_lt_zero k)]
  | succ m ih =>
      rw [ofFn_succ]
      cases k with
      | zero =>
          change f 0 = if hk : 0 < m + 1 then f ⟨0, hk⟩ else 0
          rw [dite_eq_left (Nat.zero_lt_succ m)]; rfl
      | succ k =>
          change ascCoeff (List.ofFn fun i : Fin m => f i.succ) k =
            if hk : k + 1 < m + 1 then f ⟨k + 1, hk⟩ else 0
          rw [ih (fun i => f i.succ) k]
          by_cases hk : k < m
          · rw [dite_eq_left hk, dite_eq_left (Nat.succ_lt_succ hk)]; rfl
          · have hk' : ¬(k + 1 < m + 1) := by omega0
            rw [dite_eq_right hk, dite_eq_right hk']

private theorem mem_append_left {α : Type*} {x : α} : (a b : List α) → x ∈ a → x ∈ a ++ b
  | [], _, hx => nomatch hx
  | _ :: a, b, hx => by
      cases hx with
      | head => exact List.mem_cons_self
      | tail _ hx' => exact List.mem_cons_of_mem _ (mem_append_left a b hx')

private theorem mem_append_right {α : Type*} {x : α} : (a b : List α) → x ∈ b → x ∈ a ++ b
  | [], _, hx => hx
  | _ :: a, b, hx => List.mem_cons_of_mem _ (mem_append_right a b hx)

private theorem mem_append_elim {α : Type*} {x : α} : (a b : List α) → x ∈ a ++ b → x ∈ a ∨ x ∈ b
  | [], _, hx => Or.inr hx
  | _ :: a, b, hx => by
      cases hx with
      | head => exact Or.inl List.mem_cons_self
      | tail _ hx' =>
          rcases mem_append_elim a b hx' with ha | hb
          · exact Or.inl (List.mem_cons_of_mem _ ha)
          · exact Or.inr hb

private theorem list_mem_map_intro {α β : Type*} (f : α → β) {x : α} :
    (l : List α) → x ∈ l → f x ∈ l.map f
  | [], hx => nomatch hx
  | _ :: l, hx => by
      cases hx with
      | head => exact List.mem_cons_self
      | tail _ hx' => exact List.mem_cons_of_mem _ (list_mem_map_intro f l hx')

private theorem list_mem_map_elim {α β : Type*} (f : α → β) {y : β} :
    (l : List α) → y ∈ l.map f → ∃ x ∈ l, f x = y
  | [], hy => nomatch hy
  | a :: l, hy => by
      cases hy with
      | head => exact ⟨a, List.mem_cons_self, rfl⟩
      | tail _ hy' =>
          obtain ⟨x, hx, hfx⟩ := list_mem_map_elim f l hy'
          exact ⟨x, List.mem_cons_of_mem a hx, hfx⟩

private theorem list_perm_map {α β : Type*} (f : α → β) {l1 l2 : List α}
    (h : List.Perm l1 l2) : List.Perm (l1.map f) (l2.map f) := by
  induction h with
  | nil => exact List.Perm.nil
  | cons a _ ih => exact List.Perm.cons (f a) ih
  | swap a b l => exact List.Perm.swap (f a) (f b) (l.map f)
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem nodup_remove_mid {α : Type*} {x : α} :
    (a b : List α) → (a ++ x :: b).Nodup → x ∉ a ++ b ∧ (a ++ b).Nodup
  | [], b, h => by
      cases h with
      | cons hHead hTail =>
          exact ⟨fun hx => hHead x hx rfl, hTail⟩
  | y :: a, b, h => by
      cases h with
      | cons hHead hTail =>
          have ⟨hNotMid, hNodAB⟩ := nodup_remove_mid a b hTail
          have hyNeX : y ≠ x := fun hEq => hHead x (mem_append_right a (x :: b) List.mem_cons_self) hEq
          refine ⟨fun hx => ?_, List.Pairwise.cons (fun z hz => ?_) hNodAB⟩
          · cases hx with
            | head => exact hyNeX rfl
            | tail _ hx' => exact hNotMid hx'
          · exact hHead z (by
              rcases mem_append_elim a b hz with hza | hzb
              · exact mem_append_left a (x :: b) hza
              · exact mem_append_right a (x :: b) (List.mem_cons_of_mem x hzb))

private theorem list_perm_of_nodup_mem {α : Type*} [DecidableEq α] :
    (l1 l2 : List α) → l1.Nodup → l2.Nodup → (∀ x, x ∈ l1 ↔ x ∈ l2) → List.Perm l1 l2
  | [], l2, _, _, hMem => by
      cases l2 with
      | nil => exact List.Perm.nil
      | cons y _ => exact False.elim (List.not_mem_nil ((hMem y).mpr List.mem_cons_self))
  | x :: xs, l2, hN1, hN2, hMem => by
      have hxMem : x ∈ l2 := (hMem x).mp List.mem_cons_self
      have hSplit : ∀ {l : List α}, x ∈ l → ∃ a b : List α, l = a ++ x :: b := by
        intro l hx
        induction l with
        | nil => nomatch hx
        | cons y ys ihl =>
            cases hx with
            | head => exact ⟨[], ys, rfl⟩
            | tail _ hx' =>
                obtain ⟨a, b, hab⟩ := ihl hx'
                exact ⟨y :: a, b, by rw [hab]; rfl⟩
      have hMoveGen : ∀ (u v : List α), List.Perm (x :: (u ++ v)) (u ++ x :: v) := by
        intro u v
        induction u with
        | nil => exact List.Perm.refl _
        | cons y ys iha =>
            exact (List.Perm.swap y x (ys ++ v)).trans (List.Perm.cons y iha)
      obtain ⟨a, b, rfl⟩ := hSplit hxMem
      have hMove : List.Perm (x :: (a ++ b)) (a ++ x :: b) := hMoveGen a b
      have ⟨hNotInXs, hN1'⟩ : x ∉ xs ∧ xs.Nodup := by
        cases hN1 with
        | cons hH hT => exact ⟨fun hx => hH x hx rfl, hT⟩
      have ⟨hNotInAB, hN2'⟩ := nodup_remove_mid a b hN2
      have hMem' : ∀ y, y ∈ xs ↔ y ∈ a ++ b := by
        intro y
        constructor
        · intro hy
          have hNe : y ≠ x := fun hEq => hNotInXs (hEq ▸ hy)
          rcases mem_append_elim a (x :: b) ((hMem y).mp (List.mem_cons_of_mem x hy)) with hya | hyxb
          · exact mem_append_left a b hya
          · cases hyxb with
            | head => exact False.elim (hNe rfl)
            | tail _ hyb => exact mem_append_right a b hyb
        · intro hy
          have hNe : y ≠ x := fun hEq => hNotInAB (hEq ▸ hy)
          have hyIn : y ∈ a ++ x :: b := by
            rcases mem_append_elim a b hy with hya | hyb
            · exact mem_append_left a (x :: b) hya
            · exact mem_append_right a (x :: b) (List.mem_cons_of_mem x hyb)
          cases (hMem y).mpr hyIn with
          | head => exact False.elim (hNe rfl)
          | tail _ hy' => exact hy'
      exact (List.Perm.cons x (list_perm_of_nodup_mem xs (a ++ b) hN1' hN2' hMem')).trans hMove

set_option genInjectivity false in
/-- Closure laws for a `p`-integral subring of a finite algebraic extension `L / ℚ`. -/
structure IntegralSubring {N : Nat} (L : FinFieldExt Rational N) where
  /-- Predicate picking out the `p`-integral subring of `L`. -/
  IsInt : AlgElem L.toFinAlgebra → Prop
  /-- Zero is `p`-integral. -/
  zero_int : IsInt 0
  /-- One is `p`-integral. -/
  one_int : IsInt 1
  /-- Addition preserves `p`-integrality. -/
  add_int : ∀ {x y}, IsInt x → IsInt y → IsInt (x + y)
  /-- Negation preserves `p`-integrality. -/
  neg_int : ∀ {x}, IsInt x → IsInt (-x)
  /-- Multiplication preserves `p`-integrality. -/
  mul_int : ∀ {x y}, IsInt x → IsInt y → IsInt (x * y)

set_option genInjectivity false in
/-- Ring-homomorphism and proof-irrelevance laws for a reduction map on `subring`. -/
structure ReductionHomLaws {F : Type*} [ExplicitField F] [DecidableEq F]
    {N D : Nat} {L : FinFieldExt Rational N} {E : FinFieldExt F D}
    (subring : IntegralSubring L)
    (red : (x : AlgElem L.toFinAlgebra) → subring.IsInt x → AlgElem E.toFinAlgebra) : Prop where
  /-- Reduction maps zero to zero. -/
  red_zero : red 0 subring.zero_int = 0
  /-- Reduction maps one to one. -/
  red_one : red 1 subring.one_int = 1
  /-- Reduction preserves addition. -/
  red_add : ∀ {x y} (hx : subring.IsInt x) (hy : subring.IsInt y),
    red (x + y) (subring.add_int hx hy) = red x hx + red y hy
  /-- Reduction preserves negation. -/
  red_neg : ∀ {x} (hx : subring.IsInt x), red (-x) (subring.neg_int hx) = -(red x hx)
  /-- Reduction preserves multiplication. -/
  red_mul : ∀ {x y} (hx : subring.IsInt x) (hy : subring.IsInt y),
    red (x * y) (subring.mul_int hx hy) = red x hx * red y hy
  /-- Reduction is proof-irrelevant in the integrality witness. -/
  red_irrel : ∀ {x} (h1 h2 : subring.IsInt x), red x h1 = red x h2

set_option genInjectivity false in
/-- Integral reduction of a Galois splitting field `(L, G)` with roots `roots : Fin n → L`
modulo a prime `p` into a finite characteristic-`p` field `E : FinFieldExt F D`
over a prime field `F` (`(p : F) = 0`, `∀ c : F, c^p = c`). -/
structure IntegralReduction {F : Type*} [ExplicitField F] [DecidableEq F]
    {N n D : Nat} (L : FinFieldExt Rational N) (G : AutoGroup L)
    (roots : Fin n → AlgElem L.toFinAlgebra)
    (E : FinFieldExt F D) where
  /-- The `p`-integral subring of `L` with its ring-closure laws. -/
  subring : IntegralSubring L
  /-- Every splitting root is `p`-integral. -/
  root_int : ∀ i : Fin n, subring.IsInt (roots i)
  /-- Reduction ring homomorphism from the `p`-integral subring into the finite field `E`. -/
  red : (x : AlgElem L.toFinAlgebra) → subring.IsInt x → AlgElem E.toFinAlgebra
  /-- Ring-homomorphism and proof-irrelevance laws for `red`. -/
  hom : ReductionHomLaws subring red
  /-- Every `p`-integral rational scalar reduces into the prime subfield `F ⊆ E` (hence is fixed by Frobenius). -/
  red_scalar_in_prime : ∀ (q : Rational) (hq : subring.IsInt (AlgElem.scalar q)),
    ∃ c : F, red (AlgElem.scalar q) hq = AlgElem.scalar c
  /-- The reduced roots are pairwise distinct in `E` (equivalently `f mod p` is squarefree). -/
  red_roots_inj : ∀ i j : Fin n, red (roots i) (root_int i) = red (roots j) (root_int j) → i = j

private theorem red_eq_of_eq {F : Type*} [ExplicitField F] [DecidableEq F]
    {N n D : Nat} {L : FinFieldExt Rational N} {G : AutoGroup L}
    {roots : Fin n → AlgElem L.toFinAlgebra} {E : FinFieldExt F D}
    (R : IntegralReduction L G roots E) {x y : AlgElem L.toFinAlgebra}
    (hxy : x = y) (hx : R.subring.IsInt x) (hy : R.subring.IsInt y) :
    R.red x hx = R.red y hy := by
  subst hxy
  exact R.hom.red_irrel hx hy

/-- **Constructive Finite Dedekind Frobenius-Lift Theorem**:
Let `(L, G)` be a finite Galois extension over `ℚ` acting on `n` roots `roots : Fin n → L`
by permutations `perm : Fin G.order → Permutation n`, and let `R` be an `IntegralReduction`
modulo a prime `p` into a finite characteristic-`p` field `E : FinFieldExt F D`.
Then there exists an element `σ ∈ G` whose root permutation `perm σ` equals the Frobenius
automorphism `x ↦ x^p` on the reduced roots in `E`! -/
theorem dedekind_frobenius_lift {F : Type*} [ExplicitField F] [DecidableEq F]
    {N n D p : Nat} (hp : Purelib.NumberTheory.Prime p)
    (hChar : (p : F) = 0) (hFrobF : ∀ c : F, c ^ p = c)
    {L : FinFieldExt Rational N} {G : AutoGroup L} (hGal : G.IsGalois)
    (roots : Fin n → AlgElem L.toFinAlgebra)
    (perm : Fin G.order → Permutation n)
    (hAct : ∀ (g : Fin G.order) (i : Fin n), (G.aut g).toFun (roots i) = roots ((perm g).forward i))
    {E : FinFieldExt F D}
    (R : IntegralReduction L G roots E) :
    ∃ σ : Fin G.order,
      ∀ i : Fin n,
        (R.red (roots i) (R.root_int i)) ^ p = R.red (roots ((perm σ).forward i)) (R.root_int _) := by
  let AL (g : Fin G.order) : AscPoly (AlgElem L.toFinAlgebra) :=
    List.ofFn fun i : Fin n => roots ((perm g).forward i)
  let AE (g : Fin G.order) : AscPoly (AlgElem E.toFinAlgebra) :=
    List.ofFn fun i : Fin n => R.red (roots ((perm g).forward i)) (R.root_int _)
  let idRootsE : AscPoly (AlgElem E.toFinAlgebra) :=
    List.ofFn fun i : Fin n => R.red (roots i) (R.root_int i)
  let frobRootsE : AscPoly (AlgElem E.toFinAlgebra) :=
    List.ofFn fun i : Fin n => (R.red (roots i) (R.root_int i)) ^ p
  let gs : List (Fin G.order) := List.ofFn fun g : Fin G.order => g
  let QL : List (AscPoly (AlgElem L.toFinAlgebra)) := monicLinearProd (gs.map AL)
  let QE : List (AscPoly (AlgElem E.toFinAlgebra)) := monicLinearProd (gs.map AE)
  let RedC (u : AscPoly (AlgElem L.toFinAlgebra)) (uE : AscPoly (AlgElem E.toFinAlgebra)) : Prop :=
    ∀ k : Nat, ∃ h : R.subring.IsInt (ascCoeff u k), R.red (ascCoeff u k) h = ascCoeff uE k
  have hRedAdd : ∀ {u1 u2 : AscPoly (AlgElem L.toFinAlgebra)} {e1 e2 : AscPoly (AlgElem E.toFinAlgebra)},
      RedC u1 e1 → RedC u2 e2 → RedC (ascAdd u1 u2) (ascAdd e1 e2) := by
    intro u1 u2 e1 e2 h1 h2 k
    obtain ⟨hu1, he1⟩ := h1 k
    obtain ⟨hu2, he2⟩ := h2 k
    rw [ascAdd_coeff, ascAdd_coeff]
    exact ⟨R.subring.add_int hu1 hu2, (R.hom.red_add hu1 hu2).trans (by rw [he1, he2])⟩
  have hRedNeg : ∀ {u : AscPoly (AlgElem L.toFinAlgebra)} {e : AscPoly (AlgElem E.toFinAlgebra)},
      RedC u e → RedC (ascNeg u) (ascNeg e) := by
    intro u e h k
    obtain ⟨hu, he⟩ := h k
    rw [ascNeg_coeff, ascNeg_coeff]
    exact ⟨R.subring.neg_int hu, (R.hom.red_neg hu).trans (by rw [he])⟩
  have hRedMul : ∀ {u1 u2 : AscPoly (AlgElem L.toFinAlgebra)} {e1 e2 : AscPoly (AlgElem E.toFinAlgebra)},
      RedC u1 e1 → RedC u2 e2 → RedC (ascMul u1 u2) (ascMul e1 e2) := by
    intro u1 u2 e1 e2 h1 h2 k
    rw [ascMul_coeff, ascMul_coeff]
    have hSumRed : ∀ {m : Nat} (f : Fin m → AlgElem L.toFinAlgebra) (g : Fin m → AlgElem E.toFinAlgebra),
        (∀ i, ∃ h : R.subring.IsInt (f i), R.red (f i) h = g i) →
        ∃ h : R.subring.IsInt (sumFin f), R.red (sumFin f) h = sumFin g := by
      intro m
      induction m with
      | zero => intro _ _ _; exact ⟨R.subring.zero_int, R.hom.red_zero⟩
      | succ m ih =>
          intro f g hfg
          obtain ⟨h0, he0⟩ := hfg 0
          obtain ⟨ht, het⟩ := ih (fun i => f i.succ) (fun i => g i.succ) (fun i => hfg i.succ)
          rw [sumFin_succ, sumFin_succ]
          exact ⟨R.subring.add_int h0 ht, (R.hom.red_add h0 ht).trans (by rw [he0, het])⟩
    apply hSumRed
    intro i
    obtain ⟨ha, hea⟩ := h1 i.val
    obtain ⟨hb, heb⟩ := h2 (k - i.val)
    exact ⟨R.subring.mul_int ha hb, (R.hom.red_mul ha hb).trans (by rw [hea, heb])⟩
  have hRedAL : ∀ g : Fin G.order, RedC (AL g) (AE g) := by
    intro g k
    dsimp only [AL, AE]
    rw [ascCoeff_ofFn, ascCoeff_ofFn]
    by_cases hk : k < n
    · rw [dite_eq_left hk, dite_eq_left hk]
      exact ⟨R.root_int _, rfl⟩
    · rw [dite_eq_right hk, dite_eq_right hk]
      exact ⟨R.subring.zero_int, R.hom.red_zero⟩
  have hRedProd : ∀ (ls : List (Fin G.order)),
      (monicLinearProd (ls.map AL)).length = (monicLinearProd (ls.map AE)).length ∧
      ∀ idx : Nat, RedC ((monicLinearProd (ls.map AL)).getD idx [])
        ((monicLinearProd (ls.map AE)).getD idx []) := by
    intro ls
    have hGetDAdd : ∀ (xs ys : List (AscPoly (AlgElem L.toFinAlgebra)))
        (xsE ysE : List (AscPoly (AlgElem E.toFinAlgebra))),
        xs.length = xsE.length → ys.length = ysE.length →
        (∀ idx, RedC (xs.getD idx []) (xsE.getD idx [])) →
        (∀ idx, RedC (ys.getD idx []) (ysE.getD idx [])) →
        (addAscLists xs ys).length = (addAscLists xsE ysE).length ∧
        ∀ idx, RedC ((addAscLists xs ys).getD idx []) ((addAscLists xsE ysE).getD idx []) := by
      intro xs
      induction xs with
      | nil =>
          intro ys xsE ysE hLx hLy _ hY
          cases xsE with
          | nil => exact ⟨hLy, hY⟩
          | cons _ _ => exact Nat.noConfusion hLx
      | cons x xs ih =>
          intro ys xsE ysE hLx hLy hX hY
          cases xsE with
          | nil => exact Nat.noConfusion hLx
          | cons xE xsE =>
              cases ys with
              | nil =>
                  cases ysE with
                  | nil => exact ⟨hLx, hX⟩
                  | cons _ _ => exact Nat.noConfusion hLy
              | cons y ys =>
                  cases ysE with
                  | nil => exact Nat.noConfusion hLy
                  | cons yE ysE =>
                      have hRec := ih ys xsE ysE (Nat.succ.inj hLx) (Nat.succ.inj hLy)
                        (fun i => hX (i + 1)) (fun i => hY (i + 1))
                      refine ⟨congrArg Nat.succ hRec.1, ?_⟩
                      intro idx
                      cases idx with
                      | zero => exact hRedAdd (hX 0) (hY 0)
                      | succ idx => exact hRec.2 idx
    induction ls with
    | nil =>
        refine ⟨rfl, fun idx => ?_⟩
        cases idx with
        | zero =>
            intro k
            cases k with
            | zero => exact ⟨R.subring.one_int, R.hom.red_one⟩
            | succ _ => exact ⟨R.subring.zero_int, R.hom.red_zero⟩
        | succ _ => intro _; exact ⟨R.subring.zero_int, R.hom.red_zero⟩
    | cons g ls ih =>
        apply hGetDAdd
        · rw [list_map_length, list_map_length, ih.1]
        · exact congrArg Nat.succ ih.1
        · intro idx
          rw [list_getD_map_asc, list_getD_map_asc, ih.1]
          by_cases h : idx < (monicLinearProd (ls.map AE)).length
          · rw [ite_eq_left h, ite_eq_left h]
            exact hRedMul (hRedNeg (hRedAL g)) (ih.2 idx)
          · rw [ite_eq_right h, ite_eq_right h]
            intro _; exact ⟨R.subring.zero_int, R.hom.red_zero⟩
        · intro idx
          cases idx with
          | zero => intro _; exact ⟨R.subring.zero_int, R.hom.red_zero⟩
          | succ idx => exact ih.2 idx
  have hRootsInj : ∀ i j : Fin n, roots i = roots j → i = j := fun i j hij =>
    R.red_roots_inj i j (red_eq_of_eq R hij (R.root_int i) (R.root_int j))
  have hPermMul : ∀ (h g : Fin G.order) (i : Fin n),
      (perm (G.mul h g)).forward i = (perm h).forward ((perm g).forward i) := by
    intro h g i
    apply hRootsInj
    rw [← hAct (G.mul h g) i, ← hAct h ((perm g).forward i), ← hAct g i, G.aut_mul h g (roots i)]
  have hGetDAdd : ∀ (xs ys : List (AscPoly (AlgElem L.toFinAlgebra))) (j : Nat),
      ascEquiv ((addAscLists xs ys).getD j []) (ascAdd (xs.getD j []) (ys.getD j [])) := by
    intro xs
    induction xs with
    | nil => intro _ _; exact ascEquiv_refl _
    | cons x xs ih =>
        intro ys j
        cases ys with
        | nil =>
            intro k
            change ascCoeff ((x :: xs).getD j []) k = ascCoeff (ascAdd ((x :: xs).getD j []) []) k
            rw [ascAdd_coeff]; change _ = _ + 0; rw [add_zero]
        | cons y ys =>
            cases j with
            | zero => exact ascEquiv_refl _
            | succ j => exact ih ys j
  have hGetDMap : ∀ (u : AscPoly (AlgElem L.toFinAlgebra))
      (xs : List (AscPoly (AlgElem L.toFinAlgebra))) (j : Nat),
      ascEquiv ((xs.map (ascMul u)).getD j []) (ascMul u (xs.getD j [])) := by
    intro u xs
    induction xs with
    | nil =>
        intro _ k
        change (0 : AlgElem L.toFinAlgebra) = ascCoeff (ascMul u []) k
        rw [ascMul_comm u [] k]; rfl
    | cons x xs ih =>
        intro j
        cases j with
        | zero => exact ascEquiv_refl _
        | succ j => exact ih j
  have hSwapProd : ∀ (a b : AscPoly (AlgElem L.toFinAlgebra))
      (rest : List (AscPoly (AlgElem L.toFinAlgebra))) (idx : Nat),
      ascEquiv ((monicLinearProd (a :: b :: rest)).getD idx [])
        ((monicLinearProd (b :: a :: rest)).getD idx []) := by
    intro a b rest idx
    let P := monicLinearProd rest
    have hExpand : ∀ (u v : AscPoly (AlgElem L.toFinAlgebra)) (j : Nat) (k : Nat),
        ascCoeff ((monicLinearProd (u :: v :: rest)).getD j []) k =
          ascCoeff (ascMul (ascNeg u) (ascMul (ascNeg v) (P.getD j []))) k +
          (match j with
           | 0 => 0
           | j' + 1 =>
               ascCoeff (ascMul (ascNeg u) (P.getD j' [])) k +
               ascCoeff (ascMul (ascNeg v) (P.getD j' [])) k +
               (match j' with | 0 => 0 | j'' + 1 => ascCoeff (P.getD j'' []) k)) := by
      intro u v j k
      change ascCoeff ((addAscLists
          ((monicLinearProd (v :: rest)).map (ascMul (ascNeg u)))
          ([] :: monicLinearProd (v :: rest))).getD j []) k = _
      rw [hGetDAdd _ _ j k, ascAdd_coeff, hGetDMap _ _ j k]
      have hStep1 : ∀ m, ascEquiv ((monicLinearProd (v :: rest)).getD m [])
          (ascAdd (ascMul (ascNeg v) (P.getD m [])) (([] :: P).getD m [])) := fun m =>
        ascEquiv_trans (hGetDAdd _ _ m) (ascEquiv_add (hGetDMap _ _ m) (ascEquiv_refl _))
      rw [ascEquiv_mul (ascEquiv_refl _) (hStep1 j) k, ascMul_add_left _ _ _ k, ascAdd_coeff]
      cases j with
      | zero =>
          have h0 : ascCoeff (ascMul (ascNeg u) []) k = 0 := by rw [ascMul_comm _ [] k]; rfl
          change _ + ascCoeff (ascMul (ascNeg u) []) k + 0 = _ + 0
          rw [h0, add_zero, add_zero]
      | succ j' =>
          change _ + ascCoeff (ascMul (ascNeg u) (P.getD j' [])) k +
            ascCoeff ((monicLinearProd (v :: rest)).getD j' []) k = _
          rw [hStep1 j' k, ascAdd_coeff]
          cases j' with
          | zero => change _ + _ + (_ + 0) = _ + (_ + _ + 0); ring1
          | succ j'' =>
              change _ + _ + (_ + ascCoeff (P.getD j'' []) k) = _ + (_ + _ + ascCoeff (P.getD j'' []) k)
              ring1
    intro k
    rw [hExpand a b idx k, hExpand b a idx k]
    have hComm2 : ascCoeff (ascMul (ascNeg a) (ascMul (ascNeg b) (P.getD idx []))) k =
        ascCoeff (ascMul (ascNeg b) (ascMul (ascNeg a) (P.getD idx []))) k := by
      calc ascCoeff (ascMul (ascNeg a) (ascMul (ascNeg b) (P.getD idx []))) k
          = ascCoeff (ascMul (ascMul (ascNeg a) (ascNeg b)) (P.getD idx [])) k := (ascMul_assoc _ _ _ k).symm
        _ = ascCoeff (ascMul (ascMul (ascNeg b) (ascNeg a)) (P.getD idx [])) k :=
            ascEquiv_mul (ascMul_comm _ _) (ascEquiv_refl _) k
        _ = ascCoeff (ascMul (ascNeg b) (ascMul (ascNeg a) (P.getD idx []))) k := ascMul_assoc _ _ _ k
    rw [hComm2]
    cases idx with
    | zero => rfl
    | succ _ => ring1
  have hPermProd : ∀ {l1 l2 : List (AscPoly (AlgElem L.toFinAlgebra))},
      List.Perm l1 l2 → ∀ idx : Nat,
        ascEquiv ((monicLinearProd l1).getD idx []) ((monicLinearProd l2).getD idx []) := by
    intro l1 l2 hP
    induction hP with
    | nil => intro _ _; rfl
    | cons a _ ih =>
        intro idx
        refine ascEquiv_trans (hGetDAdd _ _ idx) ?_
        refine ascEquiv_trans ?_ (fun k => (hGetDAdd _ _ idx k).symm)
        apply ascEquiv_add
        · refine ascEquiv_trans (hGetDMap _ _ idx) ?_
          refine ascEquiv_trans (ascEquiv_mul (ascEquiv_refl _) (ih idx)) ?_
          exact fun k => (hGetDMap _ _ idx k).symm
        · cases idx with
          | zero => exact ascEquiv_refl _
          | succ idx => exact ih idx
    | swap a b l => intro idx; exact hSwapProd b a l idx
    | trans _ _ ih1 ih2 => intro idx; exact ascEquiv_trans (ih1 idx) (ih2 idx)
  have hGsPerm : ∀ h : Fin G.order, List.Perm (gs.map (G.mul h)) gs := by
    intro h
    have hInj : ∀ g1 g2 : Fin G.order, G.mul h g1 = G.mul h g2 → g1 = g2 := fun g1 g2 hEq => by
      calc g1 = G.mul (G.inv h) (G.mul h g1) := by rw [← G.mul_assoc, G.inv_mul, G.id_mul]
        _ = G.mul (G.inv h) (G.mul h g2) := by rw [hEq]
        _ = g2 := by rw [← G.mul_assoc, G.inv_mul, G.id_mul]
    have hNodup1 : (gs.map (G.mul h)).Nodup := by
      dsimp only [gs]
      rw [list_map_ofFn]
      exact list_ofFn_nodup (fun g => G.mul h g) hInj
    have hNodup2 : gs.Nodup := list_ofFn_nodup (fun g : Fin G.order => g) (fun _ _ hEq => hEq)
    apply list_perm_of_nodup_mem _ _ hNodup1 hNodup2
    intro g
    constructor
    · intro _; exact mem_ofFn.mpr ⟨g, rfl⟩
    · intro _
      have hInvG : G.mul h (G.mul (G.inv h) g) = g := by rw [← G.mul_assoc, G.mul_inv, G.id_mul]
      rw [← hInvG]
      exact list_mem_map_intro (G.mul h) gs (mem_ofFn.mpr ⟨_, rfl⟩)
  have hMapAutProd : ∀ (h : Fin G.order) (ls : List (AscPoly (AlgElem L.toFinAlgebra))) (idx : Nat) (k : Nat),
      (G.aut h).toFun (ascCoeff ((monicLinearProd ls).getD idx []) k) =
        ascCoeff ((monicLinearProd (ls.map (ascMap (G.aut h).toFun))).getD idx []) k := by
    intro h ls
    have hMapC : ∀ (u : AscPoly (AlgElem L.toFinAlgebra)) (k : Nat),
        (G.aut h).toFun (ascCoeff u k) = ascCoeff (ascMap (G.aut h).toFun u) k := by
      intro u
      induction u with
      | nil => intro _; exact (G.aut h).map_zero
      | cons a as ih => intro k; cases k with | zero => rfl | succ k => exact ih k
    have hAddMap : ∀ (xs ys : List (AscPoly (AlgElem L.toFinAlgebra))),
        (addAscLists xs ys).map (ascMap (G.aut h).toFun) =
          addAscLists (xs.map (ascMap (G.aut h).toFun)) (ys.map (ascMap (G.aut h).toFun)) := by
      intro xs
      induction xs with
      | nil => intro _; rfl
      | cons x xs ih =>
          intro ys
          cases ys with
          | nil => rfl
          | cons y ys =>
              change ascMap (G.aut h).toFun (ascAdd x y) ::
                  (addAscLists xs ys).map (ascMap (G.aut h).toFun) = _
              rw [ascMap_add _ (G.aut h).map_add, ih ys]; rfl
    have hFull : (monicLinearProd ls).map (ascMap (G.aut h).toFun) =
        monicLinearProd (ls.map (ascMap (G.aut h).toFun)) := by
      induction ls with
      | nil =>
          change [[(G.aut h).toFun 1]] = [[1]]
          rw [(G.aut h).map_one]
      | cons a as ih =>
          change (addAscLists
            ((monicLinearProd as).map (ascMul (ascNeg a))) ([] :: monicLinearProd as)).map
              (ascMap (G.aut h).toFun) =
            addAscLists
              ((monicLinearProd (as.map (ascMap (G.aut h).toFun))).map
                (ascMul (ascNeg (ascMap (G.aut h).toFun a))))
              ([] :: monicLinearProd (as.map (ascMap (G.aut h).toFun)))
          rw [hAddMap]
          have hNegM : ascMap (G.aut h).toFun (ascNeg a) = ascNeg (ascMap (G.aut h).toFun a) := by
            induction a with
            | nil => rfl
            | cons c cs ihc =>
                change (G.aut h).toFun (-c) :: ascMap (G.aut h).toFun (ascNeg cs) =
                  -((G.aut h).toFun c) :: ascNeg (ascMap (G.aut h).toFun cs)
                rw [(G.aut h).map_neg, ihc]
          have hL : ((monicLinearProd as).map (ascMul (ascNeg a))).map (ascMap (G.aut h).toFun) =
              ((monicLinearProd as).map (ascMap (G.aut h).toFun)).map
                (ascMul (ascNeg (ascMap (G.aut h).toFun a))) := by
            induction monicLinearProd as with
            | nil => rfl
            | cons x xs ihx =>
                change ascMap (G.aut h).toFun (ascMul (ascNeg a) x) :: _ = _
                rw [ascMap_mul _ (G.aut h).map_zero (G.aut h).map_add (G.aut h).map_mul, hNegM, ihx]; rfl
          rw [hL, ← ih]; rfl
    intro idx k
    rw [hMapC, ← hFull]
    have hGetM : ∀ (l : List (AscPoly (AlgElem L.toFinAlgebra))) (j : Nat),
        ascMap (G.aut h).toFun (l.getD j []) = (l.map (ascMap (G.aut h).toFun)).getD j [] := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons x xs ih => intro j; cases j with | zero => rfl | succ j => exact ih j
    rw [hGetM]
  have hQEFrobFixed : ∀ (idx k : Nat),
      (ascCoeff (QE.getD idx []) k) ^ p = ascCoeff (QE.getD idx []) k := by
    intro idx k
    obtain ⟨hInt, hRed⟩ := (hRedProd gs).2 idx k
    have hFixed : ∀ h : Fin G.order,
        (G.aut h).toFun (ascCoeff (QL.getD idx []) k) = ascCoeff (QL.getD idx []) k := by
      intro h
      rw [hMapAutProd h (gs.map AL) idx k]
      have hMapAL : (gs.map AL).map (ascMap (G.aut h).toFun) = (gs.map (G.mul h)).map AL := by
        have hSingle : ∀ g : Fin G.order, ascMap (G.aut h).toFun (AL g) = AL (G.mul h g) := by
          intro g
          dsimp only [AL, ascMap]
          rw [list_map_ofFn]
          apply list_ofFn_congr; intro i
          rw [hAct h ((perm g).forward i), hPermMul h g i]
        induction gs with
        | nil => rfl
        | cons g gs' ih =>
            change ascMap (G.aut h).toFun (AL g) :: _ = AL (G.mul h g) :: _
            rw [hSingle g, ih]
      rw [hMapAL]
      exact hPermProd (list_perm_map AL (hGsPerm h)) idx k
    obtain ⟨q, hq⟩ := hGal (ascCoeff (QL.getD idx []) k) hFixed
    have hIntQ : R.subring.IsInt (AlgElem.scalar q) := hq ▸ hInt
    obtain ⟨c, hc⟩ := R.red_scalar_in_prime q hIntQ
    have hEqC : ascCoeff (QE.getD idx []) k = AlgElem.scalar c :=
      hRed.symm.trans ((red_eq_of_eq R hq hInt hIntQ).trans hc)
    rw [hEqC]
    exact frob_scalar hFrobF c
  have hEvalIdZero : ascIsZero (evalAscT QE idRootsE) := by
    apply (ascIsZero_iff_coeff _).mpr
    intro k
    rw [evalAscT_monicLinearProd (gs.map AE) idRootsE k]
    have hIdMem : G.id ∈ gs := mem_ofFn.mpr ⟨G.id, rfl⟩
    have hFactorZero : ascIsZero (ascAdd idRootsE (ascNeg (AE G.id))) := by
      apply (ascIsZero_iff_coeff _).mpr
      intro j
      rw [ascAdd_coeff, ascNeg_coeff]
      have hAEId : AE G.id = idRootsE := by
        dsimp only [AE, idRootsE]
        have hPermId : ∀ i : Fin n, (perm G.id).forward i = i := fun i =>
          hRootsInj _ _ ((hAct G.id i).symm.trans (G.aut_id (roots i)))
        apply list_ofFn_congr; intro i
        exact red_eq_of_eq R (congrArg roots (hPermId i)) (R.root_int _) (R.root_int i)
      rw [hAEId]; ring1
    have hProdZero : ∀ (ps : List (AscPoly (AlgElem E.toFinAlgebra))),
        (∃ p ∈ ps, ascIsZero p) → ascIsZero (ascProd ps) := by
      intro ps
      induction ps with
      | nil => intro ⟨_, hm, _⟩; nomatch hm
      | cons p ps ih =>
          intro ⟨q, hqM, hq0⟩
          apply (ascIsZero_iff_coeff _).mpr
          intro m
          rw [ascProd, ascMul_coeff]
          have hZ : ∀ {r : Nat} (f : Fin r → AlgElem E.toFinAlgebra), (∀ i, f i = 0) → sumFin f = 0 := by
            intro r f hf
            induction r with
            | zero => rfl
            | succ r ih' => rw [sumFin_succ, hf 0, ih' (fun i => f i.succ) (fun i => hf i.succ), zero_add]
          apply hZ; intro i
          cases hqM with
          | head => rw [(ascIsZero_iff_coeff p).mp hq0 i.val, zero_mul]
          | tail _ hqM' =>
              have hRest := ih ⟨q, hqM', hq0⟩
              rw [(ascIsZero_iff_coeff _).mp hRest (m - i.val), mul_zero]
    have hZ := hProdZero ((gs.map AE).map fun a => ascAdd idRootsE (ascNeg a))
      ⟨ascAdd idRootsE (ascNeg (AE G.id)),
        list_mem_map_intro (fun a => ascAdd idRootsE (ascNeg a)) (gs.map AE)
          (list_mem_map_intro AE gs hIdMem),
        hFactorZero⟩
    exact (ascIsZero_iff_coeff _).mp hZ k
  have hFrobEval : ∀ (qs : List (AscPoly (AlgElem E.toFinAlgebra)))
      (t : AscPoly (AlgElem E.toFinAlgebra)),
      (∀ idx k, (ascCoeff (qs.getD idx []) k) ^ p = ascCoeff (qs.getD idx []) k) →
      ∀ k : Nat, (ascCoeff (evalAscT qs t) k) ^ p = ascCoeff (evalAscT qs (ascMap (· ^ p) t)) k := by
    intro qs
    induction qs with
    | nil =>
        intro _ _ _
        change (0 : AlgElem E.toFinAlgebra) ^ p = 0
        have hP : ∀ m : Nat, 0 < m → (0 : AlgElem E.toFinAlgebra) ^ m = 0 := fun m hm => by
          cases m with
          | zero => cases hm
          | succ _ => rw [pow_succ, mul_zero]
        exact hP p hp.pos
    | cons c cs ih =>
        intro t hFix k
        change (ascCoeff (ascAdd c (ascMul t (evalAscT cs t))) k) ^ p =
          ascCoeff (ascAdd c (ascMul (ascMap (· ^ p) t) (evalAscT cs (ascMap (· ^ p) t)))) k
        have hFix0 : (ascCoeff c k) ^ p = ascCoeff c k := hFix 0 k
        rw [ascAdd_coeff, ascAdd_coeff, alg_add_pow_prime hp hChar, hFix0]
        congr 1
        rw [ascMul_coeff, ascMul_coeff]
        have hSumPow : ∀ {m : Nat} (f : Fin m → AlgElem E.toFinAlgebra),
            (sumFin f) ^ p = sumFin fun i => (f i) ^ p := by
          intro m
          induction m with
          | zero =>
              intro _
              have hP : ∀ r : Nat, 0 < r → (0 : AlgElem E.toFinAlgebra) ^ r = 0 := fun r hr => by
                cases r with
                | zero => cases hr
                | succ _ => rw [pow_succ, mul_zero]
              exact hP p hp.pos
          | succ m ih' =>
              intro f; rw [sumFin_succ, sumFin_succ, alg_add_pow_prime hp hChar, ih']
        rw [hSumPow]
        apply sumFin_congr; intro i
        rw [ring_mul_pow, ih t (fun j => hFix (j + 1)) (k - i.val)]
        have hMapP : ∀ (u : AscPoly (AlgElem E.toFinAlgebra)) (j : Nat),
            (ascCoeff u j) ^ p = ascCoeff (ascMap (· ^ p) u) j := by
          intro u
          induction u with
          | nil =>
              intro _
              have hP : ∀ r : Nat, 0 < r → (0 : AlgElem E.toFinAlgebra) ^ r = 0 := fun r hr => by
                cases r with
                | zero => cases hr
                | succ _ => rw [pow_succ, mul_zero]
              exact hP p hp.pos
          | cons a as iha => intro j; cases j with | zero => rfl | succ j => exact iha j
        rw [hMapP t i.val]
  have hFrobIdMap : ascMap (· ^ p) idRootsE = frobRootsE := by
    dsimp only [ascMap, idRootsE, frobRootsE]
    exact list_map_ofFn _ _
  have hEvalFrobZero : ascIsZero (evalAscT QE frobRootsE) := by
    apply (ascIsZero_iff_coeff _).mpr
    intro k
    rw [← hFrobIdMap, ← hFrobEval QE idRootsE hQEFrobFixed k,
      (ascIsZero_iff_coeff _).mp hEvalIdZero k]
    have hP : ∀ r : Nat, 0 < r → (0 : AlgElem E.toFinAlgebra) ^ r = 0 := fun r hr => by
      cases r with
      | zero => cases hr
      | succ _ => rw [pow_succ, mul_zero]
    exact hP p hp.pos
  have hProdFrobZero : ascIsZero (ascProd ((gs.map AE).map fun a => ascAdd frobRootsE (ascNeg a))) := by
    apply (ascIsZero_iff_coeff _).mpr
    intro k
    rw [← evalAscT_monicLinearProd (gs.map AE) frobRootsE k]
    exact (ascIsZero_iff_coeff _).mp hEvalFrobZero k
  have hOneNzE : (1 : AlgElem E.toFinAlgebra) ≠ 0 := fun h10 =>
    E.one_ne_zero (congrArg AlgElem.val h10)
  obtain ⟨fac, hFacMem, hFacZero⟩ := ascPoly_prod_isZero_mem hOneNzE _ hProdFrobZero
  obtain ⟨a, haMem, rfl⟩ := list_mem_map_elim _ _ hFacMem
  obtain ⟨σ, _, rfl⟩ := list_mem_map_elim _ _ haMem
  refine ⟨σ, fun i => ?_⟩
  have hAtI := (ascIsZero_iff_coeff _).mp hFacZero i.val
  rw [ascAdd_coeff, ascNeg_coeff] at hAtI
  dsimp only [frobRootsE, AE] at hAtI
  rw [ascCoeff_ofFn, ascCoeff_ofFn, dite_eq_left i.isLt, dite_eq_left i.isLt] at hAtI
  calc (R.red (roots i) (R.root_int i)) ^ p
      = ((R.red (roots i) (R.root_int i)) ^ p + -(R.red (roots ((perm σ).forward i)) (R.root_int _))) +
          R.red (roots ((perm σ).forward i)) (R.root_int _) := by ring1
    _ = 0 + R.red (roots ((perm σ).forward i)) (R.root_int _) := by rw [hAtI]
    _ = R.red (roots ((perm σ).forward i)) (R.root_int _) := zero_add _

/-! ## Section 4: Worked mod-`p` Dedekind certificates for flagship quintics -/

/-- `X^5 - X - 1` over `ℤ` (descending coefficients). -/
@[expose] def x5SubXSub1Int : List Int := [1, 0, 0, 0, -1, -1]

/-- `X^5 + 20X + 16` over `ℤ` (descending coefficients, square discriminant `32000^2`). -/
@[expose] def x5Add20XAdd16Int : List Int := [1, 0, 0, 0, 20, 16]

/-- `X^5 - 4X + 2` over `ℤ` (descending coefficients). -/
@[expose] def x5Sub4XAdd2Int : List Int := [1, 0, 0, 0, -4, 2]

/-- Mod-`2` certificate for `X^5 - X - 1`: squarefree with DDF degrees `[2, 3]`
(yielding a `(2, 3)`-cycle in `Gal(X^5 - X - 1)`, whose cube is a transposition). -/
theorem x5_sub_x_sub_1_mod2_ddf :
    isSquarefreeModP prime_two (reducePolyInt prime_two x5SubXSub1Int) = true ∧
    ddfDegrees prime_two (reducePolyInt prime_two x5SubXSub1Int) = [2, 3] :=
  ⟨by decide +kernel, by decide +kernel⟩

/-- Mod-`3` certificate for `X^5 - X - 1`: squarefree and Rabin-irreducible of degree `5`
(yielding a `5`-cycle in `Gal(X^5 - X - 1)`). -/
theorem x5_sub_x_sub_1_mod3_irred :
    isSquarefreeModP prime_three (reducePolyInt prime_three x5SubXSub1Int) = true ∧
    checkRabinIrred prime_three (reducePolyInt prime_three x5SubXSub1Int) = true ∧
    ddfDegrees prime_three (reducePolyInt prime_three x5SubXSub1Int) = [5] :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Discriminant certificate for `X^5 + 20X + 16`: `5^5 * 16^4 + 4^4 * 20^5 = 32000^2` (a square!). -/
theorem x5_add_20x_add_16_disc_square :
    (5 : Int) ^ 5 * 16 ^ 4 + 4 ^ 4 * 20 ^ 5 = 32000 ^ 2 := by
  decide

/-- Mod-`3` and mod-`7` Dedekind certificates for `X^5 + 20X + 16`:
irreducible mod `3` (`5`-cycle) and DDF `[1, 1, 3]` mod `7` (`3`-cycle), certifying `Gal = A_5`. -/
theorem x5_add_20x_add_16_mod3_mod7 :
    isSquarefreeModP prime_three (reducePolyInt prime_three x5Add20XAdd16Int) = true ∧
    checkRabinIrred prime_three (reducePolyInt prime_three x5Add20XAdd16Int) = true ∧
    isSquarefreeModP prime_seven (reducePolyInt prime_seven x5Add20XAdd16Int) = true ∧
    ddfDegrees prime_seven (reducePolyInt prime_seven x5Add20XAdd16Int) = [1, 1, 3] :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Mod-`3` and mod-`7` Dedekind certificates for `X^5 - 4X + 2`:
irreducible mod `3` (`5`-cycle) and DDF `[2, 3]` mod `7` (transposition via cube). -/
theorem x5_sub_4x_add_2_mod3_mod7 :
    isSquarefreeModP prime_three (reducePolyInt prime_three x5Sub4XAdd2Int) = true ∧
    checkRabinIrred prime_three (reducePolyInt prime_three x5Sub4XAdd2Int) = true ∧
    isSquarefreeModP prime_seven (reducePolyInt prime_seven x5Sub4XAdd2Int) = true ∧
    ddfDegrees prime_seven (reducePolyInt prime_seven x5Sub4XAdd2Int) = [2, 3] :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end Purelib.Algebra.Galois

end
