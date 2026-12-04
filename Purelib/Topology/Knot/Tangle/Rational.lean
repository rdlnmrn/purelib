module

public import Purelib.Data.Nat.GCD.Scalar
public import Purelib.LinearAlgebra.Coordinates2.Matrix
public import Purelib.Polynomial.Laurent.Integer
public import Purelib.Topology.Knot.Invariants.Alexander
import Purelib.Data.Int.Arithmetic
import Purelib.Data.Int.Divisibility
import Purelib.Data.Int.Division
import Purelib.Data.Int.Order
import Purelib.Data.Nat.Coprime.Basic
import Purelib.Data.Nat.Divisibility
import Purelib.Data.Nat.GCD.Coprime
import Purelib.Data.Nat.Remainder
import Purelib.Tactic.QuotientFreeOmega

/-!
# Conway rational tangles and Schubert 2-bridge knots

Implements Conway's continued-fraction calculus for rational tangles via unimodular `2 × 2`
integer matrices (`cfMatrix`, `cfFraction`), proving exact determinant `±1` (`cfMatrix_det`),
constructive coprimality (`cfFraction_coprime`), and tangle-algebra fraction laws (`cfTwist`,
`cfReflect`, `cfInvert`, `cfRotate90`).

Also implements Schubert's classification of 2-bridge knots and links `K(p/q)`:
- Schubert equivalence (`schubertEquivalent` with proved reflexivity and symmetry),
- Schubert's exact amphicheirality criterion (`isTwoBridgeAmphicheiral`: `q² ≡ -1 [mod p]`),
- Schubert's exact 2-bridge Alexander polynomial (`twoBridgeAlexanderRaw`, `twoBridgeAlexander`)
  with a general zero-axiom proof of Schubert's determinant theorem
  `evalNegOne (twoBridgeAlexanderRaw p q) = p`,
- Murasugi–Shinohara's exact 2-bridge signature (`twoBridgeSignature`) with a general
  mirror-antisymmetry theorem (`twoBridgeSignatureRaw_neg`), and
- Exact 2-bridge Seifert genus (`twoBridgeGenus`).
-/

namespace Purelib.Topology.Knot.Tangle.Rational

open Purelib.Data.Int
open Purelib.Data.Nat
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.Polynomial.Laurent
open Purelib.Polynomial.Laurent.Integer
open Purelib.Topology.Knot.Invariants.Alexander

public section

/-! ## Local zero-axiom integer ring helpers -/

private theorem int_one_mul (a : Int) : 1 * a = a := by
  rw [Arithmetic.mul_comm, Arithmetic.mul_one]

private theorem int_mul_zero (a : Int) : a * 0 = 0 := by
  rw [Arithmetic.mul_comm, Arithmetic.zero_mul]

private theorem int_add_zero (a : Int) : a + 0 = a := by
  omega0

private theorem int_neg_neg (a : Int) : -(-a) = a := by
  omega0

private theorem int_mul_left_comm (a b c : Int) : a * (b * c) = b * (a * c) := by
  rw [← Arithmetic.mul_assoc, Arithmetic.mul_comm a b, Arithmetic.mul_assoc]

/-! ## Unimodular `2 × 2` matrices and Conway continued fractions -/

/-- Integer `2 × 2` matrix `[[a, b], [c, d]]` encoding a Conway rational tangle. -/
abbrev IntMat2 := Matrix2 Int

/-- Determinant `a * d - b * c` of a `2 × 2` integer matrix. -/
abbrev IntMat2.det (m : IntMat2) : Int :=
  m.determinant

/-- Identity `2 × 2` matrix. -/
@[expose] def IntMat2.id : IntMat2 :=
  ⟨1, 0, 0, 1⟩

/-- Product of two `2 × 2` integer matrices. -/
abbrev IntMat2.mul (x y : IntMat2) : IntMat2 :=
  Matrix2.mul x y

/-- Elementary continued-fraction matrix `[[k, 1], [1, 0]]` of determinant `-1`. -/
@[expose] def twistMat (k : Int) : IntMat2 :=
  ⟨k, 1, 1, 0⟩

/-- Determinantal multiplicativity `det (x * y) = det x * det y`. -/
theorem IntMat2.det_mul (x y : IntMat2) :
    (IntMat2.mul x y).determinant = x.determinant * y.determinant := by
  dsimp only [IntMat2.mul, Matrix2.determinant, Matrix2.mul]
  rw [Arithmetic.add_mul, Arithmetic.add_mul, Arithmetic.mul_add, Arithmetic.mul_add,
      Arithmetic.mul_add, Arithmetic.mul_add, Arithmetic.sub_mul, Arithmetic.mul_sub, Arithmetic.mul_sub]
  have h1 : x.a * y.a * (x.c * y.b) = x.a * y.b * (x.c * y.a) := by
    rw [Arithmetic.mul_assoc, Arithmetic.mul_assoc, int_mul_left_comm y.a x.c y.b,
        Arithmetic.mul_comm y.a y.b, ← int_mul_left_comm y.b x.c y.a]
  have h2 : x.b * y.c * (x.d * y.d) = x.b * y.d * (x.d * y.c) := by
    rw [Arithmetic.mul_assoc, Arithmetic.mul_assoc, int_mul_left_comm y.c x.d y.d,
        Arithmetic.mul_comm y.c y.d, ← int_mul_left_comm y.d x.d y.c]
  have h3 : x.a * y.a * (x.d * y.d) = x.a * x.d * (y.a * y.d) := by
    rw [Arithmetic.mul_assoc, Arithmetic.mul_assoc, int_mul_left_comm y.a x.d y.d]
  have h4 : x.b * y.c * (x.c * y.b) = x.b * x.c * (y.b * y.c) := by
    rw [Arithmetic.mul_assoc, Arithmetic.mul_assoc, int_mul_left_comm y.c x.c y.b,
        Arithmetic.mul_comm y.c y.b]
  have h5 : x.a * y.b * (x.d * y.c) = x.a * x.d * (y.b * y.c) := by
    rw [Arithmetic.mul_assoc, Arithmetic.mul_assoc, int_mul_left_comm y.b x.d y.c]
  have h6 : x.b * y.d * (x.c * y.a) = x.b * x.c * (y.a * y.d) := by
    rw [Arithmetic.mul_assoc, Arithmetic.mul_assoc, int_mul_left_comm y.d x.c y.a,
        Arithmetic.mul_comm y.d y.a]
  omega0

/-- Product of elementary matrices for Conway continued fraction `[a_1, ..., a_k]`. -/
@[expose] def cfMatrix : List Int → IntMat2
  | [] => IntMat2.id
  | k :: rest => IntMat2.mul (twistMat k) (cfMatrix rest)

/-- Conway rational tangle fraction `(p, q)` read from the first column of `cfMatrix cf`. -/
@[expose] def cfFraction (cf : List Int) : Int × Int :=
  let m := cfMatrix cf
  (m.a, m.c)

/-- Every Conway continued-fraction matrix is unimodular with determinant `(-1)^{cf.length}`. -/
theorem cfMatrix_det :
    ∀ cf : List Int, (cfMatrix cf).determinant = if cf.length % 2 = 0 then 1 else -1
  | [] => rfl
  | k :: rest => by
      change (IntMat2.mul (twistMat k) (cfMatrix rest)).determinant =
        if (rest.length + 1) % 2 = 0 then 1 else -1
      rw [IntMat2.det_mul, cfMatrix_det rest]
      have hDet : (twistMat k).determinant = -1 := by
        dsimp only [twistMat, Matrix2.determinant]
        rw [int_mul_zero]
        omega0
      rw [hDet]
      by_cases hEven : rest.length % 2 = 0
      · have hOdd : (rest.length + 1) % 2 ≠ 0 := by omega0
        rw [ite_eq_left hEven, ite_eq_right hOdd]
        rfl
      · have hEven' : (rest.length + 1) % 2 = 0 := by omega0
        rw [ite_eq_right hEven, ite_eq_left hEven']
        rfl

/-- Constructive coprimality: the numerator and denominator of any Conway continued fraction
have `GCD.Scalar.gcd p.natAbs q.natAbs = 1`, certified by the unimodular Bézout determinant. -/
theorem cfFraction_coprime (cf : List Int) :
    GCD.Scalar.gcd (cfFraction cf).1.natAbs (cfFraction cf).2.natAbs = 1 := by
  let m := cfMatrix cf
  have hDet : m.a * m.d - m.b * m.c = if cf.length % 2 = 0 then 1 else -1 := cfMatrix_det cf
  let g := GCD.Scalar.gcd m.a.natAbs m.c.natAbs
  have hDvdPair := GCD.Scalar.gcd_dvd m.a.natAbs m.c.natAbs
  have hGIntA : (g : Int) ∣ m.a := Data.Int.Divisibility.of_natAbs hDvdPair.1
  have hGIntC : (g : Int) ∣ m.c := Data.Int.Divisibility.of_natAbs hDvdPair.2
  rcases hGIntA with ⟨ka, hka⟩
  rcases hGIntC with ⟨kc, hkc⟩
  have hDivDet : (g : Int) ∣ (m.a * m.d - m.b * m.c) := by
    refine ⟨ka * m.d - m.b * kc, ?_⟩
    rw [hka, hkc, Arithmetic.mul_sub, Arithmetic.mul_assoc, int_mul_left_comm (g : Int) m.b kc]
  have hAbsDet : (m.a * m.d - m.b * m.c).natAbs = 1 := by
    rw [hDet]
    by_cases hEven : cf.length % 2 = 0
    · rw [ite_eq_left hEven]; rfl
    · rw [ite_eq_right hEven]; rfl
  have hDivOne : g ∣ 1 := by
    have hDvd := Data.Int.Divisibility.natAbs_dvd_natAbs_of_dvd hDivDet
    rw [hAbsDet] at hDvd
    exact hDvd
  exact Data.Nat.Divisibility.eq_one_of_dvd_one hDivOne

/-! ## Rational tangle algebra (`twist`, `reflect`, `invert`, `rotate90`) -/

/-- Add `n` horizontal twists to a Conway rational tangle (`p / q ↦ (p + n q) / q`). -/
@[expose] def cfTwist (n : Int) : List Int → List Int
  | [] => [n]
  | a :: rest => (a + n) :: rest

/-- Mirror-reflect a rational tangle (`p / q ↦ -p / q`) by negating every twist count. -/
@[expose] def cfReflect : List Int → List Int
  | [] => []
  | a :: rest => (-a) :: cfReflect rest

/-- Invert a rational tangle (`p / q ↦ q / p`) by prepending a `0`-twist. -/
@[expose] def cfInvert (cf : List Int) : List Int :=
  0 :: cf

/-- Rotate a rational tangle by `90°` (`p / q ↦ -q / p`), Conway's fundamental order-2
involution on rational tangles. -/
@[expose] def cfRotate90 (cf : List Int) : List Int :=
  cfInvert (cfReflect cf)

/-- Adding `n` twists to a nonempty continued fraction `a :: rest` translates the Conway
fraction by `+n`: `(p, q) ↦ (p + n q, q)`. -/
theorem cfFraction_twist (n a : Int) (rest : List Int) :
    (cfFraction (cfTwist n (a :: rest))).1 =
      (cfFraction (a :: rest)).1 + n * (cfFraction (a :: rest)).2 ∧
    (cfFraction (cfTwist n (a :: rest))).2 = (cfFraction (a :: rest)).2 := by
  change ((a + n) * (cfMatrix rest).a + 1 * (cfMatrix rest).c =
            (a * (cfMatrix rest).a + 1 * (cfMatrix rest).c) +
              n * (1 * (cfMatrix rest).a + 0 * (cfMatrix rest).c)) ∧
          (1 * (cfMatrix rest).a + 0 * (cfMatrix rest).c =
            1 * (cfMatrix rest).a + 0 * (cfMatrix rest).c)
  constructor
  · rw [Arithmetic.add_mul, int_one_mul, int_one_mul, Arithmetic.zero_mul, int_add_zero]
    omega0
  · rfl

/-- Inversion swaps numerator and denominator: `cfFraction (0 :: cf) = (q, p)`. -/
theorem cfFraction_invert (cf : List Int) :
    cfFraction (cfInvert cf) = ((cfFraction cf).2, (cfFraction cf).1) := by
  change (0 * (cfMatrix cf).a + 1 * (cfMatrix cf).c,
          1 * (cfMatrix cf).a + 0 * (cfMatrix cf).c) =
    ((cfMatrix cf).c, (cfMatrix cf).a)
  rw [Arithmetic.zero_mul, int_one_mul, int_one_mul, Arithmetic.zero_mul,
      Arithmetic.zero_add, int_add_zero]

/-- Matrix sign conjugation law under reflection `cfReflect`. -/
theorem cfMatrix_reflect :
    ∀ cf : List Int,
      let m := cfMatrix cf
      let r := cfMatrix (cfReflect cf)
      if cf.length % 2 = 0 then
        r = ⟨m.a, -m.b, -m.c, m.d⟩
      else
        r = ⟨-m.a, m.b, m.c, -m.d⟩
  | [] => rfl
  | a :: rest => by
      have ih := cfMatrix_reflect rest
      change (if (rest.length + 1) % 2 = 0 then
          IntMat2.mul (twistMat (-a)) (cfMatrix (cfReflect rest)) =
            ⟨(IntMat2.mul (twistMat a) (cfMatrix rest)).a,
             -(IntMat2.mul (twistMat a) (cfMatrix rest)).b,
             -(IntMat2.mul (twistMat a) (cfMatrix rest)).c,
             (IntMat2.mul (twistMat a) (cfMatrix rest)).d⟩
        else
          IntMat2.mul (twistMat (-a)) (cfMatrix (cfReflect rest)) =
            ⟨-(IntMat2.mul (twistMat a) (cfMatrix rest)).a,
             (IntMat2.mul (twistMat a) (cfMatrix rest)).b,
             (IntMat2.mul (twistMat a) (cfMatrix rest)).c,
             -(IntMat2.mul (twistMat a) (cfMatrix rest)).d⟩)
      by_cases hEven : rest.length % 2 = 0
      · have hOdd : (rest.length + 1) % 2 ≠ 0 := by omega0
        rw [ite_eq_left hEven] at ih
        rw [ite_eq_right hOdd, ih]
        dsimp only [IntMat2.mul, Matrix2.mul, twistMat]
        congr 1
        · rw [Arithmetic.neg_mul, int_one_mul]; omega0
        · rw [Arithmetic.neg_mul, Arithmetic.mul_neg, int_neg_neg, int_one_mul]
        · rw [int_one_mul, Arithmetic.zero_mul, Arithmetic.zero_mul]
        · rw [int_one_mul, Arithmetic.zero_mul]; omega0
      · have hEven' : (rest.length + 1) % 2 = 0 := by omega0
        rw [ite_eq_right hEven] at ih
        rw [ite_eq_left hEven', ih]
        dsimp only [IntMat2.mul, Matrix2.mul, twistMat]
        congr 1
        · rw [Arithmetic.neg_mul, Arithmetic.mul_neg, int_neg_neg, int_one_mul]
        · rw [Arithmetic.neg_mul, int_one_mul]; omega0
        · rw [int_one_mul, Arithmetic.zero_mul]; omega0
        · rw [int_one_mul, Arithmetic.zero_mul, Arithmetic.zero_mul]

/-- Reflection negates the rational tangle fraction: `p' * q = -(p * q')`. -/
theorem cfFraction_reflect (cf : List Int) :
    (cfFraction (cfReflect cf)).1 * (cfFraction cf).2 =
      -((cfFraction cf).1 * (cfFraction (cfReflect cf)).2) := by
  have hRef := cfMatrix_reflect cf
  unfold cfFraction
  by_cases hEven : cf.length % 2 = 0
  · rw [ite_eq_left hEven] at hRef
    rw [hRef]
    dsimp only
    rw [Arithmetic.mul_neg, int_neg_neg]
  · rw [ite_eq_right hEven] at hRef
    rw [hRef]
    dsimp only
    rw [Arithmetic.neg_mul]

/-- Euclidean continued-fraction expansion of `p / q` (`q > 0`), fuel-bounded by `fuel`. -/
@[expose] def toContinuedFractionAux : Nat → Int → Int → List Int
  | 0, _, _ => []
  | fuel + 1, p, q =>
      if q ≤ 0 then []
      else
        let a := Int.ediv p q
        let r := Int.emod p q
        if r = 0 then [a]
        else a :: toContinuedFractionAux fuel q r

/-- Compute the canonical positive-tail continued fraction of `p / q` (`q > 0`). -/
@[expose] def toContinuedFraction (p : Int) (q : Nat) : List Int :=
  toContinuedFractionAux (q + 2) p (q : Int)

/-! ## Schubert's classification of 2-bridge knots and links -/

/-- Schubert's equivalence relation on 2-bridge normal parameters `(p, q)`:
`K(p₁/q₁)` and `K(p₂/q₂)` are oriented-isotopic iff `p₁ = p₂ > 0` and either
`q₁ ≡ q₂ [mod p₁]` or `q₁ * q₂ ≡ 1 [mod p₁]`. -/
@[expose] def schubertEquivalent (p₁ q₁ p₂ q₂ : Int) : Prop :=
  p₁ = p₂ ∧ 0 < p₁ ∧ (q₁ % p₁ = q₂ % p₁ ∨ (q₁ * q₂) % p₁ = 1 % p₁)

/-- Decidable executable check for `schubertEquivalent`. -/
@[expose] def isSchubertEquivalent (p₁ q₁ p₂ q₂ : Int) : Bool :=
  decide (p₁ = p₂) && decide (0 < p₁) &&
    (decide (q₁ % p₁ = q₂ % p₁) || decide ((q₁ * q₂) % p₁ = 1 % p₁))

/-- Schubert equivalence is reflexive on positive denominators `p > 0`. -/
theorem schubertEquivalent_refl (p q : Int) (hp : 0 < p) :
    schubertEquivalent p q p q :=
  ⟨rfl, hp, Or.inl rfl⟩

/-- Schubert equivalence is symmetric. -/
theorem schubertEquivalent_symm {p₁ q₁ p₂ q₂ : Int}
    (h : schubertEquivalent p₁ q₁ p₂ q₂) :
    schubertEquivalent p₂ q₂ p₁ q₁ := by
  rcases h with ⟨hP, hPos, hMod⟩
  subst hP
  refine ⟨rfl, hPos, ?_⟩
  rcases hMod with hEq | hInv
  · exact Or.inl hEq.symm
  · exact Or.inr (by rw [Arithmetic.mul_comm]; exact hInv)

/-- Schubert's exact amphicheirality criterion for a 2-bridge knot `K(p/q)` (`p` odd, `gcd(p,q)=1`):
`K(p/q)` is amphicheiral iff `q² ≡ -1 [mod p]` (equivalently `(q * q + 1) % p = 0`). -/
@[expose] def isTwoBridgeAmphicheiral (p q : Int) : Bool :=
  decide (0 < p) && decide (p % 2 = 1) && decide ((q * q + 1) % p = 0)

/-- Normalize any parameter `q` modulo odd `p > 0` to the unique odd representative `q'`
with `-p < q' < p` and `q' ≡ q [mod p]`. -/
@[expose] def schubertOddParam (p : Nat) (q : Int) : Int :=
  if p = 0 then q
  else
    let r := Int.emod q (p : Int)
    if r % 2 = 0 then r - (p : Int) else r

/-! ## Schubert's exact 2-bridge Alexander polynomial, determinant theorem, signature, and genus -/

/-- Schubert sign `ε_k(p, q) = (-1)^{⌊k q / p⌋}` for `1 ≤ k < p`. -/
@[expose] def schubertEps (p : Nat) (q : Int) (k : Nat) : Int :=
  if (Int.ediv ((k : Int) * q) (p : Int)) % 2 = 0 then 1 else -1

/-- Build the raw Schubert Alexander polynomial `∑_{k = 0}^{m - 1} (-1)^k t^{S_k}`
recursively, tracking `k` and partial sum `S_k`. -/
@[expose] def twoBridgeAlexanderAux (p : Nat) (q : Int) :
    Nat → Nat → Int → LaurentInt → LaurentInt
  | 0, _, _, acc => acc
  | rem + 1, k, sumS, acc =>
      let coeffK : Int := if k % 2 = 0 then 1 else -1
      let acc' := Integer.add acc (Integer.monomial coeffK sumS)
      let nextS := sumS + schubertEps p q (k + 1)
      twoBridgeAlexanderAux p q rem (k + 1) nextS acc'

/-- Raw Schubert 2-bridge Alexander polynomial `∑_{k = 0}^{p - 1} (-1)^k t^{S_k}`
(valid directly when `p` is odd and `q` is odd). -/
@[expose] def twoBridgeAlexanderRaw (p : Nat) (q : Int) : LaurentInt :=
  twoBridgeAlexanderAux p q p 0 0 Integer.zero

/-- Symmetrized canonical Alexander polynomial of the 2-bridge knot `K(p/q)` (`p` odd),
matching `Purelib.Topology.Knot.Invariants.Alexander.alexanderSymmetric` on all 2-bridge knots. -/
@[expose] def twoBridgeAlexander (p : Nat) (q : Int) : LaurentInt :=
  normalizeSymmetric (twoBridgeAlexanderRaw p (schubertOddParam p q))

/-- Sum `∑_{j = 1}^{m} schubertEps p q j`. -/
@[expose] def schubertEpsSumAux (p : Nat) (q : Int) : Nat → Int
  | 0 => 0
  | k + 1 => schubertEpsSumAux p q k + schubertEps p q (k + 1)

/-- Raw Murasugi–Shinohara signature `-(∑_{k = 1}^{p - 1} (-1)^{⌊k q / p⌋})` for odd `p, q`. -/
@[expose] def twoBridgeSignatureRaw (p : Nat) (q : Int) : Int :=
  -(schubertEpsSumAux p q (p - 1))

/-- Exact Murasugi–Shinohara signature `σ(K(p/q))` of the 2-bridge knot `K(p/q)` (`p` odd). -/
@[expose] def twoBridgeSignature (p : Nat) (q : Int) : Int :=
  twoBridgeSignatureRaw p (schubertOddParam p q)

/-- Exact Seifert genus of the 2-bridge knot `K(p/q)` (half the Alexander degree span, exact
since every 2-bridge knot is alternating). -/
@[expose] def twoBridgeGenus (p : Nat) (q : Int) : Nat :=
  Integer.span (twoBridgeAlexanderRaw p (schubertOddParam p q)) / 2

/-! ## General constructive proofs: Schubert's determinant theorem & mirror antisymmetry -/

private theorem twoBridgeAlexanderAux_evalNegOne (p : Nat) (q : Int) :
    ∀ (rem k : Nat) (sumS : Int) (acc : LaurentInt),
      ((k : Int) + sumS) % 2 = 0 →
      Integer.evalNegOne (twoBridgeAlexanderAux p q rem k sumS acc) =
        Integer.evalNegOne acc + (rem : Int)
  | 0, _, _, acc, _ => by
      change Integer.evalNegOne acc = Integer.evalNegOne acc + 0
      omega0
  | rem + 1, k, sumS, acc, hPar => by
      change Integer.evalNegOne
        (twoBridgeAlexanderAux p q rem (k + 1) (sumS + schubertEps p q (k + 1))
          (Integer.add acc (Integer.monomial (if k % 2 = 0 then 1 else -1) sumS))) =
        Integer.evalNegOne acc + ((rem + 1 : Nat) : Int)
      have hEps : schubertEps p q (k + 1) = 1 ∨ schubertEps p q (k + 1) = -1 := by
        unfold schubertEps
        by_cases hM : (Int.ediv (((k + 1 : Nat) : Int) * q) (p : Int)) % 2 = 0
        · exact Or.inl (ite_eq_left hM)
        · exact Or.inr (ite_eq_right hM)
      have hNextPar : (((k + 1 : Nat) : Int) + (sumS + schubertEps p q (k + 1))) % 2 = 0 := by
        rcases hEps with h1 | h2
        · rw [h1]; omega0
        · rw [h2]; omega0
      rw [twoBridgeAlexanderAux_evalNegOne p q rem (k + 1) _ _ hNextPar,
          evalNegOne_add, evalNegOne_monomial]
      by_cases hk : k % 2 = 0
      · have hs : sumS % 2 = 0 := by omega0
        rw [ite_eq_left hs, ite_eq_left hk]
        omega0
      · have hs : sumS % 2 ≠ 0 := by omega0
        rw [ite_eq_right hs, ite_eq_right hk]
        omega0

/-- **Schubert's Determinant Theorem (general constructive proof)**: for every `p : Nat` and
every `q : Int`, evaluating the 2-bridge Alexander polynomial `twoBridgeAlexanderRaw p q` at
`t = -1` equals `p` identically. -/
theorem twoBridgeAlexanderRaw_evalNegOne (p : Nat) (q : Int) :
    Integer.evalNegOne (twoBridgeAlexanderRaw p q) = (p : Int) := by
  unfold twoBridgeAlexanderRaw
  have h := twoBridgeAlexanderAux_evalNegOne p q p 0 0 Integer.zero (by decide)
  rw [h]
  change (0 : Int) + (p : Int) = (p : Int)
  omega0

/-- Negating `q` flips `schubertEps p q k` whenever `p > 0` and `p` does not divide `k * q`. -/
theorem schubertEps_neg_of_not_dvd {p : Nat} {q : Int} {k : Nat}
    (hp : 0 < p) (hNotDvd : ¬ ((p : Int) ∣ (k : Int) * q)) :
    schubertEps p (-q) k = -schubertEps p q k := by
  have hDivRel :
      Int.ediv ((k : Int) * (-q)) (p : Int) = -1 - Int.ediv ((k : Int) * q) (p : Int) := by
    have hMul : (k : Int) * (-q) = -((k : Int) * q) := Arithmetic.mul_neg (k : Int) q
    rw [hMul]
    have hLe1 : (p : Int) * Int.ediv ((k : Int) * q) (p : Int) ≤ (k : Int) * q :=
      Data.Int.Division.mul_ediv_self_le ((k : Int) * q) hp
    have hLt1 : (k : Int) * q < (p : Int) * Int.ediv ((k : Int) * q) (p : Int) + (p : Int) :=
      Data.Int.Division.lt_mul_ediv_self_add ((k : Int) * q) hp
    have hStrict1 : (p : Int) * Int.ediv ((k : Int) * q) (p : Int) < (k : Int) * q := by
      have hNe : (p : Int) * Int.ediv ((k : Int) * q) (p : Int) ≠ (k : Int) * q := by
        intro hEq
        exact hNotDvd ⟨Int.ediv ((k : Int) * q) (p : Int), hEq.symm⟩
      omega0
    have hLe2 : (p : Int) * Int.ediv (-((k : Int) * q)) (p : Int) ≤ -((k : Int) * q) :=
      Data.Int.Division.mul_ediv_self_le (-((k : Int) * q)) hp
    have hLt2 :
        -((k : Int) * q) < (p : Int) * Int.ediv (-((k : Int) * q)) (p : Int) + (p : Int) :=
      Data.Int.Division.lt_mul_ediv_self_add (-((k : Int) * q)) hp
    have hSumExpand :
        (p : Int) * (Int.ediv ((k : Int) * q) (p : Int) +
          Int.ediv (-((k : Int) * q)) (p : Int) + 1) =
        (p : Int) * Int.ediv ((k : Int) * q) (p : Int) +
          (p : Int) * Int.ediv (-((k : Int) * q)) (p : Int) + (p : Int) := by
      rw [Arithmetic.mul_add, Arithmetic.mul_add, Arithmetic.mul_one]
    have hBoundLo : -(p : Int) <
        (p : Int) * (Int.ediv ((k : Int) * q) (p : Int) +
          Int.ediv (-((k : Int) * q)) (p : Int) + 1) := by
      rw [hSumExpand]; omega0
    have hBoundHi :
        (p : Int) * (Int.ediv ((k : Int) * q) (p : Int) +
          Int.ediv (-((k : Int) * q)) (p : Int) + 1) < (p : Int) := by
      rw [hSumExpand]; omega0
    have hZeroFactor :
        Int.ediv ((k : Int) * q) (p : Int) +
          Int.ediv (-((k : Int) * q)) (p : Int) + 1 = 0 := by
      let z := Int.ediv ((k : Int) * q) (p : Int) +
        Int.ediv (-((k : Int) * q)) (p : Int) + 1
      have hNotPos : ¬ (1 ≤ z) := by
        intro hGe
        have hP : (p : Int) * 1 ≤ (p : Int) * z :=
          Data.Int.Order.mul_le_mul_of_nonneg_left hGe (by omega0)
        rw [Arithmetic.mul_one] at hP
        dsimp only [z] at hP
        omega0
      have hNotNeg : ¬ (z ≤ -1) := by
        intro hLe
        have hP : (p : Int) * z ≤ (p : Int) * (-1) :=
          Data.Int.Order.mul_le_mul_of_nonneg_left hLe (by omega0)
        rw [Arithmetic.mul_neg, Arithmetic.mul_one] at hP
        dsimp only [z] at hP
        omega0
      omega0
    omega0
  unfold schubertEps
  rw [hDivRel]
  by_cases hM : (Int.ediv ((k : Int) * q) (p : Int)) % 2 = 0
  · have hM2 : (-1 - Int.ediv ((k : Int) * q) (p : Int)) % 2 ≠ 0 := by omega0
    rw [ite_eq_left hM, ite_eq_right hM2]
  · have hM2 : (-1 - Int.ediv ((k : Int) * q) (p : Int)) % 2 = 0 := by omega0
    rw [ite_eq_right hM, ite_eq_left hM2]
    rfl

/-- Negating `q` flips `schubertEps p q k` for every `1 ≤ k < p` when
`GCD.Scalar.gcd p q.natAbs = 1`. -/
theorem schubertEps_neg {p : Nat} {q : Int} {k : Nat}
    (hCop : GCD.Scalar.gcd p q.natAbs = 1) (hk1 : 1 ≤ k) (hk2 : k < p) :
    schubertEps p (-q) k = -schubertEps p q k := by
  have hp : 0 < p := by omega0
  refine schubertEps_neg_of_not_dvd hp ?_
  intro hDvdInt
  have hDvdNat : p ∣ k * q.natAbs := by
    have h1 := Data.Int.Divisibility.natAbs_dvd_natAbs_of_dvd hDvdInt
    rw [Arithmetic.natAbs_mul] at h1
    exact h1
  have hCompOne : (GCD.Extended.compute p q.natAbs).gcd = 1 := by
    rw [← GCD.Scalar.gcd_eq_compute p q.natAbs]
    exact hCop
  have hCert := GCD.Coprime.coprimeCertificateOfGcdOne p q.natAbs hCompOne
  have hDvdK : p ∣ k := hCert.dvd_of_dvd_mul_right hDvdNat
  have hLe : p ≤ k := Data.Nat.Divisibility.le_of_dvd (by omega0) hDvdK
  omega0

private theorem schubertEpsSumAux_neg {p : Nat} {q : Int}
    (hCop : GCD.Scalar.gcd p q.natAbs = 1) :
    ∀ m : Nat, m < p → schubertEpsSumAux p (-q) m = -schubertEpsSumAux p q m
  | 0, _ => rfl
  | k + 1, hk => by
      change schubertEpsSumAux p (-q) k + schubertEps p (-q) (k + 1) =
        -(schubertEpsSumAux p q k + schubertEps p q (k + 1))
      rw [schubertEpsSumAux_neg hCop k (by omega0),
          schubertEps_neg hCop (by omega0) hk]
      omega0

/-- **Mirror antisymmetry of the 2-bridge signature (general constructive proof)**:
for every `p` and coprime `q`, `twoBridgeSignatureRaw p (-q) = -twoBridgeSignatureRaw p q`. -/
theorem twoBridgeSignatureRaw_neg {p : Nat} {q : Int}
    (hCop : GCD.Scalar.gcd p q.natAbs = 1) :
    twoBridgeSignatureRaw p (-q) = -twoBridgeSignatureRaw p q := by
  cases p with
  | zero => rfl
  | succ p' =>
      unfold twoBridgeSignatureRaw
      rw [schubertEpsSumAux_neg hCop (p' + 1 - 1) (by omega0)]

/-! ## Additional rational-tangle and 2-bridge structural theorems -/

private theorem emod_add_mul_left (a k p : Int) (hp : 0 < p) :
    (a + p * k) % p = a % p := by
  cases p with
  | negSucc _ => exact False.elim (by omega0)
  | ofNat pn =>
      change 0 < (pn : Int) at hp
      have hpNat : 0 < pn := by omega0
      have h1 := Data.Int.Division.ediv_add_remNat a hpNat
      have h2 := Data.Int.Division.ediv_add_remNat (a + (pn : Int) * k) hpNat
      have hLt1 := Data.Int.Division.remNat_lt a hpNat
      have hLt2 := Data.Int.Division.remNat_lt (a + (pn : Int) * k) hpNat
      change (a + (pn : Int) * k) % (pn : Int) = a % (pn : Int)
      rw [Data.Int.Division.remNat_cast _ hpNat, Data.Int.Division.remNat_cast _ hpNat]
      apply congrArg Int.ofNat
      have hDiff : (pn : Int) * ((a + (pn : Int) * k) / (pn : Int) -
          a / (pn : Int) - k) =
          (Data.Int.Division.remNat a pn : Int) -
          (Data.Int.Division.remNat (a + (pn : Int) * k) pn : Int) := by
        rw [Arithmetic.mul_sub, Arithmetic.mul_sub]
        omega0
      let qd := (a + (pn : Int) * k) / (pn : Int) - a / (pn : Int) - k
      have hQdZero : qd = 0 := by
        have hNotPos : ¬ (1 ≤ qd) := by
          intro hGe
          have hMul := Data.Int.Order.mul_le_mul_of_nonneg_left hGe (by omega0 : (0 : Int) ≤ pn)
          rw [Arithmetic.mul_one] at hMul
          dsimp only [qd] at hMul
          omega0
        have hNotNeg : ¬ (qd ≤ -1) := by
          intro hLe
          have hMul := Data.Int.Order.mul_le_mul_of_nonneg_left hLe (by omega0 : (0 : Int) ≤ pn)
          rw [Arithmetic.mul_neg, Arithmetic.mul_one] at hMul
          dsimp only [qd] at hMul
          omega0
        omega0
      have hEq0 : (pn : Int) * qd = 0 := by rw [hQdZero, int_mul_zero]
      dsimp only [qd] at hEq0
      omega0

private theorem emod_mul_left_emod (a b p : Int) (hp : 0 < p) :
    ((a % p) * b) % p = (a * b) % p := by
  cases p with
  | negSucc _ => exact False.elim (by omega0)
  | ofNat pn =>
      change 0 < (pn : Int) at hp
      have hpNat : 0 < pn := by omega0
      have hRec := Data.Int.Division.ediv_add_remNat a hpNat
      have hCast := Data.Int.Division.remNat_cast a hpNat
      have hRec' : (pn : Int) * (a / (pn : Int)) + a % (pn : Int) = a := by
        change (pn : Int) * (a / (pn : Int)) + Int.ofNat (Data.Int.Division.remNat a pn) = a at hRec
        rw [← hCast] at hRec
        exact hRec
      have hExp : a * b = (a % (pn : Int)) * b + (pn : Int) * ((a / (pn : Int)) * b) := by
        conv => lhs; rw [← hRec']
        rw [Arithmetic.add_mul, Arithmetic.mul_assoc]
        omega0
      change ((a % (pn : Int)) * b) % (pn : Int) = (a * b) % (pn : Int)
      rw [hExp, emod_add_mul_left _ _ (pn : Int) hp]

private theorem emod_mul_right_emod (a b p : Int) (hp : 0 < p) :
    (a * (b % p)) % p = (a * b) % p := by
  rw [Arithmetic.mul_comm a (b % p), emod_mul_left_emod b a p hp, Arithmetic.mul_comm]

/-- Schubert equivalence is transitive. -/
theorem schubertEquivalent_trans {p₁ q₁ p₂ q₂ p₃ q₃ : Int}
    (h12 : schubertEquivalent p₁ q₁ p₂ q₂) (h23 : schubertEquivalent p₂ q₂ p₃ q₃) :
    schubertEquivalent p₁ q₁ p₃ q₃ := by
  rcases h12 with ⟨hp12, hPos, hM12⟩
  rcases h23 with ⟨hp23, _, hM23⟩
  subst hp12
  subst hp23
  refine ⟨rfl, hPos, ?_⟩
  rcases hM12 with hEq12 | hInv12
  · rcases hM23 with hEq23 | hInv23
    · exact Or.inl (hEq12.trans hEq23)
    · refine Or.inr ?_
      rw [← emod_mul_left_emod q₁ q₃ p₁ hPos, hEq12, emod_mul_left_emod q₂ q₃ p₁ hPos, hInv23]
  · rcases hM23 with hEq23 | hInv23
    · refine Or.inr ?_
      rw [← emod_mul_right_emod q₁ q₃ p₁ hPos, ← hEq23, emod_mul_right_emod q₁ q₂ p₁ hPos, hInv12]
    · refine Or.inl ?_
      have hL : q₁ % p₁ = ((q₁ * q₂) * q₃) % p₁ := by
        calc q₁ % p₁
            = (q₁ * 1) % p₁ := by rw [Arithmetic.mul_one]
          _ = (q₁ * (1 % p₁)) % p₁ := (emod_mul_right_emod q₁ 1 p₁ hPos).symm
          _ = (q₁ * ((q₂ * q₃) % p₁)) % p₁ := by rw [hInv23]
          _ = (q₁ * (q₂ * q₃)) % p₁ := emod_mul_right_emod q₁ (q₂ * q₃) p₁ hPos
          _ = ((q₁ * q₂) * q₃) % p₁ := by rw [Arithmetic.mul_assoc]
      have hR : ((q₁ * q₂) * q₃) % p₁ = q₃ % p₁ := by
        calc ((q₁ * q₂) * q₃) % p₁
            = (((q₁ * q₂) % p₁) * q₃) % p₁ := (emod_mul_left_emod (q₁ * q₂) q₃ p₁ hPos).symm
          _ = ((1 % p₁) * q₃) % p₁ := by rw [hInv12]
          _ = (1 * q₃) % p₁ := emod_mul_left_emod 1 q₃ p₁ hPos
          _ = q₃ % p₁ := by rw [int_one_mul]
      exact hL.trans hR

private theorem bool_and_true {a b : Bool} : (a && b) = true ↔ a = true ∧ b = true := by
  cases a with
  | false => exact ⟨fun h => (by cases h), fun h => (by cases h.1)⟩
  | true =>
      cases b with
      | false => exact ⟨fun h => (by cases h), fun h => (by cases h.2)⟩
      | true => exact ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩

private theorem bool_or_true {a b : Bool} : (a || b) = true ↔ a = true ∨ b = true := by
  cases a with
  | true => exact ⟨fun _ => Or.inl rfl, fun _ => rfl⟩
  | false =>
      cases b with
      | true => exact ⟨fun _ => Or.inr rfl, fun _ => rfl⟩
      | false =>
          exact ⟨fun h => (by cases h), fun h => by cases h with | inl h1 => cases h1 | inr h2 => cases h2⟩

/-- Exact reflection theorem for `isSchubertEquivalent`. -/
theorem isSchubertEquivalent_iff (p₁ q₁ p₂ q₂ : Int) :
    isSchubertEquivalent p₁ q₁ p₂ q₂ = true ↔ schubertEquivalent p₁ q₁ p₂ q₂ := by
  unfold isSchubertEquivalent schubertEquivalent
  constructor
  · intro h
    have ⟨h12, hOr⟩ := bool_and_true.mp h
    have ⟨hP, hPos⟩ := bool_and_true.mp h12
    refine ⟨of_decide_eq_true hP, of_decide_eq_true hPos, ?_⟩
    rcases bool_or_true.mp hOr with hL | hR
    · exact Or.inl (of_decide_eq_true hL)
    · exact Or.inr (of_decide_eq_true hR)
  · rintro ⟨hP, hPos, hOr⟩
    apply bool_and_true.mpr
    refine ⟨bool_and_true.mpr ⟨decide_eq_true hP, decide_eq_true hPos⟩, bool_or_true.mpr ?_⟩
    rcases hOr with hL | hR
    · exact Or.inl (decide_eq_true hL)
    · exact Or.inr (decide_eq_true hR)

/-- `90°` tangle rotation sends `p / q` to `-q / p`: `p' * p = -(q' * q)`. -/
theorem cfFraction_rotate90 (cf : List Int) :
    (cfFraction (cfRotate90 cf)).1 * (cfFraction cf).1 =
      -((cfFraction (cfRotate90 cf)).2 * (cfFraction cf).2) := by
  unfold cfRotate90
  rw [cfFraction_invert]
  dsimp only
  have hRef := cfFraction_reflect cf
  rw [Arithmetic.mul_comm (cfFraction cf).1 (cfFraction (cfReflect cf)).2] at hRef
  omega0

/-- **Schubert's Determinant Theorem for the symmetrized 2-bridge Alexander polynomial**:
`|Δ_{K(p/q)}(-1)| = p` for every `p : Nat` and `q : Int`. -/
theorem twoBridgeAlexander_det (p : Nat) (q : Int) :
    (Integer.evalNegOne (twoBridgeAlexander p q)).natAbs = p := by
  unfold twoBridgeAlexander
  rw [evalNegOne_normalizeSymmetric_natAbs, twoBridgeAlexanderRaw_evalNegOne]
  rfl

private theorem evalOne_addTerms (xs : List (Int × Int)) :
    ∀ ys : List (Int × Int),
      sumList (fun t => t.2) (addTerms xs ys) =
        sumList (fun t => t.2) xs + sumList (fun t => t.2) ys := by
  induction xs with
  | nil =>
      intro ys
      change sumList (fun t => t.2) ys = 0 + sumList (fun t => t.2) ys
      omega0
  | cons x r1 ihX =>
      rcases x with ⟨e1, c1⟩
      intro ys
      induction ys with
      | nil =>
          change sumList (fun t => t.2) ((e1, c1) :: r1) =
            sumList (fun t => t.2) ((e1, c1) :: r1) + 0
          omega0
      | cons y r2 ihY =>
          rcases y with ⟨e2, c2⟩
          change sumList (fun t => t.2) (
            if e1 < e2 then (e1, c1) :: addTerms r1 ((e2, c2) :: r2)
            else if e2 < e1 then (e2, c2) :: addTerms ((e1, c1) :: r1) r2
            else
              let s := c1 + c2
              if s = 0 then addTerms r1 r2 else (e1, s) :: addTerms r1 r2) = _
          cases Int.decLt e1 e2 with
          | isTrue h12 =>
              rw [ite_eq_left h12]
              change c1 + sumList (fun t => t.2) (addTerms r1 ((e2, c2) :: r2)) =
                (c1 + sumList (fun t => t.2) r1) + sumList (fun t => t.2) ((e2, c2) :: r2)
              rw [ihX ((e2, c2) :: r2)]; omega0
          | isFalse h12 =>
              rw [ite_eq_right h12]
              cases Int.decLt e2 e1 with
              | isTrue h21 =>
                  rw [ite_eq_left h21]
                  change c2 + sumList (fun t => t.2) (addTerms ((e1, c1) :: r1) r2) =
                    sumList (fun t => t.2) ((e1, c1) :: r1) + (c2 + sumList (fun t => t.2) r2)
                  rw [ihY]; omega0
              | isFalse h21 =>
                  rw [ite_eq_right h21]
                  dsimp only
                  cases decEq (c1 + c2) 0 with
                  | isTrue hSum =>
                      rw [ite_eq_left hSum]
                      change sumList (fun t => t.2) (addTerms r1 r2) =
                        (c1 + sumList (fun t => t.2) r1) + (c2 + sumList (fun t => t.2) r2)
                      rw [ihX r2]; omega0
                  | isFalse hSum =>
                      rw [ite_eq_right hSum]
                      change (c1 + c2) + sumList (fun t => t.2) (addTerms r1 r2) =
                        (c1 + sumList (fun t => t.2) r1) + (c2 + sumList (fun t => t.2) r2)
                      rw [ihX r2]; omega0

private theorem evalOne_add_local (f g : LaurentInt) :
    Integer.evalOne (Integer.add f g) = Integer.evalOne f + Integer.evalOne g :=
  evalOne_addTerms f.terms g.terms

private theorem evalOne_monomial_local (c e : Int) :
    Integer.evalOne (Integer.monomial c e) = c := by
  unfold Integer.evalOne Integer.monomial
  cases decEq c 0 with
  | isTrue hc => subst hc; rw [dite_eq_left rfl]; rfl
  | isFalse hc => rw [dite_eq_right hc]; change c + 0 = c; omega0

private theorem twoBridgeAlexanderAux_evalOne (p : Nat) (q : Int) :
    ∀ (rem k : Nat) (sumS : Int) (acc : LaurentInt),
      Integer.evalOne (twoBridgeAlexanderAux p q rem k sumS acc) =
        Integer.evalOne acc + (if rem % 2 = 0 then 0 else if k % 2 = 0 then 1 else -1)
  | 0, _, _, acc => by
      change Integer.evalOne acc = Integer.evalOne acc + 0; omega0
  | rem + 1, k, sumS, acc => by
      change Integer.evalOne
        (twoBridgeAlexanderAux p q rem (k + 1) (sumS + schubertEps p q (k + 1))
          (Integer.add acc (Integer.monomial (if k % 2 = 0 then 1 else -1) sumS))) = _
      rw [twoBridgeAlexanderAux_evalOne p q rem (k + 1), evalOne_add_local, evalOne_monomial_local]
      cases decEq (rem % 2) 0 with
      | isTrue hRem =>
          have hRem1 : (rem + 1) % 2 ≠ 0 := by omega0
          rw [ite_eq_left hRem, ite_eq_right hRem1]
          cases decEq (k % 2) 0 with
          | isTrue hk => rw [ite_eq_left hk]; omega0
          | isFalse hk => rw [ite_eq_right hk]; omega0
      | isFalse hRem =>
          have hRem1 : (rem + 1) % 2 = 0 := by omega0
          rw [ite_eq_right hRem, ite_eq_left hRem1]
          cases decEq (k % 2) 0 with
          | isTrue hk =>
              have hk1 : (k + 1) % 2 ≠ 0 := by omega0
              rw [ite_eq_left hk, ite_eq_right hk1]; omega0
          | isFalse hk =>
              have hk1 : (k + 1) % 2 = 0 := by omega0
              rw [ite_eq_right hk, ite_eq_left hk1]; omega0

/-- **Alexander normalization at `t = 1`**: for every odd `p`,
`Integer.evalOne (twoBridgeAlexanderRaw p q) = 1`. -/
theorem twoBridgeAlexanderRaw_evalOne {p : Nat} (hOdd : p % 2 = 1) (q : Int) :
    Integer.evalOne (twoBridgeAlexanderRaw p q) = 1 := by
  unfold twoBridgeAlexanderRaw
  rw [twoBridgeAlexanderAux_evalOne p q p 0 0 Integer.zero]
  have hNe0 : p % 2 ≠ 0 := by omega0
  rw [ite_eq_right hNe0]
  rfl

private theorem schubertEpsSumAux_parity (p : Nat) (q : Int) :
    ∀ m : Nat, schubertEpsSumAux p q m % 2 = (m : Int) % 2
  | 0 => rfl
  | k + 1 => by
      change (schubertEpsSumAux p q k + schubertEps p q (k + 1)) % 2 = ((k + 1 : Nat) : Int) % 2
      have hPrev := schubertEpsSumAux_parity p q k
      have hEps : schubertEps p q (k + 1) = 1 ∨ schubertEps p q (k + 1) = -1 := by
        unfold schubertEps
        cases decEq ((Int.ediv (((k + 1 : Nat) : Int) * q) (p : Int)) % 2) 0 with
        | isTrue h => exact Or.inl (ite_eq_left h)
        | isFalse h => exact Or.inr (ite_eq_right h)
      rcases hEps with h1 | h2
      · rw [h1]; omega0
      · rw [h2]; omega0

/-- Every raw 2-bridge knot signature (`p` odd) is an even integer. -/
theorem twoBridgeSignatureRaw_even {p : Nat} (hOdd : p % 2 = 1) (q : Int) :
    twoBridgeSignatureRaw p q % 2 = 0 := by
  unfold twoBridgeSignatureRaw
  have hPar := schubertEpsSumAux_parity p q (p - 1)
  have hEven : ((p - 1 : Nat) : Int) % 2 = 0 := by omega0
  rw [hEven] at hPar
  omega0

/-- Every 2-bridge knot signature (`p` odd) is an even integer. -/
theorem twoBridgeSignature_even {p : Nat} (hOdd : p % 2 = 1) (q : Int) :
    twoBridgeSignature p q % 2 = 0 :=
  twoBridgeSignatureRaw_even hOdd (schubertOddParam p q)

private theorem schubertOddParam_neg {p : Nat} {q : Int}
    (hOdd : p % 2 = 1) (hPGe : 3 ≤ p) (hCop : GCD.Scalar.gcd p q.natAbs = 1) :
    schubertOddParam p (-q) = -schubertOddParam p q := by
  have hpPos : 0 < p := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hPGe
  have hpNe : p ≠ 0 := fun h => by rw [h] at hpPos; cases hpPos
  unfold schubertOddParam
  rw [ite_eq_right hpNe, ite_eq_right hpNe]
  dsimp only
  have hRecQ := Data.Int.Division.ediv_add_remNat q hpPos
  have hCastQ := Data.Int.Division.remNat_cast q hpPos
  have hLtQ := Data.Int.Division.remNat_lt q hpPos
  let rNat := Data.Int.Division.remNat q p
  have hrPos : 0 < rNat := by
    cases hZ : rNat with
    | zero =>
        have hRem0 : Data.Int.Division.remNat q p = 0 := hZ
        rw [hRem0] at hRecQ
        have hDvd : (p : Int) ∣ q := ⟨q / (p : Int), by
          change (p : Int) * (q / (p : Int)) + 0 = q at hRecQ
          rw [int_add_zero] at hRecQ
          exact hRecQ.symm⟩
        have hDvdNat : p ∣ q.natAbs := Data.Int.Divisibility.natAbs_dvd_natAbs_of_dvd hDvd
        have hCompOne : (GCD.Extended.compute p q.natAbs).gcd = 1 := by
          rw [← GCD.Scalar.gcd_eq_compute]; exact hCop
        have hCert := GCD.Coprime.coprimeCertificateOfGcdOne p q.natAbs hCompOne
        have hEq1 : p = 1 := hCert.eq_one_of_dvd ⟨1, (Nat.mul_one p).symm⟩ hDvdNat
        rw [hEq1] at hPGe
        exact absurd hPGe (by decide)
    | succ _ => exact Nat.zero_lt_succ _
  clear hCop
  have hVal : ((p - rNat : Nat) : Int) = (p : Int) - (rNat : Int) := by
    clear hRecQ hCastQ
    omega0
  have hNegMod : Int.emod (-q) (p : Int) = (p : Int) - (rNat : Int) := by
    have hExp : -q = ((p : Int) - (rNat : Int)) + (p : Int) * (-(q / (p : Int)) - 1) := by
      rw [Arithmetic.mul_sub, Arithmetic.mul_neg, Arithmetic.mul_one]
      omega0
    have hMod1 : Int.emod (-q) (p : Int) = Int.emod ((p : Int) - (rNat : Int)) (p : Int) := by
      conv => lhs; rw [hExp]
      exact emod_add_mul_left _ _ (p : Int) (by clear hRecQ hCastQ hExp; omega0)
    rw [hMod1, ← hVal]
    change Int.ofNat ((p - rNat) % p) = Int.ofNat (p - rNat)
    rw [Data.Nat.Remainder.mod_eq_of_lt (by clear hRecQ hCastQ hExp hMod1; omega0 : p - rNat < p)]
  have hModQ : Int.emod q (p : Int) = (rNat : Int) := hCastQ
  rw [hNegMod, hModQ]
  clear hRecQ hCastQ hNegMod hModQ
  cases Nat.decEq (rNat % 2) 0 with
  | isTrue hEvenNat =>
      have hEven : ((rNat : Int) % 2) = 0 := congrArg Int.ofNat hEvenNat
      have hOddNegNat : (p - rNat) % 2 ≠ 0 := by omega0
      have hOddNeg : (((p : Int) - (rNat : Int)) % 2) ≠ 0 := by
        rw [← hVal]
        intro hEq
        exact hOddNegNat (Int.ofNat.inj hEq)
      rw [ite_eq_left hEven, ite_eq_right hOddNeg]
      clear hEven hOddNeg hEvenNat hOddNegNat hVal
      omega0
  | isFalse hOddNat =>
      have hEven : ((rNat : Int) % 2) ≠ 0 := fun hEq => hOddNat (Int.ofNat.inj hEq)
      have hEvenNegNat : (p - rNat) % 2 = 0 := by omega0
      have hEvenNeg : (((p : Int) - (rNat : Int)) % 2) = 0 := by
        rw [← hVal]
        exact congrArg Int.ofNat hEvenNegNat
      rw [ite_eq_right hEven, ite_eq_left hEvenNeg]
      clear hEven hEvenNeg hOddNat hEvenNegNat hVal
      omega0

private theorem gcd_schubertOddParam {p : Nat} {q : Int}
    (hpPos : 0 < p) (hCop : GCD.Scalar.gcd p q.natAbs = 1) :
    GCD.Scalar.gcd p (schubertOddParam p q).natAbs = 1 := by
  have hpNe : p ≠ 0 := by omega0
  have hRecQ := Data.Int.Division.ediv_add_remNat q hpPos
  have hCastQ := Data.Int.Division.remNat_cast q hpPos
  have hCong : ∃ k : Int, schubertOddParam p q = q + (p : Int) * k := by
    unfold schubertOddParam
    rw [ite_eq_right hpNe]
    dsimp only
    cases decEq (Int.emod q (p : Int) % 2) 0 with
    | isTrue hE =>
        rw [ite_eq_left hE]
        refine ⟨-(q / (p : Int)) - 1, ?_⟩
        rw [Arithmetic.mul_sub, Arithmetic.mul_neg, Arithmetic.mul_one]
        change q % (p : Int) - (p : Int) = _
        rw [hCastQ]
        change (Data.Int.Division.remNat q p : Int) - (p : Int) = _
        omega0
    | isFalse hE =>
        rw [ite_eq_right hE]
        refine ⟨-(q / (p : Int)), ?_⟩
        rw [Arithmetic.mul_neg]
        change q % (p : Int) = _
        rw [hCastQ]
        change (Data.Int.Division.remNat q p : Int) = _
        omega0
  rcases hCong with ⟨k, hk⟩
  let g := GCD.Scalar.gcd p (schubertOddParam p q).natAbs
  have hDvdPair := GCD.Scalar.gcd_dvd p (schubertOddParam p q).natAbs
  have hGp : (g : Int) ∣ (p : Int) := Data.Int.Divisibility.of_natAbs hDvdPair.1
  have hGs : (g : Int) ∣ schubertOddParam p q := Data.Int.Divisibility.of_natAbs hDvdPair.2
  rcases hGp with ⟨ap, hap⟩
  rcases hGs with ⟨as, has⟩
  have hGqInt : (g : Int) ∣ q := ⟨as - ap * k, by
    rw [Arithmetic.mul_sub, ← has, ← Arithmetic.mul_assoc, ← hap, hk]
    omega0⟩
  have hGqNat : g ∣ q.natAbs := Data.Int.Divisibility.natAbs_dvd_natAbs_of_dvd hGqInt
  have hCompOne : (GCD.Extended.compute p q.natAbs).gcd = 1 := by
    rw [← GCD.Scalar.gcd_eq_compute]; exact hCop
  have hCert := GCD.Coprime.coprimeCertificateOfGcdOne p q.natAbs hCompOne
  exact hCert.eq_one_of_dvd hDvdPair.1 hGqNat

/-- **Mirror antisymmetry of `twoBridgeSignature`**: for every odd `p` and coprime `q`,
`twoBridgeSignature p (-q) = -twoBridgeSignature p q`. -/
theorem twoBridgeSignature_neg {p : Nat} {q : Int}
    (hOdd : p % 2 = 1) (hCop : GCD.Scalar.gcd p q.natAbs = 1) :
    twoBridgeSignature p (-q) = -twoBridgeSignature p q := by
  cases Nat.decLt p 3 with
  | isTrue hLt =>
      have hp1 : p = 1 := by omega0
      subst hp1
      rfl
  | isFalse hGe =>
      unfold twoBridgeSignature
      rw [schubertOddParam_neg hOdd (by omega0) hCop]
      exact twoBridgeSignatureRaw_neg (gcd_schubertOddParam (by omega0) hCop)

private theorem toContinuedFractionAux_correct :
    ∀ (fuel : Nat) (p : Int) (qn : Nat), 0 < qn → qn ≤ fuel →
      (cfFraction (toContinuedFractionAux fuel p (qn : Int))).1 * (qn : Int) =
        p * (cfFraction (toContinuedFractionAux fuel p (qn : Int))).2 ∧
      0 < (cfFraction (toContinuedFractionAux fuel p (qn : Int))).2
  | 0, _, qn, hq, hFuel => False.elim (by omega0)
  | fuel + 1, p, qn, hq, hFuel => by
      have hNotLe : ¬ ((qn : Int) ≤ 0) := by omega0
      have hRec := Data.Int.Division.ediv_add_remNat p hq
      have hRLt := Data.Int.Division.remNat_lt p hq
      have hRCast := Data.Int.Division.remNat_cast p hq
      let rNat := Data.Int.Division.remNat p qn
      have hModEq : Int.emod p (qn : Int) = (rNat : Int) := hRCast
      change (qn : Int) * (p / (qn : Int)) + Int.ofNat rNat = p at hRec
      rw [← hRCast] at hRec
      change (cfFraction (if (qn : Int) ≤ 0 then []
          else
            let a := Int.ediv p (qn : Int)
            let r := Int.emod p (qn : Int)
            if r = 0 then [a]
            else a :: toContinuedFractionAux fuel (qn : Int) r)).1 * (qn : Int) =
          p * (cfFraction (if (qn : Int) ≤ 0 then []
          else
            let a := Int.ediv p (qn : Int)
            let r := Int.emod p (qn : Int)
            if r = 0 then [a]
            else a :: toContinuedFractionAux fuel (qn : Int) r)).2 ∧
        0 < (cfFraction (if (qn : Int) ≤ 0 then []
          else
            let a := Int.ediv p (qn : Int)
            let r := Int.emod p (qn : Int)
            if r = 0 then [a]
            else a :: toContinuedFractionAux fuel (qn : Int) r)).2
      rw [ite_eq_right hNotLe]
      dsimp only
      cases decEq (Int.emod p (qn : Int)) 0 with
      | isTrue hR0 =>
          rw [ite_eq_left hR0]
          change ((Int.ediv p (qn : Int) * 1 + 1 * 0) * (qn : Int) = p * (1 * 1 + 0 * 0)) ∧
            0 < (1 * 1 + 0 * 0 : Int)
          rw [Arithmetic.mul_one, Arithmetic.mul_one, int_mul_zero, int_mul_zero,
              int_add_zero, int_add_zero, Arithmetic.mul_one]
          refine ⟨?_, by omega0⟩
          rw [Arithmetic.mul_comm (Int.ediv p (qn : Int)) (qn : Int)]
          change (qn : Int) * (p / (qn : Int)) = p
          have hMod0 : p % (qn : Int) = 0 := hR0
          omega0
      | isFalse hR0 =>
          rw [ite_eq_right hR0]
          have hrPos : 0 < rNat := by
            cases hZ : rNat with
            | zero =>
                have hM0 : Int.emod p (qn : Int) = 0 := by rw [hModEq, hZ]; rfl
                exact False.elim (hR0 hM0)
            | succ _ => exact Nat.zero_lt_succ _
          have hrFuel : rNat ≤ fuel := by omega0
          have ⟨hEqSub, hPosSub⟩ := toContinuedFractionAux_correct fuel (qn : Int) rNat hrPos hrFuel
          rw [← hModEq] at hEqSub hPosSub
          let rest := toContinuedFractionAux fuel (qn : Int) (Int.emod p (qn : Int))
          let u := (cfMatrix rest).a
          let v := (cfMatrix rest).c
          have hSubEq : u * Int.emod p (qn : Int) = (qn : Int) * v := hEqSub
          have hSubPos : 0 < v := hPosSub
          have huPos : 0 < u := by
            cases Int.decLt 0 u with
            | isTrue h => exact h
            | isFalse hLe =>
                have hProdNonpos : u * Int.emod p (qn : Int) ≤ 0 := by
                  have h1 : u * Int.emod p (qn : Int) ≤ 0 * Int.emod p (qn : Int) := by
                    rw [Arithmetic.mul_comm u, Arithmetic.mul_comm 0]
                    exact Data.Int.Order.mul_le_mul_of_nonneg_left (by omega0)
                      (by rw [hModEq]; omega0)
                  rw [Arithmetic.zero_mul] at h1
                  exact h1
                have hProdPos : 0 < (qn : Int) * v := by
                  have h1 : (qn : Int) * 1 ≤ (qn : Int) * v :=
                    Data.Int.Order.mul_le_mul_of_nonneg_left (by omega0) (by omega0)
                  rw [Arithmetic.mul_one] at h1
                  omega0
                omega0
          change (Int.ediv p (qn : Int) * u + 1 * v) * (qn : Int) = p * (1 * u + 0 * v) ∧
            0 < 1 * u + 0 * v
          rw [int_one_mul, int_one_mul, Arithmetic.zero_mul, int_add_zero]
          refine ⟨?_, huPos⟩
          rw [Arithmetic.add_mul, Arithmetic.mul_comm v (qn : Int), ← hSubEq,
              Arithmetic.mul_comm (Int.ediv p (qn : Int) * u) (qn : Int), ← Arithmetic.mul_assoc,
              Arithmetic.mul_comm (qn : Int) (Int.ediv p (qn : Int)), Arithmetic.mul_assoc,
              ← Arithmetic.mul_assoc (Int.ediv p (qn : Int)) (qn : Int) u,
              Arithmetic.mul_comm (Int.ediv p (qn : Int)) (qn : Int),
              Arithmetic.mul_comm u (Int.emod p (qn : Int)), ← Arithmetic.add_mul]
          change ((qn : Int) * (p / (qn : Int)) + p % (qn : Int)) * u = p * u
          rw [hRec]

/-- **Exact continued-fraction reconstruction**: for every `p : Int` and positive `q : Nat`
with `GCD.Scalar.gcd p.natAbs q = 1`, `cfFraction (toContinuedFraction p q) = (p, (q : Int))`. -/
theorem toContinuedFraction_correct (p : Int) {q : Nat} (hq : 0 < q)
    (hCop : GCD.Scalar.gcd p.natAbs q = 1) :
    cfFraction (toContinuedFraction p q) = (p, (q : Int)) := by
  unfold toContinuedFraction
  have ⟨hCross, hDenPos⟩ := toContinuedFractionAux_correct (q + 2) p q hq (by omega0)
  have hCopCF := cfFraction_coprime (toContinuedFractionAux (q + 2) p (q : Int))
  let u := (cfFraction (toContinuedFractionAux (q + 2) p (q : Int))).1
  let v := (cfFraction (toContinuedFractionAux (q + 2) p (q : Int))).2
  have hAbsCross : u.natAbs * q = p.natAbs * v.natAbs := by
    have h := congrArg Int.natAbs hCross
    rw [Arithmetic.natAbs_mul, Arithmetic.natAbs_mul] at h
    exact h
  have hVDvdQ : v.natAbs ∣ q := by
    have hComp : (GCD.Extended.compute u.natAbs v.natAbs).gcd = 1 := by
      rw [← GCD.Scalar.gcd_eq_compute]; exact hCopCF
    have hCert0 := GCD.Coprime.coprimeCertificateOfGcdOne u.natAbs v.natAbs hComp
    let hCert : Coprime.Basic.CoprimeCertificate v.natAbs u.natAbs :=
      ⟨hCert0.right, hCert0.left, by rw [Int.add_comm]; exact hCert0.identity⟩
    exact hCert.dvd_of_dvd_mul_right ⟨p.natAbs, by rw [Nat.mul_comm q u.natAbs, hAbsCross, Nat.mul_comm]⟩
  have hQDvdV : q ∣ v.natAbs := by
    have hComp : (GCD.Extended.compute p.natAbs q).gcd = 1 := by
      rw [← GCD.Scalar.gcd_eq_compute]; exact hCop
    have hCert0 := GCD.Coprime.coprimeCertificateOfGcdOne p.natAbs q hComp
    let hCert : Coprime.Basic.CoprimeCertificate q p.natAbs :=
      ⟨hCert0.right, hCert0.left, by rw [Int.add_comm]; exact hCert0.identity⟩
    exact hCert.dvd_of_dvd_mul_right ⟨u.natAbs, by rw [Nat.mul_comm v.natAbs p.natAbs, ← hAbsCross, Nat.mul_comm]⟩
  have hDenPosV : 0 < v := hDenPos
  have hVPosNat : 0 < v.natAbs := by
    cases hV : v with
    | ofNat vn =>
        rw [hV] at hDenPosV
        change 0 < (vn : Int) at hDenPosV
        change 0 < vn
        omega0
    | negSucc _ =>
        rw [hV] at hDenPosV
        exact False.elim (by omega0)
  have hVAbsEq : v.natAbs = q :=
    Nat.le_antisymm (Data.Nat.Divisibility.le_of_dvd hq hVDvdQ)
      (Data.Nat.Divisibility.le_of_dvd hVPosNat hQDvdV)
  have hVEq : v = (q : Int) := by
    cases hV : v with
    | ofNat vn =>
        rw [hV] at hVAbsEq
        exact congrArg Int.ofNat hVAbsEq
    | negSucc _ =>
        rw [hV] at hDenPosV
        exact False.elim (by omega0)
  have hUEq : u = p := by
    have hDiff : (u - p) * (q : Int) = 0 := by
      rw [Arithmetic.sub_mul]
      have hCross' : u * (q : Int) = p * v := hCross
      rw [hCross', hVEq]; omega0
    have hAbs0 : (u - p).natAbs * q = 0 := by
      have h := congrArg Int.natAbs hDiff
      rw [Arithmetic.natAbs_mul] at h
      exact h
    cases hU : (u - p) with
    | ofNat un =>
        cases un with
        | zero =>
            change u - p = (0 : Int) at hU
            omega0
        | succ k =>
            rw [hU] at hAbs0
            have hPos : 0 < (k + 1) * q := Nat.mul_pos (Nat.zero_lt_succ k) hq
            change (k + 1) * q = 0 at hAbs0
            omega0
    | negSucc k =>
        rw [hU] at hAbs0
        have hPos : 0 < (k + 1) * q := Nat.mul_pos (Nat.zero_lt_succ k) hq
        change (k + 1) * q = 0 at hAbs0
        omega0
  exact Prod.ext hUEq hVEq

end

end Purelib.Topology.Knot.Tangle.Rational
