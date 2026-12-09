module

public import Purelib.Approximation.Gaussian.Name.Coherent.Conjugation

public import Purelib.Calculus.Analytic.ComplexVal.Channel
public import Purelib.Calculus.Analytic.ComplexVal.Cursor
public import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
public import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Arithmetic.Sampling
import Purelib.Approximation.Gaussian.Coherent.Additive
import Purelib.Approximation.Gaussian.Geometric.Coherent.Tail
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Approximation.Gaussian.Equivalence.Observation
import Purelib.Approximation.Gaussian.Equivalence.Sampling
import Purelib.Approximation.Gaussian.Sequence.Arithmetic.Multiplication.Bridge
import Purelib.Approximation.Gaussian.Process.Coherence.Sampling
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Nat.Order
import Purelib.Data.Rat.Bounds.Quarter
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! Sharp analytic and operational CCL comparisons for the two native representations. -/

public section
namespace Purelib.Calculus.Analytic.ComplexVal

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Rational.Geometric.Search
open Purelib.Data.Gaussian
open Purelib.Data.Rat
open Geometric.QuarterRadius
open Fraction (Rational)
open Fraction.Order

/-- Every actual cursor reading of the analytic channel is an original sample strictly within a quarter of the
requested linear tolerance. -/
theorem cursorReading_sample (x : ComplexVal) (eps : Rational) (pos : 0 < eps) (bits : Nat) :
    ∃ n, sampleTolerance n < eps / 4 ∧
      (cursorReading x.sampledChannel eps pos bits).val = x.approx (sampleTolerance n) (sampleTolerance_pos n) := by
  let selected := cursorState x.sampledChannel eps pos
  let i : Nat := selected.val
  obtain ⟨j, later, same⟩ := (cursorReading x.sampledChannel eps pos bits).property
  refine ⟨j, (sampleTolerance_antitone later).trans_lt ?_, same⟩
  have quarterPos : 0 < eps / 4 := Field.div_pos_direct pos (by decide)
  have paid : 4 * sampleTolerance i ^ 2 < eps ^ 2 / 4 := by
    rw [sampleTolerance_budget i]
    exact selected.property
  have hSq : sampleTolerance i ^ 2 < (eps / 4) ^ 2 := by
    have h16 : (eps / 4) ^ 2 * 4 = eps ^ 2 / 4 := by
      rw [Bounds.Quarter.quarter_square eps]
      calc (eps ^ 2 / 16) * 4 = eps ^ 2 * ((16 : Rational)⁻¹ * 4) := by
            rw [Fraction.Field.div_eq_mul_inv_direct]; ring1
        _ = eps ^ 2 * (4 : Rational)⁻¹ := by rw [show (16 : Rational)⁻¹ * 4 = (4 : Rational)⁻¹ by decide]
        _ = eps ^ 2 / 4 := by rw [Fraction.Field.div_eq_mul_inv_direct]
    have hMul : sampleTolerance i ^ 2 * 4 < (eps / 4) ^ 2 * 4 := by
      rw [h16]
      exact (show sampleTolerance i ^ 2 * 4 = 4 * sampleTolerance i ^ 2 by ring1).trans_lt paid
    exact lt_of_le_of_ne (Arithmetic.le_of_mul_le_mul_right_direct hMul.le (by decide)) fun eq =>
      hMul.ne (congrArg (· * 4) eq)
  exact lt_of_le_of_ne (Arithmetic.nonnegative_le_of_sq_le_sq quarterPos.le hSq.le) fun eq =>
    hSq.ne (congrArg (· ^ 2) eq)

/-- Equivalent coherent names give equivalent sharp values after independently many cursor bits on either side. -/
theorem ofChannel_congr {left right : CoherentNamed} (same : Equivalence.NamedEquivalent left.name right.name)
    (leftBits rightBits : Nat) : Eqv (ofChannel left leftBits) (ofChannel right rightBits) := by
  apply eqv_of_approx_close
  intro delta positive
  let eps := delta / 4
  have he : 0 < eps := Field.div_pos_direct positive (by decide)
  have small := (Bounds.Quarter.quarter_lt_self positive).le
  refine ⟨eps, eps, he, he, small, small, ?_⟩
  let l := cursorReading left eps he leftBits
  let r := cursorReading right eps he rightBits
  let first := Equivalence.Observation.Reading.retain left _ l.val l.property
  let last := Equivalence.Observation.Reading.retain right _ r.val r.property
  have close := first.distance_le_of_equivalent last same
  calc
    _ ≤ 32 * (left.coherent.allowance _ + right.coherent.allowance _) := close
    _ ≤ 32 * (eps ^ 2 / 4 + eps ^ 2 / 4) := Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Arithmetic.add_le_add_direct (cursorState left eps he).property.le (cursorState right eps he).property.le)
      (by decide)
    _ = ((eps ^ 2 / 4) * 4) * 16 := by ring1
    _ = eps ^ 2 * 16 := congrArg (· * 16) (Fraction.Field.div_mul_cancel_of_ne _ _ (by decide))
    _ = delta ^ 2 := (congrArg (· * 16) (Bounds.Quarter.quarter_square delta)).trans
      (Fraction.Field.div_mul_cancel_of_ne _ _ (by decide))

/-- Any finite bit count recovers the sharp analytic value of the original tolerance approximator. -/
private theorem ofChannel_sampledChannel (x : ComplexVal) (bits : Nat) : Eqv (ofChannel x.sampledChannel bits) x := by
  intro e f he hf
  obtain ⟨n, paid, same⟩ := cursorReading_sample x e he bits
  change Norm.Basic.normSq ((cursorReading x.sampledChannel e he bits).val - x.approx f hf) ≤ _
  rw [same]
  exact (x.cauchy _ _ (sampleTolerance_pos n) hf).trans
    (Arithmetic.pow_le_pow_direct (add_nonneg (sampleTolerance_pos n).le hf.le)
      (Arithmetic.add_le_add_right_direct (paid.trans (Bounds.Quarter.quarter_lt_self he)).le f) 2)

/-- Sharp analytic equivalence supplies an executable tail comparison of the two CCL names. -/
private def sampledChannel_congr {x y : ComplexVal} (same : Eqv x y) : Equivalence.NamedEquivalent x.sampledChannel.name
    y.sampledChannel.name := by
  apply Equivalence.Equivalent.toNamed (left := x.geometric.toApproximation) (right := y.geometric.toApproximation)
  constructor
  intro a b target pos
  let k := firstQuarterBelow 4 (max a b) target
  have start : max a b ≤ k := firstQuarterBelow_ge ..
  refine ⟨k, k, (Purelib.Data.Nat.Order.le_max_left _ _).trans start,
    (Purelib.Data.Nat.Order.le_max_right _ _).trans start, ?_⟩
  intro i j hi hj
  have move := same _ _ (sampleTolerance_pos i) (sampleTolerance_pos j)
  apply move.trans_lt
  calc
    _ ≤ (sampleTolerance k + sampleTolerance k) ^ 2 := Arithmetic.pow_le_pow_direct
      (add_nonneg (sampleTolerance_pos _).le (sampleTolerance_pos _).le)
      (Arithmetic.add_le_add_direct (sampleTolerance_antitone hi) (sampleTolerance_antitone hj)) 2
    _ = 4 * sampleTolerance k ^ 2 := by ring1
    _ = quarterRadius 4 k := sampleTolerance_budget k
    _ < target := firstQuarterBelow_accurate _ (by decide) _ _ pos

/-- Returning a cursor-read analytic value to CCL gives an operational comparison to the original named process.

The two independent finite refinements pay the returned sample and the original process witness at their own states. -/
private def sampledChannel_ofChannel (channel : CoherentNamed) (bits : Nat) :
    Equivalence.NamedEquivalent (ofChannel channel bits).sampledChannel.name channel.name := by
  let samples := (ofChannel channel bits).geometric.toApproximation
  apply (Equivalence.Equivalent.toNamed_sampling samples).trans
  constructor
  intro leftStart rightStart target positive
  let portion := target / 8
  have pos : 0 < portion := Field.div_pos_direct positive (by decide)
  refine ⟨firstQuarterBelow 1 leftStart portion,
    firstQuarterBelow 1 rightStart (channel.coherent.accuracyRequest portion),
    firstQuarterBelow_ge .., firstQuarterBelow_ge .., ?_⟩
  intro i j hi hj
  let eps := sampleTolerance i
  have he := sampleTolerance_pos i
  let read := cursorReading channel eps he bits
  let proc := channel.name.process
  let s := Process.Sampling.stateAt proc channel.name.state j
  let witness := proc.witness s
  have leftPaid : channel.coherent.allowance (cursorState channel eps he).val < portion := by
    apply (cursorState channel eps he).property.trans
    apply (Bounds.Quarter.quarter_lt_self (Arithmetic.pow_pos_direct he 2)).trans
    rw [sampleTolerance_sq]
    exact (quarterRadius_antitone (by decide) hi).trans_lt (firstQuarterBelow_accurate _ (by decide) _ _ pos)
  have rightPaid := channel.coherent.stateAt_allowance_lt channel.name.state j portion pos
    ((quarterRadius_antitone (by decide) hj).trans_lt
      (firstQuarterBelow_accurate 1 (by decide) _ _ (channel.coherent.accuracyRequest_pos pos)))
  change Norm.Basic.normSq (read.val - witness.val) < target
  calc
    _ ≤ 4 * (channel.coherent.allowance _ + channel.coherent.allowance _) :=
      channel.coherent.possible_close read.property witness.property
    _ < 4 * (portion + portion) := Arithmetic.mul_lt_mul_of_pos_left_direct (by decide)
      (Arithmetic.add_lt_add_direct leftPaid rightPaid)
    _ = portion * 8 := by ring1
    _ = target := Fraction.Field.div_mul_cancel_of_ne _ _ (by decide)


/-- A sharp tolerance sampler and its retained native source agree at independently refined states. -/
def sampledChannel_equivalent (x : ComplexVal) :
    Equivalence.NamedEquivalent x.sampledChannel.name x.toChannel.name := by
  cases h : x.source with
  | samples =>
    rw [toChannel, h]
    exact Equivalence.NamedEquivalent.refl _
  | cursor channel bits reading =>
    have same : Eqv x (ofChannel channel bits) := by
      intro e f he hf
      rw [reading e he]
      exact (ofChannel channel bits).cauchy e f he hf
    rw [toChannel, h]
    exact (sampledChannel_congr same).trans (sampledChannel_ofChannel channel bits)

/-- Reading a native process and recovering its channel preserves its complete state and machine definitionally. -/
theorem toChannel_ofChannel (channel : CoherentNamed) (bits : Nat) :
    (ofChannel channel bits).toChannel = channel := rfl

/-- Reading the original source or its sharp sampler at any finite bit count gives the same sharp value. -/
theorem ofChannel_toChannel (x : ComplexVal) (bits : Nat) : Eqv (ofChannel x.toChannel bits) x :=
  eqv_trans (ofChannel_congr x.sampledChannel_equivalent.symm bits bits) (ofChannel_sampledChannel x bits)

/-- The same rational upper norm bound holds in both presentations, including equality at the boundary. -/
theorem normLe_ofChannel_toChannel_iff (x : ComplexVal) (bits : Nat) (r : Rational) :
    NormLe (ofChannel x.toChannel bits) r ↔ NormLe x r :=
  ⟨normLe_of_eqv (ofChannel_toChannel x bits), normLe_of_eqv (eqv_symm (ofChannel_toChannel x bits))⟩

/-- The same rational lower norm bound holds in both presentations without loss at the boundary. -/
theorem normGe_ofChannel_toChannel_iff (x : ComplexVal) (bits : Nat) (r : Rational) :
    NormGe (ofChannel x.toChannel bits) r ↔ NormGe x r :=
  ⟨normGe_of_eqv (ofChannel_toChannel x bits), normGe_of_eqv (eqv_symm (ofChannel_toChannel x bits))⟩

/-- Sharp equivalence compares the two retained processes, even with different native state types. -/
def toChannel_congr {x y : ComplexVal} (same : Eqv x y) : Equivalence.NamedEquivalent x.toChannel.name
    y.toChannel.name :=
  x.sampledChannel_equivalent.symm.trans ((sampledChannel_congr same).trans y.sampledChannel_equivalent)

/-- Multiplication of sharp values agrees with the native stateful product of their two CCL channels.

The original norm bounds pay for moving both factor samples independently of the analytic product reading. -/
private def sampledChannel_mul (x y : ComplexVal) : Equivalence.NamedEquivalent (mul x y).sampledChannel.name
    (x.sampledChannel.mul y.sampledChannel).name := by
  let product := x.geometric.mul y.geometric
  have stateful := Sequence.Arithmetic.Multiplication.Bridge.mulToNamed_equivalent_pointwise
    x.geometric.toApproximation y.geometric.toApproximation product.toApproximation
    (fun n => x.geometric.mul_sample y.geometric n)
  apply Equivalence.NamedEquivalent.trans _ stateful.symm
  apply Equivalence.Equivalent.toNamed (left := (mul x y).geometric.toApproximation) (right := product.toApproximation)
  constructor
  intro a b target pos
  let f := boundOf x + 1
  let g := boundOf y + 1
  let c := 1 + g + f
  have hf : 0 ≤ f := add_nonneg (normLe_boundOf x).1 (by decide)
  have hg : 0 ≤ g := add_nonneg (normLe_boundOf y).1 (by decide)
  let k := firstQuarterBelow (c ^ 2) (max a b) target
  have start : max a b ≤ k := firstQuarterBelow_ge ..
  refine ⟨k, k, (Purelib.Data.Nat.Order.le_max_left _ _).trans start,
    (Purelib.Data.Nat.Order.le_max_right _ _).trans start, ?_⟩
  intro i j hi hj
  have one : sampleTolerance j ≤ 1 := (sampleTolerance_antitone (Nat.zero_le j)).trans_eq (by decide)
  change Norm.Basic.normSq (_ - product.sample j) < target
  rw [show product.sample j = x.geometric.sample j * y.geometric.sample j from x.geometric.mul_sample y.geometric j]
  apply (normSq_mul_approx_sub x y (sampleTolerance_pos i) (sampleTolerance_pos j) (sampleTolerance_pos j) one).trans_lt
  have ordered := sampleTolerance_antitone hj
  calc
    _ ≤ (sampleTolerance k + g * sampleTolerance k + f * sampleTolerance k) ^ 2 :=
      Arithmetic.pow_le_pow_direct (add_nonneg (add_nonneg (sampleTolerance_pos i).le
        (Arithmetic.mul_nonneg_direct hg (sampleTolerance_pos j).le))
        (Arithmetic.mul_nonneg_direct hf (sampleTolerance_pos j).le))
        (Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct (sampleTolerance_antitone hi)
          (Arithmetic.mul_le_mul_of_nonneg_left_direct ordered hg))
          (Arithmetic.mul_le_mul_of_nonneg_left_direct ordered hf)) 2
    _ = (c * sampleTolerance k) ^ 2 := by dsimp only [c]; ring1
    _ = quarterRadius (c ^ 2) k := by
      rw [Fraction.Field.mul_pow_direct, sampleTolerance_sq, quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow,
        _root_.one_mul]
    _ < target := firstQuarterBelow_accurate _ (Arithmetic.sq_nonneg_direct _) _ _ pos

/-- The sharp product agrees with multiplication on the two retained input channels. -/
def toChannel_mul (x y : ComplexVal) : Equivalence.NamedEquivalent (mul x y).toChannel.name
    (x.toChannel.mul y.toChannel).name :=
  ((mul x y).sampledChannel_equivalent.symm.trans (sampledChannel_mul x y)).trans
    (Name.Coherent.Arithmetic.Product.Congruence.coherentMul_respects _ _ _ _
      x.sampledChannel_equivalent y.sampledChannel_equivalent)

/-- The sharp analytic sum and the native CCL sum agree. Halving the tolerance drops exactly one geometric sample. -/
private def sampledChannel_add (x y : ComplexVal) : Equivalence.NamedEquivalent (add x y).sampledChannel.name
    (x.sampledChannel.add y.sampledChannel).name := by
  let a := x.geometric.drop 1
  let b := y.geometric.drop 1
  let sum := (add x y).geometric
  have step (i : Nat) : sampleTolerance i / 2 = sampleTolerance (1 + i) := by
    rw [Nat.one_add, sampleTolerance, sampleTolerance, pow_succ, Fraction.Field.div_eq_mul_inv_direct]
    rfl
  have samples (i : Nat) : sum.sample i = a.sample i + b.sample i := by
    change (add x y).approx _ _ = x.approx (sampleTolerance (1 + i)) _ + y.approx (sampleTolerance (1 + i)) _
    rw [add_approx]
    have reading (z : ComplexVal) {e f : Rational} (h : e = f) (he : 0 < e) (hf : 0 < f) :
        z.approx e he = z.approx f hf := by subst f; rfl
    exact congrArg₂ (· + ·) (reading x (step i) _ _) (reading y (step i) _ _)
  have tails := Name.Coherent.Arithmetic.Sum.Congruence.coherentAdd_respects x.sampledChannel
    (CoherentNamed.ofApproximation a.toApproximation) y.sampledChannel (CoherentNamed.ofApproximation b.toApproximation)
    (x.geometric.drop_equivalent 1).toNamed (y.geometric.drop_equivalent 1).toNamed
  exact (tails.trans (Purelib.Approximation.Gaussian.Arithmetic.Sampling.addToNamed_equivalent_pointwise
    a.toApproximation b.toApproximation sum.toApproximation samples)).symm

/-- The sharp sum agrees with addition on the two retained input channels. -/
def toChannel_add (x y : ComplexVal) : Equivalence.NamedEquivalent (add x y).toChannel.name
    (x.toChannel.add y.toChannel).name :=
  ((add x y).sampledChannel_equivalent.symm.trans (sampledChannel_add x y)).trans
    (Name.Coherent.Arithmetic.Sum.Congruence.coherentAdd_respects _ _ _ _
      x.sampledChannel_equivalent y.sampledChannel_equivalent)

/-- The analytic embedding of a Gaussian rational gives the exact constant coherent name. -/
def toChannel_ofGaussian (q : Basic.Canonical) : Equivalence.NamedEquivalent (ofGaussian q).toChannel.name
    (CoherentNamed.Coherence.exact q).name :=
  Equivalence.NamedEquivalent.refl _

/-- Conjugation of a sharp value and its embedded channel uses the same original rational sample at each index. -/
def toChannel_conj (x : ComplexVal) : Equivalence.NamedEquivalent (conj x).toChannel.name x.toChannel.conj.name :=
  ((conj x).sampledChannel_equivalent.symm.trans
    (CoherentNamed.conj_geometricWith x.geometric (conj x).geometric (Equivalence.NamedEquivalent.refl _)
    (fun i => conj_approx x (sampleTolerance i) (sampleTolerance_pos i))).symm).trans
      (CoherentNamed.conj_respects x.sampledChannel_equivalent)

/-- Sharp negation agrees with the native CCL additive inverse of the original input name. -/
def toChannel_neg (x : ComplexVal) : Equivalence.NamedEquivalent (neg x).toChannel.name x.toChannel.neg.name :=
  Coherent.Additive.equivalent_neg_of_add_zero x.toChannel (neg x).toChannel
    ((toChannel_add x (neg x)).symm.trans ((toChannel_congr (add_neg_eqv_zero x)).trans (toChannel_ofGaussian 0)))

/-- An operational comparison with a sharp input name identifies every finite-bit analytic reading. -/
theorem ofChannel_eqv {channel : CoherentNamed} {x : ComplexVal}
    (same : Equivalence.NamedEquivalent channel.name x.toChannel.name) (bits : Nat) :
    Eqv (ofChannel channel bits) x :=
  eqv_trans (ofChannel_congr same bits bits) (ofChannel_toChannel x bits)

/-- Sharp equivalence of two cursor readings yields operational equivalence of their original coherent names. -/
def equivalent_ofChannel {a b : CoherentNamed} {left right : Nat} (same : Eqv (ofChannel a left) (ofChannel b right)) :
    Equivalence.NamedEquivalent a.name b.name :=
  toChannel_congr same

/-- Native addition restores the sum of the two sharp readings with independent bit counts. -/
theorem ofChannel_add (a b : CoherentNamed) (out left right : Nat) :
    Eqv (ofChannel (a.add b) out) (add (ofChannel a left) (ofChannel b right)) :=
  ofChannel_eqv (toChannel_add (ofChannel a left) (ofChannel b right)).symm out

/-- Native multiplication restores the product of the two sharp readings with independent bit counts. -/
theorem ofChannel_mul (a b : CoherentNamed) (out left right : Nat) :
    Eqv (ofChannel (a.mul b) out) (mul (ofChannel a left) (ofChannel b right)) :=
  ofChannel_eqv (toChannel_mul (ofChannel a left) (ofChannel b right)).symm out

/-- Every finite-bit reading of a negated channel is the additive inverse of the original sharp reading. -/
theorem ofChannel_neg (a : CoherentNamed) (out bits : Nat) :
    Eqv (ofChannel a.neg out) (neg (ofChannel a bits)) :=
  ofChannel_eqv (toChannel_neg (ofChannel a bits)).symm out

/-- Any finite-bit reading of the conjugated channel agrees with the conjugate of the original sharp reading. -/
theorem ofChannel_conj (a : CoherentNamed) (out bits : Nat) :
    Eqv (ofChannel a.conj out) (conj (ofChannel a bits)) :=
  ofChannel_eqv (toChannel_conj (ofChannel a bits)).symm out

end Purelib.Calculus.Analytic.ComplexVal
