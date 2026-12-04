module

public import Purelib.Approximation.Gaussian.Equivalence
public import Purelib.Approximation.Gaussian.Exponential.Progressive.Range.Coherent
public import Purelib.Approximation.Gaussian.Name.Basic
public import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
public import Purelib.Approximation.Gaussian.Pi.Integral
public import Purelib.Approximation.Gaussian.Pi.Polygon
public import Purelib.Approximation.Gaussian.Trigonometric.Name
public import Purelib.Data.Gaussian.Constants
import Purelib.Algebra.NatCast
import Purelib.Approximation.ElementaryFunction.Exponential.Operational.Inverse
import Purelib.Approximation.Gaussian.Arithmetic.Mul
import Purelib.Approximation.Gaussian.Equivalence.Sampling
import Purelib.Approximation.Gaussian.Exponential.Horner.Addition.Sequence
import Purelib.Approximation.Gaussian.Exponential.Horner.Sample
import Purelib.Approximation.Gaussian.Exponential.Horner.Taylor
public import Purelib.Approximation.Gaussian.Exponential.Taylor.Basic
import Purelib.Approximation.Gaussian.Exponential.Progressive.Local.Coherent
import Purelib.Approximation.Gaussian.Exponential.Progressive.Local.Exact
import Purelib.Approximation.Gaussian.Exponential.Progressive.Local.Name
import Purelib.Approximation.Gaussian.Exponential.Progressive.Range.Addition
import Purelib.Approximation.Gaussian.Exponential.Progressive.Range.Congruence
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Laws
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Approximation.Gaussian.Name.Coherent.Law.Arithmetic
import Purelib.Approximation.Gaussian.Name.UnitDisk
import Purelib.Approximation.Gaussian.Pi.Comparison
import Purelib.Approximation.Gaussian.Process.Sampling
import Purelib.Approximation.Gaussian.Sequence
import Purelib.Approximation.Gaussian.Sequence.Arithmetic.Multiplication.Bridge
import Purelib.Approximation.Gaussian.Trigonometric.Euler.Cayley
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Approximation.Rational.Pi.Endpoint
import Purelib.Approximation.Rational.Pi.Polygon
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Gaussian.RationalEmbedding
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Field
public import Purelib.Data.Rat.Fraction.Literal
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Geometric.QuarterRadius
/-!
# Certified Euler identity on the executable pi and exponential channels

Proves operational equivalence `exp(i · π/2) = i`, `exp(i · π) = -1`,
`exp(-i · π) = -1`, `cos(π) = -1`, and `sin(π) = 0` directly against both
`Pi.Polygon.named` and `Pi.Integral.named`.
-/

namespace Purelib.Approximation.Gaussian.Trigonometric.Euler

open Purelib.Algebra
open Purelib.Approximation
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Approximation.Gaussian.Exponential
open Purelib.Approximation.Gaussian.Exponential.Progressive
open Purelib.Approximation.Gaussian.Name.Basic
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product
open Purelib.Approximation.Gaussian.Sequence
open Purelib.Approximation.Gaussian.Trigonometric
open Purelib.Approximation.Gaussian.Trigonometric.Euler.Cayley
open Purelib.Approximation.Rational
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Constants (imaginaryUnit half inverseTwoI)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Gaussian.RationalEmbedding (realPoint)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Literal (rationalLiteral)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Gaussian
open Purelib.Integration

private theorem natCast_pos {n : Nat} (hn : 0 < n) : (0 : Rational) < (n : Rational) :=
  Fraction.Cast.Order.natCast_pos_direct hn

private theorem normSq_imaginary_real (x : Rational) :
    normSq (imaginaryUnit * realPoint x) = x ^ 2 := by
  rw [Norm.Basic.normSq_mul, RationalEmbedding.normSq_realPoint]
  have hi : normSq imaginaryUnit = 1 := by decide +kernel
  rw [hi]
  ring1

private def quarter_unit_factor : Canonical :=
  imaginaryUnit * realPoint (1 / 4 : Rational)

private theorem normSq_quarter_unit_factor :
    normSq quarter_unit_factor = 1 / 16 := by
  decide +kernel

private theorem quarter_mul_real (x : Rational) :
    quarter_unit_factor * realPoint x = imaginaryUnit * realPoint (x / 4) := by
  apply Basic.Canonical.ext
  · change (0 * (1 / 4 : Rational) - 1 * 0) * x - (0 * 0 + 1 * (1 / 4 : Rational)) * 0 =
      0 * (x / 4) - 1 * 0
    ring1
  · change (0 * (1 / 4 : Rational) - 1 * 0) * 0 + (0 * 0 + 1 * (1 / 4 : Rational)) * x =
      0 * 0 + 1 * (x / 4)
    rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
    ring1

private theorem two_pow_ge_sixteen {n : Nat} (hn : 4 ≤ n) : 16 ≤ 2 ^ n := by
  have h16 : 2 ^ 4 = 16 := by decide
  rw [← h16]
  exact Nat.pow_le_pow_right (by decide) hn

private theorem quarterRadius_eq_inv_two_pow_sq (scale : Rational) (n : Nat) :
    quarterRadius scale n = scale / ((2 ^ n : Nat) : Rational) ^ 2 := by
  rw [quarterRadius_eq_mul_pow]
  have hpow : (1 / 4 : Rational) ^ n = 1 / ((2 ^ n : Nat) : Rational) ^ 2 := by
    induction n with
    | zero => decide +kernel
    | succ n ih =>
        rw [pow_succ, ih, Nat.pow_succ, NatCast.mul]
        have hsq : (((2 ^ n : Nat) : Rational) * ((2 : Nat) : Rational)) ^ 2 =
            ((2 ^ n : Nat) : Rational) ^ 2 * (4 : Rational) := by
          have h2 : ((2 : Nat) : Rational) = 2 := by decide +kernel
          rw [h2]
          ring1
        rw [hsq, Fraction.Field.div_eq_mul_inv_direct 1, Fraction.Field.div_eq_mul_inv_direct 1,
          Fraction.Field.div_eq_mul_inv_direct 1, Fraction.Field.one_mul, Fraction.Field.one_mul,
          Fraction.Field.one_mul, Fraction.Field.inv_mul_direct]
  rw [hpow, Fraction.Field.div_eq_mul_inv_direct scale, Fraction.Field.div_eq_mul_inv_direct 1]
  ring1

private theorem le_emittedSampleIndex_of_quarterRadius (approx : ApproximationData) (scale : Rational)
    (hscale : 1 ≤ scale) (hrad : ∀ m, approx.radiusSq m = quarterRadius scale m)
    (k : Nat) : k ≤ Equivalence.Sampling.emittedSampleIndex approx k := by
  let m := Equivalence.Sampling.emittedSampleIndex approx k
  have hacc : approx.radiusSq m < quarterRadius 1 k :=
    Process.Sampling.stateAt_accurate approx.toProcess (show approx.toProcess.State from (0 : Nat)) k
  rw [hrad m] at hacc
  cases Nat.lt_or_ge m k with
  | inr hge => exact hge
  | inl hlt =>
      have hmono : quarterRadius 1 k ≤ quarterRadius 1 m :=
        quarterRadius_antitone (by decide +kernel) (Nat.le_of_lt hlt)
      have hsc : quarterRadius 1 m ≤ quarterRadius scale m := by
        rw [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]
        exact Arithmetic.mul_le_mul_of_nonneg_right_direct hscale
          (Arithmetic.pow_nonneg_direct (by decide +kernel) m)
      have hle : quarterRadius 1 k ≤ quarterRadius scale m :=
        hmono.trans hsc
      exact False.elim (hacc.2 hle)

private theorem pred_le_emittedSampleIndex_of_quarterRadius (approx : ApproximationData)
    (hrad : ∀ m, approx.radiusSq m = quarterRadius (1 / 4) m)
    (k : Nat) : k ≤ Equivalence.Sampling.emittedSampleIndex approx k + 1 := by
  let m := Equivalence.Sampling.emittedSampleIndex approx k
  have hacc : approx.radiusSq m < quarterRadius 1 k :=
    Process.Sampling.stateAt_accurate approx.toProcess (show approx.toProcess.State from (0 : Nat)) k
  rw [hrad m] at hacc
  cases Nat.lt_or_ge (m + 1) k with
  | inr hge => exact hge
  | inl hlt =>
      have hmono : quarterRadius 1 k ≤ quarterRadius 1 (m + 1) :=
        quarterRadius_antitone (by decide +kernel) (Nat.le_of_lt hlt)
      have heq : quarterRadius 1 (m + 1) = quarterRadius (1 / 4) m := by
        rw [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow, pow_succ]
        ring1
      rw [heq] at hmono
      exact False.elim (hacc.2 hmono)

/-- Quarter-rotated dyadic polygon approximation to `i * π / 4`, staying inside the closed unit disk. -/
private def quarterPolygonApprox : ApproximationData where
  sample k := quarter_unit_factor * Pi.Polygon.sample k
  radiusSq := quarterRadius (1 / 4)
  radiusSq_nonneg := quarterRadius_nonneg (by decide +kernel)
  later_close := by
    intro earlier later ordered
    have hdiff : quarter_unit_factor * Pi.Polygon.sample later -
        quarter_unit_factor * Pi.Polygon.sample earlier =
        quarter_unit_factor * (Pi.Polygon.sample later - Pi.Polygon.sample earlier) := by ring1
    rw [hdiff, Norm.Basic.normSq_mul, normSq_quarter_unit_factor]
    have hpoly := Pi.Polygon.approximation.later_close ordered
    change normSq (Pi.Polygon.sample later - Pi.Polygon.sample earlier) ≤
      quarterRadius 4 earlier at hpoly
    have hmul := Arithmetic.mul_le_mul_of_nonneg_left_direct hpoly (by decide +kernel : (0 : Rational) ≤ 1 / 16)
    have hrhs : (1 / 16 : Rational) * quarterRadius 4 earlier =
        quarterRadius (1 / 4) earlier := by
      rw [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]
      have hc : (1 / 16 : Rational) * 4 = 1 / 4 := by decide +kernel
      calc
        (1 / 16 : Rational) * (4 * (1 / 4 : Rational) ^ earlier)
            = ((1 / 16 : Rational) * 4) * (1 / 4 : Rational) ^ earlier := by ring1
        _ = (1 / 4 : Rational) * (1 / 4 : Rational) ^ earlier := by rw [hc]
    rw [hrhs] at hmul
    exact hmul
  refineIndex current target _ := Geometric.Search.firstQuarterBelow (1 / 4) current target
  refineIndex_ge current target _ := Geometric.Search.firstQuarterBelow_ge (1 / 4) current target
  refineIndex_accurate := Geometric.Search.firstQuarterBelow_accurate (1 / 4) (by decide +kernel)
  centerBound := 1
  centerBound_nonneg := by decide +kernel
  sample_bounded := by
    intro k
    rw [Norm.Basic.normSq_mul, normSq_quarter_unit_factor]
    have hpoly := Pi.Polygon.sample_bounded k
    have hmul := Arithmetic.mul_le_mul_of_nonneg_left_direct hpoly (by decide +kernel : (0 : Rational) ≤ 1 / 16)
    have h1 : (1 / 16 : Rational) * 16 = 1 := by decide +kernel
    rw [h1] at hmul
    exact hmul

private theorem quarterPolygonApprox_sample_eq (k : Nat) :
    quarterPolygonApprox.sample k =
      imaginaryUnit * realPoint (UnitCircle.Polygon.area (Rational.Pi.Polygon.dyadicExtra k) / 4) := by
  change quarter_unit_factor * Pi.Polygon.sample k = _
  rw [Pi.Polygon.sample_eq_area, quarter_mul_real]

private theorem quarterPolygon_unitDisk :
    Name.UnitDisk quarterPolygonApprox.toNamed :=
  ⟨fun {_v} hv => by
    rcases hv with ⟨k, _, rfl⟩
    exact quarterPolygonApprox.sample_bounded k⟩

private def quarterPolygonCoherent : CoherentNamed :=
  CoherentNamed.ofApproximation quarterPolygonApprox

private def quarterExpApprox : ApproximationData :=
  Local.Name.approximation quarterPolygonApprox.toNamed quarterPolygon_unitDisk

private def quarterExp : CoherentNamed :=
  { name := Local.Name.named quarterPolygonApprox.toNamed quarterPolygon_unitDisk
    coherent := Local.Coherent.localExpCoherent quarterPolygonApprox.toNamed quarterPolygon_unitDisk }

private def quarterExpSqScale : Rational :=
  40 * Local.Budget.errorScale

private theorem quarterExpSqScale_ge_one : (1 : Rational) ≤ quarterExpSqScale := by
  have h1 : (1 : Rational) ≤ 40 := by decide +kernel
  have h2 : (1 : Rational) ≤ Local.Budget.errorScale := by decide +kernel
  have hmul := Arithmetic.mul_le_mul_direct h1 h2 (by decide +kernel) (by decide +kernel)
  have hc : (1 : Rational) * 1 = 1 := by decide +kernel
  rw [hc] at hmul
  exact hmul

private theorem quarterExpSqScale_nonneg : (0 : Rational) ≤ quarterExpSqScale :=
  (by decide +kernel : (0 : Rational) ≤ 1).trans quarterExpSqScale_ge_one

private def quarterExpSqApprox : ApproximationData where
  sample k := quarterExpApprox.sample k * quarterExpApprox.sample k
  radiusSq := quarterRadius quarterExpSqScale
  radiusSq_nonneg := quarterRadius_nonneg quarterExpSqScale_nonneg
  later_close := by
    intro earlier later ordered
    let a := quarterExpApprox.sample later
    let b := quarterExpApprox.sample earlier
    have hdiff : a * a - b * b = (a + b) * (a - b) := by ring1
    change normSq (a * a - b * b) ≤ _
    rw [hdiff, Norm.Basic.normSq_mul]
    have ha : normSq a ≤ 10 := quarterExpApprox.sample_bounded later
    have hb : normSq b ≤ 10 := quarterExpApprox.sample_bounded earlier
    have hsum : normSq (a + b) ≤ 40 := by
      have htri := Norm.Bounds.normSq_add_le_two a b
      have h20 : normSq a + normSq b ≤ 10 + 10 := Arithmetic.add_le_add_direct ha hb
      have h40 := Arithmetic.mul_le_mul_of_nonneg_left_direct h20 (by decide +kernel : (0 : Rational) ≤ 2)
      have hc : (2 : Rational) * (10 + 10) = 40 := by decide +kernel
      rw [hc] at h40
      exact htri.trans h40
    have hsub : normSq (a - b) ≤ quarterRadius Local.Budget.errorScale earlier :=
      quarterExpApprox.later_close ordered
    have hmul := Arithmetic.mul_le_mul_direct hsum hsub (Norm.Basic.normSq_nonneg _) (by decide +kernel)
    have hrhs : (40 : Rational) * quarterRadius Local.Budget.errorScale earlier =
        quarterRadius quarterExpSqScale earlier := by
      rw [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]
      unfold quarterExpSqScale
      ring1
    rw [hrhs] at hmul
    exact hmul
  refineIndex current target _ :=
    Geometric.Search.firstQuarterBelow quarterExpSqScale current target
  refineIndex_ge current target _ :=
    Geometric.Search.firstQuarterBelow_ge quarterExpSqScale current target
  refineIndex_accurate :=
    Geometric.Search.firstQuarterBelow_accurate quarterExpSqScale quarterExpSqScale_nonneg
  centerBound := 100
  centerBound_nonneg := by decide +kernel
  sample_bounded := by
    intro k
    rw [Norm.Basic.normSq_mul]
    have hk : normSq (quarterExpApprox.sample k) ≤ 10 := quarterExpApprox.sample_bounded k
    have hmul := Arithmetic.mul_le_mul_direct hk hk (Norm.Basic.normSq_nonneg _) (by decide +kernel)
    have hc : (10 : Rational) * 10 = 100 := by decide +kernel
    rw [hc] at hmul
    exact hmul

private def eulerScale : Rational := rationalLiteral 5188 1 (by decide)

private theorem eulerScale_nonneg : (0 : Rational) ≤ eulerScale := by decide +kernel

private theorem imaginary_real_quarter_sub (a b : Rational) :
    imaginaryUnit * realPoint (a / 4) - imaginaryUnit * realPoint (b / 2) =
      imaginaryUnit * realPoint ((a - 2 * b) / 4) := by
  have h24 : (2 : Rational) * (4 : Rational)⁻¹ = (2 : Rational)⁻¹ := by decide +kernel
  apply Basic.Canonical.ext
  · change (0 * (a / 4) - 1 * 0) - (0 * (b / 2) - 1 * 0) = 0 * ((a - 2 * b) / 4) - 1 * 0
    ring1
  · change (0 * 0 + 1 * (a / 4)) - (0 * 0 + 1 * (b / 2)) = 0 * 0 + 1 * ((a - 2 * b) / 4)
    rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
      Fraction.Field.div_eq_mul_inv_direct]
    calc
      0 * 0 + 1 * (a * (4 : Rational)⁻¹) - (0 * 0 + 1 * (b * (2 : Rational)⁻¹))
          = a * (4 : Rational)⁻¹ - b * (2 * (4 : Rational)⁻¹) := by rw [h24]; ring1
      _ = 0 * 0 + 1 * ((a - 2 * b) * (4 : Rational)⁻¹) := by ring1

/-- For `stage ≥ 4`, there exists `d ≥ stage` such that
`‖(Horner.Sample.sample (i * partialAngleSum M M / 2) d)² - i‖² ≤ 514 / M²` where `M = 2 ^ stage`. -/
private theorem exists_sq_localExp_close_i (stage : Nat) (hstage : 4 ≤ stage) :
    let M := 2 ^ stage
    let w := imaginaryUnit * realPoint (partialAngleSum M M / 2)
    ∃ d : Nat, stage ≤ d ∧
      normSq (Horner.Sample.sample w d * Horner.Sample.sample w d - imaginaryUnit) ≤
        rationalLiteral 514 1 (by decide) / ((M : Rational) ^ 2) := by
  let M := 2 ^ stage
  have hM16 : 16 ≤ M := two_pow_ge_sixteen hstage
  have hM4 : 4 ≤ M := by omega0
  have hMpos : 0 < M := by omega0
  have hMsqPos : (0 : Rational) < (M : Rational) ^ 2 := Arithmetic.pow_pos_direct (natCast_pos hMpos) 2
  let w := imaginaryUnit * realPoint (partialAngleSum M M / 2)
  have hw : normSq w ≤ 1 := half_partialAngleSum_unit M M hMpos (Nat.le_refl M)
  let halfExp : CoherentNamed :=
    CoherentNamed.ofApproximation (Local.Exact.exactLocalExpApproximation w hw)
  let prodApprox : ApproximationData :=
    Horner.Addition.Sequence.expProductApproximation w w hw hw
  have heq1 : NamedEquivalent (stepExpProduct M hM4 M).name (CoherentNamed.mul halfExp halfExp).name :=
    stepExpProduct_equivalent_sq_localExp M hM4 M (Nat.le_refl M)
  have heq2 : NamedEquivalent (CoherentNamed.mul halfExp halfExp).name prodApprox.toNamed :=
    Sequence.Arithmetic.Multiplication.Bridge.mulToNamed_equivalent_pointwise
      (Local.Exact.exactLocalExpApproximation w hw)
      (Local.Exact.exactLocalExpApproximation w hw)
      prodApprox (fun _ => rfl)
  let equiv := heq1.trans heq2
  have htolPos : (0 : Rational) < 1 / (M : Rational) ^ 2 :=
    Field.div_pos_direct (by decide +kernel) hMsqPos
  let cmp := equiv.compare 0 stage (1 / (M : Rational) ^ 2) htolPos
  have hclose := cmp.close (Nat.le_refl cmp.leftIndex) (Nat.le_refl cmp.rightIndex)
  let leftVal := (Name.Sampling.approximation (stepExpProduct M hM4 M).name).sample cmp.leftIndex
  have hleftPoss : (stepExpProduct M hM4 M).name.process.Possible
      (stepExpProduct M hM4 M).name.state leftVal :=
    Process.Sampling.witnessAt_possible_start _ _ cmp.leftIndex
  have hleftClose := stepExpProduct_possible_close_cayley M hM16 M (Nat.le_refl M) leftVal hleftPoss
  have hMM : ((M : Rational) / (M : Rational)) = 1 := by
    rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.mul_inv_cancel _ (natCast_pos hMpos).ne']
  rw [hMM, cayley_one] at hleftClose
  have h256 : ((16 * (M : Rational)) / (M : Rational) ^ 2) ^ 2 =
      rationalLiteral 256 1 (by decide) / (M : Rational) ^ 2 := by
    have hMne : (M : Rational) ≠ 0 := (natCast_pos hMpos).ne'
    have hinv := Fraction.Field.mul_inv_cancel (M : Rational) hMne
    have hc256 : (16 : Rational) ^ 2 = rationalLiteral 256 1 (by decide) := by decide +kernel
    rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
      Fraction.Field.inv_pow_direct]
    calc
      (16 * (M : Rational) * ((M : Rational)⁻¹) ^ 2) ^ 2
          = (16 : Rational) ^ 2 * ((M : Rational) * (M : Rational)⁻¹) ^ 2 * ((M : Rational)⁻¹) ^ 2 := by
              ring1
      _ = rationalLiteral 256 1 (by decide) * 1 ^ 2 * ((M : Rational)⁻¹) ^ 2 := by rw [hc256, hinv]
      _ = rationalLiteral 256 1 (by decide) * ((M : Rational)⁻¹) ^ 2 := by ring1
  rw [h256] at hleftClose
  let d := Equivalence.Sampling.emittedSampleIndex prodApprox cmp.rightIndex
  have hprodScale : (1 : Rational) ≤ Horner.Addition.Sequence.expProductErrorScale := by
    decide +kernel
  have hdGe : stage ≤ d :=
    Nat.le_trans cmp.right_ge
      (le_emittedSampleIndex_of_quarterRadius prodApprox _ hprodScale (fun _ => rfl) cmp.rightIndex)
  have hrightEq : (Name.Sampling.approximation prodApprox.toNamed).sample cmp.rightIndex =
      Horner.Sample.sample w d * Horner.Sample.sample w d := by
    rw [Equivalence.Sampling.emittedSample_eq]
    rfl
  rw [hrightEq] at hclose
  refine ⟨d, hdGe, ?_⟩
  have htri := Norm.Bounds.normSq_sub_le_via
    (Horner.Sample.sample w d * Horner.Sample.sample w d) leftVal imaginaryUnit
  have hsymm : normSq (Horner.Sample.sample w d * Horner.Sample.sample w d - leftVal) =
      normSq (leftVal - (Horner.Sample.sample w d * Horner.Sample.sample w d)) := by
    have hneg : Horner.Sample.sample w d * Horner.Sample.sample w d - leftVal =
        -(leftVal - (Horner.Sample.sample w d * Horner.Sample.sample w d)) := by ring1
    rw [hneg, Norm.Basic.normSq_neg]
  rw [hsymm] at htri
  have hsum : normSq (leftVal - (Horner.Sample.sample w d * Horner.Sample.sample w d)) +
      normSq (leftVal - imaginaryUnit) ≤
      1 / (M : Rational) ^ 2 + rationalLiteral 256 1 (by decide) / (M : Rational) ^ 2 :=
    Arithmetic.add_le_add_direct hclose.le hleftClose
  have hmul := Arithmetic.mul_le_mul_of_nonneg_left_direct hsum (by decide +kernel : (0 : Rational) ≤ 2)
  have h514 : 2 * (1 / (M : Rational) ^ 2 + rationalLiteral 256 1 (by decide) / (M : Rational) ^ 2) =
      rationalLiteral 514 1 (by decide) / (M : Rational) ^ 2 := by
    have hc : (2 : Rational) * (1 + rationalLiteral 256 1 (by decide)) =
        rationalLiteral 514 1 (by decide) := by decide +kernel
    rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
      Fraction.Field.div_eq_mul_inv_direct]
    calc
      2 * (1 * ((M : Rational) ^ 2)⁻¹ + rationalLiteral 256 1 (by decide) * ((M : Rational) ^ 2)⁻¹)
          = (2 * (1 + rationalLiteral 256 1 (by decide))) * ((M : Rational) ^ 2)⁻¹ := by ring1
      _ = rationalLiteral 514 1 (by decide) * ((M : Rational) ^ 2)⁻¹ := by rw [hc]
  rw [h514] at hmul
  exact htri.trans hmul

/-- Every sample of `quarterExpSqApprox` from `stage + 1` onward (`stage ≥ 4`) lies within
`5188 / (2 ^ stage)²` of `i`. -/
private theorem quarterExpSqApprox_sample_close_i (stage k : Nat) (hstage : 4 ≤ stage)
    (hk : stage + 1 ≤ k) :
    normSq (quarterExpSqApprox.sample k - imaginaryUnit) ≤
      eulerScale / (((2 ^ stage : Nat) : Rational) ^ 2) := by
  let M := 2 ^ stage
  have hMpos : 0 < M := Nat.pow_pos (by decide)
  have hMratPos : (0 : Rational) < (M : Rational) := natCast_pos hMpos
  have hMsqPos : (0 : Rational) < (M : Rational) ^ 2 := Arithmetic.pow_pos_direct hMratPos 2
  let w := imaginaryUnit * realPoint (partialAngleSum M M / 2)
  have hw : normSq w ≤ 1 := half_partialAngleSum_unit M M hMpos (Nat.le_refl M)
  obtain ⟨d, hdGe, hwd⟩ := exists_sq_localExp_close_i stage hstage
  let m := Equivalence.Sampling.emittedSampleIndex quarterPolygonApprox k
  have hmStep : k ≤ m + 1 :=
    pred_le_emittedSampleIndex_of_quarterRadius quarterPolygonApprox (fun _ => rfl) k
  have hmGe : stage ≤ m := Nat.le_of_succ_le_succ (Nat.le_trans hk hmStep)
  have hkGeStage : stage ≤ k := Nat.le_trans (Nat.le_succ stage) hk
  let zm := quarterPolygonApprox.sample m
  let zstage := quarterPolygonApprox.sample stage
  have hzmUnit : normSq zm ≤ 1 := quarterPolygonApprox.sample_bounded m
  have hsampleEq : quarterExpApprox.sample k = Horner.Sample.sample zm k := by
    change Horner.Sample.sample ((Name.Sampling.approximation quarterPolygonApprox.toNamed).sample k) k = _
    rw [Equivalence.Sampling.emittedSample_eq]
  have hzm_zstage : normSq (zm - zstage) ≤ 1 / (4 * (M : Rational) ^ 2) := by
    have hlat := quarterPolygonApprox.later_close hmGe
    change normSq (zm - zstage) ≤ quarterRadius (1 / 4) stage at hlat
    rw [quarterRadius_eq_inv_two_pow_sq] at hlat
    have heq : (1 / 4 : Rational) / (M : Rational) ^ 2 = 1 / (4 * (M : Rational) ^ 2) := by
      rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
        Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.inv_mul_direct]
      ring1
    rw [heq] at hlat
    exact hlat
  have hzstage_w : normSq (zstage - w) ≤ 1 / (4 * (M : Rational) ^ 2) := by
    let extra := Rational.Pi.Polygon.dyadicExtra stage
    let polyArea := UnitCircle.Polygon.area extra
    have hdiffEq : zstage - w =
        imaginaryUnit * realPoint ((polyArea - 2 * partialAngleSum M M) / 4) := by
      dsimp only [zstage, w, polyArea, extra]
      rw [quarterPolygonApprox_sample_eq]
      exact imaginary_real_quarter_sub _ _
    rw [hdiffEq, normSq_imaginary_real]
    have hextra : extra + 1 = M := Rational.Pi.Polygon.dyadicExtra_cells stage
    have hupper : 2 * partialAngleSum M M =
        upperIntegral (Rational.Pi.Endpoint.frontier extra).cells := by
      rw [← hextra]
      exact two_mul_partialAngleSum_eq_upperIntegral extra
    have hin := Rational.Pi.Polygon.area_in_frontier extra
    have hwidth := Rational.Pi.Endpoint.frontier_width extra
    rw [hextra] at hwidth
    have hnonneg : 0 ≤ 2 * partialAngleSum M M - polyArea := by
      rw [hupper]
      exact Arithmetic.sub_nonneg_direct hin.2
    have hle : 2 * partialAngleSum M M - polyArea ≤ 2 / (M : Rational) := by
      rw [hupper]
      have hsub := Arithmetic.sub_le_sub_left_direct hin.1
        (upperIntegral (Rational.Pi.Endpoint.frontier extra).cells)
      change upperIntegral (Rational.Pi.Endpoint.frontier extra).cells - polyArea ≤
        (integralBound (Rational.Pi.Endpoint.frontier extra).cells).width at hsub
      rw [hwidth] at hsub
      exact hsub
    have hdivNonneg : 0 ≤ (2 * partialAngleSum M M - polyArea) / 4 :=
      Field.div_nonneg_direct hnonneg (by decide +kernel : (0 : Rational) < 4).le
    have hdivLe : (2 * partialAngleSum M M - polyArea) / 4 ≤ 1 / (2 * (M : Rational)) := by
      apply (Field.div_le_iff_pos (by decide +kernel : (0 : Rational) < 4)).mpr
      have hrhs : (1 / (2 * (M : Rational))) * 4 = 2 / (M : Rational) := by
        rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
          Fraction.Field.inv_mul_direct]
        have h24 : (2 : Rational)⁻¹ * 4 = 2 := by decide +kernel
        calc
          1 * ((2 : Rational)⁻¹ * (M : Rational)⁻¹) * 4
              = ((2 : Rational)⁻¹ * 4) * (M : Rational)⁻¹ := by ring1
          _ = 2 * (M : Rational)⁻¹ := by rw [h24]
      rw [hrhs]
      exact hle
    have hsq := Arithmetic.pow_le_pow_direct hdivNonneg hdivLe 2
    have hnegSq : ((polyArea - 2 * partialAngleSum M M) / 4) ^ 2 =
        ((2 * partialAngleSum M M - polyArea) / 4) ^ 2 := by
      rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
      ring1
    have hrhsSq : (1 / (2 * (M : Rational))) ^ 2 = 1 / (4 * (M : Rational) ^ 2) := by
      rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
        Fraction.Field.inv_mul_direct, Fraction.Field.inv_mul_direct,
        Fraction.Field.inv_pow_direct]
      have h2sq : ((2 : Rational)⁻¹) ^ 2 = (4 : Rational)⁻¹ := by decide +kernel
      calc
        (1 * ((2 : Rational)⁻¹ * (M : Rational)⁻¹)) ^ 2
            = ((2 : Rational)⁻¹) ^ 2 * ((M : Rational)⁻¹) ^ 2 := by ring1
        _ = (4 : Rational)⁻¹ * ((M : Rational)⁻¹) ^ 2 := by rw [h2sq]
        _ = 1 * ((4 : Rational)⁻¹ * ((M : Rational)⁻¹) ^ 2) := by ring1
    rw [hnegSq, ← hrhsSq]
    exact hsq
  have hzm_w : normSq (zm - w) ≤ 1 / (M : Rational) ^ 2 := by
    have htri := Norm.Bounds.normSq_sub_le_via zm zstage w
    have hsum := Arithmetic.add_le_add_direct hzm_zstage hzstage_w
    have hmul := Arithmetic.mul_le_mul_of_nonneg_left_direct hsum (by decide +kernel : (0 : Rational) ≤ 2)
    have hsimp : 2 * (1 / (4 * (M : Rational) ^ 2) + 1 / (4 * (M : Rational) ^ 2)) =
        1 / (M : Rational) ^ 2 := by
      rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
        Fraction.Field.inv_mul_direct]
      have h4 : (2 : Rational) * (4 : Rational)⁻¹ + (2 : Rational) * (4 : Rational)⁻¹ = 1 := by decide +kernel
      calc
        2 * (1 * ((4 : Rational)⁻¹ * ((M : Rational) ^ 2)⁻¹) +
              1 * ((4 : Rational)⁻¹ * ((M : Rational) ^ 2)⁻¹))
            = (2 * (4 : Rational)⁻¹ + 2 * (4 : Rational)⁻¹) * ((M : Rational) ^ 2)⁻¹ := by ring1
        _ = 1 * ((M : Rational) ^ 2)⁻¹ := by rw [h4]
    rw [hsimp] at hmul
    exact htri.trans hmul
  have hsingle : normSq (Horner.Sample.sample zm k - Horner.Sample.sample w d) ≤
      52 / (M : Rational) ^ 2 := by
    have hlat : normSq (Horner.Sample.sample zm k - Horner.Sample.sample zm d) ≤
        10 / (M : Rational) ^ 2 := by
      cases Nat.le_total k d with
      | inl hkd =>
          have hneg : Horner.Sample.sample zm k - Horner.Sample.sample zm d =
              -(Horner.Sample.sample zm d - Horner.Sample.sample zm k) := by ring1
          rw [hneg, Norm.Basic.normSq_neg]
          have h1 := Horner.Sample.sample_later_close zm hzmUnit hkd
          have h2 := quarterRadius_antitone (by decide +kernel : (0 : Rational) ≤ 10) hkGeStage
          rw [quarterRadius_eq_inv_two_pow_sq 10 stage] at h2
          exact h1.trans h2
      | inr hdk =>
          have h1 := Horner.Sample.sample_later_close zm hzmUnit hdk
          have h2 := quarterRadius_antitone (by decide +kernel : (0 : Rational) ≤ 10) hdGe
          rw [quarterRadius_eq_inv_two_pow_sq 10 stage] at h2
          exact h1.trans h2
    have hinp : normSq (Horner.Sample.sample zm d - Horner.Sample.sample w d) ≤
        16 / (M : Rational) ^ 2 := by
      have h1 := Horner.Sample.sample_input_close zm w hzmUnit hw d
      have h2 := Arithmetic.mul_le_mul_of_nonneg_left_direct hzm_w (by decide +kernel : (0 : Rational) ≤ 16)
      have h16 : (16 : Rational) * (1 / (M : Rational) ^ 2) = 16 / (M : Rational) ^ 2 := by
        rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
        ring1
      rw [h16] at h2
      exact h1.trans h2
    have htri := Norm.Bounds.normSq_sub_le_via
      (Horner.Sample.sample zm k) (Horner.Sample.sample zm d) (Horner.Sample.sample w d)
    have hsum := Arithmetic.add_le_add_direct hlat hinp
    have hmul := Arithmetic.mul_le_mul_of_nonneg_left_direct hsum (by decide +kernel : (0 : Rational) ≤ 2)
    have h52 : 2 * (10 / (M : Rational) ^ 2 + 16 / (M : Rational) ^ 2) = 52 / (M : Rational) ^ 2 := by
      rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
        Fraction.Field.div_eq_mul_inv_direct]
      ring1
    rw [h52] at hmul
    exact htri.trans hmul
  let a := Horner.Sample.sample zm k
  let b := Horner.Sample.sample w d
  have hsqDiff : normSq (a * a - b * b) ≤ rationalLiteral 2080 1 (by decide) / (M : Rational) ^ 2 := by
    have hfac : a * a - b * b = (a + b) * (a - b) := by ring1
    rw [hfac, Norm.Basic.normSq_mul]
    have ha : normSq a ≤ 10 := Horner.Sample.sample_bounded zm hzmUnit k
    have hb : normSq b ≤ 10 := Horner.Sample.sample_bounded w hw d
    have hab : normSq (a + b) ≤ 40 := by
      have htri := Norm.Bounds.normSq_add_le_two a b
      have h20 := Arithmetic.add_le_add_direct ha hb
      have h40 := Arithmetic.mul_le_mul_of_nonneg_left_direct h20 (by decide +kernel : (0 : Rational) ≤ 2)
      have hc : (2 : Rational) * (10 + 10) = 40 := by decide +kernel
      rw [hc] at h40
      exact htri.trans h40
    have hmul := Arithmetic.mul_le_mul_direct hab hsingle (Norm.Basic.normSq_nonneg _) (by decide +kernel)
    have h2080 : (40 : Rational) * (52 / (M : Rational) ^ 2) =
        rationalLiteral 2080 1 (by decide) / (M : Rational) ^ 2 := by
      have hc : (40 : Rational) * 52 = rationalLiteral 2080 1 (by decide) := by decide +kernel
      rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
      calc
        40 * (52 * ((M : Rational) ^ 2)⁻¹) = (40 * 52) * ((M : Rational) ^ 2)⁻¹ := by ring1
        _ = rationalLiteral 2080 1 (by decide) * ((M : Rational) ^ 2)⁻¹ := by rw [hc]
    rw [h2080] at hmul
    exact hmul
  change normSq (quarterExpApprox.sample k * quarterExpApprox.sample k - imaginaryUnit) ≤ _
  rw [hsampleEq]
  have htri := Norm.Bounds.normSq_sub_le_via (a * a) (b * b) imaginaryUnit
  have hsum := Arithmetic.add_le_add_direct hsqDiff hwd
  have hmul := Arithmetic.mul_le_mul_of_nonneg_left_direct hsum (by decide +kernel : (0 : Rational) ≤ 2)
  have h5188 : 2 * (rationalLiteral 2080 1 (by decide) / (M : Rational) ^ 2 +
        rationalLiteral 514 1 (by decide) / (M : Rational) ^ 2) =
      eulerScale / (M : Rational) ^ 2 := by
    have hc : (2 : Rational) * (rationalLiteral 2080 1 (by decide) + rationalLiteral 514 1 (by decide)) =
        eulerScale := by decide +kernel
    rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
      Fraction.Field.div_eq_mul_inv_direct]
    calc
      2 * (rationalLiteral 2080 1 (by decide) * ((M : Rational) ^ 2)⁻¹ +
            rationalLiteral 514 1 (by decide) * ((M : Rational) ^ 2)⁻¹)
          = (2 * (rationalLiteral 2080 1 (by decide) + rationalLiteral 514 1 (by decide))) *
              ((M : Rational) ^ 2)⁻¹ := by ring1
      _ = eulerScale * ((M : Rational) ^ 2)⁻¹ := by rw [hc]
  rw [h5188] at hmul
  exact htri.trans hmul

private def quarterExpSq_equivalent_i :
    NamedEquivalent (CoherentNamed.mul quarterExp quarterExp).name (Named.exact imaginaryUnit) := by
  have hbridge : NamedEquivalent (CoherentNamed.mul quarterExp quarterExp).name quarterExpSqApprox.toNamed :=
    Sequence.Arithmetic.Multiplication.Bridge.mulToNamed_equivalent_pointwise
      quarterExpApprox quarterExpApprox quarterExpSqApprox (fun _ => rfl)
  have happrox : NamedEquivalent quarterExpSqApprox.toNamed (Named.exact imaginaryUnit) := by
    refine ⟨fun leftStart rightStart target hpos => ?_⟩
    let stage := Geometric.Search.firstQuarterBelow eulerScale (4 + leftStart) target
    have hstageGe4 : 4 ≤ stage :=
      Nat.le_trans (Nat.le_add_right 4 leftStart)
        (Geometric.Search.firstQuarterBelow_ge eulerScale (4 + leftStart) target)
    have hstageGeLeft : leftStart ≤ stage + 1 :=
      Nat.le_trans (Nat.le_add_left leftStart 4)
        (Nat.le_trans (Geometric.Search.firstQuarterBelow_ge eulerScale (4 + leftStart) target)
          (Nat.le_succ stage))
    have hacc : quarterRadius eulerScale stage < target :=
      Geometric.Search.firstQuarterBelow_accurate eulerScale eulerScale_nonneg (4 + leftStart) target hpos
    refine ⟨stage + 1, rightStart, hstageGeLeft, Nat.le_refl rightStart, ?_⟩
    intro leftLater _ hleft _
    change normSq ((Name.Sampling.approximation quarterExpSqApprox.toNamed).sample leftLater - imaginaryUnit) <
      target
    rw [Equivalence.Sampling.emittedSample_eq]
    have hmGe : stage + 1 ≤ Equivalence.Sampling.emittedSampleIndex quarterExpSqApprox leftLater :=
      Nat.le_trans hleft
        (le_emittedSampleIndex_of_quarterRadius quarterExpSqApprox quarterExpSqScale
          quarterExpSqScale_ge_one (fun _ => rfl) leftLater)
    have hclose := quarterExpSqApprox_sample_close_i stage
      (Equivalence.Sampling.emittedSampleIndex quarterExpSqApprox leftLater) hstageGe4 hmGe
    rw [← quarterRadius_eq_inv_two_pow_sq] at hclose
    exact hclose.trans_lt hacc
  exact hbridge.trans happrox

private def quarterPolygon_equivalent_mul :
    NamedEquivalent quarterPolygonCoherent.name
      (CoherentNamed.mul (CoherentNamed.Coherence.exact quarter_unit_factor) Pi.Polygon.named).name := by
  let exactApprox : ApproximationData :=
    { sample := fun _ => quarter_unit_factor
      radiusSq := fun _ => 0
      radiusSq_nonneg := fun _ => Basic.le_refl 0
      later_close := by
        intro _ _ _
        have hz : quarter_unit_factor - quarter_unit_factor = 0 := by ring1
        rw [hz, Norm.Basic.normSq_zero]
      refineIndex := fun current _ _ => current
      refineIndex_ge := fun current _ _ => Nat.le_refl current
      refineIndex_accurate := fun _ _ hpos => hpos
      centerBound := 1 / 16
      centerBound_nonneg := by decide +kernel
      sample_bounded := by
        intro _
        rw [normSq_quarter_unit_factor] }
  have hexactEq : NamedEquivalent exactApprox.toNamed
      (CoherentNamed.Coherence.exact quarter_unit_factor).name := by
    refine ⟨fun l r _ hpos => ⟨l, r, Nat.le_refl l, Nat.le_refl r, ?_⟩⟩
    intro ll _ _ _
    change normSq ((Name.Sampling.approximation exactApprox.toNamed).sample ll - quarter_unit_factor) < _
    rw [Equivalence.Sampling.emittedSample_eq]
    change normSq (quarter_unit_factor - quarter_unit_factor) < _
    have hz : quarter_unit_factor - quarter_unit_factor = 0 := by ring1
    rw [hz, Norm.Basic.normSq_zero]
    exact hpos
  have hbridge : NamedEquivalent
      (CoherentNamed.mul (CoherentNamed.ofApproximation exactApprox) Pi.Polygon.named).name
      quarterPolygonCoherent.name :=
    Sequence.Arithmetic.Multiplication.Bridge.mulToNamed_equivalent_pointwise
      exactApprox Pi.Polygon.approximation quarterPolygonApprox (fun _ => rfl)
  have hmulEq : NamedEquivalent
      (CoherentNamed.mul (CoherentNamed.ofApproximation exactApprox) Pi.Polygon.named).name
      (CoherentNamed.mul (CoherentNamed.Coherence.exact quarter_unit_factor) Pi.Polygon.named).name :=
    Congruence.coherentMul_respects
      (CoherentNamed.ofApproximation exactApprox)
      (CoherentNamed.Coherence.exact quarter_unit_factor)
      Pi.Polygon.named Pi.Polygon.named hexactEq (NamedEquivalent.refl _)
  exact hbridge.symm.trans hmulEq

private def exact_mul_exact (a b : Canonical) :
    NamedEquivalent
      (CoherentNamed.mul (CoherentNamed.Coherence.exact a) (CoherentNamed.Coherence.exact b)).name
      (CoherentNamed.Coherence.exact (a * b)).name := by
  refine ⟨fun l r _ hpos => ⟨l, r, Nat.le_refl l, Nat.le_refl r, ?_⟩⟩
  intro ll _ _ _
  let prod := CoherentNamed.mul (CoherentNamed.Coherence.exact a) (CoherentNamed.Coherence.exact b)
  let s := (Name.Sampling.approximation prod.name).sample ll
  have hposs : prod.name.process.Possible prod.name.state s :=
    Process.Sampling.witnessAt_possible_start prod.name.process prod.name.state ll
  rcases hposs with ⟨u, v, hu, hv, heq⟩
  change u = a at hu
  change v = b at hv
  change normSq (s - a * b) < _
  rw [heq, hu, hv]
  have hz : a * b - a * b = 0 := by ring1
  rw [hz, Norm.Basic.normSq_zero]
  exact hpos

private def exact_add_exact (a b : Canonical) :
    NamedEquivalent
      (CoherentNamed.add (CoherentNamed.Coherence.exact a) (CoherentNamed.Coherence.exact b)).name
      (CoherentNamed.Coherence.exact (a + b)).name := by
  refine ⟨fun l r _ hpos => ⟨l, r, Nat.le_refl l, Nat.le_refl r, ?_⟩⟩
  intro ll _ _ _
  let sum := CoherentNamed.add (CoherentNamed.Coherence.exact a) (CoherentNamed.Coherence.exact b)
  let s := (Name.Sampling.approximation sum.name).sample ll
  have hposs : sum.name.process.Possible sum.name.state s :=
    Process.Sampling.witnessAt_possible_start sum.name.process sum.name.state ll
  rcases hposs with ⟨u, v, hu, hv, heq⟩
  change u = a at hu
  change v = b at hv
  change normSq (s - (a + b)) < _
  rw [heq, hu, hv]
  have hz : (a + b) - (a + b) = 0 := by ring1
  rw [hz, Norm.Basic.normSq_zero]
  exact hpos

private def exact_neg (a : Canonical) :
    NamedEquivalent
      (CoherentNamed.neg (CoherentNamed.Coherence.exact a)).name
      (CoherentNamed.Coherence.exact (-a)).name := by
  refine ⟨fun l r _ hpos => ⟨l, r, Nat.le_refl l, Nat.le_refl r, ?_⟩⟩
  intro ll _ _ _
  let ng := CoherentNamed.neg (CoherentNamed.Coherence.exact a)
  let s := (Name.Sampling.approximation ng.name).sample ll
  have hposs : ng.name.process.Possible ng.name.state s :=
    Process.Sampling.witnessAt_possible_start ng.name.process ng.name.state ll
  rcases hposs with ⟨u, hu, heq⟩
  change u = a at hu
  change normSq (s - (-a)) < _
  rw [heq, hu]
  have hz : (-a) - (-a) = 0 := by ring1
  rw [hz, Norm.Basic.normSq_zero]
  exact hpos

private def exact_mul_add_right (a b : Canonical) (x : CoherentNamed) :
    NamedEquivalent
      (CoherentNamed.add
        (CoherentNamed.mul (CoherentNamed.Coherence.exact a) x)
        (CoherentNamed.mul (CoherentNamed.Coherence.exact b) x)).name
      (CoherentNamed.mul (CoherentNamed.Coherence.exact (a + b)) x).name := by
  let ea := CoherentNamed.Coherence.exact a
  let eb := CoherentNamed.Coherence.exact b
  let eab := CoherentNamed.Coherence.exact (a + b)
  have hswap1 : NamedEquivalent
      (CoherentNamed.add (CoherentNamed.mul ea x) (CoherentNamed.mul eb x)).name
      (CoherentNamed.add (CoherentNamed.mul x ea) (CoherentNamed.mul x eb)).name :=
    Sum.Congruence.coherentAdd_respects
      (CoherentNamed.mul ea x) (CoherentNamed.mul x ea)
      (CoherentNamed.mul eb x) (CoherentNamed.mul x eb)
      (Laws.coherentMul_comm ea x) (Laws.coherentMul_comm eb x)
  have hdist : NamedEquivalent
      (CoherentNamed.add (CoherentNamed.mul x ea) (CoherentNamed.mul x eb)).name
      (CoherentNamed.mul x (CoherentNamed.add ea eb)).name :=
    (Name.Coherent.Law.Arithmetic.multiplication_distributive x ea eb).equivalent.symm
  have hswap2 : NamedEquivalent
      (CoherentNamed.mul x (CoherentNamed.add ea eb)).name
      (CoherentNamed.mul (CoherentNamed.add ea eb) x).name :=
    Laws.coherentMul_comm x (CoherentNamed.add ea eb)
  have hcombine : NamedEquivalent
      (CoherentNamed.mul (CoherentNamed.add ea eb) x).name
      (CoherentNamed.mul eab x).name :=
    Congruence.coherentMul_respects
      (CoherentNamed.add ea eb) eab x x (exact_add_exact a b) (NamedEquivalent.refl x.name)
  exact hswap1.trans (hdist.trans (hswap2.trans hcombine))

public section

/-- The half-pi channel on the polygon construction: `(1 / 2) * Pi.Polygon.named`. -/
@[expose] def halfPiPolygon : CoherentNamed :=
  CoherentNamed.mul (CoherentNamed.Coherence.exact half) Pi.Polygon.named

/-- The half-pi channel on the integral construction: `(1 / 2) * Pi.Integral.named`. -/
@[expose] def halfPiIntegral : CoherentNamed :=
  CoherentNamed.mul (CoherentNamed.Coherence.exact half) Pi.Integral.named

/-- Certified half-turn Euler identity `exp(i · π / 2) = i` on `Pi.Polygon.named`. -/
def exp_i_half_pi_polygon :
    NamedEquivalent (Trigonometric.Name.positivePhase halfPiPolygon).name (Named.exact imaginaryUnit) := by
  have hquarterSum : quarter_unit_factor + quarter_unit_factor = imaginaryUnit * half := by
    decide +kernel
  have hrotEq : NamedEquivalent
      (CoherentNamed.add quarterPolygonCoherent quarterPolygonCoherent).name
      (CoherentNamed.rotate halfPiPolygon).name := by
    have h1 := Sum.Congruence.coherentAdd_respects
      quarterPolygonCoherent
      (CoherentNamed.mul (CoherentNamed.Coherence.exact quarter_unit_factor) Pi.Polygon.named)
      quarterPolygonCoherent
      (CoherentNamed.mul (CoherentNamed.Coherence.exact quarter_unit_factor) Pi.Polygon.named)
      quarterPolygon_equivalent_mul quarterPolygon_equivalent_mul
    have h2 := exact_mul_add_right quarter_unit_factor quarter_unit_factor Pi.Polygon.named
    rw [hquarterSum] at h2
    have h3 : NamedEquivalent
        (CoherentNamed.mul (CoherentNamed.Coherence.exact (imaginaryUnit * half)) Pi.Polygon.named).name
        (CoherentNamed.mul
          (CoherentNamed.mul (CoherentNamed.Coherence.exact imaginaryUnit) (CoherentNamed.Coherence.exact half))
          Pi.Polygon.named).name :=
      Congruence.coherentMul_respects
        (CoherentNamed.Coherence.exact (imaginaryUnit * half))
        (CoherentNamed.mul (CoherentNamed.Coherence.exact imaginaryUnit) (CoherentNamed.Coherence.exact half))
        Pi.Polygon.named Pi.Polygon.named
        (exact_mul_exact imaginaryUnit half).symm (NamedEquivalent.refl Pi.Polygon.named.name)
    have h4 := Laws.coherentMul_assoc
      (CoherentNamed.Coherence.exact imaginaryUnit) (CoherentNamed.Coherence.exact half) Pi.Polygon.named
    exact h1.trans (h2.trans (h3.trans h4))
  have hexp1 : NamedEquivalent
      (Trigonometric.Name.positivePhase halfPiPolygon).name
      (Range.Coherent.exp (CoherentNamed.add quarterPolygonCoherent quarterPolygonCoherent).name).name :=
    Range.Congruence.automaticExp_respects
      (CoherentNamed.rotate halfPiPolygon)
      (CoherentNamed.add quarterPolygonCoherent quarterPolygonCoherent)
      hrotEq.symm
  have hexp2 : NamedEquivalent
      (Range.Coherent.exp (CoherentNamed.add quarterPolygonCoherent quarterPolygonCoherent).name).name
      (CoherentNamed.mul
        (Range.Coherent.exp quarterPolygonCoherent.name)
        (Range.Coherent.exp quarterPolygonCoherent.name)).name :=
    (Range.Addition.automaticExp_add quarterPolygonCoherent quarterPolygonCoherent).symm
  have htoLocal : NamedEquivalent
      (Range.Coherent.exp quarterPolygonCoherent.name).name quarterExp.name :=
    Range.Congruence.automaticExp_toLocal quarterPolygonCoherent quarterPolygon_unitDisk
  have hexp3 : NamedEquivalent
      (CoherentNamed.mul
        (Range.Coherent.exp quarterPolygonCoherent.name)
        (Range.Coherent.exp quarterPolygonCoherent.name)).name
      (CoherentNamed.mul quarterExp quarterExp).name :=
    Congruence.coherentMul_respects
      (Range.Coherent.exp quarterPolygonCoherent.name) quarterExp
      (Range.Coherent.exp quarterPolygonCoherent.name) quarterExp
      htoLocal htoLocal
  exact hexp1.trans (hexp2.trans (hexp3.trans quarterExpSq_equivalent_i))

section
attribute [local irreducible] Range.Name.named

private def exp_respects_coherent (x y : CoherentNamed)
    (heq : NamedEquivalent x.name y.name) :
    NamedEquivalent (Range.Coherent.exp x.name).name (Range.Coherent.exp y.name).name :=
  Range.Congruence.automaticExp_respects x y heq

private def exp_add_self (x : CoherentNamed) :
    NamedEquivalent
      (Range.Coherent.exp (CoherentNamed.add x x).name).name
      (CoherentNamed.mul (Range.Coherent.exp x.name) (Range.Coherent.exp x.name)).name :=
  (Range.Addition.automaticExp_add x x).symm

private def exp_mul_exp_neg (x : CoherentNamed) :
    NamedEquivalent
      (CoherentNamed.mul (Range.Coherent.exp x.name)
        (Range.Coherent.exp (CoherentNamed.neg x).name)).name
      (CoherentNamed.Coherence.exact (1 : Canonical)).name :=
  Purelib.Approximation.ElementaryFunction.Exponential.Operational.Inverse.automaticExp_mul_neg x

private def positivePhase_respects (left right : CoherentNamed)
    (heq : NamedEquivalent left.name right.name) :
    NamedEquivalent (Trigonometric.Name.positivePhase left).name
      (Trigonometric.Name.positivePhase right).name := by
  have hrot : NamedEquivalent (CoherentNamed.rotate left).name (CoherentNamed.rotate right).name :=
    Congruence.coherentMul_respects
      (CoherentNamed.Coherence.exact imaginaryUnit) (CoherentNamed.Coherence.exact imaginaryUnit)
      left right (NamedEquivalent.refl _) heq
  exact Range.Congruence.automaticExp_respects
    (CoherentNamed.rotate left) (CoherentNamed.rotate right) hrot

private def euler_of_half_turn (channel : CoherentNamed)
    (hhalf : NamedEquivalent
      (Trigonometric.Name.positivePhase
        (CoherentNamed.mul (CoherentNamed.Coherence.exact half) channel)).name
      (Named.exact imaginaryUnit)) :
    NamedEquivalent (Trigonometric.Name.positivePhase channel).name (Named.exact (-1)) := by
  let halfCh := CoherentNamed.mul (CoherentNamed.Coherence.exact half) channel
  have hhalfSum : half + half = 1 := by decide +kernel
  have hadd : NamedEquivalent (CoherentNamed.add halfCh halfCh).name channel.name := by
    have h1 := exact_mul_add_right half half channel
    rw [hhalfSum] at h1
    exact h1.trans (Arithmetic.Mul.coherentMul_one_left channel)
  have hrotAdd : NamedEquivalent
      (CoherentNamed.add (CoherentNamed.rotate halfCh) (CoherentNamed.rotate halfCh)).name
      (CoherentNamed.rotate channel).name := by
    have h1 := (Name.Coherent.Law.Arithmetic.multiplication_distributive
      (CoherentNamed.Coherence.exact imaginaryUnit) halfCh halfCh).equivalent.symm
    have h2 := Congruence.coherentMul_respects
      (CoherentNamed.Coherence.exact imaginaryUnit) (CoherentNamed.Coherence.exact imaginaryUnit)
      (CoherentNamed.add halfCh halfCh) channel (NamedEquivalent.refl _) hadd
    exact h1.trans h2
  let rh := CoherentNamed.rotate halfCh
  have hexp1 : NamedEquivalent
      (Trigonometric.Name.positivePhase channel).name
      (Range.Coherent.exp (CoherentNamed.add rh rh).name).name :=
    exp_respects_coherent (CoherentNamed.rotate channel) (CoherentNamed.add rh rh) hrotAdd.symm
  have hexp2 : NamedEquivalent
      (Range.Coherent.exp (CoherentNamed.add rh rh).name).name
      (CoherentNamed.mul (Trigonometric.Name.positivePhase halfCh)
        (Trigonometric.Name.positivePhase halfCh)).name :=
    exp_add_self rh
  have hmul : NamedEquivalent
      (CoherentNamed.mul (Trigonometric.Name.positivePhase halfCh)
        (Trigonometric.Name.positivePhase halfCh)).name
      (CoherentNamed.mul (CoherentNamed.Coherence.exact imaginaryUnit)
        (CoherentNamed.Coherence.exact imaginaryUnit)).name :=
    Congruence.coherentMul_respects
      (Trigonometric.Name.positivePhase halfCh) (CoherentNamed.Coherence.exact imaginaryUnit)
      (Trigonometric.Name.positivePhase halfCh) (CoherentNamed.Coherence.exact imaginaryUnit)
      hhalf hhalf
  have hii : imaginaryUnit * imaginaryUnit = -1 := by decide +kernel
  have hres : NamedEquivalent
      (CoherentNamed.mul (CoherentNamed.Coherence.exact imaginaryUnit)
        (CoherentNamed.Coherence.exact imaginaryUnit)).name
      (Named.exact (-1)) := by
    have h := exact_mul_exact imaginaryUnit imaginaryUnit
    rw [hii] at h
    exact h
  exact hexp1.trans (hexp2.trans (hmul.trans hres))

/-- Certified half-turn Euler identity `exp(i · π / 2) = i` on `Pi.Integral.named`. -/
def exp_i_half_pi_integral :
    NamedEquivalent (Trigonometric.Name.positivePhase halfPiIntegral).name (Named.exact imaginaryUnit) := by
  have hpi : NamedEquivalent halfPiIntegral.name halfPiPolygon.name :=
    Congruence.coherentMul_respects
      (CoherentNamed.Coherence.exact half) (CoherentNamed.Coherence.exact half)
      Pi.Integral.named Pi.Polygon.named
      (NamedEquivalent.refl _) Pi.Comparison.polygon_equivalent_integral.symm
  exact (positivePhase_respects halfPiIntegral halfPiPolygon hpi).trans exp_i_half_pi_polygon

/-- Certified Euler identity `exp(i · π) = -1` on `Pi.Polygon.named`. -/
def euler_identity_polygon :
    NamedEquivalent (Trigonometric.Name.positivePhase Pi.Polygon.named).name (Named.exact (-1)) :=
  euler_of_half_turn Pi.Polygon.named exp_i_half_pi_polygon

/-- Certified Euler identity `exp(i · π) = -1` on `Pi.Integral.named`. -/
def euler_identity_integral :
    NamedEquivalent (Trigonometric.Name.positivePhase Pi.Integral.named).name (Named.exact (-1)) :=
  (positivePhase_respects Pi.Integral.named Pi.Polygon.named
    Pi.Comparison.polygon_equivalent_integral.symm).trans euler_identity_polygon

/-- Certified negative-phase Euler identity `exp(-i · π) = -1` on any coherent pi channel. -/
private def euler_neg_of_pos (channel : CoherentNamed)
    (hpos : NamedEquivalent (Trigonometric.Name.positivePhase channel).name (Named.exact (-1))) :
    NamedEquivalent (Trigonometric.Name.negativePhase channel).name (Named.exact (-1)) := by
  let r := CoherentNamed.rotate channel
  let p := Range.Coherent.exp r.name
  let n := Range.Coherent.exp (CoherentNamed.neg r).name
  let em1 := CoherentNamed.Coherence.exact (-1 : Canonical)
  let e1 := CoherentNamed.Coherence.exact (1 : Canonical)
  have hinv : NamedEquivalent (CoherentNamed.mul p n).name e1.name :=
    exp_mul_exp_neg r
  have hneg1 : NamedEquivalent
      (CoherentNamed.mul em1 (CoherentNamed.mul p n)).name
      (CoherentNamed.mul em1 e1).name :=
    Congruence.coherentMul_respects em1 em1 (CoherentNamed.mul p n) e1
      (NamedEquivalent.refl em1.name) hinv
  have hleft1 : NamedEquivalent
      (CoherentNamed.mul em1 (CoherentNamed.mul p n)).name
      (CoherentNamed.mul (CoherentNamed.mul em1 p) n).name :=
    (Laws.coherentMul_assoc em1 p n).symm
  have hleft2 : NamedEquivalent
      (CoherentNamed.mul (CoherentNamed.mul em1 p) n).name
      (CoherentNamed.mul (CoherentNamed.mul em1 em1) n).name :=
    Congruence.coherentMul_respects (CoherentNamed.mul em1 p) (CoherentNamed.mul em1 em1) n n
      (Congruence.coherentMul_respects em1 em1 p em1 (NamedEquivalent.refl em1.name) hpos)
      (NamedEquivalent.refl n.name)
  have hm1m1 : (-1 : Canonical) * (-1 : Canonical) = 1 := by decide +kernel
  have hleft3 : NamedEquivalent
      (CoherentNamed.mul (CoherentNamed.mul em1 em1) n).name
      (CoherentNamed.mul e1 n).name := by
    have h := exact_mul_exact (-1 : Canonical) (-1 : Canonical)
    rw [hm1m1] at h
    exact Congruence.coherentMul_respects (CoherentNamed.mul em1 em1) e1 n n h
      (NamedEquivalent.refl n.name)
  have hleft4 : NamedEquivalent (CoherentNamed.mul e1 n).name n.name :=
    Arithmetic.Mul.coherentMul_one_left n
  have hright : NamedEquivalent (CoherentNamed.mul em1 e1).name (Named.exact (-1)) := by
    have h := exact_mul_exact (-1 : Canonical) (1 : Canonical)
    have h1 : (-1 : Canonical) * 1 = -1 := by decide +kernel
    rw [h1] at h
    exact h
  exact (hleft1.trans (hleft2.trans (hleft3.trans hleft4))).symm.trans (hneg1.trans hright)

end

/-- Certified negative-phase identity `exp(-i · π) = -1` on `Pi.Polygon.named`. -/
def euler_neg_identity_polygon :
    NamedEquivalent (Trigonometric.Name.negativePhase Pi.Polygon.named).name (Named.exact (-1)) :=
  euler_neg_of_pos Pi.Polygon.named euler_identity_polygon

/-- Certified negative-phase identity `exp(-i · π) = -1` on `Pi.Integral.named`. -/
def euler_neg_identity_integral :
    NamedEquivalent (Trigonometric.Name.negativePhase Pi.Integral.named).name (Named.exact (-1)) :=
  euler_neg_of_pos Pi.Integral.named euler_identity_integral

private def cosine_of_euler (channel : CoherentNamed)
    (hpos : NamedEquivalent (Trigonometric.Name.positivePhase channel).name (Named.exact (-1)))
    (hneg : NamedEquivalent (Trigonometric.Name.negativePhase channel).name (Named.exact (-1))) :
    NamedEquivalent (Trigonometric.Name.cosine channel).name (Named.exact (-1)) := by
  let p := Trigonometric.Name.positivePhase channel
  let n := Trigonometric.Name.negativePhase channel
  let em1 := CoherentNamed.Coherence.exact (-1 : Canonical)
  let ehalf := CoherentNamed.Coherence.exact half
  have hsum : NamedEquivalent (CoherentNamed.add p n).name
      (CoherentNamed.Coherence.exact ((-1 : Canonical) + (-1 : Canonical))).name :=
    (Sum.Congruence.coherentAdd_respects p em1 n em1 hpos hneg).trans
      (exact_add_exact (-1 : Canonical) (-1 : Canonical))
  have hmul : NamedEquivalent (Trigonometric.Name.cosine channel).name
      (CoherentNamed.Coherence.exact (((-1 : Canonical) + (-1 : Canonical)) * half)).name :=
    (Congruence.coherentMul_respects (CoherentNamed.add p n)
      (CoherentNamed.Coherence.exact ((-1 : Canonical) + (-1 : Canonical)))
      ehalf ehalf hsum (NamedEquivalent.refl ehalf.name)).trans
      (exact_mul_exact ((-1 : Canonical) + (-1 : Canonical)) half)
  have hval : ((-1 : Canonical) + (-1 : Canonical)) * half = -1 := by decide +kernel
  rw [hval] at hmul
  exact hmul

private def sine_of_euler (channel : CoherentNamed)
    (hpos : NamedEquivalent (Trigonometric.Name.positivePhase channel).name (Named.exact (-1)))
    (hneg : NamedEquivalent (Trigonometric.Name.negativePhase channel).name (Named.exact (-1))) :
    NamedEquivalent (Trigonometric.Name.sine channel).name (Named.exact 0) := by
  let p := Trigonometric.Name.positivePhase channel
  let n := Trigonometric.Name.negativePhase channel
  let em1 := CoherentNamed.Coherence.exact (-1 : Canonical)
  let einv := CoherentNamed.Coherence.exact inverseTwoI
  have hsub : NamedEquivalent (CoherentNamed.sub p n).name (CoherentNamed.sub em1 em1).name :=
    (Name.Coherent.Law.Arithmetic.subtraction_respects p em1 n em1 hpos hneg).equivalent
  have hsubExact : NamedEquivalent (CoherentNamed.sub em1 em1).name
      (CoherentNamed.Coherence.exact ((-1 : Canonical) + -(-1 : Canonical))).name := by
    have h1 : NamedEquivalent (CoherentNamed.add em1 (CoherentNamed.neg em1)).name
        (CoherentNamed.add em1 (CoherentNamed.Coherence.exact (-(-1 : Canonical)))).name :=
      Sum.Congruence.coherentAdd_respects em1 em1 (CoherentNamed.neg em1)
        (CoherentNamed.Coherence.exact (-(-1 : Canonical)))
        (NamedEquivalent.refl em1.name) (exact_neg (-1 : Canonical))
    exact h1.trans (exact_add_exact (-1 : Canonical) (-(-1 : Canonical)))
  have hdiff : NamedEquivalent (CoherentNamed.sub p n).name
      (CoherentNamed.Coherence.exact ((-1 : Canonical) + -(-1 : Canonical))).name :=
    hsub.trans hsubExact
  have hmul : NamedEquivalent (Trigonometric.Name.sine channel).name
      (CoherentNamed.Coherence.exact (((-1 : Canonical) + -(-1 : Canonical)) * inverseTwoI)).name :=
    (Congruence.coherentMul_respects (CoherentNamed.sub p n)
      (CoherentNamed.Coherence.exact ((-1 : Canonical) + -(-1 : Canonical)))
      einv einv hdiff (NamedEquivalent.refl einv.name)).trans
      (exact_mul_exact ((-1 : Canonical) + -(-1 : Canonical)) inverseTwoI)
  have hval : ((-1 : Canonical) + -(-1 : Canonical)) * inverseTwoI = 0 := by decide +kernel
  rw [hval] at hmul
  exact hmul

/-- Certified `cos(π) = -1` on `Pi.Polygon.named`. -/
def cosine_pi_polygon :
    NamedEquivalent (Trigonometric.Name.cosine Pi.Polygon.named).name (Named.exact (-1)) :=
  cosine_of_euler Pi.Polygon.named euler_identity_polygon euler_neg_identity_polygon

/-- Certified `cos(π) = -1` on `Pi.Integral.named`. -/
def cosine_pi_integral :
    NamedEquivalent (Trigonometric.Name.cosine Pi.Integral.named).name (Named.exact (-1)) :=
  cosine_of_euler Pi.Integral.named euler_identity_integral euler_neg_identity_integral

/-- Certified `sin(π) = 0` on `Pi.Polygon.named`. -/
def sine_pi_polygon :
    NamedEquivalent (Trigonometric.Name.sine Pi.Polygon.named).name (Named.exact 0) :=
  sine_of_euler Pi.Polygon.named euler_identity_polygon euler_neg_identity_polygon

/-- Certified `sin(π) = 0` on `Pi.Integral.named`. -/
def sine_pi_integral :
    NamedEquivalent (Trigonometric.Name.sine Pi.Integral.named).name (Named.exact 0) :=
  sine_of_euler Pi.Integral.named euler_identity_integral euler_neg_identity_integral

/-- For every `stage ≥ 4` and `d ≥ stage`, the fourth power of
`truncatedExp (i · area(stage) / 4) (d + 1)` lies within `1047976 / (2 ^ stage)²` of `-1`. -/
theorem truncatedExp_i_quarter_area_pow4_close_neg_one (stage d : Nat)
    (hstage : 4 ≤ stage) (hd : stage ≤ d) :
    let z := imaginaryUnit *
      realPoint (UnitCircle.Polygon.area (Rational.Pi.Polygon.dyadicExtra stage) / 4)
    normSq ((Taylor.Basic.truncatedExp z (d + 1)) ^ 4 - (-1 : Canonical)) ≤
      rationalLiteral 1047976 1 (by decide) / (((2 ^ stage : Nat) : Rational) ^ 2) := by
  let M := 2 ^ stage
  have hMpos : 0 < M := Nat.pow_pos (by decide)
  let w := imaginaryUnit * realPoint (partialAngleSum M M / 2)
  have hw : normSq w ≤ 1 := half_partialAngleSum_unit M M hMpos (Nat.le_refl M)
  obtain ⟨d0, hd0Ge, hwd0⟩ := exists_sq_localExp_close_i stage hstage
  let z := quarterPolygonApprox.sample stage
  have hzUnit : normSq z ≤ 1 := quarterPolygonApprox.sample_bounded stage
  have hz_w : normSq (z - w) ≤ 1 / (4 * (M : Rational) ^ 2) := by
    let extra := Rational.Pi.Polygon.dyadicExtra stage
    let polyArea := UnitCircle.Polygon.area extra
    have hdiffEq : z - w =
        imaginaryUnit * realPoint ((polyArea - 2 * partialAngleSum M M) / 4) := by
      dsimp only [z, w, polyArea, extra]
      rw [quarterPolygonApprox_sample_eq]
      exact imaginary_real_quarter_sub _ _
    rw [hdiffEq, normSq_imaginary_real]
    have hextra : extra + 1 = M := Rational.Pi.Polygon.dyadicExtra_cells stage
    have hupper : 2 * partialAngleSum M M =
        upperIntegral (Rational.Pi.Endpoint.frontier extra).cells := by
      rw [← hextra]
      exact two_mul_partialAngleSum_eq_upperIntegral extra
    have hin := Rational.Pi.Polygon.area_in_frontier extra
    have hwidth := Rational.Pi.Endpoint.frontier_width extra
    rw [hextra] at hwidth
    have hnonneg : 0 ≤ 2 * partialAngleSum M M - polyArea := by
      rw [hupper]
      exact Arithmetic.sub_nonneg_direct hin.2
    have hle : 2 * partialAngleSum M M - polyArea ≤ 2 / (M : Rational) := by
      rw [hupper]
      have hsub := Arithmetic.sub_le_sub_left_direct hin.1
        (upperIntegral (Rational.Pi.Endpoint.frontier extra).cells)
      change upperIntegral (Rational.Pi.Endpoint.frontier extra).cells - polyArea ≤
        (integralBound (Rational.Pi.Endpoint.frontier extra).cells).width at hsub
      rw [hwidth] at hsub
      exact hsub
    have hdivNonneg : 0 ≤ (2 * partialAngleSum M M - polyArea) / 4 :=
      Field.div_nonneg_direct hnonneg (by decide +kernel : (0 : Rational) < 4).le
    have hdivLe : (2 * partialAngleSum M M - polyArea) / 4 ≤ 1 / (2 * (M : Rational)) := by
      apply (Field.div_le_iff_pos (by decide +kernel : (0 : Rational) < 4)).mpr
      have hrhs : (1 / (2 * (M : Rational))) * 4 = 2 / (M : Rational) := by
        rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
          Fraction.Field.inv_mul_direct]
        have h24 : (2 : Rational)⁻¹ * 4 = 2 := by decide +kernel
        calc
          1 * ((2 : Rational)⁻¹ * (M : Rational)⁻¹) * 4
              = ((2 : Rational)⁻¹ * 4) * (M : Rational)⁻¹ := by ring1
          _ = 2 * (M : Rational)⁻¹ := by rw [h24]
      rw [hrhs]
      exact hle
    have hsq := Arithmetic.pow_le_pow_direct hdivNonneg hdivLe 2
    have hnegSq : ((polyArea - 2 * partialAngleSum M M) / 4) ^ 2 =
        ((2 * partialAngleSum M M - polyArea) / 4) ^ 2 := by
      rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
      ring1
    have hrhsSq : (1 / (2 * (M : Rational))) ^ 2 = 1 / (4 * (M : Rational) ^ 2) := by
      rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
        Fraction.Field.inv_mul_direct, Fraction.Field.inv_mul_direct,
        Fraction.Field.inv_pow_direct]
      have h2sq : ((2 : Rational)⁻¹) ^ 2 = (4 : Rational)⁻¹ := by decide +kernel
      calc
        (1 * ((2 : Rational)⁻¹ * (M : Rational)⁻¹)) ^ 2
            = ((2 : Rational)⁻¹) ^ 2 * ((M : Rational)⁻¹) ^ 2 := by ring1
        _ = (4 : Rational)⁻¹ * ((M : Rational)⁻¹) ^ 2 := by rw [h2sq]
        _ = 1 * ((4 : Rational)⁻¹ * ((M : Rational)⁻¹) ^ 2) := by ring1
    rw [hnegSq, ← hrhsSq]
    exact hsq
  have hsingle : normSq (Horner.Sample.sample z d - Horner.Sample.sample w d0) ≤
      52 / (M : Rational) ^ 2 := by
    have hlat : normSq (Horner.Sample.sample z d - Horner.Sample.sample z d0) ≤
        10 / (M : Rational) ^ 2 := by
      cases Nat.le_total d d0 with
      | inl hdd0 =>
          have hneg : Horner.Sample.sample z d - Horner.Sample.sample z d0 =
              -(Horner.Sample.sample z d0 - Horner.Sample.sample z d) := by ring1
          rw [hneg, Norm.Basic.normSq_neg]
          have h1 := Horner.Sample.sample_later_close z hzUnit hdd0
          have h2 := quarterRadius_antitone (by decide +kernel : (0 : Rational) ≤ 10) hd
          rw [quarterRadius_eq_inv_two_pow_sq 10 stage] at h2
          exact h1.trans h2
      | inr hd0d =>
          have h1 := Horner.Sample.sample_later_close z hzUnit hd0d
          have h2 := quarterRadius_antitone (by decide +kernel : (0 : Rational) ≤ 10) hd0Ge
          rw [quarterRadius_eq_inv_two_pow_sq 10 stage] at h2
          exact h1.trans h2
    have hinp : normSq (Horner.Sample.sample z d0 - Horner.Sample.sample w d0) ≤
        16 / (M : Rational) ^ 2 := by
      have h1 := Horner.Sample.sample_input_close z w hzUnit hw d0
      have hle1 : 1 / (4 * (M : Rational) ^ 2) ≤ 1 / (M : Rational) ^ 2 := by
        have hMsqPos : (0 : Rational) < (M : Rational) ^ 2 := Arithmetic.pow_pos_direct (natCast_pos hMpos) 2
        have h4 : (1 : Rational) * (M : Rational) ^ 2 ≤ 4 * (M : Rational) ^ 2 :=
          Arithmetic.mul_le_mul_of_nonneg_right_direct (by decide +kernel) hMsqPos.le
        have h1M : (M : Rational) ^ 2 ≤ 4 * (M : Rational) ^ 2 := by
          calc
            (M : Rational) ^ 2 = 1 * (M : Rational) ^ 2 := by ring1
            _ ≤ 4 * (M : Rational) ^ 2 := h4
        exact Field.div_le_div_of_nonneg_left_direct (by decide +kernel) hMsqPos h1M
      have h2 := Arithmetic.mul_le_mul_of_nonneg_left_direct (hz_w.trans hle1)
        (by decide +kernel : (0 : Rational) ≤ 16)
      have h16 : (16 : Rational) * (1 / (M : Rational) ^ 2) = 16 / (M : Rational) ^ 2 := by
        rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
        ring1
      rw [h16] at h2
      exact h1.trans h2
    have htri := Norm.Bounds.normSq_sub_le_via
      (Horner.Sample.sample z d) (Horner.Sample.sample z d0) (Horner.Sample.sample w d0)
    have hsum := Arithmetic.add_le_add_direct hlat hinp
    have hmul := Arithmetic.mul_le_mul_of_nonneg_left_direct hsum (by decide +kernel : (0 : Rational) ≤ 2)
    have h52 : 2 * (10 / (M : Rational) ^ 2 + 16 / (M : Rational) ^ 2) = 52 / (M : Rational) ^ 2 := by
      rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
        Fraction.Field.div_eq_mul_inv_direct]
      ring1
    rw [h52] at hmul
    exact htri.trans hmul
  let a := Horner.Sample.sample z d
  let b := Horner.Sample.sample w d0
  have ha : normSq a ≤ 10 := Horner.Sample.sample_bounded z hzUnit d
  have hb : normSq b ≤ 10 := Horner.Sample.sample_bounded w hw d0
  have hsqClose : normSq (a * a - imaginaryUnit) ≤ eulerScale / (M : Rational) ^ 2 := by
    have hsqDiff : normSq (a * a - b * b) ≤ rationalLiteral 2080 1 (by decide) / (M : Rational) ^ 2 := by
      have hfac : a * a - b * b = (a + b) * (a - b) := by ring1
      rw [hfac, Norm.Basic.normSq_mul]
      have hab : normSq (a + b) ≤ 40 := by
        have htri := Norm.Bounds.normSq_add_le_two a b
        have h20 := Arithmetic.add_le_add_direct ha hb
        have h40 := Arithmetic.mul_le_mul_of_nonneg_left_direct h20 (by decide +kernel : (0 : Rational) ≤ 2)
        have hc : (2 : Rational) * (10 + 10) = 40 := by decide +kernel
        rw [hc] at h40
        exact htri.trans h40
      have hmul := Arithmetic.mul_le_mul_direct hab hsingle (Norm.Basic.normSq_nonneg _) (by decide +kernel)
      have h2080 : (40 : Rational) * (52 / (M : Rational) ^ 2) =
          rationalLiteral 2080 1 (by decide) / (M : Rational) ^ 2 := by
        have hc : (40 : Rational) * 52 = rationalLiteral 2080 1 (by decide) := by decide +kernel
        rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
        calc
          40 * (52 * ((M : Rational) ^ 2)⁻¹) = (40 * 52) * ((M : Rational) ^ 2)⁻¹ := by ring1
          _ = rationalLiteral 2080 1 (by decide) * ((M : Rational) ^ 2)⁻¹ := by rw [hc]
      rw [h2080] at hmul
      exact hmul
    have htri := Norm.Bounds.normSq_sub_le_via (a * a) (b * b) imaginaryUnit
    have hsum := Arithmetic.add_le_add_direct hsqDiff hwd0
    have hmul := Arithmetic.mul_le_mul_of_nonneg_left_direct hsum (by decide +kernel : (0 : Rational) ≤ 2)
    have h5188 : 2 * (rationalLiteral 2080 1 (by decide) / (M : Rational) ^ 2 +
          rationalLiteral 514 1 (by decide) / (M : Rational) ^ 2) =
        eulerScale / (M : Rational) ^ 2 := by
      have hc : (2 : Rational) * (rationalLiteral 2080 1 (by decide) + rationalLiteral 514 1 (by decide)) =
          eulerScale := by decide +kernel
      rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
        Fraction.Field.div_eq_mul_inv_direct]
      calc
        2 * (rationalLiteral 2080 1 (by decide) * ((M : Rational) ^ 2)⁻¹ +
              rationalLiteral 514 1 (by decide) * ((M : Rational) ^ 2)⁻¹)
            = (2 * (rationalLiteral 2080 1 (by decide) + rationalLiteral 514 1 (by decide))) *
                ((M : Rational) ^ 2)⁻¹ := by ring1
        _ = eulerScale * ((M : Rational) ^ 2)⁻¹ := by rw [hc]
    rw [h5188] at hmul
    exact htri.trans hmul
  dsimp only
  have haEq : a = Taylor.Basic.truncatedExp
      (imaginaryUnit *
        realPoint (UnitCircle.Polygon.area (Rational.Pi.Polygon.dyadicExtra stage) / 4)) (d + 1) := by
    dsimp only [a, z]
    rw [quarterPolygonApprox_sample_eq stage, Horner.Taylor.sample_eq_truncatedExp]
  rw [← haEq]
  have hpow4 : a ^ 4 - (-1 : Canonical) = (a * a + imaginaryUnit) * (a * a - imaginaryUnit) := by
    have hii : imaginaryUnit * imaginaryUnit = -1 := by decide +kernel
    calc
      a ^ 4 - (-1 : Canonical) = (a * a) * (a * a) - imaginaryUnit * imaginaryUnit := by
        rw [hii]; ring1
      _ = (a * a + imaginaryUnit) * (a * a - imaginaryUnit) := by ring1
  rw [hpow4, Norm.Basic.normSq_mul]
  have ha2 : normSq (a * a) ≤ 100 := by
    rw [Norm.Basic.normSq_mul]
    have hmul := Arithmetic.mul_le_mul_direct ha ha (Norm.Basic.normSq_nonneg _) (by decide +kernel)
    have hc : (10 : Rational) * 10 = 100 := by decide +kernel
    rw [hc] at hmul
    exact hmul
  have ha2i : normSq (a * a + imaginaryUnit) ≤ rationalLiteral 202 1 (by decide) := by
    have htri := Norm.Bounds.normSq_add_le_two (a * a) imaginaryUnit
    have hi1 : normSq imaginaryUnit = 1 := by decide +kernel
    rw [hi1] at htri
    have hsum := Arithmetic.add_le_add_direct ha2 (Basic.le_refl (1 : Rational))
    have hmul := Arithmetic.mul_le_mul_of_nonneg_left_direct hsum (by decide +kernel : (0 : Rational) ≤ 2)
    have hc : (2 : Rational) * (100 + 1) = rationalLiteral 202 1 (by decide) := by decide +kernel
    rw [hc] at hmul
    exact htri.trans hmul
  have hmul := Arithmetic.mul_le_mul_direct ha2i hsqClose (Norm.Basic.normSq_nonneg _)
    (by decide +kernel : (0 : Rational) ≤ rationalLiteral 202 1 (by decide))
  have hconst : rationalLiteral 202 1 (by decide) * (eulerScale / (M : Rational) ^ 2) =
      rationalLiteral 1047976 1 (by decide) / (M : Rational) ^ 2 := by
    have hc : rationalLiteral 202 1 (by decide) * eulerScale =
        rationalLiteral 1047976 1 (by decide) := by decide +kernel
    rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
    calc
      rationalLiteral 202 1 (by decide) * (eulerScale * ((M : Rational) ^ 2)⁻¹)
          = (rationalLiteral 202 1 (by decide) * eulerScale) * ((M : Rational) ^ 2)⁻¹ := by ring1
      _ = rationalLiteral 1047976 1 (by decide) * ((M : Rational) ^ 2)⁻¹ := by rw [hc]
  rw [hconst] at hmul
  exact hmul

end

end Purelib.Approximation.Gaussian.Trigonometric.Euler
