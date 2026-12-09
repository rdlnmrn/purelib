module

public import Purelib.Approximation.Gaussian.Name.Coherent
public import Purelib.Approximation.Gaussian.Name.Coherent.RealOrder
public import Purelib.Approximation.Gaussian.Provenance.Algebraic
public import Purelib.Data.Rat.Fraction
public import Purelib.Polynomial.Dense.Gaussian.Basic
public import Purelib.Polynomial.Dense.Rational.Basic
public import Purelib.Dynamics.Interval.RationalMap.Iterate
import Purelib.Dynamics.Interval.RationalMap.IVT
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence
import Purelib.Approximation.Gaussian.Name.Coherent.Law.Arithmetic
import Purelib.Approximation.Gaussian.Name.Coherent.RealOrder.Transport
import Purelib.Approximation.Gaussian.Name.Coherent.RealProjection
import Purelib.Approximation.Gaussian.Provenance.Algebraic.RealComparisonOrder
import Purelib.Approximation.Gaussian.Provenance.Rational.Basic
import Purelib.Approximation.Gaussian.Sequence.Equivalence
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Coordinates
import Purelib.Data.Gaussian.RationalEmbedding
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Polynomial.Approximation.CoherentEvaluation
import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Horner
import Purelib.Polynomial.Dense.Arithmetic
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Dense.Rational.Map.Gaussian
import Purelib.RootIsolation.Real.TotalBank
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Dynamics.Interval.PolyIVT

/-!
# Real quadratic fields `ℚ(√d)` and polynomials over `ℚ(√d)`

Provides exact arithmetic, pure-rational sign decision, coherent realization, algebraic
`Sidecar`s, polynomial evaluation/composition/iteration/differentiation, rational Galois
norms `normPoly`, and Gaussian polynomial norm elimination `gaussNormPoly` over any real
quadratic field `ℚ(√d)` (`d > 0` non-square), together with the certified `√2` instance
`sqrtTwoSpec`.
-/

public section
namespace Purelib.Dynamics.Interval.AlgebraicCoeff

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Coordinates (re_sub_sq_le_basic_normSq)
open Purelib.Data.Gaussian.RationalEmbedding (realPoint)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Data.Rat.Fraction.Order.Field
open Purelib.Data.Rat.Interval (Bounds)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.Polynomial.Dense.Rational.Map.Gaussian (gaussianPolynomial eval_gaussianPolynomial)
open Purelib.Polynomial.Approximation
open Purelib.Polynomial.Approximation.Gaussian.Evaluation
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed
open Purelib.Approximation.Gaussian.Name.Coherent.RealOrder (Strict)
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence (coherentMul_respects)
open Purelib.Approximation.Gaussian.Provenance.Algebraic (Sidecar)
open Purelib.Approximation.Gaussian.Provenance.Rational.Basic (RationalSidecar)
open Purelib.Dynamics.Interval.RationalMap
  (polyEval polyEval_real polyEval_congr polyEval_constant polyEval_denseX polyEval_sub polyEval_mul
   strict_pos_mul_pos strict_mul_pos strict_pos_of_mul_pos strict_of_sub_pos equiv_of_mul_equiv_pos
   residualOfZero strict_not_equiv strict_replace_both)
open Purelib.RootIsolation.Real (TotalRealBank TotalRealSite isolateTotal)

/-! ### Exact quadratic field specification `QuadSpec` and scalars `QuadRat` -/

set_option genInjectivity false in
/-- Certified real quadratic field specification `ℚ(√d)` for a positive non-square rational `d`. -/
structure QuadSpec : Type 2 where
  /-- Positive non-square radicand `d ∈ ℚ`. -/
  d : Rational
  /-- Strict positivity `0 < d`. -/
  dPos : 0 < d
  /-- Irrationality witness: no rational square equals `d`. -/
  nonSquare : ∀ q : Rational, q ^ 2 ≠ d
  /-- Coherent real channel realizing `√d > 0`. -/
  sqrtD : CoherentNamed
  /-- Algebraic sidecar for `sqrtD`. -/
  sqrtDOwner : Sidecar sqrtD
  /-- Operational realness of `sqrtD`. -/
  sqrtDReal : NamedEquivalent sqrtD.name sqrtD.conj.name
  /-- Strict positivity `0 < sqrtD`. -/
  sqrtDPos : Strict (Coherence.exact 0) sqrtD
  /-- Exact defining equation `sqrtD · sqrtD ≃ d`. -/
  sqrtDSq : NamedEquivalent (sqrtD.mul sqrtD).name (Coherence.exact (realPoint d)).name

constructive_injectivity QuadSpec

set_option genInjectivity false in
/-- Exact element `a + b√d ∈ ℚ(√d)` represented by its rational coordinates `(a, b)`. -/
structure QuadRat where
  /-- Rational part `a`. -/
  a : Rational
  /-- Radical coefficient `b` (multiplying `√d`). -/
  b : Rational

constructive_injectivity QuadRat

/-- Exposed decidable equality on `QuadRat` for kernel-checked coefficient identities. -/
instance : DecidableEq QuadRat := fun x y =>
  if ha : x.a = y.a then
    if hb : x.b = y.b then
      isTrue (by cases x; cases y; cases ha; cases hb; rfl)
    else
      isFalse (fun h => hb (congrArg QuadRat.b h))
  else
    isFalse (fun h => ha (congrArg QuadRat.a h))

namespace QuadRat

/-- Zero `0 + 0√d`. -/
@[expose] def zero : QuadRat := ⟨0, 0⟩

/-- One `1 + 0√d`. -/
@[expose] def one : QuadRat := ⟨1, 0⟩

/-- Embed a rational `q` as `q + 0√d`. -/
@[expose] def ofRat (q : Rational) : QuadRat := ⟨q, 0⟩

/-- Generator `√d = 0 + 1√d`. -/
@[expose] def sqrtGen : QuadRat := ⟨0, 1⟩

/-- Negation `-(a + b√d)`. -/
@[expose] def neg (x : QuadRat) : QuadRat := ⟨-x.a, -x.b⟩

/-- Addition `(a1 + a2) + (b1 + b2)√d`. -/
@[expose] def add (x y : QuadRat) : QuadRat := ⟨x.a + y.a, x.b + y.b⟩

/-- Subtraction `(a1 - a2) + (b1 - b2)√d`. -/
@[expose] def sub (x y : QuadRat) : QuadRat := ⟨x.a - y.a, x.b - y.b⟩

/-- Multiplication `(a1 a2 + d b1 b2) + (a1 b2 + b1 a2)√d`. -/
@[expose] def mul (d : Rational) (x y : QuadRat) : QuadRat :=
  ⟨x.a * y.a + d * x.b * y.b, x.a * y.b + x.b * y.a⟩

/-- Galois conjugate `a - b√d`. -/
@[expose] def conj (x : QuadRat) : QuadRat := ⟨x.a, -x.b⟩

/-- Rational field norm `N(a + b√d) = a^2 - d b^2`. -/
@[expose] def norm (d : Rational) (x : QuadRat) : Rational :=
  x.a ^ 2 - d * x.b ^ 2

/-- Natural power in `ℚ(√d)`. -/
@[expose] def pow (d : Rational) (x : QuadRat) : Nat → QuadRat
  | 0 => one
  | n + 1 => mul d (pow d x n) x

/-- Exact pure-rational sign of `a + b√d` (`-1`, `0`, or `1`) assuming `0 < d`. -/
@[expose] def sign (d : Rational) (x : QuadRat) : Int :=
  if x.a = 0 then
    if x.b = 0 then 0 else if 0 < x.b then 1 else -1
  else if 0 < x.a then
    if 0 ≤ x.b then 1
    else
      let diff := x.a ^ 2 - d * x.b ^ 2
      if diff = 0 then 0 else if 0 < diff then 1 else -1
  else
    if x.b ≤ 0 then -1
    else
      let diff := d * x.b ^ 2 - x.a ^ 2
      if diff = 0 then 0 else if 0 < diff then 1 else -1

/-- Galois conjugation distributes over addition. -/
theorem conj_add (x y : QuadRat) : (add x y).conj = add x.conj y.conj := by
  cases x; cases y; unfold conj add; congr 1; ring1

/-- Galois conjugation distributes over multiplication. -/
theorem conj_mul (d : Rational) (x y : QuadRat) : (mul d x y).conj = mul d x.conj y.conj := by
  cases x; cases y; unfold conj mul; congr 1 <;> ring1

/-- Galois conjugation is an involution. -/
theorem conj_conj (x : QuadRat) : x.conj.conj = x := by
  cases x; unfold conj; congr 1; ring1

/-- Commutativity of multiplication in `ℚ(√d)`. -/
theorem mul_comm (d : Rational) (x y : QuadRat) : mul d x y = mul d y x := by
  cases x; cases y; unfold mul; congr 1 <;> ring1

/-- Commutativity of addition in `ℚ(√d)`. -/
theorem add_comm (x y : QuadRat) : add x y = add y x := by
  cases x; cases y; unfold add; congr 1 <;> ring1

/-- Coherent real channel realizing `a + b√d`. -/
@[expose] def toCoherent (sqrtD : CoherentNamed) (x : QuadRat) : CoherentNamed :=
  (Coherence.exact (realPoint x.a)).add ((Coherence.exact (realPoint x.b)).mul sqrtD)

/-- Algebraic `Sidecar` for `x.toCoherent sqrtD`. -/
def toSidecar {sqrtD : CoherentNamed} (sqrtDOwner : Sidecar sqrtD) (x : QuadRat) :
    Sidecar (x.toCoherent sqrtD) :=
  (Sidecar.ofRational (RationalSidecar.exact (realPoint x.a))).add
    ((Sidecar.ofRational (RationalSidecar.exact (realPoint x.b))).mul sqrtDOwner)

end QuadRat

/-! ### Coherent arithmetic helpers for `QuadRat` -/

/-- Helper: operational realness of `Coherence.exact (realPoint r)`. -/
private def exactReal_real' (r : Rational) :
    NamedEquivalent (Coherence.exact (realPoint r)).name (Coherence.exact (realPoint r)).conj.name := by
  have hConj : Gaussian.Basic.Canonical.conj (realPoint r) = realPoint r := by
    apply Gaussian.Basic.ext
    · rfl
    · change -(0 : Rational) = 0; decide
  exact (hConj ▸ (CoherentNamed.conj_exact (realPoint r))).symm

/-- Helper: operational realness of a coherent sum. -/
private def real_add' {a b : CoherentNamed}
    (ha : NamedEquivalent a.name a.conj.name) (hb : NamedEquivalent b.name b.conj.name) :
    NamedEquivalent (a.add b).name (a.add b).conj.name := by
  let sa := RealProjection.source a
  let sb := RealProjection.source b
  have hAg : NamedEquivalent (a.add b).name (CoherentNamed.ofApproximation (sa.add sb).toApproximation).name :=
    CoherentEvaluation.add_agrees a b sa sb (RealProjection.equivalent a ha) (RealProjection.equivalent b hb)
  have hS : ∀ k, (sa.add sb).sample k = Gaussian.Basic.conj ((sa.add sb).sample k) := fun k => by
    rw [GeometricApproximation.add_sample, Gaussian.Basic.conj_eq_canonical]
    apply Gaussian.Basic.ext
    · rfl
    · change (sa.sample k).im + (sb.sample k).im = -((sa.sample k).im + (sb.sample k).im)
      rw [RealProjection.source_sample_im a k, RealProjection.source_sample_im b k]; ring1
  exact hAg.trans ((CoherentNamed.conj_geometricWith (sa.add sb) (sa.add sb)
    (NamedEquivalent.refl _) hS).symm.trans
    (CoherentNamed.conj_respects (first := CoherentNamed.ofApproximation (sa.add sb).toApproximation) hAg.symm))

/-- Helper: operational realness of a coherent product. -/
private def real_mul' {a b : CoherentNamed}
    (ha : NamedEquivalent a.name a.conj.name) (hb : NamedEquivalent b.name b.conj.name) :
    NamedEquivalent (a.mul b).name (a.mul b).conj.name := by
  let sa := RealProjection.source a
  let sb := RealProjection.source b
  have hAg : NamedEquivalent (a.mul b).name (CoherentNamed.ofApproximation (sa.mul sb).toApproximation).name :=
    CoherentEvaluation.mul_agrees a b sa sb (RealProjection.equivalent a ha) (RealProjection.equivalent b hb)
  have hS : ∀ k, (sa.mul sb).sample k = Gaussian.Basic.conj ((sa.mul sb).sample k) := fun k => by
    rw [GeometricApproximation.mul_sample, Gaussian.Basic.conj_eq_canonical]
    apply Gaussian.Basic.ext
    · rfl
    · change (sa.sample k).re * (sb.sample k).im + (sa.sample k).im * (sb.sample k).re =
        -((sa.sample k).re * (sb.sample k).im + (sa.sample k).im * (sb.sample k).re)
      rw [RealProjection.source_sample_im a k, RealProjection.source_sample_im b k]; ring1
  exact hAg.trans ((CoherentNamed.conj_geometricWith (sa.mul sb) (sa.mul sb)
    (NamedEquivalent.refl _) hS).symm.trans
    (CoherentNamed.conj_respects (first := CoherentNamed.ofApproximation (sa.mul sb).toApproximation) hAg.symm))

/-- Helper: strict order between exact rational real points. -/
def exactRatStrict {a b : Rational} (h : a < b) :
    Strict (Coherence.exact (realPoint a)) (Coherence.exact (realPoint b)) :=
  { firstState := (Coherence.exact (realPoint a)).name.state
    firstPersists := fun hv => hv
    secondState := (Coherence.exact (realPoint b)).name.state
    secondPersists := fun hv => hv
    gap := b - a
    positive := by
      have hSub := sub_lt_sub_right_direct h a
      have e : a - a = 0 := by ring1
      rwa [e] at hSub
    lower := fun {x y} hx hy => by
      have hxEq : x = realPoint a := hx
      have hyEq : y = realPoint b := hy
      rw [hxEq, hyEq]
      exact le_refl (b - a) }

/-- Helper: `exact (realPoint (a + b))` agrees with `exact (realPoint a) + exact (realPoint b)`. -/
private def exactReal_add (a b : Rational) :
    NamedEquivalent ((Coherence.exact (realPoint a)).add (Coherence.exact (realPoint b))).name
      (Coherence.exact (realPoint (a + b))).name := by
  have hAg := CoherentEvaluation.add_agrees _ _ (GeometricApproximation.exact (realPoint a))
    (GeometricApproximation.exact (realPoint b))
    (CoherentEvaluation.exact_agrees _) (CoherentEvaluation.exact_agrees _)
  have hS : ∀ k, ((GeometricApproximation.exact (realPoint a)).add
      (GeometricApproximation.exact (realPoint b))).sample k =
      (GeometricApproximation.exact (realPoint (a + b))).sample k := fun k => by
    rw [GeometricApproximation.add_sample, GeometricApproximation.exact_sample,
        GeometricApproximation.exact_sample, GeometricApproximation.exact_sample]
    apply Gaussian.Basic.ext
    · rfl
    · change (0 : Rational) + 0 = 0; decide
  exact hAg.trans ((Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ hS).toNamed.trans
    (CoherentEvaluation.exact_agrees _).symm)

/-- Helper: `exact (realPoint (a * b))` agrees with `exact (realPoint a) * exact (realPoint b)`. -/
private def exactReal_mul (a b : Rational) :
    NamedEquivalent ((Coherence.exact (realPoint a)).mul (Coherence.exact (realPoint b))).name
      (Coherence.exact (realPoint (a * b))).name := by
  have hAg := CoherentEvaluation.mul_agrees _ _ (GeometricApproximation.exact (realPoint a))
    (GeometricApproximation.exact (realPoint b))
    (CoherentEvaluation.exact_agrees _) (CoherentEvaluation.exact_agrees _)
  have hS : ∀ k, ((GeometricApproximation.exact (realPoint a)).mul
      (GeometricApproximation.exact (realPoint b))).sample k =
      (GeometricApproximation.exact (realPoint (a * b))).sample k := fun k => by
    rw [GeometricApproximation.mul_sample, GeometricApproximation.exact_sample,
        GeometricApproximation.exact_sample, GeometricApproximation.exact_sample]
    apply Gaussian.Basic.ext
    · change a * b - 0 * 0 = a * b; ring1
    · change a * 0 + 0 * b = 0; ring1
  exact hAg.trans ((Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ hS).toNamed.trans
    (CoherentEvaluation.exact_agrees _).symm)

/-- Helper: `add` congruence under `NamedEquivalent`. -/
private def coherentAdd_respects (a1 a2 b1 b2 : CoherentNamed)
    (ha : NamedEquivalent a1.name a2.name) (hb : NamedEquivalent b1.name b2.name) :
    NamedEquivalent (a1.add b1).name (a2.add b2).name :=
  (Purelib.Approximation.Gaussian.Name.Coherent.Law.Arithmetic.addition_respects a1 a2 b1 b2 ha hb).equivalent

/-- Helper: `sub` congruence under `NamedEquivalent`. -/
private def coherentSub_respects (a1 a2 b1 b2 : CoherentNamed)
    (ha : NamedEquivalent a1.name a2.name) (hb : NamedEquivalent b1.name b2.name) :
    NamedEquivalent (a1.sub b1).name (a2.sub b2).name :=
  (Purelib.Approximation.Gaussian.Name.Coherent.Law.Arithmetic.subtraction_respects a1 a2 b1 b2 ha hb).equivalent

/-- Operational realness of `x.toCoherent spec.sqrtD`. -/
def QuadRat.toCoherent_real (spec : QuadSpec) (x : QuadRat) :
    NamedEquivalent (x.toCoherent spec.sqrtD).name (x.toCoherent spec.sqrtD).conj.name :=
  real_add' (exactReal_real' x.a) (real_mul' (exactReal_real' x.b) spec.sqrtDReal)

/-- Coherent realization of `QuadRat.ofRat q` agrees with `Coherence.exact (realPoint q)`. -/
def QuadRat.toCoherent_ofRat (spec : QuadSpec) (q : Rational) :
    NamedEquivalent ((QuadRat.ofRat q).toCoherent spec.sqrtD).name
      (Coherence.exact (realPoint q)).name := by
  let sd := GeometricApproximation.ofNamed spec.sqrtD.name
  have hAg := CoherentEvaluation.add_agrees _ _ (GeometricApproximation.exact (realPoint q))
    ((GeometricApproximation.exact (realPoint 0)).mul sd)
    (CoherentEvaluation.exact_agrees _)
    (CoherentEvaluation.mul_agrees _ _ _ _ (CoherentEvaluation.exact_agrees _) (CoherentEvaluation.named_agrees _))
  have hS : ∀ k, ((GeometricApproximation.exact (realPoint q)).add
      ((GeometricApproximation.exact (realPoint 0)).mul sd)).sample k =
      (GeometricApproximation.exact (realPoint q)).sample k := fun k => by
    rw [GeometricApproximation.add_sample, GeometricApproximation.mul_sample,
        GeometricApproximation.exact_sample, GeometricApproximation.exact_sample]
    have e0 : realPoint (0 : Rational) = 0 := rfl
    rw [e0, zero_mul, add_zero]
  exact hAg.trans ((Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ hS).toNamed.trans
    (CoherentEvaluation.exact_agrees _).symm)

/-- Coherent realization of `QuadRat.add`. -/
def QuadRat.toCoherent_add (spec : QuadSpec) (x y : QuadRat) :
    NamedEquivalent ((x.add y).toCoherent spec.sqrtD).name
      ((x.toCoherent spec.sqrtD).add (y.toCoherent spec.sqrtD)).name := by
  let sd := GeometricApproximation.ofNamed spec.sqrtD.name
  have eqD := CoherentEvaluation.named_agrees spec.sqrtD
  have hL := CoherentEvaluation.add_agrees _ _ (GeometricApproximation.exact (realPoint (x.a + y.a)))
    ((GeometricApproximation.exact (realPoint (x.b + y.b))).mul sd)
    (CoherentEvaluation.exact_agrees _)
    (CoherentEvaluation.mul_agrees _ _ _ _ (CoherentEvaluation.exact_agrees _) eqD)
  have hX := CoherentEvaluation.add_agrees _ _ (GeometricApproximation.exact (realPoint x.a))
    ((GeometricApproximation.exact (realPoint x.b)).mul sd)
    (CoherentEvaluation.exact_agrees _)
    (CoherentEvaluation.mul_agrees _ _ _ _ (CoherentEvaluation.exact_agrees _) eqD)
  have hY := CoherentEvaluation.add_agrees _ _ (GeometricApproximation.exact (realPoint y.a))
    ((GeometricApproximation.exact (realPoint y.b)).mul sd)
    (CoherentEvaluation.exact_agrees _)
    (CoherentEvaluation.mul_agrees _ _ _ _ (CoherentEvaluation.exact_agrees _) eqD)
  have hR := CoherentEvaluation.add_agrees _ _ _ _ hX hY
  have hS : ∀ k, ((GeometricApproximation.exact (realPoint (x.a + y.a))).add
      ((GeometricApproximation.exact (realPoint (x.b + y.b))).mul sd)).sample k =
      (((GeometricApproximation.exact (realPoint x.a)).add
        ((GeometricApproximation.exact (realPoint x.b)).mul sd)).add
       ((GeometricApproximation.exact (realPoint y.a)).add
        ((GeometricApproximation.exact (realPoint y.b)).mul sd))).sample k := fun k => by
    rw [GeometricApproximation.add_sample, GeometricApproximation.add_sample,
        GeometricApproximation.add_sample, GeometricApproximation.add_sample,
        GeometricApproximation.mul_sample, GeometricApproximation.mul_sample,
        GeometricApproximation.mul_sample, GeometricApproximation.exact_sample,
        GeometricApproximation.exact_sample, GeometricApproximation.exact_sample,
        GeometricApproximation.exact_sample, GeometricApproximation.exact_sample,
        GeometricApproximation.exact_sample]
    apply Gaussian.Basic.ext
    · change (x.a + y.a) + ((x.b + y.b) * (sd.sample k).re - 0 * (sd.sample k).im) =
        (x.a + (x.b * (sd.sample k).re - 0 * (sd.sample k).im)) +
        (y.a + (y.b * (sd.sample k).re - 0 * (sd.sample k).im)); ring1
    · change 0 + ((x.b + y.b) * (sd.sample k).im + 0 * (sd.sample k).re) =
        (0 + (x.b * (sd.sample k).im + 0 * (sd.sample k).re)) +
        (0 + (y.b * (sd.sample k).im + 0 * (sd.sample k).re)); ring1
  exact hL.trans ((Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ hS).toNamed.trans hR.symm)

/-- Coherent realization of `QuadRat.sub`. -/
def QuadRat.toCoherent_sub (spec : QuadSpec) (x y : QuadRat) :
    NamedEquivalent ((x.sub y).toCoherent spec.sqrtD).name
      ((x.toCoherent spec.sqrtD).sub (y.toCoherent spec.sqrtD)).name := by
  let sd := GeometricApproximation.ofNamed spec.sqrtD.name
  have eqD := CoherentEvaluation.named_agrees spec.sqrtD
  have hL := CoherentEvaluation.add_agrees _ _ (GeometricApproximation.exact (realPoint (x.a - y.a)))
    ((GeometricApproximation.exact (realPoint (x.b - y.b))).mul sd)
    (CoherentEvaluation.exact_agrees _)
    (CoherentEvaluation.mul_agrees _ _ _ _ (CoherentEvaluation.exact_agrees _) eqD)
  have hX := CoherentEvaluation.add_agrees _ _ (GeometricApproximation.exact (realPoint x.a))
    ((GeometricApproximation.exact (realPoint x.b)).mul sd)
    (CoherentEvaluation.exact_agrees _)
    (CoherentEvaluation.mul_agrees _ _ _ _ (CoherentEvaluation.exact_agrees _) eqD)
  have hY := CoherentEvaluation.add_agrees _ _ (GeometricApproximation.exact (realPoint y.a))
    ((GeometricApproximation.exact (realPoint y.b)).mul sd)
    (CoherentEvaluation.exact_agrees _)
    (CoherentEvaluation.mul_agrees _ _ _ _ (CoherentEvaluation.exact_agrees _) eqD)
  have hR := CoherentEvaluation.add_agrees _ _ _ _ hX (CoherentEvaluation.neg_agrees _ _ hY)
  have hS : ∀ k, ((GeometricApproximation.exact (realPoint (x.a - y.a))).add
      ((GeometricApproximation.exact (realPoint (x.b - y.b))).mul sd)).sample k =
      (((GeometricApproximation.exact (realPoint x.a)).add
        ((GeometricApproximation.exact (realPoint x.b)).mul sd)).add
       ((GeometricApproximation.exact (realPoint y.a)).add
        ((GeometricApproximation.exact (realPoint y.b)).mul sd)).neg).sample k := fun k => by
    rw [GeometricApproximation.add_sample, GeometricApproximation.add_sample,
        GeometricApproximation.neg_sample, GeometricApproximation.add_sample,
        GeometricApproximation.add_sample, GeometricApproximation.mul_sample,
        GeometricApproximation.mul_sample, GeometricApproximation.mul_sample,
        GeometricApproximation.exact_sample, GeometricApproximation.exact_sample,
        GeometricApproximation.exact_sample, GeometricApproximation.exact_sample,
        GeometricApproximation.exact_sample, GeometricApproximation.exact_sample]
    apply Gaussian.Basic.ext
    · change (x.a - y.a) + ((x.b - y.b) * (sd.sample k).re - 0 * (sd.sample k).im) =
        (x.a + (x.b * (sd.sample k).re - 0 * (sd.sample k).im)) +
        -(y.a + (y.b * (sd.sample k).re - 0 * (sd.sample k).im)); ring1
    · change 0 + ((x.b - y.b) * (sd.sample k).im + 0 * (sd.sample k).re) =
        (0 + (x.b * (sd.sample k).im + 0 * (sd.sample k).re)) +
        -(0 + (y.b * (sd.sample k).im + 0 * (sd.sample k).re)); ring1
  exact hL.trans ((Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ hS).toNamed.trans hR.symm)

/-- Coherent realization of `QuadRat.mul spec.d`. -/
def QuadRat.toCoherent_mul (spec : QuadSpec) (x y : QuadRat) :
    NamedEquivalent ((x.mul spec.d y).toCoherent spec.sqrtD).name
      ((x.toCoherent spec.sqrtD).mul (y.toCoherent spec.sqrtD)).name := by
  let sd := GeometricApproximation.ofNamed spec.sqrtD.name
  let sd2 := GeometricApproximation.ofNamed (spec.sqrtD.mul spec.sqrtD).name
  have eqD := CoherentEvaluation.named_agrees spec.sqrtD
  -- First expand `(x.toCoherent) * (y.toCoherent)` using `sqrtD * sqrtD` explicitly:
  let rhsExpanded : CoherentNamed :=
    ((Coherence.exact (realPoint (x.a * y.a))).add
      ((Coherence.exact (realPoint (x.b * y.b))).mul (spec.sqrtD.mul spec.sqrtD))).add
    ((Coherence.exact (realPoint (x.a * y.b + x.b * y.a))).mul spec.sqrtD)
  have hExpand : NamedEquivalent ((x.toCoherent spec.sqrtD).mul (y.toCoherent spec.sqrtD)).name
      rhsExpanded.name := by
    have hX := CoherentEvaluation.add_agrees _ _ (GeometricApproximation.exact (realPoint x.a))
      ((GeometricApproximation.exact (realPoint x.b)).mul sd)
      (CoherentEvaluation.exact_agrees _)
      (CoherentEvaluation.mul_agrees _ _ _ _ (CoherentEvaluation.exact_agrees _) eqD)
    have hY := CoherentEvaluation.add_agrees _ _ (GeometricApproximation.exact (realPoint y.a))
      ((GeometricApproximation.exact (realPoint y.b)).mul sd)
      (CoherentEvaluation.exact_agrees _)
      (CoherentEvaluation.mul_agrees _ _ _ _ (CoherentEvaluation.exact_agrees _) eqD)
    have hL := CoherentEvaluation.mul_agrees _ _ _ _ hX hY
    have hSq := CoherentEvaluation.mul_agrees _ _ sd sd eqD eqD
    have hR := CoherentEvaluation.add_agrees _ _
      ((GeometricApproximation.exact (realPoint (x.a * y.a))).add
        ((GeometricApproximation.exact (realPoint (x.b * y.b))).mul (sd.mul sd)))
      ((GeometricApproximation.exact (realPoint (x.a * y.b + x.b * y.a))).mul sd)
      (CoherentEvaluation.add_agrees _ _ _ _ (CoherentEvaluation.exact_agrees _)
        (CoherentEvaluation.mul_agrees _ _ _ _ (CoherentEvaluation.exact_agrees _) hSq))
      (CoherentEvaluation.mul_agrees _ _ _ _ (CoherentEvaluation.exact_agrees _) eqD)
    have hS : ∀ k,
        (((GeometricApproximation.exact (realPoint x.a)).add
          ((GeometricApproximation.exact (realPoint x.b)).mul sd)).mul
         ((GeometricApproximation.exact (realPoint y.a)).add
          ((GeometricApproximation.exact (realPoint y.b)).mul sd))).sample k =
        (((GeometricApproximation.exact (realPoint (x.a * y.a))).add
          ((GeometricApproximation.exact (realPoint (x.b * y.b))).mul (sd.mul sd))).add
         ((GeometricApproximation.exact (realPoint (x.a * y.b + x.b * y.a))).mul sd)).sample k := fun k => by
      rw [GeometricApproximation.mul_sample, GeometricApproximation.add_sample,
          GeometricApproximation.add_sample, GeometricApproximation.add_sample,
          GeometricApproximation.add_sample, GeometricApproximation.mul_sample,
          GeometricApproximation.mul_sample, GeometricApproximation.mul_sample,
          GeometricApproximation.mul_sample, GeometricApproximation.mul_sample,
          GeometricApproximation.exact_sample, GeometricApproximation.exact_sample,
          GeometricApproximation.exact_sample, GeometricApproximation.exact_sample,
          GeometricApproximation.exact_sample, GeometricApproximation.exact_sample,
          GeometricApproximation.exact_sample]
      apply Gaussian.Basic.ext
      · change (x.a + (x.b * (sd.sample k).re - 0 * (sd.sample k).im)) *
            (y.a + (y.b * (sd.sample k).re - 0 * (sd.sample k).im)) -
          (0 + (x.b * (sd.sample k).im + 0 * (sd.sample k).re)) *
            (0 + (y.b * (sd.sample k).im + 0 * (sd.sample k).re)) =
          (x.a * y.a + (x.b * y.b * ((sd.sample k).re * (sd.sample k).re - (sd.sample k).im * (sd.sample k).im) -
            0 * ((sd.sample k).re * (sd.sample k).im + (sd.sample k).im * (sd.sample k).re))) +
          ((x.a * y.b + x.b * y.a) * (sd.sample k).re - 0 * (sd.sample k).im); ring1
      · change (x.a + (x.b * (sd.sample k).re - 0 * (sd.sample k).im)) *
            (0 + (y.b * (sd.sample k).im + 0 * (sd.sample k).re)) +
          (0 + (x.b * (sd.sample k).im + 0 * (sd.sample k).re)) *
            (y.a + (y.b * (sd.sample k).re - 0 * (sd.sample k).im)) =
          (0 + (x.b * y.b * ((sd.sample k).re * (sd.sample k).im + (sd.sample k).im * (sd.sample k).re) +
            0 * ((sd.sample k).re * (sd.sample k).re - (sd.sample k).im * (sd.sample k).im))) +
          ((x.a * y.b + x.b * y.a) * (sd.sample k).im + 0 * (sd.sample k).re); ring1
    exact hL.trans ((Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ hS).toNamed.trans hR.symm)
  -- Replace `spec.sqrtD.mul spec.sqrtD` with `exact (realPoint spec.d)`!
  have hTerm2 : NamedEquivalent ((Coherence.exact (realPoint (x.b * y.b))).mul (spec.sqrtD.mul spec.sqrtD)).name
      (Coherence.exact (realPoint (spec.d * x.b * y.b))).name := by
    have h1 := coherentMul_respects (Coherence.exact (realPoint (x.b * y.b)))
      (Coherence.exact (realPoint (x.b * y.b))) _ _ (NamedEquivalent.refl _) spec.sqrtDSq
    have h2 := exactReal_mul (x.b * y.b) spec.d
    have hComm : x.b * y.b * spec.d = spec.d * x.b * y.b := by ring1
    rw [hComm] at h2
    exact h1.trans h2
  have hRatPart : NamedEquivalent
      ((Coherence.exact (realPoint (x.a * y.a))).add
        ((Coherence.exact (realPoint (x.b * y.b))).mul (spec.sqrtD.mul spec.sqrtD))).name
      (Coherence.exact (realPoint (x.a * y.a + spec.d * x.b * y.b))).name :=
    (coherentAdd_respects (Coherence.exact (realPoint (x.a * y.a))) _ _ _
      (NamedEquivalent.refl _) hTerm2).trans (exactReal_add _ _)
  have hRhsEq : NamedEquivalent rhsExpanded.name ((x.mul spec.d y).toCoherent spec.sqrtD).name :=
    coherentAdd_respects _ _ ((Coherence.exact (realPoint (x.a * y.b + x.b * y.a))).mul spec.sqrtD) _
      hRatPart (NamedEquivalent.refl _)
  exact hRhsEq.symm.trans hExpand.symm

/-- Coherent norm identity: `(x.toCoherent) * (x.conj.toCoherent) ≃ exact (realPoint (x.norm spec.d))`. -/
def QuadRat.toCoherent_norm (spec : QuadSpec) (x : QuadRat) :
    NamedEquivalent ((x.toCoherent spec.sqrtD).mul (x.conj.toCoherent spec.sqrtD)).name
      (Coherence.exact (realPoint (x.norm spec.d))).name := by
  have hEq : x.mul spec.d x.conj = QuadRat.ofRat (x.norm spec.d) := by
    cases x; unfold QuadRat.mul QuadRat.conj QuadRat.ofRat QuadRat.norm
    congr 1 <;> ring1
  have h1 := (QuadRat.toCoherent_mul spec x x.conj).symm
  rw [hEq] at h1
  exact h1.trans (QuadRat.toCoherent_ofRat spec (x.norm spec.d))

/-- Helper: `exact (realPoint a) + exact (realPoint b) * sqrtD > 0` when `a ≥ 0, b ≥ 0`, not both `0`. -/
private def toCoherent_pos_of_nonneg (spec : QuadSpec) {a b : Rational}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hNe : a ≠ 0 ∨ b ≠ 0) :
    Strict (Coherence.exact 0) ((QuadRat.mk a b).toCoherent spec.sqrtD) := by
  have hZeroReal := exactReal_real' 0
  have hAReal := exactReal_real' a
  have hBReal := exactReal_real' b
  have hAddPos : ∀ {u v : CoherentNamed},
      NamedEquivalent u.name u.conj.name → NamedEquivalent v.name v.conj.name →
      (Strict (Coherence.exact 0) u ⊕ NamedEquivalent u.name (Coherence.exact 0).name) →
      (Strict (Coherence.exact 0) v ⊕ NamedEquivalent v.name (Coherence.exact 0).name) →
      Strict (Coherence.exact 0) u ⊕ Strict (Coherence.exact 0) v →
      Strict (Coherence.exact 0) (u.add v) := by
    intro u v huR hvR hu hv hOne
    let su := RealProjection.source u
    let sv := RealProjection.source v
    have eqU := RealProjection.equivalent u huR
    have eqV := RealProjection.equivalent v hvR
    have hAg := CoherentEvaluation.add_agrees u v su sv eqU eqV
    -- Helper: `a + 0 ≃ a` and `0 + b ≃ b`
    have addZeroR : ∀ z : CoherentNamed, NamedEquivalent (z.add (Coherence.exact 0)).name z.name := fun z => by
      let sz := GeometricApproximation.ofNamed z.name
      have h1 := CoherentEvaluation.add_agrees z (Coherence.exact 0) sz (GeometricApproximation.exact 0)
        (CoherentEvaluation.named_agrees z) (CoherentEvaluation.exact_agrees 0)
      have hS : ∀ k, (sz.add (GeometricApproximation.exact 0)).sample k = sz.sample k := fun k => by
        rw [GeometricApproximation.add_sample, GeometricApproximation.exact_sample, add_zero]
      exact h1.trans ((Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ hS).toNamed.trans
        (CoherentEvaluation.named_agrees z).symm)
    have addZeroL : ∀ z : CoherentNamed, NamedEquivalent ((Coherence.exact 0).add z).name z.name := fun z => by
      let sz := GeometricApproximation.ofNamed z.name
      have h1 := CoherentEvaluation.add_agrees (Coherence.exact 0) z (GeometricApproximation.exact 0) sz
        (CoherentEvaluation.exact_agrees 0) (CoherentEvaluation.named_agrees z)
      have hS : ∀ k, ((GeometricApproximation.exact 0).add sz).sample k = sz.sample k := fun k => by
        rw [GeometricApproximation.add_sample, GeometricApproximation.exact_sample, zero_add]
      exact h1.trans ((Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ hS).toNamed.trans
        (CoherentEvaluation.named_agrees z).symm)
    match hu, hv with
    | .inr eq0, .inl vPos =>
      have hEq : NamedEquivalent (u.add v).name v.name :=
        (coherentAdd_respects _ _ _ _ eq0 (NamedEquivalent.refl _)).trans (addZeroL v)
      exact (vPos.replaceSecond hEq.symm).2.val
    | .inl uPos, .inr eq0 =>
      have hEq : NamedEquivalent (u.add v).name u.name :=
        (coherentAdd_respects _ _ _ _ (NamedEquivalent.refl _) eq0).trans (addZeroR u)
      exact (uPos.replaceSecond hEq.symm).2.val
    | .inr eq0, .inr eq0' =>
      exact False.elim (match hOne with
        | .inl uP => strict_not_equiv uP eq0.symm
        | .inr vP => strict_not_equiv vP eq0'.symm)
    | .inl uPos, .inl vPos =>
      let uP' := (uPos.replaceSecond (target := CoherentNamed.ofApproximation su.toApproximation) eqU).2.val
      let vP' := (vPos.replaceSecond (target := CoherentNamed.ofApproximation sv.toApproximation) eqV).2.val
      let s1 : Nat := uP'.secondState
      let s2 : Nat := vP'.secondState
      let m0 : Nat := if s1 ≤ s2 then s2 else s1
      have hM1 : s1 ≤ m0 := by
        dsimp only [m0]
        split
        · assumption
        · exact Nat.le_refl _
      have hM2 : s2 ≤ m0 := by
        dsimp only [m0]
        split
        · exact Nat.le_refl _
        · omega0
      have hSumPos : Strict (Coherence.exact 0) (CoherentNamed.ofApproximation (su.add sv).toApproximation) :=
        { firstState := (Coherence.exact 0).name.state
          firstPersists := fun hv => hv
          secondState := m0
          secondPersists := fun ⟨k, _, hk⟩ => ⟨k, Nat.zero_le k, hk⟩
          gap := uP'.gap + vP'.gap
          positive := add_pos_of_nonneg_of_pos_direct uP'.positive.le vP'.positive
          lower := fun {z0 zs} hz0 hzs => by
            have hz0Eq : z0 = 0 := hz0
            obtain ⟨k, hk, hzsEq⟩ := hzs
            have h1 := uP'.lower (by change _ = _; rfl) ⟨k, Nat.le_trans hM1 hk, rfl⟩
            have h2 := vP'.lower (by change _ = _; rfl) ⟨k, Nat.le_trans hM2 hk, rfl⟩
            rw [hz0Eq, hzsEq]
            change uP'.gap + vP'.gap ≤ ((su.add sv).sample k).re - 0
            rw [GeometricApproximation.add_sample]
            have hAdd := add_le_add_direct h1 h2
            change uP'.gap + vP'.gap ≤ ((su.sample k).re - 0) + ((sv.sample k).re - 0) at hAdd
            have e : ((su.sample k).re - 0) + ((sv.sample k).re - 0) =
                ((su.sample k).re + (sv.sample k).re) - 0 := by ring1
            rwa [e] at hAdd }
      exact (hSumPos.replaceSecond hAg.symm).2.val
  have hBZeroMul : b = 0 → NamedEquivalent ((Coherence.exact (realPoint b)).mul spec.sqrtD).name
      (Coherence.exact 0).name := fun hb0 => by
    rw [hb0]
    let sd := GeometricApproximation.ofNamed spec.sqrtD.name
    have hAg := CoherentEvaluation.mul_agrees _ _ (GeometricApproximation.exact 0) sd
      (CoherentEvaluation.exact_agrees 0) (CoherentEvaluation.named_agrees _)
    have hS : ∀ k, ((GeometricApproximation.exact 0).mul sd).sample k =
        (GeometricApproximation.exact 0).sample k := fun k => by
      rw [GeometricApproximation.mul_sample, GeometricApproximation.exact_sample, zero_mul]
    exact hAg.trans ((Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ hS).toNamed.trans
      (CoherentEvaluation.exact_agrees 0).symm)
  cases hA0 : decide (a = 0) with
  | true =>
    have ha0 : a = 0 := of_decide_eq_true hA0
    have hbNe : b ≠ 0 := match hNe with | .inl h => False.elim (h ha0) | .inr h => h
    have hbPos : 0 < b := lt_of_le_of_ne hb hbNe.symm
    have hBDPos : Strict (Coherence.exact 0) ((Coherence.exact (realPoint b)).mul spec.sqrtD) :=
      strict_pos_mul_pos (exactRatStrict hbPos) spec.sqrtDPos hBReal spec.sqrtDReal
    have haEq0 : NamedEquivalent (Coherence.exact (realPoint a)).name (Coherence.exact 0).name := by
      rw [ha0]; exact NamedEquivalent.refl _
    exact hAddPos hAReal (real_mul' hBReal spec.sqrtDReal) (.inr haEq0) (.inl hBDPos) (.inr hBDPos)
  | false =>
    have haNe : a ≠ 0 := of_decide_eq_false hA0
    have haPos : 0 < a := lt_of_le_of_ne ha haNe.symm
    have hAPos : Strict (Coherence.exact 0) (Coherence.exact (realPoint a)) := exactRatStrict haPos
    cases hB0 : decide (b = 0) with
    | true =>
      have hb0 : b = 0 := of_decide_eq_true hB0
      exact hAddPos hAReal (real_mul' hBReal spec.sqrtDReal) (.inl hAPos) (.inr (hBZeroMul hb0)) (.inl hAPos)
    | false =>
      have hbNe : b ≠ 0 := of_decide_eq_false hB0
      have hbPos : 0 < b := lt_of_le_of_ne hb hbNe.symm
      have hBDPos : Strict (Coherence.exact 0) ((Coherence.exact (realPoint b)).mul spec.sqrtD) :=
        strict_pos_mul_pos (exactRatStrict hbPos) spec.sqrtDPos hBReal spec.sqrtDReal
      exact hAddPos hAReal (real_mul' hBReal spec.sqrtDReal) (.inl hAPos) (.inl hBDPos) (.inl hAPos)

/-- Helper: coherent negation of `x.toCoherent` equals `x.neg.toCoherent`. -/
private def toCoherent_neg (spec : QuadSpec) (x : QuadRat) :
    NamedEquivalent (x.neg.toCoherent spec.sqrtD).name (x.toCoherent spec.sqrtD).neg.name := by
  let sd := GeometricApproximation.ofNamed spec.sqrtD.name
  have eqD := CoherentEvaluation.named_agrees spec.sqrtD
  have hL := CoherentEvaluation.add_agrees _ _ (GeometricApproximation.exact (realPoint (-x.a)))
    ((GeometricApproximation.exact (realPoint (-x.b))).mul sd)
    (CoherentEvaluation.exact_agrees _)
    (CoherentEvaluation.mul_agrees _ _ _ _ (CoherentEvaluation.exact_agrees _) eqD)
  have hX := CoherentEvaluation.add_agrees _ _ (GeometricApproximation.exact (realPoint x.a))
    ((GeometricApproximation.exact (realPoint x.b)).mul sd)
    (CoherentEvaluation.exact_agrees _)
    (CoherentEvaluation.mul_agrees _ _ _ _ (CoherentEvaluation.exact_agrees _) eqD)
  have hR := CoherentEvaluation.neg_agrees _ _ hX
  have hS : ∀ k, ((GeometricApproximation.exact (realPoint (-x.a))).add
      ((GeometricApproximation.exact (realPoint (-x.b))).mul sd)).sample k =
      (((GeometricApproximation.exact (realPoint x.a)).add
        ((GeometricApproximation.exact (realPoint x.b)).mul sd)).neg).sample k := fun k => by
    rw [GeometricApproximation.add_sample, GeometricApproximation.neg_sample,
        GeometricApproximation.add_sample, GeometricApproximation.mul_sample,
        GeometricApproximation.mul_sample, GeometricApproximation.exact_sample,
        GeometricApproximation.exact_sample, GeometricApproximation.exact_sample,
        GeometricApproximation.exact_sample]
    apply Gaussian.Basic.ext
    · change -x.a + (-x.b * (sd.sample k).re - 0 * (sd.sample k).im) =
        -(x.a + (x.b * (sd.sample k).re - 0 * (sd.sample k).im)); ring1
    · change 0 + (-x.b * (sd.sample k).im + 0 * (sd.sample k).re) =
        -(0 + (x.b * (sd.sample k).im + 0 * (sd.sample k).re)); ring1
  exact hL.trans ((Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ hS).toNamed.trans hR.symm)

/-- Helper: `0 < x.neg` implies `x < 0`. -/
private def strict_lt_zero_of_neg_pos {x : CoherentNamed}
    (xReal : NamedEquivalent x.name x.conj.name)
    (hNegPos : Strict (Coherence.exact 0) x.neg) : Strict x (Coherence.exact 0) := by
  let sx := RealProjection.source x
  have eqX := RealProjection.equivalent x xReal
  have hAg := CoherentEvaluation.neg_agrees x sx eqX
  let hP := (hNegPos.replaceSecond (target := CoherentNamed.ofApproximation sx.neg.toApproximation) hAg).2.val
  have hLt : Strict (CoherentNamed.ofApproximation sx.toApproximation) (Coherence.exact 0) :=
    { firstState := hP.secondState
      firstPersists := fun ⟨k, _, hk⟩ => ⟨k, Nat.zero_le k, hk⟩
      secondState := (Coherence.exact 0).name.state
      secondPersists := fun hv => hv
      gap := hP.gap
      positive := hP.positive
      lower := fun {vx v0} hvx hv0 => by
        have hv0Eq : v0 = 0 := hv0
        obtain ⟨k, hk, hvxEq⟩ := hvx
        have h := hP.lower (by change _ = _; rfl) ⟨k, hk, rfl⟩
        rw [hv0Eq, hvxEq]
        change hP.gap ≤ 0 - (sx.sample k).re
        change hP.gap ≤ (sx.neg.sample k).re - 0 at h
        rw [GeometricApproximation.neg_sample] at h
        change hP.gap ≤ -(sx.sample k).re - 0 at h
        have e : -(sx.sample k).re - 0 = 0 - (sx.sample k).re := by ring1
        rwa [e] at h }
  exact (hLt.replaceFirst eqX.symm).2.val

/-- Try to certify `0 < y` or `y < 0` directly from refined process balls of `y`
(shrinking squared-radius target by `1/16` per step), with zero `RealProjection` or
`Strict.replaceSecond` overhead. -/
def tryDecideSignUp (y : CoherentNamed) :
    (target : Rational) → 0 < target → Nat →
      Option (Strict (Coherence.exact 0) y ⊕ Strict y (Coherence.exact 0))
  | _, _, 0 => none
  | target, hTarget, fuel + 1 =>
    let st := y.name.process.refine y.name.state target hTarget
    let b := y.name.process.ball st
    let v := b.center.re
    let err := b.radiusSq
    let half : Rational := 1 / 2
    if hPos : 0 < v ∧ 4 * err < v * v then
      have hHalfPos : 0 < half := by decide
      some (.inl
        { firstState := (Coherence.exact 0).name.state
          firstPersists := fun hv => hv
          secondState := st
          secondPersists := fun hz => y.name.process.refine_persists y.name.state target hTarget hz
          gap := half * v
          positive := mul_pos_direct hHalfPos hPos.1
          lower := fun {v0 vm} hv0 hvm => by
            have hv0Eq : v0 = 0 := hv0
            rw [hv0Eq]
            have hClose : (vm.re - v) ^ 2 ≤ err :=
              (re_sub_sq_le_basic_normSq vm b.center).trans (y.name.process.possible_inside hvm)
            change half * v ≤ vm.re - 0
            have e0 : vm.re - 0 = vm.re := by ring1
            rw [e0]
            if hLt : vm.re < half * v then
              have hHvPos : 0 < half * v := mul_pos_direct hHalfPos hPos.1
              have h1m : (1 : Rational) - half = half := by decide
              have hDiff : half * v < v - vm.re := by
                have hSub := sub_lt_sub_left_direct hLt v
                have eV : v - half * v = ((1 : Rational) - half) * v := by ring1
                rw [eV, h1m] at hSub
                exact hSub
              have hDiffPos : 0 < v - vm.re := hHvPos.trans hDiff
              have hSqLt : (half * v) * (half * v) < (v - vm.re) * (v - vm.re) :=
                (mul_lt_mul_of_pos_left_direct hHvPos hDiff).trans
                  (mul_lt_mul_of_pos_right_direct hDiff hDiffPos)
              have eSq : (v - vm.re) * (v - vm.re) = (vm.re - v) ^ 2 := by ring1
              rw [eSq] at hSqLt
              have hErrLt : (half * v) * (half * v) < err := hSqLt.trans_le hClose
              have h4 := mul_lt_mul_of_pos_left_direct (by decide : (0 : Rational) < 4) hErrLt
              have h4h : (4 : Rational) * (half * half) = 1 := by decide
              have e4 : 4 * ((half * v) * (half * v)) = (4 * (half * half)) * (v * v) := by ring1
              rw [e4, h4h, one_mul] at h4
              exact False.elim (lt_irrefl _ (h4.trans hPos.2))
            else
              exact not_lt.mp hLt })
    else if hNeg : v < 0 ∧ 4 * err < v * v then
      have hHalfPos : 0 < half := by decide
      have hNegVPos : 0 < -v := by
        have h := sub_lt_sub_left_direct hNeg.1 0
        have e1 : (0 : Rational) - 0 = 0 := by ring1
        have e2 : (0 : Rational) - v = -v := by ring1
        rwa [e1, e2] at h
      some (.inr
        { firstState := st
          firstPersists := fun hz => y.name.process.refine_persists y.name.state target hTarget hz
          secondState := (Coherence.exact 0).name.state
          secondPersists := fun hv => hv
          gap := half * (-v)
          positive := mul_pos_direct hHalfPos hNegVPos
          lower := fun {vm v0} hvm hv0 => by
            have hv0Eq : v0 = 0 := hv0
            rw [hv0Eq]
            have hClose : (vm.re - v) ^ 2 ≤ err :=
              (re_sub_sq_le_basic_normSq vm b.center).trans (y.name.process.possible_inside hvm)
            change half * (-v) ≤ 0 - vm.re
            if hLt : 0 - vm.re < half * (-v) then
              have hHvPos : 0 < half * (-v) := mul_pos_direct hHalfPos hNegVPos
              have h1m : (1 : Rational) - half = half := by decide
              have hDiff : half * (-v) < vm.re - v := by
                have hSub := sub_lt_sub_left_direct hLt (-v)
                have e1 : -v - (0 - vm.re) = vm.re - v := by ring1
                have e2 : -v - half * (-v) = ((1 : Rational) - half) * (-v) := by ring1
                rw [e1, e2, h1m] at hSub
                exact hSub
              have hDiffPos : 0 < vm.re - v := hHvPos.trans hDiff
              have hSqLt : (half * (-v)) * (half * (-v)) < (vm.re - v) * (vm.re - v) :=
                (mul_lt_mul_of_pos_left_direct hHvPos hDiff).trans
                  (mul_lt_mul_of_pos_right_direct hDiff hDiffPos)
              have eSq : (vm.re - v) * (vm.re - v) = (vm.re - v) ^ 2 := by ring1
              rw [eSq] at hSqLt
              have hErrLt : (half * (-v)) * (half * (-v)) < err := hSqLt.trans_le hClose
              have h4 := mul_lt_mul_of_pos_left_direct (by decide : (0 : Rational) < 4) hErrLt
              have h4h : (4 : Rational) * (half * half) = 1 := by decide
              have e4 : 4 * ((half * (-v)) * (half * (-v))) = (4 * (half * half)) * (v * v) := by ring1
              rw [e4, h4h, one_mul] at h4
              exact False.elim (lt_irrefl _ (h4.trans hNeg.2))
            else
              exact not_lt.mp hLt })
    else tryDecideSignUp y ((1 / 16 : Rational) * target) (mul_pos_direct (by decide) hTarget) fuel

/-- Try to certify `Strict a b` directly from refined process balls of `a` and `b`
(shrinking squared-radius target by `1/16` per step), with zero `Strict.replaceFirst` /
`Strict.replaceSecond` / `Equivalent.trans` overhead. -/
def tryStrictBetween (a b : CoherentNamed) :
    (target : Rational) → 0 < target → Nat → Option (Strict a b)
  | _, _, 0 => none
  | target, hTarget, fuel + 1 =>
    let stA := a.name.process.refine a.name.state target hTarget
    let stB := b.name.process.refine b.name.state target hTarget
    let ballA := a.name.process.ball stA
    let ballB := b.name.process.ball stB
    let diff := ballB.center.re - ballA.center.re
    let qtr : Rational := 1 / 4
    let half : Rational := 1 / 2
    if hOk : 0 < diff ∧ 16 * ballA.radiusSq < diff * diff ∧ 16 * ballB.radiusSq < diff * diff then
      have hHalfPos : 0 < half := by decide
      have hQtrPos : 0 < qtr := by decide
      some
        { firstState := stA
          firstPersists := fun hz => a.name.process.refine_persists a.name.state target hTarget hz
          secondState := stB
          secondPersists := fun hz => b.name.process.refine_persists b.name.state target hTarget hz
          gap := half * diff
          positive := mul_pos_direct hHalfPos hOk.1
          lower := fun {xa xb} hxa hxb => by
            have hCloseA : (xa.re - ballA.center.re) ^ 2 ≤ ballA.radiusSq :=
              (re_sub_sq_le_basic_normSq xa ballA.center).trans (a.name.process.possible_inside hxa)
            have hCloseB : (xb.re - ballB.center.re) ^ 2 ≤ ballB.radiusSq :=
              (re_sub_sq_le_basic_normSq xb ballB.center).trans (b.name.process.possible_inside hxb)
            have h16q : (16 : Rational) * (qtr * qtr) = 1 := by decide
            have hQtrDiffPos : 0 < qtr * diff := mul_pos_direct hQtrPos hOk.1
            have hA : xa.re - ballA.center.re ≤ qtr * diff := by
              if hLt : qtr * diff < xa.re - ballA.center.re then
                have hPos := hQtrDiffPos.trans hLt
                have hSq := (mul_lt_mul_of_pos_left_direct hQtrDiffPos hLt).trans
                  (mul_lt_mul_of_pos_right_direct hLt hPos)
                have eSq : (xa.re - ballA.center.re) * (xa.re - ballA.center.re) =
                    (xa.re - ballA.center.re) ^ 2 := by ring1
                rw [eSq] at hSq
                have h16 := mul_lt_mul_of_pos_left_direct (by decide : (0 : Rational) < 16) (hSq.trans_le hCloseA)
                have e16 : 16 * ((qtr * diff) * (qtr * diff)) = (16 * (qtr * qtr)) * (diff * diff) := by ring1
                rw [e16, h16q, one_mul] at h16
                exact False.elim (lt_irrefl _ (h16.trans hOk.2.1))
              else exact not_lt.mp hLt
            have hB : ballB.center.re - xb.re ≤ qtr * diff := by
              if hLt : qtr * diff < ballB.center.re - xb.re then
                have hPos := hQtrDiffPos.trans hLt
                have hSq := (mul_lt_mul_of_pos_left_direct hQtrDiffPos hLt).trans
                  (mul_lt_mul_of_pos_right_direct hLt hPos)
                have eSq : (ballB.center.re - xb.re) * (ballB.center.re - xb.re) =
                    (xb.re - ballB.center.re) ^ 2 := by ring1
                rw [eSq] at hSq
                have h16 := mul_lt_mul_of_pos_left_direct (by decide : (0 : Rational) < 16) (hSq.trans_le hCloseB)
                have e16 : 16 * ((qtr * diff) * (qtr * diff)) = (16 * (qtr * qtr)) * (diff * diff) := by ring1
                rw [e16, h16q, one_mul] at h16
                exact False.elim (lt_irrefl _ (h16.trans hOk.2.2))
              else exact not_lt.mp hLt
            have hSum := add_le_add_direct hA hB
            have hSub := sub_le_sub_left_direct hSum diff
            have hHalfEq : (1 : Rational) - qtr - qtr = half := by decide
            have eL : diff - (qtr * diff + qtr * diff) = ((1 : Rational) - qtr - qtr) * diff := by ring1
            have eR : diff - ((xa.re - ballA.center.re) + (ballB.center.re - xb.re)) = xb.re - xa.re := by
              dsimp only [diff]; ring1
            rw [eL, hHalfEq, eR] at hSub
            exact hSub }
    else tryStrictBetween a b ((1 / 16 : Rational) * target) (mul_pos_direct (by decide) hTarget) fuel

/-- Algebraic fallback for `QuadRat.sign_pos`. -/
private def QuadRat.sign_pos_alg (spec : QuadSpec) (x : QuadRat) (h : x.sign spec.d = 1) :
    Strict (Coherence.exact 0) (x.toCoherent spec.sqrtD) := by
  unfold QuadRat.sign at h
  split at h
  · rename_i ha0
    split at h
    · cases h
    · rename_i hbNe
      split at h
      · rename_i hbPos
        have haLe : 0 ≤ x.a := by rw [ha0]
        exact toCoherent_pos_of_nonneg spec haLe hbPos.le (.inr hbNe)
      · cases h
  · rename_i haNe
    split at h
    · rename_i haPos
      split at h
      · rename_i hbGe
        exact toCoherent_pos_of_nonneg spec haPos.le hbGe (.inl haNe)
      · rename_i hbNotGe
        have hbLt : x.b < 0 := lt_of_not_ge hbNotGe
        dsimp only at h
        split at h
        · cases h
        · split at h
          · rename_i hDiffPos
            -- `x.a > 0`, `x.b < 0`, `x.norm spec.d > 0`, and `x.conj = a + (-b)√d > 0`!
            have hConjPos : Strict (Coherence.exact 0) (x.conj.toCoherent spec.sqrtD) :=
              toCoherent_pos_of_nonneg spec haPos.le
                (by
                  have hn := neg_lt_neg_direct hbLt
                  have e0 : -(0 : Rational) = 0 := by decide
                  rw [e0] at hn; exact hn.le)
                (.inl haNe)
            have hNormPos : Strict (Coherence.exact 0)
                ((x.toCoherent spec.sqrtD).mul (x.conj.toCoherent spec.sqrtD)) :=
              ((exactRatStrict hDiffPos).replaceSecond (QuadRat.toCoherent_norm spec x).symm).2.val
            exact strict_pos_of_mul_pos hConjPos hNormPos
              (QuadRat.toCoherent_real spec x) (QuadRat.toCoherent_real spec x.conj)
          · cases h
    · rename_i haNotPos
      have haLt : x.a < 0 := lt_of_le_of_ne (le_of_not_gt haNotPos) haNe
      split at h
      · cases h
      · rename_i hbNotLe
        have hbPos : 0 < x.b := lt_of_not_ge hbNotLe
        dsimp only at h
        split at h
        · cases h
        · split at h
          · rename_i hDiffPos
            -- `x.a < 0`, `x.b > 0`, `d * b^2 - a^2 > 0`, so `w = (-a) + b√d > 0`
            -- and `x * w = d * b^2 - a^2 > 0`!
            have hNegALt : 0 < -x.a := by
              have hn := neg_lt_neg_direct haLt
              have e0 : -(0 : Rational) = 0 := by decide
              rwa [e0] at hn
            let w : QuadRat := ⟨-x.a, x.b⟩
            have hWPos : Strict (Coherence.exact 0) (w.toCoherent spec.sqrtD) :=
              toCoherent_pos_of_nonneg spec hNegALt.le hbPos.le (.inr hbPos.ne')
            have hMulEq : x.mul spec.d w = QuadRat.ofRat (spec.d * x.b ^ 2 - x.a ^ 2) := by
              cases x; unfold QuadRat.mul QuadRat.ofRat
              dsimp only [w]
              congr 1 <;> ring1
            have hProdEq : NamedEquivalent
                ((x.toCoherent spec.sqrtD).mul (w.toCoherent spec.sqrtD)).name
                (Coherence.exact (realPoint (spec.d * x.b ^ 2 - x.a ^ 2))).name := by
              have h1 := (QuadRat.toCoherent_mul spec x w).symm
              rw [hMulEq] at h1
              exact h1.trans (QuadRat.toCoherent_ofRat spec _)
            have hProdPos : Strict (Coherence.exact 0)
                ((x.toCoherent spec.sqrtD).mul (w.toCoherent spec.sqrtD)) :=
              ((exactRatStrict hDiffPos).replaceSecond hProdEq.symm).2.val
            exact strict_pos_of_mul_pos hWPos hProdPos
              (QuadRat.toCoherent_real spec x) (QuadRat.toCoherent_real spec w)
          · cases h

/-- Pure-rational sign soundness (positive case): `x.sign spec.d = 1 → 0 < x.toCoherent spec.sqrtD`. -/
def QuadRat.sign_pos (spec : QuadSpec) (x : QuadRat) (h : x.sign spec.d = 1) :
    Strict (Coherence.exact 0) (x.toCoherent spec.sqrtD) :=
  match tryDecideSignUp (x.toCoherent spec.sqrtD) (1 / 16) (by decide) 12 with
  | some (.inl hPos) => hPos
  | some (.inr hNeg) =>
    False.elim (strict_not_equiv (hNeg.trans (QuadRat.sign_pos_alg spec x h)) (NamedEquivalent.refl _))
  | none => QuadRat.sign_pos_alg spec x h

/-- Algebraic fallback for `QuadRat.sign_neg`. -/
private def QuadRat.sign_neg_alg (spec : QuadSpec) (x : QuadRat) (h : x.sign spec.d = -1) :
    Strict (x.toCoherent spec.sqrtD) (Coherence.exact 0) := by
  have hNegSign : x.neg.sign spec.d = 1 := by
    have hNegA : (-x.a = 0) ↔ (x.a = 0) := by
      constructor
      · intro h0; have := congrArg Neg.neg h0; have e1 : -(-x.a) = x.a := by ring1
        have e2 : -(0 : Rational) = 0 := by decide
        rwa [e1, e2] at this
      · intro h0; rw [h0]; decide
    have hNegB : (-x.b = 0) ↔ (x.b = 0) := by
      constructor
      · intro h0; have := congrArg Neg.neg h0; have e1 : -(-x.b) = x.b := by ring1
        have e2 : -(0 : Rational) = 0 := by decide
        rwa [e1, e2] at this
      · intro h0; rw [h0]; decide
    have hSqA : (-x.a) ^ 2 = x.a ^ 2 := by ring1
    have hSqB : (-x.b) ^ 2 = x.b ^ 2 := by ring1
    unfold QuadRat.sign at h ⊢
    change (if -x.a = 0 then _ else _) = 1
    split at h
    · rename_i ha0
      have ha0' : -x.a = 0 := hNegA.mpr ha0
      split
      · split at h
        · cases h
        · rename_i hbNe
          have hbNe' : -x.b ≠ 0 := fun h0 => hbNe (hNegB.mp h0)
          split
          · rename_i h0; exact False.elim (hbNe' h0)
          · split at h
            · cases h
            · rename_i hbNotPos
              have hbNeg : x.b < 0 := lt_of_le_of_ne (le_of_not_gt hbNotPos) hbNe
              have hPos : 0 < -x.b := by
                have hn := neg_lt_neg_direct hbNeg
                have e0 : -(0 : Rational) = 0 := by decide
                rwa [e0] at hn
              split
              · rfl
              · rename_i hN; exact False.elim (hN hPos)
      · rename_i hN; exact False.elim (hN ha0')
    · rename_i haNe
      have haNe' : -x.a ≠ 0 := fun h0 => haNe (hNegA.mp h0)
      split
      · rename_i h0; exact False.elim (haNe' h0)
      · split at h
        · rename_i haPos
          have hNegANotPos : ¬ (0 < -x.a) := fun hP => by
            have hn := neg_lt_neg_direct haPos
            have e0 : -(0 : Rational) = 0 := by decide
            rw [e0] at hn
            exact not_lt_of_ge hn.le hP
          split
          · rename_i hP; exact False.elim (hNegANotPos hP)
          · split at h
            · cases h
            · rename_i hbNotGe
              have hbLt : x.b < 0 := lt_of_not_ge hbNotGe
              have hNegBNotLe : ¬ (-x.b ≤ 0) := fun hL => by
                have hn := neg_lt_neg_direct hbLt
                have e0 : -(0 : Rational) = 0 := by decide
                rw [e0] at hn
                exact not_lt_of_ge hL hn
              split
              · rename_i hL; exact False.elim (hNegBNotLe hL)
              · dsimp only at h ⊢
                change (if spec.d * (-x.b) ^ 2 - (-x.a) ^ 2 = 0 then 0
                  else if 0 < spec.d * (-x.b) ^ 2 - (-x.a) ^ 2 then 1 else -1) = 1
                rw [hSqA, hSqB]
                split at h
                · cases h
                · rename_i hDiffNe
                  have hRevPos : 0 < spec.d * x.b ^ 2 - x.a ^ 2 := by
                    split at h
                    · cases h
                    · rename_i hNotPos
                      have hLt : x.a ^ 2 - spec.d * x.b ^ 2 < 0 := lt_of_le_of_ne (le_of_not_gt hNotPos) hDiffNe
                      have hn := neg_lt_neg_direct hLt
                      have e1 : -(x.a ^ 2 - spec.d * x.b ^ 2) = spec.d * x.b ^ 2 - x.a ^ 2 := by ring1
                      have e0 : -(0 : Rational) = 0 := by decide
                      rwa [e1, e0] at hn
                  split
                  · rename_i h0; rw [h0] at hRevPos; exact False.elim (not_lt_of_ge (le_refl _) hRevPos)
                  · rfl
        · rename_i haNotPos
          have haLt : x.a < 0 := lt_of_le_of_ne (le_of_not_gt haNotPos) haNe
          have hNegAPos : 0 < -x.a := by
            have hn := neg_lt_neg_direct haLt
            have e0 : -(0 : Rational) = 0 := by decide
            rwa [e0] at hn
          split
          · split at h
            · rename_i hbLe
              have hNegBGe : 0 ≤ -x.b := by
                have hn := neg_le_neg_direct hbLe
                have e0 : -(0 : Rational) = 0 := by decide
                rwa [e0] at hn
              split
              · rfl
              · rename_i hN; exact False.elim (hN hNegBGe)
            · rename_i hbNotLe
              have hbPos : 0 < x.b := lt_of_not_ge hbNotLe
              have hNegBNotGe : ¬ (0 ≤ -x.b) := fun hG => by
                have hn := neg_lt_neg_direct hbPos
                have e0 : -(0 : Rational) = 0 := by decide
                rw [e0] at hn
                exact not_lt_of_ge hG hn
              split
              · rename_i hG; exact False.elim (hNegBNotGe hG)
              · dsimp only at h ⊢
                change (if (-x.a) ^ 2 - spec.d * (-x.b) ^ 2 = 0 then 0
                  else if 0 < (-x.a) ^ 2 - spec.d * (-x.b) ^ 2 then 1 else -1) = 1
                rw [hSqA, hSqB]
                split at h
                · cases h
                · rename_i hDiffNe
                  have hRevPos : 0 < x.a ^ 2 - spec.d * x.b ^ 2 := by
                    split at h
                    · cases h
                    · rename_i hNotPos
                      have hLt : spec.d * x.b ^ 2 - x.a ^ 2 < 0 := lt_of_le_of_ne (le_of_not_gt hNotPos) hDiffNe
                      have hn := neg_lt_neg_direct hLt
                      have e1 : -(spec.d * x.b ^ 2 - x.a ^ 2) = x.a ^ 2 - spec.d * x.b ^ 2 := by ring1
                      have e0 : -(0 : Rational) = 0 := by decide
                      rwa [e1, e0] at hn
                  split
                  · rename_i h0; rw [h0] at hRevPos; exact False.elim (not_lt_of_ge (le_refl _) hRevPos)
                  · rfl
          · rename_i hN; exact False.elim (hN hNegAPos)
  have hNegPos : Strict (Coherence.exact 0) (x.toCoherent spec.sqrtD).neg :=
    ((QuadRat.sign_pos spec x.neg hNegSign).replaceSecond (toCoherent_neg spec x)).2.val
  exact strict_lt_zero_of_neg_pos (QuadRat.toCoherent_real spec x) hNegPos

/-- Pure-rational sign soundness (negative case): `x.sign spec.d = -1 → x.toCoherent spec.sqrtD < 0`. -/
def QuadRat.sign_neg (spec : QuadSpec) (x : QuadRat) (h : x.sign spec.d = -1) :
    Strict (x.toCoherent spec.sqrtD) (Coherence.exact 0) :=
  match tryDecideSignUp (x.toCoherent spec.sqrtD) (1 / 16) (by decide) 12 with
  | some (.inr hNeg) => hNeg
  | some (.inl hPos) =>
    False.elim (strict_not_equiv ((QuadRat.sign_neg_alg spec x h).trans hPos) (NamedEquivalent.refl _))
  | none => QuadRat.sign_neg_alg spec x h

/-- Irrationality implies `x.sign spec.d = 0 ↔ x = QuadRat.zero`! -/
theorem QuadRat.eq_zero_of_sign_zero (spec : QuadSpec) (x : QuadRat) (h : x.sign spec.d = 0) :
    x = QuadRat.zero := by
  have hSqNe : ∀ (u v : Rational), v ≠ 0 → u ^ 2 - spec.d * v ^ 2 ≠ 0 := by
    intro u v hv hEq
    have hD : (u / v) ^ 2 = spec.d := by
      have h1 : u ^ 2 = spec.d * v ^ 2 := by
        have hAdd := congrArg (· + spec.d * v ^ 2) hEq
        have eL : u ^ 2 - spec.d * v ^ 2 + spec.d * v ^ 2 = u ^ 2 := by ring1
        have eR : (0 : Rational) + spec.d * v ^ 2 = spec.d * v ^ 2 := by ring1
        rwa [eL, eR] at hAdd
      rw [Fraction.Field.div_eq_mul_inv_direct]
      calc (u * v⁻¹) ^ 2
          = u ^ 2 * (v⁻¹) ^ 2 := by ring1
        _ = (spec.d * v ^ 2) * (v⁻¹) ^ 2 := by rw [h1]
        _ = spec.d * (v * v⁻¹) ^ 2 := by ring1
        _ = spec.d * 1 ^ 2 := by rw [Fraction.Field.mul_inv_cancel v hv]
        _ = spec.d := by ring1
    exact spec.nonSquare (u / v) hD
  unfold QuadRat.sign at h
  split at h
  · rename_i ha0
    split at h
    · rename_i hb0; cases x; dsimp only at ha0 hb0; rw [ha0, hb0]; rfl
    · split at h <;> cases h
  · rename_i haNe
    split at h
    · split at h
      · cases h
      · rename_i hbNotGe
        have hbNe : x.b ≠ 0 := (lt_of_not_ge hbNotGe).ne
        dsimp only at h
        split at h
        · rename_i h0; exact False.elim (hSqNe x.a x.b hbNe h0)
        · split at h <;> cases h
    · split at h
      · cases h
      · rename_i hbNotLe
        have hbNe : x.b ≠ 0 := (lt_of_not_ge hbNotLe).ne'
        dsimp only at h
        split at h
        · rename_i h0
          have h0' : x.a ^ 2 - spec.d * x.b ^ 2 = 0 := by
            have hn := congrArg Neg.neg h0
            have e1 : -(spec.d * x.b ^ 2 - x.a ^ 2) = x.a ^ 2 - spec.d * x.b ^ 2 := by ring1
            have e0 : -(0 : Rational) = 0 := by decide
            rwa [e1, e0] at hn
          exact False.elim (hSqNe x.a x.b hbNe h0')
        · split at h <;> cases h

/-- Linear independence over `ℚ`: if `x.toCoherent spec.sqrtD ≃ 0`, then `x = QuadRat.zero`! -/
theorem QuadRat.eq_zero_of_toCoherent_zero (spec : QuadSpec) (x : QuadRat)
    (hZero : NamedEquivalent (x.toCoherent spec.sqrtD).name (Coherence.exact 0).name) :
    x = QuadRat.zero := by
  cases hS : x.sign spec.d with
  | ofNat n =>
    cases n with
    | zero => exact QuadRat.eq_zero_of_sign_zero spec x hS
    | succ k =>
      cases k with
      | zero => exact False.elim (strict_not_equiv (QuadRat.sign_pos spec x hS) hZero.symm)
      | succ _ =>
        exact False.elim (by
          unfold QuadRat.sign at hS
          repeat first | dsimp only at hS | split at hS | cases hS)
  | negSucc k =>
    cases k with
    | zero => exact False.elim (strict_not_equiv (QuadRat.sign_neg spec x hS) hZero)
    | succ _ =>
      exact False.elim (by
        unfold QuadRat.sign at hS
        repeat first | dsimp only at hS | split at hS | cases hS)

/-! ### Polynomials `QuadPoly` over `ℚ(√d)` and Galois norm elimination -/

set_option genInjectivity false in
/-- Dense polynomial with coefficients in `ℚ(√d)` stored high-to-low (matching `DensePolynomial`). -/
structure QuadPoly where
  /-- Coefficients in descending degree order `[c_n, ..., c_0]`. -/
  coeffs : List QuadRat
deriving DecidableEq

constructive_injectivity QuadPoly

namespace QuadPoly

/-- Zero polynomial `0`. -/
@[expose] def zero : QuadPoly := ⟨[]⟩

/-- Constant polynomial `c`. -/
@[expose] def constant (c : QuadRat) : QuadPoly := ⟨[c]⟩

/-- Identity polynomial `X`. -/
@[expose] def varX : QuadPoly := ⟨[QuadRat.one, QuadRat.zero]⟩

/-- Embed a rational `CoordinatePolynomial` into `QuadPoly`. -/
@[expose] def ofRatPoly (P : CoordinatePolynomial) : QuadPoly :=
  ⟨P.coeffs.map QuadRat.ofRat⟩

/-- Rational part `F_a(X) ∈ ℚ[X]` where `F(X) = F_a(X) + √d · F_b(X)`. -/
@[expose] def realPart (F : QuadPoly) : CoordinatePolynomial :=
  ⟨F.coeffs.map (·.a)⟩

/-- Radical part `F_b(X) ∈ ℚ[X]` where `F(X) = F_a(X) + √d · F_b(X)`. -/
@[expose] def sqrtPart (F : QuadPoly) : CoordinatePolynomial :=
  ⟨F.coeffs.map (·.b)⟩

/-- Galois conjugate polynomial `F̄(X) = F_a(X) - √d · F_b(X)`. -/
@[expose] def conjPoly (F : QuadPoly) : QuadPoly :=
  ⟨F.coeffs.map QuadRat.conj⟩

/-- Negate every coefficient of `F`. -/
@[expose] def neg (F : QuadPoly) : QuadPoly :=
  ⟨F.coeffs.map QuadRat.neg⟩

/-- Scale every coefficient of `F` by `c ∈ ℚ(√d)`. -/
@[expose] def scale (d : Rational) (c : QuadRat) (F : QuadPoly) : QuadPoly :=
  ⟨F.coeffs.map (QuadRat.mul d c)⟩

/-- Multiply `F` by `X` (append trailing `0`). -/
@[expose] def mulX (F : QuadPoly) : QuadPoly :=
  ⟨F.coeffs ++ [QuadRat.zero]⟩

/-- Helper: pad a coefficient list on the left with `k` zeros. -/
@[expose] def padLeft : Nat → List QuadRat → List QuadRat
  | 0, cs => cs
  | k + 1, cs => QuadRat.zero :: padLeft k cs

/-- Helper: zip-add two equal-length lists of `QuadRat`. -/
@[expose] def addLists : List QuadRat → List QuadRat → List QuadRat
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => QuadRat.add x y :: addLists xs ys

/-- Polynomial addition over `ℚ(√d)`. -/
@[expose] def add (F G : QuadPoly) : QuadPoly :=
  let lf := F.coeffs.length
  let lg := G.coeffs.length
  if lf ≤ lg then ⟨addLists (padLeft (lg - lf) F.coeffs) G.coeffs⟩
  else ⟨addLists F.coeffs (padLeft (lf - lg) G.coeffs)⟩

/-- Polynomial subtraction over `ℚ(√d)`. -/
@[expose] def sub (F G : QuadPoly) : QuadPoly := add F G.neg

/-- Polynomial multiplication over `ℚ(√d)` by Horner expansion of `F`. -/
@[expose] def mul (d : Rational) (F G : QuadPoly) : QuadPoly :=
  F.coeffs.foldl (fun acc c => add (mulX acc) (scale d c G)) zero

/-- Polynomial composition `F(G(X))` over `ℚ(√d)` by Horner evaluation. -/
@[expose] def compose (d : Rational) (F G : QuadPoly) : QuadPoly :=
  F.coeffs.foldl (fun acc c => add (mul d acc G) (constant c)) zero

/-- Exact `n`-fold polynomial iterate `F^[n]` over `ℚ(√d)`. -/
@[expose] def iterate (d : Rational) (F : QuadPoly) : Nat → QuadPoly
  | 0 => varX
  | n + 1 => compose d F (iterate d F n)

/-- Formal derivative `F'(X)` over `ℚ(√d)`. -/
@[expose] def deriv (F : QuadPoly) : QuadPoly :=
  let rec go : List QuadRat → List QuadRat
    | [] => []
    | [_] => []
    | c :: rest =>
      let k : Rational := (rest.length : Nat)
      ⟨k * c.a, k * c.b⟩ :: go rest
  ⟨go F.coeffs⟩

/-- Exact Horner evaluation of `F` at a `QuadRat` scalar `x`. -/
@[expose] def evalQuad (d : Rational) (F : QuadPoly) (x : QuadRat) : QuadRat :=
  F.coeffs.foldl (fun acc c => QuadRat.add (QuadRat.mul d acc x) c) QuadRat.zero

/-- Coherent Horner evaluation of `F` at any `x : CoherentNamed`. -/
@[expose] def evalCoherent (sqrtD : CoherentNamed) (F : QuadPoly) (x : CoherentNamed) : CoherentNamed :=
  F.coeffs.foldl (fun acc c => (acc.mul x).add (c.toCoherent sqrtD)) (Coherence.exact 0)

/-- Recursive Horner `Sidecar` accumulator for `QuadPoly.evalSidecar`. -/
private def evalSidecarAux {sqrtD x : CoherentNamed} (sqrtDOwner : Sidecar sqrtD) (xOwner : Sidecar x) :
    (cs : List QuadRat) → {acc : CoherentNamed} → Sidecar acc →
    Sidecar (cs.foldl (fun a c => (a.mul x).add (c.toCoherent sqrtD)) acc)
  | [], _, accOwn => accOwn
  | c :: rest, _, accOwn =>
    evalSidecarAux sqrtDOwner xOwner rest ((accOwn.mul xOwner).add (c.toSidecar sqrtDOwner))

/-- Algebraic `Sidecar` for `F.evalCoherent sqrtD x` from `sqrtDOwner` and `xOwner`. -/
def evalSidecar {sqrtD x : CoherentNamed} (sqrtDOwner : Sidecar sqrtD)
    (F : QuadPoly) (xOwner : Sidecar x) : Sidecar (F.evalCoherent sqrtD x) :=
  evalSidecarAux sqrtDOwner xOwner F.coeffs (Sidecar.ofRational (RationalSidecar.exact 0))

/-- Rational Galois norm `N(F)(X) = F_a(X)^2 - d · F_b(X)^2 ∈ ℚ[X]`:
vanishes whenever `F(r) ≃ 0` (since `N(F)(r) = F(r) · F̄(r)`). -/
@[expose] def normPoly (d : Rational) (F : QuadPoly) : CoordinatePolynomial :=
  let fa := F.realPart
  let fb := F.sqrtPart
  fa * fa - DensePolynomial.constant d * (fb * fb)

/-- Compose a Gaussian polynomial `M ∈ ℚ(i)[Y]` with `F = F_a + √d · F_b` in the ring
`(ℚ(i)[X])[√d]`, returning `(A, B)` such that `M(F(X)) = A(X) + √d · B(X)`. -/
@[expose] def gaussSubstPair (d : Rational) (M : CoefficientPolynomial) (F : QuadPoly) :
    CoefficientPolynomial × CoefficientPolynomial :=
  let fa := gaussianPolynomial F.realPart
  let fb := gaussianPolynomial F.sqrtPart
  let dC : CoefficientPolynomial := DensePolynomial.constant (realPoint d)
  M.coeffs.foldl
    (fun (p : CoefficientPolynomial × CoefficientPolynomial) (c : Canonical) =>
      let newA := p.1 * fa + dC * (p.2 * fb) + DensePolynomial.constant c
      let newB := p.1 * fb + p.2 * fa
      (newA, newB))
    (0, 0)

/-- Gaussian Galois norm `H = A^2 - d · B^2 ∈ ℚ(i)[X]` of `M(F(X)) = A(X) + √d · B(X)`:
satisfies `H(r) ≃ M(F(r)) · (A(r) - √d · B(r))`, so `H(r) ≃ 0` whenever `M(F(r)) ≃ 0`. -/
@[expose] def gaussNormPoly (d : Rational) (M : CoefficientPolynomial) (F : QuadPoly) :
    CoefficientPolynomial :=
  let (A, B) := gaussSubstPair d M F
  A * A - DensePolynomial.constant (realPoint d) * (B * B)

end QuadPoly

/-! ### Coherent evaluation laws for `QuadPoly`, `normPoly`, and `gaussNormPoly` -/

/-- Exact decomposition `F.evalCoherent sqrtD x ≃ polyEval F.realPart x + sqrtD · polyEval F.sqrtPart x`! -/
def QuadPoly.evalCoherent_eq_parts (spec : QuadSpec) (F : QuadPoly) (x : CoherentNamed) :
    NamedEquivalent (F.evalCoherent spec.sqrtD x).name
      ((polyEval F.realPart x).add (spec.sqrtD.mul (polyEval F.sqrtPart x))).name := by
  let sd := GeometricApproximation.ofNamed spec.sqrtD.name
  let sx := GeometricApproximation.ofNamed x.name
  have eqD := CoherentEvaluation.named_agrees spec.sqrtD
  have eqX := CoherentEvaluation.named_agrees x
  -- Induction on `F.coeffs` with general accumulator `acc = accA + sqrtD * accB`!
  have hFold : ∀ (cs : List QuadRat) (acc accA accB : CoherentNamed)
      (sAccA sAccB : GeometricApproximation),
      NamedEquivalent accA.name sAccA.toApproximation.toNamed →
      NamedEquivalent accB.name sAccB.toApproximation.toNamed →
      NamedEquivalent acc.name (sAccA.add (sd.mul sAccB)).toApproximation.toNamed →
      NamedEquivalent
        (cs.foldl (fun a c => (a.mul x).add (c.toCoherent spec.sqrtD)) acc).name
        ((Horner.horner x accA (cs.map (fun c => realPoint c.a))).add
          (spec.sqrtD.mul (Horner.horner x accB (cs.map (fun c => realPoint c.b))))).name := by
    intro cs
    induction cs with
    | nil =>
      intro acc accA accB sAccA sAccB eA eB eAcc
      have hR := CoherentEvaluation.add_agrees accA (spec.sqrtD.mul accB) sAccA (sd.mul sAccB)
        eA (CoherentEvaluation.mul_agrees _ _ sd sAccB eqD eB)
      exact eAcc.trans hR.symm
    | cons c rest ih =>
      intro acc accA accB sAccA sAccB eA eB eAcc
      let sNextA := (sAccA.mul sx).add (GeometricApproximation.exact (realPoint c.a))
      let sNextB := (sAccB.mul sx).add (GeometricApproximation.exact (realPoint c.b))
      have eNextA : NamedEquivalent ((accA.mul x).add (Coherence.exact (realPoint c.a))).name
          sNextA.toApproximation.toNamed :=
        CoherentEvaluation.add_agrees _ _ (sAccA.mul sx) (GeometricApproximation.exact (realPoint c.a))
          (CoherentEvaluation.mul_agrees _ _ sAccA sx eA eqX) (CoherentEvaluation.exact_agrees _)
      have eNextB : NamedEquivalent ((accB.mul x).add (Coherence.exact (realPoint c.b))).name
          sNextB.toApproximation.toNamed :=
        CoherentEvaluation.add_agrees _ _ (sAccB.mul sx) (GeometricApproximation.exact (realPoint c.b))
          (CoherentEvaluation.mul_agrees _ _ sAccB sx eB eqX) (CoherentEvaluation.exact_agrees _)
      have eNextAcc : NamedEquivalent ((acc.mul x).add (c.toCoherent spec.sqrtD)).name
          (sNextA.add (sd.mul sNextB)).toApproximation.toNamed := by
        have hC := CoherentEvaluation.add_agrees _ _ (GeometricApproximation.exact (realPoint c.a))
          ((GeometricApproximation.exact (realPoint c.b)).mul sd)
          (CoherentEvaluation.exact_agrees _)
          (CoherentEvaluation.mul_agrees _ _ _ _ (CoherentEvaluation.exact_agrees _) eqD)
        have hL := CoherentEvaluation.add_agrees _ _ _ _
          (CoherentEvaluation.mul_agrees _ _ _ _ eAcc eqX) hC
        have hS : ∀ k, (((sAccA.add (sd.mul sAccB)).mul sx).add
            ((GeometricApproximation.exact (realPoint c.a)).add
              ((GeometricApproximation.exact (realPoint c.b)).mul sd))).sample k =
            (sNextA.add (sd.mul sNextB)).sample k := fun k => by
          dsimp only [sNextA, sNextB]
          simp only [GeometricApproximation.add_sample, GeometricApproximation.mul_sample,
              GeometricApproximation.exact_sample]
          ring1
        exact hL.trans (Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ hS).toNamed
      exact ih _ _ _ sNextA sNextB eNextA eNextB eNextAcc
  -- Check `gaussianPolynomial F.realPart` coeffs = `F.coeffs.map (fun c => realPoint c.a)`!
  have hMapA : (gaussianPolynomial F.realPart).coeffs = F.coeffs.map (fun c => realPoint c.a) := by
    change (F.coeffs.map (·.a)).map realPoint = F.coeffs.map (fun c => realPoint c.a)
    induction F.coeffs with
    | nil => rfl
    | cons _ _ ih => exact congrArg (List.cons _) ih
  have hMapB : (gaussianPolynomial F.sqrtPart).coeffs = F.coeffs.map (fun c => realPoint c.b) := by
    change (F.coeffs.map (·.b)).map realPoint = F.coeffs.map (fun c => realPoint c.b)
    induction F.coeffs with
    | nil => rfl
    | cons _ _ ih => exact congrArg (List.cons _) ih
  have h0Acc : NamedEquivalent (Coherence.exact 0).name
      ((GeometricApproximation.exact 0).add (sd.mul (GeometricApproximation.exact 0))).toApproximation.toNamed := by
    have hS : ∀ k, (GeometricApproximation.exact 0).sample k =
        ((GeometricApproximation.exact 0).add (sd.mul (GeometricApproximation.exact 0))).sample k := fun k => by
      rw [GeometricApproximation.add_sample, GeometricApproximation.mul_sample,
          GeometricApproximation.exact_sample, mul_zero, add_zero]
    exact (CoherentEvaluation.exact_agrees 0).trans
      (Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ hS).toNamed
  have hRes := hFold F.coeffs (Coherence.exact 0) (Coherence.exact 0) (Coherence.exact 0)
    (GeometricApproximation.exact 0) (GeometricApproximation.exact 0)
    (CoherentEvaluation.exact_agrees 0) (CoherentEvaluation.exact_agrees 0) h0Acc
  change NamedEquivalent (F.evalCoherent spec.sqrtD x).name
    ((Horner.horner x (Coherence.exact 0) (gaussianPolynomial F.realPart).coeffs).add
      (spec.sqrtD.mul (Horner.horner x (Coherence.exact 0) (gaussianPolynomial F.sqrtPart).coeffs))).name
  rw [hMapA, hMapB]
  exact hRes

/-- Operational realness of `F.evalCoherent spec.sqrtD x` when `x` is operationally real. -/
def QuadPoly.evalCoherent_real (spec : QuadSpec) (F : QuadPoly) {x : CoherentNamed}
    (xReal : NamedEquivalent x.name x.conj.name) :
    NamedEquivalent (F.evalCoherent spec.sqrtD x).name (F.evalCoherent spec.sqrtD x).conj.name := by
  have hEq := QuadPoly.evalCoherent_eq_parts spec F x
  have hPartsReal := real_add' (polyEval_real F.realPart xReal)
    (real_mul' spec.sqrtDReal (polyEval_real F.sqrtPart xReal))
  exact hEq.trans (hPartsReal.trans (CoherentNamed.conj_respects hEq.symm))

/-- Congruence of `F.evalCoherent spec.sqrtD` under `NamedEquivalent`. -/
def QuadPoly.evalCoherent_congr (spec : QuadSpec) (F : QuadPoly) {x y : CoherentNamed}
    (hEq : NamedEquivalent x.name y.name) :
    NamedEquivalent (F.evalCoherent spec.sqrtD x).name (F.evalCoherent spec.sqrtD y).name := by
  have hX := QuadPoly.evalCoherent_eq_parts spec F x
  have hY := QuadPoly.evalCoherent_eq_parts spec F y
  have hA := polyEval_congr F.realPart hEq
  have hB := polyEval_congr F.sqrtPart hEq
  exact hX.trans ((coherentAdd_respects _ _ _ _ hA
    (coherentMul_respects _ _ _ _ (NamedEquivalent.refl _) hB)).trans hY.symm)

/-- Coherent evaluation agrees with `QuadPoly.evalQuad` on any `QuadRat` input `q.toCoherent`. -/
def QuadPoly.evalCoherent_evalQuad (spec : QuadSpec) (F : QuadPoly) (q : QuadRat) :
    NamedEquivalent (F.evalCoherent spec.sqrtD (q.toCoherent spec.sqrtD)).name
      ((F.evalQuad spec.d q).toCoherent spec.sqrtD).name := by
  have hFold : ∀ (cs : List QuadRat) (acc : CoherentNamed) (accQ : QuadRat),
      NamedEquivalent acc.name (accQ.toCoherent spec.sqrtD).name →
      NamedEquivalent
        (cs.foldl (fun a c => (a.mul (q.toCoherent spec.sqrtD)).add (c.toCoherent spec.sqrtD)) acc).name
        ((cs.foldl (fun a c => QuadRat.add (QuadRat.mul spec.d a q) c) accQ).toCoherent spec.sqrtD).name := by
    intro cs
    induction cs with
    | nil => intro _ _ h; exact h
    | cons c rest ih =>
      intro acc accQ hAcc
      have hMul : NamedEquivalent (acc.mul (q.toCoherent spec.sqrtD)).name
          ((accQ.mul spec.d q).toCoherent spec.sqrtD).name :=
        (coherentMul_respects _ _ _ _ hAcc (NamedEquivalent.refl _)).trans
          (QuadRat.toCoherent_mul spec accQ q).symm
      have hStep : NamedEquivalent ((acc.mul (q.toCoherent spec.sqrtD)).add (c.toCoherent spec.sqrtD)).name
          ((QuadRat.add (QuadRat.mul spec.d accQ q) c).toCoherent spec.sqrtD).name :=
        (coherentAdd_respects _ _ _ _ hMul (NamedEquivalent.refl _)).trans
          (QuadRat.toCoherent_add spec (accQ.mul spec.d q) c).symm
      exact ih _ _ hStep
  exact hFold F.coeffs (Coherence.exact 0) QuadRat.zero (QuadRat.toCoherent_ofRat spec 0).symm

/-- Helper: fold congruence on `evalCoherent` accumulator. -/
private def evalCoherent_fold_congr (sqrtD x : CoherentNamed) :
    (cs : List QuadRat) → {a1 a2 : CoherentNamed} → NamedEquivalent a1.name a2.name →
    NamedEquivalent
      (cs.foldl (fun a c => (a.mul x).add (c.toCoherent sqrtD)) a1).name
      (cs.foldl (fun a c => (a.mul x).add (c.toCoherent sqrtD)) a2).name
  | [], _, _, h => h
  | _ :: rest, _, _, h =>
    evalCoherent_fold_congr sqrtD x rest
      (coherentAdd_respects _ _ _ _ (coherentMul_respects _ _ _ _ h (NamedEquivalent.refl _))
        (NamedEquivalent.refl _))

/-- Helper: `0 * x + 0 ≃ 0`. -/
private def zero_horner_step (spec : QuadSpec) (x : CoherentNamed) :
    NamedEquivalent (((Coherence.exact 0).mul x).add (QuadRat.zero.toCoherent spec.sqrtD)).name
      (Coherence.exact 0).name := by
  let sx := GeometricApproximation.ofNamed x.name
  have hMul0 : NamedEquivalent ((Coherence.exact 0).mul x).name (Coherence.exact 0).name := by
    have hAg := CoherentEvaluation.mul_agrees _ _ (GeometricApproximation.exact 0) sx
      (CoherentEvaluation.exact_agrees 0) (CoherentEvaluation.named_agrees x)
    have hS : ∀ k, ((GeometricApproximation.exact 0).mul sx).sample k =
        (GeometricApproximation.exact 0).sample k := fun k => by
      rw [GeometricApproximation.mul_sample, GeometricApproximation.exact_sample, zero_mul]
    exact hAg.trans ((Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ hS).toNamed.trans
      (CoherentEvaluation.exact_agrees 0).symm)
  have hZ := QuadRat.toCoherent_ofRat spec 0
  have h1 := coherentAdd_respects _ _ _ _ hMul0 hZ
  have h2 := exactReal_add 0 0
  have e0 : (0 : Rational) + 0 = 0 := by decide
  rw [e0] at h2
  exact h1.trans h2

/-- Coherent evaluation of `QuadPoly.constant c`. -/
def QuadPoly.evalCoherent_constant (spec : QuadSpec) (c : QuadRat) (x : CoherentNamed) :
    NamedEquivalent ((QuadPoly.constant c).evalCoherent spec.sqrtD x).name
      (c.toCoherent spec.sqrtD).name := by
  let sx := GeometricApproximation.ofNamed x.name
  let sc := GeometricApproximation.ofNamed (c.toCoherent spec.sqrtD).name
  have hAg := CoherentEvaluation.add_agrees ((Coherence.exact 0).mul x) (c.toCoherent spec.sqrtD)
    ((GeometricApproximation.exact 0).mul sx) sc
    (CoherentEvaluation.mul_agrees _ _ (GeometricApproximation.exact 0) sx
      (CoherentEvaluation.exact_agrees 0) (CoherentEvaluation.named_agrees x))
    (CoherentEvaluation.named_agrees _)
  have hS : ∀ k, (((GeometricApproximation.exact 0).mul sx).add sc).sample k = sc.sample k := fun k => by
    rw [GeometricApproximation.add_sample, GeometricApproximation.mul_sample,
        GeometricApproximation.exact_sample, zero_mul, zero_add]
  exact hAg.trans ((Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ hS).toNamed.trans
    (CoherentEvaluation.named_agrees _).symm)

/-- Coherent evaluation of `QuadPoly.varX`. -/
def QuadPoly.evalCoherent_varX (spec : QuadSpec) (x : CoherentNamed) :
    NamedEquivalent (QuadPoly.varX.evalCoherent spec.sqrtD x).name x.name := by
  have h1 := QuadPoly.evalCoherent_constant spec QuadRat.one x
  have hOne := QuadRat.toCoherent_ofRat spec 1
  have hZ := QuadRat.toCoherent_ofRat spec 0
  have hStep : NamedEquivalent
      ((((((Coherence.exact 0).mul x).add (QuadRat.one.toCoherent spec.sqrtD)).mul x).add
        (QuadRat.zero.toCoherent spec.sqrtD))).name
      (((Coherence.exact 1).mul x).add (Coherence.exact 0)).name :=
    coherentAdd_respects _ _ _ _
      (coherentMul_respects _ _ _ _ (h1.trans hOne) (NamedEquivalent.refl _)) hZ
  let sx := GeometricApproximation.ofNamed x.name
  have hAg := CoherentEvaluation.add_agrees ((Coherence.exact 1).mul x) (Coherence.exact 0)
    ((GeometricApproximation.exact 1).mul sx) (GeometricApproximation.exact 0)
    (CoherentEvaluation.mul_agrees _ _ (GeometricApproximation.exact 1) sx
      (CoherentEvaluation.exact_agrees 1) (CoherentEvaluation.named_agrees x))
    (CoherentEvaluation.exact_agrees 0)
  have hS : ∀ k, (((GeometricApproximation.exact 1).mul sx).add (GeometricApproximation.exact 0)).sample k =
      sx.sample k := fun k => by
    rw [GeometricApproximation.add_sample, GeometricApproximation.mul_sample,
        GeometricApproximation.exact_sample, GeometricApproximation.exact_sample, one_mul, add_zero]
  exact hStep.trans (hAg.trans ((Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ hS).toNamed.trans
    (CoherentEvaluation.named_agrees x).symm))

/-- Coherent evaluation of `QuadPoly.add`. -/
def QuadPoly.evalCoherent_add (spec : QuadSpec) (F G : QuadPoly) (x : CoherentNamed) :
    NamedEquivalent ((F.add G).evalCoherent spec.sqrtD x).name
      ((F.evalCoherent spec.sqrtD x).add (G.evalCoherent spec.sqrtD x)).name := by
  have hPad : ∀ k (cs : List QuadRat),
      NamedEquivalent
        ((QuadPoly.padLeft k cs).foldl (fun a c => (a.mul x).add (c.toCoherent spec.sqrtD)) (Coherence.exact 0)).name
        (cs.foldl (fun a c => (a.mul x).add (c.toCoherent spec.sqrtD)) (Coherence.exact 0)).name := by
    intro k cs
    induction k with
    | zero => exact NamedEquivalent.refl _
    | succ k ih =>
      exact (evalCoherent_fold_congr spec.sqrtD x (QuadPoly.padLeft k cs) (zero_horner_step spec x)).trans ih
  have hZip : ∀ (xs ys : List QuadRat), xs.length = ys.length →
      ∀ (ax ay : CoherentNamed),
      NamedEquivalent
        ((QuadPoly.addLists xs ys).foldl (fun a c => (a.mul x).add (c.toCoherent spec.sqrtD)) (ax.add ay)).name
        ((xs.foldl (fun a c => (a.mul x).add (c.toCoherent spec.sqrtD)) ax).add
         (ys.foldl (fun a c => (a.mul x).add (c.toCoherent spec.sqrtD)) ay)).name := by
    intro xs
    induction xs with
    | nil =>
      intro ys hLen ax ay
      cases ys with
      | nil => exact NamedEquivalent.refl _
      | cons _ _ => cases hLen
    | cons cx rx ih =>
      intro ys hLen ax ay
      cases ys with
      | nil => cases hLen
      | cons cy ry =>
        have hTailLen : rx.length = ry.length := Nat.succ.inj hLen
        have hStep : NamedEquivalent
            (((ax.add ay).mul x).add ((cx.add cy).toCoherent spec.sqrtD)).name
            (((ax.mul x).add (cx.toCoherent spec.sqrtD)).add ((ay.mul x).add (cy.toCoherent spec.sqrtD))).name := by
          have hC := QuadRat.toCoherent_add spec cx cy
          have h1 := coherentAdd_respects ((ax.add ay).mul x) ((ax.add ay).mul x) _ _ (NamedEquivalent.refl _) hC
          let sax := GeometricApproximation.ofNamed ax.name
          let say := GeometricApproximation.ofNamed ay.name
          let sx := GeometricApproximation.ofNamed x.name
          let scx := GeometricApproximation.ofNamed (cx.toCoherent spec.sqrtD).name
          let scy := GeometricApproximation.ofNamed (cy.toCoherent spec.sqrtD).name
          have hL := CoherentEvaluation.add_agrees _ _ ((sax.add say).mul sx) (scx.add scy)
            (CoherentEvaluation.mul_agrees _ _ (sax.add say) sx
              (CoherentEvaluation.add_agrees _ _ sax say
                (CoherentEvaluation.named_agrees _) (CoherentEvaluation.named_agrees _))
              (CoherentEvaluation.named_agrees _))
            (CoherentEvaluation.add_agrees _ _ scx scy
              (CoherentEvaluation.named_agrees _) (CoherentEvaluation.named_agrees _))
          have hR := CoherentEvaluation.add_agrees _ _ ((sax.mul sx).add scx) ((say.mul sx).add scy)
            (CoherentEvaluation.add_agrees _ _ (sax.mul sx) scx
              (CoherentEvaluation.mul_agrees _ _ sax sx
                (CoherentEvaluation.named_agrees _) (CoherentEvaluation.named_agrees _))
              (CoherentEvaluation.named_agrees _))
            (CoherentEvaluation.add_agrees _ _ (say.mul sx) scy
              (CoherentEvaluation.mul_agrees _ _ say sx
                (CoherentEvaluation.named_agrees _) (CoherentEvaluation.named_agrees _))
              (CoherentEvaluation.named_agrees _))
          have hS : ∀ k, (((sax.add say).mul sx).add (scx.add scy)).sample k =
              (((sax.mul sx).add scx).add ((say.mul sx).add scy)).sample k := fun k => by
            simp only [GeometricApproximation.add_sample, GeometricApproximation.mul_sample]
            ring1
          exact h1.trans (hL.trans
            ((Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ hS).toNamed.trans hR.symm))
        exact (evalCoherent_fold_congr spec.sqrtD x (QuadPoly.addLists rx ry) hStep).trans
          (ih ry hTailLen _ _)
  have hPadLen : ∀ k (cs : List QuadRat), (QuadPoly.padLeft k cs).length = k + cs.length := by
    intro k cs
    induction k with
    | zero => change cs.length = 0 + cs.length; omega0
    | succ k ih =>
      change (QuadPoly.padLeft k cs).length + 1 = k + 1 + cs.length
      omega0
  have h0Add : NamedEquivalent (Coherence.exact 0).name ((Coherence.exact 0).add (Coherence.exact 0)).name := by
    have h := (exactReal_add 0 0).symm
    have e : (0 : Rational) + 0 = 0 := by decide
    rwa [e] at h
  unfold QuadPoly.add QuadPoly.evalCoherent
  dsimp only
  split
  · rename_i hLe
    have hLen : (QuadPoly.padLeft (G.coeffs.length - F.coeffs.length) F.coeffs).length = G.coeffs.length := by
      rw [hPadLen]; omega0
    have h1 := evalCoherent_fold_congr spec.sqrtD x
      (QuadPoly.addLists (QuadPoly.padLeft (G.coeffs.length - F.coeffs.length) F.coeffs) G.coeffs) h0Add
    have h2 := hZip _ G.coeffs hLen (Coherence.exact 0) (Coherence.exact 0)
    exact (h1.trans h2).trans (coherentAdd_respects _ _ _ _ (hPad _ F.coeffs) (NamedEquivalent.refl _))
  · rename_i hNotLe
    have hLen : F.coeffs.length = (QuadPoly.padLeft (F.coeffs.length - G.coeffs.length) G.coeffs).length := by
      rw [hPadLen]; omega0
    have h1 := evalCoherent_fold_congr spec.sqrtD x
      (QuadPoly.addLists F.coeffs (QuadPoly.padLeft (F.coeffs.length - G.coeffs.length) G.coeffs)) h0Add
    have h2 := hZip F.coeffs _ hLen (Coherence.exact 0) (Coherence.exact 0)
    exact (h1.trans h2).trans (coherentAdd_respects _ _ _ _ (NamedEquivalent.refl _) (hPad _ G.coeffs))

/-- Coherent evaluation of `QuadPoly.neg`. -/
def QuadPoly.evalCoherent_neg (spec : QuadSpec) (F : QuadPoly) (x : CoherentNamed) :
    NamedEquivalent (F.neg.evalCoherent spec.sqrtD x).name (F.evalCoherent spec.sqrtD x).neg.name := by
  have hFold : ∀ (cs : List QuadRat) (acc : CoherentNamed),
      NamedEquivalent
        ((cs.map QuadRat.neg).foldl (fun a c => (a.mul x).add (c.toCoherent spec.sqrtD)) acc.neg).name
        ((cs.foldl (fun a c => (a.mul x).add (c.toCoherent spec.sqrtD)) acc).neg).name := by
    intro cs
    induction cs with
    | nil => intro _; exact NamedEquivalent.refl _
    | cons c rest ih =>
      intro acc
      have hStep : NamedEquivalent ((acc.neg.mul x).add (c.neg.toCoherent spec.sqrtD)).name
          (((acc.mul x).add (c.toCoherent spec.sqrtD)).neg).name := by
        have h1 := coherentAdd_respects (acc.neg.mul x) (acc.neg.mul x) _ _
          (NamedEquivalent.refl _) (toCoherent_neg spec c)
        let sa := GeometricApproximation.ofNamed acc.name
        let sx := GeometricApproximation.ofNamed x.name
        let sc := GeometricApproximation.ofNamed (c.toCoherent spec.sqrtD).name
        have hL := CoherentEvaluation.add_agrees _ _ (sa.neg.mul sx) sc.neg
          (CoherentEvaluation.mul_agrees _ _ sa.neg sx
            (CoherentEvaluation.neg_agrees _ _ (CoherentEvaluation.named_agrees _))
            (CoherentEvaluation.named_agrees _))
          (CoherentEvaluation.neg_agrees _ _ (CoherentEvaluation.named_agrees _))
        have hR := CoherentEvaluation.neg_agrees _ _
          (CoherentEvaluation.add_agrees _ _ (sa.mul sx) sc
            (CoherentEvaluation.mul_agrees _ _ sa sx
              (CoherentEvaluation.named_agrees _) (CoherentEvaluation.named_agrees _))
            (CoherentEvaluation.named_agrees _))
        have hS : ∀ k, ((sa.neg.mul sx).add sc.neg).sample k = (((sa.mul sx).add sc).neg).sample k := fun k => by
          rw [GeometricApproximation.add_sample, GeometricApproximation.mul_sample,
              GeometricApproximation.neg_sample, GeometricApproximation.neg_sample,
              GeometricApproximation.neg_sample, GeometricApproximation.add_sample,
              GeometricApproximation.mul_sample]; ring1
        exact h1.trans (hL.trans
          ((Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ hS).toNamed.trans hR.symm))
      exact (evalCoherent_fold_congr spec.sqrtD x (rest.map QuadRat.neg) hStep).trans (ih _)
  have hNeg0 : NamedEquivalent (Coherence.exact 0).name (Coherence.exact 0).neg.name := by
    have hR := CoherentEvaluation.neg_agrees (Coherence.exact 0) (GeometricApproximation.exact 0)
      (CoherentEvaluation.exact_agrees 0)
    have hS : ∀ k, (GeometricApproximation.exact 0).sample k =
        (GeometricApproximation.exact 0).neg.sample k := fun k => by
      rw [GeometricApproximation.neg_sample, GeometricApproximation.exact_sample, neg_zero]
    exact (CoherentEvaluation.exact_agrees 0).trans
      ((Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ hS).toNamed.trans hR.symm)
  exact (evalCoherent_fold_congr spec.sqrtD x (F.coeffs.map QuadRat.neg) hNeg0).trans
    (hFold F.coeffs (Coherence.exact 0))

/-- Coherent evaluation of `QuadPoly.sub`. -/
def QuadPoly.evalCoherent_sub (spec : QuadSpec) (F G : QuadPoly) (x : CoherentNamed) :
    NamedEquivalent ((F.sub G).evalCoherent spec.sqrtD x).name
      ((F.evalCoherent spec.sqrtD x).sub (G.evalCoherent spec.sqrtD x)).name :=
  (QuadPoly.evalCoherent_add spec F G.neg x).trans
    (coherentAdd_respects (F.evalCoherent spec.sqrtD x) (F.evalCoherent spec.sqrtD x)
      (G.neg.evalCoherent spec.sqrtD x) (G.evalCoherent spec.sqrtD x).neg
      (NamedEquivalent.refl _) (QuadPoly.evalCoherent_neg spec G x))

/-- Coherent evaluation of `QuadPoly.scale`. -/
def QuadPoly.evalCoherent_scale (spec : QuadSpec) (c : QuadRat) (F : QuadPoly) (x : CoherentNamed) :
    NamedEquivalent ((F.scale spec.d c).evalCoherent spec.sqrtD x).name
      ((c.toCoherent spec.sqrtD).mul (F.evalCoherent spec.sqrtD x)).name := by
  let cc := c.toCoherent spec.sqrtD
  have hFold : ∀ (cs : List QuadRat) (acc : CoherentNamed),
      NamedEquivalent
        ((cs.map (QuadRat.mul spec.d c)).foldl (fun a k => (a.mul x).add (k.toCoherent spec.sqrtD)) (cc.mul acc)).name
        (cc.mul (cs.foldl (fun a k => (a.mul x).add (k.toCoherent spec.sqrtD)) acc)).name := by
    intro cs
    induction cs with
    | nil => intro _; exact NamedEquivalent.refl _
    | cons k rest ih =>
      intro acc
      have hStep : NamedEquivalent (((cc.mul acc).mul x).add ((c.mul spec.d k).toCoherent spec.sqrtD)).name
          (cc.mul ((acc.mul x).add (k.toCoherent spec.sqrtD))).name := by
        have h1 := coherentAdd_respects ((cc.mul acc).mul x) ((cc.mul acc).mul x) _ _
          (NamedEquivalent.refl _) (QuadRat.toCoherent_mul spec c k)
        let sc := GeometricApproximation.ofNamed cc.name
        let sa := GeometricApproximation.ofNamed acc.name
        let sx := GeometricApproximation.ofNamed x.name
        let sk := GeometricApproximation.ofNamed (k.toCoherent spec.sqrtD).name
        have hL := CoherentEvaluation.add_agrees _ _ ((sc.mul sa).mul sx) (sc.mul sk)
          (CoherentEvaluation.mul_agrees _ _ (sc.mul sa) sx
            (CoherentEvaluation.mul_agrees _ _ sc sa
              (CoherentEvaluation.named_agrees _) (CoherentEvaluation.named_agrees _))
            (CoherentEvaluation.named_agrees _))
          (CoherentEvaluation.mul_agrees _ _ sc sk
            (CoherentEvaluation.named_agrees _) (CoherentEvaluation.named_agrees _))
        have hR := CoherentEvaluation.mul_agrees _ _ sc ((sa.mul sx).add sk)
          (CoherentEvaluation.named_agrees _)
          (CoherentEvaluation.add_agrees _ _ (sa.mul sx) sk
            (CoherentEvaluation.mul_agrees _ _ sa sx
              (CoherentEvaluation.named_agrees _) (CoherentEvaluation.named_agrees _))
            (CoherentEvaluation.named_agrees _))
        have hS : ∀ j, (((sc.mul sa).mul sx).add (sc.mul sk)).sample j =
            (sc.mul ((sa.mul sx).add sk)).sample j := fun j => by
          rw [GeometricApproximation.add_sample, GeometricApproximation.mul_sample,
              GeometricApproximation.mul_sample, GeometricApproximation.mul_sample,
              GeometricApproximation.mul_sample, GeometricApproximation.add_sample,
              GeometricApproximation.mul_sample]; ring1
        exact h1.trans (hL.trans
          ((Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ hS).toNamed.trans hR.symm))
      exact (evalCoherent_fold_congr spec.sqrtD x (rest.map (QuadRat.mul spec.d c)) hStep).trans (ih _)
  have hMul0 : NamedEquivalent (Coherence.exact 0).name (cc.mul (Coherence.exact 0)).name := by
    let sc := GeometricApproximation.ofNamed cc.name
    have hR := CoherentEvaluation.mul_agrees cc (Coherence.exact 0) sc (GeometricApproximation.exact 0)
      (CoherentEvaluation.named_agrees _) (CoherentEvaluation.exact_agrees 0)
    have hS : ∀ k, (GeometricApproximation.exact 0).sample k =
        (sc.mul (GeometricApproximation.exact 0)).sample k := fun k => by
      rw [GeometricApproximation.mul_sample, GeometricApproximation.exact_sample, mul_zero]
    exact (CoherentEvaluation.exact_agrees 0).trans
      ((Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ hS).toNamed.trans hR.symm)
  exact (evalCoherent_fold_congr spec.sqrtD x (F.coeffs.map (QuadRat.mul spec.d c)) hMul0).trans
    (hFold F.coeffs (Coherence.exact 0))

/-- Coherent evaluation of `QuadPoly.mulX`. -/
def QuadPoly.evalCoherent_mulX (spec : QuadSpec) (F : QuadPoly) (x : CoherentNamed) :
    NamedEquivalent (F.mulX.evalCoherent spec.sqrtD x).name
      ((F.evalCoherent spec.sqrtD x).mul x).name := by
  have hFoldApp : ∀ (xs ys : List QuadRat) (acc : CoherentNamed),
      (xs ++ ys).foldl (fun a c => (a.mul x).add (c.toCoherent spec.sqrtD)) acc =
      ys.foldl (fun a c => (a.mul x).add (c.toCoherent spec.sqrtD))
        (xs.foldl (fun a c => (a.mul x).add (c.toCoherent spec.sqrtD)) acc) := by
    intro xs
    induction xs with
    | nil => intro _ _; rfl
    | cons _ _ ih => intro ys acc; exact ih ys _
  unfold QuadPoly.mulX QuadPoly.evalCoherent
  rw [hFoldApp]
  change NamedEquivalent (((F.evalCoherent spec.sqrtD x).mul x).add (QuadRat.zero.toCoherent spec.sqrtD)).name
    ((F.evalCoherent spec.sqrtD x).mul x).name
  have h1 := coherentAdd_respects ((F.evalCoherent spec.sqrtD x).mul x) ((F.evalCoherent spec.sqrtD x).mul x) _ _
    (NamedEquivalent.refl _) (QuadRat.toCoherent_ofRat spec 0)
  let sy := GeometricApproximation.ofNamed ((F.evalCoherent spec.sqrtD x).mul x).name
  have hAg := CoherentEvaluation.add_agrees _ _ sy (GeometricApproximation.exact 0)
    (CoherentEvaluation.named_agrees _) (CoherentEvaluation.exact_agrees 0)
  have hS : ∀ k, (sy.add (GeometricApproximation.exact 0)).sample k = sy.sample k := fun k => by
    rw [GeometricApproximation.add_sample, GeometricApproximation.exact_sample, add_zero]
  exact h1.trans (hAg.trans ((Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ hS).toNamed.trans
    (CoherentEvaluation.named_agrees _).symm))

/-- Coherent evaluation of `QuadPoly.mul`. -/
def QuadPoly.evalCoherent_mul (spec : QuadSpec) (F G : QuadPoly) (x : CoherentNamed) :
    NamedEquivalent ((F.mul spec.d G).evalCoherent spec.sqrtD x).name
      ((F.evalCoherent spec.sqrtD x).mul (G.evalCoherent spec.sqrtD x)).name := by
  have hFold : ∀ (cs : List QuadRat) (accP : QuadPoly) (accV : CoherentNamed),
      NamedEquivalent (accP.evalCoherent spec.sqrtD x).name (accV.mul (G.evalCoherent spec.sqrtD x)).name →
      NamedEquivalent
        ((cs.foldl (fun acc c => QuadPoly.add acc.mulX (G.scale spec.d c)) accP).evalCoherent spec.sqrtD x).name
        ((cs.foldl (fun a c => (a.mul x).add (c.toCoherent spec.sqrtD)) accV).mul
          (G.evalCoherent spec.sqrtD x)).name := by
    intro cs
    induction cs with
    | nil => intro _ _ h; exact h
    | cons c rest ih =>
      intro accP accV hAcc
      apply ih
      have hAdd := QuadPoly.evalCoherent_add spec accP.mulX (G.scale spec.d c) x
      have hMX : NamedEquivalent (accP.mulX.evalCoherent spec.sqrtD x).name
          ((accV.mul (G.evalCoherent spec.sqrtD x)).mul x).name :=
        (QuadPoly.evalCoherent_mulX spec accP x).trans
          (coherentMul_respects _ _ x x hAcc (NamedEquivalent.refl _))
      have hSc := QuadPoly.evalCoherent_scale spec c G x
      have hComb := hAdd.trans (coherentAdd_respects _ _ _ _ hMX hSc)
      let sa := GeometricApproximation.ofNamed accV.name
      let sg := GeometricApproximation.ofNamed (G.evalCoherent spec.sqrtD x).name
      let sx := GeometricApproximation.ofNamed x.name
      let sc := GeometricApproximation.ofNamed (c.toCoherent spec.sqrtD).name
      have hL := CoherentEvaluation.add_agrees _ _ ((sa.mul sg).mul sx) (sc.mul sg)
        (CoherentEvaluation.mul_agrees _ _ (sa.mul sg) sx
          (CoherentEvaluation.mul_agrees _ _ sa sg
            (CoherentEvaluation.named_agrees _) (CoherentEvaluation.named_agrees _))
          (CoherentEvaluation.named_agrees _))
        (CoherentEvaluation.mul_agrees _ _ sc sg
          (CoherentEvaluation.named_agrees _) (CoherentEvaluation.named_agrees _))
      have hR := CoherentEvaluation.mul_agrees _ _ ((sa.mul sx).add sc) sg
        (CoherentEvaluation.add_agrees _ _ (sa.mul sx) sc
          (CoherentEvaluation.mul_agrees _ _ sa sx
            (CoherentEvaluation.named_agrees _) (CoherentEvaluation.named_agrees _))
          (CoherentEvaluation.named_agrees _))
        (CoherentEvaluation.named_agrees _)
      have hS : ∀ k, (((sa.mul sg).mul sx).add (sc.mul sg)).sample k =
          (((sa.mul sx).add sc).mul sg).sample k := fun k => by
        rw [GeometricApproximation.add_sample, GeometricApproximation.mul_sample,
            GeometricApproximation.mul_sample, GeometricApproximation.mul_sample,
            GeometricApproximation.mul_sample, GeometricApproximation.add_sample,
            GeometricApproximation.mul_sample]; ring1
      exact hComb.trans (hL.trans
        ((Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ hS).toNamed.trans hR.symm))
  have hZero : NamedEquivalent (QuadPoly.zero.evalCoherent spec.sqrtD x).name
      ((Coherence.exact 0).mul (G.evalCoherent spec.sqrtD x)).name := by
    let sg := GeometricApproximation.ofNamed (G.evalCoherent spec.sqrtD x).name
    have hR := CoherentEvaluation.mul_agrees (Coherence.exact 0) (G.evalCoherent spec.sqrtD x)
      (GeometricApproximation.exact 0) sg (CoherentEvaluation.exact_agrees 0) (CoherentEvaluation.named_agrees _)
    have hS : ∀ k, (GeometricApproximation.exact 0).sample k =
        ((GeometricApproximation.exact 0).mul sg).sample k := fun k => by
      rw [GeometricApproximation.mul_sample, GeometricApproximation.exact_sample, zero_mul]
    exact (CoherentEvaluation.exact_agrees 0).trans
      ((Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ hS).toNamed.trans hR.symm)
  exact hFold F.coeffs QuadPoly.zero (Coherence.exact 0) hZero

/-- Coherent evaluation of `QuadPoly.compose`: `(F.compose spec.d G)(x) ≃ F(G(x))`. -/
def QuadPoly.evalCoherent_compose (spec : QuadSpec) (F G : QuadPoly) (x : CoherentNamed) :
    NamedEquivalent ((F.compose spec.d G).evalCoherent spec.sqrtD x).name
      (F.evalCoherent spec.sqrtD (G.evalCoherent spec.sqrtD x)).name := by
  have hFold : ∀ (cs : List QuadRat) (accP : QuadPoly) (accV : CoherentNamed),
      NamedEquivalent (accP.evalCoherent spec.sqrtD x).name accV.name →
      NamedEquivalent
        ((cs.foldl (fun acc c => QuadPoly.add (acc.mul spec.d G) (QuadPoly.constant c)) accP).evalCoherent
          spec.sqrtD x).name
        (cs.foldl (fun a c => (a.mul (G.evalCoherent spec.sqrtD x)).add (c.toCoherent spec.sqrtD)) accV).name := by
    intro cs
    induction cs with
    | nil => intro _ _ h; exact h
    | cons c rest ih =>
      intro accP accV hAcc
      apply ih
      have h1 := QuadPoly.evalCoherent_add spec (accP.mul spec.d G) (QuadPoly.constant c) x
      have h2 := (QuadPoly.evalCoherent_mul spec accP G x).trans
        (coherentMul_respects _ _ _ _ hAcc (NamedEquivalent.refl _))
      have h3 := QuadPoly.evalCoherent_constant spec c x
      exact h1.trans (coherentAdd_respects _ _ _ _ h2 h3)
  exact hFold F.coeffs QuadPoly.zero (Coherence.exact 0) (NamedEquivalent.refl _)

/-- Coherent evaluation of `QuadPoly.iterate`: `(F.iterate spec.d (n+1))(x) ≃ F((F.iterate spec.d n)(x))`. -/
def QuadPoly.evalCoherent_iterate_succ (spec : QuadSpec) (F : QuadPoly) (n : Nat) (x : CoherentNamed) :
    NamedEquivalent ((F.iterate spec.d (n + 1)).evalCoherent spec.sqrtD x).name
      (F.evalCoherent spec.sqrtD ((F.iterate spec.d n).evalCoherent spec.sqrtD x)).name :=
  QuadPoly.evalCoherent_compose spec F (F.iterate spec.d n) x

/-- Helper: coherent polynomial evaluation of `p * q` and `p + q` for `CoefficientPolynomial`. -/
private def gaussPolyEval_add (P Q : CoefficientPolynomial) (x : CoherentNamed) :
    NamedEquivalent (Horner.polynomialEval (P + Q) x).name
      ((Horner.polynomialEval P x).add (Horner.polynomialEval Q x)).name := by
  let sx := GeometricApproximation.ofNamed x.name
  have eqX := CoherentEvaluation.named_agrees x
  have hL := CoherentEvaluation.evaluate_agrees (P + Q) x sx eqX
  have hR := CoherentEvaluation.add_agrees _ _ (Evaluation.evaluate P sx) (Evaluation.evaluate Q sx)
    (CoherentEvaluation.evaluate_agrees P x sx eqX) (CoherentEvaluation.evaluate_agrees Q x sx eqX)
  have hS : ∀ k, (Evaluation.evaluate (P + Q) sx).sample k =
      ((Evaluation.evaluate P sx).add (Evaluation.evaluate Q sx)).sample k := fun k => by
    rw [GeometricApproximation.add_sample]
    exact DensePolynomial.eval_add P Q (sx.sample k)
  exact hL.trans ((Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ hS).toNamed.trans hR.symm)

private def gaussPolyEval_sub (P Q : CoefficientPolynomial) (x : CoherentNamed) :
    NamedEquivalent (Horner.polynomialEval (P - Q) x).name
      ((Horner.polynomialEval P x).sub (Horner.polynomialEval Q x)).name := by
  let sx := GeometricApproximation.ofNamed x.name
  have eqX := CoherentEvaluation.named_agrees x
  have hL := CoherentEvaluation.evaluate_agrees (P - Q) x sx eqX
  have hR := CoherentEvaluation.add_agrees _ _ (Evaluation.evaluate P sx) (Evaluation.evaluate Q sx).neg
    (CoherentEvaluation.evaluate_agrees P x sx eqX)
    (CoherentEvaluation.neg_agrees _ _ (CoherentEvaluation.evaluate_agrees Q x sx eqX))
  have hS : ∀ k, (Evaluation.evaluate (P - Q) sx).sample k =
      ((Evaluation.evaluate P sx).add (Evaluation.evaluate Q sx).neg).sample k := fun k => by
    rw [GeometricApproximation.add_sample, GeometricApproximation.neg_sample]
    change (P - Q).eval (sx.sample k) = P.eval (sx.sample k) + -(Q.eval (sx.sample k))
    rw [DensePolynomial.eval_sub]; ring1
  exact hL.trans ((Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ hS).toNamed.trans hR.symm)

private def gaussPolyEval_mul (P Q : CoefficientPolynomial) (x : CoherentNamed) :
    NamedEquivalent (Horner.polynomialEval (P * Q) x).name
      ((Horner.polynomialEval P x).mul (Horner.polynomialEval Q x)).name := by
  let sx := GeometricApproximation.ofNamed x.name
  have eqX := CoherentEvaluation.named_agrees x
  have hL := CoherentEvaluation.evaluate_agrees (P * Q) x sx eqX
  have hR := CoherentEvaluation.mul_agrees _ _ (Evaluation.evaluate P sx) (Evaluation.evaluate Q sx)
    (CoherentEvaluation.evaluate_agrees P x sx eqX) (CoherentEvaluation.evaluate_agrees Q x sx eqX)
  have hS : ∀ k, (Evaluation.evaluate (P * Q) sx).sample k =
      ((Evaluation.evaluate P sx).mul (Evaluation.evaluate Q sx)).sample k := fun k => by
    rw [GeometricApproximation.mul_sample]
    exact DensePolynomial.eval_mul P Q (sx.sample k)
  exact hL.trans ((Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ hS).toNamed.trans hR.symm)

private def gaussPolyEval_constant (c : Canonical) (x : CoherentNamed) :
    NamedEquivalent (Horner.polynomialEval (DensePolynomial.constant c) x).name
      (Coherence.exact c).name := by
  let sx := GeometricApproximation.ofNamed x.name
  have hL := CoherentEvaluation.evaluate_agrees (DensePolynomial.constant c) x sx
    (CoherentEvaluation.named_agrees x)
  have hS : ∀ k, (Evaluation.evaluate (DensePolynomial.constant c) sx).sample k =
      (GeometricApproximation.exact c).sample k := fun k => by
    rw [GeometricApproximation.exact_sample]
    change 0 * sx.sample k + c = c; ring1
  exact hL.trans ((Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ hS).toNamed.trans
    (CoherentEvaluation.exact_agrees c).symm)

private def gaussPolyEval_zero (x : CoherentNamed) :
    NamedEquivalent (Horner.polynomialEval (0 : CoefficientPolynomial) x).name
      (Coherence.exact 0).name :=
  NamedEquivalent.refl _

/-- Rational Galois norm soundness:
`polyEval (F.normPoly spec.d) x ≃ (F.evalCoherent spec.sqrtD x) · (F.conjPoly.evalCoherent spec.sqrtD x)`. -/
def QuadPoly.eval_normPoly (spec : QuadSpec) (F : QuadPoly) {x : CoherentNamed}
    (xReal : NamedEquivalent x.name x.conj.name) :
    NamedEquivalent (polyEval (F.normPoly spec.d) x).name
      ((F.evalCoherent spec.sqrtD x).mul (F.conjPoly.evalCoherent spec.sqrtD x)).name := by
  have hF := QuadPoly.evalCoherent_eq_parts spec F x
  have hFc := QuadPoly.evalCoherent_eq_parts spec F.conjPoly x
  have hConjRe : F.conjPoly.realPart = F.realPart := by
    unfold QuadPoly.conjPoly QuadPoly.realPart
    congr 1
    induction F.coeffs with
    | nil => rfl
    | cons _ _ ih => exact congrArg (List.cons _) ih
  have hConjIm : ∀ z : Canonical, (gaussianPolynomial F.conjPoly.sqrtPart).eval z =
      -((gaussianPolynomial F.sqrtPart).eval z) := by
    intro z
    have hGen : ∀ (ls : List QuadRat) (a : Canonical),
        ls.foldl (fun u c => u * z + realPoint (-c.b)) (-a) =
        -(ls.foldl (fun u c => u * z + realPoint c.b) a) := by
      intro ls
      induction ls with
      | nil => intro a; rfl
      | cons c rest ih =>
        intro a
        change rest.foldl _ (-a * z + realPoint (-c.b)) = -(rest.foldl _ (a * z + realPoint c.b))
        have eStep : -a * z + realPoint (-c.b) = -(a * z + realPoint c.b) := by
          apply Gaussian.Basic.ext
          · change -(a.re) * z.re - -(a.im) * z.im + -c.b = -(a.re * z.re - a.im * z.im + c.b); ring1
          · change -(a.re) * z.im + -(a.im) * z.re + 0 = -(a.re * z.im + a.im * z.re + 0); ring1
        rw [eStep]; exact ih (a * z + realPoint c.b)
    have e0 : -(0 : Canonical) = 0 := by decide
    have hFold := hGen F.coeffs 0
    rw [e0] at hFold
    change DensePolynomial.evalCoeffs z (((F.coeffs.map QuadRat.conj).map (·.b)).map realPoint) =
      -(DensePolynomial.evalCoeffs z ((F.coeffs.map (·.b)).map realPoint))
    have eL : ((F.coeffs.map QuadRat.conj).map (·.b)).map realPoint = F.coeffs.map (fun c => realPoint (-c.b)) := by
      induction F.coeffs with
      | nil => rfl
      | cons _ _ ih => exact congrArg (List.cons _) ih
    have eR : (F.coeffs.map (·.b)).map realPoint = F.coeffs.map (fun c => realPoint c.b) := by
      induction F.coeffs with
      | nil => rfl
      | cons _ _ ih => exact congrArg (List.cons _) ih
    have hFoldMap : ∀ (g : QuadRat → Canonical) (ls : List QuadRat) (acc : Canonical),
        (ls.map g).foldl (fun u c => u * z + c) acc = ls.foldl (fun u c => u * z + g c) acc := by
      intro g ls
      induction ls with
      | nil => intro _; rfl
      | cons _ _ ih => intro acc; exact ih _
    rw [eL, eR]
    unfold DensePolynomial.evalCoeffs
    rw [hFoldMap, hFoldMap]
    exact hFold
  let sx := GeometricApproximation.ofNamed x.name
  let sd := GeometricApproximation.ofNamed spec.sqrtD.name
  have eqX := CoherentEvaluation.named_agrees x
  have eqD := CoherentEvaluation.named_agrees spec.sqrtD
  let eFa := Evaluation.evaluate (gaussianPolynomial F.realPart) sx
  let eFb := Evaluation.evaluate (gaussianPolynomial F.sqrtPart) sx
  have eqFa := CoherentEvaluation.evaluate_agrees (gaussianPolynomial F.realPart) x sx eqX
  have eqFb := CoherentEvaluation.evaluate_agrees (gaussianPolynomial F.sqrtPart) x sx eqX
  have eqFbNeg : NamedEquivalent (polyEval F.conjPoly.sqrtPart x).name eFb.neg.toApproximation.toNamed := by
    have h1 := CoherentEvaluation.evaluate_agrees (gaussianPolynomial F.conjPoly.sqrtPart) x sx eqX
    have hS : ∀ k, (Evaluation.evaluate (gaussianPolynomial F.conjPoly.sqrtPart) sx).sample k =
        eFb.neg.sample k := fun k => by
      rw [GeometricApproximation.neg_sample]
      exact hConjIm (sx.sample k)
    exact h1.trans (Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ hS).toNamed
  have hProdParts : NamedEquivalent
      ((F.evalCoherent spec.sqrtD x).mul (F.conjPoly.evalCoherent spec.sqrtD x)).name
      (((polyEval F.realPart x).mul (polyEval F.realPart x)).sub
        ((spec.sqrtD.mul spec.sqrtD).mul ((polyEval F.sqrtPart x).mul (polyEval F.sqrtPart x)))).name := by
    have hFc' : NamedEquivalent (F.conjPoly.evalCoherent spec.sqrtD x).name
        (eFa.add (sd.mul eFb.neg)).toApproximation.toNamed := by
      rw [hConjRe] at hFc
      exact hFc.trans (CoherentEvaluation.add_agrees _ _ eFa (sd.mul eFb.neg) eqFa
        (CoherentEvaluation.mul_agrees _ _ sd eFb.neg eqD eqFbNeg))
    have hF' : NamedEquivalent (F.evalCoherent spec.sqrtD x).name
        (eFa.add (sd.mul eFb)).toApproximation.toNamed :=
      hF.trans (CoherentEvaluation.add_agrees _ _ eFa (sd.mul eFb) eqFa
        (CoherentEvaluation.mul_agrees _ _ sd eFb eqD eqFb))
    have hL := CoherentEvaluation.mul_agrees _ _ _ _ hF' hFc'
    have hR := CoherentEvaluation.add_agrees _ _ (eFa.mul eFa) ((sd.mul sd).mul (eFb.mul eFb)).neg
      (CoherentEvaluation.mul_agrees _ _ eFa eFa eqFa eqFa)
      (CoherentEvaluation.neg_agrees _ _
        (CoherentEvaluation.mul_agrees _ _ (sd.mul sd) (eFb.mul eFb)
          (CoherentEvaluation.mul_agrees _ _ sd sd eqD eqD)
          (CoherentEvaluation.mul_agrees _ _ eFb eFb eqFb eqFb)))
    have hS : ∀ k, ((eFa.add (sd.mul eFb)).mul (eFa.add (sd.mul eFb.neg))).sample k =
        ((eFa.mul eFa).add ((sd.mul sd).mul (eFb.mul eFb)).neg).sample k := fun k => by
      simp only [GeometricApproximation.mul_sample, GeometricApproximation.add_sample,
          GeometricApproximation.neg_sample]
      ring1
    exact hL.trans ((Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ hS).toNamed.trans hR.symm)
  have hNormEval : NamedEquivalent (polyEval (F.normPoly spec.d) x).name
      (((polyEval F.realPart x).mul (polyEval F.realPart x)).sub
        ((Coherence.exact (realPoint spec.d)).mul ((polyEval F.sqrtPart x).mul (polyEval F.sqrtPart x)))).name :=
    (polyEval_sub (F.realPart * F.realPart) (DensePolynomial.constant spec.d * (F.sqrtPart * F.sqrtPart)) x xReal).trans
      (coherentSub_respects _ _ _ _
        (polyEval_mul F.realPart F.realPart x xReal)
        ((polyEval_mul (DensePolynomial.constant spec.d) (F.sqrtPart * F.sqrtPart) x xReal).trans
          (coherentMul_respects _ _ _ _
            (polyEval_constant spec.d x xReal) (polyEval_mul F.sqrtPart F.sqrtPart x xReal))))
  have hSubSqMul : NamedEquivalent
      ((Coherence.exact (realPoint spec.d)).mul ((polyEval F.sqrtPart x).mul (polyEval F.sqrtPart x))).name
      ((spec.sqrtD.mul spec.sqrtD).mul ((polyEval F.sqrtPart x).mul (polyEval F.sqrtPart x))).name :=
    coherentMul_respects _ _ ((polyEval F.sqrtPart x).mul (polyEval F.sqrtPart x)) _
      spec.sqrtDSq.symm (NamedEquivalent.refl _)
  have hSubSq := coherentSub_respects ((polyEval F.realPart x).mul (polyEval F.realPart x)) _ _ _
    (NamedEquivalent.refl _) hSubSqMul
  exact hNormEval.trans (hSubSq.trans hProdParts.symm)

/-- Gaussian Galois norm soundness:
for `(A, B) = gaussSubstPair spec.d M F`, `M(F(x)) ≃ A(x) + √d · B(x)` and
`gaussNormPoly spec.d M F` evaluates to `M(F(x)) · (A(x) - √d · B(x))`! -/
def QuadPoly.eval_gaussNormPoly (spec : QuadSpec) (M : CoefficientPolynomial) (F : QuadPoly) (x : CoherentNamed) :
    let (A, B) := QuadPoly.gaussSubstPair spec.d M F
    NamedEquivalent (Horner.polynomialEval M (F.evalCoherent spec.sqrtD x)).name
      ((Horner.polynomialEval A x).add (spec.sqrtD.mul (Horner.polynomialEval B x))).name ×
    NamedEquivalent (Horner.polynomialEval (QuadPoly.gaussNormPoly spec.d M F) x).name
      ((Horner.polynomialEval M (F.evalCoherent spec.sqrtD x)).mul
        ((Horner.polynomialEval A x).sub (spec.sqrtD.mul (Horner.polynomialEval B x)))).name := by
  let fa := gaussianPolynomial F.realPart
  let fb := gaussianPolynomial F.sqrtPart
  let dC : CoefficientPolynomial := DensePolynomial.constant (realPoint spec.d)
  have hFParts := QuadPoly.evalCoherent_eq_parts spec F x
  -- Induction on `M.coeffs` proving `horner (F(x)) acc cs ≃ A(x) + √d · B(x)`!
  have hFold : ∀ (cs : List Canonical) (acc : CoherentNamed) (p : CoefficientPolynomial × CoefficientPolynomial),
      NamedEquivalent acc.name
        ((Horner.polynomialEval p.1 x).add (spec.sqrtD.mul (Horner.polynomialEval p.2 x))).name →
      let p' := cs.foldl
        (fun (q : CoefficientPolynomial × CoefficientPolynomial) (c : Canonical) =>
          (q.1 * fa + dC * (q.2 * fb) + DensePolynomial.constant c, q.1 * fb + q.2 * fa)) p
      NamedEquivalent (Horner.horner (F.evalCoherent spec.sqrtD x) acc cs).name
        ((Horner.polynomialEval p'.1 x).add (spec.sqrtD.mul (Horner.polynomialEval p'.2 x))).name := by
    intro cs
    induction cs with
    | nil => intro _ _ h; exact h
    | cons c rest ih =>
      intro acc p hAcc
      apply ih
      -- One step: `(p1 + √d p2) * (fa + √d fb) + c ≃ (p1*fa + d*p2*fb + c) + √d*(p1*fb + p2*fa)`!
      let e1 := Horner.polynomialEval p.1 x
      let e2 := Horner.polynomialEval p.2 x
      let eFa := Horner.polynomialEval fa x
      let eFb := Horner.polynomialEval fb x
      have hMul : NamedEquivalent (acc.mul (F.evalCoherent spec.sqrtD x)).name
          (((e1.add (spec.sqrtD.mul e2)).mul (eFa.add (spec.sqrtD.mul eFb)))).name :=
        coherentMul_respects _ _ _ _ hAcc hFParts
      -- Algebraically rearrange `(e1 + √d e2) * (eFa + √d eFb) = (e1*eFa + (√d*√d)*(e2*eFb)) + √d*(e1*eFb + e2*eFa)`!
      let s1 := GeometricApproximation.ofNamed e1.name
      let s2 := GeometricApproximation.ofNamed e2.name
      let sFa := GeometricApproximation.ofNamed eFa.name
      let sFb := GeometricApproximation.ofNamed eFb.name
      let sd := GeometricApproximation.ofNamed spec.sqrtD.name
      have eq1 := CoherentEvaluation.named_agrees e1
      have eq2 := CoherentEvaluation.named_agrees e2
      have eqFa := CoherentEvaluation.named_agrees eFa
      have eqFb := CoherentEvaluation.named_agrees eFb
      have eqD := CoherentEvaluation.named_agrees spec.sqrtD
      have hRearr : NamedEquivalent ((e1.add (spec.sqrtD.mul e2)).mul (eFa.add (spec.sqrtD.mul eFb))).name
          (((e1.mul eFa).add ((spec.sqrtD.mul spec.sqrtD).mul (e2.mul eFb))).add
            (spec.sqrtD.mul ((e1.mul eFb).add (e2.mul eFa)))).name := by
        have hL := CoherentEvaluation.mul_agrees _ _ (s1.add (sd.mul s2)) (sFa.add (sd.mul sFb))
          (CoherentEvaluation.add_agrees _ _ s1 (sd.mul s2) eq1 (CoherentEvaluation.mul_agrees _ _ sd s2 eqD eq2))
          (CoherentEvaluation.add_agrees _ _ sFa (sd.mul sFb) eqFa (CoherentEvaluation.mul_agrees _ _ sd sFb eqD eqFb))
        have hR := CoherentEvaluation.add_agrees _ _
          ((s1.mul sFa).add ((sd.mul sd).mul (s2.mul sFb)))
          (sd.mul ((s1.mul sFb).add (s2.mul sFa)))
          (CoherentEvaluation.add_agrees _ _ (s1.mul sFa) ((sd.mul sd).mul (s2.mul sFb))
            (CoherentEvaluation.mul_agrees _ _ s1 sFa eq1 eqFa)
            (CoherentEvaluation.mul_agrees _ _ (sd.mul sd) (s2.mul sFb)
              (CoherentEvaluation.mul_agrees _ _ sd sd eqD eqD)
              (CoherentEvaluation.mul_agrees _ _ s2 sFb eq2 eqFb)))
          (CoherentEvaluation.mul_agrees _ _ sd ((s1.mul sFb).add (s2.mul sFa)) eqD
            (CoherentEvaluation.add_agrees _ _ (s1.mul sFb) (s2.mul sFa)
              (CoherentEvaluation.mul_agrees _ _ s1 sFb eq1 eqFb)
              (CoherentEvaluation.mul_agrees _ _ s2 sFa eq2 eqFa)))
        have hS : ∀ k, ((s1.add (sd.mul s2)).mul (sFa.add (sd.mul sFb))).sample k =
            (((s1.mul sFa).add ((sd.mul sd).mul (s2.mul sFb))).add
              (sd.mul ((s1.mul sFb).add (s2.mul sFa)))).sample k := fun k => by
          simp only [GeometricApproximation.mul_sample, GeometricApproximation.add_sample]
          ring1
        exact hL.trans ((Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ hS).toNamed.trans hR.symm)
      -- Add `c` to the first component: `((X + Y) + c) ≃ (X + c) + Y`!
      have hAddC : NamedEquivalent
          (((((e1.mul eFa).add ((spec.sqrtD.mul spec.sqrtD).mul (e2.mul eFb))).add
            (spec.sqrtD.mul ((e1.mul eFb).add (e2.mul eFa)))).add (Coherence.exact c))).name
          ((((e1.mul eFa).add ((Coherence.exact (realPoint spec.d)).mul (e2.mul eFb))).add (Coherence.exact c)).add
            (spec.sqrtD.mul ((e1.mul eFb).add (e2.mul eFa)))).name := by
        have hRepMul : NamedEquivalent ((spec.sqrtD.mul spec.sqrtD).mul (e2.mul eFb)).name
            ((Coherence.exact (realPoint spec.d)).mul (e2.mul eFb)).name :=
          coherentMul_respects _ _ (e2.mul eFb) (e2.mul eFb) spec.sqrtDSq (NamedEquivalent.refl _)
        have hRepAdd : NamedEquivalent
            ((e1.mul eFa).add ((spec.sqrtD.mul spec.sqrtD).mul (e2.mul eFb))).name
            ((e1.mul eFa).add ((Coherence.exact (realPoint spec.d)).mul (e2.mul eFb))).name :=
          coherentAdd_respects (e1.mul eFa) (e1.mul eFa) _ _ (NamedEquivalent.refl _) hRepMul
        have hRepD : NamedEquivalent
            (((e1.mul eFa).add ((spec.sqrtD.mul spec.sqrtD).mul (e2.mul eFb))).add
              (spec.sqrtD.mul ((e1.mul eFb).add (e2.mul eFa)))).name
            (((e1.mul eFa).add ((Coherence.exact (realPoint spec.d)).mul (e2.mul eFb))).add
              (spec.sqrtD.mul ((e1.mul eFb).add (e2.mul eFa)))).name :=
          coherentAdd_respects _ _ (spec.sqrtD.mul ((e1.mul eFb).add (e2.mul eFa))) _
            hRepAdd (NamedEquivalent.refl _)
        have h1 := coherentAdd_respects _ _ (Coherence.exact c) (Coherence.exact c) hRepD (NamedEquivalent.refl _)
        let u := (e1.mul eFa).add ((Coherence.exact (realPoint spec.d)).mul (e2.mul eFb))
        let v := spec.sqrtD.mul ((e1.mul eFb).add (e2.mul eFa))
        let su := GeometricApproximation.ofNamed u.name
        let sv := GeometricApproximation.ofNamed v.name
        have hAssoc : NamedEquivalent ((u.add v).add (Coherence.exact c)).name
            ((u.add (Coherence.exact c)).add v).name := by
          have hL := CoherentEvaluation.add_agrees _ _ (su.add sv) (GeometricApproximation.exact c)
            (CoherentEvaluation.add_agrees _ _ su sv
              (CoherentEvaluation.named_agrees _) (CoherentEvaluation.named_agrees _))
            (CoherentEvaluation.exact_agrees c)
          have hR := CoherentEvaluation.add_agrees _ _ (su.add (GeometricApproximation.exact c)) sv
            (CoherentEvaluation.add_agrees _ _ su (GeometricApproximation.exact c)
              (CoherentEvaluation.named_agrees _) (CoherentEvaluation.exact_agrees c))
            (CoherentEvaluation.named_agrees _)
          have hS : ∀ k, ((su.add sv).add (GeometricApproximation.exact c)).sample k =
              ((su.add (GeometricApproximation.exact c)).add sv).sample k := fun k => by
            simp only [GeometricApproximation.add_sample]; ring1
          exact hL.trans ((Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ hS).toNamed.trans hR.symm)
        exact h1.trans hAssoc
      have hNewA : NamedEquivalent
          (Horner.polynomialEval (p.1 * fa + dC * (p.2 * fb) + DensePolynomial.constant c) x).name
          (((e1.mul eFa).add ((Coherence.exact (realPoint spec.d)).mul (e2.mul eFb))).add (Coherence.exact c)).name :=
        (gaussPolyEval_add _ _ x).trans (coherentAdd_respects _ _ _ _
          ((gaussPolyEval_add _ _ x).trans (coherentAdd_respects _ _ _ _
            (gaussPolyEval_mul p.1 fa x)
            ((gaussPolyEval_mul dC (p.2 * fb) x).trans (coherentMul_respects _ _ _ _
              (gaussPolyEval_constant (realPoint spec.d) x) (gaussPolyEval_mul p.2 fb x)))))
          (gaussPolyEval_constant c x))
      have hNewB : NamedEquivalent
          (Horner.polynomialEval (p.1 * fb + p.2 * fa) x).name
          ((e1.mul eFb).add (e2.mul eFa)).name :=
        (gaussPolyEval_add _ _ x).trans (coherentAdd_respects _ _ _ _
          (gaussPolyEval_mul p.1 fb x) (gaussPolyEval_mul p.2 fa x))
      have hTotal := (coherentAdd_respects _ _ (Coherence.exact c) (Coherence.exact c)
        (hMul.trans hRearr) (NamedEquivalent.refl _)).trans hAddC
      exact hTotal.trans (coherentAdd_respects _ _ _ _ hNewA.symm
        (coherentMul_respects spec.sqrtD spec.sqrtD _ _ (NamedEquivalent.refl _) hNewB.symm))
  have hInit : NamedEquivalent (Coherence.exact 0).name
      ((Horner.polynomialEval (0 : CoefficientPolynomial) x).add
        (spec.sqrtD.mul (Horner.polynomialEval (0 : CoefficientPolynomial) x))).name := by
    let sd := GeometricApproximation.ofNamed spec.sqrtD.name
    have hR := CoherentEvaluation.add_agrees _ _ (GeometricApproximation.exact 0)
      (sd.mul (GeometricApproximation.exact 0)) (CoherentEvaluation.exact_agrees 0)
      (CoherentEvaluation.mul_agrees _ _ sd (GeometricApproximation.exact 0)
        (CoherentEvaluation.named_agrees _) (CoherentEvaluation.exact_agrees 0))
    have hS : ∀ k, (GeometricApproximation.exact 0).sample k =
        ((GeometricApproximation.exact 0).add (sd.mul (GeometricApproximation.exact 0))).sample k := fun k => by
      rw [GeometricApproximation.add_sample, GeometricApproximation.mul_sample,
          GeometricApproximation.exact_sample, mul_zero, add_zero]
    exact (CoherentEvaluation.exact_agrees 0).trans
      ((Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ hS).toNamed.trans hR.symm)
  have hMain := hFold M.coeffs (Coherence.exact 0) (0, 0) hInit
  let A := (QuadPoly.gaussSubstPair spec.d M F).1
  let B := (QuadPoly.gaussSubstPair spec.d M F).2
  have hNorm : NamedEquivalent (Horner.polynomialEval (QuadPoly.gaussNormPoly spec.d M F) x).name
      ((Horner.polynomialEval M (F.evalCoherent spec.sqrtD x)).mul
        ((Horner.polynomialEval A x).sub (spec.sqrtD.mul (Horner.polynomialEval B x)))).name := by
    let eA := Horner.polynomialEval A x
    let eB := Horner.polynomialEval B x
    have hL : NamedEquivalent (Horner.polynomialEval (A * A - dC * (B * B)) x).name
        ((eA.mul eA).sub ((Coherence.exact (realPoint spec.d)).mul (eB.mul eB))).name :=
      (gaussPolyEval_sub _ _ x).trans (coherentSub_respects _ _ _ _
        (gaussPolyEval_mul A A x)
        ((gaussPolyEval_mul dC (B * B) x).trans (coherentMul_respects _ _ _ _
          (gaussPolyEval_constant (realPoint spec.d) x) (gaussPolyEval_mul B B x))))
    have hSqMul : NamedEquivalent ((Coherence.exact (realPoint spec.d)).mul (eB.mul eB)).name
        ((spec.sqrtD.mul spec.sqrtD).mul (eB.mul eB)).name :=
      coherentMul_respects _ _ (eB.mul eB) (eB.mul eB) spec.sqrtDSq.symm (NamedEquivalent.refl _)
    have hSq := coherentSub_respects (eA.mul eA) (eA.mul eA) _ _ (NamedEquivalent.refl _) hSqMul
    let sA := GeometricApproximation.ofNamed eA.name
    let sB := GeometricApproximation.ofNamed eB.name
    let sd := GeometricApproximation.ofNamed spec.sqrtD.name
    have eqA := CoherentEvaluation.named_agrees eA
    have eqB := CoherentEvaluation.named_agrees eB
    have eqD := CoherentEvaluation.named_agrees spec.sqrtD
    have hDiffSq : NamedEquivalent ((eA.mul eA).sub ((spec.sqrtD.mul spec.sqrtD).mul (eB.mul eB))).name
        ((eA.add (spec.sqrtD.mul eB)).mul (eA.sub (spec.sqrtD.mul eB))).name := by
      have h1 := CoherentEvaluation.add_agrees _ _ (sA.mul sA) ((sd.mul sd).mul (sB.mul sB)).neg
        (CoherentEvaluation.mul_agrees _ _ sA sA eqA eqA)
        (CoherentEvaluation.neg_agrees _ _
          (CoherentEvaluation.mul_agrees _ _ (sd.mul sd) (sB.mul sB)
            (CoherentEvaluation.mul_agrees _ _ sd sd eqD eqD)
            (CoherentEvaluation.mul_agrees _ _ sB sB eqB eqB)))
      have h2 := CoherentEvaluation.mul_agrees _ _ (sA.add (sd.mul sB)) (sA.add (sd.mul sB).neg)
        (CoherentEvaluation.add_agrees _ _ sA (sd.mul sB) eqA (CoherentEvaluation.mul_agrees _ _ sd sB eqD eqB))
        (CoherentEvaluation.add_agrees _ _ sA (sd.mul sB).neg eqA
          (CoherentEvaluation.neg_agrees _ _ (CoherentEvaluation.mul_agrees _ _ sd sB eqD eqB)))
      have hS : ∀ k, ((sA.mul sA).add ((sd.mul sd).mul (sB.mul sB)).neg).sample k =
          ((sA.add (sd.mul sB)).mul (sA.add (sd.mul sB).neg)).sample k := fun k => by
        simp only [GeometricApproximation.add_sample, GeometricApproximation.neg_sample,
            GeometricApproximation.mul_sample]
        ring1
      exact h1.trans ((Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ hS).toNamed.trans h2.symm)
    exact (hL.trans (hSq.trans hDiffSq)).trans
      (coherentMul_respects _ _ (eA.sub (spec.sqrtD.mul eB)) _ hMain.symm (NamedEquivalent.refl _))
  exact ⟨hMain, hNorm⟩

/-! ### Certified `√2` specification `sqrtTwoSpec` -/

/-- Every natural number is even (`2k`) or odd (`2k + 1`). -/
private theorem nat_even_or_odd (n : Nat) : (∃ k, n = 2 * k) ∨ (∃ k, n = 2 * k + 1) := by
  induction n with
  | zero => exact Or.inl ⟨0, rfl⟩
  | succ _ ih =>
    cases ih with
    | inl h => obtain ⟨k, hk⟩ := h; exact Or.inr ⟨k, congrArg Nat.succ hk⟩
    | inr h => obtain ⟨k, hk⟩ := h; exact Or.inl ⟨k + 1, congrArg Nat.succ hk⟩

/-- Cancellation of factor `2` in `Nat` (pure structural induction, zero axioms). -/
private theorem nat_two_mul_cancel : ∀ {x y : Nat}, 2 * x = 2 * y → x = y
  | 0, 0, _ => rfl
  | 0, _ + 1, h => by cases h
  | _ + 1, 0, h => by cases h
  | _ + 1, _ + 1, h => congrArg Nat.succ (nat_two_mul_cancel (Nat.succ.inj (Nat.succ.inj h)))

/-- Odd and even naturals are never equal (pure structural induction, zero axioms). -/
private theorem nat_odd_ne_even : ∀ x y : Nat, 2 * x + 1 ≠ 2 * y
  | 0, 0, h => by cases h
  | 0, _ + 1, h => by cases Nat.succ.inj h
  | _ + 1, 0, h => by cases h
  | x + 1, y + 1, h => nat_odd_ne_even x y (Nat.succ.inj (Nat.succ.inj h))

private theorem nat_add_assoc_local (a b : Nat) : ∀ c, (a + b) + c = a + (b + c)
  | 0 => rfl
  | c + 1 => congrArg Nat.succ (nat_add_assoc_local a b c)

private theorem nat_add_succ_left (a : Nat) : ∀ b, (a + 1) + b = (a + b) + 1
  | 0 => rfl
  | b + 1 => congrArg Nat.succ (nat_add_succ_left a b)

private theorem nat_double_eq_two_mul : ∀ x : Nat, x + x = 2 * x
  | 0 => rfl
  | x + 1 => by
    change ((x + 1) + x) + 1 = 2 * x + 2
    rw [nat_add_succ_left]
    exact congrArg (fun t => t + 2) (nat_double_eq_two_mul x)

private theorem nat_two_mul_add (x : Nat) : ∀ y : Nat, 2 * x + 2 * y = 2 * (x + y)
  | 0 => rfl
  | y + 1 => congrArg (fun t => t + 2) (nat_two_mul_add x y)

private theorem nat_mul_two_mul (a : Nat) : ∀ k : Nat, a * (2 * k) = 2 * (a * k)
  | 0 => rfl
  | k + 1 => by
    change a * (2 * k) + a + a = 2 * (a * k + a)
    rw [nat_mul_two_mul a k, nat_add_assoc_local, nat_double_eq_two_mul, nat_two_mul_add]

private theorem nat_even_sq (k : Nat) : (2 * k) * (2 * k) = 2 * (2 * (k * k)) := by
  rw [Nat.mul_assoc 2 k (2 * k), Nat.mul_comm k (2 * k), Nat.mul_assoc 2 k k]

private theorem nat_odd_sq (k : Nat) :
    (2 * k + 1) * (2 * k + 1) = 2 * ((2 * k + 1) * k + k) + 1 := by
  change ((2 * k + 1) * (2 * k) + 2 * k) + 1 = 2 * ((2 * k + 1) * k + k) + 1
  rw [nat_mul_two_mul, nat_two_mul_add]

private theorem nat_half_pos_le {b' n : Nat} (hPos : 0 < 2 * b') (hLe : 2 * b' ≤ n + 1) :
    0 < b' ∧ b' ≤ n := by
  cases b' with
  | zero => exact False.elim (Nat.not_lt_zero 0 hPos)
  | succ k =>
    refine ⟨Nat.succ_pos k, ?_⟩
    have hStep : k + 1 + (k + 1) ≤ n + 1 := by
      have e : 2 * (k + 1) = k + 1 + (k + 1) := by
        rw [Nat.mul_comm 2 (k + 1), Nat.mul_succ, Nat.mul_one]
      rwa [e] at hLe
    have hGe : (k + 1) + 1 ≤ k + 1 + (k + 1) := Nat.add_le_add_left (Nat.succ_pos k) (k + 1)
    exact Nat.le_of_succ_le_succ (Nat.le_trans hGe hStep)

/-- No natural numbers `(a, b)` with `0 < b` satisfy `a^2 = 2 * b^2`. -/
private theorem nat_sq_ne_two_mul_sq : ∀ (b : Nat), 0 < b → ∀ (a : Nat), a * a ≠ 2 * (b * b) := by
  intro b
  have hStrong : ∀ n b, b ≤ n → 0 < b → ∀ a, a * a ≠ 2 * (b * b) := by
    intro n
    induction n with
    | zero =>
      intro b hb hPos
      exact False.elim (Nat.not_lt_zero 0 (Nat.lt_of_lt_of_le hPos hb))
    | succ n ih =>
      intro b hb hPos a hEq
      have haEven : ∃ a', a = 2 * a' := by
        cases nat_even_or_odd a with
        | inl h => exact h
        | inr h =>
          obtain ⟨k, hk⟩ := h
          rw [hk, nat_odd_sq] at hEq
          exact False.elim (nat_odd_ne_even _ _ hEq)
      obtain ⟨a', ha2⟩ := haEven
      have hStep1 : b * b = 2 * (a' * a') := by
        rw [ha2, nat_even_sq] at hEq
        exact (nat_two_mul_cancel hEq).symm
      have hbEven : ∃ b', b = 2 * b' := by
        cases nat_even_or_odd b with
        | inl h => exact h
        | inr h =>
          obtain ⟨k, hk⟩ := h
          rw [hk, nat_odd_sq] at hStep1
          exact False.elim (nat_odd_ne_even _ _ hStep1)
      obtain ⟨b', hb2⟩ := hbEven
      have hNext : a' * a' = 2 * (b' * b') := by
        rw [hb2, nat_even_sq] at hStep1
        exact (nat_two_mul_cancel hStep1).symm
      rw [hb2] at hPos hb
      have ⟨hb'Pos, hb'Le⟩ := nat_half_pos_le hPos hb
      exact ih b' hb'Le hb'Pos a' hNext
  exact fun hPos a => hStrong b b (Nat.le_refl b) hPos a

/-- Irrationality of `√2`: no rational `q` satisfies `q^2 = 2`. -/
theorem nonSquare_two (q : Rational) : q ^ 2 ≠ 2 := by
  intro hEq
  have hQ : q * q = 2 := by
    have e : q ^ 2 = q * q := by ring1
    rwa [e] at hEq
  have hMulEq : Fraction.Equivalent (Fraction.mul q q).toRaw
      (Fraction.referenceMulRaw q q) := Fraction.mul_equivalent q q
  have hEq2 : Fraction.mul q q = 2 := hQ
  rw [hEq2] at hMulEq
  change (2 : Int) * ((q.den * q.den : Nat) : Int) = (q.num * q.num) * (1 : Int) at hMulEq
  have hCross : q.num * q.num = ((2 * (q.den * q.den) : Nat) : Int) := by
    have e1 : q.num * q.num * (1 : Int) = q.num * q.num := by ring1
    rw [e1] at hMulEq
    exact hMulEq.symm
  -- Match on `q.num` directly (zero `Int.natAbs_mul` / `propext`)!
  have hNatEq : q.num.natAbs * q.num.natAbs = 2 * (q.den * q.den) := by
    cases hNum : q.num with
    | ofNat k =>
      rw [hNum] at hCross
      exact Int.ofNat.inj hCross
    | negSucc k =>
      rw [hNum] at hCross
      have hSq : Int.negSucc k * Int.negSucc k = (((k + 1) * (k + 1) : Nat) : Int) := rfl
      rw [hSq] at hCross
      exact Int.ofNat.inj hCross
  exact nat_sq_ne_two_mul_sq q.den q.den_pos q.num.natAbs hNatEq

/-- Helper: `polyEval P (Coherence.exact (realPoint r)) ≃ Coherence.exact (realPoint (P.eval r))`. -/
def polyEval_exactRat (P : CoordinatePolynomial) (r : Rational) :
    NamedEquivalent (polyEval P (Coherence.exact (realPoint r))).name
      (Coherence.exact (realPoint (P.eval r))).name := by
  have hAg := CoherentEvaluation.evaluate_agrees (gaussianPolynomial P)
    (Coherence.exact (realPoint r)) (GeometricApproximation.exact (realPoint r))
    (CoherentEvaluation.exact_agrees (realPoint r))
  have hS : ∀ k, (Evaluation.evaluate (gaussianPolynomial P)
      (GeometricApproximation.exact (realPoint r))).sample k =
      (GeometricApproximation.exact (realPoint (P.eval r))).sample k := fun k => by
    change (gaussianPolynomial P).eval (realPoint r) = realPoint (P.eval r)
    exact eval_gaussianPolynomial P r
  exact hAg.trans ((Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ hS).toNamed.trans
    (CoherentEvaluation.exact_agrees _).symm)

/-- Isolate an algebraic real root `r ∈ (lo, hi)` of a rational polynomial `P` from rational
endpoints `lo < hi` with strict opposite signs of `P(lo)` and `P(hi)`. -/
def isolateRatPolyRootBetween (P : CoordinatePolynomial) (lo hi : Rational) (hLoHi : lo < hi)
    (hSign : (P.eval lo < 0 ∧ 0 < P.eval hi) ∨ (0 < P.eval lo ∧ P.eval hi < 0)) :
    Σ (r : CoherentNamed), Sidecar r × NamedEquivalent r.name r.conj.name ×
      Strict (Coherence.exact (realPoint lo)) r × Strict r (Coherence.exact (realPoint hi)) ×
      NamedEquivalent (polyEval P r).name (Coherence.exact 0).name := by
  let gPoly : CoefficientPolynomial := gaussianPolynomial P
  let u := Coherence.exact (realPoint lo)
  let v := Coherence.exact (realPoint hi)
  let uOwner : Sidecar u := Sidecar.ofRational (RationalSidecar.exact (realPoint lo))
  let vOwner : Sidecar v := Sidecar.ofRational (RationalSidecar.exact (realPoint hi))
  have uReal := exactReal_real' lo
  have vReal := exactReal_real' hi
  have hUV : Strict u v := exactRatStrict hLoHi
  have hDiffEval : P.eval lo ≠ P.eval hi := by
    intro hEq
    cases hSign with
    | inl h => exact not_lt_of_ge (by rw [hEq]; exact h.2.le) h.1
    | inr h => exact not_lt_of_ge (by rw [← hEq]; exact h.1.le) h.2
  have hNz : gPoly.isZero = false := by
    cases hZ : gPoly.isZero with
    | false => rfl
    | true =>
      exact False.elim (by
        have hNorm : gPoly.normalize.coeffs = [] := by
          unfold DensePolynomial.isZero at hZ
          cases hC : gPoly.normalize.coeffs with
          | nil => rfl
          | cons _ _ => rw [hC] at hZ; cases hZ
        have hAt : ∀ q : Rational, P.eval q = 0 := fun q => by
          have h1 : gPoly.eval (realPoint q) = 0 := by
            rw [← DensePolynomial.eval_normalize]
            change DensePolynomial.evalCoeffs (realPoint q) gPoly.normalize.coeffs = 0
            rw [hNorm]; rfl
          have hE : gPoly.eval (realPoint q) = realPoint (P.eval q) := eval_gaussianPolynomial P q
          rw [hE] at h1
          exact congrArg Canonical.re h1
        exact hDiffEval ((hAt lo).trans (hAt hi).symm))
  let span : Bounds := ⟨lo - 1, hi + 1, by
    have h1 : lo - 1 < lo := by
      have h := sub_lt_sub_left_direct (show (0 : Rational) < 1 by decide) lo
      have e : lo - 0 = lo := by ring1
      rwa [e] at h
    have h2 : hi < hi + 1 := by
      have h := add_lt_add_left_direct (show (0 : Rational) < 1 by decide) hi
      have e : hi + 0 = hi := by ring1
      rwa [e] at h
    exact (h1.trans (hLoHi.trans h2)).le⟩
  let bank := isolateTotal gPoly hNz span none 2000
  let rec findSite :
      (sites : List (TotalRealSite gPoly)) →
      (Σ (r : CoherentNamed), Sidecar r × NamedEquivalent r.name r.conj.name ×
        Strict u r × Strict r v × NamedEquivalent (polyEval P r).name (Coherence.exact 0).name) ⊕
      PLift (∀ s ∈ sites,
        Nonempty (Strict s.channel u ⊕ NamedEquivalent s.channel.name u.name) ∨
        Nonempty (Strict v s.channel ⊕ NamedEquivalent v.name s.channel.name))
    | [] => .inr ⟨fun _ h => by cases h⟩
    | s :: rest =>
      match (Sidecar.compareOrder uOwner s.owner uReal s.real).order with
      | .inl eqU =>
        match findSite rest with
        | .inl hit => .inl hit
        | .inr ⟨hR⟩ => .inr ⟨fun x hx => by
            cases hx with
            | head => exact Or.inl ⟨.inr eqU.symm⟩
            | tail _ hIn => exact hR x hIn⟩
      | .inr (.inr gtU) =>
        match findSite rest with
        | .inl hit => .inl hit
        | .inr ⟨hR⟩ => .inr ⟨fun x hx => by
            cases hx with
            | head => exact Or.inl ⟨.inl gtU⟩
            | tail _ hIn => exact hR x hIn⟩
      | .inr (.inl ltU) =>
        match (Sidecar.compareOrder s.owner vOwner s.real vReal).order with
        | .inr (.inl ltV) => .inl ⟨s.channel, s.owner, s.real, ltU, ltV, s.equation⟩
        | .inl eqV =>
          match findSite rest with
          | .inl hit => .inl hit
          | .inr ⟨hR⟩ => .inr ⟨fun x hx => by
              cases hx with
              | head => exact Or.inr ⟨.inr eqV.symm⟩
              | tail _ hIn => exact hR x hIn⟩
        | .inr (.inr gtV) =>
          match findSite rest with
          | .inl hit => .inl hit
          | .inr ⟨hR⟩ => .inr ⟨fun x hx => by
              cases hx with
              | head => exact Or.inr ⟨.inl gtV⟩
              | tail _ hIn => exact hR x hIn⟩
  match findSite bank.sites with
  | .inl hit => exact hit
  | .inr ⟨hAllOut⟩ =>
    exact False.elim (by
      have hSigns : (Strict (polyEval P u) (Coherence.exact 0) × Strict (Coherence.exact 0) (polyEval P v)) ⊕
                    (Strict (Coherence.exact 0) (polyEval P u) × Strict (polyEval P v) (Coherence.exact 0)) := by
        cases hDec : decide (P.eval lo < 0) with
        | true =>
          have hL : P.eval lo < 0 := of_decide_eq_true hDec
          have hR : 0 < P.eval hi := match hSign with
            | .inl h => h.2
            | .inr h => False.elim (not_lt_of_ge h.1.le hL)
          exact .inl ⟨((exactRatStrict hL).replaceFirst (polyEval_exactRat P lo).symm).2.val,
                      ((exactRatStrict hR).replaceSecond (polyEval_exactRat P hi).symm).2.val⟩
        | false =>
          have hNotL : ¬ P.eval lo < 0 := of_decide_eq_false hDec
          have hPair : 0 < P.eval lo ∧ P.eval hi < 0 := match hSign with
            | .inl h => False.elim (hNotL h.1)
            | .inr h => h
          exact .inr ⟨((exactRatStrict hPair.1).replaceSecond (polyEval_exactRat P lo).symm).2.val,
                      ((exactRatStrict hPair.2).replaceFirst (polyEval_exactRat P hi).symm).2.val⟩
      let ivt := Purelib.Dynamics.Interval.PolyIVT.rootOfSignChange P uReal vReal hUV hSigns
      have hLoIn : Strict (Coherence.exact (realPoint span.lower)) u := exactRatStrict (by
        have h := sub_lt_sub_left_direct (show (0 : Rational) < 1 by decide) lo
        have e : lo - 0 = lo := by ring1
        rwa [e] at h)
      have hHiIn : Strict v (Coherence.exact (realPoint span.upper)) := exactRatStrict (by
        have h := add_lt_add_left_direct (show (0 : Rational) < 1 by decide) hi
        have e : hi + 0 = hi := by ring1
        rwa [e] at h)
      refine bank.noRootAway ivt.rootReal ivt.residual (hLoIn.trans ivt.lowerStrict) (ivt.upperStrict.trans hHiIn) ?_
      intro s hsMem
      cases hAllOut s hsMem with
      | inl hLe =>
        obtain ⟨w⟩ := hLe
        cases w with
        | inl lt => exact Or.inr ⟨lt.trans ivt.lowerStrict⟩
        | inr eq => exact Or.inr ⟨(ivt.lowerStrict.replaceFirst eq.symm).2.val⟩
      | inr hGe =>
        obtain ⟨w⟩ := hGe
        cases w with
        | inl lt => exact Or.inl ⟨ivt.upperStrict.trans lt⟩
        | inr eq => exact Or.inl ⟨(ivt.upperStrict.replaceSecond eq).2.val⟩)

/-- Helper: from `(X^2 - 2)(s) ≃ 0`, deduce `s * s ≃ 2`. -/
private def sq_eq_two_of_poly_zero {s : CoherentNamed}
    (sReal : NamedEquivalent s.name s.conj.name)
    (hZero : NamedEquivalent (polyEval ⟨[1, 0, -2]⟩ s).name (Coherence.exact 0).name) :
    NamedEquivalent (s.mul s).name (Coherence.exact (realPoint 2)).name := by
  let pX : CoordinatePolynomial := RationalMap.denseX
  let pC : CoordinatePolynomial := DensePolynomial.constant 2
  have hPolyEq : (⟨[1, 0, -2]⟩ : CoordinatePolynomial) = pX * pX - pC := by decide
  have hZ' : NamedEquivalent (polyEval (pX * pX - pC) s).name (Coherence.exact 0).name := by
    rw [← hPolyEq]; exact hZero
  have hSub := polyEval_sub (pX * pX) pC s sReal
  have hXX : NamedEquivalent (polyEval (pX * pX) s).name (s.mul s).name :=
    (polyEval_mul pX pX s sReal).trans
      (coherentMul_respects _ _ _ _ (polyEval_denseX s sReal) (polyEval_denseX s sReal))
  have hC : NamedEquivalent (polyEval pC s).name (Coherence.exact (realPoint 2)).name :=
    polyEval_constant 2 s sReal
  let twoC : CoherentNamed := Coherence.exact (realPoint 2)
  have hSubZero : NamedEquivalent ((s.mul s).sub twoC).name (Coherence.exact 0).name :=
    (coherentSub_respects _ _ _ _ hXX.symm hC.symm).trans (hSub.symm.trans hZ')
  have hAdd2 : NamedEquivalent (((s.mul s).sub twoC).add twoC).name ((Coherence.exact 0).add twoC).name :=
    coherentAdd_respects ((s.mul s).sub twoC) (Coherence.exact 0) twoC twoC
      hSubZero (NamedEquivalent.refl twoC.name)
  have hL : NamedEquivalent (((s.mul s).sub twoC).add twoC).name (s.mul s).name := by
    let s2 := GeometricApproximation.ofNamed (s.mul s).name
    have h1 := CoherentEvaluation.add_agrees ((s.mul s).sub twoC) twoC
      (s2.add (GeometricApproximation.exact (realPoint 2)).neg)
      (GeometricApproximation.exact (realPoint 2))
      (CoherentEvaluation.add_agrees (s.mul s) twoC.neg s2
        (GeometricApproximation.exact (realPoint 2)).neg
        (CoherentEvaluation.named_agrees (s.mul s))
        (CoherentEvaluation.neg_agrees twoC (GeometricApproximation.exact (realPoint 2))
          (CoherentEvaluation.exact_agrees (realPoint 2))))
      (CoherentEvaluation.exact_agrees (realPoint 2))
    have hS : ∀ k, ((s2.add (GeometricApproximation.exact (realPoint 2)).neg).add
        (GeometricApproximation.exact (realPoint 2))).sample k = s2.sample k := fun k => by
      simp only [GeometricApproximation.add_sample, GeometricApproximation.neg_sample]; ring1
    exact h1.trans ((Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ hS).toNamed.trans
      (CoherentEvaluation.named_agrees (s.mul s)).symm)
  have hR : NamedEquivalent ((Coherence.exact 0).add twoC).name twoC.name :=
    (exactReal_add 0 2).trans (by
      have e : (0 : Rational) + 2 = 2 := by decide
      rw [e]; exact NamedEquivalent.refl _)
  exact hL.symm.trans (hAdd2.trans hR)

/-- Certified `ℚ(√2)` specification built from `isolateRatPolyRootBetween` on `X^2 - 2` over `[1, 2]`. -/
def sqrtTwoSpec : QuadSpec :=
  let ⟨r, rOwn, rReal, hLo, _, hZero⟩ :=
    isolateRatPolyRootBetween ⟨[1, 0, -2]⟩ 1 2 (by decide) (.inl ⟨by decide, by decide⟩)
  { d := 2
    dPos := by decide
    nonSquare := nonSquare_two
    sqrtD := r
    sqrtDOwner := rOwn
    sqrtDReal := rReal
    sqrtDPos := (exactRatStrict (by decide : (0 : Rational) < 1)).trans hLo
    sqrtDSq := sq_eq_two_of_poly_zero rReal hZero }

/-- The radicand of `sqrtTwoSpec` is `2`. -/
theorem sqrtTwoSpec_d : sqrtTwoSpec.d = 2 := by
  unfold sqrtTwoSpec
  rfl

end Purelib.Dynamics.Interval.AlgebraicCoeff
end
