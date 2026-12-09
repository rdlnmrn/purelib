module

public import Purelib.Topology.Chern.Analytic.PrincipalLogarithm.Product
public import Purelib.Topology.Chern.Analytic.PrincipalLogarithm.Argument
public import Purelib.Approximation.Gaussian.Name.Coherent.Conjugation
import Purelib.Topology.Chern.Analytic.PrincipalLogarithm.Antipodal
import Purelib.Topology.Chern.Analytic.PrincipalLogarithm.Composition
import Purelib.Approximation.Gaussian.Name.Coherent.ConjugateArithmetic
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Approximation.Gaussian.Arithmetic.Mul
import Purelib.Approximation.Gaussian.Arithmetic.Add
import Purelib.NumberTheory.Dirichlet.ComplexLog.Positive
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-! Reflection of principal logarithms across the real axis and the exact cut correction for conjugate edges. -/

public section
namespace Purelib.Topology.Chern.Analytic.PrincipalLogarithm

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Name.Coherent.Arithmetic.Sum.Congruence (coherentAdd_respects)
open Name.Coherent.Arithmetic.Product.Congruence (coherentMul_respects)
open Logarithm.Real.Progressive.Positive.Coherent renaming exact -> realLog
open Trigonometric.Euler (halfPiPolygon)
open Purelib.Data.Gaussian
open Basic (Canonical)
open Constants (imaginaryUnit half)
open RationalEmbedding (realPoint)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.NumberTheory.Dirichlet

private def reflect : AxisAngle → AxisAngle
  | .zero => .zero
  | .quarter => .negQuarter
  | .negQuarter => .quarter
  | .half => .negHalf
  | .negHalf => .half

private def scale_conj (q : Canonical) (x : CoherentNamed) (real : NamedEquivalent x.conj.name x.name) :
    NamedEquivalent ((CoherentNamed.Coherence.exact q).mul x).conj.name
      ((CoherentNamed.Coherence.exact q.conj).mul x).name :=
  (CoherentNamed.conj_mul _ _).trans (coherentMul_respects _ (CoherentNamed.Coherence.exact q.conj) _ x
    (CoherentNamed.conj_exact q) real)

private def rotate_conj (x : CoherentNamed) (real : NamedEquivalent x.conj.name x.name) :
    NamedEquivalent x.rotate.conj.name x.rotate.neg.name := by
  have scaled := scale_conj imaginaryUnit x real
  rw [show imaginaryUnit.conj = -imaginaryUnit by decide] at scaled
  exact scaled.trans (Arithmetic.Mul.coherentMul_neg_left_constant imaginaryUnit x)

private def phase_conj (axis : AxisAngle) : NamedEquivalent axis.phase.conj.name (reflect axis).phase.name := by
  have polygon : NamedEquivalent Pi.Polygon.named.conj.name Pi.Polygon.named.name :=
    CoherentNamed.conj_approximationWith Pi.Polygon.approximation Pi.Polygon.approximation (NamedEquivalent.refl _)
      (fun _ => rfl)
  have halfReal : NamedEquivalent halfPiPolygon.conj.name halfPiPolygon.name := scale_conj half _ polygon
  have reverse (x : CoherentNamed) (imaginary : NamedEquivalent x.conj.name x.neg.name) :
      NamedEquivalent x.neg.conj.name x.name :=
    (CoherentNamed.conj_respects imaginary.symm).trans (CoherentNamed.conj_conj x)
  cases axis with
  | zero => exact CoherentNamed.conj_exact 0
  | quarter => exact rotate_conj _ halfReal
  | half => exact rotate_conj _ polygon
  | negQuarter => exact reverse _ (rotate_conj _ halfReal)
  | negHalf => exact reverse _ (rotate_conj _ polygon)

private theorem reflected_coordinates (z : Canonical) (nz : z ≠ 0) (nc : z.conj ≠ 0) (imag : z.im ≠ 0) :
    (coordinates z.conj nc).radius = (coordinates z nz).radius ∧
    (coordinates z.conj nc).slope = -(coordinates z nz).slope ∧
    (coordinates z.conj nc).axis = reflect (coordinates z nz).axis := by
  have re : z.conj.re = z.re := rfl
  have im : z.conj.im = -z.im := rfl
  rw [coordinates_radius, coordinates_radius, coordinates_slope, coordinates_slope, coordinates_axis, coordinates_axis,
    re, im, show (-z.im) ^ 2 = z.im ^ 2 by ring1]
  have vertical : -(z.re / -z.im) = - -(z.re / z.im) := by
    change -(z.re * (-z.im)⁻¹) = - -(z.re * z.im⁻¹)
    rw [Purelib.Data.Rat.Fraction.inv_neg]; ring1
  have horizontal : -z.im / z.re = -(z.im / z.re) := by change (-z.im) * _ = -(z.im * _); ring1
  have below {x : Rational} (h : 0 < x) : -x < 0 :=
    (Arithmetic.neg_lt_neg_direct h).trans_eq (by decide : -(0 : Rational) = 0)
  have above {x : Rational} (h : x < 0) : 0 < -x :=
    (by decide : (0 : Rational) = -0).trans_lt (Arithmetic.neg_lt_neg_direct h)
  by_cases hor : z.im ^ 2 ≤ z.re ^ 2
  · rw [ite_eq_left hor, ite_eq_left hor, ite_eq_left hor, ite_eq_left hor, ite_eq_left hor, ite_eq_left hor]
    refine ⟨rfl, horizontal, ?_⟩
    by_cases east : 0 < z.re
    · rw [ite_eq_left east, ite_eq_left east]; rfl
    · rw [ite_eq_right east, ite_eq_right east]
      by_cases south : z.im < 0
      · rw [ite_eq_left south, ite_eq_right (not_lt_of_gt (above south))]; rfl
      · have north := (le_of_not_gt south).lt_of_ne imag.symm
        rw [ite_eq_right south, ite_eq_left (below north)]; rfl
  · rw [ite_eq_right hor, ite_eq_right hor, ite_eq_right hor, ite_eq_right hor, ite_eq_right hor, ite_eq_right hor]
    by_cases north : 0 < z.im
    · simp only [-eq_self, -iff_self, ite_eq_left north, ite_eq_right (not_lt_of_gt (below north))]
      exact ⟨neg_neg _, vertical, rfl⟩
    · have south := (le_of_not_gt north).lt_of_ne imag
      simp only [-eq_self, -iff_self, ite_eq_right north, ite_eq_left (above south)]
      exact ⟨rfl, vertical, rfl⟩

private theorem phaseSample_reflect (axis : AxisAngle) (n : Nat) :
    (reflect axis).phaseSample n = -axis.phaseSample n := by
  cases axis <;> dsimp only [reflect, AxisAngle.phaseSample] <;> ring1

/-- At every finite depth conjugate arguments cancel exactly, except for the full turn on the negative real cut. -/
theorem argument_conj (z : Canonical) (n : Nat) :
    argument z n + argument z.conj n = 2 * polygonPi n * ((RayCocycle.rayCocycle z z.conj : Int) : Rational) := by
  by_cases nz : z = 0
  · subst nz
    rw [show (0 : Canonical).conj = 0 by decide, show RayCocycle.rayCocycle 0 0 = 0 by decide,
      argument, ite_eq_left rfl, show ((0 : Int) : Rational) = 0 by decide]
    ring1
  rw [RayCocycle.rayCocycle_conj nz]
  by_cases real : z.im = 0
  · have fixed : z.conj = z := by
      apply Basic.ext (show z.conj.re = z.re from rfl)
      change -z.im = z.im
      rw [real]
      decide
    rw [fixed, argument_real real]
    by_cases west : z.re < 0
    · rw [ite_eq_left west, ite_eq_left ⟨real, west⟩, show ((1 : Int) : Rational) = 1 by decide]
      ring1
    · rw [ite_eq_right west, ite_eq_right (fun h => west h.2), show ((0 : Int) : Rational) = 0 by decide]
      ring1
  · have nc := Canonical.conj_ne_zero nz
    have pair := reflected_coordinates z nz nc real
    rw [ite_eq_right (fun h => real h.1), show ((0 : Int) : Rational) = 0 by decide, argument_at nz, argument_at nc,
      pair.2.1, pair.2.2, slopeAngle_neg, phaseSample_reflect]
    ring1

private def radius_conj (q : Rational) (positive : 0 < q) :
    NamedEquivalent (realLog q positive).conj.name (realLog q positive).name :=
  positiveLog_conj (CoherentNamed.Coherence.exact (realPoint q)) (Name.PositiveReal.exact q positive)

/-- Away from the negative real cut, reflecting the exact input conjugates each finite-prefix principal logarithm. -/
def conjugate (z : Canonical) (nz : z ≠ 0) (offCut : ¬(z.im = 0 ∧ z.re < 0)) :
    NamedEquivalent (chart z nz).output.conj.name (chart z.conj (Canonical.conj_ne_zero nz)).output.name := by
  by_cases imag : z.im = 0
  · have east : 0 < z.re := by
      have hreNe : z.re ≠ 0 := fun h => nz (Basic.ext h imag)
      exact (le_of_not_gt fun west => offCut ⟨imag, west⟩).lt_of_ne hreNe.symm
    have eqReal : z = realPoint z.re := Basic.ext rfl imag
    have eqConj : z.conj = z := Basic.ext rfl (by change -z.im = z.im; rw [imag]; decide)
    have rad : NamedEquivalent (chart z nz).output.name (realLog z.re east).name := by
      rw [output_congr eqReal nz (fun h => east.ne' (congrArg Basic.re h))]
      exact positive_output z.re east _
    rw [output_congr eqConj (Canonical.conj_ne_zero nz) nz]
    exact (CoherentNamed.conj_respects rad).trans ((radius_conj z.re east).trans rad.symm)
  · have paired := reflected_coordinates z nz (Canonical.conj_ne_zero nz) imag
    let a := coordinates z nz
    let b := coordinates z.conj (Canonical.conj_ne_zero nz)
    apply a.conjugate b paired.2.1
    have radius : realLog b.radius b.positive = realLog a.radius a.positive := by
      have same : b.radius = a.radius := paired.1
      congr 1
    rw [radius, show b.axis = reflect a.axis from paired.2.2]
    exact (CoherentNamed.conj_add _ _).trans (coherentAdd_respects _ (realLog a.radius a.positive) _
      (reflect a.axis).phase (radius_conj a.radius a.positive) (phase_conj a.axis))

/-- Every nonzero edge and its conjugate have the signed product law for their original charts.

Off the real axis the two local readings reflect. Their sum and the positive radial logarithm are
both real and exponentiate to the original squared norm. The negative real ray retains its full turn. -/
def conjugate_mul (z : Canonical) (nz : z ≠ 0) : ProductLaw z z.conj nz (Canonical.conj_ne_zero nz) := by
  by_cases axis : z.im = 0
  · exact of_real_left nz (Canonical.conj_ne_zero nz) axis
  · let nc := Canonical.conj_ne_zero nz
    let a := (chart z nz).output
    let b := (chart z.conj nc).output
    let t := (chart (z * z.conj) (Canonical.mul_ne_zero nz nc)).output
    have mirror : NamedEquivalent a.conj.name b.name := conjugate z nz (fun h => axis h.1)
    have back : NamedEquivalent b.conj.name a.name :=
      (CoherentNamed.conj_respects mirror.symm).trans (CoherentNamed.conj_conj a)
    have real := (CoherentNamed.conj_add a b).trans
      ((coherentAdd_respects _ b _ a mirror back).trans (Arithmetic.Add.coherentAdd_comm b a))
    have pos := (Norm.Basic.normSq_pos nz).trans_eq (Norm.Basic.normSq_eq_canonical z)
    have radial : NamedEquivalent t.name (realLog z.normSq pos).name := by
      unfold t
      rw [output_congr (Canonical.mul_conj z) _ (fun h => pos.ne' (congrArg Basic.re h))]
      exact positive_output _ pos _
    have realTarget := (CoherentNamed.conj_respects radial).trans ((radius_conj z.normSq pos).trans radial.symm)
    have sheet : RayCocycle.rayCocycle z z.conj = 0 := by
      rw [RayCocycle.rayCocycle_conj nz, ite_eq_right (fun h => axis h.1)]
    have period := product_exponentials z z.conj nz nc
    unfold ProductLaw
    rw [sheet] at period ⊢
    exact exp_injective_of_real (a.add b) t real realTarget period

/-- A real product of two nonzero Gaussian rationals satisfies the signed principal logarithm law.
The second factor is the conjugate of the first scaled by the signed product divided by its quadrance. -/
def of_real_product {u v : Canonical} (hu : u ≠ 0) (hv : v ≠ 0) (real : (u * v).im = 0) : ProductLaw u v hu hv := by
  let q := u.normSq
  let k := (u * v).re / q
  have scalar : k * q = (u * v).re :=
    Purelib.Data.Rat.Fraction.Field.div_mul_cancel_of_ne _ _
      ((Norm.Basic.normSq_pos hu).trans_eq (Norm.Basic.normSq_eq_canonical u)).ne'
  have product : realPoint (u * v).re = u * v := Basic.ext rfl real.symm
  have ratio : realPoint k * u.conj = v := by
    apply Field.mul_right_cancel_of_ne hu
    calc
      _ = realPoint k * (u * u.conj) := (Basic.mul_assoc _ _ _).trans
        (congrArg (realPoint k * ·) (Basic.mul_comm _ _))
      _ = realPoint (k * q) := by
        rw [Canonical.mul_conj]
        exact (RationalEmbedding.coordinate_mul k q).symm
      _ = v * u := (congrArg realPoint scalar).trans
        (product.trans (Basic.mul_comm _ _))
  have hk : k ≠ 0 := fun zero => hv (ratio.symm.trans
    ((congrArg (fun x => realPoint x * u.conj) zero).trans (Basic.zero_mul _)))
  exact (ProductLaw.castLeft ratio ((conjugate_mul u hu).comm.scale_real_left k hk)).comm

/-- The product and the reciprocal of its second factor inherit the exact signed product law.

Reassociating the three factors leaves the unit on the real axis, including when the original
product is on the principal cut. -/
def ProductLaw.cancel_right {u v : Canonical} {hu : u ≠ 0} {hv : v ≠ 0} (law : ProductLaw u v hu hv) :
    ProductLaw (u * v) v⁻¹ (Canonical.mul_ne_zero hu hv) (Canonical.inv_ne_zero hv) := by
  have one : (v * v⁻¹).im = 0 := by rw [Canonical.mul_inv_cancel v hv]; rfl
  have reciprocal := of_real_product hv (Canonical.inv_ne_zero hv) one
  exact reciprocal.mul_left law ((of_real_left (Canonical.mul_ne_zero hv (Canonical.inv_ne_zero hv)) hu one).comm)

/-- Inverting both nonzero factors preserves their signed principal product law. -/
def ProductLaw.inverse_factors {u v : Canonical} {hu : u ≠ 0} {hv : v ≠ 0} (law : ProductLaw u v hu hv) :
    ProductLaw u⁻¹ v⁻¹ (Canonical.inv_ne_zero hu) (Canonical.inv_ne_zero hv) := by
  have first := law.cancel_right.comm
  have eliminate : v⁻¹ * (u * v) = u := by
    rw [Basic.mul_comm u v, ← Basic.mul_assoc, Canonical.inv_mul_cancel v hv, Basic.one_mul]
  have second := (ProductLaw.castLeft (hu' := hu) eliminate first.cancel_right).comm
  have last : (u * v)⁻¹ * u = v⁻¹ := by
    apply Field.mul_right_cancel_of_ne hv
    rw [Basic.mul_assoc, Canonical.inv_mul_cancel _ (Canonical.mul_ne_zero hu hv), Canonical.inv_mul_cancel v hv]
  exact (ProductLaw.castLeft last second.cancel_right).comm

/-- Reflecting both factors preserves the product law with the ray correction of the reflected inputs. -/
def ProductLaw.conjugate_factors {u v : Canonical} {hu : u ≠ 0} {hv : v ≠ 0} (law : ProductLaw u v hu hv) :
    ProductLaw u.conj v.conj (Canonical.conj_ne_zero hu) (Canonical.conj_ne_zero hv) := by
  have scale (z : Canonical) (nz : z ≠ 0) : realPoint z.normSq * z⁻¹ = z.conj := by
    change (⟨z.normSq, 0⟩ : Canonical) * z⁻¹ = z.conj
    rw [← Canonical.mul_conj z, Basic.mul_comm z z.conj, Basic.mul_assoc, Canonical.mul_inv_cancel z nz, Basic.mul_one]
  have restore {z t : Canonical} (nz : z ≠ 0) {nt : t ≠ 0}
      (pair : ProductLaw z⁻¹ t (Canonical.inv_ne_zero nz) nt) :
      ProductLaw z.conj t (Canonical.conj_ne_zero nz) nt :=
    ProductLaw.castLeft (scale z nz)
      (pair.scale_left z.normSq ((Norm.Basic.normSq_pos nz).trans_eq (Norm.Basic.normSq_eq_canonical z)))
  exact (restore hv (restore hu law.inverse_factors).comm).comm

end Purelib.Topology.Chern.Analytic.PrincipalLogarithm
