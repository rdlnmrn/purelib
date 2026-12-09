module

public import Purelib.Topology.Chern.Analytic.PrincipalLogarithm.Product
import Purelib.Topology.Chern.Analytic.PrincipalLogarithm.Composition
import Purelib.Approximation.Gaussian.Arithmetic.Add
import Purelib.Approximation.Gaussian.Arithmetic.Neg
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Approximation.Gaussian.Coherent.Additive
import Purelib.Data.Gaussian.Field
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! Principal logarithms at antipodal Gaussian points and the signed half-turn across the real cut. -/

public section
namespace Purelib.Topology.Chern.Analytic.PrincipalLogarithm

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Trigonometric.Euler (halfPiPolygon rotated_half_add)
open Purelib.Data.Gaussian
open Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Name.Coherent (CoherentNamed)
open RayCocycle (rayRegion rayRegion_eq_upper_iff)
open RationalEmbedding (realPoint)
open Logarithm.Real.Progressive.Positive.Coherent renaming exact -> realLog
open Name.Coherent.Arithmetic.Sum.Congruence (coherentAdd_respects)

private theorem neg_lt_zero_of_pos {x : Rational} (h : 0 < x) : -x < 0 :=
  (Arithmetic.neg_lt_neg_direct h).trans_eq (by decide : -(0 : Rational) = 0)

private theorem pos_of_neg {x : Rational} (h : x < 0) : 0 < -x :=
  (by decide : (0 : Rational) = -0).trans_lt (Arithmetic.neg_lt_neg_direct h)

private theorem magnitude_neg (x : Rational) :
    (if 0 < -x then -x else - -x) = if 0 < x then x else -x := by
  rcases lt_trichotomy x 0 with h | h | h
  · rw [ite_eq_left (pos_of_neg h), ite_eq_right (not_lt_of_gt h)]
  · subst x; decide
  · rw [ite_eq_right (not_lt_of_gt (neg_lt_zero_of_pos h)), ite_eq_left h, neg_neg]

private theorem squared_neg (x : Rational) : (-x) ^ 2 = x ^ 2 := by ring1

private theorem ratio_neg (x y : Rational) : (-x) / (-y) = x / y := by
  have cancel := Purelib.Data.Rat.Fraction.Field.mul_div_mul_left_direct (-1) x y (by decide)
  rwa [show (-1 : Rational) * x = -x by ring1, show (-1 : Rational) * y = -y by ring1] at cancel

/-- Antipodal points have equal radii and equal signed transverse slopes, including all four diagonal ties. -/
theorem coordinates_antipodal (z : Canonical) (nz : z ≠ 0) (nn : -z ≠ 0) :
    (coordinates (-z) nn).radius = (coordinates z nz).radius ∧
      (coordinates (-z) nn).slope = (coordinates z nz).slope := by
  rw [coordinates_radius, coordinates_radius, coordinates_slope, coordinates_slope,
    Basic.neg_re, Basic.neg_im, squared_neg, squared_neg, magnitude_neg, magnitude_neg, ratio_neg, ratio_neg]
  exact ⟨rfl, rfl⟩

private def upperAxes (upper lower : AxisAngle) : Prop :=
  match upper with
  | .zero => lower = .negHalf
  | .quarter => lower = .negQuarter
  | .half => lower = .zero
  | .negQuarter | .negHalf => False

private theorem upper_axes (z : Canonical) (nz : z ≠ 0) (nn : -z ≠ 0) (upper : rayRegion z = .upper) :
    upperAxes (coordinates z nz).axis (coordinates (-z) nn).axis := by
  rw [coordinates_axis, coordinates_axis, Basic.neg_re, Basic.neg_im, squared_neg, squared_neg]
  have side := (rayRegion_eq_upper_iff z).mp upper
  have nonneg : 0 ≤ z.im := side.elim (fun h => h.le) (fun h => le_of_eq h.1.symm)
  by_cases hor : z.im ^ 2 ≤ z.re ^ 2
  · rw [ite_eq_left hor, ite_eq_left hor]
    by_cases east : 0 < z.re
    · have above : 0 < z.im := side.elim id (fun h => False.elim ((not_lt_of_gt h.2) east))
      rw [ite_eq_left east, ite_eq_right (not_lt_of_gt (neg_lt_zero_of_pos east)),
        ite_eq_left (neg_lt_zero_of_pos above)]
      rfl
    · have hx : z.re ≠ 0 := by
        intro x
        have top : z.im ^ 2 ≤ 0 := hor.trans_eq (x ▸ (by decide : (0 : Rational) ^ 2 = 0))
        exact nz (Basic.ext x ((Arithmetic.sq_eq_zero_direct _).mp (le_antisymm top (Arithmetic.sq_nonneg_direct _))))
      have west := (le_of_not_gt east).lt_of_ne hx
      rw [ite_eq_right east, ite_eq_right (not_lt_of_ge nonneg), ite_eq_left (pos_of_neg west)]
      rfl
  · have above : 0 < z.im := side.elim id (fun h => False.elim (hor (by
        rw [h.1, show (0 : Rational) ^ 2 = 0 by decide]; exact Arithmetic.sq_nonneg_direct _)))
    rw [ite_eq_right hor, ite_eq_right hor, ite_eq_left above, ite_eq_right (not_lt_of_gt (neg_lt_zero_of_pos above))]
    rfl

private def add_to_negative_half (half whole : CoherentNamed)
    (double : NamedEquivalent (half.add half).name whole.name) :
    NamedEquivalent half.name (half.neg.add whole).name := by
  let zero := CoherentNamed.Coherence.exact 0
  have insert := coherentAdd_respects zero (half.neg.add half) half half
    (Arithmetic.Neg.coherentAdd_neg_left half).symm (NamedEquivalent.refl half.name)
  have regroup := Arithmetic.Add.coherentAdd_assoc half.neg half half
  have replace := coherentAdd_respects half.neg half.neg (half.add half) whole (NamedEquivalent.refl _) double
  exact (Arithmetic.Add.coherentAdd_zero_left half).symm.trans (insert.trans (regroup.trans replace))

private def upper_phase (a b : AxisAngle) (pair : upperAxes a b) :
    NamedEquivalent a.phase.name (b.phase.add AxisAngle.half.phase).name := by
  cases a with
  | zero =>
    change b = .negHalf at pair
    subst b
    exact (Arithmetic.Neg.coherentAdd_neg_left AxisAngle.half.phase).symm
  | half =>
    change b = .zero at pair
    subst b
    exact (Arithmetic.Add.coherentAdd_zero_left _).symm
  | quarter =>
    change b = .negQuarter at pair
    subst b
    exact add_to_negative_half halfPiPolygon.rotate Pi.Polygon.named.rotate (rotated_half_add Pi.Polygon.named)
  | negQuarter | negHalf => exact False.elim pair

/-- The upper principal logarithm differs from its antipode by the positive polygon half-turn on every finite prefix.

The upper semicircle includes the negative real boundary. Both Cayley readings agree because the antipodal
coordinates have exactly the same transverse slope. -/
def antipodal (z : Canonical) (nz : z ≠ 0) (upper : rayRegion z = .upper) :
    Name.Coherent.Law.Basic.BitLaw (chart z nz).output
      ((chart (-z) (Field.neg_ne_zero_direct nz)).output.add AxisAngle.half.phase) := by
  let nn := Field.neg_ne_zero_direct nz
  let a := coordinates z nz
  let b := coordinates (-z) nn
  have same := coordinates_antipodal z nz nn
  apply Name.Coherent.Law.Basic.BitLaw.ofEquivalent
  refine Coordinates.translate a b AxisAngle.half.phase same.2.symm ?_
  let ra := Logarithm.Real.Progressive.Positive.Coherent.exact a.radius a.positive
  let rb := Logarithm.Real.Progressive.Positive.Coherent.exact b.radius b.positive
  have radius : ra = rb := by
    have equal : a.radius = b.radius := same.1.symm
    dsimp only [ra, rb]
    congr 1
  have phases := upper_phase a.axis b.axis (upper_axes z nz nn upper)
  exact (coherentAdd_respects ra rb a.axis.phase (b.axis.phase.add AxisAngle.half.phase)
    (radius ▸ NamedEquivalent.refl _) phases).trans
    (Arithmetic.Add.coherentAdd_assoc rb b.axis.phase AxisAngle.half.phase).symm

private def neg_one_mul (z : Canonical) (nz : z ≠ 0) : ProductLaw (-1) z (by decide) nz := by
  let nn := Field.neg_ne_zero_direct nz
  let left := (chart (-1) (by decide)).output
  let original := (chart z nz).output
  let opposite := (chart (-z) nn).output
  let phase := AxisAngle.half.phase
  have minusOne := AxisAngle.half.unit_output (by decide)
  unfold ProductLaw sheetOutput
  dsimp only
  rw [RayCocycle.rayCocycle_neg_one_left z, output_congr (show (-1 : Canonical) * z = -z by ring1) _ nn]
  apply Name.Coherent.Law.Basic.BitLaw.ofEquivalent
  by_cases upper : rayRegion z = .upper
  · rw [ite_eq_left upper, ite_eq_left (rfl : (1 : Int) = 1)]
    have changeAxis := coherentAdd_respects left phase original (opposite.add phase)
      minusOne (antipodal z nz upper).equivalent
    have reorder := Coherent.Additive.coherentAdd_swap_assoc phase opposite phase
    exact changeAxis.trans (reorder.trans (Arithmetic.Add.coherentAdd_assoc opposite phase phase))
  · rw [ite_eq_right upper, ite_eq_right (by decide : ¬ (0 : Int) = 1), ite_eq_right (by decide : ¬ (0 : Int) = -1)]
    have branch := (antipodal (-z) nn ((RayCocycle.rayRegion_neg_upper_iff z nz).mpr upper)).equivalent
    rw [output_congr (neg_neg z) _ nz] at branch
    exact (coherentAdd_respects left phase original original minusOne (NamedEquivalent.refl _)).trans
      ((Arithmetic.Add.coherentAdd_comm phase original).trans branch.symm)

/-- The sum of the principal logarithms of a real factor and any nonzero Gaussian rational has the exact ray cocycle.

A negative multiplier contributes a full positive turn precisely on the half-open upper semicircle. -/
def real_mul (k : Rational) (hk : k ≠ 0) (z : Canonical) (nz : z ≠ 0) :
    ProductLaw (realPoint k) z (fun h => hk (congrArg Basic.re h)) nz := by
  by_cases pos : 0 < k
  · have side : rayRegion (realPoint k) = .posReal := by
      unfold RayCocycle.rayRegion
      change (if (0 : Rational) < 0 then _ else if (0 : Rational) < 0 then _ else if k < 0 then _ else _) = _
      rw [ite_eq_right (lt_irrefl (0 : Rational)), ite_eq_right (lt_irrefl (0 : Rational)),
        ite_eq_right (not_lt_of_gt pos)]
    unfold ProductLaw sheetOutput
    dsimp only
    rw [RayCocycle.rayCocycle_posReal_left side z, ite_eq_right (by decide : ¬ (0 : Int) = 1),
      ite_eq_right (by decide : ¬ (0 : Int) = -1)]
    exact Name.Coherent.Law.Basic.BitLaw.ofEquivalent (positive_mul k pos z nz).equivalent.symm
  · have hr := pos_of_neg ((le_of_not_gt pos).lt_of_ne hk)
    have law := (neg_one_mul z nz).scale_left (-k) hr
    have eq : realPoint (-k) * (-1 : Canonical) = realPoint k := by
      apply Basic.ext
      · change (-k) * (-1) - 0 * (-0) = k
        ring1
      · change (-k) * (-0) + 0 * (-1) = 0
        ring1
    exact ProductLaw.castLeft eq law

/-- A real Gaussian factor satisfies the signed product law in its original coordinates. -/
def of_real_left {u v : Canonical} (hu : u ≠ 0) (hv : v ≠ 0) (real : u.im = 0) : ProductLaw u v hu hv :=
  ProductLaw.castLeft (Basic.ext (rfl : (realPoint u.re).re = u.re) real.symm)
    (real_mul u.re (fun h => hu (Basic.ext h real)) v hv)

/-- Nonzero real rescaling preserves the product law, including the sheet correction for a reversed ray. -/
def ProductLaw.scale_real_left {u v : Canonical} {hu : u ≠ 0} {hv : v ≠ 0} (law : ProductLaw u v hu hv)
    (k : Rational) (hk : k ≠ 0) :
    ProductLaw (realPoint k * u) v (Canonical.mul_ne_zero (fun h => hk (congrArg Basic.re h)) hu) hv :=
  law.mul_left (real_mul k hk u hu) (real_mul k hk (u * v) (Canonical.mul_ne_zero hu hv))

end Purelib.Topology.Chern.Analytic.PrincipalLogarithm
