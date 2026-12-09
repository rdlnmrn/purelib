module

public import Purelib.Topology.Chern.Analytic.PrincipalLogarithm.Product
import Purelib.Topology.Chern.Analytic.PrincipalLogarithm.Reading
import Purelib.Topology.Chern.Analytic.PrincipalLogarithm.Antipodal
import Purelib.Topology.Chern.Analytic.PrincipalLogarithm.Reflection
import Purelib.Topology.Chern.Analytic.PrincipalLogarithm.Composition
public import Purelib.Data.Gaussian.Coordinates.Axis
import Purelib.Approximation.Gaussian.Arithmetic.Neg
import Purelib.Approximation.Gaussian.Arithmetic.Add
import Purelib.Approximation.Gaussian.Coherent.Additive
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Algebra.Squares.Equality
import Purelib.Tactic.Ring

/-! Signed principal logarithm products with an axis-valued factor or product. -/

public section
namespace Purelib.Topology.Chern.Analytic.PrincipalLogarithm

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Name.Coherent.Arithmetic.Sum.Congruence (coherentAdd_respects)
open Purelib.Data.Gaussian
open Basic (Canonical)
open RationalEmbedding (realPoint)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open RayCocycle (rayCocycle)

private def sheet_congr (sheet : Int) (left right : CoherentNamed) (same : NamedEquivalent left.name right.name) :
    NamedEquivalent (sheetOutput sheet left).name (sheetOutput sheet right).name := by
  have shift (turn : CoherentNamed) := coherentAdd_respects left right turn turn same (NamedEquivalent.refl _)
  by_cases pos : sheet = 1
  · simp only [sheetOutput, ite_eq_left pos]
    exact shift _
  · by_cases neg : sheet = -1
    · simp only [sheetOutput, ite_eq_right pos, ite_eq_left neg]
      exact shift _
    · simp only [sheetOutput, ite_eq_right pos, ite_eq_right neg]
      exact same

private def unit_product (a b c : AxisAngle) (w : Int) (product : a.unit * b.unit = c.unit)
    (sheet : rayCocycle a.unit b.unit = w)
    (sum : NamedEquivalent (a.principal.phase.add b.principal.phase).name (sheetOutput w c.principal.phase).name) :
    ProductLaw a.unit b.unit a.unit_ne_zero b.unit_ne_zero := by
  apply Name.Coherent.Law.Basic.BitLaw.ofEquivalent
  rw [sheet, output_congr product _ c.unit_ne_zero]
  have first := coherentAdd_respects (chart a.unit a.unit_ne_zero).output a.principal.phase
    (chart b.unit b.unit_ne_zero).output b.principal.phase (a.unit_output _) (b.unit_output _)
  exact first.trans (sum.trans (sheet_congr w c.principal.phase (chart c.unit c.unit_ne_zero).output
    (c.unit_output _).symm))

private def negative_double (half whole : CoherentNamed)
    (double : NamedEquivalent (half.add half).name whole.name) :
    NamedEquivalent (half.neg.add half.neg).name (whole.add (whole.add whole).neg).name := by
  have twice := (Coherent.Additive.coherentNeg_add half half).trans
    (Coherent.Additive.coherentNeg_respects (half.add half) whole double)
  have cancel := (Arithmetic.Add.coherentAdd_assoc whole whole (whole.add whole).neg).symm.trans
    (Arithmetic.Neg.coherentAdd_neg_right (whole.add whole))
  exact twice.trans (Coherent.Additive.equivalent_neg_of_add_zero whole (whole.add (whole.add whole).neg) cancel).symm

private def quarter (north : Bool) : AxisAngle := if north then .quarter else .negQuarter

private def quarter_product (left right : Bool) :
    ProductLaw (quarter left).unit (quarter right).unit (quarter left).unit_ne_zero (quarter right).unit_ne_zero := by
  let q := AxisAngle.quarter.phase
  let p := AxisAngle.half.phase
  have double : NamedEquivalent (q.add q).name p.name := Trigonometric.Euler.rotated_half_add Pi.Polygon.named
  cases left <;> cases right
  · refine unit_product .negQuarter .negQuarter .half (-1) (by decide) (by decide) ?_
    unfold sheetOutput
    rw [ite_eq_right (by decide : ¬ (-1 : Int) = 1), ite_eq_left (rfl : (-1 : Int) = -1)]
    exact negative_double q p double
  · exact unit_product .negQuarter .quarter .zero 0 (by decide) (by decide) (Arithmetic.Neg.coherentAdd_neg_left q)
  · exact unit_product .quarter .negQuarter .zero 0 (by decide) (by decide) (Arithmetic.Neg.coherentAdd_neg_right q)
  · exact unit_product .quarter .quarter .half 0 (by decide) (by decide) double

private def scale_imaginary_left {v : Canonical} {hv : v ≠ 0} (a : Rational) (ha : a ≠ 0)
    (units : (north : Bool) → ProductLaw (quarter north).unit v (quarter north).unit_ne_zero hv) :
    ProductLaw ⟨0, a⟩ v (fun h => ha (congrArg Basic.im h)) hv := by
  by_cases pos : 0 < a
  · have eq : realPoint a * (quarter true).unit = ⟨0, a⟩ := by
      apply Basic.ext
      · change a * 0 - 0 * 1 = 0
        ring1
      · change a * 1 + 0 * 0 = a
        ring1
    exact ProductLaw.castLeft eq ((units true).scale_left a pos)
  · have hr : 0 < -a := (by decide : (0 : Rational) = -0).trans_lt
      (Arithmetic.neg_lt_neg_direct ((le_of_not_gt pos).lt_of_ne ha))
    have eq : realPoint (-a) * (quarter false).unit = ⟨0, a⟩ := by
      apply Basic.ext
      · change (-a) * (-0) - 0 * (-1) = 0
        ring1
      · change (-a) * (-1) + 0 * (-0) = a
        ring1
    exact ProductLaw.castLeft eq ((units false).scale_left (-a) hr)

/-- Two purely imaginary factors obey the signed product law for arbitrary nonzero rational coordinates.

Two downward factors return the negative full-turn correction on their negative real product. Opposite
directions cancel the phases, and two upward factors reach the positive half-turn on the cut. -/
private def imaginary_pair (a b : Rational) (ha : a ≠ 0) (hb : b ≠ 0) :
    ProductLaw ⟨0, a⟩ ⟨0, b⟩ (fun h => ha (congrArg Basic.im h)) (fun h => hb (congrArg Basic.im h)) :=
  scale_imaginary_left a ha (fun north => (scale_imaginary_left b hb (fun other => quarter_product other north)).comm)

open Constants (imaginaryUnit)
open Logarithm.Real.Progressive.Positive.Coherent renaming exact -> realLog

private theorem rotated_real (z : Canonical) : (imaginaryUnit * z).re = -z.im := by
  change 0 * z.re - 1 * z.im = -z.im
  ring1

private theorem rotated_imag (z : Canonical) : (imaginaryUnit * z).im = z.re := by
  change 0 * z.im + 1 * z.re = z.re
  ring1

private theorem neg_sq (r : Rational) : (-r) ^ 2 = r ^ 2 := by ring1

private def quarterAxes (a b : AxisAngle) : Prop :=
  match a with
  | .zero => b = .quarter
  | .quarter => b = .half
  | .negQuarter => b = .zero
  | .half | .negHalf => False

private def quarter_phase (a b : AxisAngle) (pair : quarterAxes a b) :
    NamedEquivalent b.phase.name (a.phase.add AxisAngle.quarter.phase).name := by
  cases a with
  | zero => exact (show b = .quarter from pair) ▸ (Arithmetic.Add.coherentAdd_zero_left _).symm
  | quarter => exact (show b = .half from pair) ▸ (Trigonometric.Euler.rotated_half_add Pi.Polygon.named).symm
  | negQuarter => exact (show b = .zero from pair) ▸ (Arithmetic.Neg.coherentAdd_neg_left _).symm
  | half | negHalf => exact False.elim pair

private def right_quarter (z : Canonical) (nz : z ≠ 0) (east : 0 < z.re) (strict : z.re ^ 2 ≠ z.im ^ 2) :
    ProductLaw imaginaryUnit z (by decide) nz := by
  let nr := Canonical.mul_ne_zero (by decide : imaginaryUnit ≠ 0) nz
  let a := coordinates z nz
  let b := coordinates (imaginaryUnit * z) nr
  have axes : b.radius = a.radius ∧ b.slope = a.slope ∧
      quarterAxes a.axis b.axis := by
    dsimp only [a, b]
    rw [coordinates_radius, coordinates_radius, coordinates_slope, coordinates_slope,
      coordinates_axis, coordinates_axis, rotated_real, rotated_imag, neg_sq]
    rcases lt_or_gt_of_ne strict with vert | hor
    · simp only [-eq_self, -iff_self, ite_eq_left vert.le, ite_eq_right (not_le_of_gt vert)]
      have hy : z.im ≠ 0 := fun zero => (not_lt_of_ge (Arithmetic.sq_nonneg_direct z.re))
        (vert.trans_eq (zero ▸ (by decide : (0 : Rational) ^ 2 = 0)))
      have hn : -z.im ≠ 0 := fun zero => hy ((neg_neg z.im).symm.trans
        ((congrArg Neg.neg zero).trans (by decide : -(0 : Rational) = 0)))
      have slope : z.re / (-z.im) = -(z.re / z.im) := by
        apply Purelib.Data.Rat.Fraction.Field.mul_right_cancel_of_ne hn
        rw [Purelib.Data.Rat.Fraction.Field.div_mul_cancel_of_ne _ _ hn,
          show -(z.re / z.im) * -z.im = (z.re / z.im) * z.im by ring1,
          Purelib.Data.Rat.Fraction.Field.div_mul_cancel_of_ne _ _ hy]
      rcases lt_or_gt_of_ne hy with south | north
      · have up := (by decide : (0 : Rational) = -0).trans_lt (Arithmetic.neg_lt_neg_direct south)
        simp only [-eq_self, -iff_self, ite_eq_left up, ite_eq_right (not_lt_of_gt south)]
        exact ⟨rfl, slope, rfl⟩
      · have down := (Arithmetic.neg_lt_neg_direct north).trans_eq (by decide : -(0 : Rational) = 0)
        simp only [-eq_self, -iff_self, ite_eq_right (not_lt_of_gt down), ite_eq_left north,
          ite_eq_right (not_lt_of_gt east), neg_neg]
        exact ⟨rfl, slope, rfl⟩
    · simp only [-eq_self, -iff_self, ite_eq_right (not_le_of_gt hor), ite_eq_left hor.le, ite_eq_left east]
      exact ⟨rfl, by change -((-z.im) * z.re⁻¹) = z.im * z.re⁻¹; ring1, rfl⟩
  have rad : realLog b.radius b.positive = realLog a.radius a.positive := by
    have eq := axes.1
    congr 1
  have radii : NamedEquivalent (realLog b.radius b.positive).name (realLog a.radius a.positive).name := by
    rw [rad]; exact NamedEquivalent.refl _
  have shift := (coherentAdd_respects _ _ _ _ radii
    (quarter_phase a.axis b.axis axes.2.2)).trans
    (Arithmetic.Add.coherentAdd_assoc (realLog a.radius a.positive) a.axis.phase AxisAngle.quarter.phase).symm
  have translated := Coordinates.translate b a AxisAngle.quarter.phase axes.2.1 shift
  have region := (RayCocycle.rayRegion_eq_upper_iff (imaginaryUnit * z)).mpr (Or.inl ((rotated_imag z).symm ▸ east))
  have sheet : rayCocycle imaginaryUnit z = 0 := by
    unfold rayCocycle
    rw [show RayCocycle.rayRegion imaginaryUnit = .upper by decide, region]
    cases RayCocycle.rayRegion z <;> rfl
  unfold ProductLaw sheetOutput
  rw [sheet, ite_eq_right (by decide : ¬ (0 : Int) = 1), ite_eq_right (by decide : ¬ (0 : Int) = -1)]
  apply Name.Coherent.Law.Basic.BitLaw.ofEquivalent
  exact (coherentAdd_respects _ _ _ _ (AxisAngle.quarter.unit_output _) (NamedEquivalent.refl _)).trans
    ((Arithmetic.Add.coherentAdd_comm _ _).trans translated.symm)

private def quarter_off_diagonal (z : Canonical) (nz : z ≠ 0) (strict : z.re ^ 2 ≠ z.im ^ 2) :
    ProductLaw imaginaryUnit z (by decide) nz := by
  if east : 0 < z.re then exact right_quarter z nz east strict
  else if axis : z.re = 0 then
    have eq : (⟨0, z.im⟩ : Canonical) = z := Basic.ext axis.symm rfl
    exact (ProductLaw.castLeft eq ((imaginary_pair 1 z.im (by decide) (fun h => nz (Basic.ext axis h))).comm)).comm
  else
    have west := (le_of_not_gt east).lt_of_ne axis
    have opp := right_quarter (-z) (Field.neg_ne_zero_direct nz)
      (show 0 < (-z).re from (by decide : (0 : Rational) = -0).trans_lt (Arithmetic.neg_lt_neg_direct west))
      (by rwa [Basic.neg_re, Basic.neg_im, neg_sq, neg_sq])
    have undo : realPoint (-1) * (-z) = z := by change (-1 : Canonical) * -z = z; ring1
    exact (ProductLaw.castLeft undo (opp.comm.scale_real_left (-1) (by decide))).comm

private def scale_quarter {z : Canonical} {nz : z ≠ 0} (law : ProductLaw imaginaryUnit z (by decide) nz)
    (k : Rational) (hk : k ≠ 0) : ProductLaw ⟨0, k⟩ z (fun h => hk (congrArg Basic.im h)) nz := by
  have scale : realPoint k * imaginaryUnit = (⟨0, k⟩ : Canonical) := by
    apply Basic.ext
    · change k * 0 - 0 * 1 = 0; ring1
    · change k * 1 + 0 * 0 = k; ring1
  exact ProductLaw.castLeft scale (law.scale_real_left k hk)

/-- A purely imaginary multiplier acts on every nonzero Gaussian rational with the signed ray correction.
The fixed comparison at one minus i resolves all four diagonal ties. -/
def imaginary_mul
    (k : Rational) (hk : k ≠ 0) (z : Canonical) (nz : z ≠ 0) :
    ProductLaw ⟨0, k⟩ z (fun h => hk (congrArg Basic.im h)) nz := by
  if strict : z.re ^ 2 ≠ z.im ^ 2 then exact scale_quarter (quarter_off_diagonal z nz strict) k hk
  else
    have ties := Purelib.Algebra.Squares.Equality.eq_or_eq_neg_of_sq_eq_sq (Decidable.of_not_not strict)
    have hx : z.re ≠ 0 := by
      intro zero
      apply nz
      apply Basic.ext zero
      rcases ties with same | opposite
      · exact same.symm.trans zero
      · exact (neg_neg z.im).symm.trans ((congrArg Neg.neg (opposite.symm.trans zero)).trans (by decide))
    apply scale_quarter _ k hk
    if upper : z.re = z.im then
      have twice := ProductLaw.assoc_right (quarter_product true true)
        (of_real_left (u := imaginaryUnit * imaginaryUnit) (by decide) (v := (⟨1, -1⟩ : Canonical)) (by decide)
          (by decide)) diagonalQuarter
      have shift : realPoint z.re * (imaginaryUnit * (⟨1, -1⟩ : Canonical)) = z := by
        rw [show imaginaryUnit * (⟨1, -1⟩ : Canonical) = ⟨1, 1⟩ by decide]
        apply Basic.ext
        · change z.re * 1 - 0 * 1 = z.re; ring1
        · change z.re * 1 + 0 * 1 = z.im; rw [upper]; ring1
      exact (ProductLaw.castLeft shift (twice.comm.scale_real_left z.re hx)).comm
    else
      have opposite := ties.resolve_left upper
      have shift : realPoint z.re * (⟨1, -1⟩ : Canonical) = z := by
        apply Basic.ext
        · change z.re * 1 - 0 * (-1) = z.re; ring1
        · change z.re * (-1) + 0 * 1 = z.im; rw [opposite]; ring1
      exact (ProductLaw.castLeft shift (diagonalQuarter.comm.scale_real_left z.re hx)).comm

/-- An axis factor acts on every nonzero Gaussian rational with the exact signed ray correction. -/
def of_axis_left {u v : Canonical} (hu : u ≠ 0) (hv : v ≠ 0) (axis : u.OnAxis) : ProductLaw u v hu hv := by
  if real : u.im = 0 then exact of_real_left hu hv real
  else
    have eq : (⟨0, u.im⟩ : Canonical) = u := Basic.ext (axis.resolve_left real).symm rfl
    exact ProductLaw.castLeft eq (imaginary_mul u.im real v hv)

/-- Multiplying a certified factor by any nonzero coordinate-axis point preserves the signed product law. -/
def ProductLaw.mul_axis_left {u v k : Canonical} {hu : u ≠ 0} {hv : v ≠ 0} (law : ProductLaw u v hu hv)
    (hk : k ≠ 0) (axis : k.OnAxis) : ProductLaw (k * u) v (Canonical.mul_ne_zero hk hu) hv :=
  law.mul_left (of_axis_left hk hu axis) (of_axis_left hk (Canonical.mul_ne_zero hu hv) axis)

/-- Recover the signed product law on two original points from their two normalized unit-base slopes.
The positive radii and signed axes are taken from their original principal charts. -/
def of_slopes {u v : Canonical} (hu : u ≠ 0) (hv : v ≠ 0) :
    let a := coordinates u hu
    let b := coordinates v hv
    let nz (t : Rational) : (⟨1, t⟩ : Canonical) ≠ 0 :=
      fun h => (by decide : (1 : Rational) ≠ 0) (congrArg Basic.re h)
    ProductLaw ⟨1, a.slope⟩ ⟨1, b.slope⟩ (nz _) (nz _) → ProductLaw u v hu hv := by
  intro a b nz law
  have restore {z t : Canonical} (c : Coordinates z) {ht : t ≠ 0}
      (h : ProductLaw ⟨1, c.slope⟩ t (nz _) ht) (hz : z ≠ 0) : ProductLaw z t hz ht := by
    have axis : c.axis.unit.OnAxis := by cases c.axis <;> (first | exact Or.inl rfl | exact Or.inr rfl)
    have r : realPoint c.radius ≠ 0 := fun eq => c.positive.ne' (congrArg Basic.re eq)
    exact ProductLaw.castLeft c.point (h.mul_axis_left (Canonical.mul_ne_zero r c.axis.unit_ne_zero)
      (Canonical.OnAxis.mul (Or.inl rfl) axis))
  exact (restore b (restore a law hu).comm hv).comm

/-- When a nonzero Gaussian product lies on a coordinate axis, the two original factors obey the signed logarithm law.
A quarter-turn reduces an imaginary product to a real one. -/
def of_axis_product {u v : Canonical} (hu : u ≠ 0) (hv : v ≠ 0) (axis : (u * v).OnAxis) : ProductLaw u v hu hv := by
  if real : (u * v).im = 0 then exact of_real_product hu hv real
  else
    let t := imaginaryUnit * u
    have ht : t ≠ 0 := Canonical.mul_ne_zero (by decide) hu
    have horizontal : (t * v).im = 0 := by
      change ((imaginaryUnit * u) * v).im = 0
      rw [Basic.mul_assoc, rotated_imag]
      exact axis.resolve_left real
    have undo : (⟨0, -1⟩ : Canonical) * t = u := by
      change (⟨0, -1⟩ : Canonical) * (imaginaryUnit * u) = u
      rw [← Basic.mul_assoc, show (⟨0, -1⟩ : Canonical) * imaginaryUnit = 1 by decide, Basic.one_mul]
    exact ProductLaw.castLeft undo ((of_real_product ht hv horizontal).mul_left
      (imaginary_mul (-1) (by decide) t ht)
      ((of_real_left (Canonical.mul_ne_zero ht hv) (by decide : (⟨0, -1⟩ : Canonical) ≠ 0) horizontal).comm))

end Purelib.Topology.Chern.Analytic.PrincipalLogarithm
