module

import Purelib.Geometry.Projective.Chordal.Affine
import Purelib.Geometry.Projective.Chordal.Probe.Omega
import Purelib.Geometry.Projective.Line.Hermitian
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Geometry.Projective.Chordal.Equivalence
public import Purelib.Geometry.Projective.Chordal.Basic
import Purelib.Geometry.Projective.Line.Matrix
import Purelib.Geometry.Projective.Line.Gaussian
import Purelib.Geometry.Projective.Line.Basic
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Algebra.Field.ExplicitField
import Purelib.Tactic.Ring

/-! Exact chordal transport and affine distance readback under reciprocal inversion. -/

namespace Purelib.Geometry.Projective.Chordal.Reciprocal

open Line Data Data.Rat Data.Gaussian.Norm.Basic
open Data.Gaussian.Basic (Canonical)
open Fraction.Order
open Algebra.Field (ExplicitField)

/-- A closed ball about infinity tests the two homogeneous quadrances by cross multiplication.
The equivalence includes every valid rescaling and the terminal point itself. -/
public theorem exterior_iff {x : GaussianLine} (valid : Line.Gaussian.Proj.HasNonzeroCoordinate x)
    {radiusSq : Fraction.Rational} (radius : 0 ≤ radiusSq) :
    Basic.chordalSq x Proj.omega ≤ 1 / (1 + radiusSq) ↔ radiusSq * normSq x.q ≤ normSq x.p := by
  have positive := Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide : (0 : Fraction.Rational) < 1)
    radius
  have weight := Line.Hermitian.Proj.weight_pos valid
  change Probe.chordalOmegaProbe x ≤ _ ↔ _
  rw [Probe.chordalSq_omega_eq_weight]
  apply (Fraction.Order.Field.div_le_iff_pos weight).trans
  have factor : 1 / (1 + radiusSq) * Line.Hermitian.Proj.weight x =
      Line.Hermitian.Proj.weight x / (1 + radiusSq) := by
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  rw [factor]
  apply (Fraction.Order.Field.le_div_iff_pos positive).trans
  change normSq x.q * (1 + radiusSq) ≤ normSq x.p + normSq x.q ↔ _
  rw [show normSq x.q * (1 + radiusSq) = radiusSq * normSq x.q + normSq x.q by ring1]
  exact ⟨Arithmetic.le_of_add_le_add_right_direct, fun h =>
    Arithmetic.add_le_add_right_direct h _⟩

/-- A valid representative belongs to a positive exterior disk precisely when it has a finite reciprocal
reading in the corresponding closed disk. This includes infinity, whose reciprocal reading is zero. -/
public theorem exterior_iff_reciprocal {x : GaussianLine} (valid : Line.Gaussian.Proj.HasNonzeroCoordinate x)
    {radiusSq : Fraction.Rational} (radius : 0 < radiusSq) :
    Basic.chordalSq x Proj.omega ≤ 1 / (1 + radiusSq) ↔ x.p ≠ 0 ∧ radiusSq * normSq (x.q / x.p) ≤ 1 := by
  apply (exterior_iff valid radius.le).trans
  have disk (nonzero : x.p ≠ 0) : radiusSq * normSq (x.q / x.p) ≤ 1 ↔ radiusSq * normSq x.q ≤ normSq x.p := by
    rw [Data.Gaussian.Field.normSq_div _ _ nonzero, ← _root_.mul_assoc, ← Fraction.Field.div_eq_mul_inv_direct]
    exact (Fraction.Order.Field.div_le_iff_pos (normSq_pos nonzero)).trans
      ⟨fun h => h.trans_eq (_root_.one_mul _), fun h => h.trans_eq (_root_.one_mul _).symm⟩
  constructor
  · intro cross
    have nonzero : x.p ≠ 0 := by
      intro zero
      have hq := valid.resolve_left (fun h => h zero)
      have pos := Arithmetic.mul_pos_direct radius (normSq_pos hq)
      rw [zero, normSq_zero] at cross
      exact pos.not_ge cross
    exact ⟨nonzero, (disk nonzero).mpr cross⟩
  · exact fun h => (disk h.1).mp h.2

/-- On a paid exterior neighborhood the swapped point has finite reading of squared norm at most the target. -/
public theorem reading_of_exterior {x : GaussianLine} (valid : Line.Gaussian.Proj.HasNonzeroCoordinate x)
    {radiusSq target : Fraction.Rational} (radius : 0 < radiusSq)
    (paid : 1 ≤ target * radiusSq) (outside : Basic.chordalSq x Proj.omega ≤ 1 / (1 + radiusSq)) :
    x.p ≠ 0 ∧ normSq (x.q / x.p) ≤ target := by
  have disk := (exterior_iff_reciprocal valid radius).mp outside
  exact ⟨disk.1, Arithmetic.le_of_mul_le_mul_right_direct
    ((_root_.mul_comm _ _).trans_le (disk.2.trans paid)) radius⟩

/-- Inverting both nonzero affine readings preserves their squared chordal distance. -/
public theorem affine_isometry {a b : Canonical} (ha : a ≠ 0) (hb : b ≠ 0) :
    Basic.chordalSq (Proj.affine a⁻¹) (Proj.affine b⁻¹) = Basic.chordalSq (Proj.affine a) (Proj.affine b) := by
  have chart (z : Canonical) (hz : z ≠ 0) : Matrix.act (Matrix.invert 1) (Proj.affine z) =
      Line.Gaussian.Proj.scale z (Proj.affine z⁻¹) := by
    rw [Matrix.act_invert_one]
    change Proj.mk 1 z = Proj.mk (z * z⁻¹) (z * 1)
    rw [ExplicitField.mul_inv_cancel z hz, Data.Gaussian.Basic.mul_one]
  have isometry := Basic.chordalSq_invert_one (Proj.affine a) (Proj.affine b)
  rwa [chart a ha, chart b hb, Equivalence.chordalSq_scale_left a ha,
    Equivalence.chordalSq_scale_right b hb] at isometry

/-- Reading chordal isometry back in the two affine charts gives the exact denominator-cleared displacement.

The weights at the two original endpoints determine the entire affine rescaling, including for coincident readings. -/
public theorem affine_displacement {a b : Canonical} (ha : a ≠ 0) (hb : b ≠ 0) :
    normSq (a⁻¹ - b⁻¹) * (normSq a * normSq b) = normSq (a - b) := by
  let weight (z : Canonical) := 1 + normSq z
  have readback (x y : Canonical) :
      Basic.chordalSq (Proj.affine x) (Proj.affine y) * (weight x * weight y) = normSq (x - y) := by
    have pos (z : Canonical) : 0 < weight z := Arithmetic.add_pos_of_pos_of_nonneg_direct
      (by decide : (0 : Fraction.Rational) < 1) (normSq_nonneg z)
    rw [Affine.chordalSq_affine]
    exact Fraction.Field.div_mul_cancel_of_ne _ _ (Arithmetic.mul_pos_direct (pos x) (pos y)).ne'
  have rescale (z : Canonical) (hz : z ≠ 0) : weight z⁻¹ * normSq z = weight z := by
    have unit : normSq z * normSq z⁻¹ = 1 := by
      rw [← normSq_mul, ExplicitField.mul_inv_cancel z hz, normSq_one]
    calc
      _ = normSq z + normSq z * normSq z⁻¹ := by dsimp only [weight]; ring1
      _ = _ := by rw [unit]; dsimp only [weight]; ring1
  rw [← readback a⁻¹ b⁻¹, affine_isometry ha hb, ← readback a b]
  calc
    _ = Basic.chordalSq (Proj.affine a) (Proj.affine b) *
        ((weight a⁻¹ * normSq a) * (weight b⁻¹ * normSq b)) := by ring1
    _ = _ := by rw [rescale a ha, rescale b hb]

/-- A lower quadrance for one endpoint and the exact quadrance of the other pay an inverse movement budget.
The two endpoint factors are those of chordal inversion, so no upper norm bound is required. -/
public theorem affine_displacement_le {a b : Canonical} (hb : b ≠ 0) {lower budget : Fraction.Rational}
    (positive : 0 < lower) (floor : lower ≤ normSq a)
    (paid : normSq (a - b) ≤ budget * (lower * normSq b)) : normSq (a⁻¹ - b⁻¹) ≤ budget := by
  have ha : a ≠ 0 := fun zero => (positive.trans_le floor).ne' (zero ▸ normSq_zero)
  apply Arithmetic.le_of_mul_le_mul_right_direct (c := lower * normSq b) _
    (Arithmetic.mul_pos_direct positive (normSq_pos hb))
  calc
    _ ≤ normSq (a⁻¹ - b⁻¹) * (normSq a * normSq b) :=
      Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Arithmetic.mul_le_mul_of_nonneg_right_direct floor (normSq_nonneg _)) (normSq_nonneg _)
    _ = _ := affine_displacement ha hb
    _ ≤ _ := paid

end Purelib.Geometry.Projective.Chordal.Reciprocal
