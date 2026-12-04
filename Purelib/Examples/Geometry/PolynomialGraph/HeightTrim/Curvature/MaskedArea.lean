module

public import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Curvature
public import Purelib.Data.Rat.Interval.Basic
import Purelib.Data.Rat.Interval.Arithmetic
import Purelib.Tactic.Ring

/-! # Original masked area with a separately paid trim uncertainty -/

namespace Purelib.Examples.Geometry.PolynomialGraph.HeightTrim

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Interval.Arithmetic (constant add add_contains)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

/-- The signed curvature multiplied by the exact original height trim indicator.

The same original polynomial graph coefficient is read at every selected
tag. A tag rejected by the actual ambient half-height condition contributes zero.
-/
@[expose] public def maskedCurvature (grid : Quadrature) (point : Canonical) : Rational :=
  if fiber point.im point.re ≤ 1 / 2 then curvatureSource grid point else 0

/-- Masking preserves the original whole-chart signed curvature ceiling. -/
public theorem maskedCurvature_bounds (grid : Quadrature) (point : Canonical)
    (inside : Box.unit.Contains point) :
    -(curvatureCeiling grid).val ≤ maskedCurvature grid point ∧
      maskedCurvature grid point ≤ (curvatureCeiling grid).val := by
  unfold maskedCurvature
  split
  · exact (curvatureCeiling grid).property.2 point inside
  · have positive := (curvatureCeiling grid).property.1
    exact ⟨(Arithmetic.neg_le_neg_direct positive).trans_eq (by decide +kernel), positive⟩

namespace Slab

variable {depth : Nat} (saved : Slab unit depth)

/-- The selected mesh observes the exact original trim mask and curvature at its original tags. -/
@[expose] public def maskedAreaObservation (grid : Quadrature) (verticalDepth : Nat) (extra : Rational) :
    Observation (coverMesh Box.unit (saved.enclosures verticalDepth) extra) (maskedCurvature grid) :=
  (coverMesh Box.unit (saved.enclosures verticalDepth) extra).observe (maskedCurvature grid)

/-- Compute the retained clear masked area at the same original mesh tags, omitting only cover leaves. -/
public def maskedAreaCore (grid : Quadrature) (verticalDepth : Nat) (extra : Rational) : Rational :=
  let observation := saved.maskedAreaObservation grid verticalDepth extra
  ((observation.partitionCover id (saved.enclosures verticalDepth)).2.map Sample.weighted).sum

/-- Pay the entire geometric omission using the original two refinement widths and mesh request. -/
@[expose] public def maskedAreaAllowance (depth : Nat) (grid : Quadrature) (verticalDepth : Nat)
    (extra : Rational) : Rational :=
  ((1 / 2 : Rational) ^ depth + (1 / 2 : Rational) ^ verticalDepth + extra) * (curvatureCeiling grid).val

/-- The actual signed omitted masked area pays the separately computed original geometric budget. -/
public theorem maskedAreaOmission_bounds (grid : Quadrature) (verticalDepth : Nat)
    {extra : Rational} (positive : 0 < extra) :
    let original := saved.maskedAreaObservation grid verticalDepth extra;
    let omitted := original.total - saved.maskedAreaCore grid verticalDepth extra;
    -maskedAreaAllowance depth grid verticalDepth extra ≤ omitted ∧
      omitted ≤ maskedAreaAllowance depth grid verticalDepth extra := by
  let cover := saved.enclosures verticalDepth
  let ceiling := curvatureCeiling grid
  let observation := saved.maskedAreaObservation grid verticalDepth extra
  have splitTotal := observation.partitionCover_total id cover
  have selected : (observation.partitionCover id cover).1 = observation.boundarySamples cover := by
    rw [observation.partitionCover_original]
    rfl
  have original : observation.total - saved.maskedAreaCore grid verticalDepth extra =
      ((observation.boundarySamples cover).map Sample.weighted).sum := by
    rw [← splitTotal, selected]
    change _ + saved.maskedAreaCore grid verticalDepth extra -
      saved.maskedAreaCore grid verticalDepth extra = _
    ring1
  have covered := coverMesh_observation_weighted_bounds Box.unit cover positive ceiling.property.1
    (maskedCurvature grid) (maskedCurvature_bounds grid)
  have area := saved.enclosures_area verticalDepth
  rw [show unit.width = 1 by decide +kernel] at area
  simp only [mul_one] at area
  have scaled := Arithmetic.mul_le_mul_of_nonneg_right_direct
    (Arithmetic.add_le_add_right_direct area extra) ceiling.property.1
  change -maskedAreaAllowance depth grid verticalDepth extra ≤ _ ∧
    _ ≤ maskedAreaAllowance depth grid verticalDepth extra
  rw [original]
  exact ⟨(Arithmetic.neg_le_neg_direct scaled).trans covered.1, covered.2.trans scaled⟩

/-- The signed allowance is nonnegative at every positive valid mesh request. -/
public theorem maskedAreaAllowance_nonnegative (depth : Nat) (grid : Quadrature) (verticalDepth : Nat)
    {extra : Rational} (positive : 0 < extra) :
    0 ≤ maskedAreaAllowance depth grid verticalDepth extra := by
  apply Arithmetic.mul_nonneg_direct _ (curvatureCeiling grid).property.1
  have halfPositive : (0 : Rational) < 1 / 2 := by decide +kernel
  exact (show (0 : Rational) = 0 + 0 + 0 by decide +kernel).trans_le
    (Arithmetic.add_le_add_direct
      (Arithmetic.add_le_add_direct (Arithmetic.pow_pos_direct halfPositive depth).le
        (Arithmetic.pow_pos_direct halfPositive verticalDepth).le) positive.le)

/-- The signed allowance encloses both possible signs of the original area omission. -/
private def maskedAreaOmissionRange (depth : Nat) (grid : Quadrature) (verticalDepth : Nat)
    {extra : Rational} (positive : 0 < extra) : Bounds :=
  let allowance := maskedAreaAllowance depth grid verticalDepth extra
  have nonnegative := maskedAreaAllowance_nonnegative depth grid verticalDepth positive
  ⟨-allowance, allowance, ((Arithmetic.neg_le_neg_direct nonnegative).trans_eq (by decide +kernel)).trans
    nonnegative⟩

/-- Enclose the complete original finite masked reading while keeping the area cover allowance separate. -/
public def maskedAreaEnclosure (grid : Quadrature) (verticalDepth : Nat) {extra : Rational}
    (positive : 0 < extra) : Bounds :=
  add (constant (saved.maskedAreaCore grid verticalDepth extra))
    (maskedAreaOmissionRange depth grid verticalDepth positive)

/-- The full retained observation of the trimmed chart lies in its paid signed masked interval. -/
public theorem maskedAreaEnclosure_contains (grid : Quadrature) (verticalDepth : Nat) {extra : Rational}
    (positive : 0 < extra) :
    (saved.maskedAreaEnclosure grid verticalDepth positive).Contains
      (saved.maskedAreaObservation grid verticalDepth extra).total := by
  let core := saved.maskedAreaCore grid verticalDepth extra
  let total := (saved.maskedAreaObservation grid verticalDepth extra).total
  have omission : (maskedAreaOmissionRange depth grid verticalDepth positive).Contains (total - core) :=
    saved.maskedAreaOmission_bounds grid verticalDepth positive
  have sum := add_contains (constant core) (maskedAreaOmissionRange depth grid verticalDepth positive)
    (first := core) ⟨le_rfl, le_rfl⟩ omission
  have identity (a b : Rational) : a + (b - a) = b := by ring1
  rw [identity] at sum
  exact sum

end Slab

end Purelib.Examples.Geometry.PolynomialGraph.HeightTrim
