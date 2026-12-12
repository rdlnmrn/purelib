module

public import Purelib.Roots.Power.MeshCoords.Evaluation.Probes.Footprints
public import Purelib.Curves.Hyperelliptic.Readings.PrimitiveTriangleEnergy.Triangle
import Purelib.Data.Rat.List.Minimum
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic

/-! # One protected radius for the original probe bank -/

namespace Purelib.Roots.Power.Frame.Preparation.Region.Budget.Mesh.Coordinates.ProbeQueries.Footprints

open Purelib
open Purelib.Data
open Purelib.Data.List.OfFn.Basic (mem_ofFn)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.List.Minimum (positiveMinimum positiveMinimum_pos positiveMinimum_le_of_mem)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate (DensePrimitive)
open Purelib.Curves.Hyperelliptic.Readings.PrimitiveTriangleEnergy (PreparedTriangle triangleStep triangleStep_bounds)

variable {polynomial : Geometry.ClearPath.GaussianPolynomial} {ambient : Box}
  {degree : Nat.Positive.RootDegree} {cell : Geometry.Grid.ClearGrid.Cell polynomial ambient}
  {clearance : Purelib.Polynomial.Clearance.Box.Region.RegionClearance polynomial cell.box}
  {budget : Budget cell clearance degree} {mesh : Mesh budget} {coordinates : Coordinates mesh}
  {count : Nat} {probes : ProbeQueries mesh coordinates count} {cap : Rational}

/-- Pay a common positive radius from the original protected squares before reading any coefficients.

The finite minima use the retained probe then physical sheet order.
The unit cap gives a positive default on empty banks and no original
square or query is constructed again.
-/
public def prepareCommonRadius (footprints : probes.Footprints cap) :
    {radius : Rational // 0 < radius ∧
      ∀ probe sheet, radius ≤ ((footprints.get probe).get sheet).1.val} := by
  let radii (probe : Fin count) := List.ofFn fun sheet : Fin degree.value =>
    ((footprints.get probe).get sheet).1.val
  let row (probe : Fin count) := positiveMinimum (radii probe)
  let displayed := List.ofFn row
  have rowPositive (probe : Fin count) : 0 < row probe := by
    apply positiveMinimum_pos
    intro radius member
    obtain ⟨sheet, same⟩ := mem_ofFn.mp member
    exact ((footprints.get probe).get sheet).1.property.2.1.trans_eq same
  have positive : 0 < positiveMinimum displayed := by
    apply positiveMinimum_pos
    intro radius member
    obtain ⟨probe, same⟩ := mem_ofFn.mp member
    exact (rowPositive probe).trans_eq same
  exact ⟨positiveMinimum displayed, positive, fun probe sheet =>
    (positiveMinimum_le_of_mem (mem_ofFn.mpr ⟨probe, rfl⟩ : row probe ∈ displayed)).trans
      (positiveMinimum_le_of_mem (mem_ofFn.mpr ⟨sheet, rfl⟩ :
        ((footprints.get probe).get sheet).1.val ∈ radii probe))⟩

/-- The common radius, coefficient tolerance and remainder ceiling give a positive coordinate area. -/
@[expose] public def commonArea (radius remainder epsilon : Rational) : Rational :=
  triangleStep radius remainder (epsilon ^ 2 / 2) ^ 2 / 2

/-- The common area is strictly positive under the same three scalar conditions as the native triangle. -/
public theorem commonArea_positive {radius remainder epsilon : Rational} (radiusPositive : 0 < radius)
    (remainderNonnegative : 0 ≤ remainder) (epsilonPositive : 0 < epsilon) :
    0 < commonArea radius remainder epsilon := by
  have tolerancePositive : 0 < epsilon ^ 2 / 2 :=
    Field.div_pos_direct (Arithmetic.pow_pos_direct epsilonPositive 2) (by decide)
  have step := triangleStep_bounds radiusPositive remainderNonnegative tolerancePositive
  exact Field.div_pos_direct (Arithmetic.pow_pos_direct step.1 2) (by decide)

/-- The original triangle at any paid probe has at least the common area.

The paid triangle uses its own saved square radius and its own retained
remainder. Only those scalar bounds and its original step readback are
used to compare the two coordinate areas.
-/
public theorem commonArea_le {mixedPolynomial : CoefficientPolynomial} {box : Box}
    {primitive : DensePrimitive mixedPolynomial box} {center reading : Canonical}
    {probeRadius radius remainder epsilon : Rational}
    (saved : PreparedTriangle primitive center probeRadius epsilon reading)
    (radiusPositive : 0 < radius) (radiusBound : radius ≤ probeRadius)
    (remainderBound : primitive.remainderBound ≤ remainder) (epsilonPositive : 0 < epsilon) :
    commonArea radius remainder epsilon ≤ saved.step ^ 2 / 2 := by
  let tolerance := epsilon ^ 2 / 2
  have tolerancePositive : 0 < tolerance :=
    Field.div_pos_direct (Arithmetic.pow_pos_direct epsilonPositive 2) (by decide)
  have denominatorPositive : 0 < 1 + primitive.remainderBound :=
    Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide) primitive.remainderBound_nonnegative
  have denominatorOrder : 1 + primitive.remainderBound ≤ 1 + remainder :=
    Arithmetic.add_le_add_direct (Basic.le_refl _) remainderBound
  have quotients := Field.div_le_div_of_nonneg_left_direct tolerancePositive.le denominatorPositive denominatorOrder
  have step : triangleStep radius remainder tolerance ≤ saved.step :=
    (Basic.min_le_min (Basic.le_refl (1 : Rational)) (Basic.min_le_min radiusBound quotients)).trans_eq
      saved.1.property.symm
  have positive := (triangleStep_bounds radiusPositive
    (primitive.remainderBound_nonnegative.trans remainderBound) tolerancePositive).1
  exact Field.divide_mono (Arithmetic.pow_le_pow_direct positive.le step 2) (by decide)

end Purelib.Roots.Power.Frame.Preparation.Region.Budget.Mesh.Coordinates.ProbeQueries.Footprints
