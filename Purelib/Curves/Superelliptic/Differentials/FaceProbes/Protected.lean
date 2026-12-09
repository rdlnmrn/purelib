module

public import Purelib.Curves.Superelliptic.Differentials.FaceProbes.Interpolation
public import Purelib.RootIsolation.Power.MeshCoords.Evaluation.Probes.Footprints
import Purelib.RootIsolation.Power.MeshCoords.Evaluation.Probes.Bounds
public import Purelib.RootIsolation.Power.MeshCoords.Value
import Purelib.Curves.Superelliptic.Differentials.Polynomial.Variation
import Purelib.LinearAlgebra.Matrix.Inverse.ActionPivot
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Fin.Family
import Purelib.Data.Gaussian.Power
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Protected reciprocal readings of the original ordinary probes -/

namespace Purelib.Curves.Superelliptic.Curve

open Purelib
open Purelib.Algebra.FiniteSum.Fin
open Purelib.Data
open Purelib.Data.Fin
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_nonneg normSq_pos)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Geometry.Rational (Box)
open Purelib.LinearAlgebra.Gaussian
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector NonzeroGaussianVector)
open Purelib.LinearAlgebra.Matrix.Inverse.ActionPivot (exists_entry_ge_mean)
open Purelib.Polynomial
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation.Power.Frame.Preparation
open Region.Budget
open Region.Budget.Mesh
open Region.Budget.Mesh.Coordinates (ProbeQueries QueryAt)

variable {degree : Nat.Positive.RootDegree} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve degree.value DegreeShape} {coefficients : GaussianVector curve.differentialDimension}
  {baseAmbient : Box} {cell : Geometry.Grid.ClearGrid.Cell curve.polynomial baseAmbient}
  {clearance : Clearance.Box.Region.RegionClearance curve.polynomial cell.box}
  {budget : Region.Budget cell clearance degree} {mesh : Mesh budget} {coordinates : Coordinates mesh}

/-- Read the original mixed coefficient at one retained probe and physical sheet.

The fixed base center comes from the original query's stage-zero input.
The reciprocal uses the very same saved geometric program as the
corresponding matrix observation, at its supplied observation stage.
-/
@[expose] public def RowPolynomials.ordinaryProbeReciprocalReading
    (rows : curve.RowPolynomials coefficients) (queries : ProbeQueries mesh coordinates curve.differentialDimension)
    (probe : Fin curve.differentialDimension) (sheet : Fin degree.value) (stage : Nat) : Canonical :=
  let query := queries.get probe sheet
  let point := query.input.sample 0
  let inverse := (query.geometric.sample stage)⁻¹
  sumFin fun row => (rows.val row).eval point * inverse ^ (row.val + 1)

/-- One matrix coordinate is bounded by the same original probe's reciprocal quadrance times the radius power. -/
private theorem RowPolynomials.ordinaryProbe_reciprocal_bound
    (rows : curve.RowPolynomials coefficients) (queries : ProbeQueries mesh coordinates curve.differentialDimension)
    (bounds : Coordinates.Evaluations.Bounds mesh coordinates) (probe : Fin curve.differentialDimension)
    (sheet : Fin (degree.value - 1)) {current : Nat} (payment : QueryAt.UniformPayment clearance current)
    (stage : Nat) (later : payment.selection.stage ≤ stage) :
    normSq ((ordinaryProbeMatrix queries stage).apply coefficients
      (Family.encode curve.differentialDimension (fun _ => degree.value - 1) ⟨probe, sheet⟩)) ≤
      normSq (rows.ordinaryProbeReciprocalReading queries probe (Fin.castLE (Nat.sub_le _ _) sheet) stage) *
        (1 + bounds.radius ^ (degree.value - 1)) := by
  let physicalSheet := Fin.castLE (Nat.sub_le degree.value 1) sheet
  let query := queries.get probe physicalSheet
  let root := query.geometric.sample stage
  let reading := rows.ordinaryProbeReciprocalReading queries probe physicalSheet stage
  have rootPositive := payment.lower_positive.trans_le (payment.query_lower query stage later)
  have nonzero : root ≠ 0 := by
    intro zero
    exact (lt_irrefl 0 (rootPositive.trans_eq ((congrArg normSq zero).trans Gaussian.Norm.Basic.normSq_zero))).elim
  have sameInput := (queries.input_sample probe physicalSheet stage).trans
    (queries.input_sample probe physicalSheet 0).symm
  have baseRead := congrArg (fun point => (curve.clearedPolynomial coefficients rows point).eval root) sameInput
  have cleared := (rows.ordinaryProbeMatrix_apply queries stage probe sheet).trans
    (baseRead.trans (rows.cleared_eq_reciprocal (query.input.sample 0) root nonzero))
  have power := (Gaussian.Power.normSq_pow root (degree.value - 1)).trans_le
    (pow_le_pow_direct (normSq_nonneg root) (queries.sample_radius bounds probe physicalSheet stage) _)
  have enlarged := (show bounds.radius ^ (degree.value - 1) = 0 + bounds.radius ^ (degree.value - 1) by ring1).trans_le
    (add_le_add_right_direct (by decide : (0 : Rational) ≤ 1) _)
  exact ((congrArg normSq cleared).trans (Gaussian.Norm.Basic.normSq_mul reading _)).trans_le
    (mul_le_mul_of_nonneg_left_direct (power.trans enlarged) (normSq_nonneg reading))

/-- The positive reciprocal lower price uses the original rectangular coordinate count and the common sheet radius. -/
@[expose] public def ordinaryProbeReciprocalLower
    (mesh : Mesh budget) (coordinates : Coordinates mesh) (bounds : Coordinates.Evaluations.Bounds mesh coordinates)
    (coefficients : GaussianVector curve.differentialDimension) : Rational :=
  ordinaryProbeInterpolationLower mesh coordinates bounds * Norm.vector coefficients /
    (Family.total curve.differentialDimension (fun _ => degree.value - 1) : Rational) /
    (1 + bounds.radius ^ (degree.value - 1))

/-- At a common paid stage some original probe has the reciprocal lower bound on its retained protected footprint.

The finite mean witness is decoded in the original rectangular order.
The returned physical sheet is the original early sheet, its probe
square is the already prepared bank entry, and the denominator safety
uses the original cell-wide paid floor for the very same geometric query.
-/
public theorem RowPolynomials.exists_large_protected_ordinaryProbe
    (rows : curve.RowPolynomials coefficients) (nonzero : NonzeroGaussianVector coefficients)
    (queries : ProbeQueries mesh coordinates curve.differentialDimension)
    (bounds : Coordinates.Evaluations.Bounds mesh coordinates) (multipleSheets : 1 < degree.value)
    {cap : Rational} (footprints : queries.Footprints cap) {current : Nat}
    (payment : QueryAt.UniformPayment clearance current) (stage : Nat) (later : payment.selection.stage ≤ stage) :
    0 < ordinaryProbeReciprocalLower mesh coordinates bounds coefficients ∧
      ∃ (probe : Fin curve.differentialDimension) (sheet : Fin (degree.value - 1)),
        let physicalSheet := Fin.castLE (Nat.sub_le degree.value 1) sheet
        let footprint := (footprints.get probe).get physicalSheet
        footprint.2.val.Refines (coordinates.leaf mesh (Coordinates.firstRow mesh coordinates)).1.val ∧
          ordinaryProbeReciprocalLower mesh coordinates bounds coefficients ≤
            normSq (rows.ordinaryProbeReciprocalReading queries probe physicalSheet stage) := by
  let width := Family.total curve.differentialDimension (fun _ => degree.value - 1)
  let firstSheet : Fin (degree.value - 1) := ⟨0, Nat.sub_pos_of_lt multipleSheets⟩
  have widthPositive : 0 < width := Nat.zero_lt_of_lt
    (Family.encode curve.differentialDimension (fun _ => degree.value - 1) ⟨nonzero.index, firstSheet⟩).isLt
  have radiusPositive : 0 < 1 + bounds.radius ^ (degree.value - 1) :=
    add_pos_of_pos_of_nonneg_direct (by decide) (pow_nonneg_direct bounds.radius_nonnegative _)
  let lower := ordinaryProbeInterpolationLower mesh coordinates bounds * Norm.vector coefficients
  have lowerPositive : 0 < lower := mul_pos_direct (ordinaryProbeInterpolationLower_pos bounds)
    ((normSq_pos nonzero.coefficient_nonzero).trans_le (Norm.coordinate_le_vector coefficients nonzero.index))
  refine ⟨Rat.Fraction.Order.Field.div_pos_direct
    (Rat.Fraction.Order.Field.div_pos_direct lowerPositive (Rat.Fraction.Cast.Order.natCast_pos_direct widthPositive))
      radiusPositive, ?_⟩
  have mean {count : Nat} (values : Fin count → Rational) (positive : 0 < count) (bounded : lower ≤ sumFin values) :
      ∃ index, lower / (count : Rational) ≤ values index := by
    cases count with
    | zero => exact (Nat.lt_irrefl _ positive).elim
    | succ count => exact exists_entry_ge_mean values lower bounded
  have coercive := ordinaryProbeMatrix_uniform queries bounds stage rows
  obtain ⟨index, large⟩ := mean (fun index : Fin width => normSq ((ordinaryProbeMatrix queries stage).apply
    coefficients index)) widthPositive coercive
  let coordinate := Family.decode curve.differentialDimension (fun _ => degree.value - 1) index
  have ordered := Family.encode_decode curve.differentialDimension (fun _ => degree.value - 1) index
  have paid := (congrArg (fun index => normSq ((ordinaryProbeMatrix queries stage).apply coefficients index))
    ordered).symm.trans_le
      (rows.ordinaryProbe_reciprocal_bound queries bounds coordinate.1 coordinate.2 payment stage later)
  exact ⟨coordinate.1, coordinate.2, ((footprints.get coordinate.1).get _).refines_leaf,
    (Rat.Fraction.Order.Field.div_le_iff_pos radiusPositive).mpr (large.trans paid)⟩

end Purelib.Curves.Superelliptic.Curve
