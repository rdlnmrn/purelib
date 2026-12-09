module

public import Purelib.Curves.Superelliptic.Differentials.FaceProbes.Protected
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Norm.Sum.Indexed
import Purelib.Data.Gaussian.Power
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Field

/-! # Coefficient-independent ordinary probe bounds on a normalized coefficient family -/

namespace Purelib.Curves.Superelliptic.Curve

open Purelib
open Purelib.Algebra.FiniteSum.Fin
open Purelib.Data
open Purelib.Data.Fin
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_nonneg)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational (Box)
open Purelib.LinearAlgebra.Gaussian
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector NonzeroGaussianVector)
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

/-- The positive lower scale of a retained probe matrix on coefficient vectors of quadrance at least one. -/
@[expose] public def ordinaryProbeNormalizedLower
    (mesh : Mesh budget) (coordinates : Coordinates mesh) (bounds : Coordinates.Evaluations.Bounds mesh coordinates) :
    Rational :=
  ordinaryProbeInterpolationLower mesh coordinates bounds /
    (Family.total curve.differentialDimension (fun _ => degree.value - 1) : Rational) /
    (1 + bounds.radius ^ (degree.value - 1))

/-- A populated probe family and at least two sheets give a positive normalized lower independently of the vector. -/
public theorem ordinaryProbeNormalizedLower_pos (bounds : Coordinates.Evaluations.Bounds mesh coordinates)
    (nonempty : 0 < curve.differentialDimension) (multipleSheets : 1 < degree.value) :
    0 < ordinaryProbeNormalizedLower mesh coordinates bounds := by
  let firstProbe : Fin curve.differentialDimension := ⟨0, nonempty⟩
  let firstSheet : Fin (degree.value - 1) := ⟨0, Nat.sub_pos_of_lt multipleSheets⟩
  have widthPositive := Nat.zero_lt_of_lt
    (Family.encode curve.differentialDimension (fun _ => degree.value - 1) ⟨firstProbe, firstSheet⟩).isLt
  have radiusPositive : 0 < 1 + bounds.radius ^ (degree.value - 1) :=
    Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide) (Arithmetic.pow_nonneg_direct bounds.radius_nonnegative _)
  exact Field.div_pos_direct (Field.div_pos_direct (ordinaryProbeInterpolationLower_pos bounds)
    (Rat.Fraction.Cast.Order.natCast_pos_direct widthPositive)) radiusPositive

/-- Among the original paid probes some recipient of the normalized lower keeps its original protected square. -/
public theorem RowPolynomials.exists_normalized_protected_ordinaryProbe
    (rows : curve.RowPolynomials coefficients) (nonzero : NonzeroGaussianVector coefficients)
    (normalized : 1 ≤ Norm.vector coefficients) (queries : ProbeQueries mesh coordinates curve.differentialDimension)
    (bounds : Coordinates.Evaluations.Bounds mesh coordinates) (multipleSheets : 1 < degree.value)
    {cap : Rational} (footprints : queries.Footprints cap) {current : Nat}
    (payment : QueryAt.UniformPayment clearance current) (stage : Nat) (later : payment.selection.stage ≤ stage) :
    0 < ordinaryProbeNormalizedLower mesh coordinates bounds ∧
      ∃ (probe : Fin curve.differentialDimension) (sheet : Fin (degree.value - 1)),
        let physicalSheet := Fin.castLE (Nat.sub_le degree.value 1) sheet
        let footprint := (footprints.get probe).get physicalSheet
        footprint.2.val.Refines (coordinates.leaf mesh (Coordinates.firstRow mesh coordinates)).1.val ∧
          ordinaryProbeNormalizedLower mesh coordinates bounds ≤
            normSq (rows.ordinaryProbeReciprocalReading queries probe physicalSheet stage) := by
  let width := Family.total curve.differentialDimension (fun _ => degree.value - 1)
  let firstSheet : Fin (degree.value - 1) := ⟨0, Nat.sub_pos_of_lt multipleSheets⟩
  have widthPositive : 0 < width := Nat.zero_lt_of_lt
    (Family.encode curve.differentialDimension (fun _ => degree.value - 1) ⟨nonzero.index, firstSheet⟩).isLt
  have castPositive := Rat.Fraction.Cast.Order.natCast_pos_direct widthPositive
  have scalePositive := ordinaryProbeInterpolationLower_pos bounds
  have radiusPositive : 0 < 1 + bounds.radius ^ (degree.value - 1) :=
    Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide) (Arithmetic.pow_nonneg_direct bounds.radius_nonnegative _)
  have observed := rows.exists_large_protected_ordinaryProbe nonzero queries bounds multipleSheets
    footprints payment stage later
  have scale := (Rat.Fraction.Field.mul_one_direct _).symm.trans_le
    (Arithmetic.mul_le_mul_of_nonneg_left_direct normalized scalePositive.le)
  have compared : ordinaryProbeNormalizedLower mesh coordinates bounds ≤
      ordinaryProbeReciprocalLower mesh coordinates bounds coefficients :=
    Field.divide_mono (Field.divide_mono scale castPositive) radiusPositive
  refine ⟨ordinaryProbeNormalizedLower_pos bounds (Nat.zero_lt_of_lt nonzero.index.isLt) multipleSheets, ?_⟩
  obtain ⟨probe, sheet, inside, large⟩ := observed.2
  exact ⟨probe, sheet, inside, compared.trans large⟩

/-- One original denominator row's value ceiling for coefficients of quadrance at most two. -/
private def normalizedRowBound (curve : Curve degree.value DegreeShape) (box : Box)
    (row : Fin (degree.value - 1)) : Rational :=
  (curve.differentialCount (row.val + 1) : Rational) *
    sumFin (fun index : Fin (curve.differentialCount (row.val + 1)) => 2 * box.normSqBound ^ index.val)

/-- The finite row bound uses exactly the original denominators and their original basis coordinates. -/
private theorem normalized_row_norm_le (rows : curve.RowPolynomials coefficients) (box : Box)
    (unit : ∀ index, normSq (coefficients index) ≤ 2) (row : Fin (degree.value - 1))
    (point : Canonical) (inside : box.Contains point) :
    normSq ((rows.val row).eval point) ≤ normalizedRowBound curve box row := by
  let terms (index : Fin (curve.differentialCount (row.val + 1))) :=
    coefficients (Differential.ofFamily curve row index).index * point ^ index.val
  have each (index : Fin (curve.differentialCount (row.val + 1))) :
      normSq (terms index) ≤ 2 * box.normSqBound ^ index.val := by
    have power := (Gaussian.Power.normSq_pow point index.val).trans_le
      (Arithmetic.pow_le_pow_direct (normSq_nonneg _) (box.normSq_le_normSqBound inside) index.val)
    exact (Gaussian.Norm.Basic.normSq_mul _ _).trans_le
      (Arithmetic.mul_le_mul_direct (unit (Differential.ofFamily curve row index).index) power
        (normSq_nonneg _) (by decide))
  have read := (congrArg (fun polynomial : CoefficientPolynomial => polynomial.eval point) (rows.row_eq row)).trans
    (curve.rowPolynomial_eval coefficients row point)
  exact (congrArg normSq read).trans_le
    (Gaussian.Norm.Sum.Indexed.normSq_sumFin_le_count_mul_sumFin terms _ each)

/-- One coefficient-independent upper bound for the actual full reciprocal reading at any original probe. -/
public def ordinaryProbeNormalizedUpper (curve : Curve degree.value DegreeShape)
    (box : Box) (rootFloor : Rational) : Rational :=
  (degree.value - 1 : Nat) *
    sumFin (fun row : Fin (degree.value - 1) =>
      normalizedRowBound curve box row * rootFloor⁻¹ ^ (row.val + 1))

/-- Every original normalized observation above the shared denominator floor obeys the same upper bound.

The base point is the retained native first-leaf query. Its original
physical sheet pays the same cell denominator floor used by the lower
bound. Every original basis coefficient and denominator remains in the sum.
-/
public theorem RowPolynomials.ordinaryProbeReciprocalReading_le_normalizedUpper
    (rows : curve.RowPolynomials coefficients) (unit : ∀ index, normSq (coefficients index) ≤ 2)
    (queries : ProbeQueries mesh coordinates curve.differentialDimension)
    (probe : Fin curve.differentialDimension) (sheet : Fin degree.value) {current : Nat}
    (payment : QueryAt.UniformPayment clearance current) (stage : Nat) (later : payment.selection.stage ≤ stage) :
    normSq (rows.ordinaryProbeReciprocalReading queries probe sheet stage) ≤
      ordinaryProbeNormalizedUpper curve cell.box payment.lower := by
  let query := queries.get probe sheet
  let point := query.input.sample 0
  let root := query.geometric.sample stage
  have inside := budget.leaf_contains (coordinates.leaf mesh (Coordinates.firstRow mesh coordinates)).1.property
    (query.input_inside 0)
  have floor := payment.query_lower query stage later
  have positive := payment.lower_positive.trans_le floor
  have nonzero : root ≠ 0 := by
    intro zero
    exact (lt_irrefl 0 (positive.trans_eq ((congrArg normSq zero).trans Gaussian.Norm.Basic.normSq_zero))).elim
  have inverseEq : normSq root⁻¹ = (normSq root)⁻¹ := by
    simpa only [Gaussian.Norm.Basic.normSq_eq_canonical] using Gaussian.Basic.Canonical.normSq_inv root nonzero
  have inverse := inverseEq.trans_le (Field.inv_le_inv_of_pos_direct payment.lower_positive floor)
  let terms (row : Fin (degree.value - 1)) := (rows.val row).eval point * root⁻¹ ^ (row.val + 1)
  have each (row : Fin (degree.value - 1)) :
      normSq (terms row) ≤ normalizedRowBound curve cell.box row * payment.lower⁻¹ ^ (row.val + 1) := by
    have rowBound := normalized_row_norm_le rows cell.box unit row point inside
    have power := (Gaussian.Power.normSq_pow root⁻¹ (row.val + 1)).trans_le
      (Arithmetic.pow_le_pow_direct (normSq_nonneg _) inverse _)
    exact (Gaussian.Norm.Basic.normSq_mul _ _).trans_le
      (Arithmetic.mul_le_mul_direct rowBound power (normSq_nonneg _)
        ((normSq_nonneg _).trans rowBound))
  exact Gaussian.Norm.Sum.Indexed.normSq_sumFin_le_count_mul_sumFin terms _ each

/-- Choose one positive energy tolerance before reading any normalized coefficient or probe.

The original source box and paid root floor determine the finite upper
ceiling. The same epsilon pays the native triangle's energy margin at
every reading below that ceiling.
-/
public def prepareNormalizedProbeEpsilon (mesh : Mesh budget) (coordinates : Coordinates mesh)
    (bounds : Coordinates.Evaluations.Bounds mesh coordinates)
    {current : Nat} (payment : QueryAt.UniformPayment clearance current)
    (lowerPositive : 0 < ordinaryProbeNormalizedLower mesh coordinates bounds) :
    {epsilon : Rational // 0 < epsilon ∧ epsilon ≤ 1 ∧
      ∀ reading : Canonical, normSq reading ≤ ordinaryProbeNormalizedUpper curve cell.box payment.lower →
        epsilon * (2 * normSq reading + 3) < ordinaryProbeNormalizedLower mesh coordinates bounds / 4} := by
  let upper := max 0 (ordinaryProbeNormalizedUpper curve cell.box payment.lower)
  let cost := 2 * upper + 3
  let target := ordinaryProbeNormalizedLower mesh coordinates bounds / 4
  let epsilon := min 1 (target / (cost + 1))
  have upperNonnegative : 0 ≤ upper := Basic.le_max_left _ _
  have costNonnegative : 0 ≤ cost :=
    (Arithmetic.add_pos_of_nonneg_of_pos_direct (Arithmetic.mul_nonneg_direct (by decide) upperNonnegative)
      (by decide : (0 : Rational) < 3)).le
  have targetPositive : 0 < target := Field.div_pos_direct lowerPositive (by decide)
  have denominatorPositive : 0 < cost + 1 :=
    Arithmetic.add_pos_of_nonneg_of_pos_direct costNonnegative (by decide)
  have epsilonPositive : 0 < epsilon := Basic.lt_min (by decide)
    (Field.div_pos_direct targetPositive denominatorPositive)
  refine ⟨epsilon, epsilonPositive, Basic.min_le_left _ _, ?_⟩
  intro reading bounded
  have bound := bounded.trans (Basic.le_max_right (0 : Rational) _)
  have factors : 2 * normSq reading + 3 ≤ cost :=
    Arithmetic.add_le_add_right_direct (Arithmetic.mul_le_mul_of_nonneg_left_direct bound (by decide)) 3
  exact (Arithmetic.mul_le_mul_of_nonneg_left_direct factors epsilonPositive.le).trans_lt
    ((Rat.Fraction.Field.mul_comm epsilon cost).trans_lt (Field.mul_min_one_div_lt costNonnegative targetPositive))

end Purelib.Curves.Superelliptic.Curve
