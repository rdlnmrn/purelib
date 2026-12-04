module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Curvature.Observation.Boundary
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.CurvatureObservation.SpatialFloor
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Integration.Partition.Interval.Reading
import Purelib.Tactic.Ring

/-! # Dropping original curvature cells with small period numerators

A single cofactor and frame value belongs to each retained spatial tag.
The original positive denominator floor pays a signed magnitude on the
entire auxiliary clock. A boundary edit sums the corresponding allowances
at the same original radial weights and full-turn normalization.
-/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift.CurvatureObservation

open Purelib.Data.Fin (divNat)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh (meetsCover)
open Purelib.Integration.Partition renaming Interval → Cell
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond
open Transversal (WeightedInput)

variable {box : Space.Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {index : Fin prepared.flat.faceCount} {weights : Fin 3 → Rational}
  {seed : FaceLift prepared index weights} {extraDepth : Nat} {quarter : QuarterPeriod.Quadrature}

namespace Sample

variable {first : DerivativeRanges equation (input.partition.leaves.get (divNat seed.cell))}
  {jet : PolynomialJet first} {row column : Cell}

/-- The cofactor and frame numerator at the original spatial tag, independent of the auxiliary clock. -/
public def periodNumerator (sample : Sample seed jet quarter extraDepth row column) : Rational :=
  (sample.periodInput 0).unweightedNumerator

/-- Reading any auxiliary time keeps the same original numerator. -/
public theorem periodInput_numerator_eq (sample : Sample seed jet quarter extraDepth row column)
    (auxiliary : Rational) : (sample.periodInput auxiliary).unweightedNumerator = sample.periodNumerator := by
  have same : sample.periodInput auxiliary = { sample.periodInput 0 with time := auxiliary } := by
    rw [sample.periodInput_eq auxiliary, sample.periodInput_eq 0,
      sample.crossing.weightedPeriodInput_eq, sample.crossing.weightedPeriodInput_eq]
  exact (congrArg WeightedInput.unweightedNumerator same).trans
    ((sample.periodInput 0).unweightedNumerator_setTime auxiliary)

/-- Read the actual signed integrand with its original cleared denominator and its fixed original numerator. -/
public theorem period_eq_quotient (sample : Sample seed jet quarter extraDepth row column)
    (auxiliary : Rational) :
    sample.period auxiliary = sample.periodNumerator / (sample.periodInput auxiliary).denominator := by
  let original := sample.periodInput auxiliary
  have actual : sample.period auxiliary =
      Transversal.periodDensity original.gradient original.transversal original.first original.second
        original.hessian original.time := by
    dsimp only [original]
    rw [sample.periodInput_eq, sample.crossing.weightedPeriodInput_eq]
    exact sample.period_eq auxiliary
  have regular := sample.periodInput_regular auxiliary
  exact actual.trans ((original.period_eq_quotient regular.1 regular.2).trans
    (congrArg (fun numerator => numerator / original.denominator) (sample.periodInput_numerator_eq auxiliary)))

/-- Compute a root-free magnitude for the original signed period read at this retained spatial tag. -/
public def periodMagnitude (sample : Sample seed jet quarter extraDepth row column) : Rational :=
  Fraction.abs sample.periodNumerator / seed.uniformPeriodDenominatorFloor

/-- The actual magnitude is bounded by any checked cofactor and squared frame ceilings. -/
public theorem periodMagnitude_le_of_cofactor (sample : Sample seed jet quarter extraDepth row column)
    {cofactor frameSq : Rational}
    (cofactorBound :
      let original := sample.periodInput 0
      Fraction.abs (Graph.pairing original.hessian.adjugate original.gradient original.gradient) ≤ cofactor)
    (frameBound :
      let original := sample.periodInput 0
      (Vector3.determinant original.first original.second original.transversal) ^ 2 ≤ frameSq) :
    sample.periodMagnitude ≤ cofactor * frameSq / seed.uniformPeriodDenominatorFloor := by
  let original := sample.periodInput 0
  let volume := Vector3.determinant original.first original.second original.transversal
  have volumeNonneg := Arithmetic.sq_nonneg_direct volume
  have cofactorNonneg := (Arithmetic.abs_nonneg_direct _).trans cofactorBound
  unfold periodMagnitude periodNumerator
  rw [WeightedInput.unweightedNumerator_eq, Bounds.Abs.abs_mul_direct, Bounds.Abs.abs_of_nonnegative volumeNonneg]
  exact Field.divide_mono (Arithmetic.mul_le_mul_direct cofactorBound frameBound volumeNonneg cofactorNonneg)
    seed.uniformPeriodDenominatorFloor_pos

/-- The one original cofactor magnitude bounds the actual integrand at every auxiliary time. -/
public theorem period_abs_le_periodMagnitude (sample : Sample seed jet quarter extraDepth row column)
    (refined : 0 < extraDepth) (auxiliary : Rational) :
    Fraction.abs (sample.period auxiliary) ≤ sample.periodMagnitude := by
  let divisor := (sample.periodInput auxiliary).denominator
  have positive := sample.periodInput_denominator_pos auxiliary
  rw [sample.period_eq_quotient]
  have magnitude : Fraction.abs (sample.periodNumerator / divisor) = Fraction.abs sample.periodNumerator / divisor := by
    rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct, Bounds.Abs.abs_mul_direct,
      Bounds.Abs.abs_of_nonnegative (Field.inv_pos_direct positive).le]
  rw [magnitude]
  exact Field.div_le_div_of_nonneg_left_direct (Arithmetic.abs_nonneg_direct _) seed.uniformPeriodDenominatorFloor_pos
    (sample.uniformPeriodDenominatorFloor_le refined auxiliary)

/-- The original quarter fold retains the pointwise magnitude since its weights have total mass one. -/
public theorem quarterRead_abs_le_periodMagnitude (sample : Sample seed jet quarter extraDepth row column)
    (refined : 0 < extraDepth) : Fraction.abs sample.quarterRead ≤ sample.periodMagnitude := by
  have bounds (cell : Cell) (_member : cell ∈ quarter.cells) :
      -sample.periodMagnitude ≤ sample.period cell.start ∧ sample.period cell.start ≤ sample.periodMagnitude := by
    have paid := sample.period_abs_le_periodMagnitude refined cell.start
    have lower := Arithmetic.neg_le_neg_direct ((Basic.le_max_right _ _).trans paid)
    exact ⟨lower.trans_eq (by ring1), (Basic.le_max_left _ _).trans paid⟩
  have sampled := quarter.chain.taggedReading_bounds quarter.ordered sample.period bounds
  rw [← sample.quarterRead_eq, show (1 : Rational) - 0 = 1 by decide +kernel,
    Fraction.Field.one_mul, Fraction.Field.one_mul] at sampled
  exact Basic.max_le sampled.2 ((Arithmetic.neg_le_neg_direct sampled.1).trans_eq (by ring1))

/-- A checked small numerator pays the supplied rational ceiling after division by the original floor. -/
public theorem quarterRead_abs_le_of_numerator (sample : Sample seed jet quarter extraDepth row column)
    (refined : 0 < extraDepth) {ceiling : Rational}
    (small : Fraction.abs sample.periodNumerator ≤ ceiling * seed.uniformPeriodDenominatorFloor) :
    Fraction.abs sample.quarterRead ≤ ceiling :=
  (sample.quarterRead_abs_le_periodMagnitude refined).trans
    ((Field.div_le_iff_pos seed.uniformPeriodDenominatorFloor_pos).mpr small)

end Sample

namespace Boundary

variable {spatialDepth : Nat} {original : CurvatureObservation seed spatialDepth extraDepth quarter}
  {cover : List Box}

/-- Discard the selected original cells with one computed numerator magnitude per hit.

Each hit uses its original spatial tag, its original positive denominator
floor and the same retained radial area. Clear cells keep their exact
original signed values.
-/
public def discardPeriod (original : CurvatureObservation seed spatialDepth extraDepth quarter) (cover : List Box)
    (refined : 0 < extraDepth) : Boundary original cover :=
  discardWithCeilings original cover (fun row column => ((original.samples.get row).get column).periodMagnitude)
    (fun row column _ => ((original.samples.get row).get column).quarterRead_abs_le_periodMagnitude refined)

/-- Every actual omitted occurrence has zero edited reading at its unchanged original row and column. -/
public theorem discardPeriod_reading_zero (refined : 0 < extraDepth) (row column : Fin original.cells.length)
    (hit : meetsCover (original.parameterBox row column) cover = true) :
    (((discardPeriod original cover refined).decisions.get row).get column).reading = 0 :=
  discardWithCeilings_reading_zero original cover _ _ row column hit

/-- The retained allowance is exactly the sum of the selected areas times the corresponding period magnitudes. -/
public theorem discardPeriod_magnitude_eq (refined : 0 < extraDepth) :
    let saved := discardPeriod original cover refined
    saved.residual.magnitude = original.sumGrid (fun row column =>
      ((saved.decisions.get row).get column).selectedWeight *
        ((original.samples.get row).get column).periodMagnitude) / quarter.fullTurnDenominator :=
  discardWithCeilings_magnitude_eq (original := original) (cover := cover)
    (fun row column => ((original.samples.get row).get column).periodMagnitude)
    (fun row column _ => ((original.samples.get row).get column).quarterRead_abs_le_periodMagnitude refined)

/-- The omitted contribution is bounded by the sum of the selected area allowances in full-turn units. -/
public theorem discardPeriod_abs_residual_le (refined : 0 < extraDepth) :
    let saved := discardPeriod original cover refined
    Fraction.abs (original.value - saved.value) ≤ original.sumGrid (fun row column =>
      ((saved.decisions.get row).get column).selectedWeight *
        ((original.samples.get row).get column).periodMagnitude) / quarter.fullTurnDenominator :=
  (discardPeriod original cover refined).abs_residual_le.trans_eq (discardPeriod_magnitude_eq refined)

end Boundary

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift.CurvatureObservation
