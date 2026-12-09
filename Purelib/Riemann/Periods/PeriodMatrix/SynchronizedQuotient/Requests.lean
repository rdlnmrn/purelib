module

import Purelib.Approximation.Rational.Geometric.Search
public import Purelib.Riemann.Periods.PeriodMatrix.SynchronizedQuotient
import Purelib.Algebra.FiniteSum.Fin.Rational
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.LinearAlgebra.Gaussian.QuadraticForm
import Purelib.Riemann.Readings.NamedMatrixActionBound
import Purelib.Riemann.Readings.PreparedObservationCoercivity

/-! # Finite accuracy and energy requests on a retained synchronized quotient -/

namespace Purelib.Riemann.Periods.PeriodMatrix

open Purelib.Algebra.FiniteSum.Fin.Rational (le_maximum maximum maximum_nonnegative)
open Purelib.Approximation.Matrix (GeometricMatrix sampleMatrix sampleMatrix_apply)
open Purelib.Approximation.Rational.Geometric
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius quarterRadius_scale_mono)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianMatrix gaussianVectorOfRational)
open Purelib.LinearAlgebra.Gaussian.QuadraticForm (NonzeroVector RationalVector imaginaryQuadraticForm)
open Purelib.Riemann.Integration (RawEnergyTail)
open Purelib.Riemann.Integration.ScalarTailLower (ScalarTailLowerCertificate)
open Purelib.Riemann.Readings.NamedMatrixActionBound (UniformActionBound)
open Purelib.Riemann.Readings.PreparedObservationCoercivity (coefficientNormSq)

set_option genInjectivity false in
/-- A finite positive reading of the retained synchronized quotient.

One common index supplies the displayed matrix and the strict accuracy
bound for all later samples. The positive margin is witnessed by the
original raw energy in the supplied rational coefficient direction.
-/
public structure TailSynchronizedReading {size : Nat} (source : GeometricMatrix size)
    (vector : RationalVector size) (requested : Rational) where
  /-- The selected index relative to the scalar floor. -/
  index : Nat
  /-- The matrix read from the actual shared synchronized quotient. -/
  value : GaussianMatrix size
  /-- The displayed matrix is exactly the selected original reading. -/
  value_eq : value = sampleMatrix source index
  /-- All later readings stay within the requested squared entry error. -/
  later_close : ∀ later, index ≤ later → ∀ row column,
    normSq ((source row column).sample later - value row column) < requested
  /-- The signed energy floor for the displayed coefficient direction. -/
  margin : Rational
  /-- The retained margin is strictly positive. -/
  margin_positive : 0 < margin
  /-- The displayed quotient pays the positive margin. -/
  margin_le : margin ≤ imaginaryQuadraticForm vector value

/-- The common geometric scale is the largest saved entry scale. -/
private def quotientComparisonScale {size : Nat} (source : GeometricMatrix size) : Rational :=
  maximum fun row => maximum fun column => (source row column).errorScale

/-- The common geometric scale pays all entries of the retained quotient. -/
private theorem quotientEntryScale_le {size : Nat} (source : GeometricMatrix size) (row column : Fin size) :
    (source row column).errorScale ≤ quotientComparisonScale source :=
  (le_maximum (fun entry => (source row entry).errorScale) column).trans
    (le_maximum (fun entry => maximum (fun col => (source entry col).errorScale)) row)

/-- Read an accurate finite normalized matrix with a positive energy margin.

Only the retained synchronized quotient is evaluated. The selected index
pays the original raw threshold and the requested squared entry error
at once. Its margin comes from the same original named A/B matrices.
-/
public def prepareTailSynchronizedReading {size : Nat} (a b : NamedMatrix size)
    (raw : RawEnergyTail a b) (floor : ScalarTailLowerCertificate a) (aBound : UniformActionBound a)
    (held : TailSynchronizedPreparation a b floor)
    (vector : RationalVector size) (nonzero : NonzeroVector vector)
    (requested : Rational) (positive : 0 < requested) :
    TailSynchronizedReading held.values vector requested := by
  let lower := raw.threshold - floor.threshold
  let scale := quotientComparisonScale held.values
  have scaleNonnegative : 0 ≤ scale := maximum_nonnegative _
  let selected := Search.Selection.build scale scaleNonnegative lower requested positive
  let value := sampleMatrix held.values selected.stage
  let margin := raw.lower * coefficientNormSq (gaussianVectorOfRational vector) / aBound.scale
  have floorPaid : raw.threshold ≤ floor.threshold + selected.stage := by
    by_cases ordered : floor.threshold ≤ raw.threshold
    · calc
        raw.threshold = lower + floor.threshold := (Nat.sub_add_cancel ordered).symm
        _ = floor.threshold + lower := Nat.add_comm _ _
        _ ≤ floor.threshold + selected.stage := Nat.add_le_add_left selected.lower _
    · exact (Nat.le_of_lt (Nat.lt_of_not_ge ordered)).trans (Nat.le_add_right _ _)
  refine ⟨selected.stage, value, rfl, ?_, margin, raw.normalized_floor_positive aBound vector nonzero, ?_⟩
  · intro later ordered row column
    have movement := (held.values row column).later_close ordered
    have common := quarterRadius_scale_mono (quotientEntryScale_le held.values row column) selected.stage
    rw [sampleMatrix_apply]
    exact (movement.trans common).trans_lt (selected.later_accurate (Nat.le_refl _))
  · exact held.energy_lower raw aBound vector selected.stage floorPaid

end Purelib.Riemann.Periods.PeriodMatrix
