module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Curvature.Reading.Boundary
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.CurvatureObservation.BoundaryCofactor
import Purelib.Algebra.FiniteSum.Fin.Rational
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Geometry.Space.Tetrahedron.Fiber.Stability
import Purelib.Tactic.Ring

/-! # Pay omitted near-fold cells in the original mesh and radial order -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CurvatureReading

open FaceLift (CurvatureObservation)
open FaceLift.CurvatureObservation
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr sumFin_mul_right sumFin_sub)
open Purelib.Algebra.FiniteSum.Fin.Rational (le_maximum maximum)
open Purelib.Algebra.FiniteSum.Rational.Order.IndexedBudget (sumFin_le)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction renaming abs → ratAbs
open Fraction.Order
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh (meetsCover)
open Purelib.Geometry.Space.Tetrahedron (abs_sumFin_le)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

variable {ambient : Space.Box} {input : SectionInput ambient} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {spatialDepth extraDepth : Nat} {quarter : QuarterPeriod.Quadrature}
  {original : CurvatureReading prepared spatialDepth extraDepth quarter}

/-- The reciprocal denominator ceiling uses the exact original per-face positivity data. -/
private def inverseFloor (original : CurvatureReading prepared spatialDepth extraDepth quarter) : Rational :=
  max 1 (maximum fun face => (original.faces.get face).1.uniformPeriodDenominatorFloor⁻¹)

/-- The whole mesh has one computed positive denominator floor, including when it has no faces. -/
public def cofactorOmissionFloor (original : CurvatureReading prepared spatialDepth extraDepth quarter) : Rational :=
  original.inverseFloor⁻¹

/-- The computed shared denominator floor is strictly positive. -/
public theorem cofactorOmissionFloor_pos (original : CurvatureReading prepared spatialDepth extraDepth quarter) :
    0 < original.cofactorOmissionFloor :=
  Field.inv_pos_direct ((show (0 : Rational) < 1 by decide +kernel).trans_le (Basic.le_max_left _ _))

/-- The shared positive floor is below the original uniform floor of each retained face. -/
public theorem cofactorOmissionFloor_le (original : CurvatureReading prepared spatialDepth extraDepth quarter)
    (face : Fin prepared.flat.faceCount) :
    original.cofactorOmissionFloor ≤ (original.faces.get face).1.uniformPeriodDenominatorFloor := by
  let localFloor := (original.faces.get face).1.uniformPeriodDenominatorFloor
  let inverse := original.inverseFloor
  have positive : 0 < inverse := (show (0 : Rational) < 1 by decide +kernel).trans_le (Basic.le_max_left _ _)
  have bounded : localFloor⁻¹ ≤ inverse := (le_maximum _ face).trans (Basic.le_max_right _ _)
  apply Arithmetic.le_of_mul_le_mul_right_direct (c := inverse) _ positive
  change inverse⁻¹ * inverse ≤ localFloor * inverse
  rw [Fraction.Field.inv_mul_cancel inverse positive.ne']
  have localPositive := (original.faces.get face).1.uniformPeriodDenominatorFloor_pos
  have cancelled := Fraction.Field.mul_inv_cancel localFloor localPositive.ne'
  exact cancelled.symm.trans_le (Arithmetic.mul_le_mul_of_nonneg_left_direct bounded localPositive.le)

namespace Boundary

variable {covers : Fin prepared.flat.faceCount → List Box} {ceiling : Rational}

/-- Build the original boundary edit using only certified small original cofactor ranges.

Each omitted cell's enclosure meets zero. Its actual width and frame
pay the requested ceiling against the one computed shared floor. The
existing boundary editor retains both the signed total and its allowance.
-/
public def discardNearFold (original : CurvatureReading prepared spatialDepth extraDepth quarter)
    (covers : Fin prepared.flat.faceCount → List Box) (ceiling : Rational) (refined : 0 < extraDepth)
    (paid : ∀ face, let observation := (original.faces.get face).2
      ∀ row column, meetsCover (observation.parameterBox row column) (covers face) = true →
        (observation.cofactorRange row column).Contains 0 ∧
          (observation.cofactorRange row column).width *
            ((observation.samples.get row).get column).periodFrameSq ≤ ceiling * original.cofactorOmissionFloor) :
    Boundary original covers :=
  ofFaces original covers (fun face =>
    let observation := (original.faces.get face).2
    CurvatureObservation.Boundary.discardNearFold observation (covers face) ceiling refined
      (fun row column hit => by
        have check := paid face row column hit
        apply And.intro check.1
        have bounded := observation.nearFoldCeiling_le_of_floor row column original.cofactorOmissionFloor_pos
          (original.cofactorOmissionFloor_le face) check.2
        have exactCeiling : ceiling * original.cofactorOmissionFloor / original.cofactorOmissionFloor = ceiling := by
          rw [Fraction.Field.div_eq_mul_inv_direct]
          exact (show (ceiling * original.cofactorOmissionFloor) * original.cofactorOmissionFloor⁻¹ =
            ceiling * (original.cofactorOmissionFloor * original.cofactorOmissionFloor⁻¹) by ring1).trans
            (by rw [Fraction.Field.mul_inv_cancel _ original.cofactorOmissionFloor_pos.ne',
              Fraction.Field.mul_one_direct])
        exact bounded.trans_eq exactCeiling))

/-- The discarded curvature is bounded by the common ceiling times the actual selected radial weights. -/
public theorem discardNearFold_abs_residual_le (refined : 0 < extraDepth)
    (paid : ∀ face, let observation := (original.faces.get face).2
      ∀ row column, meetsCover (observation.parameterBox row column) (covers face) = true →
        (observation.cofactorRange row column).Contains 0 ∧
          (observation.cofactorRange row column).width *
            ((observation.samples.get row).get column).periodFrameSq ≤ ceiling * original.cofactorOmissionFloor) :
    let saved := discardNearFold original covers ceiling refined paid
    ratAbs (original.value - saved.value) ≤
      (sumFin (fun face => (saved.faces.get face).selectedArea)) * ceiling / quarter.fullTurnDenominator := by
  let saved := discardNearFold original covers ceiling refined paid
  let area := fun face : Fin prepared.flat.faceCount => (saved.faces.get face).selectedArea
  have individual (face : Fin prepared.flat.faceCount) :
      ratAbs ((original.faces.get face).2.value - (saved.faces.get face).value) ≤
        area face * ceiling / quarter.fullTurnDenominator := by
    unfold area saved discardNearFold
    rw [ofFaces_get]
    exact CurvatureObservation.Boundary.discardNearFold_abs_residual_le refined _
  change ratAbs (original.value - saved.value) ≤ sumFin area * ceiling / quarter.fullTurnDenominator
  rw [original.value_eq, saved.value_eq, ← sumFin_sub]
  calc
    _ ≤ sumFin (fun face => area face * ceiling / quarter.fullTurnDenominator) :=
      (abs_sumFin_le _).trans (sumFin_le individual)
    _ = sumFin (fun face => (area face * ceiling) * quarter.fullTurnDenominator⁻¹) :=
      sumFin_congr (fun face => Fraction.Field.div_eq_mul_inv_direct (area face * ceiling) _)
    _ = sumFin area * ceiling / quarter.fullTurnDenominator := by
      rw [sumFin_mul_right, sumFin_mul_right, Fraction.Field.div_eq_mul_inv_direct]

end Boundary
end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CurvatureReading
