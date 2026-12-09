module

import Purelib.Examples.Geometry.Paraboloid.Triangle
import Purelib.Geometry.Surfaces.Implicit.Curvature.Area.Patch.Refinement
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Refinement
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Uniform
meta import Purelib.Examples.Geometry.Paraboloid.Triangle
meta import Purelib.Geometry.Surfaces.Implicit.Curvature.Area.Patch.Mesh
meta import Purelib.Data.Rat.Fraction
meta import Purelib.Data.Rat.Fraction.Field
meta import Purelib.Polynomial.Multivariate.Sparse

/-! # Signed curvature area on retained finite brackets of an original implicit graph -/

namespace TestPurelib.Geometry.ImplicitGraphCurvatureArea

open Purelib.Data.Rat
open Purelib.Examples.Geometry.Paraboloid
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)
open Purelib.Geometry.Surfaces.Implicit
open Purelib.Geometry.Surfaces.Implicit.Graph
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

/-- The upper sheet of the original equation has nonzero curvature even at the finite lower clock. -/
private def equation : Sparse Rational 3 :=
  let x : Sparse Rational 3 := Sparse.atom 0
  let y : Sparse Rational 3 := Sparse.atom 1
  let z : Sparse Rational 3 := Sparse.atom 2
  (z.mul z).sub (((x.mul x).add (y.mul y)).add (Sparse.constant 1))

/-- The two transverse intervals and the original normal bracket cover the positive sheet. -/
private def ambient : Purelib.Geometry.Space.Box :=
  ⟨fun axis => if axis.val = 2 then ⟨1 / 2, 2, by decide +kernel⟩ else ⟨0, 1, by decide +kernel⟩⟩

/-- The original two transverse ranges are the unit square. -/
private def parameterBox : Box := ⟨0, 1, 0, 1, by decide +kernel, by decide +kernel⟩

/-- The original parameter tree has a vertical cut and lower-left tags in both of its leaves. -/
private def mesh : Mesh parameterBox :=
  let cut : Rational := 1 / 2
  let between : parameterBox.xLower ≤ cut ∧ cut ≤ parameterBox.xUpper :=
    ⟨by decide +kernel, by decide +kernel⟩
  let left := parameterBox.verticalLeft cut between
  let right := parameterBox.verticalRight cut between
  .vertical cut between (.leaf ⟨left.anchor, left.contains_anchor⟩) (.leaf ⟨right.anchor, right.contains_anchor⟩)

/-- Both original leaves satisfy the independent cover's squared diagonal budget. -/
private theorem mesh_fine : mesh.Fine ((2 : Rational) ^ 2) := by
  change (5 : Rational) / 4 ≤ (2 : Rational) ^ 2 ∧ 5 / 4 ≤ (2 : Rational) ^ 2
  exact ⟨by decide +kernel, by decide +kernel⟩

/-- The eight actual small children have the same independent cover budget. -/
private theorem refined_fine : mesh.refineOnce.Fine ((2 : Rational) ^ 2) := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals
    rw [Mesh.uniform]
    change (5 : Rational) / 16 ≤ (2 : Rational) ^ 2
    decide +kernel

/-- The cover selects the original tag at the lower-left corner. -/
private def cover : List Box := [⟨0, 0, 0, 0, by decide +kernel, by decide +kernel⟩]

/-- Run the checked patch and read the original two signed observations at the actual finite lifts. -/
private def read : Bool :=
  match Patch.inspect equation ambient 2 with
  | .certified patch _ =>
    let jet := PolynomialJet.ofRanges (DerivativeRanges.ofEquation equation ambient)
    let grid := QuarterPeriod.Quadrature.build 0
    let ⟨original, firstCeiling, bank⟩ := patch.observeCurvature jet grid 2 mesh cover 2
      (by decide +kernel) mesh_fine
    let lifted := original.samples.map fun (sample : Mesh.Sample _) => patch.taggedLift 2 sample.tag.point
    let finite := lifted.all fun point => decide (point 2 = 7 / 8 ∧ equation.eval point < 0)
    let variation := patch.periodVariation jet
    let sampled := match original.samples with
      | [left, right] =>
        let first := (patch.taggedPeriodSource jet 2 left.tag.point).val 0
        let last := (patch.taggedPeriodSource jet 2 right.tag.point).val (1 / 2)
        decide (first = 64 / 49 ∧ last = 1408 / 1235 ∧
          (first - last) ^ 2 ≤ variation.spatial * (1 / 4) + variation.auxiliary * (1 / 4))
      | _ => false
    let ⟨refined, lastCeiling, refinedBank⟩ := patch.observeCurvature jet grid 3 mesh.refineOnce cover 2
      (by decide +kernel) refined_fine
    let spatialPay := variation.spatial * (patch.liftRadiusOfWidths 2 2 2 2) ^ 2
    let depthPay := variation.spatial * (patch.liftRadiusOfWidths 0 0 2 3) ^ 2
    let error := (1 + spatialPay) + (1 + depthPay)
    let area := Box.Content.boxContent patch.parameterBox
    let compared := decide (refined.samples.length = 8 ∧ original.total ≠ refined.total ∧
      Fraction.abs (original.total - refined.total) ≤ area * error ∧
      Fraction.abs (bank.resolved.value - refinedBank.resolved.value) ≤
        area * error + bank.boundaryArea * firstCeiling + refinedBank.boundaryArea * lastCeiling)
    finite && sampled && compared &&
      decide (bank.resolved.partition.1.length = 1 ∧ bank.resolved.partition.2.length = 1 ∧
        original.total = 16 / 65 ∧ bank.resolved.value = 264 / 3185 ∧
        bank.boundaryArea = 16 ∧ bank.bound.Contains original.total)
  | _ => false

#guard read

/-- Check the diagonal trim using the actual original patch verifier, a nontagged zero and a signed area tag. -/
private def readTriangularTrim : Bool :=
  match Patch.inspect Triangle.equation Triangle.ambient 2 with
  | .certified patch _ =>
    let clock : Rational := 1 / 3
    let sample := patch.triangleSideLift Triangle.trim (Triangle.verticesInside patch)
      5 1 (time := clock) (by decide +kernel) (by decide +kernel)
    let zero := Triangle.diagonalPoint clock
    let grid := QuarterPeriod.Quadrature.build 0
    decide (sample 0 = 2 / 3 ∧ sample 1 = 1 / 3 ∧ sample 2 = 1 / 2 ∧ zero 2 = 5 / 9 ∧
      Triangle.equation.eval zero = 0 ∧
      Fraction.abs (sample 2 - zero 2) ≤ 1 / 8 ∧ Triangle.curvatureReading patch grid 2 0 = 1 / 3)
  | _ => false

#guard readTriangularTrim

end TestPurelib.Geometry.ImplicitGraphCurvatureArea
