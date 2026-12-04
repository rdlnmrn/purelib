module

import Purelib.Geometry.Surfaces.Implicit.Curvature.Area.Patch.Trim
import Purelib.Geometry.Surfaces.Implicit.Curvature.Area.PatchTrimGreenFilling
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Uniform
meta import Purelib.Geometry.Surfaces.Implicit.Curvature.Area.Patch.Trim
meta import Purelib.Geometry.Surfaces.Implicit.Curvature.Area.PatchTrimGreenFilling
meta import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Uniform
meta import Purelib.Data.Rat.Fraction
meta import Purelib.Data.Rat.Fraction.Field
meta import Purelib.Polynomial.Multivariate.Sparse

/-! # A genuine curved original two-equation sheet with signed interior area -/

namespace TestPurelib.Geometry.ImplicitGraphPatch.JointTrimArea

open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)
open Purelib.Geometry.Surfaces.Implicit (DerivativeRanges PolynomialJet)
open Purelib.Geometry.Surfaces.Implicit.Graph (Patch)
open Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

/-- The original charts cover the positive nonpolynomial height on a rectangle. -/
private def chart : Box :=
  ⟨fun axis => if axis = 0 then ⟨1 / 2, 3 / 4, by decide +kernel⟩
    else if axis = 1 then ⟨0, 1 / 2, by decide +kernel⟩ else ⟨3 / 5, 1, by decide +kernel⟩⟩

/-- A nonpolynomial graph with nonzero Gaussian curvature is defined by z² minus x minus y²/3. -/
private def equation : Sparse Rational 3 :=
  let y : Sparse Rational 3 := Sparse.atom 1
  let z : Sparse Rational 3 := Sparse.atom 2
  (z.mul z).sub ((Sparse.atom 0).add ((Sparse.constant (1 / 3 : Rational)).mul (y.mul y)))

/-- The original ambient trim depends on the actual nonpolynomial height. -/
private def cut : Sparse Rational 3 := ((Sparse.atom 1).sub (Sparse.atom 2)).add (Sparse.atom 0)

/-- The directed exterior of the kept strip of seven squares with a second square at its left end.

Coordinates are integer indices in the fixed fine mesh. Each segment
retains a single fine boundary occurrence, including the two sides
beside the inward corner of the marked support.
-/
private def markedKeptExterior : List (Canonical × Canonical) :=
  let point (i j : Nat) : Canonical := ⟨1 / 2 + (i : Rational) / 32, (j : Rational) / 16⟩
  let start := point 0 0
  let tail := [point 1 0, point 2 0, point 3 0, point 4 0, point 5 0, point 6 0, point 7 0,
    point 7 1, point 6 1, point 5 1, point 4 1, point 3 1, point 2 1, point 1 1, point 1 2, point 0 2, point 0 1]
  (start :: tail).zip (tail ++ [start])

/-- The actual mask pays retained, discarded and unresolved projected cells with signed area. -/
private def observesCurvedArea : Bool :=
  match Patch.inspect equation chart 2 with
  | .certified patch _ =>
    let derivatives := DerivativeRanges.ofEquation equation chart
    let jet := PolynomialJet.ofRanges derivatives
    let grid := Quadrature.build 1
    let coarse := observeArea patch cut jet grid 12 (Mesh.uniform patch.parameterBox 1)
    let fine := observeArea patch cut jet grid 12 (Mesh.uniform patch.parameterBox 3)
    let kept := fine.cells.any fun cell =>
      match cell.item.mask with
      | .kept _ => decide (cell.item.value < 0 ∧ cell.upper < 0)
      | _ => false
    let discarded := fine.cells.any fun cell =>
      match cell.item.mask with
      | .discarded _ => decide (cell.lower = 0 ∧ cell.upper = 0)
      | _ => false
    let uncertain := fine.cells.any fun cell =>
      match cell.item.mask with
      | .unresolved _ _ => decide (cell.lower < 0 ∧ cell.upper = 0)
      | _ => false
    let paid := fine.cells.any fun cell =>
      match cell.item.payGreen (1 / 4096) with
      | .paid saved _ => decide (0 < saved.boundary ∧ cell.item.greenArea < 0 ∧
          Fraction.abs (saved.boundary + cell.item.greenArea) ≤ saved.fee)
      | _ => false
    let overBudget := fine.cells.any fun cell =>
      match cell.item.payGreen 0 with
      | .unresolvedBudget saved _ => decide (0 < saved.fee ∧ cell.item.greenArea < 0)
      | _ => false
    let unpaidMask := fine.cells.any fun cell =>
      match cell.item.mask, cell.item.payGreen 0 with
      | .unresolved _ _, .unresolvedMask _ => true
      | _, _ => false
    let sewing := fine.greenSewing
    let marked := markedKeptExterior
    let markedCorrect := match fine.certifyGreenExterior sewing marked with
      | .ok certificate =>
        have _payment := fine.value_add_markedGreen_le sewing certificate
        let boundary := (marked.map (liftedChord patch derivatives grid 12)).sum
        decide (sewing.pairs.length = 7 ∧ sewing.exposed.length = 18 ∧
          0 < boundary ∧ 0 < fine.omissionBound ∧
          Fraction.abs (fine.value + boundary) ≤ fine.omissionBound + fine.greenAllowance)
      | .error _ => false
    let rejectsGap := match fine.certifyGreenExterior sewing (marked.drop 1) with
      | .error _ => true
      | .ok _ => false
    have _originalPayment := fine.value_contains
    kept && discarded && uncertain && paid && overBudget && unpaidMask && markedCorrect && rejectsGap &&
      decide (fine.cells.length = 64 ∧
      0 < fine.unresolvedWeight ∧ fine.unresolvedWeight < coarse.unresolvedWeight ∧
      fine.value < 0 ∧ fine.enclosure.Contains fine.value ∧ fine.enclosure.upper < 0)
  | _ => false

#guard observesCurvedArea

end TestPurelib.Geometry.ImplicitGraphPatch.JointTrimArea
