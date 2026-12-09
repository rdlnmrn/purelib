module

public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Readings
import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.Curves.Superelliptic.Basic
import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Field
import Purelib.Data.Rat.Fraction
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Observation.Power
import Purelib.Curves.Superelliptic.Infinity.BoundaryComponents.Normalization
import Purelib.Curves.Superelliptic.Infinity.Parameters.Realization.Reciprocal
import Purelib.Curves.Superelliptic.Infinity.Parameters.Radius
import Purelib.Data.Fin.Bijection.Decomposition.Positions
import Purelib.Approximation.Gaussian.Geometric

/-!
# Component membership of retained point unit powers

The original power sample at its selected stage lies in its paid component box.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open OuterRadius
open OuterRadius.ReciprocalInputs
open Purelib
open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Data.Fin.Bijection.CompleteDecomposition (Position)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)

namespace ComponentPoint

/-- The same saved reciprocal point's unit power stays in its actual original component box.

The actual retained powers are the original m-frame view. Its source-box
readback transports the same cached progressive reading at the supplied
index. No width-indexed radius or additional point preparation is needed.
-/
theorem unit_power_inside_original
    {sheets : Nat} (curve : Curve sheets) (prepared : RootProducts curve)
    (charts : ComponentCoordinates prepared) {coefficients : GaussianVector curve.differentialDimension}
    {rows : curve.RowPolynomials coefficients} {start : Nat}
    {retained : ReciprocalPreparation charts rows start}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
    (saved : BoundaryGrid retained neighborhoods higher movementStart) (one : curve.infinityBasePower = 1)
    (powers : LeadingPowers charts) (powers_eq : powers = LeadingPowers.ofRootProducts prepared charts one)
    {extra : Option (List Rational)} (payment : OuterRadius retained extra)
    {source : Fin saved.sources.positions.length}
    {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets}
    {requested : Nat} {endpoint : Subdivision.Endpoint}
    (entry : ComponentPoint saved payment source coordinates sheet requested endpoint) (index : Nat) :
    LeadingPowers.Contains powers entry.component (entry.unitPower.sample index) := by
  cases entry with
  | mk point roots inputs matched readings compared observation realization =>
    cases roots with
    | inl linear =>
      rcases observation with ⟨position, unit, normalized⟩
      let actual : ComponentPoint saved payment source coordinates sheet requested endpoint :=
        ComponentPoint.mk point (PSum.inl linear) inputs matched readings compared
          ⟨position, unit, normalized⟩ realization
      have componentRead : actual.component = position.val.1 :=
        (congrArg (fun original : Position prepared.components.decomposition => original.1)
          position.property).symm
      have original : LeadingPowers.Contains powers position.val.1
          ((inputs.down.get position.val.1).geometric.sample index ^ curve.infinityBasePower) :=
        OuterRadius.ReciprocalInputs.power_inside_original
          (sheets := sheets) (curve := curve) (prepared := prepared) (charts := charts)
          (coefficients := coefficients) (rows := rows) (start := start) (retained := retained)
          (payment := payment) (point := point.val) (outside := point.property.2) (one := one)
          inputs.down powers powers_eq position.val.1 index
      have readingRead : actual.unitPower.sample index =
          (inputs.down.get position.val.1).geometric.sample index ^ curve.infinityBasePower :=
        (NormalizedReadings.unit_sample
          (source := Occurrence.Samples.geometric (time := endpoint.parameter) (inside := endpoint.inside) readings)
          (unit := unit.val) (point := point.val)
          (baseCount := curve.infinityBasePower) (rootCount := curve.infinityRootPower) normalized index).trans
            (congrArg (fun value : GeometricApproximation => value.sample index ^ curve.infinityBasePower)
              unit.property)
      exact Eq.mpr
        (congrArg₂ (fun (component : Fin prepared.components.components.length) (reading : Canonical) =>
          LeadingPowers.Contains powers component reading) componentRead readingRead) original
    | inr roots =>
      have impossible : 2 ≤ (1 : Nat) :=
        Eq.mp (congrArg (fun value : Nat => 2 ≤ value) (roots.degree.property.trans one)) roots.degreeTwo
      exact False.elim ((by decide : ¬2 ≤ (1 : Nat)) impossible)

/-- A paid reading of a saved point's unit power remains in its original component box.

The one-point cache supplies the original roots, inputs, signed samples,
comparison and observation as retained values. Its existing observation
membership law is used at the independently supplied unit index; no point
or normalization preparation is performed.
-/
theorem unit_power_inside
    {sheets : Nat} (curve : Curve sheets) (prepared : RootProducts curve)
    (charts : ComponentCoordinates prepared) {coefficients : GaussianVector curve.differentialDimension}
    {rows : curve.RowPolynomials coefficients} {start : Nat}
    {retained : ReciprocalPreparation charts rows start}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
    (saved : BoundaryGrid retained neighborhoods higher movementStart)
    {powers : LeadingPowers charts} {additional : Option (List Rational)}
    (movement : PowerPayments powers movementStart)
    (payment : OuterRadius retained (some (combinedWidths movement.widths.val additional)))
    {source : Fin saved.sources.positions.length}
    {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets}
    {requested : Nat} {endpoint : Subdivision.Endpoint}
    (entry : ComponentPoint saved payment source coordinates sheet requested endpoint) (index : Nat)
    (later : PowerPayments.OutputPaid movement entry.component index) :
    LeadingPowers.Contains powers entry.component (entry.unitPower.sample index) := by
  exact Observation.unit_power_inside
    (sheets := sheets) curve prepared charts
    (coefficients := coefficients) (rows := rows) (start := start) (retained := retained)
    (neighborhoods := neighborhoods) (higher := higher) (movementStart := movementStart)
    saved (powers := powers) (additional := additional) movement payment
    (source := source) (coordinates := coordinates) (sheet := sheet)
    (requested := requested) (endpoint := endpoint)
    entry.point entry.roots entry.inputs entry.matched entry.readings entry.compared entry.observation index later

end ComponentPoint

end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
