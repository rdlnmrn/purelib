module

public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Observation
import Purelib.Curves.Superelliptic.Infinity.BoundaryComponents.Observations
import Purelib.Curves.Superelliptic.Infinity.BoundaryComponents.Normalization
import Purelib.Curves.Superelliptic.Infinity.Parameters.Realization.Reciprocal
import Purelib.Curves.Superelliptic.Infinity.Parameters.Radius
import Purelib.Curves.Superelliptic.Basic
import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.Data.Fin.Bijection.Decomposition.Positions
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Riemann.Branches.ClearSheetContinuation

/-!
# Paid unit-power readings of a boundary point

The original point observation supplies its actual normalized unit power.
The same stored source and output index determine its component membership.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open OuterRadius
open Purelib
open Purelib.Data
open Purelib.Data.Fin.Bijection.CompleteDecomposition (Position)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)

section PointSetup

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}

namespace ComponentPoint

variable {saved : BoundaryGrid retained neighborhoods higher movementStart}
  {extra : Option (List Rational)} {payment : OuterRadius retained extra}
  {source : Fin saved.sources.positions.length}
  {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets}
  {requested : Nat} {endpoint : Subdivision.Endpoint}

namespace Observation

/-- Read the same stored unit while retaining its actual branch parents as values.

Both branches project the original observation's materialized unit. The
point, roots, inputs, matching, readings and comparison remain the same
supplied values; no realization or numerical preparation is inspected.
-/
@[expose] def unit
    {point : Point saved payment source endpoint}
    (roots : Roots (requested := requested) point) (inputs : Inputs (point := point) roots)
    (matched : Matching (point := point) roots inputs)
    (readings : Readings (saved := saved) (source := source) (coordinates := coordinates)
      (sheet := sheet) (endpoint := endpoint))
    (compared : Compared (point := point) (requested := requested) roots inputs matched readings)
    (observation : Observation (point := point) (requested := requested)
      roots inputs matched readings compared) : GeometricApproximation :=
  observation.2.1.val

/-- Read the complete normalization over that same observation's varying stored unit.

The numerator power, unit power, scalar product and operational comparison
remain indexed by the unit stored in the supplied observation.
-/
@[expose] def normalization
    {point : Point saved payment source endpoint}
    (roots : Roots (requested := requested) point) (inputs : Inputs (point := point) roots)
    (matched : Matching (point := point) roots inputs)
    (readings : Readings (saved := saved) (source := source) (coordinates := coordinates)
      (sheet := sheet) (endpoint := endpoint))
    (compared : Compared (point := point) (requested := requested) roots inputs matched readings)
    (observation : Observation (point := point) (requested := requested)
      roots inputs matched readings compared) :
    NormalizedReadings
      (Occurrence.Samples.geometric (time := endpoint.parameter) (inside := endpoint.inside) readings)
      (unit (point := point) roots inputs matched readings compared observation)
      point.val curve.infinityBasePower curve.infinityRootPower :=
  observation.2.2

/-- A paid reading of the retained observation's unit power stays in its original component box.

Only the actual signed comparison, input and normalization values are
used. The reciprocal branch transports the same scalar component and
sample readbacks; the higher branch consumes its original observation
membership law without constructing a Point or opening a realization.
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
    (point : Point saved payment source endpoint)
    (roots : Roots (requested := requested) point) (inputs : Inputs (point := point) roots)
    (matched : Matching (point := point) roots inputs)
    (readings : Readings (saved := saved) (source := source) (coordinates := coordinates)
      (sheet := sheet) (endpoint := endpoint))
    (compared : Compared (point := point) (requested := requested) roots inputs matched readings)
    (observation : Observation (point := point) (requested := requested)
      roots inputs matched readings compared) (index : Nat)
    (later : PowerPayments.OutputPaid movement
      (Compared.component (point := point) (roots := roots) (inputs := inputs)
        (matched := matched) (readings := readings) compared) index) :
    LeadingPowers.Contains powers
      (Compared.component (point := point) (roots := roots) (inputs := inputs)
        (matched := matched) (readings := readings) compared)
      ((normalization (point := point) roots inputs matched readings compared observation).unitPower.source.sample
        index) := by
  revert later
  revert index
  cases roots with
  | inl linear =>
    let position := observation.1
    let unit := observation.2.1
    let normalized := observation.2.2
    have componentRead : Compared.component (point := point) (roots := PSum.inl linear) (inputs := inputs)
        (matched := matched) (readings := readings) compared = position.val.1 :=
      (congrArg (fun original : Position prepared.components.decomposition => original.1)
        position.property).symm
    intro index later
    have paid : PowerPayments.OutputPaid movement position.val.1 index :=
      Eq.mp (congrArg (fun component : Fin prepared.components.components.length =>
        PowerPayments.OutputPaid movement component index) componentRead) later
    have original : LeadingPowers.Contains powers position.val.1
        ((inputs.down.get position.val.1).geometric.sample index ^ curve.infinityBasePower) :=
      OuterRadius.ReciprocalInputs.power_inside
        (sheets := sheets) (curve := curve) (prepared := prepared) (charts := charts)
        (coefficients := coefficients) (rows := rows) (start := start) (retained := retained)
        (movementStart := movementStart) (powers := powers) (additional := additional) movement payment
        (point := point.val) (outside := point.property.2) (one := linear.1)
        inputs.down position.val.1 index paid
    have readingRead : normalized.unitPower.source.sample index =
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
  | inr original =>
    intro index later
    let selected := SourceComparison.position compared
    have paid : PowerPayments.OutputPaid movement selected.1 index := later
    have insideOriginal := ComponentObservation.unit_power_inside
      (sheets := sheets) curve prepared charts
      (coefficients := coefficients) (rows := rows) (start := start) (retained := retained)
      (neighborhoods := neighborhoods) (higher := higher) (movementStart := movementStart)
      saved (powers := powers) (additional := additional) movement payment source coordinates sheet
      (time := endpoint.parameter) (inside := endpoint.inside)
      (point := point.val) (outside := point.property.2) (requested := requested)
      original inputs matched readings compared observation index paid
    have unitRead : observation.2.1.val = (inputs.get selected.1 selected.2).geometric :=
      observation.2.1.property.trans
        (congrArg (fun position : Position prepared.components.decomposition =>
          (inputs.get position.1 position.2).geometric) observation.1.property)
    have directRead : observation.2.2.unitPower.source.sample index =
        (inputs.get selected.1 selected.2).geometric.sample index ^ curve.infinityBasePower :=
      (observation.2.2.unit_sample index).trans
        (congrArg (fun input : GeometricApproximation => input.sample index ^ curve.infinityBasePower) unitRead)
    have samePower := directRead.trans (ComponentObservation.unit_power_sample observation index).symm
    exact Eq.mpr (congrArg (LeadingPowers.Contains powers selected.1) samePower) insideOriginal

end Observation

end ComponentPoint

end PointSetup

end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
