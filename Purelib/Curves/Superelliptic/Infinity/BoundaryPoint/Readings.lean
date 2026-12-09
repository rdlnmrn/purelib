module

public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Construction
public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Observation.Power
import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.Curves.Superelliptic.Basic
import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Field
import Purelib.Data.Rat.Fraction
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Curves.Superelliptic.Infinity.BoundaryComponents.Normalization
import Purelib.Data.Fin.Bijection.Decomposition.Positions
import Purelib.Data.Nat.Positive
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Geometric.Coherent.Comparison
import Purelib.Approximation.Gaussian.Equivalence

/-!
# Readbacks of retained point observations

The selected component, native label and signed programs come from the same
point, with the original matching and normalization indices.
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
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Geometric.Coherent.Comparison (PowerRealization)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)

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

/-- A genuine higher parameter degree supplies the same payment's degree-two bound. -/
theorem power_two (entry : ComponentPoint saved payment source coordinates sheet requested endpoint)
    (two : 2 ≤ entry.roots.degree.val.value) : 2 ≤ payment.power.val := by
  have original : 2 ≤ curve.infinityBasePower :=
    Eq.mp (congrArg (fun value : Nat => 2 ≤ value) entry.roots.degree.property) two
  exact Eq.mpr (congrArg (fun value : Nat => 2 ≤ value) payment.power.property.1) original

/-- Read only the component key of the actual signed comparison. -/
@[expose] def component (entry : ComponentPoint saved payment source coordinates sheet requested endpoint) :
    Fin prepared.components.components.length :=
  Compared.component (point := entry.point) (roots := entry.roots) (inputs := entry.inputs)
    (matched := entry.matched) (readings := entry.readings) entry.compared

/-- The Point component is its same original signed-comparison key in either actual branch. -/
theorem component_eq_compared
    (entry : ComponentPoint saved payment source coordinates sheet requested endpoint) :
    entry.component = Compared.component (point := entry.point) (roots := entry.roots) (inputs := entry.inputs)
      (matched := entry.matched) (readings := entry.readings) entry.compared := by
  rfl

/-- Read the saved selected position under its actual reciprocal or higher observation owner. -/
@[expose] def position (entry : ComponentPoint saved payment source coordinates sheet requested endpoint) :
    {actual : Position prepared.components.decomposition // actual = Compared.position
      (point := entry.point) (roots := entry.roots) (inputs := entry.inputs)
      (matched := entry.matched) (readings := entry.readings) entry.compared} :=
  entry.observation.1

/-- The stored position's component is the same original scalar Point component getter. -/
theorem position_component (entry : ComponentPoint saved payment source coordinates sheet requested endpoint) :
    entry.position.val.1 = entry.component :=
  (congrArg (fun actual : Position prepared.components.decomposition => actual.1) entry.position.property).trans
    entry.component_eq_compared.symm

/-- Read the original selected W label under the same scalar degree cast.

The actual observation supplies its original component/native occurrence.
The linear branch uses the same real q-frame entries for its name bridge;
this local label cast alone asserts no native-W continuation.
-/
@[expose] def nativeIndex (entry : ComponentPoint saved payment source coordinates sheet requested endpoint)
    (degree : Nat.Positive.RootDegree) (same : entry.roots.degree.val = degree) : Fin degree.value :=
  let actual := entry.position.val
  Fin.cast (congrArg (fun value : Nat.Positive.RootDegree => value.value) same)
    (Roots.nativeIndex entry.roots actual.1 actual.2)

/-- The common-degree label keeps its original observed local-index value. -/
theorem nativeIndex_val
    (entry : ComponentPoint saved payment source coordinates sheet requested endpoint)
    (degree : Nat.Positive.RootDegree) (same : entry.roots.degree.val = degree) :
    (entry.nativeIndex degree same).val =
      (Roots.nativeIndex entry.roots entry.position.val.1 entry.position.val.2).val := by
  rfl

/-- Read the actual signed comparison's source label with its original branch type. -/
@[expose] def label (entry : ComponentPoint saved payment source coordinates sheet requested endpoint) :
    Matching.Label entry.roots :=
  Compared.label (point := entry.point) (roots := entry.roots) (inputs := entry.inputs)
    (matched := entry.matched) (readings := entry.readings) entry.compared

/-- Read the original infinity label from that retained component-orbit position. -/
@[expose] def originalLabel (entry : ComponentPoint saved payment source coordinates sheet requested endpoint) :
    Fin sheets := Matching.read entry.matched entry.label

/-- The signed source label reads the same original position retained by the Point. -/
theorem selected_position
    (entry : ComponentPoint saved payment source coordinates sheet requested endpoint) :
    Matching.position entry.matched entry.label = entry.position.val :=
  (Compared.position_selected (point := entry.point) (roots := entry.roots) (inputs := entry.inputs)
    (matched := entry.matched) (readings := entry.readings) entry.compared).trans entry.position.property.symm

/-- Read the same saved image-to-physical comparison on the actual Point's signed output cache. -/
def valueAgreement (entry : ComponentPoint saved payment source coordinates sheet requested endpoint) :
    NamedEquivalent (Matching.get entry.matched entry.label).image.val.2.name
      (Occurrence.Samples.geometric (time := endpoint.parameter) (inside := endpoint.inside)
        entry.readings).toApproximation.toNamed :=
  Compared.value (point := entry.point) (roots := entry.roots) (inputs := entry.inputs)
    (matched := entry.matched) (readings := entry.readings) entry.compared

/-- Read the actual unit retained by this point's original reciprocal or higher observation.

Both branches project the already stored unit value. No component input,
normalization, root or sampler preparation is performed by this getter.
-/
@[expose] def unit (entry : ComponentPoint saved payment source coordinates sheet requested endpoint) :
    GeometricApproximation :=
  Observation.unit
    (sheets := sheets) (curve := curve) (prepared := prepared) (charts := charts)
    (coefficients := coefficients) (rows := rows) (start := start) (retained := retained)
    (neighborhoods := neighborhoods) (higher := higher) (movementStart := movementStart)
    (saved := saved) (extra := extra) (payment := payment) (source := source)
    (coordinates := coordinates) (sheet := sheet) (requested := requested) (endpoint := endpoint)
    (point := entry.point) entry.roots entry.inputs entry.matched entry.readings entry.compared entry.observation

/-- Read the same complete normalization cache from either actual observation branch.

The result retains both original power realizations, the actual scalar
product program and its operational comparison to the supplied saved unit.
Its point, signed source and independent program clocks are unchanged.
-/
@[expose] def normalization (entry : ComponentPoint saved payment source coordinates sheet requested endpoint) :
    NormalizedReadings
      (Occurrence.Samples.geometric (time := endpoint.parameter) (inside := endpoint.inside) entry.readings)
      entry.unit entry.point.val curve.infinityBasePower curve.infinityRootPower :=
  Observation.normalization
    (sheets := sheets) (curve := curve) (prepared := prepared) (charts := charts)
    (coefficients := coefficients) (rows := rows) (start := start) (retained := retained)
    (neighborhoods := neighborhoods) (higher := higher) (movementStart := movementStart)
    (saved := saved) (extra := extra) (payment := payment) (source := source)
    (coordinates := coordinates) (sheet := sheet) (requested := requested) (endpoint := endpoint)
    (point := entry.point) entry.roots entry.inputs entry.matched entry.readings entry.compared entry.observation

/-- Read the stored signed normalization program without preparing another observation. -/
@[expose] def program (entry : ComponentPoint saved payment source coordinates sheet requested endpoint) :
    GeometricApproximation := entry.normalization.program

/-- Read the stored unit-power program belonging to the same saved observation. -/
@[expose] def unitPower (entry : ComponentPoint saved payment source coordinates sheet requested endpoint) :
    GeometricApproximation := entry.normalization.unitPower.source

/-- The point's unit-power sample is the same sample of its saved normalization. -/
theorem unitPower_sample
    (entry : ComponentPoint saved payment source coordinates sheet requested endpoint) (index : Nat) :
    entry.unitPower.sample index = entry.normalization.unitPower.source.sample index := by
  rfl

/-- A saved normalization reading uses the same signed source sample and original boundary point.

Only the stored point's scalar equality changes the exact reciprocal
factor. The retained source program and its actual sample index are kept.
-/
theorem program_sample
    (entry : ComponentPoint saved payment source coordinates sheet requested endpoint) (index : Nat) :
    entry.program.sample index =
      (Occurrence.Samples.geometric (time := endpoint.parameter) (inside := endpoint.inside)
        entry.readings).sample index ^ curve.infinityBasePower *
      ((saved.occurrences.get source).point endpoint.parameter ^ curve.infinityRootPower)⁻¹ :=
  (entry.normalization.program_sample index).trans
    (congrArg (fun point : Canonical =>
      (Occurrence.Samples.geometric (time := endpoint.parameter) (inside := endpoint.inside)
        entry.readings).sample index ^ curve.infinityBasePower *
      (point ^ curve.infinityRootPower)⁻¹) entry.point.property.1)
end ComponentPoint

end PointSetup

end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
