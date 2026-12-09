module

public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Matching
import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.Curves.Superelliptic.Basic
import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Fin.Bijection.Decomposition.Positions
import Purelib.Data.Rat.Fraction
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Curves.Superelliptic.Infinity.BoundaryComponents.Observations.SourceComparison
import Purelib.Curves.Superelliptic.Infinity.FibreMatching
import Purelib.Curves.Superelliptic.Infinity.FibreMatching.Reciprocal
import Purelib.Curves.Superelliptic.Infinity.FibreMatching.HigherPower
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Equivalence
public import Purelib.Curves.Superelliptic.Infinity.BoundaryComponents.Normalization
import Purelib.Curves.Superelliptic.Infinity.BoundaryComponents.Normalization.Reciprocal
import Purelib.Data.Nat.Positive
import Purelib.Data.Gaussian.Field
import Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates.Progressive.Geometric

/-!
# Retained signed observations of boundary points

The actual selected position indexes its stored unit and the normalization
of the same signed samples in both parameter branches.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open OuterRadius
open OuterRadius.ReciprocalInputs
open Purelib
open Purelib.Data
open Purelib.Data.Fin.Bijection.CompleteDecomposition (Position)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_nonneg)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Approximation.Gaussian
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

namespace Compared

/-- Read the selected original component occurrence of the actual signed comparison.

The reciprocal case retains its selected component and original singleton
local position. The higher case reads the original complete matching's
selected component/native position. Neither case infers continuation.
-/
@[expose] def position {point : Point saved payment source endpoint}
    {roots : Roots (requested := requested) point} {inputs : Inputs (point := point) roots}
    {matched : Matching (point := point) roots inputs}
    {readings : Readings (saved := saved) (source := source) (coordinates := coordinates)
      (sheet := sheet) (endpoint := endpoint)}
    (compared : Compared (point := point) roots inputs matched readings) :
    Position prepared.components.decomposition :=
  PSum.casesOn (motive := fun roots =>
      (inputs : Inputs (point := point) roots) → (matched : Matching (point := point) roots inputs) →
        Compared (point := point) roots inputs matched readings → Position prepared.components.decomposition) roots
    (fun linear _inputs _matched compared =>
      reciprocalPosition (prepared := prepared) linear.1
        (FibreMatchingAt.SignedComparison.choice compared).index)
    (fun _original _inputs _matched compared => SourceComparison.position compared)
    inputs matched compared

/-- Read the actual signed comparison's component key from its retained position. -/
@[expose] def component {point : Point saved payment source endpoint}
    {roots : Roots (requested := requested) point} {inputs : Inputs (point := point) roots}
    {matched : Matching (point := point) roots inputs}
    {readings : Readings (saved := saved) (source := source) (coordinates := coordinates)
      (sheet := sheet) (endpoint := endpoint)}
    (compared : Compared (point := point) roots inputs matched readings) :
    Fin prepared.components.components.length := (position compared).1

/-- Read the actual retained source label of the signed matching branch. -/
@[expose] def label {point : Point saved payment source endpoint}
    {roots : Roots (requested := requested) point} {inputs : Inputs (point := point) roots}
    {matched : Matching (point := point) roots inputs}
    {readings : Readings (saved := saved) (source := source) (coordinates := coordinates)
      (sheet := sheet) (endpoint := endpoint)}
    (compared : Compared (point := point) roots inputs matched readings) : Matching.Label roots :=
  PSum.casesOn (motive := fun roots =>
      (inputs : Inputs (point := point) roots) → (matched : Matching (point := point) roots inputs) →
        Compared (point := point) roots inputs matched readings → Matching.Label roots) roots
    (fun _linear _inputs _matched compared =>
      (FibreMatchingAt.SignedComparison.choice compared).index)
    (fun _original _inputs _matched compared =>
      (ParameterRoots.FibreMatchingAt.SignedComparison.choice compared).index)
    inputs matched compared

/-- The original signed choice selects that same retained branch position. -/
theorem position_selected {point : Point saved payment source endpoint}
    {roots : Roots (requested := requested) point} {inputs : Inputs (point := point) roots}
    {matched : Matching (point := point) roots inputs}
    {readings : Readings (saved := saved) (source := source) (coordinates := coordinates)
      (sheet := sheet) (endpoint := endpoint)}
    (compared : Compared (point := point) roots inputs matched readings) :
    Matching.position matched (label compared) = position compared :=
  PSum.casesOn (motive := fun roots =>
      (inputs : Inputs (point := point) roots) → (matched : Matching (point := point) roots inputs) →
        (compared : Compared (point := point) roots inputs matched readings) →
          Matching.position matched (label compared) = position compared) roots
    (fun _linear _inputs _matched _compared => rfl)
    (fun _original _inputs _matched compared => (SourceComparison.position_selected compared).symm)
    inputs matched compared

/-- Read the original image-to-physical y comparison at the same selected branch label. -/
def value {point : Point saved payment source endpoint}
    {roots : Roots (requested := requested) point} {inputs : Inputs (point := point) roots}
    {matched : Matching (point := point) roots inputs}
    {readings : Readings (saved := saved) (source := source) (coordinates := coordinates)
      (sheet := sheet) (endpoint := endpoint)}
    (compared : Compared (point := point) roots inputs matched readings) :
    NamedEquivalent (Matching.get matched (label compared)).image.val.2.name
      (Occurrence.Samples.geometric (time := endpoint.parameter) (inside := endpoint.inside)
        readings).toApproximation.toNamed :=
  PSum.casesOn (motive := fun roots =>
      (inputs : Inputs (point := point) roots) → (matched : Matching (point := point) roots inputs) →
        (compared : Compared (point := point) roots inputs matched readings) →
          NamedEquivalent (Matching.get matched (label compared)).image.val.2.name
            (Occurrence.Samples.geometric (time := endpoint.parameter) (inside := endpoint.inside)
              readings).toApproximation.toNamed) roots
    (fun _linear _inputs _matched compared =>
      FibreMatchingAt.SignedComparison.value compared)
    (fun _original _inputs _matched compared =>
      ParameterRoots.FibreMatchingAt.SignedComparison.value compared)
    inputs matched compared

end Compared

end ComponentPoint

end PointSetup

end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation

end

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
open Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates (Progressive)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)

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

/-- The same selected unit and saved normalization in either actual parameter branch. -/
@[expose] def Observation {point : Point saved payment source endpoint}
    (roots : Roots (requested := requested) point) (inputs : Inputs (point := point) roots)
    (matched : Matching (point := point) roots inputs)
    (readings : Readings (saved := saved) (source := source) (coordinates := coordinates)
      (sheet := sheet) (endpoint := endpoint))
    (compared : Compared (point := point) roots inputs matched readings) : Type 1 :=
  (position : {value : Position prepared.components.decomposition // value = Compared.position compared}) ×
    (unit : {value : GeometricApproximation // value = (Inputs.get inputs position.val.1 position.val.2).geometric}) ×
      NormalizedReadings
        (Occurrence.Samples.geometric (time := endpoint.parameter) (inside := endpoint.inside) readings)
        unit.val point.val curve.infinityBasePower curve.infinityRootPower

namespace Observation

/-- Retain a singleton position, its original unit and the normalization of the same signed program. -/
private def reciprocalFields {sheets : Nat} {curve : Curve sheets} (prepared : RootProducts curve)
    (one : curve.infinityBasePower = 1) (component : Fin prepared.components.components.length)
    (unitAt : Fin prepared.components.components.length → GeometricApproximation)
    (source unit : GeometricApproximation) (point : Canonical)
    (unitRead : unit = unitAt component)
    (normalized : NormalizedReadings source unit point curve.infinityBasePower curve.infinityRootPower) :
    (position : {value : Position prepared.components.decomposition //
      value = reciprocalPosition (prepared := prepared) one component}) ×
      (retainedUnit : {value : GeometricApproximation // value = unitAt position.val.1}) ×
        NormalizedReadings source retainedUnit.val point curve.infinityBasePower curve.infinityRootPower :=
  ⟨⟨reciprocalPosition (prepared := prepared) one component, rfl⟩, ⟨unit, unitRead⟩, normalized⟩

/-- Normalize the actual signed reciprocal observation into its original component unit view.

The retained signed samples and comparison select the same original
component and input preparation. Their original unit readback supplies
one normalization, while scalar position transport identifies the same
stored component key. Parameter and ordinary-matching values stay intact.
-/
def ofReciprocal
    {sheets : Nat} (curve : Curve sheets) (prepared : RootProducts curve)
    (charts : ComponentCoordinates prepared) {coefficients : GaussianVector curve.differentialDimension}
    (rows : curve.RowPolynomials coefficients) {start : Nat}
    (retained : ReciprocalPreparation charts rows start)
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
    (saved : BoundaryGrid retained neighborhoods higher movementStart)
    {extra : Option (List Rational)} (payment : OuterRadius retained extra)
    (source : Fin saved.sources.positions.length)
    (coordinates : Occurrence.Coordinates (saved.occurrences.get source)) (sheet : Fin sheets)
    (requested : Nat) (endpoint : Subdivision.Endpoint)
    (point : Point saved payment source endpoint) (one : curve.infinityBasePower = 1)
    (inputs : payment.ReciprocalInputs point.val point.property.2 one)
    (matched : ReciprocalInputs.FibreMatchingAt inputs)
    (degree : {value : Nat.Positive.RootDegree // value.value = curve.infinityBasePower})
    (readings : Readings (saved := saved) (source := source) (coordinates := coordinates)
      (sheet := sheet) (endpoint := endpoint))
    (compared : Compared (point := point) (requested := requested)
      (PSum.inl ⟨one, degree⟩) (ULift.up inputs) matched readings)
    : Observation (point := point) (requested := requested)
      (PSum.inl ⟨one, degree⟩) (ULift.up inputs) matched readings compared := by
  let component : Fin prepared.components.components.length :=
    (FibreMatchingAt.SignedComparison.choice compared).index
  let actualCoordinates := charts.coordinates component
  let preparation := OuterRadius.ReciprocalInputs.preparation inputs component
  let unit : GeometricApproximation := Progressive.InputPreparation.geometric actualCoordinates
    (OuterRadius.ReciprocalInputs.parameter inputs).val preparation
  have unitRead : unit = (OuterRadius.ReciprocalInputs.get inputs component).geometric :=
    Progressive.InputPreparation.geometric_eq actualCoordinates
      (OuterRadius.ReciprocalInputs.parameter inputs).val preparation
  let normalized : NormalizedReadings
      (Occurrence.Samples.geometric (time := endpoint.parameter) (inside := endpoint.inside) readings)
      unit point.val curve.infinityBasePower curve.infinityRootPower :=
    NormalizedReadings.ofReciprocal (sheets := sheets) curve prepared charts
      (coefficients := coefficients) (rows := rows) (start := start) (retained := retained)
      (neighborhoods := neighborhoods) (higher := higher) (movementStart := movementStart) saved
      (extra := extra) (payment := payment) (source := source) (coordinates := coordinates) (sheet := sheet)
      (point := point.val) (outside := point.property.2) (one := one) inputs matched
      (time := endpoint.parameter) (inside := endpoint.inside) readings compared unit unitRead
  exact reciprocalFields prepared one component
    (fun index => (OuterRadius.ReciprocalInputs.get inputs index).geometric)
    (Occurrence.Samples.geometric (time := endpoint.parameter) (inside := endpoint.inside) readings)
    unit point.val unitRead normalized

end Observation

end ComponentPoint

end PointSetup

end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation

end
