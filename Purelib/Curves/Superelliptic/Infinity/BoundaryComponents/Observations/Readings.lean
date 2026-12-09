module

public import Purelib.Curves.Superelliptic.Infinity.BoundaryComponents.Observations.SourceComparison
public import Purelib.Curves.Superelliptic.Infinity.BoundaryComponents.Normalization
import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.Curves.Superelliptic.Basic
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Geometric.Coherent.Comparison
import Purelib.Data.Fin.Bijection.Decomposition.Positions

open Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation.OuterRadius

/-!
# Retained component and normalization readings

A signed observation holds the original selected position and unit. Its normalization
retains both original power programs and compares them at independently paid indices.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Data.Fin.Bijection.CompleteDecomposition (Position)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}

section PointViews

variable {saved : BoundaryGrid retained neighborhoods higher movementStart}
  {extra : Option (List Rational)} {payment : OuterRadius retained extra}
  {source : Fin saved.sources.positions.length}
  {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets}
  {time : Rational} {inside : 0 ≤ time ∧ time ≤ 1}
  {point : Canonical} {outside : payment.radius.val ^ 2 ≤ normSq point} {requested : Nat}
  {roots : payment.ParameterRoots point outside requested} {inputs : roots.Inputs}
  {matched : ParameterRoots.FibreMatchingAt roots inputs}
  {readings : Occurrence.Samples (saved.occurrences.get source) coordinates sheet time inside}

/-- The actual saved position, unit and power/product observations for one signed source.

The first field retains the original typed component/native position
with its exact selected-position identity. The unit field uses that
stored value before the same normalization program and comparisons.
-/
@[expose] def ComponentObservation
    (compared : SourceComparison saved payment source coordinates sheet roots inputs matched readings) : Type 1 :=
  (position : {value : Position prepared.components.decomposition // value = compared.position}) ×
    (unit : {value : GeometricApproximation // value =
      (inputs.get position.val.1 position.val.2).geometric}) ×
        NormalizedReadings readings.geometric unit.val point curve.infinityBasePower curve.infinityRootPower

namespace ComponentObservation

variable {compared : SourceComparison saved payment source coordinates sheet roots inputs matched readings}

/-- Read the actual retained typed position and its original selection identity. -/
def position (observation : ComponentObservation compared) :
    {value : Position prepared.components.decomposition // value = compared.position} := observation.1

/-- The retained typed position is the original comparison's selected position. -/
theorem position_eq (observation : ComponentObservation compared) :
    observation.position.val = compared.position := observation.position.property

/-- The retained position's first coordinate is the original selected component. -/
theorem component_eq (observation : ComponentObservation compared) :
    observation.position.val.1 = compared.component :=
  congrArg (fun actual : Position prepared.components.decomposition => actual.1) observation.position_eq

/-- Read the same materialized unit at the actual retained typed position. -/
def unit (observation : ComponentObservation compared) :
    {value : GeometricApproximation // value =
      (inputs.get observation.position.val.1 observation.position.val.2).geometric} := observation.2.1

/-- The retained unit is the output at the original selected input occurrence.

Only the stored position identity transports this defining readback.
The original input vector and geometric output remain unchanged.
-/
theorem unit_eq (observation : ComponentObservation compared) :
    observation.unit.val = (inputs.get compared.position.1 compared.position.2).geometric :=
  observation.unit.property.trans
    (congrArg (fun actual : Position prepared.components.decomposition =>
      (inputs.get actual.1 actual.2).geometric) observation.position_eq)

/-- Read the original normalized product, both power caches and their operational comparison. -/
def normalization (observation : ComponentObservation compared) :
    NormalizedReadings readings.geometric observation.unit.val point curve.infinityBasePower curve.infinityRootPower :=
  observation.2.2

/-- The saved unit-power reading is the actual retained input output at the same index.

The observation's pointwise power readback and stored unit identity
preserve the original input preparation and its native position. No
comparison request or resampling index is changed by this equality.
-/
theorem unit_power_sample (observation : ComponentObservation compared) (index : Nat) :
    observation.normalization.unitPower.source.sample index =
      (inputs.get compared.position.1 compared.position.2).geometric.sample index ^ curve.infinityBasePower :=
  (observation.normalization.unit_sample index).trans
    (congrArg (fun actual : GeometricApproximation => actual.sample index ^ curve.infinityBasePower)
      observation.unit_eq)

end ComponentObservation

end PointViews

end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
