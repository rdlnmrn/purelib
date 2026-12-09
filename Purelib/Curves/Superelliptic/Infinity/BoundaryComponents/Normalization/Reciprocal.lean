module

public import Purelib.Curves.Superelliptic.Infinity.BoundaryComponents.Normalization
public import Purelib.Curves.Superelliptic.Infinity.Boundary
import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.Curves.Superelliptic.Basic
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Curves.Superelliptic.Infinity.FibreMatching.AffineSelection
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Name.Apart.Exact

open Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation.OuterRadius

/-!
# Normalization on the reciprocal branch

The original reciprocal matching supplies the selected component and signed samples.
Its actual unit value accompanies its checked readback from the original input preparation.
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
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}

namespace NormalizedReadings

/-- Normalize one actual reciprocal-branch signed observation using its supplied retained unit value.

The same ordinary matching supplies its shared division and selected
component entry. The actual unit and its cache readback are value
arguments; the original normalization producer retains both powers,
product program and operational comparison without another input bank.
-/
def ofReciprocal
    {sheets : Nat} (curve : Curve sheets) (prepared : RootProducts curve)
    (charts : ComponentCoordinates prepared) {coefficients : GaussianVector curve.differentialDimension}
    {rows : curve.RowPolynomials coefficients} {start : Nat}
    {retained : ReciprocalPreparation charts rows start}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
    (saved : BoundaryGrid retained neighborhoods higher movementStart)
    {extra : Option (List Rational)} {payment : OuterRadius retained extra}
    {source : Fin saved.sources.positions.length}
    {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets}
    {point : Canonical} {outside : payment.radius.val ^ 2 ≤ normSq point}
    {one : curve.infinityBasePower = 1}
    (inputs : payment.ReciprocalInputs point outside one)
    (matched : OuterRadius.ReciprocalInputs.FibreMatchingAt inputs)
    {time : Rational} {inside : 0 ≤ time ∧ time ≤ 1}
    (readings : Occurrence.Samples (saved.occurrences.get source) coordinates sheet time inside)
    (compared :
      let occurrence := saved.occurrences.get source
      let original := saved.meshes.cells.get occurrence.face
      OuterRadius.ReciprocalInputs.FibreMatchingAt.SignedComparison
        (budget := original.budget.withDepthFloor original.comparison.floor
          |>.withDepthFloor saved.meshes.refined.depth)
        (mesh := saved.meshes.refined.mesh occurrence.face)
        (edgeBank := saved.meshes.refined.moves occurrence.face)
        (entry := occurrence.entry.1) (member := occurrence.bank_member) (coordinates := coordinates)
        (reversed := occurrence.entry.2) (sheet := sheet) (time := time) (inside := inside) matched readings)
    (unit : GeometricApproximation)
    (unit_eq : unit = (inputs.get compared.choice.index).geometric) :
    NormalizedReadings readings.geometric unit point curve.infinityBasePower curve.infinityRootPower := by
  let component := ReciprocalInputs.FibreMatchingAt.SignedComparison.choice compared |>.index
  let matching := ReciprocalInputs.FibreMatchingAt.matching matched
  let division := matching.division
  let affine := matching.get component
  let sourceValue := Occurrence.Samples.geometric (time := time) (inside := inside) readings
  let observed := CoherentNamed.ofApproximation sourceValue.toApproximation
  have valueRead : NamedEquivalent affine.image.val.2.name observed.name :=
    ReciprocalInputs.FibreMatchingAt.SignedComparison.value compared
  have pointNonzero : point ≠ 0 := (payment.reciprocal_bound outside).1
  let apart := Name.Apart.Exact.exactApart point pointNonzero
  let named := OuterRadius.AffineSelection.normalized_equivalent affine division unit unit_eq
    (CoherentNamed.Coherence.exact point) observed apart affine.baseEquivalent valueRead
  exact prepareNormalizedReadings sourceValue unit point pointNonzero
    apart curve.infinityBasePower curve.infinityRootPower named

end NormalizedReadings

end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
