module

public import Purelib.Curves.Superelliptic.Infinity.FibreMatching.Frame.SignedComparisonsReciprocal.Values
import Purelib.Curves.Superelliptic.Infinity.FibreMatching.AffineSelection
import Purelib.Curves.Superelliptic.Infinity.Reciprocal.OuterRadius.Parameters
import Purelib.RootIsolation.Power.Mesh.Edges.Coordinates
import Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates.Progressive.Geometric
import Purelib.Approximation.Gaussian.Name.Apart.Exact
import Purelib.Approximation.Gaussian.Name.Coherent.Division.Power
import Purelib.Approximation.Gaussian.Name.Coherent.Power
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Approximation.Gaussian.Equivalence

/-!
# Normalization of signed reciprocal comparisons

Each signed move compares its retained observations against the same selected vertex and infinity owners.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial
open Purelib.Polynomial.Geometry.Grid (ClearGrid)
open Purelib.Polynomial.Clearance.Box.Region (RegionClearance)
open Purelib.RootIsolation
open Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates (Progressive)
open Purelib.RootIsolation.Power.Frame.Preparation.Region (Budget)
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget (Vertices Mesh)
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.EdgeBank
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)

variable {sheets : Nat} {curve : Curve sheets}
  {baseAmbient : Box} {cell : ClearGrid.Cell curve.polynomial baseAmbient}
  {clearance : RegionClearance curve.polynomial cell.box}
  {budget : Budget cell clearance curve.rootDegree}

namespace OuterRadius

section MatchedVertices

variable {prepared : RootProducts curve} {charts : ComponentCoordinates prepared}
  {coefficients : GaussianVector curve.differentialDimension} {rows : curve.RowPolynomials coefficients}
  {start : Nat} {retained : ReciprocalPreparation charts rows start}
  {extra : Option (List Fraction.Rational)} {payment : OuterRadius retained extra}
  {point : Canonical} {outside : payment.radius.val ^ 2 ≤ Gaussian.Norm.Basic.normSq point}

section SignedComparisons

variable {mesh : Mesh budget} {edgeBank : Mesh.EdgeBank mesh} {entry : Mesh.EdgeBank.Entry mesh.vertices}
  {member : entry ∈ edgeBank.entries} {coordinates : Mesh.EdgeBank.Entry.Coordinates mesh entry}
  {reversed : Bool} {sheet : Fin sheets} {time : Fraction.Rational} {inside : 0 ≤ time ∧ time ≤ 1}

namespace ReciprocalInputs.FibreMatchingAt

variable {one : curve.infinityBasePower = 1} {inputs : payment.ReciprocalInputs point outside one}

namespace SignedComparison

variable {matched : FibreMatchingAt inputs}
  {readings : Mesh.EdgeBank.Entry.SignedSamples budget mesh edgeBank entry member coordinates
    reversed sheet time inside}

section Normalization

variable (curve prepared charts inputs matched readings)

/-- Normalize the same saved reciprocal-branch signed output to its actual retained component unit.

The original chosen component and shared division preparation are read
from the supplied matching. Its retained input preparation supplies the
same unit value; the paid point derives the exact denominator apartness.
Only a new owned normalization program is constructed, while the signed
samples, original image and both channel comparisons remain unchanged.
-/
def normalized_equivalent (compared : SignedComparison matched readings) :
    NamedEquivalent
      (CoherentNamed.divPower
        (Name.Coherent.Power.namedPower
          (Entry.Samples.value (mesh := mesh) (bank := edgeBank) (member := member)
            (inside := Mesh.EdgeBank.Entry.orientedTime_inside reversed inside) readings) curve.infinityBasePower)
        (CoherentNamed.Coherence.exact point)
        (Name.Apart.Exact.exactApart point (payment.reciprocal_bound outside).1) curve.infinityRootPower).name
      (Name.Coherent.Power.namedPower (CoherentNamed.ofApproximation
        (inputs.get compared.choice.index).geometric.toApproximation) curve.infinityBasePower).name := by
  let matching := ReciprocalInputs.FibreMatchingAt.matching matched
  let component := compared.choice.index
  let actualCoordinates := charts.coordinates component
  let preparation := inputs.preparation component
  let unitValue := Progressive.InputPreparation.geometric actualCoordinates inputs.parameter.val preparation
  have sameUnit : unitValue = (inputs.get component).geometric :=
    Progressive.InputPreparation.geometric_eq actualCoordinates inputs.parameter.val preparation
  let division := ReciprocalInputs.FibreMatching.division matching
  let affine := ReciprocalInputs.FibreMatching.get matching component
  let observed := Entry.Samples.value (mesh := mesh) (bank := edgeBank) (member := member)
    (inside := Mesh.EdgeBank.Entry.orientedTime_inside reversed inside) readings
  let base := CoherentNamed.Coherence.exact point
  let baseApart := Name.Apart.Exact.exactApart point (payment.reciprocal_bound outside).1
  let normalized := AffineSelection.normalized_equivalent affine division unitValue sameUnit base observed baseApart
    affine.baseEquivalent compared.value
  exact normalized.transport rfl
    (congrArg (fun source : GeometricApproximation =>
      (Name.Coherent.Power.namedPower (CoherentNamed.ofApproximation source.toApproximation)
        curve.infinityBasePower).name) sameUnit)

end Normalization

end SignedComparison

end ReciprocalInputs.FibreMatchingAt

end SignedComparisons

end MatchedVertices

end OuterRadius

end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
