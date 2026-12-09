module

public import Purelib.Curves.Superelliptic.Infinity.FibreMatching.Frame.SignedComparisonsHigherPower.Values
import Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates.Progressive.Geometric
import Purelib.Approximation.Gaussian.Name.Apart.Exact
import Purelib.Approximation.Gaussian.Name.Coherent.Division.Power
import Purelib.Approximation.Gaussian.Name.Coherent.Power
import Purelib.Curves.Superelliptic.Infinity.FibreMatching
import Purelib.RootIsolation.Power.Mesh.Edges.Coordinates
import Purelib.RootIsolation.Power.Frame.Preparation.Region
import Purelib.Curves.Superelliptic.Sheets.Construction
import Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts
import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.Curves.Superelliptic.Differentials.Polynomial
import Purelib.RootIsolation.Residual.Global.Assignment
import Purelib.RootIsolation.Power.Isolation
import Purelib.Curves.Superelliptic.Basic
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Polynomial.Geometry.Grid.ClearGrid
import Purelib.Polynomial.Clearance.Box.Region
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Approximation.Gaussian.Equivalence

open Purelib.Geometry

/-!
# Normalization of higher-power signed fibre comparisons

Each signed move compares its retained observations against the same selected vertex and infinity owners.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation

open Purelib
open Purelib.Data
open Purelib.Data.Fin (Bijection)
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial
open Purelib.Polynomial.Geometry.Grid (ClearGrid)
open Purelib.Polynomial.Clearance.Box.Region (RegionClearance)
open Purelib.RootIsolation
open Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates (Progressive)
open Purelib.RootIsolation.Progressive.Power.Frame
open Purelib.RootIsolation.Power.Frame.Preparation.Region (Budget)
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget (Vertices Mesh)
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.EdgeBank
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Riemann.RootContinuation
open RootOwnerFrames (NameSelection)
open Residual.Global.Assignment.Preparation (RootSelection)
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

namespace ParameterRoots.FibreMatchingAt

variable {requested : Nat} {roots : payment.ParameterRoots point outside requested} {inputs : roots.Inputs}

namespace SignedComparison

variable {matched : FibreMatchingAt roots inputs}
  {readings : Mesh.EdgeBank.Entry.SignedSamples budget mesh edgeBank entry member coordinates
    reversed sheet time inside}

section Normalization

variable (curve prepared charts roots inputs matched readings)

/-- Normalize the same saved signed output and exact paid point to its actual higher-power infinity unit.

The original comparison fixes the complete component/native occurrence.
Its saved quotient cache and retained input preparation supply the actual
parameter and unit values. The paid point derives its own apartness once;
the new normalization uses the original power/division operations and
preserves the original signed sample stream and comparison requests.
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
        (inputs.get (matched.matching.positions.get compared.choice.index).1
          (matched.matching.positions.get compared.choice.index).2).geometric.toApproximation)
        curve.infinityBasePower).name := by
  let matching := ParameterRoots.FibreMatchingAt.matching matched
  let label := compared.choice.index
  let position := (ParameterRoots.FibreMatching.positions matching).get label
  let index := roots.nativeIndex position.1 position.2
  let actualCoordinates := charts.coordinates position.1
  let parameter := roots.parameter index
  let preparation := inputs.preparation position.1 position.2
  let unitValue := Progressive.InputPreparation.geometric actualCoordinates parameter preparation
  have sameUnit : unitValue = (inputs.get position.1 position.2).geometric :=
    Progressive.InputPreparation.geometric_eq actualCoordinates parameter preparation
  let division := ParameterRoots.FibreMatching.division matching index
  let affine := ParameterRoots.FibreMatching.get matching label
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

end ParameterRoots.FibreMatchingAt

end SignedComparisons

end MatchedVertices

end OuterRadius

end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
