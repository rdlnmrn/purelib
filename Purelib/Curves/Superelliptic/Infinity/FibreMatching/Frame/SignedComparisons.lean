module

public import Purelib.Curves.Superelliptic.Infinity.FibreMatching.Frame.SignedComparisonsHigherPower.Normalization
import Purelib.Curves.Superelliptic.Infinity.FibreMatching
import Purelib.RootIsolation.Power.Localization
import Purelib.Approximation.Gaussian.Geometric.Equivalence
import Purelib.RootIsolation.Power.Mesh.Edges.Coordinates.Comparison
import Purelib.RootIsolation.Power.Mesh.Edges.Coordinates
import Purelib.RootIsolation.Power.Frame.Preparation.Region
import Purelib.RootIsolation.Power.Mesh.Transport
import Purelib.Curves.Superelliptic.Sheets.Construction
import Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts
import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.Curves.Superelliptic.Differentials.Polynomial
import Purelib.RootIsolation.Residual.Global.Stability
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
import Purelib.Geometry.Rational.Affine
import Purelib.Data.Fin.Bijection.Basic

open Purelib.Geometry

/-!
# Endpoint agreement of higher-power signed fibre comparisons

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

/-- Successive actual signed endpoint comparisons select the same original infinity label and compare both images.

Both endpoint programs use the same supplied infinity matching at the
shared base point. The first signed forward map supplies the second's
physical source label. Original vertex readbacks compare the actual
programs, and original localization stability identifies their backward
infinity labels. Neither sample family nor matching is reconstructed.
-/
def endpoint_images (matched : FibreMatchingAt roots inputs)
    {first last : Mesh.EdgeBank.Entry mesh.vertices}
    {firstMember : first ∈ edgeBank.entries} {lastMember : last ∈ edgeBank.entries}
    {firstCoordinates : Mesh.EdgeBank.Entry.Coordinates mesh first}
    {lastCoordinates : Mesh.EdgeBank.Entry.Coordinates mesh last}
    {firstReversed lastReversed : Bool} {initial : Fin sheets}
    {firstSamples : Mesh.EdgeBank.Entry.SignedSamples budget mesh edgeBank first firstMember firstCoordinates
      firstReversed initial 1 (by constructor <;> decide)}
    {lastSamples : Mesh.EdgeBank.Entry.SignedSamples budget mesh edgeBank last lastMember lastCoordinates lastReversed
      ((Mesh.EdgeBank.signedMatching first firstReversed).forward initial) 0 (by constructor <;> decide)}
    (firstAt : SignedComparison matched firstSamples) (lastAt : SignedComparison matched lastSamples) :
    {_comparison : NamedEquivalent (matched.matching.get firstAt.choice.index).image.val.1.name
        (matched.matching.get lastAt.choice.index).image.val.1.name ×
      NamedEquivalent (matched.matching.get firstAt.choice.index).image.val.2.name
        (matched.matching.get lastAt.choice.index).image.val.2.name //
      firstAt.choice.index = lastAt.choice.index} := by
  have firstPoint : point = (Mesh.EdgeBank.signedKey first firstReversed).2 :=
    firstAt.point_eq.trans ((first.signedPoint_eq firstReversed 1).trans
      (Rational.Affine.line_one _ _))
  have lastPoint : point = (Mesh.EdgeBank.signedKey last lastReversed).1 :=
    lastAt.point_eq.trans ((last.signedPoint_eq lastReversed 0).trans
      (Rational.Affine.line_zero _ _))
  let endpoint := Mesh.EdgeBank.Entry.SignedSamples.endpoint_equivalent budget mesh edgeBank first last
    firstMember lastMember firstCoordinates lastCoordinates firstReversed lastReversed (firstPoint.symm.trans lastPoint)
    initial firstSamples lastSamples
  let firstSource := Entry.Samples.geometric (mesh := mesh) (bank := edgeBank) (member := firstMember)
    (inside := Mesh.EdgeBank.Entry.orientedTime_inside firstReversed (time := 1) (by constructor <;> decide))
      firstSamples
  let lastSource := Entry.Samples.geometric (mesh := mesh) (bank := edgeBank) (member := lastMember)
    (inside := Mesh.EdgeBank.Entry.orientedTime_inside lastReversed (time := 0) (by constructor <;> decide)) lastSamples
  have owners := RootSelection.owner_eq_of_equivalent
    firstAt.selection lastAt.selection
    (GeometricApproximation.equivalent_of_named firstSource lastSource endpoint)
  have sameOwner : Power.Localization.ownerIndex firstAt.selection =
      Power.Localization.ownerIndex lastAt.selection :=
    Fin.ext (congrArg (fun index => index.val) owners)
  have labels : firstAt.choice.index = lastAt.choice.index :=
    firstAt.backward.trans
      ((congrArg matched.matching.bijection.backward sameOwner).trans lastAt.backward.symm)
  let firstImage := matched.matching.get firstAt.choice.index
  let lastImage := matched.matching.get lastAt.choice.index
  let bases := firstImage.baseEquivalent.trans lastImage.baseEquivalent.symm
  let values := firstAt.value.trans (endpoint.trans lastAt.value.symm)
  exact ⟨(bases, values), labels⟩

end SignedComparison

end ParameterRoots.FibreMatchingAt

end SignedComparisons

end MatchedVertices

end OuterRadius

end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
