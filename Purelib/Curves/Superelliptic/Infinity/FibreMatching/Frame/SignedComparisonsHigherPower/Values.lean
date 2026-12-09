module

public import Purelib.Curves.Superelliptic.Infinity.FibreMatching.Frame.SignedComparisonsHigherPower.Inputs
import Purelib.Curves.Superelliptic.Infinity.FibreMatching
import Purelib.RootIsolation.Power.Localization
import Purelib.RootIsolation.Power.Mesh.Edges.Coordinates
import Purelib.RootIsolation.Power.Frame.Preparation.Region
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
import Purelib.Data.Fin.Bijection.Basic

open Purelib.Geometry

/-!
# Readbacks of higher-power signed fibre comparisons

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

/-- Read the original localized reading of the same actual geometric y program. -/
@[expose] def selection (compared : SignedComparison matched readings) :
    matched.matching.localized.val.RootSelection
      (Entry.Samples.geometric (mesh := mesh) (bank := edgeBank) (member := member)
        (inside := Mesh.EdgeBank.Entry.orientedTime_inside reversed inside) readings) := compared.selected

/-- Read the same original backward-labelled infinity occurrence and its whole-program y comparison. -/
@[expose] def choice (compared : SignedComparison matched readings) :
    NameSelection (fun label => (matched.matching.get label).image.val.2.name)
      (Entry.Samples.value (mesh := mesh) (bank := edgeBank) (member := member)
        (inside := Mesh.EdgeBank.Entry.orientedTime_inside reversed inside) readings).name :=
  compared.located.val

/-- The retained infinity label is the actual original ordinary matching's backward image of this owner. -/
theorem backward (compared : SignedComparison matched readings) :
    compared.choice.index = matched.matching.bijection.backward (Power.Localization.ownerIndex compared.selection) :=
  compared.located.property.1

/-- The actual matching point is the same signed affine reading as the original sample cache. -/
theorem point_eq (compared : SignedComparison matched readings) : point = entry.signedPoint reversed time :=
  compared.located.property.2

/-- Read the retained x-image comparison with the actual original signed input program. -/
@[expose] def base (compared : SignedComparison matched readings) :
    NamedEquivalent (matched.matching.get compared.choice.index).image.val.1.name
      (CoherentNamed.ofApproximation
        (Entry.Samples.input (mesh := mesh) (bank := edgeBank) (member := member)
          (inside := Mesh.EdgeBank.Entry.orientedTime_inside reversed inside) readings).toApproximation).name :=
  compared.baseEquivalent

/-- Compare the same selected infinity y image with the actual original signed output program. -/
def value (compared : SignedComparison matched readings) :
    NamedEquivalent (matched.matching.get compared.choice.index).image.val.2.name
      (Entry.Samples.value (mesh := mesh) (bank := edgeBank) (member := member)
        (inside := Mesh.EdgeBank.Entry.orientedTime_inside reversed inside) readings).name :=
  compared.choice.equivalent.symm

end SignedComparison

end ParameterRoots.FibreMatchingAt

end SignedComparisons

end MatchedVertices

end OuterRadius

end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
