module

public import Purelib.Curves.Superelliptic.Infinity.FibreMatching.Frame.Vertices.Reciprocal
import Purelib.Approximation.Gaussian.Name.Coherent.Power
import Purelib.Curves.Superelliptic.Infinity.FibreMatching
import Purelib.RootIsolation.Power.Localization
import Purelib.RootIsolation.Power.Mesh.Edges.Coordinates
import Purelib.RootIsolation.Power.Frame.Preparation.Region
import Purelib.RootIsolation.Progressive.Power.Frame.Preparation.Products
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
import Purelib.Approximation.Gaussian.Geometric.Coherent.Comparison
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Data.Fin.Bijection.Basic

open Purelib.Geometry

/-!
# Signed reciprocal fibre sample comparisons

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

namespace ReciprocalInputs.FibreMatchingAt

variable {one : curve.infinityBasePower = 1} {inputs : payment.ReciprocalInputs point outside one}

/-- The same signed inverse samples, ordinary matching and actual backward-labelled infinity choice.

The original localized root reading and original NameSelection retain
whole-program y agreement at the selected inverse label. The additional
comparison keeps the x image tied to the actual signed input program.
The two original input values and their scalar site identity are retained.
-/
@[expose] def SignedComparison (matched : FibreMatchingAt inputs)
    (readings : Mesh.EdgeBank.Entry.SignedSamples budget mesh edgeBank entry member coordinates
      reversed sheet time inside) :
    Type 2 :=
  {originals : FibreMatchingAt inputs × Mesh.EdgeBank.Entry.SignedSamples budget mesh edgeBank
      entry member coordinates reversed sheet time inside //
        originals.1 = matched ∧ originals.2 = readings} ×
    ((selected : matched.matching.localized.val.RootSelection
      (Entry.Samples.geometric (mesh := mesh) (bank := edgeBank) (member := member)
        (inside := Mesh.EdgeBank.Entry.orientedTime_inside reversed inside) readings)) ×
      ((located : {chosen : NameSelection
        (fun label => (matched.matching.get label).image.val.2.name)
        (Entry.Samples.value (mesh := mesh) (bank := edgeBank) (member := member)
          (inside := Mesh.EdgeBank.Entry.orientedTime_inside reversed inside) readings).name //
          chosen.index = matched.matching.bijection.backward (Power.Localization.ownerIndex selected) ∧
            point = entry.signedPoint reversed time}) ×
        NamedEquivalent (matched.matching.get located.val.index).image.val.1.name
          (CoherentNamed.ofApproximation
            (Entry.Samples.input (mesh := mesh) (bank := edgeBank) (member := member)
              (inside := Mesh.EdgeBank.Entry.orientedTime_inside reversed inside) readings).toApproximation).name))

namespace SignedComparison

variable {matched : FibreMatchingAt inputs}
  {readings : Mesh.EdgeBank.Entry.SignedSamples budget mesh edgeBank entry member coordinates
    reversed sheet time inside}

/-- Read the retained ordinary matching and signed sample cache tied to the supplied arguments. -/
@[expose] def originals (compared : SignedComparison matched readings) :
    {originals : FibreMatchingAt inputs × Mesh.EdgeBank.Entry.SignedSamples budget mesh edgeBank
      entry member coordinates reversed sheet time inside //
        originals.1 = matched ∧ originals.2 = readings} :=
  compared.1

/-- Read the localized root reading of the signed moving geometric y program. -/
@[expose] def selected (compared : SignedComparison matched readings) :
    matched.matching.localized.val.RootSelection
      (Entry.Samples.geometric (mesh := mesh) (bank := edgeBank) (member := member)
        (inside := Mesh.EdgeBank.Entry.orientedTime_inside reversed inside) readings) :=
  compared.2.1

/-- Read the backward-labelled infinity occurrence selection together with its label and site equations. -/
@[expose] def located (compared : SignedComparison matched readings) :
    {chosen : NameSelection
      (fun label => (matched.matching.get label).image.val.2.name)
      (Entry.Samples.value (mesh := mesh) (bank := edgeBank) (member := member)
        (inside := Mesh.EdgeBank.Entry.orientedTime_inside reversed inside) readings).name //
        chosen.index = matched.matching.bijection.backward (Power.Localization.ownerIndex compared.selected) ∧
          point = entry.signedPoint reversed time} :=
  compared.2.2.1

/-- Read the x-image named equivalence comparing the chosen infinity base image with the signed input. -/
@[expose] def baseEquivalent (compared : SignedComparison matched readings) :
    NamedEquivalent (matched.matching.get compared.located.val.index).image.val.1.name
      (CoherentNamed.ofApproximation
        (Entry.Samples.input (mesh := mesh) (bank := edgeBank) (member := member)
          (inside := Mesh.EdgeBank.Entry.orientedTime_inside reversed inside) readings).toApproximation).name :=
  compared.2.2.2

end SignedComparison

/-- Select the actual signed moving program in the same saved ordinary fibre and compare both infinity images.

The original curve equation supplies localization without a new isolation
or source bank. The original matching's stored backward map chooses the
actual infinity occurrence. The scalar site readback identifies the exact
same point; it supplies no analytic matching or continuation premise.
-/
def compareSignedSamples (matched : FibreMatchingAt inputs)
    (readings : Mesh.EdgeBank.Entry.SignedSamples budget mesh edgeBank entry member coordinates
      reversed sheet time inside)
    (point_eq : point = entry.signedPoint reversed time) : SignedComparison matched readings := by
  let fibre := matched.fibre
  let matching := matched.matching
  let source := Entry.Samples.geometric (mesh := mesh) (bank := edgeBank) (member := member)
      (inside := Mesh.EdgeBank.Entry.orientedTime_inside reversed inside) readings
  let input := Entry.Samples.input (mesh := mesh) (bank := edgeBank) (member := member)
      (inside := Mesh.EdgeBank.Entry.orientedTime_inside reversed inside) readings
  have radicand_eq : curve.polynomial.eval (entry.signedPoint reversed time) = fibre.radicand.val :=
    (congrArg curve.polynomial.eval point_eq).symm.trans fibre.radicand.property.1.symm
  let equation := (Mesh.EdgeBank.Entry.SignedSamples.curve_equation (mesh := mesh) (bank := edgeBank) (member := member)
    readings).transport rfl
      (congrArg (fun parameter : Canonical => (CoherentNamed.Coherence.exact parameter).name) radicand_eq)
  let selected := Power.Localization.selectRoot fibre.radicand.property.2 curve.rootDegree
    curve.sheetsAtLeastTwo matching.localized.val source equation
  let owner := Power.Localization.ownerIndex selected
  let label := matching.bijection.backward owner
  let affine := matching.get label
  have owner_eq : affine.owner = owner :=
    (matching.forward label).symm.trans (matching.bijection.forward_backward owner)
  let output := fibre.frame.selected_output fibre.family fibre.outputs matching.localized.val
    matching.localized.property source selected
  let imageOutput := (affine.valueEquivalent.trans affine.outputEquivalent).transport rfl
    (congrArg (fun index : Fin sheets => (fibre.outputs.get index).val.toApproximation.toNamed) owner_eq)
  let chosen : NameSelection (fun index => (matching.get index).image.val.2.name)
      (Entry.Samples.value (mesh := mesh) (bank := edgeBank) (member := member)
      (inside := Mesh.EdgeBank.Entry.orientedTime_inside reversed inside) readings).name :=
    ⟨label, (imageOutput.trans output.symm).symm⟩
  have input_read (stage : Nat) : input.sample stage = point :=
    (Entry.Samples.input_sample (mesh := mesh) (bank := edgeBank) (member := member)
      (inside := Mesh.EdgeBank.Entry.orientedTime_inside reversed inside) readings stage).trans point_eq.symm
  let base := Geometric.Coherent.Comparison.exact_agreesWith point input input_read
  exact ⟨⟨⟨matched, readings⟩, rfl, rfl⟩, selected, ⟨chosen, rfl, point_eq⟩,
    affine.baseEquivalent.trans base⟩

end ReciprocalInputs.FibreMatchingAt

end SignedComparisons

end MatchedVertices

end OuterRadius

end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
