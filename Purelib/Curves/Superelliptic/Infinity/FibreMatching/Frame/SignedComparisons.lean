module

public import Purelib.Curves.Superelliptic.Infinity.FibreMatching.Frame.Vertices.HigherPower
public import Purelib.Curves.Superelliptic.Infinity.FibreMatching.Frame.SignedComparisons.Reciprocal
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
import Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates.Progressive.Geometric
import Purelib.Approximation.Gaussian.Name.Apart.Exact
import Purelib.Approximation.Gaussian.Name.Coherent.Division.Power
import Purelib.Approximation.Gaussian.Geometric.Equivalence
import Purelib.RootIsolation.Power.Mesh.Edges.Coordinates.Comparison
import Purelib.RootIsolation.Power.Mesh.Transport
import Purelib.Geometry.Rational.Affine

open Purelib.Geometry

/-!
# Construction of higher-power signed fibre comparisons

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

/-- The same signed inverse samples, ordinary matching and actual backward-labelled infinity choice.

The original localized root reading and original NameSelection retain
whole-program y agreement at the selected inverse label. The additional
comparison keeps the x image tied to the actual signed input program.
The two original input values and their scalar site identity are retained.
-/
structure SignedComparison (matched : FibreMatchingAt roots inputs)
    (readings : Mesh.EdgeBank.Entry.SignedSamples budget mesh edgeBank entry member coordinates
      reversed sheet time inside) :
    Type 2 where
  /-- The retained ordinary matching and signed sample cache tied to the supplied arguments. -/
  originals : {originals : FibreMatchingAt roots inputs × Mesh.EdgeBank.Entry.SignedSamples budget mesh edgeBank
      entry member coordinates reversed sheet time inside // originals.1 = matched ∧ originals.2 = readings}
  /-- The localized root reading of the signed moving geometric y program. -/
  selected : matched.matching.localized.val.RootSelection
    (Entry.Samples.geometric (mesh := mesh) (bank := edgeBank) (member := member)
      (inside := Mesh.EdgeBank.Entry.orientedTime_inside reversed inside) readings)
  /-- The backward-labelled infinity occurrence selection together with its label and site equations. -/
  located : {chosen : NameSelection
    (fun label => (matched.matching.get label).image.val.2.name)
    (Entry.Samples.value (mesh := mesh) (bank := edgeBank) (member := member)
      (inside := Mesh.EdgeBank.Entry.orientedTime_inside reversed inside) readings).name //
      chosen.index = matched.matching.bijection.backward (Power.Localization.ownerIndex selected) ∧
        point = entry.signedPoint reversed time}
  /-- The x-image named equivalence comparing the chosen infinity base image with the signed input. -/
  baseEquivalent : NamedEquivalent (matched.matching.get located.val.index).image.val.1.name
    (CoherentNamed.ofApproximation
      (Entry.Samples.input (mesh := mesh) (bank := edgeBank) (member := member)
        (inside := Mesh.EdgeBank.Entry.orientedTime_inside reversed inside) readings).toApproximation).name

/-- Select the actual signed moving program in the same saved ordinary fibre and compare both infinity images.

The original curve equation supplies localization without a new isolation
or source bank. The original matching's stored backward map chooses the
actual infinity occurrence. The scalar site readback identifies the exact
same point; it supplies no analytic matching or continuation premise.
-/
def compareSignedSamples (matched : FibreMatchingAt roots inputs)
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

end ParameterRoots.FibreMatchingAt

end SignedComparisons

end MatchedVertices

end OuterRadius

end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation

end

open Purelib.Geometry

/-!
# Inputs to higher-power signed fibre comparisons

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

/-- Read the same complete original ordinary matching used for this pointwise comparison. -/
@[expose] def matching (compared : SignedComparison matched readings) : FibreMatchingAt roots inputs :=
  compared.originals.val.1

/-- The saved ordinary matching is the exact supplied original value. -/
theorem matching_eq (compared : SignedComparison matched readings) : compared.matching = matched :=
  compared.originals.property.1

/-- Read the same complete signed moving sample cache used for this pointwise comparison. -/
@[expose] def samples (compared : SignedComparison matched readings) :
    Mesh.EdgeBank.Entry.SignedSamples budget mesh edgeBank entry member coordinates reversed sheet time inside :=
  compared.originals.val.2

/-- The saved signed sample cache is the exact supplied original value. -/
theorem samples_eq (compared : SignedComparison matched readings) : compared.samples = readings :=
  compared.originals.property.2

end SignedComparison

end ParameterRoots.FibreMatchingAt

end SignedComparisons

end MatchedVertices

end OuterRadius

end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation

end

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

end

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

end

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

end
