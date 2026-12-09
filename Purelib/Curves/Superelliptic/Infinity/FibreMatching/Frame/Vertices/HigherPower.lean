module

public import Purelib.Curves.Superelliptic.Infinity.FibreMatching.Frame.VerticesHigherPower.Values
import Purelib.Curves.Superelliptic.Infinity.FibreMatching
import Purelib.RootIsolation.Power.Frame.Preparation.Region.Vertices
import Purelib.RootIsolation.Power.Frame.Preparation.Region
import Purelib.RootIsolation.Progressive.Power.Frame.Preparation.Products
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
import Purelib.Data.Fin.Bijection.Basic

open Purelib.Geometry

/-!
# Higher-power vertex matching readbacks

Each original parameter position selects a comparison with the same saved physical vertex fibre.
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

namespace ParameterRoots.FibreMatchingAt

variable {requested : Nat} {roots : payment.ParameterRoots point outside requested} {inputs : roots.Inputs}

namespace VertexTable

variable {matched : FibreMatchingAt roots inputs} {vertices : Vertices budget}
  {values : Vertices.Values vertices} {member : point ∈ vertices.coordinates}

/-- The saved forward index is the selected physical sheet of the stored comparison.

The complete statement retains the original curve, parameter matching,
vertex bank, physical values and indexed comparison table.
-/
@[expose] def ForwardIndexEquality : Prop :=
  ∀ {sheets : Nat} {curve : Curve sheets}
    {baseAmbient : Box} {cell : ClearGrid.Cell curve.polynomial baseAmbient}
    {clearance : RegionClearance curve.polynomial cell.box}
    {budget : Budget cell clearance curve.rootDegree}
    {prepared : RootProducts curve} {charts : ComponentCoordinates prepared}
    {coefficients : GaussianVector curve.differentialDimension} {rows : curve.RowPolynomials coefficients}
    {start : Nat} {retained : ReciprocalPreparation charts rows start}
    {extra : Option (List Fraction.Rational)} {payment : OuterRadius retained extra}
    {point : Canonical} {outside : payment.radius.val ^ 2 ≤ Gaussian.Norm.Basic.normSq point}
    {requested : Nat} {roots : payment.ParameterRoots point outside requested} {inputs : roots.Inputs}
    {matched : FibreMatchingAt roots inputs} {vertices : Vertices budget}
    {values : Vertices.Values vertices} {member : point ∈ vertices.coordinates}
    (table : VertexTable matched vertices values member) (label : Fin sheets),
    table.bijection.forward label = (table.get label).selected.index

/-- The saved forward index is the selected physical sheet of that same stored comparison. -/
theorem forward_eq : ForwardIndexEquality := by
  intro sheets curve baseAmbient cell clearance budget prepared charts coefficients rows start retained extra
    payment point outside requested roots inputs matched vertices values member table label
  exact @AffineSelection.VertexTable.forward_eq _ _ _ _ _ matched vertices values
    (fun label => AffineSelection.VertexComparison (matched.matching.get label) vertices values member)
    (fun _ compared => compared.selected.index) table label

/-- The saved inverse recovers the original component/native label of every stored comparison. -/
theorem backward_selected (table : VertexTable matched vertices values member) (label : Fin sheets) :
    table.bijection.backward (table.get label).selected.index = label :=
  @AffineSelection.VertexTable.backward_selected _ _ _ _ _ matched vertices values
    (fun label => AffineSelection.VertexComparison (matched.matching.get label) vertices values member)
    (fun _ compared => compared.selected.index) table label

/-- Read the original stored comparison at the physical sheet's saved inverse label. -/
@[expose] def getPhysical (table : VertexTable matched vertices values member) (sheet : Fin sheets) :
    AffineSelection.VertexComparison (matched.matching.get (table.bijection.backward sheet)) vertices values member :=
  table.get (table.bijection.backward sheet)

/-- Every physical sheet is selected by its actual saved inverse comparison. -/
theorem getPhysical_index (table : VertexTable matched vertices values member) (sheet : Fin sheets) :
    (table.getPhysical sheet).selected.index = sheet :=
  @AffineSelection.VertexTable.inverse_index _ _ _ _ _ matched vertices values
    (fun label => AffineSelection.VertexComparison (matched.matching.get label) vertices values member)
    (fun _ compared => compared.selected.index) table sheet

/-- Both saved image channels at an inverse label compare with the same original physical sheet.

The comparison is read from the existing table. Only the retained scalar
sheet equality transports its y endpoint; no ordinary output, mesh root
program or comparison selection is reconstructed.
-/
def physical_images (table : VertexTable matched vertices values member) (sheet : Fin sheets) :
    NamedEquivalent (matched.matching.get (table.bijection.backward sheet)).image.val.1.name
      (CoherentNamed.Coherence.exact point).name ×
    NamedEquivalent (matched.matching.get (table.bijection.backward sheet)).image.val.2.name
      (values.get (vertices.index point member sheet)).name :=
  let compared := table.getPhysical sheet
  ⟨compared.base, compared.value.transport rfl
    (congrArg (fun index : Fin sheets => (values.get (vertices.index point member index)).name)
      (table.getPhysical_index sheet))⟩

end VertexTable

end ParameterRoots.FibreMatchingAt

end MatchedVertices

end OuterRadius

end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
