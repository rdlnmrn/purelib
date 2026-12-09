module

public import Purelib.Curves.Superelliptic.Infinity.FibreMatching.Frame.Vertices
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
import Purelib.Data.Fin.Bijection.Basic
import Purelib.Data.Fin.Bijection.Cache
import Purelib.Data.Vector.Dependent
import Purelib.Approximation.Gaussian.Equivalence

open Purelib.Geometry

/-!
# Reciprocal fibre matching tables

Each original reciprocal component selects a comparison with the same saved physical vertex fibre.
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

namespace ReciprocalInputs.FibreMatchingAt

variable {one : curve.infinityBasePower = 1} {inputs : payment.ReciprocalInputs point outside one}

/-- Compare one same saved reciprocal-component matching entry with its actual physical mesh vertex fibre. -/
def compareVertex (matched : FibreMatchingAt inputs) (vertices : Vertices budget)
    (values : Vertices.Values vertices) (member : point ∈ vertices.coordinates)
    (component : Fin prepared.components.components.length) :
    AffineSelection.VertexComparison (matched.matching.get component) vertices values member :=
  AffineSelection.compareVertex (matched.matching.get component) vertices values member
    matched.fibre.radicand.property.1

/-- Equal physical vertex labels recover the same original reciprocal component occurrence. -/
theorem vertex_index_injective (matched : FibreMatchingAt inputs) (vertices : Vertices budget)
    (values : Vertices.Values vertices) (member : point ∈ vertices.coordinates)
    (first last : Fin prepared.components.components.length)
    (firstAt : AffineSelection.VertexComparison (matched.matching.get first) vertices values member)
    (lastAt : AffineSelection.VertexComparison (matched.matching.get last) vertices values member)
    (same : firstAt.selected.index = lastAt.selected.index) : first = last :=
  matched.matching.bijection.forward_injective
    ((matched.matching.forward first).trans
      ((AffineSelection.owner_eq_of_vertex_index_eq (matched.matching.get first) (matched.matching.get last)
        vertices values member firstAt lastAt same).trans (matched.matching.forward last).symm))

/-- All same-owner vertex comparisons and both directions of their physical sheet matching.

The supplied ordinary matching, physical vertex bank and saved root-value
vector remain data beside the single materialized comparison spine. The
original label bounds are preserved, and the numerical matching stores
both full direction vectors with their original pointwise inverse laws.
-/
@[expose] def VertexTable (matched : FibreMatchingAt inputs) (vertices : Vertices budget)
    (values : Vertices.Values vertices) (member : point ∈ vertices.coordinates) : Type 2 :=
  AffineSelection.VertexTable matched vertices values
    (fun label : Fin prepared.components.components.length =>
      AffineSelection.VertexComparison (matched.matching.get label) vertices values member)
    (fun _ compared => compared.selected.index)

/-- Materialize every saved reciprocal image comparison and its full physical inverse once.

The original RootProducts value supplies the source count once. Each
original component is classified once in the supplied vertex bank, and
the actual ordinary bijection completes the selected-index injection
without replacing either finite bound by a count equality.
-/
def prepareVertexTable (prepared : RootProducts curve) {charts : ComponentCoordinates prepared}
    {coefficients : GaussianVector curve.differentialDimension} {rows : curve.RowPolynomials coefficients}
    {start : Nat} {retained : ReciprocalPreparation charts rows start}
    {extra : Option (List Fraction.Rational)} {payment : OuterRadius retained extra}
    {point : Canonical} {outside : payment.radius.val ^ 2 ≤ Gaussian.Norm.Basic.normSq point}
    {one : curve.infinityBasePower = 1} {inputs : payment.ReciprocalInputs point outside one}
    (matched : FibreMatchingAt inputs) (vertices : Vertices budget)
    (values : Vertices.Values vertices) (member : point ∈ vertices.coordinates) :
    VertexTable matched vertices values member :=
  let sourceCount := prepared.components.components.length
  let entries := DependentVector.ofFn (size := sourceCount)
    (fun label => matched.compareVertex vertices values member label)
  let reference := matched.matching.bijection
  let completion := Bijection.prepareInjectiveValues (sourceCount := sourceCount) (targetCount := sheets)
    reference (fun label => (entries.get label).selected.index)
    (fun first last same => vertex_index_injective matched vertices values member first last
      (entries.get first) (entries.get last) same)
  ⟨⟨matched, rfl⟩, ⟨vertices, rfl⟩, ⟨values, rfl⟩, entries, completion.1, completion.2⟩

end ReciprocalInputs.FibreMatchingAt

end MatchedVertices

end OuterRadius

end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation

end

open Purelib.Geometry

/-!
# Reciprocal stored vertex-table values

Each original reciprocal component selects a comparison with the same saved physical vertex fibre.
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

namespace ReciprocalInputs.FibreMatchingAt

variable {one : curve.infinityBasePower = 1} {inputs : payment.ReciprocalInputs point outside one}

namespace VertexTable

variable {matched : FibreMatchingAt inputs} {vertices : Vertices budget}
  {values : Vertices.Values vertices} {member : point ∈ vertices.coordinates}

/-- Read the same supplied ordinary fibre and its complete original image matching. -/
@[expose] def original (table : VertexTable matched vertices values member) : FibreMatchingAt inputs :=
  table.ownerSaved.val

/-- The retained ordinary matching is exactly the supplied original value. -/
theorem original_eq (table : VertexTable matched vertices values member) : table.original = matched :=
  table.ownerSaved.property

/-- Read the same supplied physical vertex bank, including its original prepared fibres. -/
@[expose] def physical (table : VertexTable matched vertices values member) : Vertices budget := table.physicalSaved.val

/-- The retained physical vertex bank is exactly the supplied original bank. -/
theorem physical_eq (table : VertexTable matched vertices values member) : table.physical = vertices :=
  table.physicalSaved.property

/-- Read the same supplied vector of original physical root programs. -/
@[expose] def rootValues (table : VertexTable matched vertices values member) : Vertices.Values vertices :=
  table.programsSaved.val

/-- The retained physical root-program vector is exactly the supplied original vector. -/
theorem rootValues_eq (table : VertexTable matched vertices values member) : table.rootValues = values :=
  table.programsSaved.property

/-- Read the stored comparison spine in its original component/native label order. -/
@[expose] def comparisons (table : VertexTable matched vertices values member) :
    DependentVector (fun label : Fin prepared.components.components.length =>
      AffineSelection.VertexComparison (matched.matching.get label) vertices values member) := table.entries

/-- Read one original comparison without repeating ordinary-to-physical classification. -/
@[expose] def get (table : VertexTable matched vertices values member)
    (label : Fin prepared.components.components.length) :
    AffineSelection.VertexComparison (matched.matching.get label) vertices values member :=
  table.comparisons.get label

/-- Read the original finite completion used by the two saved numerical vectors. -/
@[expose] def completed (table : VertexTable matched vertices values member) :
    Bijection prepared.components.components.length sheets :=
  table.completedBijection

/-- Read both stored numerical directions with their pointwise completion readbacks. -/
@[expose] def numeric (table : VertexTable matched vertices values member) : Bijection.Values table.completed :=
  table.numericValues.val

/-- Read the physical matching whose two maps consume only the saved numerical vectors. -/
@[expose] def bijection (table : VertexTable matched vertices values member) :
    Bijection prepared.components.components.length sheets :=
  table.numeric.toBijection table.completed

end VertexTable

end ReciprocalInputs.FibreMatchingAt

end MatchedVertices

end OuterRadius

end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation

end

open Purelib.Geometry

/-!
# Reciprocal vertex matching readbacks

Each original reciprocal component selects a comparison with the same saved physical vertex fibre.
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

namespace ReciprocalInputs.FibreMatchingAt

variable {one : curve.infinityBasePower = 1} {inputs : payment.ReciprocalInputs point outside one}

namespace VertexTable

variable {matched : FibreMatchingAt inputs} {vertices : Vertices budget}
  {values : Vertices.Values vertices} {member : point ∈ vertices.coordinates}

/-- The saved forward index is the selected physical sheet of that same stored comparison. -/
theorem forward_eq (table : VertexTable matched vertices values member)
    (label : Fin prepared.components.components.length) :
    table.bijection.forward label = (table.get label).selected.index :=
  @AffineSelection.VertexTable.forward_eq _ _ _ _ _ matched vertices values
    (fun label => AffineSelection.VertexComparison (matched.matching.get label) vertices values member)
    (fun _ compared => compared.selected.index) table label

/-- The saved inverse recovers the original component/native label of every stored comparison. -/
theorem backward_selected (table : VertexTable matched vertices values member)
    (label : Fin prepared.components.components.length) :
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

end ReciprocalInputs.FibreMatchingAt

end MatchedVertices

end OuterRadius

end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation

end
