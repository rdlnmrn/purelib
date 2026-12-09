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
