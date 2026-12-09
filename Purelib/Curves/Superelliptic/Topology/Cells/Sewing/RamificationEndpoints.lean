module

public import Purelib.Curves.Superelliptic.Topology.Cells.Sewing.Cycles
public import Purelib.Curves.Superelliptic.Charts.Branch
public import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.Data.List.DependentProduct
import Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts
import Purelib.Curves.Superelliptic.Topology.Cells.Sewing
import Purelib.Curves.Superelliptic.Topology.Cells.Triangles
import Purelib.Curves.Superelliptic.Topology.Cells.Components
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Data.Vector.Dependent
import Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates.Progressive
import Purelib.Topology.Chain.PathBoundary
import Purelib.Topology.Polygon.Stokes
import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts
import Purelib.Tactic.QuotientFreeOmega

/-! # Ramification endpoints on the actual retained cycle source occurrences -/

public section

namespace Purelib.Curves.Superelliptic.Curve.CellPreparation

open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Charts.Infinity (Components RootProducts)
open Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts (ComponentCoordinates)
open Purelib.Data.List (DependentProduct)
open Purelib.Data.Vector (DependentVector)
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)
open Purelib.Topology.Polygon.Stokes (OrientedEdge)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (SourceEdge)

variable {sheets : Nat} {curve : Curve sheets} {prepared : curve.CellPreparation}

/-- The saved finite pole queries and the original cell components' infinity coordinate bank.

Each original branch index retains one query at its own affine pole.
The product preparation retains the identical component bank belonging to
the polygon's infinity vertices.
-/
@[expose] def RamificationCharts (prepared : curve.CellPreparation) (branches : Neighborhoods curve) : Type 2 :=
  (DependentVector (fun branch : Fin curve.polynomial.natDegree =>
    Neighborhoods.Coordinate branches branch 0 (branches.zero_inside branch))) ×
    ((products : {bank : RootProducts curve // bank.components = prepared.components}) ×
      ComponentCoordinates products.val)

/-- Materialize each original branch pole and infinity origin once before reading cycle occurrences. -/
def prepareRamificationCharts (prepared : curve.CellPreparation) (branches : Neighborhoods curve) :
    prepared.RamificationCharts branches :=
  let finite := DependentVector.ofFn (fun branch => branches.coordinate branch 0 (branches.zero_inside branch))
  let products := RootProducts.ofComponents curve prepared.components
  let charts := ComponentCoordinates.ofProducts products
  ⟨finite, ⟨products, RootProducts.ofComponents_components curve prepared.components⟩, charts⟩

namespace RamificationCharts

/-- The original finite inverse at y=0 or the original component's projective origin.

The whole branch inverse coordinate or original materialized infinity
output survives beside the original vertex. The component transport
changes only the bound along the retained component bank identity.
-/
@[expose] def Reading {branches : Neighborhoods curve} (charts : prepared.RamificationCharts branches) :
    prepared.components.Vertex → Type 1
  | .inl branch => Neighborhoods.Coordinate branches branch 0 (branches.zero_inside branch)
  | .inr component =>
    let index := Fin.cast (congrArg (fun bank : Components curve => bank.components.length) charts.2.1.property).symm
      component
    (charts.2.2.coordinates index).Progressive (GeometricApproximation.exact charts.2.2.site.val.center)
      (fun _ => (charts.2.2.coordinates index).center_inside)

/-- Read the actual original affine or projective chart at the supplied ramification vertex. -/
def read {branches : Neighborhoods curve} (charts : prepared.RamificationCharts branches) :
    (vertex : prepared.components.Vertex) → Reading charts vertex
  | .inl branch => charts.1.get branch
  | .inr component =>
    let index := Fin.cast (congrArg (fun bank : Components curve => bank.components.length) charts.2.1.property).symm
      component
    charts.2.2.origin index

/-- The ramification reading of a retained triangle vertex, or its later-block bound.

A ramification endpoint retains the original finite branch or infinity
component index and its exact original triangle label. A midpoint or
hemisphere center retains the bound placing it outside the ramification
block.
-/
@[expose] def Endpoint {branches : Neighborhoods curve} (charts : prepared.RamificationCharts branches)
    (label : Fin prepared.triangleVertexCount) : Type 1 :=
  PSum
    ((vertex : {original : prepared.components.Vertex //
      vertexLabel (edges := sheets * (curve.polynomial.natDegree + 1)) (faces := sheets * 2) original = label}) ×
      Reading charts vertex.val)
    (curve.polynomial.natDegree + prepared.components.components.length ≤ label.val)

/-- Decode the actual original triangle label and read its ramification endpoint where eligible. -/
def readEndpoint {branches : Neighborhoods curve} (charts : prepared.RamificationCharts branches)
    (label : Fin prepared.triangleVertexCount) : Endpoint charts label := by
  if finite : label.val < curve.polynomial.natDegree then
    let vertex : prepared.components.Vertex := .inl ⟨label.val, finite⟩
    exact .inl ⟨⟨vertex, Fin.ext rfl⟩, read charts vertex⟩
  else if included : label.val < curve.polynomial.natDegree + prepared.components.components.length then
    have bounded : label.val - curve.polynomial.natDegree < prepared.components.components.length := by
      omega0
    let vertex : prepared.components.Vertex := .inr ⟨label.val - curve.polynomial.natDegree, bounded⟩
    have named :
        vertexLabel (edges := sheets * (curve.polynomial.natDegree + 1)) (faces := sheets * 2) vertex = label :=
      Fin.ext (Nat.add_sub_of_le (Nat.le_of_not_gt finite))
    exact .inl ⟨⟨vertex, named⟩, read charts vertex⟩
  else
    exact .inr (Nat.le_of_not_gt included)

end RamificationCharts

namespace TrianglePairs.Triangles.Sewing.Normalization.CycleGeometry

variable {pairs : prepared.TrianglePairs} {triangles : pairs.Triangles} {sewn : triangles.Sewing}
  {normalized : sewn.Normalization}

/-- Read both ramification endpoints at each exact signed source occurrence of a retained based component.

The bounded source list is the original stem, component and reversed stem.
The projected closed walk uses that same list and original signed corners,
including occurrences whose endpoints lie in the midpoint or center blocks.
-/
@[expose] def BasedRamification {branches : Neighborhoods curve} (geometry : normalized.CycleGeometry)
    (charts : prepared.RamificationCharts branches) (index : Fin normalized.word.alphabet.count) : Type 1 :=
  let sources := geometry.basedSources index
  let project := fun source : SourceEdge prepared.triangleCount =>
    source.project (fun face => (triangles.get face).val)
  let anchor := sewn.polygon.patch.cut.vertexLabels sewn.polygon.patch.cut.anchor
  {_readings : DependentProduct sources (fun position =>
      let edge := project (sources[position.val]'position.isLt)
      charts.Endpoint edge.start × charts.Endpoint edge.finish) //
    PathEndpoints OrientedEdge.start OrientedEdge.finish (sources.map project) anchor anchor}

/-- Materialize the actual source endpoints in their original order and certify their closed projection. -/
def prepareBasedRamification {branches : Neighborhoods curve} (geometry : normalized.CycleGeometry)
    (charts : prepared.RamificationCharts branches) (index : Fin normalized.word.alphabet.count) :
    BasedRamification geometry charts index := by
  let sources := geometry.basedSources index
  let project := fun source : SourceEdge prepared.triangleCount =>
    source.project (fun face => (triangles.get face).val)
  let anchor := sewn.polygon.patch.cut.vertexLabels sewn.polygon.patch.cut.anchor
  let readings := DependentProduct.ofFn sources
    (family := fun position =>
      let edge := project (sources[position.val]'position.isLt)
      charts.Endpoint edge.start × charts.Endpoint edge.finish)
    (fun position =>
      let edge := project (sources[position.val]'position.isLt)
      (charts.readEndpoint edge.start, charts.readEndpoint edge.finish))
  let closed := fun word : List (OrientedEdge prepared.triangleVertexCount) =>
    PathEndpoints OrientedEdge.start OrientedEdge.finish word anchor anchor
  exact ⟨readings, Eq.mpr (congrArg closed (geometry.based_sources_project index)) (geometry.based index).property⟩

end TrianglePairs.Triangles.Sewing.Normalization.CycleGeometry

end Purelib.Curves.Superelliptic.Curve.CellPreparation

public section

namespace Purelib.Curves.Superelliptic.Curve.CyclePreparation

open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Data.Vector (DependentVector)

variable {sheets : Nat} {curve : Curve sheets}

/-- Prepare the ramification endpoint bank at the original component indices of the retained A/B rows.

There is one infinity coordinate bank on the original cell components.
Every component row reads the original based source occurrences. The
original A/B weights can address those same component rows directly.
-/
def prepareRamificationEndpoints (cycles : curve.CyclePreparation) (branches : Neighborhoods curve) :
    (charts : cycles.saved.cells.RamificationCharts branches) ×
      DependentVector (fun index => cycles.cycles.geometry.BasedRamification charts index) :=
  let charts := cycles.saved.cells.prepareRamificationCharts branches
  let geometry := cycles.cycles.geometry
  ⟨charts, DependentVector.ofFn (fun index => geometry.prepareBasedRamification charts index)⟩

end Purelib.Curves.Superelliptic.Curve.CyclePreparation
