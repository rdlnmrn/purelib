module

public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Readings
import Purelib.Curves.Superelliptic.Infinity.FibreMatching.Frame.Endpoints
import Purelib.Curves.Superelliptic.Infinity.BoundaryComponents.Observations.SourceComparison
import Purelib.Curves.Superelliptic.Basic
import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.RootIsolation.Power.Frame.Preparation.Region.Vertices
import Purelib.RootIsolation.Power.Mesh.Transport
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Fin.Bijection.Decomposition.Positions
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Riemann.Branches.ClearSheetContinuation
/-!
# Retained endpoint positions of boundary point headers

The original source and target tables give the physical inverse label of
the same retained matching. Its selected occurrence and component agree
with the actual signed point observation.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open Purelib
open Purelib.Data
open OuterRadius.ReciprocalInputs
open Purelib.Data.Fin.Bijection.CompleteDecomposition (Position)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)

section HeaderEndpointPositions

open OuterRadius

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart}
  {extra : Option (List Rational)} {payment : OuterRadius retained extra}
  {source : Fin saved.sources.positions.length}
  {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets}
  {requested : Nat} {endpoint : Subdivision.Endpoint}

namespace ComponentPoint

namespace CacheHeader

/-- The original physical vertex table of the matching retained by this complete cache header.

This exact type view selects the existing reciprocal or higher table
family. Its actual point, input bank, matching, mesh and physical value
vector remain the supplied owners; no field or certificate is added.
-/
@[expose] def VertexTable (header : CacheHeader saved payment source requested endpoint)
    (values : Vertices.Values ((saved.meshes.refined.mesh (saved.occurrences.get source).face).vertices)) :
    (member : header.point.val ∈
      (saved.meshes.refined.mesh (saved.occurrences.get source).face).vertices.coordinates) → Type 2 :=
  fun member =>
    PSum.casesOn (motive := fun roots =>
        (inputs : Inputs (point := header.point) roots) →
        Matching (point := header.point) roots inputs → Type 2) header.roots
      (fun _linear inputs matched =>
        ReciprocalInputs.FibreMatchingAt.VertexTable (inputs := inputs.down) matched
          (saved.meshes.refined.mesh (saved.occurrences.get source).face).vertices values member)
      (fun roots inputs matched =>
        ParameterRoots.FibreMatchingAt.VertexTable (roots := roots) (inputs := inputs) matched
          (saved.meshes.refined.mesh (saved.occurrences.get source).face).vertices values member)
      header.inputs header.matched

/-- Read the same saved matching position at the supplied table's actual physical inverse label.

The reciprocal branch embeds its original component label using its
retained base-power-one proof. The higher branch reads the matching's
original component/native position vector. Both use the same table.
-/
@[expose] def tablePosition (header : CacheHeader saved payment source requested endpoint)
    {values : Vertices.Values ((saved.meshes.refined.mesh (saved.occurrences.get source).face).vertices)} :
    {member : header.point.val ∈
      (saved.meshes.refined.mesh (saved.occurrences.get source).face).vertices.coordinates} →
    VertexTable header values member → Fin sheets → Position prepared.components.decomposition :=
  PSum.casesOn (motive := fun roots =>
      (inputs : Inputs (point := header.point) roots) →
      (matched : Matching (point := header.point) roots inputs) →
      {member : header.point.val ∈
        (saved.meshes.refined.mesh (saved.occurrences.get source).face).vertices.coordinates} →
      (PSum.casesOn (motive := fun selected =>
          (inputs : Inputs (point := header.point) selected) →
          Matching (point := header.point) selected inputs → Type 2) roots
        (fun _linear inputs matched =>
          ReciprocalInputs.FibreMatchingAt.VertexTable (inputs := inputs.down) matched
            (saved.meshes.refined.mesh (saved.occurrences.get source).face).vertices values member)
        (fun original inputs matched =>
          ParameterRoots.FibreMatchingAt.VertexTable (roots := original) (inputs := inputs) matched
            (saved.meshes.refined.mesh (saved.occurrences.get source).face).vertices values member)
        inputs matched) → Fin sheets → Position prepared.components.decomposition) header.roots
    (fun linear _inputs _matched {_member} table physical =>
      reciprocalPosition (prepared := prepared) linear.1 (table.bijection.backward physical))
    (fun _roots _inputs matched {_member} table physical =>
      matched.matching.positions.get (table.bijection.backward physical))
    header.inputs header.matched

end CacheHeader

/-- An actual signed source Point reads the position and component of its same complete header table.

Only the supplied equality of complete retained headers is eliminated.
The Point's actual Samples, comparison and observation stay unchanged;
the original endpoint-label law applies to that same typed comparison.
-/
theorem source_position_of_header
    (entry : ComponentPoint saved payment source coordinates sheet requested ⟨0, by constructor <;> decide⟩)
    (header : CacheHeader saved payment source requested ⟨0, by constructor <;> decide⟩)
    (same : cacheHeader entry = header)
    {values : Vertices.Values ((saved.meshes.refined.mesh (saved.occurrences.get source).face).vertices)}
    {member : header.point.val ∈
      (saved.meshes.refined.mesh (saved.occurrences.get source).face).vertices.coordinates}
    (table : CacheHeader.VertexTable header values member) :
    let selected := CacheHeader.tablePosition header table sheet
    entry.position.val = selected ∧ entry.component = selected.1 := by
  cases entry with
  | mk point roots inputs matched readings compared observation realization =>
    change (⟨point, roots, inputs, matched, realization⟩ :
      CacheHeader saved payment source requested ⟨0, by constructor <;> decide⟩) = header at same
    cases same
    cases roots with
    | inl linear =>
      let actual : ComponentPoint saved payment source coordinates sheet requested
          ⟨0, by constructor <;> decide⟩ :=
        ComponentPoint.mk point (PSum.inl linear) inputs matched readings compared observation realization
      have positionRead : actual.position.val =
          reciprocalPosition (prepared := prepared) linear.1 compared.choice.index :=
        actual.position.property
      have labelRead := FibreMatchingAt.SignedComparison.source_label
        (curve := curve) (prepared := prepared) (charts := charts) (rows := rows) (retained := retained)
        (payment := payment) (point := point.val) (outside := point.property.2)
        (budget := (saved.meshes.cells.get (saved.occurrences.get source).face).budget.withDepthFloor
          (saved.meshes.cells.get (saved.occurrences.get source).face).comparison.floor
            |>.withDepthFloor saved.meshes.refined.depth)
        (mesh := saved.meshes.refined.mesh (saved.occurrences.get source).face)
        (edgeBank := saved.meshes.refined.moves (saved.occurrences.get source).face)
        (entry := (saved.occurrences.get source).entry.1) (member := (saved.occurrences.get source).bank_member)
        (coordinates := coordinates) (reversed := (saved.occurrences.get source).entry.2) (sheet := sheet)
        table compared
      have result := positionRead.trans
        (congrArg (reciprocalPosition (prepared := prepared) linear.1) labelRead)
      exact ⟨result, actual.position_component.symm.trans
        (congrArg (fun position : Position prepared.components.decomposition => position.1) result)⟩
    | inr roots =>
      let actual : ComponentPoint saved payment source coordinates sheet requested
          ⟨0, by constructor <;> decide⟩ :=
        ComponentPoint.mk point (PSum.inr roots) inputs matched readings compared observation realization
      let signed : SourceComparison (time := 0) (inside := by constructor <;> decide)
          (point := point.val) (outside := point.property.2) (requested := requested)
          saved payment source coordinates sheet roots inputs matched readings := compared
      have comparisonRead : actual.position.val = SourceComparison.position signed := actual.position.property
      have positionRead : actual.position.val = matched.matching.positions.get signed.choice.index :=
        comparisonRead.trans (SourceComparison.position_selected signed)
      have labelRead := ParameterRoots.FibreMatchingAt.SignedComparison.source_label
        (curve := curve) (prepared := prepared) (charts := charts) (rows := rows) (retained := retained)
        (payment := payment) (point := point.val) (outside := point.property.2)
        (budget := (saved.meshes.cells.get (saved.occurrences.get source).face).budget.withDepthFloor
          (saved.meshes.cells.get (saved.occurrences.get source).face).comparison.floor
            |>.withDepthFloor saved.meshes.refined.depth)
        (mesh := saved.meshes.refined.mesh (saved.occurrences.get source).face)
        (edgeBank := saved.meshes.refined.moves (saved.occurrences.get source).face)
        (entry := (saved.occurrences.get source).entry.1) (member := (saved.occurrences.get source).bank_member)
        (coordinates := coordinates) (reversed := (saved.occurrences.get source).entry.2) (sheet := sheet)
        table signed
      have result := positionRead.trans (congrArg matched.matching.positions.get labelRead)
      exact ⟨result, actual.position_component.symm.trans
        (congrArg (fun position : Position prepared.components.decomposition => position.1) result)⟩

/-- An actual signed target Point reads the position and component of its same complete header table.

Only the supplied equality of complete retained headers is eliminated.
The Point's actual Samples, comparison and observation stay unchanged;
the original endpoint-label law applies to that same typed comparison.
-/
theorem target_position_of_header
    (entry : ComponentPoint saved payment source coordinates sheet requested ⟨1, by constructor <;> decide⟩)
    (header : CacheHeader saved payment source requested ⟨1, by constructor <;> decide⟩)
    (same : cacheHeader entry = header)
    {values : Vertices.Values ((saved.meshes.refined.mesh (saved.occurrences.get source).face).vertices)}
    {member : header.point.val ∈
      (saved.meshes.refined.mesh (saved.occurrences.get source).face).vertices.coordinates}
    (table : CacheHeader.VertexTable header values member) :
    let selected := CacheHeader.tablePosition header table
      ((Mesh.EdgeBank.signedMatching
        (saved.occurrences.get source).entry.1 (saved.occurrences.get source).entry.2).forward sheet)
    entry.position.val = selected ∧ entry.component = selected.1 := by
  cases entry with
  | mk point roots inputs matched readings compared observation realization =>
    change (⟨point, roots, inputs, matched, realization⟩ :
      CacheHeader saved payment source requested ⟨1, by constructor <;> decide⟩) = header at same
    cases same
    cases roots with
    | inl linear =>
      let actual : ComponentPoint saved payment source coordinates sheet requested
          ⟨1, by constructor <;> decide⟩ :=
        ComponentPoint.mk point (PSum.inl linear) inputs matched readings compared observation realization
      have positionRead : actual.position.val =
          reciprocalPosition (prepared := prepared) linear.1 compared.choice.index :=
        actual.position.property
      have labelRead := FibreMatchingAt.SignedComparison.target_label
        (curve := curve) (prepared := prepared) (charts := charts) (rows := rows) (retained := retained)
        (payment := payment) (point := point.val) (outside := point.property.2)
        (budget := (saved.meshes.cells.get (saved.occurrences.get source).face).budget.withDepthFloor
          (saved.meshes.cells.get (saved.occurrences.get source).face).comparison.floor
            |>.withDepthFloor saved.meshes.refined.depth)
        (mesh := saved.meshes.refined.mesh (saved.occurrences.get source).face)
        (edgeBank := saved.meshes.refined.moves (saved.occurrences.get source).face)
        (entry := (saved.occurrences.get source).entry.1) (member := (saved.occurrences.get source).bank_member)
        (coordinates := coordinates) (reversed := (saved.occurrences.get source).entry.2) (sheet := sheet)
        table compared
      have result := positionRead.trans
        (congrArg (reciprocalPosition (prepared := prepared) linear.1) labelRead)
      exact ⟨result, actual.position_component.symm.trans
        (congrArg (fun position : Position prepared.components.decomposition => position.1) result)⟩
    | inr roots =>
      let actual : ComponentPoint saved payment source coordinates sheet requested
          ⟨1, by constructor <;> decide⟩ :=
        ComponentPoint.mk point (PSum.inr roots) inputs matched readings compared observation realization
      let signed : SourceComparison (time := 1) (inside := by constructor <;> decide)
          (point := point.val) (outside := point.property.2) (requested := requested)
          saved payment source coordinates sheet roots inputs matched readings := compared
      have comparisonRead : actual.position.val = SourceComparison.position signed := actual.position.property
      have positionRead : actual.position.val = matched.matching.positions.get signed.choice.index :=
        comparisonRead.trans (SourceComparison.position_selected signed)
      have labelRead := ParameterRoots.FibreMatchingAt.SignedComparison.target_label
        (curve := curve) (prepared := prepared) (charts := charts) (rows := rows) (retained := retained)
        (payment := payment) (point := point.val) (outside := point.property.2)
        (budget := (saved.meshes.cells.get (saved.occurrences.get source).face).budget.withDepthFloor
          (saved.meshes.cells.get (saved.occurrences.get source).face).comparison.floor
            |>.withDepthFloor saved.meshes.refined.depth)
        (mesh := saved.meshes.refined.mesh (saved.occurrences.get source).face)
        (edgeBank := saved.meshes.refined.moves (saved.occurrences.get source).face)
        (entry := (saved.occurrences.get source).entry.1) (member := (saved.occurrences.get source).bank_member)
        (coordinates := coordinates) (reversed := (saved.occurrences.get source).entry.2) (sheet := sheet)
        table signed
      have result := positionRead.trans (congrArg matched.matching.positions.get labelRead)
      exact ⟨result, actual.position_component.symm.trans
        (congrArg (fun position : Position prepared.components.decomposition => position.1) result)⟩

end ComponentPoint

end HeaderEndpointPositions

end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
