module

import Purelib.RootIsolation.Power.Frame.Preparation.Budget
public import Purelib.Curves.Superelliptic.Infinity.FibreMatching
public import Purelib.Curves.Superelliptic.Branches.Mesh.Vertices
import Purelib.RootIsolation.Power.Localization.Frame
import Purelib.RootIsolation.Power.Localization
import Purelib.RootIsolation.Power.Frame.Preparation.Region.Vertices
public import Purelib.RootIsolation.Power.Mesh.Edges.Coordinates
import Purelib.RootIsolation.Power.Frame.Preparation.Region
import Purelib.RootIsolation.Progressive.Power.Frame.Preparation.Products
import Purelib.RootIsolation.Residual.Global.Assignment
import Purelib.RootIsolation.Power.Isolation
import Purelib.RootIsolation.Power.Frame
import Purelib.Curves.Superelliptic.Basic
import Purelib.Riemann.RootContinuation.CoherentRoot.Family
import Purelib.Data.Gaussian.Basic
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Process.Apart.Possible
import Purelib.Polynomial.Geometry.Grid.ClearGrid
import Purelib.Polynomial.Clearance.Box.Region
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Data.Fin.Bijection.Basic
public import Purelib.Data.Fin.Bijection.Cache
import Purelib.Data.Vector.Dependent

open Purelib.Geometry

/-!
# Ordinary fibre matching at vertices

The saved infinity matching and the physical vertex fibre identify their paired image owners.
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

namespace AffineSelection

universe u v w x

set_option genInjectivity false in
/-- The retained owner, physical input, comparison vector and numerical matching of a vertex table.

The original finite label bound indexes every comparison. Each numerical
direction uses the same complete finite bijection, whose forward values
agree with the stored selected indices.
-/
structure VertexTable {Owner : Type u} {Physical : Type v} {Programs : Type w}
    {sourceCount targetCount : Nat} (owner : Owner) (physical : Physical) (programs : Programs)
    (Comparison : Fin sourceCount → Type x) (index : (label : Fin sourceCount) → Comparison label → Fin targetCount) :
    Type (max (max u v) (max w (x + 1))) where
  /-- The retained original owner value equal to the supplied owner. -/
  ownerSaved : {original : Owner // original = owner}
  /-- The retained physical vertex bank equal to the supplied physical input. -/
  physicalSaved : {original : Physical // original = physical}
  /-- The retained root-program vector equal to the supplied programs. -/
  programsSaved : {original : Programs // original = programs}
  /-- The materialized comparison vector indexed by each original source label. -/
  entries : DependentVector Comparison
  /-- The finite bijection completing the selected physical indices. -/
  completedBijection : Bijection sourceCount targetCount
  /-- The materialized numerical bijection values matching the recorded comparison indices. -/
  numericValues : {_numeric : Bijection.Values completedBijection //
    ∀ label, completedBijection.forward label = index label (entries.get label)}

namespace VertexTable

variable {Owner : Type u} {Physical : Type v} {Programs : Type w}
  {sourceCount targetCount : Nat} {owner : Owner} {physical : Physical} {programs : Programs}
  {Comparison : Fin sourceCount → Type x} {index : (label : Fin sourceCount) → Comparison label → Fin targetCount}

/-- Read the actual bijection supplied by both materialized numerical directions. -/
@[expose] def bijection (table : VertexTable owner physical programs Comparison index) :
    Bijection sourceCount targetCount :=
  table.numericValues.val.toBijection table.completedBijection

/-- The numerical forward value agrees with the same recorded comparison's selected index. -/
theorem forward_eq (table : VertexTable owner physical programs Comparison index) (label : Fin sourceCount) :
    table.bijection.forward label = index label (table.entries.get label) :=
  (table.numericValues.val.forward_eq label).trans (table.numericValues.property label)

/-- The numerical inverse recovers the original label of the recorded comparison. -/
theorem backward_selected (table : VertexTable owner physical programs Comparison index)
    (label : Fin sourceCount) : table.bijection.backward (index label (table.entries.get label)) = label :=
  (congrArg table.bijection.backward (table.forward_eq label).symm).trans (table.bijection.backward_forward label)

/-- Each physical label is selected by the stored comparison at its numerical inverse. -/
theorem inverse_index (table : VertexTable owner physical programs Comparison index) (label : Fin targetCount) :
    index (table.bijection.backward label) (table.entries.get (table.bijection.backward label)) = label :=
  (table.forward_eq (table.bijection.backward label)).symm.trans (table.bijection.forward_backward label)

end VertexTable

variable {point : Canonical} {input : GeometricApproximation}
  {apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process}
  {unit : GeometricApproximation} {radicand : Canonical} {nonzero : radicand ≠ 0}
  {ordinary : Preparation.Prepared nonzero curve.rootDegree curve.sheetsAtLeastTwo}
  {family : CoherentRoot.Family ordinary.isolation.tracks} {outputs : ordinary.Outputs family}
  {localized : Residual.Global.Assignment.Preparation
    (Power.Isolation.isolationInput nonzero curve.rootDegree curve.sheetsAtLeastTwo)}

/-- The same actual ordinary output selected in a retained physical mesh vertex frame. -/
@[expose] def VertexSelection
    (entry : AffineSelection curve point input apart unit radicand nonzero ordinary family outputs localized)
    (vertices : Vertices budget) (values : Vertices.Values vertices) (member : point ∈ vertices.coordinates) :=
  NameSelection (fun sheet => (values.get (vertices.index point member sheet)).name)
    (outputs.get entry.owner).val.toApproximation.toNamed

/-- One retained physical sheet selection and both actual image-to-vertex comparisons.

The first comparison targets the exact original base coordinate. The
second targets the same mesh vertex bank's saved root program at the
selected sheet. The actual ordinary Family output remains the input
of the retained selection rather than being replaced by the mesh owner.
-/
@[expose] def VertexComparison
    (entry : AffineSelection curve point input apart unit radicand nonzero ordinary family outputs localized)
    (vertices : Vertices budget) (values : Vertices.Values vertices) (member : point ∈ vertices.coordinates) : Type :=
  (selected : VertexSelection entry vertices values member) ×
    (NamedEquivalent entry.image.val.1.name (CoherentNamed.Coherence.exact point).name ×
      NamedEquivalent entry.image.val.2.name (values.get (vertices.index point member selected.index)).name)

/-- Classify the original selected ordinary track in the same saved physical vertex fibre.

The mesh fibre is looked up once. Its actual prepared frame classifies
the already retained ordinary owner track at the exact equal radicand.
The original output comparison relates the same supplied Family output
to that physical sheet before both saved image comparisons are retained.
-/
def compareVertex
    (entry : AffineSelection curve point input apart unit radicand nonzero ordinary family outputs localized)
    (vertices : Vertices budget) (values : Vertices.Values vertices) (member : point ∈ vertices.coordinates)
    (radicand_eq : radicand = curve.polynomial.eval point) : VertexComparison entry vertices values member :=
  let actual := (vertices.cachedAt point member).2
  let found := Power.Localization.selectFrame localized entry.selection radicand_eq actual.frame
  have cachedName (sheet : Fin sheets) :
      (values.get (vertices.index point member sheet)).name = (vertices.valueAt point member sheet).name :=
    congrArg CoherentNamed.name ((values.get_eq (vertices.index point member sheet)).trans
      (vertices.value_index point member sheet))
  let selected : VertexSelection entry vertices values member :=
    ⟨found.index, (entry.outputEquivalent.symm.trans found.equivalent).transport rfl
      (cachedName found.index).symm⟩
  ⟨selected, entry.baseEquivalent,
    entry.valueEquivalent.trans (entry.outputEquivalent.trans selected.equivalent)⟩

namespace VertexComparison

variable {entry : AffineSelection curve point input apart unit radicand nonzero ordinary family outputs localized}
  {vertices : Vertices budget} {values : Vertices.Values vertices} {member : point ∈ vertices.coordinates}

/-- Read the same physical sheet index and its comparison to the actual ordinary Family output. -/
@[expose] def selected (compared : VertexComparison entry vertices values member) :
    VertexSelection entry vertices values member :=
  compared.1

/-- Read the saved original x-channel comparison at the exact physical base coordinate. -/
@[expose] def base (compared : VertexComparison entry vertices values member) :
    NamedEquivalent entry.image.val.1.name (CoherentNamed.Coherence.exact point).name := compared.2.1

/-- Read the saved original y-channel comparison at the same selected physical sheet. -/
@[expose] def value (compared : VertexComparison entry vertices values member) :
    NamedEquivalent entry.image.val.2.name
      (values.get (vertices.index point member compared.selected.index)).name := compared.2.2

end VertexComparison

section OwnerRecovery

variable {first last : GeometricApproximation}
  {firstApart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation first.toApproximation).name.process}
  {lastApart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation last.toApproximation).name.process}
  {firstUnit lastUnit : GeometricApproximation}

/-- Equal physical sheet selections recover the same original ordinary isolation owner.

Each retained comparison is first composed back to its actual localized
sample program. Original RootSelection stability identifies the same
ordinary owner without repeating localization or mesh classification.
-/
theorem owner_eq_of_vertex_index_eq
    (firstEntry : AffineSelection curve point first firstApart firstUnit radicand nonzero
      ordinary family outputs localized)
    (lastEntry : AffineSelection curve point last lastApart lastUnit radicand nonzero ordinary family outputs localized)
    (vertices : Vertices budget) (values : Vertices.Values vertices) (member : point ∈ vertices.coordinates)
    (firstAt : VertexComparison firstEntry vertices values member)
    (lastAt : VertexComparison lastEntry vertices values member)
    (same : firstAt.selected.index = lastAt.selected.index) : firstEntry.owner = lastEntry.owner :=
  Power.Localization.ownerIndex_eq_of_frameIndex_eq
    (names := fun sheet => (values.get (vertices.index point member sheet)).name)
    firstEntry.selection lastEntry.selection
    ⟨firstAt.selected.index, firstEntry.outputEquivalent.trans firstAt.selected.equivalent⟩
    ⟨lastAt.selected.index, lastEntry.outputEquivalent.trans lastAt.selected.equivalent⟩ same

/-- Equal original ordinary owners recover the same retained physical sheet index.

Both classifications consume the identical saved Family output at that
owner. Their physical value readbacks reduce only the scalar names of
the same cached vertex bank, whose original frame distinguishes sheets.
No track, name program or classification is reconstructed.
-/
theorem vertex_index_eq_of_owner_eq
    (firstEntry : AffineSelection curve point first firstApart firstUnit radicand nonzero
      ordinary family outputs localized)
    (lastEntry : AffineSelection curve point last lastApart lastUnit radicand nonzero
      ordinary family outputs localized)
    (vertices : Vertices budget) (values : Vertices.Values vertices) (member : point ∈ vertices.coordinates)
    (firstAt : VertexComparison firstEntry vertices values member)
    (lastAt : VertexComparison lastEntry vertices values member)
    (same : firstEntry.owner = lastEntry.owner) : firstAt.selected.index = lastAt.selected.index := by
  let actual := (vertices.cachedAt point member).2
  let comparison := firstAt.selected.equivalent.symm.trans
    (lastAt.selected.equivalent.transport
      (congrArg (fun owner : Fin sheets => (outputs.get owner).val.toApproximation.toNamed) same.symm) rfl)
  have firstName := congrArg CoherentNamed.name
    ((values.get_eq (vertices.index point member firstAt.selected.index)).trans
      (vertices.value_index point member firstAt.selected.index))
  have lastName := congrArg CoherentNamed.name
    ((values.get_eq (vertices.index point member lastAt.selected.index)).trans
      (vertices.value_index point member lastAt.selected.index))
  exact actual.frame.distinguish firstAt.selected.index lastAt.selected.index
    (comparison.transport firstName lastName)

end OwnerRecovery

end AffineSelection

end OuterRadius

end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
