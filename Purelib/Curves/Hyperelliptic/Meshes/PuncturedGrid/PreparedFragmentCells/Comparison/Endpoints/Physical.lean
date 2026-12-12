module

public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedFragmentCells.Comparison.Endpoints.Path
public import Purelib.Curves.Hyperelliptic.Paths.PreparedSubdivisionTrace.Trace.Crop
import Purelib.Roots.SquareRoot.Continuation.SquareRootTrackEquivalence
import Purelib.Roots.SquareRoot.Owner.Transport

open Purelib.Roots.Coherent

/-! # An actual contained query crop on the two retained regular-fragment Point Owners

The lower query is supplied and the upper query is already retained.
Two new original stationary joins attach their certified contained moving
crop to the unchanged lower and upper Points. No primitive normalization,
path homotopy or canonical comparison is asserted by endpoint agreement.
-/

public section

namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedFragmentCells

namespace PrimitiveFragmentCell.RegularRequest.UpperEndpoint

open Purelib
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Branches
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks (FaceDomainBank)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedPrimitiveSplits (PrimitiveAxes)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rectangle (AxisPartition)
open Purelib.Geometry.Rectangle.Partition
open Purelib.Curves.Hyperelliptic.Integration.PreparedConstantModels (PreparedEdge)
open Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore (CenteredEdge)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces (PuncturedFaces RegularLocation)
open Purelib.Roots.OwnerTraceReadings (Owner OwnerJoin ownerName)
open Purelib.Roots.OwnerTracePath (OwnerPath OwnerLink)
open Purelib.Roots.Continuation.PreparedSubdivisionTrace.PreparedTraceBudget.Trace (CropComparisons)
open Purelib.Roots.SquareRoot.Continuation.SquareRootTrackEquivalence (ownerRootName_castOwnerParameter)
open Purelib.Curves.Hyperelliptic.Readings.UniformPreparedRequests (LocalRequest)
open Purelib.Roots.SquareRoot.Owner.Transport (castOwnerParameter castOwnerParameter_heq)

variable {genus count : Nat} {curve : HyperellipticCurve genus} {differential : Differential genus}
variable {branches : BranchIsolation.Data curve} {higher : 1 < curve.polynomial.natDegree}
variable {bank : BranchCellBank curve branches higher} {faces : PuncturedFaces bank}
variable {frames : Roots.SquareRoot.Grid.RootFrames bank.grid} {axes : PrimitiveAxes bank.grid}
variable {parent : CenteredEdge curve differential} {requestTarget : Rational}
variable {cuts : List Rational} {partition : AxisPartition 0 1 cuts}
variable {interval : PreparedAxisPartitions.Interval} {domains : FaceDomainBank frames faces.regulars}
variable {request : LocalRequest parent count requestTarget}
variable {fragment : PrimitiveFragmentCell axes parent partition interval}
variable {location : RegularLocation faces.regulars fragment.cell}
variable {retained : RegularRequest domains request fragment location}
variable (upper : retained.UpperEndpoint)

/-- Reindex the SAME lower query Owner to the literal lower fragment endpoint. -/
def sourceOwner (query : PreparedEdge.Query parent.edge interval.lower fragment.lower_inside) :
    Owner (curve.polynomial.eval fragment.first) :=
  castOwnerParameter (congrArg curve.polynomial.eval fragment.first_eq.symm) query.owner

/-- Reindex the SAME retained upper query Owner to the literal upper fragment endpoint. -/
def targetOwner : Owner (curve.polynomial.eval fragment.last) :=
  castOwnerParameter (congrArg curve.polynomial.eval fragment.last_eq.symm) upper.query.owner

/-- Exact endpoint reindexing preserves the lower Query Owner's original root name. -/
private theorem sourceOwner_name
    (query : PreparedEdge.Query parent.edge interval.lower fragment.lower_inside) :
    ownerName (sourceOwner (fragment := fragment) query) = ownerName query.owner := by
  unfold sourceOwner
  exact ownerRootName_castOwnerParameter
    (congrArg curve.polynomial.eval fragment.first_eq.symm) query.owner

/-- Exact endpoint reindexing preserves the retained upper Query Owner's original root name. -/
private theorem targetOwner_name : ownerName upper.targetOwner = ownerName upper.query.owner := by
  unfold targetOwner
  exact ownerRootName_castOwnerParameter
    (congrArg curve.polynomial.eval fragment.last_eq.symm) upper.query.owner

/-- Reindex and reverse the supplied lower comparison to the same retained Point and Query Owners. -/
def sourceEquivalent
    (query : PreparedEdge.Query parent.edge interval.lower fragment.lower_inside)
    (compared : NamedEquivalent (ownerName query.owner) retained.sample.certificate.value.name) :
    NamedEquivalent (ownerName retained.sample.owner) (ownerName (sourceOwner (fragment := fragment) query)) := by
  let shifted : NamedEquivalent (ownerName (sourceOwner (fragment := fragment) query))
      retained.sample.certificate.value.name :=
    NamedEquivalent.transport (sourceOwner_name query).symm rfl compared
  change NamedEquivalent retained.sample.certificate.value.name
    (ownerName (sourceOwner (fragment := fragment) query))
  exact shifted.symm

/-- Reindex the supplied upper comparison to the same retained Query and Point Owners. -/
def targetEquivalent
    (compared : NamedEquivalent (ownerName upper.query.owner) upper.sample.certificate.value.name) :
    NamedEquivalent (ownerName upper.targetOwner) (ownerName upper.sample.owner) := by
  change NamedEquivalent (ownerName upper.targetOwner) upper.sample.certificate.value.name
  exact NamedEquivalent.transport upper.targetOwner_name.symm rfl compared

/-- Consume the original crop once and change only its exact endpoint and whole Owner indices. -/
def queryCrop
    (physical : CropComparisons parent interval.lower interval.upper fragment.lower_inside fragment.upper_inside)
    (query : PreparedEdge.Query parent.edge interval.lower fragment.lower_inside) :
    OwnerPath curve.polynomial fragment.first (sourceOwner (fragment := fragment) query)
      fragment.last upper.targetOwner :=
  let actual := physical.2 query upper.query
  actual.castEndpoints fragment.first_eq.symm fragment.last_eq.symm
    (castOwnerParameter_heq (congrArg curve.polynomial.eval fragment.first_eq.symm) query.owner).symm
    (castOwnerParameter_heq (congrArg curve.polynomial.eval fragment.last_eq.symm) upper.query.owner).symm

/-- Exact endpoint/Owner transports preserve the supplied moving crop's one terminal occurrence. -/
theorem queryCrop_vertices
    {physical : CropComparisons parent interval.lower interval.upper fragment.lower_inside fragment.upper_inside}
    {query : PreparedEdge.Query parent.edge interval.lower fragment.lower_inside}
    (vertices : (physical.2 query upper.query).vertices = [parent.edge.point interval.upper]) :
    (upper.queryCrop physical query).vertices = [fragment.last] := by
  unfold queryCrop
  rewrite (config := {transparency := .default}) [OwnerPath.castEndpoints_vertices]
  exact vertices.trans (congrArg (fun point : Canonical => [point]) fragment.last_eq.symm)

section

open Purelib.Data.Rat
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Curves.Hyperelliptic.RootContinuation
open Purelib.Roots.Coherent.CoherentRoot.StateCache (Entry)

attribute [local irreducible] sourceOwner targetOwner sourceEquivalent targetEquivalent queryCrop
  OwnerJoin.acquire PreparedEdge.point Polynomial.Geometry.ClearPath.ClearSegment.pointAt
  DensePolynomial.eval Fraction.mul Fraction.add Fraction.sub
  castOwnerParameter PreparedEdge.Query.owner PreparedEdge.Query.direct
  Entry.next CoherentRoot.StateCache.first

/-- Exact factory laws tying the comparisons, crop, endpoint joins and composed path of `SampleCrop`. -/
structure SampleCropLaws
    (physical : CropComparisons parent interval.lower interval.upper fragment.lower_inside fragment.upper_inside)
    (query : PreparedEdge.Query parent.edge interval.lower fragment.lower_inside)
    (compared :
      NamedEquivalent (ownerName query.owner) retained.sample.certificate.value.name ×
        NamedEquivalent (ownerName upper.query.owner) upper.sample.certificate.value.name)
    (queryPath : OwnerPath curve.polynomial fragment.first (sourceOwner (fragment := fragment) query)
      fragment.last upper.targetOwner)
    (source : OwnerJoin retained.sample.owner (sourceOwner (fragment := fragment) query))
    (target : OwnerJoin upper.targetOwner upper.sample.owner)
    (path : OwnerPath curve.polynomial fragment.first retained.sample.owner fragment.last upper.sample.owner) :
    Prop where
  /-- The whole retained comparison pair is the original same-query comparison factory. -/
  compared_eq : compared = upper.queryComparisons query
  /-- The entire retained moving crop is the same actual selected physical operation on both original Queries. -/
  queryPath_eq : queryPath = upper.queryCrop physical query
  /-- The whole source join retains the actual original acquisition and signed comparison from the cached pair. -/
  source_eq : source = OwnerJoin.acquire retained.sample.owner (sourceOwner (fragment := fragment) query)
    (sourceEquivalent query compared.1)
  /-- The whole target join retains its original acquisition and the same cached upper comparison. -/
  target_eq : target = OwnerJoin.acquire upper.targetOwner upper.sample.owner
    (upper.targetEquivalent compared.2)
  /-- The full final path is the literal stationary/moving/stationary composition of those same retained results. -/
  path_eq : path = OwnerPath.cons
    (OwnerLink.stationary curve.polynomial fragment.first source)
    (queryPath.append (OwnerPath.cons
      (OwnerLink.stationary curve.polynomial fragment.last target)
      (OwnerPath.nil fragment.last upper.sample.owner)))

/-- Five complete retained results and their exact original factories on the supplied physical crop and Queries.

The carriers are independent: one comparison pair, one query-owned crop,
two genuine new stationary joins and the final Point-owned composition.
The old Point/Entry/domain/split and both original Queries are unchanged.
-/
structure SampleCrop
    (physical : CropComparisons parent interval.lower interval.upper fragment.lower_inside fragment.upper_inside)
    (query : PreparedEdge.Query parent.edge interval.lower fragment.lower_inside) where
  /-- Both whole actual endpoint comparisons without another query or Point comparison. -/
  compared :
    NamedEquivalent (ownerName query.owner) retained.sample.certificate.value.name ×
      NamedEquivalent (ownerName upper.query.owner) upper.sample.certificate.value.name
  /-- The whole query-owned physical crop under its exact fragment endpoint transports. -/
  queryPath : OwnerPath curve.polynomial fragment.first (sourceOwner (fragment := fragment) query)
    fragment.last upper.targetOwner
  /-- The actual new source join from the retained lower Point to its same queried Owner. -/
  source : OwnerJoin retained.sample.owner (sourceOwner (fragment := fragment) query)
  /-- The actual new target join from the retained upper Query to the same upper Point. -/
  target : OwnerJoin upper.targetOwner upper.sample.owner
  /-- The complete Point-owned path, preserving the source, moving and target order. -/
  path : OwnerPath curve.polynomial fragment.first retained.sample.owner fragment.last upper.sample.owner
  /-- Exact factory laws tying the retained comparisons, crop, endpoint joins and composed path. -/
  laws : upper.SampleCropLaws physical query compared queryPath source target path

end

namespace SampleCrop

/-- Compare the retained Queries once, construct their crop once, and acquire both actual endpoint joins once. -/
def build
    (physical : CropComparisons parent interval.lower interval.upper fragment.lower_inside fragment.upper_inside)
    (query : PreparedEdge.Query parent.edge interval.lower fragment.lower_inside) : upper.SampleCrop physical query :=
  let compared := upper.queryComparisons query
  let cropped := upper.queryCrop physical query
  let source := OwnerJoin.acquire retained.sample.owner (sourceOwner (fragment := fragment) query)
    (sourceEquivalent query compared.1)
  let target := OwnerJoin.acquire upper.targetOwner upper.sample.owner
    (upper.targetEquivalent compared.2)
  let path := OwnerPath.cons (OwnerLink.stationary curve.polynomial fragment.first source)
    (cropped.append (OwnerPath.cons (OwnerLink.stationary curve.polynomial fragment.last target)
      (OwnerPath.nil fragment.last upper.sample.owner)))
  ⟨compared, cropped, source, target, path, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩

variable {upper}
variable {physical : CropComparisons parent interval.lower interval.upper fragment.lower_inside fragment.upper_inside}
variable {query : PreparedEdge.Query parent.edge interval.lower fragment.lower_inside}

/-- The whole retained comparison pair is the original same-query comparison factory. -/
theorem compared_eq (cropped : upper.SampleCrop physical query) :
    cropped.compared = upper.queryComparisons query :=
  cropped.laws.compared_eq

/-- The entire retained moving crop is the same actual selected physical operation on both original Queries. -/
theorem queryPath_eq (cropped : upper.SampleCrop physical query) :
    cropped.queryPath = upper.queryCrop physical query :=
  cropped.laws.queryPath_eq

/-- The whole source join retains the actual original acquisition and signed comparison from the cached pair. -/
theorem source_eq (cropped : upper.SampleCrop physical query) :
    cropped.source = OwnerJoin.acquire retained.sample.owner (sourceOwner (fragment := fragment) query)
      (sourceEquivalent query cropped.compared.1) :=
  cropped.laws.source_eq

/-- The whole target join retains its original acquisition and the same cached upper comparison. -/
theorem target_eq (cropped : upper.SampleCrop physical query) :
    cropped.target = OwnerJoin.acquire upper.targetOwner upper.sample.owner
      (upper.targetEquivalent cropped.compared.2) :=
  cropped.laws.target_eq

/-- The full final path is the literal stationary/moving/stationary composition of those same retained results. -/
theorem path_eq (cropped : upper.SampleCrop physical query) :
    cropped.path = OwnerPath.cons
      (OwnerLink.stationary curve.polynomial fragment.first cropped.source)
      (cropped.queryPath.append (OwnerPath.cons
        (OwnerLink.stationary curve.polynomial fragment.last cropped.target)
        (OwnerPath.nil fragment.last upper.sample.owner))) :=
  cropped.laws.path_eq

variable (cropped : upper.SampleCrop physical query)

/-- The stored query-owned path keeps the actual selected crop's literal one-vertex geometry. -/
theorem queryPath_vertices
    (vertices : (physical.2 query upper.query).vertices = [parent.edge.point interval.upper]) :
    cropped.queryPath.vertices = [fragment.last] :=
  (congrArg (fun path : OwnerPath curve.polynomial fragment.first (sourceOwner (fragment := fragment) query)
    fragment.last upper.targetOwner => path.vertices) cropped.queryPath_eq).trans
      (upper.queryCrop_vertices vertices)

end SampleCrop

end PrimitiveFragmentCell.RegularRequest.UpperEndpoint

end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedFragmentCells

end
