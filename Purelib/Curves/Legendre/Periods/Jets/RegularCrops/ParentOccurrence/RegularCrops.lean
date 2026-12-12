module

public import Purelib.Curves.Legendre.Periods.Jets.RegularCrops.ParentOccurrence.RegularCrop
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedFragmentCells.Comparison.Endpoints.Path
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedFragmentCells.Comparison.Endpoints.Physical.Entries
import Purelib.Polynomial.Winding.Polygon.Basic

open Purelib.Roots.Coherent

/-! # Retained physical crops and regular-face replacements

One original source occurrence supplies the actual crop at the two retained
grid-crossing fractions. The lower regular request is given. One upper
endpoint, one lower Query, the original physical crop and its same-face
replacement are retained with complete factories. Endpoint sheet incidence
is derived from the actual crop, not from total circuit winding.
-/

public section

namespace Purelib.Curves.Legendre.Periods.Jets.Source.Cell

namespace PreparedParents.Trace.Physical.Spine.Sources.ParentOccurrence

open Purelib
open Purelib.Curves.Hyperelliptic.Branches
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks (FaceDomainBank)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedPrimitiveSplits (PrimitiveAxes)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedFragmentCells (PrimitiveFragmentCell)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedFragmentCells.PrimitiveFragmentCell (RegularRequest)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedFragmentCells.PrimitiveFragmentCell.RegularRequest
  (UpperEndpoint)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Path.Gaussian.Lifted.Basic (LiftedPoint LiftedPath)
open Purelib.Geometry.Rectangle (AxisPartition)
open Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions (Interval)
open Purelib.Integration.Path.Primitive.PrimitiveEdge
open Purelib.Polynomial.Winding.Polygon.Basic (chainRaw)
open Purelib.Curves.Hyperelliptic.Integration.PreparedConstantModels (PreparedEdge)
open Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore (CenteredEdge)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces (PuncturedFaces RegularLocation)
open Purelib.Roots.OwnerTracePath (OwnerPath)
open Purelib.Roots.Continuation.PreparedSubdivisionTrace.PreparedTraceBudget.Trace (CropComparisons)
open Purelib.Curves.Hyperelliptic.Readings.UniformPreparedRequests (LocalRequest)

variable {parameter : Canonical} {frame : Paths.Frame parameter} {basis : Differential 1}
variable {count floor : Nat} {sheet : Fin 2}
variable {baseStart baseFinish : LiftedPoint 2} {original : LiftedPath 2 baseStart baseFinish} {stage : Nat}
variable {targets : CellEndpoints.Targets original stage}
variable {parent : CenteredEdge (Fibre.frameCurve frame) basis}
variable (occurrence : ParentOccurrence (frame := frame) (basis := basis) (count := count) (floor := floor)
  (sheet := sheet) (targets := targets) parent)
variable {branches : BranchIsolation.Data (Fibre.frameCurve frame)}
variable {higher : 1 < (Fibre.frameCurve frame).polynomial.natDegree}
variable {bank : BranchCellBank (Fibre.frameCurve frame) branches higher} {faces : PuncturedFaces bank}
variable {frames : Roots.SquareRoot.Grid.RootFrames bank.grid} {axes : PrimitiveAxes bank.grid}
variable {localCount : Nat} {target : Rational} {request : LocalRequest parent localCount target}
variable {cuts : List Rational} {partition : AxisPartition 0 1 cuts} {interval : Interval}
variable {domains : FaceDomainBank frames faces.regulars}
variable {fragment : PrimitiveFragmentCell axes parent partition interval}
variable {location : RegularLocation faces.regulars fragment.cell}
variable (retained : RegularRequest domains request fragment location)

section

open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Roots.Coherent.CoherentRoot.StateCache (Entry)
open Purelib.Curves.Hyperelliptic.RootContinuation

attribute [local irreducible]
  Purelib.Curves.Legendre.Paths.polynomial
  Purelib.Curves.Hyperelliptic.Integration.UniformPrimitiveNeighborhoods.Bounds.PreparedSeed.neighborhood
  Purelib.Geometry.Rational.Box.Square.Centered.BoxTransport.centeredBox
  Entry.next CoherentRoot.StateCache.first
  DensePolynomial.eval DensePolynomial.normalize DensePolynomial.scale DensePolynomial.add

/-- Factory equalities for the retained physical crop, endpoint caches, sample crop and face replacement. -/
structure CroppedLeafLaws
    (physical : CropComparisons parent interval.lower interval.upper fragment.lower_inside fragment.upper_inside)
    (upper : retained.UpperEndpoint)
    (lower : PreparedEdge.Query parent.edge interval.lower fragment.lower_inside)
    (crop : upper.SampleCrop physical lower)
    (replacement : OwnerPath (Fibre.frameCurve frame).polynomial fragment.first retained.sample.owner
      fragment.last upper.sample.owner) : Prop where
  /-- The stored physical operation is the entire original crop on this exact selected source occurrence. -/
  physical_eq : physical = occurrence.cropComparisons interval.lower interval.upper
    fragment.lower_inside fragment.upper_inside interval.ordered.le
  /-- The stored upper endpoint is the whole original endpoint producer result. -/
  upper_eq : upper = UpperEndpoint.build retained
  /-- The stored lower Query is the whole original query producer result at the literal lower fraction. -/
  lower_eq : lower = PreparedEdge.Query.build parent.edge interval.lower fragment.lower_inside
  /-- The same retained crop was constructed on the exact two retained Queries and original Point Owners. -/
  crop_eq : crop = UpperEndpoint.SampleCrop.build upper physical lower
  /-- The retained replacement is the whole original through-anchor construction on those same endpoint caches. -/
  replacement_eq : replacement = upper.throughAnchor

/-- The actual original crop, both endpoint caches and its retained same-face replacement.

The output uses existing certified products throughout. The two paths
keep identical original Point Owners and all stationary joins; no root
Owner is selected from a coordinate, sheet label or winding integer.
-/
structure CroppedLeaf where
  /-- Read the exact original occurrence's physical crop operation, retaining its native endpoint comparisons. -/
  physical : CropComparisons parent interval.lower interval.upper fragment.lower_inside fragment.upper_inside
  /-- Read the complete upper Point, Query and same-face acquisition built once for this original leaf. -/
  upper : retained.UpperEndpoint
  /-- Read the exact lower Query at the actual original grid-crossing fraction. -/
  lower : PreparedEdge.Query parent.edge interval.lower fragment.lower_inside
  /-- Read the complete Point-owned physical path and both genuine stationary endpoint joins. -/
  crop : upper.SampleCrop physical lower
  /-- Read the same cached lower-return and upper-outward face replacement. -/
  replacement : OwnerPath (Fibre.frameCurve frame).polynomial fragment.first retained.sample.owner
    fragment.last upper.sample.owner
  /-- Factory equalities certifying the stored crop, endpoint caches, sample crop and replacement. -/
  laws : CroppedLeafLaws occurrence retained physical upper lower crop replacement

end

namespace CroppedLeaf

/-- Construct each original cache once, then retain the literal same-face replacement on those caches. -/
def build : CroppedLeaf occurrence retained :=
  let physical := occurrence.cropComparisons interval.lower interval.upper fragment.lower_inside
    fragment.upper_inside interval.ordered.le
  let upper := UpperEndpoint.build retained
  let lower := PreparedEdge.Query.build parent.edge interval.lower fragment.lower_inside
  let cropped := UpperEndpoint.SampleCrop.build upper physical lower
  let replacement := upper.throughAnchor
  ⟨physical, upper, lower, cropped, replacement, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩

variable {occurrence retained}

/-- The stored physical operation is the entire original crop on this exact selected source occurrence. -/
theorem physical_eq (leaf : CroppedLeaf occurrence retained) :
    leaf.physical = occurrence.cropComparisons interval.lower interval.upper
      fragment.lower_inside fragment.upper_inside interval.ordered.le :=
  leaf.laws.physical_eq

/-- The stored upper endpoint is the whole original endpoint producer result. -/
theorem upper_eq (leaf : CroppedLeaf occurrence retained) :
    leaf.upper = UpperEndpoint.build retained :=
  leaf.laws.upper_eq

/-- The stored lower Query is the whole original query producer result at the literal lower fraction. -/
theorem lower_eq (leaf : CroppedLeaf occurrence retained) :
    leaf.lower = PreparedEdge.Query.build parent.edge interval.lower fragment.lower_inside :=
  leaf.laws.lower_eq

/-- The same retained crop was constructed on the exact two retained Queries and original Point Owners. -/
theorem crop_eq (leaf : CroppedLeaf occurrence retained) :
    leaf.crop = UpperEndpoint.SampleCrop.build leaf.upper leaf.physical leaf.lower :=
  leaf.laws.crop_eq

/-- The retained replacement is the whole original through-anchor construction on those same endpoint caches. -/
theorem replacement_eq (leaf : CroppedLeaf occurrence retained) :
    leaf.replacement = leaf.upper.throughAnchor :=
  leaf.laws.replacement_eq

variable (leaf : CroppedLeaf occurrence retained)

/-- The moving query path retains the actual single upper endpoint of this exact original source crop. -/
theorem vertices : (leaf.physical.2 leaf.lower leaf.upper.query).vertices =
    [parent.edge.point interval.upper] := by
  have same := congrArg (fun selected : CropComparisons parent interval.lower interval.upper
    fragment.lower_inside fragment.upper_inside => (selected.2 leaf.lower leaf.upper.query).vertices)
    leaf.physical_eq
  exact same.trans (occurrence.cropComparisons_vertices interval.lower interval.upper fragment.lower_inside
    fragment.upper_inside interval.ordered.le leaf.lower leaf.upper.query)

/-- The SAME original physical crop reaches the upper acquisition's actual selected face sheet. -/
theorem sheet_eq : retained.compared.acquired.entry.sheet = leaf.upper.acquired.entry.sheet :=
  leaf.crop.upper_sheet leaf.vertices

/-- The two retained Point-owned paths have their actual common open face winding.

This is a local incidence of the original physical thread and its regular
face replacement. It does not identify a canonical cut word or discard
either path's stationary endpoint comparisons.
-/
theorem winding_eq :
    chainRaw (Fibre.frameCurve frame).polynomial fragment.first leaf.crop.path.vertices =
      chainRaw (Fibre.frameCurve frame).polynomial fragment.first leaf.replacement.vertices :=
  (leaf.crop.winding_eq_throughAnchor leaf.vertices).trans
    (congrArg (fun path : OwnerPath (Fibre.frameCurve frame).polynomial fragment.first retained.sample.owner
      fragment.last leaf.upper.sample.owner =>
        chainRaw (Fibre.frameCurve frame).polynomial fragment.first path.vertices) leaf.replacement_eq).symm

end CroppedLeaf

end PreparedParents.Trace.Physical.Spine.Sources.ParentOccurrence

end Purelib.Curves.Legendre.Periods.Jets.Source.Cell

end
