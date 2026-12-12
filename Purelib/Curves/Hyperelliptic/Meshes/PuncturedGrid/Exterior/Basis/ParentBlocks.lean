module
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Rational.Box.Basic

import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.RegularBounds
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalExteriorCollar
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalInnerInverse
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SourceCuts
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SurfaceOccurrences
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.RegularDomainMeshes
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.TwoSheetBilinearRequest
import Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions
import Purelib.Geometry.Rectangle.Partition.PreparedSegmentCuts
import Purelib.Geometry.Rectangle.SourceIntervals
import Purelib.Curves.Hyperelliptic.Integration.PreparedParentAxisLocation
import Purelib.Curves.Hyperelliptic.Integration.PreparedParentSplitSelection
import Purelib.Integration.Rectangular.RectangularAxisParameterRange
import Purelib.Curves.Hyperelliptic.Meshes.FramedPuncturedGrid
import Purelib.Curves.Hyperelliptic.Meshes.LiftedPuncturedGrid
import Purelib.Geometry.Rectangle.Partition.RectangularObservationMesh
import Purelib.Approximation.InverseRootPolynomial
import Purelib.Integration.InverseModel.RectangularInverseModels
import Purelib.Geometry.Rectangle.Partition.RectangularSegmentRefinement
import Purelib.Integration.Rectangular.RectangularSegmentSplitting
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SourceBlockParameters
import Mathlib.Algebra.Ring.Defs
import Mathlib.Order.Defs.PartialOrder
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Curves.Hyperelliptic.Branches.FramedBranchCellBank
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Cut.PrimitiveBanks
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.EnteredPaths
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Entries
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Periods
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.MeshEdgeContainment
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Vector.Dependent
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Geometry.ClearPath
import Purelib.Polynomial.Geometry.Grid.ClearGrid
import Purelib.Curves.Hyperelliptic.Integration.PreparedConstantModels
import Purelib.Curves.Hyperelliptic.Integration.PreparedParentSplitting
import Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces
import Purelib.Curves.Hyperelliptic.Paths.PreparedPathDecomposition
import Purelib.Curves.Hyperelliptic.Paths.PreparedPathParentCaches
import Purelib.Tactic.Ring

open Purelib.Integration.InverseModel

open Purelib.Integration.Rectangular

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian

open Purelib.Geometry.Rectangle.Partition

open Purelib.Data.Rat.Fraction.Order

open Purelib.Curves

open Purelib.Geometry

open Purelib.Curves.Hyperelliptic

@[expose] public section

/-! Locate canonical physical intervals in the original exterior parent cache. -/
namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.ParentBlocks

open Purelib.Curves.Hyperelliptic.Normalization

open Purelib.Data.Rat.Fraction.Compatibility
variable {genus : Nat} {curve : Basic.HyperellipticCurve genus} {branches :
  Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {base : Meshes.FramedPuncturedGrid curve branches higher}
  {lifted : Meshes.LiftedPuncturedGrid base} {differential other : Differentials.Basic.Differential genus}
  {collar : Charts.Reciprocal.ReciprocalExteriorCollar.Data curve} {cap :
    Charts.Reciprocal.ReciprocalInnerInverse.Data curve collar}
  {regular : Charts.Reciprocal.Disk.RegularBounds.Data cap} {domains :
    Face.DomainBanks.FaceDomainBank lifted.frames base.faces.regulars}
  {occurrence :
    SurfaceOccurrences.LiftedPuncturedGrid.ExteriorProgram.SurfaceOccurrence
    regular domains differential}

/-- Read a parent at its retained original cache index. -/
def cacheParent (occurrence :
  SurfaceOccurrences.LiftedPuncturedGrid.ExteriorProgram.SurfaceOccurrence
  regular domains differential)
    (index : Fin occurrence.compared.entered.cache.parents.length) :=
  Integration.PreparedParentSplitSelection.parentAt occurrence.compared.entered.cache.parents index

/-- The original parent, retained split and executable parameter interval for a physical mesh block.

The signed endpoint order, physical-axis correspondence and located subinterval share that exact cached parent. -/
structure ParentBlock (occurrence :
  SurfaceOccurrences.LiftedPuncturedGrid.ExteriorProgram.SurfaceOccurrence
  regular domains differential)
    (vertical forward : Bool) (physical : Rectangle.Partition.PreparedAxisPartitions.Interval) where
  /-- The selected parent's original finite cache index. -/ index : Fin occurrence.compared.entered.cache.parents.length
  /-- The retained splitting certificate for that exact original cached parent. -/ split :
    Integration.PreparedParentSplitSelection.Selected occurrence.compared.entered.mesh.splits
    (ParentBlocks.cacheParent occurrence index)
  /-- The original parent endpoints increase strictly in the signed traversal direction. -/ ordered :
    SourceBlockParameters.signedAxis vertical forward
    ((ParentBlocks.cacheParent occurrence index).edge.point 0) <
    SourceBlockParameters.signedAxis vertical forward
      ((ParentBlocks.cacheParent occurrence index).edge.point 1)
  /-- The executable parameter range for the signed physical block. -/ parameters :
    RectangularAxisParameterRange.AxisParameterRange
    (SourceBlockParameters.signedAxis vertical forward
    ((ParentBlocks.cacheParent occurrence index).edge.point 0))
    (SourceBlockParameters.signedAxis vertical forward
      ((ParentBlocks.cacheParent occurrence index).edge.point 1))
      (SourceBlockParameters.signedInterval forward physical)
  /-- The retained parameter range has the actual physical-axis correspondence. -/ correspondence :
    Rectangle.SourceIntervals.AxisCorrespondence vertical
    ((ParentBlocks.cacheParent occurrence index).edge.point 0)
      ((ParentBlocks.cacheParent occurrence index).edge.point 1)
      parameters.range physical
  /-- The same parameter range is located in the original retained parent split. -/ located :
    RectangularSegmentRefinement.Subinterval split.split parameters.range

constructive_injectivity ParentBlock

/-- A retained mesh cut lies outside a physical interval in the selected signed orientation. -/
private theorem signed_outside {columns rows : Nat} {geometry : RectangularInverseModels.Geometry columns
  rows}
    {cuts : RectangularSegmentSplitting.GridCuts geometry} {meshBox : Rational.Box}
    (mesh : RectangularObservationMesh.ObservationMesh cuts meshBox) (vertical forward : Bool)
    {physical : Rectangle.Partition.PreparedAxisPartitions.Interval} (member : physical ∈
      Rectangle.SourceIntervals.axisIntervals mesh vertical)
    {point : InverseRootPolynomial.Gaussian} (present : point ∈ mesh.points) :
    SourceBlockParameters.signedAxis vertical forward point ≤
      (SourceBlockParameters.signedInterval forward physical).lower ∨
      (SourceBlockParameters.signedInterval forward physical).upper ≤
        SourceBlockParameters.signedAxis vertical forward point := open
        Data.Rat in by
  have outside := Rectangle.SourceIntervals.axis_cut_outside mesh vertical member present
  cases forward with
  | true => exact outside
  | false =>
    exact outside.elim (fun bound => Or.inr (Arithmetic.neg_le_neg_direct bound))
      (fun bound => Or.inl (Arithmetic.neg_le_neg_direct bound))

/-- A retained physical mesh cut cannot lie strictly inside the corresponding signed side block. -/
theorem signed_outside_for_block {columns rows : Nat} {geometry : RectangularInverseModels.Geometry
  columns rows}
    {cuts : RectangularSegmentSplitting.GridCuts geometry} {meshBox : Rational.Box}
    (mesh : RectangularObservationMesh.ObservationMesh cuts meshBox) (vertical forward : Bool)
    {physical : Rectangle.Partition.PreparedAxisPartitions.Interval} (member : physical ∈
      Rectangle.SourceIntervals.axisIntervals mesh vertical)
    {point : InverseRootPolynomial.Gaussian} (present : point ∈ mesh.points) :
    SourceBlockParameters.signedAxis vertical forward point ≤
      (SourceBlockParameters.signedInterval forward physical).lower ∨
      (SourceBlockParameters.signedInterval forward physical).upper ≤
        SourceBlockParameters.signedAxis vertical forward point := open
        Data.Rat in by
  have outside := Rectangle.SourceIntervals.axis_cut_outside mesh vertical member present
  cases forward with
  | true => exact outside
  | false =>
    exact outside.elim (fun bound => Or.inr (Arithmetic.neg_le_neg_direct bound))
      (fun bound => Or.inl (Arithmetic.neg_le_neg_direct bound))

/-- Remove simultaneous negation from the retained affine parameter identity. -/
private theorem unneg_affine {first last parameter value : InverseRootPolynomial.Coordinate}
    (equal : -first + parameter * (-last - -first) = -value) :
    first + parameter * (last - first) = value :=
  (show first + parameter * (last - first) = -(-first + parameter * (-last - -first)) by ring1).trans
    ((congrArg Neg.neg equal).trans (neg_neg value))

/-- Convert a negated affine endpoint identity to its original physical-coordinate identity. -/
theorem unneg_affine_for_block {first last parameter value : InverseRootPolynomial.Coordinate}
    (equal : -first + parameter * (-last - -first) = -value) :
    first + parameter * (last - first) = value :=
  (show first + parameter * (last - first) = -(-first + parameter * (-last - -first)) by ring1).trans
    ((congrArg Neg.neg equal).trans (neg_neg value))

/-- Locate by the original cache index, preserving repeated parents and the
shared mesh's retained split. No numerical source evaluation is required. -/
def ParentBlock.build
    {prepared :
      SurfaceOccurrences.LiftedPuncturedGrid.ExteriorProgram.AllSurfacePreparation
      regular domains differential} {previous :
      RegularDomainMeshes.RegularMeshes.CommonCuts domains}
    (selected : SourceCuts prepared previous) (member :
      occurrence ∈ prepared.occurrences)
    {coarseDepth : Nat} {fixed : (sheet : Fin 2) →
      RegularDomainMeshes.RegularMeshes.Preflights domains sheet} {meshTarget :
      InverseRootPolynomial.Coordinate}
    (request : TwoSheetBilinearRequest.TwoSheetRequest (fun sheet =>
      RegularDomainMeshes.RegularMeshes.build domains selected.cuts sheet
      coarseDepth) fixed meshTarget)
    (sheet : Fin 2) (position : Fin base.faces.regulars.length)
    (vertical forward : Bool) (physical : Rectangle.Partition.PreparedAxisPartitions.Interval)
    (present : physical ∈ Rectangle.SourceIntervals.axisIntervals
      ((request.entries.get sheet).meshes.entries.get position) vertical)
    (lower : SourceBlockParameters.signedAxis vertical forward
      occurrence.start ≤ SourceBlockParameters.blockMidpoint forward
      physical)
    (upper : SourceBlockParameters.blockMidpoint forward physical <
      SourceBlockParameters.signedAxis vertical forward occurrence.finish) :
    ParentBlock occurrence vertical forward physical :=
      open Purelib.Data.Rat in by
  let found := Integration.PreparedParentAxisLocation.ParentCache.locateAxis occurrence.compared.entered.cache
    (SourceBlockParameters.signedAxis vertical forward)
    (SourceBlockParameters.blockMidpoint forward physical) lower upper
  let split := Integration.PreparedParentSplitSelection.select
    occurrence.compared.entered.mesh.splits found.index
  have firstPoint := RectangularSegmentRefinement.coordinate_point_mem split.split split.split.partition.lower_mem
  have lastPoint := RectangularSegmentRefinement.coordinate_point_mem split.split split.split.partition.upper_mem
  rw [Rectangle.Partition.PreparedSegmentCuts.point_zero] at firstPoint
  rw [Rectangle.Partition.PreparedSegmentCuts.point_one] at lastPoint
  have firstOutside := ParentBlocks.signed_outside_for_block
    ((request.entries.get sheet).meshes.entries.get position) vertical forward present
    (selected.requested_split_points request sheet position member split.member firstPoint)
  have lastOutside := ParentBlocks.signed_outside_for_block
    ((request.entries.get sheet).meshes.entries.get position) vertical forward present
    (selected.requested_split_points request sheet position member split.member lastPoint)
  have between := Rectangle.Partition.PreparedSegmentCuts.midpoint_bounds
    (SourceBlockParameters.signedInterval forward physical)
  have firstBound : SourceBlockParameters.signedAxis vertical forward
    ((ParentBlocks.cacheParent occurrence found.index).edge.point 0) ≤
      (SourceBlockParameters.signedInterval forward physical).lower := by
    rcases firstOutside with bound | bound
    · exact bound
    · exact (not_lt_of_ge (bound.trans found.lower) between.2).elim
  have lastBound : (SourceBlockParameters.signedInterval forward
    physical).upper ≤
      SourceBlockParameters.signedAxis vertical forward
        ((ParentBlocks.cacheParent occurrence found.index).edge.point
        1) := by
    rcases lastOutside with bound | bound
    · exact (not_lt_of_ge (bound.trans between.1.le) found.upper).elim
    · exact bound
  have ordered := found.lower.trans_lt found.upper
  let parameters := RectangularAxisParameterRange.AxisParameterRange.build _ _ _ ordered ⟨firstBound,
    lastBound⟩
  have correspondence : Rectangle.SourceIntervals.AxisCorrespondence vertical
      ((ParentBlocks.cacheParent occurrence found.index).edge.point 0)
        ((ParentBlocks.cacheParent occurrence found.index).edge.point
        1)
      parameters.range physical := by
    cases forward with
    | true => exact Or.inl ⟨Arithmetic.sub_pos_direct ordered, parameters.first_eq, parameters.last_eq⟩
    | false =>
      have reverse := Arithmetic.neg_lt_neg_direct ordered
      change -(-Rectangle.SourceIntervals.axisCoordinate vertical
        ((ParentBlocks.cacheParent occurrence found.index).edge.point
        1)) <
        -(-Rectangle.SourceIntervals.axisCoordinate vertical
          ((ParentBlocks.cacheParent occurrence
          found.index).edge.point 0)) at reverse
      rw [neg_neg, neg_neg] at reverse
      have negative := Arithmetic.sub_lt_sub_right_direct reverse
        (Rectangle.SourceIntervals.axisCoordinate vertical
        ((ParentBlocks.cacheParent occurrence found.index).edge.point
        0))
      rw [sub_self] at negative
      exact Or.inr ⟨negative, ParentBlocks.unneg_affine_for_block
        parameters.first_eq, ParentBlocks.unneg_affine_for_block
        parameters.last_eq⟩
  exact ⟨found.index, split, ordered, parameters, correspondence,
    selected.locateInterval request sheet position member split.split split.member vertical physical present
      parameters.range parameters.within correspondence⟩

/-- The selected parent block retains an actual member of the original occurrence's parent cache. -/
theorem ParentBlock.member {vertical forward : Bool} {physical : Rectangle.Partition.PreparedAxisPartitions.Interval}
    (block : ParentBlock occurrence vertical forward
      physical) :
    ParentBlocks.cacheParent occurrence block.index ∈
      occurrence.compared.entered.cache.parents := List.getElem_mem block.index.isLt

end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.ParentBlocks
