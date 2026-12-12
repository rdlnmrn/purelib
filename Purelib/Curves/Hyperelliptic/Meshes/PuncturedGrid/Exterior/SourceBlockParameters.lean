module
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Rational.Box.Basic

import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.Primitives
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.RegularBounds
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalExteriorCollar
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalInnerInverse
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.PairedSourceReferences
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SourceCuts
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SurfaceOccurrences
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.RegularDomainMeshes
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.TwoSheetBilinearRequest
import Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions
import Purelib.Geometry.Rectangle.Partition.PreparedSegmentCuts
import Purelib.Geometry.Rectangle.SourceIntervals
import Purelib.Curves.Hyperelliptic.Meshes.FramedPuncturedGrid
import Purelib.Curves.Hyperelliptic.Meshes.LiftedPuncturedGrid
import Purelib.Geometry.Rectangle.Partition.RectangularObservationMesh
import Purelib.Approximation.InverseRootPolynomial
import Purelib.Integration.InverseModel.RectangularInverseModels
import Purelib.Geometry.Rectangle.Partition.RectangularSegmentRefinement
import Purelib.Integration.Rectangular.RectangularSegmentSplitting
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.IndexedSourceSplits
public import Purelib.Integration.Rectangular.RectangularAxisParameterRange
import Mathlib.Algebra.Ring.Defs
import Mathlib.Order.Defs.PartialOrder
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Curves.Hyperelliptic.Branches.FramedBranchCellBank
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.PairedParentRequest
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
import Purelib.Curves.Hyperelliptic.Integration.PreparedParentSplitSelection
import Purelib.Curves.Hyperelliptic.Integration.PreparedParentSplitting
import Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces
import Purelib.Curves.Hyperelliptic.Paths.PreparedPathDecomposition
import Purelib.Curves.Hyperelliptic.Paths.PreparedPathParentCaches

open Purelib.Integration.InverseModel

open Purelib.Integration.Rectangular

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian

open Purelib.Data.Rat.Fraction.Order

open Purelib.Geometry.Rectangle.Partition

public section

/-! Midpoint search selects a source occurrence; the actual mesh cuts then
certify the whole side block and its executable parent-parameter interval. -/
section

open Purelib.Curves
open Purelib.Geometry
open Purelib.Curves.Hyperelliptic

open Purelib.Approximation.InverseRootPolynomial (Coordinate Gaussian)

open Purelib.Curves.Hyperelliptic.Normalization

open Purelib.Data.Rat.Fraction.Compatibility
variable {genus : Nat} {curve : Hyperelliptic.Basic.HyperellipticCurve genus} {branches :
  Hyperelliptic.Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {base : Meshes.FramedPuncturedGrid curve branches higher}
  {lifted : Meshes.LiftedPuncturedGrid base} {differential other : Hyperelliptic.Differentials.Basic.Differential genus}
  {collar : Hyperelliptic.Charts.Reciprocal.ReciprocalExteriorCollar.Data curve} {cap :
    Hyperelliptic.Charts.Reciprocal.ReciprocalInnerInverse.Data curve collar}
  {regular : Hyperelliptic.Charts.Reciprocal.Disk.RegularBounds.Data cap} {domains :
    Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks.FaceDomainBank lifted.frames base.faces.regulars}
  {occurrence :
    Hyperelliptic.Meshes.PuncturedGrid.Exterior.SurfaceOccurrences.LiftedPuncturedGrid.ExteriorProgram.SurfaceOccurrence
    regular domains differential} {target : Coordinate} {minimum stage fine : Nat}
  {box otherBox : Rational.Box}
  {sample : Hyperelliptic.Charts.Reciprocal.Cap.Primitives.Sample cap differential stage box}
  {otherSample : Hyperelliptic.Charts.Reciprocal.Cap.Primitives.Sample cap other stage otherBox}
  {plan : Hyperelliptic.Meshes.PuncturedGrid.Exterior.PairedSourceReferences.PairedSourcePlan occurrence other target
    minimum}

namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior

namespace SourceBlockParameters

/-- Read the selected coordinate with the sign of the chosen traversal orientation. -/
@[expose] def signedAxis (vertical forward : Bool) (point : InverseRootPolynomial.Gaussian) : Coordinate
  :=
  if forward then Rectangle.SourceIntervals.axisCoordinate vertical point else -Rectangle.SourceIntervals.axisCoordinate
    vertical point

/-- Orient a physical interval by preserving it forward or negating and exchanging its endpoints in reverse. -/
@[expose] def signedInterval (forward : Bool) (physical : PreparedAxisPartitions.Interval) :
  PreparedAxisPartitions.Interval :=

  open Purelib.Data.Rat in if forward then physical else ⟨-physical.upper, -physical.lower,
    Fraction.Order.Arithmetic.neg_lt_neg_direct physical.ordered⟩

end SourceBlockParameters

namespace SourceBlockParameters

/-- The midpoint of the physical block in the selected signed orientation. -/
@[expose] def blockMidpoint (forward : Bool) (physical : PreparedAxisPartitions.Interval) :
  Coordinate :=
  ((SourceBlockParameters.signedInterval forward physical).lower +
    (SourceBlockParameters.signedInterval forward physical).upper) / 2

/-- Every retained mesh cut lies outside the interior of an original physical block in either orientation. -/
theorem signed_outside {columns rows : Nat} {geometry : RectangularInverseModels.Geometry columns rows}
    {cuts : RectangularSegmentSplitting.GridCuts geometry} {meshBox : Rational.Box}
    (mesh : RectangularObservationMesh.ObservationMesh cuts meshBox) (vertical forward : Bool)
    {physical : PreparedAxisPartitions.Interval} (member : physical ∈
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

/-- Read the signed initial coordinate of the parent at the original paired source index. -/
@[expose] def sourceAxisFirst (evaluated :
  PairedSourceReferences.PairedSourcePlan.ParentEvaluation plan sample
  otherSample fine) (index : Fin evaluated.retained.length)
    (vertical forward : Bool) : Coordinate :=
      SourceBlockParameters.signedAxis vertical forward
      ((IndexedSourceSplits.indexedEntry evaluated
      index).plan.parent.edge.point 0)

/-- Read the signed final coordinate of that same retained source parent. -/
@[expose] def sourceAxisLast (evaluated :
  PairedSourceReferences.PairedSourcePlan.ParentEvaluation plan sample
  otherSample fine) (index : Fin evaluated.retained.length)
    (vertical forward : Bool) : Coordinate :=
      SourceBlockParameters.signedAxis vertical forward
      ((IndexedSourceSplits.indexedEntry evaluated
      index).plan.parent.edge.point 1)

end SourceBlockParameters

/-- The original paired source occurrence and executable parameter range covering one physical side block.

The retained finite index, strict signed endpoint order and parameter correspondence preserve the selected parent. -/
structure SourceBlockParameters (evaluated :
  PairedSourceReferences.PairedSourcePlan.ParentEvaluation plan sample
  otherSample fine)
    (vertical forward : Bool) (physical : PreparedAxisPartitions.Interval) where
  /-- The original paired source occurrence index selected for the physical block. -/ index : Fin
    evaluated.retained.length
  /-- The selected parent's signed endpoints are strictly increasing. -/ ordered :
    SourceBlockParameters.sourceAxisFirst evaluated index vertical forward <
    SourceBlockParameters.sourceAxisLast evaluated index vertical forward
  /-- The executable parent parameter range corresponding to the signed physical interval. -/ parameters :
    RectangularAxisParameterRange.AxisParameterRange
    (SourceBlockParameters.sourceAxisFirst evaluated index vertical forward)
    (SourceBlockParameters.sourceAxisLast evaluated index vertical forward)
      (SourceBlockParameters.signedInterval forward physical)

constructive_injectivity SourceBlockParameters

namespace SourceBlockParameters

/-- Find the original source parent crossing the physical block midpoint and construct its complete parameter range.

Retained mesh cuts certify that both physical endpoints lie in the selected parent interval. -/
@[expose] def sourceBlockParameters
    {prepared :
      SurfaceOccurrences.LiftedPuncturedGrid.ExteriorProgram.AllSurfacePreparation
      regular domains differential} {previous :
      RegularDomainMeshes.RegularMeshes.CommonCuts domains}
    (selected : SourceCuts prepared previous) (member :
      occurrence ∈ prepared.occurrences)
    {coarseDepth : Nat} {fixed : (sheet : Fin 2) →
      RegularDomainMeshes.RegularMeshes.Preflights domains sheet} {meshTarget :
      Coordinate}
    (request : TwoSheetBilinearRequest.TwoSheetRequest (fun sheet =>
      RegularDomainMeshes.RegularMeshes.build domains selected.cuts sheet
      coarseDepth) fixed meshTarget)
    (sheet : Fin 2) (position : Fin base.faces.regulars.length)
    (evaluated : PairedSourceReferences.PairedSourcePlan.ParentEvaluation
      plan sample otherSample fine) (vertical forward : Bool) (physical :
      PreparedAxisPartitions.Interval)
    (present : physical ∈ Rectangle.SourceIntervals.axisIntervals ((request.entries.get sheet).meshes.entries.get
      position) vertical)
    (lower : SourceBlockParameters.signedAxis vertical forward
      occurrence.start ≤ SourceBlockParameters.blockMidpoint forward
      physical)
    (upper : SourceBlockParameters.blockMidpoint forward physical <
      SourceBlockParameters.signedAxis vertical forward occurrence.finish) :
    SourceBlockParameters evaluated vertical forward
      physical := by
  let found := IndexedSourceSplits.locateSourceAxis evaluated
    (SourceBlockParameters.signedAxis vertical forward)
    (SourceBlockParameters.blockMidpoint forward physical) lower upper
  let split := IndexedSourceSplits.sourceSplit evaluated found.index
  have firstPoint := RectangularSegmentRefinement.coordinate_point_mem
    split.split split.split.partition.lower_mem
  have lastPoint := RectangularSegmentRefinement.coordinate_point_mem
    split.split split.split.partition.upper_mem
  rw [PreparedSegmentCuts.point_zero] at firstPoint
  rw [PreparedSegmentCuts.point_one] at lastPoint
  have firstOutside := SourceBlockParameters.signed_outside
    ((request.entries.get sheet).meshes.entries.get position) vertical forward present
    (selected.requested_split_points request sheet position member split.member firstPoint)
  have lastOutside := SourceBlockParameters.signed_outside
    ((request.entries.get sheet).meshes.entries.get position) vertical forward present
    (selected.requested_split_points request sheet position member split.member lastPoint)
  have between := PreparedSegmentCuts.midpoint_bounds
    (SourceBlockParameters.signedInterval forward physical)
  have firstBound : SourceBlockParameters.sourceAxisFirst evaluated
    found.index vertical forward ≤ (SourceBlockParameters.signedInterval
    forward physical).lower := by
    rcases firstOutside with bound | bound
    · exact bound
    · exact (not_lt_of_ge (bound.trans found.lower) between.2).elim
  have lastBound : (SourceBlockParameters.signedInterval forward
    physical).upper ≤ SourceBlockParameters.sourceAxisLast evaluated
    found.index vertical forward := by
    rcases lastOutside with bound | bound
    · exact (not_lt_of_ge (bound.trans between.1.le) found.upper).elim
    · exact bound
  have ordered := found.lower.trans_lt found.upper
  exact ⟨found.index, ordered, RectangularAxisParameterRange.AxisParameterRange.build _ _ _ ordered
    ⟨firstBound, lastBound⟩⟩

end SourceBlockParameters

end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior

namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SourceBlockParameters

/-- The retained signed parameter range gives the actual forward or reverse physical-axis correspondence. -/
theorem correspondence {evaluated :
  PairedSourceReferences.PairedSourcePlan.ParentEvaluation plan sample
  otherSample fine}
    {vertical forward : Bool} {physical : PreparedAxisPartitions.Interval}
    (block : SourceBlockParameters evaluated vertical
      forward physical) :
    Rectangle.SourceIntervals.AxisCorrespondence vertical
      ((IndexedSourceSplits.indexedEntry evaluated
        block.index).plan.parent.edge.point 0)
      ((IndexedSourceSplits.indexedEntry evaluated
        block.index).plan.parent.edge.point 1) block.parameters.range physical := open Data.Rat in by
  cases forward with
  | true =>
    exact Or.inl ⟨Arithmetic.sub_pos_direct block.ordered, block.parameters.first_eq,
      block.parameters.last_eq⟩
  | false =>
    have ordered := Arithmetic.neg_lt_neg_direct block.ordered
    change -(-Rectangle.SourceIntervals.axisCoordinate vertical
      ((IndexedSourceSplits.indexedEntry evaluated
      block.index).plan.parent.edge.point 1)) <
      -(-Rectangle.SourceIntervals.axisCoordinate vertical
        ((IndexedSourceSplits.indexedEntry evaluated
        block.index).plan.parent.edge.point 0)) at ordered
    rw [neg_neg, neg_neg] at ordered
    have negative := Arithmetic.sub_lt_sub_right_direct ordered (Rectangle.SourceIntervals.axisCoordinate
      vertical ((IndexedSourceSplits.indexedEntry evaluated
      block.index).plan.parent.edge.point 0))
    rw [sub_self] at negative
    exact Or.inr ⟨negative, Fraction.Field.unneg_affine block.parameters.first_eq, Fraction.Field.unneg_affine
      block.parameters.last_eq⟩

/-- Locate the retained parameter range in its original source split on the requested shared mesh. -/
@[expose] def locate {evaluated :
  PairedSourceReferences.PairedSourcePlan.ParentEvaluation plan sample
  otherSample fine}
    {vertical forward : Bool} {physical : PreparedAxisPartitions.Interval}
    (block : SourceBlockParameters evaluated vertical
      forward physical)
    {prepared :
      SurfaceOccurrences.LiftedPuncturedGrid.ExteriorProgram.AllSurfacePreparation
      regular domains differential} {previous :
      RegularDomainMeshes.RegularMeshes.CommonCuts domains}
    (selected : SourceCuts prepared previous) (member :
      occurrence ∈ prepared.occurrences)
    {coarseDepth : Nat} {fixed : (sheet : Fin 2) →
      RegularDomainMeshes.RegularMeshes.Preflights domains sheet} {meshTarget :
      Coordinate}
    (request : TwoSheetBilinearRequest.TwoSheetRequest (fun sheet =>
      RegularDomainMeshes.RegularMeshes.build domains selected.cuts sheet
      coarseDepth) fixed meshTarget)
    (sheet : Fin 2) (position : Fin base.faces.regulars.length)
    (present : physical ∈ Rectangle.SourceIntervals.axisIntervals ((request.entries.get sheet).meshes.entries.get
      position) vertical) :
    RectangularSegmentRefinement.Subinterval
      (IndexedSourceSplits.sourceSplit evaluated block.index).split
      block.parameters.range :=
  IndexedSourceSplits.locateIndexedSourceInterval selected member request
    sheet position evaluated block.index vertical physical present
    block.parameters.range block.parameters.within block.correspondence

end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SourceBlockParameters

end
