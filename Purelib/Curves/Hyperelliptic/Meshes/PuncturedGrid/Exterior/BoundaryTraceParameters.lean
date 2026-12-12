module
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic

import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.RegularBounds
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalExteriorCollar
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalInnerInverse
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.BoundaryAxisInterval
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.BoundaryParentLocation
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SourceBlockParameters
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SourceGeometry
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SurfaceOccurrences
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks
import Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions
import Purelib.Geometry.Rectangle.Partition.RectangularEdgeUniqueness
import Purelib.Geometry.Rectangle.SourceIntervals
import Purelib.Curves.Hyperelliptic.Integration.PreparedParentSplitting
import Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore
import Purelib.Curves.Hyperelliptic.Integration.RectangularPairedPointBanks
import Purelib.Curves.Hyperelliptic.Meshes.FramedPuncturedGrid
import Purelib.Curves.Hyperelliptic.Meshes.LiftedPuncturedGrid
import Purelib.Approximation.InverseRootPolynomial
import Purelib.Integration.InverseModel.RectangularInverseModels
import Purelib.Curves.Hyperelliptic.Paths.PreparedSegmentBoundaryGeometry
import Purelib.Geometry.Rectangle.Partition.RectangularPairedSegments
import Purelib.Curves.Hyperelliptic.Paths.RectangularTraceParameterReadings
import Purelib.Geometry.Rectangle.Partition.PreparedSegmentCuts
import Init.Prelude
import Purelib.Curves.Hyperelliptic.Branches.FramedBranchCellBank
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Vector.Basic
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Geometry.Grid.ClearGrid
import Purelib.Curves.Hyperelliptic.Integration.PreparedConstantModels
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces
import Purelib.Tactic.Ring

open Purelib.Integration.InverseModel

open Purelib.Data.Rat.Fraction.Order

public section

/-! Transport the physical trace to its selected closed-bank parent without
replacing any owner, primitive value, or cached area sample. -/
section

open Purelib
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SurfaceOccurrences.LiftedPuncturedGrid
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SurfaceOccurrences.LiftedPuncturedGrid.ExteriorProgram
open Purelib.Data.Rat
open Purelib.Geometry.Rectangle
open Purelib.Geometry.Rectangle.Partition
open Purelib.Geometry.Rectangle.Partition.RectangularEdgeUniqueness
open Purelib.Curves.Hyperelliptic.Integration
open Purelib.Curves.Hyperelliptic.Meshes.GridLiftedDualSteps
open Purelib.Curves.Hyperelliptic.Paths
open Purelib.Curves.Hyperelliptic.Paths.RectangularTraceParameterReadings

open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Approximation.InverseRootPolynomial (Coordinate Gaussian)
open Purelib.Curves.Hyperelliptic.Meshes (FramedPuncturedGrid LiftedPuncturedGrid)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks (FaceDomainBank)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SurfaceOccurrences.LiftedPuncturedGrid.ExteriorProgram
  (SurfaceOccurrence)
open Purelib.Curves.Hyperelliptic.Normalization
open Purelib.Geometry.Rectangle.SourceIntervals (axisCoordinate)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SourceBlockParameters (signedAxis)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.BoundaryAxisInterval (ParentInterval)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.BoundaryParentLocation (LocatedParent)
open Purelib.Curves.Hyperelliptic.Paths.RectangularTraceParameterReadings (ParentParameters)
open Purelib.Curves.Hyperelliptic.Integration.RectangularPairedPointBanks (Trace)
open Purelib.Data.Rat.Fraction.Compatibility
variable {genus : Nat} {curve : HyperellipticCurve genus} {branches :
  Curves.Hyperelliptic.Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {base : FramedPuncturedGrid curve branches higher}
  {lifted : LiftedPuncturedGrid base} {differential :
    Differential genus}
  {collar : Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalExteriorCollar.Data curve} {cap :
    Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalInnerInverse.Data curve collar}
  {regular : Curves.Hyperelliptic.Charts.Reciprocal.Disk.RegularBounds.Data cap} {domains :
    FaceDomainBank lifted.frames base.faces.regulars}
  {occurrences : List
    (SurfaceOccurrence
    regular domains differential)}
  {parent : PreparedSubdivisionModelCore.CenteredEdge curve differential}

namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.BoundaryTraceParameters

/-- The original parameter interval endpoint first encountered in the selected traversal direction. -/
@[expose] def firstParameter (forward : Bool) (range : PreparedAxisPartitions.Interval) : Coordinate :=
  if forward then range.lower else range.upper

/-- The original parameter interval endpoint last encountered in the selected traversal direction. -/
@[expose] def lastParameter (forward : Bool) (range : PreparedAxisPartitions.Interval) : Coordinate :=
  if forward then range.upper else range.lower

/-- The selected coordinate of the retained parent is affine in its original parameter. -/
private theorem parent_axis (vertical : Bool) (parameter : Coordinate) :
    SourceIntervals.axisCoordinate vertical (parent.edge.point parameter) = SourceIntervals.axisCoordinate vertical
      (parent.edge.point 0) +
      parameter * (SourceIntervals.axisCoordinate vertical (parent.edge.point 1) - SourceIntervals.axisCoordinate
        vertical (parent.edge.point 0)) := by
  rw [PreparedParentSplitting.prepared_point_eq]
  exact SourceIntervals.axis_affine vertical _ _ parameter

end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.BoundaryTraceParameters

namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.BoundaryAxisInterval.ParentInterval

/-- The direction-selected parent interval endpoints read the original physical interval endpoints. -/
theorem endpoint_axes {vertical forward : Bool} {physical : PreparedAxisPartitions.Interval}
    (range : ParentInterval parent vertical physical)
    (ordered : SourceBlockParameters.signedAxis vertical forward (parent.edge.point 0) <
      SourceBlockParameters.signedAxis vertical forward (parent.edge.point 1)) :
    SourceIntervals.axisCoordinate vertical (parent.edge.point
      (BoundaryTraceParameters.firstParameter forward range.val)) =
      physical.lower ∧
      SourceIntervals.axisCoordinate vertical (parent.edge.point
        (BoundaryTraceParameters.lastParameter forward range.val)) =
        physical.upper := by
  cases forward with
  | true =>
    change SourceIntervals.axisCoordinate vertical (parent.edge.point range.val.lower) = physical.lower ∧
      SourceIntervals.axisCoordinate vertical (parent.edge.point range.val.upper) = physical.upper
    rcases range.property.2 with ⟨positive, first, last⟩ | ⟨negative, _, _⟩
    · exact ⟨(BoundaryTraceParameters.parent_axis vertical _).trans
        first, (BoundaryTraceParameters.parent_axis vertical _).trans
        last⟩
    · exact (not_lt_of_ge (Arithmetic.sub_pos_direct ordered).le negative).elim
  | false =>
    change SourceIntervals.axisCoordinate vertical (parent.edge.point range.val.upper) = physical.lower ∧
      SourceIntervals.axisCoordinate vertical (parent.edge.point range.val.lower) = physical.upper
    have direction := Arithmetic.neg_lt_neg_direct ordered
    change -(-SourceIntervals.axisCoordinate vertical (parent.edge.point 1)) < -(-SourceIntervals.axisCoordinate
      vertical (parent.edge.point 0)) at direction
    rw [neg_neg, neg_neg] at direction
    rcases range.property.2 with ⟨positive, _, _⟩ | ⟨negative, first, last⟩
    · exact (not_lt_of_ge (Fraction.Order.Boundary.sub_nonpositive_iff.mpr direction.le) positive).elim
    · exact ⟨(BoundaryTraceParameters.parent_axis vertical _).trans
        last, (BoundaryTraceParameters.parent_axis vertical _).trans
        first⟩

end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.BoundaryAxisInterval.ParentInterval

namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.BoundaryTraceParameters

/-- A strictly ordered retained parent has unique parameters for equal selected-axis coordinates. -/
theorem parent_parameter_eq {vertical forward : Bool} {first last : Coordinate}
    (ordered : SourceBlockParameters.signedAxis vertical forward (parent.edge.point 0) <
      SourceBlockParameters.signedAxis vertical forward (parent.edge.point 1))
    (equal : SourceIntervals.axisCoordinate vertical (parent.edge.point first) = SourceIntervals.axisCoordinate vertical
      (parent.edge.point last)) :
    first = last := by
  have nonzero : SourceIntervals.axisCoordinate vertical (parent.edge.point 1) - SourceIntervals.axisCoordinate vertical
    (parent.edge.point 0) ≠ 0 := by
    cases forward with
    | true => exact (Arithmetic.sub_pos_direct ordered).ne'
    | false =>
      have direction := Arithmetic.neg_lt_neg_direct ordered
      change -(-SourceIntervals.axisCoordinate vertical (parent.edge.point 1)) < -(-SourceIntervals.axisCoordinate
        vertical (parent.edge.point 0)) at direction
      rw [neg_neg, neg_neg] at direction
      have negative := Arithmetic.sub_lt_sub_right_direct direction (SourceIntervals.axisCoordinate
        vertical (parent.edge.point 0))
      rw [sub_self] at negative
      exact negative.ne
  rw [BoundaryTraceParameters.parent_axis vertical first,
    BoundaryTraceParameters.parent_axis vertical last] at equal
  apply Fraction.Field.mul_right_cancel_of_ne nonzero
  have cancelled := congrArg (fun value : Coordinate => value -
    SourceIntervals.axisCoordinate vertical (parent.edge.point 0)) equal
  calc
    _ = (SourceIntervals.axisCoordinate vertical (parent.edge.point 0) + first *
        (SourceIntervals.axisCoordinate vertical (parent.edge.point 1) -
          SourceIntervals.axisCoordinate vertical (parent.edge.point 0))) -
        SourceIntervals.axisCoordinate vertical (parent.edge.point 0) := by ring1
    _ = _ := cancelled
    _ = _ := by ring1

/-- A strictly ordered retained parent has unique parameters for equal signed-axis coordinates. -/
theorem parent_signed_parameter_eq {vertical forward : Bool} {first last : Coordinate}
    (ordered : SourceBlockParameters.signedAxis vertical forward (parent.edge.point 0) <
      SourceBlockParameters.signedAxis vertical forward (parent.edge.point 1))
    (equal : SourceBlockParameters.signedAxis vertical forward (parent.edge.point first) =
      SourceBlockParameters.signedAxis vertical forward (parent.edge.point last)) :
    first = last := by
  apply BoundaryTraceParameters.parent_parameter_eq ordered
  cases forward with
  | true => exact equal
  | false =>
    have result := congrArg Neg.neg equal
    simpa only [SourceBlockParameters.signedAxis,
      ite_eq_right (show (false : Bool) ≠ true from Bool.noConfusion), ite_eq_left
      (show (true : Bool) = true from rfl), neg_neg, -eq_self, -iff_self] using result

/-- Every parameter in the unit interval lies between the original parent's signed endpoint coordinates. -/
theorem parent_signed_bounds {vertical forward : Bool} {parameter : Coordinate}
    (ordered : SourceBlockParameters.signedAxis vertical forward (parent.edge.point 0) <
      SourceBlockParameters.signedAxis vertical forward (parent.edge.point 1))
    (inside : 0 ≤ parameter ∧ parameter ≤ 1) :
    SourceBlockParameters.signedAxis vertical forward (parent.edge.point 0) ≤ SourceBlockParameters.signedAxis vertical
      forward (parent.edge.point parameter) ∧
      SourceBlockParameters.signedAxis vertical forward (parent.edge.point parameter) ≤ SourceBlockParameters.signedAxis
        vertical forward (parent.edge.point 1) := by
  have affine : SourceBlockParameters.signedAxis vertical forward (parent.edge.point parameter) =
      SourceBlockParameters.signedAxis vertical forward (parent.edge.point 0) + parameter *
        (SourceBlockParameters.signedAxis vertical forward (parent.edge.point 1) - SourceBlockParameters.signedAxis
          vertical forward (parent.edge.point 0)) := by
    cases forward with
    | true =>
      exact BoundaryTraceParameters.parent_axis vertical
        parameter
    | false =>
      change -SourceIntervals.axisCoordinate vertical (parent.edge.point parameter) = _
      rw [BoundaryTraceParameters.parent_axis vertical parameter]
      change -(_ + parameter * (_ - _)) = -_ + parameter * (-_ - -_)
      ring1
  have positive := (Arithmetic.sub_pos_direct ordered).le
  have lower := le_add_of_nonneg_right (a := SourceBlockParameters.signedAxis vertical forward (parent.edge.point 0))
    (Arithmetic.mul_nonneg_direct inside.1 positive)
  have upper := Arithmetic.add_le_add_direct (le_refl (SourceBlockParameters.signedAxis vertical forward
    (parent.edge.point 0)))
    (Arithmetic.mul_le_mul_of_nonneg_right_direct inside.2 positive)
  exact ⟨lower.trans_eq affine.symm, affine.trans_le (upper.trans_eq (by ring1))⟩

end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.BoundaryTraceParameters

namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SurfaceOccurrences.LiftedPuncturedGrid
namespace ExteriorProgram
namespace SurfaceOccurrence

/-- The original occurrence's fixed transverse coordinate read at its retained start. -/
@[expose] def sourceAcross (occurrence : SurfaceOccurrence regular domains differential) : Coordinate :=
  SourceIntervals.axisCoordinate (!occurrence.sourceVertical) occurrence.start

end SurfaceOccurrence
end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SurfaceOccurrences.LiftedPuncturedGrid.ExteriorProgram

open
  ExteriorProgram.SurfaceOccurrence
  (sourceAcross)

namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.BoundaryTraceParameters

/-- The original occurrence finish retains the same fixed transverse coordinate as its start. -/
private theorem source_across (occurrence : SurfaceOccurrence regular domains differential) :
    SourceIntervals.axisCoordinate (!occurrence.sourceVertical) occurrence.finish =
      SurfaceOccurrence.sourceAcross
      occurrence := by
  have first := congrArg Prod.fst occurrence.endpoints_eq
  have last := congrArg Prod.snd occurrence.endpoints_eq
  change occurrence.start = occurrence.sideEndpoints.1 at first
  change occurrence.finish = occurrence.sideEndpoints.2 at last
  unfold
    SurfaceOccurrence.sourceAcross
  rw [first, last]
  cases side : occurrence.sideOccurrence.side <;> cases backward : occurrence.sideOccurrence.backward <;>
    simp only [SurfaceOccurrence.sourceVertical, SurfaceOccurrence.sideEndpoints, side, backward,
      RectangleEdge.coordinates, GridSide.kind, Bool.not_false, Bool.not_true,
      SourceIntervals.axisCoordinate, ite_eq_right (show (false : Bool) ≠ true from Bool.noConfusion),
        ite_eq_left (show (true :
        Bool) = true from rfl), -eq_self, -iff_self] <;> rfl

end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.BoundaryTraceParameters

namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.BoundaryParentLocation.LocatedParent

/-- Every point of the retained located parent has its original occurrence's fixed transverse coordinate. -/
theorem across (located : LocatedParent occurrences parent) (parameter :
  Coordinate) :
    SourceIntervals.axisCoordinate (!located.occurrence.sourceVertical) (parent.edge.point parameter) =

        SurfaceOccurrence.sourceAcross
        located.occurrence := by
  have endpoints := PreparedSegmentBoundaryGeometry.segment_parent_endpoints located.occurrence.compared.entered.cache
    located.parent_mem
  have along (fraction : Coordinate) :
      SourceIntervals.axisCoordinate (!located.occurrence.sourceVertical) (located.occurrence.segment.pointAt fraction)
        =

          SurfaceOccurrence.sourceAcross
          located.occurrence := by
    change SourceIntervals.axisCoordinate (!located.occurrence.sourceVertical)
      (PreparedSegmentCuts.point located.occurrence.start located.occurrence.finish fraction) = _
    rw [SourceIntervals.axis_affine,
      BoundaryTraceParameters.source_across]
    change
      SurfaceOccurrence.sourceAcross
      located.occurrence + fraction *
      (SurfaceOccurrence.sourceAcross
      located.occurrence -
      SurfaceOccurrence.sourceAcross
      located.occurrence) = _
    ring1
  rw [BoundaryTraceParameters.parent_axis, endpoints.1, endpoints.2,
    along, along]
  ring1

end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.BoundaryParentLocation.LocatedParent

namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.BoundaryTraceParameters

end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.BoundaryTraceParameters

namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.BoundaryParentLocation.LocatedParent

/-- Full point transport uses the selected occurrence's own fixed side coordinate. The input trace and its readings are
retained unchanged. -/
@[expose] def traceParameters (located : LocatedParent occurrences parent)
    {physical : PreparedAxisPartitions.Interval}
    (range : ParentInterval parent located.occurrence.sourceVertical physical)
    (ordered : SourceBlockParameters.signedAxis located.occurrence.sourceVertical located.occurrence.sourceForward
      (parent.edge.point 0) <
      SourceBlockParameters.signedAxis located.occurrence.sourceVertical located.occurrence.sourceForward
        (parent.edge.point 1))
    {lc lr rc rr count : Nat} {lg : RectangularInverseModels.Geometry lc lr} {rg : RectangularInverseModels.Geometry rc
      rr}
    {piece : RectangularPairedSegments.PairedSegmentPiece lg rg} (trace : Trace piece count)
    (firstAlong : SourceIntervals.axisCoordinate located.occurrence.sourceVertical piece.first = physical.lower)
    (lastAlong : SourceIntervals.axisCoordinate located.occurrence.sourceVertical piece.last = physical.upper)
    (firstAcross : SourceIntervals.axisCoordinate (!located.occurrence.sourceVertical) piece.first =
      SurfaceOccurrence.sourceAcross
      located.occurrence)
    (lastAcross : SourceIntervals.axisCoordinate (!located.occurrence.sourceVertical) piece.last =
      SurfaceOccurrence.sourceAcross
      located.occurrence) :
    ParentParameters trace parent
      (BoundaryTraceParameters.firstParameter
      located.occurrence.sourceForward range.val)
      (BoundaryTraceParameters.lastParameter
        located.occurrence.sourceForward range.val) :=
  ParentParameters.build trace _ _ _
    (SourceIntervals.point_from_axes located.occurrence.sourceVertical
      (firstAlong.trans
        (ParentInterval.endpoint_axes range
        ordered).1.symm) (firstAcross.trans
        (LocatedParent.across located
        _).symm))
    (SourceIntervals.point_from_axes located.occurrence.sourceVertical
      (lastAlong.trans
        (ParentInterval.endpoint_axes range
        ordered).2.symm) (lastAcross.trans
        (LocatedParent.across located
        _).symm))

end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.BoundaryParentLocation.LocatedParent

variable {lc lr rc rr count : Nat} {lg : RectangularInverseModels.Geometry lc lr} {rg :
  RectangularInverseModels.Geometry rc rr}
  {piece : RectangularPairedSegments.PairedSegmentPiece lg rg} {trace :
    Trace piece count}
  {range : PreparedAxisPartitions.Interval} {forward : Bool}

namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.BoundaryTraceParameters

/-- Every transported trace parameter remains inside the original retained parent interval. -/
theorem trace_inside (transport : ParentParameters trace parent
  (BoundaryTraceParameters.firstParameter forward range)
  (BoundaryTraceParameters.lastParameter forward range))
    (vertex : Fin (count + 1)) : range.lower ≤ transport.parameters vertex ∧ transport.parameters vertex ≤ range.upper
      := by
  cases forward with
  | true => exact transport.inside range.ordered.le vertex
  | false => exact transport.inside_reverse range.ordered.le vertex

/-- The original trace parameter order transports to increasing or decreasing parent order according to the retained
direction. -/
theorem trace_ordered (transport : ParentParameters trace parent
  (BoundaryTraceParameters.firstParameter forward range)
  (BoundaryTraceParameters.lastParameter forward range))
    (increasing : ∀ edge : Fin count, trace.parameters edge.castSucc ≤ trace.parameters edge.succ)
    (edge : Fin count) : if forward then transport.parameters edge.castSucc ≤ transport.parameters edge.succ
      else transport.parameters edge.succ ≤ transport.parameters edge.castSucc := by
  cases forward with
  | true => exact transport.ordered range.ordered.le increasing edge
  | false => exact transport.ordered_reverse range.ordered.le increasing edge

/-- The oriented transported trace length is nonnegative and at most one when its original parent interval lies within
the unit interval. -/
theorem trace_length_bound (transport : ParentParameters trace parent
  (BoundaryTraceParameters.firstParameter forward range)
  (BoundaryTraceParameters.lastParameter forward range))
    (within : 0 ≤ range.lower ∧ range.upper ≤ 1) :
    let first := transport.parameters 0
    let last := transport.parameters (Fin.last count)
    0 ≤ (if forward then last - first else first - last) ∧
      (if forward then last - first else first - last) ≤ 1 := by
  have inside := BoundaryTraceParameters.trace_inside transport 0
  rw [transport.last_parameter]
  cases forward with
  | true =>
    change 0 ≤ range.upper - transport.parameters 0 ∧ range.upper - transport.parameters 0 ≤ 1
    exact ⟨Arithmetic.sub_nonneg_direct inside.2,
      (Arithmetic.sub_le_sub_direct within.2 (within.1.trans inside.1)).trans_eq (by ring1)⟩
  | false =>
    change 0 ≤ transport.parameters 0 - range.lower ∧ transport.parameters 0 - range.lower ≤ 1
    exact ⟨Arithmetic.sub_nonneg_direct inside.1,
      (Arithmetic.sub_le_sub_direct (inside.2.trans within.2) within.1).trans_eq (by ring1)⟩

end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.BoundaryTraceParameters

end
