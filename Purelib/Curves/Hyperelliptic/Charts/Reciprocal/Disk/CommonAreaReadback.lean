module
import Purelib.Data.List.Append
import Purelib.Data.List.Map
import Purelib.Data.List.Flatten
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Polynomial.Dense.Arithmetic

import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.Primitives
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.CommonCapOrigins
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.CommonRibbonFamily
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.CommonRibbonOrigins
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.CommonSignChain
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.RegularBounds
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalExteriorCollar
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalInnerInverse
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalCommonCover
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalCover
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalModels
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalPrimitives
import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions
import Purelib.Integration.Path.Dyadic.DyadicPairedPrimitivePaths
import Purelib.Geometry.Path.Gaussian.PairedIncrementArea
import Purelib.Curves.Hyperelliptic.Branches.UniformPrimitiveSheetCompatibility
import Purelib.Curves.Hyperelliptic.Integration.PreparedEdgeRecasting
import Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore
import Purelib.Approximation.InverseRootPolynomial
import Purelib.Integration.Periods.DyadicBilinearBoundaryRibbon
import Purelib.Topology.Polygon.Stokes
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.CommonAreaRequest
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.CommonBlockArea
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.CommonIncrementArea
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Field
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate
import Purelib.Curves.Hyperelliptic.Integration.PreparedConstantModels
import Purelib.Tactic.Ring

open Purelib.Integration.Periods

open Purelib.Approximation

open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian

open Purelib.Integration.Path.Dyadic

public section

/-! The requested block comparison reads back to the literal parent dyadic
paths. Shared sheet signs disappear from the full bilinear cap area. -/
namespace Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.CommonAreaReadback.Bilinear

open Purelib.Curves

open Purelib.Data

open Purelib.Geometry

open Purelib.Integration

open Purelib.Curves.Hyperelliptic

open Purelib

/-- Flattened fine increments equal the exact combined-depth parent increments.

The original coarse edge order and both endpoint parameters are retained.
The successor calculation concatenates the same two midpoint subdivisions. -/
theorem dyadicEdges_flatten_increments (values : InverseRootPolynomial.Coordinate →
  Topology.Polygon.Stokes.PrimitivePoint) (coarse fine : Nat) (first last :
  ClearSheetContinuation.Subdivision.Endpoint) :
    ((ClearSheetContinuation.Subdivision.dyadicEdges coarse first last).map (fun edge =>
      DyadicPairedPrimitivePaths.increments values fine edge.left.parameter edge.right.parameter)).flatten =
      DyadicPairedPrimitivePaths.increments values (coarse + fine) first.parameter last.parameter := open
        Purelib.Data.Rat in by
  induction coarse generalizing first last with
  | zero =>
      change DyadicPairedPrimitivePaths.increments values fine first.parameter last.parameter ++ [] =
        DyadicPairedPrimitivePaths.increments values (0 + fine) first.parameter last.parameter
      rw [Data.List.Append.append_nil, Nat.zero_add]
  | succ coarse ih =>
      rw [ClearSheetContinuation.Subdivision.dyadicEdges, Data.List.Map.map_append,
        Data.List.Flatten.flatten_append, ih, ih, Nat.succ_add, DyadicPairedPrimitivePaths.increments]
      have middle : ClearSheetContinuation.midpoint first.parameter last.parameter =
          Rectangle.Partition.PreparedBoxPartitions.midpoint first.parameter last.parameter := by
        unfold ClearSheetContinuation.midpoint Rectangle.Partition.PreparedBoxPartitions.midpoint
        apply Fraction.Field.mul_right_cancel_of_ne (c := 2) (by decide)
        calc
          _ = first.parameter + last.parameter := Fraction.Field.div_mul_cancel_of_ne _ _ (by decide)
          _ = first.parameter * 2 + ((last.parameter - first.parameter) / 2) * 2 := by
            rw [Fraction.Field.div_mul_cancel_of_ne _ _ (by decide)]; ring1
          _ = _ := by ring1
      change DyadicPairedPrimitivePaths.increments values (coarse + fine) first.parameter
        (ClearSheetContinuation.midpoint _ _) ++
        DyadicPairedPrimitivePaths.increments values (coarse + fine)
          (ClearSheetContinuation.midpoint _ _) last.parameter = _
      rw [middle]

end Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.CommonAreaReadback.Bilinear

namespace Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.CommonRibbonFamily.CommonRibbonRequest

open Purelib.Curves

open Purelib.Data

open Purelib.Geometry

open Purelib.Integration

open Purelib.Curves.Hyperelliptic

open Purelib

variable {genus count otherCount : Nat} {curve : Basic.HyperellipticCurve genus} {differential other :
  Differentials.Basic.Differential genus}
  {collar : ReciprocalExteriorCollar.Data curve} {cap :
    ReciprocalInnerInverse.Data curve collar}
  {parent : Integration.PreparedSubdivisionModelCore.CenteredEdge curve differential} {patch :
    Branches.UniformPrimitiveSheetCompatibility.PreparedPatch parent}
  {otherPatch : Branches.UniformPrimitiveSheetCompatibility.PreparedPatch
    (Integration.PreparedEdgeRecasting.recastCenteredEdge other parent)}
  {data : UniformReciprocalModels.Data patch count} {otherData :
    UniformReciprocalModels.Data otherPatch otherCount}
  {firstCover : UniformReciprocalCover.Cover data} {secondCover :
    UniformReciprocalCover.Cover otherData}
  {regular : RegularBounds.Data cap} {common :
    UniformReciprocalCommonCover.CommonCover firstCover secondCover}
  {target : InverseRootPolynomial.Coordinate} {minimum stage depth : Nat} {box otherBox :
    Rational.Box}
  {sample : Cap.Primitives.Sample cap differential stage box}
  {otherSample : Cap.Primitives.Sample cap other stage otherBox}
  {source : UniformReciprocalPrimitives.SourcePrimitive data stage} {otherSource :
    UniformReciprocalPrimitives.SourcePrimitive otherData stage}
  {request : CommonRibbonRequest regular common target minimum}
  {evaluated : Evaluation request sample
    otherSample source otherSource depth}

/-- Flattening interval paths gives the complete original parent increment path.

The retained plan and interval equalities identify their original edge list.
Mapping and flattening preserve its order at the combined dyadic depth. -/
theorem Evaluation.flatten_paths (evaluated :
  Evaluation request sample otherSample
  source otherSource depth)
    (values : InverseRootPolynomial.Coordinate → Topology.Polygon.Stokes.PrimitivePoint) (fine : Nat) :
    (evaluated.entries.map (fun entry => DyadicPairedPrimitivePaths.increments values fine
      entry.plan.interval.edge.left.parameter
      entry.plan.interval.edge.right.parameter)).flatten = DyadicPairedPrimitivePaths.increments values
        (common.depth + fine) 0 1 := by
  have plans := congrArg (List.map (fun plan => plan.interval.edge)) evaluated.plans_eq
  have intervals := congrArg (List.map UniformReciprocalCommonCover.CommonInterval.edge)
    request.intervals_eq
  rw [Data.List.Map.map_map] at plans intervals
  have edges := (plans.trans intervals).trans common.edges_eq
  have paths := congrArg (fun edges => (edges.map (fun edge => DyadicPairedPrimitivePaths.increments values
    fine edge.left.parameter edge.right.parameter)).flatten) edges
  rw [Data.List.Map.map_map] at paths
  exact paths.trans (CommonAreaReadback.Bilinear.dyadicEdges_flatten_increments
    values common.depth fine _ _)

/-- A common sign on both cap readings preserves their full bilinear area.

The two literal Boolean branches retain the original polynomial readings.
Simultaneous negation preserves both the dyadic area and endpoint correction. -/
theorem Evaluation.SharedPair.area_unsigned (shared :
  Evaluation.SharedPair evaluated) (fine :
  Nat) :
    Path.PairedIncrementArea.area (DyadicPairedPrimitivePaths.increments shared.values fine 0 1) =
      Path.PairedIncrementArea.area (DyadicPairedPrimitivePaths.increments
      (capValues (parent := parent) sample
      otherSample) fine 0 1) := open Purelib.Polynomial in by
  rw [DyadicPairedPrimitivePaths.increments_area, DyadicPairedPrimitivePaths.increments_area]
  cases bit : shared.flip with
  | false =>
      have points (parameter : InverseRootPolynomial.Coordinate) : shared.values parameter =
        capValues (parent := parent) sample
        otherSample parameter := by
        apply congrArg₂ Topology.Polygon.Stokes.PrimitivePoint.mk
        · rw [shared.first_eq, bit, ite_eq_right (by intro impossible; cases impossible)]
        · rw [shared.second_eq, bit, ite_eq_right (by intro impossible; cases impossible)]
      rw [DyadicBilinearBoundaryRibbon.dyadicArea_congr points, points 0, points 1]
  | true =>
      have points (parameter : InverseRootPolynomial.Coordinate) : shared.values parameter =
          ⟨-(capValues (parent := parent)
            sample otherSample parameter).left,
            -(capValues (parent := parent)
              sample otherSample parameter).right⟩ := by
        apply congrArg₂ Topology.Polygon.Stokes.PrimitivePoint.mk
        · rw [shared.first_eq, bit, ite_eq_left rfl]
          exact Dense.Basic.DensePolynomial.eval_neg _ _
        · rw [shared.second_eq, bit, ite_eq_left rfl]
          exact Dense.Basic.DensePolynomial.eval_neg _ _
      rw [DyadicBilinearBoundaryRibbon.dyadicArea_congr points,
        dyadicArea_joint_neg, points 0,
        points 1]
      simp only [Topology.Polygon.Stokes.edgeArea]
      ring1

namespace AreaRequest.Certified
variable {prepared : CommonAreaRequest.AreaRequest request} {fine : Nat}

/-- The source path is the complete original source-value increment path.

Its retained pair and ribbon equations identify the same ordered increments
at the combined depth, without replacing either original source owner. -/
theorem source_path (certified : CommonAreaRequest.AreaRequest.Certified prepared
  sample otherSample fine) :
    certified.compared.firstPath = DyadicPairedPrimitivePaths.increments
      (sourceValues certified.source
      certified.otherSource) (common.depth + fine) 0 1 := by
  rw [certified.compared.firstPath_eq, certified.compared.pairs_eq, Data.List.Map.map_map]
  exact certified.ribbons.flatten_paths _ fine

/-- The cap path is the complete shared cap-value increment path.

The retained pair equations and ribbon paths read the original shared values
on the same ordered combined-depth parent subdivision. -/
theorem cap_path (certified : CommonAreaRequest.AreaRequest.Certified prepared
  sample otherSample fine) :
    certified.compared.secondPath = DyadicPairedPrimitivePaths.increments certified.shared.values
      (common.depth + fine) 0 1 := by
  rw [certified.compared.secondPath_eq, certified.compared.pairs_eq, Data.List.Map.map_map]
  exact certified.ribbons.flatten_paths _ fine

/-- The retained cap area equals the unsigned full cap-polynomial path area. -/
theorem cap_area (certified : CommonAreaRequest.AreaRequest.Certified prepared
  sample otherSample fine) :
    certified.compared.secondSummary.areaValue = Path.PairedIncrementArea.area
      (DyadicPairedPrimitivePaths.increments
      (capValues (parent := parent) sample
      otherSample) (common.depth + fine) 0 1) := by
  rw [certified.compared.secondSummary.area_eq,
    cap_path
    certified, certified.shared.area_unsigned]

/-- The complete original source area and unsigned cap area differ by less than the retained target. -/
@[expose] def UnsignedAreaError (certified :
  CommonAreaRequest.AreaRequest.Certified prepared sample otherSample fine) : Prop
  :=
  Gaussian.Norm.Basic.normSq (Path.PairedIncrementArea.area (DyadicPairedPrimitivePaths.increments
    (sourceValues certified.source
    certified.otherSource) (common.depth + fine) 0 1) -
    Path.PairedIncrementArea.area (DyadicPairedPrimitivePaths.increments
      (capValues (parent := parent) sample
      otherSample) (common.depth + fine) 0 1)) < target

/-- Actual whole-parent paths, unsigned cap polynomial, strict requested
error, and no residual correction or endpoint-chord substitution. -/
theorem unsigned_area_error (certified : CommonAreaRequest.AreaRequest.Certified
  prepared sample otherSample fine) :
  UnsignedAreaError
  certified := by
  have bound := certified.accurate
  rw [cap_area
    certified, certified.compared.firstSummary.area_eq,
    source_path
    certified] at bound
  exact bound

end AreaRequest.Certified
end Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.CommonRibbonFamily.CommonRibbonRequest
