module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Graph.Seam
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Sampling
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Rat.Bounds.Square
import Purelib.Data.Rat.Fraction.Order

open Purelib.Data.Rat.Geometric.QuarterRadius
/-! # Select finite depths for a requested coordinate comparison of two actual seam charts -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift.GraphSeam

open Purelib.Approximation.Rational.Geometric.Search (firstQuarterBelow firstQuarterBelow_accurate)
open Purelib.Data.Fin (divNat modNat)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Data.Rat.Fraction renaming abs → ratAbs
open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate (Sparse)
open Graph.Patch (NeighborhoodScale)
open Graph.Patch.NeighborhoodScale (CellChart)

variable {equation : Sparse Rational 3} {box : Box} {input : SectionInput box} {normal : Fin 3}
  {prepared : Prepared input equation} {firstFace lastFace : Fin prepared.flat.faceCount}
  {firstWeights lastWeights : Fin 3 → Rational} {request : NeighborhoodScale equation box}
  {first : FaceLift prepared firstFace firstWeights} {last : FaceLift prepared lastFace lastWeights}

/-- Use the original normal width to select a finite graph reading depth. -/
private def chartDepth (graphBox : Box) (normal : Fin 3) (part : Rational) : Nat :=
  firstQuarterBelow ((graphBox.axis normal).width ^ 2) 0 (part ^ 2)

/-- A graph with paid width and residual parts has allowance smaller than their allotted sum. -/
private theorem allowance_lt {graphBox : Box} (patch : Graph.Patch equation graphBox normal)
    {point : Fin 3 → Rational} (inside : graphBox.Contains point) {part residual : Rational}
    (positive : 0 < part) (small : residual < part * patch.orientation.margin) (axis : Fin 3) :
    patch.liftAtAllowance residual (chartDepth graphBox normal part) axis < part + part := by
  rw [patch.liftAtAllowance_eq]
  by_cases normalAxis : axis = normal
  · rw [ite_eq_left normalAxis]
    let tag := patch.project point
    let base := patch.project_inside inside
    let depth := chartDepth graphBox normal part
    have square := firstQuarterBelow_accurate ((graphBox.axis normal).width ^ 2)
      (Arithmetic.sq_nonneg_direct _) 0 (part ^ 2) (Arithmetic.pow_pos_direct positive 2)
    change (quarterRadius
      ((graphBox.axis normal).width ^ 2) depth) < part ^ 2 at square
    rw [← patch.selectedBracket_width_sq tag base depth] at square
    have width := Bounds.Square.lt_of_sq_lt_sq_of_nonneg positive.le square
    rw [patch.selectedBracket_width] at width
    exact Arithmetic.add_lt_add_direct width ((Field.div_lt_iff_pos patch.orientation.margin_pos).mpr small)
  · rw [ite_eq_right normalAxis]
    exact Arithmetic.add_pos_of_pos_of_nonneg_direct positive positive.le

set_option genInjectivity false in
/-- A shared original observation and two chart depths that meet a coordinate tolerance.

The retained depths identify the actual evaluated original fiber and the
exact two chart readers. The tolerance bounds each output coordinate.
-/
public structure Resolution (request : NeighborhoodScale equation box)
    (first : FaceLift prepared firstFace firstWeights) (last : FaceLift prepared lastFace lastWeights)
    (tolerance : Rational) where
  /-- The selected depth of the original shared crossing. -/
  crossingDepth : Nat
  /-- The original finite bracket sample and the two previously admitted covering charts. -/
  seam : GraphSeam request first last crossingDepth
  /-- The depth of the first chart's finite lift through the shared observation. -/
  firstDepth : Nat
  /-- The depth of the other chart's finite lift through the same shared observation. -/
  lastDepth : Nat
  /-- The two actual graph readbacks meet the same tolerance on every Cartesian coordinate. -/
  fits : ∀ axis, ratAbs (seam.readFirst firstDepth axis - seam.readLast lastDepth axis) < tolerance

/-- Select the original crossing and chart depths from a positive coordinate tolerance.

The retained charts supply the two normal widths and positive secant
margins. The original admitted crossing supplies the finite residual
search for the strictly smaller residual needed by both charts.
-/
public def resolve
    (firstChart : CellChart request (input.partition.leaves.get (divNat first.cell)) (modNat first.cell))
    (lastChart : CellChart request (input.partition.leaves.get (divNat last.cell)) (modNat last.cell))
    (paired : ∀ depth, first.sample depth = last.sample depth)
    (tolerance : Rational) (positive : 0 < tolerance) : Resolution request first last tolerance := by
  let part := tolerance / 4
  have partPositive : 0 < part := Field.div_pos_direct positive (by decide +kernel)
  let firstMargin := firstChart.val.patch.orientation.margin
  let lastMargin := lastChart.val.patch.orientation.margin
  let margin := min firstMargin lastMargin
  let budget := part * margin
  have marginPositive : 0 < margin := Basic.lt_min firstChart.val.patch.orientation.margin_pos
    lastChart.val.patch.orientation.margin_pos
  let depth := first.residualDepth budget
  let observation := first.crossingSample depth
  let seam : GraphSeam request first last depth := ⟨firstChart, lastChart, observation, paired depth⟩
  let firstDepth := chartDepth firstChart.val.box firstChart.val.normal part
  let lastDepth := chartDepth lastChart.val.box lastChart.val.normal part
  have small : seam.residual < budget := by
    rw [seam.residual_eq]
    exact observation.residual_lt (Arithmetic.mul_pos_direct partPositive marginPositive) (Nat.le_refl _)
  have firstSmall := small.trans_le
    (Arithmetic.mul_le_mul_of_nonneg_left_direct (Basic.min_le_left firstMargin lastMargin) partPositive.le)
  have lastSmall := small.trans_le
    (Arithmetic.mul_le_mul_of_nonneg_left_direct (Basic.min_le_right firstMargin lastMargin) partPositive.le)
  refine ⟨depth, seam, firstDepth, lastDepth, fun axis => ?_⟩
  have limits := Arithmetic.add_lt_add_direct
    (allowance_lt firstChart.val.patch seam.inside_first partPositive firstSmall axis)
    (allowance_lt lastChart.val.patch seam.inside_last partPositive lastSmall axis)
  have target : (part + part) + (part + part) = tolerance := by
    dsimp only [part]
    rw [quarter_add_quarter_eq_half, Fraction.half_add_half]
  exact (seam.read_gap_le firstDepth lastDepth axis).trans_lt (limits.trans_eq target)

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift.GraphSeam

namespace Purelib.Geometry.Surfaces.Implicit.SectionMesh

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate (Sparse)
open Graph.Patch (NeighborhoodScale)
open Graph.Patch.NeighborhoodScale (PartitionCover)
open SectionInput.Prepared.FaceLift (GraphSeam)

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {prepared : SectionInput.Prepared input equation} {proposal : MeshProposal prepared.flat.source}
  {request : NeighborhoodScale equation box}

/-- Compare the covering graphs along an actual original mated edge to a supplied coordinate tolerance. -/
public def graphSeamWithin (mesh : SectionMesh proposal) (covered : PartitionCover request prepared.sections)
    (edge : Fin mesh.owner.internalEdges.length) (time : Rational) (unit : 0 ≤ time ∧ time ≤ 1)
    (tolerance : Rational) (positive : 0 < tolerance) :
    let first := mesh.manifold.incidence.corner (.interior edge false)
    let last := mesh.manifold.incidence.corner (.interior edge true)
    let firstLift := prepared.liftEdge first.face first.position time unit.1 unit.2
    let lastLift := prepared.liftEdge last.face last.position (1 - time)
      (Arithmetic.sub_nonneg_direct unit.2)
      ((Arithmetic.sub_le_sub_left_direct unit.1 (1 : Rational)).trans_eq (by decide +kernel))
    GraphSeam.Resolution request firstLift lastLift tolerance :=
  let incidence := mesh.manifold.incidence
  let first := incidence.corner (.interior edge false)
  let last := incidence.corner (.interior edge true)
  let firstLift := prepared.liftEdge first.face first.position time unit.1 unit.2
  let lastLift := prepared.liftEdge last.face last.position (1 - time)
    (Arithmetic.sub_nonneg_direct unit.2)
    ((Arithmetic.sub_le_sub_left_direct unit.1 (1 : Rational)).trans_eq (by decide +kernel))
  let paired := prepared.liftMate_sample_eq mesh first last
    (incidence.mate_internal_corner edge false) time unit.1 unit.2
  GraphSeam.resolve (firstLift.chart covered) (lastLift.chart covered) paired tolerance positive

end Purelib.Geometry.Surfaces.Implicit.SectionMesh
