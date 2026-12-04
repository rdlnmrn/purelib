module

public import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Topology.Truncation
public import Purelib.Data.Rat.Interval.Bisection.Bracket.Approximation
public import Purelib.Topology.Polygon.Stokes
-- The productive meet uses the exact initial owner of the original root bracket.
import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Plane.Point.Affine
import Purelib.Topology.Mesh.IndexedQuadrilaterals
import Purelib.Tactic.Ring

/-! # Directed transport of the original height-trim boundaries and the collapsing cap -/

namespace Purelib.Examples.Geometry.PolynomialGraph.HeightTrim

open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.Data.Gaussian.RationalEmbedding (realPoint)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point.Affine (affineCombination)
open Purelib.Geometry.Surfaces.Atlas (GraphStrip)
open Purelib.Integration.Partition renaming Interval → Clock
open Purelib.Topology.Polygon
open Purelib.Topology.Mesh.IndexedQuadrilaterals (IndexedQuadrilateral)

/-- The bottom level vertex is a constructive sample name from the original horizontal sign brackets.

Every sample is rational. The name yields the original nonrational meet
as a finite-request point, without evaluating or selecting a square root.
-/
public def bottomMeet : GeometricApproximation :=
  (initial 0 ⟨by decide +kernel, by decide +kernel⟩).clockApproximation

/-- The productive bottom vertex has the original vanishing level residual with exact geometric payment. -/
public theorem bottomMeet_residualSq (depth : Nat) :
    ((1 / 2 : Rational) - fiber 0 (bottomMeet.sample depth).re) ^ 2 ≤ 4 * quarterRadius (1 / 4) depth := by
  let seed := initial 0 ⟨by decide +kernel, by decide +kernel⟩
  have modulus (first last : Rational) (a : seed.interval.Contains first) (b : seed.interval.Contains last) :
      (fiber 0 last - fiber 0 first) ^ 2 ≤ 4 * (last - first) ^ 2 := by
    have firstLow : 0 ≤ first := (show (0 : Rational) ≤ 1 / 2 by decide +kernel).trans a.1
    have lastLow : 0 ≤ last := (show (0 : Rational) ≤ 1 / 2 by decide +kernel).trans b.1
    have sumLow : 0 ≤ last + first :=
      (show (0 : Rational) = 0 + 0 by decide +kernel).trans_le
        (Arithmetic.add_le_add_direct lastLow firstLow)
    have sumHigh : last + first ≤ 2 :=
      (Arithmetic.add_le_add_direct b.2 a.2).trans_eq (by decide +kernel)
    have squared : (last + first) ^ 2 ≤ 4 :=
      (Arithmetic.pow_le_pow_direct sumLow sumHigh 2).trans_eq (by decide +kernel)
    calc
      _ = (last + first) ^ 2 * (last - first) ^ 2 := by unfold fiber; ring1
      _ ≤ _ := Arithmetic.mul_le_mul_of_nonneg_right_direct squared (Arithmetic.sq_nonneg_direct _)
  have paid := seed.clock_residual_sq 4 modulus depth
  have seedWidth : seed.interval.width ^ 2 = (1 / 4 : Rational) := by decide +kernel
  rw [seedWidth] at paid
  unfold bottomMeet
  rw [Interval.Bisection.Bracket.clockApproximation_sample]
  exact paid

namespace Slab

variable {depth : Nat} (saved : Slab unit depth)

/-- The original bottom vertex at each truncated stage is the same sample of the named level vertex. -/
public theorem bottomMeet_sample :
    bottomMeet.sample depth = realPoint saved.lower.interval.lower := by
  unfold bottomMeet
  rw [Interval.Bisection.Bracket.clockApproximation_sample, saved.lower_eq]
  rfl

/-- A directed edge in the original finite truncation's vertex bank. -/
public abbrev TruncationEdge :=
  Stokes.OrientedEdge ((saved.truncationSlabs.intervals.length + 1) + (saved.truncationSlabs.intervals.length + 1))

/-- An original directed edge keeps its indexed endpoints and its entire normalized clock. -/
public def truncationEdge
    (edge : saved.TruncationEdge)
    (time : Rational) : Point Rational :=
  truncationLift (affineCombination (1 - time) (saved.truncationSlabs.vertex edge.start)
    time (saved.truncationSlabs.vertex edge.finish))

/-- The clock starts at the transported original indexed start vertex. -/
public theorem truncationEdge_start
    (edge : saved.TruncationEdge) :
    saved.truncationEdge edge 0 = truncationLift (saved.truncationSlabs.vertex edge.start) := by
  unfold truncationEdge
  apply congrArg truncationLift
  apply Point.ext <;> dsimp only [affineCombination] <;> ring1

/-- The clock ends at the transported original indexed finish vertex. -/
public theorem truncationEdge_finish
    (edge : saved.TruncationEdge) :
    saved.truncationEdge edge 1 = truncationLift (saved.truncationSlabs.vertex edge.finish) := by
  unfold truncationEdge
  apply congrArg truncationLift
  apply Point.ext <;> dsimp only [affineCombination] <;> ring1

/-- Opposite original seam occurrences remain opposite throughout the entire original directed clock. -/
public theorem truncationEdge_reverse
    (edge : saved.TruncationEdge)
    (time : Rational) :
    saved.truncationEdge edge.reverse time = saved.truncationEdge edge (1 - time) := by
  unfold truncationEdge
  rw [Stokes.OrientedEdge.reverse_start, Stokes.OrientedEdge.reverse_finish]
  apply congrArg truncationLift
  apply Point.ext <;> dsimp only [affineCombination] <;> ring1

/-- Read the complete original transported exterior clocks in the original checked boundary order. -/
public def truncationBoundary (slot : Fin saved.truncationSlabs.triangulation.boundary.length)
    (time : Rational) : Point Rational :=
  saved.truncationEdge (saved.truncationSlabs.triangulation.boundary[slot.val]'slot.isLt) time

/-- The original oriented exterior successor joins the same physical endpoint at each slot. -/
public theorem truncationBoundary_join (slot : Fin saved.truncationSlabs.triangulation.boundary.length) :
    saved.truncationBoundary slot 1 =
      saved.truncationBoundary (saved.truncationSlabs.topology.nextBoundary slot) 0 := by
  unfold truncationBoundary
  rw [truncationEdge_finish, truncationEdge_start, saved.truncationSlabs.topology.nextBoundary_endpoints]

/-- The original cap from the retained bottom endpoint to the original trim arc is a vertical directed side. -/
@[expose] public def truncationCap (time : Rational) : Point Rational :=
  truncationLift ⟨saved.lower.interval.lower, time⟩

/-- The final horizontal cell of the actual original finite disk truncation. -/
private def truncationLastCell : saved.truncationSlabs.Cell :=
  let slabs := saved.truncationSlabs
  have positive := slabs.chain.nonempty ((show (0 : Rational) < 1 / 2 by decide +kernel).trans_le
    saved.refines.1.1).ne
  ⟨slabs.intervals.length - 1, Nat.sub_lt positive (by decide +kernel)⟩

/-- The final cell's right endpoint is the actual last endpoint of the truncation. -/
private theorem truncationLastCell_finish :
    saved.truncationLastCell.val + 1 = saved.truncationSlabs.intervals.length := by
  let slabs := saved.truncationSlabs
  have positive := slabs.chain.nonempty ((show (0 : Rational) < 1 / 2 by decide +kernel).trans_le
    saved.refines.1.1).ne
  exact Nat.sub_add_cancel (Nat.succ_le_of_lt positive)

/-- The temporary cap is exactly one actual original exterior slot of the finite disk. -/
public def truncationCapSlot : Fin saved.truncationSlabs.triangulation.boundary.length :=
  (saved.truncationSlabs.exteriorSlot (.right saved.truncationLastCell saved.truncationLastCell_finish)).val

/-- The cap is read with the original counterclockwise up-going orientation at the actual boundary slot. -/
public theorem truncationCap_slot (time : Rational) :
    saved.truncationBoundary saved.truncationCapSlot time = saved.truncationCap time := by
  let slabs := saved.truncationSlabs
  let final := saved.truncationLastCell
  let side : slabs.ExteriorSide final 1 := .right final saved.truncationLastCell_finish
  let selected := slabs.exteriorSlot side
  have edge := slabs.incidence.property.slot_edge (slabs.sideCorner final 1)
  rw [selected.property] at edge
  have value : (slabs.triangulation.boundary[selected.val.val]'selected.val.isLt) =
      (slabs.quadrilateral final).boundaryEdge 1 :=
    edge.trans (slabs.sideCorner_edge final 1)
  let last := Fin.last slabs.intervals.length
  have index : final.succ = last := Fin.ext saved.truncationLastCell_finish
  have lastRead := Clock.Chain.endpoint_last slabs.intervals (GraphStrip.ofBox saved.truncationBox).horizontal.upper
  have lower : slabs.vertex (slabs.lowerVertex last) = ⟨saved.lower.interval.lower, 0⟩ := by
    rw [slabs.lowerVertex_eval, lastRead, GraphStrip.ofBox_lowerAt]
    rfl
  have upper : slabs.vertex (slabs.upperVertex last) = ⟨saved.lower.interval.lower, 1⟩ := by
    rw [slabs.upperVertex_eval, lastRead, GraphStrip.ofBox_upperAt]
    rfl
  unfold truncationBoundary
  change saved.truncationEdge (slabs.triangulation.boundary[selected.val.val]'selected.val.isLt) time = _
  rw [value]
  unfold truncationEdge
  change truncationLift (affineCombination (1 - time) (slabs.vertex (slabs.lowerVertex final.succ))
    time (slabs.vertex (slabs.upperVertex final.succ))) = _
  rw [index, lower, upper]
  apply congrArg truncationLift
  apply Point.ext <;> dsimp only [affineCombination] <;> ring1

/-- The entire extra side becomes uniformly short at the same shrinking original bottom bracket.

The cap retains the exact abscissa of the common named vertex sample.
Its ordinate is bounded by the original bracket width for every tag.
-/
public theorem truncationCap_small {time : Rational} (unitTime : 0 ≤ time ∧ time ≤ 1) :
    (saved.truncationCap time).x = (bottomMeet.sample depth).re ∧
      0 ≤ (saved.truncationCap time).y ∧
      (saved.truncationCap time).y ≤ 8 * saved.lower.interval.width := by
  refine ⟨?_, ?_, ?_⟩
  · rw [saved.bottomMeet_sample]
    rfl
  · exact Arithmetic.mul_nonneg_direct (saved.profile_positive le_rfl).le unitTime.1
  · have scale := Arithmetic.mul_le_mul_of_nonneg_left_direct unitTime.2
      (saved.profile_positive le_rfl).le
    exact scale.trans saved.truncationLift_cap_height.2

end Slab

end Purelib.Examples.Geometry.PolynomialGraph.HeightTrim
