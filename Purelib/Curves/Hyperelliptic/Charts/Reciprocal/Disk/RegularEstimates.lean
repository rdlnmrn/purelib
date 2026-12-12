module
import Purelib.Data.List.Membership
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Approximation.Rational.Geometric.DyadicCount
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Data.Gaussian.Norm.Sum.Basic
import Purelib.Data.Gaussian.Norm.Sum.Bounds
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Rational.Box.Basic

import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.Primitives
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ParentBank
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ParentPaths
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.RegularBounds
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalExteriorCollar
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalInnerInverse
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalCover
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalModels
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalPrimitives
import Purelib.Geometry.Path.Gaussian.IncrementArea
import Purelib.Integration.Path.IncrementAreaComparison
import Purelib.Curves.Hyperelliptic.Branches.UniformPrimitiveSheetCompatibility
import Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore
import Purelib.Roots.SquareRoot.UniformPrimitiveMesh
import Purelib.Approximation.InverseRootPolynomial
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.RegularCells
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Tactic.Ring
import Purelib.Polynomial.ClearSheetContinuation.Subdivision.Dyadic

open Purelib.Polynomial.ClearSheetContinuation.Subdivision (dyadicEdges_width)

open Purelib.Roots.SquareRoot

open Purelib.Data.Rat.Fraction.Order

open Purelib.Data.Gaussian.Norm

public section

open Purelib
open Purelib.Approximation.Rational
open Purelib.Approximation.Rational.Geometric
open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.RegularCells
open Purelib.Data.Rat
open Purelib.Integration.Path
open Purelib.Curves.Hyperelliptic.Branches
open Purelib.Curves.Hyperelliptic.Normalization

/-!
# Complete parent integral and area error, including all block cross terms

The finite cell-count factors cancel against the actual dyadic widths.
Both estimates use one cached parent budget and hold at every additional
fine spatial depth. Source and cap summaries refer to their literal paths.
-/

namespace Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.RegularEstimates

open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Approximation.InverseRootPolynomial (Gaussian Coordinate)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalCover (Cell Mesh)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalPrimitives (SourcePrimitive)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ParentBank (Bank Budget)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ParentPaths (ComparedCells)
open Purelib.Roots.SquareRoot.UniformPrimitiveMesh (firstEndpoint lastEndpoint)
open Purelib.Polynomial.ClearSheetContinuation.Subdivision (ParameterEdge)
open Purelib.Data.Gaussian.Basic.Canonical
open _root_.Purelib.Data.Gaussian.Norm.Sum.Basic (gaussianSum)
open Purelib.Integration.Path.IncrementArea (pathArea)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius quarterRadius_nonneg quarterRadius_eq_mul_pow)

variable {genus count index depth : Nat} {curve : HyperellipticCurve genus}
  {differential : Differential genus}
  {collar : ReciprocalExteriorCollar.Data curve} {cap :
    ReciprocalInnerInverse.Data curve collar}
  {parent : Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore.CenteredEdge curve differential}
  {patch : UniformPrimitiveSheetCompatibility.PreparedPatch parent} {data :
    UniformReciprocalModels.Data patch count}
  {regular : RegularBounds.Data cap} {source :
    SourcePrimitive data index}
  {box : Geometry.Rational.Box} {capSample :
    Cap.Primitives.Sample cap differential index box}

namespace RegularCells

/-- Each retained cell discrepancy is bounded by the shared parent scale times its actual dyadic width squared. -/
private theorem errors_bounded (mesh : Mesh data) (budget : Budget data) {edges : List
  ParameterEdge}
    {bank : Bank regular data edges} {retained : ComparedCells source capSample depth bank}
      (cells : RegularCells retained) (bounded : Bank.RegularBounded bank budget.scale)
    (members : ∀ edge ∈ edges, edge ∈ mesh.edges) :
    ∀ value ∈ cells.errors, Basic.normSq value ≤ quarterRadius budget.scale
      index * quarterRadius 1 mesh.depth := by
  induction cells with
  | nil => intro _ member; exact False.elim (List.not_mem_nil member)
  | @cons edge remaining cell comparison bank originalHead originalTail head tail ih =>
      intro value member
      rcases Data.List.Membership.mem_cons.mp member with same | member
      · subst value
        have width := dyadicEdges_width mesh.depth firstEndpoint
          lastEndpoint edge
          (mesh.edges_eq ▸ members edge (List.mem_cons_self ..))
        have unit : (UniformPrimitiveMesh.lastEndpoint.parameter - UniformPrimitiveMesh.firstEndpoint.parameter) ^ 2 =
          (1 : Coordinate) := by decide
        rw [unit] at width
        exact (head.total_error_budget budget bounded.1).trans_eq (by rw [width])
      · exact ih bounded.2 (fun other found => members other (List.mem_cons_of_mem _ found)) value member

/-- The total of the complete literal cap path is compared directly with that of the retained source path, paying both
finite cell-count factors. -/
theorem whole_total_error (mesh : Mesh data) (budget : Budget data) {bank :
  Bank regular data mesh.edges} {retained : ComparedCells source capSample depth bank}
    (cells : RegularCells retained) (bounded : Bank.RegularBounded bank budget.scale) :
    Basic.normSq (cells.leftSummary.total - cells.capSummary.total) ≤
      quarterRadius budget.scale index := by
  rw [← cells.errors_sum]
  have estimate := Sum.Bounds.normSq_sum_le cells.errors _
    (errors_bounded mesh budget cells bounded
      (fun _ member => member))
  rw [cells.errors_length, mesh.edges_length, mesh.edgeCount_eq] at estimate
  apply estimate.trans_eq
  calc
    _ = quarterRadius budget.scale index *
        (((2 ^ mesh.depth : Nat) : Coordinate) * (((2 ^ mesh.depth : Nat) :
          Coordinate) * quarterRadius 1 mesh.depth)) := by ring1
    _ = _ := by rw [DyadicCount.dyadic_count_cancel, Fraction.Field.mul_one_direct]

/-- Every retained cell pair satisfies the internal-area discrepancy, total discrepancy and both magnitude bounds.

The estimates use the same cached parent budget and the literal dyadic cell width, so subsequent finite summation
preserves all cross terms. -/
private theorem bounds (mesh : Mesh data) (budget : Budget data) {edges : List
  ParameterEdge}
    {bank : Bank regular data edges} {retained : ComparedCells source capSample depth bank}
      (cells : RegularCells retained) (bounded : Bank.RegularBounded bank budget.scale)
    (members : ∀ edge ∈ edges, edge ∈ mesh.edges) :
    ∀ pair ∈ cells.pairs,
      Basic.normSq (pathArea pair.1 - pathArea pair.2) ≤
        quarterRadius budget.areaScale index * (quarterRadius 1 mesh.depth) ^ 2 ∧
      Basic.normSq (gaussianSum pair.1 -
        gaussianSum pair.2) ≤ quarterRadius budget.scale index *
        quarterRadius 1 mesh.depth ∧
      Basic.normSq (gaussianSum pair.1) ≤ 2 *
        (budget.slope + quarterRadius budget.scale index) * quarterRadius 1 mesh.depth ∧
      Basic.normSq (gaussianSum pair.2) ≤ 2 *
        (budget.slope + quarterRadius budget.scale index) * quarterRadius 1 mesh.depth
        := by
  induction cells with
  | nil => intro _ member; exact False.elim (List.not_mem_nil member)
  | @cons edge remaining cell comparison bank originalHead originalTail head tail ih =>
      intro pair member
      rcases Data.List.Membership.mem_cons.mp member with same | member
      · subst pair
        have width := dyadicEdges_width mesh.depth firstEndpoint
          lastEndpoint edge
          (mesh.edges_eq ▸ members edge (List.mem_cons_self ..))
        have unit : (UniformPrimitiveMesh.lastEndpoint.parameter - UniformPrimitiveMesh.firstEndpoint.parameter) ^ 2 =
          (1 : Coordinate) := by decide
        rw [unit] at width
        change Basic.normSq (pathArea originalHead.original.leftPath -
          pathArea head.capPath) ≤ _ ∧
          Basic.normSq (gaussianSum
            originalHead.original.leftPath - gaussianSum head.capPath) ≤ _ ∧
          Basic.normSq (gaussianSum
            originalHead.original.leftPath) ≤ _ ∧ Basic.normSq
            (gaussianSum head.capPath) ≤ _
        rw [← originalHead.original.left.area_eq, ← head.capSummary.area_eq, ← originalHead.original.left.total_eq, ←
          head.capSummary.total_eq]
        refine ⟨(head.area_error_budget budget bounded.1).trans_eq ?_, (head.total_error_budget budget
          bounded.1).trans_eq (by rw [width]), ?_,
          (head.cap_bound_budget budget bounded.1).trans_eq (by rw [width])⟩
        · rw [show (edge.right.parameter - edge.left.parameter) ^ 4 = ((edge.right.parameter - edge.left.parameter) ^ 2)
            ^ 2 by ring1, width]
        · have slopeLe : budget.slope ≤ 2 * (budget.slope + quarterRadius budget.scale index) := by
            have errorNonnegative := quarterRadius_nonneg budget.nonnegative index
            exact (le_add_of_nonneg_right errorNonnegative).trans
              ((le_add_of_nonneg_right (add_nonneg budget.slope_nonnegative errorNonnegative)).trans_eq (by ring1))
          exact (head.left_bound budget).trans
            ((Arithmetic.mul_le_mul_of_nonneg_right_direct slopeLe
              (Arithmetic.sq_nonneg_direct _)).trans_eq (by rw [width]))
      · exact ih bounded.2 (fun other found => members other (List.mem_cons_of_mem _ found)) pair member

/-- The whole literal reciprocal path pays internal area errors AND the polygon of block totals. No fine depth or coarse
cell count is hidden. -/
theorem whole_area_bound (mesh : Mesh data) (budget : Budget data) {bank :
  Bank regular data mesh.edges} {retained : ComparedCells source capSample depth bank}
    (cells : RegularCells retained) (bounded : Bank.RegularBounded bank budget.scale) :
    Basic.normSq (cells.leftSummary.area - cells.capSummary.area) ≤
      2 * (quarterRadius budget.areaScale index * quarterRadius 1 mesh.depth +
        32 * quarterRadius budget.scale index * (budget.slope + quarterRadius
          budget.scale index)) := by
  rw [cells.leftSummary.area_eq, cells.capSummary.area_eq]
  have bounded := bounds mesh budget cells
    bounded (fun _ member => member)
  have estimate := IncrementAreaComparison.blocks_area_difference_bound cells.pairs
    (Arithmetic.mul_nonneg_direct (quarterRadius_nonneg budget.nonnegative index)
      (quarterRadius_nonneg (by decide) mesh.depth))
    (Arithmetic.mul_nonneg_direct
      (Arithmetic.mul_nonneg_direct (by decide)
        (add_nonneg budget.slope_nonnegative (quarterRadius_nonneg budget.nonnegative index)))
      (quarterRadius_nonneg (by decide) mesh.depth))
    (fun pair member => (bounded pair member).1) (fun pair member => (bounded pair member).2.1)
    (fun pair member => (bounded pair member).2.2.1) (fun pair member => (bounded pair member).2.2.2)
  rw [cells.pairs_length] at estimate
  have countWidth : (mesh.edges.length : Coordinate) ^ 2 * quarterRadius 1
    mesh.depth = 1 := by
    rw [mesh.edges_length, mesh.edgeCount_eq]
    exact (by ring1 : (((2 ^ mesh.depth : Nat) : Coordinate) ^ 2 * quarterRadius 1
      mesh.depth) =
      ((2 ^ mesh.depth : Nat) : Coordinate) * (((2 ^ mesh.depth : Nat) :
        Coordinate) * quarterRadius 1 mesh.depth)).trans
      (DyadicCount.dyadic_count_cancel 1 mesh.depth)
  apply estimate.trans_eq
  calc
    _ = 2 * (quarterRadius budget.areaScale index * quarterRadius 1 mesh.depth *
        ((mesh.edges.length : Coordinate) ^ 2 * quarterRadius 1 mesh.depth) +
        32 * quarterRadius budget.scale index * (budget.slope + quarterRadius
          budget.scale index) *
          ((mesh.edges.length : Coordinate) ^ 2 * quarterRadius 1 mesh.depth) ^ 2)
            := by ring1
    _ = _ := by rw [countWidth]; ring1

/-- A single pre-index scale pays the entire concatenated path area at every fine spatial depth. The geometric rate has
no count-dependent floor. -/
theorem whole_area_error (mesh : Mesh data) (budget : Budget data) {bank :
  Bank regular data mesh.edges} {retained : ComparedCells source capSample depth bank}
    (cells : RegularCells retained) (bounded : Bank.RegularBounded bank budget.scale) :
    Basic.normSq (cells.leftSummary.area - cells.capSummary.area) ≤
      quarterRadius budget.boundaryAreaScale index := by
  have errorLe : quarterRadius budget.scale index ≤ budget.scale := by
    simpa only [quarterRadius_eq_mul_pow, pow_zero, Fraction.Field.mul_one_direct, -eq_self, -iff_self]
      using
      quarterRadius_antitone budget.nonnegative (Nat.zero_le index)
  have widthLe : quarterRadius (1 : Coordinate) mesh.depth ≤ 1 := by
    simpa only [quarterRadius_eq_mul_pow, pow_zero, Fraction.Field.mul_one_direct, -eq_self, -iff_self]
      using
      quarterRadius_antitone (by decide : (0 : Coordinate) ≤ 1) (Nat.zero_le mesh.depth)
  have fineBound : quarterRadius budget.areaScale index * quarterRadius 1 mesh.depth ≤
    quarterRadius budget.areaScale index := by
    simpa only [Fraction.Field.mul_one_direct, -eq_self, -iff_self] using
      Arithmetic.mul_le_mul_of_nonneg_left_direct widthLe (quarterRadius_nonneg
        budget.areaScale_nonnegative index)
  have coarseBound : 32 * quarterRadius budget.scale index * (budget.slope +
    quarterRadius budget.scale index) ≤
      32 * quarterRadius budget.scale index * (budget.slope + budget.scale) :=
    Arithmetic.mul_le_mul_of_nonneg_left_direct (add_le_add le_rfl errorLe)
      (Arithmetic.mul_nonneg_direct (by decide +kernel) (quarterRadius_nonneg
        budget.nonnegative index))
  exact (whole_area_bound mesh budget cells
    bounded).trans
    ((Arithmetic.mul_le_mul_of_nonneg_left_direct (add_le_add fineBound coarseBound) (by
      decide)).trans_eq (by
      simp only [quarterRadius_eq_mul_pow, budget.boundaryAreaScale_eq, -eq_self, -iff_self]
      ring1))

end RegularCells
end Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.RegularEstimates
