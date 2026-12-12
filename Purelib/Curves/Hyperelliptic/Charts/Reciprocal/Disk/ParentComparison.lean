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
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ParentPaths
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Data.Nat.Order
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalBoundaryArea
import Purelib.Integration.Path.Dyadic.DyadicBoundaryRibbon
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ParentOwners
import Init.Prelude
import Mathlib.Data.Nat.Basic
import Mathlib.Order.Defs.PartialOrder
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate
import Purelib.Curves.Hyperelliptic.Integration.PreparedConstantModels
import Purelib.Curves.Hyperelliptic.Normalization.ContinuedInverseRoot
import Purelib.Curves.Hyperelliptic.Normalization.OwnerSeededInverseRoot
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

namespace Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ParentEstimates

open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Approximation.InverseRootPolynomial (Gaussian Coordinate)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalCover (Cell Mesh)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalPrimitives (SourcePrimitive)
open Purelib.Curves.Hyperelliptic.Branches.UniformPrimitiveSheetCompatibility (PreparedPatch)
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
  {patch : PreparedPatch parent} {data :
    UniformReciprocalModels.Data patch count}
  {regular : RegularBounds.Data cap} {source :
    SourcePrimitive data index}
  {box : Geometry.Rational.Box} {capSample :
    Cap.Primitives.Sample cap differential index box}

namespace ComparedCells

/-- Every original cell total discrepancy satisfies the retained common budget weighted by its exact dyadic width. -/
private theorem errors_bounded (mesh : Mesh data) (budget : Budget data) {edges : List
  ParameterEdge}
    {bank : Bank regular data edges} (cells : ComparedCells source capSample depth bank) (bounded
      : bank.Bounded budget.scale)
    (members : ∀ edge ∈ edges, edge ∈ mesh.edges) :
    ∀ value ∈ cells.errors, Basic.normSq value ≤ quarterRadius budget.scale
      index * quarterRadius 1 mesh.depth := by
  induction cells with
  | nil => intro _ member; exact False.elim (List.not_mem_nil member)
  | @cons edge remaining cell comparison bank head tail ih =>
      intro value member
      rcases Data.List.Membership.mem_cons.mp member with same | member
      · subst value
        have width := dyadicEdges_width mesh.depth firstEndpoint
          lastEndpoint edge
          (mesh.edges_eq ▸ members edge (List.mem_cons_self ..))
        have unit : (UniformPrimitiveMesh.lastEndpoint.parameter - UniformPrimitiveMesh.firstEndpoint.parameter) ^ 2 =
          (1 : Coordinate) := by decide
        rw [unit] at width
        exact (head.total_error budget bounded.1).trans_eq (by rw [width])
      · exact ih bounded.2 (fun other found => members other (List.mem_cons_of_mem _ found)) value member

/-- The total of the complete literal cap path is compared directly with that of the retained source path, paying both
finite cell-count factors. -/
theorem whole_total_error (mesh : Mesh data) (budget : Budget data) {bank :
  Bank regular data mesh.edges}
    (cells : ComparedCells source capSample depth bank) (bounded : bank.Bounded budget.scale) :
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

/-- Each original path pair retains area, total-error and both total-magnitude bounds at the actual common dyadic width.
-/
private theorem bounds (mesh : Mesh data) (budget : Budget data) {edges : List
  ParameterEdge}
    {bank : Bank regular data edges} (cells : ComparedCells source capSample depth bank) (bounded
      : bank.Bounded budget.scale)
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
  | @cons edge remaining cell comparison bank head tail ih =>
      intro pair member
      rcases Data.List.Membership.mem_cons.mp member with same | member
      · subst pair
        have width := dyadicEdges_width mesh.depth firstEndpoint
          lastEndpoint edge
          (mesh.edges_eq ▸ members edge (List.mem_cons_self ..))
        have unit : (UniformPrimitiveMesh.lastEndpoint.parameter - UniformPrimitiveMesh.firstEndpoint.parameter) ^ 2 =
          (1 : Coordinate) := by decide
        rw [unit] at width
        change Basic.normSq (pathArea head.original.leftPath -
          pathArea head.capPath) ≤ _ ∧
          Basic.normSq (gaussianSum head.original.leftPath
            - gaussianSum head.capPath) ≤ _ ∧
          Basic.normSq (gaussianSum
            head.original.leftPath) ≤ _ ∧ Basic.normSq
            (gaussianSum head.capPath) ≤ _
        rw [← head.original.left.area_eq, ← head.capSummary.area_eq, ← head.original.left.total_eq, ←
          head.capSummary.total_eq]
        refine ⟨(head.area_error budget bounded.1).trans_eq ?_, (head.total_error budget bounded.1).trans_eq (by
            rw [width]), ?_,
          (head.cap_bound budget bounded.1).trans_eq (by rw [width])⟩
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
  Bank regular data mesh.edges}
    (cells : ComparedCells source capSample depth bank) (bounded : bank.Bounded budget.scale) :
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
  Bank regular data mesh.edges}
    (cells : ComparedCells source capSample depth bank) (bounded : bank.Bounded budget.scale) :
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

end ComparedCells
end Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ParentEstimates

end

public section

open Purelib
open Purelib.Approximation.Rational
open Purelib.Approximation.Rational.Geometric
open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ParentBank
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ParentEstimates
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ParentOwners
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ParentOwners.Owners
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ParentPaths
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalBoundaryArea
open Purelib.Integration.Path
open Purelib.Integration.Path.Dyadic
open Purelib.Curves.Hyperelliptic.Normalization

/-!
# Certified cap comparison for a complete retained exterior parent

Prepare the bank and both numerical budgets before selecting a shared
polynomial stage. Evaluation consumes an actual retained reciprocal area
request, preserves its complete source summary, and builds the matching cap
path once. The full integral and area bounds hold at every fine depth.
-/

namespace Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ParentComparison

open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Approximation.InverseRootPolynomial (Gaussian Coordinate)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalCover (Cover)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ParentBank (Bank Budget)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ParentOwners (Owners)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ParentPaths (ComparedCells)
open Purelib.Data.Gaussian.Basic.Canonical
open _root_.Purelib.Data.Gaussian.Norm.Sum.Basic (gaussianSum)
open Purelib.Integration.Path.IncrementArea (Summary)
open Purelib.Integration.Path.Dyadic.DyadicBoundaryRibbon (dyadicArea)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.Approximation.Rational.Geometric.Search (firstQuarterBelow)

variable {genus count : Nat} {curve : HyperellipticCurve genus} {differential :
  Differential genus}
  {collar : ReciprocalExteriorCollar.Data curve} {cap :
    ReciprocalInnerInverse.Data curve collar}
  {parent : Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore.CenteredEdge curve differential}
  {patch : Curves.Hyperelliptic.Branches.UniformPrimitiveSheetCompatibility.PreparedPatch parent} {data :
    UniformReciprocalModels.Data patch count}
  {regular : RegularBounds.Data cap} {cover :
    Cover data}

/-- Cached original comparison cells, endpoint owners and joins for one complete exterior parent.

The retained numerical budget uses the actual cell-bank maximum, and the boundary views refer to the exact original
owner spine. -/
structure Preparation (regular : RegularBounds.Data cap) (cover : Cover data) where
  /-- The original comparison bank indexed by the complete retained cover mesh. -/ bank : Bank regular data
    cover.mesh.edges
  /-- The cached endpoint owners of these exact original comparison cells. -/ owners : Owners bank
  /-- The cached operational coordinate joins between the original adjacent endpoint owners. -/ links : Links
    owners
  /-- The exact first and last endpoint views of the original retained owner bank. -/ boundary : Boundary
    cover.mesh owners
  /-- The cached numerical comparison budget for the original full parent. -/ budget : Budget data
  /-- The retained budget scale is exactly the original comparison bank's maximum. -/ scale_eq : budget.scale =
    bank.maximum

constructive_injectivity Preparation

namespace Preparation

/-- Prepare the original comparison bank and select a shared polynomial stage paying its separate total and area
targets. -/
@[expose] def build (regular : RegularBounds.Data cap) (cover : Cover data) :
  Preparation regular cover :=
  let bank := Bank.build regular cover.cells
  let owners := Owners.build bank
  ⟨bank, owners, Links.build cover.mesh owners, Boundary.build cover.mesh owners,
    Budget.build data bank.maximum bank.maximum_nonnegative, rfl⟩

/-- The retained parent budget bounds every actual original cell comparison scale. -/
theorem bounded (prepared : Preparation regular cover) :
  prepared.bank.Bounded prepared.budget.scale := by
  rw [prepared.scale_eq]
  exact prepared.bank.maximum_bounded

end Preparation

/-- A cached shared-stage request paying the original complete parent's total and area discrepancies. -/
structure Request (prepared : Preparation regular cover)
  (totalTarget areaTarget : Coordinate) (floor : Nat) where
  /-- The cached common polynomial stage paying both original discrepancy targets. -/ index : Nat
  /-- The stage is the maximum of the original total and full-area quarter-radius searches. -/ index_eq : index = max
    (firstQuarterBelow prepared.budget.scale floor totalTarget)
    (firstQuarterBelow prepared.budget.boundaryAreaScale floor areaTarget)
  /-- The retained common stage respects the caller's original floor. -/ floor_le : floor ≤ index
  /-- The cached original whole-total discrepancy at the selected stage. -/ totalError :
    Coordinate
  /-- The total discrepancy is exactly the retained comparison scale's quarter-radius. -/ totalError_eq : totalError =
    quarterRadius prepared.budget.scale index
  /-- The retained whole-total discrepancy is strictly below the original total target. -/ total_lt : totalError <
    totalTarget
  /-- The cached original whole-area discrepancy at the selected stage. -/ areaError : Coordinate
  /-- The area discrepancy is exactly the retained full-boundary area scale's quarter-radius. -/ areaError_eq :
    areaError = quarterRadius prepared.budget.boundaryAreaScale index
  /-- The retained whole-area discrepancy is strictly below the original area target. -/ area_lt : areaError <
    areaTarget

constructive_injectivity Request

namespace Request

/-- Prepare the original comparison bank and select a shared polynomial stage paying its separate total and area
targets. -/
@[expose] def build (prepared : Preparation regular cover)
  (totalTarget areaTarget : Coordinate)
    (totalPositive : 0 < totalTarget) (areaPositive : 0 < areaTarget) (floor : Nat) :
      Request prepared totalTarget areaTarget floor :=
  let totalIndex := firstQuarterBelow prepared.budget.scale floor totalTarget
  let areaIndex := firstQuarterBelow prepared.budget.boundaryAreaScale floor areaTarget
  let index := max totalIndex areaIndex
  ⟨index, rfl, (Search.firstQuarterBelow_ge _ _ _).trans (Data.Nat.Order.le_max_left _ _),
    quarterRadius prepared.budget.scale index, rfl,
    (quarterRadius_antitone prepared.budget.nonnegative (Data.Nat.Order.le_max_left totalIndex
      areaIndex)).trans_lt
      (Search.firstQuarterBelow_accurate _ prepared.budget.nonnegative _ _ totalPositive),
    quarterRadius prepared.budget.boundaryAreaScale index, rfl,
    (quarterRadius_antitone prepared.budget.boundaryAreaScale_nonnegative (Data.Nat.Order.le_max_right
      totalIndex areaIndex)).trans_lt
      (Search.firstQuarterBelow_accurate _ prepared.budget.boundaryAreaScale_nonnegative _ _ areaPositive)⟩

variable {prepared : Preparation regular cover}
  {totalTarget areaTarget : Coordinate} {floor depth : Nat}
  {originalTarget : Coordinate} {original :
    Cover.AreaRequest cover depth originalTarget}
  {box : Geometry.Rational.Box} {capSample :
    Primitives.Sample cap differential original.index box}

/-- The actual original reciprocal area request with its cached cap comparison path.

The original source cell spine and summary are retained exactly, and both complete path discrepancies satisfy their
requested targets. -/
structure Evaluation (request : Request prepared
  totalTarget areaTarget floor)
    (original : Cover.AreaRequest cover depth originalTarget)
    (capSample : Primitives.Sample cap differential original.index box) where
  /-- The actual original source cells with their retained cap comparison paths. -/ cells : ComparedCells
    original.source capSample depth prepared.bank
  /-- The comparison bank retains exactly the original reciprocal area-cell spine. -/ original_eq : cells.original =
    original.cells
  /-- The cached original source path summary. -/ left : Summary (original.cells.pairs.map
    Prod.fst).flatten
  /-- The source summary is exactly the original area request's retained left summary. -/ left_eq : left = original.left
  /-- The cached complete cap path summary for these exact original compared cells. -/ cap : Summary
    (cells.pairs.map Prod.snd).flatten
  /-- The actual retained source and cap totals satisfy the original requested target. -/ total_close :
    Data.Gaussian.Norm.Basic.normSq (left.total - cap.total) < totalTarget
  /-- The actual retained source and cap areas satisfy the original requested target. -/ area_close :
    Data.Gaussian.Norm.Basic.normSq (left.area - cap.area) < areaTarget

constructive_injectivity Evaluation

/-- Preserve the original paths and inverse caches. The caller's shared stage need only be at least the stage certified
by this request. -/
@[expose] def evaluate (request : Request prepared
  totalTarget areaTarget floor)
    (original : Cover.AreaRequest cover depth originalTarget)
    (capSample : Primitives.Sample cap differential original.index box)
    (later : request.index ≤ original.index) :
      Evaluation request original capSample := by
  let cells := ComparedCells.build capSample prepared.bank original.cells
  have originals : cells.original = original.cells := ComparedCells.build_original _ _
  have totals : original.left.total = cells.leftSummary.total := by
    rw [original.left.total_eq, cells.leftSummary.total_eq, cells.left_paths, originals]
  have areas : original.left.area = cells.leftSummary.area := by
    rw [original.left.area_eq, cells.leftSummary.area_eq, cells.left_paths, originals]
  refine ⟨cells, originals, original.left, rfl, cells.capSummary, ?_, ?_⟩
  · rw [totals]
    exact ((ComparedCells.whole_total_error cover.mesh prepared.budget cells prepared.bounded).trans
      ((quarterRadius_antitone prepared.budget.nonnegative later).trans_eq
        request.totalError_eq.symm)).trans_lt
        request.total_lt
  · rw [areas]
    exact ((ComparedCells.whole_area_error cover.mesh prepared.budget cells prepared.bounded).trans
      ((quarterRadius_antitone prepared.budget.boundaryAreaScale_nonnegative later).trans_eq
        request.areaError_eq.symm)).trans_lt
        request.area_lt

namespace Evaluation

variable {request : Request prepared totalTarget
  areaTarget floor}

/-- The retained original source total is its actual endpoint primitive difference. -/
theorem source_total (evaluated : Evaluation
  request original capSample) :
    evaluated.left.total = original.source.primitive.value.eval (parent.edge.point 1) -
      original.source.primitive.value.eval (parent.edge.point 0) := by
  rw [evaluated.left_eq]
  exact original.source_total

/-- The retained original source area is the exact finite dyadic area at the combined cover and cell depth. -/
theorem source_area (evaluated : Evaluation request
  original capSample) :
    evaluated.left.area = dyadicArea
      (fun parameter => original.source.primitive.value.eval (parent.edge.point parameter) -
        original.source.primitive.value.eval (parent.edge.point 0))
      (cover.mesh.depth + depth) 0 1 := by
  rw [evaluated.left_eq]
  exact original.source_area

/-- The area path has precisely the sum of the retained cap-polynomial increments. Reading this total does not
reevaluate a primitive endpoint. -/
theorem cap_total (evaluated : Evaluation request
  original capSample) :
    evaluated.cap.total = gaussianSum evaluated.cells.increments := by
  rw [evaluated.cap.total_eq, ← evaluated.cells.capSummary.total_eq]
  exact evaluated.cells.cap_total

end Evaluation
end Request
end Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ParentComparison

end
