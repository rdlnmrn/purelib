module
public import Purelib.Riemann.Integration.PreparedDirectDyadicRefinements.Blocks

meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Data.List.Map
import Purelib.Data.List.Append
import Purelib.Data.List.Membership
import Purelib.Data.Nat.Order
import Purelib.Algebra.NatCast
import Purelib.Approximation.Rational.Geometric.DyadicCount
import Purelib.Riemann.Branches.ClearSheetContinuation
public import Purelib.Riemann.Integration.PreparedDyadicRefinements
import Purelib.Riemann.Integration.PreparedEdgeRecasting
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Curves.Hyperelliptic.Integration.Algebraic.Path
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Cast
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Geometry.Path.Gaussian.Lifted.Basic
import Purelib.Geometry.Path.Gaussian.Lifted.Closed
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Integration.Polynomial.Gaussian.Cell.Allowance
import Purelib.Integration.Polynomial.Gaussian.Cell.Basic
import Purelib.Integration.Polynomial.Gaussian.Path.Allowance
import Purelib.Integration.Polynomial.Gaussian.Path.Basic
import Purelib.Integration.Polynomial.Gaussian.Path.ComparisonAllowance
import Purelib.Integration.Polynomial.Gaussian.Path.CompatibleRefinement
public import Purelib.Integration.Program.Gaussian.Sequential
import Purelib.Polynomial.Geometry.ClearPath
import Purelib.Riemann.Branches.PreparedSheetContinuation
import Purelib.Riemann.Branches.PreparedSheetContinuationCore
import Purelib.Riemann.Integration.PreparedConstantModels
import Purelib.Riemann.Integration.PreparedSubdivisionModelCore

public import Purelib.Riemann.Integration.CheckedDirectGeometry
public import Purelib.Riemann.Paths.PreparedClearPathModels
public import Purelib.Data.Task.Parallel
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Mathlib.Order.Basic
import Mathlib.Data.Nat.Basic
import Purelib.Tactic.Ring
import Purelib.Tactic.QuotientFreeOmega

open Purelib.Data.Rat.Geometric.QuarterRadius

open Purelib.Integration.Polynomial.Gaussian.Path.CompatibleRefinement

open Purelib.Curves.Hyperelliptic.Integration.Algebraic.Path

open Purelib.Data.Rat.Fraction.Order

open Purelib.Curves.Hyperelliptic

open Purelib.Integration.Polynomial.Gaussian

/-! Common-depth and accuracy-selected direct dyadic refinements. -/

public section

namespace Purelib.Riemann.Integration.PreparedDirectDyadicRefinements

open Purelib
open Purelib.Curves.Hyperelliptic.Differentials
open Purelib.Data.Rat
open Purelib.Riemann.Branches
open Purelib.Riemann.Integration
open Purelib.Data.List
open Purelib.Riemann.Curves.AlgebraicDifferentials
open Purelib.Riemann.Integration.PreparedEdgeRecasting
  (Owner Endpoint StepRequest CenteredEdge directRequest recastCenteredEdge recastPreparedEdge
   recastCenteredEdge_segment recastCenteredEdge_request recastCenteredEdge_left recastPreparedEdge_self
   CompatibleConstantPathRefinement recastCenteredEdge_self_weightedAllowance)
open Purelib.Geometry.Rational (Box)

open Purelib.Data.Gaussian in
/-- The canonical Gaussian rational carrier. -/
private abbrev Gaussian := Basic.Canonical

/-! ## Common-depth direct refinements -/

/-- The maximum sufficient dyadic preparation depth among the original parent edges.

Each parent's segment and endpoint interval is evaluated at the same requested root diameter; the empty parent list has
depth zero. -/
@[expose] def commonSufficientDepth {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus}
    (rootDiameter : Fraction.Rational) :
    List (CenteredEdge curve differential) -> Nat
  | [] => 0
  | parent :: remaining =>
      max
        (PreparedSheetContinuation.Subdivision.sufficientDyadicDepth
          parent.edge.segment parent.edge.left parent.edge.request.endpoint
            rootDiameter)
        (commonSufficientDepth rootDiameter remaining)

/-- Recasting the differential preserves the common sufficient preparation depth of the original edge list. -/
@[simp] theorem commonSufficientDepth_map_recast {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {source : Basic.Differential genus}
    (target : Basic.Differential genus) (rootDiameter : Fraction.Rational) :
    forall (parents : List (CenteredEdge curve source)),
      commonSufficientDepth rootDiameter
          (parents.map (recastCenteredEdge target)) =
        commonSufficientDepth rootDiameter parents
  | [] => rfl
  | _ :: remaining => by
      simp only [List.map, commonSufficientDepth,
        commonSufficientDepth_map_recast target rootDiameter remaining,
        recastCenteredEdge_segment, recastCenteredEdge_request,
        recastCenteredEdge_left]
      rfl

/-- The first parent's sufficient depth is bounded by the common maximum depth. -/
public theorem headSufficientDepth_le_common {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus}
    (parent : CenteredEdge curve differential)
    (remaining : List (CenteredEdge curve differential))
    (rootDiameter : Fraction.Rational) :
    PreparedSheetContinuation.Subdivision.sufficientDyadicDepth
        parent.edge.segment parent.edge.left parent.edge.request.endpoint
          rootDiameter <=
      commonSufficientDepth rootDiameter (parent :: remaining) :=
  Data.Nat.Order.le_max_left _ _

/-- The remaining parents' common sufficient depth is bounded by that of the full list. -/
public theorem tailSufficientDepth_le_common {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus}
    (parent : CenteredEdge curve differential)
    (remaining : List (CenteredEdge curve differential))
    (rootDiameter : Fraction.Rational) :
    commonSufficientDepth rootDiameter remaining <=
      commonSufficientDepth rootDiameter (parent :: remaining) :=
  Data.Nat.Order.le_max_right _ _

set_option genInjectivity false in
/-- Direct parent blocks sharing the same retained dyadic depth and root-diameter request.

Each block keeps its original parent, children and certificates, together with equalities to the common numerical
indices. -/
inductive SynchronizedDirectBlockRefinement {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus}
    (depth : Nat) (rootDiameter : Fraction.Rational) :
    List (CenteredEdge curve differential) -> Type 2
  /-- The empty original parent list satisfies the common refinement indices. -/ | nil :
    SynchronizedDirectBlockRefinement depth rootDiameter []
  /-- Retain the original head block, equalities to the common depth and diameter, and the synchronized tail. -/ | cons
    {parent : CenteredEdge curve differential}
      {remaining : List (CenteredEdge curve differential)}
      (block : DirectParentBlock parent)
      (depth_eq : block.depth = depth)
      (rootDiameter_eq : block.rootDiameter = rootDiameter)
      (tail : SynchronizedDirectBlockRefinement depth rootDiameter remaining) :
      SynchronizedDirectBlockRefinement depth rootDiameter
        (parent :: remaining)

constructive_injectivity SynchronizedDirectBlockRefinement

namespace SynchronizedDirectBlockRefinement

/-- Forget the synchronization equalities while retaining every original direct parent block. -/
@[expose] def toDirect {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus}
    {depth : Nat} {rootDiameter : Fraction.Rational} :
    {parents : List (CenteredEdge curve differential)} ->
      SynchronizedDirectBlockRefinement depth rootDiameter parents ->
        DirectBlockRefinement parents
  | [], .nil => .nil
  | _ :: _, .cons block _ _ tail => .cons block tail.toDirect

/-- Concatenate the child-edge lists of the retained direct refinement blocks in parent order. -/
@[expose] def children {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus}
    {depth : Nat} {rootDiameter : Fraction.Rational} :
    {parents : List (CenteredEdge curve differential)} ->
      SynchronizedDirectBlockRefinement depth rootDiameter parents ->
        List (CenteredEdge curve differential)
  | [], .nil => []
  | _ :: _, .cons block _ _ tail => block.children ++ tail.children

/-- Forgetting synchronization preserves the exact concatenated child list. -/
theorem toDirect_children {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus} :
    forall {depth : Nat} {rootDiameter : Fraction.Rational}
      {parents : List (CenteredEdge curve differential)}
      (blocks : SynchronizedDirectBlockRefinement depth rootDiameter parents),
      blocks.toDirect.children = blocks.children
  | _, _, [], .nil => rfl
  | _, _, _ :: _, .cons block _ _ tail => by
      change block.children ++ tail.toDirect.children = block.children ++ tail.children
      exact congrArg (block.children ++ ·) (toDirect_children tail)

/-- The synchronized child list has the parent count times the common dyadic cell count entries.

Each retained block contributes its certified dyadic child count. Appending
the unchanged tail adds its original count to that of the head block. -/
theorem children_length {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus} :
    forall {depth : Nat} {rootDiameter : Fraction.Rational}
      {parents : List (CenteredEdge curve differential)}
      (blocks : SynchronizedDirectBlockRefinement depth rootDiameter parents),
      blocks.children.length = parents.length * 2 ^ depth
  | _, _, [], .nil => by
      change 0 = 0 * _
      exact (Nat.zero_mul _).symm
  | depth, _, _ :: remaining,
      .cons block depth_eq _ tail => by
      simp only [children]
      rw [Append.length_append, block.childCount, depth_eq,
        children_length tail]
      simp only [List.length_cons, Nat.succ_mul]
      omega

/-- Every child retained by a direct block refinement has a strictly increasing parameter interval. -/
theorem childrenProper {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus}
    {depth : Nat} {rootDiameter : Fraction.Rational}
    {parents : List (CenteredEdge curve differential)}
    (blocks : SynchronizedDirectBlockRefinement depth rootDiameter parents) :
    PreparedDyadicRefinements.AllParentsProper blocks.children := by
  induction blocks with
  | nil => trivial
  | cons block _ _ tail inductionHypothesis =>
      exact allParentsProper_append block.proper inductionHypothesis

open Purelib.Geometry.Path.Gaussian in
/-- Replace each parent of the supplied direct path chain by its retained child chain.

The resulting chain uses the exact concatenated child list and preserves the original lifted start and finish indices.
-/
@[expose] def refinedChain {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus}
    {depth : Nat} {rootDiameter : Fraction.Rational}
    {parents : List (CenteredEdge curve differential)}
    {start finish : Lifted.Basic.LiftedPoint 2}
    (blocks : SynchronizedDirectBlockRefinement depth rootDiameter parents)
    (chain : DirectPathChain parents (start := start) (finish := finish)) :
    DirectPathChain blocks.children (start := start) (finish := finish) := by
  rw [<- blocks.toDirect_children]
  exact blocks.toDirect.refinedChain chain

open Purelib.Integration.Polynomial.Gaussian.Cell in
/-- Concatenate the retained child models in original parent and child order. -/
@[expose] def models {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus} :
    forall {depth : Nat} {rootDiameter : Fraction.Rational}
      {parents : List (CenteredEdge curve differential)},
      SynchronizedDirectBlockRefinement depth rootDiameter parents ->
        List Basic.CellModel
  | _, _, [], .nil => []
  | _, _, _ :: _, .cons block _ _ tail =>
      block.children.map
          PreparedSubdivisionModelCore.CenteredEdge.model ++
        tail.models

/-- The synchronized model list is exactly the model projection of the retained child list.

The model projection is applied to the same concatenated child list.
The append certificate and retained tail equality preserve every occurrence. -/
theorem models_eq_children_map {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus} :
    forall {depth : Nat} {rootDiameter : Fraction.Rational}
      {parents : List (CenteredEdge curve differential)}
      (blocks : SynchronizedDirectBlockRefinement depth rootDiameter parents),
      blocks.models =
        blocks.children.map
          PreparedSubdivisionModelCore.CenteredEdge.model
  | _, _, [], .nil => rfl
  | _, _, _ :: _, .cons _ _ _ tail => by
      rewrite [models, children, Map.map_append, models_eq_children_map tail]
      exact Eq.refl _

/-- Read the compatible constant-path refinement from the retained root comparisons and displacement equalities. -/
@[expose] def toCompatible {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus}
    {depth : Nat} {rootDiameter : Fraction.Rational} :
    {parents : List (CenteredEdge curve differential)} ->
      (blocks : SynchronizedDirectBlockRefinement depth rootDiameter parents) ->
      CompatibleConstantPathRefinement
        (parents.map PreparedSubdivisionModelCore.CenteredEdge.model)
        blocks.models
  | [], .nil => .nil
  | _ :: _, .cons block _ _ tail =>
      .cons (block.roots.partitionCertificate block.displacement_eq)
        tail.toCompatible

/-- Transport the compatible refinement to the exact model projection of the retained child list. -/
@[expose] def toCompatibleChildren {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus}
    {depth : Nat} {rootDiameter : Fraction.Rational}
    {parents : List (CenteredEdge curve differential)}
    (blocks : SynchronizedDirectBlockRefinement depth rootDiameter parents) :
    CompatibleConstantPathRefinement
      (parents.map PreparedSubdivisionModelCore.CenteredEdge.model)
      (blocks.children.map
        PreparedSubdivisionModelCore.CenteredEdge.model) :=
  castCompatibleChildren blocks.toCompatible blocks.models_eq_children_map

open Purelib.Integration.Polynomial.Gaussian.Path in
/-- Transporting to the child model projection preserves the original comparison allowance. -/
theorem toCompatibleChildren_comparisonAllowance_eq {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus}
    {depth : Nat} {rootDiameter : Fraction.Rational}
    {parents : List (CenteredEdge curve differential)}
    (blocks : SynchronizedDirectBlockRefinement depth rootDiameter parents) :
    (PathModel.CompatibleConstantPathRefinement.comparisonAllowance blocks.toCompatibleChildren) =
      (PathModel.CompatibleConstantPathRefinement.comparisonAllowance blocks.toCompatible) :=
  castCompatibleChildren_comparisonAllowance_eq _ _

open Purelib.Integration.Polynomial.Gaussian.Cell in
open Purelib.Integration.Polynomial.Gaussian.Path in
/-- Construct each comparison cell from its own retained parent model and child model.

Concatenation follows the original parent blocks, so comparisons keep the parent associated with each child. -/
@[expose] def comparisonCells {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus} :
    forall {depth : Nat} {rootDiameter : Fraction.Rational}
      {parents : List (CenteredEdge curve differential)},
      SynchronizedDirectBlockRefinement depth rootDiameter parents ->
        List Basic.CellModel
  | _, _, [], .nil => []
  | _, _, parent :: _, .cons block _ _ tail =>
      block.children.map
          (Basic.PathModel.comparisonCell
            parent.model ∘
              PreparedSubdivisionModelCore.CenteredEdge.model) ++
        tail.comparisonCells

open Purelib.Integration.Polynomial.Gaussian.Path in
/-- The compatible refinement's comparison cells are exactly the synchronized parent-child comparison list.

The compatible refinement uses the same parent-child comparison operation.
Composition of the two displayed maps and the retained tail equality identify
the exact ordered comparison list. -/
theorem toCompatible_comparisonCells {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus} :
    forall {depth : Nat} {rootDiameter : Fraction.Rational}
      {parents : List (CenteredEdge curve differential)}
      (blocks : SynchronizedDirectBlockRefinement depth rootDiameter parents),
      (PathModel.CompatibleConstantPathRefinement.comparisonCells blocks.toCompatible) =
        blocks.comparisonCells
  | _, _, [], .nil => rfl
  | _, _, parent :: _, .cons block _ _ tail => by
      change (block.children.map PreparedSubdivisionModelCore.CenteredEdge.model).map
          (Basic.PathModel.comparisonCell parent.model) ++
        PathModel.CompatibleConstantPathRefinement.comparisonCells
          tail.toCompatible =
        block.children.map (Basic.PathModel.comparisonCell parent.model ∘
          PreparedSubdivisionModelCore.CenteredEdge.model) ++ tail.comparisonCells
      rewrite [Map.map_map, toCompatible_comparisonCells tail]
      exact Eq.refl _

open Purelib.Approximation.Rational in
/-- Sum one quarter-scale comparison contribution per original parent block.

Each contribution uses twice the sum of the parent's original local allowance and sixteen times the common-diameter
child model-error bound. -/
@[expose] def leafComparisonSum {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus} :
    forall {depth : Nat} {rootDiameter : Fraction.Rational}
      {parents : List (CenteredEdge curve differential)},
      SynchronizedDirectBlockRefinement depth rootDiameter parents ->
        Fraction.Rational
  | _, _, [], .nil => 0
  | depth, rootDiameter, parent :: _, .cons _ _ _ tail =>
      quarterRadius
          (geometricMovement parent.edge.segment parent.edge.left.parameter
            parent.edge.request.endpoint.parameter) depth *
        (2 * (parent.model.localAllowance +
          16 * localModelErrorBound differential parent.edge.segment
            rootDiameter depth parent.edge.left.parameter
              parent.edge.request.endpoint.parameter)) +
        tail.leafComparisonSum

/-- Sum the comparison contributions with each original parent's full interval movement. -/
@[expose] def baseComparisonSum {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus} :
    forall {depth : Nat} {rootDiameter : Fraction.Rational}
      {parents : List (CenteredEdge curve differential)},
      SynchronizedDirectBlockRefinement depth rootDiameter parents ->
        Fraction.Rational
  | _, _, [], .nil => 0
  | depth, rootDiameter, parent :: _, .cons _ _ _ tail =>
      geometricMovement parent.edge.segment parent.edge.left.parameter
          parent.edge.request.endpoint.parameter *
        (2 * (parent.model.localAllowance +
          16 * localModelErrorBound differential parent.edge.segment
            rootDiameter depth parent.edge.left.parameter
              parent.edge.request.endpoint.parameter)) +
        tail.baseComparisonSum

/-- Sum original parent movements times thirty-two times the corresponding child model-error bound. -/
@[expose] def refinementErrorSum {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus} :
    forall {depth : Nat} {rootDiameter : Fraction.Rational}
      {parents : List (CenteredEdge curve differential)},
      SynchronizedDirectBlockRefinement depth rootDiameter parents ->
        Fraction.Rational
  | _, _, [], .nil => 0
  | depth, rootDiameter, parent :: _, .cons _ _ _ tail =>
      geometricMovement parent.edge.segment parent.edge.left.parameter
          parent.edge.request.endpoint.parameter *
        (32 * localModelErrorBound differential parent.edge.segment
          rootDiameter depth parent.edge.left.parameter
            parent.edge.request.endpoint.parameter) +
        tail.refinementErrorSum

open Purelib.Integration.Polynomial.Gaussian.Path in
/-- The base comparison sum equals twice the original parents' total weighted allowance plus the refinement error sum.
-/
theorem baseComparisonSum_eq {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus} :
    forall {depth : Nat} {rootDiameter : Fraction.Rational}
      {parents : List (CenteredEdge curve differential)}
      (blocks : SynchronizedDirectBlockRefinement depth rootDiameter parents),
      blocks.baseComparisonSum =
        2 * (Basic.PathModel.mk
          (parents.map
            PreparedSubdivisionModelCore.CenteredEdge.model)).totalWeightedAllowance +
          blocks.refinementErrorSum
  | _, _, [], .nil => by
      simp only [baseComparisonSum, refinementErrorSum, List.map_nil,
        Basic.PathModel.totalWeightedAllowance_eq_foldr,
        List.foldr_nil, Fraction.Field.mul_zero_direct]
      ring1
  | _, _, parent :: _, .cons _ _ _ tail => by
      simp only [baseComparisonSum, refinementErrorSum, List.map_cons,
        Basic.PathModel.totalWeightedAllowance_eq_foldr,
        List.foldr_cons]
      rw [baseComparisonSum_eq tail,
        centeredEdge_weightedAllowance_eq_geometric]
      simp only [Basic.PathModel.totalWeightedAllowance_eq_foldr]
      ring1

open Purelib.Approximation.Rational in
/-- Scaling the leaf comparison sum by the square of the dyadic count gives the base comparison sum.

The square of the common dyadic count cancels the quarter-radius factor in
each retained parent contribution, leaving the original comparison weights. -/
theorem scaledLeafComparisonSum_eq {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus} :
    forall {depth : Nat} {rootDiameter : Fraction.Rational}
      {parents : List (CenteredEdge curve differential)}
      (blocks : SynchronizedDirectBlockRefinement depth rootDiameter parents),
      ((2 ^ depth : Nat) : Fraction.Rational) *
          (((2 ^ depth : Nat) : Fraction.Rational) * blocks.leafComparisonSum) =
        blocks.baseComparisonSum
  | _, _, [], .nil => by
      change _ * (_ * 0) = 0
      ring1
  | depth, rootDiameter, parent :: _, .cons _ _ _ tail => by
      simp only [leafComparisonSum, baseComparisonSum]
      calc
        ((2 ^ depth : Nat) : Fraction.Rational) *
            (((2 ^ depth : Nat) : Fraction.Rational) *
              (quarterRadius
                    (geometricMovement parent.edge.segment
                      parent.edge.left.parameter
                      parent.edge.request.endpoint.parameter) depth *
                  (2 * (parent.model.localAllowance +
                    16 * localModelErrorBound differential parent.edge.segment
                      rootDiameter depth parent.edge.left.parameter
                        parent.edge.request.endpoint.parameter)) +
                tail.leafComparisonSum)) =
          (((2 ^ depth : Nat) : Fraction.Rational) *
              (((2 ^ depth : Nat) : Fraction.Rational) *
                quarterRadius
                  (geometricMovement parent.edge.segment
                    parent.edge.left.parameter
                    parent.edge.request.endpoint.parameter) depth)) *
              (2 * (parent.model.localAllowance +
                16 * localModelErrorBound differential parent.edge.segment
                  rootDiameter depth parent.edge.left.parameter
                    parent.edge.request.endpoint.parameter)) +
            ((2 ^ depth : Nat) : Fraction.Rational) *
              (((2 ^ depth : Nat) : Fraction.Rational) *
                tail.leafComparisonSum) := by
          ring1
        _ = geometricMovement parent.edge.segment parent.edge.left.parameter
              parent.edge.request.endpoint.parameter *
              (2 * (parent.model.localAllowance +
                16 * localModelErrorBound differential parent.edge.segment
                  rootDiameter depth parent.edge.left.parameter
                    parent.edge.request.endpoint.parameter)) +
            tail.baseComparisonSum := by
          rw [DirectParentBlock.dyadicCountSquare_mul_quarterRadius,
            scaledLeafComparisonSum_eq tail]

/-- The synchronized comparison list has one cell per retained child: parent count times the common dyadic count.

Every original child contributes one comparison cell against its own parent.
The count follows those same cached child blocks and the common dyadic depth. -/
theorem comparisonCells_length {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus} :
    forall {depth : Nat} {rootDiameter : Fraction.Rational}
      {parents : List (CenteredEdge curve differential)}
      (blocks : SynchronizedDirectBlockRefinement depth rootDiameter parents),
      blocks.comparisonCells.length = parents.length * 2 ^ depth
  | _, _, [], .nil => by
      change 0 = 0 * _
      exact (Nat.zero_mul _).symm
  | depth, _, _ :: remaining, .cons block depth_eq _ tail => by
      rewrite [comparisonCells, Append.length_append, Map.length_map, block.childCount, depth_eq,
        comparisonCells_length tail]
      change 2 ^ depth + remaining.length * 2 ^ depth = (remaining.length + 1) * 2 ^ depth
      rewrite [Nat.succ_mul]
      exact Nat.add_comm _ _

open Purelib.Approximation.Rational in
open Purelib.Integration.Polynomial.Gaussian.Path in
/-- The total weighted comparison allowance is bounded by the dyadic count times the leaf comparison sum. -/
theorem totalComparisonWeightedAllowance_le {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus} :
    forall {depth : Nat} {rootDiameter : Fraction.Rational}
      {parents : List (CenteredEdge curve differential)}
      (blocks : SynchronizedDirectBlockRefinement depth rootDiameter parents),
      (Basic.PathModel.mk
        blocks.comparisonCells).totalWeightedAllowance <=
        ((2 ^ depth : Nat) : Fraction.Rational) * blocks.leafComparisonSum
  | _, _, [], .nil => by
      simp only [comparisonCells, leafComparisonSum,
        Basic.PathModel.totalWeightedAllowance_eq_foldr,
        List.foldr_nil, Fraction.Field.mul_zero_direct]
      exact le_rfl
  | depth, rootDiameter, parent :: _,
      .cons block depth_eq rootDiameter_eq tail => by
      have headBound := totalComparisonAllowance_le_of_childBounds parent
        (quarterRadius
          (geometricMovement parent.edge.segment parent.edge.left.parameter
            parent.edge.request.endpoint.parameter) block.depth)
        (localModelErrorBound differential parent.edge.segment
          block.rootDiameter block.depth parent.edge.left.parameter
            parent.edge.request.endpoint.parameter)
        block.children block.movements block.errors
      rw [block.childCount, depth_eq, rootDiameter_eq] at headBound
      have normalizedHead :
          (Basic.PathModel.mk
            (block.children.map
              (Basic.PathModel.comparisonCell
                parent.model ∘
                PreparedSubdivisionModelCore.CenteredEdge.model))).totalWeightedAllowance <=
            ((2 ^ depth : Nat) : Fraction.Rational) *
              (quarterRadius
                (geometricMovement parent.edge.segment
                  parent.edge.left.parameter
                  parent.edge.request.endpoint.parameter) depth *
                (2 * (parent.model.localAllowance +
                  16 * localModelErrorBound differential parent.edge.segment
                    rootDiameter depth parent.edge.left.parameter
                      parent.edge.request.endpoint.parameter))) := by
        simpa only [Function.comp_def] using headBound
      have tailBound := totalComparisonWeightedAllowance_le tail
      simp only [comparisonCells, leafComparisonSum]
      rw [totalWeightedAllowance_append]
      calc
        (Basic.PathModel.mk
              (block.children.map
                (Basic.PathModel.comparisonCell
                  parent.model ∘
                  PreparedSubdivisionModelCore.CenteredEdge.model))).totalWeightedAllowance +
            (Basic.PathModel.mk
              tail.comparisonCells).totalWeightedAllowance <=
          ((2 ^ depth : Nat) : Fraction.Rational) *
                (quarterRadius
                  (geometricMovement parent.edge.segment
                    parent.edge.left.parameter
                    parent.edge.request.endpoint.parameter) depth *
                  (2 * (parent.model.localAllowance +
                    16 * localModelErrorBound differential parent.edge.segment
                      rootDiameter depth parent.edge.left.parameter
                        parent.edge.request.endpoint.parameter))) +
            ((2 ^ depth : Nat) : Fraction.Rational) * tail.leafComparisonSum :=
          add_le_add normalizedHead tailBound
        _ = ((2 ^ depth : Nat) : Fraction.Rational) *
            (quarterRadius
                (geometricMovement parent.edge.segment
                  parent.edge.left.parameter
                  parent.edge.request.endpoint.parameter) depth *
                (2 * (parent.model.localAllowance +
                  16 * localModelErrorBound differential parent.edge.segment
                    rootDiameter depth parent.edge.left.parameter
                      parent.edge.request.endpoint.parameter)) +
              tail.leafComparisonSum) := by
          ring1

/-- Natural-number casts into the rational coordinate field are nonnegative. -/
private theorem coordinateNatCast_nonnegative (value : Nat) :
    (0 : Fraction.Rational) <= (value : Fraction.Rational) := by
  induction value with
  | zero => exact le_rfl
  | succ value inductionHypothesis =>
      rw [Nat.cast_succ]
      exact add_nonneg inductionHypothesis (by decide)

open Purelib.Integration.Polynomial.Gaussian.Path in
/-- The compatible refinement comparison allowance is bounded by the original parent count times its base comparison
sum. -/
theorem comparisonAllowance_le {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus}
    {depth : Nat} {rootDiameter : Fraction.Rational}
    {parents : List (CenteredEdge curve differential)}
    (blocks : SynchronizedDirectBlockRefinement depth rootDiameter parents) :
    (PathModel.CompatibleConstantPathRefinement.comparisonAllowance blocks.toCompatible) <=
      (parents.length : Fraction.Rational) * blocks.baseComparisonSum := by
  unfold PathModel.CompatibleConstantPathRefinement.comparisonAllowance
    Basic.PathModel.aggregateAllowance
  rw [blocks.toCompatible_comparisonCells, blocks.comparisonCells_length]
  have totalBound := blocks.totalComparisonWeightedAllowance_le
  have countNonnegative :
      (0 : Fraction.Rational) <=
        ((parents.length * 2 ^ depth : Nat) : Fraction.Rational) :=
    coordinateNatCast_nonnegative _
  have scaled :=
    Arithmetic.mul_le_mul_of_nonneg_left_direct totalBound
      countNonnegative
  calc
    ((parents.length * 2 ^ depth : Nat) : Fraction.Rational) *
          (Basic.PathModel.mk
            blocks.comparisonCells).totalWeightedAllowance <=
        ((parents.length * 2 ^ depth : Nat) : Fraction.Rational) *
          (((2 ^ depth : Nat) : Fraction.Rational) *
            blocks.leafComparisonSum) := scaled
    _ = (parents.length : Fraction.Rational) *
        (((2 ^ depth : Nat) : Fraction.Rational) *
          (((2 ^ depth : Nat) : Fraction.Rational) * blocks.leafComparisonSum)) := by
      rw [Algebra.NatCast.mul]
      ring1
    _ = (parents.length : Fraction.Rational) * blocks.baseComparisonSum := by
      rw [blocks.scaledLeafComparisonSum_eq]

open Purelib.Approximation.Rational in
/-- Sum one quarter-scale child-allowance contribution per original parent block.

Each contribution uses sixteen times the local model-error bound at the synchronized diameter and depth. -/
@[expose] def leafChildAllowanceSum {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus} :
    forall {depth : Nat} {rootDiameter : Fraction.Rational}
      {parents : List (CenteredEdge curve differential)},
      SynchronizedDirectBlockRefinement depth rootDiameter parents ->
        Fraction.Rational
  | _, _, [], .nil => 0
  | depth, rootDiameter, parent :: _, .cons _ _ _ tail =>
      quarterRadius
          (geometricMovement parent.edge.segment parent.edge.left.parameter
            parent.edge.request.endpoint.parameter) depth *
        (16 * localModelErrorBound differential parent.edge.segment
          rootDiameter depth parent.edge.left.parameter
            parent.edge.request.endpoint.parameter) +
        tail.leafChildAllowanceSum

/-- Sum original parent movements times sixteen times their synchronized local model-error bounds. -/
@[expose] def baseChildAllowanceSum {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus} :
    forall {depth : Nat} {rootDiameter : Fraction.Rational}
      {parents : List (CenteredEdge curve differential)},
      SynchronizedDirectBlockRefinement depth rootDiameter parents ->
        Fraction.Rational
  | _, _, [], .nil => 0
  | depth, rootDiameter, parent :: _, .cons _ _ _ tail =>
      geometricMovement parent.edge.segment parent.edge.left.parameter
          parent.edge.request.endpoint.parameter *
        (16 * localModelErrorBound differential parent.edge.segment
          rootDiameter depth parent.edge.left.parameter
            parent.edge.request.endpoint.parameter) +
        tail.baseChildAllowanceSum

open Purelib.Approximation.Rational in
/-- The square of the dyadic count converts the leaf child-allowance sum into the base sum.

The cancellation uses the same common depth in every cached child block.
The remaining summands retain their original parent movement and error bound. -/
theorem scaledLeafChildAllowanceSum_eq {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus} :
    forall {depth : Nat} {rootDiameter : Fraction.Rational}
      {parents : List (CenteredEdge curve differential)}
      (blocks : SynchronizedDirectBlockRefinement depth rootDiameter parents),
      ((2 ^ depth : Nat) : Fraction.Rational) *
          (((2 ^ depth : Nat) : Fraction.Rational) * blocks.leafChildAllowanceSum) =
        blocks.baseChildAllowanceSum
  | _, _, [], .nil => by
      change _ * (_ * 0) = 0
      ring1
  | depth, rootDiameter, parent :: _, .cons _ _ _ tail => by
      simp only [leafChildAllowanceSum, baseChildAllowanceSum]
      calc
        ((2 ^ depth : Nat) : Fraction.Rational) *
            (((2 ^ depth : Nat) : Fraction.Rational) *
              (quarterRadius
                    (geometricMovement parent.edge.segment
                      parent.edge.left.parameter
                        parent.edge.request.endpoint.parameter) depth *
                  (16 * localModelErrorBound differential parent.edge.segment
                    rootDiameter depth parent.edge.left.parameter
                      parent.edge.request.endpoint.parameter) +
                tail.leafChildAllowanceSum)) =
          (((2 ^ depth : Nat) : Fraction.Rational) *
              (((2 ^ depth : Nat) : Fraction.Rational) *
                quarterRadius
                  (geometricMovement parent.edge.segment
                    parent.edge.left.parameter
                      parent.edge.request.endpoint.parameter) depth)) *
              (16 * localModelErrorBound differential parent.edge.segment
                rootDiameter depth parent.edge.left.parameter
                  parent.edge.request.endpoint.parameter) +
            ((2 ^ depth : Nat) : Fraction.Rational) *
              (((2 ^ depth : Nat) : Fraction.Rational) *
                tail.leafChildAllowanceSum) := by
          ring1
        _ = geometricMovement parent.edge.segment parent.edge.left.parameter
              parent.edge.request.endpoint.parameter *
              (16 * localModelErrorBound differential parent.edge.segment
                rootDiameter depth parent.edge.left.parameter
                  parent.edge.request.endpoint.parameter) +
            tail.baseChildAllowanceSum := by
          rw [DirectParentBlock.dyadicCountSquare_mul_quarterRadius,
            scaledLeafChildAllowanceSum_eq tail]

/-- The synchronized model list has parent count times the common dyadic count entries. -/
theorem models_length {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus}
    {depth : Nat} {rootDiameter : Fraction.Rational}
    {parents : List (CenteredEdge curve differential)}
    (blocks : SynchronizedDirectBlockRefinement depth rootDiameter parents) :
    blocks.models.length = parents.length * 2 ^ depth := by
  rw [blocks.models_eq_children_map, Map.length_map,
    blocks.children_length]

open Purelib.Approximation.Rational in
open Purelib.Integration.Polynomial.Gaussian.Path in
/-- The child models' total weighted allowance is bounded by the dyadic count times the leaf child-allowance sum. -/
theorem totalModelWeightedAllowance_le {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus} :
    forall {depth : Nat} {rootDiameter : Fraction.Rational}
      {parents : List (CenteredEdge curve differential)}
      (blocks : SynchronizedDirectBlockRefinement depth rootDiameter parents),
      (Basic.PathModel.mk
        blocks.models).totalWeightedAllowance <=
        ((2 ^ depth : Nat) : Fraction.Rational) * blocks.leafChildAllowanceSum
  | _, _, [], .nil => by
      simp only [models, leafChildAllowanceSum,
        Basic.PathModel.totalWeightedAllowance_eq_foldr,
        List.foldr_nil, Fraction.Field.mul_zero_direct]
      exact le_rfl
  | depth, rootDiameter, parent :: _,
      .cons block depth_eq rootDiameter_eq tail => by
      have headBound := totalWeightedAllowance_le_of_childBounds
        (quarterRadius
          (geometricMovement parent.edge.segment parent.edge.left.parameter
            parent.edge.request.endpoint.parameter) block.depth)
        (localModelErrorBound differential parent.edge.segment
          block.rootDiameter block.depth parent.edge.left.parameter
            parent.edge.request.endpoint.parameter)
        block.children block.movements block.errors
      rw [block.childCount, depth_eq, rootDiameter_eq] at headBound
      have tailBound := totalModelWeightedAllowance_le tail
      simp only [models, leafChildAllowanceSum]
      rw [totalWeightedAllowance_append]
      calc
        (Basic.PathModel.mk
              (block.children.map
                PreparedSubdivisionModelCore.CenteredEdge.model)).totalWeightedAllowance +
            (Basic.PathModel.mk
              tail.models).totalWeightedAllowance <=
          ((2 ^ depth : Nat) : Fraction.Rational) *
                (quarterRadius
                  (geometricMovement parent.edge.segment
                    parent.edge.left.parameter
                      parent.edge.request.endpoint.parameter) depth *
                  (16 * localModelErrorBound differential parent.edge.segment
                    rootDiameter depth parent.edge.left.parameter
                      parent.edge.request.endpoint.parameter)) +
            ((2 ^ depth : Nat) : Fraction.Rational) *
              tail.leafChildAllowanceSum :=
          add_le_add headBound tailBound
        _ = ((2 ^ depth : Nat) : Fraction.Rational) *
            (quarterRadius
                (geometricMovement parent.edge.segment
                  parent.edge.left.parameter
                    parent.edge.request.endpoint.parameter) depth *
                (16 * localModelErrorBound differential parent.edge.segment
                  rootDiameter depth parent.edge.left.parameter
                    parent.edge.request.endpoint.parameter) +
              tail.leafChildAllowanceSum) := by
          ring1

open Purelib.Integration.Polynomial.Gaussian.Path in
/-- The child models' aggregate allowance is bounded by the original parent count times the base child-allowance sum. -/
theorem modelAllowance_le_baseChildAllowance {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus}
    {depth : Nat} {rootDiameter : Fraction.Rational}
    {parents : List (CenteredEdge curve differential)}
    (blocks : SynchronizedDirectBlockRefinement depth rootDiameter parents) :
    (Basic.PathModel.mk
      blocks.models).aggregateAllowance <=
      (parents.length : Fraction.Rational) * blocks.baseChildAllowanceSum := by
  unfold Basic.PathModel.aggregateAllowance
  rw [blocks.models_length]
  have totalBound := blocks.totalModelWeightedAllowance_le
  have countNonnegative :
      (0 : Fraction.Rational) <=
        ((parents.length * 2 ^ depth : Nat) : Fraction.Rational) :=
    coordinateNatCast_nonnegative _
  have scaled :=
    Arithmetic.mul_le_mul_of_nonneg_left_direct totalBound
      countNonnegative
  calc
    ((parents.length * 2 ^ depth : Nat) : Fraction.Rational) *
          (Basic.PathModel.mk
            blocks.models).totalWeightedAllowance <=
        ((parents.length * 2 ^ depth : Nat) : Fraction.Rational) *
          (((2 ^ depth : Nat) : Fraction.Rational) *
            blocks.leafChildAllowanceSum) := scaled
    _ = (parents.length : Fraction.Rational) *
        (((2 ^ depth : Nat) : Fraction.Rational) *
          (((2 ^ depth : Nat) : Fraction.Rational) *
            blocks.leafChildAllowanceSum)) := by
      rw [Algebra.NatCast.mul]
      ring1
    _ = (parents.length : Fraction.Rational) * blocks.baseChildAllowanceSum := by
      rw [blocks.scaledLeafChildAllowanceSum_eq]

/-- Twice the base child-allowance sum equals the refinement error sum. -/
private theorem twice_baseChildAllowanceSum {genus : Nat} {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus} {depth : Nat} {rootDiameter : Fraction.Rational}
    {parents : List (CenteredEdge curve differential)}
    (blocks : SynchronizedDirectBlockRefinement depth rootDiameter parents) :
    2 * blocks.baseChildAllowanceSum = blocks.refinementErrorSum := by
  induction blocks with
  | nil =>
      change (2 : Fraction.Rational) * 0 = 0
      exact Fraction.Field.mul_zero_direct _
  | cons block depthEq diameterEq tail ih =>
      simp only [baseChildAllowanceSum, refinementErrorSum, mul_add]
      rw [ih]
      ring1

open Purelib.Integration.Polynomial.Gaussian.Path in
/-- Twice the child models' aggregate allowance is bounded by the parent count times the refinement error sum. -/
theorem twice_modelAllowance_le_refinementError {genus : Nat}
    {curve : Basic.HyperellipticCurve genus} {differential : Basic.Differential genus}
    {depth : Nat} {rootDiameter : Fraction.Rational}
    {parents : List (CenteredEdge curve differential)}
    (blocks : SynchronizedDirectBlockRefinement depth rootDiameter parents) :
    2 * (Basic.PathModel.mk blocks.models).aggregateAllowance ≤
      (parents.length : Fraction.Rational) * blocks.refinementErrorSum := by
  calc
    2 * (Basic.PathModel.mk blocks.models).aggregateAllowance ≤
        2 * ((parents.length : Fraction.Rational) * blocks.baseChildAllowanceSum) :=
      Arithmetic.mul_le_mul_of_nonneg_left_direct
        blocks.modelAllowance_le_baseChildAllowance (by decide)
    _ = (parents.length : Fraction.Rational) * blocks.refinementErrorSum := by
      rw [← blocks.twice_baseChildAllowanceSum]
      ring1

end SynchronizedDirectBlockRefinement

/-! ## Accuracy-selected synchronized refinements -/

/-- The sum of parent movement factors times sixty-four times their point and root error coefficients.

This retained-parent expression collects the coefficient of a common positive accuracy in the refinement-error estimate.
-/
@[expose] def refinementCoefficientSum {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    (differential : Basic.Differential genus) :
    List (CenteredEdge curve differential) -> Fraction.Rational
  | [] => 0
  | parent :: remaining =>
      geometricMovement parent.edge.segment parent.edge.left.parameter
          parent.edge.request.endpoint.parameter *
        (64 *
          (PreparedConstantModels.PreparedEdge.pointErrorCoefficient
              differential parent.edge.segment +
            PreparedConstantModels.PreparedEdge.rootErrorCoefficient
              differential parent.edge.segment)) +
        refinementCoefficientSum differential remaining

open Purelib.Data.Gaussian in
/-- The sum of refinement coefficients of the original parent list is nonnegative. -/
theorem refinementCoefficientSum_nonnegative {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    (differential : Basic.Differential genus) :
    forall (parents : List (CenteredEdge curve differential)),
      0 <= refinementCoefficientSum differential parents
  | [] => le_rfl
  | parent :: remaining => by
      unfold refinementCoefficientSum
      have movementNonnegative :
          0 <= geometricMovement parent.edge.segment
            parent.edge.left.parameter
              parent.edge.request.endpoint.parameter := by
        unfold geometricMovement
        exact Norm.Basic.normSq_nonneg _
      have pointCoefficientNonnegative :=
        PreparedConstantModels.PreparedEdge.pointErrorCoefficient_nonnegative
          differential parent.edge.segment
      have rootCoefficientNonnegative :=
        PreparedConstantModels.PreparedEdge.rootErrorCoefficient_nonnegative
          differential parent.edge.segment
      have coefficientNonnegative := add_nonneg pointCoefficientNonnegative
        rootCoefficientNonnegative
      have sixtyFourNonnegative : (0 : Fraction.Rational) <= 64 := by
        calc
          (0 : Fraction.Rational) <= 8 * 8 :=
            Arithmetic.mul_nonneg_direct (by decide) (by decide)
          _ = 64 := by ring1
      have scaledCoefficientNonnegative :=
        Arithmetic.mul_nonneg_direct
          sixtyFourNonnegative coefficientNonnegative
      have headNonnegative :=
        Arithmetic.mul_nonneg_direct movementNonnegative
          scaledCoefficientNonnegative
      exact add_nonneg headNonnegative
        (refinementCoefficientSum_nonnegative differential remaining)

/-- Natural-number casts into the rational coordinate field are nonnegative. -/
private theorem coordinateNatCast_nonnegative (value : Nat) :
    (0 : Fraction.Rational) <= (value : Fraction.Rational) := by
  induction value with
  | zero => exact le_rfl
  | succ value inductionHypothesis =>
      rw [Nat.cast_succ]
      exact add_nonneg inductionHypothesis (by decide)

/-- The original parent count times the sum of refinement coefficients. -/
@[expose] def aggregateRefinementCoefficient {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    (differential : Basic.Differential genus)
    (parents : List (CenteredEdge curve differential)) : Fraction.Rational :=
  (parents.length : Fraction.Rational) *
    refinementCoefficientSum differential parents

/-- The aggregate refinement coefficient is nonnegative. -/
theorem aggregateRefinementCoefficient_nonnegative {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    (differential : Basic.Differential genus)
    (parents : List (CenteredEdge curve differential)) :
    0 <= aggregateRefinementCoefficient differential parents := by
  unfold aggregateRefinementCoefficient
  exact Arithmetic.mul_nonneg_direct
    (coordinateNatCast_nonnegative parents.length)
    (refinementCoefficientSum_nonnegative differential parents)

open Purelib.Approximation.Rational in
/-- The maximum first quarter-scale index below the requested accuracy across the original parents.

Each search begins at zero and uses that parent's full interval movement; an empty parent list returns zero. -/
@[expose] def commonAccuracyDepth {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus}
    (accuracy : Fraction.Rational) :
    List (CenteredEdge curve differential) -> Nat
  | [] => 0
  | parent :: remaining =>
      max
        (Geometric.Search.firstQuarterBelow
          (geometricMovement parent.edge.segment parent.edge.left.parameter
            parent.edge.request.endpoint.parameter) 0 accuracy)
        (commonAccuracyDepth accuracy remaining)

/-- Changing the differential preserves the common geometric accuracy depth. -/
@[simp] theorem commonAccuracyDepth_map_recast {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {source : Basic.Differential genus}
    (target : Basic.Differential genus) (accuracy : Fraction.Rational) :
    forall (parents : List (CenteredEdge curve source)),
      commonAccuracyDepth accuracy
          (parents.map (recastCenteredEdge target)) =
        commonAccuracyDepth accuracy parents
  | [] => rfl
  | _ :: remaining => by
      simp only [List.map, commonAccuracyDepth,
        commonAccuracyDepth_map_recast target accuracy remaining,
        recastCenteredEdge_segment, recastCenteredEdge_request,
        recastCenteredEdge_left]
      rfl

/-- Sum aggregate refinement coefficients over the supplied target differentials.

Each coefficient is computed on the original parent edges recast to that differential, retaining their geometry and root
owners. -/
@[expose] def differentialRefinementCoefficient {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {source : Basic.Differential genus}
    (parents : List (CenteredEdge curve source)) :
    List (Basic.Differential genus) -> Fraction.Rational
  | [] => 0
  | target :: remaining =>
      aggregateRefinementCoefficient target
          (parents.map (recastCenteredEdge target)) +
        differentialRefinementCoefficient parents remaining

/-- The sum of target-differential refinement coefficients is nonnegative. -/
theorem differentialRefinementCoefficient_nonnegative {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {source : Basic.Differential genus}
    (parents : List (CenteredEdge curve source)) :
    forall (targets : List (Basic.Differential genus)),
      0 <= differentialRefinementCoefficient parents targets
  | [] => le_rfl
  | target :: remaining =>
      add_nonneg
        (aggregateRefinementCoefficient_nonnegative target
          (parents.map (recastCenteredEdge target)))
        (differentialRefinementCoefficient_nonnegative parents remaining)

/-- A listed target differential's aggregate coefficient is bounded by the full target-list coefficient sum. -/
theorem aggregateRefinementCoefficient_leDifferential {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {source : Basic.Differential genus}
    (parents : List (CenteredEdge curve source))
    (target : Basic.Differential genus) :
    forall (targets : List (Basic.Differential genus)), target ∈ targets ->
      aggregateRefinementCoefficient target
          (parents.map (recastCenteredEdge target)) <=
        differentialRefinementCoefficient parents targets
  | [], member => by cases member
  | head :: remaining, member => by
      rcases Membership.mem_cons.mp member with equal | member
      · subst head
        exact le_add_of_nonneg_right
          (differentialRefinementCoefficient_nonnegative parents remaining)
      · exact
          (aggregateRefinementCoefficient_leDifferential parents target
              remaining member).trans
            (le_add_of_nonneg_left
              (aggregateRefinementCoefficient_nonnegative head
                (parents.map (recastCenteredEdge head))))

/-- Divide the target error budget by one plus the sum of target-differential coefficients.

The common accuracy uses the same original parents for every recast differential; the extra one makes the denominator
positive. -/
@[expose] def differentialRefinementAccuracy {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {source : Basic.Differential genus}
    (parents : List (CenteredEdge curve source))
    (targets : List (Basic.Differential genus)) (target : Fraction.Rational) : Fraction.Rational :=
  target / (differentialRefinementCoefficient parents targets + 1)

/-- A positive target budget gives a positive common differential-refinement accuracy.

The coefficient sum is nonnegative, so adding one makes its denominator
strictly positive. Dividing the positive target by that denominator preserves positivity. -/
theorem differentialRefinementAccuracy_positive {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {source : Basic.Differential genus}
    (parents : List (CenteredEdge curve source))
    (targets : List (Basic.Differential genus))
    {target : Fraction.Rational} (targetPositive : 0 < target) :
    0 < differentialRefinementAccuracy parents targets target := by
  unfold differentialRefinementAccuracy
  exact Field.div_pos_direct targetPositive
    (Arithmetic.add_pos_of_nonneg_of_pos_direct
      (differentialRefinementCoefficient_nonnegative parents targets)
      (by decide))

/-- The common accuracy pays the aggregate coefficient of every listed target differential.

Membership supplies the original target coefficient bound. Multiplication
by the same positive common accuracy and exact division cancellation pay
that coefficient from the displayed target budget. -/
theorem differentialRefinementAccuracy_mul_coefficient_le
    {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {source : Basic.Differential genus}
    (parents : List (CenteredEdge curve source))
    (targets : List (Basic.Differential genus))
    (differential : Basic.Differential genus) (member : differential ∈ targets)
    {target : Fraction.Rational} (targetPositive : 0 < target) :
    differentialRefinementAccuracy parents targets target *
        aggregateRefinementCoefficient differential
          (parents.map (recastCenteredEdge differential)) <= target := by
  let coefficient := differentialRefinementCoefficient parents targets
  have coefficientNonnegative : 0 <= coefficient :=
    differentialRefinementCoefficient_nonnegative parents targets
  have denominatorPositive : 0 < coefficient + 1 :=
    Arithmetic.add_pos_of_nonneg_of_pos_direct coefficientNonnegative (by decide)
  have memberCoefficientLe :
      aggregateRefinementCoefficient differential
          (parents.map (recastCenteredEdge differential)) <= coefficient :=
    aggregateRefinementCoefficient_leDifferential parents differential
      targets member
  have coefficientLe : coefficient <= coefficient + 1 :=
    le_add_of_nonneg_right (by decide)
  have accuracyNonnegative :
      0 <= differentialRefinementAccuracy parents targets target :=
    (differentialRefinementAccuracy_positive parents targets
      targetPositive).le
  calc
    differentialRefinementAccuracy parents targets target *
          aggregateRefinementCoefficient differential
            (parents.map (recastCenteredEdge differential)) <=
        differentialRefinementAccuracy parents targets target *
          coefficient :=
      Arithmetic.mul_le_mul_of_nonneg_left_direct
        memberCoefficientLe accuracyNonnegative
    _ <= differentialRefinementAccuracy parents targets target *
          (coefficient + 1) :=
      Arithmetic.mul_le_mul_of_nonneg_left_direct coefficientLe
        accuracyNonnegative
    _ = target := by
      unfold differentialRefinementAccuracy
      change (target / (coefficient + 1)) * (coefficient + 1) = target
      exact Fraction.Field.div_mul_cancel_of_ne target
        (coefficient + 1) (ne_of_gt denominatorPositive)

open Purelib.Approximation.Rational in
/-- The first parent's geometric accuracy depth is bounded by the common maximum. -/
private theorem headAccuracyDepth_le_common {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus}
    (accuracy : Fraction.Rational) (parent : CenteredEdge curve differential)
    (remaining : List (CenteredEdge curve differential)) :
    Geometric.Search.firstQuarterBelow
        (geometricMovement parent.edge.segment parent.edge.left.parameter
          parent.edge.request.endpoint.parameter) 0 accuracy <=
      commonAccuracyDepth accuracy (parent :: remaining) :=
  Data.Nat.Order.le_max_left _ _

/-- The remaining parents' common accuracy depth is bounded by that of the full list. -/
private theorem tailAccuracyDepth_le_common {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus}
    (accuracy : Fraction.Rational) (parent : CenteredEdge curve differential)
    (remaining : List (CenteredEdge curve differential)) :
    commonAccuracyDepth accuracy remaining <=
      commonAccuracyDepth accuracy (parent :: remaining) :=
  Data.Nat.Order.le_max_right _ _

open Purelib.Approximation.Rational in
open Purelib.Data.Gaussian in
/-- A depth beyond the common accuracy depth bounds the first parent's quarter-scale movement by the positive accuracy.
-/
private theorem quarterRadius_le_accuracy_of_commonDepth {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus}
    (accuracy : Fraction.Rational) (accuracyPositive : 0 < accuracy)
    (parent : CenteredEdge curve differential)
    (remaining : List (CenteredEdge curve differential))
    (depth : Nat)
    (enough : commonAccuracyDepth accuracy (parent :: remaining) <= depth) :
    quarterRadius
        (geometricMovement parent.edge.segment parent.edge.left.parameter
          parent.edge.request.endpoint.parameter) depth <= accuracy := by
  let first := Geometric.Search.firstQuarterBelow
    (geometricMovement parent.edge.segment parent.edge.left.parameter
      parent.edge.request.endpoint.parameter) 0 accuracy
  have firstEnough : first <= depth :=
    (headAccuracyDepth_le_common accuracy parent remaining).trans enough
  have movementNonnegative :
      0 <= geometricMovement parent.edge.segment parent.edge.left.parameter
        parent.edge.request.endpoint.parameter := by
    unfold geometricMovement
    exact Norm.Basic.normSq_nonneg _
  have laterLe := quarterRadius_antitone
    movementNonnegative firstEnough
  have firstBelow := Geometric.Search.firstQuarterBelow_accurate
    (geometricMovement parent.edge.segment parent.edge.left.parameter
      parent.edge.request.endpoint.parameter)
    movementNonnegative 0 accuracy accuracyPositive
  exact (laterLe.trans_lt firstBelow).le

section

-- Keep rational addition folded while elaborating the indexed parent recursion.
attribute [local irreducible] Purelib.Data.Rat.Fraction.add

/-- Build synchronized direct parent blocks at a supplied sufficient common depth.

The original proper parent intervals and positive diameter are retained; each parent receives its own checked block at
the exact shared indices. -/
@[expose] def synchronizedDirectBlockRefinementAtDepth {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus}
    (rootDiameter : Fraction.Rational) (rootDiameterPositive : 0 < rootDiameter)
    (depth : Nat) :
    (parents : List (CenteredEdge curve differential)) ->
    PreparedDyadicRefinements.AllParentsProper parents ->
    commonSufficientDepth rootDiameter parents <= depth ->
      SynchronizedDirectBlockRefinement depth rootDiameter parents
  | [], _proper, _enough => .nil
  | parent :: remaining, proper, enough => by
      have headEnough :=
        (headSufficientDepth_le_common parent remaining rootDiameter).trans
          enough
      have tailEnough :=
        (tailSufficientDepth_le_common parent remaining rootDiameter).trans
          enough
      let block := directParentBlockAtDepth parent proper.1 rootDiameter
        rootDiameterPositive depth headEnough
      exact .cons block rfl rfl
        (synchronizedDirectBlockRefinementAtDepth rootDiameter
          rootDiameterPositive depth remaining proper.2 tailEnough)

/-- Constructing synchronized children commutes with recasting the differential at the same depth and diameter. -/
theorem synchronizedDirectBlockRefinementAtDepth_children_recast
    {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {source : Basic.Differential genus}
    (target : Basic.Differential genus)
    (rootDiameter : Fraction.Rational) (rootDiameterPositive : 0 < rootDiameter)
    (depth : Nat) :
    forall (parents : List (CenteredEdge curve source))
      (proper : PreparedDyadicRefinements.AllParentsProper parents)
      (sourceEnough : commonSufficientDepth rootDiameter parents <= depth)
      (targetEnough : commonSufficientDepth rootDiameter
        (parents.map (recastCenteredEdge target)) <= depth),
      (synchronizedDirectBlockRefinementAtDepth rootDiameter
          rootDiameterPositive depth
          (parents.map (recastCenteredEdge target))
          (allParentsProper_map_recast proper) targetEnough).children =
        (synchronizedDirectBlockRefinementAtDepth rootDiameter
          rootDiameterPositive depth parents proper sourceEnough).children.map
            (recastCenteredEdge target)
  | [], _proper, _sourceEnough, _targetEnough => rfl
  | parent :: remaining, proper, sourceEnough, targetEnough => by
      simp only [synchronizedDirectBlockRefinementAtDepth, List.map]
      change _ ++ _ = List.map (recastCenteredEdge target) (_ ++ _)
      rewrite (config := {transparency := .default})
        [Map.map_append, directParentBlockAtDepth_children_recast target]
      rw [synchronizedDirectBlockRefinementAtDepth_children_recast target
        rootDiameter rootDiameterPositive depth remaining]

end

/-- Build synchronized blocks for a target differential on the original recast parent list.

The common sufficient-depth equality transports the source depth evidence without changing the geometry or diameter
request. -/
@[expose] def recastSynchronizedDirectBlockRefinementAtDepth {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {source : Basic.Differential genus}
    (target : Basic.Differential genus)
    (rootDiameter : Fraction.Rational) (rootDiameterPositive : 0 < rootDiameter)
    (depth : Nat) (parents : List (CenteredEdge curve source))
    (proper : PreparedDyadicRefinements.AllParentsProper parents)
    (enough : commonSufficientDepth rootDiameter parents <= depth) :
    SynchronizedDirectBlockRefinement depth rootDiameter
      (parents.map (recastCenteredEdge target)) :=
  synchronizedDirectBlockRefinementAtDepth rootDiameter rootDiameterPositive
    depth (parents.map (recastCenteredEdge target))
      (allParentsProper_map_recast proper) (by
        simpa only [commonSufficientDepth_map_recast] using enough)

/-- The recast synchronized construction has exactly the recast original child list. -/
@[simp] theorem recastSynchronizedDirectBlockRefinementAtDepth_children
    {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {source : Basic.Differential genus}
    (target : Basic.Differential genus)
    (rootDiameter : Fraction.Rational) (rootDiameterPositive : 0 < rootDiameter)
    (depth : Nat) (parents : List (CenteredEdge curve source))
    (proper : PreparedDyadicRefinements.AllParentsProper parents)
    (enough : commonSufficientDepth rootDiameter parents <= depth) :
    (recastSynchronizedDirectBlockRefinementAtDepth target rootDiameter
      rootDiameterPositive depth parents proper enough).children =
        (synchronizedDirectBlockRefinementAtDepth rootDiameter
          rootDiameterPositive depth parents proper enough).children.map
            (recastCenteredEdge target) := by
  apply synchronizedDirectBlockRefinementAtDepth_children_recast

/-- Build synchronized direct blocks at the maximum sufficient depth of the original proper parents. -/
@[expose] def synchronizedDirectBlockRefinement {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus}
    (rootDiameter : Fraction.Rational) (rootDiameterPositive : 0 < rootDiameter)
    (parents : List (CenteredEdge curve differential))
    (proper : PreparedDyadicRefinements.AllParentsProper parents) :
    SynchronizedDirectBlockRefinement
      (commonSufficientDepth rootDiameter parents) rootDiameter parents :=
  synchronizedDirectBlockRefinementAtDepth rootDiameter rootDiameterPositive
    (commonSufficientDepth rootDiameter parents) parents proper (le_refl _)

open Purelib.Approximation.Rational in
open Purelib.Data.Gaussian in
open Purelib.Geometry.Rational in
open Purelib.Polynomial in
/-- Bound local model error when quarter-scale movement and requested diameter are both controlled by the same accuracy.

The estimate is twice the accuracy times the sum of the segment's point and root error coefficients. -/
private theorem localModelErrorBound_le_accuracy {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    (differential : Basic.Differential genus)
    {ambient : Box} {start finish : Basic.Canonical}
    (segment : Geometry.ClearPath.ClearSegment curve.polynomial ambient start finish)
    (accuracy : Fraction.Rational)
    (depth : Nat) (left right : Fraction.Rational)
    (movementLe :
      quarterRadius
        (geometricMovement segment left right) depth <= accuracy) :
    localModelErrorBound differential segment accuracy depth left right <=
      (PreparedConstantModels.PreparedEdge.pointErrorCoefficient
          differential segment +
        PreparedConstantModels.PreparedEdge.rootErrorCoefficient
          differential segment) * (2 * accuracy) := by
  unfold localModelErrorBound
  have pointCoefficientNonnegative :=
    PreparedConstantModels.PreparedEdge.pointErrorCoefficient_nonnegative
      differential segment
  have rootCoefficientNonnegative :=
    PreparedConstantModels.PreparedEdge.rootErrorCoefficient_nonnegative
      differential segment
  have accuracyNonnegative : 0 <= accuracy :=
    (quarterRadius_nonneg
      (Norm.Basic.normSq_nonneg _) depth).trans
        movementLe
  have accuracyLeDouble : accuracy <= 2 * accuracy := by
    calc
      accuracy = 1 * accuracy := by ring1
      _ <= 2 * accuracy :=
        Arithmetic.mul_le_mul_of_nonneg_right_direct
          (by decide) accuracyNonnegative
  calc
    PreparedConstantModels.PreparedEdge.pointErrorCoefficient
          differential segment *
          quarterRadius
            (geometricMovement segment left right) depth +
        PreparedConstantModels.PreparedEdge.rootErrorCoefficient
          differential segment * accuracy <=
      PreparedConstantModels.PreparedEdge.pointErrorCoefficient
          differential segment * accuracy +
        PreparedConstantModels.PreparedEdge.rootErrorCoefficient
          differential segment * accuracy :=
      add_le_add
        (Arithmetic.mul_le_mul_of_nonneg_left_direct movementLe
          pointCoefficientNonnegative) le_rfl
    _ = (PreparedConstantModels.PreparedEdge.pointErrorCoefficient
          differential segment +
        PreparedConstantModels.PreparedEdge.rootErrorCoefficient
          differential segment) * accuracy := by
      ring1
    _ <= (PreparedConstantModels.PreparedEdge.pointErrorCoefficient
          differential segment +
        PreparedConstantModels.PreparedEdge.rootErrorCoefficient
          differential segment) * (2 * accuracy) :=
      Arithmetic.mul_le_mul_of_nonneg_left_direct
        accuracyLeDouble (add_nonneg pointCoefficientNonnegative
          rootCoefficientNonnegative)

namespace SynchronizedDirectBlockRefinement

open Purelib.Data.Gaussian in
/-- At a sufficient common accuracy depth, the refinement error sum is bounded by accuracy times the original
coefficient sum. -/
theorem refinementErrorSum_le_accuracy {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus} :
    forall {depth : Nat} {accuracy : Fraction.Rational}
      {parents : List (CenteredEdge curve differential)}
      (blocks : SynchronizedDirectBlockRefinement depth accuracy parents),
      0 < accuracy -> commonAccuracyDepth accuracy parents <= depth ->
      blocks.refinementErrorSum <=
        accuracy * refinementCoefficientSum differential parents
  | _, _, [], .nil, _accuracyPositive, _enough => by
      simp only [refinementErrorSum, refinementCoefficientSum,
        Fraction.Field.mul_zero_direct]
      exact le_rfl
  | depth, accuracy, parent :: remaining,
      .cons _ _ _ tail, accuracyPositive, enough => by
      have movementLe := quarterRadius_le_accuracy_of_commonDepth accuracy
        accuracyPositive parent remaining depth enough
      have localBound := localModelErrorBound_le_accuracy differential
        parent.edge.segment accuracy depth
          parent.edge.left.parameter parent.edge.request.endpoint.parameter
            movementLe
      have thirtyTwoNonnegative : (0 : Fraction.Rational) <= 32 := by
        calc
          (0 : Fraction.Rational) <= 8 * 4 :=
            Arithmetic.mul_nonneg_direct (by decide) (by decide)
          _ = 32 := by ring1
      have scaledLocal :=
        Arithmetic.mul_le_mul_of_nonneg_left_direct localBound
          thirtyTwoNonnegative
      have movementNonnegative :
          0 <= geometricMovement parent.edge.segment
            parent.edge.left.parameter
              parent.edge.request.endpoint.parameter := by
        unfold geometricMovement
        exact Norm.Basic.normSq_nonneg _
      have headBound :=
        Arithmetic.mul_le_mul_of_nonneg_left_direct scaledLocal
          movementNonnegative
      have normalizedHead :
          geometricMovement parent.edge.segment parent.edge.left.parameter
              parent.edge.request.endpoint.parameter *
            (32 * localModelErrorBound differential parent.edge.segment
              accuracy depth parent.edge.left.parameter
                parent.edge.request.endpoint.parameter) <=
          accuracy *
            (geometricMovement parent.edge.segment parent.edge.left.parameter
                parent.edge.request.endpoint.parameter *
              (64 *
                (PreparedConstantModels.PreparedEdge.pointErrorCoefficient
                    differential parent.edge.segment +
                  PreparedConstantModels.PreparedEdge.rootErrorCoefficient
                    differential parent.edge.segment))) := by
        calc
          geometricMovement parent.edge.segment parent.edge.left.parameter
                parent.edge.request.endpoint.parameter *
              (32 * localModelErrorBound differential parent.edge.segment
                accuracy depth parent.edge.left.parameter
                  parent.edge.request.endpoint.parameter) <=
            geometricMovement parent.edge.segment parent.edge.left.parameter
                parent.edge.request.endpoint.parameter *
              (32 *
                ((PreparedConstantModels.PreparedEdge.pointErrorCoefficient
                    differential parent.edge.segment +
                  PreparedConstantModels.PreparedEdge.rootErrorCoefficient
                    differential parent.edge.segment) *
                  (2 * accuracy))) := headBound
          _ = accuracy *
              (geometricMovement parent.edge.segment parent.edge.left.parameter
                  parent.edge.request.endpoint.parameter *
                (64 *
                  (PreparedConstantModels.PreparedEdge.pointErrorCoefficient
                      differential parent.edge.segment +
                    PreparedConstantModels.PreparedEdge.rootErrorCoefficient
                      differential parent.edge.segment))) := by
            ring1
      have tailEnough : commonAccuracyDepth accuracy remaining <= depth :=
        (tailAccuracyDepth_le_common accuracy parent remaining).trans enough
      have tailBound := refinementErrorSum_le_accuracy tail accuracyPositive
        tailEnough
      simp only [refinementErrorSum, refinementCoefficientSum]
      calc
        geometricMovement parent.edge.segment parent.edge.left.parameter
              parent.edge.request.endpoint.parameter *
            (32 * localModelErrorBound differential parent.edge.segment
              accuracy depth parent.edge.left.parameter
                parent.edge.request.endpoint.parameter) +
            tail.refinementErrorSum <=
          accuracy *
              (geometricMovement parent.edge.segment
                  parent.edge.left.parameter
                    parent.edge.request.endpoint.parameter *
                (64 *
                  (PreparedConstantModels.PreparedEdge.pointErrorCoefficient
                      differential parent.edge.segment +
                    PreparedConstantModels.PreparedEdge.rootErrorCoefficient
                      differential parent.edge.segment))) +
            accuracy * refinementCoefficientSum differential remaining :=
          add_le_add normalizedHead tailBound
        _ = accuracy *
            (geometricMovement parent.edge.segment parent.edge.left.parameter
                parent.edge.request.endpoint.parameter *
              (64 *
                (PreparedConstantModels.PreparedEdge.pointErrorCoefficient
                    differential parent.edge.segment +
                  PreparedConstantModels.PreparedEdge.rootErrorCoefficient
                    differential parent.edge.segment)) +
              refinementCoefficientSum differential remaining) := by
          ring1

/-- The parent-count-scaled refinement error is bounded by accuracy times the aggregate refinement coefficient. -/
theorem aggregateRefinementError_le_accuracy {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus}
    {depth : Nat} {accuracy : Fraction.Rational}
    {parents : List (CenteredEdge curve differential)}
    (blocks : SynchronizedDirectBlockRefinement depth accuracy parents)
    (accuracyPositive : 0 < accuracy)
    (enough : commonAccuracyDepth accuracy parents <= depth) :
    (parents.length : Fraction.Rational) * blocks.refinementErrorSum <=
      accuracy * aggregateRefinementCoefficient differential parents := by
  have errorBound := blocks.refinementErrorSum_le_accuracy accuracyPositive
    enough
  have countNonnegative : (0 : Fraction.Rational) <= (parents.length : Fraction.Rational) :=
    coordinateNatCast_nonnegative parents.length
  have scaled :=
    Arithmetic.mul_le_mul_of_nonneg_left_direct errorBound
      countNonnegative
  unfold aggregateRefinementCoefficient
  calc
    (parents.length : Fraction.Rational) * blocks.refinementErrorSum <=
        (parents.length : Fraction.Rational) *
          (accuracy * refinementCoefficientSum differential parents) := scaled
    _ = accuracy *
        ((parents.length : Fraction.Rational) *
          refinementCoefficientSum differential parents) := by
      ring1

end SynchronizedDirectBlockRefinement

set_option genInjectivity false in
/-- A checked direct mesh for every original parent at shared depth and root diameter.

The dependent list retains the original parent's full endpoint interval and each successful mesh, ready for reuse in
synchronized blocks. -/
inductive CheckedDirectMeshes {genus : Nat} {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus} (depth : Nat) (rootDiameter : Fraction.Rational) :
    List (CenteredEdge curve differential) → Type 2
  /-- No meshes are needed for the empty original parent list. -/ | nil : CheckedDirectMeshes depth rootDiameter []
  /-- Retain the checked full-interval mesh for the original head parent and the meshes of the original tail. -/ | cons
    {parent : CenteredEdge curve differential} {remaining : List (CenteredEdge curve differential)}
      (mesh : CheckedDirectGeometry.Mesh parent.edge rootDiameter depth
        parent.edge.left parent.edge.request.endpoint)
      (tail : CheckedDirectMeshes depth rootDiameter remaining) :
      CheckedDirectMeshes depth rootDiameter (parent :: remaining)

constructive_injectivity CheckedDirectMeshes

namespace CheckedDirectMeshes

set_option genInjectivity false in
/-- An unresolved mesh attempt together with every preceding accepted parent mesh.

The head case retains the exact current mesh's inconclusive report; the tail case preserves the accepted head while
locating the unresolved attempt in the remaining original parents. -/
inductive Failure {genus : Nat} {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus} (depth : Nat) (rootDiameter : Fraction.Rational)
    (positive : 0 < rootDiameter) : List (CenteredEdge curve differential) → Type 2
  /-- Retain the first unresolved mesh attempt on this exact proper parent interval. -/ | head {parent : CenteredEdge
    curve differential} {remaining : List (CenteredEdge curve differential)}
      (proper : parent.edge.left.parameter < parent.edge.request.endpoint.parameter)
      (report : CheckedDirectGeometry.MeshInconclusive parent.edge proper
        rootDiameter positive depth parent.edge.left parent.edge.request.endpoint le_rfl le_rfl proper) :
      Failure depth rootDiameter positive (parent :: remaining)
  /-- Retain an accepted head mesh before the unresolved attempt in the original tail. -/ | tail {parent : CenteredEdge
    curve differential} {remaining : List (CenteredEdge curve differential)}
      (accepted : CheckedDirectGeometry.Mesh parent.edge rootDiameter depth
        parent.edge.left parent.edge.request.endpoint)
      (failure : Failure depth rootDiameter positive remaining) :
      Failure depth rootDiameter positive (parent :: remaining)

constructive_injectivity Failure

/-- Count the retained accepted parent meshes preceding the unresolved attempt. -/
@[expose] def Failure.completedParents {genus : Nat} {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus} {depth : Nat} {rootDiameter : Fraction.Rational}
    {positive : 0 < rootDiameter} : {parents : List (CenteredEdge curve differential)} →
    Failure depth rootDiameter positive parents → Nat
  | _, .head .. => 0
  | _, .tail _ failure => failure.completedParents + 1

/-- The accepted prefix ends strictly before the end of the original parent list. -/
theorem Failure.completedParents_lt {genus : Nat} {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus} {depth : Nat} {rootDiameter : Fraction.Rational}
    {positive : 0 < rootDiameter} {parents : List (CenteredEdge curve differential)}
    (failure : Failure depth rootDiameter positive parents) :
    failure.completedParents < parents.length := by
  induction failure with
  | head => simp only [completedParents, List.length_cons]; omega
  | tail _ _ ih => simp only [completedParents, List.length_cons]; omega

/-- Combine an attempted head mesh with a deferred attempt on the remaining parents.

A failed head returns its original report. A successful head is retained in either the completed mesh list or the
remaining failure report. -/
@[expose] def prependAttempt {genus : Nat} {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus} {depth : Nat} {rootDiameter : Fraction.Rational}
    {positive : 0 < rootDiameter} {parent : CenteredEdge curve differential}
    {remaining : List (CenteredEdge curve differential)}
    (proper : parent.edge.left.parameter < parent.edge.request.endpoint.parameter)
    (head : Except (CheckedDirectGeometry.MeshInconclusive parent.edge proper
      rootDiameter positive depth parent.edge.left parent.edge.request.endpoint le_rfl le_rfl proper)
      (CheckedDirectGeometry.Mesh parent.edge rootDiameter depth
        parent.edge.left parent.edge.request.endpoint))
    (rest : Unit → Except (Failure depth rootDiameter positive remaining)
      (CheckedDirectMeshes depth rootDiameter remaining)) :
    Except (Failure depth rootDiameter positive (parent :: remaining))
      (CheckedDirectMeshes depth rootDiameter (parent :: remaining)) :=
  match head with
  | .error report => .error (.head proper report)
  | .ok mesh =>
      match rest () with
      | .error failure => .error (.tail mesh failure)
      | .ok meshes => .ok (.cons mesh meshes)

/-- Attempt the original proper parent meshes in order, preserving successes before the first unresolved mesh. -/
@[expose] def sequentialAttempt {genus : Nat} {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus} (depth : Nat) (rootDiameter : Fraction.Rational)
    (positive : 0 < rootDiameter) :
    (parents : List (CenteredEdge curve differential)) →
    PreparedDyadicRefinements.AllParentsProper parents →
    Except (Failure depth rootDiameter positive parents) (CheckedDirectMeshes depth rootDiameter parents)
  | [], _ => .ok .nil
  | parent :: remaining, proper =>
      prependAttempt proper.1
        (CheckedDirectGeometry.attemptMesh parent.edge proper.1 rootDiameter positive
          depth parent.edge.left parent.edge.request.endpoint le_rfl le_rfl proper.1)
        (fun _ => sequentialAttempt depth rootDiameter positive remaining proper.2)

set_option backward.match.sparseCases false in
open Purelib.Data in
/-- Attempt parent meshes in groups of four parallel computations, with sequential result assembly.

Successful meshes and the earliest unresolved report follow original parent order; the final shorter group uses the
sequential procedure. -/
@[expose] def attemptRaw {genus : Nat} {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus} (depth : Nat) (rootDiameter : Fraction.Rational)
    (positive : 0 < rootDiameter) :
    (parents : List (CenteredEdge curve differential)) →
    PreparedDyadicRefinements.AllParentsProper parents →
    Except (Failure depth rootDiameter positive parents) (CheckedDirectMeshes depth rootDiameter parents)
  | first :: second :: third :: fourth :: remaining, proper =>
      let one := fun (_ : Unit) =>
        CheckedDirectGeometry.attemptMesh first.edge proper.1 rootDiameter positive
          depth first.edge.left first.edge.request.endpoint le_rfl le_rfl proper.1
      let two := fun (_ : Unit) =>
        CheckedDirectGeometry.attemptMesh second.edge proper.2.1 rootDiameter positive
          depth second.edge.left second.edge.request.endpoint le_rfl le_rfl proper.2.1
      let three := fun (_ : Unit) =>
        CheckedDirectGeometry.attemptMesh third.edge proper.2.2.1 rootDiameter positive
          depth third.edge.left third.edge.request.endpoint le_rfl le_rfl proper.2.2.1
      let four := fun (_ : Unit) =>
        CheckedDirectGeometry.attemptMesh fourth.edge proper.2.2.2.1 rootDiameter positive
          depth fourth.edge.left fourth.edge.request.endpoint le_rfl le_rfl proper.2.2.2.1
      let results := Task.Parallel.four one two three four
      prependAttempt proper.1 results.1 (fun _ =>
        prependAttempt proper.2.1 results.2.1 (fun _ =>
          prependAttempt proper.2.2.1 results.2.2.1 (fun _ =>
            prependAttempt proper.2.2.2.1 results.2.2.2 (fun _ =>
              attemptRaw depth rootDiameter positive remaining proper.2.2.2.2))))
  | parents, proper => sequentialAttempt depth rootDiameter positive parents proper

open Purelib.Data in
/-- The grouped parallel mesh procedure returns exactly the sequential procedure's dependent result. -/
theorem attemptRaw_eq_sequential {genus : Nat} {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus} (depth : Nat) (rootDiameter : Fraction.Rational)
    (positive : 0 < rootDiameter) :
    ∀ (parents : List (CenteredEdge curve differential))
      (proper : PreparedDyadicRefinements.AllParentsProper parents),
      attemptRaw depth rootDiameter positive parents proper =
        sequentialAttempt depth rootDiameter positive parents proper
  | first :: second :: third :: fourth :: remaining, proper => by
      simp only [attemptRaw, Task.Parallel.four_eq, sequentialAttempt]
      rw [attemptRaw_eq_sequential depth rootDiameter positive remaining proper.2.2.2.2]
  | [], _ => rfl
  | [_], _ => rfl
  | [_, _], _ => rfl
  | [_, _, _], _ => rfl

set_option genInjectivity false in
/-- Request-binding and completed-prefix equalities for `Inconclusive`. -/
structure InconclusiveLaws {genus : Nat} {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus} (depth : Nat) (rootDiameter : Fraction.Rational)
    (positive : 0 < rootDiameter) (parents : List (CenteredEdge curve differential))
    (attemptedDepth : Nat) (requestedDiameter : Fraction.Rational) (parentCount : Nat)
    (failure : Failure depth rootDiameter positive parents) (completedParents : Nat) : Prop where
  /-- The recorded attempted depth is the original requested depth. -/
  attemptedDepth_eq : attemptedDepth = depth
  /-- The recorded diameter is the original requested diameter. -/
  requestedDiameter_eq : requestedDiameter = rootDiameter
  /-- The recorded parent count equals the original list length. -/
  parentCount_eq : parentCount = parents.length
  /-- The recorded accepted-prefix count equals the retained failure's count. -/
  completedParents_eq : completedParents = failure.completedParents

set_option genInjectivity false in
/-- A mesh-attempt report retaining the exact request, accepted-prefix length and observed failure.

The depth, diameter and parent count are tied to the original inputs, and the observed equation identifies the actual
raw procedure result. -/
structure Inconclusive {genus : Nat} {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus} (depth : Nat) (rootDiameter : Fraction.Rational)
    (positive : 0 < rootDiameter) (parents : List (CenteredEdge curve differential))
    (proper : PreparedDyadicRefinements.AllParentsProper parents) where
  /-- The dyadic depth used by this actual attempt. -/ attemptedDepth : Nat
  /-- The root diameter used by this actual attempt. -/ requestedDiameter : Fraction.Rational
  /-- The recorded number of original parent edges. -/ parentCount : Nat
  /-- The original unresolved mesh attempt together with all accepted preceding meshes. -/ failure : Failure depth
    rootDiameter positive parents
  /-- The number of accepted parent meshes preceding the unresolved attempt. -/ completedParents : Nat
  /-- The exact raw mesh attempt returned this retained failure. -/ observed : attemptRaw depth rootDiameter positive
    parents proper = .error failure
  /-- The request-binding and completed-prefix equalities for the retained attempt fields. -/
  laws : InconclusiveLaws depth rootDiameter positive parents attemptedDepth requestedDiameter parentCount
    failure completedParents

constructive_injectivity Inconclusive

namespace Inconclusive

/-- The recorded attempted depth is the original requested depth. -/
theorem attemptedDepth_eq {genus : Nat} {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus} {depth : Nat} {rootDiameter : Fraction.Rational}
    {positive : 0 < rootDiameter} {parents : List (CenteredEdge curve differential)}
    {proper : PreparedDyadicRefinements.AllParentsProper parents}
    (report : Inconclusive depth rootDiameter positive parents proper) :
    report.attemptedDepth = depth :=
  report.laws.attemptedDepth_eq

/-- The recorded diameter is the original requested diameter. -/
theorem requestedDiameter_eq {genus : Nat} {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus} {depth : Nat} {rootDiameter : Fraction.Rational}
    {positive : 0 < rootDiameter} {parents : List (CenteredEdge curve differential)}
    {proper : PreparedDyadicRefinements.AllParentsProper parents}
    (report : Inconclusive depth rootDiameter positive parents proper) :
    report.requestedDiameter = rootDiameter :=
  report.laws.requestedDiameter_eq

/-- The recorded parent count equals the original list length. -/
theorem parentCount_eq {genus : Nat} {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus} {depth : Nat} {rootDiameter : Fraction.Rational}
    {positive : 0 < rootDiameter} {parents : List (CenteredEdge curve differential)}
    {proper : PreparedDyadicRefinements.AllParentsProper parents}
    (report : Inconclusive depth rootDiameter positive parents proper) :
    report.parentCount = parents.length :=
  report.laws.parentCount_eq

/-- The recorded accepted-prefix count equals the retained failure's count. -/
theorem completedParents_eq {genus : Nat} {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus} {depth : Nat} {rootDiameter : Fraction.Rational}
    {positive : 0 < rootDiameter} {parents : List (CenteredEdge curve differential)}
    {proper : PreparedDyadicRefinements.AllParentsProper parents}
    (report : Inconclusive depth rootDiameter positive parents proper) :
    report.completedParents = report.failure.completedParents :=
  report.laws.completedParents_eq

end Inconclusive

/-- Return the checked meshes or an inconclusive report tied to the exact raw attempt.

The report retains numerical requests, completed parents and the original failure data with an equation identifying the
outcome. -/
@[expose] def attempt {genus : Nat} {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus} (depth : Nat) (rootDiameter : Fraction.Rational)
    (positive : 0 < rootDiameter) (parents : List (CenteredEdge curve differential))
    (proper : PreparedDyadicRefinements.AllParentsProper parents) :
    Except (Inconclusive depth rootDiameter positive parents proper)
      (CheckedDirectMeshes depth rootDiameter parents) :=
  match observed : attemptRaw depth rootDiameter positive parents proper with
  | .ok meshes => .ok meshes
  | .error failure => .error
      { attemptedDepth := depth
        requestedDiameter := rootDiameter
        parentCount := parents.length
        failure := failure
        completedParents := failure.completedParents
        observed := observed
        laws := ⟨rfl, rfl, rfl, rfl⟩ }

/-- An inconclusive report reproduces the exact public mesh-attempt error result. -/
theorem Inconclusive.attempt_error
    {genus : Nat} {curve : Basic.HyperellipticCurve genus} {differential : Basic.Differential
      genus}
    {depth : Nat} {rootDiameter : Fraction.Rational} {positive : 0 < rootDiameter}
    {parents : List (CenteredEdge curve differential)}
    {proper : PreparedDyadicRefinements.AllParentsProper parents}
    (report : Inconclusive depth rootDiameter positive parents proper) :
    attempt depth rootDiameter positive parents proper = .error report := by
  cases report with
  | mk attemptedDepth requestedDiameter parentCount failure completedParents observed laws =>
      rcases laws with ⟨depthEq, diameterEq, countEq, completedEq⟩
      cases depthEq
      cases diameterEq
      cases countEq
      cases completedEq
      unfold attempt
      split
      · rename_i meshes found
        have impossible := found.symm.trans observed
        cases impossible
      · rename_i other found
        have equal : other = failure := Except.error.inj (found.symm.trans observed)
        cases equal
        rfl

/-- The unresolved parent lies strictly within the retained original parent count. -/
theorem Inconclusive.unresolvedIndex_lt_count
    {genus : Nat} {curve : Basic.HyperellipticCurve genus} {differential : Basic.Differential
      genus}
    {depth : Nat} {rootDiameter : Fraction.Rational} {positive : 0 < rootDiameter}
    {parents : List (CenteredEdge curve differential)}
    {proper : PreparedDyadicRefinements.AllParentsProper parents}
    (report : Inconclusive depth rootDiameter positive parents proper) :
    report.completedParents < report.parentCount := by
  rw [report.completedParents_eq, report.parentCount_eq]
  exact report.failure.completedParents_lt

/-- Erasing mesh failure reports gives the same successful result as the sequential procedure. -/
theorem attempt_success_eq_sequential
    {genus : Nat} {curve : Basic.HyperellipticCurve genus} {differential : Basic.Differential
      genus}
    (depth : Nat) (rootDiameter : Fraction.Rational) (positive : 0 < rootDiameter)
    (parents : List (CenteredEdge curve differential))
    (proper : PreparedDyadicRefinements.AllParentsProper parents) :
    (attempt depth rootDiameter positive parents proper).toOption =
      (sequentialAttempt depth rootDiameter positive parents proper).toOption := by
  have erase : (attempt depth rootDiameter positive parents proper).toOption =
      (attemptRaw depth rootDiameter positive parents proper).toOption := by
    unfold attempt
    split <;> rename_i _ found <;> exact (congrArg Except.toOption found).symm
  rw [erase, attemptRaw_eq_sequential]

section

-- Keep rational addition folded while elaborating the indexed mesh-list recursion.
attribute [local irreducible] Purelib.Data.Rat.Fraction.add

/-- Construct checked meshes at a common depth already sufficient for every original proper parent. -/
@[expose] def uniform {genus : Nat} {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus} (depth : Nat) (rootDiameter : Fraction.Rational)
    (positive : 0 < rootDiameter) :
    (parents : List (CenteredEdge curve differential)) →
    PreparedDyadicRefinements.AllParentsProper parents →
    commonSufficientDepth rootDiameter parents ≤ depth →
    CheckedDirectMeshes depth rootDiameter parents
  | [], _, _ => .nil
  | parent :: remaining, proper, enough =>
      .cons (uniformParentMesh parent proper.1 rootDiameter positive depth
        ((headSufficientDepth_le_common parent remaining rootDiameter).trans enough))
        (uniform depth rootDiameter positive remaining proper.2
          ((tailSufficientDepth_le_common parent remaining rootDiameter).trans enough))

end

/-- Convert the retained checked meshes into synchronized direct blocks at their original shared indices. -/
@[expose] def toBlocks {genus : Nat} {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus} {depth : Nat} {rootDiameter : Fraction.Rational} :
    {parents : List (CenteredEdge curve differential)} →
    CheckedDirectMeshes depth rootDiameter parents →
    SynchronizedDirectBlockRefinement depth rootDiameter parents
  | [], .nil => .nil
  | parent :: _, .cons mesh tail =>
      .cons (checkedParentBlock parent mesh) rfl rfl tail.toBlocks

/-- The converted head mesh contributes its exact child list before the retained tail's children. -/
theorem toBlocks_cons_children {genus : Nat} {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus} {depth : Nat} {rootDiameter : Fraction.Rational}
    {parent : CenteredEdge curve differential} {remaining : List (CenteredEdge curve differential)}
    (mesh : CheckedDirectGeometry.Mesh parent.edge rootDiameter depth
      parent.edge.left parent.edge.request.endpoint)
    (tail : CheckedDirectMeshes depth rootDiameter remaining) :
    (cons mesh tail).toBlocks.children = mesh.children ++ tail.toBlocks.children := by
  change (checkedParentBlock parent mesh).children ++ tail.toBlocks.children = _
  rw [checkedParentBlock_children]

section

-- Keep rational addition folded while checking the indexed construction agreement.
attribute [local irreducible] Purelib.Data.Rat.Fraction.add

/-- Converting uniformly constructed meshes gives exactly the synchronized construction at the supplied depth. -/
theorem uniform_toBlocks {genus : Nat} {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus} (depth : Nat) (rootDiameter : Fraction.Rational)
    (positive : 0 < rootDiameter) :
    ∀ (parents : List (CenteredEdge curve differential))
      (proper : PreparedDyadicRefinements.AllParentsProper parents)
      (enough : commonSufficientDepth rootDiameter parents ≤ depth),
    (uniform depth rootDiameter positive parents proper enough).toBlocks =
      synchronizedDirectBlockRefinementAtDepth rootDiameter positive depth parents proper enough
  | [], _, _ => rfl
  | parent :: remaining, proper, enough => by
      simp only [uniform, toBlocks, synchronizedDirectBlockRefinementAtDepth,
        directParentBlockAtDepth]
      rw [uniform_toBlocks depth rootDiameter positive remaining]

end

/-- Sum the weighted allowances already retained by the checked parent meshes. -/
@[expose] def weightedAllowance {genus : Nat} {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus} {depth : Nat} {rootDiameter : Fraction.Rational} :
    {parents : List (CenteredEdge curve differential)} →
    CheckedDirectMeshes depth rootDiameter parents → Fraction.Rational
  | [], .nil => 0
  | _ :: _, .cons mesh tail => mesh.weightedAllowance + tail.weightedAllowance

open Purelib.Integration.Polynomial.Gaussian.Path in
/-- The retained mesh allowance sum equals the converted child models' total weighted allowance. -/
theorem weightedAllowance_eq {genus : Nat} {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus} {depth : Nat} {rootDiameter : Fraction.Rational}
    {parents : List (CenteredEdge curve differential)}
    (meshes : CheckedDirectMeshes depth rootDiameter parents) :
    meshes.weightedAllowance =
      (Basic.PathModel.mk meshes.toBlocks.models).totalWeightedAllowance := by
  induction meshes with
  | nil => rfl
  | cons mesh tail ih =>
      change mesh.weightedAllowance + tail.weightedAllowance = _
      rewrite (config := {transparency := .default})
        [SynchronizedDirectBlockRefinement.models_eq_children_map, toBlocks_cons_children,
          Map.map_append, totalWeightedAllowance_append, ← SynchronizedDirectBlockRefinement.models_eq_children_map]
      exact congrArg₂ _ mesh.weightedAllowance_eq ih

/-- Scale the retained mesh allowance sum by the exact original-parent count times the dyadic count. -/
@[expose] def aggregateAllowance {genus : Nat} {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus} {depth : Nat} {rootDiameter : Fraction.Rational}
    {parents : List (CenteredEdge curve differential)}
    (meshes : CheckedDirectMeshes depth rootDiameter parents) : Fraction.Rational :=
  Fraction.Cast.fromInt (Int.ofNat (parents.length * 2 ^ depth)) * meshes.weightedAllowance

open Purelib.Integration.Polynomial.Gaussian.Path in
/-- The direct mesh aggregate allowance equals the converted child models' aggregate allowance. -/
theorem aggregateAllowance_eq {genus : Nat} {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus} {depth : Nat} {rootDiameter : Fraction.Rational}
    {parents : List (CenteredEdge curve differential)}
    (meshes : CheckedDirectMeshes depth rootDiameter parents) :
    meshes.aggregateAllowance =
      (Basic.PathModel.mk meshes.toBlocks.models).aggregateAllowance := by
  rw [aggregateAllowance, weightedAllowance_eq,
    Basic.PathModel.aggregateAllowance,
    meshes.toBlocks.models_length]
  exact congrArg (fun count : Fraction.Rational => count *
    (Basic.PathModel.mk meshes.toBlocks.models).totalWeightedAllowance)
    (Fraction.Cast.natCast_eq_fromInt (parents.length * 2 ^ depth)).symm

/-- Recast each original checked parent mesh to the target differential at the same depth and diameter.

The original geometric mesh is retained through its recasting operation, and the dependent parent list is its exact
recast list. -/
@[expose] def recast {genus : Nat} {curve : Basic.HyperellipticCurve genus}
    {source : Basic.Differential genus} {depth : Nat} {rootDiameter : Fraction.Rational}
    (target : Basic.Differential genus) :
    {parents : List (CenteredEdge curve source)} →
    CheckedDirectMeshes depth rootDiameter parents →
    CheckedDirectMeshes depth rootDiameter (parents.map (recastCenteredEdge target))
  | [], .nil => .nil
  | parent :: _, .cons mesh tail =>
      .cons (parent := recastCenteredEdge target parent) (mesh.recast target) (tail.recast target)

/-- Recasting the checked meshes gives exactly the recast original child list after block conversion. -/
theorem recast_children {genus : Nat} {curve : Basic.HyperellipticCurve genus}
    {source : Basic.Differential genus} {depth : Nat} {rootDiameter : Fraction.Rational}
    {parents : List (CenteredEdge curve source)} (target : Basic.Differential genus)
    (meshes : CheckedDirectMeshes depth rootDiameter parents) :
    (meshes.recast target).toBlocks.children =
      meshes.toBlocks.children.map (recastCenteredEdge target) := by
  induction meshes with
  | nil => rfl
  | @cons parent remaining mesh tail ih =>
      have headEqual := toBlocks_cons_children
        (parent := recastCenteredEdge target parent) (mesh.recast target) (tail.recast target)
      have appendEqual := congrArg₂ List.append (mesh.recast_children target) ih
      exact headEqual.trans (appendEqual.trans (by
        rw [toBlocks_cons_children, Map.map_append]
        rfl))

/-- Sum the target differential's allowances on the original retained mesh geometry. -/
@[expose] def weightedAllowanceFor {genus : Nat} {curve : Basic.HyperellipticCurve genus}
    {source : Basic.Differential genus} {depth : Nat} {rootDiameter : Fraction.Rational}
    (target : Basic.Differential genus) :
    {parents : List (CenteredEdge curve source)} →
    CheckedDirectMeshes depth rootDiameter parents → Fraction.Rational
  | [], .nil => 0
  | _ :: _, .cons mesh tail => mesh.weightedAllowanceFor target + tail.weightedAllowanceFor target

/-- The direct target-differential allowance sum equals the allowance of the recast meshes. -/
theorem weightedAllowanceFor_eq {genus : Nat} {curve : Basic.HyperellipticCurve genus}
    {source : Basic.Differential genus} {depth : Nat} {rootDiameter : Fraction.Rational}
    {parents : List (CenteredEdge curve source)} (target : Basic.Differential genus)
    (meshes : CheckedDirectMeshes depth rootDiameter parents) :
    meshes.weightedAllowanceFor target = (meshes.recast target).weightedAllowance := by
  induction meshes with
  | nil => rfl
  | cons mesh tail ih =>
      change mesh.weightedAllowanceFor target + tail.weightedAllowanceFor target =
        (mesh.recast target).weightedAllowance + (tail.recast target).weightedAllowance
      rw [ih]
      rfl

/-- Scale the target differential's retained mesh allowance sum by the exact dyadic child count. -/
@[expose] def aggregateAllowanceFor {genus : Nat} {curve : Basic.HyperellipticCurve genus}
    {source : Basic.Differential genus} {depth : Nat} {rootDiameter : Fraction.Rational}
    {parents : List (CenteredEdge curve source)} (target : Basic.Differential genus)
    (meshes : CheckedDirectMeshes depth rootDiameter parents) : Fraction.Rational :=
  Fraction.Cast.fromInt (Int.ofNat (parents.length * 2 ^ depth)) *
    meshes.weightedAllowanceFor target

open Purelib.Integration.Polynomial.Gaussian.Path in
/-- The direct target-differential aggregate equals the aggregate allowance of the recast child models. -/
theorem aggregateAllowanceFor_eq {genus : Nat} {curve : Basic.HyperellipticCurve genus}
    {source : Basic.Differential genus} {depth : Nat} {rootDiameter : Fraction.Rational}
    {parents : List (CenteredEdge curve source)} (target : Basic.Differential genus)
    (meshes : CheckedDirectMeshes depth rootDiameter parents) :
    meshes.aggregateAllowanceFor target =
      (Basic.PathModel.mk
        (meshes.recast target).toBlocks.models).aggregateAllowance := by
  rw [← (meshes.recast target).aggregateAllowance_eq, aggregateAllowanceFor,
    aggregateAllowance, Map.length_map, weightedAllowanceFor_eq]

end CheckedDirectMeshes

namespace ActualChildAllowance

/-- The exact rational field used for allowance comparisons. -/
public abbrev Q := Fraction.Rational

/-- The original centered-edge model projection, with its curve and differential indices retained. -/
public abbrev model {genus : Nat} {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus} :=
  @PreparedSubdivisionModelCore.CenteredEdge.model genus curve differential

open Purelib.Data.Gaussian in
open Purelib.Integration.Polynomial.Gaussian.Cell in
/-- Sum child displacement squared norms weighted by the original parent's local allowance. -/
private def inherited (parent : Basic.CellModel) : List Basic.CellModel → Q
  | [] => 0
  | child :: rest =>
      Norm.Basic.normSq child.displacement * parent.localAllowance +
        inherited parent rest

open Purelib.Data.Gaussian in
open Purelib.Integration.Polynomial.Gaussian.Cell in
open Purelib.Integration.Polynomial.Gaussian.Path in
/-- A comparison cell's weighted allowance splits into twice its inherited parent contribution plus twice its own child
allowance. -/
private theorem comparison_weighted (parent child : Basic.CellModel) :
    (Basic.PathModel.comparisonCell parent child).weightedAllowance =
      2 * (Norm.Basic.normSq child.displacement *
        parent.localAllowance + child.weightedAllowance) := by
  simp only [Basic.CellModel.weightedAllowance, Basic.CellModel.displacement, Basic.PathModel.comparisonCell,
    Basic.CellModel.withAllowance, ← Norm.Basic.normSq_eq_canonical]
  change Norm.Basic.normSq child.displacement *
      (2 * (parent.localAllowance + child.localAllowance)) =
    2 * (Norm.Basic.normSq child.displacement *
      parent.localAllowance +
        Norm.Basic.normSq child.displacement * child.localAllowance)
  ring1

open Purelib.Integration.Polynomial.Gaussian.Cell in
open Purelib.Integration.Polynomial.Gaussian.Path in
/-- Total comparison allowance splits into twice the inherited parent sum and twice the actual child weighted sum. -/
private theorem comparison_total (parent : Basic.CellModel) (children : List Basic.CellModel) :
    (Basic.PathModel.mk (children.map (Basic.PathModel.comparisonCell parent))).totalWeightedAllowance =
      2 * inherited parent children + 2 * (Basic.PathModel.mk children).totalWeightedAllowance := by
  induction children with
  | nil =>
      simp only [List.map_nil, inherited, Basic.PathModel.totalWeightedAllowance_eq_foldr, List.foldr_nil]
      ring1
  | cons child rest ih =>
      simp only [List.map_cons, inherited, Basic.PathModel.totalWeightedAllowance_eq_foldr,
        List.foldr_cons] at ih ⊢
      rw [comparison_weighted, ih]
      ring1

open Purelib.Data.Gaussian in
open Purelib.Integration.Polynomial.Gaussian.Cell in
/-- A common child movement bound controls the inherited contribution from the original parent's nonnegative allowance.
-/
private theorem inherited_le {genus : Nat} {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus} (parent : Basic.CellModel) (bound : Q) :
    ∀ (children : List (CenteredEdge curve differential)),
      (∀ child ∈ children, child.edge.pointMovement ≤ bound) →
      inherited parent (children.map model) ≤
        (children.length : Q) * (bound * parent.localAllowance)
  | [], _ => by
      change (0 : Q) ≤ (0 : Q) * (bound * parent.localAllowance)
      rewrite [Fraction.Field.zero_mul_direct]
      exact Basic.le_refl _
  | child :: rest, bounded => by
      have head := bounded child (List.Mem.head rest)
      have tail := fun c hc => bounded c (List.mem_cons_of_mem child hc)
      have actual : Norm.Basic.normSq
          child.model.displacement = child.edge.pointMovement := by rfl
      have headBound := Arithmetic.mul_le_mul_of_nonneg_right_direct
        head parent.localAllowance_nonneg
      have tailBound := inherited_le parent bound rest tail
      simp only [List.map_cons, inherited, List.length_cons, Nat.cast_succ]
      change Norm.Basic.normSq child.model.displacement *
        parent.localAllowance + inherited parent (rest.map model) ≤ _
      rw [actual]
      calc
        child.edge.pointMovement * parent.localAllowance + inherited parent (rest.map model) ≤
            bound * parent.localAllowance + (rest.length : Q) *
              (bound * parent.localAllowance) := add_le_add headBound tailBound
        _ = _ := by ring1

open Purelib.Integration.Polynomial.Gaussian.Cell in
open Purelib.Integration.Polynomial.Gaussian.Path in
/-- Total weighted allowance is additive under concatenation of the original cell lists. -/
private theorem weighted_append (first second : List Basic.CellModel) :
    (Basic.PathModel.mk (first ++ second)).totalWeightedAllowance =
      (Basic.PathModel.mk first).totalWeightedAllowance +
        (Basic.PathModel.mk second).totalWeightedAllowance := by
  induction first with
  | nil =>
      change _ = 0 + _
      exact (Fraction.Field.zero_add _).symm
  | cons cell rest ih =>
      simp only [List.cons_append, Basic.PathModel.totalWeightedAllowance_eq_foldr, List.foldr_cons] at ih ⊢
      rw [ih]
      ring1

/-- Natural-number casts into the rational allowance field are nonnegative. -/
private theorem cast_nonneg (n : Nat) : (0 : Q) ≤ (n : Q) := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
      rw [Nat.cast_succ]
      exact add_nonneg ih (by decide)

open Purelib.Approximation.Rational in
/-- The square of the dyadic cell count exactly cancels quarter-radius scaling.

Both occurrences of the dyadic count use the displayed depth. The existing
quarter-radius cancellation applies to the original scalar without a sign condition. -/
private theorem count_square (scale : Q) (depth : Nat) :
    ((2 ^ depth : Nat) : Q) * (((2 ^ depth : Nat) : Q) *
      quarterRadius scale depth) = scale :=
  Geometric.DyadicCount.dyadic_count_cancel scale depth

/-- Sum the inherited parent-allowance contributions of the original synchronized child blocks. -/
private def inheritedBlocks {genus : Nat} {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus} {depth : Nat} {diameter : Q} :
    {parents : List (CenteredEdge curve differential)} →
      SynchronizedDirectBlockRefinement depth diameter parents → Q
  | [], .nil => 0
  | parent :: _, .cons block _ _ tail =>
      inherited parent.model (block.children.map model) + inheritedBlocks tail

open Purelib.Integration.Polynomial.Gaussian.Path in
/-- The synchronized comparison weighted total splits into inherited-parent and actual-child totals, each scaled by two.
-/
private theorem block_comparison_total {genus : Nat} {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus} {depth : Nat} {diameter : Q}
    {parents : List (CenteredEdge curve differential)}
    (blocks : SynchronizedDirectBlockRefinement depth diameter parents) :
    (Basic.PathModel.mk blocks.comparisonCells).totalWeightedAllowance =
      2 * inheritedBlocks blocks + 2 * (Basic.PathModel.mk blocks.models).totalWeightedAllowance := by
  induction blocks with
  | nil =>
      simp only [SynchronizedDirectBlockRefinement.comparisonCells,
        SynchronizedDirectBlockRefinement.models, inheritedBlocks,
        Basic.PathModel.totalWeightedAllowance_eq_foldr, List.foldr_nil]
      ring1
  | @cons parent rest block depthEq diameterEq tail ih =>
      simp only [SynchronizedDirectBlockRefinement.comparisonCells,
        SynchronizedDirectBlockRefinement.models, inheritedBlocks, weighted_append]
      rw [← Map.map_map, comparison_total, ih]
      ring1

open Purelib.Approximation.Rational in
open Purelib.Data.Gaussian in
open Purelib.Integration.Polynomial.Gaussian.Cell in
open Purelib.Integration.Polynomial.Gaussian.Path in
/-- The dyadic count times inherited child contributions is bounded by the original parents' weighted total. -/
private theorem inherited_scaled {genus : Nat} {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus} {depth : Nat} {diameter : Q}
    {parents : List (CenteredEdge curve differential)}
    (blocks : SynchronizedDirectBlockRefinement depth diameter parents) :
    ((2 ^ depth : Nat) : Q) * inheritedBlocks blocks ≤
      (Basic.PathModel.mk (parents.map model)).totalWeightedAllowance := by
  induction blocks with
  | nil =>
      simp only [inheritedBlocks, List.map_nil, Basic.PathModel.totalWeightedAllowance_eq_foldr,
        List.foldr_nil, mul_zero]
      exact le_rfl
  | @cons parent rest block depthEq diameterEq tail ih =>
      have movement : ∀ child ∈ block.children, child.edge.pointMovement ≤
          quarterRadius
            (geometricMovement parent.edge.segment parent.edge.left.parameter
              parent.edge.request.endpoint.parameter) block.depth := by
        have bounded := block.movements
        generalize childrenEq : block.children = children at bounded ⊢
        clear childrenEq
        induction bounded with
        | nil => intro c h; exact (List.not_mem_nil h).elim
        | @cons child children head bounded ih =>
            intro c h
            rcases Membership.mem_cons.mp h with same | member
            · subst c; exact head
            · exact ih c member
      have bound := inherited_le parent.model _ block.children movement
      rw [block.childCount, depthEq] at bound
      have scaled := Arithmetic.mul_le_mul_of_nonneg_left_direct
        bound (cast_nonneg (2 ^ depth))
      have parentEq : parent.model.weightedAllowance =
          geometricMovement parent.edge.segment parent.edge.left.parameter
            parent.edge.request.endpoint.parameter * parent.model.localAllowance := by
        unfold Basic.CellModel.weightedAllowance geometricMovement
        rw [PreparedSubdivisionModelCore.CenteredEdge.model_displacement]
        rw [Norm.Basic.normSq_eq_canonical]
      have headBound : ((2 ^ depth : Nat) : Q) *
          inherited parent.model (block.children.map model) ≤ parent.model.weightedAllowance := by
        rw [parentEq]
        apply scaled.trans_eq
        calc
          ((2 ^ depth : Nat) : Q) * (((2 ^ depth : Nat) : Q) *
              (quarterRadius
                (geometricMovement parent.edge.segment parent.edge.left.parameter
                  parent.edge.request.endpoint.parameter) depth * parent.model.localAllowance)) =
            (((2 ^ depth : Nat) : Q) * (((2 ^ depth : Nat) : Q) *
              quarterRadius
                (geometricMovement parent.edge.segment parent.edge.left.parameter
                  parent.edge.request.endpoint.parameter) depth)) * parent.model.localAllowance := by ring1
          _ = _ := by rw [count_square]
      simp only [Basic.PathModel.totalWeightedAllowance_eq_foldr] at ih
      simp only [inheritedBlocks, List.map_cons, Basic.PathModel.totalWeightedAllowance_eq_foldr,
        List.foldr_cons, mul_add]
      exact add_le_add headBound ih

end ActualChildAllowance

open ActualChildAllowance in
open Purelib.Integration.Polynomial.Gaussian.Path in
/-- The aggregate comparison allowance is bounded by twice the original parent allowance plus twice the actual child
allowance.

This estimate retains the actual synchronized child models and their allowances instead of replacing them by a
requested-error estimate. -/
theorem SynchronizedDirectBlockRefinement.comparisonAllowance_le_actual {genus : Nat} {curve :
  Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus} {depth : Nat} {diameter : Q}
    {parents : List (CenteredEdge curve differential)}
    (blocks : SynchronizedDirectBlockRefinement depth diameter parents) :
    (PathModel.CompatibleConstantPathRefinement.comparisonAllowance blocks.toCompatible) ≤
      2 * (Basic.PathModel.mk (parents.map PreparedSubdivisionModelCore.CenteredEdge.model)).aggregateAllowance +
        2 * (Basic.PathModel.mk blocks.models).aggregateAllowance := by
  unfold PathModel.CompatibleConstantPathRefinement.comparisonAllowance
    Basic.PathModel.aggregateAllowance
  rw [blocks.toCompatible_comparisonCells, blocks.comparisonCells_length,
    blocks.models_length, Map.length_map, Algebra.NatCast.mul, block_comparison_total]
  have inheritedBound := Arithmetic.mul_le_mul_of_nonneg_left_direct
    (inherited_scaled blocks)
    (Arithmetic.mul_nonneg_direct (by decide : (0 : Q) ≤ 2)
      (cast_nonneg parents.length))
  calc
    (parents.length : Q) * ((2 ^ depth : Nat) : Q) *
        (2 * inheritedBlocks blocks + 2 * (Basic.PathModel.mk blocks.models).totalWeightedAllowance) =
      (2 * (parents.length : Q)) * (((2 ^ depth : Nat) : Q) * inheritedBlocks blocks) +
        2 * ((parents.length : Q) * ((2 ^ depth : Nat) : Q) *
          (Basic.PathModel.mk blocks.models).totalWeightedAllowance) := by ring1
    _ ≤ (2 * (parents.length : Q)) * (Basic.PathModel.mk (parents.map model)).totalWeightedAllowance +
        2 * ((parents.length : Q) * ((2 ^ depth : Nat) : Q) *
          (Basic.PathModel.mk blocks.models).totalWeightedAllowance) := add_le_add inheritedBound le_rfl
    _ = _ := by ring1

section CheckedAccuracySelection

variable {genus : Nat} {curve : Basic.HyperellipticCurve genus}
  {source : Basic.Differential genus} {parents : List (CenteredEdge curve
    source)}
  {depth : Nat} {diameter : Fraction.Rational}

set_option genInjectivity false in
/-- Retained aggregate-allowance values and budget checks for each requested differential on the same meshes.

Each value is tied to the original geometry's exact target-differential allowance, and twice that value must fit the
supplied target budget. -/
inductive MeshAllowanceChecks (meshes : CheckedDirectMeshes depth diameter parents)
    (target : Fraction.Rational) : List (Basic.Differential genus) → Type
  /-- The empty target-differential list needs no allowance checks. -/ | nil : MeshAllowanceChecks meshes target []
  /-- Retain the exact current allowance value, its doubled budget inequality and the checked tail. -/ | cons
    {differential : Basic.Differential genus} {remaining : List (Basic.Differential genus)}
      (value : Fraction.Rational) (value_eq : value = meshes.aggregateAllowanceFor differential)
      (twice_le : 2 * value ≤ target)
      (tail : MeshAllowanceChecks meshes target remaining) :
      MeshAllowanceChecks meshes target (differential :: remaining)

constructive_injectivity MeshAllowanceChecks

namespace MeshAllowanceChecks

set_option genInjectivity false in
/-- An excessive doubled-allowance value, retaining every preceding successful target check.

The failing entry stores the exact mesh allowance and proof that its budget inequality fails; later constructors retain
successful values for earlier differentials. -/
inductive Failure (meshes : CheckedDirectMeshes depth diameter parents)
    (target : Fraction.Rational) : List (Basic.Differential genus) → Type
  /-- Retain the exact allowance value and proof that its doubled budget inequality fails. -/ | excessive (differential
    : Basic.Differential genus) (remaining : List (Basic.Differential genus))
      (value : Fraction.Rational) (value_eq : value = meshes.aggregateAllowanceFor differential)
      (violated : ¬ 2 * value ≤ target) : Failure meshes target (differential :: remaining)
  /-- Retain the exact successful current value and locate the excessive value in the original target tail. -/ | later
    (differential : Basic.Differential genus) {remaining : List (Basic.Differential genus)}
      (value : Fraction.Rational) (value_eq : value = meshes.aggregateAllowanceFor differential)
      (enough : 2 * value ≤ target) (failure : Failure meshes target remaining) :
      Failure meshes target (differential :: remaining)

constructive_injectivity Failure

/-- Check each target differential's actual mesh allowance and retain its exact scalar value.

An excessive value records the violated doubled-allowance inequality; earlier successful values remain in the failure
chain or the completed checks. -/
@[expose] public def checkRaw (meshes : CheckedDirectMeshes depth diameter parents) (target : Fraction.Rational) :
    (targets : List (Basic.Differential genus)) →
      Except (Failure meshes target targets) (MeshAllowanceChecks meshes target targets)
  | [] => .ok .nil
  | differential :: remaining =>
      let value := meshes.aggregateAllowanceFor differential
      if enough : 2 * value ≤ target then
        match checkRaw meshes target remaining with
        | .error failure => .error (.later differential value rfl enough failure)
        | .ok tail => .ok (.cons value rfl enough tail)
      else .error (.excessive differential remaining value rfl enough)

set_option genInjectivity false in
/-- Geometry and request-binding equalities for `Inconclusive`. -/
structure InconclusiveLaws (meshes : CheckedDirectMeshes depth diameter parents)
    (target : Fraction.Rational) (geometry : CheckedDirectMeshes depth diameter parents)
    (attemptedDepth : Nat) (requestedDiameter requestedTarget : Fraction.Rational) : Prop where
  /-- The retained geometry equals the exact meshes that were checked. -/
  geometry_eq : geometry = meshes
  /-- The recorded attempted depth is the original requested depth. -/
  attemptedDepth_eq : attemptedDepth = depth
  /-- The recorded diameter is the original requested diameter. -/
  requestedDiameter_eq : requestedDiameter = diameter
  /-- The recorded allowance budget equals the original requested target. -/
  requestedTarget_eq : requestedTarget = target

set_option genInjectivity false in
/-- The retained geometry and exact request of an unresolved allowance check.

Equalities bind depth, diameter, target and geometry to the original inputs, and the observed equation identifies the
exact excessive-value failure. -/
structure Inconclusive (meshes : CheckedDirectMeshes depth diameter parents)
    (target : Fraction.Rational) (targets : List (Basic.Differential genus)) where
  /-- The original checked meshes retained for reuse after an allowance failure. -/ geometry : CheckedDirectMeshes depth
    diameter parents
  /-- The dyadic depth used by this actual attempt. -/ attemptedDepth : Nat
  /-- The root diameter used by this actual attempt. -/ requestedDiameter : Fraction.Rational
  /-- The allowance budget used by this actual attempt. -/ requestedTarget : Fraction.Rational
  /-- The excessive-value report for the exact retained geometry and target family. -/ failure : Failure geometry
    requestedTarget targets
  /-- The exact raw allowance check returned this retained failure. -/ observed : checkRaw geometry
    requestedTarget targets = .error failure
  /-- The geometry and request-binding equalities for the retained attempt fields. -/
  laws : InconclusiveLaws meshes target geometry attemptedDepth requestedDiameter requestedTarget

constructive_injectivity Inconclusive

namespace Inconclusive

/-- The retained geometry equals the exact meshes that were checked. -/
theorem geometry_eq {meshes : CheckedDirectMeshes depth diameter parents}
    {target : Fraction.Rational} {targets : List (Basic.Differential genus)}
    (report : Inconclusive meshes target targets) :
    report.geometry = meshes :=
  report.laws.geometry_eq

/-- The recorded attempted depth is the original requested depth. -/
theorem attemptedDepth_eq {meshes : CheckedDirectMeshes depth diameter parents}
    {target : Fraction.Rational} {targets : List (Basic.Differential genus)}
    (report : Inconclusive meshes target targets) :
    report.attemptedDepth = depth :=
  report.laws.attemptedDepth_eq

/-- The recorded diameter is the original requested diameter. -/
theorem requestedDiameter_eq {meshes : CheckedDirectMeshes depth diameter parents}
    {target : Fraction.Rational} {targets : List (Basic.Differential genus)}
    (report : Inconclusive meshes target targets) :
    report.requestedDiameter = diameter :=
  report.laws.requestedDiameter_eq

/-- The recorded allowance budget equals the original requested target. -/
theorem requestedTarget_eq {meshes : CheckedDirectMeshes depth diameter parents}
    {target : Fraction.Rational} {targets : List (Basic.Differential genus)}
    (report : Inconclusive meshes target targets) :
    report.requestedTarget = target :=
  report.laws.requestedTarget_eq

end Inconclusive

/-- Return all retained allowance checks or the original geometry with its exact excessive-value report.

The observed raw-check equation binds the report to the actual target-family check; the retained geometry can be reused.
-/
@[expose] def attempt (meshes : CheckedDirectMeshes depth diameter parents) (target : Fraction.Rational)
    (targets : List (Basic.Differential genus)) :
    Except (Inconclusive meshes target targets) (MeshAllowanceChecks meshes target targets) :=
  match observed : checkRaw meshes target targets with
  | .ok checks => .ok checks
  | .error failure => .error
      { geometry := meshes
        attemptedDepth := depth
        requestedDiameter := diameter
        requestedTarget := target
        failure := failure
        observed := observed
        laws := ⟨rfl, rfl, rfl, rfl⟩ }

/-- An inconclusive allowance report reproduces the exact allowance-attempt error result. -/
theorem Inconclusive.attempt_error
    {meshes : CheckedDirectMeshes depth diameter parents} {target : Fraction.Rational}
    {targets : List (Basic.Differential genus)} (report : Inconclusive meshes target targets) :
    attempt meshes target targets = .error report := by
  cases report with
  | mk geometry attemptedDepth requestedDiameter requestedTarget failure observed laws =>
      rcases laws with ⟨geometryEq, depthEq, diameterEq, targetEq⟩
      cases geometryEq
      cases depthEq
      cases diameterEq
      cases targetEq
      unfold attempt
      split
      · rename_i checks found
        have impossible := found.symm.trans observed
        cases impossible
      · rename_i other found
        have equal : other = failure := Except.error.inj (found.symm.trans observed)
        cases equal
        rfl

/-- Build retained allowance checks from supplied bounds for every listed differential. -/
@[expose] def ofBounds (meshes : CheckedDirectMeshes depth diameter parents) (target : Fraction.Rational) :
    (targets : List (Basic.Differential genus)) →
    (∀ differential ∈ targets, 2 * meshes.aggregateAllowanceFor differential ≤ target) →
    MeshAllowanceChecks meshes target targets
  | [], _ => .nil
  | differential :: remaining, bound =>
      .cons (meshes.aggregateAllowanceFor differential) rfl
        (bound differential (List.mem_cons_self))
        (ofBounds meshes target remaining
          (fun differential member => bound differential (List.mem_cons_of_mem _ member)))

/-- Read the doubled aggregate-allowance budget bound for a differential in the checked list. -/
theorem bound {meshes : CheckedDirectMeshes depth diameter parents} {target : Fraction.Rational}
    {targets : List (Basic.Differential genus)} (checks : MeshAllowanceChecks meshes target targets)
    (differential : Basic.Differential genus) (member : differential ∈ targets) :
    2 * meshes.aggregateAllowanceFor differential ≤ target := by
  induction checks with
  | nil => exact False.elim (List.not_mem_nil member)
  | @cons head remaining value valueEq twice tail ih =>
      rcases Membership.mem_cons.mp member with equal | later
      · subst differential
        rw [← valueEq]
        exact twice
      · exact ih later

end MeshAllowanceChecks

namespace MeshAllowanceChecks

/-- Read a cached allowance by differential index, computing the original mesh allowance if the list has no matching
entry. -/
@[expose] def amount {meshes : CheckedDirectMeshes depth diameter parents} {target : Fraction.Rational}
    (differential : Basic.Differential genus) :
    {targets : List (Basic.Differential genus)} → MeshAllowanceChecks meshes target targets → Fraction.Rational
  | [], .nil => meshes.aggregateAllowanceFor differential
  | head :: _, .cons value _ _ tail =>
      if differential.index = head.index then value else tail.amount differential

/-- Reading a cached allowance always returns the exact aggregate allowance of the original meshes for that
differential. -/
theorem amount_eq {meshes : CheckedDirectMeshes depth diameter parents} {target : Fraction.Rational}
    {targets : List (Basic.Differential genus)} (checks : MeshAllowanceChecks meshes target targets)
    (differential : Basic.Differential genus) :
    checks.amount differential = meshes.aggregateAllowanceFor differential := by
  induction checks with
  | nil => rfl
  | @cons head remaining value valueEq twice tail ih =>
      simp only [amount]
      split
      · rename_i indexEqual
        have equal : differential = head := by
          cases differential
          cases head
          congr
        subst differential
        exact valueEq
      · exact ih

end MeshAllowanceChecks

set_option genInjectivity false in
/-- A positive diameter and depth with checked original meshes and allowance checks for the target family.

The dependent checks refer to the exact retained meshes and requested budget, so the selected geometry is the geometry
that paid the bounds. -/
structure CheckedSelection (parents : List (CenteredEdge curve source))
    (targets : List (Basic.Differential genus)) (target : Fraction.Rational) where
  /-- The retained requested root diameter indexing the checked construction. -/ rootDiameter : Fraction.Rational
  /-- The retained requested root diameter is strictly positive. -/ positive : 0 < rootDiameter
  /-- The retained common dyadic subdivision depth. -/ depth : Nat
  /-- The original checked meshes indexed by the retained parents, depth and diameter. -/ meshes : CheckedDirectMeshes
    depth rootDiameter parents
  /-- Retained actual-allowance checks on these exact meshes for every requested differential. -/ allowances :
    MeshAllowanceChecks meshes target targets

constructive_injectivity CheckedSelection

open Purelib.Integration.Polynomial.Gaussian.Path in
/-- Construct a checked selection using a provably sufficient common geometric and accuracy depth.

The positive accuracy is derived from the target-family coefficient sum; the retained meshes are checked against every
listed differential's doubled aggregate allowance. -/
@[expose] def uniformSelection (parents : List (CenteredEdge curve source))
    (proper : PreparedDyadicRefinements.AllParentsProper parents)
    (targets : List (Basic.Differential genus)) (target : Fraction.Rational) (positive : 0 < target) :
    CheckedSelection parents targets target := by
  let accuracy := differentialRefinementAccuracy parents targets target
  have accuracyPositive : 0 < accuracy :=
    differentialRefinementAccuracy_positive parents targets positive
  let depth := max (commonSufficientDepth accuracy parents) (commonAccuracyDepth accuracy parents)
  have clearanceEnough : commonSufficientDepth accuracy parents ≤ depth := Data.Nat.Order.le_max_left _ _
  have accuracyEnough : commonAccuracyDepth accuracy parents ≤ depth := Data.Nat.Order.le_max_right _ _
  let meshes := CheckedDirectMeshes.uniform depth accuracy accuracyPositive parents proper clearanceEnough
  refine ⟨accuracy, accuracyPositive, depth, meshes,
    MeshAllowanceChecks.ofBounds meshes target targets ?_⟩
  intro differential member
  let blocks := recastSynchronizedDirectBlockRefinementAtDepth differential
    accuracy accuracyPositive depth parents proper clearanceEnough
  have childrenEqual : (meshes.recast differential).toBlocks.children = blocks.children := by
    rw [meshes.recast_children, CheckedDirectMeshes.uniform_toBlocks,
      recastSynchronizedDirectBlockRefinementAtDepth_children]
  have allowanceEqual : meshes.aggregateAllowanceFor differential =
      (Basic.PathModel.mk blocks.models).aggregateAllowance := by
    rw [meshes.aggregateAllowanceFor_eq, (meshes.recast differential).toBlocks.models_eq_children_map,
      childrenEqual, ← blocks.models_eq_children_map]
  rw [allowanceEqual]
  have recastEnough : commonAccuracyDepth accuracy (parents.map (recastCenteredEdge differential)) ≤ depth := by
    simpa only [commonAccuracyDepth_map_recast] using accuracyEnough
  exact blocks.twice_modelAllowance_le_refinementError.trans
    ((blocks.aggregateRefinementError_le_accuracy accuracyPositive recastEnough).trans
      (differentialRefinementAccuracy_mul_coefficient_le parents targets differential member positive))

/-- The retained edge movement times sixty-four times its prepared point and root error coefficients for a target
differential. -/
@[expose] def preparedEdgeForecast (differential : Basic.Differential genus)
    (prepared : PreparedSubdivisionModelCore.PreparedEdge curve source) : Fraction.Rational :=
  let edge := recastPreparedEdge differential prepared
  edge.pointMovement * (64 *
    (edge.preparedPointErrorCoefficient + edge.preparedRootErrorCoefficient))

/-- Sum prepared-edge refinement forecasts over the original parent list for one differential. -/
@[expose] def preparedForecast (differential : Basic.Differential genus) :
    List (CenteredEdge curve source) → Fraction.Rational
  | [] => 0
  | parent :: remaining =>
      preparedEdgeForecast differential parent.edge + preparedForecast differential remaining

/-- Sum the prepared parent forecasts over the requested differential family. -/
@[expose] def familyForecast (parents : List (CenteredEdge curve source)) :
    List (Basic.Differential genus) → Fraction.Rational
  | [] => 0
  | differential :: remaining => preparedForecast differential parents + familyForecast parents remaining

section
open Purelib.Approximation.Rational
/-- Try a finite sequence of direct mesh and actual allowance checks.

A geometry failure increases depth; an allowance failure increases both depth and root precision. Success retains the
exact meshes and allowance checks, while exhausted fuel returns no selection. -/
@[expose] def searchSelection (parents : List (CenteredEdge curve source))
    (proper : PreparedDyadicRefinements.AllParentsProper parents)
    (targets : List (Basic.Differential genus)) (target : Fraction.Rational) :
    Nat → Nat → Nat → Option (CheckedSelection parents targets target)
  | 0, _, _ => none
  | fuel + 1, depth, rootBits =>
      let diameter := quarterRadius 1 rootBits
      have positive : 0 < diameter := quarterRadius_pos (by decide) rootBits
      match CheckedDirectMeshes.attempt depth diameter positive parents proper with
      | .error _report => searchSelection parents proper targets target fuel (depth + 1) rootBits
      | .ok meshes =>
          match MeshAllowanceChecks.attempt meshes target targets with
          | .error _report => searchSelection parents proper targets target fuel (depth + 1) (rootBits + 1)
          | .ok allowances => some ⟨diameter, positive, depth, meshes, allowances⟩

/-- Choose the initial quarter-radius index from the forecast budget, reduced by two with natural subtraction. -/
@[expose] def proposedRootBits (parentCount : Nat) (forecast target : Fraction.Rational) : Nat :=
  let coefficient := Fraction.Cast.fromInt (Int.ofNat parentCount) * forecast
  Geometric.Search.firstQuarterBelow 1 0 (target / (coefficient + 1)) - 2

end

/-- The initial root-index heuristic returns three and zero for the two stated exact rational cases. -/
theorem proposedRootBits_regressions :
    proposedRootBits 1 1023 2 = 3 ∧ proposedRootBits 1 0 2 = 0 := by
  decide +kernel

/-- Select checked meshes by an eight-step forecast-guided search, with a proved uniform construction as fallback.

Every returned selection carries the original mesh geometry and exact allowance checks for the requested positive
budget. -/
@[expose] def checkedDirectSelection (parents : List (CenteredEdge curve source))
    (proper : PreparedDyadicRefinements.AllParentsProper parents)
    (targets : List (Basic.Differential genus)) (target : Fraction.Rational) (positive : 0 < target) :
    CheckedSelection parents targets target :=
  let rootBits := proposedRootBits parents.length (familyForecast parents targets) target
  match searchSelection parents proper targets target 8 0 rootBits with
  | some selected => selected
  | none => uniformSelection parents proper targets target positive

set_option genInjectivity false in
/-- A checked target-family refinement retaining meshes, allowances and the exact blocks converted from those meshes.

The shared positive diameter and depth index both representations; the block equality prevents replacing the geometry
after the allowance checks. -/
structure DifferentialAccurateDirectRefinement
    (parents : List (CenteredEdge curve source))
    (targets : List (Basic.Differential genus)) (target : Fraction.Rational) where
  /-- The retained requested root diameter indexing the checked construction. -/ rootDiameter : Fraction.Rational
  /-- The retained requested root diameter is strictly positive. -/ rootDiameterPositive : 0 < rootDiameter
  /-- The retained common dyadic subdivision depth. -/ depth : Nat
  /-- The original checked meshes indexed by the retained parents, depth and diameter. -/ meshes : CheckedDirectMeshes
    depth rootDiameter parents
  /-- Retained actual-allowance checks on these exact meshes for every requested differential. -/ allowances :
    MeshAllowanceChecks meshes target targets
  /-- The synchronized direct blocks obtained from the retained checked meshes. -/ blocks :
    SynchronizedDirectBlockRefinement depth rootDiameter parents
  /-- The retained blocks equal conversion of the exact meshes whose allowances were checked. -/ blocks_eq : blocks =
    meshes.toBlocks

constructive_injectivity DifferentialAccurateDirectRefinement

/-- Package the checked selection and its exact converted blocks as a target-family refinement. -/
@[expose] def differentialAccurateDirectRefinement
    (parents : List (CenteredEdge curve source))
    (proper : PreparedDyadicRefinements.AllParentsProper parents)
    (targets : List (Basic.Differential genus)) (target : Fraction.Rational) (positive : 0 < target) :
    DifferentialAccurateDirectRefinement parents targets target :=
  let selected := checkedDirectSelection parents proper targets target positive
  { rootDiameter := selected.rootDiameter
    rootDiameterPositive := selected.positive
    depth := selected.depth
    meshes := selected.meshes
    allowances := selected.allowances
    blocks := selected.meshes.toBlocks
    blocks_eq := rfl }

namespace DifferentialAccurateDirectRefinement

variable {targets : List (Basic.Differential genus)} {target :
  Fraction.Rational}

/-- Recast the retained checked meshes to a differential and convert those same meshes into synchronized blocks. -/
@[expose] def recastBlocks (result : DifferentialAccurateDirectRefinement parents targets target)
    (differential : Basic.Differential genus) :
    SynchronizedDirectBlockRefinement result.depth result.rootDiameter
      (parents.map (recastCenteredEdge differential)) :=
  (result.meshes.recast differential).toBlocks

/-- The recast blocks contain exactly the original result's children recast to the target differential. -/
@[simp] theorem recastBlocks_children
    (result : DifferentialAccurateDirectRefinement parents targets target)
    (differential : Basic.Differential genus) :
    (result.recastBlocks differential).children =
      result.blocks.children.map (recastCenteredEdge differential) := by
  rw [result.blocks_eq]
  exact result.meshes.recast_children differential

/-- Read the checked result's cached aggregate allowance for a differential. -/
@[expose] def allowanceFor (result : DifferentialAccurateDirectRefinement parents targets target)
    (differential : Basic.Differential genus) : Fraction.Rational :=
  result.allowances.amount differential

open Purelib.Integration.Polynomial.Gaussian.Path in
/-- The cached allowance equals the aggregate allowance of the result's exact recast child models. -/
theorem allowanceFor_eq (result : DifferentialAccurateDirectRefinement parents targets target)
    (differential : Basic.Differential genus) :
    result.allowanceFor differential =
      (Basic.PathModel.mk
        ((result.blocks.children.map (recastCenteredEdge differential)).map
          PreparedSubdivisionModelCore.CenteredEdge.model)).aggregateAllowance := by
  rw [allowanceFor, result.allowances.amount_eq, result.meshes.aggregateAllowanceFor_eq]
  exact congrArg (fun models =>
    (Basic.PathModel.mk models).aggregateAllowance)
    ((result.recastBlocks differential).models_eq_children_map.trans
      (congrArg (List.map PreparedSubdivisionModelCore.CenteredEdge.model)
        (result.recastBlocks_children differential)))

/-- For a listed target differential, twice the result's cached allowance fits the requested budget. -/
theorem twice_allowanceFor_le
    (result : DifferentialAccurateDirectRefinement parents targets target)
    (differential : Basic.Differential genus) (member : differential ∈ targets) :
    2 * result.allowanceFor differential ≤ target := by
  rw [allowanceFor, result.allowances.amount_eq]
  exact result.allowances.bound differential member

/-- Read a compatible constant-path refinement between the original recast parent models and exact recast child models.

The conversion transports only the proved child-list equality, preserving the retained mesh geometry and root
comparisons. -/
@[expose] def compatible (result : DifferentialAccurateDirectRefinement parents targets target)
    (differential : Basic.Differential genus) :
    CompatibleConstantPathRefinement
      ((parents.map (recastCenteredEdge differential)).map
        PreparedSubdivisionModelCore.CenteredEdge.model)
      ((result.blocks.children.map (recastCenteredEdge differential)).map
        PreparedSubdivisionModelCore.CenteredEdge.model) :=
  castCompatibleChildren (result.recastBlocks differential).toCompatibleChildren
    (congrArg (List.map PreparedSubdivisionModelCore.CenteredEdge.model)
      (result.recastBlocks_children differential))

open Purelib.Integration.Polynomial.Gaussian.Path
/-- The checked child models' aggregate allowance fits the requested target budget. -/
theorem modelAllowance_le
    (result : DifferentialAccurateDirectRefinement parents targets target)
    (differential : Basic.Differential genus) (member : differential ∈ targets) :
    (Basic.PathModel.mk
      ((result.blocks.children.map (recastCenteredEdge differential)).map
        PreparedSubdivisionModelCore.CenteredEdge.model)).aggregateAllowance ≤ target := by
  rw [← result.allowanceFor_eq differential]
  have nonnegative : 0 ≤ result.allowanceFor differential := by
    rw [result.allowanceFor_eq]
    exact Basic.PathModel.aggregateAllowance_nonneg _
  have twice : result.allowanceFor differential ≤ 2 * result.allowanceFor differential := by
    calc
      result.allowanceFor differential ≤
          result.allowanceFor differential + result.allowanceFor differential :=
        le_add_of_nonneg_right nonnegative
      _ = _ := by ring1
  exact twice.trans (result.twice_allowanceFor_le differential member)

/-- The refinement comparison allowance is bounded by twice the original parent-model allowance plus the requested
target budget. -/
theorem comparisonAllowance_le
    (result : DifferentialAccurateDirectRefinement parents targets target)
    (differential : Basic.Differential genus) (member : differential ∈ targets) :
    (PathModel.CompatibleConstantPathRefinement.comparisonAllowance (result.compatible
      differential)) ≤
      2 * (Basic.PathModel.mk
        ((parents.map (recastCenteredEdge differential)).map
          PreparedSubdivisionModelCore.CenteredEdge.model)).aggregateAllowance + target := by
  rw [compatible, castCompatibleChildren_comparisonAllowance_eq,
    (result.recastBlocks differential).toCompatibleChildren_comparisonAllowance_eq]
  have bound := (result.recastBlocks differential).comparisonAllowance_le_actual
  have enough : 2 * (Basic.PathModel.mk
      (result.recastBlocks differential).models).aggregateAllowance ≤ target := by
    rw [(result.recastBlocks differential).models_eq_children_map,
      result.recastBlocks_children, ← result.allowanceFor_eq]
    exact result.twice_allowanceFor_le differential member
  exact bound.trans (add_le_add le_rfl enough)

end DifferentialAccurateDirectRefinement

section
open Purelib.Integration.Polynomial.Gaussian.Path
/-- Recasting centered edges to their own differential preserves their models' total weighted allowance. -/
private theorem recastCenteredEdges_self_totalWeightedAllowance {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {source : Basic.Differential genus} :
    forall parents : List (CenteredEdge curve source),
      (Basic.PathModel.mk
        ((parents.map
          (recastCenteredEdge
            source)).map
              PreparedSubdivisionModelCore.CenteredEdge.model)).totalWeightedAllowance =
        (Basic.PathModel.mk
          (parents.map
            PreparedSubdivisionModelCore.CenteredEdge.model)).totalWeightedAllowance
  | [] => rfl
  | parent :: remaining => by
      have tailEqual :=
        recastCenteredEdges_self_totalWeightedAllowance remaining
      simp only [Basic.PathModel.totalWeightedAllowance_eq_foldr] at tailEqual
      change
        ((remaining.map
          (recastCenteredEdge
            source)).map
              PreparedSubdivisionModelCore.CenteredEdge.model).foldr
                (fun cell total => cell.weightedAllowance + total) 0 =
          (remaining.map
            PreparedSubdivisionModelCore.CenteredEdge.model).foldr
              (fun cell total => cell.weightedAllowance + total) 0 at tailEqual
      simp only [Basic.PathModel.totalWeightedAllowance_eq_foldr]
      simp only [List.map, List.foldr_cons]
      rw [recastCenteredEdge_self_weightedAllowance,
        tailEqual]

/-- Recasting centered edges to their own differential preserves their models' aggregate allowance. -/
theorem recastCenteredEdges_self_aggregateAllowance {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {source : Basic.Differential genus}
    (parents : List (CenteredEdge curve source)) :
    (Basic.PathModel.mk
      ((parents.map
        (recastCenteredEdge
          source)).map
            PreparedSubdivisionModelCore.CenteredEdge.model)).aggregateAllowance =
      (Basic.PathModel.mk
        (parents.map
          PreparedSubdivisionModelCore.CenteredEdge.model)).aggregateAllowance := by
  unfold Basic.PathModel.aggregateAllowance
  change
    (↑(((parents.map
      (recastCenteredEdge
        source)).map
          PreparedSubdivisionModelCore.CenteredEdge.model).length) : Fraction.Rational) * _ =
      (↑((parents.map
        PreparedSubdivisionModelCore.CenteredEdge.model).length) : Fraction.Rational) * _
  simp only [Map.length_map]
  rw [recastCenteredEdges_self_totalWeightedAllowance]

end

set_option genInjectivity false in
/-- A checked direct refinement whose target family contains the original differential alone.

The inherited construction retains the exact checked meshes, child blocks and doubled-allowance budget for that
differential. -/
structure AccurateDirectRefinement (parents : List (CenteredEdge curve source)) (target : Fraction.Rational)
    extends DifferentialAccurateDirectRefinement parents [source] target

constructive_injectivity AccurateDirectRefinement

/-- Construct a checked direct refinement for the original differential and a positive target budget. -/
@[expose] def accurateDirectRefinement (parents : List (CenteredEdge curve source))
    (proper : PreparedDyadicRefinements.AllParentsProper parents)
    (target : Fraction.Rational) (positive : 0 < target) : AccurateDirectRefinement parents target :=
  ⟨differentialAccurateDirectRefinement parents proper [source] target positive⟩

namespace AccurateDirectRefinement

variable {target : Fraction.Rational}

/-- Read the checked result's cached aggregate allowance for a differential. -/
@[expose] def allowanceFor (result : AccurateDirectRefinement parents target)
    (differential : Basic.Differential genus) : Fraction.Rational :=
  result.toDifferentialAccurateDirectRefinement.allowanceFor differential

open Purelib.Integration.Polynomial.Gaussian.Path
/-- The cached allowance equals the aggregate allowance of the result's exact recast child models. -/
theorem allowanceFor_eq (result : AccurateDirectRefinement parents target)
    (differential : Basic.Differential genus) :
    result.allowanceFor differential =
      (Basic.PathModel.mk
        ((result.blocks.children.map (recastCenteredEdge differential)).map
          PreparedSubdivisionModelCore.CenteredEdge.model)).aggregateAllowance :=
  result.toDifferentialAccurateDirectRefinement.allowanceFor_eq differential

/-- Twice the retained child models' aggregate allowance fits the original differential's target budget. -/
theorem twice_modelAllowance_le (result : AccurateDirectRefinement parents target) :
    2 * (Basic.PathModel.mk result.blocks.models).aggregateAllowance ≤ target := by
  have bound := result.toDifferentialAccurateDirectRefinement.twice_allowanceFor_le
    source (List.mem_cons_self)
  rw [result.toDifferentialAccurateDirectRefinement.allowanceFor_eq,
    recastCenteredEdges_self_aggregateAllowance,
    ← result.blocks.models_eq_children_map] at bound
  exact bound

/-- The checked child models' aggregate allowance fits the requested target budget. -/
theorem modelAllowance_le (result : AccurateDirectRefinement parents target) :
    (Basic.PathModel.mk
      (result.blocks.children.map PreparedSubdivisionModelCore.CenteredEdge.model)).aggregateAllowance ≤
      target := by
  have bound := result.toDifferentialAccurateDirectRefinement.modelAllowance_le
    source (List.mem_cons_self)
  rw [recastCenteredEdges_self_aggregateAllowance] at bound
  exact bound

/-- The refinement comparison allowance is bounded by twice the original parent-model allowance plus the requested
target budget. -/
theorem comparisonAllowance_le (result : AccurateDirectRefinement parents target) :
    (PathModel.CompatibleConstantPathRefinement.comparisonAllowance result.blocks.toCompatible) ≤
      2 * (Basic.PathModel.mk
        (parents.map PreparedSubdivisionModelCore.CenteredEdge.model)).aggregateAllowance + target :=
  result.blocks.comparisonAllowance_le_actual.trans
    (add_le_add le_rfl result.twice_modelAllowance_le)

/-- The child-list form of the compatible refinement has comparison allowance at most twice the original parent
allowance plus the target. -/
theorem comparisonAllowanceChildren_le (result : AccurateDirectRefinement parents target) :
    (PathModel.CompatibleConstantPathRefinement.comparisonAllowance
      result.blocks.toCompatibleChildren) ≤
      2 * (Basic.PathModel.mk
        (parents.map PreparedSubdivisionModelCore.CenteredEdge.model)).aggregateAllowance + target := by
  rw [result.blocks.toCompatibleChildren_comparisonAllowance_eq]
  exact result.comparisonAllowance_le

end AccurateDirectRefinement

end CheckedAccuracySelection



namespace DirectRefinementState

/-- Recast the original state to a target differential while preserving its lifted endpoints and original geometric
chain. -/
@[expose] def recast {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {source : Basic.Differential genus}
    (target : Basic.Differential genus)
    (state : DirectRefinementState curve source) :
    DirectRefinementState curve target where
  start := state.start
  finish := state.finish
  parents := state.parents.map (recastCenteredEdge target)
  proper := allParentsProper_map_recast state.proper
  chain := state.chain.recast target

/-- Recasting the differential preserves the original lifted starting point. -/
@[simp] theorem recast_start {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {source : Basic.Differential genus}
    (target : Basic.Differential genus)
    (state : DirectRefinementState curve source) :
    (state.recast target).start = state.start := rfl

/-- Recasting the differential preserves the original lifted finishing point. -/
@[simp] theorem recast_finish {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {source : Basic.Differential genus}
    (target : Basic.Differential genus)
    (state : DirectRefinementState curve source) :
    (state.recast target).finish = state.finish := rfl

/-- Replace the state's parents by the checked refinement children at a positive target budget.

The child properness and refined chain retain the original lifted endpoints while using the exact blocks selected by the
checked procedure. -/
@[expose] def refine {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus}
    (state : DirectRefinementState curve differential)
    (target : Fraction.Rational) (targetPositive : 0 < target) :
    DirectRefinementState curve differential :=
  let result := accurateDirectRefinement state.parents state.proper target
    targetPositive
  { start := state.start
    finish := state.finish
    parents := result.blocks.children
    proper := result.blocks.childrenProper
    chain := result.blocks.refinedChain state.chain }

open Purelib.Geometry.Path.Gaussian in
/-- Read the lifted path from the original state's retained direct chain. -/
@[expose] def path {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus}
    (state : DirectRefinementState curve differential) :
    Lifted.Basic.LiftedPath 2 state.start state.finish :=
  state.chain.path

/-- Recasting the differential preserves the exact original lifted chain path. -/
theorem path_recast {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {source : Basic.Differential genus}
    (target : Basic.Differential genus)
    (state : DirectRefinementState curve source) :
    (state.recast target).path = state.path :=
  DirectPathChain.path_recast target state.chain

/-- Read uniform algebraic certificates for the state's exact original parent models along its retained path. -/
@[expose] def certificates {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus}
    (state : DirectRefinementState curve differential) :
    Basis.UniformPathCertificates curve differential
      (state.parents.map
        PreparedSubdivisionModelCore.CenteredEdge.model)
      state.path :=
  state.chain.certificates

end DirectRefinementState

section
open Purelib.Integration.Polynomial.Gaussian.Path
/-- The initial model aggregate allowance plus one. -/
@[expose] def directScheduleBase {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus}
    (initial : DirectRefinementState curve differential) : Fraction.Rational :=
  (Basic.PathModel.mk
      (initial.parents.map
        PreparedSubdivisionModelCore.CenteredEdge.model)).aggregateAllowance +
    1

/-- The direct refinement schedule has a strictly positive base.

The retained parent-model allowance is nonnegative. The displayed extra
one makes the same schedule base strictly positive. -/
theorem directScheduleBase_positive {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus}
    (initial : DirectRefinementState curve differential) :
    0 < directScheduleBase initial := by
  unfold directScheduleBase
  exact Arithmetic.add_pos_of_nonneg_of_pos_direct
    (Basic.PathModel.aggregateAllowance_nonneg _)
    (by decide)

end

section
open Purelib.Approximation.Rational
/-- The next-index quarter-radius target from the original schedule base. -/
@[expose] def directScheduleTarget {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus}
    (initial : DirectRefinementState curve differential)
    (index : Nat) : Fraction.Rational :=
  quarterRadius (directScheduleBase initial) (index + 1)

/-- Every direct schedule target is strictly positive. -/
theorem directScheduleTarget_positive {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus}
    (initial : DirectRefinementState curve differential)
    (index : Nat) :
    0 < directScheduleTarget initial index :=
  quarterRadius_pos
    (directScheduleBase_positive initial) (index + 1)

end

/-- Iterate checked direct refinement using the fixed schedule determined by the original state.

Stage zero is the original state; each successor refines the retained preceding stage at its next quarter-radius target.
-/
@[expose] def directRefinementStates {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus}
    (initial : DirectRefinementState curve differential) :
    Nat -> DirectRefinementState curve differential
  | 0 => initial
  | index + 1 =>
      (directRefinementStates initial index).refine
        (directScheduleTarget initial index)
          (directScheduleTarget_positive initial index)

/-- Every scheduled refinement of an originally closed state remains closed. -/
theorem directRefinementStates_closed {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus}
    (initial : DirectRefinementState curve differential)
    (closed : initial.finish = initial.start) :
    forall index,
      (directRefinementStates initial index).finish =
        (directRefinementStates initial index).start
  | 0 => closed
  | index + 1 => directRefinementStates_closed initial closed index

open Purelib.Geometry.Path.Gaussian in
/-- Transport a lifted path along the supplied equality of its finish and start indices. -/
@[expose] public def closeLiftedPath
    {start finish : Lifted.Basic.LiftedPoint 2}
    (path : Lifted.Basic.LiftedPath 2 start finish)
    (closed : finish = start) : Lifted.Basic.LiftedPath 2 start start :=
  closed ▸ path

open Purelib.Geometry.Path.Gaussian in
open Purelib.Integration.Polynomial.Gaussian.Cell in
/-- Transport the original uniform certificates along the supplied path-closing endpoint equality. -/
@[expose] public def closeUniformPathCertificates {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus}
    {cells : List Basic.CellModel}
    {start finish : Lifted.Basic.LiftedPoint 2}
    {path : Lifted.Basic.LiftedPath 2 start finish}
    (certificates : Basis.UniformPathCertificates curve differential
      cells path)
    (closed : finish = start) :
    Basis.UniformPathCertificates curve differential cells
      (closeLiftedPath path closed) := by
  cases closed
  exact certificates

open Purelib.Geometry.Path.Gaussian in
/-- Read the closed lifted path at a scheduled refinement stage of an originally closed state. -/
@[expose] def directRefinementClosedLift {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus}
    (initial : DirectRefinementState curve differential)
    (closed : initial.finish = initial.start)
    (index : Nat) : Lifted.Closed.ClosedLiftedPath 2 := by
  let state := directRefinementStates initial index
  have stateClosed : state.finish = state.start :=
    directRefinementStates_closed initial closed index
  exact
    { basepoint := state.start
      path := closeLiftedPath state.path stateClosed }

/-- Retain uniform certificates for the exact scheduled cells on their closed lifted path. -/
@[expose] def directRefinementClosedCertificates {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus}
    (initial : DirectRefinementState curve differential)
    (closed : initial.finish = initial.start)
    (index : Nat) :
    Basis.UniformPathCertificates curve differential
      ((directRefinementStates initial index).parents.map
        PreparedSubdivisionModelCore.CenteredEdge.model)
      (directRefinementClosedLift initial closed index).path := by
  let state := directRefinementStates initial index
  have stateClosed : state.finish = state.start :=
    directRefinementStates_closed initial closed index
  exact closeUniformPathCertificates state.certificates stateClosed

/-- The checked refinement from a scheduled state's parents at the next fixed schedule target. -/
@[expose] def directScheduledRefinement {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus}
    (initial : DirectRefinementState curve differential)
    (index : Nat) :
    AccurateDirectRefinement
      (directRefinementStates initial index).parents
        (directScheduleTarget initial index) :=
  accurateDirectRefinement
    (directRefinementStates initial index).parents
    (directRefinementStates initial index).proper
    (directScheduleTarget initial index)
    (directScheduleTarget_positive initial index)

open Purelib.Integration.Polynomial.Gaussian.Path in
/-- The path model of the exact parents retained at the requested direct-refinement stage. -/
@[expose] def directRefinementModel {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus}
    (initial : DirectRefinementState curve differential)
    (index : Nat) : Basic.PathModel :=
  Basic.PathModel.mk
    ((directRefinementStates initial index).parents.map
      PreparedSubdivisionModelCore.CenteredEdge.model)

/-- The compatible constant-path refinement between consecutive scheduled models. -/
@[expose] def directRefinementStep {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus}
    (initial : DirectRefinementState curve differential)
    (index : Nat) :
    CompatibleConstantPathRefinement
      (directRefinementModel initial index).cells
      (directRefinementModel initial (index + 1)).cells := by
  change CompatibleConstantPathRefinement
    ((directRefinementStates initial index).parents.map
      PreparedSubdivisionModelCore.CenteredEdge.model)
    ((directScheduledRefinement initial index).blocks.children.map
      PreparedSubdivisionModelCore.CenteredEdge.model)
  exact (directScheduledRefinement initial index).blocks.toCompatibleChildren

section
open Purelib.Approximation.Rational
open Purelib.Integration.Polynomial.Gaussian.Path
/-- Every scheduled model allowance is bounded by the quarter-radius of the original schedule base at that stage. -/
theorem directRefinementModel_allowance_le {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus}
    (initial : DirectRefinementState curve differential) :
    forall (index : Nat),
      (directRefinementModel initial index).aggregateAllowance <=
        quarterRadius
          (directScheduleBase initial) index
  | 0 => by
      unfold directRefinementModel directRefinementStates directScheduleBase
      simp only [quarterRadius_eq_mul_pow, pow_zero,
        Fraction.Field.mul_one_direct]
      exact le_add_of_nonneg_right (by decide)
  | index + 1 => by
      change
        (Basic.PathModel.mk
          ((directScheduledRefinement initial index).blocks.children.map
            PreparedSubdivisionModelCore.CenteredEdge.model)).aggregateAllowance <=
          directScheduleTarget initial index
      exact (directScheduledRefinement initial index).modelAllowance_le

/-- Every scheduled comparison allowance is bounded by the quarter-radius of three times the original schedule base. -/
theorem directRefinementStep_comparisonAllowance_le {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus}
    (initial : DirectRefinementState curve differential)
    (index : Nat) :
    (PathModel.CompatibleConstantPathRefinement.comparisonAllowance (directRefinementStep initial
      index)) <=
      quarterRadius
        (3 * directScheduleBase initial) index := by
  have comparisonBound :=
    (directScheduledRefinement initial index).comparisonAllowanceChildren_le
  have parentBound := directRefinementModel_allowance_le initial index
  have doubledParent :=
    Arithmetic.mul_le_mul_of_nonneg_left_direct parentBound
      (show (0 : Fraction.Rational) <= 2 by decide)
  have targetLeParent : directScheduleTarget initial index <=
      quarterRadius (directScheduleBase initial) index :=
    quarterRadius_antitone
      (directScheduleBase_positive initial).le (Nat.le_succ index)
  change
    (PathModel.CompatibleConstantPathRefinement.comparisonAllowance (directScheduledRefinement
      initial index).blocks.toCompatibleChildren) <=
      quarterRadius
        (3 * directScheduleBase initial) index
  calc
    (PathModel.CompatibleConstantPathRefinement.comparisonAllowance (directScheduledRefinement
      initial index).blocks.toCompatibleChildren) <=
        2 * (directRefinementModel initial index).aggregateAllowance +
          directScheduleTarget initial index := comparisonBound
    _ <= 2 * quarterRadius
            (directScheduleBase initial) index +
          quarterRadius
            (directScheduleBase initial) index :=
      add_le_add doubledParent targetLeParent
    _ = quarterRadius
        (3 * directScheduleBase initial) index := by
      rw [quarterRadius_eq_mul_pow,
        quarterRadius_eq_mul_pow]
      ring1

end

open Purelib.Approximation.Rational in
open Purelib.Integration.Program in
/-- Package the direct scheduled models and their exact compatible steps as a sequential refinement program.

The program uses three times the positive schedule base as its step scale, with the retained initial and comparison
allowance bounds. -/
@[expose] def directSequentialProgram {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus}
    (initial : DirectRefinementState curve differential) :
    Gaussian.Sequential.SequentialCompatibleConstantRefinementProgram where
  model := directRefinementModel initial
  steps := directRefinementStep initial
  stepScale := 3 * directScheduleBase initial
  stepScale_nonneg := Arithmetic.mul_nonneg_direct (by decide)
    (directScheduleBase_positive initial).le
  initialAllowance_le := by
    have initialBound := directRefinementModel_allowance_le initial 0
    have baseNonnegative := (directScheduleBase_positive initial).le
    calc
      (directRefinementModel initial 0).aggregateAllowance <=
          directScheduleBase initial := by
        simpa only [quarterRadius_eq_mul_pow, pow_zero,
          Fraction.Field.mul_one_direct] using initialBound
      _ = 1 * directScheduleBase initial := by ring1
      _ <= 12 * directScheduleBase initial :=
        Arithmetic.mul_le_mul_of_nonneg_right_direct
          (show (1 : Fraction.Rational) <= 12 by decide) baseNonnegative
      _ = 4 * (3 * directScheduleBase initial) := by ring1
  comparisonAllowance_le := directRefinementStep_comparisonAllowance_le initial

/-! ## Common-geometry finite-differential programs -/

section
open Purelib.Integration.Polynomial.Gaussian.Path
/-- Sum aggregate model allowances after recasting the original parent list to each target differential. -/
@[expose] def differentialModelAllowanceSum {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {source : Basic.Differential genus}
    (parents : List (CenteredEdge curve source)) :
    List (Basic.Differential genus) -> Fraction.Rational
  | [] => 0
  | differential :: remaining =>
      (Basic.PathModel.mk
        ((parents.map (recastCenteredEdge differential)).map
          PreparedSubdivisionModelCore.CenteredEdge.model)).aggregateAllowance +
        differentialModelAllowanceSum parents remaining

/-- The sum of recast target-model aggregate allowances is nonnegative. -/
theorem differentialModelAllowanceSum_nonnegative {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {source : Basic.Differential genus}
    (parents : List (CenteredEdge curve source)) :
    forall (targets : List (Basic.Differential genus)),
      0 <= differentialModelAllowanceSum parents targets
  | [] => le_rfl
  | differential :: remaining =>
      add_nonneg
        (Basic.PathModel.aggregateAllowance_nonneg
          (Basic.PathModel.mk
            ((parents.map (recastCenteredEdge differential)).map
              PreparedSubdivisionModelCore.CenteredEdge.model)))
        (differentialModelAllowanceSum_nonnegative parents remaining)

/-- A listed target differential's model allowance is bounded by the full target-family sum. -/
theorem memberModelAllowance_leDifferentialSum {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {source : Basic.Differential genus}
    (parents : List (CenteredEdge curve source))
    (differential : Basic.Differential genus) :
    forall (targets : List (Basic.Differential genus)), differential ∈ targets ->
      (Basic.PathModel.mk
        ((parents.map (recastCenteredEdge differential)).map
          PreparedSubdivisionModelCore.CenteredEdge.model)).aggregateAllowance <=
        differentialModelAllowanceSum parents targets
  | [], member => by cases member
  | head :: remaining, member => by
      rcases Membership.mem_cons.mp member with equal | member
      · subst head
        exact le_add_of_nonneg_right
          (differentialModelAllowanceSum_nonnegative parents remaining)
      · exact
          (memberModelAllowance_leDifferentialSum parents differential
            remaining member).trans
              (le_add_of_nonneg_left
                (Basic.PathModel.aggregateAllowance_nonneg
                  (Basic.PathModel.mk
                    ((parents.map (recastCenteredEdge head)).map
                      PreparedSubdivisionModelCore.CenteredEdge.model))))

end

/-- One plus the initial parent model allowance summed over all target differentials. -/
@[expose] def differentialScheduleBase {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {source : Basic.Differential genus}
    (initial : DirectRefinementState curve source)
    (targets : List (Basic.Differential genus)) : Fraction.Rational :=
  differentialModelAllowanceSum initial.parents targets + 1

/-- The common target-family schedule base is strictly positive.

The original target-family allowance sum is nonnegative. The displayed
extra one makes the common schedule base strictly positive. -/
theorem differentialScheduleBase_positive {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {source : Basic.Differential genus}
    (initial : DirectRefinementState curve source)
    (targets : List (Basic.Differential genus)) :
    0 < differentialScheduleBase initial targets := by
  unfold differentialScheduleBase
  exact Arithmetic.add_pos_of_nonneg_of_pos_direct
    (differentialModelAllowanceSum_nonnegative initial.parents targets)
    (by decide)

section
open Purelib.Approximation.Rational
/-- The next-index quarter-radius budget from the original target-family schedule base. -/
@[expose] def differentialScheduleTarget {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {source : Basic.Differential genus}
    (initial : DirectRefinementState curve source)
    (targets : List (Basic.Differential genus)) (index : Nat) : Fraction.Rational :=
  quarterRadius
    (differentialScheduleBase initial targets) (index + 1)

/-- Every common target-family schedule budget is strictly positive. -/
theorem differentialScheduleTarget_positive {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {source : Basic.Differential genus}
    (initial : DirectRefinementState curve source)
    (targets : List (Basic.Differential genus)) (index : Nat) :
    0 < differentialScheduleTarget initial targets index :=
  quarterRadius_pos
    (differentialScheduleBase_positive initial targets) (index + 1)

end

/-- Iterate checked refinements on common geometry for the fixed target differential family.

Each successor uses the exact selected child blocks and preserves the preceding state's lifted endpoints and chain. -/
@[expose] def differentialRefinementStates {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {source : Basic.Differential genus}
    (initial : DirectRefinementState curve source)
    (targets : List (Basic.Differential genus)) :
    Nat -> DirectRefinementState curve source
  | 0 => initial
  | index + 1 =>
      let current := differentialRefinementStates initial targets index
      let result := differentialAccurateDirectRefinement current.parents
        current.proper targets
          (differentialScheduleTarget initial targets index)
          (differentialScheduleTarget_positive initial targets index)
      { start := current.start
        finish := current.finish
        parents := result.blocks.children
        proper := result.blocks.childrenProper
        chain := result.blocks.refinedChain current.chain }

/-- The checked target-family refinement at one stage of the fixed common schedule. -/
@[expose] def differentialScheduledRefinement {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {source : Basic.Differential genus}
    (initial : DirectRefinementState curve source)
    (targets : List (Basic.Differential genus)) (index : Nat) :
    DifferentialAccurateDirectRefinement
      (differentialRefinementStates initial targets index).parents targets
        (differentialScheduleTarget initial targets index) :=
  differentialAccurateDirectRefinement
    (differentialRefinementStates initial targets index).parents
    (differentialRefinementStates initial targets index).proper targets
    (differentialScheduleTarget initial targets index)
    (differentialScheduleTarget_positive initial targets index)

open Purelib.Integration.Polynomial.Gaussian.Path in
/-- Read one differential's model on the exact geometry retained by a common scheduled stage. -/
@[expose] def differentialRefinementModel {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {source : Basic.Differential genus}
    (initial : DirectRefinementState curve source)
    (targets : List (Basic.Differential genus))
    (differential : Basic.Differential genus) (index : Nat) :
    Basic.PathModel :=
  Basic.PathModel.mk
    (((differentialRefinementStates initial targets index).parents.map
      (recastCenteredEdge differential)).map
        PreparedSubdivisionModelCore.CenteredEdge.model)

/-- Read the compatible refinement between consecutive common-stage models for a differential. -/
@[expose] def differentialRefinementStep {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {source : Basic.Differential genus}
    (initial : DirectRefinementState curve source)
    (targets : List (Basic.Differential genus))
    (differential : Basic.Differential genus) (index : Nat) :
    CompatibleConstantPathRefinement
      (differentialRefinementModel initial targets differential index).cells
      (differentialRefinementModel initial targets differential
        (index + 1)).cells := by
  change CompatibleConstantPathRefinement
    ((((differentialRefinementStates initial targets index).parents.map
      (recastCenteredEdge differential)).map
        PreparedSubdivisionModelCore.CenteredEdge.model))
    (((differentialScheduledRefinement initial targets index).blocks.children.map
      (recastCenteredEdge differential)).map
        PreparedSubdivisionModelCore.CenteredEdge.model)
  exact (differentialScheduledRefinement initial targets index).compatible
    differential

/-- A listed target differential's initial model allowance is bounded by the common schedule base. -/
theorem differentialInitialModelAllowance_le_base {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {source : Basic.Differential genus}
    (initial : DirectRefinementState curve source)
    (targets : List (Basic.Differential genus))
    (differential : Basic.Differential genus) (member : differential ∈ targets) :
    (differentialRefinementModel initial targets differential 0).aggregateAllowance <=
      differentialScheduleBase initial targets := by
  unfold differentialRefinementModel differentialRefinementStates
    differentialScheduleBase
  exact
    (memberModelAllowance_leDifferentialSum initial.parents differential
      targets member).trans (le_add_of_nonneg_right (by decide))

section
open Purelib.Approximation.Rational
open Purelib.Integration.Polynomial.Gaussian.Path
/-- Each listed differential's scheduled model allowance satisfies the common quarter-radius budget. -/
theorem differentialRefinementModel_allowance_le {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {source : Basic.Differential genus}
    (initial : DirectRefinementState curve source)
    (targets : List (Basic.Differential genus))
    (differential : Basic.Differential genus) (member : differential ∈ targets) :
    forall (index : Nat),
      (differentialRefinementModel initial targets differential index).aggregateAllowance <=
        quarterRadius
          (differentialScheduleBase initial targets) index
  | 0 => by
      simpa only [quarterRadius_eq_mul_pow, pow_zero,
        Fraction.Field.mul_one_direct] using
          differentialInitialModelAllowance_le_base initial targets
            differential member
  | index + 1 => by
      change
        (Basic.PathModel.mk
          (((differentialScheduledRefinement initial targets index).blocks.children.map
            (recastCenteredEdge differential)).map
              PreparedSubdivisionModelCore.CenteredEdge.model)).aggregateAllowance <=
          differentialScheduleTarget initial targets index
      exact (differentialScheduledRefinement initial targets index).modelAllowance_le
        differential member

/-- Each listed differential's step comparison allowance is bounded by the quarter-radius of three times the common
base. -/
theorem differentialRefinementStep_comparisonAllowance_le {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {source : Basic.Differential genus}
    (initial : DirectRefinementState curve source)
    (targets : List (Basic.Differential genus))
    (differential : Basic.Differential genus) (member : differential ∈ targets)
    (index : Nat) :
    (PathModel.CompatibleConstantPathRefinement.comparisonAllowance (differentialRefinementStep
      initial targets differential index)) <=
      quarterRadius
        (3 * differentialScheduleBase initial targets) index := by
  let result := differentialScheduledRefinement initial targets index
  have comparisonBound := result.comparisonAllowance_le differential member
  have parentBound := differentialRefinementModel_allowance_le initial
    targets differential member index
  have doubledParent :=
    Arithmetic.mul_le_mul_of_nonneg_left_direct parentBound
      (show (0 : Fraction.Rational) <= 2 by decide)
  have targetLeParent :
      differentialScheduleTarget initial targets index <=
        quarterRadius
          (differentialScheduleBase initial targets) index :=
    quarterRadius_antitone
      (differentialScheduleBase_positive initial targets).le
      (Nat.le_succ index)
  change
    (PathModel.CompatibleConstantPathRefinement.comparisonAllowance (result.compatible
      differential)) <=
      quarterRadius
        (3 * differentialScheduleBase initial targets) index
  calc
    (PathModel.CompatibleConstantPathRefinement.comparisonAllowance (result.compatible
      differential)) <=
        2 * (differentialRefinementModel initial targets differential
          index).aggregateAllowance +
            differentialScheduleTarget initial targets index :=
      comparisonBound
    _ <= 2 * quarterRadius
            (differentialScheduleBase initial targets) index +
          quarterRadius
            (differentialScheduleBase initial targets) index :=
      add_le_add doubledParent targetLeParent
    _ = quarterRadius
        (3 * differentialScheduleBase initial targets) index := by
      rw [quarterRadius_eq_mul_pow,
        quarterRadius_eq_mul_pow]
      ring1

end

open Purelib.Integration.Program in
/-- Package one listed differential's common-geometry schedule as a sequential compatible refinement program.

The models share the original family's selected geometry, while their comparison certificates retain the specified
differential and common step scale. -/
@[expose] def differentialSequentialProgram {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {source : Basic.Differential genus}
    (initial : DirectRefinementState curve source)
    (targets : List (Basic.Differential genus))
    (differential : Basic.Differential genus) (member : differential ∈ targets) :
    Gaussian.Sequential.SequentialCompatibleConstantRefinementProgram
    where
  model := differentialRefinementModel initial targets differential
  steps := differentialRefinementStep initial targets differential
  stepScale := 3 * differentialScheduleBase initial targets
  stepScale_nonneg := Arithmetic.mul_nonneg_direct (by decide)
    (differentialScheduleBase_positive initial targets).le
  initialAllowance_le := by
    have initialBound :=
      differentialInitialModelAllowance_le_base initial targets
        differential member
    have baseNonnegative :=
      (differentialScheduleBase_positive initial targets).le
    calc
      (differentialRefinementModel initial targets differential 0).aggregateAllowance <=
        differentialScheduleBase initial targets := initialBound
      _ = 1 * differentialScheduleBase initial targets := by ring1
      _ <= 12 * differentialScheduleBase initial targets :=
        Arithmetic.mul_le_mul_of_nonneg_right_direct
          (show (1 : Fraction.Rational) <= 12 by decide) baseNonnegative
      _ = 4 * (3 * differentialScheduleBase initial targets) := by ring1
  comparisonAllowance_le :=
    differentialRefinementStep_comparisonAllowance_le initial targets
      differential member

/-- Every common scheduled state retains the original lifted starting point. -/
theorem differentialRefinementStates_start {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {source : Basic.Differential genus}
    (initial : DirectRefinementState curve source)
    (targets : List (Basic.Differential genus)) :
    forall index,
      (differentialRefinementStates initial targets index).start =
        initial.start
  | 0 => rfl
  | index + 1 => differentialRefinementStates_start initial targets index

/-- Every common scheduled state retains the original lifted finishing point. -/
theorem differentialRefinementStates_finish {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {source : Basic.Differential genus}
    (initial : DirectRefinementState curve source)
    (targets : List (Basic.Differential genus)) :
    forall index,
      (differentialRefinementStates initial targets index).finish =
        initial.finish
  | 0 => rfl
  | index + 1 => differentialRefinementStates_finish initial targets index

/-- An initially closed common refinement schedule remains closed at every stage. -/
theorem differentialRefinementStates_closed {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {source : Basic.Differential genus}
    (initial : DirectRefinementState curve source)
    (targets : List (Basic.Differential genus))
    (closed : initial.finish = initial.start) :
    forall index,
      (differentialRefinementStates initial targets index).finish =
        (differentialRefinementStates initial targets index).start
  | index => by
      rw [differentialRefinementStates_finish initial targets index,
        differentialRefinementStates_start initial targets index]
      exact closed

section
open Purelib.Geometry.Path.Gaussian
/-- Read the common scheduled lifted path with its endpoint indices transported to the original endpoints. -/
@[expose] def differentialRefinementPath {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {source : Basic.Differential genus}
    (initial : DirectRefinementState curve source)
    (targets : List (Basic.Differential genus)) (index : Nat) :
    Lifted.Basic.LiftedPath 2 initial.start initial.finish :=
  let state := differentialRefinementStates initial targets index
  (state.path.castStart
    (differentialRefinementStates_start initial targets index)).castFinish
      (differentialRefinementStates_finish initial targets index)

/-- Read the closed lifted path at a common scheduled stage when the original state is closed. -/
@[expose] def differentialRefinementClosedLift {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {source : Basic.Differential genus}
    (initial : DirectRefinementState curve source)
    (targets : List (Basic.Differential genus))
    (closed : initial.finish = initial.start)
    (index : Nat) : Lifted.Closed.ClosedLiftedPath 2 := by
  let state := differentialRefinementStates initial targets index
  have stateClosed : state.finish = state.start :=
    differentialRefinementStates_closed initial targets closed index
  exact
    { basepoint := state.start
      path := closeLiftedPath state.path stateClosed }

end

open Purelib.Geometry.Path.Gaussian in
open Purelib.Integration.Polynomial.Gaussian.Cell in
/-- Transport the original uniform certificates along an equality of lifted paths with the same endpoints. -/
@[expose] public def castUniformPathCertificatesPath {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus}
    {cells : List Basic.CellModel}
    {start finish : Lifted.Basic.LiftedPoint 2}
    {left right : Lifted.Basic.LiftedPath 2 start finish}
    (equal : left = right)
    (certificates : Basis.UniformPathCertificates curve differential
      cells left) :
    Basis.UniformPathCertificates curve differential cells right :=
  equal ▸ certificates

/-- Retain one differential's exact scheduled model certificates on the common path with original endpoint indices. -/
@[expose] def differentialRefinementPathCertificates {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {source : Basic.Differential genus}
    (initial : DirectRefinementState curve source)
    (targets : List (Basic.Differential genus))
    (differential : Basic.Differential genus) (index : Nat) :
    Basis.UniformPathCertificates curve differential
      (differentialRefinementModel initial targets differential index).cells
      (differentialRefinementPath initial targets index) := by
  let state := differentialRefinementStates initial targets index
  have onStatePath : Basis.UniformPathCertificates curve differential
      ((state.parents.map (recastCenteredEdge differential)).map
        PreparedSubdivisionModelCore.CenteredEdge.model)
      state.path :=
    castUniformPathCertificatesPath (state.path_recast differential)
      (state.recast differential).certificates
  exact Basis.UniformPathCertificates.castFinish
    (differentialRefinementStates_finish initial targets index)
      (Basis.UniformPathCertificates.castStart
        (differentialRefinementStates_start initial targets index)
          onStatePath)

/-- Retain one differential's exact scheduled model certificates on the common closed lifted path. -/
@[expose] def differentialRefinementClosedCertificates {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {source : Basic.Differential genus}
    (initial : DirectRefinementState curve source)
    (targets : List (Basic.Differential genus))
    (differential : Basic.Differential genus)
    (closed : initial.finish = initial.start)
    (index : Nat) :
    Basis.UniformPathCertificates curve differential
      (differentialRefinementModel initial targets differential index).cells
      (differentialRefinementClosedLift initial targets closed index).path := by
  let state := differentialRefinementStates initial targets index
  have stateClosed : state.finish = state.start :=
    differentialRefinementStates_closed initial targets closed index
  have onCommonPath : Basis.UniformPathCertificates curve differential
      ((state.parents.map (recastCenteredEdge differential)).map
        PreparedSubdivisionModelCore.CenteredEdge.model)
      state.path :=
    castUniformPathCertificatesPath (state.path_recast differential)
      (state.recast differential).certificates
  exact closeUniformPathCertificates onCommonPath stateClosed



end Purelib.Riemann.Integration.PreparedDirectDyadicRefinements
