module

public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedFragmentCells.Occurrence
public import Purelib.Polynomial.Geometry.Grid.CellContacts.Routes
public import Purelib.Curves.Hyperelliptic.Integration.PreparedDirectDyadicRefinements.CenteredPathChain
import Purelib.Geometry.Path.Gaussian.Lifted.Basic
import Purelib.Polynomial.Geometry.Grid.AxisWalks
import Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions
import Purelib.Curves.Hyperelliptic.Integration.PreparedConstantModels
import Purelib.Data.Gaussian.Basic

/-! # Actual grid-anchor walks through the retained fragment cells

The original axis-partition walk supplies every consecutive point. Cell
contacts join their actual anchors through original shared corners. The
fold never locates a cell again, drops a repeated interval or infers a
root/sheet identity. A literal empty parent word has no fabricated cell.
-/

public section

namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedFragmentCells

open Purelib
open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Path.Gaussian.Lifted.Basic (LiftedPoint)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rectangle (AxisPartition)
open Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions (Interval)
open Purelib.Polynomial.Geometry.Grid
open Purelib.Polynomial.Geometry.Grid.ClearGrid (Cell)
open Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore (CenteredEdge)
open Purelib.Curves.Hyperelliptic.Integration.PreparedDirectDyadicRefinements (CenteredPathChain)
open PreparedPrimitiveSplits (PrimitiveAxes PrimitiveSplits)

variable {genus : Nat} {curve : HyperellipticCurve genus} {differential : Differential genus}
variable {ambient : Box} {grid : ClearGrid curve.polynomial ambient} {axes : PrimitiveAxes grid}

namespace PrimitiveFragmentCells

variable {parent : CenteredEdge curve differential}
variable {partition : AxisPartition 0 1 (axes.parameters parent)}

/-- Walk through the actual fragment-cell anchors from a supplied preceding incident cell.

The same interval walk and stored cell spine are consumed together. The
result retains the actual final cell, its membership and the final point
incidence. No new coordinate or cell search executes.
-/
@[expose] def anchorWalkFrom (previous : Cell curve.polynomial ambient) (previousMember : previous ∈ grid.cells) :
    {lower upper : Data.Rat.Fraction.Rational} →
    (walk : AxisWalks.IncreasingWalk partition.intervals lower upper) →
    (located : PrimitiveFragmentCells axes parent partition walk.edges) →
    previous.box.Contains (parent.edge.point lower) →
    (last : {cell : Cell curve.polynomial ambient //
      cell ∈ grid.cells ∧ cell.box.Contains (parent.edge.point upper)}) ×
      Walks.Walk grid previous.box.anchor last.val.box.anchor
  | _, _, .nil _, located, previousInside => by
      cases located
      exact ⟨⟨previous, previousMember, previousInside⟩, .nil previous.box.anchor⟩
  | _, _, .cons _ _ tail, located, previousInside => by
      cases located with
      | cons first remaining =>
          let incoming := Eq.mp (congrArg (fun point => first.cell.box.Contains point) first.first_eq)
            first.first_inside
          let outgoing := Eq.mp (congrArg (fun point => first.cell.box.Contains point) first.last_eq)
            first.last_inside
          let contact := previous.contactAt first.cell previousMember first.cell_member
            _ previousInside incoming
          let before := contact.anchorWalk previousMember first.cell_member
          let after := anchorWalkFrom first.cell first.cell_member tail remaining outgoing
          exact ⟨after.1, before.append after.2⟩
termination_by structural _ _ walk _ _ => walk

/-- An increasing interval walk with distinct endpoints has an actual first retained cell. -/
@[expose] def anchorWalk {lower upper : Data.Rat.Fraction.Rational}
    (walk : AxisWalks.IncreasingWalk partition.intervals lower upper) (proper : lower < upper)
    (located : PrimitiveFragmentCells axes parent partition walk.edges) :
    (first : {cell : Cell curve.polynomial ambient //
      cell ∈ grid.cells ∧ cell.box.Contains (parent.edge.point lower)}) ×
    (last : {cell : Cell curve.polynomial ambient //
      cell ∈ grid.cells ∧ cell.box.Contains (parent.edge.point upper)}) ×
      Walks.Walk grid first.val.box.anchor last.val.box.anchor := by
  cases walk with
  | nil => exact False.elim ((lt_irrefl _) proper)
  | cons interval member tail =>
      cases located with
      | cons first remaining =>
          let incoming := Eq.mp (congrArg (fun point => first.cell.box.Contains point) first.first_eq)
            first.first_inside
          let outgoing := Eq.mp (congrArg (fun point => first.cell.box.Contains point) first.last_eq)
            first.last_inside
          let after := anchorWalkFrom first.cell first.cell_member tail remaining outgoing
          exact ⟨⟨first.cell, first.cell_member, incoming⟩, after.1, after.2⟩

/-- Read the literal partition walk on its identical cached fragment-cell spine. -/
@[expose] def partitionAnchorWalk (located : PrimitiveFragmentCells axes parent partition partition.intervals) :
    (first : {cell : Cell curve.polynomial ambient //
      cell ∈ grid.cells ∧ cell.box.Contains (parent.edge.point 0)}) ×
    (last : {cell : Cell curve.polynomial ambient //
      cell ∈ grid.cells ∧ cell.box.Contains (parent.edge.point 1)}) ×
      Walks.Walk grid first.val.box.anchor last.val.box.anchor :=
  let retained := Eq.mp (congrArg (PrimitiveFragmentCells axes parent partition) partition.walk_edges.symm) located
  anchorWalk partition.walk partition.proper retained

/-- Read only the first original cached cell, retaining the genuine empty-spine alternative. -/
private def firstCell : {intervals : List Interval} →
    PrimitiveFragmentCells axes parent partition intervals → Option (Cell curve.polynomial ambient)
  | [], .nil => none
  | _, .cons first _ => some first.cell

/-- Whole interval-list transport preserves the SAME first cached cell. -/
private theorem firstCell_cast {first last : List Interval} (equal : first = last)
    (located : PrimitiveFragmentCells axes parent partition first) :
    firstCell (Eq.mp (congrArg (PrimitiveFragmentCells axes parent partition) equal) located) = firstCell located :=
      by
  cases equal
  rfl

/-- The bounded original zero-position read is the SAME cached first cell. -/
private theorem firstCell_at {intervals : List Interval}
    (located : PrimitiveFragmentCells axes parent partition intervals) (index : Fin intervals.length)
    (atFirst : index.val = 0) : firstCell located = some (located.fragmentAt index).cell := by
  cases located with
  | nil => exact Fin.elim0 index
  | cons _first _remaining =>
      rcases index with ⟨index, _bounded⟩
      cases atFirst
      rfl

/-- The actual first anchor-walk cell is the SAME original first cached fragment cell. -/
private theorem anchorWalk_firstCell {lower upper : Data.Rat.Fraction.Rational}
    (walk : AxisWalks.IncreasingWalk partition.intervals lower upper) (proper : lower < upper)
    (located : PrimitiveFragmentCells axes parent partition walk.edges) :
    some (anchorWalk walk proper located).1.val = firstCell located := by
  cases walk with
  | nil => exact False.elim ((lt_irrefl _) proper)
  | cons _interval _member _tail =>
      cases located with
      | cons _first _remaining => rfl

/-- The whole original partition walk starts in the SAME original zero-position cached fragment cell.

The actual walk_edges certificate transports its complete original cell
spine. No cell location, corner route, root query or fragment producer is
executed to obtain this incidence statement.
-/
theorem partitionAnchorWalk_firstCell
    (located : PrimitiveFragmentCells axes parent partition partition.intervals)
    (index : Fin partition.intervals.length) (atFirst : index.val = 0) :
    (partitionAnchorWalk located).1.val = (located.fragmentAt index).cell :=
  Option.some.inj ((anchorWalk_firstCell partition.walk partition.proper
    (Eq.mp (congrArg (PrimitiveFragmentCells axes parent partition) partition.walk_edges.symm) located)).trans
      ((firstCell_cast partition.walk_edges.symm located).trans (firstCell_at located index atFirst)))

end PrimitiveFragmentCells

namespace LocatedPrimitiveSplits

/-- Traverse the same original connected parent chain, retaining its actual final incident cell.

The previous cell is supplied by the literal preceding fragment. Empty
parent tails keep it unchanged, with only the original whole-chain endpoint
equality transported. Every nonempty parent uses its own retained partition.
-/
@[expose] def anchorWalkFrom (previous : Cell curve.polynomial ambient) (previousMember : previous ∈ grid.cells) :
    {parents : List (CenteredEdge curve differential)} → {start finish : LiftedPoint 2} →
    (chain : CenteredPathChain parents (start := start) (finish := finish)) →
    {splits : PrimitiveSplits axes parents} → (located : LocatedPrimitiveSplits axes splits) →
    previous.box.Contains start.coordinate →
    (last : {cell : Cell curve.polynomial ambient //
      cell ∈ grid.cells ∧ cell.box.Contains finish.coordinate}) ×
      Walks.Walk grid previous.box.anchor last.val.box.anchor
  | _, _, _, .nil _, _, .nil, previousInside =>
      ⟨⟨previous, previousMember, previousInside⟩, .nil previous.box.anchor⟩
  | _, _, _, .cons parent tail, _, .cons first remaining, previousInside =>
      let current := PrimitiveFragmentCells.partitionAnchorWalk first
      have incoming : previous.box.Contains (parent.edge.point 0) := by
        rewrite [parent.edge.point_zero]
        exact previousInside
      let contact := previous.contactAt current.1.val previousMember current.1.property.1 _
        incoming current.1.property.2
      let before := (contact.anchorWalk previousMember current.1.property.1).append current.2.2
      have outgoing : current.2.1.val.box.Contains
          (parent.edge.segment.pointAt parent.edge.request.endpoint.parameter) := by
        rewrite [← parent.edge.point_one]
        exact current.2.1.property.2
      let after := anchorWalkFrom current.2.1.val current.2.1.property.1 tail remaining outgoing
      ⟨after.1, before.append after.2⟩
termination_by structural _ _ _ chain _ _ _ => chain

/-- Produce an actual closed same-grid anchor walk from the retained closed parent chain.

A nonempty word uses its literal first fragment cell and its actual final
incident cell. Their closing contact uses the original closed lifted-point
index. The empty case returns only PUnit; no grid point, face or Owner is
invented. This constructs a base-grid walk, not yet a lifted CommonLoop.
-/
@[expose] def closedAnchorWalk :
    {parents : List (CenteredEdge curve differential)} → {point : LiftedPoint 2} →
    (chain : CenteredPathChain parents (start := point) (finish := point)) →
    {splits : PrimitiveSplits axes parents} → (located : LocatedPrimitiveSplits axes splits) →
    PUnit.{1} ⊕ ((first : {cell : Cell curve.polynomial ambient //
      cell ∈ grid.cells ∧ cell.box.Contains point.coordinate}) ×
      Walks.Walk grid first.val.box.anchor first.val.box.anchor)
  | [], _, .nil _, _, .nil => .inl PUnit.unit
  | parent :: _, point, chain, _, .cons first remaining => by
      let current := PrimitiveFragmentCells.partitionAnchorWalk first
      have sourcePoint : parent.edge.point 0 = point.coordinate :=
        parent.edge.point_zero.trans (congrArg (fun value : LiftedPoint 2 => value.coordinate) chain.start_eq)
      have sourceInside : current.1.val.box.Contains point.coordinate :=
        Eq.mp (congrArg (fun value => current.1.val.box.Contains value) sourcePoint) current.1.property.2
      have outgoing : current.2.1.val.box.Contains
          (parent.edge.segment.pointAt parent.edge.request.endpoint.parameter) := by
        rewrite [← parent.edge.point_one]
        exact current.2.1.property.2
      let after := anchorWalkFrom current.2.1.val current.2.1.property.1 chain.remaining remaining outgoing
      let closing := after.1.val.contactAt current.1.val after.1.property.1 current.1.property.1
        point.coordinate after.1.property.2 sourceInside
      let walked := (current.2.2.append after.2).append
        (closing.anchorWalk after.1.property.1 current.1.property.1)
      exact .inr ⟨⟨current.1.val, current.1.property.1, sourceInside⟩, walked⟩

/-- Only a literal empty parent word gives the empty closed-anchor outcome. -/
theorem closedAnchorWalk_empty {parents : List (CenteredEdge curve differential)}
    {point : LiftedPoint 2} (chain : CenteredPathChain parents (start := point) (finish := point))
    {splits : PrimitiveSplits axes parents} (located : LocatedPrimitiveSplits axes splits)
    (token : PUnit.{1}) (empty : closedAnchorWalk chain located = .inl token) : parents = [] := by
  cases parents with
  | nil => rfl
  | cons parent remaining =>
      cases located with
      | cons first rest => cases empty

/-- Remove the impossible empty outcome using the actual retained parent-list certificate.

The closed-walk producer runs once. Its complete positive result is
forwarded unchanged; the negative branch is excluded by a literal list
fact and produces neither a cell nor a Point.
-/
def closedAnchorWalkNonempty {parents : List (CenteredEdge curve differential)} {point : LiftedPoint 2}
    (chain : CenteredPathChain parents (start := point) (finish := point))
    {splits : PrimitiveSplits axes parents} (located : LocatedPrimitiveSplits axes splits)
    (nonempty : parents ≠ []) :
    (first : {cell : Cell curve.polynomial ambient //
      cell ∈ grid.cells ∧ cell.box.Contains point.coordinate}) ×
      Walks.Walk grid first.val.box.anchor first.val.box.anchor :=
  match outcome : closedAnchorWalk chain located with
  | .inl token => False.elim (nonempty (closedAnchorWalk_empty chain located token outcome))
  | .inr actual => actual

/-- A GIVEN nonempty closed-walk result has an actual original parent occurrence.

The complete producing equality rules out the literal empty source
branch. This positive finite count supplies its genuine zero-index bound;
no cell or Point is selected from an empty list.
-/
theorem closedAnchorWalk_length_positive {parents : List (CenteredEdge curve differential)}
    {point : LiftedPoint 2} (chain : CenteredPathChain parents (start := point) (finish := point))
    {splits : PrimitiveSplits axes parents} (located : LocatedPrimitiveSplits axes splits)
    (actual : (first : {cell : Cell curve.polynomial ambient //
        cell ∈ grid.cells ∧ cell.box.Contains point.coordinate}) ×
      Walks.Walk grid first.val.box.anchor first.val.box.anchor)
    (factory : Sum.inr actual = closedAnchorWalk chain located) : 0 < parents.length := by
  cases parents with
  | nil =>
      cases chain
      cases located
      cases factory
  | cons _parent remaining => exact Nat.zero_lt_succ remaining.length

/-- A GIVEN nonempty closed-walk result starts in the SAME original first parent's first retained cell.

The complete producing equality is consumed only in the proof. The same
actual returned first cell and original bounded fragment read remain the
two sides; no new walk, location or root/frame selection is performed.
-/
theorem closedAnchorWalk_firstCell {parent : CenteredEdge curve differential}
    {remaining : List (CenteredEdge curve differential)} {point : LiftedPoint 2}
    (chain : CenteredPathChain (parent :: remaining) (start := point) (finish := point))
    {splits : PrimitiveSplits axes (parent :: remaining)} (located : LocatedPrimitiveSplits axes splits)
    (index : Fin (splits.partitionAt 0).intervals.length) (atFirst : index.val = 0)
    (actual : (first : {cell : Cell curve.polynomial ambient //
        cell ∈ grid.cells ∧ cell.box.Contains point.coordinate}) ×
      Walks.Walk grid first.val.box.anchor first.val.box.anchor)
    (factory : Sum.inr actual = closedAnchorWalk chain located) :
    actual.1.val = ((located.fragmentsAt 0).fragmentAt index).cell := by
  cases located with
  | cons first _remaining =>
      have original := congrArg (fun result => match result with
        | .inl _ => (none : Option (Cell curve.polynomial ambient))
        | .inr value => some value.1.val) factory
      change some actual.1.val = some (PrimitiveFragmentCells.partitionAnchorWalk first).1.val at original
      exact (Option.some.inj original).trans (PrimitiveFragmentCells.partitionAnchorWalk_firstCell first index
        atFirst)

end LocatedPrimitiveSplits

end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedFragmentCells
