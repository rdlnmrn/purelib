module

public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedFragmentCells.Routes
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedFragmentCells.Regular
public import Purelib.Polynomial.Geometry.Grid.CellContacts.Routes.Winding
public import Purelib.Curves.Hyperelliptic.Paths.PreparedPathWinding.Intervals
import Purelib.Polynomial.Geometry.Grid.Winding
import Purelib.Tactic.QuotientFreeOmega

/-! # Exact winding of the retained source-to-grid replacement

Actual interval windings telescope along the original source segment.
Each retained regular cell supplies its original clearance, and each contact
contributes the exact discrepancy of the two cell potentials. Literal
closure cancels the initial/final potential terms; no sheet identification
or homological equivalence is inferred from this scalar winding statement.
-/

public section

namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedFragmentCells

open Purelib
open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Branches
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.List (DependentProduct)
open Purelib.Geometry.Path.Gaussian.Lifted.Basic (LiftedPoint)
open Purelib.Geometry.Rectangle (AxisPartition)
open Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions (Interval)
open Purelib.Polynomial.Geometry.Grid
open Purelib.Polynomial.Geometry.Grid.ClearGrid (Cell)
open Purelib.Polynomial.Geometry.Grid.ClearGrid.Cell (relativePotential)
open Purelib.Polynomial.Clearance.Box.Region (RegionClearance)
open Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore (CenteredEdge)
open Purelib.Curves.Hyperelliptic.Integration.PreparedDirectDyadicRefinements (CenteredPathChain)
open Purelib.Curves.Hyperelliptic.Paths
open Purelib.Curves.Hyperelliptic.Paths.ClearBoxPathWinding.ClearBoxPaths (windingPotential)
open PreparedPrimitiveSplits (PrimitiveAxes PrimitiveSplits)

variable {genus : Nat} {curve : HyperellipticCurve genus} {differential : Differential genus}
variable {branches : BranchIsolation.Data curve} {higher : 1 < curve.polynomial.natDegree}
variable {bank : BranchCellBank curve branches higher} {axes : PrimitiveAxes bank.grid}

namespace PrimitiveFragmentCell

variable {parent : CenteredEdge curve differential}
variable {partition : AxisPartition 0 1 (axes.parameters parent)} {interval : Interval}

/-- The actual source interval reads the difference of its retained cell potential.

The clear restriction retains the original segment and actual parameter
bounds. Original affine reparameterization includes stationary physical
endpoints, with nonvanishing inherited from the same certified segment.
-/
theorem interval_winding (fragment : PrimitiveFragmentCell axes parent partition interval)
    (clearance : RegionClearance curve.polynomial fragment.cell.box) :
    PreparedPathWinding.ClearSegment.intervalWinding parent.edge.localSegment interval.lower interval.upper =
      relativePotential fragment.cell (parent.edge.point interval.upper) -
        relativePotential fragment.cell (parent.edge.point interval.lower) := by
  have bounds := partition.interval_bounds fragment.member
  have leftInside : 0 ≤ interval.lower ∧ interval.lower ≤ 1 :=
    ⟨bounds.1, interval.ordered.le.trans bounds.2⟩
  have rightInside : 0 ≤ interval.upper ∧ interval.upper ≤ 1 :=
    ⟨bounds.1.trans interval.ordered.le, bounds.2⟩
  have within := Polynomial.Geometry.ClearPath.ClearSegment.withinAmbient_of_start parent.edge.localSegment
    (Eq.mp (congrArg parent.edge.ambient.Contains
      (Polynomial.Geometry.ClearPath.ClearSegment.pointAt_zero parent.edge.localSegment))
        (parent.edge.point_contains 0 (of_decide_eq_true rfl)))
  let segment := parent.edge.localSegment.restrict within interval.lower interval.upper leftInside rightInside
  have raw := ClearBoxPathWinding.ClearBoxPaths.segment_winding clearance (BranchIsolation.degreePositive curve)
    segment (fragment.point_inside interval.lower ⟨le_refl _, interval.ordered.le⟩)
      (fragment.point_inside interval.upper ⟨interval.ordered.le, le_refl _⟩)
  have original := PreparedPathWinding.ClearSegment.intervalWinding_restrict parent.edge.localSegment within
    interval.lower interval.upper leftInside rightInside
  change PreparedPathWinding.ClearSegment.rawWinding segment =
    windingPotential curve.polynomial fragment.cell.box (parent.edge.point interval.upper) -
      windingPotential curve.polynomial fragment.cell.box (parent.edge.point interval.lower) at raw
  unfold relativePotential
  exact original.symm.trans (raw.trans (by omega0))

end PrimitiveFragmentCell

namespace PrimitiveFragmentCells

variable {parent : CenteredEdge curve differential}
variable {partition : AxisPartition 0 1 (axes.parameters parent)}

/-- The existing dependent product retains one actual region clearance per literal fragment occurrence. -/
@[expose] def Clearances {intervals : List Interval}
    (located : PrimitiveFragmentCells axes parent partition intervals) : Type :=
  DependentProduct intervals (fun index => RegionClearance curve.polynomial (located.fragmentAt index).cell.box)

/-- Reindex the same entire clearance product with its same located cell spine. -/
private def Clearances.castIntervals {first last : List Interval} (equal : first = last)
    (located : PrimitiveFragmentCells axes parent partition first) (clearances : Clearances located) :
    Clearances (Eq.mp (congrArg (PrimitiveFragmentCells axes parent partition) equal) located) := by
  cases equal
  exact clearances

/-- Project the original clearance of the actual final selected cell, without rebuilding its anchor walk. -/
private def anchorWalkFrom_lastClearance
    (previous : Cell curve.polynomial (Cuts.Ambient curve)) (previousMember : previous ∈ bank.grid.cells)
    (previousClearance : RegionClearance curve.polynomial previous.box) :
    {lower upper : Rational} →
    (walk : AxisWalks.IncreasingWalk partition.intervals lower upper) →
    (located : PrimitiveFragmentCells axes parent partition walk.edges) →
    (previousInside : previous.box.Contains (parent.edge.point lower)) → (clearances : Clearances located) →
    RegionClearance curve.polynomial (anchorWalkFrom previous previousMember walk located previousInside).1.val.box
  | _, _, .nil _, located, _, _ => by
      cases located
      exact previousClearance
  | _, _, .cons _ _ tail, located, _, clearances => by
      cases located with
      | cons first remaining =>
          exact anchorWalkFrom_lastClearance first.cell first.cell_member clearances.1 tail remaining
            (Eq.mp (congrArg (fun point => first.cell.box.Contains point) first.last_eq) first.last_inside) clearances.2
termination_by structural _ _ walk _ _ _ => walk

/-- Project the original clearance of the actual first cell selected by the nonempty walk. -/
private def anchorWalk_firstClearance {lower upper : Rational}
    (walk : AxisWalks.IncreasingWalk partition.intervals lower upper) (proper : lower < upper)
    (located : PrimitiveFragmentCells axes parent partition walk.edges) (clearances : Clearances located) :
    RegionClearance curve.polynomial (anchorWalk walk proper located).1.val.box := by
  cases walk with
  | nil => exact False.elim ((lt_irrefl _) proper)
  | cons interval member tail =>
      cases located with
      | cons first remaining => exact clearances.1

/-- Project the original clearance of the actual last cell selected by the nonempty walk. -/
private def anchorWalk_lastClearance {lower upper : Rational}
    (walk : AxisWalks.IncreasingWalk partition.intervals lower upper) (proper : lower < upper)
    (located : PrimitiveFragmentCells axes parent partition walk.edges) (clearances : Clearances located) :
    RegionClearance curve.polynomial (anchorWalk walk proper located).2.1.val.box := by
  cases walk with
  | nil => exact False.elim ((lt_irrefl _) proper)
  | cons interval member tail =>
      cases located with
      | cons first remaining =>
          exact anchorWalkFrom_lastClearance first.cell first.cell_member clearances.1 tail remaining
            (Eq.mp (congrArg (fun point => first.cell.box.Contains point) first.last_eq) first.last_inside) clearances.2

/-- Read the same original first clearance through the literal whole partition transport. -/
private def partitionAnchorWalk_firstClearance
    (located : PrimitiveFragmentCells axes parent partition partition.intervals) (clearances : Clearances located) :
    RegionClearance curve.polynomial (partitionAnchorWalk located).1.val.box :=
  anchorWalk_firstClearance partition.walk partition.proper
    (Eq.mp (congrArg (PrimitiveFragmentCells axes parent partition) partition.walk_edges.symm) located)
    (Clearances.castIntervals partition.walk_edges.symm located clearances)

/-- Read the same original final clearance through the literal whole partition transport. -/
private def partitionAnchorWalk_lastClearance
    (located : PrimitiveFragmentCells axes parent partition partition.intervals) (clearances : Clearances located) :
    RegionClearance curve.polynomial (partitionAnchorWalk located).2.1.val.box :=
  anchorWalk_lastClearance partition.walk partition.proper
    (Eq.mp (congrArg (PrimitiveFragmentCells axes parent partition) partition.walk_edges.symm) located)
    (Clearances.castIntervals partition.walk_edges.symm located clearances)

/-- The literal anchor walk preserves winding up to its two actual endpoint-cell potentials.

Only the supplied cell clearances are projected. Contact routes, cells,
original interval walk and exact tail are the existing retained values.
-/
theorem anchorWalkFrom_winding (previous : Cell curve.polynomial (Cuts.Ambient curve))
    (previousMember : previous ∈ bank.grid.cells) (previousClearance : RegionClearance curve.polynomial previous.box) :
    {lower upper : Rational} →
    (walk : AxisWalks.IncreasingWalk partition.intervals lower upper) →
    (located : PrimitiveFragmentCells axes parent partition walk.edges) →
    (previousInside : previous.box.Contains (parent.edge.point lower)) →
    (clearances : Clearances located) →
    let actual := anchorWalkFrom previous previousMember walk located previousInside
    PreparedPathWinding.ClearPath.rawWinding actual.2.path +
        relativePotential actual.1.val (parent.edge.point upper) =
      relativePotential previous (parent.edge.point lower) +
        PreparedPathWinding.ClearSegment.intervalWinding parent.edge.localSegment lower upper
  | _, _, .nil _, located, _, _ => by
      cases located
      rewrite [PreparedPathWinding.ClearSegment.intervalWinding_self]
      change 0 + relativePotential previous _ = relativePotential previous _ + 0
      omega0
  | _, lastParameter, .cons interval member tail, located, previousInside, clearances => by
      cases located with
      | cons first remaining =>
          let incoming := Eq.mp (congrArg (fun point => first.cell.box.Contains point) first.first_eq)
            first.first_inside
          let outgoing := Eq.mp (congrArg (fun point => first.cell.box.Contains point) first.last_eq)
            first.last_inside
          let contact := previous.contactAt first.cell previousMember first.cell_member _ previousInside incoming
          let after := anchorWalkFrom first.cell first.cell_member tail remaining outgoing
          have contactWinding := contact.anchorWalk_winding previousMember first.cell_member previousClearance
            clearances.1 (BranchIsolation.degreePositive curve) previousInside incoming
          have currentWinding := first.interval_winding clearances.1
          change PreparedPathWinding.ClearSegment.intervalWinding parent.edge.localSegment
            interval.lower interval.upper = relativePotential first.cell (parent.edge.point interval.upper) -
              relativePotential first.cell (parent.edge.point interval.lower) at currentWinding
          have followingWinding := anchorWalkFrom_winding first.cell first.cell_member clearances.1
            tail remaining outgoing clearances.2
          have added := PreparedPathWinding.ClearSegment.intervalWinding_add parent.edge.localSegment
            interval.lower interval.upper lastParameter
          change PreparedPathWinding.ClearPath.rawWinding
            ((contact.anchorWalk previousMember first.cell_member).append after.2).path +
              relativePotential after.1.val (parent.edge.point lastParameter) =
                relativePotential previous (parent.edge.point interval.lower) +
                  PreparedPathWinding.ClearSegment.intervalWinding parent.edge.localSegment
                    interval.lower lastParameter
          rewrite [Winding.Walk.append_winding]
          change _ = relativePotential previous _ - relativePotential first.cell _ at contactWinding
          change PreparedPathWinding.ClearPath.rawWinding after.2.path + relativePotential after.1.val _ = _
            at followingWinding
          dsimp only [id] at contactWinding currentWinding followingWinding added ⊢
          omega0
termination_by structural _ _ walk _ _ _ => walk

/-- The actual first-to-last cell walk reads the entire original source-parameter interval. -/
theorem anchorWalk_winding {lower upper : Rational}
    (walk : AxisWalks.IncreasingWalk partition.intervals lower upper) (proper : lower < upper)
    (located : PrimitiveFragmentCells axes parent partition walk.edges) (clearances : Clearances located) :
    let actual := anchorWalk walk proper located
    PreparedPathWinding.ClearPath.rawWinding actual.2.2.path +
        relativePotential actual.2.1.val (parent.edge.point upper) =
      relativePotential actual.1.val (parent.edge.point lower) +
        PreparedPathWinding.ClearSegment.intervalWinding parent.edge.localSegment lower upper := by
  cases walk with
  | nil => exact False.elim ((lt_irrefl _) proper)
  | cons interval member tail =>
      cases located with
      | cons first remaining =>
          let outgoing := Eq.mp (congrArg (fun point => first.cell.box.Contains point) first.last_eq)
            first.last_inside
          have following := anchorWalkFrom_winding first.cell first.cell_member clearances.1
            tail remaining outgoing clearances.2
          have current := first.interval_winding clearances.1
          change PreparedPathWinding.ClearSegment.intervalWinding parent.edge.localSegment
            interval.lower interval.upper = relativePotential first.cell (parent.edge.point interval.upper) -
              relativePotential first.cell (parent.edge.point interval.lower) at current
          have added := PreparedPathWinding.ClearSegment.intervalWinding_add parent.edge.localSegment
            interval.lower interval.upper upper
          change PreparedPathWinding.ClearPath.rawWinding
            (anchorWalkFrom first.cell first.cell_member tail remaining outgoing).2.path +
              relativePotential (anchorWalkFrom first.cell first.cell_member tail remaining outgoing).1.val
                (parent.edge.point upper) = relativePotential first.cell (parent.edge.point interval.lower) +
                  PreparedPathWinding.ClearSegment.intervalWinding parent.edge.localSegment interval.lower upper
          dsimp only [id] at current following added ⊢
          omega0

/-- The complete original partition reads the raw winding of the identical unsplit local segment. -/
theorem partitionAnchorWalk_winding
    (located : PrimitiveFragmentCells axes parent partition partition.intervals) (clearances : Clearances located) :
    let actual := partitionAnchorWalk located
    PreparedPathWinding.ClearPath.rawWinding actual.2.2.path +
        relativePotential actual.2.1.val (parent.edge.point 1) =
      relativePotential actual.1.val (parent.edge.point 0) +
        PreparedPathWinding.ClearSegment.rawWinding parent.edge.localSegment := by
  let retained := Eq.mp (congrArg (PrimitiveFragmentCells axes parent partition) partition.walk_edges.symm) located
  let paid := Clearances.castIntervals partition.walk_edges.symm located clearances
  have actual := anchorWalk_winding partition.walk partition.proper retained paid
  rewrite [PreparedPathWinding.ClearSegment.intervalWinding_zero_one] at actual
  exact actual

end PrimitiveFragmentCells

namespace LocatedPrimitiveSplits

/-- One original region-clearance product per literal original parent, with no cells located again. -/
@[expose] def Clearances {parents : List (CenteredEdge curve differential)} {splits : PrimitiveSplits axes parents}
    (located : LocatedPrimitiveSplits axes splits) : Type :=
  DependentProduct parents (fun index => PrimitiveFragmentCells.Clearances (located.fragmentsAt index))

/-- Project the supplied original regular-face clearances on exactly the same fragment cells.

The whole original face-cell equality transports each original clearance.
Only cached locations are read; no classification, trace or root query runs.
-/
def clearancesOfRegular {parents : List (CenteredEdge curve differential)} {splits : PrimitiveSplits axes parents}
    (located : LocatedPrimitiveSplits axes splits) (faces :
      Curves.Hyperelliptic.Meshes.PuncturedGridFaces.PuncturedFaces bank)
    (classified : Classifications faces located) (regular : RegularLocations located faces classified) :
    Clearances located :=
  DependentProduct.ofFn parents (fun index =>
    DependentProduct.ofFn (splits.partitionAt index).intervals (fun position =>
      let location := (DependentProduct.get (splits.partitionAt index).intervals
        (DependentProduct.get parents regular index) position).val
      Eq.mp (congrArg (fun cell : Cell curve.polynomial (Cuts.Ambient curve) =>
        RegionClearance curve.polynomial cell.box) location.cell_eq) location.face.clearance))

/-- Sum the exact original local-segment windings without deleting repeated or stationary parents. -/
@[expose] def sourceWinding : List (CenteredEdge curve differential) → Int
  | [] => 0
  | parent :: remaining =>
      PreparedPathWinding.ClearSegment.rawWinding parent.edge.localSegment + sourceWinding remaining

/-- Extending an actual retained source prefix adds exactly its next original local-segment winding.

The bounded list occurrence is unchanged. No source is rebuilt and no
stationary or repeated parent is removed from the ordered prefix.
-/
theorem sourceWinding_take_succ : (parents : List (CenteredEdge curve differential)) →
    (index : Fin parents.length) →
    sourceWinding (parents.take (index.val + 1)) = sourceWinding (parents.take index.val) +
      PreparedPathWinding.ClearSegment.rawWinding (parents[index.val]'index.isLt).edge.localSegment
  | [], index => Fin.elim0 index
  | parent :: _remaining, ⟨0, _⟩ => by
      change PreparedPathWinding.ClearSegment.rawWinding parent.edge.localSegment + 0 =
        0 + PreparedPathWinding.ClearSegment.rawWinding parent.edge.localSegment
      omega0
  | parent :: remaining, ⟨index + 1, bounded⟩ => by
      have following := sourceWinding_take_succ remaining ⟨index, Nat.lt_of_succ_lt_succ bounded⟩
      change sourceWinding (remaining.take (index + 1)) = sourceWinding (remaining.take index) +
        PreparedPathWinding.ClearSegment.rawWinding
          (remaining[index]'(Nat.lt_of_succ_lt_succ bounded)).edge.localSegment at following
      change PreparedPathWinding.ClearSegment.rawWinding parent.edge.localSegment +
          sourceWinding (remaining.take (index + 1)) =
        (PreparedPathWinding.ClearSegment.rawWinding parent.edge.localSegment +
          sourceWinding (remaining.take index)) +
            PreparedPathWinding.ClearSegment.rawWinding
              (remaining[index]'(Nat.lt_of_succ_lt_succ bounded)).edge.localSegment
      omega0
termination_by structural parents => parents

/-- Read the final original cell clearance through the same complete parent fold. -/
private def anchorWalkFrom_lastClearance
    (previous : Cell curve.polynomial (Cuts.Ambient curve)) (previousMember : previous ∈ bank.grid.cells)
    (previousClearance : RegionClearance curve.polynomial previous.box) :
    {parents : List (CenteredEdge curve differential)} → {start finish : LiftedPoint 2} →
    (chain : CenteredPathChain parents (start := start) (finish := finish)) →
    {splits : PrimitiveSplits axes parents} → (located : LocatedPrimitiveSplits axes splits) →
    (previousInside : previous.box.Contains start.coordinate) → (clearances : Clearances located) →
    RegionClearance curve.polynomial (anchorWalkFrom previous previousMember chain located previousInside).1.val.box
  | _, _, _, .nil _, _, .nil, _, _ => previousClearance
  | _, _, _, .cons parent tail, _, .cons first remaining, _, clearances =>
      let current := PrimitiveFragmentCells.partitionAnchorWalk first
      have outgoing : current.2.1.val.box.Contains
          (parent.edge.segment.pointAt parent.edge.request.endpoint.parameter) := by
        rewrite [← parent.edge.point_one]
        exact current.2.1.property.2
      anchorWalkFrom_lastClearance current.2.1.val current.2.1.property.1
        (PrimitiveFragmentCells.partitionAnchorWalk_lastClearance first clearances.1)
        tail remaining outgoing clearances.2
termination_by structural _ _ _ chain _ _ _ _ => chain

/-- The actual whole anchor fold has the source winding and its two endpoint-cell potentials. -/
theorem anchorWalkFrom_winding (previous : Cell curve.polynomial (Cuts.Ambient curve))
    (previousMember : previous ∈ bank.grid.cells) (previousClearance : RegionClearance curve.polynomial previous.box) :
    {parents : List (CenteredEdge curve differential)} → {start finish : LiftedPoint 2} →
    (chain : CenteredPathChain parents (start := start) (finish := finish)) →
    {splits : PrimitiveSplits axes parents} → (located : LocatedPrimitiveSplits axes splits) →
    (previousInside : previous.box.Contains start.coordinate) → (clearances : Clearances located) →
    let actual := anchorWalkFrom previous previousMember chain located previousInside
    PreparedPathWinding.ClearPath.rawWinding actual.2.path + relativePotential actual.1.val finish.coordinate =
      relativePotential previous start.coordinate + sourceWinding parents
  | _, _, _, .nil _, _, .nil, _, _ => by
      change 0 + relativePotential previous _ = relativePotential previous _ + 0
      omega0
  | _, _, _, .cons parent tail, _, .cons first remaining, previousInside, clearances => by
      let current := PrimitiveFragmentCells.partitionAnchorWalk first
      have incoming : previous.box.Contains (parent.edge.point 0) := by
        rewrite [parent.edge.point_zero]
        exact previousInside
      let contact := previous.contactAt current.1.val previousMember current.1.property.1 _
        incoming current.1.property.2
      let firstClearance := PrimitiveFragmentCells.partitionAnchorWalk_firstClearance first clearances.1
      let lastClearance := PrimitiveFragmentCells.partitionAnchorWalk_lastClearance first clearances.1
      have contactWinding := contact.anchorWalk_winding previousMember current.1.property.1 previousClearance
        firstClearance (BranchIsolation.degreePositive curve) incoming current.1.property.2
      have currentWinding := PrimitiveFragmentCells.partitionAnchorWalk_winding first clearances.1
      have outgoing : current.2.1.val.box.Contains
          (parent.edge.segment.pointAt parent.edge.request.endpoint.parameter) := by
        rewrite [← parent.edge.point_one]
        exact current.2.1.property.2
      let after := anchorWalkFrom current.2.1.val current.2.1.property.1 tail remaining outgoing
      have followingWinding := anchorWalkFrom_winding current.2.1.val current.2.1.property.1 lastClearance
        tail remaining outgoing clearances.2
      change PreparedPathWinding.ClearPath.rawWinding
        (((contact.anchorWalk previousMember current.1.property.1).append current.2.2).append after.2).path +
          relativePotential after.1.val _ = relativePotential previous _ +
            (PreparedPathWinding.ClearSegment.rawWinding parent.edge.localSegment + sourceWinding _)
      rewrite [Winding.Walk.append_winding, Winding.Walk.append_winding]
      have sourcePotential := congrArg (relativePotential current.1.val) parent.edge.point_zero
      have targetPotential := congrArg (relativePotential current.2.1.val) parent.edge.point_one
      have previousPotential := congrArg (relativePotential previous) parent.edge.point_zero
      change PreparedPathWinding.ClearPath.rawWinding current.2.2.path +
        relativePotential current.2.1.val (parent.edge.point 1) =
          relativePotential current.1.val (parent.edge.point 0) +
            PreparedPathWinding.ClearSegment.rawWinding parent.edge.localSegment at currentWinding
      change _ = relativePotential previous _ - relativePotential current.1.val _ at contactWinding
      change PreparedPathWinding.ClearPath.rawWinding after.2.path + relativePotential after.1.val _ =
        relativePotential current.2.1.val (parent.edge.segment.pointAt parent.edge.request.endpoint.parameter) +
          sourceWinding _ at followingWinding
      change PreparedPathWinding.ClearPath.rawWinding (contact.anchorWalk previousMember current.1.property.1).path +
        PreparedPathWinding.ClearPath.rawWinding current.2.2.path +
          PreparedPathWinding.ClearPath.rawWinding after.2.path + relativePotential after.1.val _ =
            relativePotential previous (parent.edge.segment.pointAt parent.edge.left.parameter) +
              (PreparedPathWinding.ClearSegment.rawWinding parent.edge.localSegment + sourceWinding _)
      omega0
termination_by structural _ _ _ chain _ _ _ _ => chain

/-- Read the exact winding of an already retained closed-anchor outcome.

The literal empty outcome has no point and contributes zero. A nonempty
outcome reads its same stored base-grid walk; it does not select a sheet.
-/
@[expose] def closedAnchorWinding {point : LiftedPoint 2} :
    PUnit.{1} ⊕ ((first : {cell : Cell curve.polynomial (Cuts.Ambient curve) //
      cell ∈ bank.grid.cells ∧ cell.box.Contains point.coordinate}) ×
      Walks.Walk bank.grid first.val.box.anchor first.val.box.anchor) → Int
  | .inl _ => 0
  | .inr actual => PreparedPathWinding.ClearPath.rawWinding actual.2.path

/-- The literal closed same-grid replacement has exactly the winding of every original source parent in order.

Closure uses the original centered-chain index and its actual terminal
contact. Actual empty words are handled separately. This scalar identity
is the finite input to a subsequent root-frame comparison, rather than an
assertion that coordinates or winding identify original root Owners.
-/
theorem closedAnchorWalk_winding :
    {parents : List (CenteredEdge curve differential)} → {point : LiftedPoint 2} →
    (chain : CenteredPathChain parents (start := point) (finish := point)) →
    {splits : PrimitiveSplits axes parents} → (located : LocatedPrimitiveSplits axes splits) →
    (clearances : Clearances located) →
    closedAnchorWinding (closedAnchorWalk chain located) = sourceWinding parents
  | [], _, .nil _, _, .nil, _ => rfl
  | parent :: parents, point, chain, _, .cons first remaining, clearances => by
      let current := PrimitiveFragmentCells.partitionAnchorWalk first
      have sourcePoint : parent.edge.point 0 = point.coordinate :=
        parent.edge.point_zero.trans (congrArg (fun value : LiftedPoint 2 => value.coordinate) chain.start_eq)
      have sourceInside : current.1.val.box.Contains point.coordinate :=
        Eq.mp (congrArg current.1.val.box.Contains sourcePoint) current.1.property.2
      have outgoing : current.2.1.val.box.Contains
          (parent.edge.segment.pointAt parent.edge.request.endpoint.parameter) := by
        rewrite [← parent.edge.point_one]
        exact current.2.1.property.2
      let after := anchorWalkFrom current.2.1.val current.2.1.property.1 chain.remaining remaining outgoing
      let firstClearance := PrimitiveFragmentCells.partitionAnchorWalk_firstClearance first clearances.1
      let lastClearance := PrimitiveFragmentCells.partitionAnchorWalk_lastClearance first clearances.1
      let endClearance := anchorWalkFrom_lastClearance current.2.1.val current.2.1.property.1 lastClearance
        chain.remaining remaining outgoing clearances.2
      let closing := after.1.val.contactAt current.1.val after.1.property.1 current.1.property.1
        point.coordinate after.1.property.2 sourceInside
      have currentWinding := PrimitiveFragmentCells.partitionAnchorWalk_winding first clearances.1
      have followingWinding := anchorWalkFrom_winding current.2.1.val current.2.1.property.1 lastClearance
        chain.remaining remaining outgoing clearances.2
      have closingWinding := closing.anchorWalk_winding after.1.property.1 current.1.property.1
        endClearance firstClearance (BranchIsolation.degreePositive curve) after.1.property.2 sourceInside
      change PreparedPathWinding.ClearPath.rawWinding
        ((current.2.2.append after.2).append
          (closing.anchorWalk after.1.property.1 current.1.property.1)).path = _
      rewrite [Winding.Walk.append_winding, Winding.Walk.append_winding]
      have sourcePotential := congrArg (relativePotential current.1.val) sourcePoint
      have targetPotential := congrArg (relativePotential current.2.1.val) parent.edge.point_one
      change PreparedPathWinding.ClearPath.rawWinding current.2.2.path +
        relativePotential current.2.1.val (parent.edge.point 1) =
          relativePotential current.1.val (parent.edge.point 0) +
            PreparedPathWinding.ClearSegment.rawWinding parent.edge.localSegment at currentWinding
      change PreparedPathWinding.ClearPath.rawWinding after.2.path + relativePotential after.1.val point.coordinate =
        relativePotential current.2.1.val (parent.edge.segment.pointAt parent.edge.request.endpoint.parameter) +
          sourceWinding parents at followingWinding
      change _ = relativePotential after.1.val _ - relativePotential current.1.val _ at closingWinding
      change _ = PreparedPathWinding.ClearSegment.rawWinding parent.edge.localSegment + sourceWinding parents
      omega0

end LocatedPrimitiveSplits

end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedFragmentCells
