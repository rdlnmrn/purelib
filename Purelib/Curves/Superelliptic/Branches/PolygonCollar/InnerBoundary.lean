module

import Purelib.Curves.Superelliptic.Branches.PolygonCollar.Basic
public import Purelib.Curves.Superelliptic.Branches.PolygonCollar.Geometry
import Batteries.Logic
import Purelib.Curves.Superelliptic.Branches.Holes.Overlap
import Purelib.Curves.Superelliptic.Branches.ParameterPath
import Purelib.Curves.Superelliptic.Branches.Polygon
import Purelib.Curves.Superelliptic.Branches.Polygon.Comparison
import Purelib.Curves.Superelliptic.Charts.Branch.Cap
import Purelib.Data.Fin.Cyclic.Reversal
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Data.Fin.Product.Code
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Gaussian.Norm.Stability
import Purelib.Data.List.Map
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Field
public import Purelib.Data.Rat.List.Maximum
import Purelib.Data.Vector.Basic
import Purelib.Data.Vector.Dependent
import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Rational.Affine.Segment
import Purelib.Geometry.Rational.Affine.Triangle
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Geometry.Rational.Box.Segment
import Purelib.Geometry.Rational.Polygon.Boundary
import Purelib.Geometry.Rational.Polygon.Collar
public import Purelib.Geometry.Rational.Polygon.Ear.Filling
import Purelib.Geometry.Rational.Polygon.Ear.Filling.Completeness
import Purelib.Geometry.Rational.Polygon.Ear.Filling.Intersections
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate
import Purelib.Polynomial.Dense.Gaussian.Linear.Translated
import Purelib.Polynomial.Dense.Gaussian.Path.Segment
import Purelib.Polynomial.Dense.Rational.CauchyIndex.Path
import Purelib.Polynomial.Winding.Polygon.Basic
import Purelib.Polynomial.Winding.Polygon.Comparison
import Purelib.Polynomial.Winding.Polygon.Comparison.Dominance
import Purelib.Polynomial.Winding.Polygon.Coordinate
import Purelib.Polynomial.Winding.Polygon.Erase
import Purelib.Polynomial.Winding.Polygon.Reverse
import Purelib.Polynomial.Winding.Polygon.Stationary
import Purelib.Topology.Chain.PathBoundary.Cyclic
import Purelib.Topology.Mesh.CornerWalks
import Purelib.Topology.Mesh.IndexedQuadrilaterals
import Purelib.Topology.Polygon.Stokes
import Purelib.Topology.Polygon.Stokes.Occurrences
import Purelib.Topology.Polygon.Stokes.VertexWord
import Purelib.Tactic.Ring

/-! # Retained polygon collar innerboundary -/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Rat.List
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Fin.Cyclic
open Purelib.Data.Fin.Product
open Purelib.Data.List (at_cast)
open Purelib.Data.Vector (DependentVector)
open Purelib.Polynomial
open Purelib.RootIsolation
open Purelib.Geometry
open Purelib.Topology.Polygon
open Purelib.Topology.Mesh
open Purelib.Topology.Surface.Sewing (SewingForest)
open Purelib.Topology.Surface.Sewing.SimpleBoundaryCycles.PolygonStokes (BoundaryCycleDecomposition)
open Purelib.Topology.Surface.Cut
open Purelib.Topology.Surface.Sewing.SewingConnected.SewingForest (SinglePolygon)
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)
open Framed (ChartDomains)

variable {capSquare : Purelib.Geometry.Rational.Box}

variable {sheets : Nat}
  {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original} {faces : PuncturedFaces domains.val.bank}
  {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : PuncturedFaces.CellMeshes.Refinement cells}
  {exteriors : PuncturedFaces.CellMeshes.Refinement.Exteriors refined}
  {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
  {sewing : exteriors.Sewing} {vertices : PuncturedFaces.CellMeshes.Refinement.VertexBank refined}
  {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
  {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {base : Fin sheets}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

namespace ParameterPath.Polygon

variable {cycle : lifted.Cycle base} {start : Nat} {requested : Fraction.Rational}
  {overlaps : BranchOverlaps cycle start capSquare} {path : ParameterPath overlaps requested}

namespace Collar

open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Polygon
open Purelib.Data.Gaussian

/-- The retained count leaves the original full inner cycle after subtracting its terminal triangle budget. -/
theorem innerWord_count (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) : collar.count - 3 + 3 = collar.count := by
  have enough : 3 ≤ collar.count := (Nat.le_trans (by decide : 3 ≤ 4)
    polygon.joinedReadings_length_ge_four).trans_eq collar.count_eq.symm
  exact Nat.sub_add_cancel enough

/-- Materialize the original inner labels in the opposite cyclic order, retaining their zero anchor and parent indices.

The stored collar count supplies the runtime length and reversal bound.
Its original count identity transports every label back to the same
polygon occurrence, with every coordinate read from the retained bank.
-/
@[expose] def innerWord (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) :
    Data.Vector (Fin polygon.joinedReadings.length) (collar.count - 3 + 3) :=
  let count := collar.count
  let positive : 0 < count := polygon.joinedReadings_pos.trans_eq collar.count_eq.symm
  Data.Vector.Basic.vectorOfFn (n := count - 3 + 3) fun index =>
    Fin.cast collar.count_eq (Reversal.index (count := count) positive
      (Fin.cast (innerWord_count polygon collar) index))

/-- Each filling label reads its same reversed original bounded occurrence from the stored count identity. -/
theorem innerWord_apply (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) (index : Fin (collar.count - 3 + 3)) :
    innerWord polygon collar index = Fin.cast collar.count_eq
      (Reversal.index (polygon.joinedReadings_pos.trans_eq collar.count_eq.symm)
        (Fin.cast (innerWord_count polygon collar) index)) := by
  unfold innerWord
  exact Data.Vector.Basic.vectorOfFn_apply _ index

/-- The reversed filling word retains the same original zero occurrence as its exact anchor. -/
theorem innerWord_zero (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) :
    innerWord polygon collar ⟨0, Nat.zero_lt_succ (collar.count - 3 + 2)⟩ =
      ⟨0, polygon.joinedReadings_pos⟩ := by
  rewrite [innerWord_apply]
  have zero : Fin.cast (innerWord_count polygon collar)
      ⟨0, Nat.zero_lt_succ (collar.count - 3 + 2)⟩ =
      ⟨0, polygon.joinedReadings_pos.trans_eq collar.count_eq.symm⟩ := rfl
  rewrite [zero, Reversal.index_zero]
  rfl

/-- Exclusion of the retained inner cap excludes zero from every original closed inner edge.

The original zero-centered cap contains zero. Each inner-edge point belongs
to one of its own two filled collar faces, and that same face is disjoint
from the retained cap square.
-/
theorem OutsideInnerCap.inner_point_avoids_zero (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) (inner : InnerCap overlaps)
    (outside : OutsideInnerCap polygon collar inner) (index : Fin polygon.joinedReadings.length)
    (time : Fraction.Rational) (unit : 0 ≤ time ∧ time ≤ 1) :
    innerPoint polygon collar index time ≠ 0 := by
  have lower : -inner.val.radius ≤ (0 : Fraction.Rational) := by
    have reversed := Arithmetic.neg_le_neg_direct inner.val.radius_positive.1
    simpa only [_root_.neg_zero] using reversed
  have zeroInside : inner.val.box.Contains (0 : Canonical) := by
    change -inner.val.radius ≤ (0 : Fraction.Rational) ∧ 0 ≤ inner.val.radius ∧
      -inner.val.radius ≤ (0 : Fraction.Rational) ∧ 0 ≤ inner.val.radius
    exact ⟨lower, inner.val.radius_positive.1, lower, inner.val.radius_positive.1⟩
  rcases inner_point_quad polygon collar index unit with
    ⟨side, outer, innerTime, outerUnit, innerUnit, reading⟩
  change facePoint polygon collar (Code.encode index side) outer innerTime =
    innerPoint polygon collar index time at reading
  intro zero
  apply outside (Code.encode index side) outer innerTime outerUnit innerUnit
  rewrite [reading.trans zero]
  exact zeroInside

/-- Every closed edge of the same anchored reversed inner word avoids zero.

The two original count transports preserve the same cached coordinates.
Anchored reversal reads its original edge at the complementary unit
parameter, where exclusion of the retained inner cap already excludes zero.
-/
theorem OutsideInnerCap.inner_word_avoids_zero (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) (inner : InnerCap overlaps)
    (outside : OutsideInnerCap polygon collar inner) (edge : Fin (collar.count - 3 + 3))
    (time : Fraction.Rational) (unit : 0 ≤ time ∧ time ≤ 1) :
    Boundary.point (Nat.zero_lt_succ (collar.count - 3 + 2))
      (fun index => collar.inner (innerWord polygon collar index)) edge time ≠ 0 := by
  let positive : 0 < collar.count := polygon.joinedReadings_pos.trans_eq collar.count_eq.symm
  let rootPositive := Nat.zero_lt_succ (collar.count - 3 + 2)
  let coordinates : Fin collar.count → Canonical := fun index => collar.inner (Fin.cast collar.count_eq index)
  let reversed := fun index : Fin collar.count => coordinates (Reversal.index positive index)
  let original := Reversal.index positive (Successor.cyclicSuccessor positive
    (Fin.cast (innerWord_count polygon collar) edge))
  have castPoint {sourceCount targetCount : Nat} (same : sourceCount = targetCount)
      (sourcePositive : 0 < sourceCount) (targetPositive : 0 < targetCount)
      (read : Fin targetCount → Canonical) (index : Fin sourceCount) (parameter : Fraction.Rational) :
      Boundary.point sourcePositive (fun position => read (Fin.cast same position)) index parameter =
        Boundary.point targetPositive read (Fin.cast same index) parameter := by
    cases same
    rfl
  have wordPoint : Boundary.point rootPositive
      (fun index => collar.inner (innerWord polygon collar index)) edge time =
        Boundary.point rootPositive
          (fun index => reversed (Fin.cast (innerWord_count polygon collar) index)) edge time := by
    unfold Boundary.point
    dsimp only
    rewrite [innerWord_apply, innerWord_apply]
    rfl
  have reading : Boundary.point rootPositive
      (fun index => collar.inner (innerWord polygon collar index)) edge time =
        innerPoint polygon collar (Fin.cast collar.count_eq original) (1 - time) := by
    calc
      _ = Boundary.point rootPositive
          (fun index => reversed (Fin.cast (innerWord_count polygon collar) index)) edge time := wordPoint
      _ = Boundary.point positive reversed
          (Fin.cast (innerWord_count polygon collar) edge) time :=
        castPoint (innerWord_count polygon collar) rootPositive positive reversed edge time
      _ = Boundary.point positive coordinates original (1 - time) :=
        Boundary.point_reversed positive coordinates _ time
      _ = Boundary.point polygon.joinedReadings_pos
          (fun index => collar.inner index) (Fin.cast collar.count_eq original) (1 - time) :=
        castPoint collar.count_eq positive polygon.joinedReadings_pos (fun index => collar.inner index)
          original (1 - time)
      _ = innerPoint polygon collar (Fin.cast collar.count_eq original) (1 - time) :=
        (inner_point_eq polygon collar _ _).symm
  have complement : 0 ≤ 1 - time ∧ 1 - time ≤ 1 :=
    ⟨Arithmetic.sub_nonneg_direct unit.2,
      (Arithmetic.sub_le_sub_left_direct unit.1 1).trans_eq (by ring1)⟩
  intro zero
  exact OutsideInnerCap.inner_point_avoids_zero polygon collar inner outside _ (1 - time) complement
    (reading.symm.trans zero)

/-- The actual retained inner embedding supplies the reversed original filling word's complete geometric embedding. -/
theorem InnerEmbedded.word (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) (embedded : InnerEmbedded polygon collar) :
    Boundary.Embedded (Nat.zero_lt_succ (collar.count - 3 + 2))
      (fun index => collar.inner (innerWord polygon collar index)) := by
  let positive : 0 < collar.count := polygon.joinedReadings_pos.trans_eq collar.count_eq.symm
  have original := (InnerEmbedded.coordinates polygon collar embedded).cast collar.count_eq.symm positive
  have reversed := original.reversed
  have transported := reversed.cast (innerWord_count polygon collar).symm
    (Nat.zero_lt_succ (collar.count - 3 + 2))
  intro first last firstTime lastTime firstUnit lastUnit
  have spec := transported first last firstTime lastTime firstUnit lastUnit
  unfold Boundary.point
  dsimp only
  rewrite [innerWord_apply, innerWord_apply, innerWord_apply, innerWord_apply]
  exact spec

section

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Polynomial.Dense.Gaussian.Linear
open Purelib.Polynomial.Winding.Polygon
open Purelib.Geometry.Rational.Polygon.Boundary
  (NonneighborBound directions_forward point offset_chord_disjoint)
open Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate (coordinatePolynomial coordinatePolynomial_eval)
open Purelib.Polynomial.Winding.Polygon.Comparison (SegmentHomotopyFormula)
open Purelib.Polynomial.Winding.Polygon.Basic (cyclicSum_cast cyclicSum_reverse edgeSum_eq_cyclicSum)

/-- Corresponding readings on the retained inner and original outer edges obey the same pointwise offset allowance.

The affine displacement is the interpolation of the two original vertex
offsets at the same unit parameter. Convexity bounds its quadrance without
changing the edge or choosing another nearby boundary point.
-/
private theorem inner_point_close (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) {tolerance : Fraction.Rational}
    (close : InnerClose polygon collar tolerance) (index : Fin polygon.joinedReadings.length)
    {time : Fraction.Rational} (unit : 0 ≤ time ∧ time ≤ 1) :
    let next := Successor.cyclicSuccessor polygon.joinedReadings_pos index
    let source := (polygon.joinedReadings[index.val]'index.isLt).2.1.1
    let target := (polygon.joinedReadings[next.val]'next.isLt).2.1.1
    Norm.Basic.normSq (innerPoint polygon collar index time - Affine.line source (target - source) time) <
      tolerance := by
  let next := Successor.cyclicSuccessor polygon.joinedReadings_pos index
  let source := (polygon.joinedReadings[index.val]'index.isLt).2.1.1
  let target := (polygon.joinedReadings[next.val]'next.isLt).2.1.1
  have reading : innerPoint polygon collar index time - Affine.line source (target - source) time =
      Affine.line (collar.inner index - source)
        ((collar.inner next - target) - (collar.inner index - source)) time :=
    (congrArg (fun point => point - Affine.line source (target - source) time)
      (inner_point_eq polygon collar index time)).trans (by unfold Affine.line; ring1)
  exact (congrArg Norm.Basic.normSq reading).trans_lt
    (Affine.Segment.normSq_line_lt_of_endpoint_bounds _ _ (close index) (close next) unit)

/-- Compute the largest actual vertex displacement from the retained width and direction bank.

The stored collar count indexes one finite table. The squared width is
retained outside its entries, and every entry reads the original direction
at that same bounded position without reconstructing polygon observations.
-/
def displacementMaximum (polygon : Polygon path) (directions : polygon.CornerDirections)
    (collar : Collar polygon directions) : Fraction.Rational :=
  let squaredWidth := collar.width ^ 2
  let requests := List.ofFn fun index : Fin collar.count =>
    squaredWidth * Norm.Basic.normSq (directions.get (Fin.cast collar.count_eq index)).val
  Maximum.nonnegativeMaximum requests

/-- The retained maximum is the original finite table of squared offset lengths. -/
theorem displacementMaximum_read (polygon : Polygon path) (directions : polygon.CornerDirections)
    (collar : Collar polygon directions) :
    displacementMaximum polygon directions collar = Maximum.nonnegativeMaximum
      (List.ofFn fun index : Fin collar.count =>
        collar.width ^ 2 * Norm.Basic.normSq (directions.get (Fin.cast collar.count_eq index)).val) := by
  unfold displacementMaximum
  rfl

/-- Each stored inner coordinate has exactly its original squared offset length. -/
theorem inner_displacement_read (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) (index : Fin polygon.joinedReadings.length) :
    Norm.Basic.normSq (collar.inner index - (polygon.joinedReadings[index.val]'index.isLt).2.1.1) =
      collar.width ^ 2 * Norm.Basic.normSq (directions.get index).val :=
  (congrArg (fun point => Norm.Basic.normSq
    (point - (polygon.joinedReadings[index.val]'index.isLt).2.1.1)) (collar.inner_eq index)).trans
      (Rational.Polygon.Collar.point_normSq_sub _ _ _)

/-- The computed displacement maximum keeps its nonnegative initial floor. -/
theorem displacementMaximum_nonnegative (polygon : Polygon path) (directions : polygon.CornerDirections)
    (collar : Collar polygon directions) : 0 ≤ displacementMaximum polygon directions collar :=
  Maximum.nonnegativeMaximum_nonneg _

/-- The same stored maximum bounds every original indexed vertex displacement. -/
theorem inner_displacement_le_maximum (polygon : Polygon path) (directions : polygon.CornerDirections)
    (collar : Collar polygon directions) (index : Fin polygon.joinedReadings.length) :
    Norm.Basic.normSq (collar.inner index - (polygon.joinedReadings[index.val]'index.isLt).2.1.1) ≤
      displacementMaximum polygon directions collar := by
  have aligned : Fin.cast collar.count_eq (Fin.cast collar.count_eq.symm index) = index :=
    Fin.ext rfl
  exact (inner_displacement_read polygon collar index).trans_le
    (Maximum.le_nonnegativeMaximum_of_mem (List.OfFn.Basic.mem_ofFn.mpr
      ⟨Fin.cast collar.count_eq.symm index,
        congrArg (fun position => collar.width ^ 2 * Norm.Basic.normSq (directions.get position).val) aligned⟩))

/-- A strict pointwise offset allowance strictly bounds the same finite displacement maximum. -/
theorem displacementMaximum_lt (polygon : Polygon path) (directions : polygon.CornerDirections)
    (collar : Collar polygon directions) {tolerance : Fraction.Rational} (positive : 0 < tolerance)
    (close : InnerClose polygon collar tolerance) : displacementMaximum polygon directions collar < tolerance := by
  apply Maximum.nonnegativeMaximum_lt _ positive
  intro value member
  obtain ⟨index, same⟩ := List.OfFn.Basic.mem_ofFn.mp member
  exact same.symm.trans_lt
    ((inner_displacement_read polygon collar (Fin.cast collar.count_eq index)).symm.trans_lt
      (close (Fin.cast collar.count_eq index)))

/-- The original clearance family on the same collar's stored inner edge endpoints. -/
abbrev InnerClearance (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) : Type :=
  polygon.NonneighborClearance collar.inner
    (fun index => collar.inner (Successor.cyclicSuccessor polygon.joinedReadings_pos index))

/-- Corresponding inner and cached outer edge readings pay the retained displacement maximum. -/
private theorem inner_edge_displacement_le_maximum (polygon : Polygon path) (directions : polygon.CornerDirections)
    (collar : Collar polygon directions) (index : Fin polygon.joinedReadings.length)
    {time : Fraction.Rational} (unit : 0 ≤ time ∧ time ≤ 1) :
    let next := Successor.cyclicSuccessor polygon.joinedReadings_pos index
    let source := (polygon.joinedReadings[index.val]'index.isLt).2.1.1
    let target := (polygon.joinedReadings[index.val]'index.isLt).2.2.1
    Norm.Basic.normSq (Affine.line (collar.inner index) (collar.inner next - collar.inner index) time -
      Affine.line source (target - source) time) ≤ displacementMaximum polygon directions collar := by
  let next := Successor.cyclicSuccessor polygon.joinedReadings_pos index
  have joined := congrArg Prod.fst (polygon.joined_closed.cyclic_get polygon.joinedReadings_pos index)
  have targetBound := inner_displacement_le_maximum polygon directions collar next
  have transported : Norm.Basic.normSq
      (collar.inner next - (polygon.joinedReadings[index.val]'index.isLt).2.2.1) ≤
        displacementMaximum polygon directions collar :=
    (congrArg (fun target => Norm.Basic.normSq (collar.inner next - target)) joined).trans_le targetBound
  exact Affine.Segment.normSq_line_sub_line_le_of_endpoint_bounds _ _ _ _
    (inner_displacement_le_maximum polygon directions collar index) transported unit

/-- Transfer the original nonneighbor floor to the stored inner boundary without another pairwise search.

One maximum of the actual retained displacements supplies a strict quarter
margin. The difference of two offset errors stays below the original floor,
so the uniform quadrance-gap bound separates all independent inner readings.
The numerical result retains the same polygon, collar and bounded positions.
-/
def innerClearance (polygon : Polygon path) (directions : polygon.CornerDirections)
    (collar : Collar polygon directions) (clearance : polygon.NonneighborClearance)
    (close : InnerClose polygon collar (clearance.val / 4)) : InnerClearance polygon collar := by
  let maximum := displacementMaximum polygon directions collar
  let error := 4 * maximum
  let total := 2 + 3 * error
  let floor := min 1 (Norm.Stability.normGapDistanceSq clearance.val error total)
  have maximumNonnegative := displacementMaximum_nonnegative polygon directions collar
  have errorNonnegative : 0 ≤ error := Arithmetic.mul_nonneg_direct (by decide) maximumNonnegative
  have totalNonnegative : 0 ≤ total :=
    (show (0 : Fraction.Rational) = 0 + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct (by decide)
        (Arithmetic.mul_nonneg_direct (by decide) errorNonnegative))
  have quarterPositive : 0 < clearance.val / 4 := Field.div_pos_direct clearance.property.1 (by decide)
  have strictMaximum := displacementMaximum_lt polygon directions collar quarterPositive close
  have errorSmall : error < clearance.val :=
    (Arithmetic.mul_lt_mul_of_pos_left_direct (by decide : (0 : Fraction.Rational) < 4) strictMaximum).trans_eq
      ((show 4 * (clearance.val / 4) = (clearance.val / 4) * 4 by ring1).trans
        (Fraction.Field.div_mul_cancel_of_ne _ _ (by decide)))
  refine ⟨floor, Basic.lt_min (by decide)
    (Norm.Stability.normGapDistanceSq_positive errorSmall totalNonnegative), ?_⟩
  intro first last nonneighbors firstTime lastTime firstUnit lastUnit
  let outerFirst := Affine.line (polygon.joinedReadings[first.val]'first.isLt).2.1.1
    ((polygon.joinedReadings[first.val]'first.isLt).2.2.1 -
      (polygon.joinedReadings[first.val]'first.isLt).2.1.1) firstTime
  let outerLast := Affine.line (polygon.joinedReadings[last.val]'last.isLt).2.1.1
    ((polygon.joinedReadings[last.val]'last.isLt).2.2.1 -
      (polygon.joinedReadings[last.val]'last.isLt).2.1.1) lastTime
  let innerFirst := Affine.line (collar.inner first)
    (collar.inner (Successor.cyclicSuccessor polygon.joinedReadings_pos first) - collar.inner first) firstTime
  let innerLast := Affine.line (collar.inner last)
    (collar.inner (Successor.cyclicSuccessor polygon.joinedReadings_pos last) - collar.inner last) lastTime
  let firstError := outerFirst - innerFirst
  let lastError := outerLast - innerLast
  have firstBound : Norm.Basic.normSq firstError ≤ maximum :=
    (Norm.Bounds.normSq_sub_symm _ _).trans_le
      (inner_edge_displacement_le_maximum polygon directions collar first firstUnit)
  have lastBound : Norm.Basic.normSq lastError ≤ maximum :=
    (Norm.Bounds.normSq_sub_symm _ _).trans_le
      (inner_edge_displacement_le_maximum polygon directions collar last lastUnit)
  have errorBound : Norm.Basic.normSq (firstError - lastError) ≤ error :=
    (Norm.Bounds.normSq_sub_le_two _ _).trans
      ((Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Arithmetic.add_le_add_direct firstBound lastBound) (by decide)).trans_eq (by dsimp [error]; ring1))
  have paid := Norm.Stability.normGapDistanceSq_capped_le (outerFirst - outerLast) (firstError - lastError)
    errorSmall (clearance.property.2 first last nonneighbors firstTime lastTime firstUnit lastUnit) errorBound
  have reading : (outerFirst - outerLast) - (firstError - lastError) = innerFirst - innerLast := by
    dsimp only [firstError, lastError]
    ring1
  exact paid.trans_eq (congrArg Norm.Basic.normSq reading)

/-- The transferred inner floor reads only the original clearance and retained displacement maximum. -/
theorem innerClearance_read (polygon : Polygon path) (directions : polygon.CornerDirections)
    (collar : Collar polygon directions) (clearance : polygon.NonneighborClearance)
    (close : InnerClose polygon collar (clearance.val / 4)) :
    (innerClearance polygon directions collar clearance close).val =
      let error := 4 * displacementMaximum polygon directions collar
      min 1 (Norm.Stability.normGapDistanceSq clearance.val error (2 + 3 * error)) := by
  unfold innerClearance
  rfl

/-- The same inner-edge floor bounds the actual retained inner cyclic coordinate function. -/
theorem InnerClearance.coordinates (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) (clearance : InnerClearance polygon collar) :
    NonneighborBound polygon.joinedReadings_pos
      (fun index => collar.inner index) clearance.val := clearance.property.2

/-- The retained inner floor survives the original anchored reversal and exact count transports.

Both independent edge parameters are complemented by reversal. The same
stored scalar, vertex coordinates and original bounded labels remain the
owners of the resulting floor on the actual filling word.
-/
theorem InnerClearance.word (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) (clearance : InnerClearance polygon collar) :
    NonneighborBound (Nat.zero_lt_succ (collar.count - 3 + 2))
      (fun index => collar.inner (innerWord polygon collar index)) clearance.val := by
  let positive : 0 < collar.count := polygon.joinedReadings_pos.trans_eq collar.count_eq.symm
  have original := (clearance.coordinates polygon collar).cast collar.count_eq.symm positive
  have reversed := original.reversed
  have transported := reversed.cast (innerWord_count polygon collar).symm
    (Nat.zero_lt_succ (collar.count - 3 + 2))
  intro first last nonneighbors firstTime lastTime firstUnit lastUnit
  have spec := transported first last nonneighbors firstTime lastTime firstUnit lastUnit
  unfold Boundary.point
  dsimp only
  rewrite [innerWord_apply, innerWord_apply, innerWord_apply, innerWord_apply]
  exact spec

/-- Paid original offsets construct a complete finite coordinate comparison on each retained inner edge.

The same original outer edge supplies its positive quadrance floor.
Half that floor pays the pointwise squared displacement, leaving a strict
dominance margin for the existing synchronized segment constructor.
-/
private theorem inner_segment_comparison (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions)
    (close : InnerClose polygon collar ((overlaps.parameters.lower / 4) / 2))
    (index : Fin polygon.joinedReadings.length) :
    let next := Successor.cyclicSuccessor polygon.joinedReadings_pos index
    SegmentHomotopyFormula coordinatePolynomial coordinatePolynomial
      (polygon.joinedReadings[index.val]'index.isLt).2.1.1
      (polygon.joinedReadings[next.val]'next.isLt).2.1.1 (collar.inner index) (collar.inner next) := by
  let next := Successor.cyclicSuccessor polygon.joinedReadings_pos index
  let source := (polygon.joinedReadings[index.val]'index.isLt).2.1.1
  let target := (polygon.joinedReadings[next.val]'next.isLt).2.1.1
  let floor := overlaps.parameters.lower / 4
  have floorPositive : 0 < floor := Field.div_pos_direct overlaps.parameters.positive (by decide)
  apply SegmentHomotopyFormula.of_normDominance coordinatePolynomial coordinatePolynomial
    source target (collar.inner index) (collar.inner next) (floor - floor / 2)
    (Arithmetic.sub_pos_direct (Field.half_lt_self floorPositive))
  intro time unit
  have lower := (source_edge_bounds polygon (Code.encode index (0 : Fin 2)) unit).1
  have lineEq := source_line_encode polygon index (0 : Fin 2) time
  have joined := congrArg Prod.fst (polygon.joined_closed.cyclic_get polygon.joinedReadings_pos index)
  have referenceEq := congrArg (fun point => Affine.line source (point - source) time) joined
  have outerLower : floor ≤ Norm.Basic.normSq (Affine.line source (target - source) time) :=
    lower.trans_eq ((congrArg Norm.Basic.normSq lineEq).trans (congrArg Norm.Basic.normSq referenceEq))
  have error := inner_point_close polygon collar close index unit
  have residual : Norm.Basic.normSq (Affine.line source (target - source) time -
      Affine.line (collar.inner index) (collar.inner next - collar.inner index) time) ≤ floor / 2 :=
    ((Norm.Bounds.normSq_sub_symm _ _).trans_lt
      ((congrArg (fun point => Norm.Basic.normSq (point - Affine.line source (target - source) time))
        (inner_point_eq polygon collar index time)).symm.trans_lt error)).le
  rewrite [coordinatePolynomial_eval, coordinatePolynomial_eval]
  exact Arithmetic.sub_le_sub_direct outerLower residual

/-- The actual retained inner cycle has the same raw coordinate winding as its original closed outer polygon.

Every inner segment uses the original bounded successor and stored inner
vertices. The ordered finite sum contains each such edge exactly once;
its reference is the original polygon's retained joined target word.
-/
@[expose] def InnerWinding (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) : Prop :=
  (List.ofFn fun index : Fin polygon.joinedReadings.length =>
    (Path.Segment.segment coordinatePolynomial (collar.inner index)
      (collar.inner (Successor.cyclicSuccessor polygon.joinedReadings_pos index))).doubledWinding).sum =
    Winding.Polygon.Basic.closedRaw coordinatePolynomial (path.first.get polygon.firstIndex)
      polygon.joinedParameterVertices

/-- The same paid pointwise offsets preserve the complete winding of the retained inner boundary.

The original increasing index spine closes both coordinate readings.
Segment comparisons telescope along those exact occurrences, and paired
cyclic readbacks identify the reference sum with the original joined word.
-/
theorem inner_winding_eq (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions)
    (close : InnerClose polygon collar ((overlaps.parameters.lower / 4) / 2)) : InnerWinding polygon collar := by
  let indices := List.ofFn fun index : Fin polygon.joinedReadings.length => index
  let source := fun index : Fin polygon.joinedReadings.length =>
    (polygon.joinedReadings[index.val]'index.isLt).2.1.1
  let weight := fun entry : ParameterPath.Segment path × ((Canonical × Canonical) × (Canonical × Canonical)) =>
    (Path.Segment.segment coordinatePolynomial entry.2.1.1 entry.2.2.1).doubledWinding
  have compared := Winding.Polygon.Comparison.pathSum_eq_of_homotopy coordinatePolynomial coordinatePolynomial
    (PathEndpoints.cyclic_indices polygon.joinedReadings_pos) source (fun index => collar.inner index)
    (fun index _member => inner_segment_comparison polygon collar close index)
  have sameWords : (indices.map fun index => (Path.Segment.segment coordinatePolynomial (source index)
      (source (Successor.cyclicSuccessor polygon.joinedReadings_pos index))).doubledWinding) =
        polygon.joinedReadings.map weight := by
    apply (List.OfFn.Basic.map_ofFn).trans
    apply Eq.trans (List.OfFn.Basic.ofFn_congr (fun index => ?_))
      (List.OfFn.Basic.ofFn_map_cast polygon.joinedReadings rfl weight)
    have joined := congrArg Prod.fst (polygon.joined_closed.cyclic_get polygon.joinedReadings_pos index)
    exact congrArg (fun target => (Path.Segment.segment coordinatePolynomial (source index) target).doubledWinding)
      joined.symm
  have verticesEq : polygon.joinedParameterVertices = polygon.joinedReadings.map (fun entry => entry.2.2.1) := by
    rewrite [polygon.joinedParameterVertices_eq, polygon.joinedParameterEdges_eq, List.Map.map_map]
    rfl
  have originalSum := Winding.Polygon.Basic.chainRaw_eq_pathSum coordinatePolynomial polygon.joined_closed Prod.fst
  rewrite [← verticesEq] at originalSum
  have baseNonzero : coordinatePolynomial.eval (path.first.get polygon.firstIndex) ≠ 0 := by
    rewrite [coordinatePolynomial_eval]
    intro zero
    have positive := overlaps.parameters.positive.trans_le (path.first.lower polygon.firstIndex)
    rewrite [zero, Norm.Basic.normSq_zero] at positive
    exact (by decide : ¬(0 : Fraction.Rational) < 0) positive
  have closed := Winding.Polygon.Stationary.closedRaw_eq_chainRaw coordinatePolynomial
    (path.first.get polygon.firstIndex) polygon.joinedParameterVertices polygon.joined_parameter_terminal baseNonzero
  let innerWeight := fun index : Fin polygon.joinedReadings.length =>
    (Path.Segment.segment coordinatePolynomial (collar.inner index)
      (collar.inner (Successor.cyclicSuccessor polygon.joinedReadings_pos index))).doubledWinding
  have innerWord : indices.map innerWeight = List.ofFn innerWeight :=
    List.OfFn.Basic.map_ofFn (function := fun index => index) (transform := innerWeight)
  change (List.ofFn innerWeight).sum = _
  calc
    _ = (indices.map innerWeight).sum := congrArg List.sum innerWord.symm
    _ = (indices.map fun index => (Path.Segment.segment coordinatePolynomial (source index)
        (source (Successor.cyclicSuccessor polygon.joinedReadings_pos index))).doubledWinding).sum := compared
    _ = (polygon.joinedReadings.map weight).sum := congrArg List.sum sameWords
    _ = Winding.Polygon.Basic.chainRaw coordinatePolynomial (path.first.get polygon.firstIndex)
        polygon.joinedParameterVertices := originalSum.symm
    _ = _ := closed.symm

/-- The anchored reversed inner word negates the same original inner cycle's exact coordinate winding sum.

Both count transports preserve the original bounded occurrences. The
pointwise word readbacks identify the same cached coordinates before the
finite cyclic reversal accounts for every original edge once.
-/
theorem innerWord_winding_reverse (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) :
    (List.ofFn fun index : Fin (collar.count - 3 + 3) =>
      (Path.Segment.segment coordinatePolynomial (collar.inner (innerWord polygon collar index))
        (collar.inner (innerWord polygon collar
          (Successor.cyclicSuccessor (Nat.zero_lt_succ (collar.count - 3 + 2)) index)))).doubledWinding).sum =
      -(List.ofFn fun index : Fin polygon.joinedReadings.length =>
        (Path.Segment.segment coordinatePolynomial (collar.inner index)
          (collar.inner (Successor.cyclicSuccessor polygon.joinedReadings_pos index))).doubledWinding).sum := by
  let positive : 0 < collar.count := polygon.joinedReadings_pos.trans_eq collar.count_eq.symm
  let coordinates : Fin collar.count → Canonical := fun index => collar.inner (Fin.cast collar.count_eq index)
  let reversed := fun index : Fin collar.count => coordinates (Reversal.index positive index)
  have entries : ∀ index : Fin (collar.count - 3 + 3),
      (Path.Segment.segment coordinatePolynomial (collar.inner (innerWord polygon collar index))
        (collar.inner (innerWord polygon collar
          (Successor.cyclicSuccessor (Nat.zero_lt_succ (collar.count - 3 + 2)) index)))).doubledWinding =
        (Path.Segment.segment coordinatePolynomial (reversed (Fin.cast (innerWord_count polygon collar) index))
          (reversed (Fin.cast (innerWord_count polygon collar)
            (Successor.cyclicSuccessor (Nat.zero_lt_succ (collar.count - 3 + 2)) index)))).doubledWinding := by
    intro index
    exact congrArg₂ (fun first last : Canonical =>
      (Path.Segment.segment coordinatePolynomial first last).doubledWinding)
      (congrArg (fun label => collar.inner label) (innerWord_apply polygon collar index))
      (congrArg (fun label => collar.inner label) (innerWord_apply polygon collar
        (Successor.cyclicSuccessor (Nat.zero_lt_succ (collar.count - 3 + 2)) index)))
  have root := cyclicSum_cast coordinatePolynomial (innerWord_count polygon collar)
    (Nat.zero_lt_succ (collar.count - 3 + 2)) positive reversed
  have opposite := cyclicSum_reverse coordinatePolynomial positive coordinates
  have original := cyclicSum_cast coordinatePolynomial collar.count_eq positive polygon.joinedReadings_pos
    (fun index => collar.inner index)
  exact (congrArg List.sum (List.OfFn.Basic.ofFn_congr entries)).trans
    (root.trans (opposite.trans (congrArg (fun reading : Int => -reading) original)))

/-- The same original reversed inner word has raw coordinate winding four, representing one positive circuit.

The finite sum follows the actual retained word and its cyclic successor.
Every coordinate belongs to the same original collar bank.
-/
@[expose] def InnerWordWinding (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) : Prop :=
  (List.ofFn fun index : Fin (collar.count - 3 + 3) =>
    (Path.Segment.segment coordinatePolynomial (collar.inner (innerWord polygon collar index))
      (collar.inner (innerWord polygon collar
        (Successor.cyclicSuccessor (Nat.zero_lt_succ (collar.count - 3 + 2)) index)))).doubledWinding).sum = 4

/-- The original positive inner-word certificate reads winding four on its same anchored boundary.

The exact cyclic table identity follows the retained original vertex word
and coordinate bank. Its winding proof is the same guarantee already
provided by the automatic collar builder; no further geometric certificate
or coordinate reconstruction is needed.
-/
theorem InnerWordWinding.boundary_sum (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) (winding : InnerWordWinding polygon collar) :
    ((Stokes.VertexWord.boundary (innerWord polygon collar)).map fun edge =>
      (Path.Segment.segment coordinatePolynomial (collar.inner edge.start)
        (collar.inner edge.finish)).doubledWinding).sum = 4 :=
  (edgeSum_eq_cyclicSum coordinatePolynomial (fun index => collar.inner index)
    (Nat.zero_lt_succ (collar.count - 3 + 2)) (innerWord polygon collar)).trans winding

/-- The same original anchored inner boundary has translated-coordinate winding four at zero.

Each original edge's translation identity removes zero from its two scalar
endpoint differences. Structural map congruence transports only those
edge readings, retaining the original boundary list and coordinate bank.
-/
theorem InnerWordWinding.translated_boundary_sum (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) (winding : InnerWordWinding polygon collar) :
    ((Stokes.VertexWord.boundary (innerWord polygon collar)).map fun edge =>
      (Path.Segment.segment (Translated.translatedCoordinate 0) (collar.inner edge.start)
        (collar.inner edge.finish)).doubledWinding).sum = 4 := by
  have entries (edge : Stokes.OrientedEdge polygon.joinedReadings.length) :
      (Path.Segment.segment (Translated.translatedCoordinate 0) (collar.inner edge.start)
        (collar.inner edge.finish)).doubledWinding =
          (Path.Segment.segment coordinatePolynomial (collar.inner edge.start)
            (collar.inner edge.finish)).doubledWinding := by
    have translated := Coordinate.segment_winding_translated 0 (collar.inner edge.start) (collar.inner edge.finish)
    rewrite [Gaussian.Basic.sub_zero, Gaussian.Basic.sub_zero] at translated
    exact translated
  have mapped := List.Map.map_congr_left (values := Stokes.VertexWord.boundary (innerWord polygon collar))
    (fun edge _member => entries edge)
  exact (congrArg List.sum mapped).trans (winding.boundary_sum polygon collar)

/-- The internally retained winding comparison gives one positive circuit of the original reversed inner word.

The original joined inward polygon has raw winding minus four for every
positive sheet count. Reversing its same retained inner cycle negates
that scalar without another monodromy, geometric or normalization input.
-/
theorem InnerWinding.word (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) (winding : InnerWinding polygon collar) :
    InnerWordWinding polygon collar := by
  have inward := Eq.trans winding (polygon.joined_parameter_winding)
  exact (innerWord_winding_reverse polygon collar).trans
    ((congrArg (fun reading : Int => -reading) inward).trans (by decide : -(-4 : Int) = 4))

/-- Retain the original finite worker outcome on the supplied cached inner word.

The stored count pays the active word's structural budget. Equal-carrier
transport preserves the actual coordinates and supplied word while the
existing worker materializes its original outcome once.
-/
private def prepareInnerResult (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions)
    (values : Data.Vector (Fin polygon.joinedReadings.length) (collar.count - 3 + 3)) :
    Ear.Filling.Result (fun index => collar.inner index) values := by
  let count := collar.count
  let readings := collar.inner
  let vertices := values
  let boundedReadings : Fin count → Canonical :=
    cast (congrArg (fun bound => Fin bound → Canonical) collar.count_eq.symm) (fun index => readings index)
  let boundedVertices : Data.Vector (Fin count) (count - 3 + 3) :=
    cast (congrArg (fun bound => Data.Vector (Fin bound) (count - 3 + 3)) collar.count_eq.symm) vertices
  let result := Ear.Filling.prepare (vertexCount := count)
    (count - 3) boundedReadings boundedVertices
  have sameType : ∀ {stored original : Nat} (same : stored = original)
      (readings : Fin original → Canonical) (vertices : Data.Vector (Fin original) (count - 3 + 3)),
      Ear.Filling.Result
        (cast (congrArg (fun bound => Fin bound → Canonical) same.symm) readings)
        (cast (congrArg (fun bound => Data.Vector (Fin bound) (count - 3 + 3)) same.symm) vertices) =
          Ear.Filling.Result readings vertices := by
    intro stored original same readings vertices
    cases same
    rfl
  let retained : Ear.Filling.Result (fun index => readings index) vertices :=
    cast (sameType collar.count_eq (fun index => readings index) vertices) result
  exact retained

/-- Successful original finite filling with exact indexed contacts on the same cached inner vertex word.

This exact type view retains the original positive incidence certificate
and successful execution trace, with their original coordinate owner and
word indices. Its geometric proof identifies every face intersection with
the original shared indexed simplex; the retained successful data is unchanged.
-/
@[expose] def InnerFilling (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions)
    (values : Data.Vector (Fin polygon.joinedReadings.length) (collar.count - 3 + 3)) :=
  {filled : Ear.Filling.Success (fun index => collar.inner index) values //
    Triangulation.FaceIntersections (fun index => collar.inner index) filled.1.val}

/-- Fill the original retained inner word using its internally certified embedding and positive winding.

The supplied cached root word, stored count and original coordinate bank
feed the existing finite worker once. Its completeness proof excludes every stopped
trace, so the returned positive incidence mesh and successful trace are the
actual retained worker result. Their exact face contacts are derived from
the same trace and word geometry, without a supplied contact certificate.
-/
def prepareInner (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions)
    (values : Data.Vector (Fin polygon.joinedReadings.length) (collar.count - 3 + 3))
    (word_eq : values = innerWord polygon collar) (embedded : InnerEmbedded polygon collar)
    (inner : InnerCap overlaps) (outside : OutsideInnerCap polygon collar inner)
    (winding : InnerWordWinding polygon collar) :
    InnerFilling polygon collar values := by
  change {filled : Ear.Filling.Success (fun index => collar.inner index) values //
    Triangulation.FaceIntersections (fun index => collar.inner index) filled.1.val}
  let retained := prepareInnerResult polygon collar values
  have wordEmbedded : Boundary.Embedded (Nat.zero_lt_succ (collar.count - 3 + 2))
      (fun index => collar.inner (values index)) :=
    Eq.mpr (congrArg (fun word : Data.Vector (Fin polygon.joinedReadings.length) (collar.count - 3 + 3) =>
      Boundary.Embedded (Nat.zero_lt_succ (collar.count - 3 + 2))
        (fun index => collar.inner (word index))) word_eq) (embedded.word polygon collar)
  have wordOff (edge : Fin (collar.count - 3 + 3)) (time : Fraction.Rational)
      (unit : 0 ≤ time ∧ time ≤ 1) :
      Boundary.point (Nat.zero_lt_succ (collar.count - 3 + 2))
        (fun index => collar.inner (values index)) edge time ≠ 0 := by
    have reading := congrArg
      (fun word : Data.Vector (Fin polygon.joinedReadings.length) (collar.count - 3 + 3) =>
        Boundary.point (Nat.zero_lt_succ (collar.count - 3 + 2))
          (fun index => collar.inner (word index)) edge time) word_eq
    intro same
    exact outside.inner_word_avoids_zero polygon collar inner edge time unit (reading.symm.trans same)
  have sameWinding := congrArg
    (fun word : Data.Vector (Fin polygon.joinedReadings.length) (collar.count - 3 + 3) =>
      ((Stokes.VertexWord.boundary word).map fun (edge : Stokes.OrientedEdge polygon.joinedReadings.length) =>
        (Path.Segment.segment (Translated.translatedCoordinate 0)
          (collar.inner edge.start) (collar.inner edge.finish)).doubledWinding).sum) word_eq
  have four : ((Stokes.VertexWord.boundary values).map fun edge =>
      (Path.Segment.segment (Translated.translatedCoordinate 0)
        (collar.inner edge.start) (collar.inner edge.finish)).doubledWinding).sum = 4 :=
    sameWinding.trans (winding.translated_boundary_sum polygon collar)
  let succeeded := Ear.Filling.Result.success (coordinates := fun index => collar.inner index)
    (remaining := collar.count - 3) (vertices := values) retained wordEmbedded 0 wordOff four
  exact ⟨succeeded, succeeded.2.face_intersections wordEmbedded 0 wordOff four⟩

/-- Each original inner vertex belongs to the retained cap's same full branch source box.

The original vertex is a corner of its own second collar triangle. Its
stored inner-coordinate readback transports that face's chart admission
without constructing another coordinate or changing its branch owner.
-/
theorem ChartContains.inner_vertex (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) (charted : ChartContains polygon collar)
    (index : Fin polygon.joinedReadings.length) :
    (overlaps.cap.neighborhoods.box (faces.holes[hole.val]'hole.isLt).index).Contains (collar.inner index) := by
  have corner : CornerWalks.OrientedTriangle.ContainsVertex
      (collar.mesh.faces (Code.encode index (1 : Fin 2))) (IndexedQuadrilaterals.innerIndex index) := by
    rewrite [collar.faces_eq, IndexedQuadrilaterals.cyclicFace_encode]
    exact Or.inr (Or.inl rfl)
  have inside := charted (Code.encode index (1 : Fin 2))
    (vertex polygon collar (IndexedQuadrilaterals.innerIndex index))
    (face_contains_vertex polygon collar _ _ corner)
  exact Eq.mp (congrArg
    (fun point => (overlaps.cap.neighborhoods.box (faces.holes[hole.val]'hole.isLt).index).Contains point)
    (vertex_inner polygon collar index)) inside

namespace InnerFilling

/-- Read a point of an original retained inner face using its two affine parameters.

The supplied successful filling remains the mesh owner. Its original
bounded face reads three labels from the same retained inner-coordinate
bank, with no replacement triangle table or coordinate cache.
-/
def facePoint (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions)
    {values : Data.Vector (Fin polygon.joinedReadings.length) (collar.count - 3 + 3)}
    (filled : InnerFilling polygon collar values) (face : Fin (collar.count - 3 + 1))
    (outer inner : Fraction.Rational) : Canonical :=
  let triangle := filled.val.1.val.faces face
  Affine.Triangle.point (collar.inner triangle.first) (collar.inner triangle.second)
    (collar.inner triangle.third) outer inner

/-- The inner face reader uses exactly its original cached face and inner-coordinate bank. -/
theorem facePoint_eq (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions)
    {values : Data.Vector (Fin polygon.joinedReadings.length) (collar.count - 3 + 3)}
    (filled : InnerFilling polygon collar values) (face : Fin (collar.count - 3 + 1))
    (outer inner : Fraction.Rational) :
    facePoint polygon collar filled face outer inner =
      let triangle := filled.val.1.val.faces face
      Affine.Triangle.point (collar.inner triangle.first) (collar.inner triangle.second)
        (collar.inner triangle.third) outer inner := by
  unfold facePoint
  rfl

/-- Read a point on an original bounded side of the same retained inner face. -/
def edgePoint (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions)
    {values : Data.Vector (Fin polygon.joinedReadings.length) (collar.count - 3 + 3)}
    (filled : InnerFilling polygon collar values) (face : Fin (collar.count - 3 + 1))
    (side : Fin 3) (time : Fraction.Rational) : Canonical :=
  let edge := (filled.val.1.val.faces face).edge side
  Affine.line (collar.inner edge.start) (collar.inner edge.finish - collar.inner edge.start) time

/-- Each inner side reader retains its original directed edge endpoints and scalar parameter. -/
theorem edgePoint_eq (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions)
    {values : Data.Vector (Fin polygon.joinedReadings.length) (collar.count - 3 + 3)}
    (filled : InnerFilling polygon collar values) (face : Fin (collar.count - 3 + 1))
    (side : Fin 3) (time : Fraction.Rational) :
    edgePoint polygon collar filled face side time =
      let edge := (filled.val.1.val.faces face).edge side
      Affine.line (collar.inner edge.start) (collar.inner edge.finish - collar.inner edge.start) time := by
  unfold edgePoint
  rfl

/-- Opposite original inner face sides read the same parameter point at complementary times.

The supplied equality concerns the original indexed edge occurrences.
Their exact inner-coordinate endpoints then give scalar point equality,
which transports an existing branch-point cache to the opposite occurrence.
-/
theorem edgePoint_reverse (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions)
    {values : Data.Vector (Fin polygon.joinedReadings.length) (collar.count - 3 + 3)}
    (filled : InnerFilling polygon collar values)
    (first last : Fin (collar.count - 3 + 1)) (firstSide lastSide : Fin 3)
    (opposite : (filled.val.1.val.faces last).edge lastSide =
      ((filled.val.1.val.faces first).edge firstSide).reverse)
    (time : Fraction.Rational) :
    edgePoint polygon collar filled first firstSide time =
      edgePoint polygon collar filled last lastSide (1 - time) := by
  have firstReading := edgePoint_eq polygon collar filled first firstSide time
  have lastReading := edgePoint_eq polygon collar filled last lastSide (1 - time)
  dsimp only at firstReading lastReading
  rewrite [opposite, Stokes.OrientedEdge.reverse_start, Stokes.OrientedEdge.reverse_finish] at lastReading
  exact firstReading.trans ((Affine.Segment.line_reverse _ _ time).symm.trans lastReading.symm)

/-- Every point of an original retained inner face stays in the same full branch source box.

All three original inner corners already lie in that box. Two successive
unit affine interpolations preserve its coordinate bounds, including the
ramification center and every original closed face side.
-/
theorem chart_contains (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions)
    {values : Data.Vector (Fin polygon.joinedReadings.length) (collar.count - 3 + 3)}
    (filled : InnerFilling polygon collar values) (charted : ChartContains polygon collar)
    (face : Fin (collar.count - 3 + 1)) (point : Canonical)
    (member : Triangulation.FaceContains (fun index => collar.inner index) filled.val.1.val face point) :
    (overlaps.cap.neighborhoods.box (faces.holes[hole.val]'hole.isLt).index).Contains point := by
  obtain ⟨outer, inner, outerUnit, innerUnit, same⟩ := member
  have firstInside := charted.inner_vertex polygon collar (filled.val.1.val.faces face).first
  have secondInside := charted.inner_vertex polygon collar (filled.val.1.val.faces face).second
  have thirdInside := charted.inner_vertex polygon collar (filled.val.1.val.faces face).third
  have inside := Box.contains_line firstInside (Box.contains_line secondInside thirdInside innerUnit) outerUnit
  exact Eq.mp (congrArg
    (fun parameter => (overlaps.cap.neighborhoods.box (faces.holes[hole.val]'hole.isLt).index).Contains parameter)
    same) inside

/-- Prepare one admitted inner-face point in its original retained branch coordinate. -/
private def preparePoint (overlaps : BranchOverlaps cycle start capSquare) {path : ParameterPath overlaps requested}
    (polygon : Polygon path) {directions : polygon.CornerDirections} (collar : Collar polygon directions)
    {values : Data.Vector (Fin polygon.joinedReadings.length) (collar.count - 3 + 3)}
    (filled : InnerFilling polygon collar values) (charted : ChartContains polygon collar)
    (face : Fin (collar.count - 3 + 1)) (parameter : Canonical)
    (member : Triangulation.FaceContains (fun index => collar.inner index) filled.val.1.val face parameter) :
    PSigma fun inside : (overlaps.cap.neighborhoods.box (faces.holes[hole.val]'hole.isLt).index).Contains parameter =>
      Cap.Point overlaps.cap.neighborhoods (faces.holes[hole.val]'hole.isLt).index parameter inside :=
  let cap := overlaps.cap
  let retainedNeighborhoods := cap.neighborhoods
  let branch := (faces.holes[hole.val]'hole.isLt).index
  have inside : (retainedNeighborhoods.box branch).Contains parameter :=
    chart_contains polygon collar filled charted face parameter member
  let coordinate := retainedNeighborhoods.coordinate branch parameter inside
  ⟨inside, (Cap.Point.ofCoordinate (neighborhoods := retainedNeighborhoods) (index := branch)
    (parameter := parameter) coordinate).val⟩

/-- Prepare an original inner-face reading with its actual branch coordinate, paired image and equation procedure.

The retained filling supplies its original face and inner-coordinate
bank. Its two unit parameters admit the point in the same full branch
source before one coordinate is prepared. The original cap family remains
the owner, so its retained coefficient supplies subsequent jets directly.
-/
def prepareFace (overlaps : BranchOverlaps cycle start capSquare) {path : ParameterPath overlaps requested}
    (polygon : Polygon path) {directions : polygon.CornerDirections} (collar : Collar polygon directions)
    {values : Data.Vector (Fin polygon.joinedReadings.length) (collar.count - 3 + 3)}
    (filled : InnerFilling polygon collar values) (charted : ChartContains polygon collar)
    (face : Fin (collar.count - 3 + 1)) (outer inner : Fraction.Rational)
    (outerUnit : 0 ≤ outer ∧ outer ≤ 1) (innerUnit : 0 ≤ inner ∧ inner ≤ 1) :
    PSigma fun inside : (overlaps.cap.neighborhoods.box (faces.holes[hole.val]'hole.isLt).index).Contains
        (facePoint polygon collar filled face outer inner) =>
      Cap.Point overlaps.cap.neighborhoods (faces.holes[hole.val]'hole.isLt).index
        (facePoint polygon collar filled face outer inner) inside :=
  let parameter := facePoint polygon collar filled face outer inner
  have member : Triangulation.FaceContains (fun index => collar.inner index) filled.val.1.val face parameter :=
    ⟨outer, inner, outerUnit, innerUnit, (facePoint_eq polygon collar filled face outer inner).symm⟩
  preparePoint overlaps polygon collar filled charted face parameter member

/-- Prepare an original inner-face side using the same admitted point construction.

The original indexed boundary membership supplies face containment without
another numerical side selector. One retained point carries the original
branch inverse, paired image and equation procedure; exact opposite-side
readback can transport this same cache instead of preparing a second view.
-/
def prepareEdge (overlaps : BranchOverlaps cycle start capSquare) {path : ParameterPath overlaps requested}
    (polygon : Polygon path) {directions : polygon.CornerDirections} (collar : Collar polygon directions)
    {values : Data.Vector (Fin polygon.joinedReadings.length) (collar.count - 3 + 3)}
    (filled : InnerFilling polygon collar values) (charted : ChartContains polygon collar)
    (face : Fin (collar.count - 3 + 1)) (side : Fin 3)
    (time : Fraction.Rational) (unit : 0 ≤ time ∧ time ≤ 1) :
    PSigma fun inside : (overlaps.cap.neighborhoods.box (faces.holes[hole.val]'hole.isLt).index).Contains
        (edgePoint polygon collar filled face side time) =>
      Cap.Point overlaps.cap.neighborhoods (faces.holes[hole.val]'hole.isLt).index
        (edgePoint polygon collar filled face side time) inside :=
  let edge := (filled.val.1.val.faces face).edge side
  let parameter := edgePoint polygon collar filled face side time
  have boundary : edge ∈ (filled.val.1.val.faces face).boundary :=
    (Stokes.OrientedTriangle.boundary_mem_iff _ _).mpr ⟨side, rfl⟩
  have member : Triangulation.FaceContains (fun index => collar.inner index) filled.val.1.val face parameter :=
    Eq.mp (congrArg (Triangulation.FaceContains (fun index => collar.inner index) filled.val.1.val face)
      (edgePoint_eq polygon collar filled face side time).symm)
      (Triangulation.face_contains_edge (fun index => collar.inner index) filled.val.1.val face edge boundary unit)
  preparePoint overlaps polygon collar filled charted face parameter member

end InnerFilling

end

end Collar

end ParameterPath.Polygon

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
