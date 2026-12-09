module

import Purelib.RootIsolation.Power.Frame.Preparation.Budget
public import Purelib.RootIsolation.Power.Frame.Preparation.Segment
public import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Coordinates
public import Purelib.Polynomial.Clearance.Box.Region
public import Purelib.Polynomial.Geometry.Grid.ClearGrid
import Purelib.Approximation.Rational.Geometric.Search
public import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions
import Purelib.Geometry.Rational.Box.Bounds
import Purelib.Polynomial.Clearance.Box.Line.Restriction
import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Geometric
import Purelib.Approximation.Gaussian.Geometric
import Purelib.RootIsolation.Track.Inverse.CoordinateSamples
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib.Data.Rat.Fraction
open Purelib.Polynomial.Dense.Gaussian

/-!
# Common original-owner root preparation over cleared grid cells

The cell's original lower line and closed-region clearance supply one
positive radicand floor. One retained segment budget at the original
anchor computes the numerical caches, and every actual cell point reuses
those same bounds and its same original frame tracks.
-/

public section

namespace Purelib.RootIsolation.Power.Frame.Preparation.Region

open Purelib.RootIsolation.Power.Frame
open Purelib.RootIsolation.Power.Frame.Preparation renaming Budget -> ScalarBudget
open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Purelib.RootIsolation
open Purelib.Approximation.Rational
open Purelib.Geometry.Rectangle.Partition
open Purelib.Approximation.Gaussian.Geometric
open Purelib.Polynomial.Approximation.Gaussian

variable {polynomial : Geometry.ClearPath.GaussianPolynomial} {baseAmbient : Box}
  {degree : Nat.Positive.RootDegree}

set_option genInjectivity false in
/-- A cleared original grid cell with one retained numerical preparation cache for every actual contained point.

The original cell and its complete closed-region certificate remain
parameters. A smaller positive bound on its same lower grid line supplies
the anchored segment whose cached radius and boundary margin are reused
throughout the original cell.
-/
structure Budget (cell : Geometry.Grid.ClearGrid.Cell polynomial baseAmbient)
    (clearance : Clearance.Box.Region.RegionClearance polynomial cell.box) (degree : Nat.Positive.RootDegree) where
  /-- The original anchor with a stationary segment on the same retained lower grid line. -/
  source : Geometry.ClearPath.ClearSegment polynomial cell.box cell.box.anchor cell.box.anchor
  /-- The source uses the exact minimum of the original line and closed-region bounds. -/
  source_bound : source.clearanceBound = min cell.vertical.lower.clearance.bound clearance.bound
  /-- The complete retained numerical cache of that same original anchored segment. -/
  data : Segment.Budget source degree
  /-- The retained base-polynomial squared slope bound on the original cell. -/
  baseLipschitz : Fraction.Rational
  /-- The base slope cache is computed once on the same original cell box. -/
  baseLipschitz_eq : baseLipschitz = Bounds.Box.denseLipschitzBound polynomial cell.box
  /-- The retained finite dyadic depth of the actual cell subdivision. -/
  depth : Nat
  /-- The stored depth pays both root transport and the same prepared roots' inverse-target squares. -/
  depthPaid : quarterRadius (baseLipschitz * cell.box.diagonalSq) depth <
    min data.bound (data.coordinateRadius ^ 2)

constructive_injectivity Budget

namespace Budget

variable {cell : Geometry.Grid.ClearGrid.Cell polynomial baseAmbient}
  {clearance : Clearance.Box.Region.RegionClearance polynomial cell.box}

/-- Compute one anchored root budget from the original grid cell's line and closed-region certificates. -/
def ofCell (cell : Geometry.Grid.ClearGrid.Cell polynomial baseAmbient)
    (clearance : Clearance.Box.Region.RegionClearance polynomial cell.box) (degree : Nat.Positive.RootDegree) :
    Budget cell clearance degree :=
  let bound := min cell.vertical.lower.clearance.bound clearance.bound
  have positive : 0 < bound := Fraction.Order.Basic.lt_min cell.vertical.lower.clearance.positive clearance.positive
  let line := (cell.vertical.lower.clearance.restrict cell.box_refines).withBound bound positive
    (Fraction.Order.Basic.min_le_left _ _)
  let source : Geometry.ClearPath.ClearSegment polynomial cell.box cell.box.anchor cell.box.anchor :=
    .horizontal cell.horizontal.lower.coordinate cell.horizontal.lower.coordinate cell.vertical.lower.coordinate
      (Fraction.Order.Basic.le_refl _) cell.box.x_valid (Fraction.Order.Basic.le_refl _) cell.box.x_valid line
  let baseLipschitz := Bounds.Box.denseLipschitzBound polynomial cell.box
  let data := Segment.Budget.ofSegment source degree
  let movement := baseLipschitz * cell.box.diagonalSq
  have movementNonnegative : 0 ≤ movement := Order.Arithmetic.mul_nonneg_direct
    (Bounds.Box.denseLipschitzBound_pos polynomial cell.box).le cell.box.diagonalSq_nonneg
  let allowance := min data.bound (data.coordinateRadius ^ 2)
  have allowancePositive : 0 < allowance := Fraction.Order.Basic.lt_min data.bound_positive
    (Order.Arithmetic.pow_pos_direct data.coordinateRadius_positive 2)
  let depth := Geometric.Search.firstQuarterBelow movement 0 allowance
  ⟨source, rfl, data, baseLipschitz, rfl, depth,
    Geometric.Search.firstQuarterBelow_accurate movement movementNonnegative 0 allowance allowancePositive⟩

/-- Every actual cell radicand pays the same original anchored source's positive quadrance floor. -/
theorem parameterLower (budget : Budget cell clearance degree) (point : Gaussian.Basic.Canonical)
    (inside : cell.box.Contains point) :
    budget.source.clearanceBound ≤ Gaussian.Norm.Basic.normSq (polynomial.eval point) :=
  budget.source_bound.trans_le ((Fraction.Order.Basic.min_le_right _ _).trans (clearance.lower point inside))

/-- Every actual cell radicand lies below the same retained original ambient evaluation ceiling. -/
theorem parameterUpper (budget : Budget cell clearance degree) (point : Gaussian.Basic.Canonical)
    (inside : cell.box.Contains point) : Gaussian.Norm.Basic.normSq (polynomial.eval point) ≤ budget.data.upper := by
  rewrite [budget.data.upper_eq]
  exact Bounds.Box.normSq_eval_le_denseEvalNormMajorant polynomial inside

/-- Prepare the same supplied original frame at any contained cell point using only the retained numerical caches. -/
@[expose] def prepare (budget : Budget cell clearance degree) (point : Gaussian.Basic.Canonical)
    (inside : cell.box.Contains point) {nonzero : polynomial.eval point ≠ 0} (frame : Frame nonzero degree)
    (supported : Frame.Supported frame) :
    Preparation frame (budget.data.separationAt (polynomial.eval point) (budget.parameterLower point inside)) :=
  budget.data.prepareAt (polynomial.eval point) (budget.parameterLower point inside)
    (budget.parameterUpper point inside) frame supported

/-- The exact original-owner prepared root bank at an actual point of the same cleared cell. -/
abbrev Realization (budget : Budget cell clearance degree) (point : Gaussian.Basic.Canonical)
    (inside : cell.box.Contains point) {nonzero : polynomial.eval point ≠ 0} (frame : Frame nonzero degree) :=
  Preparation.Budget.RealizationAt budget.data (polynomial.eval point) (budget.parameterLower point inside) frame

/-- Construct actual same-original-owner root programs at a contained cell point with the shared radius and margin. -/
def realize (budget : Budget cell clearance degree) (point : Gaussian.Basic.Canonical)
    (inside : cell.box.Contains point) {nonzero : polynomial.eval point ≠ 0} (frame : Frame nonzero degree)
    (supported : Frame.Supported frame) (atLeastTwo : 2 ≤ degree.value) : Realization budget point inside frame :=
  budget.data.realizeAt (polynomial.eval point) (budget.parameterLower point inside)
    (budget.parameterUpper point inside) frame supported atLeastTwo

/-- The same shared cached-fibre view at an actual contained point of the original cleared cell. -/
abbrev Fibre (budget : Budget cell clearance degree) (point : Gaussian.Basic.Canonical)
    (inside : cell.box.Contains point) :=
  Preparation.Budget.FibreAt budget.data (polynomial.eval point) (budget.parameterLower point inside)

/-- Prepare a supplied same original cell-point frame and materialize its complete prepared frame once. -/
def fibreOfOriginal (budget : Budget cell clearance degree) (point : Gaussian.Basic.Canonical)
    (inside : cell.box.Contains point) (original : Frame.Realization (polynomial.eval point) degree)
    (atLeastTwo : 2 ≤ degree.value) : Fibre budget point inside :=
  Preparation.Budget.FibreAt.ofOriginal budget.data (polynomial.eval point) (budget.parameterLower point inside)
    (budget.parameterUpper point inside) original atLeastTwo

/-- Materialize one original complete fibre and its retained prepared frame at an actual contained cell point. -/
def fibreAt (budget : Budget cell clearance degree) (point : Gaussian.Basic.Canonical)
    (inside : cell.box.Contains point) (atLeastTwo : 2 ≤ degree.value) : Fibre budget point inside :=
  let original := Frame.Realization.ofParameter (clearance.eval_ne_zero inside) degree atLeastTwo
  budget.fibreOfOriginal point inside original atLeastTwo

/-- The same retained polynomial's full-cell quadrance variation ceiling from its cached squared slope. -/
@[expose] def movement (budget : Budget cell clearance degree) : Fraction.Rational :=
  budget.baseLipschitz * cell.box.diagonalSq

/-- The cached full-cell variation ceiling is nonnegative. -/
theorem movement_nonnegative (budget : Budget cell clearance degree) : 0 ≤ budget.movement := by
  have slope : 0 < budget.baseLipschitz := by
    rewrite [budget.baseLipschitz_eq]
    exact Bounds.Box.denseLipschitzBound_pos _ _
  exact Order.Arithmetic.mul_nonneg_direct slope.le cell.box.diagonalSq_nonneg

/-- The retained finite cell subdivision pays the same original root-boundary margin. -/
theorem depth_small (budget : Budget cell clearance degree) :
    quarterRadius budget.movement budget.depth < budget.data.bound :=
  budget.depthPaid.trans_le (Fraction.Order.Basic.min_le_left _ _)

/-- The retained leaf depth also pays every original prepared root's common inverse-target square. -/
theorem coordinate_depth_small (budget : Budget cell clearance degree) :
    quarterRadius budget.movement budget.depth < budget.data.coordinateRadius ^ 2 :=
  budget.depthPaid.trans_le (Fraction.Order.Basic.min_le_right _ _)

/-- The original strict depth payment leaves one positive slack for every retained leaf. -/
theorem coordinate_slack_positive (budget : Budget cell clearance degree) :
    0 < budget.data.coordinateRadius ^ 2 -
      quarterRadius budget.movement budget.depth :=
  Order.Arithmetic.sub_pos_direct budget.coordinate_depth_small

/-- Raise the original retained depth to a requested floor while reusing the same numerical preparation caches.

The larger dyadic stage decreases the original quarter-radius allowance.
The anchored segment, complete root budget and base slope remain the same
stored objects; the operation performs no root preparation or bound search.
-/
@[expose] def withDepthFloor (budget : Budget cell clearance degree) (floor : Nat) :
    Budget cell clearance degree :=
  { budget with
    depth := max budget.depth floor
    depthPaid := (quarterRadius_antitone budget.movement_nonnegative (by
      rewrite [Nat.Order.max_eq_natMax]
      exact Nat.Order.le_max_left _ _)).trans_lt budget.depthPaid }

/-- Raising a depth retains the same original anchored clear segment. -/
theorem withDepthFloor_source (budget : Budget cell clearance degree) (floor : Nat) :
    (budget.withDepthFloor floor).source = budget.source := rfl

/-- Raising a depth retains the same complete numerical root-preparation cache. -/
theorem withDepthFloor_data (budget : Budget cell clearance degree) (floor : Nat) :
    (budget.withDepthFloor floor).data = budget.data := rfl

/-- Raising the depth preserves the same retained full-cell movement ceiling. -/
theorem withDepthFloor_movement (budget : Budget cell clearance degree) (floor : Nat) :
    (budget.withDepthFloor floor).movement = budget.movement := rfl

/-- The refined cell retains exactly the maximum of its original depth and requested floor. -/
theorem withDepthFloor_depth (budget : Budget cell clearance degree) (floor : Nat) :
    (budget.withDepthFloor floor).depth = max budget.depth floor := rfl

/-- Raising a retained cell depth preserves its original lower bound. -/
theorem depth_le_withDepthFloor (budget : Budget cell clearance degree) (floor : Nat) :
    budget.depth ≤ (budget.withDepthFloor floor).depth := by
  rewrite [budget.withDepthFloor_depth, Nat.Order.max_eq_natMax]
  exact Nat.Order.le_max_left _ _

/-- A raised cell depth pays its actual requested floor. -/
theorem floor_le_withDepthFloor (budget : Budget cell clearance degree) (floor : Nat) :
    floor ≤ (budget.withDepthFloor floor).depth := by
  rewrite [budget.withDepthFloor_depth, Nat.Order.max_eq_natMax]
  exact Nat.Order.le_max_right _ _

/-- A requested floor above the original depth is the exact retained refined depth. -/
theorem withDepthFloor_depth_of_le (budget : Budget cell clearance degree) (floor : Nat)
    (order : budget.depth ≤ floor) : (budget.withDepthFloor floor).depth = floor := by
  apply Nat.le_antisymm
  · rewrite [budget.withDepthFloor_depth, Nat.Order.max_eq_natMax]
    exact Nat.Order.max_le order (Nat.le_refl _)
  · exact budget.floor_le_withDepthFloor floor

/-- The actual polynomial variation on a dyadic leaf is bounded by its retained quartered movement ceiling.

Both points belong to the same original leaf. Its exact quartered diagonal
and the cached original-cell slope pay the movement between their actual
polynomial values, including every interior affine sample.
-/
theorem leaf_movement_le (budget : Budget cell clearance degree) {leaf : Box}
    (member : leaf ∈ PreparedBoxPartitions.cells budget.depth cell.box)
    {left right : Gaussian.Basic.Canonical} (leftInside : leaf.Contains left) (rightInside : leaf.Contains right) :
    Gaussian.Norm.Basic.normSq (polynomial.eval left - polynomial.eval right) ≤
      quarterRadius budget.movement budget.depth := by
  have refines := PreparedBoxPartitions.cells_refine budget.depth cell.box member
  have variation := Bounds.Box.normSq_eval_sub_eval_le_denseLipschitzBound polynomial
    (refines.contains leftInside) (refines.contains rightInside)
  have slope : 0 ≤ budget.baseLipschitz := by
    rewrite [budget.baseLipschitz_eq]
    exact (Bounds.Box.denseLipschitzBound_pos _ _).le
  rewrite [← budget.baseLipschitz_eq] at variation
  have bounded := Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
    (leaf.normSq_sub_le_diagonalSq leftInside rightInside) slope
  have geometric : budget.baseLipschitz * leaf.diagonalSq =
      quarterRadius budget.movement budget.depth := by
    rewrite [PreparedBoxPartitions.cells_diagonalSq budget.depth cell.box member,
      quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]
    change _ = (budget.baseLipschitz * cell.box.diagonalSq) * _
    exact (Fraction.Field.mul_assoc _ _ _).symm
  exact variation.trans (bounded.trans_eq geometric)

/-- Every pair of points in an actual leaf pays the same original root-transport margin. -/
theorem leaf_movement_small (budget : Budget cell clearance degree) {leaf : Box}
    (member : leaf ∈ PreparedBoxPartitions.cells budget.depth cell.box)
    {left right : Gaussian.Basic.Canonical} (leftInside : leaf.Contains left) (rightInside : leaf.Contains right) :
    Gaussian.Norm.Basic.normSq (polynomial.eval left - polynomial.eval right) < budget.data.bound :=
  (budget.leaf_movement_le member leftInside rightInside).trans_lt budget.depth_small

/-- The polynomial variation throughout a retained leaf fits every original prepared inverse-target square. -/
theorem leaf_coordinate_movement_small (budget : Budget cell clearance degree) {leaf : Box}
    (member : leaf ∈ PreparedBoxPartitions.cells budget.depth cell.box)
    {left right : Gaussian.Basic.Canonical} (leftInside : leaf.Contains left) (rightInside : leaf.Contains right) :
    Gaussian.Norm.Basic.normSq (polynomial.eval left - polynomial.eval right) < budget.data.coordinateRadius ^ 2 :=
  (budget.leaf_movement_le member leftInside rightInside).trans_lt budget.coordinate_depth_small

/-- Every actual retained leaf point pair preserves the same positive target slack. -/
theorem leaf_coordinate_slack_le (budget : Budget cell clearance degree) {leaf : Box}
    (member : leaf ∈ PreparedBoxPartitions.cells budget.depth cell.box)
    {left right : Gaussian.Basic.Canonical} (leftInside : leaf.Contains left) (rightInside : leaf.Contains right) :
    budget.data.coordinateRadius ^ 2 -
        quarterRadius budget.movement budget.depth ≤
      budget.data.coordinateRadius ^ 2 -
        Gaussian.Norm.Basic.normSq (polynomial.eval left - polynomial.eval right) :=
  Order.Arithmetic.sub_le_sub_left_direct
    (budget.leaf_movement_le member leftInside rightInside) _

/-- Displace the actual polynomial input stream from a retained original cell point. -/
@[expose] def displacement (_budget : Budget cell clearance degree) (origin : Gaussian.Basic.Canonical)
    (input : GeometricApproximation) : GeometricApproximation :=
  (Evaluation.Geometric.polynomialEval polynomial input).sub
    (GeometricApproximation.exact (polynomial.eval origin))

/-- Each displaced sample is its actual original polynomial value minus the original point's value. -/
theorem displacement_sample (budget : Budget cell clearance degree) (origin : Gaussian.Basic.Canonical)
    (input : GeometricApproximation) (stage : Nat) :
    (budget.displacement origin input).sample stage = polynomial.eval (input.sample stage) - polynomial.eval origin :=
  (GeometricApproximation.sub_sample _ _ _).trans (by
    rewrite [Evaluation.Geometric.polynomialEval_sample]
    rfl)

/-- Every input sample in the same original leaf pays the retained inverse bank's common target allowance. -/
theorem leaf_displacement_paid (budget : Budget cell clearance degree) {leaf : Box}
    (member : leaf ∈ PreparedBoxPartitions.cells budget.depth cell.box)
    {origin : Gaussian.Basic.Canonical} (originInside : leaf.Contains origin) {originCell : cell.box.Contains origin}
    {source : Fibre budget origin originCell}
    (coordinates : ScalarBudget.FibreAt.Coordinates (budget := budget.data) source)
    (input : GeometricApproximation)
    (inside : ∀ stage, leaf.Contains (input.sample stage)) (stage : Nat) :
    Gaussian.Norm.Basic.normSq ((budget.displacement origin input).sample stage) ≤ coordinates.radius ^ 2 := by
  rewrite [budget.displacement_sample origin input stage, coordinates.radius_eq]
  exact (budget.leaf_coordinate_movement_small member (inside stage) originInside).le

/-- The original prepared inverse samples on a geometric input contained in one retained dyadic leaf.

The original point fibre and its actual inverse-coordinate bank remain
parameters. The target stream is the original polynomial displacement;
the computed mesh depth supplies its containment without a caller's
inverse-target certificate.
-/
abbrev LeafSamples (budget : Budget cell clearance degree) {leaf : Box}
    (member : leaf ∈ PreparedBoxPartitions.cells budget.depth cell.box)
    {origin : Gaussian.Basic.Canonical} (originInside : leaf.Contains origin) {originCell : cell.box.Contains origin}
    (source : Fibre budget origin originCell)
    (coordinates : ScalarBudget.FibreAt.Coordinates (budget := budget.data) source) (sheet : Fin degree.value)
    (input : GeometricApproximation) (inside : ∀ stage, leaf.Contains (input.sample stage)) : Type 1 :=
  Track.Inverse.Neighborhood.CoordinateSamples (coordinates.inverse sheet) (budget.displacement origin input)
    (fun stage => coordinates.target_contains sheet
      (budget.leaf_displacement_paid member originInside coordinates input inside stage))

/-- Construct the actual original-root sample family over the whole supplied leaf input.

The same stored inverse neighborhood consumes the actual polynomial
displacement stream. Both its original sheet and source winding state
are retained; only the finite-request inverse sample caches are produced.
-/
@[expose] def leafSamples (budget : Budget cell clearance degree) {leaf : Box}
    (member : leaf ∈ PreparedBoxPartitions.cells budget.depth cell.box)
    {origin : Gaussian.Basic.Canonical} (originInside : leaf.Contains origin) {originCell : cell.box.Contains origin}
    (source : Fibre budget origin originCell)
    (coordinates : ScalarBudget.FibreAt.Coordinates (budget := budget.data) source) (sheet : Fin degree.value)
    (input : GeometricApproximation) (inside : ∀ stage, leaf.Contains (input.sample stage)) :
    LeafSamples budget member originInside source coordinates sheet input inside :=
  coordinates.samples sheet (budget.displacement origin input)
    (budget.leaf_displacement_paid member originInside coordinates input inside)

/-- The same retained leaf samples satisfy the actual curve's power equation with their paid geometric residual. -/
theorem leafSamples_power_residual {budget : Budget cell clearance degree} {leaf : Box}
    {member : leaf ∈ PreparedBoxPartitions.cells budget.depth cell.box}
    {origin : Gaussian.Basic.Canonical} {originInside : leaf.Contains origin} {originCell : cell.box.Contains origin}
    {source : Fibre budget origin originCell}
    {coordinates : ScalarBudget.FibreAt.Coordinates (budget := budget.data) source} {sheet : Fin degree.value}
    {input : GeometricApproximation} {inside : ∀ stage, leaf.Contains (input.sample stage)}
    (samples : LeafSamples budget member originInside source coordinates sheet input inside) (stage : Nat) :
    Gaussian.Norm.Basic.normSq (samples.geometric.sample stage ^ degree.value - polynomial.eval (input.sample stage)) ≤
      quarterRadius 1 stage := by
  have residual := (samples stage).reading_residual
  rewrite [Polynomial.Power.Gaussian.rootPolynomial_eval] at residual
  change Gaussian.Norm.Basic.normSq (samples.geometric.sample stage ^ degree.value - polynomial.eval origin -
    (budget.displacement origin input).sample stage) ≤ _ at residual
  rewrite [budget.displacement_sample origin input stage] at residual
  have scalar : samples.geometric.sample stage ^ degree.value - polynomial.eval origin -
      (polynomial.eval (input.sample stage) - polynomial.eval origin) =
        samples.geometric.sample stage ^ degree.value - polynomial.eval (input.sample stage) := by ring1
  rewrite [scalar] at residual
  exact residual

end Budget

end Purelib.RootIsolation.Power.Frame.Preparation.Region
