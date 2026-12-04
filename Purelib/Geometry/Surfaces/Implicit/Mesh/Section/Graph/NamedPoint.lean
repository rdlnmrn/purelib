module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Graph.Location
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.NamedPoint
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Graph.Approximation
public import Purelib.Approximation.Gaussian.Geometric.Cartesian
public import Purelib.Geometry.Space.Box.Clearance
public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Neighborhood.Buffer
import Purelib.Data.Gaussian.RationalEmbedding
import Purelib.Data.Nat.Order
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Whole productive tails in an original checked graph neighborhood -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared

open Purelib.Approximation.Gaussian.Equivalence (Equivalent)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Data.Gaussian.RationalEmbedding (realPoint realPoint_re)
open Purelib.Data.Rat
open Bounds.Abs (abs_add_le_direct abs_sub_comm_direct)
open Fraction (Rational)
open Fraction renaming abs → ratAbs
open Fraction.Order
open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Surface.Triangulation.Incidence (ComponentPartition)
open Graph.Patch (NeighborhoodScale)
open Graph.Patch.NeighborhoodScale (CellChart NeedsChart PartitionBuffer PartitionCover)

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {proposal : MeshProposal prepared.flat.source}
  {mesh : SectionMesh proposal} {components : ComponentPartition mesh.manifold.incidence}
  {point : PointApproximation box equation} {request : NeighborhoodScale equation box}

set_option genInjectivity false in
/-- One actual graph from the retained partition covers an entire productive tail.

The selected finite observation uses the original mesh locator and
remains in its stable component. All later original samples use
the same checked graph, even when they enter other tetrahedra.
-/
public structure GraphTail (covered : PartitionCover request prepared.sections)
    (original : PointLocation mesh components point) where
  /-- The selected stage in the original productive name. -/
  stage : Nat
  /-- The selected stage is in the original mesh component tail. -/
  after : original.depth ≤ stage
  /-- The actual original location used to select this graph. -/
  location : LocatedFace prepared (point.sample stage)
  /-- The retained graph of this exact original tetrahedron. -/
  chart : CellChart request (input.partition.leaves.get location.original.leaf) location.original.tetrahedron.index
  /-- The chart belongs to the supplied original covering bank. -/
  chart_eq : chart = location.chart covered
  /-- All later spatial samples lie in that same original graph box. -/
  contains : ∀ depth, stage ≤ depth → chart.val.box.Contains (point.sample depth)

namespace GraphTail

variable {covered : PartitionCover request prepared.sections} {original : PointLocation mesh components point}

/-- Use one positive uniform buffer around the original located mesh observations. -/
private def prepareWithBuffer (covered : PartitionCover request prepared.sections)
    (original : PointLocation mesh components point) {gap : Rational} (positive : 0 < gap)
    (buffered : ∀ {sample other : Fin 3 → Rational} (found : LocatedFace prepared sample),
      (∀ axis, ratAbs (other axis - sample axis) ≤ gap) → (found.chart covered).val.box.Contains other) :
    GraphTail covered original := by
  let stage := max original.depth (point.displacementDepth gap)
  have anchor := Purelib.Data.Nat.Order.le_max_left original.depth (point.displacementDepth gap)
  let paid := Purelib.Data.Nat.Order.le_max_right original.depth (point.displacementDepth gap)
  let found := prepared.locateNearFace (point.sample stage) (point.inside stage)
    (point.residual_eq stage ▸ original.residual_lt stage anchor)
  exact ⟨stage, anchor, found, found.chart covered, rfl, fun depth later =>
    buffered found (fun axis => (point.displacement_lt positive paid later axis).le)⟩

/-- Select one graph for the whole original name using a uniform positive spatial buffer.

Only the active original cells need the displayed width payment.
One original stage pays both the stable mesh location and the
productive displacement bound.
-/
public def prepare (covered : PartitionCover request prepared.sections)
    (original : PointLocation mesh components point) {gap : Rational} (positive : 0 < gap)
    (widths : ∀ leaf index, NeedsChart ((prepared.sections.get leaf).get index) →
      ∀ axis, ((input.partition.leaves.get leaf).axis axis).width + gap + gap ≤ request.radius) :
    GraphTail covered original := by
  apply prepareWithBuffer covered original positive
  intro sample other found close
  have needed : NeedsChart ((prepared.sections.get found.original.leaf).get found.original.tetrahedron.index) := by
    rw [found.original.crossing.original]
    exact True.intro
  exact (found.chart covered).val.covers_near positive.le
    (widths found.original.leaf found.original.tetrahedron.index needed) found.inside_leaf close

/-- Select a fixed graph for every productive point of a bank with checked positive endpoint clearance.

The measured minimum uses the retained chart walls. One original depth
selection suffices regardless of the nominal sufficient radius or widths
of the original cells. This is the same original mesh observation selector
as the radius-based construction.
-/
public def prepareBuffered (buffer : PartitionBuffer covered)
    (original : PointLocation mesh components point) : GraphTail covered original := by
  apply prepareWithBuffer covered original buffer.positive
  intro sample other found close
  let leaf := found.original.leaf
  let index := found.original.tetrahedron.index
  let entry := (covered.get leaf).get index
  have measured : entry.refinementClearance =
      (input.partition.leaves.get leaf).refinementClearance (found.chart covered).val.box := by
    rw [found.chart_eq_lookup covered]
    exact entry.refinementClearance_chartOfCrossing found.original.crossing
  have paid := (buffer.paid leaf index).trans_eq measured
  exact Box.contains_of_coordinate_gap
    (Box.le_refinementClearance_iff.mp paid sample found.inside_leaf) close

/-- The computed half-radius width bound pays a uniform quarter-radius buffer. -/
public def prepareWithinHalfRadius (covered : PartitionCover request prepared.sections)
    (original : PointLocation mesh components point)
    (widths : ∀ leaf index, NeedsChart ((prepared.sections.get leaf).get index) →
      ∀ axis, ((input.partition.leaves.get leaf).axis axis).width ≤ request.radius / 2) :
    GraphTail covered original := by
  let gap := request.radius / 4
  have gapPositive : 0 < gap := Field.div_pos_direct request.radius_pos (by decide +kernel)
  apply prepare covered original gapPositive
  intro leaf index active axis
  have bound := Arithmetic.add_le_add_direct
    (Arithmetic.add_le_add_direct (widths leaf index active axis) (Basic.le_refl gap)) (Basic.le_refl gap)
  refine bound.trans_eq ?_
  have balance : gap + gap = request.radius / 2 := quarter_add_quarter_eq_half request.radius
  calc
    _ = request.radius / 2 + (gap + gap) := add_assoc _ _ _
    _ = _ := (congrArg (fun value => request.radius / 2 + value) balance).trans
      (Fraction.half_add_half request.radius)

set_option genInjectivity false in
/-- Outcome of checking the actual chart selected by one original finite observation. -/
public inductive ClearanceStatus (covered : PartitionCover request prepared.sections)
    (original : PointLocation mesh components point) (stage : Nat)
    (location : LocatedFace prepared (point.sample stage)) (clearance : Rational) where
  /-- The original located observation and its entire later tail stay in the selected chart. -/
  | ready (tail : GraphTail covered original) (atStage : tail.stage = stage)
      (origin : atStage ▸ tail.location = location)
  /-- The measured observation has no positive common clearance in the selected chart. -/
  | noRoom (nonpositive : clearance ≤ 0)
  /-- The same original point needs a later stage for this measured clearance. -/
  | needsDepth (positive : 0 < clearance) (pending : stage < point.displacementDepth clearance)

set_option genInjectivity false in
/-- The exact original mesh observation, chart and clearance used in one bounded tail check. -/
public structure Inspection (covered : PartitionCover request prepared.sections)
    (original : PointLocation mesh components point) (depth : Nat) where
  /-- The original location at the requested stage or the mesh location floor, whichever is later. -/
  location : LocatedFace prepared (point.sample (max original.depth depth))
  /-- The graph belonging to that exact original tetrahedron. -/
  chart : CellChart request (input.partition.leaves.get location.original.leaf) location.original.tetrahedron.index
  /-- The chart comes from the original covering bank. -/
  chart_eq : chart = location.chart covered
  /-- The common measured coordinate distance to the actual chart walls. -/
  clearance : Rational
  /-- The retained clearance measures the original observation and chosen chart. -/
  clearance_eq : clearance = chart.val.box.clearance (point.sample (max original.depth depth))
  /-- The bounded result for that same observation and clearance. -/
  status : ClearanceStatus covered original (max original.depth depth) location clearance

/-- Check productive-tail coverage from one actual original observation and its measured chart room.

The caller supplies a finite observation depth. A successful check uses the
same chart for all later original samples. If no positive room is measured,
or the productive displacement cutoff exceeds this stage, the check keeps
that exact attempted observation, chart, clearance and unmet condition.
-/
public def inspect (covered : PartitionCover request prepared.sections)
    (original : PointLocation mesh components point) (depth : Nat) : Inspection covered original depth := by
  let stage := max original.depth depth
  have after : original.depth ≤ stage := Purelib.Data.Nat.Order.le_max_left original.depth depth
  let found := prepared.locateNearFace (point.sample stage) (point.inside stage)
    (point.residual_eq stage ▸ original.residual_lt stage after)
  let chart := found.chart covered
  let gap := chart.val.box.clearance (point.sample stage)
  refine ⟨found, chart, rfl, gap, rfl, ?_⟩
  if positive : 0 < gap then
    if capacity : point.displacementDepth gap ≤ stage then
      let tail : GraphTail covered original := ⟨stage, after, found, chart, rfl, fun last later =>
        Box.contains_of_coordinate_gap (show gap ≤ chart.val.box.clearance (point.sample stage) from le_rfl)
          (fun axis => (point.displacement_lt positive capacity later axis).le)⟩
      exact .ready tail rfl rfl
    else exact .needsDepth positive (Nat.lt_of_not_ge capacity)
  else exact .noRoom (Arithmetic.le_of_not_gt_direct positive)

/-- The selected original graph anchor retains the given productive name's mesh component. -/
public theorem root_eq (tail : GraphTail covered original) :
    components.root original.location.index = components.root tail.location.index :=
  original.component_eq tail.stage tail.after tail.location

/-- Sample the same chosen graph at a later exact input observation. -/
public def read (tail : GraphTail covered original) (stage : Nat) (later : tail.stage ≤ stage) (depth : Nat) :
    Fin 3 → Rational :=
  tail.chart.val.patch.pointRead point stage (tail.contains stage later) depth

/-- The selected graph readback pays the true source residual and its own normal bracket width. -/
public theorem read_gap_le (tail : GraphTail covered original) (stage : Nat) (later : tail.stage ≤ stage)
    (depth : Nat) (axis : Fin 3) :
    ratAbs (tail.read stage later depth axis - point.sample stage axis) ≤
      tail.chart.val.patch.liftAtAllowance (ratAbs (point.residual stage)) depth axis :=
  tail.chart.val.patch.pointRead_gap_le point stage (tail.contains stage later) depth axis

set_option genInjectivity false in
/-- Two finite depth floors pay every later graph reading of the same original tail. -/
public structure Resolution (tail : GraphTail covered original) (tolerance : Rational) where
  /-- The productive input stage that pays the residual allowance. -/
  stage : Nat
  /-- The graph depth that pays the original normal bracket width. -/
  depth : Nat
  /-- The requested stages belong to the same retained tail. -/
  after : tail.stage ≤ stage
  /-- Any independently later input and graph depths meet the stated coordinate tolerance. -/
  gap : ∀ last refinement, (paid : stage ≤ last) → depth ≤ refinement → ∀ axis,
    ratAbs (tail.read last (after.trans paid) refinement axis - point.sample last axis) < tolerance

/-- Choose finite source and graph depth floors from a positive coordinate tolerance. -/
public def resolve (tail : GraphTail covered original) (tolerance : Rational) (positive : 0 < tolerance) :
    tail.Resolution tolerance :=
  let reading := tail.chart.val.patch.resolvePoint point tail.stage tail.contains tolerance positive
  ⟨reading.stage, reading.depth, reading.after, reading.gap⟩

variable {otherPoint : PointApproximation box equation} {otherRequest : NeighborhoodScale equation box}
  {otherCovered : PartitionCover otherRequest prepared.sections}
  {otherOriginal : PointLocation mesh components otherPoint}

set_option genInjectivity false in
/-- Two actual retained chart tails represent the same productive point at the requested tolerance.

The stage floors name the unchanged original Cartesian streams. Each
chart's finite readings can use arbitrarily later independent depths.
-/
public structure Agreement (first : GraphTail covered original) (last : GraphTail otherCovered otherOriginal)
    (tolerance : Rational) where
  /-- Starting stage in the first original Cartesian name. -/
  firstStage : Nat
  /-- Starting stage in the second original Cartesian name. -/
  lastStage : Nat
  /-- Starting refinement of the first retained graph. -/
  firstDepth : Nat
  /-- Starting refinement of the second retained graph. -/
  lastDepth : Nat
  /-- The first original stage belongs to its retained chart. -/
  firstAfter : first.stage ≤ firstStage
  /-- The last original stage belongs to its retained chart. -/
  lastAfter : last.stage ≤ lastStage
  /-- All later readings from either chart pay the same original-coordinate tolerance. -/
  close : ∀ s t a b, (left : firstStage ≤ s) → (right : lastStage ≤ t) → firstDepth ≤ a → lastDepth ≤ b →
    ∀ axis,
      ratAbs (first.read s (firstAfter.trans left) a axis - last.read t (lastAfter.trans right) b axis) < tolerance

/-- Equivalent original points give coherent graph readings across independently selected chart owners. -/
public def compare (first : GraphTail covered original) (last : GraphTail otherCovered otherOriginal)
    (same : ∀ axis, Equivalent (point.realCoordinate axis).toApproximation
      (otherPoint.realCoordinate axis).toApproximation) (tolerance : Rational) (positive : 0 < tolerance) :
    first.Agreement last tolerance := by
  let part := tolerance / 4
  have partPositive := Field.div_pos_direct positive (by decide +kernel : (0 : Rational) < 4)
  let left := first.resolve part partPositive
  let right := last.resolve part partPositive
  let chosen := GeometricApproximation.compareCartesianTails point.realCoordinate otherPoint.realCoordinate
    same part partPositive left.stage right.stage
  let leftStart := left.after.trans chosen.property.1
  let rightStart := right.after.trans chosen.property.2.1
  refine ⟨chosen.val.1, chosen.val.2, left.depth, right.depth, leftStart, rightStart, ?_⟩
  intro s t a b sPaid tPaid aPaid bPaid axis
  let u := point.sample s axis
  let v := otherPoint.sample t axis
  let x := first.read s (leftStart.trans sPaid) a axis
  let y := last.read t (rightStart.trans tPaid) b axis
  have aligned := chosen.property.2.2 sPaid tPaid axis
  change ratAbs ((realPoint v).re - (realPoint u).re) < part at aligned
  rw [realPoint_re, realPoint_re] at aligned
  have mid := (abs_sub_comm_direct u v).trans_lt aligned
  have nearFirst : ratAbs (x - u) < part := left.gap s a (chosen.property.1.trans sPaid) aPaid axis
  have nearLast : ratAbs (v - y) < part :=
    (abs_sub_comm_direct v y).trans_lt (right.gap t b (chosen.property.2.1.trans tPaid) bPaid axis)
  have enough : (part + part) + part ≤ tolerance := by
    have lastLe : part ≤ part + part :=
      (add_zero part).symm.trans_le (Arithmetic.add_le_add_direct (Basic.le_refl part) partPositive.le)
    refine (Arithmetic.add_le_add_direct (Basic.le_refl _) lastLe).trans_eq ?_
    dsimp only [part]
    rw [quarter_add_quarter_eq_half, Fraction.half_add_half]
  change ratAbs (x - y) < tolerance
  calc
    _ = ratAbs (((x - u) + (u - v)) + (v - y)) := congrArg ratAbs (by ring1)
    _ ≤ ratAbs (x - u) + ratAbs (u - v) + ratAbs (v - y) :=
      (abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct (abs_add_le_direct _ _) (Basic.le_refl _))
    _ < _ := (Arithmetic.add_lt_add_direct (Arithmetic.add_lt_add_direct nearFirst mid) nearLast).trans_le enough

/-- Retained graph tails of two original face presentations of one mesh point have coherent readings.

The same theorem applies to the two directed presentations of a shared
mesh edge and to all faces incident to one original vertex.
-/
public def compareFaceLifts
    {firstFace lastFace : Fin prepared.flat.faceCount} {firstWeights lastWeights : Fin 3 → Rational}
    (left : FaceLift prepared firstFace firstWeights) (right : FaceLift prepared lastFace lastWeights)
    {leftLocation : PointLocation mesh components (.ofFaceLift left)}
    {rightLocation : PointLocation mesh components (.ofFaceLift right)}
    (first : GraphTail covered leftLocation) (last : GraphTail otherCovered rightLocation)
    (same : prepared.linearPosition firstFace firstWeights = prepared.linearPosition lastFace lastWeights)
    (tolerance : Rational) (positive : 0 < tolerance) :
    first.Agreement last tolerance := by
  apply compare first last _ tolerance positive
  intro axis
  have read {face : Fin prepared.flat.faceCount} {weights : Fin 3 → Rational}
      (lifted : FaceLift prepared face weights) (stage : Nat) :
      ((PointApproximation.ofFaceLift lifted).realCoordinate axis).toApproximation.sample stage =
        (lifted.coordinateApproximation axis).toApproximation.sample stage := by
    rw [GeometricApproximation.toApproximation_sample, GeometricApproximation.toApproximation_sample]
    change realPoint ((PointApproximation.ofFaceLift lifted).sample stage axis) = _
    rw [PointApproximation.ofFaceLift_sample, lifted.coordinateApproximation_sample]
  exact (left.coordinateEquivalence right same axis).withSamples _ _
    (read left) (read right)

end GraphTail

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared
