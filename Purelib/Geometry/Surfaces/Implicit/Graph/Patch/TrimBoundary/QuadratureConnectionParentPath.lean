module

public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.TrimBoundary.QuadratureConnectionPath
public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.TrimBoundary.QuadratureConnectionParent
public import Purelib.Topology.Chain.PathBoundary
import Purelib.Geometry.Surfaces.Implicit.Graph.Connection.Chord.Connector
import Purelib.Data.List.Fold
import Purelib.Data.List.Map
import Purelib.Data.List.Permutation
import Purelib.Data.List.Rat.Linear
import Purelib.Data.List.Reverse
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Tactic.Ring

/-! # Common-chart lifts on the original directed connection intervals -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Boundary.Reading.AngularPath

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List
open Purelib.Data.List.Rat.Linear (sum_permutation)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Purelib.Geometry.Space (Box)
open Purelib.Integration.Partition renaming Interval → ClockCell
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)
open FirstAxisConnection (chordPeriod chordPeriodAllowance chordPeriod_abs_le)
open Sample (ParentSlopeAt)

variable {equation trim : Sparse Rational 3} {box ambient : Box} {normal : Fin 3}
variable {patch : Patch equation box normal} {firstClock : Bool}
variable {direction : SolveDirection patch trim firstClock} {request : ReadingRequest patch trim}
variable {solve : Bounds} {finish : Rational} {last : AngularNode direction request solve finish}
variable {grid : Quadrature}

/-- The original directed planar edges in the original physical clock inventory order. -/
public def projectedEdges :
    {cells : List ClockCell} → {reading : Reading direction request solve cells} →
    {first : AngularNode direction request solve (firstClockOf finish cells)} →
    AngularPath last grid reading first → List (Canonical × Canonical)
  | _, _, _, .done => []
  | _, _, _, .next (after := after) node _ _ _ later =>
    node.sample.directedProjection after.sample :: projectedEdges later

section ProjectedPath

variable {cells : List ClockCell} {reading : Reading direction request solve cells}
variable {first : AngularNode direction request solve (firstClockOf finish cells)}

/-- The central sample endpoints in the positive graph chart orientation. -/
public def projectedEnds (_path : AngularPath last grid reading first) : Canonical × Canonical :=
  if Differential.boundaryForward firstClock direction.signed then
    (first.sample.projectedTag, last.sample.projectedTag)
  else (last.sample.projectedTag, first.sample.projectedTag)

/-- Visit the exact projected edge occurrences in positive chart order.

Each edge already has its positive-chart direction, including at a
decreasing clock. In that case the occurrence order reverses.
-/
public def chronologicalProjectedEdges (path : AngularPath last grid reading first) : List (Canonical × Canonical) :=
  if Differential.boundaryForward firstClock direction.signed then path.projectedEdges else path.projectedEdges.reverse

/-- The original directed projected edge order starts and finishes at its exact retained samples. -/
public theorem chronologicalProjectedEdges_path (path : AngularPath last grid reading first) :
    PathEndpoints Prod.fst Prod.snd path.chronologicalProjectedEdges path.projectedEnds.1 path.projectedEnds.2 := by
  induction path with
  | done =>
    unfold chronologicalProjectedEdges projectedEnds
    cases Differential.boundaryForward firstClock direction.signed
    all_goals exact .nil _
  | @next cell tail inside sample rest node same after shared comparison later ih =>
    unfold chronologicalProjectedEdges projectedEnds at ih ⊢
    change PathEndpoints Prod.fst Prod.snd
      (if Differential.boundaryForward firstClock direction.signed then
        node.sample.directedProjection after.sample :: later.projectedEdges
      else (node.sample.directedProjection after.sample :: later.projectedEdges).reverse)
      (if Differential.boundaryForward firstClock direction.signed then
        (node.sample.projectedTag, last.sample.projectedTag)
      else (last.sample.projectedTag, node.sample.projectedTag)).1
      (if Differential.boundaryForward firstClock direction.signed then
        (node.sample.projectedTag, last.sample.projectedTag)
      else (last.sample.projectedTag, node.sample.projectedTag)).2
    rw [node.sample.directedProjection_eq_clock]
    cases order : Differential.boundaryForward firstClock direction.signed
    · rw [order] at ih
      rw [Reverse.reverse_cons]
      exact ih.append (.cons (.nil _))
    · rw [order] at ih
      exact .cons ih

/-- Put the two original wall attachments around the actual directed central edge word. -/
public def attachedProjectedEdges (path : AngularPath last grid reading first) (entry exit : Canonical) :
    List (Canonical × Canonical) :=
  (entry, path.projectedEnds.1) ::
    (path.chronologicalProjectedEdges ++ [(path.projectedEnds.2, exit)])

/-- The attached word links the two actual wall tags in its positive directed order. -/
public theorem attachedProjectedEdges_path (path : AngularPath last grid reading first) (entry exit : Canonical) :
    PathEndpoints Prod.fst Prod.snd (path.attachedProjectedEdges entry exit) entry exit :=
  .cons (path.chronologicalProjectedEdges_path.append (.cons (.nil exit)))

end ProjectedPath

set_option genInjectivity false in
/-- The common area patch reads the original directed intervals at shared cached slope lifts. -/
public structure ParentWord {cells : List ClockCell} {reading : Reading direction request solve cells}
    {first : AngularNode direction request solve (firstClockOf finish cells)}
    (path : AngularPath last grid reading first) (original : Rational × Rational)
    (parent : Patch equation ambient normal) (derivatives : DerivativeRanges equation ambient) (depth : Nat) where
  /-- The same original first clock node supplies the common chart's starting slope. -/
  initialSlope : ParentSlopeAt first.sample parent derivatives depth
  /-- The same original final clock node supplies the common chart's closing slope. -/
  finalSlope : ParentSlopeAt last.sample parent derivatives depth
  /-- The value folds the exact original projected edge occurrences. -/
  value : Rational
  value_eq : value = (path.projectedEdges.map (liftedChord parent derivatives request.period depth)).sum
  /-- The actual changes in the individual chord readings bound the whole retagging. -/
  fee : Rational
  gap_le : Fraction.abs (original.1 - value) ≤ fee

namespace ParentWord

variable {cells : List ClockCell} {reading : Reading direction request solve cells}
variable {first : AngularNode direction request solve (firstClockOf finish cells)}
variable {path : AngularPath last grid reading first} {original : Rational × Rational}
variable {parent : Patch equation ambient normal} {derivatives : DerivativeRanges equation ambient} {depth : Nat}
variable (common : ParentWord path original parent derivatives depth)

/-- The same stored central value folds the projected edges in contour order. -/
public theorem value_eq_chronological :
    common.value = (path.chronologicalProjectedEdges.map
      (liftedChord parent derivatives request.period depth)).sum := by
  rw [common.value_eq, chronologicalProjectedEdges]
  cases order : Differential.boundaryForward firstClock direction.signed
  · exact sum_permutation _ (Permutation.reverse _)
  · rfl

/-- The two cached central endpoint lifts in the order of the actual directed projected path. -/
private def orderedSlopes :
    LiftedSlopeAt parent derivatives depth path.projectedEnds.1 ×
      LiftedSlopeAt parent derivatives depth path.projectedEnds.2 := by
  unfold projectedEnds
  cases Differential.boundaryForward firstClock direction.signed
  · exact ⟨common.finalSlope, common.initialSlope⟩
  · exact ⟨common.initialSlope, common.finalSlope⟩

/-- Read the attached original word and its additional wall-connector allowance.

The two parent wall samples are provided once. The central endpoint
slopes and value are read from the original cached parent word. The
output equation uses the actual directed wall and central edge list.
-/
public def readAttached {entry exit : Canonical}
    (before : LiftedSlopeAt parent derivatives depth entry)
    (after : LiftedSlopeAt parent derivatives depth exit) :
    {result : Rational × Rational //
      result.1 = ((path.attachedProjectedEdges entry exit).map
        (liftedChord parent derivatives request.period depth)).sum ∧
      Fraction.abs (common.value - result.1) ≤ result.2} := by
  let ends := common.orderedSlopes
  let enter := chordPeriod request.period before.val ends.1.val
  let leave := chordPeriod request.period ends.2.val after.val
  let firstFee := chordPeriodAllowance request.period before.val ends.1.val
  let lastFee := chordPeriodAllowance request.period ends.2.val after.val
  refine ⟨(enter + common.value + leave, firstFee + lastFee), ?_, ?_⟩
  · let read := liftedChord parent derivatives request.period depth
    have firstRead : enter = read (entry, path.projectedEnds.1) := by
      unfold enter read
      rw [liftedChord_read, before.property, ends.1.property]
    have lastRead : leave = read (path.projectedEnds.2, exit) := by
      unfold leave read
      rw [liftedChord_read, ends.2.property, after.property]
    have center := common.value_eq_chronological
    change enter + common.value + leave = read (entry, path.projectedEnds.1) +
      ((path.chronologicalProjectedEdges ++ [(path.projectedEnds.2, exit)]).map read).sum
    rw [Map.map_append, Fold.sum_append Fraction.Field.zero_add Fraction.Field.add_assoc,
      firstRead, lastRead, center]
    let middle := (path.chronologicalProjectedEdges.map read).sum
    change read (entry, path.projectedEnds.1) + middle + read (path.projectedEnds.2, exit) =
      read (entry, path.projectedEnds.1) + (middle + (read (path.projectedEnds.2, exit) + 0))
    ring1
  · change Fraction.abs (common.value - (enter + common.value + leave)) ≤ firstFee + lastFee
    rw [show common.value - (enter + common.value + leave) = -(enter + leave) by ring1, Bounds.Abs.abs_neg_direct]
    exact (Bounds.Abs.abs_add_le_direct enter leave).trans
      (Arithmetic.add_le_add_direct
        (chordPeriod_abs_le request.period before.val ends.1.val)
        (chordPeriod_abs_le request.period ends.2.val after.val))

end ParentWord

namespace ConnectionPath

/-- Move the original connection endpoints to the common chart, caching each lifted slope once. -/
public def readParentWord (parent : Patch equation ambient normal) (derivatives : DerivativeRanges equation ambient)
    (depth : Nat) (refines : box.Refines ambient)
    {cells : List ClockCell} {reading : Reading direction request solve cells}
    {first : AngularNode direction request solve (firstClockOf finish cells)}
    {path : AngularPath last grid reading first} {source : SlopeAt first} {totals : Rational × Rational}
    (saved : ConnectionPath path source totals) : ParentWord path totals parent derivatives depth :=
  match saved with
  | .done _ =>
    let slope := last.sample.prepareParentSlope parent derivatives depth
    ⟨slope, slope, 0, rfl, 0, by decide +kernel⟩
  | .next (node := node) (after := after) (later := tailPath) (tailTotals := tailTotals) step remaining =>
    let later := readParentWord parent derivatives depth refines remaining
    let startSlope := node.sample.prepareParentSlope parent derivatives depth
    let row := step.chord.readParentFrom parent derivatives depth refines startSlope later.initialSlope
    let total := row.value + later.value
    let fee := row.retagFee + later.fee
    have bound : Fraction.abs (step.chord.chord + tailTotals.1 - total) ≤ fee := by
      rw [show step.chord.chord + tailTotals.1 - total =
        (step.chord.chord - row.value) + (tailTotals.1 - later.value) by unfold total; ring1]
      exact (Bounds.Abs.abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct row.chord_gap_le later.gap_le)
    ⟨startSlope, later.finalSlope, total, by
      change row.value + later.value =
        liftedChord parent derivatives request.period depth (node.sample.directedProjection after.sample) +
          (tailPath.projectedEdges.map (liftedChord parent derivatives request.period depth)).sum
      rw [row.value_eq_edge, row.edge_read, later.value_eq], fee, bound⟩
termination_by structural saved

/-- The common chart value pays both the original connection quadrature and the actual retagging. -/
public theorem weighted_gap_le {cells : List ClockCell} {reading : Reading direction request solve cells}
    {first : AngularNode direction request solve (firstClockOf finish cells)}
    {path : AngularPath last grid reading first} {source : SlopeAt first} {totals : Rational × Rational}
    (saved : ConnectionPath path source totals)
    {parent : Patch equation ambient normal} {derivatives : DerivativeRanges equation ambient} {depth : Nat}
    (common : ParentWord path totals parent derivatives depth) {terms : TurningTerms}
    (observed : reading.totals = some terms) :
    Fraction.abs (terms.connection - common.value) ≤ totals.2 + common.fee := by
  rw [show terms.connection - common.value =
    (terms.connection - totals.1) + (totals.1 - common.value) by ring1]
  exact (Bounds.Abs.abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct (saved.gap_le observed) common.gap_le)

/-- The original central connection reading pays the exact attached word with both retained wall fees. -/
public theorem weighted_attached_gap_le {cells : List ClockCell} {reading : Reading direction request solve cells}
    {first : AngularNode direction request solve (firstClockOf finish cells)}
    {path : AngularPath last grid reading first} {source : SlopeAt first} {totals : Rational × Rational}
    (saved : ConnectionPath path source totals)
    {parent : Patch equation ambient normal} {derivatives : DerivativeRanges equation ambient} {depth : Nat}
    (common : ParentWord path totals parent derivatives depth) {terms : TurningTerms}
    (observed : reading.totals = some terms) {entry exit : Canonical}
    (before : LiftedSlopeAt parent derivatives depth entry)
    (after : LiftedSlopeAt parent derivatives depth exit) :
    let attached := common.readAttached before after
    Fraction.abs (terms.connection - attached.val.1) ≤ totals.2 + common.fee + attached.val.2 := by
  dsimp only
  let attached := common.readAttached before after
  change Fraction.abs (terms.connection - attached.val.1) ≤ _
  rw [show terms.connection - attached.val.1 =
    (terms.connection - common.value) + (common.value - attached.val.1) by ring1]
  exact (Bounds.Abs.abs_add_le_direct _ _).trans
    (Arithmetic.add_le_add_direct (saved.weighted_gap_le common observed) attached.property.2)

end ConnectionPath

end Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Boundary.Reading.AngularPath
