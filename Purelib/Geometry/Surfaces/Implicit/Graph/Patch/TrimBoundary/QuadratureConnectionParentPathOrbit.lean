module

public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.TrimBoundary.QuadratureConnectionParentPath
public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.TrimBoundary.QuadratureCycleAngular
public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Boundary.AreaCover
public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Endpoint.Polygon
import Purelib.Algebra.FiniteSum.Bijection
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Rat.Linear
import Purelib.Geometry.Space.Tetrahedron.Fiber.Stability
import Purelib.Topology.Chain.PathBoundary.Cycle

/-! # The attached common-chart connection word of an original closed trim orbit -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.ChartArc.ClosedBank

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_bijection sumFin_congr sumFin_sub sumFin_succ)
open Purelib.Algebra.FiniteSum.Rational.Order.IndexedBudget (sumFin_le)
open Purelib.Data.Fin (Bijection)
open Purelib.Data.Fin.Bijection (Orbit)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List
open Purelib.Data.List.Rat.Linear (flatMap_sum sum_congr)
open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Tetrahedron (abs_sumFin_le)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)
open Purelib.Topology.Chain.PathBoundary (PathEndpoints pathEndpoints_ofFn)
open Boundary (ChartWithin)

variable {equation trim : Sparse Rational 3} {count : Nat} {bank : Fin count → ChartArc equation trim}
variable {attempts : FaceAttempts bank} (closed : ClosedBank attempts) {start : Fin count}
variable (orbit : Orbit closed.permutation start)

/-- Use the exact two cyclic planar coordinates of an original graph point. -/
private def tag (point : Point Rational) : Canonical := ⟨point.x, point.y⟩

/-- The rational tag of the actual retained outgoing shared wall. -/
public def connectionWallTag (position : Fin orbit.length) : Canonical :=
  tag (closed.exitVertex orbit position)

/-- Choose the two original wall occurrences in positive graph chart order. -/
private def connectionWallPositions (position : Fin orbit.length) : Fin orbit.length × Fin orbit.length :=
  if (bank start).projectionFrame.2 then (orbit.previousIndex position, position)
  else (position, orbit.previousIndex position)

/-- The two physical shared wall tags bounding an arc in positive chart order. -/
public def connectionWallTags (position : Fin orbit.length) : Canonical × Canonical :=
  let ends := closed.connectionWallPositions orbit position
  (closed.connectionWallTag orbit ends.1, closed.connectionWallTag orbit ends.2)

/-- The exact original arc at a position of the kept, positively directed contour. -/
private def connectionOrder (position : Fin orbit.length) : Fin orbit.length :=
  if (bank start).projectionFrame.2 then position else closed.reversePosition orbit position

/-- The two attached shared wall tags are exactly the two original kept polygon endpoints. -/
private theorem connectionWallTags_kept (position : Fin orbit.length) :
    closed.connectionWallTags orbit (closed.connectionOrder orbit position) =
      (tag (closed.keptVertex orbit position), tag (closed.keptVertex orbit (orbit.nextIndex position))) := by
  have incoming (p : Fin orbit.length) :
      closed.exitVertex orbit (orbit.previousIndex p) = closed.entryVertex orbit p := by
    have seam := closed.exit_eq_next_entry orbit (orbit.previousIndex p)
    rw [orbit.next_previousIndex p] at seam
    exact seam
  unfold connectionWallTags connectionWallPositions connectionOrder connectionWallTag
  by_cases positive : (bank start).projectionFrame.2 = true
  · simp only [ite_eq_left positive]
    have kept := closed.keptVertex_forward orbit position positive
    change (tag (closed.exitVertex orbit (orbit.previousIndex position)), tag (closed.exitVertex orbit position)) = _
    rw [incoming, kept.1, kept.2]
  · have negative : (bank start).projectionFrame.2 = false := by
      cases same : (bank start).projectionFrame.2
      · rfl
      · exact (positive same).elim
    simp only [ite_eq_right positive]
    have kept := closed.keptVertex_reverse orbit position negative
    dsimp only at kept
    change (tag (closed.exitVertex orbit (closed.reversePosition orbit position)),
      tag (closed.exitVertex orbit (orbit.previousIndex (closed.reversePosition orbit position)))) = _
    rw [incoming, kept.1, kept.2]

variable {requests : ∀ position : Fin orbit.length, Boundary.ReadingRequest (bank (orbit.node position)).patch trim}
variable {observed : BoundaryObservation orbit requests} {chordGrid : Quadrature}
variable (paths : ∀ position, Observation.AngularObservation (observed.get position) chordGrid)

/-- The actual attached sample edges of this original arc, in positive chart orientation. -/
public def connectionContourRow (position : Fin orbit.length) : List (Canonical × Canonical) :=
  let wall := closed.connectionWallTags orbit position
  (paths position).path.attachedProjectedEdges wall.1 wall.2

/-- The exact closed contour visits all kept arcs and actual sample edges in signed cyclic order. -/
public def connectionContourEdges : List (Canonical × Canonical) :=
  (List.ofFn (id : Fin orbit.length → Fin orbit.length)).flatMap
    (fun position => closed.connectionContourRow orbit paths (closed.connectionOrder orbit position))

/-- The closed contour lists its original shared and sample points without appending the closing vertex. -/
public def connectionContourPoints : List (Point Rational) :=
  (closed.connectionContourEdges orbit paths).map
    (fun edge => (⟨edge.1.re, edge.1.im⟩ : Point Rational))

/-- The contour point word reads one point for each exact directed original edge occurrence. -/
public theorem connectionContourPoints_eq :
    closed.connectionContourPoints orbit paths =
      (closed.connectionContourEdges orbit paths).map (fun edge => (⟨edge.1.re, edge.1.im⟩ : Point Rational)) := (rfl)

/-- The retained orbit positions in their forward list form a closed exact cyclic path. -/
private theorem positions_path :
    let anchor : Fin orbit.length := ⟨0, orbit.positive⟩
    PathEndpoints id orbit.nextIndex (List.ofFn id) anchor anchor := by
  dsimp only
  let steps := orbit.length - 1
  have length : steps + 1 = orbit.length := Nat.sub_add_cancel orbit.positive
  let row (index : Fin (steps + 1)) : Fin orbit.length := Fin.cast length index
  have rows : List.ofFn row = (List.ofFn id : List (Fin orbit.length)) :=
    OfFn.Basic.ofFn_congr_size length row id (fun _ _ equal => Fin.ext equal)
  have adjacent (index : Fin steps) : orbit.nextIndex (row index.castSucc) = row index.succ := by
    have following : (row index.castSucc).val + 1 < orbit.length := (row index.succ).isLt
    unfold Orbit.nextIndex
    rw [dite_eq_left following]
    exact Fin.ext rfl
  have firstRead : row 0 = ⟨0, orbit.positive⟩ := Fin.ext rfl
  have finish : orbit.nextIndex (row (Fin.last steps)) = ⟨0, orbit.positive⟩ := by
    unfold Orbit.nextIndex
    have final : ¬ (row (Fin.last steps)).val + 1 < orbit.length := fun before =>
      Nat.lt_irrefl _ (length ▸ before)
    exact dite_eq_right final
  have chain := pathEndpoints_ofFn id orbit.nextIndex row adjacent
  rw [rows] at chain
  exact (chain.castStart firstRead).castFinish finish

/-- The actual attached projected contour is closed at the exact first original kept wall. -/
public theorem connectionContourEdges_path :
    let first := closed.keptVertex orbit ⟨0, orbit.positive⟩
    let anchor : Canonical := ⟨first.x, first.y⟩
    PathEndpoints Prod.fst Prod.snd (closed.connectionContourEdges orbit paths) anchor anchor := by
  let atWall := fun position => tag (closed.keptVertex orbit position)
  let expand := fun position => closed.connectionContourRow orbit paths (closed.connectionOrder orbit position)
  apply (positions_path (closed := closed) orbit).flatMap atWall expand
  intro position
  let index := closed.connectionOrder orbit position
  let wall := closed.connectionWallTags orbit index
  change PathEndpoints Prod.fst Prod.snd ((paths index).path.attachedProjectedEdges wall.1 wall.2)
    (atWall position) (atWall (orbit.nextIndex position))
  have exactWall := closed.connectionWallTags_kept orbit position
  exact (((paths index).path.attachedProjectedEdges_path wall.1 wall.2).castStart
    (congrArg Prod.fst exactWall)).castFinish (congrArg Prod.snd exactWall)

variable {ambient : Box} {normal : Fin 3} (parent : Patch equation ambient normal)
variable (derivatives : DerivativeRanges equation ambient) (depth : Nat)

/-- One exact common parent slope lift per original outgoing wall occurrence. -/
public abbrev ConnectionWallSlopes :=
  DependentVector fun position : Fin orbit.length =>
    LiftedSlopeAt parent derivatives depth (closed.connectionWallTag orbit position)

/-- Prepare each original shared wall slope once for both incident arcs. -/
public def prepareConnectionWallSlopes : closed.ConnectionWallSlopes orbit parent derivatives depth :=
  DependentVector.ofFn fun position =>
    prepareLiftedSlope parent derivatives depth (closed.connectionWallTag orbit position)

/-- Transport the original retained parent slope across the checked equal normal axis. -/
private def castWallSlope {other : Fin 3} (same : normal = other) {point : Canonical}
    (saved : LiftedSlopeAt parent derivatives depth point) :
    LiftedSlopeAt (same ▸ parent) derivatives depth point := by
  cases same
  exact saved

/-- Equal normal axes preserve the original common parent chord value. -/
private theorem castWallChord {other : Fin 3} (same : normal = other)
    (period : Quadrature) (edge : Canonical × Canonical) :
    liftedChord (same ▸ parent) derivatives period depth edge =
      liftedChord parent derivatives period depth edge := by
  cases same
  rfl

variable (period : Quadrature)
variable (charts : ∀ index, ChartWithin ambient normal (bank index))
variable (period_eq : ∀ position, (requests position).period = period)
variable (boundary : BoundaryTotal observed)

/-- Read the original arc's cached common slopes and its two actual shared wall connectors. -/
private def readConnectionContourRow (walls : closed.ConnectionWallSlopes orbit parent derivatives depth)
    (position : Fin orbit.length) :
    {result : Rational × Rational //
      result.1 = ((closed.connectionContourRow orbit paths position).map
        (liftedChord parent derivatives period depth)).sum ∧
      Fraction.abs (((observed.get position).terms.get (boundary.complete position)).connection - result.1) ≤
        result.2} := by
  let original := paths position
  let admitted := charts (orbit.node position)
  let normalSame := admitted.1.symm
  let localParent : Patch equation ambient (bank (orbit.node position)).normal := normalSame ▸ parent
  let physical := original.path.readConnectionPath
  let common := physical.2.2.readParentWord localParent derivatives depth admitted.2
  let which := closed.connectionWallPositions orbit position
  let before := castWallSlope parent derivatives depth normalSame (walls.get which.1)
  let after := castWallSlope parent derivatives depth normalSame (walls.get which.2)
  let attached := common.readAttached before after
  let terms := (observed.get position).terms.get (boundary.complete position)
  have reading : (observed.get position).reading.totals = some terms :=
    (observed.get position).terms_eq.symm.trans (Option.some_get (boundary.complete position)).symm
  refine ⟨(attached.val.1, physical.2.1.2 + common.fee + attached.val.2), ?_,
    physical.2.2.weighted_attached_gap_le common reading before after⟩
  refine attached.property.1.trans (sum_congr _ _ _ fun edge _ => ?_)
  rw [period_eq position]
  exact castWallChord parent derivatives depth normalSame period edge

/-- Keeping, or reversing, the original arc positions preserves their finite rational sum. -/
private theorem sum_connectionOrder (values : Fin orbit.length → Rational) :
    sumFin (fun position => values (closed.connectionOrder orbit position)) = sumFin values := by
  unfold connectionOrder
  cases positive : (bank start).projectionFrame.2
  · let reverse : Bijection orbit.length orbit.length :=
      ⟨closed.reversePosition orbit, closed.reversePosition orbit,
        closed.reversePosition_involutive orbit, closed.reversePosition_involutive orbit⟩
    exact sumFin_bijection reverse values
  · rfl

/-- The rational contour sum follows the exact finite table order. -/
private theorem sum_ofFn_eq_sumFin {size : Nat} (values : Fin size → Rational) :
    (List.ofFn values).sum = sumFin values := by
  induction size with
  | zero => rfl
  | succ size previous =>
    rw [OfFn.Basic.ofFn_succ, sumFin_succ]
    exact congrArg (values 0 + ·) (previous (fun index => values index.succ))

/-- Read the exact attached common-parent contour and pay the original central connection reading.

The retained observed paths supply the original local samples. A single
common-period grid is shared by the area and every original arc. Each
physical wall's common parent slope is computed once, and the original
connection, retagging and concrete wall fees are added over the same arcs.
-/
public def readConnectionContour :
    {result : Rational × Rational //
      result.1 = ((closed.connectionContourEdges orbit paths).map (liftedChord parent derivatives period depth)).sum ∧
        Fraction.abs (boundary.terms.connection - result.1) ≤ result.2} := by
  let walls := closed.prepareConnectionWallSlopes orbit parent derivatives depth
  let rows := DependentVector.ofFn fun position =>
    closed.readConnectionContourRow orbit paths parent derivatives depth period charts period_eq boundary walls position
  let value := fun position => (rows.get position).val.1
  let fee := fun position => (rows.get position).val.2
  refine ⟨(sumFin value, sumFin fee), ?_, ?_⟩
  · let read := liftedChord parent derivatives period depth
    let rowEdges := closed.connectionContourRow orbit paths
    let scalar := fun position => ((rowEdges position).map read).sum
    change sumFin value = (((List.ofFn id).flatMap
      (fun position => rowEdges (closed.connectionOrder orbit position))).map read).sum
    rw [flatMap_sum, OfFn.Basic.map_ofFn, sum_ofFn_eq_sumFin]
    change sumFin value = sumFin (fun position => scalar (closed.connectionOrder orbit position))
    exact (sumFin_congr
      (fun position => (rows.get position).property.1)).trans (closed.sum_connectionOrder orbit scalar).symm
  · change Fraction.abs (boundary.terms.connection - sumFin value) ≤ sumFin fee
    rw [boundary.connection_eq, ← sumFin_sub]
    apply (abs_sumFin_le _).trans
    apply sumFin_le
    intro position
    exact (rows.get position).property.2

end Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.ChartArc.ClosedBank
