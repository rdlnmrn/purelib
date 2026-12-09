module

public import Purelib.Curves.Superelliptic.Branches.ParameterPath
import Purelib.Curves.Superelliptic.Branches.Holes.Lift.Vertices
import Purelib.Topology.Chain.PathBoundary.Cyclic
import Purelib.Topology.Chain.PathBoundary.Joins
import Purelib.Data.List.Zip
import Purelib.Data.List.Fold
import Purelib.Data.Int.Arithmetic
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Data.Fin.Cyclic.Predecessor
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.OfFn.Nodup
import Purelib.Data.List.Flatten
import Purelib.Data.List.Map
import Purelib.Data.List.Nodup
import Purelib.Data.Rat.List.Minimum
import Purelib.Data.Fin.Product.Code
import Purelib.Data.List.Append
import Purelib.Data.List.Membership
public import Purelib.Geometry.Rational.Affine.Segment
import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.Curves.Superelliptic.Branches.Holes.Overlap
import Purelib.Geometry.Rational.Box.Segment
import Purelib.Geometry.Rational.Box.Boundary
import Purelib.Geometry.Rational.Polygon.Chain.Edges
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Vector.Dependent
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
import Purelib.Polynomial.Winding.Polygon.Basic
import Purelib.Polynomial.Winding.Polygon.Phase
import Purelib.Polynomial.Winding.Polygon.Normalized
import Purelib.Polynomial.Winding.Polygon.Power
import Purelib.Polynomial.Winding.Polygon.Coordinate.Joins
import Purelib.Polynomial.Winding.Polygon.Stationary
import Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate
import Purelib.Polynomial.Dense.Gaussian.Power.Coordinate
import Purelib.Polynomial.Dense.Gaussian.Path.Components
import Purelib.Polynomial.Dense.Gaussian.Path.Segment

/-!
# Closed rational polygons of the original hole-packet parameter paths

Each original packet edge contributes its retained dyadic chord word and
one connector to the actual cyclic successor. The complete segment spine
keeps both original bounded indices. Parameter and affine-base edge banks
are materialized from those same occurrences and close at their original
cached starting readings.
-/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

universe u v

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate (coordinatePolynomial coordinatePolynomial_eval)
open Purelib.RootIsolation
open Purelib.Geometry.Rational
open Purelib.Geometry.Rectangle.Partition
open Purelib.Topology.Chain
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)
open Purelib.Data.Fin.Cyclic
open Purelib.Geometry
open Purelib.Polynomial.Winding.Polygon.Phase (ClosedPhaseFormula ChainPhaseFormula)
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

namespace ParameterPath

variable {cycle : lifted.Cycle base} {start : Nat} {requested : Fraction.Rational}
  {overlaps : BranchOverlaps cycle start capSquare}

/-- An original bounded packet edge and either one retained chord position or its terminal cyclic connector. -/
abbrev Segment (path : ParameterPath overlaps requested) : Type :=
  Fin cycle.edges.length × Option (Fin path.chords.length)

namespace Segment

variable {path : ParameterPath overlaps requested}

/-- Read both endpoints of the same original segment through one retained point-reading operation. -/
@[expose] def read {Reading : Type u} (segment : Segment path)
    (reading : ParameterPoint overlaps path.sampling.stage → Fin cycle.edges.length → Reading) :
    Reading × Reading :=
  match segment.2 with
  | some position =>
      let chord := path.chords[position.val]'position.isLt
      (reading chord.1 segment.1, reading chord.2 segment.1)
  | none => (reading path.last segment.1, reading path.first (overlaps.next segment.1))

/-- The actual cached parameter endpoints of an original chord or cyclic connector. -/
@[expose] def parameterEdge (segment : Segment path) : Canonical × Canonical :=
  segment.read (fun point index => point.get index)

/-- The actual cached affine-base endpoints of the same original chord or cyclic connector. -/
@[expose] def affineEdge (segment : Segment path) : Canonical × Canonical :=
  segment.read (fun point index => point.affine index)

/-- Reading two channels together pairs their same original source and target observations. -/
theorem read_pair {First : Type u} {Second : Type v} (segment : Segment path)
    (first : ParameterPoint overlaps path.sampling.stage → Fin cycle.edges.length → First)
    (second : ParameterPoint overlaps path.sampling.stage → Fin cycle.edges.length → Second) :
    segment.read (fun point index => (first point index, second point index)) =
      (((segment.read first).1, (segment.read second).1), ((segment.read first).2, (segment.read second).2)) := by
  rcases segment with ⟨index, position⟩
  cases position <;> rfl

/-- Reading both original channels together retains the same two actual cached directed edge observations. -/
theorem read_channels (segment : Segment path) :
    segment.read (fun point index => (point.affine index, point.get index)) =
      ((segment.affineEdge.1, segment.parameterEdge.1), (segment.affineEdge.2, segment.parameterEdge.2)) :=
  segment.read_pair (fun point index => point.affine index) (fun point index => point.get index)

/-- Pair the original bounded labels with both channels of their same cached endpoint observations. -/
private def pairedReadings (segments : List (Segment path))
    (readings : List ((Canonical × Canonical) × (Canonical × Canonical))) :
    List (Segment path × ((Canonical × Canonical) × (Canonical × Canonical))) :=
  List.zipWith (fun segment reading =>
    (segment, ((reading.1.1, reading.2.1), (reading.1.2, reading.2.2)))) segments readings

/-- The cached paired observations agree with the same original complete point-reading operation. -/
private theorem pairedReadings_eq (segments : List (Segment path)) :
    pairedReadings segments (segments.map fun segment => (segment.parameterEdge, segment.affineEdge)) =
      segments.map (fun segment =>
        (segment, segment.read (fun point index => (point.get index, point.affine index)))) := by
  unfold pairedReadings
  rewrite [List.Zip.zipWith_self_map]
  exact List.Map.map_congr_left (fun segment _member => congrArg (fun value => (segment, value))
    (segment.read_pair (fun point index => point.get index) (fun point index => point.affine index)).symm)

/-- Labelling the same paired readings retains the exact original bounded segment word. -/
private theorem labels_read (segments : List (Segment path)) :
    (segments.map (fun segment =>
      (segment, segment.read (fun point index => (point.get index, point.affine index))))).map Prod.fst = segments := by
  induction segments with
  | nil => rfl
  | cons first remaining previous => exact congrArg (List.cons first) previous

/-- Join every cyclic connector into its incoming chord using the actual retained endpoint readings.

The original bounded label spine and paired channel cache are value inputs.
One zip pairs them without another point lookup. A marked connector then
supplies its cached outgoing target to the preceding chord; all original
observations remain available in the input caches.
-/
def joinReadings (segments : List (Segment path))
    (readings : List ((Canonical × Canonical) × (Canonical × Canonical))) :
    List (Segment path × ((Canonical × Canonical) × (Canonical × Canonical))) :=
  PathBoundary.joinMarked (fun segment => segment.2.isNone) (pairedReadings segments readings)

/-- The actual parameter-segment point at a rational unit parameter. -/
@[expose] def point (segment : Segment path) (time : Fraction.Rational) : Canonical :=
  let edge := segment.parameterEdge
  Affine.line edge.1 (edge.2 - edge.1) time

/-- The same original segment's cached affine-base point at a rational parameter. -/
@[expose] def affinePoint (segment : Segment path) (time : Fraction.Rational) : Canonical :=
  let edge := segment.affineEdge
  Affine.line edge.1 (edge.2 - edge.1) time

/-- Read the original signed boundary parameter followed by this affine segment.

A retained chord uses its original interpolated time. A cyclic connector
is stationary at its incoming edge's unit endpoint, preserving that same
original boundary occurrence as its source.
-/
@[expose] def parameter (segment : Segment path) (time : Fraction.Rational) : Fraction.Rational :=
  match segment.2 with
  | none => 1
  | some position => (path.chords[position.val]'position.isLt).parameter time

/-- Every unit segment parameter gives a unit parameter on its same original signed boundary edge. -/
theorem parameter_inside (segment : Segment path) {time : Fraction.Rational} (unit : 0 ≤ time ∧ time ≤ 1) :
    0 ≤ segment.parameter time ∧ segment.parameter time ≤ 1 := by
  rcases segment with ⟨index, position⟩
  cases position with
  | none =>
      change (0 : Fraction.Rational) ≤ 1 ∧ (1 : Fraction.Rational) ≤ 1
      exact ⟨by decide, Fraction.Order.Basic.le_refl _⟩
  | some position => exact path.parameter_inside _ (List.getElem_mem position.isLt) unit

/-- Every affine segment point is the exact reading of its same original signed boundary occurrence. -/
theorem affine_eq (segment : Segment path) (time : Fraction.Rational) :
    segment.affinePoint time =
      (boundary.occurrence (cycle.source segment.1).position).point (segment.parameter time) := by
  rcases segment with ⟨index, position⟩
  cases position with
  | none =>
      change Affine.line (path.last.affine index)
        (path.first.affine (overlaps.next index) - path.last.affine index) time = _
      rewrite [← path.seam_base index, Affine.Segment.line_self, path.last.affine_eq, path.last_time]
      rfl
  | some position => exact ParameterChord.affine_point_eq _ index time

/-- Every affine segment point belongs to its original selected branch cell. -/
theorem affine_inside (segment : Segment path) {time : Fraction.Rational} (unit : 0 ≤ time ∧ time ≤ 1) :
    (domains.val.bank.cell (faces.holes[hole.val]'hole.isLt).index).box.Contains (segment.affinePoint time) :=
  (segment.affine_eq time).symm ▸
    boundary.point_inside (cycle.source segment.1).position (segment.parameter_inside unit)

/-- Every complete affine segment remains on the same original hole-cell perimeter.

Original chord interpolation follows its own retained signed occurrence
between the same original unit parameters. Every cyclic connector is
stationary at its actual common affine vertex.
-/
theorem affine_onBoundary (segment : Segment path) {time : Fraction.Rational} (unit : 0 ≤ time ∧ time ≤ 1) :
    Box.Boundary.OnBoxBoundary (faces.holes[hole.val]'hole.isLt).cell.box (segment.affinePoint time) :=
  (segment.affine_eq time).symm ▸
    boundary.point_onBoundary (cycle.source segment.1).position (segment.parameter_inside unit)

/-- Every complete affine segment keeps the original hole's same positive polynomial boundary clearance. -/
theorem affine_clearance (segment : Segment path) {time : Fraction.Rational} (unit : 0 ≤ time ∧ time ≤ 1) :
    overlaps.parameters.clearance.bound ≤
      Gaussian.Norm.Basic.normSq (curve.polynomial.eval (segment.affinePoint time)) :=
  (overlaps.parameters.clearance.lower _ (segment.affine_onBoundary unit)).trans_eq
    (Gaussian.Norm.Basic.normSq_eq_canonical _).symm

/-- Every complete original segment keeps one quarter of its packet's positive parameter quadrance floor. -/
theorem lower (segment : Segment path) {time : Fraction.Rational} (inside : 0 ≤ time ∧ time ≤ 1) :
    overlaps.parameters.lower / 4 ≤ Gaussian.Norm.Basic.normSq (segment.point time) := by
  rcases segment with ⟨index, position⟩
  cases position with
  | none =>
      exact Affine.Segment.normSq_line_lower_of_close _ _ (path.last.lower index)
        ((path.seam_close index).le.trans path.sampling.accuracy_le_quarter) inside
  | some position => exact path.lower _ (List.getElem_mem position.isLt) index inside

/-- Every complete original parameter segment remains in its same retained outer branch cap. -/
theorem inside (segment : Segment path) {time : Fraction.Rational} (unit : 0 ≤ time ∧ time ≤ 1) :
    overlaps.cap.box.Contains (segment.point time) := by
  rcases segment with ⟨index, position⟩
  cases position with
  | none => exact Box.contains_line (path.last.inside index) (path.first.inside (overlaps.next index)) unit
  | some position => exact ParameterChord.inside _ index unit

/-- No point of an original retained parameter chord or its cyclic connector is zero. -/
theorem nonzero (segment : Segment path) {time : Fraction.Rational} (unit : 0 ≤ time ∧ time ≤ 1) :
    segment.point time ≠ 0 := by
  intro zero
  have lower := segment.lower unit
  rewrite [zero, Gaussian.Norm.Basic.normSq_zero] at lower
  exact (Fraction.Order.Field.div_pos_direct overlaps.parameters.positive (by decide)).not_ge lower

/-- Every full original parameter segment excludes the entire retained inner branch cap. -/
theorem outside_innerCap (segment : Segment path) (inner : InnerCap overlaps)
    {time : Fraction.Rational} (unit : 0 ≤ time ∧ time ≤ 1) : ¬inner.val.box.Contains (segment.point time) :=
  inner.outside_of_quarter (segment.lower unit)

/-- The source of an original chord or connector retains the same full parameter quadrance floor. -/
theorem source_lower (segment : Segment path) :
    overlaps.parameters.lower ≤ Gaussian.Norm.Basic.normSq segment.parameterEdge.1 := by
  rcases segment with ⟨index, position⟩
  cases position with
  | none => exact path.last.lower index
  | some position => exact (path.chords[position.val]'position.isLt).1.lower index

/-- Every original chord or cyclic connector pays the retained squared endpoint accuracy. -/
theorem parameter_close (segment : Segment path) :
    Gaussian.Norm.Basic.normSq (segment.parameterEdge.1 - segment.parameterEdge.2) < path.sampling.accuracy := by
  rcases segment with ⟨index, position⟩
  cases position with
  | none => exact path.seam_close index
  | some position => exact path.close _ (List.getElem_mem position.isLt) index

/-- Both cached parameter endpoints of an original chord or connector remain inside the same branch cap. -/
theorem parameter_endpoints_inside (segment : Segment path) :
    overlaps.cap.box.Contains segment.parameterEdge.1 ∧ overlaps.cap.box.Contains segment.parameterEdge.2 := by
  rcases segment with ⟨index, position⟩
  cases position with
  | none => exact ⟨path.last.inside index, path.first.inside (overlaps.next index)⟩
  | some position =>
      exact ⟨(path.chords[position.val]'position.isLt).1.inside index,
        (path.chords[position.val]'position.isLt).2.inside index⟩

/-- An original connector is stationary in its retained affine-base channel. -/
theorem affine_stationary (segment : Segment path) (connector : segment.2 = none) :
    segment.affineEdge.1 = segment.affineEdge.2 := by
  rcases segment with ⟨index, position⟩
  cases position with
  | none => exact path.seam_base index
  | some position => nomatch connector

/-- Both endpoints of every original chord or connector stay in its same incoming sheet source box. -/
theorem parameter_endpoints_sheetBox (segment : Segment path) :
    (path.first.sheetBox segment.1).Contains segment.parameterEdge.1 ∧
      (path.first.sheetBox segment.1).Contains segment.parameterEdge.2 := by
  rcases segment with ⟨row, position⟩
  cases position with
  | none =>
      change (path.first.sheetBox row).Contains (path.last.get row) ∧
        (path.first.sheetBox row).Contains (path.first.get (overlaps.next row))
      have incoming := path.last.get_inside_sheetBox row
      have outgoing := path.first_next_inside_last_sheetBox row
      rewrite [path.last.sheetBox_same path.first row] at incoming outgoing
      exact ⟨incoming, outgoing⟩
  | some position =>
      let chord := path.chords[position.val]'position.isLt
      change (path.first.sheetBox row).Contains (chord.1.get row) ∧
        (path.first.sheetBox row).Contains (chord.2.get row)
      have incoming := chord.1.get_inside_sheetBox row
      have outgoing := chord.2.get_inside_sheetBox row
      rewrite [chord.1.sheetBox_same path.first row] at incoming
      rewrite [chord.2.sheetBox_same path.first row] at outgoing
      exact ⟨incoming, outgoing⟩

/-- Directed consecutive chord labels in the original cyclic packet-row order.

Inside one row, the later bounded chord follows the earlier index by one.
At the row boundary, the final original chord meets the initial chord of
the actual cached cyclic successor, including the final packet-row wrap.
-/
@[expose] def Consecutive (first last : Segment path) : Prop :=
  ∃ firstPosition lastPosition : Fin path.chords.length,
    first.2 = some firstPosition ∧ last.2 = some lastPosition ∧
      ((first.1 = last.1 ∧ firstPosition.val + 1 = lastPosition.val) ∨
        (last.1 = overlaps.next first.1 ∧ firstPosition.val + 1 = path.chords.length ∧ lastPosition.val = 0))

end Segment

/-- The ordered chord occurrences and terminal cyclic connector of one original bounded packet edge. -/
@[expose] def row (path : ParameterPath overlaps requested) (index : Fin cycle.edges.length) : List (Segment path) :=
  (List.ofFn fun position : Fin path.chords.length => (index, some position)) ++ [(index, none)]

/-- Every original chord or connector in a packet row retains that same row index. -/
theorem row_index (path : ParameterPath overlaps requested) {index : Fin cycle.edges.length}
    {segment : Segment path} (member : segment ∈ path.row index) : segment.1 = index := by
  rewrite [row] at member
  rcases List.Membership.mem_append.mp member with chord | connector
  · obtain ⟨position, same⟩ := List.OfFn.Basic.mem_ofFn.mp chord
    exact congrArg Prod.fst same.symm
  · exact congrArg Prod.fst (List.Membership.mem_singleton.mp connector)

/-- Reading a complete original segment row retains the same chord endpoints and its terminal cyclic connector. -/
theorem row_read {Reading : Type u} (path : ParameterPath overlaps requested) (index : Fin cycle.edges.length)
    (reading : ParameterPoint overlaps path.sampling.stage → Fin cycle.edges.length → Reading) :
    (path.row index).map (fun segment => segment.read reading) =
      path.chords.map (fun chord => (reading chord.1 index, reading chord.2 index)) ++
        [(reading path.last index, reading path.first (overlaps.next index))] := by
  rewrite [row, List.Map.map_append, List.OfFn.Basic.map_ofFn]
  have body := (List.OfFn.Basic.map_ofFn
    (function := fun position : Fin path.chords.length => path.chords[position.val]'position.isLt)
    (transform := fun chord => (reading chord.1 index, reading chord.2 index))).symm.trans
      (congrArg (List.map fun chord => (reading chord.1 index, reading chord.2 index))
        (List.OfFn.Basic.ofFn_getElem path.chords))
  exact congrArg (fun edges => edges ++ [(reading path.last index, reading path.first (overlaps.next index))]) body

/-- Each original packet row retains every chord once and exactly one terminal cyclic connector. -/
theorem row_length (path : ParameterPath overlaps requested) (index : Fin cycle.edges.length) :
    (path.row index).length = path.chords.length + 1 := by
  rewrite [row, List.Append.length_append, List.OfFn.Basic.length_ofFn]
  rfl

/-- The original packet's cyclic position spine closes every complete retained row reading. -/
private theorem rows_closed {Reading : Type u} (path : ParameterPath overlaps requested)
    (reading : ParameterPoint overlaps path.sampling.stage → Fin cycle.edges.length → Reading) :
    let positive : 0 < cycle.edges.length := Nat.lt_of_lt_of_le (by decide : 0 < 4) (length_ge_four cycle)
    PathEndpoints Prod.fst Prod.snd
      ((List.ofFn fun index : Fin cycle.edges.length => index).flatMap
        (fun index => (path.row index).map fun segment => segment.read reading))
      (reading path.first ⟨0, positive⟩) (reading path.first ⟨0, positive⟩) := by
  intro positive
  have cyclic := PathEndpoints.ofFn_cyclic (edgeStart := fun index => reading path.first index)
    (edgeFinish := fun index => reading path.first (overlaps.next index)) positive (fun index => index) (by
      intro index
      exact congrArg (reading path.first) (overlaps.next_eq index))
  have localPaths : ∀ index : Fin cycle.edges.length,
      PathEndpoints Prod.fst Prod.snd ((path.row index).map fun segment => segment.read reading)
        (reading path.first index) (reading path.first (overlaps.next index)) := by
    intro index
    rewrite [path.row_read index reading]
    exact (path.endpoints.mapVertices (fun point => reading point index)).append (.cons (.nil _))
  exact cyclic.flatMap (fun value => value)
    (fun index => (path.row index).map fun segment => segment.read reading) localPaths

/-- Every original packet row has a nonempty bounded chord-position prefix. -/
private theorem row_chords_nonempty (path : ParameterPath overlaps requested) (index : Fin cycle.edges.length) :
    (List.ofFn fun position : Fin path.chords.length => (index, some position)) ≠ [] := by
  intro empty
  have count := List.OfFn.Basic.length_ofFn
    (function := fun position : Fin path.chords.length => (index, some position))
  have zero : path.chords.length = 0 := count.symm.trans (congrArg List.length empty)
  have positive : 0 < path.chords.length :=
    (Nat.pow_pos (n := path.sampling.depth) (by decide : 0 < 2)).trans_eq path.length.symm
  exact (Nat.ne_of_gt positive) zero

/-- Every original paired row begins with its own unmarked bounded chord occurrence. -/
private theorem paired_row_head (path : ParameterPath overlaps requested) (index : Fin cycle.edges.length) :
    ∃ head tail,
      (path.row index).map (fun segment =>
        (segment, segment.read (fun point position => (point.get position, point.affine position)))) = head :: tail ∧
      head.1.2.isNone = false := by
  let positions := List.ofFn fun position : Fin path.chords.length => (index, some position)
  cases present : positions with
  | nil => exact False.elim (path.row_chords_nonempty index present)
  | cons first remaining =>
      have included : first ∈ positions := by rewrite [present]; exact .head _
      obtain ⟨position, same⟩ := List.OfFn.Basic.mem_ofFn.mp included
      refine ⟨(first, Segment.read first (fun point row => (point.get row, point.affine row))),
        (remaining ++ [(index, none)]).map (fun segment =>
          (segment, segment.read (fun point row => (point.get row, point.affine row)))), ?_, ?_⟩
      · change (positions ++ [(index, none)]).map _ = _
        rewrite [present]
        rfl
      · cases same
        rfl

/-- Joining one original paired row removes its terminal connector and retains exactly its bounded chord labels. -/
private theorem joined_row_labels (path : ParameterPath overlaps requested) (index : Fin cycle.edges.length) :
    (PathBoundary.joinMarked (fun segment : Segment path => segment.2.isNone)
      ((path.row index).map (fun segment =>
        (segment, segment.read (fun point row => (point.get row, point.affine row)))))).map Prod.fst =
      List.ofFn (fun position : Fin path.chords.length => (index, some position)) := by
  let read := fun segment : Segment path =>
    (segment, segment.read (fun point row => (point.get row, point.affine row)))
  let positions := List.ofFn fun position : Fin path.chords.length => (index, some position)
  let initial := positions.map read
  have nonempty : initial ≠ [] := by
    intro empty
    have count := (List.Map.length_map read positions).trans
      (List.OfFn.Basic.length_ofFn (function := fun position : Fin path.chords.length => (index, some position)))
    have zero : path.chords.length = 0 := count.symm.trans (congrArg List.length empty)
    have positive : 0 < path.chords.length :=
      (Nat.pow_pos (n := path.sampling.depth) (by decide : 0 < 2)).trans_eq path.length.symm
    exact (Nat.ne_of_gt positive) zero
  have unmarked : ∀ entry ∈ initial, entry.1.2.isNone = false := by
    intro entry included
    obtain ⟨segment, member, same⟩ := List.Map.mem_map.mp included
    obtain ⟨position, label⟩ := List.OfFn.Basic.mem_ofFn.mp member
    cases same
    cases label
    rfl
  have retained := PathBoundary.joinMarked_labels_final (fun segment : Segment path => segment.2.isNone)
    initial nonempty unmarked (read (index, none)) rfl
  have source : (path.row index).map read = initial ++ [read (index, none)] := by
    rewrite [row, List.Map.map_append]
    rfl
  exact (congrArg (fun word => (PathBoundary.joinMarked
    (fun segment : Segment path => segment.2.isNone) word).map Prod.fst) source).trans
      (retained.trans (Segment.labels_read positions))

/-- A joined original row retains exactly its original chord count. -/
private theorem joined_row_length (path : ParameterPath overlaps requested) (row : Fin cycle.edges.length) :
    (PathBoundary.joinMarked (fun segment : Segment path => segment.2.isNone)
      ((path.row row).map (fun segment =>
        (segment, segment.read (fun point index => (point.get index, point.affine index)))))).length =
      path.chords.length :=
  (List.Map.length_map Prod.fst _).symm.trans
    ((congrArg List.length (path.joined_row_labels row)).trans List.OfFn.Basic.length_ofFn)

/-- Joining an original paired row retains its same first reading and actual next row's first reading.

The original chord path and terminal cyclic connector supply both paired
endpoint observations. Joining preserves those same endpoints, including
when the original row contains only one chord.
-/
private theorem joined_row_endpoints (path : ParameterPath overlaps requested) (row : Fin cycle.edges.length) :
    PathEndpoints (fun entry => entry.2.1) (fun entry => entry.2.2)
      (PathBoundary.joinMarked (fun segment : Segment path => segment.2.isNone)
        ((path.row row).map (fun segment =>
          (segment, segment.read (fun point index => (point.get index, point.affine index))))))
      (path.first.get row, path.first.affine row)
      (path.first.get (overlaps.next row), path.first.affine (overlaps.next row)) := by
  have original : PathEndpoints Prod.fst Prod.snd
      ((path.row row).map (fun segment => segment.read (fun point index => (point.get index, point.affine index))))
      (path.first.get row, path.first.affine row)
      (path.first.get (overlaps.next row), path.first.affine (overlaps.next row)) := by
    rewrite [path.row_read row (fun point index => (point.get index, point.affine index))]
    exact (path.endpoints.mapVertices (fun point => (point.get row, point.affine row))).append (.cons (.nil _))
  have labels := (PathEndpoints.map_edges_iff
    (fun segment : Segment path => segment.read (fun point index => (point.get index, point.affine index)))).mp original
  exact PathBoundary.joinMarked_endpoints _ _ ((PathEndpoints.map_edges_iff
    (fun segment : Segment path =>
      (segment, segment.read (fun point index => (point.get index, point.affine index))))).mpr labels)

set_option genInjectivity false in
/-- The retained joined geometric polygon caches derived from the segment spine and paired readings.

The joined entries consume the retained complete segment spine and paired
parameter and affine observations without another point lookup. Each derived
channel retains its exact projection equality to those same joined entries.
-/
structure JoinedPolygonData (path : ParameterPath overlaps requested)
    (segments : List (Segment path))
    (readings : List ((Canonical × Canonical) × (Canonical × Canonical))) : Type where
  /-- The retained joined bounded segment occurrences with paired observations. -/
  joinedData : {entries : List (Segment path × ((Canonical × Canonical) × (Canonical × Canonical))) //
    entries = Segment.joinReadings segments readings}
  /-- The retained bounded segment spine of the joined geometric polygon. -/
  joinedSegmentsData : {entries : List (Segment path) // entries = joinedData.val.map Prod.fst}
  /-- The retained parameter edges of the joined geometric polygon. -/
  joinedParameterData : {edges : List (Canonical × Canonical) //
    edges = joinedData.val.map (fun entry => (entry.2.1.1, entry.2.2.1))}
  /-- The retained synchronized affine edges of the joined geometric polygon. -/
  joinedAffineData : {edges : List (Canonical × Canonical) //
    edges = joinedData.val.map (fun entry => (entry.2.1.2, entry.2.2.2))}
  /-- The retained successive target vertices of the joined parameter polygon. -/
  joinedVerticesData : {vertices : List Canonical // vertices = joinedParameterData.val.map Prod.snd}
  /-- The retained successive target vertices of the joined affine polygon. -/
  joinedAffineVerticesData : {vertices : List Canonical // vertices = joinedAffineData.val.map Prod.snd}

set_option genInjectivity false in
/-- A cached complete original segment spine and both synchronized rational polygon edge banks.

Rows retain every original bounded packet and chord index, including one
actual connector per packet edge. One shared segment traversal produces
both parameter and affine observations. Each later projection reads its
same retained list rather than rebuilding or resampling any point. Joined
geometry additionally retains the incoming labels and shared outgoing
vertices derived from those same original cached observations.
-/
structure Polygon (path : ParameterPath overlaps requested) : Type 1 where
  /-- The retained per-row bounded segment lists along the closed cycle. -/
  rows : DependentVector fun index : Fin cycle.edges.length =>
    {segments : List (Segment path) // segments = path.row index}
  /-- The retained flattened complete segment spine across all rows. -/
  segmentsData : {segments : List (Segment path) //
    segments = (List.ofFn fun index : Fin cycle.edges.length => (rows.get index).val).flatten}
  /-- The retained paired parameter and affine edge observations. -/
  readingsData : {readings : List ((Canonical × Canonical) × (Canonical × Canonical)) //
    readings = segmentsData.val.map (fun segment => (segment.parameterEdge, segment.affineEdge))}
  /-- The retained rational parameter polygon edges. -/
  parameterData : {edges : List (Canonical × Canonical) // edges = readingsData.val.map Prod.fst}
  /-- The retained affine-base polygon edges. -/
  affineData : {edges : List (Canonical × Canonical) // edges = readingsData.val.map Prod.snd}
  /-- The retained successive target vertices of the parameter polygon. -/
  verticesData : {vertices : List Canonical // vertices = parameterData.val.map Prod.snd}
  /-- The retained successive target vertices of the affine-base polygon. -/
  affineVerticesData : {vertices : List Canonical // vertices = affineData.val.map Prod.snd}
  /-- The retained joined geometric polygon caches derived from the segment spine and paired readings. -/
  joined : JoinedPolygonData path segmentsData.val readingsData.val

namespace Polygon

variable {path : ParameterPath overlaps requested}

/-- Read the same complete original segment row at its bounded packet position. -/
@[expose] def row (polygon : Polygon path) (index : Fin cycle.edges.length) : List (Segment path) :=
  (polygon.rows.get index).val

/-- The stored row retains every original chord occurrence and its terminal cyclic connector in order. -/
theorem row_eq (polygon : Polygon path) (index : Fin cycle.edges.length) : polygon.row index = path.row index :=
  (polygon.rows.get index).property

/-- Read the same cached complete original packet-segment spine. -/
@[expose] def segments (polygon : Polygon path) : List (Segment path) := polygon.segmentsData.val

/-- The complete stored segment spine concatenates the same original retained rows. -/
theorem segments_rows (polygon : Polygon path) :
    polygon.segments = (List.ofFn fun index : Fin cycle.edges.length => polygon.row index).flatten :=
  polygon.segmentsData.property

/-- Read the same paired original parameter and affine edge observations. -/
@[expose] def readings (polygon : Polygon path) : List ((Canonical × Canonical) × (Canonical × Canonical)) :=
  polygon.readingsData.val

/-- Both stored edge observations come from the same complete retained segment occurrences. -/
theorem readings_eq (polygon : Polygon path) :
    polygon.readings = polygon.segments.map (fun segment => (segment.parameterEdge, segment.affineEdge)) :=
  polygon.readingsData.property

/-- Read the actual cached rational parameter polygon edges without rebuilding any point or word. -/
@[expose] def parameterEdges (polygon : Polygon path) : List (Canonical × Canonical) := polygon.parameterData.val

/-- Read the actual cached affine-base polygon edges without rebuilding any point or word. -/
@[expose] def affineEdges (polygon : Polygon path) : List (Canonical × Canonical) := polygon.affineData.val

/-- Read the same cached successive target vertices of the complete parameter polygon. -/
@[expose] def parameterVertices (polygon : Polygon path) : List Canonical := polygon.verticesData.val

/-- Read the same cached successive target vertices of the synchronized affine-base polygon. -/
@[expose] def affineVertices (polygon : Polygon path) : List Canonical := polygon.affineVerticesData.val

/-- The retained parameter vertex word reads the targets of its same original cached edge bank. -/
theorem parameterVertices_eq (polygon : Polygon path) :
    polygon.parameterVertices = polygon.parameterEdges.map Prod.snd := polygon.verticesData.property

/-- The retained affine vertex word reads the targets of its same original cached edge bank. -/
theorem affineVertices_eq (polygon : Polygon path) :
    polygon.affineVertices = polygon.affineEdges.map Prod.snd := polygon.affineVerticesData.property

/-- The parameter edge bank retains the same actual complete segment spine. -/
theorem parameterEdges_eq (polygon : Polygon path) :
    polygon.parameterEdges = polygon.segments.map Segment.parameterEdge := by
  have original := polygon.parameterData.property
  change polygon.parameterEdges = polygon.readings.map Prod.fst at original
  rewrite [polygon.readings_eq, List.Map.map_map] at original
  exact original

/-- The affine edge bank retains the same actual complete segment spine. -/
theorem affineEdges_eq (polygon : Polygon path) :
    polygon.affineEdges = polygon.segments.map Segment.affineEdge := by
  have original := polygon.affineData.property
  change polygon.affineEdges = polygon.readings.map Prod.snd at original
  rewrite [polygon.readings_eq, List.Map.map_map] at original
  exact original

/-- Read the retained joined bounded segment occurrences with their specification equality. -/
@[expose] def joinedData (polygon : Polygon path) :
    {entries : List (Segment path × ((Canonical × Canonical) × (Canonical × Canonical))) //
      entries = Segment.joinReadings polygon.segmentsData.val polygon.readingsData.val} :=
  polygon.joined.joinedData

/-- Read the retained bounded segment spine of the joined geometric polygon with its specification equality. -/
@[expose] def joinedSegmentsData (polygon : Polygon path) :
    {entries : List (Segment path) // entries = polygon.joinedData.val.map Prod.fst} :=
  polygon.joined.joinedSegmentsData

/-- Read the retained parameter edges of the joined geometric polygon with its specification equality. -/
@[expose] def joinedParameterData (polygon : Polygon path) :
    {edges : List (Canonical × Canonical) //
      edges = polygon.joinedData.val.map (fun entry => (entry.2.1.1, entry.2.2.1))} :=
  polygon.joined.joinedParameterData

/-- Read the retained synchronized affine edges of the joined geometric polygon with its specification equality. -/
@[expose] def joinedAffineData (polygon : Polygon path) :
    {edges : List (Canonical × Canonical) //
      edges = polygon.joinedData.val.map (fun entry => (entry.2.1.2, entry.2.2.2))} :=
  polygon.joined.joinedAffineData

/-- Read the retained successive target vertices of the joined parameter polygon with its specification equality. -/
@[expose] def joinedVerticesData (polygon : Polygon path) :
    {vertices : List Canonical // vertices = polygon.joinedParameterData.val.map Prod.snd} :=
  polygon.joined.joinedVerticesData

/-- Read the retained successive target vertices of the joined affine polygon with its specification equality. -/
@[expose] def joinedAffineVerticesData (polygon : Polygon path) :
    {vertices : List Canonical // vertices = polygon.joinedAffineData.val.map Prod.snd} :=
  polygon.joined.joinedAffineVerticesData

/-- Read the same cached joined bounded occurrences and their paired parameter and affine endpoints. -/
@[expose] def joinedReadings (polygon : Polygon path) :
    List (Segment path × ((Canonical × Canonical) × (Canonical × Canonical))) :=
  polygon.joinedData.val

/-- Read the cached bounded occurrence spine of the joined geometric polygon. -/
@[expose] def joinedSegments (polygon : Polygon path) : List (Segment path) :=
  polygon.joinedSegmentsData.val

/-- Read the actual cached parameter edges of the joined geometric polygon. -/
@[expose] def joinedParameterEdges (polygon : Polygon path) : List (Canonical × Canonical) :=
  polygon.joinedParameterData.val

/-- Read the cached synchronized affine edges of the same joined geometric polygon. -/
@[expose] def joinedAffineEdges (polygon : Polygon path) : List (Canonical × Canonical) :=
  polygon.joinedAffineData.val

/-- Read the cached successive target vertices of the joined parameter polygon. -/
@[expose] def joinedParameterVertices (polygon : Polygon path) : List Canonical :=
  polygon.joinedVerticesData.val

/-- Read the cached successive target vertices of the joined affine polygon. -/
@[expose] def joinedAffineVertices (polygon : Polygon path) : List Canonical :=
  polygon.joinedAffineVerticesData.val

/-- The joined observations consume the exact original bounded spine and retained paired reading cache. -/
theorem joinedReadings_eq (polygon : Polygon path) :
    polygon.joinedReadings = Segment.joinReadings polygon.segments polygon.readings :=
  polygon.joinedData.property

/-- The joined bounded labels are projected from the same cached joined endpoint observations. -/
theorem joinedSegments_eq (polygon : Polygon path) :
    polygon.joinedSegments = polygon.joinedReadings.map Prod.fst := polygon.joinedSegmentsData.property

/-- The joined parameter edges use the parameter coordinates of the same actual paired observations. -/
theorem joinedParameterEdges_eq (polygon : Polygon path) :
    polygon.joinedParameterEdges = polygon.joinedReadings.map (fun entry => (entry.2.1.1, entry.2.2.1)) :=
  polygon.joinedParameterData.property

/-- The joined affine edges use the affine coordinates of the same actual paired observations. -/
theorem joinedAffineEdges_eq (polygon : Polygon path) :
    polygon.joinedAffineEdges = polygon.joinedReadings.map (fun entry => (entry.2.1.2, entry.2.2.2)) :=
  polygon.joinedAffineData.property

/-- The joined parameter target word is retained from its same cached edge bank. -/
theorem joinedParameterVertices_eq (polygon : Polygon path) :
    polygon.joinedParameterVertices = polygon.joinedParameterEdges.map Prod.snd :=
  polygon.joinedVerticesData.property

/-- The joined affine target word is retained from its same cached edge bank. -/
theorem joinedAffineVertices_eq (polygon : Polygon path) :
    polygon.joinedAffineVertices = polygon.joinedAffineEdges.map Prod.snd :=
  polygon.joinedAffineVerticesData.property

/-- The actual cached joined word is embedded with precisely its original directed endpoint identifications.

Every bounded chord label occurs once. Two complete rational parameter
segments identify points exactly when their labels and parameters agree,
or when directed consecutive labels use their retained unit and zero
endpoints. Both cyclic orientations use the original packet-row order.
-/
@[expose] def Embedded (polygon : Polygon path) : Prop :=
  polygon.joinedSegments.Nodup ∧
    ∀ (first last : Segment path × ((Canonical × Canonical) × (Canonical × Canonical))),
      first ∈ polygon.joinedReadings → last ∈ polygon.joinedReadings →
      ∀ (firstTime lastTime : Fraction.Rational),
        (0 ≤ firstTime ∧ firstTime ≤ 1) → (0 ≤ lastTime ∧ lastTime ≤ 1) →
          (Affine.line first.2.1.1 (first.2.2.1 - first.2.1.1) firstTime =
              Affine.line last.2.1.1 (last.2.2.1 - last.2.1.1) lastTime ↔
            (first.1 = last.1 ∧ firstTime = lastTime) ∨
              (first.1.Consecutive last.1 ∧ firstTime = 1 ∧ lastTime = 0) ∨
                (last.1.Consecutive first.1 ∧ firstTime = 0 ∧ lastTime = 1))

/-- Materialize both closed polygon channels from the same retained path and original bounded segment occurrences.

One chord-position spine is shared by every packet row. The stored rows
are concatenated once, one traversal reads both cached point channels,
and both projected edge banks are retained with those same observations.
The joined geometric banks consume that actual cache without a second
point-reading traversal, and retain their exact bounded labels.
-/
def ofPath (path : ParameterPath overlaps requested) : Polygon path :=
  let positions := List.ofFn fun position : Fin path.chords.length => position
  let rows := DependentVector.ofFn fun index : Fin cycle.edges.length =>
    let segments := positions.map (fun position => (index, some position)) ++ [(index, none)]
    (⟨segments, by
      change (List.ofFn fun position : Fin path.chords.length => position).map
        (fun position => (index, some position)) ++ [(index, none)] = _
      rewrite [List.OfFn.Basic.map_ofFn]
      rfl⟩ : {segments : List (Segment path) // segments = path.row index})
  let segments := (List.ofFn fun index : Fin cycle.edges.length => (rows.get index).val).flatten
  let readings := segments.map fun segment => (segment.parameterEdge, segment.affineEdge)
  let parameterEdges := readings.map Prod.fst
  let affineEdges := readings.map Prod.snd
  let parameterVertices := parameterEdges.map Prod.snd
  let affineVertices := affineEdges.map Prod.snd
  let joined := Segment.joinReadings segments readings
  let joinedSegments := joined.map Prod.fst
  let joinedParameterEdges := joined.map fun entry => (entry.2.1.1, entry.2.2.1)
  let joinedAffineEdges := joined.map fun entry => (entry.2.1.2, entry.2.2.2)
  let joinedParameterVertices := joinedParameterEdges.map Prod.snd
  let joinedAffineVertices := joinedAffineEdges.map Prod.snd
  ⟨rows, ⟨segments, rfl⟩, ⟨readings, rfl⟩, ⟨parameterEdges, rfl⟩, ⟨affineEdges, rfl⟩,
    ⟨parameterVertices, rfl⟩, ⟨affineVertices, rfl⟩,
    ⟨⟨joined, rfl⟩, ⟨joinedSegments, rfl⟩, ⟨joinedParameterEdges, rfl⟩, ⟨joinedAffineEdges, rfl⟩,
      ⟨joinedParameterVertices, rfl⟩, ⟨joinedAffineVertices, rfl⟩⟩⟩

/-- The stored segment spine covers every original packet row and retained chord position in their original order. -/
theorem segments_eq (polygon : Polygon path) :
    polygon.segments = (List.ofFn fun index : Fin cycle.edges.length => index).flatMap path.row := by
  have rows : (List.ofFn fun index : Fin cycle.edges.length => polygon.row index) =
      List.ofFn (fun index : Fin cycle.edges.length => path.row index) :=
    List.OfFn.Basic.ofFn_congr polygon.row_eq
  exact polygon.segments_rows.trans ((congrArg List.flatten rows).trans
    ((congrArg List.flatten (List.OfFn.Basic.map_ofFn
      (function := fun index : Fin cycle.edges.length => index) (transform := path.row))).symm.trans
        (List.Flatten.flatMap_eq _ _).symm))

/-- The original nonempty packet supplies the same bounded zero position to both polygon channels. -/
@[expose] def firstIndex (_polygon : Polygon path) : Fin cycle.edges.length :=
  ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 4) (length_ge_four cycle)⟩

/-- Every retained point reading of the complete cached segment spine closes at its same original first observation.

The same original bounded rows and cyclic successor retain the whole
word's endpoint identities for arbitrary reading types, including paired
channel observations. No closing certificate is supplied by the caller.
-/
theorem read_closed {Reading : Type u} (polygon : Polygon path)
    (reading : ParameterPoint overlaps path.sampling.stage → Fin cycle.edges.length → Reading) :
    PathEndpoints Prod.fst Prod.snd (polygon.segments.map fun segment => segment.read reading)
      (reading path.first polygon.firstIndex) (reading path.first polygon.firstIndex) := by
  rewrite [polygon.segments_eq, List.Flatten.flatMap_eq,
    List.Flatten.map_flatten, List.Map.map_map]
  have closed : PathEndpoints Prod.fst Prod.snd
      ((List.ofFn fun index : Fin cycle.edges.length => index).flatMap
        (fun index => (path.row index).map fun segment => segment.read reading))
      (reading path.first polygon.firstIndex) (reading path.first polygon.firstIndex) := rows_closed path reading
  rewrite [List.Flatten.flatten_eq_flatMap, List.Flatten.flatMap_map]
  exact closed

/-- The complete actual parameter polygon closes at its same original cached starting point. -/
theorem parameter_closed (polygon : Polygon path) :
    PathEndpoints Prod.fst Prod.snd polygon.parameterEdges
      (path.first.get polygon.firstIndex) (path.first.get polygon.firstIndex) := by
  rewrite [polygon.parameterEdges_eq]
  exact polygon.read_closed (fun point index => point.get index)

/-- The complete actual affine-base polygon closes at its same original cached starting point. -/
theorem affine_closed (polygon : Polygon path) :
    PathEndpoints Prod.fst Prod.snd polygon.affineEdges
      (path.first.affine polygon.firstIndex) (path.first.affine polygon.firstIndex) := by
  rewrite [polygon.affineEdges_eq]
  exact polygon.read_closed (fun point index => point.affine index)

/-- The same original bounded labels and paired cached readings form the original closed endpoint path. -/
private theorem paired_closed (polygon : Polygon path) :
    PathEndpoints (fun entry => entry.2.1) (fun entry => entry.2.2)
      (Segment.pairedReadings polygon.segments polygon.readings)
      (path.first.get polygon.firstIndex, path.first.affine polygon.firstIndex)
      (path.first.get polygon.firstIndex, path.first.affine polygon.firstIndex) := by
  have original := polygon.read_closed (fun point index => (point.get index, point.affine index))
  have labels := (PathEndpoints.map_edges_iff
    (fun segment : Segment path => segment.read (fun point index => (point.get index, point.affine index)))).mp original
  have paired : PathEndpoints (fun entry => entry.2.1) (fun entry => entry.2.2)
      (polygon.segments.map (fun segment =>
        (segment, segment.read (fun point index => (point.get index, point.affine index)))))
      (path.first.get polygon.firstIndex, path.first.affine polygon.firstIndex)
      (path.first.get polygon.firstIndex, path.first.affine polygon.firstIndex) :=
    (PathEndpoints.map_edges_iff (fun segment : Segment path =>
      (segment, segment.read (fun point index => (point.get index, point.affine index))))).mpr labels
  rewrite [polygon.readings_eq, Segment.pairedReadings_eq]
  exact paired

/-- The same cached joined observations form an exact closed path in both channels together.

The original full reading path supplies every endpoint identity. Joining
marked connector steps preserves its actual paired endpoints, including
the last occurrence's return to the same first cached observation.
-/
theorem joined_closed (polygon : Polygon path) :
    PathEndpoints (fun entry => entry.2.1) (fun entry => entry.2.2) polygon.joinedReadings
      (path.first.get polygon.firstIndex, path.first.affine polygon.firstIndex)
      (path.first.get polygon.firstIndex, path.first.affine polygon.firstIndex) := by
  rewrite [polygon.joinedReadings_eq, Segment.joinReadings]
  exact PathBoundary.joinMarked_endpoints _ _ polygon.paired_closed

/-- The actual joined parameter edges close at the same original cached starting point. -/
theorem joined_parameter_closed (polygon : Polygon path) :
    PathEndpoints Prod.fst Prod.snd polygon.joinedParameterEdges
      (path.first.get polygon.firstIndex) (path.first.get polygon.firstIndex) := by
  rewrite [polygon.joinedParameterEdges_eq]
  exact polygon.joined_closed.mapVertices Prod.fst

/-- The synchronized joined affine edges close at the same original cached starting point. -/
theorem joined_affine_closed (polygon : Polygon path) :
    PathEndpoints Prod.fst Prod.snd polygon.joinedAffineEdges
      (path.first.affine polygon.firstIndex) (path.first.affine polygon.firstIndex) := by
  rewrite [polygon.joinedAffineEdges_eq]
  exact polygon.joined_closed.mapVertices Prod.snd

/-- The joined parameter target word recovers its exact same retained directed edge spine. -/
theorem joined_parameter_word (polygon : Polygon path) :
    Rational.Polygon.Chain.edges (path.first.get polygon.firstIndex) polygon.joinedParameterVertices =
      polygon.joinedParameterEdges := by
  rewrite [polygon.joinedParameterVertices_eq]
  exact Rational.Polygon.Chain.edges_of_path polygon.joined_parameter_closed

/-- The joined affine target word recovers its exact same retained directed edge spine. -/
theorem joined_affine_word (polygon : Polygon path) :
    Rational.Polygon.Chain.edges (path.first.affine polygon.firstIndex) polygon.joinedAffineVertices =
      polygon.joinedAffineEdges := by
  rewrite [polygon.joinedAffineVertices_eq]
  exact Rational.Polygon.Chain.edges_of_path polygon.joined_affine_closed

/-- Every paired cached entry retains both original directed channel readbacks at its exact bounded label. -/
private theorem paired_channels (polygon : Polygon path)
    {entry : Segment path × ((Canonical × Canonical) × (Canonical × Canonical))}
    (member : entry ∈ Segment.pairedReadings polygon.segments polygon.readings) :
    ((entry.2.1.1, entry.2.2.1), (entry.2.1.2, entry.2.2.2)) =
      (entry.1.parameterEdge, entry.1.affineEdge) := by
  rewrite [polygon.readings_eq, Segment.pairedReadings_eq] at member
  obtain ⟨segment, _included, same⟩ := List.Map.mem_map.mp member
  cases same
  rewrite [segment.read_pair (fun point index => point.get index) (fun point index => point.affine index)]
  rfl

/-- The paired cache preserves the original incoming source in both channels together. -/
private theorem paired_source (polygon : Polygon path)
    {entry : Segment path × ((Canonical × Canonical) × (Canonical × Canonical))}
    (member : entry ∈ Segment.pairedReadings polygon.segments polygon.readings) :
    entry.2.1 = (entry.1.parameterEdge.1, entry.1.affineEdge.1) := by
  have channels := polygon.paired_channels member
  have parameter := congrArg (fun value => value.1.1) channels
  have affine := congrArg (fun value => value.2.1) channels
  exact Prod.ext parameter affine

/-- The paired cache preserves the exact original target observation in both channels. -/
private theorem paired_target (polygon : Polygon path)
    {entry : Segment path × ((Canonical × Canonical) × (Canonical × Canonical))}
    (member : entry ∈ Segment.pairedReadings polygon.segments polygon.readings) :
    entry.2.2 = (entry.1.parameterEdge.2, entry.1.affineEdge.2) := by
  have channels := polygon.paired_channels member
  have parameter := congrArg (fun value => value.1.2) channels
  have affine := congrArg (fun value => value.2.2) channels
  exact Prod.ext parameter affine

/-- Every paired cache entry pays the original retained squared parameter accuracy. -/
private theorem paired_close (polygon : Polygon path)
    {entry : Segment path × ((Canonical × Canonical) × (Canonical × Canonical))}
    (member : entry ∈ Segment.pairedReadings polygon.segments polygon.readings) :
    Gaussian.Norm.Basic.normSq (entry.2.1.1 - entry.2.2.1) < path.sampling.accuracy :=
  (congrArg (fun edge : Canonical × Canonical => Gaussian.Norm.Basic.normSq (edge.1 - edge.2))
    (congrArg Prod.fst (polygon.paired_channels member))).trans_lt entry.1.parameter_close

/-- Both parameter coordinates of a paired cache entry remain in their original cap. -/
private theorem paired_inside (polygon : Polygon path)
    {entry : Segment path × ((Canonical × Canonical) × (Canonical × Canonical))}
    (member : entry ∈ Segment.pairedReadings polygon.segments polygon.readings) :
    overlaps.cap.box.Contains entry.2.1.1 ∧ overlaps.cap.box.Contains entry.2.2.1 :=
  Eq.mpr (congrArg (fun edge : Canonical × Canonical =>
    overlaps.cap.box.Contains edge.1 ∧ overlaps.cap.box.Contains edge.2)
      (congrArg Prod.fst (polygon.paired_channels member))) entry.1.parameter_endpoints_inside

/-- Every joined source is the same original observation at its retained incoming bounded label. -/
theorem joinedReadings_source (polygon : Polygon path)
    {entry : Segment path × ((Canonical × Canonical) × (Canonical × Canonical))}
    (member : entry ∈ polygon.joinedReadings) :
    entry.2.1 = (entry.1.parameterEdge.1, entry.1.affineEdge.1) := by
  rewrite [polygon.joinedReadings_eq, Segment.joinReadings] at member
  exact PathBoundary.joinMarked_sources _
    (fun segment source => source = (segment.parameterEdge.1, segment.affineEdge.1)) _
    (fun _ included => polygon.paired_source included) member

/-- Every joined affine edge is exactly the original edge at its same retained incoming bounded label.

The original connector is stationary in the affine channel. The original
paired path supplies its literal incidence with the preceding observation,
so joining changes no affine reading on that incoming edge.
-/
theorem joinedReadings_affine (polygon : Polygon path)
    {entry : Segment path × ((Canonical × Canonical) × (Canonical × Canonical))}
    (member : entry ∈ polygon.joinedReadings) :
    (entry.2.1.2, entry.2.2.2) = entry.1.affineEdge := by
  rewrite [polygon.joinedReadings_eq, Segment.joinReadings] at member
  apply PathBoundary.joinMarked_readback _ Prod.snd Segment.affineEdge _ polygon.paired_closed
    (fun _ included => congrArg Prod.snd (polygon.paired_channels included)) _ member
  intro original included marked
  have connector : original.1.2 = none := by
    cases selected : original.1.2 with
    | none => rfl
    | some position =>
        have impossible : original.1.2.isNone = true := marked
        rewrite [selected] at impossible
        nomatch impossible
  have channels := congrArg Prod.snd (polygon.paired_channels included)
  exact (congrArg Prod.fst channels).trans
    ((original.1.affine_stationary connector).trans (congrArg Prod.snd channels).symm)

/-- Joining original consecutive observations costs at most four times the original squared endpoint accuracy.

Both original displacements pay the same cached accuracy. Their literal
shared endpoint comes from the original paired path, and the squared
triangle inequality controls the joined displacement without resampling.
-/
theorem joinedReadings_close (polygon : Polygon path)
    {entry : Segment path × ((Canonical × Canonical) × (Canonical × Canonical))}
    (member : entry ∈ polygon.joinedReadings) :
    Gaussian.Norm.Basic.normSq (entry.2.1.1 - entry.2.2.1) < 4 * path.sampling.accuracy := by
  rewrite [polygon.joinedReadings_eq, Segment.joinReadings] at member
  rcases PathBoundary.joinMarked_member _ _ member with
    original | ⟨before, first, second, after, equal, _yes, same⟩
  · exact (polygon.paired_close original).trans_le
      ((Fraction.Field.one_mul _).symm.trans_le
        (Arithmetic.mul_le_mul_of_nonneg_right_direct
          (show (1 : Fraction.Rational) ≤ 4 by decide) path.sampling.accuracy_positive.le))
  · have firstMember : first ∈ Segment.pairedReadings polygon.segments polygon.readings := by
      rewrite [equal]
      exact List.Membership.mem_append.mpr (Or.inr (.head _))
    have secondMember : second ∈ Segment.pairedReadings polygon.segments polygon.readings := by
      rewrite [equal]
      exact List.Membership.mem_append.mpr (Or.inr (.tail _ (.head _)))
    have adjacent := polygon.paired_closed.adjacent_word equal
    have firstClose := polygon.paired_close firstMember
    have secondClose := polygon.paired_close secondMember
    rewrite [← congrArg Prod.fst adjacent] at secondClose
    cases same
    exact (Gaussian.Norm.Bounds.normSq_sub_le_via first.2.1.1 first.2.2.1 second.2.2.1).trans_lt
      ((Arithmetic.mul_lt_mul_of_pos_left_direct (show (0 : Fraction.Rational) < 2 by decide)
        (Arithmetic.add_lt_add_direct firstClose secondClose)).trans_eq (by ring1))

/-- Every complete joined parameter edge remains inside the same original outer cap. -/
theorem joined_parameter_inside (polygon : Polygon path) {edge : Canonical × Canonical}
    (member : edge ∈ polygon.joinedParameterEdges) {time : Fraction.Rational} (unit : 0 ≤ time ∧ time ≤ 1) :
    overlaps.cap.box.Contains (Affine.line edge.1 (edge.2 - edge.1) time) := by
  rewrite [polygon.joinedParameterEdges_eq] at member
  obtain ⟨entry, included, same⟩ := List.Map.mem_map.mp member
  cases same
  rewrite [polygon.joinedReadings_eq, Segment.joinReadings] at included
  have endpoints := PathBoundary.joinMarked_vertices _ (fun vertex => overlaps.cap.box.Contains vertex.1) _
    (fun _ original => polygon.paired_inside original) included
  exact Box.contains_line endpoints.1 endpoints.2 unit

/-- Every complete joined parameter edge retains a quarter of the same original positive quadrance floor. -/
theorem joined_parameter_lower (polygon : Polygon path) {edge : Canonical × Canonical}
    (member : edge ∈ polygon.joinedParameterEdges) {time : Fraction.Rational} (unit : 0 ≤ time ∧ time ≤ 1) :
    overlaps.parameters.lower / 4 ≤ Gaussian.Norm.Basic.normSq (Affine.line edge.1 (edge.2 - edge.1) time) := by
  rewrite [polygon.joinedParameterEdges_eq] at member
  obtain ⟨entry, included, same⟩ := List.Map.mem_map.mp member
  cases same
  have source := entry.1.source_lower.trans_eq
    (congrArg Gaussian.Norm.Basic.normSq (congrArg Prod.fst (polygon.joinedReadings_source included))).symm
  exact Affine.Segment.normSq_line_lower_of_close _ _ source
    ((polygon.joinedReadings_close included).le.trans path.sampling.join_paid) unit

/-- Every complete joined parameter edge excludes the same entire retained inner cap. -/
theorem joined_parameter_outside_innerCap (polygon : Polygon path) {edge : Canonical × Canonical}
    (member : edge ∈ polygon.joinedParameterEdges) (inner : InnerCap overlaps)
    {time : Fraction.Rational} (unit : 0 ≤ time ∧ time ≤ 1) :
    ¬inner.val.box.Contains (Affine.line edge.1 (edge.2 - edge.1) time) :=
  inner.outside_of_quarter (polygon.joined_parameter_lower member unit)

/-- Every complete joined affine edge follows the original hole perimeter at its retained occurrence. -/
theorem joined_affine_onBoundary (polygon : Polygon path) {edge : Canonical × Canonical}
    (member : edge ∈ polygon.joinedAffineEdges) {time : Fraction.Rational} (unit : 0 ≤ time ∧ time ≤ 1) :
    Box.Boundary.OnBoxBoundary (faces.holes[hole.val]'hole.isLt).cell.box
      (Affine.line edge.1 (edge.2 - edge.1) time) := by
  rewrite [polygon.joinedAffineEdges_eq] at member
  obtain ⟨entry, included, same⟩ := List.Map.mem_map.mp member
  cases same
  have retained := entry.1.affine_onBoundary unit
  change Box.Boundary.OnBoxBoundary _
    (Affine.line entry.1.affineEdge.1 (entry.1.affineEdge.2 - entry.1.affineEdge.1) time) at retained
  exact Eq.mpr (congrArg (fun edge : Canonical × Canonical => Box.Boundary.OnBoxBoundary
    (faces.holes[hole.val]'hole.isLt).cell.box (Affine.line edge.1 (edge.2 - edge.1) time))
      (polygon.joinedReadings_affine included)) retained

/-- The actual joined cache decomposes into the same original ordered packet rows. -/
private theorem joined_rows_eq (polygon : Polygon path) :
    polygon.joinedReadings =
      (List.ofFn fun index : Fin cycle.edges.length => index).flatMap (fun index =>
        PathBoundary.joinMarked (fun segment : Segment path => segment.2.isNone)
          ((path.row index).map (fun segment =>
            (segment, segment.read (fun point row => (point.get row, point.affine row)))))) := by
  let rows := List.ofFn fun index : Fin cycle.edges.length => index
  let read := fun segment : Segment path =>
    (segment, segment.read (fun point row => (point.get row, point.affine row)))
  let block := fun index : Fin cycle.edges.length => (path.row index).map read
  have cached : Segment.pairedReadings polygon.segments polygon.readings = rows.flatMap block := by
    rewrite [polygon.readings_eq, Segment.pairedReadings_eq, polygon.segments_eq]
    change (rows.flatMap path.row).map read = rows.flatMap block
    rewrite [List.Flatten.flatMap_eq, List.Flatten.map_flatten, List.Map.map_map]
    exact (List.Flatten.flatMap_eq rows block).symm
  rewrite [polygon.joinedReadings_eq, Segment.joinReadings, cached]
  exact PathBoundary.joinMarked_flatMap _ block rows (fun index _included => path.paired_row_head index)

/-- Every complete joined edge stays inside the source box of its same retained incoming row.

The original row word identifies the incoming label. Its original chords
and terminal connector all have endpoints in that row's same source box;
joining preserves those actual endpoint memberships, and convexity covers
every rational point of the complete joined segment.
-/
theorem joinedReadings_inside_sheetBox (polygon : Polygon path)
    {entry : Segment path × ((Canonical × Canonical) × (Canonical × Canonical))}
    (member : entry ∈ polygon.joinedReadings) {time : Fraction.Rational} (unit : 0 ≤ time ∧ time ≤ 1) :
    (path.first.sheetBox entry.1.1).Contains
      (Affine.line entry.2.1.1 (entry.2.2.1 - entry.2.1.1) time) := by
  rewrite [polygon.joined_rows_eq] at member
  obtain ⟨row, _included, selected⟩ := List.Flatten.mem_flatMap.mp member
  let word := (path.row row).map (fun segment =>
    (segment, segment.read (fun point index => (point.get index, point.affine index))))
  have label := PathBoundary.joinMarked_sources (fun segment : Segment path => segment.2.isNone)
    (fun segment _point => segment.1 = row) word (by
      intro original included
      obtain ⟨segment, member, same⟩ := List.Map.mem_map.mp included
      cases same
      exact path.row_index member) selected
  have endpoints := PathBoundary.joinMarked_vertices (fun segment : Segment path => segment.2.isNone)
    (fun point => (path.first.sheetBox row).Contains point.1) word (by
      intro original included
      obtain ⟨segment, member, same⟩ := List.Map.mem_map.mp included
      cases same
      rewrite [segment.read_pair (fun point index => point.get index) (fun point index => point.affine index)]
      change (path.first.sheetBox row).Contains segment.parameterEdge.1 ∧
        (path.first.sheetBox row).Contains segment.parameterEdge.2
      have inside := segment.parameter_endpoints_sheetBox
      rewrite [path.row_index member] at inside
      exact inside) selected
  rewrite [label]
  exact Box.contains_line endpoints.1 endpoints.2 unit

/-- Complete joined edges with distinct sheets over the same original occurrence cannot coincide.

Both actual joined segments retain their incoming row's separated source
boxes, including targets supplied by absorbed cyclic connectors. The
original packet labels identify those boxes at arbitrary unit parameters.
-/
theorem joined_ne_of_sheet_labels (polygon : Polygon path)
    {first last : Segment path × ((Canonical × Canonical) × (Canonical × Canonical))}
    (firstMember : first ∈ polygon.joinedReadings) (lastMember : last ∈ polygon.joinedReadings)
    (position : (cycle.source first.1.1).position = (cycle.source last.1.1).position)
    (different : (cycle.source first.1.1).sheet ≠ (cycle.source last.1.1).sheet)
    {firstTime lastTime : Fraction.Rational} (firstUnit : 0 ≤ firstTime ∧ firstTime ≤ 1)
    (lastUnit : 0 ≤ lastTime ∧ lastTime ≤ 1) :
    Affine.line first.2.1.1 (first.2.2.1 - first.2.1.1) firstTime ≠
      Affine.line last.2.1.1 (last.2.2.1 - last.2.1.1) lastTime :=
  (path.first.sheetBox_separated path.first position different).points_ne
    (polygon.joinedReadings_inside_sheetBox firstMember firstUnit)
    (polygon.joinedReadings_inside_sheetBox lastMember lastUnit)

/-- Distinct original packet rows over the same base occurrence have disjoint complete joined segments.

The retained source labels determine the packet row. Distinct rows at the
same base position therefore carry distinct original sheets, whose source
boxes separate both complete actual joined segments.
-/
theorem joined_ne_of_same_occurrence (polygon : Polygon path)
    {first last : Segment path × ((Canonical × Canonical) × (Canonical × Canonical))}
    (firstMember : first ∈ polygon.joinedReadings) (lastMember : last ∈ polygon.joinedReadings)
    (position : (cycle.source first.1.1).position = (cycle.source last.1.1).position)
    (different : first.1.1 ≠ last.1.1)
    {firstTime lastTime : Fraction.Rational} (firstUnit : 0 ≤ firstTime ∧ firstTime ≤ 1)
    (lastUnit : 0 ≤ lastTime ∧ lastTime ≤ 1) :
    Affine.line first.2.1.1 (first.2.2.1 - first.2.1.1) firstTime ≠
      Affine.line last.2.1.1 (last.2.2.1 - last.2.1.1) lastTime := by
  apply polygon.joined_ne_of_sheet_labels firstMember lastMember position ?_ firstUnit lastUnit
  intro sameSheet
  exact different (cycle.source_index_eq position sameSheet)

/-- The joined geometric spine retains each original bounded chord once and omits every cyclic connector.

Both finite indices remain those of the original packet and original chord
word. The order is the original packet-row order followed by the original
bounded chord positions inside each row.
-/
theorem joined_segments_chords (polygon : Polygon path) :
    polygon.joinedSegments =
      (List.ofFn fun index : Fin cycle.edges.length => index).flatMap
        (fun index => List.ofFn fun position : Fin path.chords.length => (index, some position)) := by
  rewrite [polygon.joinedSegments_eq, polygon.joined_rows_eq]
  let rows := List.ofFn fun index : Fin cycle.edges.length => index
  let block := fun index : Fin cycle.edges.length =>
    PathBoundary.joinMarked (fun segment : Segment path => segment.2.isNone)
      ((path.row index).map (fun segment =>
        (segment, segment.read (fun point row => (point.get row, point.affine row)))))
  have mapped : (rows.flatMap block).map Prod.fst = rows.flatMap (fun index => (block index).map Prod.fst) := by
    rewrite [List.Flatten.flatMap_eq, List.Flatten.map_flatten, List.Map.map_map]
    exact (List.Flatten.flatMap_eq rows (fun index => (block index).map Prod.fst)).symm
  exact mapped.trans (List.Flatten.flatMap_congr_direct _ _ rows
    (fun index _included => path.joined_row_labels index))

/-- Every actual joined bounded packet-row and chord label occurs exactly once in the original cached word.

Each original row retains its injective finite chord table. The original
packet-row component distinguishes labels in different retained blocks;
their ordered flattening therefore preserves distinct occurrences.
-/
theorem joinedSegments_nodup (polygon : Polygon path) : polygon.joinedSegments.Nodup := by
  rewrite [polygon.joined_segments_chords, List.Flatten.flatMap_eq, List.OfFn.Basic.map_ofFn]
  apply List.OfFn.Nodup.nodup_flatten_ofFn _
  · intro row
    apply List.OfFn.Nodup.nodup_ofFn_of_injective
    intro first last same
    exact Option.some.inj (congrArg Prod.snd same)
  · intro firstRow lastRow different first firstMember last lastMember same
    obtain ⟨firstPosition, firstEq⟩ := List.OfFn.Basic.mem_ofFn.mp firstMember
    obtain ⟨lastPosition, lastEq⟩ := List.OfFn.Basic.mem_ofFn.mp lastMember
    exact different (congrArg Prod.fst (firstEq.trans (same.trans lastEq.symm)))

/-- Every cached joined occurrence retains an actual original bounded chord position. -/
theorem joinedReadings_position (polygon : Polygon path)
    {entry : Segment path × ((Canonical × Canonical) × (Canonical × Canonical))}
    (member : entry ∈ polygon.joinedReadings) : ∃ position : Fin path.chords.length, entry.1.2 = some position := by
  have label := List.Map.mem_map_of_mem (f := Prod.fst) member
  rewrite [← polygon.joinedSegments_eq, polygon.joined_segments_chords] at label
  obtain ⟨_index, _included, positionMember⟩ := List.Flatten.mem_flatMap.mp label
  obtain ⟨position, same⟩ := List.OfFn.Basic.mem_ofFn.mp positionMember
  exact ⟨position, congrArg (fun segment : Segment path => segment.2) same.symm⟩

/-- An original joined chord label reads the identical cached occurrence at its same row-local bounded position.

Membership selects the original joined row, whose label table identifies
the actual bounded occurrence. Its same original chord index then recovers
both paired endpoint observations without selecting another reading.
-/
private theorem joinedReadings_row_at (polygon : Polygon path)
    {entry : Segment path × ((Canonical × Canonical) × (Canonical × Canonical))}
    (member : entry ∈ polygon.joinedReadings) (row : Fin cycle.edges.length) (rowEq : entry.1.1 = row)
    (position : Fin path.chords.length) (selected : entry.1.2 = some position) :
    let entries := PathBoundary.joinMarked (fun segment : Segment path => segment.2.isNone)
      ((path.row row).map (fun segment =>
        (segment, segment.read (fun point index => (point.get index, point.affine index)))))
    entry = entries[position.val]'((path.joined_row_length row).symm ▸ position.isLt) := by
  let entries := PathBoundary.joinMarked (fun segment : Segment path => segment.2.isNone)
    ((path.row row).map (fun segment =>
      (segment, segment.read (fun point index => (point.get index, point.affine index)))))
  have included : entry ∈ entries := by
    have original := member
    rewrite [polygon.joined_rows_eq] at original
    obtain ⟨originalRow, _included, original⟩ := List.Flatten.mem_flatMap.mp original
    have actualRow := PathBoundary.joinMarked_sources (fun segment : Segment path => segment.2.isNone)
      (fun segment _point => segment.1 = originalRow)
      ((path.row originalRow).map (fun segment =>
        (segment, segment.read (fun point index => (point.get index, point.affine index))))) (by
        intro reading present
        obtain ⟨segment, segmentMember, same⟩ := List.Map.mem_map.mp present
        cases same
        exact path.row_index segmentMember) original
    have sameRow : originalRow = row := actualRow.symm.trans rowEq
    cases sameRow
    exact original
  have count : entries.length = path.chords.length := path.joined_row_length row
  have labels := path.joined_row_labels row
  have indexed : entry ∈ List.ofFn (fun index : Fin entries.length => entries[index.val]'index.isLt) :=
    (List.OfFn.Basic.ofFn_getElem entries).symm ▸ included
  obtain ⟨index, actual⟩ := List.OfFn.Basic.mem_ofFn.mp indexed
  let original : Fin path.chords.length := Fin.cast count index
  have mappedBound : index.val < (entries.map Prod.fst).length :=
    (List.Map.length_map Prod.fst entries).symm ▸ index.isLt
  have tableBound : original.val <
      (List.ofFn fun position : Fin path.chords.length => (row, some position)).length :=
    (List.OfFn.Basic.length_ofFn (function := fun position : Fin path.chords.length =>
      (row, some position))).symm ▸ original.isLt
  have label : (entries[index.val]'index.isLt).1 = (row, some original) :=
    (List.Map.getElem_map Prod.fst entries index.val index.isLt mappedBound).symm.trans
      ((getElem_congr labels rfl mappedBound).trans (List.OfFn.Basic.getElem_ofFn _ original tableBound))
  have samePosition : original = position := Option.some.inj ((congrArg Prod.snd label).symm.trans
    ((congrArg (fun reading => reading.1.2) actual).trans selected))
  have sameValue : index.val = position.val := congrArg Fin.val samePosition
  exact actual.symm.trans (getElem_congr rfl sameValue index.isLt)

/-- Two actual cached joined readings with the same original bounded label are the same complete observation.

Both members read the same original row at its identical retained chord
position. Equality preserves both channels and both endpoint observations.
-/
theorem joinedReadings_label_eq (polygon : Polygon path)
    {first last : Segment path × ((Canonical × Canonical) × (Canonical × Canonical))}
    (firstMember : first ∈ polygon.joinedReadings) (lastMember : last ∈ polygon.joinedReadings)
    (same : first.1 = last.1) : first = last := by
  obtain ⟨position, selected⟩ := polygon.joinedReadings_position firstMember
  have firstAt := polygon.joinedReadings_row_at firstMember first.1.1 rfl position selected
  have lastAt := polygon.joinedReadings_row_at lastMember first.1.1 (congrArg Prod.fst same).symm position
    ((congrArg Prod.snd same).symm.trans selected)
  exact firstAt.trans lastAt.symm

/-- Consecutive original joined labels retain the identical paired endpoint in both cached channels.

Inside a row, the original indexed path supplies the common observation.
At its final chord, the exact next row's initial reading supplies that same
paired endpoint, including one-chord rows and the closing cyclic join.
-/
theorem joinedReadings_consecutive (polygon : Polygon path)
    {first last : Segment path × ((Canonical × Canonical) × (Canonical × Canonical))}
    (firstMember : first ∈ polygon.joinedReadings) (lastMember : last ∈ polygon.joinedReadings)
    (consecutive : first.1.Consecutive last.1) : first.2.2 = last.2.1 := by
  obtain ⟨firstPosition, lastPosition, firstSelected, lastSelected, sameRow | nextRow⟩ := consecutive
  · let entries := PathBoundary.joinMarked (fun segment : Segment path => segment.2.isNone)
      ((path.row first.1.1).map (fun segment =>
        (segment, segment.read (fun point index => (point.get index, point.affine index)))))
    have firstAt := polygon.joinedReadings_row_at firstMember first.1.1 rfl firstPosition firstSelected
    have lastAt := polygon.joinedReadings_row_at lastMember first.1.1 sameRow.1.symm lastPosition lastSelected
    have following : firstPosition.val + 1 < entries.length :=
      sameRow.2.symm ▸ (path.joined_row_length first.1.1).symm ▸ lastPosition.isLt
    have adjacent := (path.joined_row_endpoints first.1.1).get_adjacent firstPosition.val following
    have sameIndex := getElem_congr (Eq.refl entries) sameRow.2 following
    exact (congrArg (fun reading => reading.2.2) firstAt).trans
      (adjacent.trans ((congrArg (fun reading => reading.2.1) sameIndex).trans
        (congrArg (fun reading => reading.2.1) lastAt).symm))
  · have firstAt := polygon.joinedReadings_row_at firstMember first.1.1 rfl firstPosition firstSelected
    have lastAt := polygon.joinedReadings_row_at lastMember last.1.1 rfl lastPosition lastSelected
    have final := (path.joined_row_endpoints first.1.1).get_last
      ⟨firstPosition.val, (path.joined_row_length first.1.1).symm ▸ firstPosition.isLt⟩
      (nextRow.2.1.trans (path.joined_row_length first.1.1).symm)
    have initial := (path.joined_row_endpoints last.1.1).get_first
      ⟨lastPosition.val, (path.joined_row_length last.1.1).symm ▸ lastPosition.isLt⟩ nextRow.2.2
    exact ((congrArg (fun reading => reading.2.2) firstAt).trans final).trans
      ((congrArg (fun row => (path.first.get row, path.first.affine row)) nextRow.1.symm).trans
        ((congrArg (fun reading => reading.2.1) lastAt).trans initial).symm)

/-- Every actual joined affine segment remains in the original branch source box throughout its unit interval. -/
theorem joinedReadings_affine_inside (polygon : Polygon path)
    {entry : Segment path × ((Canonical × Canonical) × (Canonical × Canonical))}
    (member : entry ∈ polygon.joinedReadings) {time : Fraction.Rational} (unit : 0 ≤ time ∧ time ≤ 1) :
    (domains.val.bank.cell (faces.holes[hole.val]'hole.isLt).index).box.Contains
      (Affine.line entry.2.1.2 (entry.2.2.2 - entry.2.1.2) time) := by
  obtain ⟨position, positionEq⟩ := polygon.joinedReadings_position member
  let chord := path.chords[position.val]'position.isLt
  have included : chord ∈ path.chords := List.getElem_mem position.isLt
  have actual := polygon.joinedReadings_affine member
  unfold Segment.affineEdge at actual
  rewrite [Segment.read, positionEq] at actual
  change (entry.2.1.2, entry.2.2.2) = (chord.1.affine entry.1.1, chord.2.affine entry.1.1) at actual
  have first : entry.2.1.2 = chord.1.affine entry.1.1 := congrArg Prod.fst actual
  have last : entry.2.2.2 = chord.2.affine entry.1.1 := congrArg Prod.snd actual
  rewrite [first, last, chord.affine_point_eq]
  exact boundary.point_inside (cycle.source entry.1.1).position (path.parameter_inside chord included unit)

/-- Each joined target is the original bounded chord endpoint or the retained outgoing point of an actual seam.

A merged pair retains the marked original row and the exact paired middle
reading shared with its incoming chord. Both original endpoint observations
remain identified; no equality of their parent records is substituted.
-/
theorem joinedReadings_target (polygon : Polygon path)
    {entry : Segment path × ((Canonical × Canonical) × (Canonical × Canonical))}
    (member : entry ∈ polygon.joinedReadings) {position : Fin path.chords.length}
    (positionEq : entry.1.2 = some position) :
    entry.2.2 = ((path.chords[position.val]'position.isLt).2.get entry.1.1,
      (path.chords[position.val]'position.isLt).2.affine entry.1.1) ∨
      ∃ row : Fin cycle.edges.length,
        entry.2.2 = (path.first.get (overlaps.next row), path.first.affine (overlaps.next row)) ∧
          ((path.chords[position.val]'position.isLt).2.get entry.1.1,
            (path.chords[position.val]'position.isLt).2.affine entry.1.1) =
              (path.last.get row, path.last.affine row) := by
  rcases entry with ⟨⟨index, selected⟩, readings⟩
  cases positionEq
  rewrite [polygon.joinedReadings_eq, Segment.joinReadings] at member
  rcases PathBoundary.joinMarked_member _ _ member with
    original | ⟨before, first, second, after, equal, marked, same⟩
  · have target := polygon.paired_target original
    change readings.2 = ((path.chords[position.val]'position.isLt).2.get index,
      (path.chords[position.val]'position.isLt).2.affine index) at target
    exact Or.inl target
  · have firstMember : first ∈ Segment.pairedReadings polygon.segments polygon.readings := by
      rewrite [equal]
      exact List.Membership.mem_append.mpr (Or.inr (.head _))
    have secondMember : second ∈ Segment.pairedReadings polygon.segments polygon.readings := by
      rewrite [equal]
      exact List.Membership.mem_append.mpr (Or.inr (.tail _ (.head _)))
    have firstTarget := polygon.paired_target firstMember
    have sameLabel := congrArg Prod.fst same
    rewrite [← sameLabel] at firstTarget
    change first.2.2 = ((path.chords[position.val]'position.isLt).2.get index,
      (path.chords[position.val]'position.isLt).2.affine index) at firstTarget
    have connector : second.1.2 = none := by
      cases chosen : second.1.2 with
      | none => rfl
      | some position =>
          have impossible : second.1.2.isNone = true := marked
          rewrite [chosen] at impossible
          nomatch impossible
    have secondSource := polygon.paired_source secondMember
    have secondTarget := polygon.paired_target secondMember
    have adjacent := polygon.paired_closed.adjacent_word equal
    rcases second with ⟨⟨row, choice⟩, observed⟩
    change choice = none at connector
    cases connector
    change observed.1 = (path.last.get row, path.last.affine row) at secondSource
    change observed.2 = (path.first.get (overlaps.next row), path.first.affine (overlaps.next row)) at secondTarget
    exact Or.inr ⟨row, (congrArg (fun entry => entry.2.2) same).trans secondTarget,
      firstTarget.symm.trans (adjacent.trans secondSource)⟩

/-- Every joined segment stays close to the same original incoming program throughout its unit interval.

Both original chord endpoints use the retained positional request. A target
absorbed from the following seam adds its original paid endpoint error.
Convexity keeps the entire joined segment within four times that same
accuracy, including independent later readings of the original program.
-/
theorem joinedReadings_error_bound (polygon : Polygon path)
    {entry : Segment path × ((Canonical × Canonical) × (Canonical × Canonical))}
    (member : entry ∈ polygon.joinedReadings) {position : Fin path.chords.length}
    (positionEq : entry.1.2 = some position) {time : Fraction.Rational} (unit : 0 ≤ time ∧ time ≤ 1)
    {inside : 0 ≤ (path.chords[position.val]'position.isLt).parameter time ∧
      (path.chords[position.val]'position.isLt).parameter time ≤ 1}
    (readings : overlaps.At ((path.chords[position.val]'position.isLt).parameter time) inside)
    {readingStage : Nat} (later : path.sampling.stage ≤ readingStage) :
    Gaussian.Norm.Basic.normSq (Affine.line entry.2.1.1 (entry.2.2.1 - entry.2.1.1) time -
      (readings.overlap entry.1.1).input.sample readingStage) < 4 * path.sampling.accuracy := by
  let chord := path.chords[position.val]'position.isLt
  let reading := (readings.overlap entry.1.1).input.sample readingStage
  have included : chord ∈ path.chords := List.getElem_mem position.isLt
  have discrepancy := path.parameter_discrepancy chord included unit
  have firstClose := chord.1.close_reading path.sampling readings entry.1.1 later discrepancy.1
  have lastClose := chord.2.close_reading path.sampling readings entry.1.1 later discrepancy.2
  have weaken : path.sampling.accuracy ≤ 4 * path.sampling.accuracy :=
    (Fraction.Field.one_mul _).symm.trans_le
      (Arithmetic.mul_le_mul_of_nonneg_right_direct (show (1 : Fraction.Rational) ≤ 4 by decide)
        path.sampling.accuracy_positive.le)
  have source := polygon.joinedReadings_source member
  unfold Segment.parameterEdge Segment.affineEdge at source
  rewrite [Segment.read, positionEq, Segment.read, positionEq] at source
  have sourceEq : entry.2.1.1 = chord.1.get entry.1.1 := congrArg Prod.fst source
  have sourceBound : Gaussian.Norm.Basic.normSq (entry.2.1.1 - reading) < 4 * path.sampling.accuracy :=
    (congrArg (fun value => Gaussian.Norm.Basic.normSq (value - reading)) sourceEq).trans_lt
      (firstClose.trans_le weaken)
  have targetBound : Gaussian.Norm.Basic.normSq (entry.2.2.1 - reading) < 4 * path.sampling.accuracy := by
    rcases polygon.joinedReadings_target member positionEq with original | ⟨row, target, middle⟩
    · exact (congrArg (fun value => Gaussian.Norm.Basic.normSq (value - reading))
        (congrArg Prod.fst original)).trans_lt (lastClose.trans_le weaken)
    · have seam := (Gaussian.Norm.Bounds.normSq_sub_symm _ _).trans_lt
        ((path.seam_close_bound row).trans_le path.seamAccuracy_le)
      have middleEq : chord.2.get entry.1.1 = path.last.get row := congrArg Prod.fst middle
      rewrite [← middleEq] at seam
      have bound : Gaussian.Norm.Basic.normSq (path.first.get (overlaps.next row) - reading) <
          4 * path.sampling.accuracy := (Gaussian.Norm.Bounds.normSq_sub_le_via
        (path.first.get (overlaps.next row)) (chord.2.get entry.1.1) reading).trans_lt
          ((Arithmetic.mul_lt_mul_of_pos_left_direct (show (0 : Fraction.Rational) < 2 by decide)
            (Arithmetic.add_lt_add_direct seam lastClose)).trans_eq (by ring1))
      exact (congrArg (fun value => Gaussian.Norm.Basic.normSq (value - reading))
        (congrArg Prod.fst target)).trans_lt bound
  have translated : Affine.line entry.2.1.1 (entry.2.2.1 - entry.2.1.1) time - reading =
      Affine.line (entry.2.1.1 - reading) ((entry.2.2.1 - reading) - (entry.2.1.1 - reading)) time := by
    unfold Affine.line
    ring1
  exact (congrArg Gaussian.Norm.Basic.normSq translated).trans_lt
    (Affine.Segment.normSq_line_lt_of_endpoint_bounds _ _ sourceBound targetBound unit)

/-- The joined geometric word has exactly the packet length times its same retained dyadic chord count. -/
theorem joinedSegments_length (polygon : Polygon path) :
    polygon.joinedSegments.length = cycle.edges.length * 2 ^ path.sampling.depth := by
  have count := List.Flatten.flatMap_length_of_constant
    (List.ofFn fun index : Fin cycle.edges.length => index)
    (fun index => List.ofFn fun position : Fin path.chords.length => (index, some position)) path.chords.length
    (fun _index _included => List.OfFn.Basic.length_ofFn)
  have rows := List.OfFn.Basic.length_ofFn (function := fun index : Fin cycle.edges.length => index)
  have total := count.trans (congrArg (fun value => value * path.chords.length) rows)
  exact (congrArg List.length polygon.joined_segments_chords).trans
    (total.trans (congrArg (fun value => cycle.edges.length * value) path.length))

/-- The paired joined cache retains exactly the complete original chord-occurrence count. -/
theorem joinedReadings_length (polygon : Polygon path) :
    polygon.joinedReadings.length = cycle.edges.length * 2 ^ path.sampling.depth :=
  (List.Map.length_map Prod.fst polygon.joinedReadings).symm.trans
    ((congrArg List.length polygon.joinedSegments_eq).symm.trans polygon.joinedSegments_length)

/-- The retained joined cache has at least four original bounded occurrences.

The first-return packet has at least four edges. Its displayed dyadic
subdivision retains at least one chord per original edge, and the same
cached length identity transports that product bound to the joined word.
-/
theorem joinedReadings_length_ge_four (polygon : Polygon path) : 4 ≤ polygon.joinedReadings.length := by
  have scaled := Nat.mul_le_mul_left cycle.edges.length
    (Nat.pow_pos (by decide : 0 < 2) : 0 < 2 ^ path.sampling.depth)
  rewrite [Nat.mul_one] at scaled
  exact cycle.length_ge_four.trans (scaled.trans_eq polygon.joinedReadings_length.symm)

/-- The original paired joined cache has a strictly positive finite occurrence count. -/
theorem joinedReadings_pos (polygon : Polygon path) : 0 < polygon.joinedReadings.length := by
  rewrite [polygon.joinedReadings_length]
  exact Nat.mul_pos (Nat.lt_of_lt_of_le (by decide : 0 < 4) cycle.length_ge_four)
    (Nat.pow_pos (by decide : 0 < 2))

/-- A stored common forward direction at every original bounded joined corner.

The incoming occurrence is the actual cyclic predecessor in the paired
cache. Each direction retains the preceding source and both endpoints of
the current parameter edge, with strictly positive incident projections.
-/
abbrev CornerDirections (polygon : Polygon path) : Type 1 :=
  DependentVector fun index : Fin polygon.joinedReadings.length =>
    let previous := Predecessor.cyclicPredecessor polygon.joinedReadings_pos index
    let incoming := polygon.joinedReadings[previous.val]'previous.isLt
    let outgoing := polygon.joinedReadings[index.val]'index.isLt
    Affine.Segment.ForwardDirection incoming.2.1.1 outgoing.2.1.1 outgoing.2.2.1

/-- The cached joined parameter edge bank retains every original chord occurrence exactly once. -/
theorem joinedParameterEdges_length (polygon : Polygon path) :
    polygon.joinedParameterEdges.length = cycle.edges.length * 2 ^ path.sampling.depth :=
  (congrArg List.length polygon.joinedParameterEdges_eq).trans
    ((List.Map.length_map _ _).trans polygon.joinedReadings_length)

/-- The synchronized joined affine bank retains that same exact original chord-occurrence count. -/
theorem joinedAffineEdges_length (polygon : Polygon path) :
    polygon.joinedAffineEdges.length = cycle.edges.length * 2 ^ path.sampling.depth :=
  (congrArg List.length polygon.joinedAffineEdges_eq).trans
    ((List.Map.length_map _ _).trans polygon.joinedReadings_length)

/-- The complete retained segment count is the original packet length times the dyadic count plus its connectors. -/
theorem segments_length (polygon : Polygon path) :
    polygon.segments.length = cycle.edges.length * (2 ^ path.sampling.depth + 1) := by
  rewrite [polygon.segments_eq]
  have count := List.Flatten.flatMap_length_of_constant
    (List.ofFn fun index : Fin cycle.edges.length => index) path.row (path.chords.length + 1)
    (fun index _ => path.row_length index)
  rewrite [List.OfFn.Basic.length_ofFn, path.length] at count
  exact count

/-- The same retained parameter edge bank covers every original chord and cyclic connector exactly once. -/
theorem parameterEdges_length (polygon : Polygon path) :
    polygon.parameterEdges.length = cycle.edges.length * (2 ^ path.sampling.depth + 1) :=
  (congrArg List.length polygon.parameterEdges_eq).trans
    ((List.Map.length_map _ _).trans polygon.segments_length)

/-- The same retained affine edge bank has the identical complete original occurrence count. -/
theorem affineEdges_length (polygon : Polygon path) :
    polygon.affineEdges.length = cycle.edges.length * (2 ^ path.sampling.depth + 1) :=
  (congrArg List.length polygon.affineEdges_eq).trans
    ((List.Map.length_map _ _).trans polygon.segments_length)

/-- The retained parameter vertex word recovers the identical complete original edge spine. -/
theorem parameter_word (polygon : Polygon path) :
    Rational.Polygon.Chain.edges (path.first.get polygon.firstIndex) polygon.parameterVertices =
      polygon.parameterEdges := by
  rewrite [polygon.parameterVertices_eq]
  exact Rational.Polygon.Chain.edges_of_path polygon.parameter_closed

/-- The retained affine vertex word recovers the identical complete original edge spine. -/
theorem affine_word (polygon : Polygon path) :
    Rational.Polygon.Chain.edges (path.first.affine polygon.firstIndex) polygon.affineVertices =
      polygon.affineEdges := by
  rewrite [polygon.affineVertices_eq]
  exact Rational.Polygon.Chain.edges_of_path polygon.affine_closed

/-- The complete retained parameter vertex word returns to its identical original cached starting reading. -/
theorem parameter_terminal (polygon : Polygon path) :
    Rational.Polygon.Chain.terminal (path.first.get polygon.firstIndex) polygon.parameterVertices =
      path.first.get polygon.firstIndex := by
  rewrite [polygon.parameterVertices_eq]
  exact Rational.Polygon.Chain.terminal_of_path polygon.parameter_closed

/-- The complete retained affine vertex word returns to its identical original cached starting reading. -/
theorem affine_terminal (polygon : Polygon path) :
    Rational.Polygon.Chain.terminal (path.first.affine polygon.firstIndex) polygon.affineVertices =
      path.first.affine polygon.firstIndex := by
  rewrite [polygon.affineVertices_eq]
  exact Rational.Polygon.Chain.terminal_of_path polygon.affine_closed

/-- The joined parameter target word returns to its same original cached starting observation. -/
theorem joined_parameter_terminal (polygon : Polygon path) :
    Rational.Polygon.Chain.terminal (path.first.get polygon.firstIndex) polygon.joinedParameterVertices =
      path.first.get polygon.firstIndex := by
  rewrite [polygon.joinedParameterVertices_eq]
  exact Rational.Polygon.Chain.terminal_of_path polygon.joined_parameter_closed

/-- Every original paired parameter segment retains its same whole-edge quarter-floor. -/
private theorem paired_lower (polygon : Polygon path)
    {entry : Segment path × ((Canonical × Canonical) × (Canonical × Canonical))}
    (member : entry ∈ Segment.pairedReadings polygon.segments polygon.readings)
    {time : Fraction.Rational} (unit : 0 ≤ time ∧ time ≤ 1) :
    overlaps.parameters.lower / 4 ≤
      Gaussian.Norm.Basic.normSq (Affine.line entry.2.1.1 (entry.2.2.1 - entry.2.1.1) time) := by
  rewrite [polygon.readings_eq, Segment.pairedReadings_eq] at member
  obtain ⟨segment, _included, same⟩ := List.Map.mem_map.mp member
  cases same
  rewrite [segment.read_pair (fun point index => point.get index) (fun point index => point.affine index)]
  exact segment.lower unit

/-- Joining the actual cached paired observations preserves their original coordinate index sum.

Every consumed consecutive pair shares its original middle vertex. The
same retained floor and sampling accuracy pay the quantitative coordinate
comparison, and the ordered fold keeps every unchanged tail in place.
-/
private theorem joined_parameter_chain_winding (polygon : Polygon path) :
    Winding.Polygon.Basic.chainRaw coordinatePolynomial (path.first.get polygon.firstIndex)
      polygon.joinedParameterVertices =
        Winding.Polygon.Basic.chainRaw coordinatePolynomial (path.first.get polygon.firstIndex)
          polygon.parameterVertices := by
  let weight := fun entry : Segment path × ((Canonical × Canonical) × (Canonical × Canonical)) =>
    (Dense.Gaussian.Path.Segment.segment coordinatePolynomial entry.2.1.1 entry.2.2.1).doubledWinding
  let word := Segment.pairedReadings polygon.segments polygon.readings
  have paid : path.sampling.accuracy ≤ (overlaps.parameters.lower / 4) / 2 :=
    (Fraction.Order.Field.le_div_iff_pos (show (0 : Fraction.Rational) < 2 by decide)).mpr
      ((show path.sampling.accuracy * 2 = 2 * path.sampling.accuracy by ring1).trans_le
        ((Arithmetic.mul_le_mul_of_nonneg_right_direct
          (show (2 : Fraction.Rational) ≤ 4 by decide) path.sampling.accuracy_positive.le).trans
            path.sampling.join_paid))
  have pairs : ∀ before first second after, word = before ++ first :: second :: after →
      second.1.2.isNone = true → ∀ accumulator : Int,
        weight (first.1, (first.2.1, second.2.2)) + accumulator =
          weight first + (weight second + accumulator) := by
    intro before first second after same _selected accumulator
    have firstMember : first ∈ word := by
      rewrite [same]
      exact List.Membership.mem_append.mpr (Or.inr (.head _))
    have secondMember : second ∈ word := by
      rewrite [same]
      exact List.Membership.mem_append.mpr (Or.inr (.tail _ (.head _)))
    have adjacent := congrArg Prod.fst (polygon.paired_closed.adjacent_word same)
    have close : Gaussian.Norm.Basic.normSq (first.2.2.1 - second.2.2.1) ≤
        (overlaps.parameters.lower / 4) / 2 := by
      rewrite [adjacent]
      exact (polygon.paired_close secondMember).le.trans paid
    have localJoin := Winding.Polygon.Coordinate.segment_join_of_close
      first.2.1.1 first.2.2.1 second.2.2.1 (overlaps.parameters.lower / 4)
      (Fraction.Order.Field.div_pos_direct overlaps.parameters.positive (by decide))
      (fun _time unit => polygon.paired_lower firstMember unit)
      (fun _time unit => by
        rewrite [adjacent]
        exact polygon.paired_lower secondMember unit) close
    have secondReading := congrArg (fun point : Canonical =>
      (Dense.Gaussian.Path.Segment.segment coordinatePolynomial point second.2.2.1).doubledWinding) adjacent
    have sameWeight : weight (first.1, (first.2.1, second.2.2)) = weight first + weight second :=
      localJoin.trans (congrArg (fun value : Int => weight first + value) secondReading)
    exact (congrArg (fun value : Int => value + accumulator) sameWeight).trans (Int.Arithmetic.add_assoc _ _ _)
  have sumFold (entries : List (Segment path × ((Canonical × Canonical) × (Canonical × Canonical)))) :
      (entries.map weight).sum = entries.foldr (fun entry value => weight entry + value) 0 :=
    List.Fold.foldr_map weight (fun first second : Int => first + second) entries 0
  have sameSum : (polygon.joinedReadings.map weight).sum = (word.map weight).sum := by
    rewrite [polygon.joinedReadings_eq, Segment.joinReadings]
    exact (sumFold _).trans ((PathBoundary.joinMarked_foldr
      (fun segment : Segment path => segment.2.isNone) (fun entry value => weight entry + value)
      word pairs 0).trans (sumFold _).symm)
  have originalVertices : polygon.parameterVertices = word.map (fun entry => entry.2.2.1) := by
    rewrite [polygon.parameterVertices_eq, polygon.parameterEdges_eq]
    change (polygon.segments.map (fun segment => segment.parameterEdge)).map Prod.snd =
      (Segment.pairedReadings polygon.segments polygon.readings).map (fun entry => entry.2.2.1)
    rewrite [polygon.readings_eq, Segment.pairedReadings_eq, List.Map.map_map, List.Map.map_map]
    exact List.Map.map_congr_left (fun segment _included =>
      (congrArg (fun value => value.2.1)
        (segment.read_pair (fun point index => point.get index) (fun point index => point.affine index))).symm)
  have joinedVertices : polygon.joinedParameterVertices = polygon.joinedReadings.map (fun entry => entry.2.2.1) := by
    rewrite [polygon.joinedParameterVertices_eq, polygon.joinedParameterEdges_eq, List.Map.map_map]
    rfl
  have originalSum := Winding.Polygon.Basic.chainRaw_eq_pathSum coordinatePolynomial polygon.paired_closed Prod.fst
  have joinedSum := Winding.Polygon.Basic.chainRaw_eq_pathSum coordinatePolynomial polygon.joined_closed Prod.fst
  rewrite [← originalVertices] at originalSum
  rewrite [← joinedVertices] at joinedSum
  exact joinedSum.trans (sameSum.trans originalSum.symm)

/-- The actual joined parameter polygon preserves the raw coordinate winding of its original retained polygon.

Both words return to the same nonzero cached anchor. Their extra stationary
closing edges contribute zero, and each absorbed connector preserves the
same ordered coordinate index sum without a supplied winding comparison.
-/
theorem joined_parameter_winding_eq (polygon : Polygon path) :
    Winding.Polygon.Basic.closedRaw coordinatePolynomial (path.first.get polygon.firstIndex)
      polygon.joinedParameterVertices =
        Winding.Polygon.Basic.closedRaw coordinatePolynomial (path.first.get polygon.firstIndex)
          polygon.parameterVertices := by
  have baseNonzero : coordinatePolynomial.eval (path.first.get polygon.firstIndex) ≠ 0 := by
    rewrite [coordinatePolynomial_eval]
    intro zero
    have positive := overlaps.parameters.positive.trans_le (path.first.lower polygon.firstIndex)
    rewrite [zero, Gaussian.Norm.Basic.normSq_zero] at positive
    exact (by decide : ¬(0 : Fraction.Rational) < 0) positive
  exact (Winding.Polygon.Stationary.closedRaw_eq_chainRaw coordinatePolynomial _ _
    polygon.joined_parameter_terminal baseNonzero).trans
      (polygon.joined_parameter_chain_winding.trans
        (Winding.Polygon.Stationary.closedRaw_eq_chainRaw coordinatePolynomial _ _
          polygon.parameter_terminal baseNonzero).symm)

/-- Every original retained parameter edge keeps the same positive quadrance floor throughout its complete interval. -/
theorem parameter_lower (polygon : Polygon path) {edge : Canonical × Canonical}
    (member : edge ∈ polygon.parameterEdges) {time : Fraction.Rational} (unit : 0 ≤ time ∧ time ≤ 1) :
    overlaps.parameters.lower / 4 ≤ Gaussian.Norm.Basic.normSq (Affine.line edge.1 (edge.2 - edge.1) time) := by
  rewrite [polygon.parameterEdges_eq] at member
  obtain ⟨segment, _included, same⟩ := List.Map.mem_map.mp member
  cases same
  exact segment.lower unit

/-- Every complete original parameter polygon edge stays in the same outer branch cap. -/
theorem parameter_inside (polygon : Polygon path) {edge : Canonical × Canonical}
    (member : edge ∈ polygon.parameterEdges) {time : Fraction.Rational} (unit : 0 ≤ time ∧ time ≤ 1) :
    overlaps.cap.box.Contains (Affine.line edge.1 (edge.2 - edge.1) time) := by
  rewrite [polygon.parameterEdges_eq] at member
  obtain ⟨segment, _included, same⟩ := List.Map.mem_map.mp member
  cases same
  exact segment.inside unit

/-- Every complete original parameter polygon edge excludes the entire same retained inner cap. -/
theorem parameter_outside_innerCap (polygon : Polygon path) {edge : Canonical × Canonical}
    (member : edge ∈ polygon.parameterEdges) (inner : InnerCap overlaps)
    {time : Fraction.Rational} (unit : 0 ≤ time ∧ time ≤ 1) :
    ¬inner.val.box.Contains (Affine.line edge.1 (edge.2 - edge.1) time) := by
  rewrite [polygon.parameterEdges_eq] at member
  obtain ⟨segment, _included, same⟩ := List.Map.mem_map.mp member
  cases same
  exact segment.outside_innerCap inner unit

/-- The explicitly closed parameter word retains the same quarter-floor on its final stationary edge too. -/
theorem closed_lower (polygon : Polygon path) {edge : Canonical × Canonical}
    (member : edge ∈ Rational.Polygon.Chain.edges (path.first.get polygon.firstIndex)
      (polygon.parameterVertices ++ [path.first.get polygon.firstIndex]))
    {time : Fraction.Rational} (unit : 0 ≤ time ∧ time ≤ 1) :
    overlaps.parameters.lower / 4 ≤ Gaussian.Norm.Basic.normSq (Affine.line edge.1 (edge.2 - edge.1) time) := by
  rewrite [Rational.Polygon.Chain.edges_append, polygon.parameter_word, polygon.parameter_terminal] at member
  rcases List.Membership.mem_append.mp member with original | closing
  · exact polygon.parameter_lower original unit
  · have same := List.Membership.mem_singleton.mp closing
    cases same
    rewrite [Affine.Segment.line_self]
    exact ((Arithmetic.mul_le_mul_of_nonneg_left_direct
      (show (4 : Fraction.Rational)⁻¹ ≤ 1 by decide) overlaps.parameters.positive.le).trans_eq
        (Fraction.Field.mul_one_direct _)).trans (path.first.lower polygon.firstIndex)

/-- The joined word's stationary closing edge retains its same original positive quarter-floor. -/
theorem joined_closed_lower (polygon : Polygon path) {edge : Canonical × Canonical}
    (member : edge ∈ Rational.Polygon.Chain.edges (path.first.get polygon.firstIndex)
      (polygon.joinedParameterVertices ++ [path.first.get polygon.firstIndex]))
    {time : Fraction.Rational} (unit : 0 ≤ time ∧ time ≤ 1) :
    overlaps.parameters.lower / 4 ≤ Gaussian.Norm.Basic.normSq (Affine.line edge.1 (edge.2 - edge.1) time) := by
  rewrite [Rational.Polygon.Chain.edges_append, polygon.joined_parameter_word,
    polygon.joined_parameter_terminal] at member
  rcases List.Membership.mem_append.mp member with original | closing
  · exact polygon.joined_parameter_lower original unit
  · have same := List.Membership.mem_singleton.mp closing
    cases same
    rewrite [Affine.Segment.line_self]
    exact ((Arithmetic.mul_le_mul_of_nonneg_left_direct
      (show (4 : Fraction.Rational)⁻¹ ≤ 1 by decide) overlaps.parameters.positive.le).trans_eq
        (Fraction.Field.mul_one_direct _)).trans (path.first.lower polygon.firstIndex)

/-- Compute the joined parameter word's closed phase from its same retained geometric edges.

The actual joined target bank and its extra stationary closure supply the
finite phase family. Every clearance reads the same original positive
quarter-floor, retained outside the edge-producing function.
-/
def joinedPhase (polygon : Polygon path) :
    ClosedPhaseFormula coordinatePolynomial (path.first.get polygon.firstIndex) polygon.joinedParameterVertices :=
  let floor := overlaps.parameters.lower / 4
  ChainPhaseFormula.ofEdges coordinatePolynomial (path.first.get polygon.firstIndex)
    (polygon.joinedParameterVertices ++ [path.first.get polygon.firstIndex])
    (fun edge member =>
      { bound := floor
        positive := Fraction.Order.Field.div_pos_direct overlaps.parameters.positive (by decide)
        lower := by
          intro time unit
          have lower := polygon.joined_closed_lower member unit
          simpa only [-eq_self, -iff_self, Dense.Gaussian.Path.Components.eval_pathReal,
            Dense.Gaussian.Path.Components.eval_pathImag, coordinatePolynomial_eval,
            Gaussian.Norm.Basic.normSq] using lower })

/-- Normalize the actual joined parameter polygon using its internally constructed closed phase. -/
def joinedNormalize (polygon : Polygon path) :
    Winding.Polygon.Normalized coordinatePolynomial
      (path.first.get polygon.firstIndex) polygon.joinedParameterVertices :=
  Winding.Polygon.Normalized.ofPhaseFormula _ _ _ polygon.joinedPhase

/-- Compute the finite closed phase telescope of the same retained actual parameter polygon.

The positive quadrance floor is retained outside the original edge family.
Each actual directed edge, including the final stationary closure, supplies
its own coordinate clearance from the same already certified geometry.
-/
def phase (polygon : Polygon path) :
    ClosedPhaseFormula Dense.Gaussian.Monomial.Coordinate.coordinatePolynomial
      (path.first.get polygon.firstIndex) polygon.parameterVertices :=
  let floor := overlaps.parameters.lower / 4
  ChainPhaseFormula.ofEdges Dense.Gaussian.Monomial.Coordinate.coordinatePolynomial
    (path.first.get polygon.firstIndex) (polygon.parameterVertices ++ [path.first.get polygon.firstIndex])
    (fun edge member =>
      { bound := floor
        positive := Fraction.Order.Field.div_pos_direct overlaps.parameters.positive (by decide)
        lower := by
          intro time inside
          have lower := polygon.closed_lower member inside
          simpa only [-eq_self, -iff_self, Dense.Gaussian.Path.Components.eval_pathReal,
            Dense.Gaussian.Path.Components.eval_pathImag, Dense.Gaussian.Monomial.Coordinate.coordinatePolynomial_eval,
            Gaussian.Norm.Basic.normSq] using lower })

/-- Compute the same actual closed parameter polygon's integer winding from its own finite phase telescope. -/
def normalize (polygon : Polygon path) :
    Winding.Polygon.Normalized Dense.Gaussian.Monomial.Coordinate.coordinatePolynomial
      (path.first.get polygon.firstIndex) polygon.parameterVertices :=
  Winding.Polygon.Normalized.ofPhaseFormula _ _ _ polygon.phase

/-- Every positive coordinate power scales the raw winding of the same actual complete retained parameter polygon.

Its original positive edge floor constructs every finite multiplication
certificate internally, preserving all original chord and connector
occurrences. No product or winding certificate is supplied by the caller.
-/
theorem power_winding (polygon : Polygon path) (exponent : Nat) :
    Winding.Polygon.Basic.closedRaw (Dense.Gaussian.Power.Coordinate.coordinatePositivePower exponent)
      (path.first.get polygon.firstIndex) polygon.parameterVertices =
        ((exponent + 1 : Nat) : Int) *
          Winding.Polygon.Basic.closedRaw Dense.Gaussian.Monomial.Coordinate.coordinatePolynomial
            (path.first.get polygon.firstIndex) polygon.parameterVertices :=
  Winding.Polygon.Power.closedRaw_coordinatePositivePower _ _ exponent
    (Winding.Polygon.Power.ClosedPositivePowerFormula.ofEdges _ _ (overlaps.parameters.lower / 4)
      (Fraction.Order.Field.div_pos_direct overlaps.parameters.positive (by decide))
      (fun _edge member _time inside => polygon.closed_lower member inside) exponent)

/-- Equal original cached labels identify their same bounded joined-word positions. -/
private theorem joined_index_eq_of_label_eq (polygon : Polygon path)
    (first last : Fin polygon.joinedReadings.length)
    (equal : (polygon.joinedReadings[first.val]'first.isLt).1 =
      (polygon.joinedReadings[last.val]'last.isLt).1) : first = last := by
  let labels := polygon.joinedReadings.map Prod.fst
  have distinct : labels.Nodup :=
    Eq.mp (congrArg (fun values => values.Nodup) polygon.joinedSegments_eq) polygon.joinedSegments_nodup
  have bounded (index : Fin polygon.joinedReadings.length) : index.val < labels.length :=
    index.isLt.trans_eq (List.Map.length_map Prod.fst polygon.joinedReadings).symm
  have firstReading := List.Map.getElem_map Prod.fst polygon.joinedReadings first.val first.isLt (bounded first)
  have lastReading := List.Map.getElem_map Prod.fst polygon.joinedReadings last.val last.isLt (bounded last)
  exact Fin.ext (List.Nodup.getElem_index_injective distinct (bounded first) (bounded last)
    (firstReading.trans (equal.trans lastReading.symm)))

/-- Embeddedness separates the original source coordinates of distinct bounded joined edges.

At two zero parameters the complete intersection theorem can only identify
the original labels. The cached label word is duplicate-free, so that same
label equality identifies its retained bounded positions.
-/
theorem joined_source_injective (polygon : Polygon path) (embedded : polygon.Embedded)
    (first last : Fin polygon.joinedReadings.length)
    (equal : (polygon.joinedReadings[first.val]'first.isLt).2.1.1 =
      (polygon.joinedReadings[last.val]'last.isLt).2.1.1) : first = last := by
  let firstEntry := polygon.joinedReadings[first.val]'first.isLt
  let lastEntry := polygon.joinedReadings[last.val]'last.isLt
  have same : Affine.line firstEntry.2.1.1 (firstEntry.2.2.1 - firstEntry.2.1.1) 0 =
      Affine.line lastEntry.2.1.1 (lastEntry.2.2.1 - lastEntry.2.1.1) 0 :=
    (Affine.line_zero _ _).trans (equal.trans (Affine.line_zero _ _).symm)
  have cases := (embedded.2 _ _ (List.getElem_mem first.isLt) (List.getElem_mem last.isLt) 0 0
    (by decide) (by decide)).mp same
  rcases cases with ⟨labels, _times⟩ | ⟨_next, impossible, _last⟩ | ⟨_previous, _first, impossible⟩
  · exact joined_index_eq_of_label_eq polygon first last labels
  · exact (Fraction.Field.zero_ne_one impossible).elim
  · exact (Fraction.Field.zero_ne_one impossible).elim

/-- Distinct nonneighboring original joined edges have disjoint complete parameter segments.

The original embeddedness law fixes every possible meeting parameter.
Endpoint meetings recover the same cyclic successor through the retained
paired closure; source-coordinate injectivity then identifies that actual
neighboring index, in either traversal order.
-/
private theorem nonneighbors_disjoint (polygon : Polygon path) (embedded : polygon.Embedded)
    (first last : Fin polygon.joinedReadings.length) (different : first ≠ last)
    (notNext : Successor.cyclicSuccessor polygon.joinedReadings_pos first ≠ last)
    (notPrevious : Successor.cyclicSuccessor polygon.joinedReadings_pos last ≠ first)
    {firstTime lastTime : Fraction.Rational}
    (firstUnit : 0 ≤ firstTime ∧ firstTime ≤ 1) (lastUnit : 0 ≤ lastTime ∧ lastTime ≤ 1) :
    Affine.line (polygon.joinedReadings[first.val]'first.isLt).2.1.1
        ((polygon.joinedReadings[first.val]'first.isLt).2.2.1 -
          (polygon.joinedReadings[first.val]'first.isLt).2.1.1) firstTime ≠
      Affine.line (polygon.joinedReadings[last.val]'last.isLt).2.1.1
        ((polygon.joinedReadings[last.val]'last.isLt).2.2.1 -
          (polygon.joinedReadings[last.val]'last.isLt).2.1.1) lastTime := by
  intro same
  have cases := (embedded.2 _ _ (List.getElem_mem first.isLt) (List.getElem_mem last.isLt)
    firstTime lastTime firstUnit lastUnit).mp same
  rcases cases with ⟨labels, _times⟩ | ⟨_next, rfl, rfl⟩ | ⟨_previous, rfl, rfl⟩
  · exact different (joined_index_eq_of_label_eq polygon first last labels)
  · have joined := congrArg Prod.fst (polygon.joined_closed.cyclic_get polygon.joinedReadings_pos first)
    have sources := joined.symm.trans ((Affine.line_one _ _).symm.trans (same.trans (Affine.line_zero _ _)))
    exact notNext (joined_source_injective polygon embedded
      (Successor.cyclicSuccessor polygon.joinedReadings_pos first) last sources)
  · have joined := congrArg Prod.fst (polygon.joined_closed.cyclic_get polygon.joinedReadings_pos last)
    have sources := joined.symm.trans ((Affine.line_one _ _).symm.trans (same.symm.trans (Affine.line_zero _ _)))
    exact notPrevious (joined_source_injective polygon embedded
      (Successor.cyclicSuccessor polygon.joinedReadings_pos last) first sources)

open Purelib.Data.Fin.Product

/-- One positive squared-distance floor pays every nonneighboring pair of retained polygon edges.

The original bounded positions determine adjacency through their actual
cyclic successor. Both independent unit parameters read the same cached
source and target observations. By default these are the original cached
joined readings; another realization retains the same polygon and bounded
cyclic positions while displaying its own endpoints.
-/
abbrev NonneighborClearance (polygon : Polygon path)
    (sources : Fin polygon.joinedReadings.length → Canonical :=
      fun index => (polygon.joinedReadings[index.val]'index.isLt).2.1.1)
    (targets : Fin polygon.joinedReadings.length → Canonical :=
      fun index => (polygon.joinedReadings[index.val]'index.isLt).2.2.1) : Type :=
  {bound : Fraction.Rational // 0 < bound ∧
    ∀ (first last : Fin polygon.joinedReadings.length),
      (first ≠ last ∧ Successor.cyclicSuccessor polygon.joinedReadings_pos first ≠ last ∧
        Successor.cyclicSuccessor polygon.joinedReadings_pos last ≠ first) →
      ∀ (firstTime lastTime : Fraction.Rational),
        (0 ≤ firstTime ∧ firstTime ≤ 1) → (0 ≤ lastTime ∧ lastTime ≤ 1) →
        bound ≤ Gaussian.Norm.Basic.normSq
          (Affine.line (sources first) (targets first - sources first) firstTime -
            Affine.line (sources last) (targets last - sources last) lastTime)}

/-- A retained pair's positive floor is required only when its original bounded edges are nonneighbors. -/
private abbrev PairClearance (polygon : Polygon path) (first last : Fin polygon.joinedReadings.length) : Type :=
  {bound : Fraction.Rational // 0 < bound ∧
    ∀ (_ : first ≠ last ∧ Successor.cyclicSuccessor polygon.joinedReadings_pos first ≠ last ∧
      Successor.cyclicSuccessor polygon.joinedReadings_pos last ≠ first),
    ∀ (firstTime lastTime : Fraction.Rational),
      (0 ≤ firstTime ∧ firstTime ≤ 1) → (0 ≤ lastTime ∧ lastTime ≤ 1) →
      bound ≤ Gaussian.Norm.Basic.normSq
        (Affine.line (polygon.joinedReadings[first.val]'first.isLt).2.1.1
            ((polygon.joinedReadings[first.val]'first.isLt).2.2.1 -
              (polygon.joinedReadings[first.val]'first.isLt).2.1.1) firstTime -
          Affine.line (polygon.joinedReadings[last.val]'last.isLt).2.1.1
            ((polygon.joinedReadings[last.val]'last.isLt).2.2.1 -
              (polygon.joinedReadings[last.val]'last.isLt).2.1.1) lastTime)}

/-- Compute a common positive clearance from the original cached polygon and its actual embeddedness.

One retained count serves the complete ordered pair enumeration. Every
nonneighbor computes its certified segment separation once; other entries
retain an unused positive floor. Their finite minimum pays all original
pairs without rebuilding the polygon, directions or observation channels.
-/
def nonneighborClearance (polygon : Polygon path) (directions : polygon.CornerDirections)
    (embedded : polygon.Embedded) : NonneighborClearance polygon := by
  let entries := polygon.joinedReadings
  let count := entries.length
  have countPositive : 0 < count := polygon.joinedReadings_pos
  let entry (index : Fin (count * count)) : PairClearance polygon
      (Code.first countPositive index) (Code.second countPositive index) := by
    let first := Code.first countPositive index
    let last := Code.second countPositive index
    if nonneighbors : first ≠ last ∧ Successor.cyclicSuccessor countPositive first ≠ last ∧
        Successor.cyclicSuccessor countPositive last ≠ first then
      let firstReading := entries[first.val]'first.isLt
      let lastReading := entries[last.val]'last.isLt
      have firstNonzero : firstReading.2.2.1 - firstReading.2.1.1 ≠ 0 := by
        intro zero
        have positive := (directions.get first).property.2
        change 0 < (firstReading.2.2.1 - firstReading.2.1.1).re * (directions.get first).val.re +
          (firstReading.2.2.1 - firstReading.2.1.1).im * (directions.get first).val.im at positive
        have zeroProjection := congrArg (fun step : Canonical =>
          step.re * (directions.get first).val.re + step.im * (directions.get first).val.im) zero
        have zeroReading : (0 : Canonical).re * (directions.get first).val.re +
            (0 : Canonical).im * (directions.get first).val.im = 0 := by
          simp only [Gaussian.Basic.zero_re, Gaussian.Basic.zero_im]
          ring1
        exact (by decide : ¬(0 : Fraction.Rational) < 0) (positive.trans_eq (zeroProjection.trans zeroReading))
      let separated := Affine.Segment.separation firstReading.2.1.1 firstReading.2.2.1
        lastReading.2.1.1 lastReading.2.2.1 firstNonzero (fun firstTime lastTime firstUnit lastUnit =>
          polygon.nonneighbors_disjoint embedded first last nonneighbors.1 nonneighbors.2.1 nonneighbors.2.2
            (firstTime := firstTime) (lastTime := lastTime) firstUnit lastUnit)
      exact ⟨separated.val, separated.property.1, fun _ => separated.property.2⟩
    else
      exact ⟨1, by decide, fun hypotheses => (nonneighbors hypotheses).elim⟩
  let requests := List.ofFn fun index => (entry index).val
  let minimum := Rat.List.Minimum.positiveMinimum requests
  have positive : 0 < minimum := Rat.List.Minimum.positiveMinimum_pos requests (by
    intro value member
    obtain ⟨index, same⟩ := List.OfFn.Basic.mem_ofFn.mp member
    exact (entry index).property.1.trans_eq same)
  refine ⟨minimum, positive, ?_⟩
  intro first last nonneighbors firstTime lastTime firstUnit lastUnit
  have firstEq := Code.first_encode countPositive first last
  have lastEq := Code.second_encode countPositive first last
  have decoded : Code.first countPositive (Code.encode first last) ≠
        Code.second countPositive (Code.encode first last) ∧
      Successor.cyclicSuccessor polygon.joinedReadings_pos (Code.first countPositive (Code.encode first last)) ≠
        Code.second countPositive (Code.encode first last) ∧
      Successor.cyclicSuccessor polygon.joinedReadings_pos (Code.second countPositive (Code.encode first last)) ≠
        Code.first countPositive (Code.encode first last) :=
    Eq.mpr (congrArg₂ (fun first last : Fin polygon.joinedReadings.length => first ≠ last ∧
      Successor.cyclicSuccessor polygon.joinedReadings_pos first ≠ last ∧
        Successor.cyclicSuccessor polygon.joinedReadings_pos last ≠ first) firstEq lastEq) nonneighbors
  have lower := (entry (Code.encode first last)).property.2 decoded firstTime lastTime firstUnit lastUnit
  have distanceEq := congrArg₂ (fun first last : Fin polygon.joinedReadings.length =>
    Gaussian.Norm.Basic.normSq
      (Affine.line (entries[first.val]'first.isLt).2.1.1
          ((entries[first.val]'first.isLt).2.2.1 - (entries[first.val]'first.isLt).2.1.1) firstTime -
        Affine.line (entries[last.val]'last.isLt).2.1.1
          ((entries[last.val]'last.isLt).2.2.1 - (entries[last.val]'last.isLt).2.1.1) lastTime)) firstEq lastEq
  have paid : minimum ≤ (entry (Code.encode first last)).val :=
    Rat.List.Minimum.positiveMinimum_le_of_mem (List.OfFn.Basic.mem_ofFn.mpr ⟨Code.encode first last, rfl⟩)
  exact paid.trans (lower.trans_eq distanceEq)

end Polygon

end ParameterPath

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
