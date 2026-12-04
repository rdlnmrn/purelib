module

public import Purelib.Geometry.Triangles.BoxRefinement.RecoveryBoundaryExclusion
public import Purelib.Geometry.Triangles.BoxRefinement.RecoverySelection.Occurrence
import Purelib.Geometry.Triangles.BoxRefinement.RecoveryIncidence.BankSeedArea
-- Reduce the original complete decision's readiness in impossible branches.
import Purelib.Geometry.Triangles.BoxRefinement.ProgressDecision
import Purelib.Data.List.Membership
import Purelib.Tactic.Ring

/-! # Endpoint origins in retained cut loops -/


namespace Purelib.Geometry.Triangles.BoxRefinement

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point.Vector (displacement)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)
open Purelib.Geometry.Triangles.Crossing.Chain (point)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Gaussian
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

/-- A ready original recovery check has distinct old-edge endpoints.

The conclusion uses the strict parameters of the actual retained target
intersection. An arbitrary strict crossing witness alone permits a collapsed
edge and does not imply this claim. -/
public theorem EdgePair.RecoveryCheck.ready_endpoints_ne
    {first last targetFirst targetLast : Canonical} {faces : List CoordinateTriangle}
    {pair : EdgePair first last faces} {prepared : pair.RecoveryPreparation targetFirst targetLast}
    (checked : pair.RecoveryCheck prepared) (ready : checked.Ready) : first ≠ last := by
  intro same
  cases checked with
  | targetIncomplete _ => exact ready.elim
  | targetBoundary _ _ => exact ready.elim
  | flipIncomplete _ _ _ => exact ready.elim
  | ready accepted strict _ =>
    have zeroDirection : displacement (point first) (point last) = ⟨0, 0⟩ := by
      cases same
      apply Point.ext <;> dsimp only [displacement] <;> ring1
    apply prepared.targetResult.strict_denominator_ne_zero accepted strict
    rw [prepared.targetAttempt.parameters.denominator_eq,
      prepared.targetAttempt.parameters.vectors_eq.2.1, zeroDirection]
    dsimp only [positionDeterminant]
    ring1

/-- A ready completed progress decision retains distinct original edge endpoints. -/
public theorem RecoveryCandidate.ProgressCheck.Complete.endpoints_ne
    {faces : List CoordinateTriangle} {first last : Canonical}
    {candidate : RecoveryCandidate faces first last} {prepared : candidate.ProgressPreparation}
    {checked : candidate.ProgressCheck prepared} (complete : checked.Complete)
    (ready : complete.Ready) : candidate.first ≠ candidate.last := by
  cases complete with
  | initialIncomplete _ => exact ready.elim
  | recovered oldReady _ => exact candidate.checked.ready_endpoints_ne oldReady
  | crossed _ _ _ => exact ready.elim
  | clear oldReady _ => exact candidate.checked.ready_endpoints_ne oldReady

/-- The actual selected occurrence is not an indexed coordinate loop.

Readiness concerns the selected occurrence's original cached intersection,
while the loop retains its exact face and side slot. No general exclusion of
unselected strict crossings or equality of distinct occurrences is asserted. -/
public theorem RecoverySelection.trackedSide_ne_loop {faces : List CoordinateTriangle}
    {first last : Canonical} (selection : RecoverySelection (recoveryCandidates faces first last))
    (loop : IndexedLoop faces) : selection.trackedSide ≠ loop.side := by
  intro same
  have coordinates := selection.trackedSide_spec.2.2.1
  rw [same, loop.coordinates] at coordinates
  have firstEq : selection.selected.candidate.first = loop.vertex :=
    (congrArg Prod.snd coordinates).symm
  have lastEq : selection.selected.candidate.last = loop.vertex :=
    (congrArg Prod.fst coordinates).symm
  exact selection.selected.complete.endpoints_ne selection.ready (firstEq.trans lastEq.symm)

/-- A loop created by a completed pair is an endpoint of that same input pair.

The mixed left and right split cases use the retained one-sided half-plane
certificates and the original split position. Whole and double-split pairings
create no loops.
-/
private theorem CutEdgePairing.childLoops_endpoint {first last a b : Canonical}
    {left right leaves : List CoordinateTriangle}
    (pairing : CutEdgePairing first last a b left right leaves)
    (completion : pairing.Completion) (loop : LoopCandidate leaves)
    (member : loop ∈ pairing.childLoops completion) :
    (loop.1 = a ∨ loop.1 = b) ∧ AffineCut.level first last loop.1 = 0 := by
  cases pairing with
  | whole pair => cases member
  | split middle leftPosition rightPosition onLine distinct firstPair lastPair => cases member
  | leftSplit middle position onLine distinct firstEdge lastEdge rightEdge sign rightFirst rightLast =>
      cases member with
      | head => exact ⟨position.endpoint_of_half sign rightLast rightFirst onLine distinct, onLine⟩
      | tail _ impossible => cases impossible
  | rightSplit leftEdge sign leftFirst leftLast middle position onLine distinct firstEdge lastEdge =>
      cases member with
      | head =>
          have endpoint := position.endpoint_of_half sign leftLast leftFirst onLine distinct
          exact ⟨endpoint.elim Or.inr Or.inl, onLine⟩
      | tail _ impossible => cases impossible

/-- A loop created by a pair batch retains an actual input-pair occurrence and endpoint.

The witness is selected from the input list, including when equal-coordinate
pairs occur more than once; the loop is on the actual line of this cut.
-/
private theorem LineCuts.PairBatch.childLoops_endpoint {first last : Canonical}
    {faces : List CoordinateTriangle} {cut : LineCuts first last faces}
    {pairs : List (EdgeCandidate faces)} (batch : cut.PairBatch pairs)
    (loop : LoopCandidate cut.leaves) (member : loop ∈ batch.childLoops) :
    ∃ index : Fin pairs.length,
      let pair := pairs[index.val]'index.isLt
      (loop.1 = pair.first ∨ loop.1 = pair.last) ∧ AffineCut.level first last loop.1 = 0 := by
  induction batch with
  | nil => cases member
  | cons candidate step rest ih =>
      change loop ∈ step.val.childLoops ++ rest.childLoops at member
      cases Membership.mem_append.mp member with
      | inl current =>
          have endpoint := step.val.pairing.childLoops_endpoint step.val.completion loop current
          exact ⟨0, endpoint.1.elim Or.inr Or.inl, endpoint.2⟩
      | inr later =>
          obtain ⟨index, endpoint, onLine⟩ := ih later
          exact ⟨index.succ, endpoint, onLine⟩

/-- A carried loop retains the vertex of an indexed input occurrence.

The witness indexes the original ordered loop batch, so equal loop values are
not removed from the transport or identified with a canonical occurrence.
-/
public theorem LineCuts.LoopBatch.childLoops_origin {first last : Canonical}
    {faces : List CoordinateTriangle} {cut : LineCuts first last faces}
    {loops : List (LoopCandidate faces)} (batch : cut.LoopBatch loops)
    (child : LoopCandidate cut.leaves) (member : child ∈ batch.childLoops) :
    ∃ index : Fin loops.length, child.1 = (loops[index.val]'index.isLt).1 := by
  induction batch with
  | nil => cases member
  | cons candidate step rest ih =>
      change child ∈ ⟨candidate.1, step.val.result⟩ :: rest.childLoops at member
      cases member with
      | head => exact ⟨0, rfl⟩
      | tail _ later =>
          obtain ⟨index, same⟩ := ih later
          exact ⟨index.succ, same⟩

/-- One retained cut carries an old loop or creates one at an input-pair endpoint.

Both alternatives select an occurrence in the original input banks. New loops
also retain their actual cut-line equation; no support line is attributed to a
parent pair merely from the cut that created it.
-/
private theorem LineSequence.PairTransport.singleResultLoops_origin
    {first last : Canonical} {faces : List CoordinateTriangle} {cut : LineCuts first last faces}
    {pairs : List (EdgeCandidate faces)} {loops : List (LoopCandidate faces)}
    (transport : LineSequence.PairTransport (.cons cut .nil) pairs loops)
    (child : LoopCandidate cut.leaves) (member : child ∈ transport.singleResultLoops) :
    (∃ index : Fin loops.length, child.1 = (loops[index.val]'index.isLt).1) ∨
      ∃ index : Fin pairs.length,
        let pair := pairs[index.val]'index.isLt
        (child.1 = pair.first ∨ child.1 = pair.last) ∧ AffineCut.level first last child.1 = 0 := by
  cases transport with
  | cons _ _ _ pairWork loopWork remaining =>
      cases remaining with
      | nil =>
          change child ∈ loopWork.val.childLoops ++ pairWork.val.childLoops at member
          cases Membership.mem_append.mp member with
          | inl old => exact Or.inl (loopWork.val.childLoops_origin child old)
          | inr fresh => exact Or.inr (pairWork.val.childLoops_endpoint child fresh)

/-- A vertex of a literal cut leaf was already a parent vertex or lies on the cut line.

The crossing case uses the two actual cached intersection points and all three
ordered children, including endpoint coincidences and zero-area faces.
-/
private theorem cutFace_vertex_origin {first last : Canonical} {triangle : CoordinateTriangle}
    (cut : AffineCut.Cut first last triangle) (vertex : Canonical)
    (child : CoordinateTriangle) (member : child ∈ (cutFace cut).1) (atChild : VertexAt child vertex) :
    VertexAt triangle vertex ∨ AffineCut.level first last vertex = 0 := by
  rcases cut with ⟨original, rfl, branch, branchEq, work⟩
  cases branch with
  | inl onLine =>
      change child ∈ [original] at member
      cases member with
      | head => exact Or.inl atChild
      | tail _ impossible => cases impossible
  | inr remaining =>
    cases remaining with
    | inl half =>
        change child ∈ [original] at member
        cases member with
        | head => exact Or.inl atChild
        | tail _ impossible => cases impossible
    | inr apex =>
        let cached := work.val
        have cycle : CyclicFace cached.original original.first original.second original.third := by
          rw [cached.original_eq]
          exact (show CyclicFace original original.first original.second original.third from .inl rfl).rotateFace apex.1
        have parent : VertexAt cached.original vertex → VertexAt original vertex := cycle.vertex.mp
        have onFirst : cached.points.1 = vertex → AffineCut.level first last vertex = 0 := by
          intro same
          rw [← same]
          exact cached.points_level.1
        have onLast : cached.points.2 = vertex → AffineCut.level first last vertex = 0 := by
          intro same
          rw [← same]
          exact cached.points_level.2
        change child ∈ [cached.children.2.2, cached.children.1, cached.children.2.1] at member
        cases member with
        | head =>
            rw [cached.children_eq, AffineCut.childFactory_third] at atChild
            rcases atChild with firstPoint | originalPoint | lastPoint
            · exact Or.inr (onFirst firstPoint)
            · exact Or.inl (parent (.inr (.inr originalPoint)))
            · exact Or.inr (onLast lastPoint)
        | tail _ member =>
          cases member with
          | head =>
              rw [cached.children_eq, AffineCut.childFactory_first] at atChild
              rcases atChild with originalPoint | firstPoint | lastPoint
              · exact Or.inl (parent (.inl originalPoint))
              · exact Or.inr (onFirst firstPoint)
              · exact Or.inr (onLast lastPoint)
          | tail _ member =>
            cases member with
            | head =>
                rw [cached.children_eq, AffineCut.childFactory_second] at atChild
                rcases atChild with firstPoint | secondPoint | thirdPoint
                · exact Or.inr (onFirst firstPoint)
                · exact Or.inl (parent (.inr (.inl secondPoint)))
                · exact Or.inl (parent (.inr (.inr thirdPoint)))
            | tail _ impossible => cases impossible

/-- A vertex of a retained line-cut batch is an input vertex or lies on its cut line. -/
private theorem LineCuts.vertex_origin {first last : Canonical} {faces : List CoordinateTriangle}
    (work : LineCuts first last faces) (vertex : Canonical) (present : HasVertex work.leaves vertex) :
    HasVertex faces vertex ∨ AffineCut.level first last vertex = 0 := by
  induction work with
  | nil =>
      obtain ⟨face, member, _⟩ := present
      cases member
  | @cons parent rest cut localWork tail ih =>
      obtain ⟨face, member, atFace⟩ := present
      change face ∈ localWork.val.1 ++ tail.leaves at member
      cases Membership.mem_append.mp member with
      | inl localMember =>
          have same := congrArg (fun value : Σ leaves, Refinement parent leaves => value.1) localWork.property
          have fromCut : face ∈ (cutFace cut).1 := Eq.mp (congrArg (fun leaves => face ∈ leaves) same) localMember
          cases cutFace_vertex_origin cut vertex face fromCut atFace with
          | inl atParent => exact Or.inl ⟨parent, List.Mem.head _, atParent⟩
          | inr onLine => exact Or.inr onLine
      | inr later =>
          cases ih ⟨face, later, atFace⟩ with
          | inl old =>
              obtain ⟨oldFace, oldMember, atOld⟩ := old
              exact Or.inl ⟨oldFace, List.Mem.tail _ oldMember, atOld⟩
          | inr onLine => exact Or.inr onLine

/-- A final vertex was an input vertex or lies on an actual line of the sequence.

The line witness belongs to the original ordered list, including repeated lines.
The result applies to arbitrary input face lists and retained cuts, including
collapsed faces and coincident cut endpoints.
-/
public theorem LineSequence.vertex_origin {lines : List (Canonical × Canonical)}
    {faces : List CoordinateTriangle} (work : LineSequence lines faces)
    (vertex : Canonical) (present : HasVertex work.leaves vertex) :
    HasVertex faces vertex ∨ ∃ line ∈ lines, AffineCut.level line.1 line.2 vertex = 0 := by
  induction work with
  | nil => exact Or.inl present
  | @cons first last lines faces cut tail ih =>
      cases ih present with
      | inl fromCut =>
          cases cut.vertex_origin vertex fromCut with
          | inl original => exact Or.inl original
          | inr onLine => exact Or.inr ⟨(first, last), List.Mem.head _, onLine⟩
      | inr fromTail =>
          obtain ⟨line, member, onLine⟩ := fromTail
          exact Or.inr ⟨line, List.Mem.tail _ member, onLine⟩

/-- Both endpoints of an actual edge occurrence are literal vertices of its input face list. -/
private theorem EdgeLocation.endpoints_vertices {first last : Canonical} {faces : List CoordinateTriangle}
    (edge : EdgeLocation first last faces) : HasVertex faces first ∧ HasVertex faces last := by
  have member : edge.face ∈ faces := by
    exact Eq.mpr (congrArg (fun values => edge.face ∈ values) edge.split_eq)
      (Membership.mem_append.mpr (Or.inr (List.Mem.head _)))
  exact ⟨⟨edge.face, member, edge.cycle.vertex.mpr (.inl rfl)⟩,
    ⟨edge.face, member, edge.cycle.vertex.mpr (.inr (.inl rfl))⟩⟩

/-- Each final retained loop is inherited or has an ordered cut-birth provenance.

A new loop is born on one actual line at a vertex already present before that
cut. That vertex was either an input vertex or lies on an earlier cut line.
The prefix and suffix preserve the original order even for repeated lines.
-/
private theorem LineSequence.SeamPairTransport.resultLoops_origin
    {lines : List (Canonical × Canonical)} {faces : List CoordinateTriangle}
    {work : LineSequence lines faces} {pairs : List (EdgeCandidate faces)}
    {loops : List (LoopCandidate faces)} (transport : work.SeamPairTransport pairs loops)
    (child : LoopCandidate work.leaves) (member : child ∈ transport.resultLoops) :
    (∃ index : Fin loops.length, child.1 = (loops[index.val]'index.isLt).1) ∨
      ∃ before after : List (Canonical × Canonical), ∃ line : Canonical × Canonical,
        lines = before ++ line :: after ∧ AffineCut.level line.1 line.2 child.1 = 0 ∧
        (HasVertex faces child.1 ∨ ∃ previous ∈ before, AffineCut.level previous.1 previous.2 child.1 = 0) := by
  induction transport with
  | nil pairs loops =>
      obtain ⟨index, bound, same⟩ := Membership.getElem_of_mem member
      exact Or.inl ⟨⟨index, bound⟩, congrArg Sigma.fst same.symm⟩
  | @cons first last lines faces cut tail pairs loops pairWork fresh remaining ih =>
      cases ih child member with
      | inl inherited =>
          obtain ⟨index, same⟩ := inherited
          let old := pairWork.val.singleResultLoops[index.val]'index.isLt
          have oldMember : old ∈ pairWork.val.singleResultLoops := List.getElem_mem index.isLt
          cases pairWork.val.singleResultLoops_origin old oldMember with
          | inl fromLoop =>
              obtain ⟨source, equal⟩ := fromLoop
              exact Or.inl ⟨source, same.trans equal⟩
          | inr fromPair =>
              obtain ⟨source, endpoint, onLine⟩ := fromPair
              let pair := pairs[source.val]'source.isLt
              have vertices := pair.pair.left.endpoints_vertices
              have oldVertex : HasVertex faces old.1 := by
                cases endpoint with
                | inl atFirst => rw [atFirst]; exact vertices.2
                | inr atLast => rw [atLast]; exact vertices.1
              refine Or.inr ⟨[], lines, (first, last), rfl, ?_, Or.inl ?_⟩
              · rw [same]
                exact onLine
              · rw [same]
                exact oldVertex
      | inr birth =>
          obtain ⟨before, after, line, split, onLine, origin⟩ := birth
          refine Or.inr ⟨(first, last) :: before, after, line, ?_, onLine, ?_⟩
          · rw [split]
            rfl
          · cases origin with
            | inl vertex =>
                cases cut.vertex_origin child.1 vertex with
                | inl old => exact Or.inl old
                | inr headLine => exact Or.inr ⟨(first, last), List.Mem.head _, headLine⟩
            | inr earlier =>
                obtain ⟨previous, earlier, onPrevious⟩ := earlier
                exact Or.inr ⟨previous, List.Mem.tail _ earlier, onPrevious⟩

/-- A strict point of a proper box side is on no other box-side line.

The strict position is retained on the supplied oriented target side. The
other line is one of the same box's four sides, including the opposite line.
-/
private theorem DiagonalCrossing.SegmentPosition.boxSide_ne_other {box : Box} (proper : box.Proper)
    {vertex : Canonical} (target other : Fin 4)
    (position : DiagonalCrossing.SegmentPosition vertex
      (Corners.sideStart box target) (Corners.sideFinish box target))
    (positive : 0 < position.time) (below : position.time < 1)
    (different : other ≠ target) :
    AffineCut.level (Corners.sideStart box other) (Corners.sideFinish box other) vertex ≠ 0 := by
  have coordinate (lower upper value time : Rational) (width : lower < upper)
      (pos : 0 < time) (ltOne : time < 1)
      (reading : (1 - time) * lower + time * upper = value) : lower < value ∧ value < upper := by
    have widthPositive := Arithmetic.sub_pos_direct width
    have leftPositive := Arithmetic.mul_pos_direct pos widthPositive
    have rightPositive := Arithmetic.mul_pos_direct (Arithmetic.sub_pos_direct ltOne) widthPositive
    constructor
    · apply Arithmetic.lt_of_sub_pos_direct
      rw [← reading]
      have identity : (1 - time) * lower + time * upper - lower = time * (upper - lower) := by ring1
      rw [identity]
      exact leftPositive
    · apply Arithmetic.lt_of_sub_pos_direct
      rw [← reading]
      have identity : upper - ((1 - time) * lower + time * upper) = (1 - time) * (upper - lower) := by ring1
      rw [identity]
      exact rightPositive
  have horizontal (time : Rational) (pos : 0 < time) (ltOne : time < 1)
      (reading : (1 - time) * box.xLower + time * box.xUpper = vertex.re) :=
    coordinate box.xLower box.xUpper vertex.re time proper.1 pos ltOne reading
  have vertical (time : Rational) (pos : 0 < time) (ltOne : time < 1)
      (reading : (1 - time) * box.yLower + time * box.yUpper = vertex.im) :=
    coordinate box.yLower box.yUpper vertex.im time proper.2 pos ltOne reading
  have distance : 0 < sideDistance box other vertex := by
    revert different below positive position
    refine Fin.cases ?_ (fun t => Fin.cases ?_ (fun t => Fin.cases ?_
      (fun t => Fin.cases ?_ (fun empty => Fin.elim0 empty) t) t) t) target
    all_goals intro position positive below different
    · have realRead := congrArg Point.x position.reading
      have imagRead := congrArg Point.y position.reading
      change (1 - position.time) * box.xLower + position.time * box.xUpper = vertex.re at realRead
      change (1 - position.time) * box.yLower + position.time * box.yLower = vertex.im at imagRead
      have imagEq : vertex.im = box.yLower := by rw [← imagRead]; ring1
      have bounds := horizontal position.time positive below realRead
      revert different
      refine Fin.cases ?_ (fun s => Fin.cases ?_ (fun s => Fin.cases ?_
        (fun s => Fin.cases ?_ (fun empty => Fin.elim0 empty) s) s) s) other
      all_goals intro different
      · exact (different rfl).elim
      · exact Arithmetic.sub_pos_direct bounds.2
      · change 0 < box.yUpper - vertex.im
        rw [imagEq]
        exact Arithmetic.sub_pos_direct proper.2
      · exact Arithmetic.sub_pos_direct bounds.1
    · have realRead := congrArg Point.x position.reading
      have imagRead := congrArg Point.y position.reading
      change (1 - position.time) * box.xUpper + position.time * box.xUpper = vertex.re at realRead
      change (1 - position.time) * box.yLower + position.time * box.yUpper = vertex.im at imagRead
      have realEq : vertex.re = box.xUpper := by rw [← realRead]; ring1
      have bounds := vertical position.time positive below imagRead
      revert different
      refine Fin.cases ?_ (fun s => Fin.cases ?_ (fun s => Fin.cases ?_
        (fun s => Fin.cases ?_ (fun empty => Fin.elim0 empty) s) s) s) other
      all_goals intro different
      · exact Arithmetic.sub_pos_direct bounds.1
      · exact (different rfl).elim
      · exact Arithmetic.sub_pos_direct bounds.2
      · change 0 < vertex.re - box.xLower
        rw [realEq]
        exact Arithmetic.sub_pos_direct proper.1
    · let reversed := position.reverse
      have strict : 0 < reversed.time ∧ reversed.time < 1 := position.reverse_strict positive below
      have realRead := congrArg Point.x reversed.reading
      have imagRead := congrArg Point.y reversed.reading
      change (1 - reversed.time) * box.xLower + reversed.time * box.xUpper = vertex.re at realRead
      change (1 - reversed.time) * box.yUpper + reversed.time * box.yUpper = vertex.im at imagRead
      have imagEq : vertex.im = box.yUpper := by rw [← imagRead]; ring1
      have bounds := horizontal reversed.time strict.1 strict.2 realRead
      revert different
      refine Fin.cases ?_ (fun s => Fin.cases ?_ (fun s => Fin.cases ?_
        (fun s => Fin.cases ?_ (fun empty => Fin.elim0 empty) s) s) s) other
      all_goals intro different
      · change 0 < vertex.im - box.yLower
        rw [imagEq]
        exact Arithmetic.sub_pos_direct proper.2
      · exact Arithmetic.sub_pos_direct bounds.2
      · exact (different rfl).elim
      · exact Arithmetic.sub_pos_direct bounds.1
    · let reversed := position.reverse
      have strict : 0 < reversed.time ∧ reversed.time < 1 := position.reverse_strict positive below
      have realRead := congrArg Point.x reversed.reading
      have imagRead := congrArg Point.y reversed.reading
      change (1 - reversed.time) * box.xLower + reversed.time * box.xLower = vertex.re at realRead
      change (1 - reversed.time) * box.yLower + reversed.time * box.yUpper = vertex.im at imagRead
      have realEq : vertex.re = box.xLower := by rw [← realRead]; ring1
      have bounds := vertical reversed.time strict.1 strict.2 imagRead
      revert different
      refine Fin.cases ?_ (fun s => Fin.cases ?_ (fun s => Fin.cases ?_
        (fun s => Fin.cases ?_ (fun empty => Fin.elim0 empty) s) s) s) other
      all_goals intro different
      · exact Arithmetic.sub_pos_direct bounds.1
      · change 0 < box.xUpper - vertex.re
        rw [realEq]
        exact Arithmetic.sub_pos_direct proper.1
      · exact Arithmetic.sub_pos_direct bounds.2
      · exact (different rfl).elim
  have positiveLevel : 0 < AffineCut.reading true (Corners.sideStart box other)
      (Corners.sideFinish box other) vertex := by
    rw [side_reading]
    exact Arithmetic.mul_pos_direct (sideLength_pos box proper other) distance
  change 0 < AffineCut.level (Corners.sideStart box other) (Corners.sideFinish box other) vertex at positiveLevel
  exact ne_of_gt positiveLevel

/-- The four oriented side lines of a proper box are distinct ordered entries. -/
private theorem boxLines_nodup (box : Box) (proper : box.Proper) : (boxLines box).Nodup := by
  let line : Fin 4 → Canonical × Canonical := fun i => (Corners.sideStart box i, Corners.sideFinish box i)
  have ne01 : line 0 ≠ line 1 := by
    intro same
    have h := congrArg (fun entry : Canonical × Canonical => entry.1.re) same
    change box.xLower = box.xUpper at h
    exact (ne_of_lt proper.1) h
  have ne02 : line 0 ≠ line 2 := by
    intro same
    have h := congrArg (fun entry : Canonical × Canonical => entry.1.re) same
    change box.xLower = box.xUpper at h
    exact (ne_of_lt proper.1) h
  have ne03 : line 0 ≠ line 3 := by
    intro same
    have h := congrArg (fun entry : Canonical × Canonical => entry.1.im) same
    change box.yLower = box.yUpper at h
    exact (ne_of_lt proper.2) h
  have ne12 : line 1 ≠ line 2 := by
    intro same
    have h := congrArg (fun entry : Canonical × Canonical => entry.1.im) same
    change box.yLower = box.yUpper at h
    exact (ne_of_lt proper.2) h
  have ne13 : line 1 ≠ line 3 := by
    intro same
    have h := congrArg (fun entry : Canonical × Canonical => entry.1.re) same
    change box.xUpper = box.xLower at h
    exact (ne_of_lt proper.1) h.symm
  have ne23 : line 2 ≠ line 3 := by
    intro same
    have h := congrArg (fun entry : Canonical × Canonical => entry.1.re) same
    change box.xUpper = box.xLower at h
    exact (ne_of_lt proper.1) h.symm
  change [line 0, line 1, line 2, line 3].Nodup
  refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_, ?_⟩⟩⟩
  · intro value member
    cases member with
    | head => exact ne01
    | tail _ member =>
      cases member with
      | head => exact ne02
      | tail _ member =>
        cases member with
        | head => exact ne03
        | tail _ impossible => cases impossible
  · intro value member
    cases member with
    | head => exact ne12
    | tail _ member =>
      cases member with
      | head => exact ne13
      | tail _ impossible => cases impossible
  · intro value member
    cases member with
    | head => exact ne23
    | tail _ impossible => cases impossible
  · exact List.pairwise_cons.mpr ⟨(by intro value impossible; cases impossible), List.Pairwise.nil⟩

/-- An original box line passing through a strict side point is that side's line. -/
private theorem DiagonalCrossing.SegmentPosition.boxLine_eq_target {box : Box} (proper : box.Proper)
    {vertex : Canonical} (target : Fin 4)
    (position : DiagonalCrossing.SegmentPosition vertex
      (Corners.sideStart box target) (Corners.sideFinish box target))
    (positive : 0 < position.time) (below : position.time < 1)
    (line : Canonical × Canonical) (member : line ∈ boxLines box)
    (onLine : AffineCut.level line.1 line.2 vertex = 0) :
    line = (Corners.sideStart box target, Corners.sideFinish box target) := by
  have oneSide (side : Fin 4)
      (onSide : AffineCut.level (Corners.sideStart box side) (Corners.sideFinish box side) vertex = 0) :
      (Corners.sideStart box side, Corners.sideFinish box side) =
        (Corners.sideStart box target, Corners.sideFinish box target) := by
    by_cases equal : side = target
    · cases equal; rfl
    · exact (position.boxSide_ne_other proper target side positive below equal onSide).elim
  change line ∈ [(Corners.sideStart box 0, Corners.sideFinish box 0),
    (Corners.sideStart box 1, Corners.sideFinish box 1),
    (Corners.sideStart box 2, Corners.sideFinish box 2),
    (Corners.sideStart box 3, Corners.sideFinish box 3)] at member
  cases member with
  | head => exact oneSide 0 onLine
  | tail _ member =>
    cases member with
    | head => exact oneSide 1 onLine
    | tail _ member =>
      cases member with
      | head => exact oneSide 2 onLine
      | tail _ member =>
        cases member with
        | head => exact oneSide 3 onLine
        | tail _ impossible => cases impossible

/-- A duplicate-free list cannot contain its displayed next entry in the prefix. -/
private theorem not_mem_before {Alpha : Type} (before after : List Alpha) (entry : Alpha)
    (distinct : (before ++ entry :: after).Nodup) : entry ∉ before := by
  induction before with
  | nil => intro impossible; cases impossible
  | cons head tail ih =>
      intro member
      have parts := List.pairwise_cons.mp distinct
      cases member with
      | head =>
          have later : entry ∈ tail ++ entry :: after := Membership.mem_append.mpr (Or.inr (List.Mem.head _))
          exact parts.1 entry later rfl
      | tail _ earlier => exact ih parts.2 earlier

/-- A strict side-interior loop vertex of the original box cuts is an input-triangle vertex.

The proof follows the actual pair and loop transport to its birth cut. A prior
cut cannot supply that point on another box line, and the four ordered box
lines are distinct. This does not exclude original vertices on the target.
-/
public theorem LineSequence.OriginalIncidenceWork.loop_strict_boxSide_inputVertex
    (box : Box) (proper : box.Proper) {triangle : CoordinateTriangle}
    {work : LineSequence (boxLines box) [triangle]} (retained : work.OriginalIncidenceWork)
    (index : Fin retained.indexedSeams.2.length) (target : Fin 4)
    (position : DiagonalCrossing.SegmentPosition (retained.indexedSeams.2[index.val]'index.isLt).vertex
      (Corners.sideStart box target) (Corners.sideFinish box target))
    (positive : 0 < position.time) (below : position.time < 1) :
    VertexAt triangle (retained.indexedSeams.2[index.val]'index.isLt).vertex := by
  let loop := retained.indexedSeams.2[index.val]'index.isLt
  have member : loop.candidate ∈ retained.seams.val.resultLoops := by
    rw [← retained.indexedSeams_readback.2]
    exact Map.mem_map.mpr ⟨loop, List.getElem_mem index.isLt, rfl⟩
  cases retained.seams.val.resultLoops_origin loop.candidate member with
  | inl inherited =>
      obtain ⟨index, _⟩ := inherited
      exact Fin.elim0 index
  | inr born =>
      obtain ⟨before, after, line, split, onLine, origin⟩ := born
      have lineMember : line ∈ boxLines box := by
        apply Eq.mpr (congrArg (fun lines => line ∈ lines) split)
        exact Membership.mem_append.mpr (Or.inr (List.Mem.head _))
      have lineTarget := position.boxLine_eq_target proper target positive below line lineMember onLine
      cases origin with
      | inl old =>
          obtain ⟨face, inFace, atFace⟩ := old
          cases inFace with
          | head => exact atFace
          | tail _ impossible => cases impossible
      | inr earlier =>
          obtain ⟨previous, earlier, onPrevious⟩ := earlier
          have previousMember : previous ∈ boxLines box := by
            apply Eq.mpr (congrArg (fun lines => previous ∈ lines) split)
            exact Membership.mem_append.mpr (Or.inl earlier)
          have previousTarget := position.boxLine_eq_target proper target positive below
            previous previousMember onPrevious
          have distinct : (before ++ line :: after).Nodup :=
            Eq.mp (congrArg List.Nodup split) (boxLines_nodup box proper)
          have notEarlier := not_mem_before before after line distinct
          exfalso
          apply notEarlier
          rw [lineTarget, ← previousTarget]
          exact earlier

/-- A strict segment position supplies a strict crossing of the coincident point edge.

Both parameters remain strictly between zero and one, even though every
parameter on the second segment reads the same original point.
-/
public theorem DiagonalCrossing.SegmentPosition.collapsed_strictCrossing
    {query first last : Canonical} (position : DiagonalCrossing.SegmentPosition query first last)
    (positive : 0 < position.time) (below : position.time < 1) :
    StrictEdgeCrossing first last query query := by
  have collapsed : Purelib.Geometry.Triangles.Crossing.Chain.point query =
      Point.Affine.affineCombination (1 - (1 / 2 : Rational))
        (Purelib.Geometry.Triangles.Crossing.Chain.point query) (1 / 2)
        (Purelib.Geometry.Triangles.Crossing.Chain.point query) := by
    apply Point.ext <;> dsimp only [Point.Affine.affineCombination] <;> ring1
  let crossing : DiagonalCrossing first query last query :=
    ⟨query, position.time, 1 / 2, position.lower, position.upper, by decide, by decide,
      position.reading.symm, collapsed⟩
  refine ⟨crossing, positive, below, ?_, ?_⟩
  · change (0 : Rational) < 1 / 2
    decide
  · change (1 / 2 : Rational) < 1
    decide

end Purelib.Geometry.Triangles.BoxRefinement
