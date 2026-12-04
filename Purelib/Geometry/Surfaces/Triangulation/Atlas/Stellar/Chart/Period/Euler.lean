module

public import Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Chart.Period
-- Reduce the original triangle boundary loop to its single directed component.
import Purelib.Geometry.Rational.Polygon.Vertical.Period.SourceBoundary
import Purelib.Geometry.Rational.Polygon.Vertical.Chart.Square.PeriodBoundary.Winding
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Segment.Exterior
import Purelib.Geometry.Rational.Plane.Turn.Lifted.Sum
import Purelib.Geometry.Triangles.Metric.Lifted
import Purelib.Data.Fin.Bijection.Enumeration
import Purelib.Data.Fin.Cases
import Purelib.Data.List.Map
import Purelib.Data.List.Membership
import Purelib.Data.List.OfFn.Basic
import Purelib.Tactic.Ring

/-! # The Euler count of an oriented parameter triangle's prepared polygon -/

namespace Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Triangle

open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Field Gram)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)
open Purelib.Geometry.Plane.Point.Vector (displacement opposite scale)
open Purelib.Geometry.Rational.Plane.Turn (Direction Lifted)
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Geometry.Rational.Polygon.Vertical
open Purelib.Geometry.Rational.Polygon.Vertical.Region (PeriodSources nativeCornerEdge nativeCornerScan
  nativeCornerScan_turn)
open Purelib.Geometry.Triangles.Metric (Dissection)
open Purelib.Polynomial.Dense.Gaussian.Path.Segment (coordinate_real coordinate_imaginary coordinate_parameters)
open Purelib.Topology.Surface.Triangulation (Corner)

/-- The Euclidean affine winding uses the positive unit parameter. -/
private abbrev unitPositive : (0 : Rational) < 1 := by decide +kernel

/-- Read Euclidean motion coordinates as one quadratic pair. -/
private def motionPair (vector : Point Rational) : Pair Rational 1 := ⟨vector.x, vector.y⟩

/-- Both original nonzero motion coordinates cannot vanish together. -/
private theorem motionPair_nonzero (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) :
    motionPair vector ≠ 0 := fun zero =>
  nonzero (Point.ext (congrArg Pair.re zero) (congrArg Pair.im zero))

/-- Normalize the original motion ray by its positive rational coordinate length. -/
private def motionDirection (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) : Direction 1 :=
  Direction.ofPair (motionPair vector) (motionPair_nonzero vector nonzero)

/-- Negating a nonzero motion preserves nonvanishing. -/
private theorem opposite_nonzero (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) :
    opposite vector ≠ ⟨0, 0⟩ := by
  intro zero
  apply nonzero
  have reversed := congrArg opposite zero
  rw [Point.Vector.opposite_opposite] at reversed
  exact reversed.trans (by decide +kernel)

/-- The Euclidean turn from the outgoing ray to the backwards incoming ray is its original relative opening. -/
private theorem euclideanOpening_read (incoming outgoing : Point Rational)
    (incomingNonzero : incoming ≠ ⟨0, 0⟩) (outgoingNonzero : outgoing ≠ ⟨0, 0⟩) :
    Direction.multiply unitPositive (motionDirection outgoing outgoingNonzero)
      (Gram.euclidean.direction Gram.euclidean_positive outgoing (opposite incoming) outgoingNonzero
        (opposite_nonzero incoming incomingNonzero)) = (motionDirection incoming incomingNonzero).opposite := by
  let backward := opposite incoming
  have backwardNonzero := opposite_nonzero incoming incomingNonzero
  have outgoingPair := motionPair_nonzero outgoing outgoingNonzero
  have backwardPair := motionPair_nonzero backward backwardNonzero
  let turn : Pair Rational 1 := Gram.euclidean.turn outgoing backward
  have turnNonzero := Gram.euclidean.turn_ne_zero Gram.euclidean_positive outgoing backward
    outgoingNonzero backwardNonzero
  have product : motionPair outgoing * turn =
      Pair.scale (Gram.euclidean.quadrance outgoing) (motionPair backward) := by
    apply Pair.ext
    all_goals
      first | rw [Pair.mul_re] | rw [Pair.mul_im]
      dsimp [motionPair, turn, Gram.turn, Gram.quadrance, Gram.pairing, Gram.euclidean, Gram.ofCoefficients,
        Gram.ofMatrix, positionDeterminant, Pair.scale]
      ring1
  have quadrance := Gram.euclidean.quadrance_pos Gram.euclidean_positive outgoing outgoingNonzero
  have multiplication := Direction.ofPair_mul unitPositive (motionPair outgoing) turn outgoingPair turnNonzero
  apply Direction.ext
  have read := congrArg Direction.value multiplication
  change _ = Direction.normalizedPair (motionPair outgoing * turn) at read
  change (Direction.multiply unitPositive (Direction.ofPair (motionPair outgoing) outgoingPair)
    (Direction.ofPair turn turnNonzero)).value = (motionDirection incoming incomingNonzero).opposite.value
  have scaled := congrArg Direction.value (Direction.ofPair_scale _ quadrance (motionPair backward) backwardPair)
  change Direction.normalizedPair (Pair.scale (Gram.euclidean.quadrance outgoing) (motionPair backward)) =
    Direction.normalizedPair (motionPair backward) at scaled
  have opposite := congrArg Direction.value (Direction.ofPair_neg (motionPair incoming)
    (motionPair_nonzero incoming incomingNonzero))
  exact read.trans ((congrArg Direction.normalizedPair product).trans (scaled.trans opposite))

/-- Read the original directed displacement of a polygon source edge. -/
private def edgeMotion (edge : Edge) : Point Rational := displacement edge.start edge.finish

/-- The actual exterior slot matched to this particular source-clock transition. -/
private def matchedSlot {loops : List (List (Point Rational))} (region : Region loops)
    (index : Fin region.triangles.sourceTransitions.length) : Fin region.triangles.mesh.triangulation.boundary.length :=
  (region.surface.exteriorTransitions.get (region.exteriorClockBijection.forward index)).1

/-- The original two source-edge rays determine the matched scan's signed exterior complement.

Each retained subsegment scales its original edge direction by its own positive clock width.
-/
private theorem sourceTurn_of_opening {loops : List (List (Point Rational))} {region : Region loops} {metric : Field}
    {depth : Nat} (sources : PeriodSources region metric depth) (index : Fin region.triangles.sourceTransitions.length)
    (opening : Direction 1)
    (incomingNonzero : edgeMotion (region.triangles.sourceTransitions.get index).1.edge ≠ ⟨0, 0⟩)
    (outgoingNonzero : edgeMotion (region.triangles.sourceTransitions.get index).2.edge ≠ ⟨0, 0⟩)
    (relative : Direction.multiply unitPositive
      (motionDirection (edgeMotion (region.triangles.sourceTransitions.get index).2.edge) outgoingNonzero)
      opening = (motionDirection (edgeMotion (region.triangles.sourceTransitions.get index).1.edge)
        incomingNonzero).opposite)
    (distinct : opening ≠ Direction.one) :
    (nativeCornerScan sources.jets sources.winding sources.windingPaid (matchedSlot region index)).traversal.turn =
      Lifted.compose (Lifted.halfTurn unitPositive) (Lifted.positiveTurn unitPositive opening).inverse := by
  let original := region.triangles.sourceTransitions.get index
  let slot := matchedSlot region index
  let first := motionPair (sources.jets.incomingRay slot)
  let last := motionPair (sources.jets.outgoingRay slot)
  let firstWidth := original.1.clock.upper - original.1.clock.lower
  let lastWidth := original.2.clock.upper - original.2.clock.lower
  have originalGeometry := sources.sourceCornerGeometry index
  have initialRead : first = Pair.scale firstWidth (motionPair (edgeMotion original.1.edge)) :=
    congrArg motionPair (originalGeometry.2.2.1.trans original.1.ray_eq_scale)
  have terminalRead : last = Pair.scale lastWidth (motionPair (edgeMotion original.2.edge)) :=
    congrArg motionPair (originalGeometry.2.2.2.trans original.2.ray_eq_scale)
  have firstPositive : 0 < firstWidth := Arithmetic.sub_pos_direct original.1.clock.ordered
  have lastPositive : 0 < lastWidth := Arithmetic.sub_pos_direct original.2.clock.ordered
  have firstNonzero : first ≠ 0 := initialRead ▸
    Direction.scale_nonzero firstWidth firstPositive _ (motionPair_nonzero _ incomingNonzero)
  have lastNonzero : last ≠ 0 := terminalRead ▸
    Direction.scale_nonzero lastWidth lastPositive _ (motionPair_nonzero _ outgoingNonzero)
  let scan := nativeCornerScan sources.jets sources.winding sources.windingPaid slot
  have endpoints := Comparison.raySegment_directions first last firstNonzero lastNonzero scan
  have firstDirection : Direction.ofPair first firstNonzero =
      motionDirection (edgeMotion original.1.edge) incomingNonzero := by
    apply Direction.ext
    change Direction.normalizedPair first = Direction.normalizedPair (motionPair (edgeMotion original.1.edge))
    rw [initialRead]
    exact congrArg Direction.value (Direction.ofPair_scale firstWidth firstPositive _
      (motionPair_nonzero _ incomingNonzero))
  have lastDirection : Direction.ofPair last lastNonzero =
      motionDirection (edgeMotion original.2.edge) outgoingNonzero := by
    apply Direction.ext
    change Direction.normalizedPair last = Direction.normalizedPair (motionPair (edgeMotion original.2.edge))
    rw [terminalRead]
    exact congrArg Direction.value (Direction.ofPair_scale lastWidth lastPositive _
      (motionPair_nonzero _ outgoingNonzero))
  let incoming : Canonical := ⟨first.re, first.im⟩
  let outgoing : Canonical := ⟨last.re, last.im⟩
  have read : Direction.multiply scan.traversal.positive scan.traversal.terminal.direction opening =
      scan.traversal.initial.direction.opposite := by
    rw [endpoints.1, endpoints.2, firstDirection, lastDirection]
    exact relative
  exact Comparison.turn_of_affine_opening incoming outgoing (coordinate_real incoming outgoing)
    (coordinate_imaginary incoming outgoing) (coordinate_parameters incoming outgoing).1
    (coordinate_parameters incoming outgoing).2 scan opening read distinct

/-- The original triangle's Euclidean interior openings in its given cyclic order. -/
private def dissection (triangle : Triangle) :
    Dissection Gram.euclidean triangle.first triangle.second triangle.third :=
  Dissection.ofVertices Gram.euclidean Gram.euclidean_positive triangle.first triangle.second triangle.third
    triangle.positive

/-- The dissection's outgoing ray at a vertex is its original directed edge displacement. -/
private theorem outgoing_eq (triangle : Triangle) (vertex : Fin 3) :
    (dissection triangle).edgeVectorAt vertex = edgeMotion (triangle.boundaryEdge vertex) := by
  rcases Purelib.Data.Fin.Cases.three vertex with rfl | rfl | rfl <;> rfl

/-- The dissection's backwards ray at a vertex is opposite its original entering displacement. -/
private theorem backwards_eq (triangle : Triangle) (vertex : Fin 3) :
    (dissection triangle).rightVectorAt vertex =
      opposite (edgeMotion (triangle.boundaryEdge (Corner.previousPosition vertex))) := by
  rcases Purelib.Data.Fin.Cases.three vertex with rfl | rfl | rfl
  · exact Point.Vector.displacement_reverse triangle.third triangle.first
  · exact Point.Vector.displacement_reverse triangle.first triangle.second
  · exact Point.Vector.displacement_reverse triangle.second triangle.third

/-- Positive orientation ensures every original triangle edge has a nonzero displacement. -/
private theorem edgeMotion_nonzero (triangle : Triangle) (vertex : Fin 3) :
    edgeMotion (triangle.boundaryEdge vertex) ≠ ⟨0, 0⟩ := fun zero =>
  (dissection triangle).edgeVectorAt_nonzero vertex ((outgoing_eq triangle vertex).trans zero)

/-- An actual clocked source edge is one of the three original nonconstant triangle edges. -/
private theorem sourceMotion_nonzero (triangle : Triangle) (region : Region triangle.boundaryLoop) {edge : Edge}
    (member : edge ∈ region.sweep.edges) : edgeMotion edge ≠ ⟨0, 0⟩ := by
  rw [region.sweep.edges_eq, triangle.boundaryLoop_edges] at member
  rcases Membership.mem_cons.mp member with rfl | remaining
  · exact edgeMotion_nonzero triangle 0
  rcases Membership.mem_cons.mp remaining with rfl | remaining
  · exact edgeMotion_nonzero triangle 1
  rw [Membership.mem_singleton.mp remaining]
  exact edgeMotion_nonzero triangle 2

/-- The actual exterior turn at an original triangle vertex is the complement of its interior opening. -/
private def vertexTurn (triangle : Triangle) (vertex : Fin 3) : Lifted 1 :=
  Lifted.compose (Lifted.halfTurn unitPositive)
    (Lifted.positiveTurn unitPositive ((dissection triangle).directionAt vertex)).inverse

/-- The native scan at two subsegments of one original edge has exactly zero lifted turn. -/
private theorem nativeTurn_of_sameEdge (triangle : Triangle) {region : Region triangle.boundaryLoop}
    {metric : Field} {depth : Nat} (sources : PeriodSources region metric depth)
    (index : Fin region.triangles.sourceTransitions.length)
    (same : let part := region.triangles.sourceTransitions.get index; part.1.edge = part.2.edge) :
    (nativeCornerScan sources.jets sources.winding sources.windingPaid (matchedSlot region index)).traversal.turn =
      Lifted.zero unitPositive := by
  let part := region.triangles.sourceTransitions.get index
  have members := region.triangles.sourceTransition_edges index
  have firstNonzero := sourceMotion_nonzero triangle region members.1
  have lastNonzero := sourceMotion_nonzero triangle region members.2
  let first := motionDirection (edgeMotion part.1.edge) firstNonzero
  let last := motionDirection (edgeMotion part.2.edge) lastNonzero
  have sameDirection : first = last := Direction.ext
    (congrArg (fun edge => Direction.normalizedPair (motionPair (edgeMotion edge))) same)
  have relative : Direction.multiply unitPositive last Direction.one.opposite = first.opposite := by
    rw [sameDirection, Direction.multiply_comm, Direction.multiply_opposite_left, Direction.one_multiply]
  have distinct : (Direction.one : Direction 1).opposite ≠ Direction.one := fun equal =>
    Direction.not_upper_opposite_one (equal.symm ▸ Direction.upper_one)
  exact (sourceTurn_of_opening sources index Direction.one.opposite firstNonzero lastNonzero relative
    distinct).trans (Lifted.compose_inverse (Lifted.halfTurn unitPositive))

/-- The matched native scan at an original triangle vertex keeps its exact signed exterior complement. -/
private theorem nativeTurn_of_vertex (triangle : Triangle) {region : Region triangle.boundaryLoop}
    {metric : Field} {depth : Nat} (sources : PeriodSources region metric depth)
    (index : Fin region.triangles.sourceTransitions.length) (vertex : Fin 3)
    (first : (region.triangles.sourceTransitions.get index).1.edge =
      triangle.boundaryEdge (Corner.previousPosition vertex))
    (last : (region.triangles.sourceTransitions.get index).2.edge = triangle.boundaryEdge vertex) :
    (nativeCornerScan sources.jets sources.winding sources.windingPaid (matchedSlot region index)).traversal.turn =
      vertexTurn triangle vertex := by
  let interior := dissection triangle
  let incoming := edgeMotion (triangle.boundaryEdge (Corner.previousPosition vertex))
  let outgoing := edgeMotion (triangle.boundaryEdge vertex)
  let opening : Direction 1 := interior.directionAt vertex
  have incomingNonzero := edgeMotion_nonzero triangle (Corner.previousPosition vertex)
  have outgoingNonzero := edgeMotion_nonzero triangle vertex
  have firstNonzero : edgeMotion (region.triangles.sourceTransitions.get index).1.edge ≠ ⟨0, 0⟩ :=
    fun zero => incomingNonzero ((congrArg edgeMotion first).symm.trans zero)
  have lastNonzero : edgeMotion (region.triangles.sourceTransitions.get index).2.edge ≠ ⟨0, 0⟩ :=
    fun zero => outgoingNonzero ((congrArg edgeMotion last).symm.trans zero)
  have firstDirection : motionDirection (edgeMotion (region.triangles.sourceTransitions.get index).1.edge)
      firstNonzero = motionDirection incoming incomingNonzero :=
    Direction.ext (congrArg (fun edge => Direction.normalizedPair (motionPair (edgeMotion edge))) first)
  have lastDirection : motionDirection (edgeMotion (region.triangles.sourceTransitions.get index).2.edge)
      lastNonzero = motionDirection outgoing outgoingNonzero :=
    Direction.ext (congrArg (fun edge => Direction.normalizedPair (motionPair (edgeMotion edge))) last)
  have opening_eq : opening = Gram.euclidean.direction Gram.euclidean_positive outgoing (opposite incoming)
      outgoingNonzero (opposite_nonzero _ incomingNonzero) := by
    apply Direction.ext
    have reads := congrArg Direction.value (interior.directionAt_eq Gram.euclidean_positive vertex)
    refine reads.trans ?_
    exact congrArg (fun pair : Pair Rational 1 => Direction.normalizedPair pair)
      (congrArg₂ (fun first last => (Gram.euclidean.turn first last : Pair Rational 1))
        (outgoing_eq triangle vertex) (backwards_eq triangle vertex))
  have relative : Direction.multiply unitPositive
      (motionDirection (edgeMotion (region.triangles.sourceTransitions.get index).2.edge) lastNonzero)
      opening = (motionDirection (edgeMotion (region.triangles.sourceTransitions.get index).1.edge)
        firstNonzero).opposite := by
    rw [firstDirection, lastDirection]
    exact (congrArg (Direction.multiply unitPositive (motionDirection outgoing outgoingNonzero)) opening_eq).trans
      (euclideanOpening_read incoming outgoing incomingNonzero outgoingNonzero)
  have distinct : opening ≠ Direction.one := by
    intro equal
    have upper := interior.directionAt_im_pos vertex
    change 0 < opening.value.im at upper
    rw [equal] at upper
    exact upper.false
  exact sourceTurn_of_opening sources index opening firstNonzero lastNonzero relative distinct

/-- Read a change of original edge position as the exterior turn at the outgoing vertex. -/
private def labeledTurn (triangle : Triangle) (pair : Edge × Edge) : Lifted 1 :=
  if pair.1.position = pair.2.position then Lifted.zero unitPositive
  else if pair.2.position = 0 then vertexTurn triangle 0
  else if pair.2.position = 1 then vertexTurn triangle 1
  else vertexTurn triangle 2

/-- The label read for an unchanged directed edge is zero. -/
private theorem labeledTurn_same (triangle : Triangle) (edge : Edge) :
    labeledTurn triangle (edge, edge) = Lifted.zero unitPositive := by
  unfold labeledTurn
  exact ite_eq_left rfl

/-- The original cyclic edge change reads the exterior turn at its true vertex. -/
private theorem labeledTurn_vertex (triangle : Triangle) (vertex : Fin 3) :
    labeledTurn triangle (triangle.boundaryEdge (Corner.previousPosition vertex), triangle.boundaryEdge vertex) =
      vertexTurn triangle vertex := by
  rcases Purelib.Data.Fin.Cases.three vertex with rfl | rfl | rfl <;> rfl

/-- The exact source transition labels have one occurrence of each true vertex. -/
private theorem transition_labels (triangle : Triangle) (region : Region triangle.boundaryLoop) :
    let word := region.triangles.sourceTransitions
    let cuts := region.sweep.axis.coordinates
    let repeats (edge : Edge) := (edge.segments cuts region.triangles.events).length - 1
    let first := triangle.boundaryEdge 0
    let next := triangle.boundaryEdge 1
    let last := triangle.boundaryEdge 2
    word.map (fun pair => (pair.1.edge, pair.2.edge)) =
      List.replicate (repeats first) (first, first) ++ ([(first, next)] ++
        (List.replicate (repeats next) (next, next) ++ ([(next, last)] ++
          (List.replicate (repeats last) (last, last) ++ [(last, first)])))) :=
  region.triangles.sourceTransitions_threeEdges rfl (triangle.boundaryEdge 0) (triangle.boundaryEdge 1)
    (triangle.boundaryEdge 2) (region.sweep.edges_eq.trans triangle.boundaryLoop_edges) rfl rfl rfl

/-- The original matched scan has the lift determined by its complete source labels. -/
private theorem matchedTurn_eq_labeled (triangle : Triangle) {region : Region triangle.boundaryLoop}
    {metric : Field} {depth : Nat} (sources : PeriodSources region metric depth)
    (index : Fin region.triangles.sourceTransitions.length) :
    let pair := region.triangles.sourceTransitions.get index
    (nativeCornerScan sources.jets sources.winding sources.windingPaid (matchedSlot region index)).traversal.turn =
      labeledTurn triangle (pair.1.edge, pair.2.edge) := by
  let entry := region.triangles.sourceTransitions.get index
  let pair : Edge × Edge := (entry.1.edge, entry.2.edge)
  have member : pair ∈ region.triangles.sourceTransitions.map (fun part => (part.1.edge, part.2.edge)) :=
    Map.mem_map.mpr ⟨entry, List.getElem_mem index.isLt, rfl⟩
  rw [transition_labels triangle region] at member
  have straight {edge : Edge} {count : Nat} (inside : pair ∈ List.replicate count (edge, edge)) :
      (nativeCornerScan sources.jets sources.winding sources.windingPaid (matchedSlot region index)).traversal.turn =
        labeledTurn triangle pair := by
    have equal := Membership.eq_of_mem_replicate inside
    have same : entry.1.edge = entry.2.edge :=
      (congrArg Prod.fst equal).trans (congrArg Prod.snd equal).symm
    exact (nativeTurn_of_sameEdge triangle sources index same).trans
      ((congrArg (labeledTurn triangle) equal).trans (labeledTurn_same triangle edge)).symm
  have corner (vertex : Fin 3)
      (equal : pair = (triangle.boundaryEdge (Corner.previousPosition vertex), triangle.boundaryEdge vertex)) :
      (nativeCornerScan sources.jets sources.winding sources.windingPaid (matchedSlot region index)).traversal.turn =
        labeledTurn triangle pair := by
    exact (nativeTurn_of_vertex triangle sources index vertex (congrArg Prod.fst equal) (congrArg Prod.snd equal)).trans
      ((congrArg (labeledTurn triangle) equal).trans (labeledTurn_vertex triangle vertex)).symm
  change _ = labeledTurn triangle pair
  rcases Membership.mem_append.mp member with first | rest
  · exact straight first
  rcases Membership.mem_append.mp rest with next | rest
  · exact corner 1 (Membership.mem_singleton.mp next)
  rcases Membership.mem_append.mp rest with second | rest
  · exact straight second
  rcases Membership.mem_append.mp rest with next | rest
  · exact corner 2 (Membership.mem_singleton.mp next)
  rcases Membership.mem_append.mp rest with third | final
  · exact straight third
  · exact corner 0 (Membership.mem_singleton.mp final)

/-- Compose the three exact complements of the original triangle's half-turn interior sum. -/
private theorem vertexTurns_full (triangle : Triangle) :
    Lifted.compose (vertexTurn triangle 1) (Lifted.compose (vertexTurn triangle 2) (vertexTurn triangle 0)) =
      Lifted.fullTurn unitPositive := by
  let saved := dissection triangle
  let a := Lifted.positiveTurn unitPositive (saved.directionAt 0)
  let b := Lifted.positiveTurn unitPositive (saved.directionAt 1)
  let c := Lifted.positiveTurn unitPositive (saved.directionAt 2)
  let h := Lifted.halfTurn unitPositive
  have total : Lifted.compose (Lifted.compose a b) c = h :=
    saved.liftedSum_eq_halfTurn Gram.euclidean_positive
  have cycle : Lifted.compose b (Lifted.compose c a) = h := by
    rw [← Lifted.compose_assoc b c a, Lifted.compose_comm (Lifted.compose b c) a, ← Lifted.compose_assoc a b c]
    exact total
  change Lifted.compose (Lifted.compose h b.inverse)
    (Lifted.compose (Lifted.compose h c.inverse) (Lifted.compose h a.inverse)) = _
  rw [Lifted.compose_interchange h c.inverse h a.inverse,
    Lifted.compose_interchange h b.inverse (Lifted.compose h h) (Lifted.compose c.inverse a.inverse),
    ← Lifted.inverse_compose_eq c a, ← Lifted.inverse_compose_eq b (Lifted.compose c a),
    cycle, ← Lifted.compose_assoc h h h, Lifted.compose_assoc (Lifted.compose h h) h h.inverse,
    Lifted.compose_inverse, Lifted.compose_zero]
  exact Lifted.halfTurn_compose unitPositive

/-- The original source word has zero subdivisions and the three exact exterior complements. -/
private theorem labeledSum_full (triangle : Triangle) (region : Region triangle.boundaryLoop) :
    Lifted.sum unitPositive (labeledTurn triangle)
      (region.triangles.sourceTransitions.map (fun pair => (pair.1.edge, pair.2.edge))) =
        Lifted.fullTurn unitPositive := by
  rw [transition_labels triangle region]
  have straight (edge : Edge) (count : Nat) :
      Lifted.sum unitPositive (labeledTurn triangle) (List.replicate count (edge, edge)) =
        Lifted.zero unitPositive :=
    (Lifted.sum_congr unitPositive _ _ _ (fun entry inside => by
      rw [Membership.eq_of_mem_replicate inside]
      exact labeledTurn_same triangle edge)).trans (Lifted.sum_zero unitPositive _)
  simp only [Lifted.sum_append, straight, Lifted.zero_compose, Lifted.sum_singleton]
  rw [show labeledTurn triangle (triangle.boundaryEdge 0, triangle.boundaryEdge 1) = vertexTurn triangle 1
      from labeledTurn_vertex triangle 1,
    show labeledTurn triangle (triangle.boundaryEdge 1, triangle.boundaryEdge 2) = vertexTurn triangle 2
      from labeledTurn_vertex triangle 2,
    show labeledTurn triangle (triangle.boundaryEdge 2, triangle.boundaryEdge 0) = vertexTurn triangle 0
      from labeledTurn_vertex triangle 0]
  exact vertexTurns_full triangle

/-- The Euler count uses the same retained affine scans after permuting their actual exterior slots. -/
private theorem matchedSum_euler {loops : List (List (Point Rational))} {region : Region loops} {metric : Field}
    {depth : Nat} (sources : PeriodSources region metric depth) :
    Lifted.sum unitPositive (fun index =>
      (nativeCornerScan sources.jets sources.winding sources.windingPaid (matchedSlot region index)).traversal.turn)
      (List.ofFn fun index : Fin region.triangles.sourceTransitions.length => index) =
        Lifted.integerTurns unitPositive region.triangles.mesh.triangulation.eulerCharacteristic := by
  let turn := fun slot => (nativeCornerScan sources.jets sources.winding sources.windingPaid slot).traversal.turn
  let actual := region.surface.exteriorTransitions
  let read := fun index : Fin actual.length => (actual.get index).1
  have permutation := region.exteriorClockBijection.ofFn_perm read
  have order : List.ofFn read =
      region.surface.boundary.decomposition.components.flatMap (fun component => component.nodes) := by
    have readback : List.ofFn read = actual.map Prod.fst :=
      (OfFn.Basic.map_ofFn (transform := Prod.fst)
        (function := fun index : Fin actual.length => actual[index.val]'index.isLt)).symm.trans
        (congrArg (List.map Prod.fst) (OfFn.Basic.ofFn_getElem actual))
    exact readback.trans region.surface.exteriorTransitions_first
  have mapped : Lifted.sum unitPositive (fun index => turn (matchedSlot region index))
      (List.ofFn fun index : Fin region.triangles.sourceTransitions.length => index) =
        Lifted.sum unitPositive turn (List.ofFn read) :=
    (Lifted.sum_map unitPositive turn (matchedSlot region) _).symm.trans (by
      rw [OfFn.Basic.map_ofFn]
      exact Lifted.sum_permutation unitPositive turn permutation)
  let scans := sources.winding.exteriorScans sources.windingPaid
  let slots := region.surface.boundary.decomposition.components.flatMap (fun component => component.nodes)
  have same := Lifted.sum_congr unitPositive slots
    turn (fun slot => (scans.values.get slot).traversal.turn) (fun slot _ =>
      (nativeCornerScan_turn sources.jets sources.winding sources.windingPaid slot).trans
        (congrArg (fun scan => scan.traversal.turn) (scans.original slot)).symm)
  exact mapped.trans ((congrArg (Lifted.sum unitPositive turn) order).trans
    (same.trans (sources.winding.winding sources.windingPaid scans)))

/-- The exact vertical polygon of an original prepared oriented parameter triangle has Euler characteristic one.

The retained exterior matching and affine fan evidence identify the independent
incidence count with the original three vertex turns. Extra clock cuts keep
their original side directions and contribute zero.
-/
public theorem euler_eq_one (triangle : Triangle) {region : Region triangle.boundaryLoop} {metric : Field}
    {depth : Nat} (sources : PeriodSources region metric depth) :
    region.triangles.mesh.triangulation.eulerCharacteristic = 1 := by
  let labels := fun (pair : SourceSegment × SourceSegment) => (pair.1.edge, pair.2.edge)
  let word := region.triangles.sourceTransitions
  let indices := List.ofFn fun index : Fin word.length => index
  let native := fun index : Fin word.length =>
    (nativeCornerScan sources.jets sources.winding sources.windingPaid (matchedSlot region index)).traversal.turn
  have source : Lifted.sum unitPositive native indices = Lifted.fullTurn unitPositive :=
    (Lifted.sum_congr unitPositive indices _ _ (fun index _ => matchedTurn_eq_labeled triangle sources index)).trans
      ((Lifted.sum_getElem unitPositive (fun pair => labeledTurn triangle (labels pair)) word).trans
        ((Lifted.sum_map unitPositive (labeledTurn triangle) labels word).symm.trans (labeledSum_full triangle region)))
  exact congrArg Lifted.winding ((matchedSum_euler sources).symm.trans source)

end Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Triangle
