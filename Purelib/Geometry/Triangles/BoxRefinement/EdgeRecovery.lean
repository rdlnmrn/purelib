module

public import Purelib.Geometry.Triangles.BoxRefinement.EdgePairing
-- The later dependent readbacks reduce the original retained cut data.
public import Purelib.Geometry.Triangles.Containment.Decision
public import Purelib.Geometry.Triangles.InteriorPoint
public import Purelib.Geometry.Triangles.AffineCut
-- The corner search retains the existing finite-avoidance sample and caches.
public import Purelib.Geometry.Projective.Hermitian.Box.Sample
-- The original box-side coordinates require the affine-cut reading body.
-- The local source-index correspondence reduces the original triangle-cut source tables.
import Purelib.Topology.Polygon.Stokes
import Purelib.Geometry.Triangles.Crossing.Chain
public import Purelib.Geometry.Rational.Box.Gaussian.Corners
public import Purelib.Geometry.Polygons.SignedArea.CoordinateFan
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.List.Membership
import Purelib.Data.List.Map
import Purelib.Data.List.Flatten
import Purelib.Data.List.Nodup
import Purelib.Data.List.Permutation
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Geometry.Triangles.SignedArea

/-! # Recovery and transport of original indexed edges

Cached candidates and their retained line-cut witnesses identify original
seam descendants and coincident-endpoint loops.
-/

public section

namespace Purelib.Geometry.Triangles.BoxRefinement

open Purelib.Data.List
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point
open Purelib.Geometry.Plane.Point.Vector (displacement)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Gaussian
open Purelib.Geometry.Triangles.Crossing.Chain (point)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)
open Purelib.Topology.Mesh
open Purelib.Topology.Polygon.Stokes (EdgeReordering OrientedEdge OrientedTriangle pairedEdgeOccurrences)
open Purelib.Topology.Surface.Sewing
open Purelib.Geometry.Triangles.SignedArea (coordinateTriangleArea)
open Purelib.Geometry.Polygons.SignedArea
open Purelib.Geometry.Projective.Hermitian (HermitianForm distanceSqForm)

set_option genInjectivity false in
/-- One candidate pair and its cached target-crossing and local-flip check. -/
structure RecoveryCandidate (faces : List CoordinateTriangle) (targetFirst targetLast : Canonical) where
  /-- The first selected original shared-edge coordinate. -/ first : Canonical
  /-- The last selected original shared-edge coordinate. -/ last : Canonical
  /-- The two actual ordered occurrences in the supplied face list. -/ pair : EdgePair first last faces
  /-- The two cached computations on the actual target and selected pair. -/
  prepared : pair.RecoveryPreparation targetFirst targetLast
  /-- The preparation was computed from these original inputs. -/
  prepared_eq : prepared = pair.prepareRecovery targetFirst targetLast
  /-- The check retains the actual result of those cached computations. -/
  checked : pair.RecoveryCheck prepared
  /-- The retained check is the decision on the same preparation. -/
  checked_eq : checked = prepared.check

constructive_injectivity RecoveryCandidate

/-- Compute each returned pair's target and flip preparation once, retaining every outcome. -/
@[expose] def recoveryCandidates (faces : List CoordinateTriangle) (targetFirst targetLast : Canonical) :
    List (RecoveryCandidate faces targetFirst targetLast) :=
  (edgeCandidates faces).map fun ⟨first, last, pair⟩ =>
    let prepared := pair.prepareRecovery targetFirst targetLast
    let checked := prepared.check
    ⟨first, last, pair, prepared, rfl, checked, rfl⟩

/-- Every retained edge candidate has a corresponding cached recovery attempt.

The original endpoint and occurrence-pair record is the same dependent value;
the target and flip checks are the computations retained by that attempt.
-/
theorem recoveryCandidates_contains (faces : List CoordinateTriangle) (targetFirst targetLast : Canonical)
    (candidate : EdgeCandidate faces) (member : candidate ∈ edgeCandidates faces) :
    ∃ entry ∈ recoveryCandidates faces targetFirst targetLast,
      (⟨entry.first, entry.last, entry.pair⟩ : EdgeCandidate faces) = candidate := by
  rcases candidate with ⟨first, last, pair⟩
  let prepared := pair.prepareRecovery targetFirst targetLast
  let checked := prepared.check
  let entry : RecoveryCandidate faces targetFirst targetLast := ⟨first, last, pair, prepared, rfl, checked, rfl⟩
  refine ⟨entry, ?_, rfl⟩
  change entry ∈ (edgeCandidates faces).map (fun ⟨first, last, pair⟩ =>
    let prepared := pair.prepareRecovery targetFirst targetLast
    let checked := prepared.check
    ⟨first, last, pair, prepared, rfl, checked, rfl⟩)
  exact Map.mem_map_of_mem member

set_option genInjectivity false in
/-- A ready candidate in its original ordered finite attempt list. -/
structure RecoveryLocation {faces : List CoordinateTriangle} {targetFirst targetLast : Canonical}
    (candidates : List (RecoveryCandidate faces targetFirst targetLast)) where
  /-- The retained attempts preceding the selected candidate. -/
  before : List (RecoveryCandidate faces targetFirst targetLast)
  /-- The selected candidate and the same cached preparation and check. -/
  selected : RecoveryCandidate faces targetFirst targetLast
  /-- The retained attempts following the selected candidate. -/
  after : List (RecoveryCandidate faces targetFirst targetLast)
  /-- The original attempt list retains its exact ordered decomposition. -/
  split_eq : candidates = before ++ selected :: after
  /-- The same selected check certifies a strict target crossing and a valid local flip. -/
  ready : selected.checked.Ready

constructive_injectivity RecoveryLocation

set_option genInjectivity false in
/-- A finite ready-candidate search or a proof that every supplied attempt is not ready. -/
inductive RecoverySearch {faces : List CoordinateTriangle} {targetFirst targetLast : Canonical}
    (candidates : List (RecoveryCandidate faces targetFirst targetLast)) where
  /-- The first ready candidate with its original list decomposition. -/
  | found (location : RecoveryLocation candidates)
  /-- No supplied candidate's stored check is ready. -/
  | exhausted (reject : ∀ candidate ∈ candidates, ¬ candidate.checked.Ready)

constructive_injectivity RecoverySearch

/-- Search cached candidate checks in their original order without repeating either intersection test.

Exhaustion concerns only the supplied finite list. Its unready entries retain
their distinct disjoint, boundary or inconclusive results; exhaustion alone
is not evidence of geometric impossibility or of enumeration completeness.
-/
def locateRecovery {faces : List CoordinateTriangle} {targetFirst targetLast : Canonical} :
    (candidates : List (RecoveryCandidate faces targetFirst targetLast)) → RecoverySearch candidates
  | [] => .exhausted (by intro candidate member; nomatch member)
  | candidate :: rest =>
      letI := candidate.checked.readyDecision
      if ready : candidate.checked.Ready then
        .found ⟨[], candidate, rest, rfl, ready⟩
      else
        match locateRecovery rest with
        | .found location => .found ⟨candidate :: location.before, location.selected, location.after,
            congrArg (List.cons candidate) location.split_eq, location.ready⟩
        | .exhausted reject => .exhausted (by
            intro other member
            cases member with
            | head => exact ready
            | tail _ member => exact reject other member)

/-- Apply the selected actual cached local flip to the same previous refinement. -/
def RecoveryLocation.refine {faces : List CoordinateTriangle} {targetFirst targetLast : Canonical}
    {candidates : List (RecoveryCandidate faces targetFirst targetLast)}
    (location : RecoveryLocation candidates) {original : CoordinateTriangle}
    (previous : Refinement original faces) :
    Refinement original (location.selected.pair.left.before ++
      ((⟨location.selected.first, location.selected.pair.left.opposite,
          location.selected.pair.right.opposite⟩ : CoordinateTriangle) ::
        (location.selected.pair.right.before ++
          (⟨location.selected.pair.left.opposite, location.selected.last,
            location.selected.pair.right.opposite⟩ : CoordinateTriangle) :: location.selected.pair.right.after))) :=
  location.selected.checked.refine location.ready previous

/-- A nonparallel crossing with a non-strict retained parameter excludes every strict crossing. -/
theorem DiagonalCrossing.Attempt.noStrict_of_nonparallel {a b c d : Canonical}
    (work : DiagonalCrossing.Attempt a b c d) (nonzero : work.parameters.denominator ≠ 0)
    (selected : DiagonalCrossing a b c d) (notStrict : ¬ selected.Strict) :
    ∀ other : DiagonalCrossing a b c d, ¬ other.Strict := by
  intro other strict
  have selectedTimes := work.parameters.of_crossing nonzero selected
  have otherTimes := work.parameters.of_crossing nonzero other
  have firstEq : selected.firstTime = other.firstTime := selectedTimes.1.symm.trans otherTimes.1
  have secondEq : selected.secondTime = other.secondTime := selectedTimes.2.symm.trans otherTimes.2
  apply notStrict
  exact ⟨by rw [firstEq]; exact strict.1, by rw [firstEq]; exact strict.2.1,
    by rw [secondEq]; exact strict.2.2.1, by rw [secondEq]; exact strict.2.2.2⟩

set_option genInjectivity false in
/-- Strict crossing, proven exclusion, or an unresolved parallel intersection attempt. -/
inductive DiagonalCrossing.StrictDecision {a b c d : Canonical} (work : DiagonalCrossing.Attempt a b c d) where
  /-- A retained bounded crossing has four strict interior parameter bounds. -/
  | crossing (value : DiagonalCrossing a b c d) (strict : value.Strict)
  /-- No bounded crossing of the same segments has all four strict bounds. -/
  | excluded (reject : ∀ value : DiagonalCrossing a b c d, ¬ value.Strict)
  /-- A zero determinant leaves other strict crossings unresolved. -/
  | unresolved (zero : work.parameters.denominator = 0)

constructive_injectivity DiagonalCrossing.StrictDecision

/-- Classify one retained crossing using the attempt's original determinant and parameters. -/
@[expose] def DiagonalCrossing.StrictDecision.ofCrossing {a b c d : Canonical}
    (work : DiagonalCrossing.Attempt a b c d) (value : DiagonalCrossing a b c d) :
    DiagonalCrossing.StrictDecision work := by
  if strict : value.Strict then
    exact .crossing value strict
  else if zero : work.parameters.denominator = 0 then
    exact .unresolved zero
  else
    exact .excluded (work.noStrict_of_nonparallel zero value strict)

/-- Classify strict crossing from the same retained bounded-intersection decision.

A nonparallel non-strict crossing has unique parameters and excludes all
strict crossings. Parallel non-strict or unresolved cases remain inconclusive;
a disjointness certificate excludes every bounded crossing directly.
-/
@[expose] def DiagonalCrossing.Attempt.strictDecision {a b c d : Canonical}
    (work : DiagonalCrossing.Attempt a b c d) (result : DiagonalCrossing.Intersection work) :
    DiagonalCrossing.StrictDecision work :=
  match result with
  | .computed value => DiagonalCrossing.StrictDecision.ofCrossing work value.val
  | .endpoint _ _ value _ => DiagonalCrossing.StrictDecision.ofCrossing work value
  | .disjoint reject => .excluded (fun value _ => reject value)
  | .unresolved zero _ _ _ _ _ _ => .unresolved zero

set_option genInjectivity false in
/-- The replacement diagonal's cached strict-target intersection decision for one retained candidate. -/
structure RecoveryCandidate.ProgressPreparation {faces : List CoordinateTriangle} {targetFirst targetLast : Canonical}
    (candidate : RecoveryCandidate faces targetFirst targetLast) where
  /-- The target segment against the candidate's actual replacement diagonal. -/
  attempt : DiagonalCrossing.Attempt targetFirst candidate.pair.left.opposite
    targetLast candidate.pair.right.opposite
  /-- The retained computation uses the same target and candidate coordinates. -/
  attempt_eq : attempt = DiagonalCrossing.attempt targetFirst candidate.pair.left.opposite
    targetLast candidate.pair.right.opposite
  /-- The original bounded-intersection result on the retained attempt. -/
  result : DiagonalCrossing.Intersection attempt
  /-- The stored bounded decision is computed from that same attempt. -/
  result_eq : result = attempt.intersection
  /-- The strict-intersection classification consumes the same retained result. -/
  decision : DiagonalCrossing.StrictDecision attempt
  /-- The stored strict decision is computed from that same result. -/
  decision_eq : decision = attempt.strictDecision result

constructive_injectivity RecoveryCandidate.ProgressPreparation

/-- Compute the candidate's replacement-diagonal intersection once and retain its strict decision. -/
@[expose] def RecoveryCandidate.prepareProgress {faces : List CoordinateTriangle} {targetFirst targetLast : Canonical}
    (candidate : RecoveryCandidate faces targetFirst targetLast) : candidate.ProgressPreparation :=
  let attempt := DiagonalCrossing.attempt targetFirst candidate.pair.left.opposite
    targetLast candidate.pair.right.opposite
  let result := attempt.intersection
  let decision := attempt.strictDecision result
  ⟨attempt, rfl, result, rfl, decision, rfl⟩

set_option genInjectivity false in
/-- A local progress check on the same cached target-crossing flip and replacement diagonal.

A clear replacement proves only that this replacement has no strict
intersection with the target. Recovery identifies the exact target endpoints.
Neither branch proves that other edge occurrences are unchanged or that a
global crossing-count measure decreases.
-/
inductive RecoveryCandidate.ProgressCheck {faces : List CoordinateTriangle} {targetFirst targetLast : Canonical}
    {candidate : RecoveryCandidate faces targetFirst targetLast} (prepared : candidate.ProgressPreparation) where
  /-- The original target-crossing flip check was not ready. -/
  | initialIncomplete (reject : ¬ candidate.checked.Ready)
  /-- The actual replacement diagonal is the target segment in either direction. -/
  | recovered (ready : candidate.checked.Ready)
      (same : (candidate.pair.left.opposite = targetFirst ∧ candidate.pair.right.opposite = targetLast) ∨
        (candidate.pair.left.opposite = targetLast ∧ candidate.pair.right.opposite = targetFirst))
  /-- The replacement still has a strict target crossing. -/
  | crossed (ready : candidate.checked.Ready)
      (crossing : DiagonalCrossing targetFirst candidate.pair.left.opposite targetLast candidate.pair.right.opposite)
      (strict : crossing.Strict)
  /-- A parallel replacement intersection remains unresolved. -/
  | unresolved (ready : candidate.checked.Ready) (zero : prepared.attempt.parameters.denominator = 0)
  /-- The actual replacement has no strict bounded intersection with the target. -/
  | clear (ready : candidate.checked.Ready)
      (reject : ∀ crossing : DiagonalCrossing targetFirst candidate.pair.left.opposite
        targetLast candidate.pair.right.opposite, ¬ crossing.Strict)

constructive_injectivity RecoveryCandidate.ProgressCheck

/-- Check target recovery or strict replacement crossing using the same retained decisions. -/
@[expose] def RecoveryCandidate.ProgressPreparation.check {faces : List CoordinateTriangle}
    {targetFirst targetLast : Canonical}
    {candidate : RecoveryCandidate faces targetFirst targetLast} (prepared : candidate.ProgressPreparation) :
    candidate.ProgressCheck prepared := by
  letI := candidate.checked.readyDecision
  if ready : candidate.checked.Ready then
    if same : (candidate.pair.left.opposite = targetFirst ∧ candidate.pair.right.opposite = targetLast) ∨
        (candidate.pair.left.opposite = targetLast ∧ candidate.pair.right.opposite = targetFirst) then
      exact .recovered ready same
    else
      match prepared.decision with
      | .crossing value strict => exact .crossed ready value strict
      | .excluded reject => exact .clear ready reject
      | .unresolved zero => exact .unresolved ready zero
  else exact .initialIncomplete ready

/-- A progress check can replay its flip when the target is recovered or the replacement is clear. -/
@[expose] def RecoveryCandidate.ProgressCheck.Ready {faces : List CoordinateTriangle}
    {targetFirst targetLast : Canonical}
    {candidate : RecoveryCandidate faces targetFirst targetLast} {prepared : candidate.ProgressPreparation} :
    candidate.ProgressCheck prepared → Prop
  | .recovered _ _ => True
  | .clear _ _ => True
  | _ => False

/-- Decide whether the retained progress check admits its local flip. -/
@[expose] def RecoveryCandidate.ProgressCheck.readyDecision {faces : List CoordinateTriangle}
    {targetFirst targetLast : Canonical}
    {candidate : RecoveryCandidate faces targetFirst targetLast} {prepared : candidate.ProgressPreparation}
    (checked : candidate.ProgressCheck prepared) : Decidable checked.Ready := by
  cases checked <;> dsimp only [Ready] <;> infer_instance

/-- Replay a locally checked progress step with the same prior refinement and cached crossing. -/
def RecoveryCandidate.ProgressCheck.refine {faces : List CoordinateTriangle} {targetFirst targetLast : Canonical}
    {candidate : RecoveryCandidate faces targetFirst targetLast} {prepared : candidate.ProgressPreparation}
    (checked : candidate.ProgressCheck prepared) (ready : checked.Ready)
    {original : CoordinateTriangle} (previous : Refinement original faces) :
    Refinement original (candidate.pair.left.before ++
      ((⟨candidate.first, candidate.pair.left.opposite, candidate.pair.right.opposite⟩ : CoordinateTriangle) ::
        (candidate.pair.right.before ++
          (⟨candidate.pair.left.opposite, candidate.last, candidate.pair.right.opposite⟩ : CoordinateTriangle) ::
            candidate.pair.right.after))) :=
  match checked with
  | .recovered oldReady _ => candidate.checked.refine oldReady previous
  | .clear oldReady _ => candidate.checked.refine oldReady previous
  | .initialIncomplete _ => ready.elim
  | .crossed _ _ _ => ready.elim
  | .unresolved _ _ => ready.elim

/-- A swept point strictly inside a retained edge forces that face to have zero signed area.

Every actual face occurrence of the sweep is considered. A nondegenerate face
therefore cannot retain an edge spanning the target after this sweep. Degenerate
occurrences remain possible, and a later sweep need not preserve this property.
-/
theorem PointSweep.strict_edge_area_zero {target : Canonical} {faces : List CoordinateTriangle}
    (work : PointSweep target faces) (face : CoordinateTriangle) (member : face ∈ work.leaves)
    {a b c : Canonical} (cycle : CyclicFace face a b c)
    (position : DiagonalCrossing.SegmentPosition target a b)
    (lower : 0 < position.time) (upper : position.time < 1) :
    coordinateTriangleArea face.first face.second face.third = 0 := by
  have inside : FaceContains face (point target) := (cycle.cover _).mpr (by
    rw [← position.reading]
    exact LiesOnTriangle.segment position.time position.lower position.upper
      (vertices_inside (point a) (point b) (point c)).1
      (vertices_inside (point a) (point b) (point c)).2.1)
  have vertex := (cycle.vertex).mp (work.saturated face member inside)
  rw [cycle.area]
  rcases vertex with first | second | third
  · have factor := (edge_signed_factors a b c target position.time position.reading).1
    have zero : coordinateTriangleArea a target c = 0 := by
      rw [← first]
      dsimp only [coordinateTriangleArea]
      simp only [Fraction.Field.div_eq_mul_inv_direct]
      ring1
    rw [zero] at factor
    apply Fraction.Field.mul_right_cancel_of_ne lower.ne'
    calc
      coordinateTriangleArea a b c * position.time = position.time * coordinateTriangleArea a b c := by ring1
      _ = 0 := factor.symm
      _ = 0 * position.time := by ring1
  · have factor := (edge_signed_factors a b c target position.time position.reading).2
    have zero : coordinateTriangleArea target b c = 0 := by
      rw [← second]
      dsimp only [coordinateTriangleArea]
      simp only [Fraction.Field.div_eq_mul_inv_direct]
      ring1
    rw [zero] at factor
    apply Fraction.Field.mul_right_cancel_of_ne (Arithmetic.sub_pos_direct upper).ne'
    calc
      coordinateTriangleArea a b c * (1 - position.time) =
          (1 - position.time) * coordinateTriangleArea a b c := by ring1
      _ = 0 := factor.symm
      _ = 0 * (1 - position.time) := by ring1
  · have zero := position.area_zero
    rw [← third] at zero
    have reverse : coordinateTriangleArea a b c = -coordinateTriangleArea a c b := by
      dsimp only [coordinateTriangleArea]
      simp only [Fraction.Field.div_eq_mul_inv_direct]
      ring1
    rw [reverse, zero]
    ring1

/-- Nonnegative summands of a zero rational sum are themselves zero. -/
theorem nonnegative_pair_zero {x y : Rational} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (sum : x + y = 0) : x = 0 ∧ y = 0 := by
  have xle : x ≤ 0 := by
    calc
      x = x + 0 := by ring1
      _ ≤ x + y := Arithmetic.add_le_add_direct (Basic.le_refl x) hy
      _ = 0 := sum
  have yle : y ≤ 0 := by
    calc
      y = 0 + y := by ring1
      _ ≤ x + y := Arithmetic.add_le_add_direct hx (Basic.le_refl y)
      _ = 0 := sum
  exact ⟨Basic.le_antisymm x 0 xle hx, Basic.le_antisymm y 0 yle hy⟩

/-- A nonzero weight in a zero nonnegative combination selects a zero coordinate. -/
theorem weighted_zero_coordinates {a b c x y z : Rational}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (sum : a * x + b * y + c * z = 0) :
    (a ≠ 0 → x = 0) ∧ (b ≠ 0 → y = 0) ∧ (c ≠ 0 → z = 0) := by
  have ax := Arithmetic.mul_nonneg_direct ha hx
  have by' := Arithmetic.mul_nonneg_direct hb hy
  have cz := Arithmetic.mul_nonneg_direct hc hz
  have ab : 0 ≤ a * x + b * y := by
    calc
      0 = 0 + 0 := by ring1
      _ ≤ a * x + b * y := Arithmetic.add_le_add_direct ax by'
  have outer := nonnegative_pair_zero ab cz sum
  have inner := nonnegative_pair_zero ax by' outer.1
  refine ⟨?_, ?_, ?_⟩
  · intro nonzero
    apply Fraction.Field.mul_right_cancel_of_ne nonzero
    calc
      x * a = a * x := by ring1
      _ = 0 := inner.1
      _ = 0 * a := by ring1
  · intro nonzero
    apply Fraction.Field.mul_right_cancel_of_ne nonzero
    calc
      y * b = b * y := by ring1
      _ = 0 := inner.2
      _ = 0 * b := by ring1
  · intro nonzero
    apply Fraction.Field.mul_right_cancel_of_ne nonzero
    calc
      z * c = c * z := by ring1
      _ = 0 := outer.2
      _ = 0 * c := by ring1

/-- An on-line bounded point of a one-sided nonconstant segment is an endpoint.

The selected half-plane contains both original endpoints. The segment's line
readings are distinct, so a strictly interior zero would force both endpoint
readings to vanish, contradicting that retained distinction.
-/
theorem DiagonalCrossing.SegmentPosition.endpoint_of_half
    {lineFirst lineLast first last middle : Canonical}
    (position : DiagonalCrossing.SegmentPosition middle first last) (side : Bool)
    (firstHalf : 0 ≤ AffineCut.reading side lineFirst lineLast first)
    (lastHalf : 0 ≤ AffineCut.reading side lineFirst lineLast last)
    (onLine : AffineCut.level lineFirst lineLast middle = 0)
    (distinct : AffineCut.level lineFirst lineLast first ≠ AffineCut.level lineFirst lineLast last) :
    middle = first ∨ middle = last := by
  by_cases start : position.time = 0
  · left
    have reading := position.line_eq
    rw [start, Rational.Affine.line_zero] at reading
    exact reading.symm
  by_cases finish : position.time = 1
  · right
    have reading := position.line_eq
    rw [finish, Rational.Affine.line_one] at reading
    exact reading.symm
  have complement : 1 - position.time ≠ 0 := by
    intro zero
    apply finish
    calc
      position.time = 1 - (1 - position.time) := by ring1
      _ = 1 := by rw [zero]; ring1
  have affine := AffineCut.reading_affine side lineFirst lineLast first last position.time
  rw [position.line_eq, AffineCut.level_zero onLine] at affine
  have sum : (1 - position.time) * AffineCut.reading side lineFirst lineLast first +
      position.time * AffineCut.reading side lineFirst lineLast last + 0 * (0 : Rational) = 0 := by
    calc
      _ = AffineCut.reading side lineFirst lineLast first + position.time *
          (AffineCut.reading side lineFirst lineLast last - AffineCut.reading side lineFirst lineLast first) := by
        ring1
      _ = 0 := affine.symm
  have zero := weighted_zero_coordinates (Arithmetic.sub_nonneg_direct position.upper) position.lower
    (by decide) firstHalf lastHalf (by decide) sum
  have firstZero := AffineCut.reading_zero (zero.1 complement)
  have lastZero := AffineCut.reading_zero (zero.2.1 start)
  exact (distinct (firstZero.trans lastZero.symm)).elim

/-- Completion data for the same paired original edge traces.

Whole and double-split cases already retain their ordered pairs. Each mixed
case additionally retains the actual whole opposite pair and the loop at its
coincident split endpoint, indexed by the exact original pairing result.
-/
@[expose] def CutEdgePairing.Completion {lineFirst lineLast a b : Canonical}
    {leftFaces rightFaces leaves : List CoordinateTriangle} :
    CutEdgePairing lineFirst lineLast a b leftFaces rightFaces leaves → Type
  | .whole _ => PUnit
  | .split _ _ _ _ _ _ _ => PUnit
  | .leftSplit middle _ _ _ _ _ _ _ _ _ =>
      EdgePair b a leaves × EdgeLocation middle middle leaves
  | .rightSplit _ _ _ _ middle _ _ _ _ _ =>
      EdgePair b a leaves × EdgeLocation middle middle leaves

/-- Resolve mixed edge traces using their original one-sided and on-line evidence.

The returned completion is indexed by the supplied actual pairing, retaining
its original positions, local occurrences, and half-plane evidence. Mixed
cases construct the whole opposite pair and keep the degenerate endpoint loop.
-/
@[expose] def LineCuts.Ordered.completePairing {lineFirst lineLast a b : Canonical}
    {leftFace rightFace : CoordinateTriangle}
    {leftCut : AffineCut.Cut lineFirst lineLast leftFace}
    {leftWork : {value : Σ leaves, Refinement leftFace leaves // value = cutFace leftCut}}
    {rightCut : AffineCut.Cut lineFirst lineLast rightFace}
    {rightWork : {value : Σ leaves, Refinement rightFace leaves // value = cutFace rightCut}}
    {faces : List CoordinateTriangle} {work : LineCuts lineFirst lineLast faces}
    (ordered : LineCuts.Ordered leftFace leftCut leftWork rightFace rightCut rightWork work)
    (pairing : CutEdgePairing lineFirst lineLast a b leftWork.val.1 rightWork.val.1 work.leaves) :
    pairing.Completion := by
  cases pairing with
  | whole pair => exact PUnit.unit
  | split middle leftPosition rightPosition onLine distinct firstPair lastPair => exact PUnit.unit
  | leftSplit middle position onLine distinct firstEdge lastEdge rightEdge side rightFirstHalf rightLastHalf =>
      have endpoint := position.endpoint_of_half side rightLastHalf rightFirstHalf onLine distinct
      if start : middle = a then
        have loop := firstEdge
        rw [start] at loop
        have whole := lastEdge
        rw [start] at whole
        have lifted := ordered.leftEntry.liftEdge loop
        change EdgePair b a work.leaves × EdgeLocation middle middle work.leaves
        exact ⟨ordered.liftPair whole rightEdge,
          Eq.mpr (congrArg (fun vertex => EdgeLocation vertex vertex work.leaves) start) lifted⟩
      else
        have finish : middle = b := endpoint.resolve_left start
        have whole := firstEdge
        rw [finish] at whole
        have loop := lastEdge
        rw [finish] at loop
        have lifted := ordered.leftEntry.liftEdge loop
        change EdgePair b a work.leaves × EdgeLocation middle middle work.leaves
        exact ⟨ordered.liftPair whole rightEdge,
          Eq.mpr (congrArg (fun vertex => EdgeLocation vertex vertex work.leaves) finish) lifted⟩
  | rightSplit leftEdge side leftFirstHalf leftLastHalf middle position onLine distinct firstEdge lastEdge =>
      have endpoint := position.endpoint_of_half side leftLastHalf leftFirstHalf onLine distinct
      if start : middle = b then
        have loop := firstEdge
        rw [start] at loop
        have whole := lastEdge
        rw [start] at whole
        have lifted := ordered.rightEntry.liftEdge loop
        change EdgePair b a work.leaves × EdgeLocation middle middle work.leaves
        exact ⟨ordered.liftPair leftEdge whole,
          Eq.mpr (congrArg (fun vertex => EdgeLocation vertex vertex work.leaves) start) lifted⟩
      else
        have finish : middle = a := endpoint.resolve_left start
        have whole := firstEdge
        rw [finish] at whole
        have loop := lastEdge
        rw [finish] at loop
        have lifted := ordered.rightEntry.liftEdge loop
        change EdgePair b a work.leaves × EdgeLocation middle middle work.leaves
        exact ⟨ordered.liftPair leftEdge whole,
          Eq.mpr (congrArg (fun vertex => EdgeLocation vertex vertex work.leaves) finish) lifted⟩

/-- Completing a left split at its first endpoint retains the first child as the loop. -/
theorem LineCuts.Ordered.completeLeftSplit_start {lineFirst lineLast a b middle : Canonical}
    {leftFace rightFace : CoordinateTriangle}
    {leftCut : AffineCut.Cut lineFirst lineLast leftFace}
    {leftWork : {value : Σ leaves, Refinement leftFace leaves // value = cutFace leftCut}}
    {rightCut : AffineCut.Cut lineFirst lineLast rightFace}
    {rightWork : {value : Σ leaves, Refinement rightFace leaves // value = cutFace rightCut}}
    {faces : List CoordinateTriangle} {work : LineCuts lineFirst lineLast faces}
    (ordered : LineCuts.Ordered leftFace leftCut leftWork rightFace rightCut rightWork work)
    (position : DiagonalCrossing.SegmentPosition middle a b)
    (onLine : AffineCut.level lineFirst lineLast middle = 0)
    (distinct : AffineCut.level lineFirst lineLast a ≠ AffineCut.level lineFirst lineLast b)
    (firstEdge : EdgeLocation a middle leftWork.val.1) (lastEdge : EdgeLocation middle b leftWork.val.1)
    (rightEdge : EdgeLocation b a rightWork.val.1) (sign : Bool)
    (rightFirst : 0 ≤ AffineCut.reading sign lineFirst lineLast b)
    (rightLast : 0 ≤ AffineCut.reading sign lineFirst lineLast a) (start : middle = a) :
    let pairing := CutEdgePairing.leftSplit (leaves := work.leaves) middle position onLine distinct
      firstEdge lastEdge rightEdge sign rightFirst rightLast
    let complete := ordered.completePairing pairing
    complete.1.left.faceIndex = (ordered.leftEntry.liftEdge lastEdge).faceIndex ∧
      complete.1.rightFaceIndex = (ordered.rightEntry.liftEdge rightEdge).faceIndex ∧
      complete.2.faceIndex = (ordered.leftEntry.liftEdge firstEdge).faceIndex := by
  cases start
  dsimp only [LineCuts.Ordered.completePairing]
  rw [dite_eq_left rfl]
  exact ⟨(ordered.liftPair_faceIndices lastEdge rightEdge).1,
    (ordered.liftPair_faceIndices lastEdge rightEdge).2, rfl⟩

/-- Completing a left split at its last endpoint retains the last child as the loop. -/
theorem LineCuts.Ordered.completeLeftSplit_finish {lineFirst lineLast a b middle : Canonical}
    {leftFace rightFace : CoordinateTriangle}
    {leftCut : AffineCut.Cut lineFirst lineLast leftFace}
    {leftWork : {value : Σ leaves, Refinement leftFace leaves // value = cutFace leftCut}}
    {rightCut : AffineCut.Cut lineFirst lineLast rightFace}
    {rightWork : {value : Σ leaves, Refinement rightFace leaves // value = cutFace rightCut}}
    {faces : List CoordinateTriangle} {work : LineCuts lineFirst lineLast faces}
    (ordered : LineCuts.Ordered leftFace leftCut leftWork rightFace rightCut rightWork work)
    (position : DiagonalCrossing.SegmentPosition middle a b)
    (onLine : AffineCut.level lineFirst lineLast middle = 0)
    (distinct : AffineCut.level lineFirst lineLast a ≠ AffineCut.level lineFirst lineLast b)
    (firstEdge : EdgeLocation a middle leftWork.val.1) (lastEdge : EdgeLocation middle b leftWork.val.1)
    (rightEdge : EdgeLocation b a rightWork.val.1) (sign : Bool)
    (rightFirst : 0 ≤ AffineCut.reading sign lineFirst lineLast b)
    (rightLast : 0 ≤ AffineCut.reading sign lineFirst lineLast a) (finish : middle = b) :
    let pairing := CutEdgePairing.leftSplit (leaves := work.leaves) middle position onLine distinct
      firstEdge lastEdge rightEdge sign rightFirst rightLast
    let complete := ordered.completePairing pairing
    complete.1.left.faceIndex = (ordered.leftEntry.liftEdge firstEdge).faceIndex ∧
      complete.1.rightFaceIndex = (ordered.rightEntry.liftEdge rightEdge).faceIndex ∧
      complete.2.faceIndex = (ordered.leftEntry.liftEdge lastEdge).faceIndex := by
  cases finish
  have notStart : b ≠ a := by
    intro same
    exact distinct (congrArg (AffineCut.level lineFirst lineLast) same.symm)
  dsimp only [LineCuts.Ordered.completePairing]
  rw [dite_eq_right notStart]
  exact ⟨(ordered.liftPair_faceIndices firstEdge rightEdge).1,
    (ordered.liftPair_faceIndices firstEdge rightEdge).2, rfl⟩

/-- Completing a right split at its first endpoint retains the first child as the loop. -/
theorem LineCuts.Ordered.completeRightSplit_start {lineFirst lineLast a b middle : Canonical}
    {leftFace rightFace : CoordinateTriangle}
    {leftCut : AffineCut.Cut lineFirst lineLast leftFace}
    {leftWork : {value : Σ leaves, Refinement leftFace leaves // value = cutFace leftCut}}
    {rightCut : AffineCut.Cut lineFirst lineLast rightFace}
    {rightWork : {value : Σ leaves, Refinement rightFace leaves // value = cutFace rightCut}}
    {faces : List CoordinateTriangle} {work : LineCuts lineFirst lineLast faces}
    (ordered : LineCuts.Ordered leftFace leftCut leftWork rightFace rightCut rightWork work)
    (leftEdge : EdgeLocation a b leftWork.val.1) (sign : Bool)
    (leftFirst : 0 ≤ AffineCut.reading sign lineFirst lineLast a)
    (leftLast : 0 ≤ AffineCut.reading sign lineFirst lineLast b)
    (position : DiagonalCrossing.SegmentPosition middle b a)
    (onLine : AffineCut.level lineFirst lineLast middle = 0)
    (distinct : AffineCut.level lineFirst lineLast b ≠ AffineCut.level lineFirst lineLast a)
    (firstEdge : EdgeLocation b middle rightWork.val.1) (lastEdge : EdgeLocation middle a rightWork.val.1)
    (start : middle = b) :
    let pairing := CutEdgePairing.rightSplit (leaves := work.leaves) leftEdge sign leftFirst leftLast
      middle position onLine distinct firstEdge lastEdge
    let complete := ordered.completePairing pairing
    complete.1.left.faceIndex = (ordered.leftEntry.liftEdge leftEdge).faceIndex ∧
      complete.1.rightFaceIndex = (ordered.rightEntry.liftEdge lastEdge).faceIndex ∧
      complete.2.faceIndex = (ordered.rightEntry.liftEdge firstEdge).faceIndex := by
  cases start
  dsimp only [LineCuts.Ordered.completePairing]
  rw [dite_eq_left rfl]
  exact ⟨(ordered.liftPair_faceIndices leftEdge lastEdge).1,
    (ordered.liftPair_faceIndices leftEdge lastEdge).2, rfl⟩

/-- Completing a right split at its last endpoint retains the last child as the loop. -/
theorem LineCuts.Ordered.completeRightSplit_finish {lineFirst lineLast a b middle : Canonical}
    {leftFace rightFace : CoordinateTriangle}
    {leftCut : AffineCut.Cut lineFirst lineLast leftFace}
    {leftWork : {value : Σ leaves, Refinement leftFace leaves // value = cutFace leftCut}}
    {rightCut : AffineCut.Cut lineFirst lineLast rightFace}
    {rightWork : {value : Σ leaves, Refinement rightFace leaves // value = cutFace rightCut}}
    {faces : List CoordinateTriangle} {work : LineCuts lineFirst lineLast faces}
    (ordered : LineCuts.Ordered leftFace leftCut leftWork rightFace rightCut rightWork work)
    (leftEdge : EdgeLocation a b leftWork.val.1) (sign : Bool)
    (leftFirst : 0 ≤ AffineCut.reading sign lineFirst lineLast a)
    (leftLast : 0 ≤ AffineCut.reading sign lineFirst lineLast b)
    (position : DiagonalCrossing.SegmentPosition middle b a)
    (onLine : AffineCut.level lineFirst lineLast middle = 0)
    (distinct : AffineCut.level lineFirst lineLast b ≠ AffineCut.level lineFirst lineLast a)
    (firstEdge : EdgeLocation b middle rightWork.val.1) (lastEdge : EdgeLocation middle a rightWork.val.1)
    (finish : middle = a) :
    let pairing := CutEdgePairing.rightSplit (leaves := work.leaves) leftEdge sign leftFirst leftLast
      middle position onLine distinct firstEdge lastEdge
    let complete := ordered.completePairing pairing
    complete.1.left.faceIndex = (ordered.leftEntry.liftEdge leftEdge).faceIndex ∧
      complete.1.rightFaceIndex = (ordered.rightEntry.liftEdge firstEdge).faceIndex ∧
      complete.2.faceIndex = (ordered.rightEntry.liftEdge lastEdge).faceIndex := by
  cases finish
  have notStart : a ≠ b := by
    intro same
    exact distinct (congrArg (AffineCut.level lineFirst lineLast) same.symm)
  dsimp only [LineCuts.Ordered.completePairing]
  rw [dite_eq_right notStart]
  exact ⟨(ordered.liftPair_faceIndices leftEdge firstEdge).1,
    (ordered.liftPair_faceIndices leftEdge firstEdge).2, rfl⟩

/-- The completed pair and loop occurrences cover both ordered side-position lists.

In mixed cases the original split-side order records whether its first or
last child is the retained endpoint loop. The opposite side stays whole.
-/
@[expose] def CutEdgePairing.CompletedSidePositions {lineFirst lineLast a b : Canonical}
    {leftFaces rightFaces leaves : List CoordinateTriangle} :
    (pairing : CutEdgePairing lineFirst lineLast a b leftFaces rightFaces leaves) → pairing.Completion →
      List (Fin leaves.length) → List (Fin leaves.length) → Prop
  | .whole pair, _, left, right => left = [pair.left.faceIndex] ∧ right = [pair.rightFaceIndex]
  | .split _ _ _ _ _ firstPair lastPair, _, left, right =>
      left = [firstPair.left.faceIndex, lastPair.left.faceIndex] ∧
        right = [lastPair.rightFaceIndex, firstPair.rightFaceIndex]
  | .leftSplit middle _ _ _ _ _ _ _ _ _, complete, left, right =>
      (middle = a ∧ left = [complete.2.faceIndex, complete.1.left.faceIndex] ∧
        right = [complete.1.rightFaceIndex]) ∨
      (middle = b ∧ left = [complete.1.left.faceIndex, complete.2.faceIndex] ∧
        right = [complete.1.rightFaceIndex])
  | .rightSplit _ _ _ _ middle _ _ _ _ _, complete, left, right =>
      (middle = b ∧ left = [complete.1.left.faceIndex] ∧
        right = [complete.2.faceIndex, complete.1.rightFaceIndex]) ∨
      (middle = a ∧ left = [complete.1.left.faceIndex] ∧
        right = [complete.1.rightFaceIndex, complete.2.faceIndex])

/-- Transport completed-position evidence to the same pairing viewed through an equality. -/
theorem CutEdgePairing.completedSidePositions_reindex {lineFirst lineLast a b : Canonical}
    {leftFaces rightFaces leaves : List CoordinateTriangle}
    {pairing other : CutEdgePairing lineFirst lineLast a b leftFaces rightFaces leaves}
    (same : pairing = other) (completion : pairing.Completion) (left right : List (Fin leaves.length))
    (positions : pairing.CompletedSidePositions completion left right) :
    other.CompletedSidePositions (Eq.mp (congrArg CutEdgePairing.Completion same) completion) left right := by
  cases same
  exact positions

/-- Completing the paired local traces retains all pair and endpoint-loop face positions. -/
theorem LineCuts.Ordered.pairLocalTraces_completedSidePositions {lineFirst lineLast a b : Canonical}
    {leftFace rightFace : CoordinateTriangle}
    {leftCut : AffineCut.Cut lineFirst lineLast leftFace}
    {leftWork : {value : Σ leaves, Refinement leftFace leaves // value = cutFace leftCut}}
    {rightCut : AffineCut.Cut lineFirst lineLast rightFace}
    {rightWork : {value : Σ leaves, Refinement rightFace leaves // value = cutFace rightCut}}
    {faces : List CoordinateTriangle} {work : LineCuts lineFirst lineLast faces}
    (ordered : LineCuts.Ordered leftFace leftCut leftWork rightFace rightCut rightWork work)
    (left : CutEdgeTrace lineFirst lineLast a b leftWork.val.1)
    (right : CutEdgeTrace lineFirst lineLast b a rightWork.val.1) :
    let pairing := ordered.pairLocalTraces left right
    pairing.CompletedSidePositions (ordered.completePairing pairing)
      (left.faceIndices.map (fun index => (ordered.leftEntry.liftLeaf index).val))
      (right.faceIndices.map (fun index => (ordered.rightEntry.liftLeaf index).val)) := by
  cases left with
  | whole leftEdge leftSign leftFirst leftLast =>
      cases right with
      | whole rightEdge rightSign rightFirst rightLast =>
          exact ordered.pairLocalTraces_sidePositions (.whole leftEdge leftSign leftFirst leftLast)
            (.whole rightEdge rightSign rightFirst rightLast)
      | split middle position onLine distinct firstEdge lastEdge =>
          have endpoint := position.endpoint_of_half leftSign leftLast leftFirst onLine distinct
          rcases endpoint with start | finish
          · have indices := ordered.completeRightSplit_start leftEdge leftSign leftFirst leftLast
              position onLine distinct firstEdge lastEdge start
            refine Or.inl ⟨start, ?_, ?_⟩
            · exact congrArg (fun index => [index])
                ((ordered.leftEntry.liftEdge_faceIndex leftEdge).symm.trans indices.1.symm)
            · exact congrArg₂ List.cons
                ((ordered.rightEntry.liftEdge_faceIndex firstEdge).symm.trans indices.2.2.symm)
                (congrArg₂ List.cons
                  ((ordered.rightEntry.liftEdge_faceIndex lastEdge).symm.trans indices.2.1.symm) rfl)
          · have indices := ordered.completeRightSplit_finish leftEdge leftSign leftFirst leftLast
              position onLine distinct firstEdge lastEdge finish
            refine Or.inr ⟨finish, ?_, ?_⟩
            · exact congrArg (fun index => [index])
                ((ordered.leftEntry.liftEdge_faceIndex leftEdge).symm.trans indices.1.symm)
            · exact congrArg₂ List.cons
                ((ordered.rightEntry.liftEdge_faceIndex firstEdge).symm.trans indices.2.1.symm)
                (congrArg₂ List.cons
                  ((ordered.rightEntry.liftEdge_faceIndex lastEdge).symm.trans indices.2.2.symm) rfl)
  | split middle position onLine distinct firstEdge lastEdge =>
      cases right with
      | whole rightEdge rightSign rightFirst rightLast =>
          have endpoint := position.endpoint_of_half rightSign rightLast rightFirst onLine distinct
          rcases endpoint with start | finish
          · have indices := ordered.completeLeftSplit_start position onLine distinct firstEdge lastEdge
              rightEdge rightSign rightFirst rightLast start
            refine Or.inl ⟨start, ?_, ?_⟩
            · exact congrArg₂ List.cons
                ((ordered.leftEntry.liftEdge_faceIndex firstEdge).symm.trans indices.2.2.symm)
                (congrArg₂ List.cons
                  ((ordered.leftEntry.liftEdge_faceIndex lastEdge).symm.trans indices.1.symm) rfl)
            · exact congrArg (fun index => [index])
                ((ordered.rightEntry.liftEdge_faceIndex rightEdge).symm.trans indices.2.1.symm)
          · have indices := ordered.completeLeftSplit_finish position onLine distinct firstEdge lastEdge
              rightEdge rightSign rightFirst rightLast finish
            refine Or.inr ⟨finish, ?_, ?_⟩
            · exact congrArg₂ List.cons
                ((ordered.leftEntry.liftEdge_faceIndex firstEdge).symm.trans indices.1.symm)
                (congrArg₂ List.cons
                  ((ordered.leftEntry.liftEdge_faceIndex lastEdge).symm.trans indices.2.2.symm) rfl)
            · exact congrArg (fun index => [index])
                ((ordered.rightEntry.liftEdge_faceIndex rightEdge).symm.trans indices.2.1.symm)
      | split rightMiddle rightPosition rightLine rightDistinct rightFirst rightLast =>
          have same := position.unique_on_line_reverse rightPosition distinct onLine rightLine
          cases same
          exact ordered.pairLocalTraces_sidePositions (.split middle position onLine distinct firstEdge lastEdge)
            (.split middle rightPosition rightLine rightDistinct rightFirst rightLast)

set_option genInjectivity false in
/-- The original two selected cuts, their paired traces and endpoint completion for one input edge pair. -/
structure LineCuts.PairStep {lineFirst lineLast first last : Canonical} {faces : List CoordinateTriangle}
    (work : LineCuts lineFirst lineLast faces) (pair : EdgePair first last faces) where
  /-- The cached affine cut for the pair's earlier face occurrence. -/
  leftCut : AffineCut.Cut lineFirst lineLast pair.left.face
  /-- The local refinement work for the earlier face's cached cut. -/
  leftWork : {value : Σ leaves, Refinement pair.left.face leaves // value = cutFace leftCut}
  /-- The cached affine cut for the pair's later face occurrence. -/
  rightCut : AffineCut.Cut lineFirst lineLast pair.right.face
  /-- The local refinement work for the later face's cached cut. -/
  rightWork : {value : Σ leaves, Refinement pair.right.face leaves // value = cutFace rightCut}
  /-- The ordered line-cut entries selecting both face occurrences. -/
  ordered : LineCuts.Ordered pair.left.face leftCut leftWork pair.right.face rightCut rightWork work
  /-- The paired local cut-edge traces for the opposite-edge pair. -/
  pairing : CutEdgePairing lineFirst lineLast last first leftWork.val.1 rightWork.val.1 work.leaves
  /-- The endpoint completion data for the paired cut-edge traces. -/
  completion : pairing.Completion

/-- Carry an actual original opposite-edge pair through all cuts in the same traversal.

The source pair supplies the two ordered face occurrences. The result retains
their original cached cuts and local work, the classified child pairs, and
completion data for endpoint cases including the degenerate loop. No new
neighbor search or geometric witness is assumed.
-/
@[expose] def LineCuts.transportEdgePair {lineFirst lineLast first last : Canonical} {faces : List CoordinateTriangle}
    (work : LineCuts lineFirst lineLast faces) (pair : EdgePair first last faces) : work.PairStep pair := by
  let selected := work.selectEdgePair pair
  let ordered := selected.2.2.2.2
  let pairing := ordered.pairTraces pair.left.cycle pair.right.cycle
  exact ⟨selected.1, selected.2.1, selected.2.2.1, selected.2.2.2.1,
    ordered, pairing, ordered.completePairing pairing⟩

/-- Transport retains the original pair's two displayed source occurrence positions. -/
theorem LineCuts.transportEdgePair_indices {lineFirst lineLast first last : Canonical}
    {faces : List CoordinateTriangle} (work : LineCuts lineFirst lineLast faces)
    (pair : EdgePair first last faces) :
    let retained := work.transportEdgePair pair
    retained.ordered.leftIndex = pair.left.before.length ∧
      retained.ordered.rightIndex = pair.left.before.length + (pair.right.before.length + 1) :=
  work.selectEdgePair_indices pair

/-- Actual pair transport traces both original indexed sides through their selected cut entries.

The stored pair determines the selected entry indices, and its indexed seam
retains both cyclic side occurrences. The resulting local trace positions
lift to the descendants of those same sides without coordinate-based search.
-/
theorem IndexedSeamPair.transport_localTrace_sources {lineFirst lineLast : Canonical}
    {faces : List CoordinateTriangle} (work : LineCuts lineFirst lineLast faces)
    (seam : IndexedSeamPair faces) :
    let retained := work.transportEdgePair seam.pair
    let ordered := retained.ordered
    (ordered.leftEntry.localTrace seam.pair.left.cycle).faceIndices.map
        (fun index => (ordered.leftEntry.liftLeaf index).val) =
      (ordered.leftEntry.sideSources seam.reverseSide.val.first).map (fun item => item.val.source) ∧
    (ordered.rightEntry.localTrace seam.pair.right.cycle).faceIndices.map
        (fun index => (ordered.rightEntry.liftLeaf index).val) =
      (ordered.rightEntry.sideSources seam.forwardSide.val.first).map (fun item => item.val.source) := by
  let retained := work.transportEdgePair seam.pair
  let ordered := retained.ordered
  have positions := work.transportEdgePair_indices seam.pair
  have leftPosition : ordered.leftEntry.index = seam.reverseSide.val.source.val :=
    ordered.leftEntry_index.trans (positions.1.trans (congrArg Fin.val seam.leftIndex))
  have rightPosition : ordered.rightEntry.index = seam.forwardSide.val.source.val :=
    ordered.rightEntry_index.trans (positions.2.trans (congrArg Fin.val seam.rightIndex))
  have reverseReading : sourceCoordinates faces seam.reverseSide.val = (seam.last, seam.first) :=
    seam.seam.property.1.trans (congrArg Prod.swap seam.coordinates)
  exact ⟨ordered.leftEntry.localTrace_indexedSide seam.reverseSide leftPosition seam.pair.left.cycle reverseReading,
    ordered.rightEntry.localTrace_indexedSide seam.forwardSide rightPosition seam.pair.right.cycle seam.coordinates⟩

/-- Actual pair transport reads both original indexed sides' ordered child coordinates.

Each local trace and its indexed descendant list come from the same selected
original cut entry. The forward and reverse source sides remain distinct even
when any of their coordinates coincide.
-/
theorem IndexedSeamPair.transport_localTrace_coordinates {lineFirst lineLast : Canonical}
    {faces : List CoordinateTriangle} (work : LineCuts lineFirst lineLast faces)
    (seam : IndexedSeamPair faces) :
    let retained := work.transportEdgePair seam.pair
    let ordered := retained.ordered
    (ordered.leftEntry.localTrace seam.pair.left.cycle).coordinates =
      (ordered.leftEntry.sideSources seam.reverseSide.val.first).map
        (fun item => sourceCoordinates work.leaves item.val) ∧
    (ordered.rightEntry.localTrace seam.pair.right.cycle).coordinates =
      (ordered.rightEntry.sideSources seam.forwardSide.val.first).map
        (fun item => sourceCoordinates work.leaves item.val) := by
  let retained := work.transportEdgePair seam.pair
  let ordered := retained.ordered
  have positions := work.transportEdgePair_indices seam.pair
  have leftPosition : ordered.leftEntry.index = seam.reverseSide.val.source.val :=
    ordered.leftEntry_index.trans (positions.1.trans (congrArg Fin.val seam.leftIndex))
  have rightPosition : ordered.rightEntry.index = seam.forwardSide.val.source.val :=
    ordered.rightEntry_index.trans (positions.2.trans (congrArg Fin.val seam.rightIndex))
  have reverseReading : sourceCoordinates faces seam.reverseSide.val = (seam.last, seam.first) :=
    seam.seam.property.1.trans (congrArg Prod.swap seam.coordinates)
  exact ⟨ordered.leftEntry.localTrace_indexedSide_coordinates
      seam.reverseSide leftPosition seam.pair.left.cycle reverseReading,
    ordered.rightEntry.localTrace_indexedSide_coordinates
      seam.forwardSide rightPosition seam.pair.right.cycle seam.coordinates⟩

/-- Actual whole and double-split pair outputs retain the two original indexed side descendants.

The pair transport selects both original cut entries and uses their cached
local traces. Their indexed side lists stay in original directed order; mixed
endpoint cases remain explicitly open for the retained loop correspondence.
-/
theorem IndexedSeamPair.transport_pairedSidePositions {lineFirst lineLast : Canonical}
    {faces : List CoordinateTriangle} (work : LineCuts lineFirst lineLast faces)
    (seam : IndexedSeamPair faces) :
    let retained := work.transportEdgePair seam.pair
    let ordered := retained.ordered
    retained.pairing.PairedSidePositions
      ((ordered.leftEntry.sideSources seam.reverseSide.val.first).map (fun item => item.val.source))
      ((ordered.rightEntry.sideSources seam.forwardSide.val.first).map (fun item => item.val.source)) := by
  let retained := work.transportEdgePair seam.pair
  let ordered := retained.ordered
  have positions := ordered.pairLocalTraces_sidePositions
    (ordered.leftEntry.localTrace seam.pair.left.cycle) (ordered.rightEntry.localTrace seam.pair.right.cycle)
  have indexed := seam.transport_localTrace_sources work
  exact Eq.mp (congrArg₂ (fun left right => (ordered.pairLocalTraces
    (ordered.leftEntry.localTrace seam.pair.left.cycle)
    (ordered.rightEntry.localTrace seam.pair.right.cycle)).PairedSidePositions left right)
      indexed.1 indexed.2) positions

/-- Actual completed pair transport retains both indexed side lists, including endpoint loops.

The original pair selects both cached entries. Whole and double-split pairs,
and either mixed endpoint completion, retain the indexed descendants in their
original directed order. Side tags remain on the same source lists.
-/
theorem IndexedSeamPair.transport_completedSidePositions {lineFirst lineLast : Canonical}
    {faces : List CoordinateTriangle} (work : LineCuts lineFirst lineLast faces)
    (seam : IndexedSeamPair faces) :
    let retained := work.transportEdgePair seam.pair
    let ordered := retained.ordered
    retained.pairing.CompletedSidePositions retained.completion
      ((ordered.leftEntry.sideSources seam.reverseSide.val.first).map (fun item => item.val.source))
      ((ordered.rightEntry.sideSources seam.forwardSide.val.first).map (fun item => item.val.source)) := by
  let retained := work.transportEdgePair seam.pair
  let ordered := retained.ordered
  let pairing := ordered.pairLocalTraces (ordered.leftEntry.localTrace seam.pair.left.cycle)
    (ordered.rightEntry.localTrace seam.pair.right.cycle)
  have positions := ordered.pairLocalTraces_completedSidePositions
    (ordered.leftEntry.localTrace seam.pair.left.cycle) (ordered.rightEntry.localTrace seam.pair.right.cycle)
  have indexed := seam.transport_localTrace_sources work
  exact Eq.mp (congrArg₂ (fun left right => pairing.CompletedSidePositions (ordered.completePairing pairing) left right)
      indexed.1 indexed.2) positions

/-- Actual pair transport retains both indexed descendant lists' directed coordinates. -/
theorem IndexedSeamPair.transport_sideCoordinates {lineFirst lineLast : Canonical}
    {faces : List CoordinateTriangle} (work : LineCuts lineFirst lineLast faces)
    (seam : IndexedSeamPair faces) :
    let retained := work.transportEdgePair seam.pair
    let ordered := retained.ordered
    retained.pairing.SideCoordinates
      ((ordered.leftEntry.sideSources seam.reverseSide.val.first).map
        (fun item => sourceCoordinates work.leaves item.val))
      ((ordered.rightEntry.sideSources seam.forwardSide.val.first).map
        (fun item => sourceCoordinates work.leaves item.val)) := by
  let retained := work.transportEdgePair seam.pair
  let ordered := retained.ordered
  let pairing := ordered.pairLocalTraces (ordered.leftEntry.localTrace seam.pair.left.cycle)
    (ordered.rightEntry.localTrace seam.pair.right.cycle)
  have readings := ordered.pairLocalTraces_sideCoordinates
    (ordered.leftEntry.localTrace seam.pair.left.cycle) (ordered.rightEntry.localTrace seam.pair.right.cycle)
  have indexed := seam.transport_localTrace_coordinates work
  exact Eq.mp (congrArg₂ (fun left right => pairing.SideCoordinates left right) indexed.1 indexed.2) readings

/-- Retain the indexed output pair when actual pair transport leaves both sides whole.

The result uses the exact `PairStep` pair and the two retained descendant
side occurrences. The equalities supplied to the singleton constructor are
proved by the same actual pair transport, including coincident coordinates.
-/
@[expose] def IndexedSeamPair.transport_wholeIndexed {lineFirst lineLast : Canonical}
    {faces : List CoordinateTriangle} (work : LineCuts lineFirst lineLast faces)
    (seam : IndexedSeamPair faces) (pair : EdgePair seam.first seam.last work.leaves)
    (same : (work.transportEdgePair seam.pair).pairing = .whole pair) : IndexedSeamPair work.leaves := by
  let retained := work.transportEdgePair seam.pair
  let ordered := retained.ordered
  let reverse := ordered.leftEntry.sideSources seam.reverseSide.val.first
  let forward := ordered.rightEntry.sideSources seam.forwardSide.val.first
  have positions := seam.transport_pairedSidePositions work
  have readings := seam.transport_sideCoordinates work
  have positionsWhole : (CutEdgePairing.whole (leftFaces := retained.leftWork.val.1)
      (rightFaces := retained.rightWork.val.1) pair).PairedSidePositions
      (reverse.map (fun side => side.val.source)) (forward.map (fun side => side.val.source)) :=
    Eq.mp (congrArg (fun value => value.PairedSidePositions
      (reverse.map (fun side => side.val.source)) (forward.map (fun side => side.val.source))) same) positions
  have readingsWhole : (CutEdgePairing.whole (leftFaces := retained.leftWork.val.1)
      (rightFaces := retained.rightWork.val.1) pair).SideCoordinates
      (reverse.map (fun side => sourceCoordinates work.leaves side.val))
      (forward.map (fun side => sourceCoordinates work.leaves side.val)) :=
    Eq.mp (congrArg (fun value => value.SideCoordinates
      (reverse.map (fun side => sourceCoordinates work.leaves side.val))
      (forward.map (fun side => sourceCoordinates work.leaves side.val))) same) readings
  exact IndexedSeamPair.ofSingletonSides pair reverse forward positionsWhole.1 positionsWhole.2
    readingsWhole.1 readingsWhole.2

/-- The indexed whole output retains the exact pair produced by the original transport. -/
theorem IndexedSeamPair.transport_wholeIndexed_pair {lineFirst lineLast : Canonical}
    {faces : List CoordinateTriangle} (work : LineCuts lineFirst lineLast faces)
    (seam : IndexedSeamPair faces) (pair : EdgePair seam.first seam.last work.leaves)
    (same : (work.transportEdgePair seam.pair).pairing = .whole pair) :
    let result := seam.transport_wholeIndexed work pair same
    (⟨result.first, result.last, result.pair⟩ : EdgeCandidate work.leaves) = ⟨seam.first, seam.last, pair⟩ := by
  unfold IndexedSeamPair.transport_wholeIndexed
  apply IndexedSeamPair.ofSingletonSides_pair

/-- The indexed whole output keeps both side occurrences from the actual selected entries. -/
theorem IndexedSeamPair.transport_wholeIndexed_sources {lineFirst lineLast : Canonical}
    {faces : List CoordinateTriangle} (work : LineCuts lineFirst lineLast faces)
    (seam : IndexedSeamPair faces) (pair : EdgePair seam.first seam.last work.leaves)
    (same : (work.transportEdgePair seam.pair).pairing = .whole pair) :
    let retained := work.transportEdgePair seam.pair
    let ordered := retained.ordered
    let result := seam.transport_wholeIndexed work pair same
    result.reverseSide ∈ ordered.leftEntry.sideSources seam.reverseSide.val.first ∧
      result.forwardSide ∈ ordered.rightEntry.sideSources seam.forwardSide.val.first := by
  unfold IndexedSeamPair.transport_wholeIndexed
  exact ⟨IndexedSeamPair.ofSingletonSides_reverse_mem _ _ _ _ _ _ _,
    IndexedSeamPair.ofSingletonSides_forward_mem _ _ _ _ _ _ _⟩

/-- Retain both indexed output pairs when the actual pair transport splits both sides.

The result uses the two actual `PairStep` pairs and the ordered descendant
side objects from the same selected cut entries; no side is recovered from
coordinate equality.
-/
@[expose] def IndexedSeamPair.transport_splitIndexed {lineFirst lineLast : Canonical}
    {faces : List CoordinateTriangle} (work : LineCuts lineFirst lineLast faces)
    (seam : IndexedSeamPair faces) (middle : Canonical)
    (leftPosition : DiagonalCrossing.SegmentPosition middle seam.last seam.first)
    (rightPosition : DiagonalCrossing.SegmentPosition middle seam.first seam.last)
    (onLine : AffineCut.level lineFirst lineLast middle = 0)
    (distinct : AffineCut.level lineFirst lineLast seam.last ≠ AffineCut.level lineFirst lineLast seam.first)
    (firstPair : EdgePair middle seam.last work.leaves) (lastPair : EdgePair seam.first middle work.leaves)
    (same : (work.transportEdgePair seam.pair).pairing =
      .split middle leftPosition rightPosition onLine distinct firstPair lastPair) :
    IndexedSeamPair work.leaves × IndexedSeamPair work.leaves := by
  let retained := work.transportEdgePair seam.pair
  let ordered := retained.ordered
  let left := ordered.leftEntry.sideSources seam.reverseSide.val.first
  let right := ordered.rightEntry.sideSources seam.forwardSide.val.first
  have positions := seam.transport_pairedSidePositions work
  have readings := seam.transport_sideCoordinates work
  have splitPositions : CutEdgePairing.PairedSidePositions
      (CutEdgePairing.split (leftFaces := retained.leftWork.val.1) (rightFaces := retained.rightWork.val.1)
        middle leftPosition rightPosition onLine distinct firstPair lastPair)
      (left.map (fun side => side.val.source)) (right.map (fun side => side.val.source)) :=
    Eq.mp (congrArg (fun value => value.PairedSidePositions
      (left.map (fun side => side.val.source)) (right.map (fun side => side.val.source))) same) positions
  have splitReadings : CutEdgePairing.SideCoordinates
      (CutEdgePairing.split (leftFaces := retained.leftWork.val.1) (rightFaces := retained.rightWork.val.1)
        middle leftPosition rightPosition onLine distinct firstPair lastPair)
      (left.map (fun side => sourceCoordinates work.leaves side.val))
      (right.map (fun side => sourceCoordinates work.leaves side.val)) :=
    Eq.mp (congrArg (fun value => value.SideCoordinates
      (left.map (fun side => sourceCoordinates work.leaves side.val))
      (right.map (fun side => sourceCoordinates work.leaves side.val))) same) readings
  exact IndexedSeamPair.ofSplitSides firstPair lastPair left right splitPositions.1 splitPositions.2
    splitReadings.1 splitReadings.2

/-- The indexed split outputs read back the two actual transported coordinate pairs. -/
theorem IndexedSeamPair.transport_splitIndexed_pairs {lineFirst lineLast : Canonical}
    {faces : List CoordinateTriangle} (work : LineCuts lineFirst lineLast faces)
    (seam : IndexedSeamPair faces) (middle : Canonical)
    (leftPosition : DiagonalCrossing.SegmentPosition middle seam.last seam.first)
    (rightPosition : DiagonalCrossing.SegmentPosition middle seam.first seam.last)
    (onLine : AffineCut.level lineFirst lineLast middle = 0)
    (distinct : AffineCut.level lineFirst lineLast seam.last ≠ AffineCut.level lineFirst lineLast seam.first)
    (firstPair : EdgePair middle seam.last work.leaves) (lastPair : EdgePair seam.first middle work.leaves)
    (same : (work.transportEdgePair seam.pair).pairing =
      .split middle leftPosition rightPosition onLine distinct firstPair lastPair) :
    let result := seam.transport_splitIndexed work middle leftPosition rightPosition onLine distinct
      firstPair lastPair same
    ([⟨result.1.first, result.1.last, result.1.pair⟩, ⟨result.2.first, result.2.last, result.2.pair⟩] :
      List (EdgeCandidate work.leaves)) = [⟨middle, seam.last, firstPair⟩, ⟨seam.first, middle, lastPair⟩] := by
  unfold IndexedSeamPair.transport_splitIndexed
  apply IndexedSeamPair.ofSplitSides_pairs

/-- The indexed split outputs retain side occurrences from the actual selected entry lists. -/
theorem IndexedSeamPair.transport_splitIndexed_sources {lineFirst lineLast : Canonical}
    {faces : List CoordinateTriangle} (work : LineCuts lineFirst lineLast faces)
    (seam : IndexedSeamPair faces) (middle : Canonical)
    (leftPosition : DiagonalCrossing.SegmentPosition middle seam.last seam.first)
    (rightPosition : DiagonalCrossing.SegmentPosition middle seam.first seam.last)
    (onLine : AffineCut.level lineFirst lineLast middle = 0)
    (distinct : AffineCut.level lineFirst lineLast seam.last ≠ AffineCut.level lineFirst lineLast seam.first)
    (firstPair : EdgePair middle seam.last work.leaves) (lastPair : EdgePair seam.first middle work.leaves)
    (same : (work.transportEdgePair seam.pair).pairing =
      .split middle leftPosition rightPosition onLine distinct firstPair lastPair) :
    let retained := work.transportEdgePair seam.pair
    let ordered := retained.ordered
    let result := seam.transport_splitIndexed work middle leftPosition rightPosition onLine distinct
      firstPair lastPair same
    result.1.reverseSide ∈ ordered.leftEntry.sideSources seam.reverseSide.val.first ∧
      result.2.reverseSide ∈ ordered.leftEntry.sideSources seam.reverseSide.val.first ∧
      result.1.forwardSide ∈ ordered.rightEntry.sideSources seam.forwardSide.val.first ∧
      result.2.forwardSide ∈ ordered.rightEntry.sideSources seam.forwardSide.val.first := by
  unfold IndexedSeamPair.transport_splitIndexed
  apply IndexedSeamPair.ofSplitSides_sources

/-- A coincident-endpoint edge together with its actual coordinate. -/
abbrev LoopCandidate (faces : List CoordinateTriangle) :=
  Σ vertex : Canonical, EdgeLocation vertex vertex faces

set_option genInjectivity false in
/-- A coordinate loop and its exact original indexed side occurrence. -/
structure IndexedLoop (faces : List CoordinateTriangle) where
  /-- The original indexed oriented side, including its two corner slots. -/
  side : IndexedSide faces
  /-- The loop's actual coordinate. -/
  vertex : Canonical
  /-- The original coordinate-loop occurrence. -/
  edge : EdgeLocation vertex vertex faces
  /-- The coordinate and indexed owners retain the same face occurrence. -/
  faceIndex : edge.faceIndex = side.val.source
  /-- The indexed side reads the loop's directed endpoints. -/
  coordinates : sourceCoordinates faces side.val = (vertex, vertex)

constructive_injectivity IndexedLoop

/-- Read the exact coordinate loop retained by an indexed loop. -/
@[expose] def IndexedLoop.candidate {faces : List CoordinateTriangle} (loop : IndexedLoop faces) :
    LoopCandidate faces :=
  ⟨loop.vertex, loop.edge⟩

/-- Transport an indexed loop through its actual retained cut and original side branch.

The coordinate loop is the result of `LineCuts.transportLoop`. Its indexed
side is selected from the descendants of the original side at that same cut
entry, retaining the corner slots even when coordinates coincide.
-/
@[expose] def IndexedLoop.transportRetained {lineFirst lineLast : Canonical} {faces : List CoordinateTriangle}
    (work : LineCuts lineFirst lineLast faces) (loop : IndexedLoop faces)
    (retained : {value : work.LoopStep loop.edge // value = work.transportLoop loop.edge}) :
    IndexedLoop work.leaves := by
  let step := retained.val
  let entry := step.entry
  let trace := entry.traceEdge loop.edge.cycle
  let sides := entry.sideSources loop.side.val.first
  have selected : entry.index = loop.side.val.source.val := by
    have sameIndex := congrArg (fun value : work.LoopStep loop.edge => value.entry.index) retained.property
    exact sameIndex.trans ((work.transportLoop_index loop.edge).trans (congrArg Fin.val loop.faceIndex))
  have sameEdge : step.result = trace.loopEdge := by
    cases retained with
    | mk value same =>
      cases same
      rfl
  have positions := entry.localTrace_indexedSide loop.side selected loop.edge.cycle loop.coordinates
  have readings := entry.localTrace_indexedSide_coordinates loop.side selected loop.edge.cycle loop.coordinates
  have tracePositions := entry.liftTrace_faceIndices (entry.localTrace loop.edge.cycle)
  have traceReadings := entry.liftTrace_coordinates (entry.localTrace loop.edge.cycle)
  have samePositions : trace.faceIndices = sides.map (fun side => side.val.source) :=
    tracePositions.trans positions
  have sameReadings : trace.coordinates = sides.map (fun side => sourceCoordinates work.leaves side.val) :=
    traceReadings.trans readings
  have singletonPositions : sides.map (fun side => side.val.source) = [step.result.faceIndex] :=
    samePositions.symm.trans (trace.loopEdge_faceIndices.trans (congrArg (fun edge => [edge.faceIndex]) sameEdge.symm))
  have singletonReadings : sides.map (fun side => sourceCoordinates work.leaves side.val) =
      [(loop.vertex, loop.vertex)] := sameReadings.symm.trans trace.loopEdge_coordinates
  let child := IndexedSide.single sides step.result.faceIndex (loop.vertex, loop.vertex)
    singletonPositions singletonReadings
  exact ⟨child.val, loop.vertex, step.result, child.property.1.symm, child.property.2⟩

/-- Transport an indexed loop using its actual computed original loop step. -/
@[expose] def IndexedLoop.transport {lineFirst lineLast : Canonical} {faces : List CoordinateTriangle}
    (work : LineCuts lineFirst lineLast faces) (loop : IndexedLoop faces) : IndexedLoop work.leaves :=
  loop.transportRetained work ⟨work.transportLoop loop.edge, rfl⟩

/-- A retained indexed-loop output reads the exact coordinate loop in its supplied cache. -/
theorem IndexedLoop.transportRetained_candidate {lineFirst lineLast : Canonical} {faces : List CoordinateTriangle}
    (work : LineCuts lineFirst lineLast faces) (loop : IndexedLoop faces)
    (retained : {value : work.LoopStep loop.edge // value = work.transportLoop loop.edge}) :
    (loop.transportRetained work retained).candidate = ⟨loop.vertex, retained.val.result⟩ := by
  unfold IndexedLoop.transportRetained IndexedLoop.candidate
  rfl

/-- Indexed loop transport reads the actual stored coordinate-loop result. -/
theorem IndexedLoop.transport_candidate {lineFirst lineLast : Canonical} {faces : List CoordinateTriangle}
    (work : LineCuts lineFirst lineLast faces) (loop : IndexedLoop faces) :
    (loop.transport work).candidate = ⟨loop.vertex, (work.transportLoop loop.edge).result⟩ := by
  exact loop.transportRetained_candidate work _

/-- Indexed loop transport keeps an occurrence from the original selected side's descendants. -/
theorem IndexedLoop.transport_side_mem {lineFirst lineLast : Canonical} {faces : List CoordinateTriangle}
    (work : LineCuts lineFirst lineLast faces) (loop : IndexedLoop faces) :
    (loop.transport work).side ∈ (work.transportLoop loop.edge).entry.sideSources loop.side.val.first := by
  unfold IndexedLoop.transport IndexedLoop.transportRetained
  exact IndexedSide.single_mem _ _ _ _ _

/-- An indexed loop's cut descendants are exactly its retained indexed loop output. -/
theorem IndexedLoop.transport_side_sources {lineFirst lineLast : Canonical} {faces : List CoordinateTriangle}
    (work : LineCuts lineFirst lineLast faces) (loop : IndexedLoop faces) :
    (work.transportLoop loop.edge).entry.sideSources loop.side.val.first = [(loop.transport work).side] := by
  unfold IndexedLoop.transport IndexedLoop.transportRetained
  exact IndexedSide.single_sources _ _ _ _ _

/-- The original indexed loop side traverses to exactly its retained indexed loop output. -/
theorem IndexedLoop.sideDescendants_transport {lineFirst lineLast : Canonical} {faces : List CoordinateTriangle}
    (work : LineCuts lineFirst lineLast faces) (loop : IndexedLoop faces) :
    work.sideDescendants loop.side = [(loop.transport work).side] := by
  let entry := (work.transportLoop loop.edge).entry
  have selected : entry.index = loop.side.val.source.val :=
    (work.transportLoop_index loop.edge).trans (congrArg Fin.val loop.faceIndex)
  have parent : entry.parentSide loop.side.val.first = loop.side := by
    apply Subtype.ext
    apply indexedSide_eq_of_indices
    · exact Fin.ext selected
    · rfl
  calc
    work.sideDescendants loop.side = work.sideDescendants (entry.parentSide loop.side.val.first) :=
      congrArg work.sideDescendants parent.symm
    _ = entry.sideSources loop.side.val.first := entry.parentSide_descendants loop.side.val.first
    _ = [(loop.transport work).side] := loop.transport_side_sources work

/-- A retained collapsed loop contributes zero to every coordinate-evaluated oriented edge area.

The original indexed side supplies both endpoints; equality follows from the
retained loop coordinate, without identifying its corner indices.
-/
theorem IndexedLoop.edgeArea_zero {faces : List CoordinateTriangle} (loop : IndexedLoop faces)
    (reading : Canonical → Purelib.Topology.Polygon.Stokes.PrimitivePoint) :
    let ends := sourceCoordinates faces loop.side.val
    Purelib.Topology.Polygon.Stokes.edgeArea (reading ends.1) (reading ends.2) = 0 := by
  rw [loop.coordinates]
  exact Purelib.Topology.Polygon.Stokes.edgeArea_self (reading loop.vertex)

/-- The actual face occurrence carrying a collapsed loop has zero signed coordinate area. -/
theorem IndexedLoop.faceArea_zero {faces : List CoordinateTriangle} (loop : IndexedLoop faces) :
    coordinateTriangleArea loop.edge.face.first loop.edge.face.second loop.edge.face.third = 0 := by
  rw [loop.edge.cycle.area]
  dsimp only [coordinateTriangleArea]
  simp only [Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- Removing one displayed zero-area face retains the exact ordered signed area. -/
private theorem areaSum_remove_zero (before after : List CoordinateTriangle) (face : CoordinateTriangle)
    (zero : coordinateTriangleArea face.first face.second face.third = 0) :
    CoordinateFan.areaSum (before ++ face :: after) = CoordinateFan.areaSum (before ++ after) := by
  induction before with
  | nil =>
      change coordinateTriangleArea face.first face.second face.third + CoordinateFan.areaSum after = _
      rw [zero]
      exact zero_add _
  | cons first rest ih =>
      change coordinateTriangleArea first.first first.second first.third +
        CoordinateFan.areaSum (rest ++ face :: after) =
        coordinateTriangleArea first.first first.second first.third + CoordinateFan.areaSum (rest ++ after)
      rw [ih]

/-- The actual loop face cancels from its original ordered signed-area sum. -/
theorem IndexedLoop.areaSum_remove {faces : List CoordinateTriangle} (loop : IndexedLoop faces) :
    CoordinateFan.areaSum faces = CoordinateFan.areaSum (loop.edge.before ++ loop.edge.after) :=
  (congrArg CoordinateFan.areaSum loop.edge.split_eq).trans
    (areaSum_remove_zero loop.edge.before loop.edge.after loop.edge.face loop.faceArea_zero)

/-- A retained refinement has the same signed area after removing its selected collapsed-loop face. -/
theorem IndexedLoop.refinement_area_remove {original : CoordinateTriangle} {faces : List CoordinateTriangle}
    (loop : IndexedLoop faces) (refinement : Refinement original faces) :
    CoordinateFan.areaSum (loop.edge.before ++ loop.edge.after) =
      coordinateTriangleArea original.first original.second original.third :=
  loop.areaSum_remove.symm.trans refinement.area

/-- Construct the actual pair and loop from a completed left-split side traversal.

The two original indexed descendant lists, their ordered face positions and
coordinate readings determine which split child is the endpoint loop. The
actual coordinate pair and loop are retained without a coordinate search.
-/
@[expose] def IndexedSeamPair.ofLeftEndpointSides {lineFirst lineLast a b middle : Canonical}
    {faces : List CoordinateTriangle} (pair : EdgePair b a faces) (loop : EdgeLocation middle middle faces)
    (left right : List (IndexedSide faces))
    (distinct : AffineCut.level lineFirst lineLast a ≠ AffineCut.level lineFirst lineLast b)
    (positions : (middle = a ∧ left.map (fun side => side.val.source) = [loop.faceIndex, pair.left.faceIndex] ∧
        right.map (fun side => side.val.source) = [pair.rightFaceIndex]) ∨
      (middle = b ∧ left.map (fun side => side.val.source) = [pair.left.faceIndex, loop.faceIndex] ∧
        right.map (fun side => side.val.source) = [pair.rightFaceIndex]))
    (leftCoordinates : left.map (fun side => sourceCoordinates faces side.val) = [(a, middle), (middle, b)])
    (rightCoordinates : right.map (fun side => sourceCoordinates faces side.val) = [(b, a)]) :
    IndexedSeamPair faces × IndexedLoop faces := by
  by_cases start : middle = a
  · have selected : left.map (fun side => side.val.source) = [loop.faceIndex, pair.left.faceIndex] ∧
        right.map (fun side => side.val.source) = [pair.rightFaceIndex] := by
      rcases positions with first | last
      · exact first.2
      · exact (distinct (congrArg (AffineCut.level lineFirst lineLast) (start.symm.trans last.1))).elim
    let leftSides := IndexedSide.two left loop.faceIndex pair.left.faceIndex (a, middle) (middle, b)
      selected.1 leftCoordinates
    let rightSide := IndexedSide.single right pair.rightFaceIndex (b, a) selected.2 rightCoordinates
    have reverseReading : sourceCoordinates faces leftSides.val.2.val = (a, b) :=
      leftSides.property.2.2.2.2.trans (congrArg (fun value => (value, b)) start)
    have loopReading : sourceCoordinates faces leftSides.val.1.val = (middle, middle) :=
      leftSides.property.2.2.2.1.trans (congrArg (fun value => (value, middle)) start.symm)
    exact ⟨IndexedSeamPair.ofSides pair rightSide.val leftSides.val.2 leftSides.property.2.2.1.symm
        rightSide.property.1.symm rightSide.property.2 reverseReading,
      ⟨leftSides.val.1, middle, loop, leftSides.property.2.1.symm, loopReading⟩⟩
  · have selected := positions.resolve_left (fun first => start first.1)
    have finish := selected.1
    let leftSides := IndexedSide.two left pair.left.faceIndex loop.faceIndex (a, middle) (middle, b)
      selected.2.1 leftCoordinates
    let rightSide := IndexedSide.single right pair.rightFaceIndex (b, a) selected.2.2 rightCoordinates
    have reverseReading : sourceCoordinates faces leftSides.val.1.val = (a, b) :=
      leftSides.property.2.2.2.1.trans (congrArg (fun value => (a, value)) finish)
    have loopReading : sourceCoordinates faces leftSides.val.2.val = (middle, middle) :=
      leftSides.property.2.2.2.2.trans (congrArg (fun value => (middle, value)) finish.symm)
    exact ⟨IndexedSeamPair.ofSides pair rightSide.val leftSides.val.1 leftSides.property.2.1.symm
        rightSide.property.1.symm rightSide.property.2 reverseReading,
      ⟨leftSides.val.2, middle, loop, leftSides.property.2.2.1.symm, loopReading⟩⟩

/-- Construct the actual pair and loop from a completed right-split side traversal.

The two original indexed descendant lists, their ordered face positions and
coordinate readings determine which split child is the endpoint loop. The
actual coordinate pair and loop are retained without a coordinate search.
-/
@[expose] def IndexedSeamPair.ofRightEndpointSides {lineFirst lineLast a b middle : Canonical}
    {faces : List CoordinateTriangle} (pair : EdgePair b a faces) (loop : EdgeLocation middle middle faces)
    (left right : List (IndexedSide faces))
    (distinct : AffineCut.level lineFirst lineLast b ≠ AffineCut.level lineFirst lineLast a)
    (positions : (middle = b ∧ left.map (fun side => side.val.source) = [pair.left.faceIndex] ∧
        right.map (fun side => side.val.source) = [loop.faceIndex, pair.rightFaceIndex]) ∨
      (middle = a ∧ left.map (fun side => side.val.source) = [pair.left.faceIndex] ∧
        right.map (fun side => side.val.source) = [pair.rightFaceIndex, loop.faceIndex]))
    (leftCoordinates : left.map (fun side => sourceCoordinates faces side.val) = [(a, b)])
    (rightCoordinates : right.map (fun side => sourceCoordinates faces side.val) = [(b, middle), (middle, a)]) :
    IndexedSeamPair faces × IndexedLoop faces := by
  by_cases start : middle = b
  · have selected : left.map (fun side => side.val.source) = [pair.left.faceIndex] ∧
        right.map (fun side => side.val.source) = [loop.faceIndex, pair.rightFaceIndex] := by
      rcases positions with first | last
      · exact first.2
      · exact (distinct (congrArg (AffineCut.level lineFirst lineLast) (start.symm.trans last.1))).elim
    let leftSide := IndexedSide.single left pair.left.faceIndex (a, b) selected.1 leftCoordinates
    let rightSides := IndexedSide.two right loop.faceIndex pair.rightFaceIndex (b, middle) (middle, a)
      selected.2 rightCoordinates
    have forwardReading : sourceCoordinates faces rightSides.val.2.val = (b, a) :=
      rightSides.property.2.2.2.2.trans (congrArg (fun value => (value, a)) start)
    have loopReading : sourceCoordinates faces rightSides.val.1.val = (middle, middle) :=
      rightSides.property.2.2.2.1.trans (congrArg (fun value => (value, middle)) start.symm)
    exact ⟨IndexedSeamPair.ofSides pair rightSides.val.2 leftSide.val leftSide.property.1.symm
        rightSides.property.2.2.1.symm forwardReading leftSide.property.2,
      ⟨rightSides.val.1, middle, loop, rightSides.property.2.1.symm, loopReading⟩⟩
  · have selected := positions.resolve_left (fun first => start first.1)
    have finish := selected.1
    let leftSide := IndexedSide.single left pair.left.faceIndex (a, b) selected.2.1 leftCoordinates
    let rightSides := IndexedSide.two right pair.rightFaceIndex loop.faceIndex (b, middle) (middle, a)
      selected.2.2 rightCoordinates
    have forwardReading : sourceCoordinates faces rightSides.val.1.val = (b, a) :=
      rightSides.property.2.2.2.1.trans (congrArg (fun value => (b, value)) finish)
    have loopReading : sourceCoordinates faces rightSides.val.2.val = (middle, middle) :=
      rightSides.property.2.2.2.2.trans (congrArg (fun value => (middle, value)) finish.symm)
    exact ⟨IndexedSeamPair.ofSides pair rightSides.val.1 leftSide.val leftSide.property.1.symm
        rightSides.property.2.1.symm forwardReading leftSide.property.2,
      ⟨rightSides.val.2, middle, loop, rightSides.property.2.2.1.symm, loopReading⟩⟩

/-- The indexed left endpoint construction keeps the supplied coordinate pair and loop. -/
theorem IndexedSeamPair.ofLeftEndpointSides_readback {lineFirst lineLast a b middle : Canonical}
    {faces : List CoordinateTriangle} (pair : EdgePair b a faces) (loop : EdgeLocation middle middle faces)
    (left right : List (IndexedSide faces))
    (distinct : AffineCut.level lineFirst lineLast a ≠ AffineCut.level lineFirst lineLast b)
    (positions : (middle = a ∧ left.map (fun side => side.val.source) = [loop.faceIndex, pair.left.faceIndex] ∧
        right.map (fun side => side.val.source) = [pair.rightFaceIndex]) ∨
      (middle = b ∧ left.map (fun side => side.val.source) = [pair.left.faceIndex, loop.faceIndex] ∧
        right.map (fun side => side.val.source) = [pair.rightFaceIndex]))
    (leftCoordinates : left.map (fun side => sourceCoordinates faces side.val) = [(a, middle), (middle, b)])
    (rightCoordinates : right.map (fun side => sourceCoordinates faces side.val) = [(b, a)]) :
    let result := IndexedSeamPair.ofLeftEndpointSides pair loop left right distinct positions
      leftCoordinates rightCoordinates
    (⟨result.1.first, result.1.last, result.1.pair⟩ : EdgeCandidate faces) = ⟨b, a, pair⟩ ∧
      result.2.candidate = ⟨middle, loop⟩ := by
  unfold IndexedSeamPair.ofLeftEndpointSides
  split <;> unfold IndexedSeamPair.ofSides IndexedLoop.candidate <;> exact ⟨rfl, rfl⟩

/-- The indexed right endpoint construction keeps the supplied coordinate pair and loop. -/
theorem IndexedSeamPair.ofRightEndpointSides_readback {lineFirst lineLast a b middle : Canonical}
    {faces : List CoordinateTriangle} (pair : EdgePair b a faces) (loop : EdgeLocation middle middle faces)
    (left right : List (IndexedSide faces))
    (distinct : AffineCut.level lineFirst lineLast b ≠ AffineCut.level lineFirst lineLast a)
    (positions : (middle = b ∧ left.map (fun side => side.val.source) = [pair.left.faceIndex] ∧
        right.map (fun side => side.val.source) = [loop.faceIndex, pair.rightFaceIndex]) ∨
      (middle = a ∧ left.map (fun side => side.val.source) = [pair.left.faceIndex] ∧
        right.map (fun side => side.val.source) = [pair.rightFaceIndex, loop.faceIndex]))
    (leftCoordinates : left.map (fun side => sourceCoordinates faces side.val) = [(a, b)])
    (rightCoordinates : right.map (fun side => sourceCoordinates faces side.val) = [(b, middle), (middle, a)]) :
    let result := IndexedSeamPair.ofRightEndpointSides pair loop left right distinct positions
      leftCoordinates rightCoordinates
    (⟨result.1.first, result.1.last, result.1.pair⟩ : EdgeCandidate faces) = ⟨b, a, pair⟩ ∧
      result.2.candidate = ⟨middle, loop⟩ := by
  unfold IndexedSeamPair.ofRightEndpointSides
  split <;> unfold IndexedSeamPair.ofSides IndexedLoop.candidate <;> exact ⟨rfl, rfl⟩

/-- The indexed left endpoint pair and loop retain sides from the original descendant lists. -/
theorem IndexedSeamPair.ofLeftEndpointSides_sources {lineFirst lineLast a b middle : Canonical}
    {faces : List CoordinateTriangle} (pair : EdgePair b a faces) (loop : EdgeLocation middle middle faces)
    (left right : List (IndexedSide faces))
    (distinct : AffineCut.level lineFirst lineLast a ≠ AffineCut.level lineFirst lineLast b)
    (positions : (middle = a ∧ left.map (fun side => side.val.source) = [loop.faceIndex, pair.left.faceIndex] ∧
        right.map (fun side => side.val.source) = [pair.rightFaceIndex]) ∨
      (middle = b ∧ left.map (fun side => side.val.source) = [pair.left.faceIndex, loop.faceIndex] ∧
        right.map (fun side => side.val.source) = [pair.rightFaceIndex]))
    (leftCoordinates : left.map (fun side => sourceCoordinates faces side.val) = [(a, middle), (middle, b)])
    (rightCoordinates : right.map (fun side => sourceCoordinates faces side.val) = [(b, a)]) :
    let result := IndexedSeamPair.ofLeftEndpointSides pair loop left right distinct positions
      leftCoordinates rightCoordinates
    result.1.reverseSide ∈ left ∧ result.1.forwardSide ∈ right ∧ result.2.side ∈ left := by
  unfold IndexedSeamPair.ofLeftEndpointSides
  split
  · dsimp only [IndexedSeamPair.ofSides, IndexedSeamPair.reverseSide, IndexedSeamPair.forwardSide]
    exact ⟨(IndexedSide.two_mem _ _ _ _ _ _ _).2, IndexedSide.single_mem _ _ _ _ _,
      (IndexedSide.two_mem _ _ _ _ _ _ _).1⟩
  · dsimp only [IndexedSeamPair.ofSides, IndexedSeamPair.reverseSide, IndexedSeamPair.forwardSide]
    exact ⟨(IndexedSide.two_mem _ _ _ _ _ _ _).1, IndexedSide.single_mem _ _ _ _ _,
      (IndexedSide.two_mem _ _ _ _ _ _ _).2⟩

/-- The indexed right endpoint pair and loop retain sides from the original descendant lists. -/
theorem IndexedSeamPair.ofRightEndpointSides_sources {lineFirst lineLast a b middle : Canonical}
    {faces : List CoordinateTriangle} (pair : EdgePair b a faces) (loop : EdgeLocation middle middle faces)
    (left right : List (IndexedSide faces))
    (distinct : AffineCut.level lineFirst lineLast b ≠ AffineCut.level lineFirst lineLast a)
    (positions : (middle = b ∧ left.map (fun side => side.val.source) = [pair.left.faceIndex] ∧
        right.map (fun side => side.val.source) = [loop.faceIndex, pair.rightFaceIndex]) ∨
      (middle = a ∧ left.map (fun side => side.val.source) = [pair.left.faceIndex] ∧
        right.map (fun side => side.val.source) = [pair.rightFaceIndex, loop.faceIndex]))
    (leftCoordinates : left.map (fun side => sourceCoordinates faces side.val) = [(a, b)])
    (rightCoordinates : right.map (fun side => sourceCoordinates faces side.val) = [(b, middle), (middle, a)]) :
    let result := IndexedSeamPair.ofRightEndpointSides pair loop left right distinct positions
      leftCoordinates rightCoordinates
    result.1.reverseSide ∈ left ∧ result.1.forwardSide ∈ right ∧ result.2.side ∈ right := by
  unfold IndexedSeamPair.ofRightEndpointSides
  split
  · dsimp only [IndexedSeamPair.ofSides, IndexedSeamPair.reverseSide, IndexedSeamPair.forwardSide]
    exact ⟨IndexedSide.single_mem _ _ _ _ _, (IndexedSide.two_mem _ _ _ _ _ _ _).2,
      (IndexedSide.two_mem _ _ _ _ _ _ _).1⟩
  · dsimp only [IndexedSeamPair.ofSides, IndexedSeamPair.reverseSide, IndexedSeamPair.forwardSide]
    exact ⟨IndexedSide.single_mem _ _ _ _ _, (IndexedSide.two_mem _ _ _ _ _ _ _).1,
      (IndexedSide.two_mem _ _ _ _ _ _ _).2⟩

/-- The left endpoint pair and loop exhaust both supplied ordered side lists. -/
theorem IndexedSeamPair.ofLeftEndpointSides_sources_eq {lineFirst lineLast a b middle : Canonical}
    {faces : List CoordinateTriangle} (pair : EdgePair b a faces) (loop : EdgeLocation middle middle faces)
    (left right : List (IndexedSide faces))
    (distinct : AffineCut.level lineFirst lineLast a ≠ AffineCut.level lineFirst lineLast b)
    (positions : (middle = a ∧ left.map (fun side => side.val.source) = [loop.faceIndex, pair.left.faceIndex] ∧
        right.map (fun side => side.val.source) = [pair.rightFaceIndex]) ∨
      (middle = b ∧ left.map (fun side => side.val.source) = [pair.left.faceIndex, loop.faceIndex] ∧
        right.map (fun side => side.val.source) = [pair.rightFaceIndex]))
    (leftCoordinates : left.map (fun side => sourceCoordinates faces side.val) = [(a, middle), (middle, b)])
    (rightCoordinates : right.map (fun side => sourceCoordinates faces side.val) = [(b, a)]) :
    let result := IndexedSeamPair.ofLeftEndpointSides pair loop left right distinct positions
      leftCoordinates rightCoordinates
    (left = [result.2.side, result.1.reverseSide] ∨ left = [result.1.reverseSide, result.2.side]) ∧
      right = [result.1.forwardSide] := by
  unfold IndexedSeamPair.ofLeftEndpointSides
  split
  · dsimp only [IndexedSeamPair.ofSides, IndexedSeamPair.reverseSide, IndexedSeamPair.forwardSide]
    exact ⟨Or.inl (IndexedSide.two _ _ _ _ _ _ _).property.1, IndexedSide.single_sources _ _ _ _ _⟩
  · dsimp only [IndexedSeamPair.ofSides, IndexedSeamPair.reverseSide, IndexedSeamPair.forwardSide]
    exact ⟨Or.inr (IndexedSide.two _ _ _ _ _ _ _).property.1, IndexedSide.single_sources _ _ _ _ _⟩

/-- The right endpoint pair and loop exhaust both supplied ordered side lists. -/
theorem IndexedSeamPair.ofRightEndpointSides_sources_eq {lineFirst lineLast a b middle : Canonical}
    {faces : List CoordinateTriangle} (pair : EdgePair b a faces) (loop : EdgeLocation middle middle faces)
    (left right : List (IndexedSide faces))
    (distinct : AffineCut.level lineFirst lineLast b ≠ AffineCut.level lineFirst lineLast a)
    (positions : (middle = b ∧ left.map (fun side => side.val.source) = [pair.left.faceIndex] ∧
        right.map (fun side => side.val.source) = [loop.faceIndex, pair.rightFaceIndex]) ∨
      (middle = a ∧ left.map (fun side => side.val.source) = [pair.left.faceIndex] ∧
        right.map (fun side => side.val.source) = [pair.rightFaceIndex, loop.faceIndex]))
    (leftCoordinates : left.map (fun side => sourceCoordinates faces side.val) = [(a, b)])
    (rightCoordinates : right.map (fun side => sourceCoordinates faces side.val) = [(b, middle), (middle, a)]) :
    let result := IndexedSeamPair.ofRightEndpointSides pair loop left right distinct positions
      leftCoordinates rightCoordinates
    left = [result.1.reverseSide] ∧
      (right = [result.2.side, result.1.forwardSide] ∨ right = [result.1.forwardSide, result.2.side]) := by
  unfold IndexedSeamPair.ofRightEndpointSides
  split
  · dsimp only [IndexedSeamPair.ofSides, IndexedSeamPair.reverseSide, IndexedSeamPair.forwardSide]
    exact ⟨IndexedSide.single_sources _ _ _ _ _, Or.inl (IndexedSide.two _ _ _ _ _ _ _).property.1⟩
  · dsimp only [IndexedSeamPair.ofSides, IndexedSeamPair.reverseSide, IndexedSeamPair.forwardSide]
    exact ⟨IndexedSide.single_sources _ _ _ _ _, Or.inr (IndexedSide.two _ _ _ _ _ _ _).property.1⟩

/-- Retain the indexed pair and loop of an actual completed left-split transport.

The coordinate pair and loop come from the same retained `PairStep`
completion. Both indexed side objects are selected from that step's original
side-descendant lists in the proved endpoint order.
-/
@[expose] def IndexedSeamPair.transport_leftSplitIndexed {lineFirst lineLast : Canonical}
    {faces : List CoordinateTriangle} (work : LineCuts lineFirst lineLast faces)
    (seam : IndexedSeamPair faces) (middle : Canonical)
    (position : DiagonalCrossing.SegmentPosition middle seam.last seam.first)
    (onLine : AffineCut.level lineFirst lineLast middle = 0)
    (distinct : AffineCut.level lineFirst lineLast seam.last ≠ AffineCut.level lineFirst lineLast seam.first)
    (firstEdge : EdgeLocation seam.last middle (work.transportEdgePair seam.pair).leftWork.val.1)
    (lastEdge : EdgeLocation middle seam.first (work.transportEdgePair seam.pair).leftWork.val.1)
    (rightEdge : EdgeLocation seam.first seam.last (work.transportEdgePair seam.pair).rightWork.val.1)
    (sign : Bool) (rightFirst : 0 ≤ AffineCut.reading sign lineFirst lineLast seam.first)
    (rightLast : 0 ≤ AffineCut.reading sign lineFirst lineLast seam.last)
    (same : (work.transportEdgePair seam.pair).pairing =
      .leftSplit middle position onLine distinct firstEdge lastEdge rightEdge sign rightFirst rightLast) :
    IndexedSeamPair work.leaves × IndexedLoop work.leaves := by
  let retained := work.transportEdgePair seam.pair
  let ordered := retained.ordered
  let left := ordered.leftEntry.sideSources seam.reverseSide.val.first
  let right := ordered.rightEntry.sideSources seam.forwardSide.val.first
  let pairing : CutEdgePairing lineFirst lineLast seam.last seam.first retained.leftWork.val.1
      retained.rightWork.val.1 work.leaves :=
    .leftSplit middle position onLine distinct firstEdge lastEdge rightEdge sign rightFirst rightLast
  let completion : pairing.Completion := Eq.mp (congrArg CutEdgePairing.Completion same) retained.completion
  have positions : pairing.CompletedSidePositions completion
      (left.map (fun side => side.val.source)) (right.map (fun side => side.val.source)) :=
    CutEdgePairing.completedSidePositions_reindex same retained.completion _ _
      (seam.transport_completedSidePositions work)
  have readings : pairing.SideCoordinates (left.map (fun side => sourceCoordinates work.leaves side.val))
      (right.map (fun side => sourceCoordinates work.leaves side.val)) :=
    Eq.mp (congrArg (fun value => value.SideCoordinates
      (left.map (fun side => sourceCoordinates work.leaves side.val))
      (right.map (fun side => sourceCoordinates work.leaves side.val))) same) (seam.transport_sideCoordinates work)
  exact IndexedSeamPair.ofLeftEndpointSides completion.1 completion.2 left right distinct positions
    readings.1 readings.2

/-- Retain the indexed pair and loop of an actual completed right-split transport.

The coordinate pair and loop come from the same retained `PairStep`
completion. Both indexed side objects are selected from that step's original
side-descendant lists in the proved endpoint order.
-/
@[expose] def IndexedSeamPair.transport_rightSplitIndexed {lineFirst lineLast : Canonical}
    {faces : List CoordinateTriangle} (work : LineCuts lineFirst lineLast faces)
    (seam : IndexedSeamPair faces) (middle : Canonical)
    (leftEdge : EdgeLocation seam.last seam.first (work.transportEdgePair seam.pair).leftWork.val.1)
    (sign : Bool) (leftFirst : 0 ≤ AffineCut.reading sign lineFirst lineLast seam.last)
    (leftLast : 0 ≤ AffineCut.reading sign lineFirst lineLast seam.first)
    (position : DiagonalCrossing.SegmentPosition middle seam.first seam.last)
    (onLine : AffineCut.level lineFirst lineLast middle = 0)
    (distinct : AffineCut.level lineFirst lineLast seam.first ≠ AffineCut.level lineFirst lineLast seam.last)
    (firstEdge : EdgeLocation seam.first middle (work.transportEdgePair seam.pair).rightWork.val.1)
    (lastEdge : EdgeLocation middle seam.last (work.transportEdgePair seam.pair).rightWork.val.1)
    (same : (work.transportEdgePair seam.pair).pairing =
      .rightSplit leftEdge sign leftFirst leftLast middle position onLine distinct firstEdge lastEdge) :
    IndexedSeamPair work.leaves × IndexedLoop work.leaves := by
  let retained := work.transportEdgePair seam.pair
  let ordered := retained.ordered
  let left := ordered.leftEntry.sideSources seam.reverseSide.val.first
  let right := ordered.rightEntry.sideSources seam.forwardSide.val.first
  let pairing : CutEdgePairing lineFirst lineLast seam.last seam.first retained.leftWork.val.1
      retained.rightWork.val.1 work.leaves :=
    .rightSplit leftEdge sign leftFirst leftLast middle position onLine distinct firstEdge lastEdge
  let completion : pairing.Completion := Eq.mp (congrArg CutEdgePairing.Completion same) retained.completion
  have positions : pairing.CompletedSidePositions completion
      (left.map (fun side => side.val.source)) (right.map (fun side => side.val.source)) :=
    CutEdgePairing.completedSidePositions_reindex same retained.completion _ _
      (seam.transport_completedSidePositions work)
  have readings : pairing.SideCoordinates (left.map (fun side => sourceCoordinates work.leaves side.val))
      (right.map (fun side => sourceCoordinates work.leaves side.val)) :=
    Eq.mp (congrArg (fun value => value.SideCoordinates
      (left.map (fun side => sourceCoordinates work.leaves side.val))
      (right.map (fun side => sourceCoordinates work.leaves side.val))) same) (seam.transport_sideCoordinates work)
  exact IndexedSeamPair.ofRightEndpointSides completion.1 completion.2 left right distinct positions
    readings.1 readings.2

/-- The indexed left-split output reads back the actual completed pair and loop. -/
theorem IndexedSeamPair.transport_leftSplitIndexed_readback {lineFirst lineLast : Canonical}
    {faces : List CoordinateTriangle} (work : LineCuts lineFirst lineLast faces)
    (seam : IndexedSeamPair faces) (middle : Canonical)
    (position : DiagonalCrossing.SegmentPosition middle seam.last seam.first)
    (onLine : AffineCut.level lineFirst lineLast middle = 0)
    (distinct : AffineCut.level lineFirst lineLast seam.last ≠ AffineCut.level lineFirst lineLast seam.first)
    (firstEdge : EdgeLocation seam.last middle (work.transportEdgePair seam.pair).leftWork.val.1)
    (lastEdge : EdgeLocation middle seam.first (work.transportEdgePair seam.pair).leftWork.val.1)
    (rightEdge : EdgeLocation seam.first seam.last (work.transportEdgePair seam.pair).rightWork.val.1)
    (sign : Bool) (rightFirst : 0 ≤ AffineCut.reading sign lineFirst lineLast seam.first)
    (rightLast : 0 ≤ AffineCut.reading sign lineFirst lineLast seam.last)
    (same : (work.transportEdgePair seam.pair).pairing =
      .leftSplit middle position onLine distinct firstEdge lastEdge rightEdge sign rightFirst rightLast) :
    let completion := Eq.mp (congrArg CutEdgePairing.Completion same) (work.transportEdgePair seam.pair).completion
    let result := seam.transport_leftSplitIndexed work middle position onLine distinct firstEdge lastEdge
      rightEdge sign rightFirst rightLast same
    (⟨result.1.first, result.1.last, result.1.pair⟩ : EdgeCandidate work.leaves) =
        ⟨seam.first, seam.last, completion.1⟩ ∧ result.2.candidate = ⟨middle, completion.2⟩ := by
  unfold IndexedSeamPair.transport_leftSplitIndexed
  apply IndexedSeamPair.ofLeftEndpointSides_readback

/-- The indexed right-split output reads back the actual completed pair and loop. -/
theorem IndexedSeamPair.transport_rightSplitIndexed_readback {lineFirst lineLast : Canonical}
    {faces : List CoordinateTriangle} (work : LineCuts lineFirst lineLast faces)
    (seam : IndexedSeamPair faces) (middle : Canonical)
    (leftEdge : EdgeLocation seam.last seam.first (work.transportEdgePair seam.pair).leftWork.val.1)
    (sign : Bool) (leftFirst : 0 ≤ AffineCut.reading sign lineFirst lineLast seam.last)
    (leftLast : 0 ≤ AffineCut.reading sign lineFirst lineLast seam.first)
    (position : DiagonalCrossing.SegmentPosition middle seam.first seam.last)
    (onLine : AffineCut.level lineFirst lineLast middle = 0)
    (distinct : AffineCut.level lineFirst lineLast seam.first ≠ AffineCut.level lineFirst lineLast seam.last)
    (firstEdge : EdgeLocation seam.first middle (work.transportEdgePair seam.pair).rightWork.val.1)
    (lastEdge : EdgeLocation middle seam.last (work.transportEdgePair seam.pair).rightWork.val.1)
    (same : (work.transportEdgePair seam.pair).pairing =
      .rightSplit leftEdge sign leftFirst leftLast middle position onLine distinct firstEdge lastEdge) :
    let completion := Eq.mp (congrArg CutEdgePairing.Completion same) (work.transportEdgePair seam.pair).completion
    let result := seam.transport_rightSplitIndexed work middle leftEdge sign leftFirst leftLast position onLine distinct
      firstEdge lastEdge same
    (⟨result.1.first, result.1.last, result.1.pair⟩ : EdgeCandidate work.leaves) =
        ⟨seam.first, seam.last, completion.1⟩ ∧ result.2.candidate = ⟨middle, completion.2⟩ := by
  unfold IndexedSeamPair.transport_rightSplitIndexed
  apply IndexedSeamPair.ofRightEndpointSides_readback

/-- The indexed left-split outputs retain their original side descendants. -/
theorem IndexedSeamPair.transport_leftSplitIndexed_sources {lineFirst lineLast : Canonical}
    {faces : List CoordinateTriangle} (work : LineCuts lineFirst lineLast faces)
    (seam : IndexedSeamPair faces) (middle : Canonical)
    (position : DiagonalCrossing.SegmentPosition middle seam.last seam.first)
    (onLine : AffineCut.level lineFirst lineLast middle = 0)
    (distinct : AffineCut.level lineFirst lineLast seam.last ≠ AffineCut.level lineFirst lineLast seam.first)
    (firstEdge : EdgeLocation seam.last middle (work.transportEdgePair seam.pair).leftWork.val.1)
    (lastEdge : EdgeLocation middle seam.first (work.transportEdgePair seam.pair).leftWork.val.1)
    (rightEdge : EdgeLocation seam.first seam.last (work.transportEdgePair seam.pair).rightWork.val.1)
    (sign : Bool) (rightFirst : 0 ≤ AffineCut.reading sign lineFirst lineLast seam.first)
    (rightLast : 0 ≤ AffineCut.reading sign lineFirst lineLast seam.last)
    (same : (work.transportEdgePair seam.pair).pairing =
      .leftSplit middle position onLine distinct firstEdge lastEdge rightEdge sign rightFirst rightLast) :
    let ordered := (work.transportEdgePair seam.pair).ordered
    let result := seam.transport_leftSplitIndexed work middle position onLine distinct firstEdge lastEdge
      rightEdge sign rightFirst rightLast same
    result.1.reverseSide ∈ ordered.leftEntry.sideSources seam.reverseSide.val.first ∧
      result.1.forwardSide ∈ ordered.rightEntry.sideSources seam.forwardSide.val.first ∧
      result.2.side ∈ ordered.leftEntry.sideSources seam.reverseSide.val.first := by
  unfold IndexedSeamPair.transport_leftSplitIndexed
  apply IndexedSeamPair.ofLeftEndpointSides_sources

/-- The indexed right-split outputs retain their original side descendants. -/
theorem IndexedSeamPair.transport_rightSplitIndexed_sources {lineFirst lineLast : Canonical}
    {faces : List CoordinateTriangle} (work : LineCuts lineFirst lineLast faces)
    (seam : IndexedSeamPair faces) (middle : Canonical)
    (leftEdge : EdgeLocation seam.last seam.first (work.transportEdgePair seam.pair).leftWork.val.1)
    (sign : Bool) (leftFirst : 0 ≤ AffineCut.reading sign lineFirst lineLast seam.last)
    (leftLast : 0 ≤ AffineCut.reading sign lineFirst lineLast seam.first)
    (position : DiagonalCrossing.SegmentPosition middle seam.first seam.last)
    (onLine : AffineCut.level lineFirst lineLast middle = 0)
    (distinct : AffineCut.level lineFirst lineLast seam.first ≠ AffineCut.level lineFirst lineLast seam.last)
    (firstEdge : EdgeLocation seam.first middle (work.transportEdgePair seam.pair).rightWork.val.1)
    (lastEdge : EdgeLocation middle seam.last (work.transportEdgePair seam.pair).rightWork.val.1)
    (same : (work.transportEdgePair seam.pair).pairing =
      .rightSplit leftEdge sign leftFirst leftLast middle position onLine distinct firstEdge lastEdge) :
    let ordered := (work.transportEdgePair seam.pair).ordered
    let result := seam.transport_rightSplitIndexed work middle leftEdge sign leftFirst leftLast position onLine distinct
      firstEdge lastEdge same
    result.1.reverseSide ∈ ordered.leftEntry.sideSources seam.reverseSide.val.first ∧
      result.1.forwardSide ∈ ordered.rightEntry.sideSources seam.forwardSide.val.first ∧
      result.2.side ∈ ordered.rightEntry.sideSources seam.forwardSide.val.first := by
  unfold IndexedSeamPair.transport_rightSplitIndexed
  apply IndexedSeamPair.ofRightEndpointSides_sources

/-- Read all paired child edges from one completed original pair transport. -/
@[expose] def CutEdgePairing.childPairs {lineFirst lineLast a b : Canonical}
    {leftFaces rightFaces leaves : List CoordinateTriangle} :
    (pairing : CutEdgePairing lineFirst lineLast a b leftFaces rightFaces leaves) →
      pairing.Completion → List (EdgeCandidate leaves)
  | .whole pair, _ => [⟨b, a, pair⟩]
  | .split middle _ _ _ _ firstPair lastPair, _ =>
      [⟨middle, a, firstPair⟩, ⟨b, middle, lastPair⟩]
  | .leftSplit _ _ _ _ _ _ _ _ _ _, completion => [⟨b, a, completion.1⟩]
  | .rightSplit _ _ _ _ _ _ _ _ _ _, completion => [⟨b, a, completion.1⟩]

/-- Read the retained coincident loop created in either completed endpoint case. -/
@[expose] def CutEdgePairing.childLoops {lineFirst lineLast a b : Canonical}
    {leftFaces rightFaces leaves : List CoordinateTriangle} :
    (pairing : CutEdgePairing lineFirst lineLast a b leftFaces rightFaces leaves) →
      pairing.Completion → List (LoopCandidate leaves)
  | .whole _, _ => []
  | .split _ _ _ _ _ _ _, _ => []
  | .leftSplit middle _ _ _ _ _ _ _ _ _, completion => [⟨middle, completion.2⟩]
  | .rightSplit _ _ _ _ middle _ _ _ _ _, completion => [⟨middle, completion.2⟩]

/-- Build indexed pair and loop children from one completed pairing and its original side lists.

Every branch consumes the supplied completed coordinate pairing and the two
ordered indexed descendant lists. Mixed endpoint loops retain their own side.
-/
@[expose] def CutEdgePairing.indexedChildren {lineFirst lineLast a b : Canonical}
    {leftFaces rightFaces leaves : List CoordinateTriangle}
    (pairing : CutEdgePairing lineFirst lineLast a b leftFaces rightFaces leaves)
    (completion : pairing.Completion) (left right : List (IndexedSide leaves))
    (positions : pairing.CompletedSidePositions completion (left.map (fun side => side.val.source))
      (right.map (fun side => side.val.source)))
    (coordinates : pairing.SideCoordinates (left.map (fun side => sourceCoordinates leaves side.val))
      (right.map (fun side => sourceCoordinates leaves side.val))) :
    List (IndexedSeamPair leaves) × List (IndexedLoop leaves) := by
  cases pairing with
  | whole pair =>
      exact ([IndexedSeamPair.ofSingletonSides pair left right positions.1 positions.2 coordinates.1 coordinates.2], [])
  | split middle leftPosition rightPosition onLine distinct firstPair lastPair =>
      let result := IndexedSeamPair.ofSplitSides firstPair lastPair left right positions.1 positions.2
        coordinates.1 coordinates.2
      exact ([result.1, result.2], [])
  | leftSplit middle position onLine distinct firstEdge lastEdge rightEdge sign rightFirst rightLast =>
      let result := IndexedSeamPair.ofLeftEndpointSides completion.1 completion.2 left right distinct
        positions coordinates.1 coordinates.2
      exact ([result.1], [result.2])
  | rightSplit leftEdge sign leftFirst leftLast middle position onLine distinct firstEdge lastEdge =>
      let result := IndexedSeamPair.ofRightEndpointSides completion.1 completion.2 left right distinct
        positions coordinates.1 coordinates.2
      exact ([result.1], [result.2])

/-- Enumerate each indexed pair's two sides followed by the indexed loop sides.

The ordered list retains every occurrence, including repeated values; it
does not identify a pair or loop by its coordinates.
-/
@[expose] def IndexedSeamPair.sideBank {faces : List CoordinateTriangle}
    (pairs : List (IndexedSeamPair faces)) (loops : List (IndexedLoop faces)) : List (IndexedSide faces) :=
  pairs.flatMap (fun pair => [pair.reverseSide, pair.forwardSide]) ++ loops.map (fun loop => loop.side)

/-- Read the ordered pair and loop occurrences in the original side bank. -/
theorem IndexedSeamPair.sideBank_eq {faces : List CoordinateTriangle}
    (pairs : List (IndexedSeamPair faces)) (loops : List (IndexedLoop faces)) :
    IndexedSeamPair.sideBank pairs loops =
      pairs.flatMap (fun pair => [pair.reverseSide, pair.forwardSide]) ++ loops.map (fun loop => loop.side) := by
  rfl

/-- A side in a pair's two-element bank retains its direction. -/
theorem IndexedSeamPair.side_choice {faces : List CoordinateTriangle}
    (pair : IndexedSeamPair faces) (side : IndexedSide faces)
    (member : side ∈ [pair.reverseSide, pair.forwardSide]) :
    ∃ reverse : Bool, side = pair.side reverse := by
  cases member with
  | head => exact ⟨true, rfl⟩
  | tail _ later =>
      cases later with
      | head => exact ⟨false, rfl⟩
      | tail _ impossible => cases impossible

/-- A side-bank member is an indexed pair side or an indexed loop side. -/
theorem IndexedSeamPair.sideBank_origin {faces : List CoordinateTriangle}
    (pairs : List (IndexedSeamPair faces)) (loops : List (IndexedLoop faces))
    (side : IndexedSide faces) (member : side ∈ IndexedSeamPair.sideBank pairs loops) :
    (∃ pair ∈ pairs, side = pair.reverseSide ∨ side = pair.forwardSide) ∨
      ∃ loop ∈ loops, side = loop.side := by
  cases Membership.mem_append.mp member with
  | inl paired =>
      obtain ⟨pair, inPairs, inSides⟩ := Flatten.mem_flatMap.mp paired
      obtain ⟨direction, same⟩ := pair.side_choice side inSides
      cases direction with
      | false => exact Or.inl ⟨pair, inPairs, Or.inr same⟩
      | true => exact Or.inl ⟨pair, inPairs, Or.inl same⟩
  | inr looped =>
      obtain ⟨loop, inLoops, same⟩ := Map.mem_map.mp looped
      exact Or.inr ⟨loop, inLoops, same.symm⟩

/-- Every displayed pair or loop side occurs in its combined indexed bank. -/
theorem IndexedSeamPair.sideBank_mem {faces : List CoordinateTriangle}
    (pairs : List (IndexedSeamPair faces)) (loops : List (IndexedLoop faces))
    (side : IndexedSide faces)
    (member : (∃ pair ∈ pairs, side = pair.reverseSide ∨ side = pair.forwardSide) ∨
      ∃ loop ∈ loops, side = loop.side) : side ∈ IndexedSeamPair.sideBank pairs loops := by
  apply Membership.mem_append.mpr
  cases member with
  | inl paired =>
      obtain ⟨pair, inPairs, reverse | forward⟩ := paired
      · exact Or.inl (Flatten.mem_flatMap.mpr ⟨pair, inPairs, reverse.symm ▸ List.Mem.head _⟩)
      · exact Or.inl (Flatten.mem_flatMap.mpr ⟨pair, inPairs, forward.symm ▸ List.Mem.tail _ (List.Mem.head _)⟩)
  | inr looped =>
      obtain ⟨loop, inLoops, same⟩ := looped
      exact Or.inr (Map.mem_map.mpr ⟨loop, inLoops, same.symm⟩)

/-- Fresh seam pairs enumerate distinct indexed side occurrences. -/
theorem LineCuts.freshIndexedSeamPairs_sideBank_nodup {first last : Canonical}
    {faces : List CoordinateTriangle} (work : LineCuts first last faces) :
    (IndexedSeamPair.sideBank work.freshIndexedSeamPairs []).Nodup := by
  have fibers : ∀ pair ∈ work.freshIndexedSeamPairs, [pair.reverseSide, pair.forwardSide].Nodup := by
    intro pair _
    have different : pair.reverseSide ≠ pair.forwardSide := by
      intro same
      exact (pair.oppositeSide_spec true).2 (congrArg Subtype.val same)
    apply List.Pairwise.cons
    · intro item member same
      exact different (same.trans (Membership.mem_singleton.mp member))
    · exact Nodup.nodup_singleton _
  have disjoint : ∀ firstPair ∈ work.freshIndexedSeamPairs, ∀ lastPair ∈ work.freshIndexedSeamPairs,
      firstPair ≠ lastPair → ∀ side ∈ [firstPair.reverseSide, firstPair.forwardSide],
      side ∉ [lastPair.reverseSide, lastPair.forwardSide] := by
    intro firstPair firstMember lastPair lastMember different side firstSide lastSide
    obtain ⟨firstDirection, firstRead⟩ := firstPair.side_choice side firstSide
    obtain ⟨lastDirection, lastRead⟩ := lastPair.side_choice side lastSide
    exact different (work.freshIndexedSeamPairs_side_unique firstPair lastPair firstMember lastMember
      firstDirection lastDirection (firstRead.symm.trans lastRead)).1
  have unique := Nodup.flatMap (fun pair : IndexedSeamPair work.leaves => [pair.reverseSide, pair.forwardSide])
    work.freshIndexedSeamPairs_nodup fibers disjoint
  change (_ ++ []).Nodup
  exact Eq.mpr (congrArg List.Nodup (Append.append_nil _)) unique

/-- The completed indexed children permute the two original side traces.

Both pair sides and endpoint-loop sides occur exactly once in this finite
reordering. The actual left and right lists and their original ordering
certificates are retained in all four pairing branches.
-/
theorem CutEdgePairing.indexedChildren_sideBank_perm {lineFirst lineLast a b : Canonical}
    {leftFaces rightFaces leaves : List CoordinateTriangle}
    (pairing : CutEdgePairing lineFirst lineLast a b leftFaces rightFaces leaves)
    (completion : pairing.Completion) (left right : List (IndexedSide leaves))
    (positions : pairing.CompletedSidePositions completion (left.map (fun side => side.val.source))
      (right.map (fun side => side.val.source)))
    (coordinates : pairing.SideCoordinates (left.map (fun side => sourceCoordinates leaves side.val))
      (right.map (fun side => sourceCoordinates leaves side.val))) :
    let children := pairing.indexedChildren completion left right positions coordinates
    List.Perm (left ++ right) (IndexedSeamPair.sideBank children.1 children.2) := by
  cases pairing with
  | whole pair =>
      let retained := IndexedSeamPair.ofSingletonSides pair left right positions.1 positions.2
        coordinates.1 coordinates.2
      have sides := IndexedSeamPair.ofSingletonSides_sources_eq pair left right positions.1 positions.2
        coordinates.1 coordinates.2
      change List.Perm (left ++ right) [retained.reverseSide, retained.forwardSide]
      have ordered : left ++ right = [retained.reverseSide, retained.forwardSide] :=
        congrArg₂ List.append sides.1 sides.2
      exact Eq.mpr (congrArg (fun input => List.Perm input [retained.reverseSide, retained.forwardSide]) ordered)
        (.cons _ (.cons _ .nil))
  | split middle leftPosition rightPosition onLine distinct firstPair lastPair =>
      let retained := IndexedSeamPair.ofSplitSides firstPair lastPair left right positions.1 positions.2
        coordinates.1 coordinates.2
      have sides := IndexedSeamPair.ofSplitSides_sources_eq firstPair lastPair left right positions.1 positions.2
        coordinates.1 coordinates.2
      change List.Perm (left ++ right)
        [retained.1.reverseSide, retained.1.forwardSide, retained.2.reverseSide, retained.2.forwardSide]
      have ordered : left ++ right =
          [retained.1.reverseSide, retained.2.reverseSide, retained.2.forwardSide, retained.1.forwardSide] :=
        congrArg₂ List.append sides.1 sides.2
      exact Eq.mpr (congrArg (fun input => List.Perm input
        [retained.1.reverseSide, retained.1.forwardSide, retained.2.reverseSide, retained.2.forwardSide]) ordered)
        (List.Perm.cons retained.1.reverseSide
          ((List.Perm.cons retained.2.reverseSide
            (List.Perm.swap retained.1.forwardSide retained.2.forwardSide [])).trans
            (List.Perm.swap retained.1.forwardSide retained.2.reverseSide [retained.2.forwardSide])))
  | leftSplit middle position onLine distinct firstEdge lastEdge rightEdge sign rightFirst rightLast =>
      let retained := IndexedSeamPair.ofLeftEndpointSides completion.1 completion.2 left right distinct
        positions coordinates.1 coordinates.2
      have sides := IndexedSeamPair.ofLeftEndpointSides_sources_eq completion.1 completion.2 left right distinct
        positions coordinates.1 coordinates.2
      change List.Perm (left ++ right) [retained.1.reverseSide, retained.1.forwardSide, retained.2.side]
      cases sides.1 with
      | inl first =>
          have ordered : left ++ right = [retained.2.side, retained.1.reverseSide, retained.1.forwardSide] :=
            congrArg₂ List.append first sides.2
          exact Eq.mpr (congrArg (fun input => List.Perm input
            [retained.1.reverseSide, retained.1.forwardSide, retained.2.side]) ordered)
            ((List.Perm.swap retained.1.reverseSide retained.2.side [retained.1.forwardSide]).trans
              (List.Perm.cons retained.1.reverseSide (List.Perm.swap retained.1.forwardSide retained.2.side [])))
      | inr last =>
          have ordered : left ++ right = [retained.1.reverseSide, retained.2.side, retained.1.forwardSide] :=
            congrArg₂ List.append last sides.2
          exact Eq.mpr (congrArg (fun input => List.Perm input
            [retained.1.reverseSide, retained.1.forwardSide, retained.2.side]) ordered) (.cons _ (.swap _ _ []))
  | rightSplit leftEdge sign leftFirst leftLast middle position onLine distinct firstEdge lastEdge =>
      let retained := IndexedSeamPair.ofRightEndpointSides completion.1 completion.2 left right distinct
        positions coordinates.1 coordinates.2
      have sides := IndexedSeamPair.ofRightEndpointSides_sources_eq completion.1 completion.2 left right distinct
        positions coordinates.1 coordinates.2
      change List.Perm (left ++ right) [retained.1.reverseSide, retained.1.forwardSide, retained.2.side]
      cases sides.2 with
      | inl first =>
          have ordered : left ++ right = [retained.1.reverseSide, retained.2.side, retained.1.forwardSide] :=
            congrArg₂ List.append sides.1 first
          exact Eq.mpr (congrArg (fun input => List.Perm input
            [retained.1.reverseSide, retained.1.forwardSide, retained.2.side]) ordered) (.cons _ (.swap _ _ []))
      | inr last =>
          have ordered : left ++ right = [retained.1.reverseSide, retained.1.forwardSide, retained.2.side] :=
            congrArg₂ List.append sides.1 last
          exact Eq.mpr (congrArg (fun input => List.Perm input
            [retained.1.reverseSide, retained.1.forwardSide, retained.2.side]) ordered)
            (.cons _ (.cons _ (.cons _ .nil)))

/-- The indexed pair and loop children cover both complete ordered input-side traces.

Every side in either actual trace is one of the retained indexed pair sides
or the retained mixed-endpoint loop side. The result covers whole, split and
both mixed endpoint branches without deduplicating coincident occurrences.
-/
theorem CutEdgePairing.indexedChildren_covers {lineFirst lineLast a b : Canonical}
    {leftFaces rightFaces leaves : List CoordinateTriangle}
    (pairing : CutEdgePairing lineFirst lineLast a b leftFaces rightFaces leaves)
    (completion : pairing.Completion) (left right : List (IndexedSide leaves))
    (positions : pairing.CompletedSidePositions completion (left.map (fun side => side.val.source))
      (right.map (fun side => side.val.source)))
    (coordinates : pairing.SideCoordinates (left.map (fun side => sourceCoordinates leaves side.val))
      (right.map (fun side => sourceCoordinates leaves side.val))) (side : IndexedSide leaves)
    (member : side ∈ left ∨ side ∈ right) :
    let result := pairing.indexedChildren completion left right positions coordinates
    (∃ pair ∈ result.1, side = pair.reverseSide ∨ side = pair.forwardSide) ∨
      ∃ loop ∈ result.2, side = loop.side := by
  cases pairing with
  | whole pair =>
      let retained := IndexedSeamPair.ofSingletonSides pair left right positions.1 positions.2
        coordinates.1 coordinates.2
      have sides := IndexedSeamPair.ofSingletonSides_sources_eq pair left right positions.1 positions.2
        coordinates.1 coordinates.2
      change (∃ item ∈ [retained], side = item.reverseSide ∨ side = item.forwardSide) ∨
        ∃ item ∈ ([] : List (IndexedLoop leaves)), side = item.side
      cases member with
      | inl member =>
          rw [sides.1] at member
          cases member with
          | head => exact Or.inl ⟨retained, List.Mem.head _, Or.inl rfl⟩
          | tail _ impossible => cases impossible
      | inr member =>
          rw [sides.2] at member
          cases member with
          | head => exact Or.inl ⟨retained, List.Mem.head _, Or.inr rfl⟩
          | tail _ impossible => cases impossible
  | split middle leftPosition rightPosition onLine distinct firstPair lastPair =>
      let retained := IndexedSeamPair.ofSplitSides firstPair lastPair left right positions.1 positions.2
        coordinates.1 coordinates.2
      have sides := IndexedSeamPair.ofSplitSides_sources_eq firstPair lastPair left right positions.1 positions.2
        coordinates.1 coordinates.2
      change (∃ item ∈ [retained.1, retained.2], side = item.reverseSide ∨ side = item.forwardSide) ∨
        ∃ item ∈ ([] : List (IndexedLoop leaves)), side = item.side
      cases member with
      | inl member =>
          rw [sides.1] at member
          cases member with
          | head => exact Or.inl ⟨retained.1, List.Mem.head _, Or.inl rfl⟩
          | tail _ member =>
              cases member with
              | head => exact Or.inl ⟨retained.2, List.Mem.tail _ (List.Mem.head _), Or.inl rfl⟩
              | tail _ impossible => cases impossible
      | inr member =>
          rw [sides.2] at member
          cases member with
          | head => exact Or.inl ⟨retained.2, List.Mem.tail _ (List.Mem.head _), Or.inr rfl⟩
          | tail _ member =>
              cases member with
              | head => exact Or.inl ⟨retained.1, List.Mem.head _, Or.inr rfl⟩
              | tail _ impossible => cases impossible
  | leftSplit middle position onLine distinct firstEdge lastEdge rightEdge sign rightFirst rightLast =>
      let retained := IndexedSeamPair.ofLeftEndpointSides completion.1 completion.2 left right distinct
        positions coordinates.1 coordinates.2
      have sides := IndexedSeamPair.ofLeftEndpointSides_sources_eq completion.1 completion.2 left right distinct
        positions coordinates.1 coordinates.2
      change (∃ item ∈ [retained.1], side = item.reverseSide ∨ side = item.forwardSide) ∨
        ∃ item ∈ [retained.2], side = item.side
      cases member with
      | inl member =>
          cases sides.1 with
          | inl order =>
              rw [order] at member
              cases member with
              | head => exact Or.inr ⟨retained.2, List.Mem.head _, rfl⟩
              | tail _ member =>
                  cases member with
                  | head => exact Or.inl ⟨retained.1, List.Mem.head _, Or.inl rfl⟩
                  | tail _ impossible => cases impossible
          | inr order =>
              rw [order] at member
              cases member with
              | head => exact Or.inl ⟨retained.1, List.Mem.head _, Or.inl rfl⟩
              | tail _ member =>
                  cases member with
                  | head => exact Or.inr ⟨retained.2, List.Mem.head _, rfl⟩
                  | tail _ impossible => cases impossible
      | inr member =>
          rw [sides.2] at member
          cases member with
          | head => exact Or.inl ⟨retained.1, List.Mem.head _, Or.inr rfl⟩
          | tail _ impossible => cases impossible
  | rightSplit leftEdge sign leftFirst leftLast middle position onLine distinct firstEdge lastEdge =>
      let retained := IndexedSeamPair.ofRightEndpointSides completion.1 completion.2 left right distinct
        positions coordinates.1 coordinates.2
      have sides := IndexedSeamPair.ofRightEndpointSides_sources_eq completion.1 completion.2 left right distinct
        positions coordinates.1 coordinates.2
      change (∃ item ∈ [retained.1], side = item.reverseSide ∨ side = item.forwardSide) ∨
        ∃ item ∈ [retained.2], side = item.side
      cases member with
      | inl member =>
          rw [sides.1] at member
          cases member with
          | head => exact Or.inl ⟨retained.1, List.Mem.head _, Or.inl rfl⟩
          | tail _ impossible => cases impossible
      | inr member =>
          cases sides.2 with
          | inl order =>
              rw [order] at member
              cases member with
              | head => exact Or.inr ⟨retained.2, List.Mem.head _, rfl⟩
              | tail _ member =>
                  cases member with
                  | head => exact Or.inl ⟨retained.1, List.Mem.head _, Or.inr rfl⟩
                  | tail _ impossible => cases impossible
          | inr order =>
              rw [order] at member
              cases member with
              | head => exact Or.inl ⟨retained.1, List.Mem.head _, Or.inr rfl⟩
              | tail _ member =>
                  cases member with
                  | head => exact Or.inr ⟨retained.2, List.Mem.head _, rfl⟩
                  | tail _ impossible => cases impossible

/-- Every indexed child side comes from one of the two supplied side traces.

The reverse direction of coverage includes both sides of each retained pair
and the loop produced by either mixed endpoint case.
-/
theorem CutEdgePairing.indexedChildren_origin {lineFirst lineLast a b : Canonical}
    {leftFaces rightFaces leaves : List CoordinateTriangle}
    (pairing : CutEdgePairing lineFirst lineLast a b leftFaces rightFaces leaves)
    (completion : pairing.Completion) (left right : List (IndexedSide leaves))
    (positions : pairing.CompletedSidePositions completion (left.map (fun side => side.val.source))
      (right.map (fun side => side.val.source)))
    (coordinates : pairing.SideCoordinates (left.map (fun side => sourceCoordinates leaves side.val))
      (right.map (fun side => sourceCoordinates leaves side.val))) (side : IndexedSide leaves)
    (member : let result := pairing.indexedChildren completion left right positions coordinates
      (∃ pair ∈ result.1, side = pair.reverseSide ∨ side = pair.forwardSide) ∨
        ∃ loop ∈ result.2, side = loop.side) : side ∈ left ∨ side ∈ right := by
  cases pairing with
  | whole pair =>
      let retained := IndexedSeamPair.ofSingletonSides pair left right positions.1 positions.2
        coordinates.1 coordinates.2
      change (∃ item ∈ [retained], side = item.reverseSide ∨ side = item.forwardSide) ∨
        ∃ item ∈ ([] : List (IndexedLoop leaves)), side = item.side at member
      cases member with
      | inl paired =>
          obtain ⟨item, itemMember, same⟩ := paired
          cases itemMember with
          | head =>
              cases same with
              | inl eq =>
                  rw [eq]
                  exact Or.inl (IndexedSeamPair.ofSingletonSides_reverse_mem pair left right positions.1
                    positions.2 coordinates.1 coordinates.2)
              | inr eq =>
                  rw [eq]
                  exact Or.inr (IndexedSeamPair.ofSingletonSides_forward_mem pair left right positions.1
                    positions.2 coordinates.1 coordinates.2)
          | tail _ impossible => cases impossible
      | inr looped =>
          obtain ⟨_, impossible, _⟩ := looped
          cases impossible
  | split middle leftPosition rightPosition onLine distinct firstPair lastPair =>
      let retained := IndexedSeamPair.ofSplitSides firstPair lastPair left right positions.1 positions.2
        coordinates.1 coordinates.2
      have sources := IndexedSeamPair.ofSplitSides_sources firstPair lastPair left right positions.1 positions.2
        coordinates.1 coordinates.2
      change (∃ item ∈ [retained.1, retained.2], side = item.reverseSide ∨ side = item.forwardSide) ∨
        ∃ item ∈ ([] : List (IndexedLoop leaves)), side = item.side at member
      cases member with
      | inl paired =>
          obtain ⟨item, itemMember, same⟩ := paired
          cases itemMember with
          | head =>
              cases same with
              | inl eq => rw [eq]; exact Or.inl sources.1
              | inr eq => rw [eq]; exact Or.inr sources.2.2.1
          | tail _ later =>
              cases later with
              | head =>
                  cases same with
                  | inl eq => rw [eq]; exact Or.inl sources.2.1
                  | inr eq => rw [eq]; exact Or.inr sources.2.2.2
              | tail _ impossible => cases impossible
      | inr looped =>
          obtain ⟨_, impossible, _⟩ := looped
          cases impossible
  | leftSplit middle position onLine distinct firstEdge lastEdge rightEdge sign rightFirst rightLast =>
      let retained := IndexedSeamPair.ofLeftEndpointSides completion.1 completion.2 left right distinct
        positions coordinates.1 coordinates.2
      have sources := IndexedSeamPair.ofLeftEndpointSides_sources completion.1 completion.2 left right distinct
        positions coordinates.1 coordinates.2
      change (∃ item ∈ [retained.1], side = item.reverseSide ∨ side = item.forwardSide) ∨
        ∃ item ∈ [retained.2], side = item.side at member
      cases member with
      | inl paired =>
          obtain ⟨item, itemMember, same⟩ := paired
          cases itemMember with
          | head =>
              cases same with
              | inl eq => rw [eq]; exact Or.inl sources.1
              | inr eq => rw [eq]; exact Or.inr sources.2.1
          | tail _ impossible => cases impossible
      | inr looped =>
          obtain ⟨item, itemMember, same⟩ := looped
          cases itemMember with
          | head => rw [same]; exact Or.inl sources.2.2
          | tail _ impossible => cases impossible
  | rightSplit leftEdge sign leftFirst leftLast middle position onLine distinct firstEdge lastEdge =>
      let retained := IndexedSeamPair.ofRightEndpointSides completion.1 completion.2 left right distinct
        positions coordinates.1 coordinates.2
      have sources := IndexedSeamPair.ofRightEndpointSides_sources completion.1 completion.2 left right distinct
        positions coordinates.1 coordinates.2
      change (∃ item ∈ [retained.1], side = item.reverseSide ∨ side = item.forwardSide) ∨
        ∃ item ∈ [retained.2], side = item.side at member
      cases member with
      | inl paired =>
          obtain ⟨item, itemMember, same⟩ := paired
          cases itemMember with
          | head =>
              cases same with
              | inl eq => rw [eq]; exact Or.inl sources.1
              | inr eq => rw [eq]; exact Or.inr sources.2.1
          | tail _ impossible => cases impossible
      | inr looped =>
          obtain ⟨item, itemMember, same⟩ := looped
          cases itemMember with
          | head => rw [same]; exact Or.inr sources.2.2
          | tail _ impossible => cases impossible

/-- Read the coordinate edge candidate owned by an indexed seam pair. -/
@[expose] def IndexedSeamPair.candidate {faces : List CoordinateTriangle} (seam : IndexedSeamPair faces) :
    EdgeCandidate faces :=
  ⟨seam.first, seam.last, seam.pair⟩

/-- All indexed children read back the pairing's exact ordered pair and loop children. -/
theorem CutEdgePairing.indexedChildren_readback {lineFirst lineLast a b : Canonical}
    {leftFaces rightFaces leaves : List CoordinateTriangle}
    (pairing : CutEdgePairing lineFirst lineLast a b leftFaces rightFaces leaves)
    (completion : pairing.Completion) (left right : List (IndexedSide leaves))
    (positions : pairing.CompletedSidePositions completion (left.map (fun side => side.val.source))
      (right.map (fun side => side.val.source)))
    (coordinates : pairing.SideCoordinates (left.map (fun side => sourceCoordinates leaves side.val))
      (right.map (fun side => sourceCoordinates leaves side.val))) :
    let result := pairing.indexedChildren completion left right positions coordinates
    result.1.map IndexedSeamPair.candidate = pairing.childPairs completion ∧
      result.2.map IndexedLoop.candidate = pairing.childLoops completion := by
  cases pairing with
  | whole pair =>
      exact ⟨congrArg (fun value => [value])
        (IndexedSeamPair.ofSingletonSides_pair pair left right positions.1 positions.2
          coordinates.1 coordinates.2), rfl⟩
  | split middle leftPosition rightPosition onLine distinct firstPair lastPair =>
      exact ⟨IndexedSeamPair.ofSplitSides_pairs firstPair lastPair left right positions.1 positions.2
        coordinates.1 coordinates.2, rfl⟩
  | leftSplit middle position onLine distinct firstEdge lastEdge rightEdge sign rightFirst rightLast =>
      have result := IndexedSeamPair.ofLeftEndpointSides_readback completion.1 completion.2 left right distinct
        positions coordinates.1 coordinates.2
      exact ⟨congrArg (fun value => [value]) result.1, congrArg (fun value => [value]) result.2⟩
  | rightSplit leftEdge sign leftFirst leftLast middle position onLine distinct firstEdge lastEdge =>
      have result := IndexedSeamPair.ofRightEndpointSides_readback completion.1 completion.2 left right distinct
        positions coordinates.1 coordinates.2
      exact ⟨congrArg (fun value => [value]) result.1, congrArg (fun value => [value]) result.2⟩

/-- Read paired children from the same stored cut-pair result. -/
@[expose] def LineCuts.PairStep.childPairs {lineFirst lineLast first last : Canonical} {faces : List CoordinateTriangle}
    {work : LineCuts lineFirst lineLast faces} {pair : EdgePair first last faces}
    (step : work.PairStep pair) : List (EdgeCandidate work.leaves) :=
  step.pairing.childPairs step.completion

/-- Read endpoint loops from the same stored cut-pair result. -/
@[expose] def LineCuts.PairStep.childLoops {lineFirst lineLast first last : Canonical} {faces : List CoordinateTriangle}
    {work : LineCuts lineFirst lineLast faces} {pair : EdgePair first last faces}
    (step : work.PairStep pair) : List (LoopCandidate work.leaves) :=
  step.pairing.childLoops step.completion

/-- Build indexed children using the exact supplied original pair-step cache.

The selected entries, pairing and completion are taken from `retained.val`;
the equality certifies that it is the original pair transport.
-/
@[expose] def IndexedSeamPair.transportRetained {lineFirst lineLast : Canonical} {faces : List CoordinateTriangle}
    (work : LineCuts lineFirst lineLast faces) (seam : IndexedSeamPair faces)
    (retained : {value : work.PairStep seam.pair // value = work.transportEdgePair seam.pair}) :
    List (IndexedSeamPair work.leaves) × List (IndexedLoop work.leaves) := by
  let step := retained.val
  let ordered := step.ordered
  let left := ordered.leftEntry.sideSources seam.reverseSide.val.first
  let right := ordered.rightEntry.sideSources seam.forwardSide.val.first
  have positions : step.pairing.CompletedSidePositions step.completion
      (left.map (fun side => side.val.source)) (right.map (fun side => side.val.source)) := by
    cases retained with
    | mk value same =>
      cases same
      exact seam.transport_completedSidePositions work
  have coordinates : step.pairing.SideCoordinates
      (left.map (fun side => sourceCoordinates work.leaves side.val))
      (right.map (fun side => sourceCoordinates work.leaves side.val)) := by
    cases retained with
    | mk value same =>
      cases same
      exact seam.transport_sideCoordinates work
  exact step.pairing.indexedChildren step.completion left right positions coordinates

/-- The actual retained pair step covers both of its complete indexed side traces.

Each trace side is an output pair side or a mixed-endpoint loop side of the
same retained pair step. This does not identify either input side with an
original outer boundary occurrence.
-/
theorem IndexedSeamPair.transportRetained_covers {lineFirst lineLast : Canonical}
    {faces : List CoordinateTriangle} (work : LineCuts lineFirst lineLast faces)
    (seam : IndexedSeamPair faces)
    (retained : {value : work.PairStep seam.pair // value = work.transportEdgePair seam.pair})
    (side : IndexedSide work.leaves)
    (member : side ∈ retained.val.ordered.leftEntry.sideSources seam.reverseSide.val.first ∨
      side ∈ retained.val.ordered.rightEntry.sideSources seam.forwardSide.val.first) :
    let result := seam.transportRetained work retained
    (∃ pair ∈ result.1, side = pair.reverseSide ∨ side = pair.forwardSide) ∨
      ∃ loop ∈ result.2, side = loop.side := by
  unfold IndexedSeamPair.transportRetained
  exact CutEdgePairing.indexedChildren_covers _ _ _ _ _ _ side member

/-- The actual retained pair step covers all descendants of either original indexed side. -/
theorem IndexedSeamPair.transportRetained_sideDescendants {lineFirst lineLast : Canonical}
    {faces : List CoordinateTriangle} (work : LineCuts lineFirst lineLast faces)
    (seam : IndexedSeamPair faces)
    (retained : {value : work.PairStep seam.pair // value = work.transportEdgePair seam.pair})
    (side : IndexedSide work.leaves)
    (member : side ∈ work.sideDescendants seam.reverseSide ∨ side ∈ work.sideDescendants seam.forwardSide) :
    let result := seam.transportRetained work retained
    (∃ pair ∈ result.1, side = pair.reverseSide ∨ side = pair.forwardSide) ∨
      ∃ loop ∈ result.2, side = loop.side := by
  let ordered := retained.val.ordered
  have indices := work.transportEdgePair_indices seam.pair
  have leftIndex : ordered.leftEntry.index = seam.reverseSide.val.source.val := by
    have same := congrArg (fun step : work.PairStep seam.pair => step.ordered.leftIndex) retained.property
    exact ordered.leftEntry_index.trans (same.trans (indices.1.trans (congrArg Fin.val seam.leftIndex)))
  have rightIndex : ordered.rightEntry.index = seam.forwardSide.val.source.val := by
    have same := congrArg (fun step : work.PairStep seam.pair => step.ordered.rightIndex) retained.property
    exact ordered.rightEntry_index.trans (same.trans (indices.2.trans (congrArg Fin.val seam.rightIndex)))
  have left := ordered.leftEntry.sideDescendants_indexedSide seam.reverseSide leftIndex
  have right := ordered.rightEntry.sideDescendants_indexedSide seam.forwardSide rightIndex
  apply seam.transportRetained_covers work retained side
  cases member with
  | inl inLeft => exact Or.inl (Eq.mp (congrArg (fun list => side ∈ list) left) inLeft)
  | inr inRight => exact Or.inr (Eq.mp (congrArg (fun list => side ∈ list) right) inRight)

/-- Each indexed child of a retained pair step descends from one of its input sides. -/
theorem IndexedSeamPair.transportRetained_origin {lineFirst lineLast : Canonical}
    {faces : List CoordinateTriangle} (work : LineCuts lineFirst lineLast faces)
    (seam : IndexedSeamPair faces)
    (retained : {value : work.PairStep seam.pair // value = work.transportEdgePair seam.pair})
    (side : IndexedSide work.leaves)
    (member : let result := seam.transportRetained work retained
      (∃ pair ∈ result.1, side = pair.reverseSide ∨ side = pair.forwardSide) ∨
        ∃ loop ∈ result.2, side = loop.side) :
    side ∈ work.sideDescendants seam.reverseSide ∨ side ∈ work.sideDescendants seam.forwardSide := by
  let ordered := retained.val.ordered
  have indices := work.transportEdgePair_indices seam.pair
  have leftIndex : ordered.leftEntry.index = seam.reverseSide.val.source.val := by
    have same := congrArg (fun step : work.PairStep seam.pair => step.ordered.leftIndex) retained.property
    exact ordered.leftEntry_index.trans (same.trans (indices.1.trans (congrArg Fin.val seam.leftIndex)))
  have rightIndex : ordered.rightEntry.index = seam.forwardSide.val.source.val := by
    have same := congrArg (fun step : work.PairStep seam.pair => step.ordered.rightIndex) retained.property
    exact ordered.rightEntry_index.trans (same.trans (indices.2.trans (congrArg Fin.val seam.rightIndex)))
  have left := ordered.leftEntry.sideDescendants_indexedSide seam.reverseSide leftIndex
  have right := ordered.rightEntry.sideDescendants_indexedSide seam.forwardSide rightIndex
  have origin : side ∈ ordered.leftEntry.sideSources seam.reverseSide.val.first ∨
      side ∈ ordered.rightEntry.sideSources seam.forwardSide.val.first := by
    unfold IndexedSeamPair.transportRetained at member
    exact CutEdgePairing.indexedChildren_origin _ _ _ _ _ _ side member
  cases origin with
  | inl inLeft => exact Or.inl (Eq.mpr (congrArg (fun list => side ∈ list) left) inLeft)
  | inr inRight => exact Or.inr (Eq.mpr (congrArg (fun list => side ∈ list) right) inRight)

/-- A retained pair step preserves the complete multiset of its two side traces. -/
theorem IndexedSeamPair.transportRetained_sideBank_perm {lineFirst lineLast : Canonical}
    {faces : List CoordinateTriangle} (work : LineCuts lineFirst lineLast faces)
    (seam : IndexedSeamPair faces)
    (retained : {value : work.PairStep seam.pair // value = work.transportEdgePair seam.pair}) :
    let result := seam.transportRetained work retained
    List.Perm (work.sideDescendants seam.reverseSide ++ work.sideDescendants seam.forwardSide)
      (IndexedSeamPair.sideBank result.1 result.2) := by
  let ordered := retained.val.ordered
  have indices := work.transportEdgePair_indices seam.pair
  have leftIndex : ordered.leftEntry.index = seam.reverseSide.val.source.val := by
    have same := congrArg (fun step : work.PairStep seam.pair => step.ordered.leftIndex) retained.property
    exact ordered.leftEntry_index.trans (same.trans (indices.1.trans (congrArg Fin.val seam.leftIndex)))
  have rightIndex : ordered.rightEntry.index = seam.forwardSide.val.source.val := by
    have same := congrArg (fun step : work.PairStep seam.pair => step.ordered.rightIndex) retained.property
    exact ordered.rightEntry_index.trans (same.trans (indices.2.trans (congrArg Fin.val seam.rightIndex)))
  have left := ordered.leftEntry.sideDescendants_indexedSide seam.reverseSide leftIndex
  have right := ordered.rightEntry.sideDescendants_indexedSide seam.forwardSide rightIndex
  have perm : List.Perm
      (ordered.leftEntry.sideSources seam.reverseSide.val.first ++
        ordered.rightEntry.sideSources seam.forwardSide.val.first)
      (IndexedSeamPair.sideBank (seam.transportRetained work retained).1
        (seam.transportRetained work retained).2) := by
    unfold IndexedSeamPair.transportRetained
    exact CutEdgePairing.indexedChildren_sideBank_perm _ _ _ _ _ _
  exact Eq.mpr (congrArg (fun sides => List.Perm sides
    (IndexedSeamPair.sideBank (seam.transportRetained work retained).1
      (seam.transportRetained work retained).2)) (congrArg₂ List.append left right)) perm

/-- A single retained pair step has distinct indexed child sides and loops.

Both original pair sides are distinct. Their actual side-batch descendants
remain distinct, and the retained pair step permutes exactly those
occurrences, including a mixed-endpoint loop when one is produced.
-/
theorem IndexedSeamPair.transportRetained_sideBank_nodup {lineFirst lineLast : Canonical}
    {faces : List CoordinateTriangle} (work : LineCuts lineFirst lineLast faces)
    (seam : IndexedSeamPair faces)
    (retained : {value : work.PairStep seam.pair // value = work.transportEdgePair seam.pair}) :
    let result := seam.transportRetained work retained
    (IndexedSeamPair.sideBank result.1 result.2).Nodup := by
  have sidesDistinct : seam.reverseSide ≠ seam.forwardSide := by
    intro same
    exact (seam.oppositeSide_spec true).2 (congrArg Subtype.val same)
  have initial : [seam.reverseSide, seam.forwardSide].Nodup := by
    apply List.Pairwise.cons
    · intro item member equal
      exact sidesDistinct (equal.trans (Membership.mem_singleton.mp member))
    · exact Nodup.nodup_singleton _
  let batch := work.sideBatch [seam.reverseSide, seam.forwardSide]
  have sourceEq : batch.sources = work.sideDescendants seam.reverseSide ++
      work.sideDescendants seam.forwardSide := by
    rw [batch.sources_eq]
    change work.sideDescendants seam.reverseSide ++ (work.sideDescendants seam.forwardSide ++ []) = _
    rw [Append.append_nil]
  have distinct : (work.sideDescendants seam.reverseSide ++ work.sideDescendants seam.forwardSide).Nodup :=
    Eq.mp (congrArg List.Nodup sourceEq) (batch.sources_nodup initial)
  exact Permutation.nodup (seam.transportRetained_sideBank_perm work retained) distinct

/-- Equal retained pair-step sides have the same original child-bank position. -/
theorem IndexedSeamPair.transportRetained_sideBank_position_unique {lineFirst lineLast : Canonical}
    {faces : List CoordinateTriangle} (work : LineCuts lineFirst lineLast faces)
    (seam : IndexedSeamPair faces)
    (retained : {value : work.PairStep seam.pair // value = work.transportEdgePair seam.pair}) :
    let result := seam.transportRetained work retained
    let sides := IndexedSeamPair.sideBank result.1 result.2
    ∀ first last : Fin sides.length, sides[first.val]'first.isLt = sides[last.val]'last.isLt → first = last := by
  dsimp only
  intro first last same
  exact Fin.ext (Nodup.getElem_index_injective (seam.transportRetained_sideBank_nodup work retained)
    first.isLt last.isLt same)

/-- Indexed retained pair work reads the exact stored ordered pair and loop outputs. -/
theorem IndexedSeamPair.transportRetained_readback {lineFirst lineLast : Canonical}
    {faces : List CoordinateTriangle} (work : LineCuts lineFirst lineLast faces) (seam : IndexedSeamPair faces)
    (retained : {value : work.PairStep seam.pair // value = work.transportEdgePair seam.pair}) :
    let result := seam.transportRetained work retained
    result.1.map IndexedSeamPair.candidate = retained.val.childPairs ∧
      result.2.map IndexedLoop.candidate = retained.val.childLoops := by
  unfold IndexedSeamPair.transportRetained
  apply CutEdgePairing.indexedChildren_readback

end Purelib.Geometry.Triangles.BoxRefinement
