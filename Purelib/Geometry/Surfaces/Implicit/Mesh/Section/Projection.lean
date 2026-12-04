module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Lift
public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.Segment
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Sampling
import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.SharedFace
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Geometry.Space.Tetrahedron.Fiber
import Purelib.Geometry.Space.Tetrahedron.Fiber.Section.Coordinates

/-!
# Exact own-mesh projection of a retained implicit-face sample

An admitted near-zero point on an original lifted fiber recovers the same
piecewise-linear zero. The original pair checks identify that physical
point even when location chooses a different incident tetrahedron.
-/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared

open Purelib.Algebra.FiniteSum.Fin (sumFin_congr)
open Purelib.Data.Fin (divNat modNat mkDivMod_divNat_modNat)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Fraction renaming abs → ratAbs
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Box.Partition.Tetrahedra (vertices_mkDivMod)
open Purelib.Geometry.Space.Tetrahedron (Barycentric)
open Purelib.Geometry.Space.Tetrahedron renaming Fiber → TetrahedronFiber
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {prepared : Prepared input equation}

/-- Read one coordinate of the exact linear face position retained by the original location. -/
public theorem LocatedFace.linearCoordinate_eq {point : Fin 3 → Rational}
    (located : LocatedFace prepared point) (axis : Fin 3) :
    spatialCoordinate (prepared.linearPosition located.index located.coordinates.val) axis =
      located.original.projectedCoordinate axis := by
  have position : located.original.projectedPosition = prepared.linearPosition located.index located.coordinates.val :=
    located.linearPosition_eq
  rw [← position, located.original.projectedPosition_eq, spatialCoordinate_assembled]

namespace FaceLift

variable {index : Fin prepared.flat.faceCount} {weights : Fin 3 → Rational}

/-- The original face point vanishes on its tetrahedron's retained affine interpolant. -/
public theorem linearZero (lifted : FaceLift prepared index weights) :
    lifted.point.affine lifted.readings.value = 0 := by
  let values := fun vertex => prepared.samples.values.get (prepared.ambient.proposal.corner lifted.cell vertex)
  have original (vertex : Fin 4) : lifted.readings.value vertex = values vertex := by
    change ((prepared.sections.get (divNat lifted.cell)).get (modNat lifted.cell)).readings.value vertex = _
    rw [prepared.inspection.readings, prepared.samples.readings_value, mkDivMod_divNat_modNat lifted.cell]
  have zero : lifted.point.affine values = 0 :=
    lifted.coordinates.affine_zero values ((prepared.inventories.get lifted.cell).originalCorner_zero lifted.face)
  exact (sumFin_congr (fun vertex =>
    congrArg (fun value => lifted.point.weight vertex * value) (original vertex))).trans zero

/-- The endpoints of an interior sampling clock recover the same normalized weights. -/
private theorem recoveredWeights {labels : Fin 4 → Bool} (fiber : TetrahedronFiber labels) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) (sample : Barycentric)
    (same : sample = fiber.atTime time lower upper) (mixed : sample.Mixed labels) (vertex : Fin 4) :
    (sample.fiber labels mixed).first.weight vertex = fiber.first.weight vertex ∧
      (sample.fiber labels mixed).last.weight vertex = fiber.last.weight vertex := by
  subst sample
  have clock := fiber.atTime_mass time lower upper
  exact fiber.atTime_fiber_weight (clock ▸ mixed.2) (clock ▸ mixed.clock_lt_one) vertex

variable {lifted : FaceLift prepared index weights} {point : Fin 3 → Rational}

/-- Locate the displayed point in its original lifted fiber's tetrahedron. -/
private def ownLocation (lifted : FaceLift prepared index weights) (weightsAtClock : Barycentric)
    (spatial : weightsAtClock.position
      ((input.partition.leaves.get (divNat lifted.cell)).tetrahedronVertices (modNat lifted.cell)) =
        ⟨point 0, point 1, point 2⟩)
    (small : ratAbs (equation.eval point) < prepared.clearance.margin) :
    SectionVolume.FiberLocation prepared.sections point := by
  let leaf := divNat lifted.cell
  let native := modNat lifted.cell
  let child := input.partition.leaves.get leaf
  let inspection := (prepared.sections.get leaf).get native
  have paid : ratAbs (spatialEval equation (weightsAtClock.position (child.tetrahedronVertices native))) <
      inspection.clearance := by
    rw [spatial, spatialEval_coordinates]
    exact small.trans_le (prepared.clearance.le_cell leaf native)
  exact ⟨leaf, ⟨native, weightsAtClock, spatial⟩,
    inspection.locateCrossing (prepared.sectionsReady leaf native) weightsAtClock paid⟩

/-- The original affine retraction stays fixed at every mixed point on the displayed fiber. -/
private theorem affineProjection_atTime (lifted : FaceLift prepared index weights)
    (clock : Rational) (lower : 0 ≤ clock) (upper : clock ≤ 1)
    (signs : FaceSigns ((input.partition.leaves.get (divNat lifted.cell)).tetrahedronVertices (modNat lifted.cell))
      lifted.readings.label (spatialEval equation))
    (mixed : ((lifted.point.fiber lifted.readings.label lifted.mixed).atTime clock lower upper).Mixed
      lifted.readings.label) :
    let weightsAtClock := (lifted.point.fiber lifted.readings.label lifted.mixed).atTime clock lower upper
    (signs.linearPointFromReadings weightsAtClock mixed lifted.readings.value lifted.readings.value_eq).val.position
      ((input.partition.leaves.get (divNat lifted.cell)).tetrahedronVertices (modNat lifted.cell)) =
      prepared.linearPosition index weights := by
  let weightsAtClock := (lifted.point.fiber lifted.readings.label lifted.mixed).atTime clock lower upper
  let vertices := (input.partition.leaves.get (divNat lifted.cell)).tetrahedronVertices (modNat lifted.cell)
  let labels := lifted.readings.label
  let values := lifted.readings.value
  let fiber := lifted.point.fiber labels lifted.mixed
  let recovered := weightsAtClock.fiber labels mixed
  have endpoints (vertex : Fin 4) :
      recovered.first.weight vertex = fiber.first.weight vertex ∧
        recovered.last.weight vertex = fiber.last.weight vertex :=
    recoveredWeights fiber clock lower upper weightsAtClock rfl mixed vertex
  have affine (reading : Fin 4 → Rational) :
      recovered.first.affine reading = fiber.first.affine reading ∧
        recovered.last.affine reading = fiber.last.affine reading :=
    ⟨sumFin_congr (fun vertex => congrArg (fun value => value * reading vertex) (endpoints vertex).1),
      sumFin_congr (fun vertex => congrArg (fun value => value * reading vertex) (endpoints vertex).2)⟩
  have first : recovered.first.position vertices = fiber.first.position vertices :=
    Vector3.ext ((affine (fun vertex => (vertices vertex).t)).1)
      ((affine (fun vertex => (vertices vertex).r)).1) ((affine (fun vertex => (vertices vertex).s)).1)
  have last : recovered.last.position vertices = fiber.last.position vertices :=
    Vector3.ext ((affine (fun vertex => (vertices vertex).t)).2)
      ((affine (fun vertex => (vertices vertex).r)).2) ((affine (fun vertex => (vertices vertex).s)).2)
  have readback (endpoint : Barycentric) :
      endpoint.affine values = endpoint.affine (fun vertex => spatialEval equation (vertices vertex)) :=
    sumFin_congr (fun vertex => congrArg (fun value => endpoint.weight vertex * value)
      (lifted.readings.value_eq vertex))
  have negative : fiber.first.affine values < 0 :=
    (readback fiber.first).symm ▸ signs.affine_negative fiber
  have positive : 0 < fiber.last.affine values :=
    (readback fiber.last).symm ▸ signs.affine_positive_last fiber
  let time := lifted.point.mass labels true
  have zero : (fiber.atTime time lifted.mixed.2.le lifted.mixed.clock_lt_one.le).affine values = 0 :=
    (sumFin_congr (fun vertex => congrArg (fun value => value * values vertex)
      (lifted.point.fiber_atTime_weight labels lifted.mixed vertex))).trans lifted.linearZero
  have clock : recovered.affineZero values = time := by
    calc
      _ = fiber.affineZero values := by
        unfold TetrahedronFiber.affineZero
        rw [(affine values).1, (affine values).2]
      _ = _ := (fiber.affineZero_unique values negative positive time lifted.mixed.2.le
        lifted.mixed.clock_lt_one.le zero).symm
  refine (signs.linearPointFromReadings_position weightsAtClock mixed values
    lifted.readings.value_eq).trans ?_
  change Vector3.add (Vector3.scale (1 - recovered.affineZero values) (recovered.first.position vertices))
    (Vector3.scale (recovered.affineZero values) (recovered.last.position vertices)) = _
  rw [first, last, clock]
  exact (fiber.atTime_position time lifted.mixed.2.le lifted.mixed.clock_lt_one.le vertices).symm.trans
    ((FaceSigns.original_position (vertices := vertices) lifted.point lifted.mixed).trans lifted.linearPosition_eq)

/-- Projecting within the original tetrahedron recovers the supplied linear face point. -/
private theorem ownLocation_linearPosition (lifted : FaceLift prepared index weights)
    (clock : Rational) (lower : 0 ≤ clock) (upper : clock ≤ 1)
    (spatial : ((lifted.point.fiber lifted.readings.label lifted.mixed).atTime clock lower upper).position
      ((input.partition.leaves.get (divNat lifted.cell)).tetrahedronVertices (modNat lifted.cell)) =
        ⟨point 0, point 1, point 2⟩)
    (small : ratAbs (equation.eval point) < prepared.clearance.margin) :
    let weightsAtClock := (lifted.point.fiber lifted.readings.label lifted.mixed).atTime clock lower upper
    let location := lifted.ownLocation weightsAtClock spatial small
    location.linearPoint.val.position
      ((input.partition.leaves.get location.leaf).tetrahedronVertices location.tetrahedron.index) =
      prepared.linearPosition index weights := by
  let weightsAtClock := (lifted.point.fiber lifted.readings.label lifted.mixed).atTime clock lower upper
  let location := lifted.ownLocation weightsAtClock spatial small
  change location.linearPoint.val.position
    ((input.partition.leaves.get (divNat lifted.cell)).tetrahedronVertices (modNat lifted.cell)) = _
  rw [location.linearPoint_eq]
  exact lifted.affineProjection_atTime clock lower upper location.admitted.faceSigns location.mixed

/-- Any admitted location of an original fiber clock reads the same physical linear position.

The position is identified in the original tetrahedron first, then
transported through the checked shared face to the actual location.
-/
private theorem linearPosition_of_located_atTime (lifted : FaceLift prepared index weights)
    (clock : Rational) (lower : 0 ≤ clock) (upper : clock ≤ 1)
    (spatial : ((lifted.point.fiber lifted.readings.label lifted.mixed).atTime clock lower upper).position
      ((input.partition.leaves.get (divNat lifted.cell)).tetrahedronVertices (modNat lifted.cell)) =
        ⟨point 0, point 1, point 2⟩)
    (small : ratAbs (equation.eval point) < prepared.clearance.margin)
    (located : LocatedFace prepared point) :
    prepared.linearPosition located.index located.coordinates.val = prepared.linearPosition index weights := by
  let original := lifted.ownLocation _ spatial small
  exact located.linearPosition_eq.symm.trans
    ((SectionVolume.FiberLocation.sharedLinearPosition prepared.checkedFaces prepared.proper
      located.original original).trans (lifted.ownLocation_linearPosition clock lower upper spatial small))

/-- Locating an admitted point of the original fiber recovers its exact physical linear face point.

A checkable spatial readback identifies the point at one displayed clock
of the original fiber. The global locator may choose a different incident
tetrahedron, subject to the original pair checks.
-/
public theorem locateNearFace_linearPosition_atTime (lifted : FaceLift prepared index weights)
    (clock : Rational) (lower : 0 ≤ clock) (upper : clock ≤ 1)
    (spatial : ((lifted.point.fiber lifted.readings.label lifted.mixed).atTime clock lower upper).position
      ((input.partition.leaves.get (divNat lifted.cell)).tetrahedronVertices (modNat lifted.cell)) =
        ⟨point 0, point 1, point 2⟩)
    (inside : box.Contains point) (small : ratAbs (equation.eval point) < prepared.clearance.margin) :
    let located := prepared.locateNearFace point inside small
    prepared.linearPosition located.index located.coordinates.val = prepared.linearPosition index weights :=
  lifted.linearPosition_of_located_atTime clock lower upper spatial small (prepared.locateNearFace point inside small)

/-- A retained sample's barycentric point reads back to its original ambient coordinates. -/
private theorem CrossingSample.barycentric_position {depth : Nat} (sample : lifted.CrossingSample depth) :
    sample.barycentric.position
      ((input.partition.leaves.get (divNat lifted.cell)).tetrahedronVertices (modNat lifted.cell)) =
        ⟨sample.point 0, sample.point 1, sample.point 2⟩ := by
  let child := input.partition.leaves.get (divNat lifted.cell)
  let native := modNat lifted.cell
  exact (child.tetrahedron_position_eq native sample.barycentric).trans
    (Vector3.ext (sample.point_eq 0).symm (sample.point_eq 1).symm (sample.point_eq 2).symm)

/-- Locate a retained near-zero sample within the lifted face's original tetrahedron.

The result uses the sample's stored barycentric point and bracket
evaluation. Its packed original cell is the cell of the given lift.
-/
public def CrossingSample.locateInSourceCell {depth : Nat} (sample : lifted.CrossingSample depth)
    (small : ratAbs sample.bracket.lowerValue < prepared.clearance.margin) :
    {found : prepared.LocatedFace sample.point //
      Fin.mkDivMod found.original.leaf found.original.tetrahedron.index = lifted.cell} := by
  let location := lifted.ownLocation sample.barycentric sample.barycentric_position (sample.value_eq ▸ small)
  refine ⟨prepared.locateFiberFace location, ?_⟩
  rw [prepared.locateFiberFace_original location]
  exact mkDivMod_divNat_modNat lifted.cell

/-- Every admitted location of the same retained sample reads the original physical linear face point.

The point uses its own coordinate presentation and located face. The
three exact original coordinates identify its retained bracket sample
without requiring equality of the two presentations as functions.
-/
public theorem CrossingSample.linearPosition_of_located {depth : Nat} (sample : lifted.CrossingSample depth)
    (located : LocatedFace prepared point) (same : ∀ axis, point axis = sample.point axis)
    (small : ratAbs (equation.eval point) < prepared.clearance.margin) :
    prepared.linearPosition located.index located.coordinates.val = prepared.linearPosition index weights := by
  apply lifted.linearPosition_of_located_atTime sample.bracket.interval.lower sample.clock.1 sample.clock.2
    _ small located
  rw [← sample.barycentric_eq]
  exact sample.barycentric_position.trans (Vector3.ext (same 0).symm (same 1).symm (same 2).symm)

/-- Locating a retained near-zero sample recovers the original physical linear face point.

The residual uses the already evaluated lower bracket value. Both
locations retain their original tetrahedra, and the checked intersection
identifies the projections when the locator chooses an incident neighbor.
-/
public theorem CrossingSample.locateNearFace_linearPosition {depth : Nat} (sample : lifted.CrossingSample depth)
    (small : ratAbs sample.bracket.lowerValue < prepared.clearance.margin) :
    let located := prepared.locateNearFace sample.point sample.inside (sample.value_eq ▸ small)
    prepared.linearPosition located.index located.coordinates.val = prepared.linearPosition index weights :=
  sample.linearPosition_of_located _ (fun _ => rfl) (sample.value_eq ▸ small)

/-- Choose the original lifted face's sufficient depth for the prepared mesh clearance. -/
public def projectionDepth (lifted : FaceLift prepared index weights) : Nat :=
  lifted.residualDepth prepared.clearance.margin

/-- Sample the original lifted face and recover its exact physical linear point in its own mesh.

The computation retains the sampled bracket and the located original face.
It derives the common clearance test from the original slope bounds,
without a caller-supplied depth, residual, or face-selection agreement.
-/
public def projectOriginal (lifted : FaceLift prepared index weights) :
    (sample : lifted.CrossingSample lifted.projectionDepth) ×
      {located : prepared.LocatedFace sample.point //
        prepared.linearPosition located.index located.coordinates.val = prepared.linearPosition index weights} :=
  let sample := lifted.crossingSample lifted.projectionDepth
  let small := sample.residual_lt prepared.clearance.positive (Nat.le_refl lifted.projectionDepth)
  let located := prepared.locateNearFace sample.point sample.inside (sample.value_eq ▸ small)
  ⟨sample, ⟨located, sample.locateNearFace_linearPosition small⟩⟩

/-- The actual spatial point of an original section lift at the displayed fiber clock. -/
public abbrev fiberPosition (lifted : FaceLift prepared index weights) (clock : Rational)
    (inside : 0 ≤ clock ∧ clock ≤ 1) : Vector3 Rational :=
  ((lifted.point.fiber lifted.readings.label lifted.mixed).atTime clock inside.1 inside.2).position
    ((input.partition.leaves.get (divNat lifted.cell)).tetrahedronVertices (modNat lifted.cell))

/-- Coincident interior fiber points have the same original section position.

The two clocks can be chosen independently. Both original fiber
points have strictly positive complementary masses, so their checked
common face already identifies the two affine projections.
-/
public theorem linearPosition_eq_of_interior_fiberPosition {other : Fin prepared.flat.faceCount}
    {otherWeights : Fin 3 → Rational} (first : FaceLift prepared index weights)
    (last : FaceLift prepared other otherWeights) (before after : Rational)
    (firstInterior : 0 < before ∧ before < 1) (lastInterior : 0 < after ∧ after < 1)
    (same : first.fiberPosition before ⟨firstInterior.1.le, firstInterior.2.le⟩ =
      last.fiberPosition after ⟨lastInterior.1.le, lastInterior.2.le⟩) :
    prepared.linearPosition index weights = prepared.linearPosition other otherWeights := by
  let firstFiber := first.point.fiber first.readings.label first.mixed
  let lastFiber := last.point.fiber last.readings.label last.mixed
  let firstPoint := firstFiber.atTime before firstInterior.1.le firstInterior.2.le
  let lastPoint := lastFiber.atTime after lastInterior.1.le lastInterior.2.le
  have firstMixed : firstPoint.Mixed first.readings.label :=
    firstFiber.atTime_mixed firstInterior.1 firstInterior.2
  have lastMixed : lastPoint.Mixed last.readings.label :=
    lastFiber.atTime_mixed lastInterior.1 lastInterior.2
  have proper := input.partition.leaf_proper prepared.proper (List.getElem_mem (divNat first.cell).isLt)
  have face := prepared.checkedFaces (Fin.mkDivMod (divNat first.cell) (modNat first.cell))
    (Fin.mkDivMod (divNat last.cell) (modNat last.cell))
  rw [vertices_mkDivMod, vertices_mkDivMod] at face
  have compared := first.admitted.sharedFace_linearPosition last.admitted proper face same firstMixed lastMixed
  have firstReads := first.affineProjection_atTime before firstInterior.1.le firstInterior.2.le
    first.admitted.faceSigns firstMixed
  have lastReads := last.affineProjection_atTime after lastInterior.1.le lastInterior.2.le
    last.admitted.faceSigns lastMixed
  exact firstReads.symm.trans (compared.trans lastReads)

/-- Two retained samples at independently chosen interior clocks identify the same original mesh point. -/
public theorem CrossingSample.linearPosition_eq_of_interior_sample
    {other : Fin prepared.flat.faceCount} {otherWeights : Fin 3 → Rational}
    {first : FaceLift prepared index weights} {last : FaceLift prepared other otherWeights}
    {firstDepth lastDepth : Nat} (start : first.CrossingSample firstDepth) (finish : last.CrossingSample lastDepth)
    (firstInterior : 0 < start.bracket.interval.lower ∧ start.bracket.interval.lower < 1)
    (lastInterior : 0 < finish.bracket.interval.lower ∧ finish.bracket.interval.lower < 1)
    (same : ∀ axis, start.point axis = finish.point axis) :
    prepared.linearPosition index weights = prepared.linearPosition other otherWeights := by
  apply first.linearPosition_eq_of_interior_fiberPosition last _ _ firstInterior lastInterior
  change ((first.point.fiber first.readings.label first.mixed).atTime start.bracket.interval.lower
    start.clock.1 start.clock.2).position
      ((input.partition.leaves.get (divNat first.cell)).tetrahedronVertices (modNat first.cell)) =
    ((last.point.fiber last.readings.label last.mixed).atTime finish.bracket.interval.lower
      finish.clock.1 finish.clock.2).position
      ((input.partition.leaves.get (divNat last.cell)).tetrahedronVertices (modNat last.cell))
  rw [← start.barycentric_eq, ← finish.barycentric_eq, start.barycentric_position, finish.barycentric_position]
  exact Vector3.ext (same 0) (same 1) (same 2)

/-- Recover the original section point from a saved sample at a strictly interior clock.

The saved barycentric row and original admitted crossing determine
the local projection. The emitted triangle locator then retains the
actual local and flattened original face, independently of residual.
-/
public def CrossingSample.locateAtInterior {depth : Nat} (sample : lifted.CrossingSample depth)
    (interior : 0 < sample.bracket.interval.lower ∧ sample.bracket.interval.lower < 1) :
    {found : prepared.LocatedFace sample.point //
      Fin.mkDivMod found.original.leaf found.original.tetrahedron.index = lifted.cell ∧
        prepared.linearPosition found.index found.coordinates.val = prepared.linearPosition index weights} := by
  let fiber := lifted.point.fiber lifted.readings.label lifted.mixed
  have mixed : sample.barycentric.Mixed lifted.readings.label := sample.barycentric_eq.symm ▸
    (fiber.atTime_mixed interior.1 interior.2)
  let original : SectionVolume.FiberLocation prepared.sections sample.point :=
    ⟨divNat lifted.cell, ⟨modNat lifted.cell, sample.barycentric, sample.barycentric_position⟩,
      ⟨lifted.retained.attempt, lifted.retained.original, lifted.retained.admitted, mixed⟩⟩
  let found := prepared.locateFiberFace original
  have owner := prepared.locateFiberFace_original original
  refine ⟨found, ?_, ?_⟩
  · change found.original = original at owner
    rw [owner]
    exact mkDivMod_divNat_modNat lifted.cell
  · let position (location : SectionVolume.FiberLocation prepared.sections sample.point) :=
      location.linearPoint.val.position
        ((input.partition.leaves.get location.leaf).tetrahedronVertices location.tetrahedron.index)
    have read : position found.original = position original := congrArg position owner
    refine found.linearPosition_eq.symm.trans (read.trans ?_)
    change original.linearPoint.val.position
      ((input.partition.leaves.get (divNat lifted.cell)).tetrahedronVertices (modNat lifted.cell)) = _
    rw [original.linearPoint_eq]
    let vertices := (input.partition.leaves.get (divNat lifted.cell)).tetrahedronVertices (modNat lifted.cell)
    let signs := lifted.admitted.faceSigns
    have fixed (localPoint : Barycentric) (mixed : localPoint.Mixed lifted.readings.label)
        (reads : localPoint = fiber.atTime sample.bracket.interval.lower sample.clock.1 sample.clock.2) :
        (signs.linearPointFromReadings localPoint mixed lifted.readings.value lifted.readings.value_eq).val.position
          vertices = prepared.linearPosition index weights := by
      subst localPoint
      exact lifted.affineProjection_atTime sample.bracket.interval.lower sample.clock.1 sample.clock.2 signs mixed
    exact fixed sample.barycentric mixed sample.barycentric_eq

/-- A sufficiently refined equal ambient sample identifies the original section points.

The sample must pay the original preparation's clearance. Its cached
residual and exact spatial readback then let the same global locator
recover both original linear positions, including along seams.
-/
public theorem linearPosition_eq_of_sample_eq {other : Fin prepared.flat.faceCount}
    {otherWeights : Fin 3 → Rational} (first : FaceLift prepared index weights)
    (last : FaceLift prepared other otherWeights) (depth : Nat)
    (sufficient : first.projectionDepth ≤ depth) (same : first.sample depth = last.sample depth) :
    prepared.linearPosition index weights = prepared.linearPosition other otherWeights := by
  let firstSample := first.crossingSample depth
  let lastSample := last.crossingSample depth
  have small := firstSample.residual_lt prepared.clearance.positive sufficient
  have coordinates (axis : Fin 3) : lastSample.point axis = firstSample.point axis :=
    (lastSample.sample_eq axis).trans ((congrArg (fun value => spatialCoordinate value axis) same.symm).trans
      (firstSample.sample_eq axis).symm)
  let child := input.partition.leaves.get (divNat last.cell)
  let native := modNat last.cell
  have coordinate (axis : Fin 3) :
      lastSample.barycentric.affine (child.tetrahedronCoordinate native axis) = firstSample.point axis :=
    (lastSample.point_eq axis).symm.trans (coordinates axis)
  have spatial : ((last.point.fiber last.readings.label last.mixed).atTime
      lastSample.bracket.interval.lower lastSample.clock.1 lastSample.clock.2).position
        (child.tetrahedronVertices native) = ⟨firstSample.point 0, firstSample.point 1, firstSample.point 2⟩ := by
    rw [← lastSample.barycentric_eq]
    exact (child.tetrahedron_position_eq native lastSample.barycentric).trans
      (Vector3.ext (coordinate 0) (coordinate 1) (coordinate 2))
  exact (firstSample.locateNearFace_linearPosition small).symm.trans
    (last.locateNearFace_linearPosition_atTime lastSample.bracket.interval.lower
      lastSample.clock.1 lastSample.clock.2 spatial firstSample.inside (firstSample.value_eq ▸ small))

end FaceLift

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared
