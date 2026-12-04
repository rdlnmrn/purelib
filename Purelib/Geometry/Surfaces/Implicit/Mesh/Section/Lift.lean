module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Preparation
public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Inspection.SharedFace
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Data.Rat.Interval.Bisection.Bracket.Map
import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Fiber.Polynomial
import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Inspection.Clearance
import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Inspection.Clock

/-!
# Lifting the original keyed section to the implicit surface

A rational convex point on a global face selects its original tetrahedron.
The original polynomial's bracket on the normalized complementary-face
fiber supplies finite samples. The samples agree at shared points of the
checked section, including points represented by different tetrahedra.
-/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared

open Purelib.Algebra.FiniteSum.Fin
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.Data.Fin (divNat modNat divNat_mkDivMod modNat_mkDivMod mkDivMod_divNat_modNat)
open Purelib.Data.Gaussian.RationalEmbedding (realPoint_re)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction renaming abs → ratAbs
open Purelib.Data.Rat.Interval (Bounds)
open Purelib.Data.Rat.Interval.Bisection (Bracket)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Box.Partition.Tetrahedra (Index vertices vertices_mkDivMod)
open Purelib.Geometry.Space.Tetrahedron (Barycentric CommonFace SectionCoordinates)
open Purelib.Geometry.Surfaces.Implicit.TetrahedronInspection (VertexReadings MixedAttempt)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}

/-- Read the spatial point of a rational affine combination of the exact global face keys. -/
public def linearPosition (prepared : Prepared input equation) (index : Fin prepared.flat.faceCount)
    (weights : Fin 3 → Rational) : Vector3 Rational :=
  let corner := fun slot => (prepared.flat.source index slot).position prepared.ambient.proposal.positions
  ⟨sumFin (fun slot => weights slot * (corner slot).t),
    sumFin (fun slot => weights slot * (corner slot).r),
    sumFin (fun slot => weights slot * (corner slot).s)⟩

/-- Each spatial coordinate sums the corresponding original weighted edge-key coordinates. -/
public theorem linearPosition_coordinates (prepared : Prepared input equation) (index : Fin prepared.flat.faceCount)
    (weights : Fin 3 → Rational) :
    let corner := fun slot => (prepared.flat.source index slot).position prepared.ambient.proposal.positions
    prepared.linearPosition index weights = ⟨sumFin (fun slot => weights slot * (corner slot).t),
      sumFin (fun slot => weights slot * (corner slot).r),
      sumFin (fun slot => weights slot * (corner slot).s)⟩ := (rfl)

/-- The global tetrahedron family reads its original leaf and tetrahedron indices. -/
private theorem vertices_divMod (cell : Index input.partition) :
    vertices input.partition cell =
      (input.partition.leaves.get (divNat cell)).tetrahedronVertices (modNat cell) :=
  (congrArg (vertices input.partition) (mkDivMod_divNat_modNat cell)).symm.trans
    (vertices_mkDivMod input.partition (divNat cell) (modNat cell))

set_option genInjectivity false in
/-- A global face point lifted to a retained admitted implicit crossing.

The original section coordinates and global occurrence identify the
rational interpolant point. The original inspection owns the signed
fiber and its quantitative slope bounds.
-/
public structure FaceLift (prepared : Prepared input equation) (index : Fin prepared.flat.faceCount)
    (weights : Fin 3 → Rational) where
  /-- The original packed leaf and tetrahedron index. -/
  cell : Index input.partition
  /-- The selected original local triangle in that tetrahedron. -/
  face : Fin (prepared.inventories.get cell).faceCount
  /-- The section point in the original tetrahedral coordinates. -/
  point : Barycentric
  /-- The original point uses the selected triangle's convex coordinates. -/
  coordinates : SectionCoordinates point ((prepared.inventories.get cell).originalCorner face)
  /-- The selected coordinates are the original supplied weights. -/
  weights_eq : ∀ slot, coordinates.val slot = weights slot
  /-- The original local face has exactly the requested whole-table index. -/
  index_eq : (prepared.flat.position cell face).val = index
  /-- The oriented crossing of this exact point in its original retained tetrahedral inspection. -/
  retained : ((prepared.sections.get (divNat cell)).get (modNat cell)).CrossingAt point

/-- Lift any rational convex point of the original global section.

Both original indices are recovered from the retained table, then the
convex combination uses that same triangle's original tetrahedral
weights. Resolution excludes a grid zero, and an interpolant zero
cannot occur in an original same-sign tetrahedron.
-/
public def liftFace (prepared : Prepared input equation) (index : Fin prepared.flat.faceCount)
    (weights : Fin 3 → Rational) (nonnegative : ∀ slot, 0 ≤ weights slot) (total : sumFin weights = 1) :
    FaceLift prepared index weights := by
  let located := prepared.flat.locate index
  let cell := located.1
  let face := located.2.val
  let inventory := prepared.inventories.get cell
  let corners := inventory.originalCorner face
  let point := SectionCoordinates.point corners weights nonnegative total
  let coordinates := SectionCoordinates.ofWeights corners weights nonnegative total
  have affineZero : point.affine (fun vertex =>
      prepared.samples.values.get (prepared.ambient.proposal.corner cell vertex)) = 0 :=
    coordinates.affine_zero _ (inventory.originalCorner_zero face)
  let leaf := divNat cell
  let tetrahedron := modNat cell
  let child := input.partition.leaves.get leaf
  let inspection := (prepared.sections.get leaf).get tetrahedron
  have originalVertex (vertex : Fin 4) :
      prepared.ambient.proposal.positions (prepared.ambient.proposal.corner cell vertex) =
        child.tetrahedronVertices tetrahedron vertex :=
    (prepared.ambient.vertex_eq cell vertex).trans (congrFun (vertices_divMod cell) vertex)
  have originalValue (vertex : Fin 4) :
      prepared.samples.values.get (prepared.ambient.proposal.corner cell vertex) =
        inspection.readings.value vertex :=
    (prepared.samples.value_eq _).trans
      ((congrArg (spatialEval equation) (originalVertex vertex)).trans (inspection.readings.value_eq vertex).symm)
  have linearZero : point.affine inspection.readings.value = 0 :=
    (sumFin_congr (fun vertex =>
      congrArg (fun value => point.weight vertex * value) (originalValue vertex).symm)).trans affineZero
  have ready := prepared.sectionsReady leaf tetrahedron
  exact ⟨cell, face, point, coordinates, SectionCoordinates.ofWeights_val corners weights nonnegative total,
    prepared.flat.position_locate index, inspection.locateLinearCrossing ready point linearZero⟩

/-- A face lift uses the original flattened occurrence's tetrahedron. -/
public theorem liftFace_cell (prepared : Prepared input equation) (index : Fin prepared.flat.faceCount)
    (weights : Fin 3 → Rational) (nonnegative : ∀ slot, 0 ≤ weights slot) (total : sumFin weights = 1) :
    (prepared.liftFace index weights nonnegative total).cell = (prepared.flat.locate index).1 := (rfl)

/-- Read the section point of the original face coordinates in the global edge keys. -/
private theorem linearPosition_of_coordinates {prepared : Prepared input equation}
    (cell : Index input.partition) (face : Fin (prepared.inventories.get cell).faceCount)
    (index : Fin prepared.flat.faceCount) (point : Barycentric) (weights : Fin 3 → Rational)
    (coordinates : SectionCoordinates point ((prepared.inventories.get cell).originalCorner face))
    (weights_eq : ∀ slot, coordinates.val slot = weights slot)
    (keys : prepared.flat.source index = (prepared.inventories.get cell).keys face) :
    point.position ((input.partition.leaves.get (divNat cell)).tetrahedronVertices (modNat cell)) =
      prepared.linearPosition index weights := by
  let corners := prepared.ambient.proposal.corner cell
  let positions := prepared.ambient.proposal.positions
  let native := (input.partition.leaves.get (divNat cell)).tetrahedronVertices (modNat cell)
  have vertex (slot : Fin 4) : native slot = positions (corners slot) :=
    ((prepared.ambient.vertex_eq cell slot).trans (congrFun (vertices_divMod cell) slot)).symm
  have nativeCoordinate (coordinate : Vector3 Rational → Rational) :
      point.affine (fun slot => coordinate (native slot)) =
        point.affine (fun slot => coordinate (positions (corners slot))) :=
    sumFin_congr (fun slot => congrArg
      (fun position => point.weight slot * coordinate position) (vertex slot))
  have spatial : point.position native = point.position (fun slot => positions (corners slot)) :=
    Vector3.ext (nativeCoordinate Vector3.t) (nativeCoordinate Vector3.r) (nativeCoordinate Vector3.s)
  refine spatial.trans (((prepared.inventories.get cell).position_of_coordinates
    point face coordinates).trans ?_)
  have read (coordinate : Vector3 Rational → Rational) (slot : Fin 3) :
      coordinates.val slot *
        coordinate (((prepared.inventories.get cell).keys face slot).position positions) =
      weights slot * coordinate ((prepared.flat.source index slot).position positions) := by
    rw [weights_eq slot, ← congrFun keys slot]
  dsimp only [linearPosition]
  exact Vector3.ext (sumFin_congr (read Vector3.t)) (sumFin_congr (read Vector3.r)) (sumFin_congr (read Vector3.s))

namespace FaceLift

variable {prepared : Prepared input equation} {index : Fin prepared.flat.faceCount} {weights : Fin 3 → Rational}

/-- Read the same original vertex samples from the retained local inspection. -/
public abbrev readings (lifted : FaceLift prepared index weights) :
    VertexReadings equation (input.partition.leaves.get (divNat lifted.cell)) (modNat lifted.cell) :=
  ((prepared.sections.get (divNat lifted.cell)).get (modNat lifted.cell)).readings

/-- Read the same original two face ranges and slope range from the retained crossing. -/
public abbrev attempt (lifted : FaceLift prepared index weights) : MixedAttempt lifted.readings :=
  lifted.retained.attempt

/-- The actual original inspection admits this crossing. -/
public theorem admitted (lifted : FaceLift prepared index weights) : lifted.attempt.Admitted :=
  lifted.retained.admitted

/-- Both complementary faces have positive mass at the selected original point. -/
public theorem mixed (lifted : FaceLift prepared index weights) : lifted.point.Mixed lifted.readings.label :=
  lifted.retained.mixed

/-- A lift reads the same linear spatial point as the original global face keys. -/
public theorem linearPosition_eq (lifted : FaceLift prepared index weights) :
    lifted.point.position ((input.partition.leaves.get (divNat lifted.cell)).tetrahedronVertices
      (modNat lifted.cell)) = prepared.linearPosition index weights := by
  let placed := prepared.flat.position lifted.cell lifted.face
  have keys := placed.property.1
  change prepared.flat.source placed.val = _ at keys
  rewrite [show placed.val = index from lifted.index_eq] at keys
  exact linearPosition_of_coordinates lifted.cell lifted.face index lifted.point weights lifted.coordinates
    lifted.weights_eq keys

/-- The original signed crossing bracket defining the lifted implicit point. -/
public def crossing (lifted : FaceLift prepared index weights) :
    Bracket ((lifted.point.fiber lifted.readings.label lifted.mixed).restrict
      ((input.partition.leaves.get (divNat lifted.cell)).tetrahedronVertices (modNat lifted.cell))
      (spatialEval equation)) 0 :=
  lifted.admitted.faceSigns.crossing lifted.point lifted.mixed

/-- The original lift uses the bracket from its same retained admitted crossing. -/
public theorem crossing_eq (lifted : FaceLift prepared index weights) :
    lifted.crossing = lifted.admitted.faceSigns.crossing lifted.point lifted.mixed :=
  (rfl)

/-- The original crossing uses the whole closed unit interval as its clock. -/
public theorem crossing_interval (lifted : FaceLift prepared index weights) (time : Rational) :
    lifted.crossing.interval.Contains time ↔ 0 ≤ time ∧ time ≤ 1 :=
  lifted.admitted.faceSigns.crossing_interval lifted.point lifted.mixed time

/-- Each finite sample uses the exact lower clock of this original bracket. -/
public def sample (lifted : FaceLift prepared index weights) (depth : Nat) : Vector3 Rational :=
  (lifted.admitted.lowerSample lifted.point lifted.mixed depth).position
    ((input.partition.leaves.get (divNat lifted.cell)).tetrahedronVertices (modNat lifted.cell))

/-- Read the selected physical sample as the affine combination at its exact bracket clock. -/
public theorem sample_position (lifted : FaceLift prepared index weights) (depth : Nat) :
    let time := (Bracket.latest (lifted.crossing.refine depth)).interval.lower
    let native := (input.partition.leaves.get (divNat lifted.cell)).tetrahedronVertices (modNat lifted.cell)
    let fiber := lifted.point.fiber lifted.readings.label lifted.mixed
    lifted.sample depth = Vector3.add (Vector3.scale (1 - time) (fiber.first.position native))
      (Vector3.scale time (fiber.last.position native)) :=
  lifted.admitted.lowerSample_position lifted.point lifted.mixed depth

/-- The actual squared residual is bounded by the original slope and bracket contraction at this depth. -/
public theorem sample_residual (lifted : FaceLift prepared index weights) (depth : Nat) :
    (spatialEval equation (lifted.sample depth)) ^ 2 ≤
      lifted.attempt.slope.magnitude ^ 2 * quarterRadius (lifted.crossing.interval.width ^ 2) depth :=
  lifted.admitted.lowerSample_residual lifted.point lifted.mixed depth

set_option genInjectivity false in
/-- The exact retained refinement bracket and lower-endpoint point of one lifted face.

The same bracket supplies the clock and already evaluated residual.
The original barycentric coordinates and spatial readback belong to
that clock in the same selected tetrahedron.
-/
public structure CrossingSample (lifted : FaceLift prepared index weights) (depth : Nat) where
  /-- The actual signed bracket at the requested finite depth. -/
  bracket : Bracket ((lifted.point.fiber lifted.readings.label lifted.mixed).restrict
    ((input.partition.leaves.get (divNat lifted.cell)).tetrahedronVertices (modNat lifted.cell))
    (spatialEval equation)) 0
  /-- The retained bracket is the original crossing's refinement at the requested depth. -/
  bracket_eq : bracket = Bracket.latest (lifted.crossing.refine depth)
  /-- The retained lower clock belongs to the original closed unit interval. -/
  clock : 0 ≤ bracket.interval.lower ∧ bracket.interval.lower ≤ 1
  /-- The original tetrahedral coordinates of the selected clock. -/
  barycentric : Barycentric
  /-- The coordinates are the exact original fiber reading at the retained lower clock. -/
  barycentric_eq : barycentric = (lifted.point.fiber lifted.readings.label lifted.mixed).atTime
    bracket.interval.lower clock.1 clock.2
  /-- The original spatial coordinates of the refined sample. -/
  point : Fin 3 → Rational
  /-- The spatial readback uses the same original tetrahedron and barycentric weights. -/
  point_eq : ∀ axis, point axis = barycentric.affine
    ((input.partition.leaves.get (divNat lifted.cell)).tetrahedronCoordinate (modNat lifted.cell) axis)
  /-- The spatial readback is the original lift's finite sample. -/
  sample_eq : ∀ axis, point axis = spatialCoordinate (lifted.sample depth) axis
  /-- The already evaluated lower bracket value is the original polynomial at the spatial readback. -/
  value_eq : bracket.lowerValue = equation.eval point
  /-- The finite sample lies inside the original root box. -/
  inside : box.Contains point

/-- Refine the original face crossing with a shared exact polynomial evaluation cache.

The same original bracket gives the clock, residual and ambient sample.
The dense clock restriction is prepared once for its actual refinement.
-/
public def crossingSample (lifted : FaceLift prepared index weights) (depth : Nat) : lifted.CrossingSample depth := by
  let leaf := divNat lifted.cell
  let index := modNat lifted.cell
  let child := input.partition.leaves.get leaf
  let vertices := child.tetrahedronVertices index
  let fiber := lifted.point.fiber lifted.readings.label lifted.mixed
  let initial := lifted.crossing
  let refined : {saved : _ // saved = Bracket.latest (initial.refine depth)} :=
    match depth with
    | 0 => ⟨initial, rfl⟩
    | next + 1 =>
      let evaluator := fiber.prepareRestriction vertices equation
      ⟨initial.latestUsing evaluator.val evaluator.property (next + 1),
        initial.latestUsing_eq evaluator.val evaluator.property (next + 1)⟩
  let saved := refined.val
  have saved_eq : saved = Bracket.latest (initial.refine depth) := refined.property
  have nested : saved.interval.Refines initial.interval := by
    rw [saved_eq]
    exact initial.refine_latest_refines depth
  have clock := (lifted.crossing_interval saved.interval.lower).mp
    ⟨nested.1, saved.interval.valid.trans nested.2⟩
  let barycentric := fiber.atTime saved.interval.lower clock.1 clock.2
  let position := barycentric.position vertices
  let point := spatialCoordinate position
  let coordinates := fun axis => barycentric.affine (child.tetrahedronCoordinate index axis)
  have spatial : position = ⟨coordinates 0, coordinates 1, coordinates 2⟩ :=
    child.tetrahedron_position_eq index barycentric
  have point_eq (axis : Fin 3) : point axis = coordinates axis :=
    (congrArg (fun position => spatialCoordinate position axis) spatial).trans
      (spatialCoordinate_assembled coordinates axis)
  have affine : lifted.sample depth =
      Vector3.add (Vector3.scale (1 - saved.interval.lower) (fiber.first.position vertices))
        (Vector3.scale saved.interval.lower (fiber.last.position vertices)) := by
    rw [saved_eq]
    exact lifted.sample_position depth
  have reading : lifted.sample depth = position :=
    affine.trans (fiber.atTime_position saved.interval.lower clock.1 clock.2 vertices).symm
  have assembled : (⟨point 0, point 1, point 2⟩ : Vector3 Rational) = position :=
    Vector3.ext rfl rfl rfl
  have value : saved.lowerValue = equation.eval point :=
    saved.lower_eq.trans ((fiber.restrict_atTime vertices (spatialEval equation) _ clock.1 clock.2).trans
      ((congrArg (spatialEval equation) assembled.symm).trans (spatialEval_coordinates equation point)))
  have inside : box.Contains point := by
    apply (input.partition.leaf_refines (List.getElem_mem leaf.isLt)).contains
    intro axis
    rw [point_eq axis]
    exact child.tetrahedron_contains index barycentric axis
  exact ⟨saved, saved_eq, clock, barycentric, rfl, point, point_eq,
    fun axis => congrArg (fun position => spatialCoordinate position axis) reading.symm, value, inside⟩

/-- The already evaluated residual pays the same finite modulus as the original crossing sample. -/
public theorem CrossingSample.residual_sq {lifted : FaceLift prepared index weights} {depth : Nat}
    (sample : lifted.CrossingSample depth) :
    sample.bracket.lowerValue ^ 2 ≤ lifted.attempt.slope.magnitude ^ 2 * quarterRadius
      (lifted.crossing.interval.width ^ 2) depth := by
  have spatial : (⟨sample.point 0, sample.point 1, sample.point 2⟩ : Vector3 Rational) = lifted.sample depth :=
    Vector3.ext (sample.sample_eq 0) (sample.sample_eq 1) (sample.sample_eq 2)
  have value : sample.bracket.lowerValue = spatialEval equation (lifted.sample depth) :=
    sample.value_eq.trans ((spatialEval_coordinates equation sample.point).symm.trans
      (congrArg (spatialEval equation) spatial))
  exact (congrArg (fun observed : Rational => observed ^ 2) value).trans_le (lifted.sample_residual depth)

/-- The checked shared face identifies the exact oriented endpoints and every sampled clock. -/
private theorem fiberAgreement {other : Fin prepared.flat.faceCount} {otherWeights : Fin 3 → Rational}
    (first : FaceLift prepared index weights) (last : FaceLift prepared other otherWeights)
    (common : prepared.linearPosition index weights = prepared.linearPosition other otherWeights) :
    let firstVertices := (input.partition.leaves.get (divNat first.cell)).tetrahedronVertices (modNat first.cell)
    let lastVertices := (input.partition.leaves.get (divNat last.cell)).tetrahedronVertices (modNat last.cell)
    let firstFiber := first.point.fiber first.readings.label first.mixed
    let lastFiber := last.point.fiber last.readings.label last.mixed
    firstFiber.first.position firstVertices = lastFiber.first.position lastVertices ∧
      firstFiber.last.position firstVertices = lastFiber.last.position lastVertices ∧
      ∀ depth, (Bracket.latest (first.crossing.refine depth)).interval.lower =
        (Bracket.latest (last.crossing.refine depth)).interval.lower := by
  have face := prepared.checkedFaces first.cell last.cell
  rw [vertices_divMod first.cell, vertices_divMod last.cell] at face
  have proper := input.partition.leaf_proper prepared.proper (List.getElem_mem (divNat first.cell).isLt)
  have position := first.linearPosition_eq.trans (common.trans last.linearPosition_eq.symm)
  have agrees := first.admitted.sharedFace_agrees last.admitted proper face position first.mixed last.mixed
  refine ⟨agrees.1, agrees.2.1, fun depth => ?_⟩
  have clock := agrees.2.2 depth
  rw [FaceSigns.clockApproximation_sample, FaceSigns.clockApproximation_sample] at clock
  have time := congrArg (fun value => value.re) clock
  rw [realPoint_re, realPoint_re] at time
  exact time

/-- Equal physical section points have the same two original oriented fiber endpoints.

The checked common face identifies the active tetrahedral weights for
each representation of the section point, including at edges and vertices.
-/
public theorem fiber_positions_eq_of_linearPosition_eq {other : Fin prepared.flat.faceCount}
    {otherWeights : Fin 3 → Rational} (first : FaceLift prepared index weights)
    (last : FaceLift prepared other otherWeights)
    (common : prepared.linearPosition index weights = prepared.linearPosition other otherWeights) :
    let firstVertices := (input.partition.leaves.get (divNat first.cell)).tetrahedronVertices (modNat first.cell)
    let lastVertices := (input.partition.leaves.get (divNat last.cell)).tetrahedronVertices (modNat last.cell)
    let firstFiber := first.point.fiber first.readings.label first.mixed
    let lastFiber := last.point.fiber last.readings.label last.mixed
    firstFiber.first.position firstVertices = lastFiber.first.position lastVertices ∧
      firstFiber.last.position firstVertices = lastFiber.last.position lastVertices := by
  have agrees := first.fiberAgreement last common
  exact ⟨agrees.1, agrees.2.1⟩

/-- Equal global section points give equal physical samples at each original finite depth.

The checked intersection identifies the active barycentric support in
both original tetrahedra. The corresponding complementary-face fiber
endpoints and the actual lower clock agree, so the spatial samples
also agree on any shared face, edge or vertex.
-/
public theorem sample_eq_of_linearPosition_eq {other : Fin prepared.flat.faceCount} {otherWeights : Fin 3 → Rational}
    (first : FaceLift prepared index weights) (last : FaceLift prepared other otherWeights)
    (common : prepared.linearPosition index weights = prepared.linearPosition other otherWeights)
    (depth : Nat) : first.sample depth = last.sample depth := by
  have agrees := first.fiberAgreement last common
  rw [sample_position first, sample_position last, agrees.1, agrees.2.1, agrees.2.2 depth]

end FaceLift

namespace LocatedFace

variable {prepared : Prepared input equation} {point : Fin 3 → Rational}

/-- Lift the forward location's exact global face and original certified convex weights. -/
public def lift (located : LocatedFace prepared point) : FaceLift prepared located.index located.coordinates.val :=
  prepared.liftFace located.index located.coordinates.val located.coordinates.property.1
    located.coordinates.property.2.1

/-- The located global coordinates read the original forward section point. -/
public theorem linearPosition_eq (located : LocatedFace prepared point) :
    located.original.linearPoint.val.position
      ((input.partition.leaves.get located.original.leaf).tetrahedronVertices located.original.tetrahedron.index) =
      prepared.linearPosition located.index located.coordinates.val := by
  let original := located.original
  have reading := linearPosition_of_coordinates
    (Fin.mkDivMod original.leaf original.tetrahedron.index) located.triangle located.index original.linearPoint.val
    located.coordinates.val located.coordinates (fun _ => rfl) located.keys_eq
  rewrite [divNat_mkDivMod, modNat_mkDivMod] at reading
  exact reading

/-- Coordinatewise barycentric agreement gives the same spatial point in the original vertex bank. -/
private theorem position_of_weight_eq {left right : Barycentric} (vertices : Fin 4 → Vector3 Rational)
    (weights : ∀ index, left.weight index = right.weight index) : left.position vertices = right.position vertices :=
  let read (coordinate : Vector3 Rational → Rational) :=
    sumFin_congr (fun index => congrArg (fun value => value * coordinate (vertices index)) (weights index))
  Vector3.ext (read Vector3.t) (read Vector3.r) (read Vector3.s)

/-- The forward and backward constructions recover both original physical fiber endpoints. -/
public theorem fiber_positions_eq (located : LocatedFace prepared point) :
    let original := located.original
    let lifted := located.lift
    let first := original.tetrahedron.barycentric.fiber original.readings.label original.mixed
    let last := lifted.point.fiber lifted.readings.label lifted.mixed
    let firstVertices :=
      (input.partition.leaves.get original.leaf).tetrahedronVertices original.tetrahedron.index
    let lastVertices :=
      (input.partition.leaves.get (divNat lifted.cell)).tetrahedronVertices (modNat lifted.cell)
    first.first.position firstVertices = last.first.position lastVertices ∧
      first.last.position firstVertices = last.last.position lastVertices := by
  let original := located.original
  let lifted := located.lift
  let image := original.linearPoint
  let cell := Fin.mkDivMod original.leaf original.tetrahedron.index
  let firstVertices := (input.partition.leaves.get original.leaf).tetrahedronVertices original.tetrahedron.index
  have face := prepared.checkedFaces cell lifted.cell
  change CommonFace (vertices input.partition (Fin.mkDivMod original.leaf original.tetrahedron.index))
    (vertices input.partition lifted.cell) at face
  rewrite [vertices_mkDivMod, vertices_divMod lifted.cell] at face
  have proper := input.partition.leaf_proper prepared.proper (List.getElem_mem original.leaf.isLt)
  have sharedPosition := located.linearPosition_eq.trans lifted.linearPosition_eq.symm
  have shared := original.admitted.sharedFace_agrees lifted.admitted proper face sharedPosition
    image.property.1 lifted.mixed
  have weights (index : Fin 4) :
      let projected := original.linearPoint.val.fiber original.readings.label original.linearPoint.property.1
      let fiber := original.tetrahedron.barycentric.fiber original.readings.label original.mixed
      projected.first.weight index = fiber.first.weight index ∧
        projected.last.weight index = fiber.last.weight index := by
    dsimp only
    rewrite [original.linearPoint_eq]
    exact original.admitted.faceSigns.linearPointFromReadings_fiber original.tetrahedron.barycentric
      original.mixed original.readings.value original.readings.value_eq index
  have first := position_of_weight_eq firstVertices (fun index => (weights index).1.symm)
  have last := position_of_weight_eq firstVertices (fun index => (weights index).2.symm)
  exact ⟨first.trans shared.1, last.trans shared.2.1⟩

/-- The forward fiber and the lifted face retain the same finite interval and both endpoint values. -/
public theorem refined_bracket_agrees (located : LocatedFace prepared point) (depth : Nat) :
    let original := located.original
    let lifted := located.lift
    let first := original.admitted.faceSigns.crossing original.tetrahedron.barycentric original.mixed
    let firstSaved := Bracket.latest (first.refine depth)
    let lastSaved := Bracket.latest (lifted.crossing.refine depth)
    firstSaved.interval = lastSaved.interval ∧
      firstSaved.lowerValue = lastSaved.lowerValue ∧ firstSaved.upperValue = lastSaved.upperValue := by
  let original := located.original
  let lifted := located.lift
  have endpoints := located.fiber_positions_eq
  exact original.admitted.faceSigns.crossing_agrees lifted.admitted.faceSigns
    original.tetrahedron.barycentric lifted.point original.mixed lifted.mixed endpoints.1 endpoints.2 depth

/-- Lifting the located face yields the original finite bracket sample at every depth. -/
public theorem sample_eq (located : LocatedFace prepared point) (depth : Nat) :
    located.lift.sample depth =
      ⟨located.original.lowerSample depth 0, located.original.lowerSample depth 1,
        located.original.lowerSample depth 2⟩ := by
  let original := located.original
  let lifted := located.lift
  let first := original.tetrahedron.barycentric
  have endpoints := located.fiber_positions_eq
  have clock := located.refined_bracket_agrees depth
  have time :
      (Bracket.latest ((original.admitted.faceSigns.crossing first original.mixed).refine depth)).interval.lower =
        (Bracket.latest (lifted.crossing.refine depth)).interval.lower :=
    congrArg Bounds.lower clock.1
  have originalSample := original.admitted.lowerSample_position first original.mixed depth
  have recoveredSample := lifted.sample_position depth
  dsimp only at originalSample recoveredSample time endpoints
  rewrite [← endpoints.1, ← endpoints.2, ← time, ← originalSample] at recoveredSample
  exact recoveredSample.trans (original.lowerSample_position depth)

/-- The backward finite sample has the same residual and clock displacement allowance as the forward fiber. -/
public theorem sample_gap (located : LocatedFace prepared point) (residual : Rational)
    (small : ratAbs (equation.eval point) ≤ residual) (depth : Nat) (axis : Fin 3) :
    let original := located.original
    let start := original.admitted.faceSigns.crossing original.tetrahedron.barycentric original.mixed
    let saved := (Bracket.latest (start.refine depth)).interval
    let spatialWidth := ((input.partition.leaves.get original.leaf).axis axis).width
    ratAbs (point axis - spatialCoordinate (located.lift.sample depth) axis) ≤
      (saved.width + residual / original.attempt.clockFloor) * spatialWidth := by
  dsimp only
  rewrite [located.sample_eq depth, spatialCoordinate_assembled]
  exact located.original.lowerSample_gap residual small depth axis

end LocatedFace

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared
