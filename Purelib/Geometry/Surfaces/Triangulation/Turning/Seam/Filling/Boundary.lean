module

public import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Filling.Coordinates
public import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Transport.Coordinates
import Purelib.Geometry.Surfaces.Triangulation.Turning.Vertex
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Polynomial.Winding.Polygon.Basic
import Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate

/-!
# Independently realized original filled boundaries

Each finite filling retains its original closed seam word, signed vertex
occurrences and supplied star and route caches. Its coordinate realization
uses the same actual transport endpoints. Stars use their actual original
corner scanners; route pieces use the original bank's retained angular arcs.
-/

public section

namespace Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Filling

open Purelib.Topology
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Corner Incidence)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.Geometry.Plane.Point.Vector (transform transform_nonzero)
open Purelib.Geometry.Rational.Plane.Turn (Direction Lifted)
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Polygon.Turning renaming Realization → CoordinateRealization

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Surface.Triangulation.Gluing owner}
  {orders : VectorData (Surface.Triangulation.LinkOrder owner) vertexCount}
  {inputs : VectorData FaceData faceCount} {surface : Surface.Triangulation.Manifold gluing orders}
  {realization : Realization surface inputs} {parameter : Rational}
  {common : CommonParameter realization.bank parameter} {bank : Bank common}

section Star

variable (vertex : Fin vertexCount) (closed : (orders vertex).closed = true)
  (path : Incidence.Path surface.incidence (surface.links vertex).first (surface.links vertex).first)
  (path_eq : path = (surface.links vertex).closedPath closed)
  (retained : Transport bank (Word.ofPath path)) (original : CornerCache (common := common) path)
  (originalReverse : ReverseCache original) (original_eq : originalReverse.original = original.chain)
  (originalPeriod : PeriodCache original)
  (target : Transport bank (Word.ofPath path).reverse)

include closed path_eq retained original originalReverse original_eq originalPeriod target

/-- The original star boundary acts at its same base-face reference by the conjugate actual original corner sum. -/
theorem star_reference_ray (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) :
    common.ray (referenceCorner (owner := owner) (surface.links vertex).first.face)
        (transform target.map.matrix vector) (transform_nonzero target.map vector nonzero) =
      Direction.multiply common.positive (Lifted.sum common.positive common.corner path.targets).direction.conjugate
        (common.ray (referenceCorner (owner := owner) (surface.links vertex).first.face) vector nonzero) := by
  let filling := Filling.star vertex closed path path_eq retained original originalReverse original_eq originalPeriod
  have sum_eq : Lifted.sum common.positive common.corner path.targets =
      Lifted.sum common.positive common.corner (orders vertex).corners := by
    cases path_eq
    exact common.closedPath_sum (surface.links vertex) closed
  have phase : filling.turn.direction =
      (Lifted.sum common.positive common.corner path.targets).direction.conjugate := by
    have defect := Filling.star_turn vertex closed path path_eq retained original
      originalReverse original_eq originalPeriod
    have projected := congrArg Lifted.direction (defect.trans (Expression.evaluate_interiorDefect common vertex))
    exact projected.trans ((Direction.one_multiply common.positive _).trans
      (congrArg (fun turn : Lifted parameter => turn.direction.conjugate) sum_eq.symm))
  exact (filling.ray_transport target (referenceCorner (owner := owner) (surface.links vertex).first.face) rfl
    vector nonzero).trans (congrArg (fun direction => Direction.multiply common.positive direction
      (common.ray (referenceCorner (owner := owner) (surface.links vertex).first.face) vector nonzero)) phase)

/-- The shifted original corner scanner returns from the actual inverse image to the same supplied input ray. -/
theorem star_reference_terminal (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩)
    (corners : CornerCacheFrom (common := common) path
      (common.ray (referenceCorner (owner := owner) (surface.links vertex).first.face)
        (transform target.map.matrix vector) (transform_nonzero target.map vector nonzero))) :
    corners.terminal =
      common.ray (referenceCorner (owner := owner) (surface.links vertex).first.face) vector nonzero := by
  let phase := (Lifted.sum common.positive common.corner path.targets).direction
  let initial := common.ray (referenceCorner (owner := owner) (surface.links vertex).first.face) vector nonzero
  have selected := star_reference_ray vertex closed path path_eq retained original originalReverse original_eq
    originalPeriod target vector nonzero
  exact corners.terminal_eq.trans ((congrArg (fun base => Direction.multiply common.positive base phase) selected).trans
    ((Direction.multiply_comm common.positive _ phase).trans
      ((Direction.multiply_assoc common.positive phase phase.conjugate initial).symm.trans
        ((congrArg (fun value => Direction.multiply common.positive value initial)
          (Direction.multiply_conjugate common.positive phase)).trans
          (Direction.one_multiply common.positive initial)))))

/-- Materialize a star boundary from its original corner occurrences at the actual retained inverse-map output ray. -/
@[expose] def starCoordinates (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) :
    target.Coordinates vector nonzero :=
  let base := common.ray (referenceCorner (owner := owner) (surface.links vertex).first.face)
    (transform target.map.matrix vector) (transform_nonzero target.map vector nonzero)
  let corners := common.cornerPathFrom path base
  let backward := corners.chain.reverse
  let period := common.facePeriod (surface.links vertex).first.face corners.terminal
  let coordinate := starFrom_refinement corners backward period rfl
  ⟨_, coordinate.cast (star_reference_terminal vertex closed path path_eq retained original originalReverse
    original_eq originalPeriod target vector nonzero corners) rfl⟩

/-- The actual shifted star scanners derive the same supplied original star displacement without a turn admission. -/
theorem starCoordinates_turn (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) :
    (starCoordinates vertex closed path path_eq retained original originalReverse original_eq originalPeriod target
      vector nonzero).2.turn =
      (Filling.star vertex closed path path_eq retained original originalReverse original_eq originalPeriod).turn := by
  dsimp only [starCoordinates]
  let base := common.ray (referenceCorner (owner := owner) (surface.links vertex).first.face)
    (transform target.map.matrix vector) (transform_nonzero target.map vector nonzero)
  let corners := common.cornerPathFrom path base
  let backward := corners.chain.reverse
  let period := common.facePeriod (surface.links vertex).first.face corners.terminal
  let coordinate := starFrom_refinement corners backward period rfl
  exact (CoordinateRealization.Refinement.turn_cast (star_reference_terminal vertex closed path path_eq retained
      original originalReverse
    original_eq originalPeriod target vector nonzero corners) rfl coordinate).trans
    ((starFrom_refinement_turn corners backward period rfl).trans
      ((starFrom_turn vertex closed path path_eq corners backward rfl period).trans
        (Filling.star_turn vertex closed path path_eq retained original
          originalReverse original_eq originalPeriod).symm))

end Star

/-- A coordinate-producing function consumes the same supplied original whole-word transport cache at every input. -/
abbrev CoordinateBuilder {first last : Fin faceCount} {word : Word common first last}
    (retained : Transport bank word) :=
  (vector : Point Rational) → (nonzero : vector ≠ ⟨0, 0⟩) → retained.Coordinates vector nonzero

/-- A materialized original boundary transport and its independent coordinate builder retain their original filling.

This exact dependent pair reuses Transport and coordinate refinements. Its
builder closes over already materialized original child products and inverses;
its equality preserves the complete original transport, and its scanner law
is derived from the retained original pieces rather than supplied as admission.
-/
abbrev Realizer {base : Fin faceCount} {word : Word common base base} (filling : Filling bank word) :=
  PSigma fun retained : Transport bank word => PProd (retained = filling.transport)
    (PSigma fun build : CoordinateBuilder retained => ∀ vector nonzero, (build vector nonzero).2.turn = filling.turn)

namespace Realizer

variable {base : Fin faceCount} {word : Word common base base} {filling : Filling bank word}

/-- Read the same stored original whole-boundary transport without reconstructing a product. -/
@[expose] def transport (value : Realizer filling) : Transport bank word := value.1

/-- The retained whole-boundary transport is exactly the original filling's complete transport. -/
theorem transport_eq (value : Realizer filling) : value.transport = filling.transport := value.2.1

/-- Execute the retained original coordinate builder using its already stored original child transports. -/
@[expose] def build (value : Realizer filling) : CoordinateBuilder value.transport := value.2.2.1

/-- The actual original boundary scanner derives the same independently compared filling displacement. -/
theorem build_turn (value : Realizer filling) (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) :
    (value.build vector nonzero).2.turn = filling.turn := value.2.2.2 vector nonzero

/-- The independently realized boundary totals its same signed original enclosed vertex defects. -/
theorem build_defects (value : Realizer filling) (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) :
    (value.build vector nonzero).2.turn =
      Lifted.sum common.positive (vertexTurn (common := common)) filling.occurrences :=
  (value.build_turn vector nonzero).trans filling.turn_eq

section Star

variable (vertex : Fin vertexCount) (closed : (orders vertex).closed = true)
  (path : Incidence.Path surface.incidence (surface.links vertex).first (surface.links vertex).first)
  (path_eq : path = (surface.links vertex).closedPath closed)
  (retained : Transport bank (Word.ofPath path)) (original : CornerCache (common := common) path)
  (originalReverse : ReverseCache original) (original_eq : originalReverse.original = original.chain)
  (originalPeriod : PeriodCache original)

/-- Construct an original star realizer from its retained transport, corner, reversal and period caches.

The actual inverse transport is materialized once before the coordinate
builder closes over it. Only the shifted star coordinates remain to be
constructed for a supplied vector; unrelated seam arcs are not inputs.
-/
@[expose, inline] def ofStar :
    Realizer (Filling.star vertex closed path path_eq retained original originalReverse original_eq originalPeriod) :=
  let cached := retained.reverse bank
  let build : CoordinateBuilder cached := fun vector nonzero =>
    starCoordinates vertex closed path path_eq retained original originalReverse original_eq originalPeriod cached
      vector nonzero
  ⟨cached, rfl, build, fun vector nonzero =>
    starCoordinates_turn vertex closed path path_eq retained original originalReverse
      original_eq originalPeriod cached vector nonzero⟩

/-- The star adopter retains its complete original inverse transport, builder and derived scanner controller. -/
theorem ofStar_original :
    ofStar vertex closed path path_eq retained original originalReverse original_eq originalPeriod =
      (let cached := retained.reverse bank
       let build : CoordinateBuilder cached := fun vector nonzero =>
         starCoordinates vertex closed path path_eq retained original originalReverse original_eq originalPeriod cached
           vector nonzero
       ⟨cached, rfl, build, fun vector nonzero =>
         starCoordinates_turn vertex closed path path_eq retained original originalReverse
           original_eq originalPeriod cached vector nonzero⟩) := rfl

end Star

end Realizer

/-- Cache every original boundary product and inverse before producing coordinates for supplied input vectors. -/
@[expose] def realize (arcs : bank.Arcs) : {base : Fin faceCount} → {word : Word common base base} →
    (filling : Filling bank word) → Realizer filling
  | _, _, .empty base =>
      let retained := Transport.empty bank base
      let build : CoordinateBuilder retained := fun vector nonzero =>
        Transport.emptyCoordinates base retained vector nonzero
      ⟨retained, rfl, build, fun vector nonzero => Transport.emptyCoordinates_turn base retained vector nonzero⟩
  | _, _, .retrace retained =>
      let returned := retained.reverse bank
      let cached := retained.append bank returned
      let build : CoordinateBuilder cached := fun vector nonzero =>
        let front := retained.coordinates arcs vector nonzero
        let back := Transport.returnCoordinates retained returned vector nonzero front
        Transport.joinCoordinates retained returned cached vector nonzero front back
      ⟨cached, rfl, build, fun vector nonzero => by
        let front := retained.coordinates arcs vector nonzero
        let back := Transport.returnCoordinates retained returned vector nonzero front
        exact (Transport.joinCoordinates_turn retained returned cached vector nonzero front back).trans
          ((congrArg (Lifted.compose front.2.turn)
            (Transport.returnCoordinates_turn retained returned vector nonzero front)).trans
              (Lifted.compose_inverse front.2.turn))⟩
  | _, _, .star vertex closed path path_eq retained original originalReverse original_eq originalPeriod =>
      Realizer.ofStar vertex closed path path_eq retained original originalReverse original_eq originalPeriod
  | _, _, .append first last =>
      let frontCache := realize arcs first
      let backCache := realize arcs last
      let cached := frontCache.transport.append bank backCache.transport
      let build : CoordinateBuilder cached := fun vector nonzero =>
        let front := frontCache.build vector nonzero
        let back := backCache.build (transform frontCache.transport.map.matrix vector)
          (transform_nonzero frontCache.transport.map vector nonzero)
        Transport.joinCoordinates frontCache.transport backCache.transport cached vector nonzero front back
      ⟨cached, congrArg₂ (fun source target => Transport.append bank source target)
        frontCache.transport_eq backCache.transport_eq, build, fun vector nonzero => by
          let front := frontCache.build vector nonzero
          let back := backCache.build (transform frontCache.transport.map.matrix vector)
            (transform_nonzero frontCache.transport.map vector nonzero)
          exact (Transport.joinCoordinates_turn frontCache.transport backCache.transport cached
            vector nonzero front back).trans
            (congrArg₂ Lifted.compose (frontCache.build_turn vector nonzero)
              (backCache.build_turn (transform frontCache.transport.map.matrix vector)
                (transform_nonzero frontCache.transport.map vector nonzero)))⟩
  | _, _, .reverse original =>
      let frontCache := realize arcs original
      let cached := frontCache.transport.reverse bank
      let build : CoordinateBuilder cached := fun vector nonzero =>
        let front := frontCache.build (transform cached.map.matrix vector) (transform_nonzero cached.map vector nonzero)
        Transport.reverseCoordinates frontCache.transport cached vector nonzero front
      ⟨cached, congrArg (fun source => Transport.reverse bank source) frontCache.transport_eq,
        build, fun vector nonzero => by
          let front := frontCache.build (transform cached.map.matrix vector)
            (transform_nonzero cached.map vector nonzero)
          exact (Transport.reverseCoordinates_turn frontCache.transport cached vector nonzero front).trans
            (congrArg Lifted.inverse (frontCache.build_turn (transform cached.map.matrix vector)
              (transform_nonzero cached.map vector nonzero)))⟩
  | _, _, .whisker retained original =>
      let insideCache := realize arcs original
      let returned := retained.reverse bank
      let tailCache := insideCache.transport.append bank returned
      let cached := retained.append bank tailCache
      let build : CoordinateBuilder cached := fun vector nonzero =>
        let before := transform retained.map.matrix vector
        let beforeNonzero := transform_nonzero retained.map vector nonzero
        let front := retained.coordinates arcs vector nonzero
        let inside := insideCache.build before beforeNonzero
        let after := transform insideCache.transport.map.matrix before
        let afterNonzero := transform_nonzero insideCache.transport.map before beforeNonzero
        let result := transform returned.map.matrix after
        let resultNonzero := transform_nonzero returned.map after afterNonzero
        let back := retained.coordinates arcs result resultNonzero
        let leave := Transport.reverseCoordinates retained returned after afterNonzero back
        let middle := Transport.joinCoordinates insideCache.transport returned tailCache
          before beforeNonzero inside leave
        Transport.joinCoordinates retained tailCache cached vector nonzero front middle
      ⟨cached, congrArg (fun middle => retained.append bank (Transport.append bank middle (retained.reverse bank)))
        insideCache.transport_eq, build, fun vector nonzero => by
          let before := transform retained.map.matrix vector
          let beforeNonzero := transform_nonzero retained.map vector nonzero
          let front := retained.coordinates arcs vector nonzero
          let inside := insideCache.build before beforeNonzero
          let after := transform insideCache.transport.map.matrix before
          let afterNonzero := transform_nonzero insideCache.transport.map before beforeNonzero
          let result := transform returned.map.matrix after
          let resultNonzero := transform_nonzero returned.map after afterNonzero
          let back := retained.coordinates arcs result resultNonzero
          let leave := Transport.reverseCoordinates retained returned after afterNonzero back
          let middle := Transport.joinCoordinates insideCache.transport returned tailCache
            before beforeNonzero inside leave
          have leaving := (Transport.reverseCoordinates_turn retained returned after afterNonzero back).trans
            (congrArg Lifted.inverse (retained.coordinates_turn arcs result resultNonzero))
          have inner := (Transport.joinCoordinates_turn insideCache.transport returned tailCache
            before beforeNonzero inside leave).trans
            (congrArg₂ Lifted.compose (insideCache.build_turn before beforeNonzero) leaving)
          have total := (Transport.joinCoordinates_turn retained tailCache cached vector nonzero front middle).trans
            (congrArg₂ Lifted.compose (retained.coordinates_turn arcs vector nonzero) inner)
          exact total.trans (by
            rewrite [Lifted.compose_comm original.turn, ← Lifted.compose_assoc,
              Lifted.compose_inverse, Lifted.zero_compose]
            rfl)⟩

  | _, _, .boundary original relation =>
      let source := realize arcs original
      let cached := Transport.along relation source.transport
      let build : CoordinateBuilder cached := source.build
      ⟨cached, congrArg (Transport.along relation) source.transport_eq, build,
        fun vector nonzero => source.build_turn vector nonzero⟩

/-- The original general filling realizer adopts the same complete supplied-cache star branch.

All seam arcs, original paths and original certificates remain independent
inputs. On an actual star, both operations return the same full transport,
coordinate builder and controller, without consulting the arc bank.
-/
theorem realize_star (arcs : bank.Arcs) (vertex : Fin vertexCount) (closed : (orders vertex).closed = true)
    (path : Incidence.Path surface.incidence (surface.links vertex).first (surface.links vertex).first)
    (path_eq : path = (surface.links vertex).closedPath closed)
    (retained : Transport bank (Word.ofPath path)) (original : CornerCache (common := common) path)
    (originalReverse : ReverseCache original) (original_eq : originalReverse.original = original.chain)
    (originalPeriod : PeriodCache original) :
    realize arcs
      (Filling.star vertex closed path path_eq retained original originalReverse original_eq originalPeriod) =
      Realizer.ofStar vertex closed path path_eq retained original originalReverse original_eq originalPeriod := rfl

namespace Realizer

open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Polynomial.Winding.Polygon
open Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate (coordinatePolynomial)
open Purelib.Geometry.Rational.Polygon.Turning (point)

section Rechart

variable {chartInputs : VectorData FaceData faceCount}
  {matrices : VectorData (Matrix2.Invertible Rational) faceCount}
  {changes : DependentVector fun index =>
    Gram.Isometry (inputs index).form (chartInputs index).form (matrices index)}
  {shifts : VectorData (Point Rational) faceCount}

/-- Build transformed coordinates from the same original builder and supplied inverse/product caches. -/
private def rechartBuild
    (comparison : Realization.Isometry realization chartInputs matrices changes shifts)
    (sourceBank : Bank common) (targetBank : Bank (common.rechart comparison))
    {base : Fin faceCount} {word : Word common base base} {original : Filling sourceBank word}
    (source : Realizer original) (enteringInverse : Matrix2.Invertible Rational)
    (inverse_eq : enteringInverse = (matrices base).inverse)
    (retained : Transport targetBank (word.rechart comparison)) : CoordinateBuilder retained :=
  fun vector nonzero =>
    let before := transform enteringInverse.matrix vector
    let beforeNonzero := transform_nonzero enteringInverse vector nonzero
    let actual := source.build before beforeNonzero
    let image := Transport.Coordinates.rechart comparison sourceBank targetBank source.transport retained
      before beforeNonzero actual
    let recovered := (congrArg (fun inverse : Matrix2.Invertible Rational =>
      transform (matrices base).matrix (transform inverse.matrix vector)) inverse_eq).trans
        (Point.Vector.transform_after_inverse (matrices base) vector)
    Transport.Coordinates.castVector retained recovered
      (transform_nonzero (matrices base) before beforeNonzero) nonzero image

/-- The inverse-input builder keeps the actual original point bank, full lift and cut count. -/
private theorem rechartBuild_readings
    (comparison : Realization.Isometry realization chartInputs matrices changes shifts)
    (sourceBank : Bank common) (targetBank : Bank (common.rechart comparison))
    {base : Fin faceCount} {word : Word common base base} {original : Filling sourceBank word}
    (source : Realizer original) (enteringInverse : Matrix2.Invertible Rational)
    (inverse_eq : enteringInverse = (matrices base).inverse)
    (retained : Transport targetBank (word.rechart comparison))
    (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) :
    (rechartBuild comparison sourceBank targetBank source enteringInverse inverse_eq retained vector nonzero).1 =
        (source.build (transform enteringInverse.matrix vector)
          (transform_nonzero enteringInverse vector nonzero)).1 ∧
      (rechartBuild comparison sourceBank targetBank source enteringInverse inverse_eq retained vector nonzero).2.turn =
        (source.build (transform enteringInverse.matrix vector)
          (transform_nonzero enteringInverse vector nonzero)).2.turn ∧
      (rechartBuild comparison sourceBank targetBank source enteringInverse inverse_eq retained
        vector nonzero).2.crossings =
        (source.build (transform enteringInverse.matrix vector)
          (transform_nonzero enteringInverse vector nonzero)).2.crossings := by
  let before := transform enteringInverse.matrix vector
  let beforeNonzero := transform_nonzero enteringInverse vector nonzero
  let actual := source.build before beforeNonzero
  let image := Transport.Coordinates.rechart comparison sourceBank targetBank source.transport retained
    before beforeNonzero actual
  let recovered := (congrArg (fun inverse : Matrix2.Invertible Rational =>
    transform (matrices base).matrix (transform inverse.matrix vector)) inverse_eq).trans
      (Point.Vector.transform_after_inverse (matrices base) vector)
  have readings := Transport.Coordinates.castVector_readings retained recovered
    (transform_nonzero (matrices base) before beforeNonzero) nonzero image
  exact ⟨readings.1.trans (Transport.Coordinates.rechart_points comparison sourceBank targetBank source.transport
      retained before beforeNonzero actual image rfl),
    readings.2.1.trans (Transport.Coordinates.rechart_turn comparison sourceBank targetBank source.transport retained
      before beforeNonzero actual image rfl),
    readings.2.2.trans (Transport.Coordinates.rechart_crossings comparison sourceBank targetBank source.transport
      retained before beforeNonzero actual image rfl)⟩

/-- The transformed builder reads the full original scanner displacement at its genuine inverse-chart input. -/
private theorem rechartBuild_turn
    (comparison : Realization.Isometry realization chartInputs matrices changes shifts)
    (sourceBank : Bank common) (targetBank : Bank (common.rechart comparison))
    {base : Fin faceCount} {word : Word common base base} {original : Filling sourceBank word}
    (source : Realizer original) (enteringInverse : Matrix2.Invertible Rational)
    (inverse_eq : enteringInverse = (matrices base).inverse)
    (retained : Transport targetBank (word.rechart comparison))
    (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) :
    (rechartBuild comparison sourceBank targetBank source enteringInverse inverse_eq retained vector nonzero).2.turn =
      original.turn := by
  exact (rechartBuild_readings comparison sourceBank targetBank source enteringInverse inverse_eq retained
    vector nonzero).2.1.trans (source.build_turn (transform enteringInverse.matrix vector)
      (transform_nonzero enteringInverse vector nonzero))

/-- Transport an original filling's whole coordinate builder through its actual retained chart isometries.

The entering inverse and whole target transport are materialized once before
any vector request. Each request uses the original builder once at the true
inverse-chart input and adopts that same complete path, including its full
circuits and cut observations. Its scanner law follows from the original
filling witness and the genuine common-coordinate correspondence.
-/
def rechart (comparison : Realization.Isometry realization chartInputs matrices changes shifts)
    (sourceBank : Bank common) (targetBank : Bank (common.rechart comparison))
    {base : Fin faceCount} {word : Word common base base} {original : Filling sourceBank word}
    (source : Realizer original) : Realizer (original.rechart comparison sourceBank targetBank) :=
  let enteringInverse := (matrices base).inverse
  let retained := source.transport.rechartOfInverse comparison sourceBank targetBank enteringInverse rfl
  let builder : CoordinateBuilder retained := fun vector nonzero =>
    rechartBuild comparison sourceBank targetBank source enteringInverse rfl retained vector nonzero
  ⟨retained, Transport.eq retained _, builder, fun vector nonzero =>
    (rechartBuild_turn comparison sourceBank targetBank source enteringInverse rfl retained vector nonzero).trans
      (original.rechart_turn comparison sourceBank targetBank).symm⟩

/-- The transformed realizer stores the recharted original whole product without replaying its filling tree. -/
theorem rechart_transport
    (comparison : Realization.Isometry realization chartInputs matrices changes shifts)
    (sourceBank : Bank common) (targetBank : Bank (common.rechart comparison))
    {base : Fin faceCount} {word : Word common base base} {original : Filling sourceBank word}
    (source : Realizer original) :
    (source.rechart comparison sourceBank targetBank).transport =
      source.transport.rechartOfInverse comparison sourceBank targetBank (matrices base).inverse rfl :=
  Eq.trans (by rfl) (Eq.refl _)

/-- The actual transformed builder keeps the complete original scanner at its derived inverse-chart input.

These are readings of the same produced coordinate tuple. The original
builder is executed once; the equalities do not select another path by
its endpoint or by a proposed turn or crossing count.
-/
theorem rechart_build_readings
    (comparison : Realization.Isometry realization chartInputs matrices changes shifts)
    (sourceBank : Bank common) (targetBank : Bank (common.rechart comparison))
    {base : Fin faceCount} {word : Word common base base} {original : Filling sourceBank word}
    (source : Realizer original) (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) :
    ((source.rechart comparison sourceBank targetBank).build vector nonzero).1 =
        (source.build (transform (matrices base).inverse.matrix vector)
          (transform_nonzero (matrices base).inverse vector nonzero)).1 ∧
      ((source.rechart comparison sourceBank targetBank).build vector nonzero).2.turn =
        (source.build (transform (matrices base).inverse.matrix vector)
          (transform_nonzero (matrices base).inverse vector nonzero)).2.turn ∧
      ((source.rechart comparison sourceBank targetBank).build vector nonzero).2.crossings =
        (source.build (transform (matrices base).inverse.matrix vector)
          (transform_nonzero (matrices base).inverse vector nonzero)).2.crossings :=
  rechartBuild_readings comparison sourceBank targetBank source (matrices base).inverse rfl
    (source.transport.rechartOfInverse comparison sourceBank targetBank (matrices base).inverse rfl)
    vector nonzero

/-- Raw4 is preserved at the genuine inverse-chart input with the original axis and cut phases.

The equality follows from actual common-coordinate initial rays and the
same complete retained point bank. It includes endpoint-axis phases and
does not replace raw crossings by a projected direction.
-/
theorem rechart_build_raw
    (comparison : Realization.Isometry realization chartInputs matrices changes shifts)
    (sourceBank : Bank common) (targetBank : Bank (common.rechart comparison))
    {base : Fin faceCount} {word : Word common base base} {original : Filling sourceBank word}
    (source : Realizer original) (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) :
    Basic.chainRaw coordinatePolynomial
        (point ((common.rechart comparison).ray (referenceCorner (owner := owner) base) vector nonzero))
        ((source.rechart comparison sourceBank targetBank).build vector nonzero).2.points =
      Basic.chainRaw coordinatePolynomial
        (point (common.ray (referenceCorner (owner := owner) base)
          (transform (matrices base).inverse.matrix vector)
          (transform_nonzero (matrices base).inverse vector nonzero)))
        (source.build (transform (matrices base).inverse.matrix vector)
          (transform_nonzero (matrices base).inverse vector nonzero)).2.points := by
  let before := transform (matrices base).inverse.matrix vector
  let beforeNonzero := transform_nonzero (matrices base).inverse vector nonzero
  have recovered := Point.Vector.transform_after_inverse (matrices base) vector
  have initial := ((common.rechart comparison).ray_congr rfl recovered
    (transform_nonzero (matrices base) before beforeNonzero) nonzero).symm.trans
      (common.ray_rechart comparison (referenceCorner (owner := owner) base) before beforeNonzero)
  have points := ((source.rechart comparison sourceBank targetBank).build vector nonzero).2.points_eq.trans
    ((rechart_build_readings comparison sourceBank targetBank source vector nonzero).1.trans
      (source.build before beforeNonzero).2.points_eq.symm)
  exact congrArg₂ (Basic.chainRaw coordinatePolynomial) (congrArg point initial) points

end Rechart

/-- Read the canonical word's actual integer cut correction against the same retained filling coordinates.

Both supplied paths have the identical actual transport, input and endpoint
coordinate owners. Their independent scanner cuts are each read once;
this operation constructs no path, transport, arc or source observation.
-/
def canonicalCorrection {base : Fin faceCount} {word : Word common base base} {filling : Filling bank word}
    (value : Realizer filling) (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩)
    (actual canonical : value.transport.Coordinates vector nonzero) : Int :=
  canonical.2.crossings - actual.2.crossings

/-- The same opaque correction operation reads the original pair of scanner counts. -/
private theorem canonicalCorrection_eq_proof {base : Fin faceCount} {word : Word common base base}
    {filling : Filling bank word}
    (value : Realizer filling) (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩)
    (actual canonical : value.transport.Coordinates vector nonzero) :
    value.canonicalCorrection vector nonzero actual canonical = canonical.2.crossings - actual.2.crossings := rfl

/-- The retained correction is the exact difference of the two independent original scanner cut counts. -/
theorem canonicalCorrection_eq {base : Fin faceCount} {word : Word common base base} {filling : Filling bank word}
    (value : Realizer filling) (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩)
    (actual canonical : value.transport.Coordinates vector nonzero) :
    value.canonicalCorrection vector nonzero actual canonical = canonical.2.crossings - actual.2.crossings :=
  canonicalCorrection_eq_proof value vector nonzero actual canonical

/-- The canonical word displacement is the genuine filled turn plus its computed full integer correction.

The supplied complete coordinate caches retain their original constructor
identities. The filling law and both genuine branch equations derive the
relation; no endpoint-only lift, candidate winding or source equality is used.
-/
theorem canonical_displacement {base : Fin faceCount} {word : Word common base base} {filling : Filling bank word}
    (value : Realizer filling) (arcs : bank.Arcs) (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩)
    (actual : value.transport.Coordinates vector nonzero) (actual_eq : actual = value.build vector nonzero)
    (canonical : value.transport.Coordinates vector nonzero)
    (canonical_eq : canonical = value.transport.coordinates arcs vector nonzero) :
    word.displacement arcs = Lifted.compose filling.turn
      (Lifted.integerTurns common.positive (value.canonicalCorrection vector nonzero actual canonical)) := by
  have filled := (congrArg (fun result => result.2.turn) actual_eq).trans (value.build_turn vector nonzero)
  have scanned := (congrArg (fun result => result.2.turn) canonical_eq).trans
    (value.transport.coordinates_turn arcs vector nonzero)
  have compared := canonical.2.turn_difference actual.2
  rewrite [← value.canonicalCorrection_eq vector nonzero actual canonical] at compared
  exact scanned.symm.trans (compared.trans
    (congrArg (fun reading => Lifted.compose reading
      (Lifted.integerTurns common.positive (value.canonicalCorrection vector nonzero actual canonical))) filled))

/-- Original raw-four readings retain the full computed correction in their actual common cut convention. -/
theorem canonical_raw {base : Fin faceCount} {word : Word common base base} {filling : Filling bank word}
    (value : Realizer filling) (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩)
    (actual canonical : value.transport.Coordinates vector nonzero) :
    Basic.chainRaw coordinatePolynomial
        (point (common.ray (referenceCorner (owner := owner) base) vector nonzero)) canonical.2.points -
      Basic.chainRaw coordinatePolynomial
        (point (common.ray (referenceCorner (owner := owner) base) vector nonzero)) actual.2.points =
      4 * value.canonicalCorrection vector nonzero actual canonical := by
  rewrite [canonicalCorrection_eq]
  exact canonical.2.raw_difference actual.2

end Realizer

end Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Filling
