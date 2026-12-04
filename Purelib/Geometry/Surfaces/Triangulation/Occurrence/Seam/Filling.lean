module

public import Purelib.Geometry.Surfaces.Triangulation.Occurrence.Seam.Star.Action
public import Purelib.Geometry.Surfaces.Triangulation.Occurrence.Seam.Word.Homotopy
import Purelib.Geometry.Plane.Metric.Isometry
import Purelib.Geometry.Rational.Plane.Turn.Lifted.Sum
import Purelib.Data.List.Map
import Purelib.Data.List.Reverse
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-! # Supplied original occurrence fillings

Each primitive star retains the original occurrence link, transport and
independent coordinate scans. The boundary operations retain actual words and
only use explicit retrace homotopies; matrix equality is never a filling.
-/

public section

namespace Purelib.Geometry.Surfaces.Triangulation.Occurrence

open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Gluing OccurrenceIncidence LinkOrder Corner)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Rational.Plane.Turn (Direction Lifted)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.Geometry.Plane.Point.Vector (transform transform_nonzero)
open Turning.Seam (FaceWord)

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Gluing owner} {incidence : OccurrenceIncidence gluing}
  {inputs : VectorData FaceData faceCount} {parameter : Rational}
  {matching : Matching incidence inputs} {positive : 0 < parameter}
  {maps : DependentVector (fun index => Pair.ParameterMap Rational (inputs index).form.determinant parameter)}
  {factorPositive : ∀ index, 0 < (maps.get index).factor}

set_option genInjectivity false in
/-- A supplied finite filling of its exact original occurrence word.

A star retains its original closed link and independent scans; all other
constructors retain their original ordered words and signed star occurrences.
-/
inductive Filling (bank : SeamBank matching (fun face => maps.get face) factorPositive) :
    {base : Fin faceCount} → Word incidence base base → Type
  /-- The empty word has no star occurrences. -/
  | empty (base : Fin faceCount) : Filling bank (.nil base)
  /-- An original route followed by its exact reversal is a retrace. -/
  | retrace {first last : Fin faceCount} (route : Word incidence first last) :
      Filling bank (route.append route.reverse)
  /-- The inverse of the original closed star path bounds its retained vertex. -/
  | star {vertex : Fin vertexCount} {order : LinkOrder owner}
      (link : incidence.VertexLink vertex order) (closed : order.closed = true)
      {base : Direction parameter} (star : SeamPath.Star matching positive maps factorPositive link closed bank base) :
      Filling bank (Word.ofPath (link.closedPath closed)).reverse
  /-- Attach two supplied fillings in their original boundary order. -/
  | append {base : Fin faceCount} {left right : Word incidence base base}
      (first : Filling bank left) (last : Filling bank right) : Filling bank (left.append right)
  /-- Reverse the original word and all star orientations. -/
  | reverse {base : Fin faceCount} {word : Word incidence base base}
      (original : Filling bank word) : Filling bank word.reverse
  /-- Carry a supplied filling along the original route and its exact return. -/
  | whisker {first last : Fin faceCount} (route : Word incidence first last)
      {word : Word incidence last last} (original : Filling bank word) :
      Filling bank (route.append (word.append route.reverse))
  /-- Change the boundary only by a supplied finite retrace derivation. -/
  | boundary {base : Fin faceCount} {left right : Word incidence base base}
      (original : Filling bank left) (relation : Word.Homotopy left right) : Filling bank right

constructive_injectivity Filling

namespace Filling

variable {bank : SeamBank matching (fun face => maps.get face) factorPositive}

/-- The cached product and endpoint isometry of an original occurrence word. -/
private abbrev WordTransport {first last : Fin faceCount} (word : Word incidence first last) :=
  Gram.Isometry.Cached (inputs first).form (inputs last).form (Word.matrix bank word)
    ((maps.get first).compose (maps.get last).inverse)

/-- Build each word transport from the original cached crossings and retained tail. -/
private def wordTransport : {first last : Fin faceCount} → (word : Word incidence first last) →
    WordTransport (bank := bank) word
  | _, _, .nil face =>
      let map : Matrix2.Invertible Rational := Matrix2.Invertible.identity (by decide)
      let isometry := Gram.Isometry.identity (inputs face).form map rfl
      ⟨map, rfl, isometry, by
        apply Pair.ParameterMap.ext
        change 1 = (maps.get face).factor⁻¹ * (maps.get face).factor
        exact (Purelib.Data.Rat.Fraction.Field.inv_mul_cancel _ (maps.get face).nonzero).symm⟩
  | _, last, .cons cell reversed tail =>
      let retained := wordTransport tail
      let step := bank.map cell reversed
      let map := Matrix2.Invertible.mul retained.map step
      let isometry := (bank.isometry cell reversed).compose retained.isometry map rfl
      ⟨map, congrArg (fun tailMap => Matrix2.Invertible.mul tailMap step) retained.map_eq,
        isometry, by
          rewrite [Gram.Isometry.parameterMap_compose, bank.parameterMap_eq, retained.parameterMap_eq]
          apply Pair.ParameterMap.ext
          change ((maps.get last).factor⁻¹ * (maps.get (incidence.corner (.interior cell (!reversed))).face).factor) *
              ((maps.get (incidence.corner (.interior cell (!reversed))).face).factor⁻¹ *
                (maps.get (incidence.corner (.interior cell reversed)).face).factor) = _
          calc
            _ = ((maps.get (incidence.corner (.interior cell (!reversed))).face).factor *
                (maps.get (incidence.corner (.interior cell (!reversed))).face).factor⁻¹) *
              ((maps.get last).factor⁻¹ * (maps.get (incidence.corner (.interior cell reversed)).face).factor) := by
                ring1
            _ = _ := by
              rewrite [Purelib.Data.Rat.Fraction.Field.mul_inv_cancel _
                (maps.get (incidence.corner (.interior cell (!reversed))).face).nonzero]
              exact Purelib.Data.Rat.Fraction.one_mul _⟩

/-- Read the ordered signed original vertices enclosed by a supplied filling. -/
@[expose] def occurrences : {base : Fin faceCount} → {word : Word incidence base base} →
    Filling (positive := positive) bank word → List (Fin vertexCount × Bool)
  | _, _, .empty _ => []
  | _, _, .retrace _ => []
  | _, _, .star (vertex := vertex) _ _ _ => [(vertex, false)]
  | _, _, .append first last => first.occurrences ++ last.occurrences
  | _, _, .reverse original => original.occurrences.reverse.map (fun occurrence => (occurrence.1, !occurrence.2))
  | _, _, .whisker _ original => original.occurrences
  | _, _, .boundary original _ => original.occurrences

/-- Read the independently scanned lifted displacements in filling order. -/
@[expose] def turn : {base : Fin faceCount} → {word : Word incidence base base} →
    Filling (positive := positive) bank word → Lifted parameter
  | _, _, .empty _ => Lifted.zero positive
  | _, _, .retrace _ => Lifted.zero positive
  | _, _, .star _ _ cache => Lifted.compose cache.period.chain.turn cache.backward.turn
  | _, _, .append first last => Lifted.compose first.turn last.turn
  | _, _, .reverse original => original.turn.inverse
  | _, _, .whisker _ original => original.turn
  | _, _, .boundary original _ => original.turn

/-- Read each signed original vertex together with its own retained link order. -/
@[expose] def starReadings : {base : Fin faceCount} → {word : Word incidence base base} →
    Filling (positive := positive) bank word → List (Fin vertexCount × Bool × LinkOrder owner)
  | _, _, .empty _ => []
  | _, _, .retrace _ => []
  | _, _, .star (vertex := vertex) (order := order) _ _ _ => [(vertex, false, order)]
  | _, _, .append first last => first.starReadings ++ last.starReadings
  | _, _, .reverse original => original.starReadings.reverse.map (fun entry => (entry.1, !entry.2.1, entry.2.2))
  | _, _, .whisker _ original => original.starReadings
  | _, _, .boundary original _ => original.starReadings

/-- Forgetting retained link orders gives exactly the same ordered signed vertices. -/
theorem starReadings_occurrences {base : Fin faceCount} {word : Word incidence base base}
    (filling : Filling (positive := positive) bank word) :
    filling.starReadings.map (fun entry => (entry.1, entry.2.1)) = filling.occurrences := by
  induction filling with
  | empty base => rfl
  | retrace route => rfl
  | star link closed cache => rfl
  | append first last first_eq last_eq =>
    change (first.starReadings ++ last.starReadings).map (fun entry => (entry.1, entry.2.1)) = _
    rewrite [Purelib.Data.List.Map.map_append, first_eq, last_eq]
    rfl
  | reverse original retained =>
    change (original.starReadings.reverse.map (fun entry => (entry.1, !entry.2.1, entry.2.2))).map
      (fun entry => (entry.1, entry.2.1)) = _
    have alignment : (original.starReadings.reverse.map (fun entry => (entry.1, !entry.2.1, entry.2.2))).map
        (fun entry => (entry.1, entry.2.1)) =
        (original.starReadings.map (fun entry => (entry.1, entry.2.1))).reverse.map
          (fun entry => (entry.1, !entry.2)) := by
      rewrite [← Purelib.Data.List.Reverse.map_reverse, Purelib.Data.List.Map.map_map,
        Purelib.Data.List.Map.map_map]
      rfl
    exact alignment.trans (congrArg (fun entries => entries.reverse.map (fun entry => (entry.1, !entry.2))) retained)
  | whisker route original retained => exact retained
  | boundary original relation retained => exact retained

/-- Evaluate one retained signed star using that occurrence's own original link order. -/
@[expose] def starReadingTurn (entry : Fin vertexCount × Bool × LinkOrder owner) : Lifted parameter :=
  if entry.2.1 then (vertexContribution matching.bank entry.2.2 positive maps factorPositive).inverse
  else vertexContribution matching.bank entry.2.2 positive maps factorPositive

/-- Flipping one original star occurrence reverses its retained lifted contribution. -/
private theorem starReadingTurn_flip (entry : Fin vertexCount × Bool × LinkOrder owner) :
    starReadingTurn (matching := matching) (positive := positive) (maps := maps) (factorPositive := factorPositive)
        (entry.1, !entry.2.1, entry.2.2) =
      (starReadingTurn (matching := matching) (positive := positive) (maps := maps)
        (factorPositive := factorPositive) entry).inverse := by
  rcases entry with ⟨vertex, reversed, order⟩
  cases reversed
  · rfl
  · exact (Lifted.inverse_inverse _).symm

/-- The filling turn is the signed sum of its own original retained link contributions. -/
theorem turn_eq {base : Fin faceCount} {word : Word incidence base base}
    (filling : Filling (positive := positive) bank word) :
    filling.turn = Lifted.sum positive
      (starReadingTurn (matching := matching) (positive := positive) (maps := maps) (factorPositive := factorPositive))
      filling.starReadings := by
  induction filling with
  | empty base => rfl
  | retrace route => rfl
  | star link closed cache =>
    exact cache.turn.trans (Lifted.sum_singleton positive _ _).symm
  | append first last first_eq last_eq =>
    exact (congrArg₂ Lifted.compose first_eq last_eq).trans
      (Lifted.sum_append positive _ first.starReadings last.starReadings).symm
  | reverse original retained =>
    let value := starReadingTurn (matching := matching) (positive := positive) (maps := maps)
      (factorPositive := factorPositive)
    have changed := Lifted.sum_congr positive original.starReadings.reverse
      (fun entry => value (entry.1, !entry.2.1, entry.2.2)) (fun entry => (value entry).inverse)
      (fun entry _ => starReadingTurn_flip entry)
    exact (congrArg Lifted.inverse retained).trans
      ((Lifted.inverse_sum positive value original.starReadings).trans
        ((Lifted.sum_reverse positive (fun entry => (value entry).inverse) original.starReadings).symm.trans
          (changed.symm.trans (Lifted.sum_map positive value
            (fun entry => (entry.1, !entry.2.1, entry.2.2)) original.starReadings.reverse).symm)))
  | whisker route original original_eq => exact original_eq
  | boundary original relation retained => exact retained

/-- The supplied star reads its original vertex contribution. -/
theorem star_turn {vertex : Fin vertexCount} {order : LinkOrder owner}
    (link : incidence.VertexLink vertex order) (closed : order.closed = true)
    {base : Direction parameter} (star : SeamPath.Star matching positive maps factorPositive link closed bank base) :
    (Filling.star link closed star).turn =
      vertexContribution matching.bank order positive maps factorPositive := star.turn

/-- Construct a star at the inverse image of the supplied nonzero vector. -/
@[expose] def ofInverse {vertex : Fin vertexCount} {order : LinkOrder owner}
    (link : incidence.VertexLink vertex order) (closed : order.closed = true)
    (retained : SeamPath.Transport bank (link.closedPath closed))
    (vector : Purelib.Geometry.Plane.Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) :
    Filling (positive := positive) bank (Word.ofPath (link.closedPath closed)).reverse :=
  .star link closed (SeamPath.Star.ofInverse matching positive maps factorPositive link closed bank retained
    vector nonzero)

/-- The constructed inverse star acts on the supplied original nonzero vector.

The matrix is the product of the actual reversed occurrence word; the phase is
read from the retained independent star scans, without assuming ray closure.
-/
theorem ofInverse_ray {vertex : Fin vertexCount} {order : LinkOrder owner}
    (link : incidence.VertexLink vertex order) (closed : order.closed = true)
    (retained : SeamPath.Transport bank (link.closedPath closed))
    (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) :
    let word := (Word.ofPath (link.closedPath closed)).reverse
    let filling := ofInverse (positive := positive) link closed retained vector nonzero
    ray matching.bank maps link.first (transform (Word.matrix bank word).matrix vector)
        (transform_nonzero (Word.matrix bank word) vector nonzero) =
      Direction.multiply positive filling.turn.direction (ray matching.bank maps link.first vector nonzero) := by
  have same : retained.map = Word.matrix bank (Word.ofPath (link.closedPath closed)) :=
    retained.map_eq.trans ((SeamPath.matrix_crossings bank (link.closedPath closed)).trans
      (congrArg (SeamPath.crossingsMatrix bank) (Word.ofPath_crossings (link.closedPath closed)).symm))
  change ray matching.bank maps link.first
      (transform (Word.matrix bank (Word.ofPath (link.closedPath closed)).reverse).matrix vector) _ = _
  rewrite [Word.matrix_reverse, ← same]
  exact SeamPath.Star.ofInverse_ray matching positive maps factorPositive link closed bank retained vector nonzero

/-- Direction readings in the same original face agree for the same two vectors. -/
private theorem direction_same_face (first last : Corner owner) (face_eq : first.face = last.face)
    (left right : Point Rational) (leftNonzero : left ≠ ⟨0, 0⟩) (rightNonzero : right ≠ ⟨0, 0⟩) :
    direction matching.bank maps first left right leftNonzero rightNonzero =
      direction matching.bank maps last left right leftNonzero rightNonzero := by
  cases first
  cases last
  cases face_eq
  rfl

/-- A proved ray phase action gives the inverse phase for the inverse map. -/
private theorem inverse_ray_action (map : Matrix2.Invertible Rational) (corner : Corner owner)
    (phase : Direction parameter)
    (action : ∀ vector (nonzero : vector ≠ ⟨0, 0⟩),
      ray matching.bank maps corner (transform map.matrix vector) (transform_nonzero map vector nonzero) =
        Direction.multiply positive phase (ray matching.bank maps corner vector nonzero))
    (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) :
    ray matching.bank maps corner (transform map.inverse.matrix vector) (transform_nonzero map.inverse vector nonzero) =
      Direction.multiply positive phase.conjugate (ray matching.bank maps corner vector nonzero) := by
  have forward := action (transform map.inverse.matrix vector) (transform_nonzero map.inverse vector nonzero)
  have recovered := ray_congr matching.bank maps (first := corner) (last := corner) rfl
    (Point.Vector.transform_after_inverse map vector)
    (transform_nonzero map (transform map.inverse.matrix vector) (transform_nonzero map.inverse vector nonzero)) nonzero
  have equation := forward.symm.trans recovered
  have cancel : Direction.multiply positive phase
      (Direction.multiply positive phase.conjugate (ray matching.bank maps corner vector nonzero)) =
      ray matching.bank maps corner vector nonzero :=
    (Direction.multiply_assoc positive _ _ _).symm.trans
      ((congrArg (fun value => Direction.multiply positive value (ray matching.bank maps corner vector nonzero))
        (Direction.multiply_conjugate positive phase)).trans (Direction.one_multiply positive _))
  exact Direction.multiply_left_cancel positive phase _ _ (equation.trans cancel.symm)

/-- A phase action holds relative to any nonzero reference in the same original face. -/
private theorem relative_ray_action (map : Matrix2.Invertible Rational) (corner : Corner owner)
    (phase : Direction parameter)
    (action : ∀ vector (nonzero : vector ≠ ⟨0, 0⟩),
      ray matching.bank maps corner (transform map.matrix vector) (transform_nonzero map vector nonzero) =
        Direction.multiply positive phase (ray matching.bank maps corner vector nonzero))
    (reference vector : Point Rational) (referenceNonzero : reference ≠ ⟨0, 0⟩) (nonzero : vector ≠ ⟨0, 0⟩) :
    direction matching.bank maps corner reference (transform map.matrix vector) referenceNonzero
        (transform_nonzero map vector nonzero) =
      Direction.multiply positive phase
        (direction matching.bank maps corner reference vector referenceNonzero nonzero) := by
  let axis := (matching.bank.get corner.face).triangle.edgeVectorAt corner.position
  have axisNonzero := (matching.bank.get corner.face).triangle.edgeVectorAt_nonzero corner.position
  have moved := direction_compose matching.bank positive maps corner reference axis (transform map.matrix vector)
    referenceNonzero axisNonzero (transform_nonzero map vector nonzero)
  have original := direction_compose matching.bank positive maps corner reference axis vector
    referenceNonzero axisNonzero nonzero
  have changed := congrArg (Direction.multiply positive
    (direction matching.bank maps corner reference axis referenceNonzero axisNonzero)) (action vector nonzero)
  have exchange := (Direction.multiply_assoc positive _ _ _).symm.trans
    ((congrArg (fun value => Direction.multiply positive value (ray matching.bank maps corner vector nonzero))
      (Direction.multiply_comm positive
        (direction matching.bank maps corner reference axis referenceNonzero axisNonzero) phase)).trans
          (Direction.multiply_assoc positive _ _ _))
  exact moved.symm.trans (changed.trans (exchange.trans (congrArg (Direction.multiply positive phase) original)))

/-- Changing the reference corner in the same face preserves a proved phase action. -/
private theorem reference_ray_action (map : Matrix2.Invertible Rational) (first last : Corner owner)
    (face_eq : first.face = last.face) (phase : Direction parameter)
    (action : ∀ vector (nonzero : vector ≠ ⟨0, 0⟩),
      ray matching.bank maps first (transform map.matrix vector) (transform_nonzero map vector nonzero) =
        Direction.multiply positive phase (ray matching.bank maps first vector nonzero))
    (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) :
    ray matching.bank maps last (transform map.matrix vector) (transform_nonzero map vector nonzero) =
      Direction.multiply positive phase (ray matching.bank maps last vector nonzero) := by
  let axis := (matching.bank.get last.face).triangle.edgeVectorAt last.position
  have axisNonzero := (matching.bank.get last.face).triangle.edgeVectorAt_nonzero last.position
  have source := direction_same_face (matching := matching) (maps := maps) last first face_eq.symm
    axis (transform map.matrix vector) axisNonzero (transform_nonzero map vector nonzero)
  have target := direction_same_face (matching := matching) (maps := maps) first last face_eq
    axis vector axisNonzero nonzero
  exact source.trans ((relative_ray_action map first phase action axis vector axisNonzero nonzero).trans
    (congrArg (Direction.multiply positive phase) target))

/-- The actual boundary word acts by the filling's scanned phase at any original base-face corner. -/
@[expose] def RayAction {base : Fin faceCount} {word : Word incidence base base}
    (filling : Filling (positive := positive) bank word) : Prop :=
  ∀ (corner : Corner owner), corner.face = base → ∀ vector (nonzero : vector ≠ ⟨0, 0⟩),
    ray matching.bank maps corner (transform (Word.matrix bank word).matrix vector)
        (transform_nonzero (Word.matrix bank word) vector nonzero) =
      Direction.multiply positive filling.turn.direction (ray matching.bank maps corner vector nonzero)

/-- Each supplied original star has its independently scanned phase action. -/
private theorem star_action {vertex : Fin vertexCount} {order : LinkOrder owner}
    (link : incidence.VertexLink vertex order) (closed : order.closed = true)
    {base : Direction parameter} (cache : SeamPath.Star matching positive maps factorPositive link closed bank base) :
    (Filling.star link closed cache).RayAction := by
  intro corner face_eq vector nonzero
  apply reference_ray_action _ link.first corner face_eq.symm _ _ vector nonzero
  intro other otherNonzero
  have reading := ofInverse_ray (positive := positive) link closed cache.transport other otherNonzero
  have phase : (ofInverse (positive := positive) link closed cache.transport other otherNonzero).turn =
      (Filling.star link closed cache).turn := by
    exact (star_turn link closed _).trans (star_turn link closed cache).symm
  dsimp only at reading
  rewrite [phase] at reading
  exact reading

/-- Whiskering preserves a proved loop phase through the same original route isometry. -/
private theorem whisker_action {first last : Fin faceCount} (route : Word incidence first last)
    {word : Word incidence last last} (filling : Filling (positive := positive) bank word)
    (action : filling.RayAction) : (Filling.whisker route filling).RayAction := by
  intro corner face_eq vector nonzero
  cases corner with
  | mk face position =>
    cases face_eq
    let source : Corner owner := ⟨face, position⟩
    let target : Corner owner := ⟨last, 0⟩
    let retained := wordTransport (bank := bank) route
    let map := Word.matrix bank word
    let axis := (matching.bank.get face).triangle.edgeVectorAt position
    have axisNonzero := (matching.bank.get face).triangle.edgeVectorAt_nonzero position
    let before := transform retained.map.matrix vector
    have beforeNonzero := transform_nonzero retained.map vector nonzero
    let after := transform map.matrix before
    have afterNonzero := transform_nonzero map before beforeNonzero
    let result := transform retained.map.inverse.matrix after
    have resultNonzero := transform_nonzero retained.map.inverse after afterNonzero
    have moved := direction_isometry matching.bank maps source target retained.map retained.isometry
      retained.parameterMap_eq axis result axisNonzero resultNonzero
    have aligned := direction_congr matching.bank maps target rfl
      (Point.Vector.transform_after_inverse retained.map after)
      (transform_nonzero retained.map axis axisNonzero) (transform_nonzero retained.map result resultNonzero)
      (transform_nonzero retained.map axis axisNonzero) afterNonzero
    have readback := aligned.symm.trans moved
    have targetAction := relative_ray_action map target filling.turn.direction
      (action target rfl) (transform retained.map.matrix axis) before
      (transform_nonzero retained.map axis axisNonzero) beforeNonzero
    have initial := direction_isometry matching.bank maps source target retained.map retained.isometry
      retained.parameterMap_eq axis vector axisNonzero nonzero
    have compared := readback.symm.trans (targetAction.trans
      (congrArg (Direction.multiply positive filling.turn.direction) initial))
    have expanded : transform (Word.matrix bank (route.append (word.append route.reverse))).matrix vector = result := by
      rewrite [Word.matrix_append, Word.matrix_append, Word.matrix_reverse, ← retained.map_eq]
      exact (Point.Vector.transform_mul (Matrix2.mul retained.map.inverse.matrix map.matrix)
        retained.map.matrix vector).trans
        (Point.Vector.transform_mul retained.map.inverse.matrix map.matrix before)
    exact (ray_congr matching.bank maps (first := source) (last := source) rfl expanded
      (transform_nonzero (Word.matrix bank (route.append (word.append route.reverse))) vector nonzero)
      resultNonzero).trans compared

/-- Every supplied occurrence filling acts by its independently scanned lifted phase. -/
theorem ray_action {base : Fin faceCount} {word : Word incidence base base}
    (filling : Filling (positive := positive) bank word) : filling.RayAction := by
  induction filling with
  | empty base =>
    intro corner face_eq vector nonzero
    exact (ray_congr matching.bank maps (first := corner) (last := corner) rfl
      (Point.Vector.transform_identity vector) _ nonzero).trans (Direction.one_multiply positive _).symm
  | retrace route =>
    intro corner face_eq vector nonzero
    rewrite [Word.matrix_retrace]
    exact (ray_congr matching.bank maps (first := corner) (last := corner) rfl
      (Point.Vector.transform_identity vector) _ nonzero).trans (Direction.one_multiply positive _).symm
  | star link closed cache => exact star_action link closed cache
  | @append base left right first last firstAction lastAction =>
    intro corner face_eq vector nonzero
    let firstMap := Word.matrix bank left
    let lastMap := Word.matrix bank right
    let intermediate := transform firstMap.matrix vector
    have intermediateNonzero := transform_nonzero firstMap vector nonzero
    have moved := lastAction corner face_eq intermediate intermediateNonzero
    have initial := firstAction corner face_eq vector nonzero
    have expanded := Point.Vector.transform_mul lastMap.matrix firstMap.matrix vector
    have compared := (ray_congr matching.bank maps (first := corner) (last := corner) rfl expanded
      (transform_nonzero (Matrix2.Invertible.mul lastMap firstMap) vector nonzero)
      (transform_nonzero lastMap intermediate intermediateNonzero)).trans
      (moved.trans (congrArg (Direction.multiply positive last.turn.direction) initial))
    rewrite [Word.matrix_append]
    exact compared.trans ((Direction.multiply_assoc positive _ _ _).symm.trans
      (congrArg (fun phase => Direction.multiply positive phase (ray matching.bank maps corner vector nonzero))
        (Direction.multiply_comm positive last.turn.direction first.turn.direction)))
  | reverse original action =>
    intro corner face_eq vector nonzero
    rewrite [Word.matrix_reverse]
    exact inverse_ray_action _ corner original.turn.direction (action corner face_eq) vector nonzero
  | whisker route original action => exact whisker_action route original action
  | boundary original relation action =>
    intro corner face_eq vector nonzero
    rewrite [← relation.matrix_eq bank]
    exact action corner face_eq vector nonzero

/-- Read the signed contribution of each original paired cell from the enclosed stars. -/
@[expose] def enclosedCoefficient (index : Fin owner.internalEdges.length) :
    {base : Fin faceCount} → {word : Word incidence base base} → Filling (positive := positive) bank word → Int
  | _, _, .empty _ => 0
  | _, _, .retrace _ => 0
  | _, _, .star link closed _ => (Word.ofPath (link.closedPath closed)).reverse.coefficient index
  | _, _, .append first last => first.enclosedCoefficient index + last.enclosedCoefficient index
  | _, _, .reverse original => -original.enclosedCoefficient index
  | _, _, .whisker _ original => original.enclosedCoefficient index
  | _, _, .boundary original _ => original.enclosedCoefficient index

/-- The actual original boundary has the same coefficient as its retained star chain. -/
theorem boundary_coefficient (index : Fin owner.internalEdges.length) {base : Fin faceCount}
    {word : Word incidence base base} (filling : Filling (positive := positive) bank word) :
    word.coefficient index = filling.enclosedCoefficient index := by
  induction filling with
  | empty base => rfl
  | retrace route =>
    rewrite [FaceWord.coefficient_append, FaceWord.coefficient_reverse]
    change _ = 0
    ring1
  | star link closed cache => rfl
  | append first last first_eq last_eq =>
    rewrite [FaceWord.coefficient_append, first_eq, last_eq]
    rfl
  | reverse original retained =>
    rewrite [FaceWord.coefficient_reverse, retained]
    rfl
  | whisker route original original_eq =>
    rewrite [FaceWord.coefficient_append, FaceWord.coefficient_append, FaceWord.coefficient_reverse, original_eq]
    change _ = original.enclosedCoefficient index
    ring1
  | boundary original relation retained => exact (relation.coefficient_eq index).symm.trans retained

end Filling
end Purelib.Geometry.Surfaces.Triangulation.Occurrence
end
