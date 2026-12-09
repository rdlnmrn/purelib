module

public import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Filling
public import Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement
import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Winding
import Purelib.Geometry.Surfaces.Triangulation.Turning.Vertex
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Geometry.Rational.Polygon.Turning.Realization
import Purelib.Geometry.Rational.Polygon.Turning.Reversal
import Purelib.Polynomial.Winding.Polygon.Basic
import Purelib.Tactic.Ring
import Purelib.Data.Vector.Basic

public section

namespace Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Filling

open Purelib.Topology
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Corner Incidence)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational.Plane.Turn (Direction Lifted)
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Polygon.Turning renaming Realization → CoordinateRealization
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point.Vector (transform transform_nonzero)
open Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate (coordinatePolynomial)
open Purelib.Polynomial.Winding.Polygon

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Surface.Triangulation.Gluing owner}
  {orders : VectorData (Surface.Triangulation.LinkOrder owner) vertexCount}
  {inputs : VectorData FaceData faceCount} {surface : Surface.Triangulation.Manifold gluing orders}
  {realization : Realization surface inputs} {parameter : Rational}
  {common : CommonParameter realization.bank parameter} {bank : Bank common}

set_option genInjectivity false in
/-- The complete original open link retains its same corner list and independently scanned realization. -/
structure BoundaryCorners (vertex : Fin vertexCount)
    (path : Incidence.Path surface.incidence (surface.links vertex).first (surface.links vertex).last) where
  /-- The retained open-link corner list starting from the link's first corner. -/
  entries : List (Corner owner)
  /-- The corner list equals the link's first corner followed by the path targets. -/
  entries_eq : entries = (surface.links vertex).first :: path.targets
  /-- The independently scanned coordinate realization of the complete corner list. -/
  corners : Polygon.Turning.Realization common.positive common.corner
    (Direction.one : Direction parameter) entries

set_option genInjectivity false in
/-- One retained face's same three original corners independently realize the positive boundary half-unit. -/
structure BoundaryHalf (vertex : Fin vertexCount) where
  /-- The retained three-corner list of the link's first face. -/
  entries : List (Corner owner)
  /-- The three-corner list equals the three corners of the link's first face. -/
  entries_eq : entries = [⟨(surface.links vertex).first.face, 0⟩,
    ⟨(surface.links vertex).first.face, 1⟩, ⟨(surface.links vertex).first.face, 2⟩]
  /-- The independently scanned coordinate realization of the face half-period. -/
  half : Polygon.Turning.Realization common.positive common.corner
    (Direction.one : Direction parameter) entries

set_option genInjectivity false in
/-- An original open-link cache retains its actual path, transport, full corner scan, reversal and face half-period.

The checked nonempty link and its original endpoint indices remain parents.
Every scanner is materialized independently from the retained positive face
geometry; no boundary-turn or winding equality is an input.
-/
structure BoundaryCache (bank : Bank common) (vertex : Fin vertexCount)
    (_openLink : (orders vertex).closed = false) where
  /-- The stored original open-link incidence path. -/
  linkPath : Incidence.Path surface.incidence (surface.links vertex).first (surface.links vertex).last
  /-- The retained path equals the actual path of the original checked link. -/
  linkPath_eq : linkPath = (surface.links vertex).path
  /-- The retained complete original seam transport along the stored open-link path. -/
  linkTransport : Transport bank (Word.ofPath linkPath)
  /-- The retained corner list and independently scanned corner realization. -/
  cornersCache : BoundaryCorners (common := common) vertex linkPath
  /-- The actual original reversal cache belonging to the complete corner scan. -/
  linkBackward : CoordinateRealization.Reversed cornersCache.corners
  /-- The retained reversal adopts the same original full corner chain. -/
  linkBackward_original : linkBackward.original = cornersCache.corners.chain
  /-- The retained face-half corner list and independently scanned half-period. -/
  halfCache : BoundaryHalf (common := common) vertex

namespace BoundaryCache

variable {vertex : Fin vertexCount} {openLink : (orders vertex).closed = false}

/-- Adopt a supplied original open-link path and its same complete transport, building only missing corner caches.

The exact checked path equation preserves the original first/last link
indices. Corner scans, their genuine reversal and the face half-period
are computed once; the supplied path and transport remain payloads.
-/
def ofPath (bank : Bank common) (vertex : Fin vertexCount)
    (openLink : (orders vertex).closed = false)
    (path : Incidence.Path surface.incidence (surface.links vertex).first (surface.links vertex).last)
    (pathOriginal : path = (surface.links vertex).path)
    (retained : Transport bank (Word.ofPath path)) : BoundaryCache bank vertex openLink :=
  let entries := (surface.links vertex).first :: path.targets
  let original := CoordinateRealization.ofTurns common.positive common.corner Direction.one entries
    (fun corner _member => ⟨common.corner_winding corner, common.corner_im_pos corner⟩)
  let corners : BoundaryCorners (common := common) vertex path := ⟨entries, rfl, original⟩
  let backward := original.chain.reverse
  let halfEntries : List (Corner owner) := [⟨(surface.links vertex).first.face, 0⟩,
    ⟨(surface.links vertex).first.face, 1⟩, ⟨(surface.links vertex).first.face, 2⟩]
  let halfOriginal := CoordinateRealization.ofTurns common.positive common.corner Direction.one halfEntries
    (fun corner _member => ⟨common.corner_winding corner, common.corner_im_pos corner⟩)
  let half : BoundaryHalf (common := common) vertex := ⟨halfEntries, rfl, halfOriginal⟩
  ⟨path, pathOriginal, retained, corners, backward, rfl, half⟩

/-- Materialize the original open-link path and each same corner, reversal and half-period cache once. -/
def prepare (bank : Bank common) (vertex : Fin vertexCount)
    (openLink : (orders vertex).closed = false) : BoundaryCache bank vertex openLink :=
  let path := (surface.links vertex).path
  let retained := Transport.ofPath bank path
  ofPath bank vertex openLink path rfl retained

/-- The supplied-path producer retains its complete original constructor tuple and every same computed cache. -/
private theorem ofPath_original_proof (bank : Bank common) (vertex : Fin vertexCount)
    (openLink : (orders vertex).closed = false)
    (path : Incidence.Path surface.incidence (surface.links vertex).first (surface.links vertex).last)
    (pathOriginal : path = (surface.links vertex).path)
    (retained : Transport bank (Word.ofPath path)) :
    ofPath bank vertex openLink path pathOriginal retained =
    (let entries := (surface.links vertex).first :: path.targets
     let original := CoordinateRealization.ofTurns common.positive common.corner Direction.one entries
       (fun corner _member => ⟨common.corner_winding corner, common.corner_im_pos corner⟩)
     let corners : BoundaryCorners (common := common) vertex path := ⟨entries, rfl, original⟩
     let backward := original.chain.reverse
     let halfEntries : List (Corner owner) := [⟨(surface.links vertex).first.face, 0⟩,
       ⟨(surface.links vertex).first.face, 1⟩, ⟨(surface.links vertex).first.face, 2⟩]
     let halfOriginal := CoordinateRealization.ofTurns common.positive common.corner Direction.one halfEntries
       (fun corner _member => ⟨common.corner_winding corner, common.corner_im_pos corner⟩)
     let half : BoundaryHalf (common := common) vertex := ⟨halfEntries, rfl, halfOriginal⟩
     ⟨path, pathOriginal, retained, corners, backward, rfl, half⟩) := rfl

/-- Read the exact supplied-path constructor equation without exposing its implementation. -/
theorem ofPath_original (bank : Bank common) (vertex : Fin vertexCount)
    (openLink : (orders vertex).closed = false)
    (path : Incidence.Path surface.incidence (surface.links vertex).first (surface.links vertex).last)
    (pathOriginal : path = (surface.links vertex).path)
    (retained : Transport bank (Word.ofPath path)) :
    ofPath bank vertex openLink path pathOriginal retained =
    (let entries := (surface.links vertex).first :: path.targets
     let original := CoordinateRealization.ofTurns common.positive common.corner Direction.one entries
       (fun corner _member => ⟨common.corner_winding corner, common.corner_im_pos corner⟩)
     let corners : BoundaryCorners (common := common) vertex path := ⟨entries, rfl, original⟩
     let backward := original.chain.reverse
     let halfEntries : List (Corner owner) := [⟨(surface.links vertex).first.face, 0⟩,
       ⟨(surface.links vertex).first.face, 1⟩, ⟨(surface.links vertex).first.face, 2⟩]
     let halfOriginal := CoordinateRealization.ofTurns common.positive common.corner Direction.one halfEntries
       (fun corner _member => ⟨common.corner_winding corner, common.corner_im_pos corner⟩)
     let half : BoundaryHalf (common := common) vertex := ⟨halfEntries, rfl, halfOriginal⟩
     ⟨path, pathOriginal, retained, corners, backward, rfl, half⟩) :=
  ofPath_original_proof bank vertex openLink path pathOriginal retained

/-- The original producer keeps its complete all-input path, transport, corner, reversal and half-period value. -/
private theorem prepare_original_proof (bank : Bank common) (vertex : Fin vertexCount)
    (openLink : (orders vertex).closed = false) :
    prepare bank vertex openLink =
    (let path := (surface.links vertex).path
     let retained := Transport.ofPath bank path
     let entries := (surface.links vertex).first :: path.targets
     let original := CoordinateRealization.ofTurns common.positive common.corner Direction.one entries
       (fun corner _member => ⟨common.corner_winding corner, common.corner_im_pos corner⟩)
     let corners : BoundaryCorners (common := common) vertex path := ⟨entries, rfl, original⟩
     let backward := original.chain.reverse
     let halfEntries : List (Corner owner) := [⟨(surface.links vertex).first.face, 0⟩,
       ⟨(surface.links vertex).first.face, 1⟩, ⟨(surface.links vertex).first.face, 2⟩]
     let halfOriginal := CoordinateRealization.ofTurns common.positive common.corner Direction.one halfEntries
       (fun corner _member => ⟨common.corner_winding corner, common.corner_im_pos corner⟩)
     let half : BoundaryHalf (common := common) vertex := ⟨halfEntries, rfl, halfOriginal⟩
     ⟨path, rfl, retained, corners, backward, rfl, half⟩) := rfl

/-- Read the original complete preparation equation without exposing the construction branch. -/
theorem prepare_original (bank : Bank common) (vertex : Fin vertexCount)
    (openLink : (orders vertex).closed = false) :
    prepare bank vertex openLink =
    (let path := (surface.links vertex).path
     let retained := Transport.ofPath bank path
     let entries := (surface.links vertex).first :: path.targets
     let original := CoordinateRealization.ofTurns common.positive common.corner Direction.one entries
       (fun corner _member => ⟨common.corner_winding corner, common.corner_im_pos corner⟩)
     let corners : BoundaryCorners (common := common) vertex path := ⟨entries, rfl, original⟩
     let backward := original.chain.reverse
     let halfEntries : List (Corner owner) := [⟨(surface.links vertex).first.face, 0⟩,
       ⟨(surface.links vertex).first.face, 1⟩, ⟨(surface.links vertex).first.face, 2⟩]
     let halfOriginal := CoordinateRealization.ofTurns common.positive common.corner Direction.one halfEntries
       (fun corner _member => ⟨common.corner_winding corner, common.corner_im_pos corner⟩)
     let half : BoundaryHalf (common := common) vertex := ⟨halfEntries, rfl, halfOriginal⟩
     ⟨path, rfl, retained, corners, backward, rfl, half⟩) :=
  prepare_original_proof bank vertex openLink

/-- Read the same stored original open-link path without traversing the checked link again. -/
@[expose] def path (cached : BoundaryCache bank vertex openLink) := cached.linkPath

/-- The retained path is the actual first-to-last path of the same original checked link. -/
theorem path_eq (cached : BoundaryCache bank vertex openLink) :
    cached.path = (surface.links vertex).path := cached.linkPath_eq

/-- Read the retained complete original seam transport of the same stored open-link path. -/
@[expose] def transport (cached : BoundaryCache bank vertex openLink) := cached.linkTransport

/-- Supplied-path preparation reads the exact same original path payload. -/
private theorem ofPath_path_proof (bank : Bank common) (vertex : Fin vertexCount)
    (openLink : (orders vertex).closed = false)
    (path : Incidence.Path surface.incidence (surface.links vertex).first (surface.links vertex).last)
    (pathOriginal : path = (surface.links vertex).path)
    (retained : Transport bank (Word.ofPath path)) :
    (ofPath bank vertex openLink path pathOriginal retained).path = path := rfl

/-- Read the exact retained path from the opaque supplied-path producer. -/
theorem ofPath_path (bank : Bank common) (vertex : Fin vertexCount)
    (openLink : (orders vertex).closed = false)
    (path : Incidence.Path surface.incidence (surface.links vertex).first (surface.links vertex).last)
    (pathOriginal : path = (surface.links vertex).path)
    (retained : Transport bank (Word.ofPath path)) :
    (ofPath bank vertex openLink path pathOriginal retained).path = path :=
  ofPath_path_proof bank vertex openLink path pathOriginal retained

/-- Supplied-path preparation retains the complete original matrix transport through its exact path index. -/
private theorem ofPath_transport_proof (bank : Bank common) (vertex : Fin vertexCount)
    (openLink : (orders vertex).closed = false)
    (path : Incidence.Path surface.incidence (surface.links vertex).first (surface.links vertex).last)
    (pathOriginal : path = (surface.links vertex).path)
    (retained : Transport bank (Word.ofPath path)) :
    HEq (ofPath bank vertex openLink path pathOriginal retained).transport retained := HEq.rfl

/-- Read the same complete retained transport through its exact path index. -/
theorem ofPath_transport (bank : Bank common) (vertex : Fin vertexCount)
    (openLink : (orders vertex).closed = false)
    (path : Incidence.Path surface.incidence (surface.links vertex).first (surface.links vertex).last)
    (pathOriginal : path = (surface.links vertex).path)
    (retained : Transport bank (Word.ofPath path)) :
    HEq (ofPath bank vertex openLink path pathOriginal retained).transport retained :=
  ofPath_transport_proof bank vertex openLink path pathOriginal retained

/-- Read the same stored complete open-link corner word without traversing the path targets again. -/
@[expose] def entries (cached : BoundaryCache bank vertex openLink) := cached.cornersCache.entries

/-- The retained complete word is the actual first corner followed by the same stored path targets. -/
theorem entries_path (cached : BoundaryCache bank vertex openLink) :
    cached.entries = (surface.links vertex).first :: cached.path.targets := cached.cornersCache.entries_eq

/-- Read the independently scanned complete original corner word, including its retained first corner. -/
@[expose] def corners (cached : BoundaryCache bank vertex openLink) := cached.cornersCache.corners

/-- Read the actual original reversal cache belonging to that same complete corner scan. -/
@[expose] def backward (cached : BoundaryCache bank vertex openLink) := cached.linkBackward

/-- The retained reversal adopts the same original full corner chain. -/
theorem backward_original (cached : BoundaryCache bank vertex openLink) :
    cached.backward.original = cached.corners.chain := cached.linkBackward_original

/-- Read the same stored face-half corner word without reconstructing its three original occurrences. -/
@[expose] def halfEntries (cached : BoundaryCache bank vertex openLink) := cached.halfCache.entries

/-- Read the independently scanned original face half-period without preparing its corners again. -/
@[expose] def half (cached : BoundaryCache bank vertex openLink) := cached.halfCache.half

/-- The retained half-period uses the exact same three corners of the original first face. -/
theorem half_entries (cached : BoundaryCache bank vertex openLink) :
    cached.halfEntries = [⟨(surface.links vertex).first.face, 0⟩,
      ⟨(surface.links vertex).first.face, 1⟩, ⟨(surface.links vertex).first.face, 2⟩] :=
  cached.halfCache.entries_eq

/-- The complete retained open-link word enumerates exactly the same checked original corner order. -/
theorem entries_eq (cached : BoundaryCache bank vertex openLink) :
    cached.entries = (orders vertex).corners :=
  cached.entries_path.trans ((congrArg (List.cons (surface.links vertex).first)
    ((congrArg Incidence.Path.targets cached.path_eq).trans (surface.links vertex).path_targets)).trans
      (surface.links vertex).corners_eq_first_cons_tail.symm)

/-- The same independently scanned open-link corner word reads every original corner with its full signed lift. -/
theorem corners_turn (cached : BoundaryCache bank vertex openLink) :
    cached.corners.chain.turn = Lifted.sum common.positive common.corner (orders vertex).corners :=
  cached.corners.chain_turn.trans (congrArg (Lifted.sum common.positive common.corner) cached.entries_eq)

/-- The complete open-link scanner ends at the actual retained transport's reading of the original incoming ray.

The same first-to-last seam transport acts on the original first corner's
right vector. Its endpoint is derived from all original corner directions;
this projected endpoint law does not identify the full signed winding.
-/
theorem corners_terminal_ray (cached : BoundaryCache bank vertex openLink) :
    cached.corners.terminal = common.ray (surface.links vertex).last
      (transform cached.transport.map.matrix
        ((realization.face (surface.links vertex).first.face).triangle.rightVectorAt
          (surface.links vertex).first.position))
      (transform_nonzero cached.transport.map _
        ((realization.face (surface.links vertex).first.face).triangle.rightVectorAt_nonzero
          (surface.links vertex).first.position)) := by
  let first := (surface.links vertex).first
  let triangle := (realization.face first.face).triangle
  have initial : common.ray first (triangle.rightVectorAt first.position)
      (triangle.rightVectorAt_nonzero first.position) = (common.corner first).direction :=
    (common.corner_direction first).symm
  have transported := Transport.ray_path bank cached.path cached.transport
    (triangle.rightVectorAt first.position) (triangle.rightVectorAt_nonzero first.position)
  have projected : (Lifted.sum common.positive common.corner (first :: cached.path.targets)).direction =
      Direction.multiply common.positive (common.corner first).direction
        (Lifted.sum common.positive common.corner cached.path.targets).direction := rfl
  exact (cached.corners.terminal_eq.trans (Direction.one_multiply common.positive _)).trans
    ((congrArg (fun entries => (Lifted.sum common.positive common.corner entries).direction)
      cached.entries_path).trans (projected.trans ((Direction.multiply_comm common.positive _ _).trans
      ((congrArg (Direction.multiply common.positive
        (Lifted.sum common.positive common.corner cached.path.targets).direction) initial.symm).trans
          transported.symm))))

/-- A supplied face-corner word derives its half-turn by scalar transport outside any dependent scan. -/
private theorem half_turn_of_entries (face : Fin faceCount) (entries : List (Corner owner))
    (reading : Lifted parameter) (turn_eq : reading = Lifted.sum common.positive common.corner entries)
    (entries_eq : entries = [⟨face, 0⟩, ⟨face, 1⟩, ⟨face, 2⟩]) :
    reading = Lifted.halfTurn common.positive := by
  have actual := turn_eq.trans (congrArg (Lifted.sum common.positive common.corner) entries_eq)
  change reading = Lifted.compose (common.corner ⟨face, 0⟩)
    (Lifted.compose (common.corner ⟨face, 1⟩)
      (Lifted.compose (common.corner ⟨face, 2⟩) (Lifted.zero common.positive))) at actual
  rewrite [Lifted.compose_zero, ← Lifted.compose_assoc] at actual
  exact actual.trans (common.face_halfTurn face)

/-- The retained half-period's scanner derives one positive half-turn from the actual first face's dissection. -/
theorem half_turn (cached : BoundaryCache bank vertex openLink) :
    cached.half.chain.turn = Lifted.halfTurn common.positive :=
  half_turn_of_entries (surface.links vertex).first.face cached.halfEntries cached.half.chain.turn
    cached.half.chain_turn cached.half_entries

/-- Join the same original reversed full corner scan to its retained independently scanned half-period. -/
def refinement (cached : BoundaryCache bank vertex openLink) :
    CoordinateRealization.Refinement common.positive cached.corners.terminal cached.half.terminal
      (cached.backward.targets ++ cached.half.points) :=
  (CoordinateRealization.Refinement.backward cached.corners cached.backward cached.backward_original).append
    (CoordinateRealization.Refinement.ofOriginal cached.half)

/-- The joined open-link refinement keeps both supplied coordinate words in their original signed order. -/
theorem refinement_points (cached : BoundaryCache bank vertex openLink) :
    cached.refinement.points = cached.backward.targets ++ cached.half.points := cached.refinement.points_eq

/-- The same independently scanned open-link refinement derives its genuine original boundary contribution. -/
theorem refinement_turn (cached : BoundaryCache bank vertex openLink) :
    cached.refinement.turn = (Expression.boundaryTurning (orders := orders) vertex).evaluate common := by
  have reversed := cached.backward.turn_eq.trans
    ((congrArg (fun chain => chain.turn.inverse) cached.backward_original).trans
      (congrArg Lifted.inverse cached.corners_turn))
  change Lifted.compose cached.backward.turn cached.half.chain.turn = _
  exact (congrArg₂ Lifted.compose reversed cached.half_turn).trans
    ((Lifted.compose_comm _ _).trans (Expression.evaluate_boundaryTurning common vertex).symm)

/-- The original half-period ends at the negative real ray, including the original axis endpoint convention. -/
theorem half_terminal (cached : BoundaryCache bank vertex openLink) :
    cached.half.terminal = (Direction.one : Direction parameter).opposite :=
  cached.half.terminal_eq.trans
    ((congrArg (Direction.multiply common.positive (Direction.one : Direction parameter))
      (congrArg Lifted.direction (cached.half.chain_turn.symm.trans cached.half_turn))).trans
        (Direction.one_multiply common.positive _))

/-- The actual reversed corner word and face half-period end at that same retained original negative-axis point. -/
theorem refinement_terminal (cached : BoundaryCache bank vertex openLink) :
    Polygon.Chain.terminal (Polygon.Turning.point cached.corners.terminal) cached.refinement.points =
      Polygon.Turning.point (Direction.one : Direction parameter).opposite :=
  cached.refinement.terminal_eq.trans (congrArg Polygon.Turning.point cached.half_terminal)

/-- The original open-link coordinate word retains both endpoint cut phases and its actual signed raw-four reading. -/
theorem refinement_raw (cached : BoundaryCache bank vertex openLink) :
    Basic.chainRaw coordinatePolynomial (Polygon.Turning.point cached.corners.terminal) cached.refinement.points =
      Polygon.Turning.vertexQuarterPhase coordinatePolynomial
        (Polygon.Turning.point (Direction.one : Direction parameter).opposite) -
        Polygon.Turning.vertexQuarterPhase coordinatePolynomial (Polygon.Turning.point cached.corners.terminal) +
          4 * cached.refinement.crossings :=
  cached.refinement.raw_eq.trans (congrArg (fun terminal : Direction parameter =>
    Polygon.Turning.vertexQuarterPhase coordinatePolynomial (Polygon.Turning.point terminal) -
      Polygon.Turning.vertexQuarterPhase coordinatePolynomial (Polygon.Turning.point cached.corners.terminal) +
        4 * cached.refinement.crossings) cached.half_terminal)

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Fin.Bijection (Component)
open Purelib.Data.List (Path)
open Purelib.Topology.Surface.Triangulation (BoundaryComponents)

set_option genInjectivity false in
/-- Rebased open-link geometry retains its independently scanned corner, reverse and half-period caches.

The same original boundary cache and its exact corner lists remain indices.
The displayed refinement is materialized once from the retained reversal
and half-period, with its complete defining equation.
-/
structure Based (cached : BoundaryCache bank vertex openLink) (base : Direction parameter) where
  /-- The independently scanned rebased full-corner realization. -/
  corners : CoordinateRealization common.positive common.corner base cached.entries
  /-- The supplied complete reversal of the same rebased full-corner realization. -/
  backward : CoordinateRealization.Reversed corners
  /-- The rebased reversal retains its same actual original comparison chain. -/
  backward_original : backward.original = corners.chain
  /-- The independently scanned rebased face half-period. -/
  half : CoordinateRealization common.positive common.corner base cached.halfEntries
  /-- The once-materialized reversed-corner and half-period point word. -/
  points : List Canonical
  /-- The retained point word joins the same reversal and actual half-period points. -/
  points_eq : points = backward.targets ++ half.points
  /-- The once-materialized reversed-corner and half-period refinement. -/
  refinement : CoordinateRealization.Refinement common.positive corners.terminal half.terminal points
  /-- The stored refinement joins the same retained reversal, half-period and supplied point cache. -/
  refinement_eq : refinement = CoordinateRealization.Refinement.appendOfPoints
    (CoordinateRealization.Refinement.backward corners backward backward_original)
    (CoordinateRealization.Refinement.ofOriginal half) points points_eq

/-- Realize a supplied open-link cache at a new ray using its same actual source comparisons.

Only the missing target affine segments and their independent scans are
constructed. The retained source corner and half-period lists are reused;
the target reversal and joined coordinate word are each materialized once.
-/
def based (cached : BoundaryCache bank vertex openLink) (base : Direction parameter) : Based cached base :=
  let corners := cached.corners.rebase base
    (fun corner _member => ⟨common.corner_winding corner, common.corner_im_pos corner⟩)
  let backward := corners.chain.reverse
  let half := cached.half.rebase base
    (fun corner _member => ⟨common.corner_winding corner, common.corner_im_pos corner⟩)
  let halfPoints := half.points
  let points := backward.targets ++ halfPoints
  let retainedHalf := CoordinateRealization.Refinement.forward half halfPoints rfl
  let joined := CoordinateRealization.Refinement.appendOfPoints
    (CoordinateRealization.Refinement.backward corners backward rfl) retainedHalf points rfl
  ⟨corners, backward, rfl, half, points, rfl, joined, rfl⟩

namespace Based

variable {cached : BoundaryCache bank vertex openLink} {base : Direction parameter}

/-- The rebased full corner scan reads the same original checked corner word. -/
theorem corners_turn (value : Based cached base) :
    value.corners.chain.turn = Lifted.sum common.positive common.corner (orders vertex).corners :=
  value.corners.chain_turn.trans
    ((congrArg (Lifted.sum common.positive common.corner) cached.entries_eq))

/-- The independently scanned rebased face half-period has its genuine positive half-unit turn. -/
theorem half_turn (value : Based cached base) :
    value.half.chain.turn = Lifted.halfTurn common.positive :=
  half_turn_of_entries (surface.links vertex).first.face cached.halfEntries value.half.chain.turn
    value.half.chain_turn cached.half_entries

/-- The rebased refinement derives the same boundary contribution from its two genuine scans. -/
theorem refinement_turn (value : Based cached base) :
    value.refinement.turn = (Expression.boundaryTurning (orders := orders) vertex).evaluate common := by
  have reversed := value.backward.turn_eq.trans
    ((congrArg (fun chain => chain.turn.inverse) value.backward_original).trans
      (congrArg Lifted.inverse value.corners_turn))
  have joined := congrArg CoordinateRealization.Refinement.turn value.refinement_eq
  change value.refinement.turn = _
  exact joined.trans ((CoordinateRealization.Refinement.appendOfPoints_turn _ _ _ _).trans
    ((congrArg₂ Lifted.compose reversed value.half_turn).trans
      ((Lifted.compose_comm _ _).trans (Expression.evaluate_boundaryTurning common vertex).symm)))

/-- The rebased half-period ends at the actual opposite of its requested initial ray. -/
theorem half_terminal (value : Based cached base) : value.half.terminal = base.opposite :=
  value.half.terminal_eq.trans
    ((congrArg (Direction.multiply common.positive base)
      (congrArg Lifted.direction (value.half.chain_turn.symm.trans value.half_turn))).trans
        ((Direction.multiply_comm common.positive _ _).trans
          ((Direction.multiply_opposite_left common.positive _ _).trans
            (congrArg Direction.opposite (Direction.one_multiply common.positive base)))))

/-- The rebased coordinate word retains its actual endpoint cut phases and signed raw-four count. -/
theorem refinement_raw (value : Based cached base) :
    Basic.chainRaw coordinatePolynomial (Polygon.Turning.point value.corners.terminal) value.refinement.points =
      Polygon.Turning.vertexQuarterPhase coordinatePolynomial (Polygon.Turning.point base.opposite) -
        Polygon.Turning.vertexQuarterPhase coordinatePolynomial (Polygon.Turning.point value.corners.terminal) +
          4 * value.refinement.crossings :=
  value.refinement.raw_eq.trans (congrArg (fun terminal : Direction parameter =>
    Polygon.Turning.vertexQuarterPhase coordinatePolynomial (Polygon.Turning.point terminal) -
      Polygon.Turning.vertexQuarterPhase coordinatePolynomial (Polygon.Turning.point value.corners.terminal) +
        4 * value.refinement.crossings) value.half_terminal)

end Based

end BoundaryCache

end Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Filling

end
