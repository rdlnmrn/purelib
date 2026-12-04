module

public import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Holonomy
public import Purelib.Geometry.Rational.Polygon.Turning.Realization.Arc
public import Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement
import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Path
import Purelib.Geometry.Surfaces.Triangulation.Turning.Transport
import Purelib.Polynomial.Winding.Polygon.Basic
import Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Data.Vector.Dependent
import Purelib.Data.List.Path
import Purelib.Data.Fin.Bijection.Orbit
import Purelib.Topology.Surface.Triangulation.Boundary.Components
import Purelib.Geometry.Rational.Plane.Turn.Lifted.Sum
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Original seam phases and retained angular realizations

Each phase is read from the same retained original crossing matrix acting
on its original source chart's cached reference axis. The actual isometry
makes that phase valid at every nonzero input vector. A phase bank computes
those readings once before constructing their independently scanned arcs.
Every arc remains indexed by the same original bank and bounded cell.
-/

public section

namespace Purelib.Geometry.Surfaces.Triangulation.Turning.Seam

open Purelib.Topology
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Corner)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational.Plane.Turn (Direction Lifted)
open Purelib.Geometry.Rational.Polygon.Turning.Realization (Arc)
open Purelib.Geometry.Rational.Polygon.Turning renaming Realization → CoordinateRealization
open Purelib.Geometry.Plane (Point)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.Geometry.Plane.Point.Vector (transform transform_nonzero)

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Surface.Triangulation.Gluing owner}
  {orders : VectorData (Surface.Triangulation.LinkOrder owner) vertexCount}
  {inputs : VectorData FaceData faceCount} {surface : Surface.Triangulation.Manifold gluing orders}
  {realization : Realization surface inputs} {parameter : Rational}
  {common : CommonParameter realization.bank parameter}

/-- Select position zero in the same unchanged original bounded face as its actual reference corner. -/
@[expose] def referenceCorner (face : Fin faceCount) : Corner owner := ⟨face, 0⟩

/-- Read the same original cell source chart at its actual retained position-zero reference axis. -/
@[expose] def cellRay (common : CommonParameter realization.bank parameter) (cell : Fin owner.internalEdges.length)
    (reversed : Bool) (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) : Direction parameter :=
  common.ray (referenceCorner (owner := owner) (sourceCorner (surface := surface) cell reversed).face) vector nonzero

namespace Bank

/-- Read the actual cached crossing image in the same original target chart reference. -/
@[expose] def imageRay (bank : Bank common) (cell : Fin owner.internalEdges.length) (reversed : Bool)
    (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) : Direction parameter :=
  cellRay common cell (!reversed) (transform (bank.map cell reversed).matrix vector)
    (transform_nonzero (bank.map cell reversed) vector nonzero)

/-- Read the actual retained crossing map's phase between both same original chart reference axes. -/
@[expose] def phase (bank : Bank common) (cell : Fin owner.internalEdges.length) (reversed : Bool) :
    Direction parameter :=
  let first := referenceCorner (owner := owner) (sourceCorner (surface := surface) cell reversed).face
  let last := referenceCorner (owner := owner) (targetCorner (surface := surface) cell reversed).face
  let axis := (realization.face first.face).triangle.edgeVectorAt first.position
  let nonzero := (realization.face first.face).triangle.edgeVectorAt_nonzero first.position
  common.ray last (transform (bank.map cell reversed).matrix axis)
    (transform_nonzero (bank.map cell reversed) axis nonzero)

/-- The same actual retained original isometry applies its independently read phase to every nonzero input vector. -/
theorem ray_phase (bank : Bank common) (cell : Fin owner.internalEdges.length) (reversed : Bool)
    (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) :
    common.ray (referenceCorner (owner := owner) (targetCorner (surface := surface) cell reversed).face)
        (transform (bank.map cell reversed).matrix vector)
        (transform_nonzero (bank.map cell reversed) vector nonzero) =
      Direction.multiply common.positive (bank.phase cell reversed)
        (common.ray (referenceCorner (owner := owner)
          (sourceCorner (surface := surface) cell reversed).face) vector nonzero) := by
  let first := referenceCorner (owner := owner) (sourceCorner (surface := surface) cell reversed).face
  let last := referenceCorner (owner := owner) (targetCorner (surface := surface) cell reversed).face
  let sourceAxis := (realization.face first.face).triangle.edgeVectorAt first.position
  have sourceNonzero := (realization.face first.face).triangle.edgeVectorAt_nonzero first.position
  let targetAxis := (realization.face last.face).triangle.edgeVectorAt last.position
  have targetNonzero := (realization.face last.face).triangle.edgeVectorAt_nonzero last.position
  have movedNonzero := transform_nonzero (bank.map cell reversed) sourceAxis sourceNonzero
  have step := common.direction_isometry first last (bank.map cell reversed) (bank.isometry cell reversed)
    (bank.parameterMap_eq cell reversed) sourceAxis vector sourceNonzero nonzero
  have composed := common.direction_compose last targetAxis (transform (bank.map cell reversed).matrix sourceAxis)
    (transform (bank.map cell reversed).matrix vector) targetNonzero movedNonzero
    (transform_nonzero (bank.map cell reversed) vector nonzero)
  exact composed.symm.trans (congrArg (Direction.multiply common.positive
    (common.ray last (transform (bank.map cell reversed).matrix sourceAxis) movedNonzero)) step)

set_option genInjectivity false in
/-- Original crossing arcs retain a once-computed phase bank and each same original cell's actual scanner realization.

Bank retains original seam and inverse matrices. This companion retains
their actual chart-reference phase readings and independently realized
angular paths, preserving the supplied Bank as its nominal parent.
-/
structure Arcs (bank : Bank common) where
  /-- The materialized forward phase of every same original bounded cell. -/
  phases : DependentVector (fun _ : Fin owner.internalEdges.length => Direction parameter)
  /-- Each retained reading comes from that same original supplied bank and actual matrix. -/
  phases_eq : ∀ cell, phases.get cell = bank.phase cell false
  /-- The independently scanned arcs adopt those exact retained original phase readings. -/
  forward : DependentVector (fun cell => Arc common.positive (phases.get cell))

constructive_injectivity Arcs

namespace Arcs

/-- Read all original phases once before materializing arcs from those same retained original readings. -/
@[expose] def ofBank (bank : Bank common) : Arcs bank :=
  let phases := DependentVector.ofFn (fun cell => bank.phase cell false)
  let forward := DependentVector.ofFn (fun cell => Arc.ofDirection common.positive (phases.get cell))
  { phases := phases
    phases_eq := fun cell => DependentVector.ofFn_get (fun index => bank.phase index false) cell
    forward := forward }

variable {bank : Bank common}

/-- The supplied cached forward arc is independently realized at the actual original cell's source ray. -/
abbrev ForwardCache (arcs : Arcs bank) (cell : Fin owner.internalEdges.length)
    (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) :=
  CoordinateRealization common.positive id (cellRay common cell false vector nonzero) (arcs.forward.get cell).entries

/-- The supplied forward arc's actual terminal equals the same original crossing matrix's target ray. -/
theorem forward_terminal (arcs : Arcs bank) (cell : Fin owner.internalEdges.length)
    (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) (original : arcs.ForwardCache cell vector nonzero) :
    original.terminal = bank.imageRay cell false vector nonzero := by
  have phase := (arcs.forward.get cell).original.terminal_eq.trans (Direction.one_multiply common.positive _)
  have requested := phase.symm.trans (arcs.forward.get cell).endpoint_eq
  have projected := original.terminal_eq.trans (congrArg
    (Direction.multiply common.positive (cellRay common cell false vector nonzero)) requested)
  have reading := congrArg (Direction.multiply common.positive (cellRay common cell false vector nonzero))
    (arcs.phases_eq cell)
  exact projected.trans (reading.trans
    ((Direction.multiply_comm common.positive _ _).trans (bank.ray_phase cell false vector nonzero).symm))

/-- Adopt a supplied actual shifted arc cache at the same original crossing matrix endpoints. -/
@[expose] def forwardFrom (arcs : Arcs bank) (cell : Fin owner.internalEdges.length)
    (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) (original : arcs.ForwardCache cell vector nonzero) :
    CoordinateRealization.Refinement common.positive (cellRay common cell false vector nonzero) (bank.imageRay cell
        false vector nonzero)
      original.points := (CoordinateRealization.Refinement.ofOriginal original).cast rfl (arcs.forward_terminal cell
          vector nonzero original)

/-- Construct a forward coordinate certificate using the retained original arc and actual crossing matrix endpoint. -/
@[expose] def forwardAt (arcs : Arcs bank) (cell : Fin owner.internalEdges.length)
    (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) :
    CoordinateRealization.Refinement common.positive (cellRay common cell false vector nonzero) (bank.imageRay cell
        false vector nonzero)
      ((arcs.forward.get cell).realize (cellRay common cell false vector nonzero)).points :=
  let original := (arcs.forward.get cell).realize (cellRay common cell false vector nonzero)
  arcs.forwardFrom cell vector nonzero original

/-- The actual forward certificate retains the same original arc's independently scanned displacement. -/
theorem forwardAt_turn (arcs : Arcs bank) (cell : Fin owner.internalEdges.length)
    (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) :
    (arcs.forwardAt cell vector nonzero).turn = (arcs.forward.get cell).displacement :=
  (CoordinateRealization.Refinement.turn_cast rfl (arcs.forward_terminal cell vector nonzero
    ((arcs.forward.get cell).realize (cellRay common cell false vector nonzero)))
      (CoordinateRealization.Refinement.ofOriginal ((arcs.forward.get cell).realize (cellRay common cell false
          vector nonzero)))).trans
    ((arcs.forward.get cell).realize_turn (cellRay common cell false vector nonzero))

/-- The same original forward arc is shifted to the actual inverse crossing's output ray. -/
abbrev ReverseCache (arcs : Arcs bank) (cell : Fin owner.internalEdges.length)
    (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) :=
  CoordinateRealization common.positive id
    (cellRay common cell false (transform (bank.map cell true).matrix vector)
      (transform_nonzero (bank.map cell true) vector nonzero)) (arcs.forward.get cell).entries

/-- The shifted forward arc returns from the actual cached inverse image to its same original input ray. -/
theorem reverse_terminal (arcs : Arcs bank) (cell : Fin owner.internalEdges.length)
    (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) (original : arcs.ReverseCache cell vector nonzero) :
    original.terminal = cellRay common cell true vector nonzero := by
  let before := transform (bank.map cell true).matrix vector
  have beforeNonzero := transform_nonzero (bank.map cell true) vector nonzero
  have terminal := arcs.forward_terminal cell before beforeNonzero original
  have inverse := bank.map_reverse cell false
  have moved := congrArg (fun map => transform map.matrix vector) inverse
  have recovered := (congrArg (transform (bank.map cell false).matrix) moved).trans
    (Point.Vector.transform_after_inverse (bank.map cell false) vector)
  exact terminal.trans (common.ray_congr
    (first := referenceCorner (owner := owner) (sourceCorner (surface := surface) cell true).face)
    (last := referenceCorner (owner := owner) (sourceCorner (surface := surface) cell true).face) rfl recovered
    (transform_nonzero (bank.map cell false) before beforeNonzero) nonzero)

/-- Adopt the supplied actual forward-shift and reversal caches at the original inverse crossing's endpoints. -/
@[expose] def reverseFrom (arcs : Arcs bank) (cell : Fin owner.internalEdges.length)
    (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) (original : arcs.ReverseCache cell vector nonzero)
    (cachedReverse : CoordinateRealization.Reversed original)
    (original_eq : cachedReverse.original = original.chain) :
    CoordinateRealization.Refinement common.positive (cellRay common cell true vector nonzero) (bank.imageRay cell
        true vector nonzero)
      cachedReverse.targets :=
  (CoordinateRealization.Refinement.backward original cachedReverse original_eq).cast (arcs.reverse_terminal cell
      vector nonzero original) rfl

/-- Construct an inverse coordinate certificate with the same retained forward arc and actual original inverse cache. -/
@[expose] def reverseAt (arcs : Arcs bank) (cell : Fin owner.internalEdges.length)
    (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) :
    CoordinateRealization.Refinement common.positive (cellRay common cell true vector nonzero) (bank.imageRay cell
        true vector nonzero)
      (((arcs.forward.get cell).realize (cellRay common cell false
        (transform (bank.map cell true).matrix vector)
        (transform_nonzero (bank.map cell true) vector nonzero))).chain.reverse.targets) :=
  let original := (arcs.forward.get cell).realize (cellRay common cell false
    (transform (bank.map cell true).matrix vector) (transform_nonzero (bank.map cell true) vector nonzero))
  let cachedReverse := original.chain.reverse
  arcs.reverseFrom cell vector nonzero original cachedReverse rfl

/-- The actual inverse crossing certificate reads the inverse of that same original independently scanned arc. -/
theorem reverseFrom_turn (arcs : Arcs bank) (cell : Fin owner.internalEdges.length)
    (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) (original : arcs.ReverseCache cell vector nonzero)
    (cachedReverse : CoordinateRealization.Reversed original)
    (original_eq : cachedReverse.original = original.chain) :
    (arcs.reverseFrom cell vector nonzero original cachedReverse original_eq).turn =
      (arcs.forward.get cell).displacement.inverse :=
  (CoordinateRealization.Refinement.turn_cast (arcs.reverse_terminal cell vector nonzero original) rfl
    (CoordinateRealization.Refinement.backward original cachedReverse original_eq)).trans
    (cachedReverse.turn_eq.trans ((congrArg (fun chain => chain.turn.inverse) original_eq).trans
      (congrArg Lifted.inverse (original.chain_turn.trans
        ((arcs.forward.get cell).original.chain_turn.symm.trans (arcs.forward.get cell).displacement_eq.symm)))))

/-- An oriented crossing reads the same forward scanner cache with its actual occurrence sign. -/
@[expose] def displacement (arcs : Arcs bank) (cell : Fin owner.internalEdges.length) : Bool → Lifted parameter
  | false => (arcs.forward.get cell).displacement
  | true => (arcs.forward.get cell).displacement.inverse

/-- Materialize the actual oriented crossing coordinates once, retaining the original shifted and reverse caches. -/
@[expose] def coordinates (arcs : Arcs bank) (cell : Fin owner.internalEdges.length)
    (reversed : Bool) (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) :
    Σ vertices : List Canonical,
      CoordinateRealization.Refinement common.positive (cellRay common cell reversed vector nonzero)
        (bank.imageRay cell reversed vector nonzero) vertices :=
  match reversed with
  | false =>
      let original := (arcs.forward.get cell).realize (cellRay common cell false vector nonzero)
      ⟨original.points, arcs.forwardFrom cell vector nonzero original⟩
  | true =>
      let original := (arcs.forward.get cell).realize (cellRay common cell false
        (transform (bank.map cell true).matrix vector) (transform_nonzero (bank.map cell true) vector nonzero))
      let cachedReverse := original.chain.reverse
      ⟨cachedReverse.targets, arcs.reverseFrom cell vector nonzero original cachedReverse rfl⟩

/-- The forward coordinate branch reads its original shifted arc's displacement. -/
private theorem coordinates_forward_turn (arcs : Arcs bank) (cell : Fin owner.internalEdges.length)
    (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) :
    (arcs.coordinates cell false vector nonzero).2.turn = arcs.displacement cell false := by
  have reading := arcs.forwardAt_turn cell vector nonzero
  dsimp only [forwardAt] at reading
  dsimp only [coordinates, displacement]
  exact reading

/-- The backward coordinate branch reads the inverse of its original shifted arc's displacement. -/
private theorem coordinates_reverse_turn (arcs : Arcs bank) (cell : Fin owner.internalEdges.length)
    (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) :
    (arcs.coordinates cell true vector nonzero).2.turn = arcs.displacement cell true := by
  dsimp only [coordinates, displacement]
  let original : arcs.ReverseCache cell vector nonzero := (arcs.forward.get cell).realize
    (cellRay common cell false (transform (bank.map cell true).matrix vector)
      (transform_nonzero (bank.map cell true) vector nonzero))
  exact arcs.reverseFrom_turn cell vector nonzero original original.chain.reverse rfl

/-- Every actual oriented crossing scan reads the signed displacement of its same original stored arc. -/
theorem coordinates_turn (arcs : Arcs bank) (cell : Fin owner.internalEdges.length)
    (reversed : Bool) (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) :
    (arcs.coordinates cell reversed vector nonzero).2.turn = arcs.displacement cell reversed := by
  cases reversed with
  | false => exact coordinates_forward_turn arcs cell vector nonzero
  | true => exact coordinates_reverse_turn arcs cell vector nonzero

end Arcs

end Bank

namespace Word

variable {bank : Bank common}

/-- Read the ordered signed original arc displacements without scanning another coordinate word. -/
@[expose] def displacement (arcs : bank.Arcs) : {first last : Fin faceCount} →
    Word common first last → Lifted parameter
  | _, _, .nil _ => Lifted.zero common.positive
  | _, _, .cons cell reversed tail =>
      Lifted.compose (arcs.displacement cell reversed) (displacement arcs tail)

/-- The same original word begins at its original face reference and ends at its actual matrix image ray. -/
abbrev Coordinates (bank : Bank common) {first last : Fin faceCount} (word : Word common first last)
    (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) :=
  Σ vertices : List Canonical,
    CoordinateRealization.Refinement common.positive (common.ray (referenceCorner (owner := owner) first) vector
        nonzero)
      (common.ray (referenceCorner (owner := owner) last) (transform (word.matrix bank).matrix vector)
        (transform_nonzero (word.matrix bank) vector nonzero)) vertices

/-- The empty actual coordinate word keeps its same original normalized input ray. -/
@[expose] def coordinatesEmpty (bank : Bank common) (face : Fin faceCount)
    (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) :
    (Word.nil face : Word common face face).Coordinates bank vector nonzero :=
  let ray := common.ray (referenceCorner (owner := owner) face) vector nonzero
  let terminal := common.ray_congr (first := referenceCorner (owner := owner) face)
    (last := referenceCorner (owner := owner) face) rfl (Point.Vector.transform_identity vector).symm
    nonzero (transform_nonzero (Word.matrix bank (.nil face)) vector nonzero)
  ⟨[], (CoordinateRealization.Refinement.empty ray).cast rfl terminal⟩

/-- The independently scanned empty coordinate word has zero displacement. -/
theorem coordinatesEmpty_turn (bank : Bank common) (face : Fin faceCount)
    (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) :
    (coordinatesEmpty bank face vector nonzero).2.turn = Lifted.zero common.positive := by
  dsimp only [coordinatesEmpty]
  let ray := common.ray (referenceCorner (owner := owner) face) vector nonzero
  let terminal := common.ray_congr (first := referenceCorner (owner := owner) face)
    (last := referenceCorner (owner := owner) face) rfl (Point.Vector.transform_identity vector).symm
    nonzero (transform_nonzero (Word.matrix bank (.nil face)) vector nonzero)
  exact CoordinateRealization.Refinement.turn_cast rfl terminal (CoordinateRealization.Refinement.empty ray)

/-- Join one actual crossing cache to its supplied original tail coordinates at the exact transformed vector. -/
@[expose] def coordinatesPrepend (arcs : bank.Arcs) (cell : Fin owner.internalEdges.length) (reversed : Bool)
    {last : Fin faceCount} (tail : Word common (targetCorner (surface := surface) cell reversed).face last)
    (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩)
    (remaining : tail.Coordinates bank (transform (bank.map cell reversed).matrix vector)
      (transform_nonzero (bank.map cell reversed) vector nonzero)) :
    (Word.cons cell reversed tail).Coordinates bank vector nonzero :=
  let first := arcs.coordinates cell reversed vector nonzero
  let moved := transform (bank.map cell reversed).matrix vector
  let movedNonzero := transform_nonzero (bank.map cell reversed) vector nonzero
  let terminal := common.ray_congr (first := referenceCorner (owner := owner) last)
    (last := referenceCorner (owner := owner) last) rfl
    (Point.Vector.transform_mul (tail.matrix bank).matrix (bank.map cell reversed).matrix vector).symm
    (transform_nonzero (tail.matrix bank) moved movedNonzero)
    (transform_nonzero (Word.matrix bank (.cons cell reversed tail)) vector nonzero)
  ⟨first.1 ++ remaining.1, (first.2.append remaining.2).cast rfl terminal⟩

/-- The actual prepended coordinate scanner composes the same original signed crossing and tail displacements. -/
theorem coordinatesPrepend_turn (arcs : bank.Arcs) (cell : Fin owner.internalEdges.length) (reversed : Bool)
    {last : Fin faceCount} (tail : Word common (targetCorner (surface := surface) cell reversed).face last)
    (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩)
    (remaining : tail.Coordinates bank (transform (bank.map cell reversed).matrix vector)
      (transform_nonzero (bank.map cell reversed) vector nonzero)) :
    (coordinatesPrepend arcs cell reversed tail vector nonzero remaining).2.turn =
      Lifted.compose (arcs.displacement cell reversed) remaining.2.turn := by
  dsimp only [coordinatesPrepend]
  let first := arcs.coordinates cell reversed vector nonzero
  let moved := transform (bank.map cell reversed).matrix vector
  let movedNonzero := transform_nonzero (bank.map cell reversed) vector nonzero
  let terminal := common.ray_congr (first := referenceCorner (owner := owner) last)
    (last := referenceCorner (owner := owner) last) rfl
    (Point.Vector.transform_mul (tail.matrix bank).matrix (bank.map cell reversed).matrix vector).symm
    (transform_nonzero (tail.matrix bank) moved movedNonzero)
    (transform_nonzero (Word.matrix bank (.cons cell reversed tail)) vector nonzero)
  exact (CoordinateRealization.Refinement.turn_cast rfl terminal (first.2.append remaining.2)).trans
    ((CoordinateRealization.Refinement.turn_append first.2 remaining.2).trans
      (congrArg (fun initial => Lifted.compose initial remaining.2.turn)
        (arcs.coordinates_turn cell reversed vector nonzero)))

/-- Realize each actual original crossing once and join its original target ray to the same retained tail. -/
@[expose] def coordinates (arcs : bank.Arcs) : {first last : Fin faceCount} →
    (word : Word common first last) → (vector : Point Rational) → (nonzero : vector ≠ ⟨0, 0⟩) →
    word.Coordinates bank vector nonzero
  | _, _, .nil face, vector, nonzero => coordinatesEmpty bank face vector nonzero
  | _, _, .cons cell reversed tail, vector, nonzero =>
      let remaining := coordinates arcs tail (transform (bank.map cell reversed).matrix vector)
        (transform_nonzero (bank.map cell reversed) vector nonzero)
      coordinatesPrepend arcs cell reversed tail vector nonzero remaining

/-- The actual joined original coordinate scanners derive the ordered signed original arc displacement. -/
theorem coordinates_turn (arcs : bank.Arcs) {first last : Fin faceCount} (word : Word common first last)
    (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) :
    (word.coordinates arcs vector nonzero).2.turn = word.displacement arcs := by
  induction word generalizing vector with
  | nil face => exact coordinatesEmpty_turn bank face vector nonzero
  | cons cell reversed tail retained =>
      dsimp only [coordinates]
      exact (coordinatesPrepend_turn arcs cell reversed tail vector nonzero _).trans
        (congrArg (Lifted.compose (arcs.displacement cell reversed))
          (retained (transform (bank.map cell reversed).matrix vector)
            (transform_nonzero (bank.map cell reversed) vector nonzero)))

/-- Concatenation preserves both original ordered signed crossing displacements. -/
theorem displacement_append (arcs : bank.Arcs) {first middle last : Fin faceCount}
    (left : Word common first middle) (right : Word common middle last) :
    (left.append right).displacement arcs = Lifted.compose (left.displacement arcs) (right.displacement arcs) := by
  induction left with
  | nil face => exact (Lifted.zero_compose common.positive _).symm
  | cons cell reversed tail retained =>
      change Lifted.compose (arcs.displacement cell reversed) ((tail.append right).displacement arcs) = _
      rewrite [retained]
      exact (Lifted.compose_assoc _ _ _).symm

/-- The actual reversed original word negates its same retained independently scanned displacement. -/
theorem displacement_reverse (arcs : bank.Arcs) {first last : Fin faceCount} (word : Word common first last) :
    word.reverse.displacement arcs = (word.displacement arcs).inverse := by
  induction word with
  | nil face => exact (Lifted.inverse_zero common.positive).symm
  | cons cell reversed tail retained =>
      cases reversed with
      | false =>
          change (tail.reverse.append (.cons cell true (.nil _))).displacement arcs = _
          rewrite (config := {transparency := .default}) [displacement_append, retained]
          change Lifted.compose (tail.displacement arcs).inverse
            (Lifted.compose (arcs.forward.get cell).displacement.inverse (Lifted.zero common.positive)) = _
          rewrite [Lifted.compose_zero, Lifted.compose_comm]
          exact (Lifted.inverse_compose_eq _ _).symm
      | true =>
          change (tail.reverse.append (.cons cell false (.nil _))).displacement arcs = _
          rewrite (config := {transparency := .default}) [displacement_append, retained]
          change Lifted.compose (tail.displacement arcs).inverse
            (Lifted.compose (arcs.forward.get cell).displacement (Lifted.zero common.positive)) =
              (Lifted.compose (arcs.forward.get cell).displacement.inverse (tail.displacement arcs)).inverse
          rewrite [Lifted.compose_zero, Lifted.compose_comm, Lifted.inverse_compose_eq, Lifted.inverse_inverse]
          rfl

end Word

namespace Transport

variable {bank : Bank common} {first last : Fin faceCount} {word : Word common first last}

/-- Coordinate endpoints adopt the actual retained original transport cache without constructing another product. -/
abbrev Coordinates (retained : Transport bank word) (vector : Point Rational)
    (nonzero : vector ≠ ⟨0, 0⟩) :=
  Σ vertices : List Canonical,
    CoordinateRealization.Refinement common.positive (common.ray (referenceCorner (owner := owner) first) vector
        nonzero)
      (common.ray (referenceCorner (owner := owner) last) (transform retained.map.matrix vector)
        (transform_nonzero retained.map vector nonzero)) vertices

/-- Adopt the supplied original transport and materialize its actual word's independent coordinate scanners. -/
@[expose] def coordinates (retained : Transport bank word) (arcs : bank.Arcs)
    (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) : retained.Coordinates vector nonzero :=
  let original := word.coordinates arcs vector nonzero
  let terminal := common.ray_congr (first := referenceCorner (owner := owner) last)
    (last := referenceCorner (owner := owner) last) rfl
    (congrArg (fun map : Matrix2.Invertible Rational => transform map.matrix vector) retained.map_eq.symm)
    (transform_nonzero (word.matrix bank) vector nonzero) (transform_nonzero retained.map vector nonzero)
  ⟨original.1, original.2.cast rfl terminal⟩

/-- Retaining the actual supplied transport cache preserves the independently scanned original word displacement. -/
theorem coordinates_turn (retained : Transport bank word) (arcs : bank.Arcs)
    (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) :
    (retained.coordinates arcs vector nonzero).2.turn = word.displacement arcs := by
  dsimp only [coordinates]
  let original := word.coordinates arcs vector nonzero
  let terminal := common.ray_congr (first := referenceCorner (owner := owner) last)
    (last := referenceCorner (owner := owner) last) rfl
    (congrArg (fun map : Matrix2.Invertible Rational => transform map.matrix vector) retained.map_eq.symm)
    (transform_nonzero (word.matrix bank) vector nonzero) (transform_nonzero retained.map vector nonzero)
  exact (CoordinateRealization.Refinement.turn_cast rfl terminal original.2).trans (word.coordinates_turn arcs
      vector nonzero)

end Transport

open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Rational.Polygon.Turning (point)
open Purelib.Polynomial.Winding.Polygon
open Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate (coordinatePolynomial)

variable {chartInputs : VectorData FaceData faceCount}
  {matrices : VectorData (Matrix2.Invertible Rational) faceCount}
  {changes : DependentVector fun index =>
    Gram.Isometry (inputs index).form (chartInputs index).form (matrices index)}
  {shifts : VectorData (Point Rational) faceCount}

namespace Transport

namespace Coordinates

/-- The exact target-coordinate family with the original common-parameter positivity retained explicitly.

This is the same original Sigma of displayed points and Refinement,
indexed by the supplied target transport and genuine transformed input.
The named family keeps its original parameter and endpoints explicit
without unfolding any chart, frame, vector or path cache.
-/
abbrev Image (comparison : Realization.Isometry realization chartInputs matrices changes shifts)
    (targetBank : Bank (CommonParameter.rechart common comparison))
    {first last : Fin faceCount} {word : Word common first last}
    (target : Transport targetBank (Word.rechart comparison word))
    (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) :=
  Σ vertices : List Canonical,
    CoordinateRealization.Refinement common.positive
      ((CommonParameter.rechart common comparison).ray (referenceCorner (owner := owner) first)
        (transform (matrices first).matrix vector) (transform_nonzero (matrices first) vector nonzero))
      ((CommonParameter.rechart common comparison).ray (referenceCorner (owner := owner) last)
        (transform target.map.matrix (transform (matrices first).matrix vector))
        (transform_nonzero target.map (transform (matrices first).matrix vector)
          (transform_nonzero (matrices first) vector nonzero))) vertices

/-- The actual supplied source and target products have the same terminal ray in their inverse-chart coordinates. -/
theorem terminal_rechart
    (comparison : Realization.Isometry realization chartInputs matrices changes shifts)
    (sourceBank : Bank common) (targetBank : Bank (CommonParameter.rechart common comparison))
    {first last : Fin faceCount} {word : Word common first last}
    (source : Transport sourceBank word) (target : Transport targetBank (Word.rechart comparison word))
    (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) :
    (CommonParameter.rechart common comparison).ray (referenceCorner (owner := owner) last)
        (transform target.map.matrix (transform (matrices first).matrix vector))
        (transform_nonzero target.map (transform (matrices first).matrix vector)
          (transform_nonzero (matrices first) vector nonzero)) =
      common.ray (referenceCorner (owner := owner) last) (transform source.map.matrix vector)
        (transform_nonzero source.map vector nonzero) :=
  ((CommonParameter.rechart common comparison).ray_congr rfl
    (rechart_vector comparison sourceBank targetBank source target vector)
    (transform_nonzero target.map (transform (matrices first).matrix vector)
      (transform_nonzero (matrices first) vector nonzero))
    (transform_nonzero (matrices last) (transform source.map.matrix vector)
      (transform_nonzero source.map vector nonzero))).trans
      (common.ray_rechart comparison (referenceCorner (owner := owner) last)
        (transform source.map.matrix vector) (transform_nonzero source.map vector nonzero))

/-- Adopt the same complete coordinate path in the genuinely transformed original charts.

Both actual whole transports and the original chart geometry are retained.
The common-coordinate initial and terminal rays are derived before the
existing endpoint cast is applied to the same supplied refinement. Its
ordered points, independent segment comparisons, complete circuits and
raw cut observations remain the original stored data; no scan is run.
-/
def rechart (comparison : Realization.Isometry realization chartInputs matrices changes shifts)
    (sourceBank : Bank common) (targetBank : Bank (CommonParameter.rechart common comparison))
    {first last : Fin faceCount} {word : Word common first last}
    (source : Transport sourceBank word) (target : Transport targetBank (Word.rechart comparison word))
    (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) (actual : source.Coordinates vector nonzero) :
    Image comparison targetBank (word := word) target vector nonzero :=
  ⟨actual.1, actual.2.cast
    (common.ray_rechart comparison (referenceCorner (owner := owner) first) vector nonzero).symm
    (terminal_rechart comparison sourceBank targetBank source target vector nonzero).symm⟩

/-- The transported cache is exactly the original point bank and the original endpoint-cast refinement. -/
theorem rechart_eq (comparison : Realization.Isometry realization chartInputs matrices changes shifts)
    (sourceBank : Bank common) (targetBank : Bank (CommonParameter.rechart common comparison))
    {first last : Fin faceCount} {word : Word common first last}
    (source : Transport sourceBank word) (target : Transport targetBank (Word.rechart comparison word))
    (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) (actual : source.Coordinates vector nonzero) :
    rechart comparison sourceBank targetBank source target vector nonzero actual =
      (⟨actual.1, actual.2.cast
        (common.ray_rechart comparison (referenceCorner (owner := owner) first) vector nonzero).symm
        (terminal_rechart comparison sourceBank targetBank source target vector nonzero).symm⟩ :
          Image comparison targetBank (word := word) target vector nonzero) :=
  Eq.trans (by rfl) (Eq.refl _)

/-- Exact original refinement-pair equality identifies its stored point bank and both independent scanner readings. -/
private theorem readings_of_eq {positive : 0 < parameter} {first last : Direction parameter}
    {vertices : List Canonical} (refined : CoordinateRealization.Refinement positive first last vertices)
    (adopted : Σ points : List Canonical, CoordinateRealization.Refinement positive first last points)
    (same : adopted = ⟨vertices, refined⟩) :
    adopted.1 = vertices ∧ adopted.2.turn = refined.turn ∧ adopted.2.crossings = refined.crossings := by
  cases same
  exact ⟨rfl, rfl, rfl⟩

/-- A supplied adopted cache reads the same original point bank from its exact constructor equation. -/
theorem rechart_points (comparison : Realization.Isometry realization chartInputs matrices changes shifts)
    (sourceBank : Bank common) (targetBank : Bank (CommonParameter.rechart common comparison))
    {first last : Fin faceCount} {word : Word common first last}
    (source : Transport sourceBank word) (target : Transport targetBank (Word.rechart comparison word))
    (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) (actual : source.Coordinates vector nonzero)
    (adopted : Image comparison targetBank (word := word) target vector nonzero)
    (adopted_eq : adopted = rechart comparison sourceBank targetBank source target vector nonzero actual) :
    adopted.1 = actual.1 := by
  have retained := adopted_eq.trans (rechart_eq comparison sourceBank targetBank source target vector nonzero actual)
  exact (readings_of_eq (positive := common.positive) _ adopted retained).1

/-- A supplied adopted scanner cache retains the full original lift, including every integer circuit. -/
theorem rechart_turn (comparison : Realization.Isometry realization chartInputs matrices changes shifts)
    (sourceBank : Bank common) (targetBank : Bank (CommonParameter.rechart common comparison))
    {first last : Fin faceCount} {word : Word common first last}
    (source : Transport sourceBank word) (target : Transport targetBank (Word.rechart comparison word))
    (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) (actual : source.Coordinates vector nonzero)
    (adopted : Image comparison targetBank (word := word) target vector nonzero)
    (adopted_eq : adopted = rechart comparison sourceBank targetBank source target vector nonzero actual) :
    adopted.2.turn = actual.2.turn := by
  have retained := adopted_eq.trans (rechart_eq comparison sourceBank targetBank source target vector nonzero actual)
  exact (readings_of_eq (positive := common.positive) _ adopted retained).2.1.trans
    (CoordinateRealization.Refinement.turn_cast _ _ actual.2)

/-- A supplied adopted scanner cache keeps its actual half-open cut count in the derived common coordinates. -/
theorem rechart_crossings (comparison : Realization.Isometry realization chartInputs matrices changes shifts)
    (sourceBank : Bank common) (targetBank : Bank (CommonParameter.rechart common comparison))
    {first last : Fin faceCount} {word : Word common first last}
    (source : Transport sourceBank word) (target : Transport targetBank (Word.rechart comparison word))
    (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) (actual : source.Coordinates vector nonzero)
    (adopted : Image comparison targetBank (word := word) target vector nonzero)
    (adopted_eq : adopted = rechart comparison sourceBank targetBank source target vector nonzero actual) :
    adopted.2.crossings = actual.2.crossings := by
  have retained := adopted_eq.trans (rechart_eq comparison sourceBank targetBank source target vector nonzero actual)
  exact (readings_of_eq (positive := common.positive) _ adopted retained).2.2.trans
    (CoordinateRealization.Refinement.crossings_cast _ _ actual.2)

/-- The supplied adopted path preserves raw4 through its true same-axis geometry and exact whole-cache equation.

Both original endpoint phases and every retained cut crossing remain.
No raw or turn reading is an input; the target data are linked only to
this operation's genuine construction from the supplied original path.
-/
theorem rechart_raw (comparison : Realization.Isometry realization chartInputs matrices changes shifts)
    (sourceBank : Bank common) (targetBank : Bank (CommonParameter.rechart common comparison))
    {first last : Fin faceCount} {word : Word common first last}
    (source : Transport sourceBank word) (target : Transport targetBank (Word.rechart comparison word))
    (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) (actual : source.Coordinates vector nonzero)
    (adopted : Image comparison targetBank (word := word) target vector nonzero)
    (adopted_eq : adopted = rechart comparison sourceBank targetBank source target vector nonzero actual) :
    Basic.chainRaw coordinatePolynomial
        (point ((CommonParameter.rechart common comparison).ray (referenceCorner (owner := owner) first)
          (transform (matrices first).matrix vector) (transform_nonzero (matrices first) vector nonzero)))
        adopted.2.points =
      Basic.chainRaw coordinatePolynomial
        (point (common.ray (referenceCorner (owner := owner) first) vector nonzero)) actual.2.points := by
  have initial := congrArg point
    (common.ray_rechart comparison (referenceCorner (owner := owner) first) vector nonzero)
  have points := adopted.2.points_eq.trans
    ((rechart_points comparison sourceBank targetBank source target vector nonzero actual adopted adopted_eq).trans
      actual.2.points_eq.symm)
  exact congrArg₂ (Basic.chainRaw coordinatePolynomial) initial points

/-- Change only an actual input-vector equality in the same retained coordinate path.

The displayed points and original refinement are returned unchanged after
index equality elimination; no scan or endpoint path is constructed.
-/
def castVector {sourceBank : Bank common} {first last : Fin faceCount}
    {word : Word common first last} (retained : Transport sourceBank word)
    {before after : Point Rational} (same : before = after)
    (beforeNonzero : before ≠ ⟨0, 0⟩) (afterNonzero : after ≠ ⟨0, 0⟩)
    (actual : retained.Coordinates before beforeNonzero) : retained.Coordinates after afterNonzero := by
  cases same
  exact actual

/-- Exact input-vector transport preserves the supplied points, complete lift and half-open cut count. -/
theorem castVector_readings {sourceBank : Bank common} {first last : Fin faceCount}
    {word : Word common first last} (retained : Transport sourceBank word)
    {before after : Point Rational} (same : before = after)
    (beforeNonzero : before ≠ ⟨0, 0⟩) (afterNonzero : after ≠ ⟨0, 0⟩)
    (actual : retained.Coordinates before beforeNonzero) :
    (castVector retained same beforeNonzero afterNonzero actual).1 = actual.1 ∧
      (castVector retained same beforeNonzero afterNonzero actual).2.turn = actual.2.turn ∧
      (castVector retained same beforeNonzero afterNonzero actual).2.crossings = actual.2.crossings := by
  cases same
  exact ⟨Eq.trans (by rfl) (Eq.refl _), Eq.trans (by rfl) (Eq.refl _), Eq.trans (by rfl) (Eq.refl _)⟩

end Coordinates

end Transport

open Purelib.Topology.Surface.Triangulation (BoundaryComponents)
open Purelib.Data.Fin.Bijection (Component)

namespace Word

/-- A word's complete scanned displacement is the signed fold of its same original ordered crossing occurrences. -/
theorem displacement_crossings {bank : Bank common} (arcs : bank.Arcs)
    {first last : Fin faceCount} (word : Word common first last) :
    word.displacement arcs = Lifted.sum common.positive
      (fun occurrence => arcs.displacement occurrence.1 occurrence.2) word.crossings := by
  induction word with
  | nil => rfl
  | cons cell reversed tail retained => exact congrArg (Lifted.compose (arcs.displacement cell reversed)) retained

/-- Identical actual ordered signed cells retain the same complete displacement in the same supplied arc bank. -/
theorem displacement_eq_of_crossings {bank : Bank common} (arcs : bank.Arcs)
    {first last otherFirst otherLast : Fin faceCount}
    (left : Word common first last) (right : Word common otherFirst otherLast)
    (same : left.crossings = right.crossings) : left.displacement arcs = right.displacement arcs :=
  (left.displacement_crossings arcs).trans
    ((congrArg (Lifted.sum common.positive (fun occurrence => arcs.displacement occurrence.1 occurrence.2))
      same).trans (right.displacement_crossings arcs).symm)

end Word

namespace Transport

/-- The retained seam-step fold derives its full displacement from the actual ordered row words.

The public original crossing readback supplies occurrence order. Each
crossing reads its same independently scanned arc, including every full
circuit and reverse sign; no endpoint or matrix determines the lift.
-/
theorem chainTo_displacement {Alpha : Type _} (bank : Bank common) (arcs : bank.Arcs)
    (faces : Alpha → Fin faceCount) {Included : Alpha → Prop} (terminalFace : Fin faceCount)
    {first : Alpha} {vertices : List Alpha}
    (path : Purelib.Data.List.Path (Step bank faces) Included first vertices)
    (terminal_eq : faces path.terminal = terminalFace) :
    (chainTo bank faces terminalFace path terminal_eq).1.displacement arcs =
      Lifted.sum common.positive id (path.readSteps (fun row => row.1.displacement arcs)) := by
  let reading := fun occurrence : Fin owner.internalEdges.length × Bool =>
    arcs.displacement occurrence.1 occurrence.2
  let crossings : ∀ {first last}, Step bank faces first last →
      List (Fin owner.internalEdges.length × Bool) := fun row => row.1.crossings
  let sums : ∀ {first last}, Step bank faces first last → Lifted parameter :=
    fun row => Lifted.sum common.positive reading row.1.crossings
  let displacements : ∀ {first last}, Step bank faces first last → Lifted parameter :=
    fun row => row.1.displacement arcs
  have same := path.readSteps_congr sums displacements
    (fun row => (row.1.displacement_crossings arcs).symm)
  have first := (chainTo bank faces terminalFace path terminal_eq).1.displacement_crossings arcs
  have expanded := congrArg (Lifted.sum common.positive reading)
    (chainTo_crossings bank faces terminalFace path terminal_eq)
  have flattened := Lifted.sum_flatten common.positive reading (path.readSteps crossings)
  have mapped := Lifted.sum_map common.positive id (Lifted.sum common.positive reading) (path.readSteps crossings)
  have observed := path.map_readSteps crossings (Lifted.sum common.positive reading)
  exact first.trans (expanded.trans (flattened.trans (mapped.symm.trans
    ((congrArg (Lifted.sum common.positive id) observed).trans
      (congrArg (Lifted.sum common.positive id) same)))))

/-- The same completed seam component derives its full displacement from its actual retained boundary rows. -/
theorem boundaryComponent_displacement (bank : Bank common) (arcs : bank.Arcs)
    (boundary : BoundaryComponents surface) (component : Component boundary.traversal)
    (cut : Fin component.orbit.length)
    (rows : DependentVector (fun cell => BoundaryStep bank cell (surface.nextBoundary cell))) :
    (boundaryComponent bank boundary component cut rows).2.1.displacement arcs =
      Lifted.sum common.positive
        (fun target => (rows.get (boundary.traversal.backward target)).1.displacement arcs)
        (component.orbit.nodesAfter cut) := by
  have actual := (boundaryComponent bank boundary component cut rows).2.1.displacement_crossings arcs
  rewrite [boundaryComponent_crossings, boundaryComponent_path, boundaryPath_crossings,
    Lifted.sum_flatten, Lifted.sum_map] at actual
  exact actual.trans (Lifted.sum_congr common.positive (component.orbit.nodesAfter cut) _ _
    (fun target _member => ((rows.get (boundary.traversal.backward target)).1.displacement_crossings arcs).symm))

end Transport

end Purelib.Geometry.Surfaces.Triangulation.Turning.Seam

namespace Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Word

open Purelib.Topology
open Purelib.Topology.Polygon
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Rat.Fraction (Rational)

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Surface.Triangulation.Gluing owner}
  {orders : VectorData (Surface.Triangulation.LinkOrder owner) vertexCount}
  {inputs : VectorData FaceData faceCount} {surface : Surface.Triangulation.Manifold gluing orders}
  {realization : Realization surface inputs} {parameter : Rational}
  {common : CommonParameter realization.bank parameter} {bank : Bank common}

/-- Transporting the face indices preserves the same signed displacement on the retained original arc bank. -/
theorem cast_displacement (arcs : bank.Arcs) {first last otherFirst otherLast : Fin faceCount}
    (firstSame : first = otherFirst) (lastSame : last = otherLast) (word : Word common first last) :
    (word.cast firstSame lastSame).displacement arcs = word.displacement arcs := by
  cases firstSame
  cases lastSame
  rfl

end Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Word

namespace Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Bank

open Purelib.Topology
open Purelib.Topology.Polygon
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Plane.Point.Vector (transform transform_nonzero)

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Surface.Triangulation.Gluing owner}
  {orders : VectorData (Surface.Triangulation.LinkOrder owner) vertexCount}
  {inputs : VectorData FaceData faceCount} {surface : Surface.Triangulation.Manifold gluing orders}
  {realization : Realization surface inputs} {parameter : Rational}
  {common : CommonParameter realization.bank parameter}

variable (bank : Bank common) (cell : Fin owner.internalEdges.length) (reversed : Bool)
  (source : Gram.Frame (inputs (sourceCorner (surface := surface) cell reversed).face).form
    (common.maps.get (sourceCorner (surface := surface) cell reversed).face) (⟨1, 0⟩ : Point Rational))
  (target : Gram.Frame (inputs (targetCorner (surface := surface) cell reversed).face).form
    (common.maps.get (targetCorner (surface := surface) cell reversed).face) (⟨1, 0⟩ : Point Rational))

/-- Read the actual seam's quadratic-pair factor in two retained first-axis coordinate frames.

The existing seam matrix and target frame act on the original first axis.
The same source frame's cached positive quadrance supplies the scalar
clearing. No frame, transition, source or scanner is reconstructed.
-/
@[expose] def framePhase : Pair Rational parameter :=
  let image := transform target.map.matrix (transform (bank.map cell reversed).matrix (⟨1, 0⟩ : Point Rational))
  Pair.scale source.quadrance⁻¹ (⟨image.x, image.y⟩ : Pair Rational parameter)

/-- The same original seam factor transports the complete coordinate vector between both supplied frames.

The actual isometry and original common-parameter maps derive the full
product law, with the source quadrance cancelled only through its retained
strict positivity. This is a whole-vector statement, not a first-axis or
endpoint-only comparison.
-/
theorem framePhase_value (vector : Point Rational) :
    (⟨(transform target.map.matrix (transform (bank.map cell reversed).matrix vector)).x,
      (transform target.map.matrix (transform (bank.map cell reversed).matrix vector)).y⟩ : Pair Rational parameter) =
      framePhase bank cell reversed source target *
        ⟨(transform source.map.matrix vector).x, (transform source.map.matrix vector).y⟩ := by
  have parameterMap := congrArg Pair.ParameterMap.factor (bank.parameterMap_eq cell reversed)
  have factor : (common.maps.get (sourceCorner (surface := surface) cell reversed).face).factor =
      (common.maps.get (targetCorner (surface := surface) cell reversed).face).factor *
        (bank.isometry cell reversed).factor := by
    change (bank.isometry cell reversed).factor = _ at parameterMap
    rewrite [parameterMap]
    change _ = _ * (_⁻¹ * _)
    rewrite [← Fraction.mul_assoc,
      Fraction.Field.mul_inv_cancel _ (common.maps.get (targetCorner (surface := surface) cell reversed).face).nonzero]
    exact (Fraction.one_mul _).symm
  have original := source.isometry_product target (bank.isometry cell reversed) factor vector
  have first := congrArg Point.x source.axis_readback
  rewrite [source.first_axis_matrix] at first
  change (inputs (sourceCorner (surface := surface) cell reversed).face).form.matrix.a * 1 +
    (inputs (sourceCorner (surface := surface) cell reversed).face).form.matrix.b * 0 = source.quadrance at first
  rewrite [Fraction.Field.mul_one_direct, Fraction.Field.mul_zero_direct] at first
  have quadrance := first.symm.trans (_root_.add_zero _)
  rewrite [← quadrance] at original
  change _ = Pair.scale source.quadrance⁻¹ _ * _
  rewrite [Pair.scale_mul, original, Pair.scale_scale,
    Fraction.Field.inv_mul_cancel _ source.positive.ne', Pair.scale_one]
  rfl

/-- The original seam's retained frame factor is nonzero by the same two actual invertible coordinate maps. -/
theorem framePhase_nonzero : framePhase bank cell reversed source target ≠ 0 := by
  have first : (⟨1, 0⟩ : Point Rational) ≠ ⟨0, 0⟩ := by
    intro zero
    exact (by decide : (1 : Rational) ≠ 0) (congrArg Point.x zero)
  have actual := transform_nonzero target.map _ (transform_nonzero (bank.map cell reversed) _ first)
  intro zero
  have product := framePhase_value bank cell reversed source target (⟨1, 0⟩ : Point Rational)
  rewrite [zero] at product
  have cancelled : (0 : Pair Rational parameter) *
      ⟨(transform source.map.matrix (⟨1, 0⟩ : Point Rational)).x,
        (transform source.map.matrix (⟨1, 0⟩ : Point Rational)).y⟩ = 0 := zero_mul _
  have coordinates := product.trans cancelled
  apply actual
  exact Point.ext (congrArg Pair.re coordinates) (congrArg Pair.im coordinates)

end Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Bank

public section

namespace Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Transport

open Purelib.Topology
open Purelib.Topology.Polygon
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Plane.Point.Vector (transform transform_nonzero)
open Purelib.Geometry.Rational.Plane.Turn (Direction)
open Purelib.Geometry.Rational.Polygon.Turning renaming Realization → CoordinateRealization

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Surface.Triangulation.Gluing owner}
  {orders : VectorData (Surface.Triangulation.LinkOrder owner) vertexCount}
  {inputs : VectorData FaceData faceCount} {surface : Surface.Triangulation.Manifold gluing orders}
  {realization : Realization surface inputs} {parameter : Rational}
  {common : CommonParameter realization.bank parameter} {bank : Bank common}
  {first last : Fin faceCount} {word : Word common first last}
  (retained : Transport bank word)
  (source : Gram.Frame (inputs first).form (common.maps.get first) (⟨1, 0⟩ : Point Rational))
  (target : Gram.Frame (inputs last).form (common.maps.get last) (⟨1, 0⟩ : Point Rational))

/-- Read the retained whole transport's quadratic multiplier in its supplied original endpoint frames.

Only the actual cached matrix and target frame act on the first axis. The
original source frame's retained positive quadrance clears that coordinate;
no crossing product, frame or angular path is reconstructed.
-/
def framePhase : Pair Rational parameter :=
  let image := transform target.map.matrix (transform retained.map.matrix (⟨1, 0⟩ : Point Rational))
  Pair.scale source.quadrance⁻¹ (⟨image.x, image.y⟩ : Pair Rational parameter)

/-- The same retained whole transport multiplies every original coordinate vector by its computed frame factor.

The actual isometry and common-parameter readback derive the complete
vector identity. The supplied source and target frame caches remain the
operands, including their original metric and endpoint chart owners.
-/
theorem framePhase_value (vector : Point Rational) :
    (⟨(transform target.map.matrix (transform retained.map.matrix vector)).x,
      (transform target.map.matrix (transform retained.map.matrix vector)).y⟩ : Pair Rational parameter) =
      retained.framePhase source target *
        ⟨(transform source.map.matrix vector).x, (transform source.map.matrix vector).y⟩ := by
  have parameterMap := congrArg Pair.ParameterMap.factor retained.parameterMap_eq
  have factor : (common.maps.get first).factor =
      (common.maps.get last).factor * retained.isometry.factor := by
    change retained.isometry.factor = _ at parameterMap
    rewrite [parameterMap]
    change _ = _ * (_⁻¹ * _)
    rewrite [← Fraction.mul_assoc, Fraction.Field.mul_inv_cancel _ (common.maps.get last).nonzero]
    exact (Fraction.one_mul _).symm
  have original := source.isometry_product target retained.isometry factor vector
  have firstAxis := congrArg Point.x source.axis_readback
  rewrite [source.first_axis_matrix] at firstAxis
  change (inputs first).form.matrix.a * 1 + (inputs first).form.matrix.b * 0 = source.quadrance at firstAxis
  rewrite [Fraction.Field.mul_one_direct, Fraction.Field.mul_zero_direct] at firstAxis
  have quadrance := firstAxis.symm.trans (_root_.add_zero _)
  rewrite [← quadrance] at original
  change _ = Pair.scale source.quadrance⁻¹ _ * _
  rewrite [Pair.scale_mul, original, Pair.scale_scale,
    Fraction.Field.inv_mul_cancel _ source.positive.ne', Pair.scale_one]
  rfl

/-- Both actual invertible endpoint maps exclude a zero whole-transport frame factor. -/
theorem framePhase_nonzero : retained.framePhase source target ≠ 0 := by
  have firstAxis : (⟨1, 0⟩ : Point Rational) ≠ ⟨0, 0⟩ := by
    intro zero
    exact (by decide : (1 : Rational) ≠ 0) (congrArg Point.x zero)
  have actual := transform_nonzero target.map _ (transform_nonzero retained.map _ firstAxis)
  intro zero
  have product := retained.framePhase_value source target (⟨1, 0⟩ : Point Rational)
  rewrite [zero] at product
  have cancelled : (0 : Pair Rational parameter) *
      ⟨(transform source.map.matrix (⟨1, 0⟩ : Point Rational)).x,
        (transform source.map.matrix (⟨1, 0⟩ : Point Rational)).y⟩ = 0 := zero_mul _
  have coordinates := product.trans cancelled
  exact actual (Point.ext (congrArg Pair.re coordinates) (congrArg Pair.im coordinates))

section Closed

variable {face : Fin faceCount} {loop : Word common face face}
  (retained : Transport bank loop)
  (frame : Gram.Frame (inputs face).form (common.maps.get face) (⟨1, 0⟩ : Point Rational))

/-- A closed original transport has unit quadratic norm in the same supplied original frame.

The actual endpoint isometry preserves the first axis quadrance. The
retained frame pairing and positive source quadrance derive the unit norm;
no endpoint phase or winding equality is used.
-/
theorem framePhase_norm : (retained.framePhase frame frame).norm = 1 := by
  let axis : Point Rational := ⟨1, 0⟩
  let moved := transform retained.map.matrix axis
  let image := transform frame.map.matrix moved
  have observed := frame.pairing moved moved
  change (⟨image.x, image.y⟩ : Pair Rational parameter).norm =
    frame.quadrance * (inputs face).form.quadrance moved at observed
  have metric := retained.isometry.pairing axis axis
  change (inputs face).form.quadrance moved = (inputs face).form.quadrance axis at metric
  have normImage := observed.trans
    ((congrArg (fun value : Rational => frame.quadrance * value) metric).trans
      (congrArg (fun value : Rational => frame.quadrance * value) frame.quadrance_eq.symm))
  change (Pair.scale frame.quadrance⁻¹ (⟨image.x, image.y⟩ : Pair Rational parameter)).norm = 1
  rewrite [Pair.norm_scale, normImage]
  calc
    frame.quadrance⁻¹ * frame.quadrance⁻¹ * (frame.quadrance * frame.quadrance) =
        frame.quadrance⁻¹ * ((frame.quadrance⁻¹ * frame.quadrance) * frame.quadrance) :=
      (Fraction.mul_assoc _ _ _).trans
        (congrArg (fun value : Rational => frame.quadrance⁻¹ * value) (Fraction.mul_assoc _ _ _).symm)
    _ = 1 := by
      rewrite [Fraction.Field.inv_mul_cancel _ frame.positive.ne', Fraction.one_mul]
      exact Fraction.Field.inv_mul_cancel _ frame.positive.ne'

/-- The retained whole physical multiplier reads the same original closed word's independently scanned direction.

The actual reference edge has nonzero frame coordinates. The complete
vector product and original coordinate refinement identify the direction;
the scanner's winding and endpoint cut data remain in its original lift.
-/
theorem framePhase_direction (arcs : bank.Arcs) :
    Direction.ofPair (retained.framePhase frame frame) (retained.framePhase_nonzero frame frame) =
      (loop.displacement arcs).direction := by
  let corner := referenceCorner (owner := owner) face
  let axis := (realization.face face).triangle.edgeVectorAt corner.position
  have axisNonzero := (realization.face face).triangle.edgeVectorAt_nonzero corner.position
  let moved := transform retained.map.matrix axis
  have movedNonzero := transform_nonzero retained.map axis axisNonzero
  let before := transform frame.map.matrix axis
  let after := transform frame.map.matrix moved
  let original : Pair Rational parameter := ⟨before.x, before.y⟩
  let final : Pair Rational parameter := ⟨after.x, after.y⟩
  have originalNonzero : original ≠ 0 := by
    intro zero
    exact transform_nonzero frame.map axis axisNonzero
      (Point.ext (congrArg Pair.re zero) (congrArg Pair.im zero))
  have originalPositive := Pair.norm_pos common.positive original originalNonzero
  have coordinates : final = retained.framePhase frame frame * original :=
    retained.framePhase_value frame frame axis
  have relative := frame.direction_coordinates (realization.face face).positive axis moved axisNonzero movedNonzero
  change common.ray corner moved movedNonzero =
    Direction.ofPair (original.conjugate * final) _ at relative
  have product : original.conjugate * final =
      Pair.scale original.norm (retained.framePhase frame frame) := by
    rewrite [coordinates]
    calc
      original.conjugate * (retained.framePhase frame frame * original) =
          (original * original.conjugate) * retained.framePhase frame frame := by
        exact (mul_comm _ _).trans ((mul_assoc _ _ _).trans (mul_comm _ _))
      _ = Pair.scalar original.norm * retained.framePhase frame frame :=
        congrArg (fun value => value * retained.framePhase frame frame) (Pair.product_conjugate original)
      _ = Pair.scale original.norm (retained.framePhase frame frame) := by
        apply Pair.ext
        · change original.norm * _ - parameter * 0 * _ = original.norm * _
          rewrite [Fraction.Field.mul_zero_direct, Fraction.Field.zero_mul_direct]
          change original.norm * _ + -0 = original.norm * _
          rewrite [neg_zero]
          exact _root_.add_zero _
        · change original.norm * _ + 0 * _ = original.norm * _
          rewrite [Fraction.Field.zero_mul_direct]
          exact _root_.add_zero _
  have normalized := (Direction.ofPair_eq_iff (retained.framePhase frame frame)
    (original.conjugate * final) (retained.framePhase_nonzero frame frame)
    (frame.turn_coordinates_nonzero (realization.face face).positive axis moved axisNonzero movedNonzero)).mpr
    ⟨original.norm, originalPositive, product⟩
  have branch := (retained.coordinates arcs axis axisNonzero).2.terminal_direction
  have initial : common.ray (referenceCorner (owner := owner) face) axis axisNonzero = Direction.one :=
    common.ray_self corner
  rewrite [retained.coordinates_turn arcs axis axisNonzero, initial, Direction.one_multiply] at branch
  exact (relative.trans normalized.symm).symm.trans branch

end Closed

/-- Concatenated cached transports multiply their physical phases in the same supplied middle frame.

The actual retained matrix products act successively on the original input.
The common intermediate frame is used on both sides of the full-vector
readback; no word, matrix product, frame or scanner is reconstructed.
-/
theorem framePhase_append {finish : Fin faceCount} {next : Word common last finish}
    (continued : Transport bank next)
    (finalFrame : Gram.Frame (inputs finish).form (common.maps.get finish) (⟨1, 0⟩ : Point Rational)) :
    (retained.append bank continued).framePhase source finalFrame =
      continued.framePhase target finalFrame * retained.framePhase source target := by
  let axis : Point Rational := ⟨1, 0⟩
  let vector := transform source.map.inverse.matrix axis
  have initial : (⟨(transform source.map.matrix vector).x,
      (transform source.map.matrix vector).y⟩ : Pair Rational parameter) = 1 :=
    congrArg (fun point : Point Rational => (⟨point.x, point.y⟩ : Pair Rational parameter))
      (Point.Vector.transform_after_inverse source.map axis)
  have first := retained.framePhase_value source target vector
  have second := continued.framePhase_value target finalFrame (transform retained.map.matrix vector)
  rewrite [first, initial, mul_one] at second
  have whole := (retained.append bank continued).framePhase_value source finalFrame vector
  rewrite [initial, mul_one] at whole
  have physical : transform (retained.append bank continued).map.matrix vector =
      transform continued.map.matrix (transform retained.map.matrix vector) :=
    Point.Vector.transform_mul continued.map.matrix retained.map.matrix vector
  exact whole.symm.trans ((congrArg (fun point : Point Rational =>
    (⟨(transform finalFrame.map.matrix point).x,
      (transform finalFrame.map.matrix point).y⟩ : Pair Rational parameter)) physical).trans second)

/-- The actual retained inverse map cancels the whole multiplier in its original endpoint frames. -/
private theorem reverse_product :
    (retained.reverse bank).framePhase target source * retained.framePhase source target = 1 := by
  let axis : Point Rational := ⟨1, 0⟩
  let vector := transform source.map.inverse.matrix axis
  have initial : (⟨(transform source.map.matrix vector).x,
      (transform source.map.matrix vector).y⟩ : Pair Rational parameter) = 1 :=
    congrArg (fun point : Point Rational => (⟨point.x, point.y⟩ : Pair Rational parameter))
      (Point.Vector.transform_after_inverse source.map axis)
  have forward := retained.framePhase_value source target vector
  rewrite [initial, mul_one] at forward
  have backward := (retained.reverse bank).framePhase_value target source
    (transform retained.map.matrix vector)
  rewrite [forward] at backward
  have physical : transform (retained.reverse bank).map.matrix (transform retained.map.matrix vector) = vector :=
    Point.Vector.transform_inverse_after retained.map vector
  have recovered := (congrArg (fun point : Point Rational =>
    (⟨(transform source.map.matrix point).x,
      (transform source.map.matrix point).y⟩ : Pair Rational parameter)) physical).trans initial
  exact backward.symm.trans recovered

/-- Reversing the cached transport gives the explicit quadratic inverse in the swapped supplied frames.

The original inverse matrix cancels the actual forward map on every input.
Positive common parameter and the retained nonzero phase justify its
quadratic norm inverse; endpoint phase does not determine a winding.
-/
theorem framePhase_reverse :
    (retained.reverse bank).framePhase target source = (retained.framePhase source target).inverse := by
  let phase := retained.framePhase source target
  let backward := (retained.reverse bank).framePhase target source
  have normNonzero := (Pair.norm_pos common.positive phase
    (retained.framePhase_nonzero source target)).ne'
  have cancelled : backward * phase = 1 := reverse_product retained source target
  calc
    backward = backward * (phase * phase.inverse) := by
      rewrite [Pair.mul_inverse phase normNonzero, mul_one]
      rfl
    _ = (backward * phase) * phase.inverse := (mul_assoc _ _ _).symm
    _ = phase.inverse := by
      rewrite [cancelled, one_mul]
      rfl

end Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Transport

end
