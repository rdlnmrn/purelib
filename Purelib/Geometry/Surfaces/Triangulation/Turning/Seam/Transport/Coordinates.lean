module

public import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Angular
import Purelib.Geometry.Plane.Point.Vector.Matrix

/-!
# Coordinates adopting original retained transport products

Coordinate joins consume the supplied original source, target and product
Transport caches. Vector entry production never rebuilds their products or
inverses. Their original word equalities prove the exact endpoint relations.
-/

public section

namespace Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Transport

open Purelib.Topology
open Purelib.Topology.Polygon
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point.Vector (transform transform_nonzero)
open Purelib.Geometry.Rational.Plane.Turn (Lifted)
open Purelib.Geometry.Rational.Polygon.Turning renaming Realization → CoordinateRealization
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Surface.Triangulation.Gluing owner}
  {orders : VectorData (Surface.Triangulation.LinkOrder owner) vertexCount}
  {inputs : VectorData FaceData faceCount} {surface : Surface.Triangulation.Manifold gluing orders}
  {realization : Realization surface inputs} {parameter : Rational}
  {common : CommonParameter realization.bank parameter} {bank : Bank common}

/-- Supplied original concatenation caches have the exact product of the same retained original child matrices. -/
theorem join_matrix {first middle last : Fin faceCount} {left : Word common first middle}
    {right : Word common middle last} (source : Transport bank left) (target : Transport bank right)
    (joined : Transport bank (left.append right)) :
    joined.map.matrix = Matrix2.mul target.map.matrix source.map.matrix :=
  congrArg Matrix2.Invertible.matrix
    (joined.map_eq.trans (source.append bank target).map_eq.symm)

/-- Join supplied coordinates using the actual child and whole-product caches without constructing another product. -/
@[expose] def joinCoordinates {first middle last : Fin faceCount} {left : Word common first middle}
    {right : Word common middle last} (source : Transport bank left) (target : Transport bank right)
    (joined : Transport bank (left.append right)) (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩)
    (front : source.Coordinates vector nonzero)
    (back : target.Coordinates (transform source.map.matrix vector) (transform_nonzero source.map vector nonzero)) :
    joined.Coordinates vector nonzero :=
  let expanded := (congrArg (fun matrix => transform matrix vector) (join_matrix source target joined)).trans
    (Point.Vector.transform_mul target.map.matrix source.map.matrix vector)
  let terminal := common.ray_congr (first := referenceCorner (owner := owner) last)
    (last := referenceCorner (owner := owner) last) rfl expanded.symm
    (transform_nonzero target.map (transform source.map.matrix vector) (transform_nonzero source.map vector nonzero))
    (transform_nonzero joined.map vector nonzero)
  ⟨_, (front.2.append back.2).cast rfl terminal⟩

/-- The joined original coordinate scanners compose both actual supplied original displacements. -/
theorem joinCoordinates_turn {first middle last : Fin faceCount} {left : Word common first middle}
    {right : Word common middle last} (source : Transport bank left) (target : Transport bank right)
    (joined : Transport bank (left.append right)) (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩)
    (front : source.Coordinates vector nonzero)
    (back : target.Coordinates (transform source.map.matrix vector) (transform_nonzero source.map vector nonzero)) :
    (joinCoordinates source target joined vector nonzero front back).2.turn =
      Lifted.compose front.2.turn back.2.turn := by
  dsimp only [joinCoordinates]
  let expanded := (congrArg (fun matrix => transform matrix vector) (join_matrix source target joined)).trans
    (Point.Vector.transform_mul target.map.matrix source.map.matrix vector)
  let terminal := common.ray_congr (first := referenceCorner (owner := owner) last)
    (last := referenceCorner (owner := owner) last) rfl expanded.symm
    (transform_nonzero target.map (transform source.map.matrix vector) (transform_nonzero source.map vector nonzero))
    (transform_nonzero joined.map vector nonzero)
  exact (CoordinateRealization.Refinement.turn_cast rfl terminal (front.2.append back.2)).trans
      (CoordinateRealization.Refinement.turn_append front.2 back.2)

/-- Supplied original reverse-word caches retain the inverse of the same original forward transport map. -/
theorem reverse_map {first last : Fin faceCount} {word : Word common first last}
    (source : Transport bank word) (target : Transport bank word.reverse) : target.map = source.map.inverse :=
  target.map_eq.trans ((word.matrix_reverse bank).trans (congrArg Matrix2.Invertible.inverse source.map_eq.symm))

/-- Reverse supplied coordinates at the actual retained reverse cache's image, reusing both original map caches. -/
@[expose] def reverseCoordinates {first last : Fin faceCount} {word : Word common first last}
    (source : Transport bank word) (target : Transport bank word.reverse)
    (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩)
    (front : source.Coordinates (transform target.map.matrix vector) (transform_nonzero target.map vector nonzero)) :
    target.Coordinates vector nonzero :=
  let recovered := (congrArg (fun map : Matrix2.Invertible Rational =>
    transform source.map.matrix (transform map.matrix vector)) (reverse_map source target)).trans
    (Point.Vector.transform_after_inverse source.map vector)
  let terminal := common.ray_congr (first := referenceCorner (owner := owner) last)
    (last := referenceCorner (owner := owner) last) rfl recovered
    (transform_nonzero source.map (transform target.map.matrix vector) (transform_nonzero target.map vector nonzero))
    nonzero
  ⟨_, front.2.reverse.cast terminal rfl⟩

/-- The actual reversed coordinate scanner reads the inverse supplied original displacement. -/
theorem reverseCoordinates_turn {first last : Fin faceCount} {word : Word common first last}
    (source : Transport bank word) (target : Transport bank word.reverse)
    (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩)
    (front : source.Coordinates (transform target.map.matrix vector) (transform_nonzero target.map vector nonzero)) :
    (reverseCoordinates source target vector nonzero front).2.turn = front.2.turn.inverse := by
  dsimp only [reverseCoordinates]
  let recovered := (congrArg (fun map : Matrix2.Invertible Rational =>
    transform source.map.matrix (transform map.matrix vector)) (reverse_map source target)).trans
    (Point.Vector.transform_after_inverse source.map vector)
  let terminal := common.ray_congr (first := referenceCorner (owner := owner) last)
    (last := referenceCorner (owner := owner) last) rfl recovered
    (transform_nonzero source.map (transform target.map.matrix vector) (transform_nonzero target.map vector nonzero))
    nonzero
  exact (CoordinateRealization.Refinement.turn_cast terminal rfl front.2.reverse).trans
      (CoordinateRealization.Refinement.turn_reverse front.2)

/-- The actual empty coordinate word adopts the same supplied original empty-word transport cache. -/
@[expose] def emptyCoordinates (base : Fin faceCount) (target : Transport bank (.nil base))
    (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) : target.Coordinates vector nonzero :=
  let ray := common.ray (referenceCorner (owner := owner) base) vector nonzero
  let recovered := (congrArg (fun map : Matrix2.Invertible Rational => transform map.matrix vector) target.map_eq).trans
    (Point.Vector.transform_identity vector)
  let terminal := common.ray_congr (first := referenceCorner (owner := owner) base)
    (last := referenceCorner (owner := owner) base) rfl recovered.symm nonzero
    (transform_nonzero target.map vector nonzero)
  ⟨[], (CoordinateRealization.Refinement.empty ray).cast rfl terminal⟩

/-- The actual empty boundary scanner retains its independently computed zero displacement. -/
theorem emptyCoordinates_turn (base : Fin faceCount) (target : Transport bank (.nil base))
    (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) :
    (emptyCoordinates base target vector nonzero).2.turn = Lifted.zero common.positive := by
  dsimp only [emptyCoordinates]
  let ray := common.ray (referenceCorner (owner := owner) base) vector nonzero
  let recovered := (congrArg (fun map : Matrix2.Invertible Rational => transform map.matrix vector) target.map_eq).trans
    (Point.Vector.transform_identity vector)
  let terminal := common.ray_congr (first := referenceCorner (owner := owner) base)
    (last := referenceCorner (owner := owner) base) rfl recovered.symm nonzero
    (transform_nonzero target.map vector nonzero)
  exact CoordinateRealization.Refinement.turn_cast rfl terminal (CoordinateRealization.Refinement.empty ray)

/-- Return along the literal original coordinate reversal using the same supplied actual reverse transport cache. -/
@[expose] def returnCoordinates {first last : Fin faceCount} {word : Word common first last}
    (source : Transport bank word) (target : Transport bank word.reverse)
    (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) (front : source.Coordinates vector nonzero) :
    target.Coordinates (transform source.map.matrix vector) (transform_nonzero source.map vector nonzero) :=
  let recovered := (congrArg (fun map : Matrix2.Invertible Rational =>
    transform map.matrix (transform source.map.matrix vector)) (reverse_map source target)).trans
    (Point.Vector.transform_inverse_after source.map vector)
  let terminal := common.ray_congr (first := referenceCorner (owner := owner) first)
    (last := referenceCorner (owner := owner) first) rfl recovered.symm nonzero
    (transform_nonzero target.map (transform source.map.matrix vector) (transform_nonzero source.map vector nonzero))
  ⟨_, front.2.reverse.cast rfl terminal⟩

/-- The literal actual return scanner reads the inverse of its same original supplied forward displacement. -/
theorem returnCoordinates_turn {first last : Fin faceCount} {word : Word common first last}
    (source : Transport bank word) (target : Transport bank word.reverse)
    (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) (front : source.Coordinates vector nonzero) :
    (returnCoordinates source target vector nonzero front).2.turn = front.2.turn.inverse := by
  dsimp only [returnCoordinates]
  let recovered := (congrArg (fun map : Matrix2.Invertible Rational =>
    transform map.matrix (transform source.map.matrix vector)) (reverse_map source target)).trans
    (Point.Vector.transform_inverse_after source.map vector)
  let terminal := common.ray_congr (first := referenceCorner (owner := owner) first)
    (last := referenceCorner (owner := owner) first) rfl recovered.symm nonzero
    (transform_nonzero target.map (transform source.map.matrix vector) (transform_nonzero source.map vector nonzero))
  exact (CoordinateRealization.Refinement.turn_cast rfl terminal front.2.reverse).trans
      (CoordinateRealization.Refinement.turn_reverse front.2)

end Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Transport
