module

public import Purelib.Geometry.Triangles.Metric.Lifted
public import Purelib.Geometry.Plane.Metric.Similarity
public import Purelib.Geometry.Plane.Point.Affine
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Algebra.Group.Negation
import Purelib.Tactic.Ring

/-!
# Similarities of original retained metric triangles

Translation keeps the exact original vector and turn caches. Common positive
scaling acts through one retained scalar-identity matrix and scalar-square
cache, preserving canonical directions and positive lifted corner turns.
-/

public section

namespace Purelib.Geometry.Triangles.Metric

open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Plane.Point.Vector (displacement transform)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)
open Purelib.Geometry.Plane.Point.Affine (translationPoint)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.Geometry.Rational.Plane.Turn (Direction Lifted)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order.Arithmetic (mul_pos_direct)
open Purelib.Algebra.Quadratic (Pair)

attribute [local instance high] Purelib.Algebra.Group.Negation.subNegZeroMonoid

variable {form : Gram Rational} {a b c : Point Rational}

namespace Corner

/-- Adopt an original corner's exact caches under supplied equalities of its actual source and target vertices. -/
@[expose] def reindex (value : Corner form a b c) (base first second : Point Rational)
    (base_eq : base = a) (first_eq : first = b) (second_eq : second = c) : Corner form base first second :=
  { left := value.left
    left_eq := value.left_eq.trans (congrArg₂ displacement base_eq first_eq).symm
    right := value.right
    right_eq := value.right_eq.trans (congrArg₂ displacement base_eq second_eq).symm
    turn := value.turn
    turn_eq := value.turn_eq
    oriented := value.oriented }

/-- Translate the original vertices while adopting the exact original vector and corner-pair caches. -/
@[expose] def translate (value : Corner form a b c) (shift : Point Rational) :
    Corner form (translationPoint shift.x shift.y a) (translationPoint shift.x shift.y b)
      (translationPoint shift.x shift.y c) :=
  { left := value.left
    left_eq := value.left_eq.trans (Point.Vector.displacement_translate a b shift).symm
    right := value.right
    right_eq := value.right_eq.trans (Point.Vector.displacement_translate a c shift).symm
    turn := value.turn
    turn_eq := value.turn_eq
    oriented := value.oriented }

/-- Translation retains both original cached vectors literally. -/
theorem translate_vectors (value : Corner form a b c) (shift : Point Rational) :
    (value.translate shift).left = value.left ∧ (value.translate shift).right = value.right := ⟨rfl, rfl⟩

/-- Translation retains the original actual cached metric corner pair literally. -/
theorem translate_turn (value : Corner form a b c) (shift : Point Rational) :
    (value.translate shift).turn = value.turn := rfl

/-- Translation retains the canonical direction of the same original cached pair. -/
theorem translate_direction (value : Corner form a b c) (shift : Point Rational) :
    (value.translate shift).direction = value.direction := rfl

/-- Translation retains the actual original positive lifted corner with its same Gram parameter. -/
theorem translate_lifted (positive : form.Positive) (value : Corner form a b c) (shift : Point Rational) :
    (value.translate shift).lifted positive = value.lifted positive := rfl

/-- Adopt a retained common-scaling matrix and scalar-square cache for one original corner.

The actual target vectors use that supplied matrix. The target pair uses the
supplied scalar-square cache and same original turn; its strict orientation
is derived from the positive square and original corner orientation.
-/
@[expose] def ofScaleMap (factor : Rational) (map : Matrix2 Rational)
    (map_eq : map = Matrix2.scalarScale factor Matrix2.identity) (square : Rational)
    (square_eq : square = factor * factor) (squarePositive : 0 < square) (value : Corner form a b c) :
    Corner form (transform map a) (transform map b) (transform map c) :=
  let left := transform map value.left
  let right := transform map value.right
  let turn := Pair.scale square value.turn
  { left
    left_eq := (congrArg (transform map) value.left_eq).trans (Point.Vector.transform_displacement map a b).symm
    right
    right_eq := (congrArg (transform map) value.right_eq).trans (Point.Vector.transform_displacement map a c).symm
    turn
    turn_eq := by
      have scaled := form.turn_scaled factor value.left value.right
      cases map_eq
      exact (congrArg (Pair.scale square) value.turn_eq).trans
        ((congrArg (fun coefficient => Pair.scale coefficient (form.turn value.left value.right)) square_eq).trans
          scaled.symm)
    oriented := mul_pos_direct squarePositive value.oriented }

/-- Compute the common scalar-identity matrix and its positive scalar square once for an original corner. -/
@[expose] def scaled (factor : Rational) (positive : 0 < factor) (value : Corner form a b c) :
    Corner form (transform (Matrix2.scalarScale factor Matrix2.identity) a)
      (transform (Matrix2.scalarScale factor Matrix2.identity) b)
        (transform (Matrix2.scalarScale factor Matrix2.identity) c) :=
  let map := Matrix2.scalarScale factor Matrix2.identity
  let square := factor * factor
  ofScaleMap factor map rfl square rfl
    (mul_pos_direct positive positive) value

/-- An adopted common scale applies the supplied scalar-square factor to the same original cached turn. -/
theorem ofScaleMap_turn (factor : Rational) (map : Matrix2 Rational)
    (map_eq : map = Matrix2.scalarScale factor Matrix2.identity) (square : Rational)
    (square_eq : square = factor * factor) (squarePositive : 0 < square) (value : Corner form a b c) :
    (ofScaleMap factor map map_eq square square_eq squarePositive value).turn = Pair.scale square value.turn := rfl

/-- Positive common scaling preserves the canonical normalized direction of the original actual corner. -/
theorem ofScaleMap_direction (factor : Rational) (map : Matrix2 Rational)
    (map_eq : map = Matrix2.scalarScale factor Matrix2.identity) (square : Rational)
    (square_eq : square = factor * factor) (squarePositive : 0 < square) (value : Corner form a b c) :
    (ofScaleMap factor map map_eq square square_eq squarePositive value).direction = value.direction :=
  Direction.ofPair_scale square squarePositive value.turn value.turn_ne_zero

/-- Positive common scaling preserves the actual original lifted corner and its original complete-turn branch. -/
theorem ofScaleMap_lifted (positive : form.Positive) (factor : Rational) (map : Matrix2 Rational)
    (map_eq : map = Matrix2.scalarScale factor Matrix2.identity) (square : Rational)
    (square_eq : square = factor * factor) (squarePositive : 0 < square) (value : Corner form a b c) :
    (ofScaleMap factor map map_eq square square_eq squarePositive value).lifted positive = value.lifted positive :=
  Lifted.ext (ofScaleMap_direction factor map map_eq square square_eq squarePositive value) rfl

/-- The named positive-scaling constructor preserves the actual original normalized corner direction. -/
theorem scaled_direction (factor : Rational) (positive : 0 < factor) (value : Corner form a b c) :
    (value.scaled factor positive).direction = value.direction :=
  ofScaleMap_direction factor _ rfl _ rfl
    (mul_pos_direct positive positive) value

/-- The named positive-scaling constructor preserves the actual original positive lifted corner. -/
theorem scaled_lifted (positive : form.Positive) (factor : Rational) (factorPositive : 0 < factor)
    (value : Corner form a b c) : (value.scaled factor factorPositive).lifted positive = value.lifted positive :=
  ofScaleMap_lifted positive factor _ rfl _ rfl
    (mul_pos_direct factorPositive factorPositive) value

end Corner

namespace Dissection

/-- Adopt all original triangle caches under exact supplied equalities of its three actual vertices. -/
@[expose] def reindex (value : Dissection form a b c) (first second third : Point Rational)
    (first_eq : first = a) (second_eq : second = b) (third_eq : third = c) : Dissection form first second third :=
  ⟨value.first.reindex first second third first_eq second_eq third_eq,
    value.second.reindex second third first second_eq third_eq first_eq,
    value.third.reindex third first second third_eq first_eq second_eq, value.partition⟩

/-- Exact vertex reindexing reads the same original outgoing-edge cache. -/
theorem reindex_edgeVectorAt (value : Dissection form a b c) (first second third : Point Rational)
    (first_eq : first = a) (second_eq : second = b) (third_eq : third = c) (position : Fin 3) :
    (value.reindex first second third first_eq second_eq third_eq).edgeVectorAt position =
      value.edgeVectorAt position := rfl

/-- Exact vertex reindexing reads the same original normalized corner direction. -/
theorem reindex_directionAt (value : Dissection form a b c) (first second third : Point Rational)
    (first_eq : first = a) (second_eq : second = b) (third_eq : third = c) (position : Fin 3) :
    (value.reindex first second third first_eq second_eq third_eq).directionAt position =
      value.directionAt position := rfl

/-- Translate the original triangle while adopting its exact corner caches and existing half-open partition. -/
@[expose] def translate (value : Dissection form a b c) (shift : Point Rational) :
    Dissection form (translationPoint shift.x shift.y a) (translationPoint shift.x shift.y b)
      (translationPoint shift.x shift.y c) :=
  ⟨value.first.translate shift, value.second.translate shift, value.third.translate shift, value.partition⟩

/-- Translating the original triangle preserves its actual positive lifted corner sum. -/
theorem translate_liftedSum (positive : form.Positive) (value : Dissection form a b c) (shift : Point Rational) :
    (value.translate shift).liftedSum positive = value.liftedSum positive := rfl

/-- Translation retains the original selected outgoing-edge cache. -/
theorem translate_edgeVectorAt (value : Dissection form a b c) (shift : Point Rational) (position : Fin 3) :
    (value.translate shift).edgeVectorAt position = value.edgeVectorAt position := rfl

/-- Translation retains the original selected normalized corner direction. -/
theorem translate_directionAt (value : Dissection form a b c) (shift : Point Rational) (position : Fin 3) :
    (value.translate shift).directionAt position = value.directionAt position := rfl

/-- Adopt one retained scaling matrix and scalar square for all original corners and derive the target partition. -/
@[expose] def ofScaleMap (positive : form.Positive) (factor : Rational) (map : Matrix2 Rational)
    (map_eq : map = Matrix2.scalarScale factor Matrix2.identity) (square : Rational)
    (square_eq : square = factor * factor) (squarePositive : 0 < square) (value : Dissection form a b c) :
    Dissection form (transform map a) (transform map b) (transform map c) :=
  let first := value.first.ofScaleMap factor map map_eq square square_eq squarePositive
  let second := value.second.ofScaleMap factor map map_eq square square_eq squarePositive
  let third := value.third.ofScaleMap factor map map_eq square square_eq squarePositive
  { first, second, third
    partition := by
      have orientation := first.oriented
      rewrite [first.turn_readback] at orientation
      change 0 < positionDeterminant (displacement (transform map a) (transform map b))
        (displacement (transform map a) (transform map c)) at orientation
      intro vector
      rewrite [first.left_eq, first.right_eq, second.left_eq, second.right_eq, third.left_eq, third.right_eq]
      exact corner_partition form positive _ _ _ vector orientation }

/-- Compute the common matrix and its positive square once, then adopt them for all three original triangle corners. -/
@[expose] def scaled (positive : form.Positive) (factor : Rational) (factorPositive : 0 < factor)
    (value : Dissection form a b c) :
    Dissection form (transform (Matrix2.scalarScale factor Matrix2.identity) a)
      (transform (Matrix2.scalarScale factor Matrix2.identity) b)
        (transform (Matrix2.scalarScale factor Matrix2.identity) c) :=
  let map := Matrix2.scalarScale factor Matrix2.identity
  let square := factor * factor
  ofScaleMap positive factor map rfl square rfl
    (mul_pos_direct factorPositive factorPositive) value

/-- Positive common scaling preserves the same original actual lifted triangle sum. -/
theorem ofScaleMap_liftedSum (positive : form.Positive) (factor : Rational) (map : Matrix2 Rational)
    (map_eq : map = Matrix2.scalarScale factor Matrix2.identity) (square : Rational)
    (square_eq : square = factor * factor) (squarePositive : 0 < square) (value : Dissection form a b c) :
    (ofScaleMap positive factor map map_eq square square_eq squarePositive value).liftedSum positive =
      value.liftedSum positive := by
  unfold liftedSum
  change Lifted.compose
      (Lifted.compose ((value.first.ofScaleMap factor map map_eq square square_eq squarePositive).lifted positive)
        ((value.second.ofScaleMap factor map map_eq square square_eq squarePositive).lifted positive))
      ((value.third.ofScaleMap factor map map_eq square square_eq squarePositive).lifted positive) = _
  rewrite [Corner.ofScaleMap_lifted positive factor map map_eq square square_eq squarePositive value.first,
    Corner.ofScaleMap_lifted positive factor map map_eq square square_eq squarePositive value.second,
    Corner.ofScaleMap_lifted positive factor map map_eq square square_eq squarePositive value.third]
  rfl

/-- The named positive-scaling constructor preserves the actual original lifted triangle sum. -/
theorem scaled_liftedSum (positive : form.Positive) (factor : Rational) (factorPositive : 0 < factor)
    (value : Dissection form a b c) : (value.scaled positive factor factorPositive).liftedSum positive =
      value.liftedSum positive :=
  ofScaleMap_liftedSum positive factor _ rfl _ rfl
    (mul_pos_direct factorPositive factorPositive) value

end Dissection

end Purelib.Geometry.Triangles.Metric
