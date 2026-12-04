module

import Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement
import Purelib.Data.Rat.Fraction.Basic
import Purelib.Data.Gaussian.Basic
import Purelib.Geometry.Rational.Plane.Turn.Direction

/-!
# Positions of supplied-point refinement joins

An ordinary importing client can select either original child occurrence and
transport it across endpoint equalities without rebuilding its cached data.
-/

namespace TestPurelib.Geometry.Rational.TurningRefinementPositions

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational.Plane.Turn (Direction)
open Purelib.Geometry.Rational.Polygon.Turning.Realization (Refinement)

variable {parameter : Rational} {positive : 0 < parameter}
variable {first middle last otherFirst otherLast : Direction parameter}
variable {leftVertices rightVertices : List Canonical}
variable (left : Refinement positive first middle leftVertices)
variable (right : Refinement positive middle last rightVertices)
variable (points : List Canonical) (points_eq : points = leftVertices ++ rightVertices)

example (index : left.Position) :
    (Refinement.appendOfPoints left right points points_eq).edgeIndex (Sum.inl index) =
      left.edgeIndex index := rfl

example (index : right.Position) :
    (Refinement.appendOfPoints left right points points_eq).edgeIndex (Sum.inr index) =
      right.edgeIndex index := rfl

example (index : left.Position) :
    (Refinement.appendOfPoints left right points points_eq).comparison (Sum.inl index) =
      left.comparison index := rfl

example (index : right.Position) :
    (Refinement.appendOfPoints left right points points_eq).comparison (Sum.inr index) =
      right.comparison index := rfl

example (index : left.Position) :
    (Refinement.appendOfPoints left right points points_eq).orientation (Sum.inl index) =
      left.orientation index := rfl

example (index : right.Position) :
    (Refinement.appendOfPoints left right points points_eq).orientation (Sum.inr index) =
      right.orientation index := rfl

example : (Refinement.appendOfPoints left right points points_eq).positions =
    left.positions.map Sum.inl ++ right.positions.map Sum.inr := rfl

example : (Refinement.appendOfPoints left right points points_eq).points = points := rfl

example (first_eq : first = otherFirst) (last_eq : last = otherLast) :
    HEq (Refinement.cast first_eq last_eq (Refinement.appendOfPoints left right points points_eq)).positions
      (left.positions.map Sum.inl ++ right.positions.map Sum.inr) := by
  cases first_eq
  cases last_eq
  rw [Refinement.cast_rfl]
  rfl

example (first_eq : first = otherFirst) (last_eq : last = otherLast)
    (index : left.Position) :
    (Refinement.cast first_eq last_eq (Refinement.appendOfPoints left right points points_eq)).edgeIndex
      (Refinement.castPosition first_eq last_eq _ (Sum.inl index)) = left.edgeIndex index :=
  Refinement.castPosition_edge first_eq last_eq
    (Refinement.appendOfPoints left right points points_eq) (Sum.inl index)

example (first_eq : first = otherFirst) (last_eq : last = otherLast)
    (index : right.Position) :
    (Refinement.cast first_eq last_eq (Refinement.appendOfPoints left right points points_eq)).edgeIndex
      (Refinement.castPosition first_eq last_eq _ (Sum.inr index)) = right.edgeIndex index :=
  Refinement.castPosition_edge first_eq last_eq
    (Refinement.appendOfPoints left right points points_eq) (Sum.inr index)

example (first_eq : first = otherFirst) (last_eq : last = otherLast)
    (index : left.Position) :
    HEq ((Refinement.cast first_eq last_eq (Refinement.appendOfPoints left right points points_eq)).comparison
      (Refinement.castPosition first_eq last_eq _ (Sum.inl index))) (left.comparison index) :=
  Refinement.castPosition_comparison first_eq last_eq
    (Refinement.appendOfPoints left right points points_eq) (Sum.inl index)

example (first_eq : first = otherFirst) (last_eq : last = otherLast)
    (index : right.Position) :
    HEq ((Refinement.cast first_eq last_eq (Refinement.appendOfPoints left right points points_eq)).comparison
      (Refinement.castPosition first_eq last_eq _ (Sum.inr index))) (right.comparison index) :=
  Refinement.castPosition_comparison first_eq last_eq
    (Refinement.appendOfPoints left right points points_eq) (Sum.inr index)

example (first_eq : first = otherFirst) (last_eq : last = otherLast)
    (index : left.Position) :
    (Refinement.cast first_eq last_eq (Refinement.appendOfPoints left right points points_eq)).orientation
      (Refinement.castPosition first_eq last_eq _ (Sum.inl index)) = left.orientation index :=
  Refinement.castPosition_orientation first_eq last_eq
    (Refinement.appendOfPoints left right points points_eq) (Sum.inl index)

example (first_eq : first = otherFirst) (last_eq : last = otherLast)
    (index : right.Position) :
    (Refinement.cast first_eq last_eq (Refinement.appendOfPoints left right points points_eq)).orientation
      (Refinement.castPosition first_eq last_eq _ (Sum.inr index)) = right.orientation index :=
  Refinement.castPosition_orientation first_eq last_eq
    (Refinement.appendOfPoints left right points points_eq) (Sum.inr index)

end TestPurelib.Geometry.Rational.TurningRefinementPositions
