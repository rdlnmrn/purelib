module

public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Curvature.Rational
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Preparation
import Purelib.Geometry.Plane.Point.RationalMap.OneForm.Bounds
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Vector.Basic
import Purelib.Tactic.Ring

/-! # Floors for the original graph chart and pulled rational one-forms -/

public section

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap environment)
open Purelib.RationalFunctions.Multivariate (RationalFunction)

variable {strip : GraphStrip} {cuts : List Rational} {depth : Nat}

/-- The original graph map's two coefficient expressions. -/
def chartCoordinates (strip : GraphStrip) : VectorData (RationalFunction 2) 2 :=
  vectorOfFn (environment strip.forward)

/-- Read a retained chart coordinate from its actual coefficient expression. -/
theorem chartCoordinates_eq (strip : GraphStrip) (index : Fin 2) :
    (chartCoordinates strip).get index = environment strip.forward index := by
  unfold chartCoordinates
  rw [vectorOfFn_apply]

/-- The prepared graph's accepted axis margins give floors for the original chart denominators.

The actual vertical coordinate denominator retains both original
ordinates and a second copy of the lower ordinate denominator. All its
factors use the same original checked axis cells. -/
def Prepared.chartDenominatorFloors (checked : Prepared strip cuts depth) :
    {floors : VectorData Rational 2 // DenominatorFloors strip (chartCoordinates strip) floors} := by
  let lower := checked.inspection.squaredFloor .lowerDomain (fun index => checked.paid index .lowerDomain)
  let upper := checked.inspection.squaredFloor .upperDomain (fun index => checked.paid index .upperDomain)
  let vertical := lower.val * (upper.val * lower.val)
  let floors : VectorData Rational 2 := .cons 1 (.cons vertical .nil)
  refine ⟨floors, ?_⟩
  intro index
  have cases : ∀ index : Fin 2, index = 0 ∨ index = 1 := by decide
  rcases cases index with rfl | rfl
  · constructor
    · change (0 : Rational) < 1
      decide
    · intro tag _
      rw [chartCoordinates_eq, show environment strip.forward 0 = strip.forward.x by rfl,
        (strip.forward_denominator (⟨tag.re, tag.im⟩ : Point Rational)).1]
      change (1 : Rational) ≤ 1 ^ 2
      decide
  · constructor
    · exact Arithmetic.mul_pos_direct lower.property.1
        (Arithmetic.mul_pos_direct upper.property.1 lower.property.1)
    · intro tag inside
      have horizontal : strip.horizontal.Contains tag.re := ⟨inside.1, inside.2.1⟩
      have lo : lower.val ≤ checked.inspection.tables.lowerDen.eval tag.re ^ 2 :=
        lower.property.2 tag.re horizontal
      have hi : upper.val ≤ checked.inspection.tables.upperDen.eval tag.re ^ 2 :=
        upper.property.2 tag.re horizontal
      rw [checked.inspection.tables.lowerDen_eval] at lo
      rw [checked.inspection.tables.upperDen_eval] at hi
      rw [chartCoordinates_eq, show environment strip.forward 1 = strip.forward.y by rfl,
        (strip.forward_denominator (⟨tag.re, tag.im⟩ : Point Rational)).2]
      exact (Arithmetic.mul_le_mul_direct lo
        (Arithmetic.mul_le_mul_direct hi lo lower.property.1.le (Arithmetic.sq_nonneg_direct _))
        (Arithmetic.mul_nonneg_direct upper.property.1.le lower.property.1.le)
        (Arithmetic.sq_nonneg_direct _)).trans_eq (by ring1)

/-- Positive literal coefficient-denominator margins are transported through the original chart and form contraction.

Each composition uses its original numerator and denominator substitution
products. The pullback keeps both chart partials with their original
squared-coordinate denominator factors. -/
@[noinline] def rationalPullbackFloors (regular : strip.Regular)
    (expressions : RationalMap.Expressions strip.forward) (forms : VectorData (RationalFunction 2) 2)
    (coordinateFloor : VectorData Rational 2)
    (coordinates : DenominatorFloors strip (chartCoordinates strip) coordinateFloor)
    (formFloor : VectorData Rational 2)
    (formPositive : ∀ index, 0 < formFloor.get index)
    (formBound : ∀ point : Point Rational, strip.Contains point → ∀ index,
      formFloor.get index ≤ (forms.get index).denominator.eval (environment point) ^ 2) :
    {floors : VectorData Rational 2 // DenominatorFloors strip (rationalPullback expressions forms) floors} := by
  have originalCoordinates : RationalMap.DenominatorFloors strip.box
      (vectorOfFn (environment strip.forward)) coordinateFloor := by
    intro index
    refine ⟨(coordinates index).1, ?_⟩
    intro tag inside
    have covered := (coordinates index).2 tag inside
    rw [chartCoordinates_eq] at covered
    rwa [vectorOfFn_apply]
  exact RationalMap.pullbackFormFloors strip.box expressions forms coordinateFloor originalCoordinates
    (fun tag inside => strip.forward_defined regular ⟨tag.re, tag.im⟩ ⟨inside.1, inside.2.1⟩)
    formFloor formPositive
    (fun tag inside => formBound _ ((GraphStrip.chart regular).image_mem ⟨tag.re, tag.im⟩ inside))

end Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs
