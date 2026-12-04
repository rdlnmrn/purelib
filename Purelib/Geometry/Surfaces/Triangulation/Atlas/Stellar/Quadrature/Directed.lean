module

public import Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Quadrature
public import Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Boundary
public import Purelib.Geometry.Plane.RationalForm.Green.Directed
import Purelib.Geometry.Plane.Point.RationalMap.OneForm
import Purelib.Geometry.Rational.Box.Polynomial.Rational.Source.Curve
import Purelib.Data.List.Rat.Linear
import Purelib.Tactic.Ring

/-! # Directed affine edges of a positively oriented triangle's original radial square -/

namespace Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Triangle

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Gaussian
open Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap environment)
open Purelib.Geometry.Plane.RationalForm (value)
open Purelib.Geometry.Plane.RationalForm.Green (directedReading)
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Box.Gaussian
open Purelib.Integration.Partition renaming Interval → ClockCell
open Purelib.RationalFunctions.Multivariate (RationalFunction)

/-- The four original square side readings contract the retained affine side's physical points and tangent. -/
private theorem sideValues (forms : VectorData (RationalFunction 2) 2) (time : Rational) :
    (Box.unit.sideCoefficient forms 0 time).re = value forms ⟨time, 0⟩ ⟨1, 0⟩ ∧
    (Box.unit.sideCoefficient forms 1 time).re = value forms ⟨1, time⟩ ⟨0, 1⟩ ∧
    (Box.unit.sideCoefficient forms 2 time).re = value forms ⟨1 - time, 1⟩ ⟨-1, 0⟩ ∧
    (Box.unit.sideCoefficient forms 3 time).re = value forms ⟨0, 1 - time⟩ ⟨0, -1⟩ := by
  let vector (side : Fin 4) := Corners.sideFinish Box.unit side - Corners.sideStart Box.unit side
  let position (side : Fin 4) := Affine.line (Corners.sideStart Box.unit side) (vector side) time
  have read (side : Fin 4) (point tangent : Point Rational)
      (atPoint : position side = ⟨point.x, point.y⟩) (along : vector side = ⟨tangent.x, tangent.y⟩) :
      (Box.unit.sideCoefficient forms side time).re = value forms point tangent := by
    have actual := congrArg Canonical.re (Box.sideCoefficient_value Box.unit forms side time)
    change _ = value forms ⟨(position side).re, (position side).im⟩ ⟨(vector side).re, (vector side).im⟩ at actual
    rw [atPoint, along] at actual
    exact actual
  have vector₀ : vector 0 = (⟨1, 0⟩ : Canonical) := by decide +kernel
  have vector₁ : vector 1 = (⟨0, 1⟩ : Canonical) := by decide +kernel
  have vector₂ : vector 2 = (⟨-1, 0⟩ : Canonical) := by decide +kernel
  have vector₃ : vector 3 = (⟨0, -1⟩ : Canonical) := by decide +kernel
  have start₀ : Corners.sideStart Box.unit 0 = (⟨0, 0⟩ : Canonical) := rfl
  have start₁ : Corners.sideStart Box.unit 1 = (⟨1, 0⟩ : Canonical) := rfl
  have start₂ : Corners.sideStart Box.unit 2 = (⟨1, 1⟩ : Canonical) := rfl
  have start₃ : Corners.sideStart Box.unit 3 = (⟨0, 1⟩ : Canonical) := rfl
  refine ⟨read 0 _ _ ?_ vector₀, read 1 _ _ ?_ vector₁, read 2 _ _ ?_ vector₂, read 3 _ _ ?_ vector₃⟩
  all_goals
    unfold position
    first | rw [start₀, vector₀] | rw [start₁, vector₁] | rw [start₂, vector₂] | rw [start₃, vector₃]
    apply Basic.ext <;>
      simp only [Affine.line, Basic.add_re, Basic.add_im, Basic.mul_re, Basic.mul_im,
        Cast.ofCoordinate_re, Cast.ofCoordinate_im] <;> ring1

/-- The original radial chart reads exactly its three directed affine sides and a zero collapsed side.

The original native left tags are unchanged. The displayed coefficients
evaluate the same physical form at the triangle's own oriented side
points with its own oriented edge displacements.
-/
public theorem radialDirected_eq (triangle : Triangle) (forms : VectorData (RationalFunction 2) 2)
    (clock : List ClockCell) (inside : ∀ cell ∈ clock, 0 ≤ cell.start ∧ cell.start ≤ 1)
    (defined : ∀ point, triangle.Contains point → ∀ direction : Fin 2,
      (forms.get direction).Defined (environment point)) :
    let pullback := RationalMap.pullbackForm triangle.radialExpressions
      (RationalMap.composeForm triangle.radialMap forms)
    directedReading Box.unit pullback clock =
      ClockCell.taggedReading clock (triangle.edgeCoefficient forms 0) +
      ClockCell.taggedReading clock (triangle.edgeCoefficient forms 1) +
      ClockCell.taggedReading clock (triangle.edgeCoefficient forms 2) := by
  let part := triangle.radialExpressions
  let pullback := RationalMap.pullbackForm part (RationalMap.composeForm triangle.radialMap forms)
  let source (side : Fin 4) (time : Rational) := (Box.unit.sideCoefficient pullback side time).re
  let edge := triangle.edgeCoefficient forms
  have read (point tangent : Point Rational) (x : 0 ≤ point.x ∧ point.x ≤ 1)
      (y : 0 ≤ point.y ∧ point.y ≤ 1) :
      value pullback point tangent =
        value forms (triangle.radialPoint point)
          (Point.Vector.transform (Purelib.LinearAlgebra.Coordinates2.Matrix.RationalFunctions.eval
            (environment point) part.jacobian) tangent) := by
    have sourceDefined (direction : Fin 2) :
        (forms.get direction).Defined (environment (triangle.radialMap.eval point)) := by
      rw [triangle.radialMap_eval]
      exact defined _ (triangle.radialPoint_contains point x y) direction
    have actual := RationalMap.pullbackForm_value part (RationalMap.composeForm_original triangle.radialMap forms)
      point tangent (triangle.radialMap_defined point) sourceDefined
    rw [triangle.radialMap_eval] at actual
    exact actual
  have unitZero : (0 : Rational) ≤ 0 ∧ (0 : Rational) ≤ 1 := by decide +kernel
  have unitOne : (0 : Rational) ≤ 1 ∧ (1 : Rational) ≤ 1 := by decide +kernel
  have readings (time : Rational) (bounds : 0 ≤ time ∧ time ≤ 1) :
      source 0 time = edge 0 time ∧ source 1 time = edge 1 time ∧
        source 2 time = edge 2 time ∧ source 3 time = 0 := by
    have reverse : 0 ≤ 1 - time ∧ 1 - time ≤ 1 :=
      ⟨Arithmetic.sub_nonneg_direct bounds.2,
        (Arithmetic.sub_le_sub_left_direct bounds.1 1).trans_eq (by ring1)⟩
    have views := sideValues pullback time
    have positions := triangle.radialPoint_sides time
    have velocities := triangle.radialExpressions_sideVelocities time
    dsimp only at velocities
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [show source 0 time = _ from views.1, read _ _ bounds unitZero, positions.1, velocities.1]
      rfl
    · rw [show source 1 time = _ from views.2.1, read _ _ unitOne bounds, positions.2.1, velocities.2.1]
      rfl
    · rw [show source 2 time = _ from views.2.2.1, read _ _ reverse unitOne, positions.2.2.1, velocities.2.2.1]
      rfl
    · rw [show source 3 time = _ from views.2.2.2, read _ _ unitZero reverse, positions.2.2.2,
        velocities.2.2.2]
      unfold value
      ring1
  have bottom := ClockCell.taggedReading_congr clock (first := source 0) (last := edge 0)
    (fun cell member => (readings cell.start (inside cell member)).1)
  have right := ClockCell.taggedReading_congr clock (first := source 1) (last := edge 1)
    (fun cell member => (readings cell.start (inside cell member)).2.1)
  have top := ClockCell.taggedReading_congr clock (first := source 2) (last := edge 2)
    (fun cell member => (readings cell.start (inside cell member)).2.2.1)
  have left := ClockCell.taggedReading_congr clock (first := source 3) (last := fun _ => 0)
    (fun cell member => (readings cell.start (inside cell member)).2.2.2)
  have zero : ClockCell.taggedReading clock (fun _ => 0) = 0 := by
    unfold ClockCell.taggedReading
    exact (Purelib.Data.List.Rat.Linear.sum_congr _ _ clock
      (fun _ _ => Fraction.Field.mul_zero_direct _)).trans (Purelib.Data.List.Rat.Linear.sum_zero clock)
  change ClockCell.taggedReading clock (source 0) + (ClockCell.taggedReading clock (source 1) +
    (ClockCell.taggedReading clock (source 2) + (ClockCell.taggedReading clock (source 3) + 0))) = _
  rw [bottom, right, top, left, zero]
  ring1

end Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Triangle
