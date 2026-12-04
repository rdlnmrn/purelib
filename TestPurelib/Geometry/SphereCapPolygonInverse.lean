module

import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap.Map.RadialPolygonInverse
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Boundaries.Preparation
import Purelib.Tactic.Ring

/-! The original polygon's inverse is available to an ordinary importing client. -/

namespace TestPurelib.Geometry.SphereCapPolygonInverse

open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Plane.Point
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Space.Sphere.Stereographic.Sector
open Cap.Map.RadialPolygon

private def boundaries : Boundaries := Boundaries.ofQuadrants
private def differentials := Boundaries.Differentials.ofCurves boundaries
private def preparations := Boundaries.Preparations.ofDifferentials differentials

/-- The interior example is distinct from its original unit axis. -/
private theorem interior_nonaxis (index : Quadrant) : (Cap.Map.ofPrepared (preparations.get index)).eval
    ⟨(1 / 2) * Cap.Map.RayChord.factor (1 / 3) (1 / 2) 1, 1 / 2⟩ ≠ Quadrant.axis index := by
  intro axis
  rewrite [Cap.Map.eval] at axis
  have collapsed := (Cap.parameterize_axis boundaries index _ _).mp axis
  rcases collapsed with scale | time
  · exact (by decide : (1 / 2 : Rational) * Cap.Map.RayChord.factor (1 / 3) (1 / 2) 1 ≠ 0) scale
  · exact (by decide : (1 / 2 : Rational) ≠ 0) time

/-- The actual interior polygon point has bounded computed original coordinates. -/
example (index : Quadrant) :
    let prepared := preparations.get index
    let point := (Cap.Map.ofPrepared prepared).eval
      ⟨(1 / 2) * Cap.Map.RayChord.factor (1 / 3) (1 / 2) 1, 1 / 2⟩
    0 ≤ (Cap.coordinates index point).x ∧ (Cap.coordinates index point).x ≤ 1 ∧
    0 ≤ (Cap.coordinates index point).y ∧ (Cap.coordinates index point).y ≤ 1 ∧
    (Cap.Map.ofPrepared prepared).eval (Cap.coordinates index point) = point :=
  coordinates_readback _ _ _ _ _ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (interior_example _)

/-- The same original interior point has a normalized diagonal-corner scale witness. -/
example (index : Quadrant) :
    ∃ u v w z : Purelib.Data.Rat.Fraction.Rational,
      0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧ 0 ≤ z ∧ u + v + w + z = 1 ∧
      (v = 0 ∨ z = 0) ∧
      (1 / 4 : Purelib.Data.Rat.Fraction.Rational) ≤ (u + z) * (1 / 4) + (v + w) * (3 / 4) ∧
      (u + z) * (1 / 4) + (v + w) * (3 / 4) ≤ 3 / 4 := by
  obtain ⟨u, v, w, z, hu, hv, hw, hz, mass, diagonal, lower, upper, _⟩ :=
    corner_weights (preparations.get index) (1 / 4) (3 / 4) (1 / 3) 1
      (by decide) (interior_example _)
  exact ⟨u, v, w, z, hu, hv, hw, hz, mass, diagonal, lower, upper⟩

/-- The interior point retains the two original arc rays and bounded total scale. -/
example (index : Quadrant) :
    ∃ first last : Rational, 0 ≤ first ∧ 0 ≤ last ∧ (1 / 4 : Rational) ≤ first + last ∧
      first + last ≤ 3 / 4 ∧
      Affine.affineCombinationThree (1 - first - last) (Quadrant.axis index)
        first (boundaries.point index 1 (1 / 3)) last (boundaries.point index 1 1) =
      (Cap.Map.ofPrepared (preparations.get index)).eval
        ⟨(1 / 2) * Cap.Map.RayChord.factor (1 / 3) (1 / 2) 1, 1 / 2⟩ :=
  arc_coefficients _ _ _ _ _ (by decide) (by decide) (interior_example _)

/-- The computed time of the same interior point lies between its original endpoint times. -/
example (index : Quadrant) :
    let prepared := preparations.get index
    let point := (Cap.Map.ofPrepared prepared).eval
      ⟨(1 / 2) * Cap.Map.RayChord.factor (1 / 3) (1 / 2) 1, 1 / 2⟩
    (1 / 3 : Rational) ≤ (Cap.coordinates index point).y ∧ (Cap.coordinates index point).y ≤ 1 := by
  exact time_bounds _ _ _ _ _ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (interior_example _) (interior_nonaxis _)

/-- The same original polygon point has both exact same-ray radial bounds. -/
example (index : Quadrant) :
    let prepared := preparations.get index
    let point := (Cap.Map.ofPrepared prepared).eval
      ⟨(1 / 2) * Cap.Map.RayChord.factor (1 / 3) (1 / 2) 1, 1 / 2⟩
    (1 / 4 : Rational) * Cap.Map.RayChord.factor (1 / 3) (Cap.coordinates index point).y 1 ≤
      (Cap.coordinates index point).x ∧
    (Cap.coordinates index point).x ≤
      (3 / 4 : Rational) * Cap.Map.RayChord.factor (1 / 3) (Cap.coordinates index point).y 1 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, lower, upper, _⟩ :=
    classify (preparations.get index) (1 / 4) (3 / 4) (1 / 3) 1
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (interior_example _) (interior_nonaxis _)
  exact ⟨lower, upper⟩

/-- Coincident zero-time corners collapse to the original axis in every quadrant. -/
example (index : Quadrant) :
    Cap.Map.ArcChord.originalCapChord (preparations.get index) (3 / 4) 0 0 0 = Quadrant.axis index :=
  zero_times_axis _ (1 / 4) (3 / 4) (by decide) (by decide)
    (upper_chord _ _ _ _ _ _ (by decide) (by decide))

/-- Zero-scale corners collapse to the original axis for distinct endpoint times. -/
example (index : Quadrant) :
    Cap.Map.ArcChord.originalCapChord (preparations.get index) 0 (1 / 3) 1 (1 / 2) = Quadrant.axis index :=
  zero_scales_axis _ _ _ (upper_chord _ _ _ _ _ _ (by decide) (by decide))

/-- The opposite original triangle supplies a non-axis point to the same classifier. -/
example (index : Quadrant) :
    let prepared := preparations.get index
    let point := (Cap.Map.ofPrepared prepared).eval ⟨(1 / 4 : Rational), 1 / 3⟩
    (1 / 3 : Rational) ≤ (Cap.coordinates index point).y ∧
      (Cap.coordinates index point).y ≤ 1 ∧
      (1 / 4 : Rational) * Cap.Map.RayChord.factor (1 / 3) (Cap.coordinates index point).y 1 ≤
        (Cap.coordinates index point).x ∧
      (Cap.coordinates index point).x ≤
        (3 / 4 : Rational) * Cap.Map.RayChord.factor (1 / 3) (Cap.coordinates index point).y 1 := by
  have chord : Cap.Map.ArcChord.originalCapChord (preparations.get index) (1 / 4) (1 / 3) 1 0 =
      (Cap.Map.ofPrepared (preparations.get index)).eval ⟨(1 / 4 : Rational), 1 / 3⟩ := by
    apply Purelib.Geometry.Plane.Point.ext <;> dsimp only [Cap.Map.ArcChord.originalCapChord] <;> ring1
  have member := lower_chord (preparations.get index) (1 / 4) (3 / 4) (1 / 3) 1 0 (by decide) (by decide)
  rewrite [chord] at member
  have nonaxis : (Cap.Map.ofPrepared (preparations.get index)).eval ⟨(1 / 4 : Rational), 1 / 3⟩ ≠
      Quadrant.axis index := by
    intro axis
    rewrite [Cap.Map.eval] at axis
    have collapsed := (Cap.parameterize_axis boundaries index _ _).mp axis
    rcases collapsed with scale | time
    · exact (by decide : (1 / 4 : Rational) ≠ 0) scale
    · exact (by decide : (1 / 3 : Rational) ≠ 0) time
  obtain ⟨_, _, _, _, _, _, _, lowerTime, upperTime, _, lower, upper, _⟩ :=
    classify (preparations.get index) (1 / 4) (3 / 4) (1 / 3) 1
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) member nonaxis
  exact ⟨lowerTime, upperTime, lower, upper⟩

end TestPurelib.Geometry.SphereCapPolygonInverse
