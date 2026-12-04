module

public import Purelib.Geometry.Triangles.Radial
public import Purelib.Geometry.Rational.Box.Basic
public import Purelib.Geometry.Triangles.BoxRefinement.Halfspaces
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-! # Exact inward lines of a radial parameter cell -/

namespace Purelib.Geometry.Triangles.Radial

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational (Box)
open BoxRefinement (edgeSide edgeSide_eq_level)
open Crossing.Chain (point)

/-- The lower scale boundary is oriented toward the original cell. -/
private def lowerScaleLine (region : Box) : Canonical × Canonical :=
  (⟨region.xLower, 0⟩, ⟨region.xLower + 1, -1⟩)

/-- The upper scale boundary is oriented toward the original cell. -/
private def upperScaleLine (region : Box) : Canonical × Canonical :=
  (⟨region.xUpper, 0⟩, ⟨region.xUpper - 1, 1⟩)

/-- The lower chord boundary is the actual initial half ray's line, oriented inward. -/
private def lowerChordLine (region : Box) : Canonical × Canonical :=
  (⟨0, 0⟩, ⟨1 - region.yLower, region.yLower⟩)

/-- The upper chord boundary is the actual terminal half ray's line, oriented inward. -/
private def upperChordLine (region : Box) : Canonical × Canonical :=
  (⟨0, 0⟩, ⟨region.yUpper - 1, -region.yUpper⟩)

/-- The four exact inward lines of the original radial rectangle image, in scale then chord order. -/
public def cellLines (region : Box) : List (Canonical × Canonical) :=
  [lowerScaleLine region, upperScaleLine region, lowerChordLine region, upperChordLine region]

/-- The lower scale line reads the signed excess above its original scale. -/
private theorem lowerScale_read (region : Box) (query : Point Rational) :
    edgeSide (lowerScaleLine region) query = query.x + query.y - region.xLower := by
  change edgeSide (lowerScaleLine region) (point ⟨query.x, query.y⟩) = _
  rw [edgeSide_eq_level, AffineCut.level_eq]
  dsimp only [lowerScaleLine]
  ring1

/-- The upper scale line reads the signed deficit below its original scale. -/
private theorem upperScale_read (region : Box) (query : Point Rational) :
    edgeSide (upperScaleLine region) query = region.xUpper - (query.x + query.y) := by
  change edgeSide (upperScaleLine region) (point ⟨query.x, query.y⟩) = _
  rw [edgeSide_eq_level, AffineCut.level_eq]
  dsimp only [upperScaleLine]
  ring1

/-- The lower chord line reads the signed excess above its original scaled chord. -/
private theorem lowerChord_read (region : Box) (query : Point Rational) :
    edgeSide (lowerChordLine region) query = query.y - region.yLower * (query.x + query.y) := by
  change edgeSide (lowerChordLine region) (point ⟨query.x, query.y⟩) = _
  rw [edgeSide_eq_level, AffineCut.level_eq]
  dsimp only [lowerChordLine]
  ring1

/-- The upper chord line reads the signed deficit below its original scaled chord. -/
private theorem upperChord_read (region : Box) (query : Point Rational) :
    edgeSide (upperChordLine region) query = region.yUpper * (query.x + query.y) - query.y := by
  change edgeSide (upperChordLine region) (point ⟨query.x, query.y⟩) = _
  rw [edgeSide_eq_level, AffineCut.level_eq]
  dsimp only [upperChordLine]
  ring1

/-- The inward lines impose exactly the four original scale and scaled chord bounds. -/
public theorem cellLines_inward_iff (region : Box) (query : Point Rational) :
    (∀ line ∈ cellLines region, 0 ≤ edgeSide line query) ↔
      region.xLower ≤ query.x + query.y ∧ query.x + query.y ≤ region.xUpper ∧
        region.yLower * (query.x + query.y) ≤ query.y ∧ query.y ≤ region.yUpper * (query.x + query.y) := by
  constructor
  · intro accepted
    exact ⟨
      Arithmetic.le_of_sub_nonneg_direct ((lowerScale_read region query) ▸ accepted _ (.head _)),
      Arithmetic.le_of_sub_nonneg_direct ((upperScale_read region query) ▸ accepted _ (.tail _ (.head _))),
      Arithmetic.le_of_sub_nonneg_direct ((lowerChord_read region query) ▸ accepted _ (.tail _ (.tail _ (.head _)))),
      Arithmetic.le_of_sub_nonneg_direct
        ((upperChord_read region query) ▸ accepted _ (.tail _ (.tail _ (.tail _ (.head _)))))⟩
  · intro ordered line member
    unfold cellLines at member
    cases member with
    | head => exact (lowerScale_read region query).symm ▸ Arithmetic.sub_nonneg_direct ordered.1
    | tail _ last =>
      cases last with
      | head => exact (upperScale_read region query).symm ▸ Arithmetic.sub_nonneg_direct ordered.2.1
      | tail _ last =>
        cases last with
        | head => exact (lowerChord_read region query).symm ▸ Arithmetic.sub_nonneg_direct ordered.2.2.1
        | tail _ last =>
          cases last with
          | head => exact (upperChord_read region query).symm ▸ Arithmetic.sub_nonneg_direct ordered.2.2.2
          | tail _ none => cases none

/-- The four closed inward tests describe the exact forward image of the original radial rectangle.

At positive scale the original chord coordinate is the rational ratio of
the second image coordinate to the scale. At zero scale the collapsed
image is the single first triangle vertex, with the original first chord
endpoint a valid preimage.
-/
public theorem cellLines_image_iff (region : Box) (lower : 0 ≤ region.xLower) (query : Point Rational) :
    (∀ line ∈ cellLines region, 0 ≤ edgeSide line query) ↔
      ∃ parameter : Point Rational, region.Contains ⟨parameter.x, parameter.y⟩ ∧ map.eval parameter = query := by
  constructor
  · intro inward
    obtain ⟨scaleLower, scaleUpper, chordLower, chordUpper⟩ := (cellLines_inward_iff region query).mp inward
    let scale := query.x + query.y
    by_cases zero : scale = 0
    · have second : query.y = 0 := by
        change region.yLower * scale ≤ query.y at chordLower
        change query.y ≤ region.yUpper * scale at chordUpper
        rw [zero, show region.yLower * 0 = 0 by ring1] at chordLower
        rw [zero, show region.yUpper * 0 = 0 by ring1] at chordUpper
        exact le_antisymm chordUpper chordLower
      have first : query.x = 0 := by
        change query.x + query.y = 0 at zero
        exact (show query.x = query.x + query.y by rw [second]; ring1).trans zero
      change region.xLower ≤ scale at scaleLower
      change scale ≤ region.xUpper at scaleUpper
      refine ⟨⟨0, region.yLower⟩,
        ⟨zero ▸ scaleLower, zero ▸ scaleUpper, le_refl _, region.y_valid⟩, ?_⟩
      exact (eval_zero _).trans (Point.ext first.symm second.symm)
    · have positive : 0 < scale := lt_of_le_of_ne (lower.trans scaleLower) (Ne.symm zero)
      let chord := query.y / scale
      have product : chord * scale = query.y := Fraction.Field.div_mul_cancel_of_ne _ _ zero
      refine ⟨⟨scale, chord⟩,
        ⟨scaleLower, scaleUpper, (Field.le_div_iff_pos positive).mpr chordLower,
          (Field.div_le_iff_pos positive).mpr chordUpper⟩, ?_⟩
      rw [eval]
      apply Point.ext
      · change scale * (1 - chord) = query.x
        calc
          _ = scale - chord * scale := by ring1
          _ = _ := by rw [product]; unfold scale; ring1
      · exact (show scale * chord = chord * scale by ring1).trans product
  · rintro ⟨parameter, inside, reads⟩
    apply (cellLines_inward_iff region query).mpr
    rw [← reads, eval]
    have scale : parameter.x * (1 - parameter.y) + parameter.x * parameter.y = parameter.x := by ring1
    change region.xLower ≤ _ ∧ _ ≤ region.xUpper ∧
      region.yLower * _ ≤ parameter.x * parameter.y ∧ parameter.x * parameter.y ≤ region.yUpper * _
    rw [scale]
    have nonnegative := lower.trans inside.1
    have product : parameter.x * parameter.y = parameter.y * parameter.x := by ring1
    rw [product]
    exact ⟨inside.1, inside.2.1, Arithmetic.mul_le_mul_of_nonneg_right_direct inside.2.2.1 nonnegative,
      Arithmetic.mul_le_mul_of_nonneg_right_direct inside.2.2.2 nonnegative⟩

end Purelib.Geometry.Triangles.Radial
