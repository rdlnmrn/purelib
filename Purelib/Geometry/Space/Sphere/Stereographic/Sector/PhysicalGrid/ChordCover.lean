module

public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.PhysicalGrid.Enclosure
public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Grid.Chord
public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Boundary
public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.GridOverlap
import Purelib.Integration.Box.Common.Cover
import Purelib.Data.List.Map
import Purelib.Data.List.Rat.Sum
import Purelib.Data.Rat.Bounds.Square
import Purelib.Tactic.Ring

/-! # Closed chord cover in the original physical grid

The cover keeps the actual dyadic squares in the original chord-candidate
order. Closed endpoint contacts and collapsed mesh leaves are included.
-/

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Sector.PhysicalGrid

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)
open Purelib.Data.List

/-- The ordered boxes of the original closed chord-candidate squares. -/
@[expose] def Reading.chordCover {quarter : Quadrant} {depth : Nat}
    (reading : Reading quarter depth) : List Box :=
  (Grid.chordSquares (2 ^ depth)).map reading.squareBox

/-- Every unit-square point on the chord lies in a retained original square box. -/
theorem Reading.chordCover_contains {quarter : Quadrant} {depth : Nat}
    (reading : Reading quarter depth) (point : Canonical) (inside : Box.unit.Contains point)
    (onChord : point.re + point.im = 1) :
    ∃ box ∈ reading.chordCover, box.Contains point := by
  let p : Point Rational := ⟨point.re, point.im⟩
  let index := Grid.squareContaining reading.grid.positive p
  have inSquare : Grid.Contains index p :=
    Grid.squareContaining_contains reading.grid.positive p ⟨inside.1, inside.2.1⟩
      ⟨inside.2.2.1, inside.2.2.2⟩
  have retained : index ∈ Grid.chordSquares (2 ^ depth) :=
    (Grid.mem_chordSquares index).mpr
      (Grid.chordCrossing_of_point reading.grid.positive index p inSquare onChord)
  exact ⟨reading.squareBox index, Map.mem_map_of_mem retained,
    (reading.squareBox_contains index point).mpr inSquare⟩

/-- The endpoint crossing inequalities construct a point on the closed chord in the box.

The coordinatewise maximum uses only the actual endpoints, and works even when
one or both box widths vanish. -/
theorem chordPoint_exists (box : Box)
    (crossing : box.xLower + box.yLower ≤ 1 ∧ 1 ≤ box.xUpper + box.yUpper) :
    ∃ point : Canonical, box.Contains point ∧ point.re + point.im = 1 := by
  let x : Rational := max box.xLower (1 - box.yUpper)
  have lowerX : box.xLower ≤ x := Basic.le_max_left _ _
  have rightX : 1 - box.yUpper ≤ box.xUpper :=
    Arithmetic.sub_le_iff_le_add_direct.mpr crossing.2
  have upperX : x ≤ box.xUpper := Basic.max_le box.x_valid rightX
  have lowerSum : box.xLower ≤ 1 - box.yLower := by
    have shifted := Arithmetic.sub_le_sub_right_direct crossing.1 box.yLower
    have same : box.xLower + box.yLower - box.yLower = box.xLower := by ring1
    rw [same] at shifted
    exact shifted
  have upperSum : 1 - box.yUpper ≤ 1 - box.yLower :=
    Arithmetic.sub_le_sub_left_direct box.y_valid 1
  have xBound : x ≤ 1 - box.yLower := Basic.max_le lowerSum upperSum
  have lowerY : box.yLower ≤ 1 - x := by
    have shifted := Arithmetic.sub_le_sub_left_direct xBound 1
    have same : 1 - (1 - box.yLower) = box.yLower := by ring1
    rw [same] at shifted
    exact shifted
  have upperY : 1 - x ≤ box.yUpper := by
    have shifted := Arithmetic.sub_le_sub_left_direct (Basic.le_max_right box.xLower (1 - box.yUpper)) 1
    have same : 1 - (1 - box.yUpper) = box.yUpper := by ring1
    rw [same] at shifted
    exact shifted
  exact ⟨⟨x, 1 - x⟩, ⟨lowerX, upperX, lowerY, upperY⟩, by dsimp; ring1⟩

/-- A unit-refining closed crossing box meets the original chord cover.

The witnessing point is constructed from the crossing box itself; no positive
width or transverse intersection is assumed. -/
theorem Reading.chordCover_meets {quarter : Quadrant} {depth : Nat}
    (reading : Reading quarter depth) (leaf : Box) (inside : leaf.Refines Box.unit)
    (crossing : leaf.xLower + leaf.yLower ≤ 1 ∧ 1 ≤ leaf.xUpper + leaf.yUpper) :
    Mesh.meetsCover leaf reading.chordCover = true := by
  obtain ⟨point, inLeaf, onChord⟩ := chordPoint_exists leaf crossing
  obtain ⟨box, member, inBox⟩ := reading.chordCover_contains point (inside.contains inLeaf) onChord
  change Purelib.Integration.Box.Common.meetsCover leaf reading.chordCover = true
  apply (Purelib.Integration.Box.Common.meetsCover_iff _ _).mpr
  refine ⟨box, member, ?_⟩
  intro separated
  exact separated.points_ne inLeaf inBox rfl

/-- Every crossing occurrence of the original unit-mesh observation meets the cover. -/
theorem Reading.sample_meets_chordCover {quarter : Quadrant} {depth : Nat}
    (reading : Reading quarter depth) {mesh : Mesh Box.unit} {source : Canonical → Rational}
    (observation : Mesh.Observation mesh source) (index : Fin observation.samples.length)
    (crossing : (observation.samples.get index).box.xLower + (observation.samples.get index).box.yLower ≤ 1 ∧
      1 ≤ (observation.samples.get index).box.xUpper + (observation.samples.get index).box.yUpper) :
    Mesh.meetsCover (observation.samples.get index).box reading.chordCover = true :=
  reading.chordCover_meets _ (Mesh.GridOverlap.sample_refines_unit observation index) crossing

/-- Original selected sample weights are bounded by the enlarged original boxes. -/
theorem Reading.chordCover_boundarySamples_le {quarter : Quadrant} {depth : Nat}
    (reading : Reading quarter depth) {mesh : Mesh Box.unit} {source : Canonical → Rational}
    (observation : Mesh.Observation mesh source) {margin : Rational}
    (nonnegative : 0 ≤ margin) (fine : mesh.Fine (margin ^ 2)) :
    ((observation.boundarySamples reading.chordCover).map Mesh.Sample.weight).sum ≤
      (reading.chordCover.map fun box => Box.Content.boxContent (box.enlarge margin nonnegative)).sum :=
  observation.boundarySamples_cover_le reading.chordCover nonnegative fine

/-- The original chord-cover contents have the finite dyadic chord-area bound. -/
theorem Reading.chordCover_content_le {quarter : Quadrant} {depth : Nat}
    (reading : Reading quarter depth) :
    (reading.chordCover.map Box.Content.boxContent).sum ≤ Grid.chordArea (2 ^ depth) := by
  have bound := Purelib.Data.List.Rat.sum_map_le_length_mul_of_bounded
    reading.chordCover Box.Content.boxContent (Grid.area (2 ^ depth)) (by
      intro box member
      obtain ⟨index, _, equal⟩ := Map.mem_map.mp member
      rw [← equal, reading.squareBox_content index])
  change _ ≤ ((Grid.chordSquares (2 ^ depth)).length : Rational) * Grid.area (2 ^ depth)
  change _ ≤ ((reading.chordCover.length : Nat) : Rational) * Grid.area (2 ^ depth) at bound
  unfold Reading.chordCover at bound
  rw [Map.length_map] at bound
  exact bound

/-- The enlarged original cover has an explicit bound in the actual margin and grid depth.

The original number of square occurrences is at most three per row, and each
square has side `1 / 2 ^ depth`. No disjointness of enlarged boxes is assumed. -/
theorem Reading.chordCover_enlarged_content_le {quarter : Quadrant} {depth : Nat}
    (reading : Reading quarter depth) (margin : Rational) (nonnegative : 0 ≤ margin) :
    (reading.chordCover.map fun box => Box.Content.boxContent (box.enlarge margin nonnegative)).sum ≤
      (3 : Rational) * ((2 ^ depth : Nat) : Rational) *
        (1 / ((2 ^ depth : Nat) : Rational) + 2 * margin) ^ 2 := by
  let side : Rational := 1 / ((2 ^ depth : Nat) : Rational)
  have each : ∀ box ∈ reading.chordCover,
      Box.Content.boxContent (box.enlarge margin nonnegative) ≤ (side + 2 * margin) ^ 2 := by
    intro box member
    obtain ⟨index, _, equal⟩ := Map.mem_map.mp member
    rw [← equal, Mesh.enlarge_content, reading.squareBox_content index]
    change Grid.area (2 ^ depth) + (2 *
      ((Grid.upper index.1 - Grid.lower index.1) + (Grid.upper index.2 - Grid.lower index.2)) * margin +
        4 * margin ^ 2) ≤ (side + 2 * margin) ^ 2
    rw [Grid.width index.1, Grid.width index.2]
    dsimp only [Grid.area, side]
    have same : (1 / ((2 ^ depth : Nat) : Rational)) * (1 / ((2 ^ depth : Nat) : Rational)) +
        (2 * (1 / ((2 ^ depth : Nat) : Rational) + 1 / ((2 ^ depth : Nat) : Rational)) * margin +
          4 * margin ^ 2) = (1 / ((2 ^ depth : Nat) : Rational) + 2 * margin) ^ 2 := by ring1
    exact same.le
  have sumBound := Purelib.Data.List.Rat.sum_map_le_length_mul_of_bounded reading.chordCover
    (fun box => Box.Content.boxContent (box.enlarge margin nonnegative)) ((side + 2 * margin) ^ 2) each
  have count := Fraction.Cast.Order.natCast_le_direct (Grid.chordSquares_length_le (2 ^ depth))
  rw [Fraction.Cast.natCast_mul_direct] at count
  have scaled := Arithmetic.mul_le_mul_of_nonneg_right_direct count (Arithmetic.sq_nonneg_direct (side + 2 * margin))
  unfold Reading.chordCover at sumBound
  rw [Map.length_map] at sumBound
  exact sumBound.trans scaled

/-- The actual selected original observation is paid by the explicit enlarged-cover bound. -/
theorem Reading.chordCover_boundarySamples_explicit {quarter : Quadrant} {depth : Nat}
    (reading : Reading quarter depth) {mesh : Mesh Box.unit} {source : Canonical → Rational}
    (observation : Mesh.Observation mesh source) {margin : Rational}
    (nonnegative : 0 ≤ margin) (fine : mesh.Fine (margin ^ 2)) :
    ((observation.boundarySamples reading.chordCover).map Mesh.Sample.weight).sum ≤
      (3 : Rational) * ((2 ^ depth : Nat) : Rational) *
        (1 / ((2 ^ depth : Nat) : Rational) + 2 * margin) ^ 2 :=
  (reading.chordCover_boundarySamples_le observation nonnegative fine).trans
    (reading.chordCover_enlarged_content_le margin nonnegative)

/-- The original boundary samples have a reciprocal bound at the dyadic paid-scale margin.

The fine mesh and sampled observation are the supplied ones, and the margin is
exactly the reciprocal square of the dyadic grid denominator. -/
theorem Reading.chordCover_boundarySamples_dyadic {quarter : Quadrant} {depth : Nat}
    (reading : Reading quarter depth) {mesh : Mesh Box.unit} {source : Canonical → Rational}
    (observation : Mesh.Observation mesh source)
    (fine : mesh.Fine ((1 / (((2 ^ depth : Nat) : Rational) ^ 2)) ^ 2)) :
    ((observation.boundarySamples reading.chordCover).map Mesh.Sample.weight).sum ≤
      (27 : Rational) / ((2 ^ depth : Nat) : Rational) := by
  let n : Rational := ((2 ^ depth : Nat) : Rational)
  let x : Rational := 1 / n
  have nPositive : 0 < n := Fraction.Cast.Order.natCast_pos_direct (Nat.pow_pos (by decide))
  have nOne : (1 : Rational) ≤ n :=
    Fraction.Cast.Order.natCast_le_direct (Nat.pow_pos (by decide))
  have xPositive : 0 < x := Field.div_pos_direct (by decide) nPositive
  have xLeOne : x ≤ 1 := by
    have bound := Field.div_le_div_of_nonneg_left_direct (numerator := (1 : Rational))
      (by decide) (by decide : (0 : Rational) < 1) nOne
    change x ≤ 1 / 1 at bound
    have one : (1 : Rational) / 1 = 1 := by decide
    rw [one] at bound
    exact bound
  have squareLe : x ^ 2 ≤ x := by
    have bound := Arithmetic.mul_le_mul_of_nonneg_left_direct xLeOne xPositive.le
    have left : x * x = x ^ 2 := by ring1
    have right : x * 1 = x := by ring1
    rw [left, right] at bound
    exact bound
  have marginEq : 1 / n ^ 2 = x ^ 2 := by
    dsimp only [x]
    simp only [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.inv_pow_direct]
    ring1
  have marginNonnegative : 0 ≤ 1 / n ^ 2 := by
    rw [marginEq]
    exact Arithmetic.sq_nonneg_direct x
  have sideBound : x + 2 * (1 / n ^ 2) ≤ 3 * x := by
    rw [marginEq]
    have scaled := Arithmetic.mul_le_mul_of_nonneg_left_direct squareLe
      (show (0 : Rational) ≤ 2 by decide)
    have added := Arithmetic.add_le_add_direct (le_refl x) scaled
    have same : x + 2 * x = 3 * x := by ring1
    rw [same] at added
    exact added
  have sideNonnegative : 0 ≤ x + 2 * (1 / n ^ 2) := by
    have bound := Arithmetic.add_le_add_direct xPositive.le
      (Arithmetic.mul_nonneg_direct (show (0 : Rational) ≤ 2 by decide) marginNonnegative)
    change 0 ≤ x + 2 * (1 / n ^ 2) at bound
    exact bound
  have squareBound := Bounds.Square.sq_le_sq_of_nonneg sideBound sideNonnegative
    (Arithmetic.mul_nonneg_direct (show (0 : Rational) ≤ 3 by decide) xPositive.le)
  have scaled := Arithmetic.mul_le_mul_of_nonneg_left_direct squareBound
    (Arithmetic.mul_nonneg_direct (show (0 : Rational) ≤ 3 by decide) nPositive.le)
  have cancel := Fraction.Field.mul_inv_cancel n nPositive.ne'
  have finalBound : 3 * n * (x + 2 * (1 / n ^ 2)) ^ 2 ≤ 27 / n := by
    calc
      _ ≤ 3 * n * (3 * x) ^ 2 := scaled
      _ = 27 / n := by
        dsimp only [x]
        simp only [Fraction.Field.div_eq_mul_inv_direct]
        rw [show (3 : Rational) * n * (3 * (1 * n⁻¹)) ^ 2 =
          27 * (n * n⁻¹) * n⁻¹ by ring1, cancel]
        ring1
  exact (reading.chordCover_boundarySamples_explicit observation marginNonnegative fine).trans finalBound

/-- A fine original observation is paid by chord area and a requested positive excess.

The margin is computed from the retained ordered cover and the excess. The
bound uses the same observation, sample weights, and original cover boxes. -/
theorem Reading.chordCover_boundarySamples_requested {quarter : Quadrant} {depth : Nat}
    (reading : Reading quarter depth) {mesh : Mesh Box.unit} {source : Canonical → Rational}
    (observation : Mesh.Observation mesh source) {extra : Rational} (positive : 0 < extra)
    (fine : mesh.Fine (Mesh.coverMargin reading.chordCover extra ^ 2)) :
    ((observation.boundarySamples reading.chordCover).map Mesh.Sample.weight).sum ≤
      (3 : Rational) / ((2 ^ depth : Nat) : Rational) + extra := by
  have marginPositive := Mesh.coverMargin_positive reading.chordCover positive
  have selected := observation.boundarySamples_cover_le reading.chordCover marginPositive.le fine
  have enlarged := Mesh.coverMargin_enlarged_content_le reading.chordCover positive
  have original := reading.chordCover_content_le.trans (Grid.chordArea_dyadic depth)
  exact selected.trans (enlarged.trans (Arithmetic.add_le_add_direct original (le_refl _)))

end Purelib.Geometry.Space.Sphere.Stereographic.Sector.PhysicalGrid
