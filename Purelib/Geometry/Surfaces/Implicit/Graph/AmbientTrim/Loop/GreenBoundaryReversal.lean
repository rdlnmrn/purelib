module

public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Loop.GreenCartesian
-- Read the exact original physical connection contracted with opposite velocities.
import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Connection.Chord
import Purelib.Integration.Partition.Interval.Reading.Reversal
import Purelib.Data.List.Rat.Linear
import Purelib.Tactic.Ring

/-! # Exact directed endpoint correction for reversing an arbitrary retained physical chord -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph

open Purelib.Data.Gaussian
open Basic (Canonical)
open Purelib.Data.List.Rat.Linear (sum_congr sum_mul_right)
open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Geometry.Plane.Metric (Connection)
open Purelib.Geometry.Plane.RationalForm.Green (unitClock)
open Purelib.Geometry.Rational
open Purelib.Integration.Partition renaming Interval → Cell
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

/-- The same signed linear connection changes sign with the actual opposite chord velocity. -/
private theorem oppositeAlong (height : Sparse Rational 2) (grid : Quadrature) (tag first last : Canonical) :
    contactConnectionAlong height grid tag (first - last) =
      -contactConnectionAlong height grid tag (last - first) := by
  unfold contactConnectionAlong
  dsimp only [Connection.Expressions.along, Matrix.add, Matrix.scalarScale, Basic.sub_re, Basic.sub_im]
  simp only [Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- Reversing the actual chord moves its starting tags to the other direction's finishing tags. -/
private theorem reverseLine (first last : Canonical) (time : Rational) :
    Affine.line last (first - last) time = Affine.line first (last - first) (1 - time) := by
  apply Basic.ext <;>
    simp only [-eq_self, Affine.line, Basic.add_re, Basic.add_im, Basic.sub_re, Basic.sub_im,
      Basic.mul_re, Basic.mul_im, Cast.ofCoordinate_re, Cast.ofCoordinate_im] <;> ring1

/-- A constant negative factor commutes with the original unchanged interval weights. -/
private theorem tagged_neg (cells : List Cell) (read : Rational → Rational) :
    Cell.taggedReading cells (fun tag => -read tag) = -Cell.taggedReading cells read := by
  unfold Cell.taggedReading
  rw [show -(cells.map (fun cell => cell.signedLength * read cell.start)).sum =
    (cells.map (fun cell => cell.signedLength * read cell.start)).sum * (-1 : Rational) by ring1, ← sum_mul_right]
  exact sum_congr _ _ cells (fun _ _ => by ring1)

/-- The exact difference from sign reversal of the two genuine opposite chord tag words. -/
public def periodChordReverseCorrection (height : Sparse Rational 2) (grid spatial : Quadrature)
    (first last : Canonical) : Rational :=
  let delta := last - first
  (1 / 2 : Rational) ^ spatial.depth *
    (contactConnectionAlong height grid first delta - contactConnectionAlong height grid last delta)

/-- The two opposite original chord words add to their exact weighted endpoint correction.

The spatial interval order and original period grid remain the same.
Reversal transports the physical left tags to the opposite right tags.
The original weights telescope the finite signed discrepancy.
-/
public theorem periodChordReading_add_reverse_eq (height : Sparse Rational 2) (grid spatial : Quadrature)
    (first last : Canonical) :
    periodChordReading height grid spatial first last + periodChordReading height grid spatial last first =
      periodChordReverseCorrection height grid spatial first last := by
  let clock := Cell.dyadic unitClock spatial.depth
  let read (time : Rational) :=
    contactConnectionAlong height grid (Affine.line first (last - first) time) (last - first)
  let back (time : Rational) :=
    contactConnectionAlong height grid (Affine.line last (first - last) time) (first - last)
  have opposite := Cell.taggedReading_congr clock (first := back) (last := fun time => -read (1 - time))
    (fun cell _ => by
      unfold back read
      rw [reverseLine first last, oppositeAlong height grid])
  rw [periodChordReading_eq_tagged, periodChordReading_eq_tagged, spatial.cells_eq]
  change Cell.taggedReading clock read + Cell.taggedReading clock back = _
  rw [opposite, tagged_neg]
  have reflected := Cell.taggedReading_reflect_sub_eq unitClock spatial.depth read
  change Cell.taggedReading clock (fun time => read ((0 + 1) - time)) - Cell.taggedReading clock read =
    ((1 - 0) * (1 / 2 : Rational) ^ spatial.depth) * (read 1 - read 0) at reflected
  rw [show (0 : Rational) + 1 = 1 by ring1] at reflected
  have firstTag : Affine.line first (last - first) 0 = first := by
    apply Basic.ext <;>
      simp only [-eq_self, Affine.line, Basic.add_re, Basic.add_im, Basic.sub_re, Basic.sub_im,
        Basic.mul_re, Basic.mul_im, Cast.ofCoordinate_re, Cast.ofCoordinate_im] <;> ring1
  have lastTag : Affine.line first (last - first) 1 = last := by
    apply Basic.ext <;>
      simp only [-eq_self, Affine.line, Basic.add_re, Basic.add_im, Basic.sub_re, Basic.sub_im,
        Basic.mul_re, Basic.mul_im, Cast.ofCoordinate_re, Cast.ofCoordinate_im] <;> ring1
  have endpoint₀ : read 0 = contactConnectionAlong height grid first (last - first) :=
    congrArg (fun tag => contactConnectionAlong height grid tag (last - first)) firstTag
  have endpoint₁ : read 1 = contactConnectionAlong height grid last (last - first) :=
    congrArg (fun tag => contactConnectionAlong height grid tag (last - first)) lastTag
  calc
    _ = -(Cell.taggedReading clock (fun time => read (1 - time)) - Cell.taggedReading clock read) := by ring1
    _ = _ := by
      rw [reflected, endpoint₀, endpoint₁]
      unfold periodChordReverseCorrection
      dsimp only
      ring1

end Purelib.Geometry.Surfaces.Implicit.Graph
