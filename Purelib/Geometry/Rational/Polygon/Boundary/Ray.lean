module

public import Purelib.Geometry.Rational.Polygon.Boundary
public import Purelib.Geometry.Rational.Affine.Triangle
import Purelib.Geometry.Rational.Affine.Segment.Graph
import Purelib.Data.Rat.List.Maximum
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-!
# Vertex-avoiding rational rays

A finite maximum of the original vertex slopes selects one rational
direction whose real component is one. Every vertex distinct from the
query misses its complete supporting line. A second finite maximum gives
a positive ray parameter beyond all original vertex real coordinates.
-/

public section

namespace Purelib.Geometry.Rational.Polygon.Boundary

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.List.Maximum
open Purelib.Data.List.OfFn.Basic (mem_ofFn)
open Purelib.Geometry.Rational.Affine

variable {count : Nat}

/-- Select a unit-real direction with slope strictly above every retained vertex slope.

The original finite coordinate function supplies the ordered slope table.
Total rational division also gives entries for vertices on the query's
vertical line; those vertices are excluded separately by their apartness.
-/
def rayDirection (coordinates : Fin count → Canonical) (query : Canonical) : Canonical :=
  ⟨1, nonnegativeMaximum (List.ofFn fun vertex : Fin count =>
    ((coordinates vertex).im - query.im) / ((coordinates vertex).re - query.re)) + 1⟩

/-- The selected rational ray direction has real coordinate one. -/
theorem rayDirection_re (coordinates : Fin count → Canonical) (query : Canonical) :
    (rayDirection coordinates query).re = 1 := by
  unfold rayDirection
  rfl

/-- The selected ray parameter is its exact displacement in the real coordinate. -/
theorem rayDirection_line_re (coordinates : Fin count → Canonical) (query : Canonical)
    (time : Fraction.Rational) :
    (line query (rayDirection coordinates query) time).re = query.re + time := by
  change query.re + (time * 1 - 0 * _) = query.re + time
  ring1

/-- The complete selected supporting line avoids every original vertex distinct from its query.

A nonvertical vertex on that line would have the selected slope, which is
strictly larger than its original table entry. A vertical vertex could
only occur at parameter zero and would therefore equal the query.
-/
theorem rayDirection_avoids_vertex (coordinates : Fin count → Canonical) (query : Canonical)
    (apart : ∀ vertex, coordinates vertex ≠ query) (vertex : Fin count) (time : Fraction.Rational) :
    line query (rayDirection coordinates query) time ≠ coordinates vertex := by
  intro same
  let slopes := List.ofFn fun index : Fin count =>
    ((coordinates index).im - query.im) / ((coordinates index).re - query.re)
  let upper := nonnegativeMaximum slopes
  let slope := upper + 1
  have realSame : query.re + time = (coordinates vertex).re :=
    (rayDirection_line_re coordinates query time).symm.trans (congrArg Canonical.re same)
  have imagSame : query.im + time * slope = (coordinates vertex).im := by
    have observation := congrArg Canonical.im same
    change query.im + (time * slope + 0 * 1) = (coordinates vertex).im at observation
    simpa only [Fraction.Field.zero_mul_direct, _root_.add_zero] using observation
  have timeRead : time = (coordinates vertex).re - query.re := by
    calc
      time = (query.re + time) - query.re := by ring1
      _ = (coordinates vertex).re - query.re := congrArg (fun value => value - query.re) realSame
  by_cases vertical : (coordinates vertex).re - query.re = 0
  · have timeZero := timeRead.trans vertical
    apply apart vertex
    apply Basic.ext
    · calc
        (coordinates vertex).re = ((coordinates vertex).re - query.re) + query.re := by ring1
        _ = 0 + query.re := congrArg (fun value => value + query.re) vertical
        _ = query.re := Fraction.Field.zero_add _
    · have queryImag : query.im = (coordinates vertex).im := by
        simpa only [timeZero, Fraction.Field.zero_mul_direct, _root_.add_zero] using imagSame
      exact queryImag.symm
  · have ratioRead :
        ((coordinates vertex).im - query.im) / ((coordinates vertex).re - query.re) = slope := by
      apply Fraction.Field.mul_right_cancel_of_ne vertical
      calc
        (((coordinates vertex).im - query.im) / ((coordinates vertex).re - query.re)) *
            ((coordinates vertex).re - query.re) = (coordinates vertex).im - query.im :=
          Fraction.Field.div_mul_cancel_of_ne _ _ vertical
        _ = (query.im + time * slope) - query.im :=
          congrArg (fun value => value - query.im) imagSame.symm
        _ = time * slope := by ring1
        _ = slope * ((coordinates vertex).re - query.re) := by
          rewrite [timeRead]
          ring1
    have bounded :
        ((coordinates vertex).im - query.im) / ((coordinates vertex).re - query.re) ≤ upper :=
      le_nonnegativeMaximum_of_mem (mem_ofFn.mpr ⟨vertex, rfl⟩)
    have strict : upper < slope := by
      have translated := Arithmetic.add_lt_add_left_direct
        (show (0 : Fraction.Rational) < 1 by decide) upper
      simpa only [_root_.add_zero] using translated
    exact strict.2 (ratioRead ▸ bounded)

/-- Every original vertex distinct from the query has nonzero selected-ray determinant. -/
theorem rayDirection_determinant_ne_zero (coordinates : Fin count → Canonical) (query : Canonical)
    (apart : ∀ vertex, coordinates vertex ≠ query) (vertex : Fin count) :
    Triangle.determinant query (query + rayDirection coordinates query) (coordinates vertex) ≠ 0 := by
  intro zero
  have meeting := Segment.line_of_determinant_zero_of_real_one query (rayDirection coordinates query)
    (coordinates vertex) (rayDirection_re coordinates query) zero
  exact rayDirection_avoids_vertex coordinates query apart vertex _ meeting

/-- Select a positive ray parameter beyond all retained vertex real displacements.

The nonnegative maximum retains the same original ordered coordinate
table. Adding one leaves a strict margin even for an empty table.
-/
def rayTime (coordinates : Fin count → Canonical) (query : Canonical) : Fraction.Rational :=
  nonnegativeMaximum (List.ofFn fun vertex : Fin count => (coordinates vertex).re - query.re) + 1

/-- The selected far parameter is strictly positive. -/
theorem rayTime_pos (coordinates : Fin count → Canonical) (query : Canonical) :
    0 < rayTime coordinates query := by
  let displacements := List.ofFn fun vertex : Fin count => (coordinates vertex).re - query.re
  have upperNonnegative := nonnegativeMaximum_nonneg displacements
  have strict : nonnegativeMaximum displacements < rayTime coordinates query := by
    unfold rayTime
    have translated := Arithmetic.add_lt_add_left_direct
      (show (0 : Fraction.Rational) < 1 by decide) (nonnegativeMaximum displacements)
    simpa only [_root_.add_zero] using translated
  exact ⟨Basic.le_trans _ _ _ upperNonnegative strict.1,
    fun reverse => strict.2 (Basic.le_trans _ _ _ reverse upperNonnegative)⟩

/-- Every original vertex lies strictly left of the selected far ray endpoint. -/
theorem rayTime_right (coordinates : Fin count → Canonical) (query : Canonical) (vertex : Fin count) :
    (coordinates vertex).re < (line query (rayDirection coordinates query) (rayTime coordinates query)).re := by
  let displacements := List.ofFn fun index : Fin count => (coordinates index).re - query.re
  have bounded : (coordinates vertex).re - query.re ≤ nonnegativeMaximum displacements :=
    le_nonnegativeMaximum_of_mem (mem_ofFn.mpr ⟨vertex, rfl⟩)
  have strict : nonnegativeMaximum displacements < rayTime coordinates query := by
    unfold rayTime
    have translated := Arithmetic.add_lt_add_left_direct
      (show (0 : Fraction.Rational) < 1 by decide) (nonnegativeMaximum displacements)
    simpa only [_root_.add_zero] using translated
  have displacementLess : (coordinates vertex).re - query.re < rayTime coordinates query :=
    ⟨Basic.le_trans _ _ _ bounded strict.1,
      fun reverse => strict.2 (Basic.le_trans _ _ _ reverse bounded)⟩
  have translated := Arithmetic.add_lt_add_left_direct displacementLess query.re
  have sourceRead : query.re + ((coordinates vertex).re - query.re) = (coordinates vertex).re := by ring1
  rewrite [rayDirection_line_re]
  exact sourceRead ▸ translated

end Purelib.Geometry.Rational.Polygon.Boundary
