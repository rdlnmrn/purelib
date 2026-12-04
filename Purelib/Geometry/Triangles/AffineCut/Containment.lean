module

public import Purelib.Geometry.Triangles.AffineCut
public import Purelib.Geometry.Triangles.Containment
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Closed domains of rational affine cuts -/

namespace Purelib.Geometry.Triangles.AffineCut.CrossingCache

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

variable {first last : Canonical} {triangle : CoordinateTriangle} {apex : Apex first last triangle}
variable (cached : CrossingCache first last triangle apex)

/-- The original cyclic triangle and its retained apex child agree on the selected closed half-plane.

The reverse map rescales the last two barycentric weights by the exact
cached intersection fractions. The affine reading certifies that the new
apex weight is nonnegative, including points on the new cut edge.
-/
public theorem first_contains_iff (point : Point Rational) :
    LiesOnTriangle point ⟨cached.children.1.first.re, cached.children.1.first.im⟩
        ⟨cached.children.1.second.re, cached.children.1.second.im⟩
        ⟨cached.children.1.third.re, cached.children.1.third.im⟩ ↔
      LiesOnTriangle point ⟨cached.original.first.re, cached.original.first.im⟩
        ⟨cached.original.second.re, cached.original.second.im⟩
        ⟨cached.original.third.re, cached.original.third.im⟩ ∧
        0 ≤ reading apex.2.val first last ⟨point.x, point.y⟩ := by
  rw [cached.children_eq, childFactory_first]
  let A := cached.original.first
  let B := cached.original.second
  let C := cached.original.third
  let P := cached.points.1
  let Q := cached.points.2
  let f := cached.fractions.1
  let g := cached.fractions.2
  let plane (z : Canonical) : Point Rational := ⟨z.re, z.im⟩
  let level := reading apex.2.val first last
  change LiesOnTriangle point (plane A) (plane P) (plane Q) ↔
    LiesOnTriangle point (plane A) (plane B) (plane C) ∧ 0 ≤ level ⟨point.x, point.y⟩
  have pEq : P = Rational.Affine.line A (B - A) f := congrArg Prod.fst cached.points_eq
  have qEq : Q = Rational.Affine.line A (C - A) g := congrArg Prod.snd cached.points_eq
  have pLevel : level P = 0 := cached.points_onLine.1
  have qLevel : level Q = 0 := cached.points_onLine.2
  have aPositive : 0 < level A := cached.readings.1
  have fPositive : 0 < f := cached.bounds.1.1
  have gPositive : 0 < g := cached.bounds.2.1
  have weightsReading (a b c : Rational) (U V W : Canonical) (sum : a + b + c = 1)
      (readback : Affine.affineCombinationThree a (plane U) b (plane V) c (plane W) = point) :
      level ⟨point.x, point.y⟩ = a * level U + b * level V + c * level W := by
    rw [← readback]
    exact reading_affineCombinationThree apex.2.val first last U V W a b c sum
  constructor
  · rintro ⟨a, b, c, ha, hb, hc, sum, readback⟩
    refine ⟨LiesOnTriangle.ofWeights _ _ _ _ (a + b * (1 - f) + c * (1 - g)) (b * f) (c * g)
        ?_ (Arithmetic.mul_nonneg_direct hb fPositive.le) (Arithmetic.mul_nonneg_direct hc gPositive.le)
        ?_ ?_, ?_⟩
    · exact Arithmetic.add_le_add_direct
        (Arithmetic.add_le_add_direct ha
          (Arithmetic.mul_nonneg_direct hb (Arithmetic.sub_nonneg_direct cached.bounds.1.2)))
        (Arithmetic.mul_nonneg_direct hc (Arithmetic.sub_nonneg_direct cached.bounds.2.2))
    · exact (show a + b * (1 - f) + c * (1 - g) + b * f + c * g = a + b + c by ring1).trans sum
    · rw [← readback, pEq, qEq]
      apply Point.ext <;>
        dsimp only [plane, Affine.affineCombinationThree, Rational.Affine.line,
          Gaussian.Basic.add_re, Gaussian.Basic.add_im,
          Gaussian.Basic.mul_re, Gaussian.Basic.mul_im,
          Gaussian.Basic.sub_re, Gaussian.Basic.sub_im,
          Gaussian.Cast.ofCoordinate_re, Gaussian.Cast.ofCoordinate_im] <;> ring1
    · rw [weightsReading a b c A P Q sum readback, pLevel, qLevel]
      exact (Arithmetic.mul_nonneg_direct ha aPositive.le).trans_eq (by ring1)
  · rintro ⟨⟨a, b, c, _, hb, hc, sum, readback⟩, half⟩
    let u := b / f
    let v := c / g
    let w := 1 - u - v
    have uEq : u * f = b := Fraction.Field.div_mul_cancel_of_ne b f fPositive.ne'
    have vEq : v * g = c := Fraction.Field.div_mul_cancel_of_ne c g gPositive.ne'
    have firstZero : level A + f * (level B - level A) = 0 :=
      (reading_affine _ _ _ A B f).symm.trans ((congrArg level pEq).symm.trans pLevel)
    have lastZero : level A + g * (level C - level A) = 0 :=
      (reading_affine _ _ _ A C g).symm.trans ((congrArg level qEq).symm.trans qLevel)
    have readingEq : level ⟨point.x, point.y⟩ = w * level A := by
      calc
        _ = a * level A + b * level B + c * level C := weightsReading a b c A B C sum readback
        _ = (a + b + c) * level A + (u * f) * (level B - level A) +
            (v * g) * (level C - level A) := by rw [uEq, vEq]; ring1
        _ = level A + u * ((level A + f * (level B - level A)) - level A) +
            v * ((level A + g * (level C - level A)) - level A) := by rw [sum]; ring1
        _ = w * level A := by rw [firstZero, lastZero]; dsimp only [w]; ring1
    refine LiesOnTriangle.ofWeights _ _ _ _ w u v
      ((Field.div_nonneg_direct half aPositive.le).trans
        ((Field.div_le_iff_pos aPositive).mpr readingEq.le))
      (Field.div_nonneg_direct hb fPositive.le) (Field.div_nonneg_direct hc gPositive.le)
      (by dsimp only [w]; ring1) ?_
    rw [← readback, pEq, qEq]
    have apexWeight : w = (a + b + c) - u - v := by rw [sum]
    apply Point.ext <;>
      dsimp only [plane, Affine.affineCombinationThree, Rational.Affine.line,
        Gaussian.Basic.add_re, Gaussian.Basic.add_im,
        Gaussian.Basic.mul_re, Gaussian.Basic.mul_im,
        Gaussian.Basic.sub_re, Gaussian.Basic.sub_im,
        Gaussian.Cast.ofCoordinate_re, Gaussian.Cast.ofCoordinate_im]
    · calc
        _ = (w + u + v) * A.re + (u * f) * (B.re - A.re) + (v * g) * (C.re - A.re) := by ring1
        _ = _ := by rw [apexWeight, uEq, vEq]; ring1
    · calc
        _ = (w + u + v) * A.im + (u * f) * (B.im - A.im) + (v * g) * (C.im - A.im) := by ring1
        _ = _ := by rw [apexWeight, uEq, vEq]; ring1

end Purelib.Geometry.Triangles.AffineCut.CrossingCache
