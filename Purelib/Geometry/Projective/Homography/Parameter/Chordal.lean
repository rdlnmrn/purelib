module

public import Purelib.Geometry.Projective.Homography.Parameter
public import Purelib.Geometry.Projective.Chordal.Transport
public import Purelib.Data.Gaussian.RationalEmbedding
import Purelib.Geometry.Projective.Chordal.Affine
import Purelib.Geometry.Projective.Chordal.Equivalence
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Chordal displacement of rational homographies in a bounded affine chart -/

public section

namespace Purelib.Geometry.Projective.Homography.Parameter

open Purelib.Data
open Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Gaussian.RationalEmbedding (realPoint realPoint_sub normSq_realPoint)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2

private theorem act_real_affine (matrix : Matrix2 Rational) (t : Rational) (defined : denominator matrix t ≠ 0) :
    Line.Matrix.act (matrix.map realPoint) (Line.Proj.affine (realPoint t)) =
      Line.Gaussian.Proj.scale (realPoint (denominator matrix t)) (Line.Proj.affine (realPoint (value matrix t))) := by
  have cleared : denominator matrix t * value matrix t = numerator matrix t :=
    (Rat.Fraction.Field.mul_comm _ _).trans (Rat.Fraction.Field.div_mul_cancel_of_ne _ _ defined)
  apply Line.Proj.ext
  · calc
      _ = realPoint (numerator matrix t) := by
        apply Gaussian.Basic.ext <;>
          simp only [Line.Matrix.act, Matrix2.map, Line.Proj.affine, realPoint, numerator, Gaussian.Basic.add_re,
            Gaussian.Basic.add_im, Gaussian.Basic.mul_re, Gaussian.Basic.mul_im, Gaussian.Basic.one_re,
            Gaussian.Basic.one_im] <;> ring1
      _ = _ := by
        rw [← cleared]
        exact Gaussian.RationalEmbedding.coordinate_mul _ _
  · apply Gaussian.Basic.ext <;>
      simp only [Line.Matrix.act, Matrix2.map, Line.Proj.affine, Line.Gaussian.Proj.scale, realPoint, denominator,
        Gaussian.Basic.add_re, Gaussian.Basic.add_im, Gaussian.Basic.mul_re, Gaussian.Basic.mul_im,
        Gaussian.Basic.one_re, Gaussian.Basic.one_im] <;> ring1

/-- The matrix condition coefficient bounds affine displacement from any two defined, bounded image readings.

The endpoints can lie on opposite sides of a pole. Singular matrices have
constant readings on their domain and satisfy the same bound.
-/
theorem displacement_square_le_of_bounded_image (matrix : Matrix2 Rational) (first last K : Rational)
    (firstDefined : denominator matrix first ≠ 0) (lastDefined : denominator matrix last ≠ 0)
    (firstBound : value matrix first ^ 2 ≤ K) (lastBound : value matrix last ^ 2 ≤ K) :
    (value matrix first - value matrix last) ^ 2 ≤ (1 + K) ^ 2 *
      (Chordal.Transport.transportCoefficient (matrix.map realPoint) * (first - last) ^ 2) := by
  let m := matrix.map realPoint
  have determinantRead : Matrix2.BoundaryAdjugate.determinant m = realPoint matrix.determinant := by
    apply Gaussian.Basic.ext <;>
      simp only [m, Matrix2.BoundaryAdjugate.determinant, Matrix2.Matrix2.determinant, Matrix2.determinant,
        Matrix2.map, realPoint, Gaussian.Basic.mul_re, Gaussian.Basic.mul_im, Gaussian.Basic.sub_re,
        Gaussian.Basic.sub_im] <;> ring1
  by_cases zero : matrix.determinant = 0
  · rw [difference matrix first last firstDefined lastDefined, zero, Rat.Fraction.Field.zero_mul_direct,
      Rat.Fraction.Field.zero_div_direct]
    change 0 ^ 2 ≤ (1 + K) ^ 2 * (Chordal.Transport.transportCoefficient m * (first - last) ^ 2)
    rw [Chordal.Transport.transportCoefficient, determinantRead, zero, show realPoint 0 = 0 from rfl,
      Gaussian.Norm.Basic.normSq_zero, Rat.Fraction.Field.div_zero_direct]
    exact (show (0 : Rational) ^ 2 = (1 + K) ^ 2 * (0 * (first - last) ^ 2) by ring1).le
  have nonzero : Matrix2.BoundaryAdjugate.determinant m ≠ 0 := by
    rw [determinantRead]
    exact fun h => zero (congrArg Gaussian.Basic.re h)
  have coeff := (Chordal.Transport.transportCoefficient_pos m nonzero).le
  have bound := Chordal.Transport.chordalSq_act_le_transportCoefficient m nonzero _ _
    (Line.Gaussian.Proj.affine_hasNonzeroCoordinate (realPoint first))
    (Line.Gaussian.Proj.affine_hasNonzeroCoordinate (realPoint last))
  rw [act_real_affine matrix first firstDefined, act_real_affine matrix last lastDefined,
    Chordal.Equivalence.chordalSq_scale_left _ (fun h => firstDefined (congrArg Gaussian.Basic.re h)),
    Chordal.Equivalence.chordalSq_scale_right _ (fun h => lastDefined (congrArg Gaussian.Basic.re h))] at bound
  have input := Chordal.Affine.chordalSq_affine_le_normSq (realPoint first) (realPoint last)
  rw [realPoint_sub, normSq_realPoint] at input
  have output := Chordal.Affine.normSq_sub_le_of_chordalSq_le
    ((Arithmetic.sq_nonneg_direct _).trans firstBound)
    (Arithmetic.mul_nonneg_direct coeff (Arithmetic.sq_nonneg_direct (first - last)))
    ((normSq_realPoint _).trans_le firstBound) ((normSq_realPoint _).trans_le lastBound)
    (bound.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct input coeff))
  rw [realPoint_sub, normSq_realPoint] at output
  exact output

end Purelib.Geometry.Projective.Homography.Parameter
