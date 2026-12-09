module

public import Purelib.Approximation.Gaussian.Process.Observation
public import Purelib.Geometry.Projective.Chordal.Transport
import Purelib.Geometry.Projective.Chordal.Affine
public import Purelib.Geometry.Projective.Line.Matrix.Gaussian
public import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! Finite projective observations of a Gaussian process under a single matrix action. -/

namespace Purelib.Approximation.Gaussian.Process

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Projective
open Purelib.LinearAlgebra.Coordinates2.Matrix
open Purelib.Geometry.Projective.Line.Gaussian.Proj (affine_hasNonzeroCoordinate)
open Purelib.Geometry.Projective.Chordal.Transport
open Purelib.Geometry.Projective.Line.Matrix.Gaussian

/-- Chordal displacement of two matrix images is controlled by the original affine squared displacement. -/
public theorem homography_sensitivity (matrix : GaussianMatrix) (nonsingular : BoundaryAdjugate.determinant matrix ≠ 0)
    (x y : Data.Gaussian.Basic.Canonical) :
    Chordal.Basic.chordalSq (Line.Matrix.act matrix (Line.Proj.affine x))
      (Line.Matrix.act matrix (Line.Proj.affine y)) ≤
      transportCoefficient matrix * Data.Gaussian.Norm.Basic.normSq (x - y) :=
  (chordalSq_act_le_transportCoefficient matrix nonsingular _ _ (affine_hasNonzeroCoordinate x)
    (affine_hasNonzeroCoordinate y)).trans (Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Chordal.Affine.chordalSq_affine_le_normSq x y) (transportCoefficient_pos matrix nonsingular).le)

/-- A nonsingular homography reads both output coordinates from one possible value at one original process state.

The observation keeps an explicit projective image witness, including at an affine pole. Its spread uses the
source state's ball radius and the displayed matrix's chordal transport coefficient. -/
@[expose] public def homography (source : Gaussian.Process) (matrix : GaussianMatrix)
    (nonsingular : BoundaryAdjugate.determinant matrix ≠ 0) (state : source.State) :
    Approximation.Observation Line.GaussianLine Chordal.Basic.chordalSq :=
  (source.observation state).map (fun x => Line.Matrix.act matrix (Line.Proj.affine x))
    (transportCoefficient matrix) (transportCoefficient_pos matrix nonsingular).le
    (homography_sensitivity matrix nonsingular)

/-- Original-state refinement preserves the possible projective readings of a single-copy homography. -/
public theorem homography_refines (source : Gaussian.Process) (matrix : GaussianMatrix)
    (nonsingular : BoundaryAdjugate.determinant matrix ≠ 0) (state : source.State)
    (target : Rational) (positive : 0 < target) :
    Approximation.Observation.Refines (source.homography matrix nonsingular (source.refine state target positive))
      (source.homography matrix nonsingular state) :=
  (source.refine_observation state target positive).map _ _ _ _

/-- One refinement makes the projective image spread smaller than the requested positive target. -/
public theorem homography_accurate (source : Gaussian.Process) (matrix : GaussianMatrix)
    (nonsingular : BoundaryAdjugate.determinant matrix ≠ 0) (state : source.State)
    (target : Rational) (positive : 0 < target) :
    let k := transportCoefficient matrix
    let h := transportCoefficient_pos matrix nonsingular
    let request := target / (4 * k)
    let next := source.refine state request (Field.div_pos_direct positive (Arithmetic.mul_pos_direct (by decide) h))
    (source.homography matrix nonsingular next).spread < target := by
  dsimp only
  let k := transportCoefficient matrix
  have h : 0 < 4 * k := Arithmetic.mul_pos_direct (by decide) (transportCoefficient_pos matrix nonsingular)
  let next := source.refine state (target / (4 * k)) (Field.div_pos_direct positive h)
  have paid := (Field.lt_div_iff_pos h).mp (source.accurate state _ (Field.div_pos_direct positive h))
  change k * (4 * (source.ball next).radiusSq) < target
  exact (show k * (4 * (source.ball next).radiusSq) = (source.ball next).radiusSq * (4 * k) by ring1).trans_lt paid

/-- Reading a matrix product factors through exactly the possible readings of its inner action.

The intermediate pair may be at infinity. Both observations use the same original process state. -/
public theorem homography_possible_mul_iff (source : Gaussian.Process) (state : source.State)
    {product outer inner : GaussianMatrix}
    {productValid : BoundaryAdjugate.determinant product ≠ 0} {innerValid : BoundaryAdjugate.determinant inner ≠ 0}
    (factorization : product = mul outer inner) (point : Line.GaussianLine) :
    (source.homography product productValid state).Possible point ↔
      ∃ middle, (source.homography inner innerValid state).Possible middle ∧ point = Line.Matrix.act outer middle := by
  have action (x : Data.Gaussian.Basic.Canonical) :
      Line.Matrix.act product (Line.Proj.affine x) =
        Line.Matrix.act outer (Line.Matrix.act inner (Line.Proj.affine x)) := by
    rw [factorization, Line.Matrix.act_mul]
  constructor
  · rintro ⟨x, member, rfl⟩
    exact ⟨_, ⟨x, member, rfl⟩, action x⟩
  · rintro ⟨_, ⟨x, member, rfl⟩, image⟩
    exact ⟨x, member, image.trans (action x).symm⟩

/-- Every possible homogeneous reading pulls back through the displayed adjugate to its original affine source. -/
public theorem homography_pullback {source : Gaussian.Process} {matrix : GaussianMatrix}
    {nonsingular : BoundaryAdjugate.determinant matrix ≠ 0} {state : source.State} {point : Line.GaussianLine}
    (possible : (source.homography matrix nonsingular state).Possible point) :
    ∃ value, source.Possible state value ∧ (Mat2.pullback matrix point).Equivalent (Line.Proj.affine value) := by
  obtain ⟨value, member, rfl⟩ := possible
  exact ⟨value, member, Mat2.pullback_equivalent_affine nonsingular (Line.Proj.Equivalent.refl _)⟩

end Purelib.Approximation.Gaussian.Process
