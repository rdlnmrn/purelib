module
import Purelib.Data.Rat.Fraction
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Rational.Box.Basic
public import Purelib.RootIsolation.FTA.Squarefree.Input
public import Purelib.Geometry.Projective.Chordal.Box.Interior
public import Purelib.Geometry.Projective.Chordal.Basic
public import Purelib.Geometry.Projective.Line.Basic
public import Purelib.Geometry.Rational.Box.Separation
import Purelib.Geometry.Rational.Box.Interior
import Purelib.Geometry.Rational.Box.Square.Anchored
import Purelib.Polynomial.Clearance.Box.ProtectedRadius
import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Polynomial.Dense.Gaussian.Squarefree.Basic
import Purelib.Polynomial.Elimination.Axis.Certificate
import Purelib.RootIsolation.Newton.Restart.Anchored.Budget
import Purelib.RootIsolation.Newton.Restart.Anchored.Prepare
public import Purelib.RootIsolation.Newton.Restart.Anchored.Seed
import Purelib.RootIsolation.Newton.Restart.Seed.Basic
import Purelib.RootIsolation.Newton.Restart.Seed.State
import Purelib.RootIsolation.Newton.Restart.Uniform.Anchored
public import Purelib.RootIsolation.Newton.Restart.Uniform.Budget
import Purelib.RootIsolation.State.WindingOne.Basic
import Purelib.RootIsolation.State.WindingOne.Comparison
public import Purelib.RootIsolation.State.WindingOne.Region
import Purelib.RootIsolation.Track.Basic
public import Purelib.RootIsolation.Track.Protected

import Purelib.Geometry.Rational.Box.Refinement
import Mathlib.Algebra.Ring.Defs
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Geometry.Rational.Box.Band.Basic
import Purelib.Geometry.Rational.Box.Sample
import Purelib.Polynomial.Clearance.Box.Region.Basic
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box.Residual
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box.Taylor
import Purelib.Polynomial.Dense.Gaussian.Derivative.Separation.Squarefree
import Purelib.Polynomial.Dense.Gaussian.Newton.Box.Anchor
import Purelib.Polynomial.Dense.Gaussian.Newton.Box.Band.Parameters
import Purelib.Polynomial.Elimination.Axis.Band
import Purelib.RootIsolation.Newton.Restart.Anchored.Basic
import Purelib.RootIsolation.Newton.Restart.Seed.Geometry
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Fraction.Order

open Purelib.Polynomial.Clearance.Box

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Squarefree.Basic (SquarefreeCertificate)
open Purelib.Polynomial.Elimination.Axis.Certificate.AxisSafeCuts (AxisEliminationCertificate)
open Purelib.RootIsolation.Newton.Restart (Seed)
open Purelib.RootIsolation.State.WindingOne.Basic (WindingOneState)
open Purelib.RootIsolation.Track.Basic (WindingOneTrack)

open Purelib.Data

open Purelib.Data.Rat

open Purelib.Geometry.Rational
open Purelib.Geometry.Projective

open Purelib.Polynomial

open Purelib.RootIsolation

section
public section

/-! # Persistence of rational Newton anchors in later winding-one boxes -/

namespace Purelib.RootIsolation.Newton.Restart.Persistence

/-- An auxiliary winding-one box close to a displayed rational sample forces
that sample into every supplied later state once both numerical boxes are
known to belong to the same winding-one container.  The later state is
refined only internally to obtain a protected margin; the returned point is
the original rational `sample`, not a limit of the refinements. -/
theorem sample_inside_later_of_auxiliary_winding
    {p : CoefficientPolynomial} {ambient : Box}
    (degreeAtLeastTwo : 2 ≤ p.natDegree)
    (squarefree : SquarefreeCertificate p)
    (track : WindingOneTrack p ambient)
    (container later auxiliary : WindingOneState p ambient)
    (laterRefines : later.box.Refines container.box)
    (auxiliaryInside : auxiliary.box.StrictInterior container.box)
    (sample : Canonical)
    (auxiliaryLeft :
      sample.re -
          4 * ProtectedRadius.protectedBoundaryRadius p
            later.box later.clearance ≤ auxiliary.box.xLower)
    (auxiliaryRight : auxiliary.box.xUpper ≤
      sample.re +
        4 * ProtectedRadius.protectedBoundaryRadius p
          later.box later.clearance)
    (auxiliaryBottom :
      sample.im -
          4 * ProtectedRadius.protectedBoundaryRadius p
            later.box later.clearance ≤ auxiliary.box.yLower)
    (auxiliaryTop : auxiliary.box.yUpper ≤
      sample.im +
        4 * ProtectedRadius.protectedBoundaryRadius p
          later.box later.clearance) :
    later.box.Contains sample := by
  let deep := Track.Protected.protectedRefinement track later
  have notSeparated := State.WindingOne.Comparison.not_separated_inside_winding_one
    ⟨squarefree, degreeAtLeastTwo⟩ container auxiliary deep (Box.Refinement.StrictInterior.refines auxiliaryInside)
    ((Track.Protected.protectedRefinement_refines track later).trans laterRefines)
  have margins := Track.Protected.protectedRefinement_margin
    ((by decide : (0 : Nat) < 2).trans_le degreeAtLeastTwo) track later
  exact Box.Interior.contains_sample_of_not_separated_of_protected_margin
    margins.1 margins.2.1 margins.2.2.1 margins.2.2.2
      auxiliaryLeft
      auxiliaryRight
      auxiliaryBottom
      auxiliaryTop
      (by simpa only [deep] using notSeparated)

/-- A single squared-chordal comparison places a displayed sample in a later winding state.

The reference is the rational overlap of the auxiliary box and the protected refinement of the later box.
Closed containment in the common winding-one owner suffices for either input.
-/
theorem sample_inside_later_of_chordalGap {p : CoefficientPolynomial} {ambient auxiliaryAmbient : Box}
    (input : FTA.Squarefree.Input p) (track : WindingOneTrack p ambient)
    (container later : WindingOneState p ambient) (auxiliary : WindingOneState p auxiliaryAmbient)
    (laterRefines : later.box.Refines container.box) (auxiliaryRefines : auxiliary.box.Refines container.box)
    (sample : Canonical)
    (paid : let witness := auxiliary.box.overlapPoint (Track.Protected.protectedRefinement track later).box
      auxiliary.box.Contains witness → Chordal.Basic.chordalSq (Line.Proj.affine witness) (Line.Proj.affine sample) <
        Chordal.Box.Interior.strictChordalGap later.box witness) : later.box.Contains sample := by
  let deep := Track.Protected.protectedRefinement track later
  have overlap := State.WindingOne.Comparison.not_separated_inside_winding_one input container auxiliary deep
    auxiliaryRefines ((Track.Protected.protectedRefinement_refines track later).trans laterRefines)
  have both := Box.contains_overlapPoint_of_not_separated overlap
  have inside := both.2
  let rho := ProtectedRadius.protectedBoundaryRadius p later.box later.clearance
  have strict := track.strict later rho (ProtectedRadius.protectedBoundaryRadius_pos p later.clearance later.proper)
  apply Chordal.Box.Interior.contains_of_chordalSq_lt_boundaryGap _ (paid both.1)
  exact ⟨strict.left.trans_le inside.1, inside.2.1.trans_lt strict.right,
    strict.bottom.trans_le inside.2.2.1, inside.2.2.2.trans_lt strict.top⟩

/-- Concrete specialization for a winding band built from one displayed
rational residual.  If its finite Newton radius is below the later state's
protected margin, its original rational anchor is inside that later state.
This is the numerical persistence bridge; the anchor is never asserted to
be a polynomial root. -/
theorem residual_seed_anchor_inside_later
    {p : CoefficientPolynomial} {ambient : Box}
    (degreeAtLeastTwo : 2 ≤ p.natDegree)
    (squarefree : SquarefreeCertificate p)
    {degreeBound : Nat}
    (elimination :
      AxisEliminationCertificate p degreeBound)
    (track : WindingOneTrack p ambient)
    (current later : WindingOneState p ambient)
    (laterRefines : later.box.Refines current.box)
    (seed : Seed squarefree elimination
      (State.WindingOne.Region.protectedAmbient current))
    (radiusSmall : 3 * seed.radius ≤
      4 * ProtectedRadius.protectedBoundaryRadius p
        later.box later.clearance) :
    later.box.Contains seed.source.anchor := by
  have band := seed.anchor_band_coordinate_bounds
  have lower (coordinate : Fraction.Rational) := Arithmetic.sub_le_sub_left_direct radiusSmall coordinate
  have upper (coordinate : Fraction.Rational) := Arithmetic.add_le_add_direct (le_refl coordinate) radiusSmall
  exact sample_inside_later_of_auxiliary_winding degreeAtLeastTwo squarefree track current later
    (seed.state degreeAtLeastTwo) laterRefines (seed.state_strict_current degreeAtLeastTwo) seed.source.anchor
    ((lower _).trans band.1) (band.2.1.trans (upper _)) ((lower _).trans band.2.2.1)
    (band.2.2.2.trans (upper _))

/-- End-to-end automatic specialization: a displayed rational point strictly
inside the selected container, with residual below the coefficient-computed
target capped by a later state's protected radius, lies in that later state.
All Newton, Taylor, and source-containment budgets are computed internally. -/
theorem strict_residual_sample_inside_later
    {p : CoefficientPolynomial} {ambient : Box}
    (degreeAtLeastTwo : 2 ≤ p.natDegree)
    (squarefree : SquarefreeCertificate p)
    {degreeBound : Nat}
    (elimination :
      AxisEliminationCertificate p degreeBound)
    (track : WindingOneTrack p ambient)
    (current later : WindingOneState p ambient)
    (laterRefines : later.box.Refines current.box)
    (point : Canonical)
    (strict : current.box.StrictContains point)
    (residual : Gaussian.Norm.Basic.normSq (p.eval point) <
      Anchored.Budget.anchoredResidualTarget squarefree
        (State.WindingOne.Region.protectedAmbient current)
        point
        (ProtectedRadius.protectedBoundaryRadius p
          later.box later.clearance)) :
    later.box.Contains point := by
  let cap :=
    ProtectedRadius.protectedBoundaryRadius p later.box
      later.clearance
  let capPositive :=
    ProtectedRadius.protectedBoundaryRadius_pos p
      later.clearance later.proper
  let seed := Anchored.Seed.seedOfResidual squarefree
    elimination (State.WindingOne.Region.protectedAmbient current) point strict capPositive residual
  have radiusLeCap : seed.radius ≤ cap := by
    simpa only [seed, cap, capPositive] using
      Anchored.Seed.seedOfResidual_radius_le_cap squarefree
        elimination (State.WindingOne.Region.protectedAmbient current) point strict capPositive residual
  have threeLeFour : (3 : Fraction.Rational) ≤ 4 := by decide
  have threeRadiusLeThreeCap : 3 * seed.radius ≤ 3 * cap :=
    Arithmetic.mul_le_mul_of_nonneg_left_direct radiusLeCap
      (by decide)
  have threeCapLeFourCap : 3 * cap ≤ 4 * cap :=
    Arithmetic.mul_le_mul_of_nonneg_right_direct threeLeFour
      capPositive.le
  have radiusSmall : 3 * seed.radius ≤ 4 * cap :=
    threeRadiusLeThreeCap.trans threeCapLeFourCap
  have contains := residual_seed_anchor_inside_later degreeAtLeastTwo
    squarefree elimination track current later laterRefines seed (by
      simpa only [cap] using radiusSmall)
  simpa only [seed, Anchored.Seed.seedOfResidual,
    Anchored.Basic.AnchoredInput.seed,
    Anchored.Prepare.anchoredInputOfResidual,
    Box.Square.Anchored.anchoredSquare_anchor] using contains

/-- Point-independent automatic specialization.  Boundary clearance supplies
a uniform interior strip, so the residual target can be computed before the
displayed rational event sample is chosen. -/
theorem uniform_residual_sample_inside_later
    {p : CoefficientPolynomial} {ambient : Box}
    (degreeAtLeastTwo : 2 ≤ p.natDegree)
    (squarefree : SquarefreeCertificate p)
    {degreeBound : Nat}
    (elimination :
      AxisEliminationCertificate p degreeBound)
    (track : WindingOneTrack p ambient)
    (current later : WindingOneState p ambient)
    (laterRefines : later.box.Refines current.box)
    (point : Canonical)
    (contains : current.box.Contains point)
    (residual : Gaussian.Norm.Basic.normSq (p.eval point) <
      Uniform.Budget.uniformAnchoredResidualTarget squarefree
        (State.WindingOne.Region.protectedAmbient current)
        (ProtectedRadius.protectedBoundaryRadius p
          later.box later.clearance)) :
    later.box.Contains point := by
  let cap :=
    ProtectedRadius.protectedBoundaryRadius p later.box
      later.clearance
  have capPositive : 0 < cap := by
    simpa only [cap] using
      ProtectedRadius.protectedBoundaryRadius_pos p
        later.clearance later.proper
  have ready :=
    Uniform.Anchored.uniform_residual_strict_and_anchored
      squarefree (State.WindingOne.Region.protectedAmbient current) point contains capPositive (by
        simpa only [cap] using residual)
  exact strict_residual_sample_inside_later degreeAtLeastTwo squarefree
    elimination track current later laterRefines point ready.1 (by
      simpa only [cap] using ready.2)

end Purelib.RootIsolation.Newton.Restart.Persistence

end
