module
import Purelib.Data.Gaussian.Norm.Bounds
public import Purelib.Geometry.Projective.Chordal.Box.Interior
import Purelib.Data.CCL.Progressive.Cursor.Image
import Purelib.Data.CCL.Transducer.Mode.Semantics
import Purelib.Geometry.Projective.Line.Basic
public import Purelib.RootIsolation.CCL.Persistent.Track.Request

import Purelib.Polynomial.Elimination.Axis.Certificate
import Purelib.Data.Rat.Fraction
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic
public import Purelib.Geometry.Projective.Chordal.Affine
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Polynomial.Clearance.Box.Region.Basic
import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Polynomial.Dense.Gaussian.Squarefree.Basic
import Purelib.Polynomial.Winding.Box.Basic
import Purelib.RootIsolation.Newton.Restart.Anchored.Budget
public import Purelib.RootIsolation.Track.Protected
import Purelib.RootIsolation.Newton.Restart.Persistence
public import Purelib.RootIsolation.Newton.Restart.Anchored.Seed
import Purelib.RootIsolation.Newton.Restart.Seed.Geometry
import Purelib.RootIsolation.Newton.Restart.Seed.State
public import Purelib.RootIsolation.Newton.Restart.Uniform.Anchored
import Purelib.RootIsolation.Newton.Restart.Uniform.Budget
import Purelib.RootIsolation.State.WindingOne.Basic
public import Purelib.RootIsolation.State.WindingOne.Region
import Purelib.RootIsolation.Track.Basic
public import Purelib.RootIsolation.Newton.Restart.Seed.Track
import Mathlib.Algebra.Ring.Defs
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Geometry.Rational.Box.Band.Basic
import Purelib.Geometry.Rational.Box.Bounds
import Purelib.Geometry.Rational.Box.Refinement
import Purelib.Geometry.Rational.Box.Sample
import Purelib.Polynomial.Clearance.Box.Boundary.Basic
import Purelib.Polynomial.Clearance.Box.Boundary.Lines
import Purelib.Polynomial.Clearance.Box.Line.Basic
import Purelib.Polynomial.Clearance.Box.Line.Elimination.Band
import Purelib.Polynomial.Clearance.Box.Line.Restriction
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Dense.Gaussian.Newton.Box.Anchor
public import Purelib.Polynomial.Dense.Gaussian.Newton.Box.Band.Bounds
import Purelib.Polynomial.Elimination.Axis.Band
import Purelib.RootIsolation.Newton.Restart.Seed.Basic
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

open Purelib.Polynomial.Elimination.Axis.Certificate

open Purelib.Polynomial.Dense.Gaussian.Basic

section

open Purelib.Data

open Purelib.Data.Rat

open Purelib

open Purelib.Geometry.Rational
open Purelib.Geometry.Projective.Chordal

open Purelib.Polynomial

open Purelib.RootIsolation

section
@[expose] public section

/-!
# Constructive residual-to-chordal winding boxes

A sufficiently small polynomial residual at a displayed Gaussian rational,
together with a containing winding-one state and finite squarefree and axis
elimination certificates, constructs a nearby winding-one box and its total
shrinking track.  No completed root is selected or asserted.
-/

namespace Purelib.RootIsolation.Residual.Chordal.Basic
/-- The original finite squarefree certificate required by local Newton extraction. -/
abbrev SquarefreeCertificate :=
  Dense.Gaussian.Squarefree.Basic.SquarefreeCertificate

/-- Minimal protected view used by the generalized residual constructor. -/
abbrev protectedAmbient
    {p : CanonicalCoefficients.CoefficientPolynomial} {ambient : Box}
    (current : State.WindingOne.Basic.WindingOneState p ambient) :
    Clearance.Box.Region.ProtectedAmbient p ambient :=
  Clearance.Box.Region.ProtectedAmbient.ofWindingOne current

/-- Residual-target and selected-radius laws for a local residual-to-chordal output. -/
structure ResidualChordalBudgetLaws
    {p : CanonicalCoefficients.CoefficientPolynomial} {ambient : Box}
    (squarefree : SquarefreeCertificate p)
    (current : State.WindingOne.Basic.WindingOneState p ambient)
    (sample : Gaussian.Basic.Canonical) (epsilon residualTarget radius : Fraction.Rational) : Prop where
  /-- The retained threshold is exactly the original anchored residual target. -/
  residualTarget_eq : residualTarget =
    Newton.Restart.Anchored.Budget.anchoredResidualTarget squarefree (protectedAmbient current) sample epsilon
  /-- The retained residual target is positive. -/
  residualTargetPositive : 0 < residualTarget
  /-- The selected band radius is positive. -/
  radiusPositive : 0 < radius
  /-- The selected band radius does not exceed the requested tolerance. -/
  radiusLeRequested : radius <= epsilon

/-- Containment, winding, diagonal, track-initial and distance laws for a local residual-to-chordal output. -/
structure ResidualChordalStateLaws
    {p : CanonicalCoefficients.CoefficientPolynomial} {ambient : Box}
    (current : State.WindingOne.Basic.WindingOneState p ambient)
    (sample : Gaussian.Basic.Canonical) (epsilon radius : Fraction.Rational)
    (state : State.WindingOne.Basic.WindingOneState p ambient)
    (track : Track.Basic.WindingOneTrack p ambient) : Prop where
  /-- The new state box lies strictly inside the original state box. -/
  stateStrictCurrent : state.box.StrictInterior current.box
  /-- The retained state has raw quadrupled winding equal to four. -/
  windingFour : Winding.Box.Basic.quadrupledBoxWinding p state.box = 4
  /-- The retained box's squared diagonal is at most thirty-two times the selected radius squared. -/
  bandDiagonal : state.box.diagonalSq <= 32 * radius ^ 2
  /-- The retained box's squared diagonal is at most thirty-two times the requested tolerance squared. -/
  diagonalBound : state.box.diagonalSq <= 32 * epsilon ^ 2
  /-- The track's initial state is exactly the retained new state. -/
  trackInitial : track.initial = state
  /-- Every point in the retained box has squared Euclidean distance from the sample at most eighteen times the selected
    radius squared. -/
  bandNearSample : forall z, state.box.Contains z ->
    Gaussian.Norm.Basic.normSq (z - sample) <= 18 * radius ^ 2
  /-- Every point in the retained box has squared chordal distance from the sample at most eighteen times the requested
    tolerance squared. -/
  chordalBound : forall z, state.box.Contains z ->
    Affine.affineChordalSq sample z <= 18 * epsilon ^ 2

/-- Paper-facing output of the local residual converse.  Every field is
finite data or a proof about displayed rational data. -/
structure ResidualChordalResult
    {p : CanonicalCoefficients.CoefficientPolynomial} {ambient : Box} {degreeBound :
      Nat}
    (squarefree : SquarefreeCertificate p)
    (elimination : AxisSafeCuts.AxisEliminationCertificate p degreeBound)
    (current : State.WindingOne.Basic.WindingOneState p ambient)
    (sample : Gaussian.Basic.Canonical) (epsilon : Fraction.Rational) where
  /-- The retained residual threshold for the original sample and requested radius. -/
  residualTarget : Fraction.Rational
  /-- The actual radius selected for the retained Newton band. -/
  radius : Fraction.Rational
  /-- Residual-target and selected-radius positivity and tolerance laws. -/
  budgetLaws : ResidualChordalBudgetLaws squarefree current sample epsilon residualTarget radius
  /-- The shrinking track built from the retained new winding-one state. -/
  track : Track.Basic.WindingOneTrack p ambient
  /-- The original numerical state and the persistent CCL cursor on that same track. -/
  persistent : CCL.Persistent.Track.Basic.State track
  /-- Containment, winding, diagonal, initial-state and distance laws for the original numerical state. -/
  stateLaws : ResidualChordalStateLaws current sample epsilon radius persistent.numerical track

constructive_injectivity ResidualChordalResult

namespace ResidualChordalResult

variable {p : CanonicalCoefficients.CoefficientPolynomial} {ambient : Box} {degreeBound : Nat}
  {squarefree : SquarefreeCertificate p}
  {elimination : AxisSafeCuts.AxisEliminationCertificate p degreeBound}
  {current : State.WindingOne.Basic.WindingOneState p ambient}
  {sample : Gaussian.Basic.Canonical} {epsilon : Fraction.Rational}

/-- The original winding-one state stored in this residual's persistent cursor. -/
abbrev state (result : ResidualChordalResult squarefree elimination current sample epsilon) :=
  result.persistent.numerical

/-- The retained threshold is exactly the original anchored residual target. -/
theorem residualTarget_eq (result : ResidualChordalResult squarefree elimination current sample epsilon) :
    result.residualTarget =
      Newton.Restart.Anchored.Budget.anchoredResidualTarget squarefree (protectedAmbient current) sample epsilon :=
  result.budgetLaws.residualTarget_eq

/-- The retained residual target is positive. -/
theorem residualTargetPositive (result : ResidualChordalResult squarefree elimination current sample epsilon) :
    0 < result.residualTarget :=
  result.budgetLaws.residualTargetPositive

/-- The selected band radius is positive. -/
theorem radiusPositive (result : ResidualChordalResult squarefree elimination current sample epsilon) :
    0 < result.radius :=
  result.budgetLaws.radiusPositive

/-- The selected band radius does not exceed the requested tolerance. -/
theorem radiusLeRequested (result : ResidualChordalResult squarefree elimination current sample epsilon) :
    result.radius <= epsilon :=
  result.budgetLaws.radiusLeRequested

/-- The new state box lies strictly inside the original state box. -/
theorem stateStrictCurrent (result : ResidualChordalResult squarefree elimination current sample epsilon) :
    result.state.box.StrictInterior current.box :=
  result.stateLaws.stateStrictCurrent

/-- The retained state has raw quadrupled winding equal to four. -/
theorem windingFour (result : ResidualChordalResult squarefree elimination current sample epsilon) :
    Winding.Box.Basic.quadrupledBoxWinding p result.state.box = 4 :=
  result.stateLaws.windingFour

/-- The retained box's squared diagonal is at most thirty-two times the selected radius squared. -/
theorem bandDiagonal (result : ResidualChordalResult squarefree elimination current sample epsilon) :
    result.state.box.diagonalSq <= 32 * result.radius ^ 2 :=
  result.stateLaws.bandDiagonal

/-- The retained box's squared diagonal is at most thirty-two times the requested tolerance squared. -/
theorem diagonalBound (result : ResidualChordalResult squarefree elimination current sample epsilon) :
    result.state.box.diagonalSq <= 32 * epsilon ^ 2 :=
  result.stateLaws.diagonalBound

/-- The track's initial state is exactly the retained new state. -/
theorem trackInitial (result : ResidualChordalResult squarefree elimination current sample epsilon) :
    result.track.initial = result.state :=
  result.stateLaws.trackInitial

/-- Every point in the retained box has squared Euclidean distance from the sample at most eighteen times the selected
radius squared. -/
theorem bandNearSample (result : ResidualChordalResult squarefree elimination current sample epsilon) :
    forall z, result.state.box.Contains z ->
      Gaussian.Norm.Basic.normSq (z - sample) <= 18 * result.radius ^ 2 :=
  result.stateLaws.bandNearSample

/-- Every point in the retained box has squared chordal distance from the sample at most eighteen times the requested
tolerance squared. -/
theorem chordalBound (result : ResidualChordalResult squarefree elimination current sample epsilon) :
    forall z, result.state.box.Contains z ->
      Affine.affineChordalSq sample z <= 18 * epsilon ^ 2 :=
  result.stateLaws.chordalBound

/-- Every point of the retained residual box obeys the bound for the actual selected band radius. -/
theorem bandChordalBound (result : ResidualChordalResult squarefree elimination current sample epsilon)
    {z : Gaussian.Basic.Canonical} (inside : result.state.box.Contains z) :
    Affine.affineChordalSq sample z ≤ 18 * result.radius ^ 2 := by
  have near := result.bandNearSample z inside
  rw [Gaussian.Norm.Bounds.normSq_sub_symm] at near
  exact (Affine.affineChordalSq_le_normSq sample z).trans near

/-- Every later numerical reading on this cursor obeys the original residual's chordal bound. -/
theorem persistent_chordalBound (result : ResidualChordalResult squarefree elimination current sample epsilon)
    (next : CCL.Persistent.Track.Basic.State result.track) {z : Gaussian.Basic.Canonical}
    (inside : next.numerical.box.Contains z) :
    Affine.affineChordalSq sample z ≤ 18 * result.radius ^ 2 := by
  apply result.bandChordalBound
  rw [← result.trackInitial]
  exact next.numericalRefinesInitial.contains inside

/-- Each possible tail of the persistent cursor represents an affine candidate in the original residual band.

The bound uses the selected band radius, including after further bit or accuracy requests. -/
theorem candidate_near_sample (result : ResidualChordalResult squarefree elimination current sample epsilon)
    (next : CCL.Persistent.Track.Basic.State result.track) {tail : Gaussian.Basic.Canonical}
    (possible : Data.CCL.Transducer.Mode.Semantics.SemanticMode.possible next.cursor.machine.mode tail) :
    ∃ z, result.state.box.Contains z ∧
      (Data.CCL.Progressive.Cursor.Image.Machine.image next.cursor.machine tail).Equivalent
        (Geometry.Projective.Line.Proj.affine z) ∧
      Affine.affineChordalSq sample z ≤ 18 * result.radius ^ 2 := by
  obtain ⟨z, inside, represents⟩ := next.candidate_in_initial_box possible
  rw [result.trackInitial] at inside
  exact ⟨z, inside, represents, result.bandChordalBound inside⟩

/-- A single chordal clearance puts every later persistent numerical box in the displayed owner box. -/
theorem refines_of_boundaryGap (result : ResidualChordalResult squarefree elimination current sample epsilon)
    (next : CCL.Persistent.Track.Basic.State result.track) {owner : Box} (inside : owner.StrictContains sample)
    (paid : 18 * result.radius ^ 2 < Box.Interior.strictChordalGap owner sample) :
    next.numerical.box.Refines owner := by
  apply Box.Refines.of_contains
  intro z hz
  apply Box.Interior.contains_of_chordalSq_lt_boundaryGap inside
  rw [Affine.chordalSq_affine]
  exact (result.persistent_chordalBound next hz).trans_lt paid

/-- The original residual sample belongs to a later winding state when the selected band fits its chordal gap.

The clearance is measured at the actual overlap with the protected later box. The later track
may have started at a different numerical state of the same polynomial.
-/
theorem sample_inside_later_of_boundaryGap
    (result : ResidualChordalResult squarefree elimination current sample epsilon)
    (degreeAtLeastTwo : 2 ≤ p.natDegree) (track : Track.Basic.WindingOneTrack p ambient)
    (later : State.WindingOne.Basic.WindingOneState p ambient) (laterRefines : later.box.Refines current.box)
    (paid : let witness := result.state.box.overlapPoint (Track.Protected.protectedRefinement track later).box
      18 * result.radius ^ 2 < Box.Interior.strictChordalGap later.box witness) : later.box.Contains sample := by
  apply Newton.Restart.Persistence.sample_inside_later_of_chordalGap ⟨squarefree, degreeAtLeastTwo⟩ track
    current later result.state laterRefines (Box.Refinement.StrictInterior.refines result.stateStrictCurrent) sample
  intro witness inside
  rw [Geometry.Projective.Chordal.Basic.chordalSq_comm, Affine.chordalSq_affine]
  exact (result.bandChordalBound inside).trans_lt paid

end ResidualChordalResult

/-- The public residual observation distinguishes an exact displayed
Gaussian-rational zero from the genuinely approximate winding-box case. -/
inductive ResidualChordalObservation
    {p : CanonicalCoefficients.CoefficientPolynomial} {ambient : Box} {degreeBound :
      Nat}
    (squarefree : SquarefreeCertificate p)
    (elimination : AxisSafeCuts.AxisEliminationCertificate p degreeBound)
    (current : State.WindingOne.Basic.WindingOneState p ambient)
    (sample : Gaussian.Basic.Canonical) (epsilon : Fraction.Rational) : Type 1 where
  /-- Retain the exact zero evaluation of the displayed Gaussian sample. -/ | exact (evaluation : p.eval sample = 0)
  /-- Retain the nonzero evaluation witness and nearby winding-one state, track and residual-to-distance bounds. -/
  | band
      (nonzero : p.eval sample ≠ 0)
      (result : ResidualChordalResult squarefree elimination current sample
        epsilon)

constructive_injectivity ResidualChordalObservation

/-- The exact positive residual request used by the constructor. -/
def residualTarget
    {p : CanonicalCoefficients.CoefficientPolynomial} {ambient : Box}
    (squarefree : SquarefreeCertificate p)
    (current : State.WindingOne.Basic.WindingOneState p ambient)
    (sample : Gaussian.Basic.Canonical) (epsilon : Fraction.Rational) : Fraction.Rational :=
  Newton.Restart.Anchored.Budget.anchoredResidualTarget
    squarefree (protectedAmbient current) sample epsilon

/-- A strict interior sample and positive requested radius give a positive anchored residual target. -/
theorem residualTarget_pos
    {p : CanonicalCoefficients.CoefficientPolynomial} {ambient : Box}
    (squarefree : SquarefreeCertificate p)
    (current : State.WindingOne.Basic.WindingOneState p ambient)
    (sample : Gaussian.Basic.Canonical) (strict : current.box.StrictContains sample)
    {epsilon : Fraction.Rational} (epsilonPositive : 0 < epsilon) :
    0 < Basic.residualTarget squarefree current sample epsilon := by
  exact Newton.Restart.Anchored.Budget.anchoredResidualTarget_pos
    squarefree (protectedAmbient current) sample strict epsilonPositive

/-- A displayed strict-interior sample below the computed positive residual
target constructs a nearby winding-one box and an ordinary shrinking RAT.
Every displayed point in the new box has squared chordal distance at most
`18 * epsilon^2` from the sample. -/
def ofResidual
    {p : CanonicalCoefficients.CoefficientPolynomial} {ambient : Box} {degreeBound :
      Nat}
    (degreeAtLeastTwo : 2 <= p.natDegree)
    (squarefree : SquarefreeCertificate p)
    (elimination : AxisSafeCuts.AxisEliminationCertificate p degreeBound)
    (current : State.WindingOne.Basic.WindingOneState p ambient)
    (sample : Gaussian.Basic.Canonical) (strict : current.box.StrictContains sample)
    {epsilon : Fraction.Rational} (epsilonPositive : 0 < epsilon)
    (residualSmall : Gaussian.Norm.Basic.normSq (p.eval sample) <
      Basic.residualTarget squarefree current sample epsilon) :
    ResidualChordalResult squarefree elimination current sample epsilon := by
  let seed := Newton.Restart.Anchored.Seed.seedOfResidual squarefree
    elimination (protectedAmbient current) sample strict epsilonPositive
      residualSmall
  let state := seed.state degreeAtLeastTwo
  let track := seed.trackFromState degreeAtLeastTwo state rfl
  have radiusLe :=
    Newton.Restart.Anchored.Seed.seedOfResidual_radius_le_cap squarefree
      elimination (protectedAmbient current) sample strict epsilonPositive
        residualSmall
  have radiusSquareLe : seed.radius ^ 2 <= epsilon ^ 2 :=
    Fraction.Order.Arithmetic.pow_le_pow_direct seed.radiusPositive.le
      radiusLe 2
  have scaledRadiusSquare : 18 * seed.radius ^ 2 <= 18 * epsilon ^ 2 :=
    Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
      radiusSquareLe (by decide)
  have laws : ResidualChordalStateLaws current sample epsilon seed.radius state track := by
    have bandNear (z : Gaussian.Basic.Canonical) (inside : state.box.Contains z) :
        Gaussian.Norm.Basic.normSq (z - sample) ≤ 18 * seed.radius ^ 2 := by
      have distance := seed.band.normSq_sub_anchor_le
        seed.displacementSmall inside
      have anchor : seed.source.anchor = sample := by
        apply Gaussian.Basic.ext <;> rfl
      rw [anchor] at distance
      exact distance
    exact
      { stateStrictCurrent := seed.state_strict_current degreeAtLeastTwo
        windingFour := (seed.state degreeAtLeastTwo).rawWindingFour
        bandDiagonal := by
          simpa only [state, Newton.Restart.Seed.state,
            Newton.Restart.Seed.band] using
              seed.band.diagonalSq_le seed.radiusPositive
        diagonalBound := by
          have bandDiagonal := seed.band.diagonalSq_le seed.radiusPositive
          have scaled : 32 * seed.radius ^ 2 <= 32 * epsilon ^ 2 :=
            Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
              radiusSquareLe
                (Fraction.Cast.Order.natCast_pos_direct
                  (n := 32) (by decide)).le
          exact (by
            simpa only [state, Newton.Restart.Seed.state,
              Newton.Restart.Seed.band] using
                bandDiagonal.trans scaled)
        trackInitial := seed.trackFromState_initial degreeAtLeastTwo state rfl
        bandNearSample := bandNear
        chordalBound := by
          intro z inside
          have near := bandNear z inside
          rw [Gaussian.Norm.Bounds.normSq_sub_symm] at near
          exact (Affine.affineChordalSq_le_normSq sample z).trans (near.trans scaledRadiusSquare) }
  exact
    { residualTarget := Basic.residualTarget squarefree current sample epsilon
      radius := seed.radius
      budgetLaws :=
        { residualTarget_eq := rfl
          residualTargetPositive := residualTarget_pos squarefree current sample strict epsilonPositive
          radiusPositive := seed.radiusPositive
          radiusLeRequested := radiusLe }
      track := track
      persistent := { CCL.Persistent.Track.Basic.State.initial track with
        numerical := state
        numericalRefinesInitial := by
          rw [laws.trackInitial]
          exact Box.refines_refl _ }
      stateLaws := laws }

/-- Point-independent variant for an ordinarily contained sample.  The
boundary-clearance quarter first proves strict containment, then invokes the
same local constructor. -/
def ofUniformResidual
    {p : CanonicalCoefficients.CoefficientPolynomial} {ambient : Box} {degreeBound :
      Nat}
    (degreeAtLeastTwo : 2 <= p.natDegree)
    (squarefree : SquarefreeCertificate p)
    (elimination : AxisSafeCuts.AxisEliminationCertificate p degreeBound)
    (current : State.WindingOne.Basic.WindingOneState p ambient)
    (sample : Gaussian.Basic.Canonical) (contains : current.box.Contains sample)
    {epsilon : Fraction.Rational} (epsilonPositive : 0 < epsilon)
    (residualSmall : Gaussian.Norm.Basic.normSq (p.eval sample) <
      Newton.Restart.Uniform.Budget.uniformAnchoredResidualTarget
        squarefree (protectedAmbient current) epsilon) :
    ResidualChordalResult squarefree elimination current sample epsilon := by
  have localized :=
    Newton.Restart.Uniform.Anchored.uniform_residual_strict_and_anchored
      squarefree (protectedAmbient current) sample contains epsilonPositive
        residualSmall
  exact ofResidual degreeAtLeastTwo squarefree elimination current sample
    localized.1 epsilonPositive localized.2

/-- Exact evaluation is returned immediately; only a non-exact displayed
sample is packaged as a nearby winding-one band. -/
def observeOfResidual
    {p : CanonicalCoefficients.CoefficientPolynomial} {ambient : Box} {degreeBound :
      Nat}
    (degreeAtLeastTwo : 2 <= p.natDegree)
    (squarefree : SquarefreeCertificate p)
    (elimination : AxisSafeCuts.AxisEliminationCertificate p degreeBound)
    (current : State.WindingOne.Basic.WindingOneState p ambient)
    (sample : Gaussian.Basic.Canonical) (strict : current.box.StrictContains sample)
    {epsilon : Fraction.Rational} (epsilonPositive : 0 < epsilon)
    (residualSmall : Gaussian.Norm.Basic.normSq (p.eval sample) <
      Basic.residualTarget squarefree current sample epsilon) :
    ResidualChordalObservation squarefree elimination current sample epsilon :=
  if evaluation : p.eval sample = 0 then
    .exact evaluation
  else
    .band evaluation (ofResidual degreeAtLeastTwo squarefree elimination current sample
      strict epsilonPositive residualSmall)

/-- Point-independent public classifier for an ordinarily contained sample. -/
def observeOfUniformResidual
    {p : CanonicalCoefficients.CoefficientPolynomial} {ambient : Box} {degreeBound :
      Nat}
    (degreeAtLeastTwo : 2 <= p.natDegree)
    (squarefree : SquarefreeCertificate p)
    (elimination : AxisSafeCuts.AxisEliminationCertificate p degreeBound)
    (current : State.WindingOne.Basic.WindingOneState p ambient)
    (sample : Gaussian.Basic.Canonical) (contains : current.box.Contains sample)
    {epsilon : Fraction.Rational} (epsilonPositive : 0 < epsilon)
    (residualSmall : Gaussian.Norm.Basic.normSq (p.eval sample) <
      Newton.Restart.Uniform.Budget.uniformAnchoredResidualTarget
        squarefree (protectedAmbient current) epsilon) :
    ResidualChordalObservation squarefree elimination current sample epsilon :=
  if evaluation : p.eval sample = 0 then
    .exact evaluation
  else
    .band evaluation (ofUniformResidual degreeAtLeastTwo squarefree elimination current
      sample contains epsilonPositive residualSmall)
end Purelib.RootIsolation.Residual.Chordal.Basic

end

end
