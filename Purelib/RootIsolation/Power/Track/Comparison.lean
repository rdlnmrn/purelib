module

public import Purelib.RootIsolation.Power.Track.Value
public import Purelib.RootIsolation.Track.Comparison.Refinement
public import Purelib.RootIsolation.Power.Isolation
public import Purelib.Geometry.Rational.Box.Square.Centered
import Purelib.Approximation.Gaussian.Sequence.Name.Equivalence
import Purelib.Approximation.Gaussian.Process.Sampling
import Purelib.Approximation.Gaussian.Name.Sampling
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Fraction

/-!
# Operational power-root agreement inside one original winding owner

The shared finite winding comparison applies to every displayed power degree
at least two. The original residual tails and apartness preparation remain
attached to their input tracks throughout the comparison.
-/

public section

namespace Purelib.RootIsolation.Power.Track

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.RootIsolation
open Purelib.Polynomial
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Equivalence

/-- Strictly nested initial owners of one nonzero power polynomial give equivalent original root tails.

The complete finite squarefree input computes one retained elimination
certificate. The shared winding comparison uses that certificate and both
original apartness tail indices, without changing either input track.
-/
@[expose] def approximationEquivalent_of_initial_strict
    {parameter : Gaussian.Basic.Canonical} {degree : Nat.Positive.RootDegree}
    (nonzero : parameter ≠ 0) (degreeAtLeastTwo : 2 ≤ degree.value)
    {outerAmbient innerAmbient : Geometry.Rational.Box}
    (outer : Power.Track parameter degree outerAmbient)
    (inner : Power.Track parameter degree innerAmbient)
    (strict : inner.initial.box.StrictInterior outer.initial.box) :
    Equivalent outer.approximation inner.approximation :=
  let input := Power.Isolation.isolationInput nonzero degree degreeAtLeastTwo
  let elimination := input.elimination
  RootIsolation.Track.Comparison.approximationEquivalent_of_initial_strict input elimination
    (.canonical elimination) outer inner strict outer.baseIndex inner.baseIndex

/-- Strict initial-box containment identifies the original division-safe power-root names.

Both retained names are compared through their original tailed
approximations. Their original whole-ball apartness preparations preserve
that comparison and remain the same division certificates.
-/
@[expose] def rootEquivalent_of_initial_strict
    {parameter : Gaussian.Basic.Canonical} {degree : Nat.Positive.RootDegree}
    (nonzero : parameter ≠ 0) (degreeAtLeastTwo : 2 ≤ degree.value)
    {outerAmbient innerAmbient : Geometry.Rational.Box}
    (outer : Power.Track parameter degree outerAmbient)
    (inner : Power.Track parameter degree innerAmbient)
    (strict : inner.initial.box.StrictInterior outer.initial.box) :
    NamedEquivalent (root nonzero outer).name (root nonzero inner).name :=
  (NamedEquivalent.symm (outer.rawRoot.apartifyEquivalent (possibleApart nonzero outer))).trans
    ((Sequence.Name.Equivalence.approximationEquivalent_toNamed
      (approximationEquivalent_of_initial_strict nonzero degreeAtLeastTwo outer inner strict)).trans
      (inner.rawRoot.apartifyEquivalent (possibleApart nonzero inner)))

/-- Retained weak initial containment identifies the original division-safe power-root names.

Both original tail floors and apartness preparations are retained. One
common strict refinement uses the same inner track and original finite
power-polynomial elimination, including when the initial boxes coincide.
-/
@[expose] def rootEquivalent_of_initial_refines
    {parameter : Gaussian.Basic.Canonical} {degree : Nat.Positive.RootDegree}
    (nonzero : parameter ≠ 0) (degreeAtLeastTwo : 2 ≤ degree.value)
    {outerAmbient innerAmbient : Geometry.Rational.Box}
    (outer : Power.Track parameter degree outerAmbient) (inner : Power.Track parameter degree innerAmbient)
    (refines : inner.initial.box.Refines outer.initial.box) :
    NamedEquivalent (root nonzero outer).name (root nonzero inner).name :=
  let input := Power.Isolation.isolationInput nonzero degree degreeAtLeastTwo
  let elimination := input.elimination
  let original := RootIsolation.Track.Comparison.approximationEquivalent_of_initial_refines input elimination
    (.canonical elimination) outer inner refines outer.baseIndex inner.baseIndex
  (NamedEquivalent.symm (outer.rawRoot.apartifyEquivalent (possibleApart nonzero outer))).trans
    ((Sequence.Name.Equivalence.approximationEquivalent_toNamed original).trans
      (inner.rawRoot.apartifyEquivalent (possibleApart nonzero inner)))

/-- A retained derivative-small common box identifies both original division-safe power-root programs.

Both initial owners retain their own ambients, sample sequences, tail floors
and apartness preparations. The common support and derivative threshold give
operational agreement without selecting a new owner or an independent root.
-/
@[expose] def rootEquivalent_of_initial_commonSmall
    {parameter : Gaussian.Basic.Canonical} {degree : Nat.Positive.RootDegree}
    (nonzero : parameter ≠ 0) {ambient : Geometry.Rational.Box}
    (separation : Dense.Gaussian.Derivative.Separation.Basic.Certificate
      (Polynomial.Power.Gaussian.rootPolynomial parameter degree) ambient)
    {leftAmbient rightAmbient : Geometry.Rational.Box}
    (left : Power.Track parameter degree leftAmbient) (right : Power.Track parameter degree rightAmbient)
    (leftSupported : left.initial.box.Refines ambient) (rightSupported : right.initial.box.Refines ambient)
    (common : Geometry.Rational.Box) (leftCommon : left.initial.box.Refines common)
    (rightCommon : right.initial.box.Refines common)
    (small : common.diagonalSq <
      Dense.Gaussian.Derivative.Separation.Uniqueness.separatedUniquenessDiagonalThreshold ambient separation) :
    NamedEquivalent (root nonzero left).name (root nonzero right).name :=
  let original := RootIsolation.Track.Comparison.approximationEquivalent_of_initial_commonSmall
    (by rewrite [Polynomial.Power.Gaussian.rootPolynomial_degree]; exact degree.positive)
    separation left right leftSupported rightSupported common leftCommon rightCommon small
    left.baseIndex right.baseIndex
  (NamedEquivalent.symm (left.rawRoot.apartifyEquivalent (possibleApart nonzero left))).trans
    ((Sequence.Name.Equivalence.approximationEquivalent_toNamed original).trans
      (right.rawRoot.apartifyEquivalent (possibleApart nonzero right)))

/-- Radius-bounded interval samples and displacement keep their centres within three radii. -/
private theorem centres_close_of_samples {first last left right radius : Fraction.Rational}
    (firstLower : first - radius ≤ left) (firstUpper : left ≤ first + radius)
    (lastLower : last - radius ≤ right) (lastUpper : right ≤ last + radius)
    (differenceLower : -radius ≤ left - right) (differenceUpper : left - right ≤ radius) :
    first - 3 * radius ≤ last ∧ last ≤ first + 3 * radius := by
  have lowerSum := Order.Arithmetic.add_le_add_direct
    (Order.Arithmetic.add_le_add_direct firstLower differenceUpper) lastUpper
  have shiftedLower := Order.Arithmetic.sub_le_sub_right_direct lowerSum (left + 2 * radius)
  have lower : first - 3 * radius ≤ last := by
    calc
      first - 3 * radius = (first - radius + (left - right) + right) - (left + 2 * radius) := by ring1
      _ ≤ (left + radius + (last + radius)) - (left + 2 * radius) := shiftedLower
      _ = last := by ring1
  have upperSum := Order.Arithmetic.add_le_add_direct
    (Order.Arithmetic.add_le_add_direct lastLower differenceLower) firstUpper
  have shiftedUpper := Order.Arithmetic.sub_le_sub_right_direct upperSum (left - 2 * radius)
  have upper : last ≤ first + 3 * radius := by
    calc
      last = (last - radius + -radius + left) - (left - 2 * radius) := by ring1
      _ ≤ (right + (left - right) + (first + radius)) - (left - 2 * radius) := shiftedUpper
      _ = first + 3 * radius := by ring1
  exact ⟨lower, upper⟩

/-- Equivalent root programs in bounded-radius initial squares have centres within three common radii.

One finite comparison supplies actual possible readings of both original
root programs. Their retained initial-box support and the requested
quadrance bound compare both square centres, without selecting a completed
root or changing either track.
-/
theorem centres_close_of_rootEquivalent
    {parameter : Gaussian.Basic.Canonical} {degree : Nat.Positive.RootDegree}
    (nonzero : parameter ≠ 0) {leftAmbient rightAmbient : Geometry.Rational.Box}
    (left : Power.Track parameter degree leftAmbient) (right : Power.Track parameter degree rightAmbient)
    (first last : Gaussian.Basic.Canonical)
    (leftRadius rightRadius : Fraction.Rational) (leftPositive : 0 < leftRadius) (rightPositive : 0 < rightRadius)
    (leftBox : left.initial.box =
      Geometry.Rational.Box.Square.Centered.Affine.centeredSquare first leftRadius leftPositive.le)
    (rightBox : right.initial.box =
      Geometry.Rational.Box.Square.Centered.Affine.centeredSquare last rightRadius rightPositive.le)
    (radius : Fraction.Rational) (positive : 0 < radius) (leftLe : leftRadius ≤ radius) (rightLe : rightRadius ≤ radius)
    (equivalent : NamedEquivalent (root nonzero left).name (root nonzero right).name) :
    (Geometry.Rational.Box.Square.Centered.Affine.centeredSquare first (3 * radius)
      (Order.Arithmetic.mul_nonneg_direct (by decide) positive.le)).Contains last := by
  let comparison := equivalent.compare 0 0 (radius ^ 2) (Order.Arithmetic.pow_pos_direct positive 2)
  let leftName := (root nonzero left).name
  let rightName := (root nonzero right).name
  let u := (Name.Sampling.approximation leftName).sample comparison.leftIndex
  let v := (Name.Sampling.approximation rightName).sample comparison.rightIndex
  have leftInside : left.initial.box.Contains u := root_possible_inside_initial nonzero left leftName.state
    (Process.Sampling.witnessAt_possible_start leftName.process leftName.state comparison.leftIndex)
  have rightInside : right.initial.box.Contains v := root_possible_inside_initial nonzero right rightName.state
    (Process.Sampling.witnessAt_possible_start rightName.process rightName.state comparison.rightIndex)
  have close : Gaussian.Norm.Basic.normSq (u - v) < radius ^ 2 := comparison.close (Nat.le_refl _) (Nat.le_refl _)
  have coordinates := Gaussian.Norm.Bounds.coordinate_bounds_of_normSq_le positive.le close.le
  rewrite [leftBox] at leftInside
  rewrite [rightBox] at rightInside
  change first.re - leftRadius ≤ u.re ∧ u.re ≤ first.re + leftRadius ∧
    first.im - leftRadius ≤ u.im ∧ u.im ≤ first.im + leftRadius at leftInside
  change last.re - rightRadius ≤ v.re ∧ v.re ≤ last.re + rightRadius ∧
    last.im - rightRadius ≤ v.im ∧ v.im ≤ last.im + rightRadius at rightInside
  change -radius ≤ u.re - v.re ∧ u.re - v.re ≤ radius ∧
    -radius ≤ u.im - v.im ∧ u.im - v.im ≤ radius at coordinates
  have widen {center sample ownRadius : Fraction.Rational} (paid : ownRadius ≤ radius)
      (lower : center - ownRadius ≤ sample) (upper : sample ≤ center + ownRadius) :
      center - radius ≤ sample ∧ sample ≤ center + radius :=
    ⟨(Order.Arithmetic.sub_le_sub_left_direct paid center).trans lower,
      upper.trans (Order.Arithmetic.add_le_add_direct (Fraction.Order.Basic.le_refl center) paid)⟩
  have leftReal := widen leftLe leftInside.1 leftInside.2.1
  have rightReal := widen rightLe rightInside.1 rightInside.2.1
  have leftImaginary := widen leftLe leftInside.2.2.1 leftInside.2.2.2
  have rightImaginary := widen rightLe rightInside.2.2.1 rightInside.2.2.2
  have realBounds := centres_close_of_samples leftReal.1 leftReal.2 rightReal.1 rightReal.2
    coordinates.1 coordinates.2.1
  have imaginaryBounds := centres_close_of_samples leftImaginary.1 leftImaginary.2
    rightImaginary.1 rightImaginary.2 coordinates.2.2.1 coordinates.2.2.2
  exact ⟨realBounds.1, realBounds.2, imaginaryBounds.1, imaginaryBounds.2⟩

end Purelib.RootIsolation.Power.Track
