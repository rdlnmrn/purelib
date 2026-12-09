module

import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence
public import Purelib.Curves.Superelliptic.Charts.Linear.Sphere
public import Purelib.Curves.Superelliptic.Charts.Branch.Progressive.Terminal
import Purelib.Data.List.DependentProduct
import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.Curves.Superelliptic.Basic
import Purelib.Curves.Superelliptic.Charts.Linear
import Purelib.Curves.Superelliptic.Charts.Linear.Images
import Purelib.Curves.Superelliptic.Charts.Linear.Boundary
import Purelib.Curves.Superelliptic.Charts.Branch.Progressive
import Purelib.Topology.Polygon.Stokes
import Purelib.Approximation.Gaussian.Sequence.Equivalence
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Geometric.Apart
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Rational.Affine.Segment
import Purelib.Geometry.Rational.Affine.ReciprocalRadial
import Purelib.Geometry.Rational.Box.Square.Cap
import Purelib.Geometry.Rational.Box.Square.Corners
import Purelib.Geometry.Rational.Box.Square.Symmetric.Norm
import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Polynomial.Dense.Gaussian.Roots.Linear
import Purelib.Polynomial.Dense.Gaussian.Roots.Linear.Coordinates
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Conjugate.Arithmetic
import Purelib.Data.Gaussian.Scale
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Fraction

/-!
# Independently prepared queries on the original linear square-sphere seams

Actual saved inverse families on a common component are compared from
scalar input readbacks. The original finite inverse comparison retains both
outputs and their independent residual floors. Nonzero fan images compare
through their supplied terminal caches; no inverse or image is prepared here.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.LinearCharts

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Affine
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Equivalence (Equivalent NamedEquivalent)
open Purelib.Data.Fin.Cyclic
open Purelib.Curves.Superelliptic.Branches.Neighborhoods (Progressive)

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} [Curve.Bounds curve] {degree : curve.polynomial.natDegree = 1}
  {saved : LinearCharts curve degree}

/-- The original two finite faces read their common diagonal at their own endpoint clocks.

The first triangle uses its first-to-third edge, with inner clock one.
The second uses its first-to-second edge, with inner clock zero. Both
read the same corner-zero to corner-two point; their boundary occurrences
retain their original opposite orientations.
-/
theorem finite_diagonal (saved : LinearCharts curve degree) (time : UnitParameter) :
    saved.finitePoint 0 time ⟨1, by decide, by decide⟩ =
      saved.finitePoint 1 time ⟨0, by decide, by decide⟩ := by
  change Affine.Triangle.point (Box.Square.corner saved.radius 0) (Box.Square.corner saved.radius 1)
      (Box.Square.corner saved.radius 2) time.val 1 =
    Affine.Triangle.point (Box.Square.corner saved.radius 0) (Box.Square.corner saved.radius 2)
      (Box.Square.corner saved.radius 3) time.val 0
  exact (Affine.Triangle.point_last _ _ _ time.val).trans
    (congrArg (fun endpoint : Canonical =>
      Affine.line (Box.Square.corner saved.radius 0) (endpoint - Box.Square.corner saved.radius 0) time.val)
        (Affine.line_zero (Box.Square.corner saved.radius 2)
          (Box.Square.corner saved.radius 3 - Box.Square.corner saved.radius 2))).symm

namespace FiniteQuery

/-- Both independently prepared finite inputs read the same actual retained diagonal point. -/
theorem diagonal_input_sample {time : UnitParameter}
    (first : saved.FiniteQuery 0 time ⟨1, by decide, by decide⟩)
    (second : saved.FiniteQuery 1 time ⟨0, by decide, by decide⟩) (stage : Nat) :
    first.input.sample stage = second.input.sample stage :=
  (first.input_sample stage).trans
    (first.point_eq.trans ((saved.finite_diagonal time).trans
      (second.point_eq.symm.trans (second.input_sample stage).symm)))

/-- Both actual finite terminal channels agree on the original internal diagonal.

The two queries retain their independent original inputs, power caches and
terminals. The original diagonal clock law derives sample agreement
internally; the terminal comparison returns both actual named comparisons
before any tolerance request.
-/
def diagonal_equivalent {time : UnitParameter}
    (first : saved.FiniteQuery 0 time ⟨1, by decide, by decide⟩)
    (second : saved.FiniteQuery 1 time ⟨0, by decide, by decide⟩) :
    NamedEquivalent first.terminal.image.1.name second.terminal.image.1.name ×
      NamedEquivalent first.terminal.image.2.name second.terminal.image.2.name :=
  Progressive.Terminal.equivalent_of_samples (data := saved.data) (center := saved.data.point) (exponent := sheets)
    first.input second.input first.terminal second.terminal (fun stage => first.diagonal_input_sample second stage)

end FiniteQuery

/-- Adjacent original fan faces read the same radial edge with their endpoint clocks reversed.

The first face uses its original side finish and the next face uses its
original side start. Their bounded labels agree in the fixed four-edge
cycle, including the last-to-first join. No source chord is substituted.
-/
theorem fan_radial (saved : LinearCharts curve degree) (side : Fin 4) (radial : UnitParameter) :
    saved.fanPoint side radial ⟨0, by decide, by decide⟩ =
      saved.fanPoint (Successor.cyclicSuccessor (by decide) side) radial ⟨1, by decide, by decide⟩ := by
  have joined : (Box.Square.edge side).finish =
      (Box.Square.edge (Successor.cyclicSuccessor (by decide) side)).start :=
    (by decide : ∀ side : Fin 4, (Box.Square.edge side).finish =
      (Box.Square.edge (Successor.cyclicSuccessor (Nat.zero_lt_succ 3) side)).start) side
  have firstSource := (ReciprocalRadial.source_eq_line
    (Box.Square.corner saved.radius (Box.Square.edge side).finish)
    (Box.Square.corner saved.radius (Box.Square.edge side).start) 0).trans (Affine.line_zero _ _)
  have secondSource := (ReciprocalRadial.source_eq_line
    (Box.Square.corner saved.radius
      (Box.Square.edge (Successor.cyclicSuccessor (by decide) side)).finish)
    (Box.Square.corner saved.radius
      (Box.Square.edge (Successor.cyclicSuccessor (by decide) side)).start) 1).trans (Affine.line_one _ _)
  change Gaussian.Scale.scale radial.val (ReciprocalRadial.source _ _ 0)⁻¹ =
    Gaussian.Scale.scale radial.val (ReciprocalRadial.source _ _ 1)⁻¹
  exact congrArg (fun point : Canonical => Gaussian.Scale.scale radial.val point⁻¹)
    (firstSource.trans ((congrArg (Box.Square.corner saved.radius) joined).trans secondSource.symm))

namespace FanQuery

/-- Independent actual fan inputs read the same original adjacent radial edge at each stage. -/
theorem radial_input_sample {side : Fin 4} {radial : UnitParameter}
    (first : saved.FanQuery side radial ⟨0, by decide, by decide⟩)
    (second : saved.FanQuery (Successor.cyclicSuccessor (by decide) side) radial ⟨1, by decide, by decide⟩)
    (stage : Nat) : first.input.sample stage = second.input.sample stage :=
  (first.input_sample stage).trans
    (first.point_eq.trans ((saved.fan_radial side radial).trans
      (second.point_eq.symm.trans (second.input_sample stage).symm)))

/-- Compare both actual inverse-unit outputs on the same original adjacent radial edge.

The two target streams are identified through their scalar displaced-target
readbacks. The original inverse comparison consumes both saved source
outputs; the existing same-source return comparisons retain both returned
outputs, with their independent starts and paid later-stage floors.
-/
def radial_equivalent {side : Fin 4} {radial : UnitParameter}
    (first : saved.FanQuery side radial ⟨0, by decide, by decide⟩)
    (second : saved.FanQuery (Successor.cyclicSuccessor (by decide) side) radial ⟨1, by decide, by decide⟩) :
    NamedEquivalent first.inverse.source.unit.toApproximation.toNamed
      second.inverse.source.unit.toApproximation.toNamed ×
    NamedEquivalent first.inverse.unit.toApproximation.toNamed second.inverse.unit.toApproximation.toNamed := by
  let firstSource := first.inverse.source
  let secondSource := second.inverse.source
  have targets : Equivalent firstSource.target.toApproximation secondSource.target.toApproximation :=
    Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ (by
      intro stage
      change firstSource.target.sample stage = secondSource.target.sample stage
      exact (firstSource.target_sample stage).trans
        ((congrArg (saved.data.inverseUnitTarget sheets) (first.radial_input_sample second stage)).trans
          (secondSource.target_sample stage).symm))
  exact first.inverse.equivalent_of_inputs second.inverse degree targets

/-- Both actual inverse outputs agree at any two original fan apex occurrences.

Each input reads its saved zero point, independently of its side and source
clock. The same original inverse neighborhood compares the actual target
streams and stored outputs; no new origin, inverse or affine image is built.
-/
def apex_pair_equivalent {firstSide secondSide : Fin 4} {firstClock secondClock : UnitParameter}
    (first : saved.FanQuery firstSide ⟨0, by decide, by decide⟩ firstClock)
    (second : saved.FanQuery secondSide ⟨0, by decide, by decide⟩ secondClock) :
    NamedEquivalent first.inverse.source.unit.toApproximation.toNamed
      second.inverse.source.unit.toApproximation.toNamed ×
    NamedEquivalent first.inverse.unit.toApproximation.toNamed second.inverse.unit.toApproximation.toNamed := by
  have inputs (stage : Nat) : first.input.sample stage = second.input.sample stage :=
    (first.input_sample stage).trans
      (first.point_eq.trans ((saved.fan_apex firstSide firstClock).trans
        ((saved.fan_apex secondSide secondClock).symm.trans
          (second.point_eq.symm.trans (second.input_sample stage).symm))))
  let firstSource := first.inverse.source
  let secondSource := second.inverse.source
  have targets : Equivalent firstSource.target.toApproximation secondSource.target.toApproximation :=
    Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ (by
      intro stage
      change firstSource.target.sample stage = secondSource.target.sample stage
      exact (firstSource.target_sample stage).trans
        ((congrArg (saved.data.inverseUnitTarget sheets) (inputs stage)).trans
          (secondSource.target_sample stage).symm))
  exact first.inverse.equivalent_of_inputs second.inverse degree targets

/-- Independently retained nonzero fan images agree in both channels along an original radial edge.

The supplied image values retain their own reciprocal and terminal caches.
Exact scalar reciprocal samples identify the terminal inputs, while the
original terminal power and affine readbacks compare x. The already saved
image comparisons transport those two comparisons to the actual images.
-/
def radial_images_equivalent {side : Fin 4} {radial : UnitParameter}
    {first : saved.FanQuery side radial ⟨0, by decide, by decide⟩}
    {second : saved.FanQuery (Successor.cyclicSuccessor (by decide) side) radial ⟨1, by decide, by decide⟩}
    (firstImage : first.AffineImage) (secondImage : second.AffineImage) :
    NamedEquivalent firstImage.images.names.image.1.name secondImage.images.names.image.1.name ×
      NamedEquivalent firstImage.images.names.image.2.name secondImage.images.names.image.2.name := by
  let firstImages := firstImage.images
  let secondImages := secondImage.images
  let firstTerminal := firstImages.samples.terminal
  let secondTerminal := secondImages.samples.terminal
  have inputs (stage : Nat) : firstImages.samples.reciprocal.sample stage =
      secondImages.samples.reciprocal.sample stage :=
    (firstImages.samples.reciprocal_sample stage).trans
      ((congrArg (fun point : Canonical => 1 / point) (first.radial_input_sample second stage)).trans
        (secondImages.samples.reciprocal_sample stage).symm)
  let comparisons := Progressive.Terminal.equivalent_of_samples
    (data := saved.data) (center := saved.data.point) (exponent := sheets)
    firstImages.samples.reciprocal secondImages.samples.reciprocal firstTerminal secondTerminal inputs
  exact ⟨firstImage.equivalent.1.trans (comparisons.1.trans secondImage.equivalent.1.symm),
    firstImage.equivalent.2.trans (comparisons.2.trans secondImage.equivalent.2.symm)⟩

/-- An actual nonzero fan image agrees with a supplied original finite query at its reciprocal point.

The input programs and both terminal caches remain supplied values. The
saved affine image's original apartness proves reciprocal involution,
while its retained channel comparisons and the original terminal sample
comparison preserve the independent arithmetic states and request clocks.
-/
def affine_equivalent_finite {side : Fin 4} {outer inner : UnitParameter}
    {fan : saved.FanQuery side outer inner} (image : fan.AffineImage)
    {half : Fin 2} {finiteOuter finiteInner : UnitParameter}
    (finite : saved.FiniteQuery half finiteOuter finiteInner)
    (reciprocal : fan.point = finite.point⁻¹) :
    NamedEquivalent image.images.names.image.1.name finite.terminal.image.1.name ×
      NamedEquivalent image.images.names.image.2.name finite.terminal.image.2.name := by
  let images := image.images
  have fanNonzero : fan.point ≠ 0 := fun zero =>
    fan.input.sample_nonzero image.sourceApart 0 ((fan.input_sample 0).trans zero)
  have finiteNonzero : finite.point ≠ 0 := by
    intro zero
    have inverseZero : (0 : Canonical)⁻¹ = 0 :=
      (Gaussian.Field.inv_eq 0).trans Gaussian.Field.inv_zero
    exact fanNonzero (reciprocal.trans
      ((congrArg (fun point : Canonical => point⁻¹) zero).trans inverseZero))
  have inputs (stage : Nat) : images.samples.reciprocal.sample stage = finite.input.sample stage :=
    (images.samples.reciprocal_sample stage).trans
      ((Gaussian.Basic.one_mul _).trans
        ((congrArg (fun point : Canonical => point⁻¹) ((fan.input_sample stage).trans reciprocal)).trans
          ((Gaussian.Basic.Canonical.inv_inv_nonzero finite.point finiteNonzero).trans
            (finite.input_sample stage).symm)))
  let comparisons := Progressive.Terminal.equivalent_of_samples
    (data := saved.data) (center := saved.data.point) (exponent := sheets)
    images.samples.reciprocal finite.input images.samples.terminal finite.terminal inputs
  exact ⟨image.equivalent.1.trans comparisons.1, image.equivalent.2.trans comparisons.2⟩

end FanQuery

namespace FanPreparation

open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Data.Rat.Fraction (Rational)

variable {side : Fin 4} {firstClocks secondClocks : GeometricApproximation}
  {firstUnit : ∀ stage, 0 ≤ (firstClocks.sample stage).re ∧ (firstClocks.sample stage).re ≤ 1 ∧
    0 ≤ (firstClocks.sample stage).im ∧ (firstClocks.sample stage).im ≤ 1}
  {secondUnit : ∀ stage, 0 ≤ (secondClocks.sample stage).re ∧ (secondClocks.sample stage).re ≤ 1 ∧
    0 ≤ (secondClocks.sample stage).im ∧ (secondClocks.sample stage).im ≤ 1}

/-- Actual cached reciprocal readings agree at one shared radial-edge observation.

The supplied tangential readings select zero on the original side and one
on its cyclic successor. The original radial-edge law identifies those
same endpoint inverses; the two retained reciprocal readbacks link the
actual source programs without preparing either inverse again.
-/
theorem radial_reciprocal_sample
    (first : saved.FanPreparation side firstClocks firstUnit)
    (second : saved.FanPreparation (Successor.cyclicSuccessor (by decide) side) secondClocks secondUnit)
    (stage : Nat) (firstBoundary : (firstClocks.sample stage).im = 0)
    (secondBoundary : (secondClocks.sample stage).im = 1) :
    first.reciprocal.sample stage = second.reciprocal.sample stage := by
  let next := Successor.cyclicSuccessor (by decide) side
  have firstSource : first.source.sample stage = ReciprocalRadial.source
      (Box.Square.corner saved.radius (Box.Square.edge side).finish)
      (Box.Square.corner saved.radius (Box.Square.edge side).start) 0 :=
    (source_sample first stage).trans (congrArg (ReciprocalRadial.source
      (Box.Square.corner saved.radius (Box.Square.edge side).finish)
      (Box.Square.corner saved.radius (Box.Square.edge side).start)) firstBoundary)
  have secondSource : second.source.sample stage = ReciprocalRadial.source
      (Box.Square.corner saved.radius (Box.Square.edge next).finish)
      (Box.Square.corner saved.radius (Box.Square.edge next).start) 1 :=
    (source_sample second stage).trans (congrArg (ReciprocalRadial.source
      (Box.Square.corner saved.radius (Box.Square.edge next).finish)
      (Box.Square.corner saved.radius (Box.Square.edge next).start)) secondBoundary)
  have boundary : (ReciprocalRadial.source
      (Box.Square.corner saved.radius (Box.Square.edge side).finish)
      (Box.Square.corner saved.radius (Box.Square.edge side).start) 0)⁻¹ =
      (ReciprocalRadial.source (Box.Square.corner saved.radius (Box.Square.edge next).finish)
        (Box.Square.corner saved.radius (Box.Square.edge next).start) 1)⁻¹ :=
    (ReciprocalRadial.outer _ _ 0).symm.trans
      ((saved.fan_radial side ⟨1, by decide, by decide⟩).trans (ReciprocalRadial.outer _ _ 1))
  exact (reciprocal_sample first stage).trans
    ((congrArg (fun point : Canonical => point⁻¹) firstSource).trans
      (boundary.trans ((congrArg (fun point : Canonical => point⁻¹) secondSource).symm.trans
        (reciprocal_sample second stage).symm)))

/-- Actual radial inputs agree at a shared-edge observation of the same supplied radial program.

The two clock owners remain distinct. Their scalar radial readbacks name
one supplied program at this stage, and their actual reciprocal readings
use the original adjacent-side join. This is a single-reading law only.
-/
theorem radial_input_sample (radial : GeometricApproximation)
    (first : saved.FanPreparation side firstClocks firstUnit)
    (second : saved.FanPreparation (Successor.cyclicSuccessor (by decide) side) secondClocks secondUnit)
    (stage : Nat) (firstRadial : (firstClocks.sample stage).re = (radial.sample stage).re)
    (secondRadial : (secondClocks.sample stage).re = (radial.sample stage).re)
    (firstBoundary : (firstClocks.sample stage).im = 0) (secondBoundary : (secondClocks.sample stage).im = 1) :
    first.input.sample stage = second.input.sample stage :=
  (input_product_sample first stage).trans
    ((congrArg₂ (fun clock : Rational => fun value : Canonical => Gaussian.Scale.scale clock value)
      (firstRadial.trans secondRadial.symm)
      (radial_reciprocal_sample first second stage firstBoundary secondBoundary)).trans
        (input_product_sample second stage).symm)

/-- Compare both original inverse units and actual product parameters across a varying radial edge.

Both preparations and the shared radial program are retained input values.
The all-stage boundary-clock identities derive input and target agreement
internally. The original inverse comparison is constructed once, and its
source-unit comparison feeds the existing pointwise-product comparison on
both actual saved parameter programs. Radial zero needs no apartness.
-/
def radial_equivalent (radial : GeometricApproximation)
    (first : saved.FanPreparation side firstClocks firstUnit)
    (second : saved.FanPreparation (Successor.cyclicSuccessor (by decide) side) secondClocks secondUnit)
    (firstRadial : ∀ stage, (firstClocks.sample stage).re = (radial.sample stage).re)
    (secondRadial : ∀ stage, (secondClocks.sample stage).re = (radial.sample stage).re)
    (firstBoundary : ∀ stage, (firstClocks.sample stage).im = 0)
    (secondBoundary : ∀ stage, (secondClocks.sample stage).im = 1) :
    NamedEquivalent first.inverse.source.unit.toApproximation.toNamed
      second.inverse.source.unit.toApproximation.toNamed ×
    NamedEquivalent first.inverse.unit.toApproximation.toNamed second.inverse.unit.toApproximation.toNamed ×
    NamedEquivalent first.inverse.parameter.toApproximation.toNamed
      second.inverse.parameter.toApproximation.toNamed := by
  let firstInverse := inverse first
  let secondInverse := inverse second
  let firstSource := firstInverse.source
  let secondSource := secondInverse.source
  have inputs (stage : Nat) : first.input.sample stage = second.input.sample stage :=
    radial_input_sample radial first second stage (firstRadial stage) (secondRadial stage)
      (firstBoundary stage) (secondBoundary stage)
  have targets : Equivalent firstSource.target.toApproximation secondSource.target.toApproximation :=
    Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ (by
      intro stage
      change firstSource.target.sample stage = secondSource.target.sample stage
      exact (firstSource.target_sample stage).trans
        ((congrArg (saved.data.inverseUnitTarget sheets) (inputs stage)).trans
          (secondSource.target_sample stage).symm))
  let comparisons := firstInverse.equivalent_of_inputs secondInverse degree targets
  have firstProduct (stage : Nat) : firstInverse.parameter.toApproximation.sample stage =
      firstSource.unit.toApproximation.sample stage * first.input.toApproximation.sample stage :=
    (firstInverse.parameter_sample stage).trans (Gaussian.Basic.mul_comm _ _)
  have secondProduct (stage : Nat) : secondInverse.parameter.toApproximation.sample stage =
      secondSource.unit.toApproximation.sample stage * first.input.toApproximation.sample stage :=
    (secondInverse.parameter_sample stage).trans
      ((congrArg (fun point : Canonical => point * secondSource.unit.sample stage) (inputs stage).symm).trans
        (Gaussian.Basic.mul_comm _ _))
  let parameters := Name.Coherent.Arithmetic.Product.Congruence.pointwiseMul_respects
    firstSource.unit.toApproximation secondSource.unit.toApproximation first.input.toApproximation
    firstInverse.parameter.toApproximation secondInverse.parameter.toApproximation comparisons.1
    firstProduct secondProduct
  exact ⟨comparisons.1, comparisons.2, parameters⟩

end FanPreparation

namespace OuterQuery

/-- An independently prepared fan input reads the actual saved outer-contact reciprocal stream. -/
theorem fan_input_sample_eq {side : Fin 4} {time : UnitParameter}
    (contact : saved.OuterQuery side time)
    (fan : saved.FanQuery side ⟨1, by decide, by decide⟩
      ⟨1 - time.val, Order.Arithmetic.sub_nonneg_direct time.property.2,
        (Order.Arithmetic.sub_le_sub_left_direct time.property.1 1).trans_eq (by ring1)⟩)
    (stage : Nat) : fan.input.sample stage = contact.fanInput.sample stage :=
  (fan.input_sample stage).trans (fan.point_eq.trans (contact.fan_input_sample stage).symm)

/-- Compare the actual independent fan inverse with both saved outer-contact inverse outputs.

The actual source streams agree by the original outer radial readback.
Their displaced target laws therefore identify the inputs of the same
original inverse neighborhood. The comparison consumes both supplied
source outputs and both original same-source return comparisons.
-/
def fan_inverse_equivalent {side : Fin 4} {time : UnitParameter}
    (contact : saved.OuterQuery side time)
    (fan : saved.FanQuery side ⟨1, by decide, by decide⟩
      ⟨1 - time.val, Order.Arithmetic.sub_nonneg_direct time.property.2,
        (Order.Arithmetic.sub_le_sub_left_direct time.property.1 1).trans_eq (by ring1)⟩) :
    NamedEquivalent fan.inverse.source.unit.toApproximation.toNamed
      contact.fanInverse.source.unit.toApproximation.toNamed ×
    NamedEquivalent fan.inverse.unit.toApproximation.toNamed contact.fanInverse.unit.toApproximation.toNamed := by
  let firstSource := fan.inverse.source
  let secondSource := contact.fanInverse.source
  have targets : Equivalent firstSource.target.toApproximation secondSource.target.toApproximation :=
    Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ (by
      intro stage
      change firstSource.target.sample stage = secondSource.target.sample stage
      exact (firstSource.target_sample stage).trans
        ((congrArg (saved.data.inverseUnitTarget sheets) (contact.fan_input_sample_eq fan stage)).trans
          (secondSource.target_sample stage).symm))
  exact fan.inverse.equivalent_of_inputs contact.fanInverse degree targets

/-- An independently retained fan image agrees with the actual supplied finite terminal on the outer seam.

The same finite input floor proves reciprocal involution pointwise for the
saved reciprocal streams. The original terminal readbacks identify the
actual affine x outputs; the saved image comparisons retain both channels.
No inverse, reciprocal program, image or finite terminal is prepared here.
-/
def fan_images_equivalent {side : Fin 4} {time : UnitParameter}
    (contact : saved.OuterQuery side time)
    {fan : saved.FanQuery side ⟨1, by decide, by decide⟩
      ⟨1 - time.val, Order.Arithmetic.sub_nonneg_direct time.property.2,
        (Order.Arithmetic.sub_le_sub_left_direct time.property.1 1).trans_eq (by ring1)⟩}
    (image : fan.AffineImage) :
    NamedEquivalent image.images.names.image.1.name contact.finite.terminal.image.1.name ×
      NamedEquivalent image.images.names.image.2.name contact.finite.terminal.image.2.name := by
  have finiteRead : contact.finite.point = Box.Square.edgePoint saved.radius side time.val :=
    contact.finite.point_eq.trans contact.selected.2.property.2.2.2.2
  have reciprocal : fan.point = contact.finite.point⁻¹ :=
    fan.point_eq.trans ((saved.fan_outer side time).trans
      (congrArg (fun point : Canonical => point⁻¹) finiteRead.symm))
  exact FanQuery.affine_equivalent_finite image contact.finite reciprocal

end OuterQuery

section SideContacts

open Purelib.Topology.Polygon
open Purelib.Geometry.Rational.Box.Square
open Purelib.Data.Fin (cases_induction)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)

/-- Reverse an original rational unit clock, retaining its two scalar bounds. -/
@[expose] def reverseTime (time : UnitParameter) : UnitParameter :=
  ⟨1 - time.val, Order.Arithmetic.sub_nonneg_direct time.property.2,
    (Order.Arithmetic.sub_le_sub_left_direct time.property.1 1).trans_eq (by ring1)⟩

/-- Two clock reversals recover the same original bounded parameter. -/
theorem reverseTime_reverseTime (time : UnitParameter) : reverseTime (reverseTime time) = time := by
  apply Subtype.ext
  change 1 - (1 - time.val) = time.val
  ring1

/-- Read the original two face clocks along one positively directed triangle side.

The closing side runs from the third vertex to the first, so its outer
clock is reversed. The other two sides use their original zero or unit
endpoint clocks without changing the supplied side parameter.
-/
@[expose] def sideClocks (side : Fin 3) (time : UnitParameter) : UnitParameter × UnitParameter :=
  if side.val = 0 then (time, ⟨0, by decide, by decide⟩)
  else if side.val = 1 then (⟨1, by decide, by decide⟩, time)
  else (reverseTime time, ⟨1, by decide, by decide⟩)

/-- The original paired-side clocks in a common directed contact parameter.

True reads the opposite occurrence at the reversed local side time. The
radial pair retains the same actual radial parameter on both faces, and
the outer pair retains the original reversed fan source clock.
-/
@[expose] def pairClocks (pair : Sphere.SidePair) (reversed : Bool) (time : UnitParameter) :
    UnitParameter × UnitParameter :=
  match pair with
  | .inl _ =>
    if reversed then (reverseTime time, ⟨0, by decide, by decide⟩)
    else (reverseTime time, ⟨1, by decide, by decide⟩)
  | .inr (.inl _) =>
    if reversed then (time, ⟨1, by decide, by decide⟩) else (time, ⟨0, by decide, by decide⟩)
  | .inr (.inr side) =>
    if reversed then (⟨1, by decide, by decide⟩, reverseTime time)
    else sideClocks (Sphere.outerSide side) time

/-- Every paired reading uses the same signed occurrence's original local side clock. -/
theorem pairClocks_eq (pair : Sphere.SidePair) (reversed : Bool) (time : UnitParameter) :
    pairClocks pair reversed time = sideClocks (Sphere.pairOccurrence pair reversed).2
      (if reversed then reverseTime time else time) := by
  cases pair with
  | inl value => cases value; cases reversed <;> rfl
  | inr kind =>
    cases kind with
    | inl side =>
      cases reversed with
      | false => rfl
      | true =>
        exact congrArg (fun outer : UnitParameter => (outer, (⟨1, by decide, by decide⟩ : UnitParameter)))
          (reverseTime_reverseTime time).symm
    | inr side => cases reversed <;> rfl

/-- Every original signed side is recovered at its own unchanged local parameter.

The routed pair is read at the original time or its reversal according to
which occurrence was supplied. The scalar clock involution then recovers
the exact supplied occurrence, including both closing sides.
-/
theorem sideClocks_covered (occurrence : Fin 6 × Fin 3) (time : UnitParameter) :
    pairClocks (Sphere.sidePair occurrence).1 (Sphere.sidePair occurrence).2
        (if (Sphere.sidePair occurrence).2 then reverseTime time else time) =
      sideClocks occurrence.2 time := by
  have twice (reversed : Bool) :
      (if reversed then reverseTime (if reversed then reverseTime time else time)
        else (if reversed then reverseTime time else time)) = time := by
    cases reversed with
    | false => rfl
    | true => exact reverseTime_reverseTime time
  have clocks := pairClocks_eq (Sphere.sidePair occurrence).1 (Sphere.sidePair occurrence).2
    (if (Sphere.sidePair occurrence).2 then reverseTime time else time)
  have sideRead := congrArg Prod.snd (Sphere.pairOccurrence_sidePair occurrence.1 occurrence.2)
  exact clocks.trans ((congrArg (fun side : Fin 3 => sideClocks side
    (if (Sphere.sidePair occurrence).2 then
      reverseTime (if (Sphere.sidePair occurrence).2 then reverseTime time else time)
    else (if (Sphere.sidePair occurrence).2 then reverseTime time else time))) sideRead).trans
      (congrArg (sideClocks occurrence.2) (twice (Sphere.sidePair occurrence).2)))

/-- Both original paired edges are opposite in this same saved chart face bank. -/
theorem pair_opposite (saved : LinearCharts curve degree) (pair : Sphere.SidePair) :
    (saved.face (Sphere.pairOccurrence pair true).1).edge (Sphere.pairOccurrence pair true).2 =
      ((saved.face (Sphere.pairOccurrence pair false).1).edge (Sphere.pairOccurrence pair false).2).reverse :=
  (congrArg (fun triangle : Stokes.OrientedTriangle 5 => triangle.edge (Sphere.pairOccurrence pair true).2)
    (saved.face_eq _)).trans ((Sphere.pair_opposite pair).trans
      (congrArg (fun triangle : Stokes.OrientedTriangle 5 =>
        (triangle.edge (Sphere.pairOccurrence pair false).2).reverse) (saved.face_eq _)).symm)

namespace FaceQuery

variable {outer inner : UnitParameter}

/-- Read the actual finite query at its original finite face embedding.

Only the saved decoder equality transports the indexed query. Its original
input, power and terminal values remain unchanged.
-/
@[expose] def finiteReading {half : Fin 2}
    (query : saved.FaceQuery (Sphere.finiteIndex half) outer inner) : saved.FiniteQuery half outer inner :=
  Eq.mp (congrArg (fun position => saved.QueryAt position outer inner)
    (query.position_eq.trans (Sphere.decode_finiteIndex half))) query.reading

/-- Read the actual fan query at its original opposite-fan face embedding.

The same scalar decoder transport retains the supplied inverse and both
original unit output owners, including a possible zero apex.
-/
@[expose] def fanReading {side : Fin 4}
    (query : saved.FaceQuery (Sphere.infinityIndex side) outer inner) : saved.FanQuery side outer inner :=
  Eq.mp (congrArg (fun position => saved.QueryAt position outer inner)
    (query.position_eq.trans (Sphere.decode_infinityIndex side))) query.reading

end FaceQuery

/-- Two actual face queries on the same original signed side pair.

The fixed face occurrences and both clock pairs come from the original
side-pair routing. Each field retains its own actual prepared query, with
no identification of independently materialized root or inverse values.
-/
@[expose] def PairQueries (saved : LinearCharts curve degree) (pair : Sphere.SidePair) (time : UnitParameter) :
    Type 1 :=
  saved.FaceQuery (Sphere.pairOccurrence pair false).1
      (pairClocks pair false time).1 (pairClocks pair false time).2 ×
    saved.FaceQuery (Sphere.pairOccurrence pair true).1
      (pairClocks pair true time).1 (pairClocks pair true time).2

/-- Prepare both actual saved face occurrences of one contact once.

The two original face and clock positions are retained before calling
prepareFace. Both supplied branches keep their own original samples and
outputs; no additional bank is built by this operation.
-/
def preparePair (saved : LinearCharts curve degree) (pair : Sphere.SidePair) (time : UnitParameter) :
    saved.PairQueries pair time :=
  let first := Sphere.pairOccurrence pair false
  let second := Sphere.pairOccurrence pair true
  let firstClocks := pairClocks pair false time
  let secondClocks := pairClocks pair true time
  let firstQuery := saved.prepareFace first.1 firstClocks.1 firstClocks.2
  let secondQuery := saved.prepareFace second.1 secondClocks.1 secondClocks.2
  ⟨firstQuery, secondQuery⟩

/-- The original fixed finite-side clocks read the same directed square boundary point. -/
theorem finite_outer (saved : LinearCharts curve degree) (side : Fin 4) (time : UnitParameter) :
    saved.finitePoint (Sphere.outerHalf side)
        (sideClocks (Sphere.outerSide side) time).1 (sideClocks (Sphere.outerSide side) time).2 =
      Box.Square.edgePoint saved.radius side time.val := by
  refine cases_induction ?_ (fun third => ?_) side
  · change Affine.Triangle.point (Box.Square.corner saved.radius 0) (Box.Square.corner saved.radius 1)
        (Box.Square.corner saved.radius 2) time.val 0 =
      Affine.line (Box.Square.corner saved.radius 0)
        (Box.Square.corner saved.radius 1 - Box.Square.corner saved.radius 0) time.val
    exact congrArg (fun endpoint : Canonical => Affine.line (Box.Square.corner saved.radius 0)
      (endpoint - Box.Square.corner saved.radius 0) time.val) (Affine.line_zero _ _)
  · refine cases_induction ?_ (fun second => ?_) third
    · exact Affine.Triangle.point_one _ _ _ time.val
    · refine cases_induction ?_ (fun first => ?_) second
      · exact Affine.Triangle.point_one _ _ _ time.val
      · refine cases_induction ?_ (fun empty => ?_) first
        · exact (Affine.Triangle.point_last _ _ _ (1 - time.val)).trans
            (Affine.Segment.line_reverse (Box.Square.corner saved.radius 3)
              (Box.Square.corner saved.radius 0) time.val)
        · exact (Nat.not_lt_zero _ empty.isLt).elim

/-- The original comparisons and actual image outcomes for one retained side pair.

A diagonal retains both original affine-channel comparisons in ULift.
A radial pair retains both inverse
outputs and either its actual zero-apex comparisons or both nonzero affine
images with both channel comparisons. An exterior pair retains its actual
fan image compared directly to the supplied fixed finite face.
-/
@[expose] def PairComparison : (pair : Sphere.SidePair) → (time : UnitParameter) →
    saved.PairQueries pair time → Type 1
  | .inl _, _, queries =>
    let first := queries.1.finiteReading
    let second := queries.2.finiteReading
    ULift.{1} (NamedEquivalent first.terminal.image.1.name second.terminal.image.1.name ×
      NamedEquivalent first.terminal.image.2.name second.terminal.image.2.name)
  | .inr (.inl _), _, queries =>
    let first := queries.1.fanReading
    let second := queries.2.fanReading
    (NamedEquivalent first.inverse.source.unit.toApproximation.toNamed
        second.inverse.source.unit.toApproximation.toNamed ×
      NamedEquivalent first.inverse.unit.toApproximation.toNamed second.inverse.unit.toApproximation.toNamed) ×
      Sum
        ({_value : Unit // first.point = 0} ×
          NamedEquivalent (CoherentNamed.ofApproximation first.inverse.unit.toApproximation).name
            (saved.charts.origin saved.component).value.name ×
          NamedEquivalent (CoherentNamed.ofApproximation second.inverse.unit.toApproximation).name
            (saved.charts.origin saved.component).value.name)
        ((firstImage : first.AffineImage) × (secondImage : second.AffineImage) ×
          (NamedEquivalent firstImage.images.names.image.1.name secondImage.images.names.image.1.name ×
            NamedEquivalent firstImage.images.names.image.2.name secondImage.images.names.image.2.name))
  | .inr (.inr _), _, queries =>
    let finite := queries.1.finiteReading
    let fan := queries.2.fanReading
    (image : fan.AffineImage) ×
      (NamedEquivalent finite.terminal.image.1.name image.images.names.image.1.name ×
        NamedEquivalent finite.terminal.image.2.name image.images.names.image.2.name)

namespace PairQueries

/-- Compare the original paired occurrences using their actual existing contact constructors.

All scalar identifications are derived from the saved side clocks and
original input readbacks. Zero fan readings keep actual apex and origin
comparisons; only proved nonzero readings prepare affine image values.
-/
def compare : (pair : Sphere.SidePair) → (time : UnitParameter) →
    (queries : saved.PairQueries pair time) → PairComparison pair time queries
  | .inl _, _, queries => ULift.up (queries.1.finiteReading.diagonal_equivalent queries.2.finiteReading)
  | .inr (.inl side), time, queries => by
    let first := queries.1.fanReading
    let second := queries.2.fanReading
    let inverseComparison := first.radial_equivalent second
    have same : first.point = second.point :=
      first.point_eq.trans ((saved.fan_radial side time).trans second.point_eq.symm)
    if zero : first.point = 0 then
      have secondZero : second.point = 0 := same.symm.trans zero
      exact ⟨inverseComparison,
        .inl ⟨⟨(), zero⟩, first.origin_equivalent zero, second.origin_equivalent secondZero⟩⟩
    else
      have secondNonzero : second.point ≠ 0 := fun secondZero => zero (same.trans secondZero)
      let firstImage : first.AffineImage := FanQuery.nonzeroImage first zero
      let secondImage : second.AffineImage := FanQuery.nonzeroImage second secondNonzero
      let images := FanQuery.radial_images_equivalent firstImage secondImage
      exact ⟨inverseComparison, .inr ⟨firstImage, secondImage, images⟩⟩
  | .inr (.inr side), time, queries => by
    let finite := queries.1.finiteReading
    let fan := queries.2.fanReading
    have finiteRead : finite.point = Box.Square.edgePoint saved.radius side time.val :=
      finite.point_eq.trans (saved.finite_outer side time)
    have finiteNonzero : finite.point ≠ 0 := by
      intro zero
      have boundary := Box.Square.edgePoint_onBoundary saved.radius_positive.le side time.property
      have lower := (Symmetric.Norm.symmetric_boundary_norm_bounds saved.radius_positive.le boundary).1
      have normZero : Gaussian.Norm.Basic.normSq (Box.Square.edgePoint saved.radius side time.val) = 0 :=
        (congrArg Gaussian.Norm.Basic.normSq (finiteRead.symm.trans zero)).trans
          Gaussian.Norm.Basic.normSq_zero
      exact (Order.Arithmetic.pow_pos_direct saved.radius_positive 2).2 (lower.trans_eq normZero)
    have reciprocal : fan.point = finite.point⁻¹ :=
      fan.point_eq.trans ((saved.fan_outer side time).trans
        (congrArg (fun point : Canonical => point⁻¹) finiteRead.symm))
    have fanNonzero : fan.point ≠ 0 := fun zero =>
      (Gaussian.Field.inv_ne_zero_direct finiteNonzero) (reciprocal.symm.trans zero)
    let image : fan.AffineImage := FanQuery.nonzeroImage fan fanNonzero
    let comparison := FanQuery.affine_equivalent_finite image finite reciprocal
    exact ⟨image, comparison.1.symm, comparison.2.symm⟩

end PairQueries

/-- Retain the two original paired queries and their internally constructed contact comparisons.

Each original face query is prepared once before comparison. Every channel
comparison consumes those same supplied values; the outer branch constructs
no third finite query, inverse or separate boundary preparation.
-/
def prepareContact (saved : LinearCharts curve degree) (pair : Sphere.SidePair) (time : UnitParameter) :
    (queries : saved.PairQueries pair time) × PairComparison pair time queries :=
  let queries := saved.preparePair pair time
  let comparison := PairQueries.compare pair time queries
  ⟨queries, comparison⟩

section RadialSubdivisions

open Purelib.Data.List
open Purelib.Riemann.Branches.ClearSheetContinuation
open Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts

/-- Original paired contact queries retained at one complete dyadic radial subdivision.

The zero endpoint precedes the original ordered dyadic target word. One
original inverse-parameter payment is shared by the entire spine, while
each stored contact retains its two actual face queries and both branches
of the original apex-or-affine contact comparison. This is an exact tuple
of the existing owners and materialized dependent-product container.
-/
@[expose] def RadialContacts (saved : LinearCharts curve degree) (side : Fin 4)
    (depth minimum : Nat) : Type 1 :=
  (nodes : {value : List Subdivision.Endpoint // value =
    (⟨0, by constructor <;> decide⟩ : Subdivision.Endpoint) ::
      Subdivision.dyadicTargets depth ⟨0, by constructor <;> decide⟩ ⟨1, by constructor <;> decide⟩}) ×
  (_payment : ComponentCoordinates.InverseParameterPayment saved.charts saved.component saved.data minimum) ×
    DependentProduct nodes.val (fun index =>
      let time : UnitParameter := ⟨(nodes.val.get index).parameter, (nodes.val.get index).inside⟩
      (queries : saved.PairQueries (.inr (.inl side)) time) × PairComparison (.inr (.inl side)) time queries)

/-- Prepare the original two-face radial contact at every spatial node exactly once.

The requested depth determines spatial endpoints, independently of all
approximation-stage indices. The original inverse-parameter payment is
prepared before materializing the contacts. The stored zero endpoint keeps
the original origin branch; no positive radial-clock premise is imposed.
-/
def prepareRadialContacts (saved : LinearCharts curve degree) (side : Fin 4) (depth minimum : Nat) :
    saved.RadialContacts side depth minimum :=
  let nodes := (⟨0, by constructor <;> decide⟩ : Subdivision.Endpoint) ::
    Subdivision.dyadicTargets depth ⟨0, by constructor <;> decide⟩ ⟨1, by constructor <;> decide⟩
  let payment := saved.charts.prepareInverseParameterPayment saved.component saved.data minimum
  let contacts := DependentProduct.ofFn nodes (fun index =>
    saved.prepareContact (.inr (.inl side))
      ⟨(nodes.get index).parameter, (nodes.get index).inside⟩)
  ⟨⟨nodes, rfl⟩, payment, contacts⟩

namespace RadialContacts

variable {side : Fin 4} {depth minimum : Nat}

/-- Read the same original spatial endpoint word, including its zero apex. -/
@[expose] def nodes (path : saved.RadialContacts side depth minimum) : List Subdivision.Endpoint := path.1.val

/-- The stored spatial word is zero followed by the original dyadic targets in order. -/
theorem nodes_eq (path : saved.RadialContacts side depth minimum) :
    path.nodes = (⟨0, by constructor <;> decide⟩ : Subdivision.Endpoint) ::
      Subdivision.dyadicTargets depth ⟨0, by constructor <;> decide⟩ ⟨1, by constructor <;> decide⟩ :=
  path.1.property

/-- Read the same shared source-box bound, slope margin and residual selection. -/
@[expose] def payment (path : saved.RadialContacts side depth minimum) :
    ComponentCoordinates.InverseParameterPayment saved.charts saved.component saved.data minimum := path.2.1

/-- Read the already stored two-face query and its actual contact comparison at a spatial node. -/
@[expose] def get (path : saved.RadialContacts side depth minimum) (index : Fin path.nodes.length) :
    let time : UnitParameter := ⟨(path.nodes.get index).parameter, (path.nodes.get index).inside⟩
    (queries : saved.PairQueries (.inr (.inl side)) time) × PairComparison (.inr (.inl side)) time queries :=
  DependentProduct.get path.nodes path.2.2 index

/-- Read the same first original fan query on the retained radial contact. -/
@[expose] def first (path : saved.RadialContacts side depth minimum) (index : Fin path.nodes.length) :
    saved.FanQuery side ⟨(path.nodes.get index).parameter, (path.nodes.get index).inside⟩
      ⟨0, by decide, by decide⟩ :=
  (path.get index).1.1.fanReading

/-- Read the same successor-face fan query, including the original fourth-to-first join. -/
@[expose] def second (path : saved.RadialContacts side depth minimum) (index : Fin path.nodes.length) :
    saved.FanQuery (Successor.cyclicSuccessor (by decide) side)
      ⟨(path.nodes.get index).parameter, (path.nodes.get index).inside⟩ ⟨1, by decide, by decide⟩ :=
  (path.get index).1.2.fanReading

/-- Every stored first-face point is the same directed straight radial path in the true inverse coordinate. -/
theorem first_point (path : saved.RadialContacts side depth minimum) (index : Fin path.nodes.length) :
    (path.first index).point = Gaussian.Scale.scale (path.nodes.get index).parameter
      (Box.Square.corner saved.radius (Box.Square.edge side).finish)⁻¹ := by
  apply Eq.trans (path.first index).point_eq
  change Gaussian.Scale.scale (path.nodes.get index).parameter
      (ReciprocalRadial.source (Box.Square.corner saved.radius (Box.Square.edge side).finish)
        (Box.Square.corner saved.radius (Box.Square.edge side).start) 0)⁻¹ = _
  exact congrArg (fun point : Canonical => Gaussian.Scale.scale (path.nodes.get index).parameter point⁻¹)
    ((ReciprocalRadial.source_eq_line _ _ _).trans (Affine.line_zero _ _))

/-- The same successor-face point reads that identical radial path through its original opposite contact clock. -/
theorem second_point (path : saved.RadialContacts side depth minimum) (index : Fin path.nodes.length) :
    (path.second index).point = Gaussian.Scale.scale (path.nodes.get index).parameter
      (Box.Square.corner saved.radius (Box.Square.edge side).finish)⁻¹ :=
  (path.second index).point_eq.trans
    ((saved.fan_radial side ⟨(path.nodes.get index).parameter, (path.nodes.get index).inside⟩).symm.trans
      ((path.first index).point_eq.symm.trans (first_point path index)))

/-- The same paid reciprocal-coordinate slope is uniformly nonzero at every retained radial contact node.

The two original inverse-source units remain distinct actual caches. The
one stored residual selection pays both coefficients at independently
chosen later observations, including those over the zero spatial endpoint.
These are derivatives in the true input coordinate s, not polar-clock rank.
-/
theorem regular (path : saved.RadialContacts side depth minimum) (index : Fin path.nodes.length)
    (firstStage secondStage : Nat) (firstLater : path.payment.2.2.stage ≤ firstStage)
    (secondLater : path.payment.2.2.stage ≤ secondStage) :
    (path.payment.2.1.val ≤ Gaussian.Norm.Basic.normSq
        (saved.data.inverseParameterSlope sheets ((path.first index).input.sample firstStage)
          ((path.first index).inverse.source.unit.sample firstStage)) ∧
      saved.data.inverseParameterSlope sheets ((path.first index).input.sample firstStage)
        ((path.first index).inverse.source.unit.sample firstStage) ≠ 0) ∧
    (path.payment.2.1.val ≤ Gaussian.Norm.Basic.normSq
        (saved.data.inverseParameterSlope sheets ((path.second index).input.sample secondStage)
          ((path.second index).inverse.source.unit.sample secondStage)) ∧
      saved.data.inverseParameterSlope sheets ((path.second index).input.sample secondStage)
        ((path.second index).inverse.source.unit.sample secondStage) ≠ 0) :=
  ⟨ComponentCoordinates.InverseSamples.parameter_slope_bound saved.charts saved.component saved.data
      (path.first index).input (path.first index).inverse path.payment firstStage firstLater,
    ComponentCoordinates.InverseSamples.parameter_slope_bound saved.charts saved.component saved.data
      (path.second index).input (path.second index).inverse path.payment secondStage secondLater⟩

/-- Adjacent stored spatial nodes satisfy the original inverse-parameter remainder bound.

The endpoints are looked up in the materialized spine. Their complete
inverse families and independently selected approximation stages feed the
original remainder operation, with no third query or inverse preparation.
-/
theorem edge_remainder (path : saved.RadialContacts side depth minimum) (left : Nat)
    (next : left + 1 < path.nodes.length) (firstStage secondStage : Nat) :
    let firstIndex : Fin path.nodes.length := ⟨left, Nat.lt_trans (Nat.lt_succ_self left) next⟩
    let secondIndex : Fin path.nodes.length := ⟨left + 1, next⟩
    ComponentCoordinates.InverseSamples.ParameterRemainder saved.data
      (path.first firstIndex).input (path.first secondIndex).input
      (path.first firstIndex).inverse (path.first secondIndex).inverse firstStage secondStage :=
  ComponentCoordinates.InverseSamples.parameter_remainder_le saved.data
    (path.first ⟨left, Nat.lt_trans (Nat.lt_succ_self left) next⟩).input
    (path.first ⟨left + 1, next⟩).input
    (path.first ⟨left, Nat.lt_trans (Nat.lt_succ_self left) next⟩).inverse
    (path.first ⟨left + 1, next⟩).inverse firstStage secondStage

end RadialContacts

end RadialSubdivisions

end SideContacts

end Purelib.Curves.Superelliptic.Charts.Infinity.LinearCharts
