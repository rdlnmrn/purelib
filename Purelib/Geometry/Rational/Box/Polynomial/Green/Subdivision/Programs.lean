module

public import Purelib.Geometry.Rational.Box.Polynomial.Green.Subdivision
public import Purelib.Geometry.Rational.Box.Subdivision.Sewing
public import Purelib.Geometry.Rational.Box.Polynomial.Source
public import Purelib.Integration.Program.Gaussian.Combination
public import Purelib.Integration.Program.Gaussian.Exact
public import Purelib.Geometry.Rational.Box.Polynomial.Rational.Source.Curve
import Purelib.Integration.Program.Gaussian.Admission
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Polynomial.Ascending.Gaussian.Evaluation
import Purelib.Data.Vector.Basic
public import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Arithmetic.Add
public import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
public import Purelib.Data.Gaussian.Norm.Sum.Basic
import Purelib.Data.List.Membership
import Purelib.Integration.Polynomial.Gaussian.Path.Basic
import Purelib.Tactic.Ring

/-! # Original exact boundary programs of a coordinate subdivision -/

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Arithmetic
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Sum.Basic (gaussianSum)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Integration.Polynomial.Gaussian.Segment.Basic (PolynomialSegment)
open Purelib.Integration.Polynomial.Gaussian.Path.Basic (PathModel)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Multivariate (RationalFunction)

variable {box : Box} {horizontal vertical : Sparse Rational 2}

/-- The exact polynomial program of an original directed boundary source. -/
@[expose] public def sideProgram (boundary : PolynomialBoundary box horizontal vertical) (side : Fin 4) :
    RefinementProgram :=
  let source : PolynomialSegment := Fin.cases boundary.bottomSource (Fin.cases boundary.rightSource
    (Fin.cases boundary.topSource (Fin.cases boundary.leftSource Fin.elim0))) side
  RefinementProgram.exactPolynomial source.start source.finish source.polynomial

/-- An exact original segment's admitted finite program reads the same retained integral at every stage. -/
private theorem model_sample (source : PolynomialSegment) (stage : Nat) :
    ((RefinementProgram.exactPolynomial source.start source.finish source.polynomial).model stage).integralSample =
      source.integralSample := by
  change (PathModel.mk [source.model]).integralSample = _
  rw [PathModel.integralSample_cons, source.model_integralSample]
  exact add_zero _

/-- Each exact directed side program reads the same original cached coefficient integral at every stage. -/
public theorem sideProgram_sample (boundary : PolynomialBoundary box horizontal vertical) (side : Fin 4) (stage : Nat) :
    ((boundary.sideProgram side).model stage).integralSample = boundary.sideIntegral side := by
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun impossible => nomatch impossible)))) side
  · exact (model_sample boundary.bottomSource stage).trans (PolynomialSegment.ofRationalInterval_sample _ _ _)
  · exact (model_sample boundary.rightSource stage).trans (PolynomialSegment.ofRationalInterval_sample _ _ _)
  · exact (model_sample boundary.topSource stage).trans (PolynomialSegment.ofRationalInterval_sample _ _ _)
  · exact (model_sample boundary.leftSource stage).trans (PolynomialSegment.ofRationalInterval_sample _ _ _)

/-- Summing an exact program word reads the same ordered sum of the original side integrals. -/
public theorem sideWord_sample {Index : Type} {boxes : Index → Box}
    (boundaries : (index : Index) → PolynomialBoundary (boxes index) horizontal vertical)
    (word : List (Index × Fin 4)) (stage : Nat) :
    (RefinementProgram.geometricSum (word.map fun piece => (boundaries piece.1).sideProgram piece.2)).sample stage =
      gaussianSum (word.map fun piece => (boundaries piece.1).sideIntegral piece.2) := by
  rw [RefinementProgram.geometricSum_sample_eq_gaussianSum]
  induction word with
  | nil => rfl
  | cons piece tail ih =>
      change (((boundaries piece.1).sideProgram piece.2).model stage).integralSample + _ = _
      rw [(boundaries piece.1).sideProgram_sample piece.2 stage, ih]
      rfl

/-- The ordered list-sum reading agrees with the repository's Gaussian program-sum reading of the same samples. -/
private theorem gaussianSum_eq_sum (values : List Canonical) :
    gaussianSum values = values.sum := by
  induction values with
  | nil => rfl
  | cons head tail ih => exact congrArg (head + ·) ih

/-- The original side program agrees with the sum of the exact programs on its directed child path. -/
public def cut_exterior_output (cut : CoordinateCut box) (original : PolynomialBoundary box horizontal vertical)
    (children : (index : Fin 2) → PolynomialBoundary (cut.child index) horizontal vertical) (side : Fin 4) :
    Equivalence.NamedEquivalent (RefinementProgram.outputSum [original.sideProgram side]).name
      (RefinementProgram.outputSum ((cut.exterior side).map fun piece =>
        (children piece.1).sideProgram piece.2)).name := by
  apply RefinementProgram.outputSum_equivalent_of_samples_eq
  intro stage
  change ((original.sideProgram side).model stage).integralSample + 0 = _
  rw [original.sideProgram_sample side stage, add_zero, original.cut_exterior cut children side]
  have childSamples := sideWord_sample children (cut.exterior side) stage
  rw [RefinementProgram.geometricSum_sample_eq_gaussianSum,
    gaussianSum_eq_sum (List.map _ (cut.exterior side))] at childSamples
  exact childSamples.symm

/-- Multiplying a signed horizontal clock displacement by a real coefficient preserves its real reading. -/
private theorem real_displacement (first last value : Rational) :
    ((⟨last, 0⟩ : Canonical) - ⟨first, 0⟩) * ⟨value, 0⟩ = ⟨(last - first) * value, 0⟩ := by
  apply Purelib.Data.Gaussian.Basic.ext <;>
    dsimp only [Purelib.Data.Gaussian.Basic.sub_re, Purelib.Data.Gaussian.Basic.sub_im,
      Purelib.Data.Gaussian.Basic.mul_re, Purelib.Data.Gaussian.Basic.mul_im] <;> ring1

/-- Each original exact side program admits its same signed polynomial one-form coefficient.

The original polynomial restrictions are evaluated at their actual unit
clock. The same signed displacement occurs in the exact linear program and
in the corresponding boundary coefficient.
-/
public theorem sideProgram_admits (boundary : PolynomialBoundary box horizontal vertical) (side : Fin 4) :
    (boundary.sideProgram side).Admits (Box.sideCoefficient box
      (vectorOfFn fun index : Fin 2 =>
        RationalFunction.ofPolynomial (if index.val = 0 then horizontal else vertical)) side) := by
  let programs := vectorOfFn boundary.sideProgram
  have original (index : Fin 4) : programs.get index = boundary.sideProgram index :=
    vectorOfFn_apply _ index
  rewrite [← original side]
  refine Box.sideCoefficient_admits box _ programs ?_ ?_ ?_ ?_ side
  · rewrite [original]
    apply (RefinementProgram.Admits.exactPolynomial boundary.bottomSource.start
      boundary.bottomSource.finish boundary.bottomSource.polynomial).congr
    intro time _ _
    rewrite [boundary.bottomSource_eval]
    change ((⟨box.xUpper, 0⟩ : Canonical) - ⟨box.xLower, 0⟩) *
      ⟨horizontal.eval (fun index => if index.val = 0 then
        box.xLower + time * (box.xUpper - box.xLower) else box.yLower), 0⟩ =
      ⟨(box.xUpper - box.xLower) * _, 0⟩
    rewrite [vectorOfFn_apply, RationalFunction.eval_ofPolynomial]
    exact real_displacement _ _ _
  · rewrite [original]
    apply (RefinementProgram.Admits.exactPolynomial boundary.rightSource.start
      boundary.rightSource.finish boundary.rightSource.polynomial).congr
    intro time _ _
    rewrite [boundary.rightSource_eval]
    change ((⟨box.yUpper, 0⟩ : Canonical) - ⟨box.yLower, 0⟩) *
      ⟨vertical.eval (fun index => if index.val = 0 then box.xUpper else
        box.yLower + time * (box.yUpper - box.yLower)), 0⟩ =
      ⟨(box.yUpper - box.yLower) * _, 0⟩
    rewrite [vectorOfFn_apply, RationalFunction.eval_ofPolynomial]
    exact real_displacement _ _ _
  · rewrite [original]
    apply (RefinementProgram.Admits.exactPolynomial boundary.topSource.start
      boundary.topSource.finish boundary.topSource.polynomial).congr
    intro time _ _
    rewrite [boundary.topSource_eval]
    change ((⟨box.xLower, 0⟩ : Canonical) - ⟨box.xUpper, 0⟩) *
      ⟨horizontal.eval (fun index => if index.val = 0 then
        box.xUpper + time * (box.xLower - box.xUpper) else box.yUpper), 0⟩ =
      ⟨(box.xLower - box.xUpper) * _, 0⟩
    rewrite [vectorOfFn_apply, RationalFunction.eval_ofPolynomial]
    exact real_displacement _ _ _
  · rewrite [original]
    apply (RefinementProgram.Admits.exactPolynomial boundary.leftSource.start
      boundary.leftSource.finish boundary.leftSource.polynomial).congr
    intro time _ _
    rewrite [boundary.leftSource_eval]
    change ((⟨box.yLower, 0⟩ : Canonical) - ⟨box.yUpper, 0⟩) *
      ⟨vertical.eval (fun index => if index.val = 0 then box.xLower else
        box.yUpper + time * (box.yLower - box.yUpper)), 0⟩ =
      ⟨(box.yLower - box.yUpper) * _, 0⟩
    rewrite [vectorOfFn_apply, RationalFunction.eval_ofPolynomial]
    exact real_displacement _ _ _

/-- The original exact perimeter readback is the ordered sum of its four original directed side integrals. -/
public theorem sideIntegral_sum (boundary : PolynomialBoundary box horizontal vertical) :
    gaussianSum ([0, 1, 2, 3].map boundary.sideIntegral) = boundary.integral := by
  change boundary.sideIntegral 0 + (boundary.sideIntegral 1 + (boundary.sideIntegral 2 +
    (boundary.sideIntegral 3 + 0))) = boundary.sideIntegral 0 + boundary.sideIntegral 1 +
      boundary.sideIntegral 2 + boundary.sideIntegral 3
  ring1

/-- Compare exact observed side banks from the corresponding exact sums of their own original side integrals. -/
public def sideWord_output_equivalent {First Last : Type} {firstBox : First → Box} {lastBox : Last → Box}
    (first : (index : First) → PolynomialBoundary (firstBox index) horizontal vertical)
    (last : (index : Last) → PolynomialBoundary (lastBox index) horizontal vertical)
    (firstWord : List (First × Fin 4)) (lastWord : List (Last × Fin 4))
    (same : gaussianSum (firstWord.map fun occurrence => (first occurrence.1).sideIntegral occurrence.2) =
      gaussianSum (lastWord.map fun occurrence => (last occurrence.1).sideIntegral occurrence.2)) :
    Equivalence.NamedEquivalent
      (RefinementProgram.outputSum (firstWord.map fun occurrence =>
        (first occurrence.1).sideProgram occurrence.2)).name
      (RefinementProgram.outputSum (lastWord.map fun occurrence =>
        (last occurrence.1).sideProgram occurrence.2)).name := by
  apply RefinementProgram.outputSum_equivalent_of_samples_eq
  intro stage
  rw [← RefinementProgram.geometricSum_sample_eq_gaussianSum, ← RefinementProgram.geometricSum_sample_eq_gaussianSum]
  rw [sideWord_sample first firstWord stage, sideWord_sample last lastWord stage, same]

/-- Exact side programs with opposite signed integrals cancel at their original output heads. -/
public def sidePrograms_cancel {firstBox lastBox : Box}
    (first : PolynomialBoundary firstBox horizontal vertical) (last : PolynomialBoundary lastBox horizontal vertical)
    (firstSide lastSide : Fin 4) (opposite : last.sideIntegral lastSide = -first.sideIntegral firstSide) :
    Equivalence.NamedEquivalent (CoherentNamed.add (first.sideProgram firstSide).output
      (last.sideProgram lastSide).output).name (CoherentNamed.Coherence.exact 0).name := by
  let firstProgram := first.sideProgram firstSide
  let lastProgram := last.sideProgram lastSide
  have compare := RefinementProgram.outputSum_equivalent_of_samples_eq [firstProgram, lastProgram] [] (by
    intro stage
    change (firstProgram.model stage).integralSample + ((lastProgram.model stage).integralSample + 0) = 0
    rw [first.sideProgram_sample firstSide stage, last.sideProgram_sample lastSide stage, opposite]
    ring1)
  have arranged : Equivalence.NamedEquivalent
      (RefinementProgram.outputSum [firstProgram, lastProgram]).name
      (CoherentNamed.add firstProgram.output lastProgram.output).name :=
    Sum.Congruence.coherentAdd_respects firstProgram.output firstProgram.output _ _
      (Equivalence.NamedEquivalent.refl _) (Add.coherentAdd_zero_right _)
  exact arranged.symm.trans compare

/-- Sew all actual child programs to the original directed exterior of the coordinate cut.

The same ordered occurrence inventory accounts for repeated corner positions.
The two actual reverse banks cancel through their exact finite original
models, leaving the actual surviving child program word.
-/
public def cut_sewn_output (cut : CoordinateCut box)
    (children : (index : Fin 2) → PolynomialBoundary (cut.child index) horizontal vertical) :
    Equivalence.NamedEquivalent (RefinementProgram.outputSum (CoordinateCut.childSides.map fun piece =>
      (children piece.1).sideProgram piece.2)).name
      (RefinementProgram.outputSum (cut.exteriorWord.map fun piece =>
        (children piece.1).sideProgram piece.2)).name := by
  let selection : (Fin 2 × Fin 4) × (Fin 2 × Fin 4) := ((0, cut.bank 0), (1, cut.bank 1))
  apply RefinementProgram.outputSum_sewn_zero _ _ _ [selection] (cut.incidence)
  intro pair member
  have same := Purelib.Data.List.Membership.mem_singleton.mp member
  cases same
  exact sidePrograms_cancel (children 0) (children 1) (cut.bank 0) (cut.bank 1) (cut_bank cut children)

end Purelib.Geometry.Rational.Box.PolynomialBoundary
