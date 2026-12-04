module

public import Purelib.RationalFunctions.Curve.Canonical.Circle.Logarithm.Admission
public import Purelib.RationalFunctions.Curve.Canonical.Circle.Source
public import Purelib.RationalFunctions.Curve.Canonical.Circle.Parameter.Diamond.Program
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Integration.Program.Gaussian.Admission.Conjugate
import Purelib.Data.Gaussian.Norm.Sum.Bounds
import Purelib.Algebra.FiniteSum.Rational.Squares
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Vector.Basic
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Append
import Purelib.Data.List.Map
import Purelib.Riemann.Periods.PeriodMatrix
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Geometry.Plane.Quadrant
import Purelib.RationalFunctions.Curve.Differential
import Purelib.RationalFunctions.Curve.Canonical.Circle.Parameter.Primitive
import Purelib.Integration.Program.Gaussian.Admission.Reparameterization
import Purelib.Integration.Program.Gaussian.Combination
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Integration.Path.Primitive
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Laws
import Purelib.Approximation.Gaussian.Name.Coherent.Exact.Arithmetic
import Purelib.Approximation.Gaussian.Arithmetic.Mul
import Purelib.Tactic.Ring

/-!
# Original logarithm programs and the admitted circle kernel

The relative parameters of the original restoring windows are retained.
Their genuine nonlinear parameter maps compare each original program with
an increment of the same whole-kernel polynomial primitive. Consecutive
increments telescope without constructing auxiliary interval programs.
-/

public section

namespace Purelib.RationalFunctions.Curve.Canonical.Circle.Logarithm

open Purelib.Data renaming Vector → VectorData
open Purelib.Algebra
open Purelib.Algebra.FiniteSum.Rational
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.List.OfFn.Basic
open Purelib.Data.List
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical sub_zero zero_add)
open Purelib.Data.Gaussian
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Integration.Polynomial.Gaussian.Cell
open Purelib.Integration.Polynomial.Gaussian.Cell.Basic (CellModel)
open Purelib.Integration.Polynomial.Gaussian.Path.Basic (PathModel)
open Purelib.Polynomial.Ascending.Gaussian
open Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate (DensePrimitive)
open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Logarithm
open Purelib.Integration.Program
open Purelib.Integration.Path.Primitive (PrimitivePath primitiveDifference)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Riemann.Periods
open Purelib.Geometry.Plane (Quadrant)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond renaming Source → DiamondSource

/-- The genuine finite allowance scale for one original restoring window. -/
@[expose] def windowScale (kernelScale targetScale : Rational) : Rational :=
  4 * (64 * kernelScale + targetScale)

/-- Both original nonnegative program allowances give a nonnegative window scale. -/
theorem windowScale_nonnegative (kernelScale targetScale : Rational)
    (kernelNonnegative : 0 ≤ kernelScale) (targetNonnegative : 0 ≤ targetScale) :
    0 ≤ windowScale kernelScale targetScale := by
  have factor : (0 : Rational) ≤ 64 :=
    Fraction.Cast.Order.natCast_le_direct (m := 0) (n := 64) (Nat.zero_le 64)
  have scaled : (0 : Rational) ≤ 64 * kernelScale := Arithmetic.mul_nonneg_direct factor kernelNonnegative
  have combined : (0 : Rational) + 0 ≤ 64 * kernelScale + targetScale :=
    Arithmetic.add_le_add_direct scaled targetNonnegative
  have combinedNonnegative : (0 : Rational) ≤ 64 * kernelScale + targetScale :=
    (show (0 : Rational) = 0 + 0 by decide).trans_le combined
  exact Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 4) combinedNonnegative

/-- One genuinely admitted restoring window compares with the same whole-kernel cell's primitive increment. -/
private theorem window_cell_sample_le {source target : RefinementProgram} {anchor stop : Rational}
    (admitted : target.Admits (fun time =>
      (⟨stop * (kernel.eval (Cast.Path.ofCoordinate (time * stop))).re, 0⟩ : Canonical)))
    (anchorLower : 0 ≤ anchor) (anchorUpper : anchor ≤ 1)
    (stopLower : 0 ≤ stop) (stopUpper : stop ≤ 1 / 3)
    (endpoint : (anchor + stop) / (1 - anchor * stop) ≤ 1)
    (stage : Nat) (cell : CellModel) (original : (source.model stage).cells = [cell])
    (paid : ∀ time, 0 ≤ time → time ≤ 1 → Norm.Basic.normSq
      (cell.displacement * Evaluation.eval cell.polynomial ⟨time, 0⟩ -
        kernel.eval (Cast.Path.ofCoordinate time)) ≤ cell.weightedAllowance) :
    let primitive := DensePrimitive.ofPolynomial (Primitive.displacedPolynomial cell) Primitive.unitBox
    Norm.Basic.normSq (primitive.value.eval (⟨(anchor + stop) / (1 - anchor * stop), 0⟩ : Canonical) -
      primitive.value.eval (⟨anchor, 0⟩ : Canonical) - (target.model stage).integralSample) ≤
        quarterRadius (windowScale source.errorScale target.errorScale) stage := by
  let map := Parameter.windowValue anchor stop
  let tangent := Parameter.windowTangent anchor stop
  have actual := RefinementProgram.Admits.reparameterization_cell_sample_le
    (source := source) (target := target)
    (first := fun time => kernel.eval (Cast.Path.ofCoordinate time))
    (second := fun time => (⟨stop * (kernel.eval (Cast.Path.ofCoordinate (time * stop))).re, 0⟩ : Canonical))
    admitted map tangent
    (fun _ lower upper => Parameter.window_inside anchorLower anchorUpper stopLower stopUpper endpoint lower upper)
    64 64 256 (Fraction.Cast.Order.natCast_le_direct (m := 0) (n := 64) (Nat.zero_le 64))
    (Fraction.Cast.Order.natCast_le_direct (m := 0) (n := 256) (Nat.zero_le 256))
    (fun _ lower upper => Parameter.window_tangent_bound anchorLower anchorUpper stopLower stopUpper lower upper)
    (fun _ _ xLower xUpper yLower yUpper =>
      Parameter.window_displacement anchorLower anchorUpper stopLower stopUpper xLower xUpper yLower yUpper)
    (fun _ _ xLower xUpper yLower yUpper =>
      Parameter.window_remainder anchorLower anchorUpper stopLower stopUpper xLower xUpper yLower yUpper)
    (fun _ lower upper => Parameter.window_kernel anchorLower anchorUpper stopLower stopUpper lower upper)
    stage cell original paid
  have initial : map 0 = anchor := Parameter.window_zero anchor stop
  have terminal : map 1 = (anchor + stop) / (1 - anchor * stop) := Parameter.window_one anchor stop
  dsimp only at actual ⊢
  rewrite [initial, terminal] at actual
  exact actual

/-- The finite same-stage allowance for a retained restoring word and one whole-kernel program.

A singleton uses its genuine window allowance. Every additional occurrence
combines that allowance with the original retained tail by the finite
squared-norm sum inequality; no integration program is constructed here.
-/
@[expose] def restoringScale (kernelScale : Rational) : List RefinementProgram → Rational
  | [] => 0
  | first :: remaining =>
      match remaining with
      | [] => windowScale kernelScale first.errorScale
      | _ :: _ => 2 * (windowScale kernelScale first.errorScale + restoringScale kernelScale remaining)

/-- A nonnegative original kernel allowance gives a nonnegative retained restoring-word allowance. -/
theorem restoringScale_nonnegative (kernelScale : Rational) (nonnegative : 0 ≤ kernelScale)
    (programs : List RefinementProgram) : 0 ≤ restoringScale kernelScale programs := by
  induction programs with
  | nil => exact Basic.le_refl 0
  | cons first remaining induction =>
      have head := windowScale_nonnegative kernelScale first.errorScale nonnegative first.errorScale_nonneg
      cases remaining with
      | nil => exact head
      | cons next tail =>
          change (0 : Rational) ≤ 2 *
            (windowScale kernelScale first.errorScale + restoringScale kernelScale (next :: tail))
          have combined : (0 : Rational) + 0 ≤
              windowScale kernelScale first.errorScale + restoringScale kernelScale (next :: tail) :=
            Arithmetic.add_le_add_direct head induction
          have combinedNonnegative : (0 : Rational) ≤
              windowScale kernelScale first.errorScale + restoringScale kernelScale (next :: tail) :=
            (show (0 : Rational) = 0 + 0 by decide).trans_le combined
          exact Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 2) combinedNonnegative

/-- The three genuine original restoring windows telescope against a single original kernel cell. -/
private theorem three_samples_le (source first middle last : RefinementProgram)
    (sourceAdmitted : source.Admits (fun time => kernel.eval (Cast.Path.ofCoordinate time)))
    (firstAdmitted : first.Admits (fun time =>
      (⟨(1 / 3 : Rational) * (kernel.eval (Cast.Path.ofCoordinate (time * (1 / 3)))).re, 0⟩ : Canonical)))
    (middleAdmitted : middle.Admits (fun time =>
      (⟨(3 / 11 : Rational) * (kernel.eval (Cast.Path.ofCoordinate (time * (3 / 11)))).re, 0⟩ : Canonical)))
    (lastAdmitted : last.Admits (fun time =>
      (⟨(1 / 5 : Rational) * (kernel.eval (Cast.Path.ofCoordinate (time * (1 / 5)))).re, 0⟩ : Canonical)))
    (stage : Nat) :
    Norm.Basic.normSq ((source.model stage).integralSample -
      (RefinementProgram.geometricSum [first, middle, last]).sample stage) ≤
        quarterRadius (restoringScale source.errorScale [first, middle, last]) stage := by
  obtain ⟨cell, original, paid⟩ := sourceAdmitted stage
  let primitive := DensePrimitive.ofPolynomial (Primitive.displacedPolynomial cell) Primitive.unitBox
  have firstBound := window_cell_sample_le (source := source) (anchor := 0) (stop := 1 / 3)
    firstAdmitted (by decide) (by decide) (by decide) (by decide) (by decide) stage cell original paid
  have middleBound := window_cell_sample_le (source := source) (anchor := 1 / 3) (stop := 3 / 11)
    middleAdmitted (by decide) (by decide) (by decide) (by decide) (by decide) stage cell original paid
  have lastBound := window_cell_sample_le (source := source) (anchor := 2 / 3) (stop := 1 / 5)
    lastAdmitted (by decide) (by decide) (by decide) (by decide) (by decide) stage cell original paid
  have firstEndpoint : ((0 : Rational) + 1 / 3) / (1 - 0 * (1 / 3)) = 1 / 3 := by decide
  have middleEndpoint : ((1 / 3 : Rational) + 3 / 11) / (1 - (1 / 3) * (3 / 11)) = 2 / 3 := by decide
  have lastEndpoint : ((2 / 3 : Rational) + 1 / 5) / (1 - (2 / 3) * (1 / 5)) = 1 := by decide
  dsimp only at firstBound middleBound lastBound
  rewrite [firstEndpoint] at firstBound
  rewrite [middleEndpoint] at middleBound
  rewrite [lastEndpoint] at lastBound
  let firstError := primitive.value.eval (⟨1 / 3, 0⟩ : Canonical) - primitive.value.eval 0 -
    (first.model stage).integralSample
  let middleError := primitive.value.eval (⟨2 / 3, 0⟩ : Canonical) -
    primitive.value.eval (⟨1 / 3, 0⟩ : Canonical) - (middle.model stage).integralSample
  let lastError := primitive.value.eval 1 - primitive.value.eval (⟨2 / 3, 0⟩ : Canonical) -
    (last.model stage).integralSample
  change Norm.Basic.normSq firstError ≤ _ at firstBound
  change Norm.Basic.normSq middleError ≤ _ at middleBound
  change Norm.Basic.normSq lastError ≤ _ at lastBound
  have tail := (Norm.Bounds.normSq_add_le_two middleError lastError).trans
    (Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct middleBound lastBound)
      (by decide : (0 : Rational) ≤ 2))
  have total := (Norm.Bounds.normSq_add_le_two firstError (middleError + lastError)).trans
    (Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct firstBound tail)
      (by decide : (0 : Rational) ≤ 2))
  have sample : (source.model stage).integralSample = primitive.value.eval 1 - primitive.value.eval 0 := by
    have singleton : (source.model stage).integralSample = cell.integralSample := by
      change (PathModel.mk (source.model stage).cells).integralSample = _
      rewrite [original]
      exact PathModel.singleton_integralSample cell
    exact singleton.trans (Primitive.displacedPrimitive_increment cell).symm
  rewrite [sample]
  change Norm.Basic.normSq ((primitive.value.eval 1 - primitive.value.eval 0) -
    ((first.model stage).integralSample + ((middle.model stage).integralSample +
      ((last.model stage).integralSample + 0)))) ≤ _
  have telescope : (primitive.value.eval 1 - primitive.value.eval 0) -
      ((first.model stage).integralSample + ((middle.model stage).integralSample +
        ((last.model stage).integralSample + 0))) = firstError + (middleError + lastError) := by
    dsimp only [firstError, middleError, lastError]
    ring1
  rewrite [telescope]
  exact total.trans_eq (quarterRadius_weighted_sum _ _ _ stage)

/-- Genuine admissions of the three retained restoring windows derive the original ordered word's finite kernel bound.

Every occurrence retains its original program and actual allowance. The
fixed relative parameters restore consecutive cuts zero, one third, two
thirds and one in the same original whole-kernel cell; no source or output
equality is supplied as a premise.
-/
theorem restoring_word_sample_le (source : RefinementProgram)
    (sourceAdmitted : source.Admits (fun time => kernel.eval (Cast.Path.ofCoordinate time)))
    (programs : List RefinementProgram)
    (admitted : List.Forall₂ (fun program (window : Rational × Rational) => program.Admits
      (fun time => (⟨window.2 * (kernel.eval (Cast.Path.ofCoordinate (time * window.2))).re, 0⟩ : Canonical)))
      programs [(0, 1 / 3), (1 / 3, 3 / 11), (2 / 3, 1 / 5)]) (stage : Nat) :
    Norm.Basic.normSq ((source.model stage).integralSample -
      (RefinementProgram.geometricSum programs).sample stage) ≤
        quarterRadius (restoringScale source.errorScale programs) stage := by
  cases programs with
  | nil => cases admitted
  | cons first remaining =>
      cases admitted with
      | cons firstAdmitted others =>
          cases remaining with
          | nil => cases others
          | cons middle remaining =>
              cases others with
              | cons middleAdmitted others =>
                  cases remaining with
                  | nil => cases others
                  | cons last remaining =>
                      cases others with
                      | cons lastAdmitted others =>
                          cases others
                          exact three_samples_le source first middle last sourceAdmitted
                            firstAdmitted middleAdmitted lastAdmitted stage

/-- Original bounded occurrences materialize the same retained ordered program word. -/
private theorem program_indices (programs : List RefinementProgram) :
    (List.ofFn (fun index : Fin programs.length => index)).map
      (fun index => programs[index.val]'index.isLt) = programs :=
  (map_ofFn).trans
    (ofFn_getElem programs)

/-- Adopt both whole folds using the actual retained observation at every original bounded occurrence. -/
private def observed_word_equivalent (programs : List RefinementProgram)
    (observations : VectorData CoherentNamed programs.length)
    (original : ∀ index : Fin programs.length,
      observations index = (programs[index.val]'index.isLt).output)
    (output : CoherentNamed) (geometric : GeometricApproximation)
    (outputOriginal : output = RefinementProgram.outputSum programs)
    (geometricOriginal : geometric = RefinementProgram.geometricSum programs) :
    Equivalence.NamedEquivalent output.name (PeriodMatrix.geometricNamed geometric).name :=
  RefinementProgram.outputSum_equivalent_geometricSum_ofObservations
    (fun index : Fin programs.length => programs[index.val]'index.isLt)
    (fun index => observations index) original (List.ofFn (fun index => index)) output geometric
    (outputOriginal.trans (congrArg RefinementProgram.outputSum (program_indices programs)).symm)
    (geometricOriginal.trans (congrArg RefinementProgram.geometricSum (program_indices programs)).symm)

/-- Both actual supplied observations compare through the genuine three-window finite sample bound.

The whole-kernel controller and original ordered-word output/geometric
folds remain supplied caches. The erased fold identities provide their
original readbacks; neither an original output nor a whole word fold is
constructed by this comparison.
-/
def restoring_word_output_equivalent (kernelProgram : RefinementProgram)
    (kernelAdmitted : kernelProgram.Admits (fun time => kernel.eval (Cast.Path.ofCoordinate time)))
    (programs : List RefinementProgram)
    (admitted : List.Forall₂ (fun program (window : Rational × Rational) => program.Admits
      (fun time => (⟨window.2 * (kernel.eval (Cast.Path.ofCoordinate (time * window.2))).re, 0⟩ : Canonical)))
      programs [(0, 1 / 3), (1 / 3, 3 / 11), (2 / 3, 1 / 5)])
    (observations : VectorData CoherentNamed programs.length)
    (observationsOriginal : ∀ index : Fin programs.length,
      observations index = (programs[index.val]'index.isLt).output)
    (kernelOutput wordOutput : CoherentNamed) (wordGeometric : GeometricApproximation)
    (kernelOriginal : kernelOutput = kernelProgram.output)
    (wordOriginal : wordOutput = RefinementProgram.outputSum programs)
    (geometricOriginal : wordGeometric = RefinementProgram.geometricSum programs) :
    Equivalence.NamedEquivalent kernelOutput.name wordOutput.name :=
  (Comparison.output_equivalent_geometric_ofOutput kernelProgram kernelOutput kernelOriginal).trans
    ((Comparison.geometricNamed_equivalent_of_samples_close kernelProgram.geometric wordGeometric
      (restoringScale kernelProgram.errorScale programs)
      (restoringScale_nonnegative kernelProgram.errorScale kernelProgram.errorScale_nonneg programs)
      (fun stage => by
        change Norm.Basic.normSq ((kernelProgram.model stage).integralSample - wordGeometric.sample stage) ≤ _
        rewrite [geometricOriginal]
        exact restoring_word_sample_le kernelProgram kernelAdmitted programs admitted stage)).trans
      (observed_word_equivalent programs observations observationsOriginal wordOutput wordGeometric
        wordOriginal geometricOriginal).symm)

/-- Original minus-imaginary scaling preserves the same ordered admission occurrences. -/
private theorem scaled_admissions {programs : List RefinementProgram} {windows : List (Rational × Rational)}
    (admitted : List.Forall₂ (fun program (window : Rational × Rational) =>
      (program.scale (⟨0, -1⟩ : Canonical)).Admits
        (fun time => (⟨window.2 * (kernel.eval (Cast.Path.ofCoordinate (time * window.2))).re, 0⟩ : Canonical)))
      programs windows) :
    List.Forall₂ (fun program (window : Rational × Rational) => program.Admits
      (fun time => (⟨window.2 * (kernel.eval (Cast.Path.ofCoordinate (time * window.2))).re, 0⟩ : Canonical)))
      (programs.map (fun program => program.scale (⟨0, -1⟩ : Canonical))) windows := by
  induction admitted with
  | nil => exact .nil
  | cons head tail induction => exact .cons head induction

/-- The actual original three-program anchored quarter realizes the same admitted whole-kernel output.

The supplied real word is the ordered minus-imaginary scaling of that same
original quarter's programs. Its retained source chart, differential,
output controller and geometric fold are adopted through exact identities;
the original quarter, stages and charts are not reconstructed at runtime.
-/
def quarter_source_output_equivalent (base : Canonical) (baseNonzero : base ≠ 0)
    (branch : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact ((circle base).point 0)))
    (differential : RationalCurve.Differential (circle base))
    (kernelProgram : RefinementProgram)
    (kernelAdmitted : kernelProgram.Admits (fun time => kernel.eval (Cast.Path.ofCoordinate time)))
    (programs : List RefinementProgram)
    (original : programs = (quarter base baseNonzero branch).2.programs.map
      (fun program => program.scale (⟨0, -1⟩ : Canonical)))
    (observations : VectorData CoherentNamed programs.length)
    (observationsOriginal : ∀ index : Fin programs.length,
      observations index = (programs[index.val]'index.isLt).output)
    (kernelOutput wordOutput : CoherentNamed) (wordGeometric : GeometricApproximation)
    (kernelOriginal : kernelOutput = kernelProgram.output)
    (wordOriginal : wordOutput = RefinementProgram.outputSum programs)
    (geometricOriginal : wordGeometric = RefinementProgram.geometricSum programs) :
    Equivalence.NamedEquivalent kernelOutput.name wordOutput.name :=
  restoring_word_output_equivalent kernelProgram kernelAdmitted programs (by
    rewrite [original]
    exact scaled_admissions (quarter_real_kernel_admits base baseNonzero branch differential))
    observations observationsOriginal kernelOutput wordOutput wordGeometric
    kernelOriginal wordOriginal geometricOriginal

/-- A retained original D1 diamond side compares with the actual original three-program anchored logarithm quarter.

Both original output observations, the same intermediate kernel controller
and the original logarithm geometric fold are retained. Genuine parameter
and restoring-window admissions derive this source correspondence, with no
branch integer inferred from an exponential or supplied period equality.
-/
def diamond_quarter_source_output_equivalent (diamond : DiamondSource 1) (side : Quadrant)
    (base : Canonical) (baseNonzero : base ≠ 0)
    (branch : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact ((circle base).point 0)))
    (differential : RationalCurve.Differential (circle base))
    (kernelProgram : RefinementProgram)
    (kernelAdmitted : kernelProgram.Admits (fun time => kernel.eval (Cast.Path.ofCoordinate time)))
    (programs : List RefinementProgram)
    (original : programs = (quarter base baseNonzero branch).2.programs.map
      (fun program => program.scale (⟨0, -1⟩ : Canonical)))
    (observations : VectorData CoherentNamed programs.length)
    (observationsOriginal : ∀ index : Fin programs.length,
      observations index = (programs[index.val]'index.isLt).output)
    (diamondOutput kernelOutput wordOutput : CoherentNamed)
    (wordGeometric : GeometricApproximation)
    (diamondOriginal : diamondOutput = (diamond.programs side).output)
    (kernelOriginal : kernelOutput = kernelProgram.output)
    (wordOriginal : wordOutput = RefinementProgram.outputSum programs)
    (geometricOriginal : wordGeometric = RefinementProgram.geometricSum programs) :
    Equivalence.NamedEquivalent diamondOutput.name wordOutput.name :=
  (Parameter.Diamond.source_output_equivalent diamond side kernelProgram kernelAdmitted
    diamondOutput kernelOutput diamondOriginal kernelOriginal).trans
      (quarter_source_output_equivalent base baseNonzero branch differential kernelProgram kernelAdmitted
        programs original observations observationsOriginal kernelOutput wordOutput wordGeometric
        kernelOriginal wordOriginal geometricOriginal)

/-- The actual restoring allowance of a concatenation dominates the sum of its original allowances.

All occurrence allowances are the original program error scales. The
recursive squared-norm payment only enlarges their nonnegative sum;
no sample, output or period relation is assumed.
-/
theorem restoringScale_append_le (kernelScale : Rational) (nonnegative : 0 ≤ kernelScale)
    (first second : List RefinementProgram) :
    restoringScale kernelScale first + restoringScale kernelScale second ≤
      restoringScale kernelScale (first ++ second) := by
  induction first with
  | nil =>
      change 0 + restoringScale kernelScale second ≤ restoringScale kernelScale second
      rewrite [Fraction.Field.zero_add]
      exact Basic.le_refl _
  | cons head remaining inherited =>
      cases remaining with
      | nil =>
          cases second with
          | nil =>
              change windowScale kernelScale head.errorScale + 0 ≤ windowScale kernelScale head.errorScale
              rewrite [show windowScale kernelScale head.errorScale + 0 =
                windowScale kernelScale head.errorScale by ring1]
              exact Basic.le_refl _
          | cons next rest =>
              change windowScale kernelScale head.errorScale + restoringScale kernelScale (next :: rest) ≤
                2 * (windowScale kernelScale head.errorScale + restoringScale kernelScale (next :: rest))
              apply Arithmetic.le_of_sub_nonneg_direct
              have sum := Arithmetic.add_le_add_direct
                (windowScale_nonnegative _ _ nonnegative head.errorScale_nonneg)
                (restoringScale_nonnegative _ nonnegative (next :: rest))
              exact sum.trans_eq (by ring1)
      | cons next rest =>
          change 2 * (windowScale kernelScale head.errorScale + restoringScale kernelScale (next :: rest)) +
              restoringScale kernelScale second ≤
            2 * (windowScale kernelScale head.errorScale + restoringScale kernelScale ((next :: rest) ++ second))
          have enlarge :
              2 * (windowScale kernelScale head.errorScale + restoringScale kernelScale (next :: rest)) +
                  restoringScale kernelScale second ≤
                2 * (windowScale kernelScale head.errorScale +
                  (restoringScale kernelScale (next :: rest) + restoringScale kernelScale second)) := by
            apply Arithmetic.le_of_sub_nonneg_direct
            exact (restoringScale_nonnegative _ nonnegative second).trans_eq (by ring1)
          exact enlarge.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct
            (Arithmetic.add_le_add_direct (Basic.le_refl _) inherited) (by decide : (0 : Rational) ≤ 2))

/-- Four same-stage finite squared payments have their exact binary-pair sum allowance. -/
private theorem four_radii (first second third fourth : Rational) (stage : Nat) :
    2 * (2 * (quarterRadius first stage + quarterRadius second stage) +
      2 * (quarterRadius third stage + quarterRadius fourth stage)) =
        quarterRadius (4 * (first + second + third + fourth)) stage := by
  rewrite [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow,
    quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]
  have scalar (a b c d power : Rational) :
      2 * (2 * (a * power + b * power) + 2 * (c * power + d * power)) =
        (4 * (a + b + c + d)) * power := by ring1
  exact scalar _ _ _ _ _

/-- Four genuine restoring words compare with four occurrences of one retained whole-kernel source. -/
private theorem four_restoring_samples_le (source : RefinementProgram)
    (sourceAdmitted : source.Admits (fun time => kernel.eval (Cast.Path.ofCoordinate time)))
    (first second third fourth : List RefinementProgram)
    (firstAdmitted : List.Forall₂ (fun program (window : Rational × Rational) => program.Admits
      (fun time => (⟨window.2 * (kernel.eval (Cast.Path.ofCoordinate (time * window.2))).re, 0⟩ : Canonical)))
      first [(0, 1 / 3), (1 / 3, 3 / 11), (2 / 3, 1 / 5)])
    (secondAdmitted : List.Forall₂ (fun program (window : Rational × Rational) => program.Admits
      (fun time => (⟨window.2 * (kernel.eval (Cast.Path.ofCoordinate (time * window.2))).re, 0⟩ : Canonical)))
      second [(0, 1 / 3), (1 / 3, 3 / 11), (2 / 3, 1 / 5)])
    (thirdAdmitted : List.Forall₂ (fun program (window : Rational × Rational) => program.Admits
      (fun time => (⟨window.2 * (kernel.eval (Cast.Path.ofCoordinate (time * window.2))).re, 0⟩ : Canonical)))
      third [(0, 1 / 3), (1 / 3, 3 / 11), (2 / 3, 1 / 5)])
    (fourthAdmitted : List.Forall₂ (fun program (window : Rational × Rational) => program.Admits
      (fun time => (⟨window.2 * (kernel.eval (Cast.Path.ofCoordinate (time * window.2))).re, 0⟩ : Canonical)))
      fourth [(0, 1 / 3), (1 / 3, 3 / 11), (2 / 3, 1 / 5)]) (stage : Nat) :
    Norm.Basic.normSq ((RefinementProgram.geometricSum [source, source, source, source]).sample stage -
      (RefinementProgram.geometricSum (((first ++ second) ++ third) ++ fourth)).sample stage) ≤
        quarterRadius (4 * restoringScale source.errorScale (((first ++ second) ++ third) ++ fourth)) stage := by
  let e1 := (source.model stage).integralSample - (RefinementProgram.geometricSum first).sample stage
  let e2 := (source.model stage).integralSample - (RefinementProgram.geometricSum second).sample stage
  let e3 := (source.model stage).integralSample - (RefinementProgram.geometricSum third).sample stage
  let e4 := (source.model stage).integralSample - (RefinementProgram.geometricSum fourth).sample stage
  have h1 := restoring_word_sample_le source sourceAdmitted first firstAdmitted stage
  have h2 := restoring_word_sample_le source sourceAdmitted second secondAdmitted stage
  have h3 := restoring_word_sample_le source sourceAdmitted third thirdAdmitted stage
  have h4 := restoring_word_sample_le source sourceAdmitted fourth fourthAdmitted stage
  have pair1 := (Norm.Bounds.normSq_add_le_two e1 e2).trans
    (Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct h1 h2)
      (by decide : (0 : Rational) ≤ 2))
  have pair2 := (Norm.Bounds.normSq_add_le_two e3 e4).trans
    (Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct h3 h4)
      (by decide : (0 : Rational) ≤ 2))
  have total := (Norm.Bounds.normSq_add_le_two (e1 + e2) (e3 + e4)).trans
    (Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct pair1 pair2)
      (by decide : (0 : Rational) ≤ 2))
  have exactBudget := total.trans_eq (four_radii _ _ _ _ stage)
  have firstPair := restoringScale_append_le source.errorScale source.errorScale_nonneg first second
  have firstThree := (Arithmetic.add_le_add_direct firstPair
    (Basic.le_refl (restoringScale source.errorScale third))).trans
      (restoringScale_append_le source.errorScale source.errorScale_nonneg (first ++ second) third)
  have all := (Arithmetic.add_le_add_direct firstThree
    (Basic.le_refl (restoringScale source.errorScale fourth))).trans
      (restoringScale_append_le source.errorScale source.errorScale_nonneg ((first ++ second) ++ third) fourth)
  have paid := exactBudget.trans (quarterRadius_scale_mono
    (Arithmetic.mul_le_mul_of_nonneg_left_direct all (by decide : (0 : Rational) ≤ 4)) stage)
  rewrite [RefinementProgram.geometricSum_append_sample, RefinementProgram.geometricSum_append_sample,
    RefinementProgram.geometricSum_append_sample]
  change Norm.Basic.normSq (((source.model stage).integralSample + ((source.model stage).integralSample +
    ((source.model stage).integralSample + ((source.model stage).integralSample + 0)))) -
      (((RefinementProgram.geometricSum first).sample stage + (RefinementProgram.geometricSum second).sample stage) +
        (RefinementProgram.geometricSum third).sample stage + (RefinementProgram.geometricSum fourth).sample stage)) ≤ _
  have same : ((source.model stage).integralSample + ((source.model stage).integralSample +
    ((source.model stage).integralSample + ((source.model stage).integralSample + 0)))) -
      (((RefinementProgram.geometricSum first).sample stage + (RefinementProgram.geometricSum second).sample stage) +
        (RefinementProgram.geometricSum third).sample stage + (RefinementProgram.geometricSum fourth).sample stage) =
      (e1 + e2) + (e3 + e4) := by
    dsimp only [e1, e2, e3, e4]
    ring1
  rewrite [same]
  exact paid

/-- Genuine admission of the twelve original restoring occurrences derives their four-kernel finite sample bound.

The decomposition follows only the actual ordered admission relation.
Its four source pieces remain proof witnesses for the original word;
no path, program, sample equality or winding is supplied by decomposition.
-/
theorem loop_word_sample_le (source : RefinementProgram)
    (sourceAdmitted : source.Admits (fun time => kernel.eval (Cast.Path.ofCoordinate time)))
    (programs : List RefinementProgram)
    (admitted : let windows : List (Rational × Rational) :=
        [(0, 1 / 3), (1 / 3, 3 / 11), (2 / 3, 1 / 5)]
      List.Forall₂ (fun program (window : Rational × Rational) => program.Admits
        (fun time => (⟨window.2 * (kernel.eval (Cast.Path.ofCoordinate (time * window.2))).re, 0⟩ : Canonical)))
        programs (((windows ++ windows) ++ windows) ++ windows)) (stage : Nat) :
    Norm.Basic.normSq ((RefinementProgram.geometricSum [source, source, source, source]).sample stage -
      (RefinementProgram.geometricSum programs).sample stage) ≤
        quarterRadius (4 * restoringScale source.errorScale programs) stage := by
  let windows : List (Rational × Rational) := [(0, 1 / 3), (1 / 3, 3 / 11), (2 / 3, 1 / 5)]
  obtain ⟨earlier, fourth, allOriginal, earlierAdmitted, fourthAdmitted⟩ :=
    Append.forall₂_split_right ((windows ++ windows) ++ windows) windows admitted
  obtain ⟨firstTwo, third, earlierOriginal, firstTwoAdmitted, thirdAdmitted⟩ :=
    Append.forall₂_split_right (windows ++ windows) windows earlierAdmitted
  obtain ⟨first, second, firstTwoOriginal, firstAdmitted, secondAdmitted⟩ :=
    Append.forall₂_split_right windows windows firstTwoAdmitted
  rewrite [allOriginal, earlierOriginal, firstTwoOriginal]
  exact four_restoring_samples_le source sourceAdmitted first second third fourth
    firstAdmitted secondAdmitted thirdAdmitted fourthAdmitted stage

/-- Compare the actual supplied twelve-word and four-kernel output banks through genuine finite source payments.

All original programs, per-occurrence observations and both whole folds
remain supplied data. The kernel bank contains four occurrences of its one
retained controller. Source admission and finite FTC derive the comparison;
no output, period or winding equality is an input.
-/
def loop_word_output_equivalent (kernelProgram : RefinementProgram)
    (kernelAdmitted : kernelProgram.Admits (fun time => kernel.eval (Cast.Path.ofCoordinate time)))
    (kernels programs : List RefinementProgram)
    (kernelsOriginal : kernels = [kernelProgram, kernelProgram, kernelProgram, kernelProgram])
    (admitted : let windows : List (Rational × Rational) :=
        [(0, 1 / 3), (1 / 3, 3 / 11), (2 / 3, 1 / 5)]
      List.Forall₂ (fun program (window : Rational × Rational) => program.Admits
        (fun time => (⟨window.2 * (kernel.eval (Cast.Path.ofCoordinate (time * window.2))).re, 0⟩ : Canonical)))
        programs (((windows ++ windows) ++ windows) ++ windows))
    (kernelObservations : VectorData CoherentNamed kernels.length)
    (observations : VectorData CoherentNamed programs.length)
    (kernelObservationsOriginal : ∀ index : Fin kernels.length,
      kernelObservations index = (kernels[index.val]'index.isLt).output)
    (observationsOriginal : ∀ index : Fin programs.length,
      observations index = (programs[index.val]'index.isLt).output)
    (kernelOutput wordOutput : CoherentNamed)
    (kernelGeometric wordGeometric : GeometricApproximation)
    (kernelOriginal : kernelOutput = RefinementProgram.outputSum kernels)
    (wordOriginal : wordOutput = RefinementProgram.outputSum programs)
    (kernelGeometricOriginal : kernelGeometric = RefinementProgram.geometricSum kernels)
    (geometricOriginal : wordGeometric = RefinementProgram.geometricSum programs) :
    Equivalence.NamedEquivalent kernelOutput.name wordOutput.name :=
  (observed_word_equivalent kernels kernelObservations kernelObservationsOriginal kernelOutput kernelGeometric
    kernelOriginal kernelGeometricOriginal).trans
    ((Comparison.geometricNamed_equivalent_of_samples_close kernelGeometric wordGeometric
      (4 * restoringScale kernelProgram.errorScale programs)
      (Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 4)
        (restoringScale_nonnegative _ kernelProgram.errorScale_nonneg programs))
      (fun stage => by
        rewrite [kernelGeometricOriginal, geometricOriginal, kernelsOriginal]
        exact loop_word_sample_le kernelProgram kernelAdmitted programs admitted stage)).trans
      (observed_word_equivalent programs observations observationsOriginal wordOutput wordGeometric
        wordOriginal geometricOriginal).symm)

/-- The same retained original anchored loop realizes four occurrences of the admitted circle kernel source.

The supplied seed, original four curve differentials and literal twelve-word
identity bind the source admissions to the actual original anchored program
path. Both original observation vectors and whole output/geometric folds
are consumed unchanged. No loop, chart, program or output factory runs in
this comparison, and no integer is inferred from an exponential identity.
-/
def unitLoop_source_output_equivalent
    (seed : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact 1))
    (firstDifferential : RationalCurve.Differential (circle 1))
    (secondDifferential : RationalCurve.Differential (circle Constants.imaginaryUnit))
    (thirdDifferential : RationalCurve.Differential (circle (-1)))
    (fourthDifferential : RationalCurve.Differential (circle (-Constants.imaginaryUnit)))
    (kernelProgram : RefinementProgram)
    (kernelAdmitted : kernelProgram.Admits (fun time => kernel.eval (Cast.Path.ofCoordinate time)))
    (kernels programs : List RefinementProgram)
    (kernelsOriginal : kernels = [kernelProgram, kernelProgram, kernelProgram, kernelProgram])
    (original : programs = (unitLoop seed).2.programs.map
      (fun program => program.scale (⟨0, -1⟩ : Canonical)))
    (kernelObservations : VectorData CoherentNamed kernels.length)
    (observations : VectorData CoherentNamed programs.length)
    (kernelObservationsOriginal : ∀ index : Fin kernels.length,
      kernelObservations index = (kernels[index.val]'index.isLt).output)
    (observationsOriginal : ∀ index : Fin programs.length,
      observations index = (programs[index.val]'index.isLt).output)
    (kernelOutput wordOutput : CoherentNamed)
    (kernelGeometric wordGeometric : GeometricApproximation)
    (kernelOriginal : kernelOutput = RefinementProgram.outputSum kernels)
    (wordOriginal : wordOutput = RefinementProgram.outputSum programs)
    (kernelGeometricOriginal : kernelGeometric = RefinementProgram.geometricSum kernels)
    (geometricOriginal : wordGeometric = RefinementProgram.geometricSum programs) :
    Equivalence.NamedEquivalent kernelOutput.name wordOutput.name :=
  loop_word_output_equivalent kernelProgram kernelAdmitted kernels programs kernelsOriginal (by
    rewrite [original]
    exact scaled_admissions (unitLoop_real_kernel_admits seed firstDifferential
      secondDifferential thirdDifferential fourthDifferential))
    kernelObservations observations kernelObservationsOriginal observationsOriginal
    kernelOutput wordOutput kernelGeometric wordGeometric kernelOriginal wordOriginal
    kernelGeometricOriginal geometricOriginal

/-- A bounded original canonical-side occurrence reads its same retained kernel head. -/
private def kernelOccurrence (kernelProgram : RefinementProgram) (kernels : List RefinementProgram)
    (original : kernels = [kernelProgram, kernelProgram, kernelProgram, kernelProgram])
    (entry : Quadrant) : Fin kernels.length :=
  ⟨entry.val, by rewrite [original]; exact entry.isLt⟩

/-- Each of the four actual retained kernel occurrences has its same original program parent. -/
private theorem kernelOccurrence_program (kernelProgram : RefinementProgram) (kernels : List RefinementProgram)
    (original : kernels = [kernelProgram, kernelProgram, kernelProgram, kernelProgram]) (entry : Quadrant) :
    (kernels[(kernelOccurrence kernelProgram kernels original entry).val]'
      (kernelOccurrence kernelProgram kernels original entry).isLt) = kernelProgram := by
  cases original
  rcases entry with ⟨entry, bound⟩
  cases entry with
  | zero => rfl
  | succ first =>
      cases first with
      | zero => rfl
      | succ second =>
          cases second with
          | zero => rfl
          | succ third =>
              cases third with
              | zero => rfl
              | succ fourth =>
                  exact (Nat.not_lt_zero fourth
                    (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ
                      (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ bound))))).elim

/-- The same original anchored loop has the genuine retained D1 canonical-period source comparison.

Actual original canonical and logarithm programs, all head observations and
whole output/geometric folds remain supplied caches. Four genuine rational
circle-to-diamond source comparisons feed the same independently admitted
kernel controller. The original twelve-window loop theorem then supplies
the other leg. No source, period, winding or desired output equation is an
input, and no chart, loop, program or head observation is reconstructed.
-/
def unitLoop_diamond_compare (diamond : DiamondSource 1)
    (seed : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact 1))
    (firstDifferential : RationalCurve.Differential (circle 1))
    (secondDifferential : RationalCurve.Differential (circle Constants.imaginaryUnit))
    (thirdDifferential : RationalCurve.Differential (circle (-1)))
    (fourthDifferential : RationalCurve.Differential (circle (-Constants.imaginaryUnit)))
    (kernelProgram : RefinementProgram)
    (kernelAdmitted : kernelProgram.Admits (fun time => kernel.eval (Cast.Path.ofCoordinate time)))
    (kernels programs : List RefinementProgram)
    (kernelsOriginal : kernels = [kernelProgram, kernelProgram, kernelProgram, kernelProgram])
    (original : programs = (unitLoop seed).2.programs.map
      (fun program => program.scale (⟨0, -1⟩ : Canonical)))
    (diamondObservations : VectorData CoherentNamed 4)
    (kernelObservations : VectorData CoherentNamed kernels.length)
    (observations : VectorData CoherentNamed programs.length)
    (diamondObservationsOriginal : ∀ index : Quadrant,
      diamondObservations index = (diamond.programs index).output)
    (kernelObservationsOriginal : ∀ index : Fin kernels.length,
      kernelObservations index = (kernels[index.val]'index.isLt).output)
    (observationsOriginal : ∀ index : Fin programs.length,
      observations index = (programs[index.val]'index.isLt).output)
    (diamondOutput kernelOutput wordOutput : CoherentNamed)
    (kernelGeometric wordGeometric : GeometricApproximation)
    (diamondOriginal : diamondOutput = RefinementProgram.outputSum diamond.word)
    (kernelOriginal : kernelOutput = RefinementProgram.outputSum kernels)
    (wordOriginal : wordOutput = RefinementProgram.outputSum programs)
    (kernelGeometricOriginal : kernelGeometric = RefinementProgram.geometricSum kernels)
    (geometricOriginal : wordGeometric = RefinementProgram.geometricSum programs) :
    RefinementProgram.OutputSumComparison programs diamond.word :=
  let entries : List Quadrant := [0, 1, 2, 3]
  let targetHeads := fun entry => kernelObservations (kernelOccurrence kernelProgram kernels kernelsOriginal entry)
  have targetOriginal (entry : Quadrant) : targetHeads entry = kernelProgram.output :=
    (kernelObservationsOriginal (kernelOccurrence kernelProgram kernels kernelsOriginal entry)).trans
      (congrArg RefinementProgram.output (kernelOccurrence_program kernelProgram kernels kernelsOriginal entry))
  let pairs := fun entry => Parameter.Diamond.source_output_equivalent diamond entry kernelProgram kernelAdmitted
    (diamondObservations entry) (targetHeads entry) (diamondObservationsOriginal entry) (targetOriginal entry)
  have kernelMap : kernelOutput = RefinementProgram.outputSum (entries.map (fun _ => kernelProgram)) :=
    kernelOriginal.trans (congrArg RefinementProgram.outputSum kernelsOriginal)
  let paired := RefinementProgram.outputSum_map_compare_ofObservations diamond.programs (fun _ => kernelProgram)
    diamondObservations targetHeads diamondObservationsOriginal targetOriginal pairs entries
    diamondOutput kernelOutput diamondOriginal kernelMap
  have retained := RefinementProgram.outputSum_map_compare_ofObservations_original
    diamond.programs (fun _ => kernelProgram) diamondObservations targetHeads
    diamondObservationsOriginal targetOriginal pairs entries diamondOutput kernelOutput diamondOriginal kernelMap
  let last := Eq.ndrec (motive := fun name => Equivalence.NamedEquivalent paired.first.name name)
    paired.equivalent (congrArg CoherentNamed.name retained.2)
  let first := Eq.ndrec (motive := fun name => Equivalence.NamedEquivalent name kernelOutput.name)
    last (congrArg CoherentNamed.name retained.1)
  let loop := unitLoop_source_output_equivalent seed firstDifferential secondDifferential
    thirdDifferential fourthDifferential kernelProgram kernelAdmitted kernels programs kernelsOriginal original
    kernelObservations observations kernelObservationsOriginal observationsOriginal kernelOutput wordOutput
    kernelGeometric wordGeometric kernelOriginal wordOriginal kernelGeometricOriginal geometricOriginal
  RefinementProgram.OutputSumComparison.ofOutputs wordOutput diamondOutput wordOriginal diamondOriginal
    (first.trans loop).symm

/-- The genuine canonical-to-loop comparison retains both supplied whole source output objects exactly. -/
theorem unitLoop_diamond_compare_original (diamond : DiamondSource 1)
    (seed : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact 1))
    (firstDifferential : RationalCurve.Differential (circle 1))
    (secondDifferential : RationalCurve.Differential (circle Constants.imaginaryUnit))
    (thirdDifferential : RationalCurve.Differential (circle (-1)))
    (fourthDifferential : RationalCurve.Differential (circle (-Constants.imaginaryUnit)))
    (kernelProgram : RefinementProgram)
    (kernelAdmitted : kernelProgram.Admits (fun time => kernel.eval (Cast.Path.ofCoordinate time)))
    (kernels programs : List RefinementProgram)
    (kernelsOriginal : kernels = [kernelProgram, kernelProgram, kernelProgram, kernelProgram])
    (original : programs = (unitLoop seed).2.programs.map
      (fun program => program.scale (⟨0, -1⟩ : Canonical)))
    (diamondObservations : VectorData CoherentNamed 4)
    (kernelObservations : VectorData CoherentNamed kernels.length)
    (observations : VectorData CoherentNamed programs.length)
    (diamondObservationsOriginal : ∀ index : Quadrant,
      diamondObservations index = (diamond.programs index).output)
    (kernelObservationsOriginal : ∀ index : Fin kernels.length,
      kernelObservations index = (kernels[index.val]'index.isLt).output)
    (observationsOriginal : ∀ index : Fin programs.length,
      observations index = (programs[index.val]'index.isLt).output)
    (diamondOutput kernelOutput wordOutput : CoherentNamed)
    (kernelGeometric wordGeometric : GeometricApproximation)
    (diamondOriginal : diamondOutput = RefinementProgram.outputSum diamond.word)
    (kernelOriginal : kernelOutput = RefinementProgram.outputSum kernels)
    (wordOriginal : wordOutput = RefinementProgram.outputSum programs)
    (kernelGeometricOriginal : kernelGeometric = RefinementProgram.geometricSum kernels)
    (geometricOriginal : wordGeometric = RefinementProgram.geometricSum programs) :
    (unitLoop_diamond_compare diamond seed firstDifferential secondDifferential thirdDifferential fourthDifferential
      kernelProgram kernelAdmitted kernels programs kernelsOriginal original
      diamondObservations kernelObservations observations diamondObservationsOriginal
      kernelObservationsOriginal observationsOriginal diamondOutput kernelOutput wordOutput
      kernelGeometric wordGeometric diamondOriginal kernelOriginal wordOriginal
      kernelGeometricOriginal geometricOriginal).first = wordOutput ∧
    (unitLoop_diamond_compare diamond seed firstDifferential secondDifferential thirdDifferential fourthDifferential
      kernelProgram kernelAdmitted kernels programs kernelsOriginal original
      diamondObservations kernelObservations observations diamondObservationsOriginal
      kernelObservationsOriginal observationsOriginal diamondOutput kernelOutput wordOutput
      kernelGeometric wordGeometric diamondOriginal kernelOriginal wordOriginal
      kernelGeometricOriginal geometricOriginal).last = diamondOutput := ⟨rfl, rfl⟩

/-- A retained original restoring-word member pays its source trace through its own admission.

The actual ordered admission relation selects the original window without
creating a program or chart. Only that same program's singleton cells are
used, and its genuine purely imaginary coefficient cancels its trace.
-/
private theorem restored_trace_sample {base : Canonical}
    {differential : RationalCurve.Differential (circle base)}
    {programs : List RefinementProgram} {windows : List (Rational × Rational)}
    (admitted : List.Forall₂ (fun program window =>
      RestoredAdmission differential program window.1 window.2) programs windows)
    (program : RefinementProgram) (member : program ∈ programs)
    (singletons : ∀ stage, ∃ cell, (program.model stage).cells = [cell]) (stage : Nat) :
    Norm.Basic.normSq ((program.model stage).integralSample +
      Canonical.conj (program.model stage).integralSample) ≤ quarterRadius (16 * program.errorScale) stage := by
  induction admitted with
  | nil => cases member
  | @cons head window remaining rest paid tail retained =>
      cases member with
      | head =>
          exact (paid.admits singletons).trace_zero_sample_le (by
            intro time _ _
            apply Canonical.ext
            · change (0 : Rational) + 0 = 0
              ring1
            · change _ + -_ = (0 : Rational)
              ring1) stage
      | tail _ present => exact retained present

/-- The four original quarter admissions pay the trace of their actual twelve-program loop.

Each occurrence uses its own retained restoring window, curve differential
and singleton source model. The original concatenation preserves all chart
seams, axes and multiplicities. The finite sum allowance is derived from
these individual admissions, without a source or period identity premise.
-/
theorem unitLoop_trace_sample_le
    (seed : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact 1))
    (firstDifferential : RationalCurve.Differential (circle 1))
    (secondDifferential : RationalCurve.Differential (circle Constants.imaginaryUnit))
    (thirdDifferential : RationalCurve.Differential (circle (-1)))
    (fourthDifferential : RationalCurve.Differential (circle (-Constants.imaginaryUnit))) (stage : Nat) :
    Norm.Basic.normSq
      ((RefinementProgram.geometricSum (unitLoop seed).2.programs).sample stage +
        Canonical.conj ((RefinementProgram.geometricSum (unitLoop seed).2.programs).sample stage)) ≤
      quarterRadius (((unitLoop seed).2.programs.length : Rational) *
        Squares.coordinateSum ((unitLoop seed).2.programs.map (fun program => 16 * program.errorScale))) stage := by
  let programs := (unitLoop seed).2.programs
  let sample := fun program : RefinementProgram => (program.model stage).integralSample
  let budget := fun program : RefinementProgram => 16 * program.errorScale
  have paid (program : RefinementProgram) (member : program ∈ programs) :
      Norm.Basic.normSq (sample program + Canonical.conj (sample program)) ≤ quarterRadius (budget program) stage := by
    have singletons := unitLoop_model_singletons seed program member
    obtain ⟨first, second, third, fourth, original, firstPaid, secondPaid, thirdPaid, fourthPaid⟩ :=
      unitLoop_admission seed firstDifferential secondDifferential thirdDifferential fourthDifferential
    change program ∈ (unitLoop seed).2.programs at member
    rewrite [original] at member
    rcases Membership.mem_append.mp member with earlier | fourthMember
    · rcases Membership.mem_append.mp earlier with earlier | thirdMember
      · rcases Membership.mem_append.mp earlier with firstMember | secondMember
        · exact restored_trace_sample firstPaid program firstMember singletons stage
        · exact restored_trace_sample secondPaid program secondMember singletons stage
      · exact restored_trace_sample thirdPaid program thirdMember singletons stage
    · exact restored_trace_sample fourthPaid program fourthMember singletons stage
  have estimate := Norm.Sum.Bounds.normSq_gaussianSum_map_sub_le_sum programs
    (fun program => sample program + Canonical.conj (sample program)) (fun _ => 0)
    (fun program => quarterRadius (budget program) stage) (by
      intro program member
      rewrite [sub_zero]
      exact paid program member)
  have zeros (entries : List RefinementProgram) :
      Norm.Sum.Basic.gaussianSum (entries.map (fun _ => (0 : Canonical))) = 0 := by
    induction entries with
    | nil => rfl
    | cons head tail retained =>
        exact (congrArg (fun value : Canonical => 0 + value) retained).trans (Basic.zero_add 0)
  have conjugates : Norm.Sum.Basic.gaussianSum (programs.map (fun program => Canonical.conj (sample program))) =
      Canonical.conj (Norm.Sum.Basic.gaussianSum (programs.map sample)) :=
    (congrArg Norm.Sum.Basic.gaussianSum (Map.map_map Canonical.conj sample programs).symm).trans
      (Norm.Sum.Basic.gaussianSum_conj _)
  have decay : Squares.coordinateSum (programs.map (fun program => quarterRadius (budget program) stage)) =
      Squares.coordinateSum (programs.map budget) * (1 / 4 : Rational) ^ stage := by
    have pointwise := FiniteSum.Fin.sumFin_congr (fun index : Fin programs.length =>
      quarterRadius_eq_mul_pow (budget (programs[index.val]'index.isLt)) stage)
    exact (Squares.coordinateSum_map_eq_sumFin _ _).trans (pointwise.trans
      ((FiniteSum.Fin.sumFin_mul_right _ _).trans
        (congrArg (fun amount : Rational => amount * (1 / 4 : Rational) ^ stage)
          (Squares.coordinateSum_map_eq_sumFin programs budget).symm)))
  rewrite [zeros, Basic.sub_zero, ← Norm.Sum.Basic.gaussianSum_map_add, conjugates] at estimate
  rewrite [RefinementProgram.geometricSum_sample_eq_gaussianSum]
  exact estimate.trans_eq (by
    change _ * Squares.coordinateSum (programs.map (fun program => quarterRadius (budget program) stage)) = _
    rewrite [decay, quarterRadius_eq_mul_pow]
    exact (Fraction.Field.mul_assoc _ _ _).symm)

/-- Adopt the original loop's saved whole source, trace and finite payment using its four genuine quarter admissions.

The supplied Integral, geometric fold and completed comparison retain the
same original twelve ordered heads and FTC. Only the actual trace controller
is paid here; the independently scanned winding and anchored initial
correction remain distinct data, with no source or integer relation assumed.
-/
def unitLoop_trace_outputs_ofObservations
    (seed : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact 1))
    (firstDifferential : RationalCurve.Differential (circle 1))
    (secondDifferential : RationalCurve.Differential (circle Constants.imaginaryUnit))
    (thirdDifferential : RationalCurve.Differential (circle (-1)))
    (fourthDifferential : RationalCurve.Differential (circle (-Constants.imaginaryUnit)))
    (programs : List RefinementProgram) (programsOriginal : programs = (unitLoop seed).2.programs)
    (integral : PrimitivePath.Integral (unitLoop seed).2) (sourceGeometric trace : GeometricApproximation)
    (sourceOriginal : sourceGeometric = RefinementProgram.geometricSum programs)
    (sourceComparison : Equivalence.NamedEquivalent integral.output.name
      (PeriodMatrix.geometricNamed sourceGeometric).name)
    (_comparisonOriginal : sourceComparison = integral.geometricComparison sourceGeometric
      (sourceOriginal.trans (congrArg RefinementProgram.geometricSum programsOriginal)))
    (traceOriginal : trace = sourceGeometric.add sourceGeometric.conj) (payment : Rational)
    (paymentOriginal : payment = (programs.length : Rational) *
      Squares.coordinateSum (programs.map (fun program => 16 * program.errorScale))) :
    Equivalence.NamedEquivalent integral.output.name (PeriodMatrix.geometricNamed sourceGeometric).name ×
      Equivalence.NamedEquivalent (PeriodMatrix.geometricNamed trace).name (CoherentNamed.Coherence.exact 0).name := by
  have nonnegative : 0 ≤ payment := by
    rewrite [paymentOriginal]
    exact Arithmetic.mul_nonneg_direct (Fraction.Cast.Order.natCast_le_direct (Nat.zero_le _))
      (Squares.coordinateSum_map_nonnegative _ _ (by
        intro program _
        exact Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 16) program.errorScale_nonneg))
  have samples (stage : Nat) : Norm.Basic.normSq
      (trace.sample stage - (GeometricApproximation.exact 0).sample stage) ≤ quarterRadius payment stage := by
    rewrite [traceOriginal, GeometricApproximation.add_sample, GeometricApproximation.conj_sample,
      GeometricApproximation.exact_sample, sub_zero,
      sourceOriginal, paymentOriginal, programsOriginal]
    exact unitLoop_trace_sample_le seed firstDifferential secondDifferential thirdDifferential fourthDifferential stage
  let compared := Comparison.geometricNamed_equivalent_of_samples_close trace
    (GeometricApproximation.exact 0) payment nonnegative samples
  exact ⟨sourceComparison,
    compared.trans (Geometric.Coherent.Comparison.geometricExact_equivalent_exact 0)⟩

/-- Adopt the genuine original period comparisons and recover the unscaled twelve-source period units.

The canonical and minus-imaginary loop comparisons retain their exact
original constructors, programs, completed Integral/head banks, retained
endpoint increment and whole geometric folds. Exact multiplication by i inverts the genuine -i scaling;
no period equality, source admission, integer or exponential equation is
an input. Only the missing arithmetic comparison is constructed, while
all source programs, observations and finite FTCs are supplied caches.
-/
def unitLoop_period_ofComparisons (diamond : DiamondSource 1)
    (seed : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact 1))
    (loop : (terminal : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact 1)) ×
      PrimitivePath seed.output terminal.output)
    (loopOriginal : loop = unitLoop seed)
    (programs : List RefinementProgram) (programsOriginal : programs = loop.2.programs)
    (integral : PrimitivePath.Integral loop.2)
    (firstDifferential : RationalCurve.Differential (circle 1))
    (secondDifferential : RationalCurve.Differential (circle Constants.imaginaryUnit))
    (thirdDifferential : RationalCurve.Differential (circle (-1)))
    (fourthDifferential : RationalCurve.Differential (circle (-Constants.imaginaryUnit)))
    (kernelProgram : RefinementProgram)
    (kernelAdmitted : kernelProgram.Admits (fun time => kernel.eval (Cast.Path.ofCoordinate time)))
    (kernels scaledPrograms : List RefinementProgram)
    (kernelsOriginal : kernels = [kernelProgram, kernelProgram, kernelProgram, kernelProgram])
    (scaledOriginal : scaledPrograms = (unitLoop seed).2.programs.map
      (fun program => program.scale (⟨0, -1⟩ : Canonical)))
    (diamondObservations : VectorData CoherentNamed 4)
    (kernelObservations : VectorData CoherentNamed kernels.length)
    (observations : VectorData CoherentNamed scaledPrograms.length)
    (diamondObservationsOriginal : ∀ index : Quadrant,
      diamondObservations index = (diamond.programs index).output)
    (kernelObservationsOriginal : ∀ index : Fin kernels.length,
      kernelObservations index = (kernels[index.val]'index.isLt).output)
    (observationsOriginal : ∀ index : Fin scaledPrograms.length,
      observations index = (scaledPrograms[index.val]'index.isLt).output)
    (diamondOutput kernelOutput scaledOutput : CoherentNamed)
    (kernelGeometric scaledGeometric : GeometricApproximation)
    (diamondOriginal : diamondOutput = RefinementProgram.outputSum diamond.word)
    (kernelOriginal : kernelOutput = RefinementProgram.outputSum kernels)
    (outputOriginal : scaledOutput = RefinementProgram.outputSum scaledPrograms)
    (kernelGeometricOriginal : kernelGeometric = RefinementProgram.geometricSum kernels)
    (scaledGeometricOriginal : scaledGeometric = RefinementProgram.geometricSum scaledPrograms)
    (unscaledGeometric : GeometricApproximation)
    (unscaledGeometricOriginal : unscaledGeometric = RefinementProgram.geometricSum programs)
    (comparison : RefinementProgram.OutputSumComparison scaledPrograms diamond.word)
    (comparisonOriginal : comparison = unitLoop_diamond_compare diamond seed firstDifferential secondDifferential
      thirdDifferential fourthDifferential kernelProgram kernelAdmitted kernels scaledPrograms kernelsOriginal
      scaledOriginal diamondObservations kernelObservations observations diamondObservationsOriginal
      kernelObservationsOriginal observationsOriginal diamondOutput kernelOutput scaledOutput kernelGeometric
      scaledGeometric diamondOriginal kernelOriginal outputOriginal kernelGeometricOriginal scaledGeometricOriginal)
    (scaling : Equivalence.NamedEquivalent scaledOutput.name
      (CoherentNamed.mul (CoherentNamed.Coherence.exact (⟨0, -1⟩ : Canonical))
        (primitiveDifference seed.output loop.1.output)).name)
    (scalingOriginal : scaling = integral.scaledComparison programs programsOriginal (⟨0, -1⟩ : Canonical)
      scaledPrograms (scaledOriginal.trans (congrArg (fun word : List RefinementProgram =>
        word.map (fun program => program.scale (⟨0, -1⟩ : Canonical)))
        (programsOriginal.trans (congrArg (fun actual => actual.2.programs) loopOriginal)).symm))
      observations observationsOriginal scaledOutput unscaledGeometric scaledGeometric
      outputOriginal unscaledGeometricOriginal scaledGeometricOriginal)
    (increment : CoherentNamed)
    (incrementOriginal : increment = primitiveDifference seed.output loop.1.output)
    (result : CoherentNamed)
    (resultOriginal : result = CoherentNamed.mul (CoherentNamed.Coherence.exact Constants.imaginaryUnit)
      diamondOutput) : Equivalence.NamedEquivalent integral.output.name result.name := by
  have retained := unitLoop_diamond_compare_original diamond seed firstDifferential secondDifferential
    thirdDifferential fourthDifferential kernelProgram kernelAdmitted kernels scaledPrograms kernelsOriginal
    scaledOriginal diamondObservations kernelObservations observations diamondObservationsOriginal
    kernelObservationsOriginal observationsOriginal diamondOutput kernelOutput scaledOutput kernelGeometric
    scaledGeometric diamondOriginal kernelOriginal outputOriginal kernelGeometricOriginal scaledGeometricOriginal
  rewrite [← comparisonOriginal] at retained
  let canonical := comparison.onOutputs scaledOutput diamondOutput retained.1 retained.2
  let savedScaling := Eq.ndrec (motive := fun _ => Equivalence.NamedEquivalent scaledOutput.name
    (CoherentNamed.mul (CoherentNamed.Coherence.exact (⟨0, -1⟩ : Canonical))
      (primitiveDifference seed.output loop.1.output)).name) scaling scalingOriginal
  let positive := CoherentNamed.Coherence.exact Constants.imaginaryUnit
  let negative := CoherentNamed.Coherence.exact (⟨0, -1⟩ : Canonical)
  let scaledIncrement := Eq.ndrec (motive := fun value : CoherentNamed =>
    Equivalence.NamedEquivalent scaledOutput.name (CoherentNamed.mul negative value).name)
    savedScaling incrementOriginal.symm
  let savedFTC := Eq.ndrec (motive := fun value : CoherentNamed =>
    Equivalence.NamedEquivalent integral.output.name value.name) integral.comparison incrementOriginal.symm
  have inverse : Equivalence.NamedEquivalent (CoherentNamed.mul positive negative).name
      (CoherentNamed.Coherence.exact 1).name := by
    have scalar : Constants.imaginaryUnit * (⟨0, -1⟩ : Canonical) = 1 := by decide
    have exactProduct := Name.Coherent.Exact.Arithmetic.exact_mul Constants.imaginaryUnit (⟨0, -1⟩ : Canonical)
    rewrite [scalar] at exactProduct
    exact exactProduct
  have multiplied := Name.Coherent.Arithmetic.Product.Congruence.coherentMul_respects
    positive positive diamondOutput (CoherentNamed.mul negative increment)
    (Equivalence.NamedEquivalent.refl _) (canonical.symm.trans scaledIncrement)
  have cancel := (Name.Coherent.Arithmetic.Product.Laws.coherentMul_assoc positive negative increment).symm.trans
    ((Name.Coherent.Arithmetic.Product.Congruence.coherentMul_respects
      (CoherentNamed.mul positive negative) (CoherentNamed.Coherence.exact 1) increment increment
      inverse (Equivalence.NamedEquivalent.refl _)).trans (Arithmetic.Mul.coherentMul_one_left increment))
  have source := savedFTC.trans (multiplied.trans cancel).symm
  cases resultOriginal
  exact source

end Purelib.RationalFunctions.Curve.Canonical.Circle.Logarithm
