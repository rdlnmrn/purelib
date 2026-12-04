module

public import Purelib.Geometry.Rational.Box.Polynomial.Source
public import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Integration.Polynomial.Gaussian.Partition.Compiled
import Purelib.Integration.Polynomial.Gaussian.Partition.Request
import Purelib.Integration.Polynomial.Gaussian.Partition.Source
import Purelib.Integration.Program.Gaussian.Cached.Basic
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Geometric.QuarterRadius
/-!
# Original polynomial boundary families as cached integral programs

Each supplied original four-side cache supplies one exact polynomial
source stage. The same supplied boundary family and its actual integral
coherence determine the original cached program. Its initial source cache
is retained by the zero stage and supplies the same center bound. Local
polynomial source allowance remains separate from model coherence.
-/

public section

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Integration.Polynomial.Gaussian
open Purelib.Integration.Program.Gaussian.Cached.Basic (CachedModel CachedProgram)
open Purelib.CCL.Progressive

variable {box : Box} {horizontal vertical : Sparse Rational 2}

/-- Compile the same supplied original boundary cache into its exact original four-source cached model. -/
@[expose] def cachedModel (boundary : PolynomialBoundary box horizontal vertical) : CachedModel :=
  let source := boundary.source
  let request := Partition.Request.CutRequest.every [] source
  let compiled := Partition.Compiled.compilePartition source request
  IntegrationPrograms.CachedModel.ofPartition compiled

/-- The actual original cached model sample reads the same supplied boundary's signed source integral. -/
theorem cachedModel_sample (boundary : PolynomialBoundary box horizontal vertical) :
    boundary.cachedModel.sample = boundary.integral := by
  let source := boundary.source
  let request := Partition.Request.CutRequest.every [] source
  exact (Partition.Compiled.compilePartition source request).sample_source.trans boundary.source_sample

/-- Every actual original polynomial source model has exact zero local source allowance. -/
theorem cachedModel_allowance (boundary : PolynomialBoundary box horizontal vertical) :
    boundary.cachedModel.allowance = 0 := rfl

/-- A boundary family is the dependent function of the original indexed four-side caches. -/
abbrev Family (horizontal vertical : Nat → Sparse Rational 2) :=
  (depth : Nat) → PolynomialBoundary box (horizontal depth) (vertical depth)

namespace Family

variable {horizontal vertical : Nat → Sparse Rational 2}

/-- Actual original boundary integral samples satisfy the supplied finite geometric coherence scale. -/
@[expose] def Coherent (family : Family (box := box) horizontal vertical) (errorScale : Rational) : Prop :=
  ∀ {earlier later : Nat}, earlier ≤ later →
    Norm.Basic.normSq ((family later).integral - (family earlier).integral) ≤
      quarterRadius errorScale earlier

/-- Adopt the supplied original initial cache before producing later original boundary source stages. -/
@[expose] def stages (family : Family (box := box) horizontal vertical) (initial : CachedModel)
    (_initial_eq : initial = (family 0).cachedModel) : Nat → CachedModel :=
  fun
    | 0 => initial
    | depth + 1 => (family (depth + 1)).cachedModel

/-- Every original stage occurrence reads the same supplied original boundary cache's model. -/
theorem stages_eq (family : Family (box := box) horizontal vertical) (initial : CachedModel)
    (initial_eq : initial = (family 0).cachedModel) (depth : Nat) :
    stages family initial initial_eq depth = (family depth).cachedModel := by
  cases depth with
  | zero => exact initial_eq
  | succ depth => rfl

/-- Each retained source-stage sample reads its same original boundary occurrence's actual integral. -/
theorem stages_sample (family : Family (box := box) horizontal vertical) (initial : CachedModel)
    (initial_eq : initial = (family 0).cachedModel) (depth : Nat) :
    (stages family initial initial_eq depth).sample = (family depth).integral :=
  (congrArg (fun original : CachedModel => original.sample) (stages_eq family initial initial_eq depth)).trans
    (family depth).cachedModel_sample

/-- The same original source-stage family has exact zero local model allowance at every original index. -/
theorem stages_allowance (family : Family (box := box) horizontal vertical) (initial : CachedModel)
    (initial_eq : initial = (family 0).cachedModel) (depth : Nat) :
    (stages family initial initial_eq depth).allowance = 0 :=
  (congrArg (fun original : CachedModel => original.allowance) (stages_eq family initial initial_eq depth)).trans
    (family depth).cachedModel_allowance

/-- Proved actual boundary coherence pays the same retained source-stage sample differences. -/
theorem stages_later_close (family : Family (box := box) horizontal vertical) (errorScale : Rational)
    (coherent : Coherent family errorScale) (initial : CachedModel) (initial_eq : initial = (family 0).cachedModel)
    {earlier later : Nat} (ordered : earlier ≤ later) :
    Norm.Basic.normSq ((stages family initial initial_eq later).sample -
      (stages family initial initial_eq earlier).sample) ≤ quarterRadius errorScale earlier := by
  rewrite [stages_sample, stages_sample]
  exact coherent ordered

/-- The original zero-index geometric request reads the same supplied error scale directly. -/
private theorem initial_radius (errorScale : Rational) :
    quarterRadius errorScale 0 = errorScale := by
  rewrite [quarterRadius_eq_mul_pow, pow_zero, Fraction.Field.mul_one_direct]
  rfl

/-- The same original initial source cache and actual coherence bound control every retained stage sample. -/
theorem stages_bounded (family : Family (box := box) horizontal vertical) (errorScale : Rational)
    (coherent : Coherent family errorScale) (initial : CachedModel) (initial_eq : initial = (family 0).cachedModel)
    (depth : Nat) :
    Norm.Basic.normSq (stages family initial initial_eq depth).sample ≤
      2 * (errorScale + Norm.Basic.normSq initial.sample) := by
  have close := stages_later_close family errorScale coherent initial initial_eq
    (earlier := 0) (later := depth) (Nat.zero_le depth)
  rewrite [initial_radius] at close
  have triangle := Norm.Bounds.normSq_add_le_two
    ((stages family initial initial_eq depth).sample - initial.sample) initial.sample
  have original : (stages family initial initial_eq depth).sample - initial.sample +
      initial.sample = (stages family initial initial_eq depth).sample := by ring1
  rewrite [original] at triangle
  exact triangle.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Arithmetic.add_le_add_right_direct close (Norm.Basic.normSq initial.sample))
    (by decide : (0 : Rational) ≤ 2))

/-- Read the same supplied error scale and initial source sample quadrance in the actual program center bound. -/
@[expose] def centerBound (errorScale : Rational) (initial : CachedModel) : Rational :=
  2 * (errorScale + Norm.Basic.normSq initial.sample)

/-- A nonnegative original error scale and retained initial sample give a nonnegative actual center bound. -/
theorem centerBound_nonnegative (errorScale : Rational) (nonnegative : 0 ≤ errorScale) (initial : CachedModel) :
    0 ≤ centerBound errorScale initial := by
  have both := Arithmetic.add_le_add_direct nonnegative (Norm.Basic.normSq_nonneg initial.sample)
  have bounded : (0 : Rational) ≤ errorScale + Norm.Basic.normSq initial.sample := by
    calc
      _ = (0 : Rational) + 0 := by ring1
      _ ≤ _ := both
  exact Arithmetic.mul_nonneg_direct (by decide) bounded

/-- Adopt the actual original initial source model in the same boundary-family program.

The supplied complete model is retained at index zero and in the original
center bound. Later stages use the same original family. All error scales,
coherence, allowance and boundedness fields keep their original meanings.
-/
@[expose] def programOfInitial (family : Family (box := box) horizontal vertical) (errorScale : Rational)
    (nonnegative : 0 ≤ errorScale) (coherent : Coherent family errorScale)
    (initial : CachedModel) (initial_eq : initial = (family 0).cachedModel) : CachedProgram :=
  let retained := stages family initial initial_eq
  { stage := retained
    errorScale := errorScale
    errorScale_nonneg := nonnegative
    modelAllowance_le := by
      intro depth
      change (stages family initial initial_eq depth).allowance ≤ quarterRadius errorScale depth
      rewrite [stages_allowance]
      exact quarterRadius_nonneg nonnegative depth
    later_close := fun ordered => stages_later_close family errorScale coherent initial initial_eq ordered
    centerBound := centerBound errorScale initial
    centerBound_nonneg := centerBound_nonnegative errorScale nonnegative initial
    sample_bounded := fun depth => stages_bounded family errorScale coherent initial initial_eq depth }

/-- The adopting program's zero stage is the same complete supplied source model. -/
theorem programOfInitial_initial (family : Family (box := box) horizontal vertical) (errorScale : Rational)
    (nonnegative : 0 ≤ errorScale) (coherent : Coherent family errorScale)
    (initial : CachedModel) (initial_eq : initial = (family 0).cachedModel) :
    (programOfInitial family errorScale nonnegative coherent initial initial_eq).stage 0 = initial := rfl

/-- Construct one original cached program from its same supplied boundary family and proved actual sample coherence.

The initial exact source stage is computed once and adopted by the shared
original program constructor. The complete stage, controller, scale and
boundedness data are the same as for an independently retained initial cache.
-/
@[expose] def program (family : Family (box := box) horizontal vertical) (errorScale : Rational)
    (nonnegative : 0 ≤ errorScale) (coherent : Coherent family errorScale) : CachedProgram :=
  let initial := (family 0).cachedModel
  programOfInitial family errorScale nonnegative coherent initial rfl

/-- Adopting a genuinely original initial model preserves the entire original program.

This equality includes its stage function, center bound, error controller
and all retained proof fields, rather than only its numerical samples.
-/
theorem programOfInitial_eq_program (family : Family (box := box) horizontal vertical) (errorScale : Rational)
    (nonnegative : 0 ≤ errorScale) (coherent : Coherent family errorScale)
    (initial : CachedModel) (initial_eq : initial = (family 0).cachedModel) :
    programOfInitial family errorScale nonnegative coherent initial initial_eq =
      program family errorScale nonnegative coherent := by
  cases initial_eq
  rfl

/-- The constructed original program retains the same actual boundary family and supplied initial-stage adoption. -/
theorem program_stage (family : Family (box := box) horizontal vertical) (errorScale : Rational)
    (nonnegative : 0 ≤ errorScale) (coherent : Coherent family errorScale) (depth : Nat) :
    (program family errorScale nonnegative coherent).stage depth =
      stages family (family 0).cachedModel rfl depth := rfl

/-- Each actual program sample reads the same original indexed boundary integral. -/
theorem program_sample (family : Family (box := box) horizontal vertical) (errorScale : Rational)
    (nonnegative : 0 ≤ errorScale) (coherent : Coherent family errorScale) (depth : Nat) :
    (program family errorScale nonnegative coherent).approximation.sample depth = (family depth).integral :=
  stages_sample family (family 0).cachedModel rfl depth

end Family

end Purelib.Geometry.Rational.Box.PolynomialBoundary
