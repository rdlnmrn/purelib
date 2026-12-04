module

public import Purelib.Data.Gaussian.Cast
import Purelib.Data.List.Map
import Purelib.Data.List.Reverse
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Integration.Polynomial.Gaussian.Path.Basic
public import Purelib.Integration.Polynomial.Gaussian.Path.Reversal
public import Purelib.Integration.Program.Gaussian.Basic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Integration.Polynomial.Gaussian.Path.Allowance
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

open Purelib.Data.Rat.Geometric.QuarterRadius
section
@[expose] public section

/-!
# Progressive finite integration with Gaussian coefficients

This is the period-facing integration kernel.  Every model is still a finite
list of rationally parameterized cells, but its local polynomial coefficients
are Gaussian rationals.  Hence a cell can approximate a genuinely complex
coefficient before multiplication by the complex path displacement.
-/

namespace Purelib.Integration.Program.Gaussian
section RefinementProgram

open Purelib.Integration.Polynomial.Gaussian.Path in
open Purelib.Integration.Program in
set_option genInjectivity false in
/-- A retained model sequence with negated original samples and the original program's geometric allowance bound. -/
structure Basic.RefinementProgram.ReversalModels (program :
  Gaussian.Basic.RefinementProgram) where
  /-- The retained reversed model sequence for this exact original program. -/ model : Nat -> Basic.PathModel
  /-- Every retained reversed model sample is the negative original stage sample. -/ integral_eq : forall index,
    (model index).integralSample = -(program.model index).integralSample
  /-- Each retained model allowance obeys the original program's geometric error scale. -/ aggregate_le : forall index,
    (model index).aggregateAllowance <=
      quarterRadius program.errorScale index

constructive_injectivity Basic.RefinementProgram.ReversalModels

namespace Reversal.RefinementProgram.ReversalModels

open Purelib.Integration.Polynomial.Gaussian.Path in
open Purelib.Integration.Program in
/-- Build retained reversal models from exact stagewise path reversals and their supplied allowance certificates. -/
def ofPathReversals (program :
  Gaussian.Basic.RefinementProgram)
    (reversals : forall index, Basic.PathModel.Reversal (program.model index))
    (aggregate_le : forall index,
      ((program.model index).reverse (reversals index)).aggregateAllowance <=
        quarterRadius program.errorScale index) :
    Gaussian.Basic.RefinementProgram.ReversalModels program where
  model := fun index => (program.model index).reverse (reversals index)
  integral_eq := by
    intro index
    exact Basic.PathModel.reverse_integralSample _ _
  aggregate_le := aggregate_le

end Reversal.RefinementProgram.ReversalModels

open Purelib.Data.Gaussian in
open Purelib.Integration.Program in
/-- Build the program with retained reversal models while preserving the original error scale and center bound.

The supplied sample-negation equations transfer the original later-close and sample-size certificates without changing
either numerical scale. -/
def Basic.RefinementProgram.reverse (program :
  Gaussian.Basic.RefinementProgram) (models : Basic.RefinementProgram.ReversalModels program) :
    Gaussian.Basic.RefinementProgram where
  model := models.model
  errorScale := program.errorScale
  errorScale_nonneg := program.errorScale_nonneg
  modelAllowance_le := models.aggregate_le
  later_close := by
    intro earlier later order
    rw [models.integral_eq, models.integral_eq]
    have identity :
        -(program.model later).integralSample -
            -(program.model earlier).integralSample =
          -((program.model later).integralSample -
            (program.model earlier).integralSample) := by
      apply Basic.ext <;>
        simp only [Basic.neg_re, Basic.neg_im, Basic.sub_re, Basic.sub_im] <;> ring1
    rw [identity, Basic.Canonical.normSq_neg]
    exact program.later_close order
  centerBound := program.centerBound
  centerBound_nonneg := program.centerBound_nonneg
  sample_bounded := by
    intro index
    rw [models.integral_eq, Basic.Canonical.normSq_neg]
    exact program.sample_bounded index

open Purelib.Integration.Program in
/-- Each retained reversed-program sample is the negative of its exact original stage sample. -/
@[simp] theorem Basic.RefinementProgram.reverse_integralSample (program :
  Gaussian.Basic.RefinementProgram)
    (models : Basic.RefinementProgram.ReversalModels program) (index : Nat) :
    ((Basic.RefinementProgram.reverse program models).model index).integralSample =
      -(program.model index).integralSample :=
  models.integral_eq index
end RefinementProgram

end Purelib.Integration.Program.Gaussian

end

public section

namespace Purelib.Integration.Program.Gaussian.Basic.RefinementProgram

/-- Retain the actual local parameter reversal of every original stage cell.

The retained sequence keeps all original cell occurrences and observation
readings in reversed traversal order. The proved coefficient substitution
negates samples and preserves the exact original aggregate allowances.
-/
@[expose] def ReversalModels.ofParameter (program : RefinementProgram) : ReversalModels program where
  model := fun index => (program.model index).reverseParameter
  integral_eq := fun index => (program.model index).reverseParameter_integralSample
  aggregate_le := by
    intro index
    rw [(program.model index).reverseParameter_aggregateAllowance]
    exact program.modelAllowance_le index

/-- Reverse every original stage cell and its actual unit parameter with the original program's certified scales. -/
@[expose] def reverseParameter (program : RefinementProgram) : RefinementProgram :=
  program.reverse (ReversalModels.ofParameter program)

/-- The reversed program reads the genuine parameter-reversed original stage model. -/
theorem reverseParameter_model (program : RefinementProgram) (index : Nat) :
    program.reverseParameter.model index = (program.model index).reverseParameter := rfl

/-- Each actual reversed stage sample is the negative original stage sample. -/
theorem reverseParameter_integralSample (program : RefinementProgram) (index : Nat) :
    (program.reverseParameter.model index).integralSample = -(program.model index).integralSample :=
  (program.model index).reverseParameter_integralSample

/-- Actual stage reversal retains the original program's exact aggregate error payment. -/
theorem reverseParameter_aggregateAllowance (program : RefinementProgram) (index : Nat) :
    (program.reverseParameter.model index).aggregateAllowance = (program.model index).aggregateAllowance :=
  (program.model index).reverseParameter_aggregateAllowance

open Purelib
open Purelib.Data
open Purelib.Data.List
open Purelib.Polynomial.Ascending.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order

/-- Genuine source-program reversal preserves every whole-cell weighted-error bound at the complementary parameter.

The original coefficient substitution and observation caches are retained.
Every actual reversed cell pays its same original weighted allowance for
the negative of the original supplied differential reading.
-/
theorem reverseParameter_weighted_error (program : RefinementProgram) (reading : Rational → Canonical)
    (bounded : ∀ depth parameter, 0 ≤ parameter → parameter ≤ 1 → ∀ cell,
      cell ∈ (program.model depth).cells →
        Gaussian.Norm.Basic.normSq
          (cell.displacement * Evaluation.eval cell.polynomial
            (Gaussian.Cast.Path.ofCoordinate parameter) - reading parameter) ≤ cell.weightedAllowance) :
    ∀ depth parameter, 0 ≤ parameter → parameter ≤ 1 → ∀ cell,
      cell ∈ (program.reverseParameter.model depth).cells →
        Gaussian.Norm.Basic.normSq
          (cell.displacement * Evaluation.eval cell.polynomial
            (Gaussian.Cast.Path.ofCoordinate parameter) - (-reading (1 - parameter))) ≤ cell.weightedAllowance := by
  intro depth parameter lower upper cell member
  have complementLower := Arithmetic.sub_nonneg_direct upper
  have complementUpper : 1 - parameter ≤ 1 :=
    (Arithmetic.sub_le_sub_left_direct lower 1).trans_eq (show (1 : Rational) - 0 = 1 by ring1)
  change cell ∈ (program.model depth).cells.reverse.map
    Integration.Polynomial.Gaussian.Cell.Basic.CellModel.reverseParameter at member
  obtain ⟨source, sourceMember, cellEq⟩ := Map.mem_map.mp member
  have error := bounded depth (1 - parameter) complementLower complementUpper source
    ((Reverse.mem_reverse _).mp sourceMember)
  cases cellEq
  have coordinate : Gaussian.Cast.Path.ofCoordinate (1 - parameter) =
      (1 : Canonical) - Gaussian.Cast.Path.ofCoordinate parameter := by
    apply Gaussian.Basic.ext
    · rfl
    · change (0 : Rational) = 0 - 0
      decide
  rw [coordinate, Gaussian.Norm.Basic.normSq_eq_canonical] at error
  rw [Gaussian.Norm.Basic.normSq_eq_canonical]
  exact source.reverseParameter_weighted_error (Gaussian.Cast.Path.ofCoordinate parameter)
    (reading (1 - parameter)) error

end Purelib.Integration.Program.Gaussian.Basic.RefinementProgram

end

public section

namespace Purelib.Integration.Program.Gaussian.Basic.RefinementProgram

/-- Reverse the actual source-program word and each original stage's physical parameter once.

The original ordered occurrences remain the input. Each reversed program
retains its supplied forward producer through the original parameter
reversal models; this operation constructs no coefficient, scan or output.
-/
def reverseWord (programs : List RefinementProgram) : List RefinementProgram :=
  let backwards := programs.reverse
  backwards.map fun program => program.reverseParameter

/-- The retained reversed program word has its exact original order and parameter-reversal provenance. -/
private theorem reverseWord_eq_proof (programs : List RefinementProgram) :
    reverseWord programs = programs.reverse.map (fun program => program.reverseParameter) := rfl

/-- Read the original reversed occurrence order without exposing or rerunning the program-word constructor. -/
theorem reverseWord_eq (programs : List RefinementProgram) :
    reverseWord programs = programs.reverse.map (fun program => program.reverseParameter) :=
  reverseWord_eq_proof programs

end Purelib.Integration.Program.Gaussian.Basic.RefinementProgram
