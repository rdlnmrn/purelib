module

import Purelib.RationalFunctions.Curve.Canonical.Circle.Logarithm.Prefix
import Purelib.RationalFunctions.Curve.Canonical.Circle.Logarithm.Period
import Purelib.Approximation.Gaussian.Logarithm.Chart.Anchor.Unit
import Purelib.Approximation.Gaussian.Coherent.Additive.Multiple
import Purelib.Integration.Program.Gaussian.Basic
import Purelib.Data.List.Map
import Purelib.Data.List.Reverse
import Purelib.Examples.RationalFunctions.CircleQuarterTurning

/-!
# Repeated and mixed original circle source prefixes

The original twelve-program loop and its genuine reversal are retained once.
Two positive traversals reuse the same source bank through actual primitive
translation and endpoint FTC. Their genuine reversal has two clockwise
traversals. An independently retained mixed word joins backward, forward
and backward occurrences at their original anchored outputs.
-/

namespace TestPurelib.Approximation.Gaussian.Logarithm.CirclePrefix

open Purelib
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Logarithm
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Coherent.Additive.Multiple
open Purelib.Integration.Path.Primitive
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Examples.RationalFunctions

/-- Retain the original unit anchor under the actual rational unit input. -/
private def seed : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact (1 : Canonical)) :=
  Chart.Anchor.Unit.exactOneAnchor

/-- Retain the actual original loop result, including its terminal anchored branch and twelve source programs. -/
private def original := Circle.Logarithm.unitLoop seed

/-- Retain the original seed output once outside every downstream path and source-comparison adapter. -/
private def startOutput := seed.output

/-- Read the original terminal output through the same retained primitive path and its stored endpoint. -/
private def finishOutput := original.2.target

/-- The original path's retained terminal output has its same original anchored-output index. -/
private theorem finishOutput_eq : finishOutput = original.1.output := original.2.target_eq

/-- Adopt the original path under its supplied actual endpoint caches through proof-only index transport. -/
private def forward := original.2.castEndpoints (show seed.output = startOutput from rfl) finishOutput_eq.symm

/-- Endpoint-cache adoption keeps the actual complete original source bank. -/
private theorem forward_programs : forward.programs = original.2.programs :=
  original.2.castEndpoints_programs _ _

/-- Endpoint-cache adoption keeps the actual complete original source increment. -/
private theorem forward_integral : forward.integralSum = original.2.integralSum :=
  original.2.castEndpoints_integralSum _ _

/-- Retain the genuine reversed original source path, from the terminal branch to the original seed. -/
private def backward := forward.reverseParameter

/-- Retain the actual original source increment once for continuation of the same original programs. -/
private def increment := forward.integralSum

/-- The actual original source bank is nonempty, as certified by its retained twelve occurrences. -/
private theorem nonempty : forward.programs ≠ [] := by
  intro empty
  have emptyOriginal : original.2.programs = [] := forward_programs.symm.trans empty
  have count := Circle.Logarithm.unitLoop_programs_length seed
  change original.2.programs.length = 12 at count
  rewrite [emptyOriginal] at count
  contradiction

/-- Continue the original forward path from its actual terminal output by translating its original endpoint owners. -/
private def continued := (forward.translate increment).changeStart finishOutput
  forward.reconstruct (by
    rewrite [PrimitivePath.translate_programs]
    exact nonempty)

/-- Join two actual forward source traversals, preserving both ordered occurrences of every original program. -/
private def twice := forward.append continued

/-- The repeated source path contains exactly two retained forward banks in their original order. -/
private theorem twice_programs : twice.programs =
    Circle.Logarithm.prefixPrograms forward backward [false, false] := by
  rewrite (config := {transparency := .default})
    [twice, PrimitivePath.append_programs, continued, PrimitivePath.changeStart_programs,
    PrimitivePath.translate_programs]
  change forward.programs ++ forward.programs =
    forward.programs ++ (forward.programs ++ [])
  rewrite [List.append_nil]
  rfl

/-- Reverse the actual two-traversal source path, with every real cell and window reversed in actual path order. -/
private def twiceBackward := twice.reverseParameter

/-- The two-clockwise path retains exactly the two genuine backward program banks, including their order. -/
private theorem twiceBackward_programs : twiceBackward.programs =
    Circle.Logarithm.prefixPrograms forward backward [true, true] := by
  rewrite [twiceBackward, PrimitivePath.reverseParameter_programs, twice_programs]
  change ((forward.programs ++ (forward.programs ++ [])).reverse.map
    (fun program : RefinementProgram => program.reverseParameter)) = backward.programs ++ (backward.programs ++ [])
  rewrite [List.append_nil, Data.List.Reverse.reverse_append, Data.List.Map.map_append,
    ← PrimitivePath.reverseParameter_programs, List.append_nil]
  rfl

/-- A mixed clockwise/forward/clockwise source word joins through its same retained original anchored outputs. -/
private def mixed := (backward.append forward).append backward

/-- The mixed source path keeps all thirty-six actual program occurrences in their physical traversal order. -/
private theorem mixed_programs : mixed.programs =
    Circle.Logarithm.prefixPrograms forward backward [true, false, true] := by
  rewrite [mixed, PrimitivePath.append_programs, PrimitivePath.append_programs]
  change (backward.programs ++ forward.programs) ++ backward.programs =
    backward.programs ++ (forward.programs ++ (backward.programs ++ []))
  rewrite [List.append_nil, List.append_assoc]
  rfl

/-- Read each occurrence of the original independent four-quarter comparisons in the supplied orientation word. -/
private def turning (word : List Bool) := Circle.prefixTurn CircleQuarterTurning.reduction0
  CircleQuarterTurning.reduction1 CircleQuarterTurning.reduction2 CircleQuarterTurning.reduction3 word

/-- Compute the original geometric displacement correction from the actual retained prefix fold. -/
private def correction (word : List Bool) := Circle.prefixCorrection CircleQuarterTurning.reduction0
  CircleQuarterTurning.reduction1 CircleQuarterTurning.reduction2 CircleQuarterTurning.reduction3
    word (turning word) rfl

/-- The original independent scans select positive two, negative two and negative one for the three actual words. -/
theorem original_counts : (correction [false, false]).value = 2 ∧
    (correction [true, true]).value = -2 ∧ (correction [true, false, true]).value = -1 := by
  have counts (word : List Bool) := Circle.prefixCorrection_value CircleQuarterTurning.reduction0
    CircleQuarterTurning.reduction1 CircleQuarterTurning.reduction2 CircleQuarterTurning.reduction3
    word (turning word) rfl (correction word)
  exact ⟨counts _, counts _, counts _⟩

/-- All three actual original raw words retain factor four, including every original axis and cut occurrence. -/
theorem original_raw (word : List Bool) :
    Circle.prefixRaw CircleQuarterTurning.prepared0 CircleQuarterTurning.prepared1
      CircleQuarterTurning.prepared2 CircleQuarterTurning.prepared3 word = 4 * (turning word).winding :=
  Circle.prefixRaw_eq CircleQuarterTurning.reduction0 CircleQuarterTurning.reduction1
    CircleQuarterTurning.reduction2 CircleQuarterTurning.reduction3 word

/-- The actual twice-forward source increment has the independently selected positive-two period reading. -/
def original_twice_period : Equivalence.NamedEquivalent twice.integralSum.name
    (intMultiple (correction [false, false]).value increment).name :=
  Circle.Logarithm.prefix_period seed original.1 startOutput finishOutput rfl finishOutput_eq
    forward forward_programs backward rfl [false, false]
    twice twice_programs CircleQuarterTurning.reduction0 CircleQuarterTurning.reduction1
    CircleQuarterTurning.reduction2 CircleQuarterTurning.reduction3 (turning _) rfl (correction _)

/-- The genuine two-clockwise source increment has the independently selected negative-two period reading. -/
def original_twice_clockwise_period : Equivalence.NamedEquivalent twiceBackward.integralSum.name
    (intMultiple (correction [true, true]).value increment).name :=
  Circle.Logarithm.prefix_period seed original.1 startOutput finishOutput rfl finishOutput_eq
    forward forward_programs backward rfl [true, true]
    twiceBackward twiceBackward_programs CircleQuarterTurning.reduction0 CircleQuarterTurning.reduction1
    CircleQuarterTurning.reduction2 CircleQuarterTurning.reduction3 (turning _) rfl (correction _)

/-- The mixed actual source word has its negative-one period reading from actual source FTC and original scan caches. -/
def original_mixed_period : Equivalence.NamedEquivalent mixed.integralSum.name
    (intMultiple (correction [true, false, true]).value increment).name :=
  Circle.Logarithm.prefix_period seed original.1 startOutput finishOutput rfl finishOutput_eq
    forward forward_programs backward rfl [true, false, true]
    mixed mixed_programs CircleQuarterTurning.reduction0 CircleQuarterTurning.reduction1
    CircleQuarterTurning.reduction2 CircleQuarterTurning.reduction3 (turning _) rfl (correction _)

/-- Source-period separation proves the actual repeated clockwise source output is operationally nonzero. -/
theorem original_twice_clockwise_nonzero : ¬ Equivalence.Zero.IsZero twiceBackward.integralSum := by
  intro zero
  have reading := original_twice_clockwise_period
  change Equivalence.NamedEquivalent twiceBackward.integralSum.name
    (intMultiple (correction [true, true]).value forward.integralSum).name at reading
  rewrite [forward_integral] at reading
  have count := (Circle.Logarithm.Period.isZero_iff_of_reading seed original.1 original.2 rfl
    _ _ reading).mp zero
  rewrite [original_counts.2.1] at count
  contradiction

end TestPurelib.Approximation.Gaussian.Logarithm.CirclePrefix
