module

public import Purelib.LinearAlgebra.SpectralFlow.Branches.Continuation
public import Purelib.Data.Rat.Interval.Bisection
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-! # Halving rational inertia brackets for an ordered Hermitian eigenvalue -/

public section
namespace Purelib.LinearAlgebra.SpectralFlow.Branches

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Interval (Bounds)
open Purelib.Data.Rat.Interval.Bisection
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Matrix.Hermitian
open Purelib.LinearAlgebra.Gaussian

/-- An interval whose endpoint inertia counts bracket one fixed ordinal, including repeated eigenvalues. -/
structure OrdinalBracket {n : Nat} (A : SquareMatrix Canonical n) (hA : IsHermitian A) (k : Fin n) where
  /-- The current rational cuts. -/
  interval : Bounds
  /-- At most `k` eigenvalues lie strictly below the lower cut. -/
  lower_le : negInertiaAt A hA interval.lower ≤ k.val
  /-- More than `k` eigenvalues lie strictly below the upper cut. -/
  lt_upper : k.val < negInertiaAt A hA interval.upper

constructive_injectivity OrdinalBracket

namespace OrdinalBracket

variable {n : Nat} {A : SquareMatrix Canonical n} {hA : IsHermitian A} {k : Fin n}

/-- Initialize from the actual window selected by the ordinal evaluator at the supplied depth. -/
@[expose] def ofOrderedEigenvalue (A : SquareMatrix Canonical n) (hA : IsHermitian A) (k : Fin n) (depth : Nat) :
    OrdinalBracket A hA k :=
  let w := orderedEigenvalue A hA k depth
  let contains := orderedEigenvalue_contains A hA k depth
  ⟨⟨w.candidate.lower, w.candidate.upper, w.witness.ordered.le⟩, contains.lower_le, contains.lt_upper⟩

/-- One midpoint inertia computation selects the half containing the same ordinal. -/
@[expose] def bisect (b : OrdinalBracket A hA k) : OrdinalBracket A hA k :=
  if below : negInertiaAt A hA (midpoint b.interval) ≤ k.val then
    ⟨rightHalf b.interval, below, b.lt_upper⟩
  else
    ⟨leftHalf b.interval, b.lower_le, Nat.lt_of_not_ge below⟩

/-- The computed half refines both previous endpoints and has exactly half their width. -/
theorem bisect_bounds (b : OrdinalBracket A hA k) :
    b.bisect.interval.Refines b.interval ∧ b.bisect.interval.width = b.interval.width / 2 := by
  unfold bisect
  split
  · exact ⟨⟨lower_le_midpoint _, le_rfl⟩, rightHalf_width _⟩
  · exact ⟨⟨le_rfl, midpoint_le_upper _⟩, leftHalf_width _⟩

/-- Apply the requested finite number of inertia refinements to the same ordinal. -/
@[expose] def stage (b : OrdinalBracket A hA k) : Nat → OrdinalBracket A hA k
  | 0 => b
  | depth + 1 => (b.stage depth).bisect

/-- Continuing the retained bracket gives the same inertia cuts as refining to the combined depth. -/
theorem stage_add (b : OrdinalBracket A hA k) (i d : Nat) : (b.stage i).stage d = b.stage (i + d) := by
  induction d with
  | zero => rfl
  | succ d ih => exact congrArg bisect ih

/-- Every ordinal bracket has strictly ordered endpoints (`lower < upper`), because its lower and
upper inertia counts strictly differ. -/
theorem strict (b : OrdinalBracket A hA k) : b.interval.lower < b.interval.upper :=
  lt_of_le_of_ne b.interval.valid fun eq =>
    Nat.not_lt_of_ge b.lower_le (eq ▸ b.lt_upper)

/-- Each refinement halves the exact rational width of the bracket. -/
theorem stage_width (b : OrdinalBracket A hA k) (d : Nat) :
    (b.stage d).interval.width = b.interval.width * (1 / 2 : Rat.Fraction.Rational) ^ d := by
  induction d with
  | zero => change b.interval.width = b.interval.width * 1; ring1
  | succ d ih =>
    rw [stage, (b.stage d).bisect_bounds.2, ih, pow_succ]
    change (b.interval.width * (1 / 2 : Rat.Fraction.Rational) ^ d) * (2 : Rat.Fraction.Rational)⁻¹ = _
    have hHalf : (2 : Rat.Fraction.Rational)⁻¹ = 1 / 2 := by decide
    rw [hHalf]; ring1

/-- Ordered dimension-free Weyl lower bound for any `k₁ ≤ k₂`: `a.lower - δ < b.upper`. -/
theorem weyl_le {B : SquareMatrix Canonical n} {hB : IsHermitian B} {k₁ k₂ : Fin n} (hOrd : k₁.val ≤ k₂.val)
    (a : OrdinalBracket A hA k₁) (b : OrdinalBracket B hB k₂) {δ : Rat.Fraction.Rational} (nonnegative : 0 ≤ δ)
    (perturbation : Norm.matrix (SquareMatrix.Arithmetic.add B (SquareMatrix.Arithmetic.neg A)) ≤ δ ^ 2) :
    a.interval.lower - δ < b.interval.upper :=
  (weyl_cut_separation hA hB nonnegative perturbation
    (Nat.lt_of_le_of_lt (a.lower_le.trans hOrd) b.lt_upper)
    (Nat.lt_of_le_of_lt b.lower_le (ofOrderedEigenvalue A hA k₂ 0).lt_upper)).1

/-- Two independent ordinal refinements obey the dimension-free Weyl enclosure at their actual cuts. -/
theorem weyl {B : SquareMatrix Canonical n} {hB : IsHermitian B} (a : OrdinalBracket A hA k)
    (b : OrdinalBracket B hB k) {δ : Rat.Fraction.Rational} (nonnegative : 0 ≤ δ)
    (perturbation : Norm.matrix (SquareMatrix.Arithmetic.add B (SquareMatrix.Arithmetic.neg A)) ≤ δ ^ 2) :
    a.interval.lower - δ < b.interval.upper ∧ b.interval.lower - δ < a.interval.upper :=
  weyl_cut_separation hA hB nonnegative perturbation (Nat.lt_of_le_of_lt a.lower_le b.lt_upper)
    (Nat.lt_of_le_of_lt b.lower_le a.lt_upper)

end OrdinalBracket
end Purelib.LinearAlgebra.SpectralFlow.Branches
end
