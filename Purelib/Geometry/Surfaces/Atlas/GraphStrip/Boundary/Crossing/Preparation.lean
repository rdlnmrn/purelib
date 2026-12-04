module

public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.Crossing
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Exact preparation of a proposed isolated upper crossing -/

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.UpperCrossing

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Interval.Bisection (Bracket)
open Purelib.Geometry.Plane.Point (environment)
open Purelib.RationalFunctions.Multivariate (RationalFunction)

set_option genInjectivity false in
/-- The placement and strict sign checks for one proposed bracket.

Failure retains the separate result of each check. It disproves the proposed
strict bracket on this extent. -/
public inductive BracketCheck (extent proposed : Bounds) (lowerValue upperValue : Rational) where
  /-- The proposed interval lies in the extent and its heights enclose zero strictly. -/
  | accepted (inside : proposed.Refines extent) (below : lowerValue < 0) (above : 0 < upperValue)
  /-- The proposed interval fails at least one of the three exact checks. -/
  | rejected (placement : Decidable (proposed.Refines extent)) (lowerSign : Decidable (lowerValue < 0))
      (upperSign : Decidable (0 < upperValue))
      (invalid : ¬ (proposed.Refines extent ∧ lowerValue < 0 ∧ 0 < upperValue))

set_option genInjectivity false in
/-- An exact inspection retains both endpoint evaluations of the original graphs and the checks they determine.

The attempted interval is a single finite proposal. The values are evaluations
of the rational expressions, including when an endpoint is outside the extent.
Rejection leaves other possible intervals and crossings open. -/
public structure Preparation (extent : Bounds) (first second : RationalFunction 2) (proposed : Bounds) where
  /-- The measured difference of the original ordinates at the lower endpoint. -/
  lowerValue : Rational
  /-- The measured difference of the original ordinates at the upper endpoint. -/
  upperValue : Rational
  /-- The lower observation reads the original difference at the proposed lower endpoint. -/
  lower_eq : lowerValue = heightDifference first second proposed.lower
  /-- The upper observation reads the original difference at the proposed upper endpoint. -/
  upper_eq : upperValue = heightDifference first second proposed.upper
  /-- The outcome checks the original proposal and these same values. -/
  check : BracketCheck extent proposed lowerValue upperValue

/-- Inspect one proposed interval by evaluating each of its two endpoints once.

Both exact values are retained on acceptance and rejection. The inspection
checks placement as well as both strict signs before issuing a bracket. -/
@[expose] public def prepare (extent : Bounds) (first second : RationalFunction 2) (proposed : Bounds) :
    Preparation extent first second proposed :=
  let lower := heightDifference first second proposed.lower
  let upper := heightDifference first second proposed.upper
  let placement : Decidable (proposed.Refines extent) := inferInstance
  let lowerSign : Decidable (lower < 0) := inferInstance
  let upperSign : Decidable (0 < upper) := inferInstance
  let result :=
    match placement, lowerSign, upperSign with
    | .isTrue inside, .isTrue below, .isTrue above => .accepted inside below above
    | .isFalse outside, lowerSign, upperSign =>
        .rejected (.isFalse outside) lowerSign upperSign (fun passed => outside passed.1)
    | placement, .isFalse noLower, upperSign =>
        .rejected placement (.isFalse noLower) upperSign (fun passed => noLower passed.2.1)
    | placement, lowerSign, .isFalse noUpper =>
        .rejected placement lowerSign (.isFalse noUpper) (fun passed => noUpper passed.2.2)
  ⟨lower, upper, rfl, rfl, result⟩

namespace Preparation

variable {extent proposed : Bounds} {first second : RationalFunction 2}

/-- The exact check accepted the proposed strict bracket. -/
@[expose] public def Accepted (attempt : Preparation extent first second proposed) : Prop :=
  match attempt.check with
  | .accepted .. => True
  | .rejected .. => False

/-- Acceptance is decided directly by the retained bracket outcome. -/
public instance acceptedDecidable (attempt : Preparation extent first second proposed) :
    Decidable attempt.Accepted :=
  match result : attempt.check with
  | .accepted .. => isTrue (by simp only [Accepted, result])
  | .rejected .. => isFalse (fun accepted => by simp only [Accepted, result] at accepted)

/-- Exact acceptance is equivalent to placement and both strict signs of the original graph difference. -/
public theorem accepted_iff (attempt : Preparation extent first second proposed) :
    attempt.Accepted ↔ proposed.Refines extent ∧ heightDifference first second proposed.lower < 0 ∧
      0 < heightDifference first second proposed.upper := by
  cases result : attempt.check with
  | accepted inside below above =>
      exact ⟨fun _ => ⟨inside, attempt.lower_eq ▸ below, attempt.upper_eq ▸ above⟩,
        fun _ => by simp only [Accepted, result]⟩
  | rejected _ _ _ invalid =>
      exact ⟨fun accepted => by simp only [Accepted, result] at accepted, fun ⟨inside, below, above⟩ =>
        False.elim (invalid ⟨inside, attempt.lower_eq ▸ below, attempt.upper_eq ▸ above⟩)⟩

/-- Turn an accepted interval into an isolated crossing of the same two original graphs.

Definedness and strict increase on their common extent supply the global branch
order. The initial bracket adopts the already measured endpoint values. -/
public def crossing (attempt : Preparation extent first second proposed) (accepted : attempt.Accepted)
    (defined : ∀ x, extent.Contains x → first.Defined (environment ⟨x, 0⟩) ∧
      second.Defined (environment ⟨x, 0⟩))
    (increasing : ∀ x y, extent.Contains x → extent.Contains y → x < y →
      heightDifference first second x < heightDifference first second y) :
    UpperCrossing extent first second :=
  match result : attempt.check with
  | .accepted inside below above =>
      ⟨Bracket.ofValues proposed attempt.lowerValue attempt.upperValue attempt.lower_eq attempt.upper_eq
        below.le above.le, inside, defined, increasing⟩
  | .rejected .. => False.elim (by simp only [Accepted, result] at accepted)

/-- The prepared crossing retains the proposed interval and both original endpoint reads. -/
public theorem crossing_initial (attempt : Preparation extent first second proposed)
    (accepted : attempt.Accepted) (defined) (increasing)
    (below : heightDifference first second proposed.lower ≤ 0)
    (above : 0 ≤ heightDifference first second proposed.upper) :
    (attempt.crossing accepted defined increasing).initial =
      Bracket.ofInterval (heightDifference first second) 0 proposed below above := by
  cases attempt with
  | mk lower upper lower_eq upper_eq check =>
      cases check with
      | accepted =>
          cases lower_eq
          cases upper_eq
          rfl
      | rejected => exact False.elim accepted

/-- The accepted crossing's initial interval is exactly the original independent proposal. -/
public theorem crossing_interval (attempt : Preparation extent first second proposed)
    (accepted : attempt.Accepted) (defined) (increasing) :
    (attempt.crossing accepted defined increasing).initial.interval = proposed := by
  have signs := attempt.accepted_iff.mp accepted
  have original := attempt.crossing_initial accepted defined increasing signs.2.1.le signs.2.2.le
  exact (congrArg (fun bracket : Bracket (heightDifference first second) 0 => bracket.interval) original).trans rfl

end Preparation

/-- A quadratic original height difference increases strictly on a nonnegative extent.

The linear and quadratic coefficients are nonnegative and at least one is
positive. The exact polynomial readback identifies the difference of the
original graphs throughout the extent. -/
public theorem increasing_of_quadratic {extent : Bounds} {first second : RationalFunction 2}
    {constant linear quadratic : Rational} (startsNonnegative : 0 ≤ extent.lower)
    (linearNonnegative : 0 ≤ linear) (quadraticNonnegative : 0 ≤ quadratic)
    (hasPositive : 0 < linear ∨ 0 < quadratic)
    (read : ∀ x, extent.Contains x → heightDifference first second x = constant + linear * x + quadratic * x ^ 2)
    (x y : Rational) (xInside : extent.Contains x) (yInside : extent.Contains y)
    (ordered : x < y) : heightDifference first second x < heightDifference first second y := by
  have nonnegative := startsNonnegative.trans xInside.1
  have sumPositive := Arithmetic.add_pos_of_pos_of_nonneg_direct (nonnegative.trans_lt ordered) nonnegative
  have factorPositive : 0 < linear + quadratic * (y + x) := by
    cases hasPositive with
    | inl linearPositive =>
        exact Arithmetic.add_pos_of_pos_of_nonneg_direct linearPositive
          (Arithmetic.mul_nonneg_direct quadraticNonnegative sumPositive.le)
    | inr quadraticPositive =>
        exact Arithmetic.add_pos_of_nonneg_of_pos_direct linearNonnegative
          (Arithmetic.mul_pos_direct quadraticPositive sumPositive)
  rw [read x xInside, read y yInside]
  exact Arithmetic.lt_of_sub_pos_direct
    ((Arithmetic.mul_pos_direct (Arithmetic.sub_pos_direct ordered) factorPositive).trans_eq (by ring1))

end Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.UpperCrossing
