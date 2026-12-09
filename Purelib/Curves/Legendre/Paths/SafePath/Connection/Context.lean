module

public import Purelib.Curves.Legendre.Paths.SafePath.Connection
public import Purelib.Algebra.Recurrence.Affine
import Purelib.Curves.Legendre.Paths.AxisSegment.Connection.Reverse
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring
import Purelib.Algebra.Recurrence.Affine.Constant

/-! # Propagate the difference of two actual subpaths through a shared continuation -/

public section

namespace Purelib.Curves.Legendre.Paths.SafePath

open Purelib.Algebra.Recurrence
open Purelib.Calculus.Linear
open Purelib.Curves.Legendre.Paths.AxisSegment
open Purelib.Data renaming Vector → Vec
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction
open Purelib.Data.Rat.Fraction.Order.Arithmetic (mul_le_mul_of_nonneg_left_direct mul_nonneg_direct)
open Purelib.Data.Vector (zipWith)
open Purelib.LinearAlgebra.Gaussian

/-- Compute path amplification from the coarse interval selectors of the original axes.

This scalar bound can be selected before the input vector and fine
refinement are available. It uses no coefficient samples or Euler steps.
-/
@[expose] def connectionAmplification : {start finish : Canonical} → SafePath start finish → Rational
  | _, _, .nil _ => 1
  | _, _, .cons _ safe rest =>
      let coarse := Euler.intervalCount 2 safe.connectionCoefficientCeiling
        safe.connectionCoefficientCeiling_nonnegative
      rest.connectionAmplification * Affine.iterate (fun _ => 2) (fun _ => 0) 1 coarse

/-- The amplifier computed from the original safe axes is nonnegative. -/
theorem connectionAmplification_nonnegative {start finish : Canonical} (path : SafePath start finish) :
    0 ≤ path.connectionAmplification := by
  induction path with
  | nil _ => exact (by decide +kernel : (0 : Rational) ≤ 1)
  | cons _ safe rest prior =>
      change 0 ≤ rest.connectionAmplification * Affine.iterate (fun _ => 2) (fun _ => 0) 1
        (Euler.intervalCount 2 safe.connectionCoefficientCeiling safe.connectionCoefficientCeiling_nonnegative)
      exact mul_nonneg_direct prior (Affine.iterate_nonnegative _ _ _ _ (by decide +kernel)
        (fun _ _ => by decide +kernel) (fun _ _ => by decide +kernel))

namespace ConnectionPreparation

/-- Every actual preparation has the same amplifier as its original path's coarse selectors. -/
theorem amplification_eq {start finish : Canonical} {path : SafePath start finish}
    {refinement : Nat} {positive : 0 < refinement} {initial : Vec Canonical 2}
    (prepared : path.ConnectionPreparation refinement positive initial) :
    prepared.amplification = path.connectionAmplification := by
  induction path generalizing initial with
  | nil _ => exact rfl
  | cons _ safe rest prior =>
      have head : prepared.head.amplification = Affine.iterate (fun _ => 2) (fun _ => 0) 1
          (Euler.intervalCount 2 safe.connectionCoefficientCeiling safe.connectionCoefficientCeiling_nonnegative) :=
        congrArg (Affine.iterate (fun _ => 2) (fun _ => 0) 1) prepared.head.coarse_eq
      exact congrArg₂ (· * ·) (prior prepared.tail) head

/-- The actual retained endpoint is paid by the original path amplification and input quadrance. -/
theorem value_norm_le {start finish : Canonical} {path : SafePath start finish}
    {refinement : Nat} {positive : 0 < refinement} {initial : Vec Canonical 2}
    (prepared : path.ConnectionPreparation refinement positive initial) :
    Norm.vector prepared.value ≤ prepared.amplification * Norm.vector initial := by
  induction path generalizing initial with
  | nil _ =>
      rw [nil_value prepared]
      change Norm.vector initial ≤ 1 * Norm.vector initial
      rw [Field.one_mul]
  | cons _ _ _ prior =>
      have before := prepared.head.prefix_norm_le positive prepared.head.count (Nat.le_refl _)
      rw [← prepared.head.value_eq] at before
      exact (prior prepared.tail).trans
        ((mul_le_mul_of_nonneg_left_direct before prepared.tail.amplification_nonnegative).trans_eq (by
          change prepared.tail.amplification * (prepared.head.amplification * Norm.vector initial) =
            (prepared.tail.amplification * prepared.head.amplification) * Norm.vector initial
          ring1))

end ConnectionPreparation

/-- Both actual whole executions pay a subpath change through the original shared suffix.

Both local executions start at the same actual prefix value. Their original
suffix runs start at their respective local endpoints. Their own retained
coarse selections give the finite amplification on the unchanged suffix.
-/
theorem prepareConnection_context_difference_le {start entry exit finish : Canonical}
    (leading : SafePath start entry) (first last : SafePath entry exit) (trailing : SafePath exit finish)
    (refinement : Nat) (positive : 0 < refinement) (initial : Vec Canonical 2) :
    let entered := (leading.prepareConnection refinement positive initial).value
    let firstLocal := (first.prepareConnection refinement positive entered).value
    let lastLocal := (last.prepareConnection refinement positive entered).value
    let firstTail := trailing.prepareConnection refinement positive firstLocal
    Norm.vector (zipWith (· - ·)
      ((leading.append (first.append trailing)).prepareConnection refinement positive initial).value
      ((leading.append (last.append trailing)).prepareConnection refinement positive initial).value) ≤
      firstTail.amplification * Norm.vector (zipWith (· - ·) firstLocal lastLocal) := by
  intro entered firstLocal lastLocal firstTail
  have firstRead : ((leading.append (first.append trailing)).prepareConnection refinement positive initial).value =
      firstTail.value :=
    (prepareConnection_append_value leading (first.append trailing) refinement positive initial).trans
      (prepareConnection_append_value first trailing refinement positive entered)
  let lastTail := trailing.prepareConnection refinement positive lastLocal
  have lastRead : ((leading.append (last.append trailing)).prepareConnection refinement positive initial).value =
      lastTail.value :=
    (prepareConnection_append_value leading (last.append trailing) refinement positive initial).trans
      (prepareConnection_append_value last trailing refinement positive entered)
  rw [firstRead, lastRead]
  exact firstTail.difference_le lastTail

end Purelib.Curves.Legendre.Paths.SafePath

end
