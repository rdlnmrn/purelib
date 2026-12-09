module

public import Purelib.Approximation.Gaussian.Equivalence
public import Purelib.Geometry.Rational.Box.Separation.Certificate
import Purelib.Data.Rat.Bounds.Quarter
import Purelib.Approximation.Gaussian.Sequence
meta import Purelib.Elab.ConstructiveInjectivity

/-! # Operational comparison by shrinking boxes around the original samples -/

public section

namespace Purelib.Approximation.Gaussian.Sequence

open Purelib
open Purelib.Geometry.Rational
open Purelib.Data.Rat.Fraction (Rational)

/-- A finite request for boxes around the actual samples, with a squared diameter bound on the entire tail. -/
structure SampleBoxes (source : ApproximationData) where
  /-- The box enclosing the original sample at each index. -/
  box : Nat → Box
  /-- Each original reading belongs to its indexed box. -/
  inside : ∀ i, (box i).Contains (source.sample i)
  /-- The selected stage respects the requested start and pays every later squared diameter. -/
  request : ∀ start : Nat, ∀ target : Rational, 0 < target →
    {i : Nat // start ≤ i ∧ ∀ j, i ≤ j → (box j).diagonalSq < target}

constructive_injectivity SampleBoxes

/-- Compare original box samplers when overlap is known beyond a computed left start.

Both schedules pay one quarter of the requested tolerance at their own finite indices.
Only the first starting index is promoted, and both requested lower bounds are retained.
-/
@[expose] def SampleBoxes.equivalentFrom {left right : ApproximationData} (first : SampleBoxes left)
    (second : SampleBoxes right) (start : Nat → Nat) (grows : ∀ i, i ≤ start i)
    (overlap : ∀ base i, start base ≤ i → ∀ j, ¬ (first.box i).Separated (second.box j)) :
    Gaussian.Equivalence.Equivalent left right where
  compare i j target positive := by
    have paid := Data.Rat.Bounds.Quarter.quarter_pos positive
    let l := first.request (start i) (target / 4) paid
    let r := second.request j (target / 4) paid
    refine ⟨l.val, r.val, (grows i).trans l.property.1, r.property.1, ?_⟩
    intro u v hu hv
    exact Box.normSq_sub_lt_of_paid_overlap (overlap i u (l.property.1.trans hu) v) (first.inside u) (second.inside v)
      (l.property.2 u hu) (r.property.2 v hv)

/-- All-pairs overlap identifies the two programs at their independently requested original starts. -/
@[expose] def SampleBoxes.equivalent {left right : ApproximationData} (first : SampleBoxes left)
    (second : SampleBoxes right) (overlap : ∀ i j, ¬ (first.box i).Separated (second.box j)) :
    Gaussian.Equivalence.Equivalent left right :=
  first.equivalentFrom second id Nat.le_refl fun _ i _ j => overlap i j

end Purelib.Approximation.Gaussian.Sequence

end
