module

public import Purelib.Approximation.Gaussian.Equivalence.Observation
public import Purelib.Approximation.Gaussian.Name.Coherent.Conjugation
import Purelib.Approximation.Gaussian.Name.Coherent.RealProjection
import Purelib.Approximation.Gaussian.Coherent.Additive
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Data.Gaussian.Norm.Coordinates
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Tactic.Ring

/-! Finite intervals for the imaginary coordinates of operationally equivalent Gaussian names. -/

public section
namespace Purelib.Approximation.Gaussian.Equivalence.Observation

open Name.Coherent (CoherentNamed)
open Purelib.Data.Gaussian
open Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order

/-- An imaginary interval observed on a certified representative of the original channel.

The saved state bounds every candidate of that representative by the displayed radius. -/
structure Imaginary (original : CoherentNamed) (center radius : Rational) where
  /-- The representative on which the interval was observed. -/
  model : CoherentNamed
  /-- The original channel and representative agree on every finite request. -/
  equivalent : NamedEquivalent original.name model.name
  /-- The state retaining the interval. -/
  state : model.name.process.State
  /-- Every possible reading in the saved state belongs to the displayed interval. -/
  inside : ∀ {p : Canonical}, model.name.process.Possible state p → Fraction.abs (p.im - center) ≤ radius

constructive_injectivity Imaginary

namespace Imaginary

/-- Retain an interval observed on the original channel itself. -/
def ofState (x : CoherentNamed) {center radius : Rational} (s : x.name.process.State)
    (bound : ∀ {p : Canonical}, x.name.process.Possible s p → Fraction.abs (p.im - center) ≤ radius) :
    Imaginary x center radius := ⟨x, NamedEquivalent.refl _, s, bound⟩

/-- Read the same interval on an operationally equal source. -/
def transport {x y : CoherentNamed} {c r : Rational} (h : Imaginary y c r) (same : NamedEquivalent x.name y.name) :
    Imaginary x c r := ⟨h.model, same.trans h.equivalent, h.state, h.inside⟩

/-- All finite readings of the real-axis representative have imaginary coordinate exactly zero. -/
def ofReal (x : CoherentNamed) (real : NamedEquivalent x.name x.conj.name) : Imaginary x 0 0 := by
  let source := Name.Coherent.RealProjection.source x
  let model := CoherentNamed.ofApproximation source.toApproximation
  refine ⟨model, Name.Coherent.RealProjection.equivalent x real, model.name.state, ?_⟩
  rintro _ ⟨n, _, rfl⟩
  change Fraction.abs ((source.sample n).im - 0) ≤ 0
  rw [Name.Coherent.RealProjection.source_sample_im]
  decide

/-- Add the two retained intervals at the original pair of states. -/
def add {x y : CoherentNamed} {a b r s : Rational} (left : Imaginary x a r) (right : Imaginary y b s) :
    Imaginary (x.add y) (a + b) (r + s) := by
  refine ⟨left.model.add right.model, Name.Coherent.Arithmetic.Sum.Congruence.coherentAdd_respects _ _ _ _
    left.equivalent right.equivalent, (left.state, right.state), ?_⟩
  rintro _ ⟨p, q, hp, hq, rfl⟩
  change Fraction.abs ((p.im + q.im) - (a + b)) ≤ _
  rw [show p.im + q.im - (a + b) = (p.im - a) + (q.im - b) by ring1]
  exact (Bounds.Abs.abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct (left.inside hp) (right.inside hq))

/-- Shift an observed interval center by a certified rational distance and add that distance to its radius. -/
def recenter {x : CoherentNamed} {a b r d : Rational} (h : Imaginary x a r) (gap : Fraction.abs (a - b) ≤ d) :
    Imaginary x b (r + d) := by
  refine ⟨h.model, h.equivalent, h.state, ?_⟩
  intro p hp
  rw [show p.im - b = (p.im - a) + (a - b) by ring1]
  exact (Bounds.Abs.abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct (h.inside hp) gap)

/-- Negation reflects the interval and preserves its error allowance. -/
def neg {x : CoherentNamed} {a r : Rational} (h : Imaginary x a r) : Imaginary x.neg (-a) r := by
  refine ⟨h.model.neg, Gaussian.Coherent.Additive.coherentNeg_respects _ _ h.equivalent, h.state, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  change Fraction.abs (-p.im - -a) ≤ r
  rw [show -p.im - -a = -(p.im - a) by ring1, Bounds.Abs.abs_neg_direct]
  exact h.inside hp

/-- Finite observation of equivalent channels bounds the distance between the two retained interval centers
exactly by the sum of their radii. -/
theorem compare {x y : CoherentNamed} {a b r s : Rational} (left : Imaginary x a r) (right : Imaginary y b s)
    (same : NamedEquivalent x.name y.name) :
    Fraction.abs (a - b) ≤ r + s := by
  by_cases hLe : Fraction.abs (a - b) ≤ r + s
  · exact hLe
  · exfalso
    have hGt : r + s < Fraction.abs (a - b) := lt_of_not_ge hLe
    let margin : Rational := Fraction.abs (a - b) - (r + s)
    have positive : 0 < margin := Arithmetic.sub_pos_direct hGt
    let atState (model : CoherentNamed) (state : model.name.process.State) :=
      let point := model.name.process.witness state
      Reading.retain model state point.val point.property
    let l := atState left.model left.state
    let h := atState right.model right.state
    let pair := Comparison.build l h (left.equivalent.symm.trans (same.trans right.equivalent)) (margin ^ 2)
      (Arithmetic.pow_pos_direct positive 2)
    let p := pair.leftSample
    let q := pair.rightSample
    have hSqLt : (Fraction.abs (p.im - q.im)) ^ 2 < margin ^ 2 :=
      (Bounds.Abs.abs_sq_direct (p.im - q.im)).trans_lt
        ((Norm.Coordinates.im_sub_sq_le_basic_normSq p q).trans_lt pair.sample_distance_lt)
    have close : Fraction.abs (p.im - q.im) < margin :=
      lt_of_le_of_ne (Arithmetic.le_of_sq_le_sq_direct positive.le hSqLt.le) fun eq =>
        hSqLt.ne (congrArg (· ^ 2) eq)
    have first := left.inside pair.leftSample_possible
    have last := right.inside pair.rightSample_possible
    change Fraction.abs (p.im - a) ≤ r at first
    change Fraction.abs (q.im - b) ≤ s at last
    rw [Bounds.Abs.abs_sub_comm_direct p.im a] at first
    have split : a - b = ((a - p.im) + (q.im - b)) + (p.im - q.im) := by ring1
    have hBound : Fraction.abs (a - b) ≤ (r + s) + Fraction.abs (p.im - q.im) := by
      rw [split]
      exact (Bounds.Abs.abs_add_le_direct _ _).trans
        (Arithmetic.add_le_add_right_direct
          ((Bounds.Abs.abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct first last)) _)
    have hGe : margin ≤ Fraction.abs (p.im - q.im) := by
      have hSub := Arithmetic.sub_le_sub_right_direct hBound (r + s)
      exact hSub.trans_eq (by ring1)
    exact (not_lt_of_ge hGe) close

end Imaginary
end Purelib.Approximation.Gaussian.Equivalence.Observation
