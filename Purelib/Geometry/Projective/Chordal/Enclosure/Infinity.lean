module

public import Purelib.Geometry.Projective.Chordal.Enclosure.Basic
public import Purelib.Geometry.Projective.Chordal.Power
import Purelib.Geometry.Projective.Chordal.Probe.OmegaSensitivity
import Purelib.Data.Rat.Distance.Power
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-! Closed neighborhoods of infinity tested on an entire chordal enclosure. -/

public section

namespace Purelib.Geometry.Projective.Chordal.Enclosure

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Line (GaussianLine)
open Line.Gaussian.Proj (HasNonzeroCoordinate)

variable {Candidate : GaussianLine → Sort u}

private theorem within_of_gap {center reading limit budget : Rational}
    (bound : (center - reading) ^ 2 ≤ budget)
    (paid : 0 ≤ limit - center ∧ budget ≤ (limit - center) ^ 2) : reading ≤ limit := by
  have reversed : (reading - center) ^ 2 = (center - reading) ^ 2 := by ring1
  have le := Arithmetic.le_of_sq_le_sq_direct paid.1 (reversed.trans_le (bound.trans paid.2))
  exact (Arithmetic.sub_le_iff_le_add_direct.mp le).trans_eq (by ring1)

private theorem beyond_of_gap {center reading limit budget : Rational}
    (bound : (center - reading) ^ 2 ≤ budget)
    (paid : limit - center < 0 ∧ budget < (limit - center) ^ 2) : limit < reading := by
  apply Arithmetic.lt_of_not_ge_direct
  intro within
  have positive := (Arithmetic.sub_pos_direct (Arithmetic.lt_of_sub_neg_direct paid.1)).le
  have larger := Arithmetic.pow_le_pow_direct positive (Arithmetic.sub_le_sub_left_direct within center) 2
  exact paid.2.not_ge ((show (limit - center) ^ 2 = (center - limit) ^ 2 by ring1).trans_le (larger.trans bound))

/-- Compare a whole enclosure with the closed chordal ball about infinity.
An unresolved comparison records the signed margin and the exact two tests which failed. -/
inductive InfinityDecision (Candidate : GaussianLine → Sort u) (image : GaussianLine → GaussianLine)
    (center : GaussianLine) (radiusSq limit : Rational)
    (Within : Sort v) where
  /-- The certified result for the readings admitted to the closed ball. -/
  | within (admitted : Within)
  /-- Every original candidate is strictly outside the closed ball. -/
  | beyond (excluded : ∀ {p}, Candidate p → limit < Basic.chordalSq (image p) Line.Proj.omega)
  /-- The observed margin does not decide membership for the entire enclosure. -/
  | unresolved (gap : Rational) (original : gap = limit - Basic.chordalSq center Line.Proj.omega)
      (unpaid : ¬ (0 ≤ gap ∧ radiusSq ≤ gap ^ 2))
      (unexcluded : ¬ (gap < 0 ∧ radiusSq < gap ^ 2))

constructive_injectivity InfinityDecision

/-- A direct observation certifies the original image of every admitted candidate. -/
abbrev InfinityResult (Candidate : GaussianLine → Sort u) (image : GaussianLine → GaussianLine)
    (center : GaussianLine) (radiusSq limit : Rational) :=
  InfinityDecision Candidate image center radiusSq limit
    (∀ {p}, Candidate p → Basic.chordalSq (image p) Line.Proj.omega ≤ limit)

/-- Apply a certified construction to the admitted readings, preserving both unsuccessful outcomes
and their original squared allowance and signed margin. -/
def InfinityDecision.mapWithin {image : GaussianLine → GaussianLine} {center : GaussianLine}
    {radiusSq limit : Rational} {A : Sort v} {B : Sort w}
    (result : InfinityDecision Candidate image center radiusSq limit A) (prepare : A → B) :
    InfinityDecision Candidate image center radiusSq limit B :=
  match result with
  | .within admitted => .within (prepare admitted)
  | .beyond excluded => .beyond excluded
  | .unresolved gap original unpaid unexcluded => .unresolved gap original unpaid unexcluded

/-- Compare all images with a closed ball about infinity from one retained image centre and its chordal budget.
Each conclusion keeps the original candidate evidence, including for a many-to-one map. -/
def InfinityResult.inspect (image : GaussianLine → GaussianLine) (center : GaussianLine) (radiusSq limit : Rational)
    (valid : HasNonzeroCoordinate center)
    (imageValid : ∀ {p}, Candidate p → HasNonzeroCoordinate (image p))
    (near : ∀ {p}, Candidate p → Basic.chordalSq center (image p) ≤ radiusSq) :
    InfinityResult Candidate image center radiusSq limit := by
  let read := Basic.chordalSq center Line.Proj.omega
  let gap := limit - read
  have bound {p} (candidate : Candidate p) : (read - Basic.chordalSq (image p) Line.Proj.omega) ^ 2 ≤ radiusSq := by
    have sensitive := Probe.chordalOmegaProbe_squaredSensitive_one center (image p) valid (imageValid candidate)
    rw [Data.Rat.Distance.NaturalLp.rationalSeparation_sq, one_mul] at sensitive
    exact sensitive.trans (near candidate)
  if inside : 0 ≤ gap ∧ radiusSq ≤ gap ^ 2 then
    exact .within fun candidate => within_of_gap (bound candidate) inside
  else if outside : gap < 0 ∧ radiusSq < gap ^ 2 then
    exact .beyond fun candidate => beyond_of_gap (bound candidate) outside
  else exact .unresolved gap rfl inside outside

/-- Inspect the original enclosure directly, retaining the witness and allowance of the same source observation. -/
def inspectInfinity (enclosure : Enclosure Candidate) (limit : Rational) :
    InfinityResult Candidate id enclosure.center enclosure.radiusSq limit :=
  InfinityResult.inspect id enclosure.center enclosure.radiusSq limit enclosure.centerValid
    enclosure.valid enclosure.near

/-- Test the reciprocal-power image using the same source enclosure, even when a coordinate vanishes. -/
def inspectReciprocalPower (enclosure : Enclosure Candidate) (m : Nat) (limit : Rational) :
    InfinityResult Candidate (fun x => x.reciprocalPower m) (enclosure.center.reciprocalPower m)
      (powerFactor m * enclosure.radiusSq) limit :=
  InfinityResult.inspect _ _ _ limit (Line.Proj.reciprocalPower_valid enclosure.centerValid m)
    (fun h => Line.Proj.reciprocalPower_valid (enclosure.valid h) m)
    (fun h => (chordalSq_reciprocalPower_le enclosure.centerValid (enclosure.valid h) m).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct (enclosure.near h) (powerFactor_nonnegative m)))

end Purelib.Geometry.Projective.Chordal.Enclosure
