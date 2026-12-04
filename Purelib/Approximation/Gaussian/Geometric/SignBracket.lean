module

public import Purelib.Data.Rat.Interval.SignBracket
public import Purelib.Approximation.Gaussian.Geometric
public import Purelib.Approximation.Gaussian.Name.Coherent
public import Purelib.Approximation.Gaussian.Name.RealInterval
public import Purelib.Data.Gaussian.RationalEmbedding
public import Purelib.Data.Rat.Interval.Bounds
public import Purelib.Approximation.Gaussian.Name.Coherent.Conjugation

/-!
# Geometric sampling of a finite sign bracket

Each Gaussian sample is the real-axis embedding of the lower endpoint of the
original bracket after the requested finite number of bisections. The
resulting coherent name retains that sample stream and its explicit geometric
error scale; no common point of all brackets is selected.
-/

public section
namespace Purelib.Approximation.Gaussian.Geometric.SignBracket

open Purelib.Data.Rat
open Purelib.Data.Rat.Interval.SignBracket (Bracket)
open Purelib.Data.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)

/-- The lower endpoint retained after the requested finite bisection count. -/
@[expose] def sample {f : Fraction.Rational → Fraction.Rational} (bracket : Bracket f)
    (index : Nat) : Fraction.Rational :=
  (bracket.iterate index).interval.lower

/-- Every retained lower-endpoint sample lies inside the original bracket. -/
theorem sample_inside {f : Fraction.Rational → Fraction.Rational} (bracket : Bracket f)
    (index : Nat) : bracket.interval.Contains (sample bracket index) := by
  have inside := bracket.iterate_lower_inside (Nat.zero_le index)
  exact inside

/-- Embed the retained bracket's finite lower-endpoint samples in a geometric Gaussian stream.

The squared original interval width is the movement scale, and its endpoint
square bound is the uniform sample bound.
-/
def source {f : Fraction.Rational → Fraction.Rational} (bracket : Bracket f) : GeometricApproximation where
  sample index := RationalEmbedding.realPoint (sample bracket index)
  errorScale := bracket.interval.width ^ 2
  errorScale_nonneg := Fraction.Order.Arithmetic.sq_nonneg_direct _
  later_close := by
    intro earlier later order
    rw [RationalEmbedding.realPoint_sub, RationalEmbedding.normSq_realPoint]
    exact bracket.iterate_lower_distance_sq order
  centerBound := bracket.interval.squareBound
  centerBound_nonneg := bracket.interval.squareBound_nonneg
  sample_bounded := by
    intro index
    rw [RationalEmbedding.normSq_realPoint]
    exact bracket.interval.sq_le_squareBound (sample_inside bracket index)

/-- The geometric sample is exactly the real embedding of the original bracket's lower endpoint. -/
theorem source_sample {f : Fraction.Rational → Fraction.Rational} (bracket : Bracket f) (index : Nat) :
    (source bracket).sample index = RationalEmbedding.realPoint (sample bracket index) := (rfl)

/-- The coherent channel backed by the original bracket's finite geometric samples. -/
def channel {f : Fraction.Rational → Fraction.Rational} (bracket : Bracket f) : CoherentNamed :=
  CoherentNamed.ofApproximation (source bracket).toApproximation

/-- The channel's original name is the name of the same retained geometric sample stream. -/
theorem channel_name {f : Fraction.Rational → Fraction.Rational} (bracket : Bracket f) :
    (channel bracket).name = (source bracket).toApproximation.toNamed := (rfl)

/-- Every candidate of the bracket-backed channel lies in the original closed interval.

The sequence-backed name retains only real-axis samples from finite bracket
refinements, including either original endpoint when it is a zero. -/
theorem channel_contains {f : Fraction.Rational → Fraction.Rational} (bracket : Bracket f) :
    Name.RealInterval.Contains bracket.interval (channel bracket).name := by
  rw [channel_name]
  apply Name.RealInterval.ofSamples
  intro index
  rw [source_sample]
  exact ⟨rfl, sample_inside bracket index⟩

end Purelib.Approximation.Gaussian.Geometric.SignBracket

namespace Purelib.Approximation.Gaussian.Geometric.SignBracket

open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed
open Purelib.Data.Gaussian
open Purelib.Data.Rat
open Purelib.Data.Rat.Interval.SignBracket (Bracket)

/-- The original bracket channel agrees with its own conjugate.

The comparison uses the unchanged bracket source: every finite sample is a
real-axis embedding and is therefore fixed by conjugation.
-/
def real {f : Fraction.Rational → Fraction.Rational} (bracket : Bracket f) :
    NamedEquivalent (channel bracket).name (channel bracket).conj.name := by
  have original : NamedEquivalent (channel bracket).name (source bracket).toApproximation.toNamed := by
    rw [channel_name]
    exact NamedEquivalent.refl _
  have conjugated := conj_geometricWith (source bracket) (source bracket) original (by
    intro index
    rw [source_sample]
    apply Basic.ext
    · rfl
    · change (0 : Fraction.Rational) = -0
      rw [neg_zero])
  exact original.trans conjugated.symm

end Purelib.Approximation.Gaussian.Geometric.SignBracket

end
