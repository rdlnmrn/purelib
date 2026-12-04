module

public import Purelib.Geometry.Rational.Affine.Segment.Clearance
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Intrinsic regularity of an affine Legendre parameter leg

The Legendre singular parameters are zero and one. Clearance from them
is computed on the given segment, not on an axis route or a sampled word.
This does not choose a projection chart or compare geometric transports.
-/

public section

namespace Purelib.Curves.Legendre.Paths.AffineLeg

open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational.Affine

/-- The two positive whole-leg clearances for a regular Legendre segment. -/
@[expose] def Safe (start finish : Canonical) : Type :=
  Segment.Clearance start finish 0 × Segment.Clearance start finish 1

/-- An exact hit of zero or one on the original affine Legendre leg. -/
@[expose] def Collision (start finish : Canonical) : Type :=
  Sum (Segment.Collision start finish 0) (Segment.Collision start finish 1)

/-- Compute the clearances from zero and one, or return an original collision.

The first tested singular parameter is zero. If that check succeeds, its
same positive minimum is retained on success with the minimum for one.
-/
def check (start finish : Canonical) : Sum (Safe start finish) (Collision start finish) :=
  match Segment.checkClearance start finish 0 with
  | .inr zero => .inr (.inl zero)
  | .inl zero =>
    match Segment.checkClearance start finish 1 with
    | .inr one => .inr (.inr one)
    | .inl one => .inl ⟨zero, one⟩

/-- Intrinsic whole-interval avoidance computes both clearances with no search hypothesis. -/
def Safe.ofAvoidance {start finish : Canonical} (zero : Segment.Avoids start finish 0)
    (one : Segment.Avoids start finish 1) : Safe start finish :=
  match check start finish with
  | .inl safe => safe
  | .inr (.inl hit) => False.elim (hit.not_avoids zero)
  | .inr (.inr hit) => False.elim (hit.not_avoids one)

/-- Reversing an affine segment preserves whole-interval avoidance of any point. -/
private theorem avoids_reverse {start finish excluded : Canonical}
    (avoids : Segment.Avoids start finish excluded) : Segment.Avoids finish start excluded := by
  intro t nonneg atMostOne hits
  have atMost : 1 - t ≤ 1 := by
    have h := Arithmetic.sub_le_sub_left_direct nonneg 1
    exact h.trans_eq (by ring1)
  apply avoids (1 - t) (Arithmetic.sub_nonneg_direct atMostOne) atMost
  have same : line start (finish - start) (1 - t) = line finish (start - finish) t := by
    apply Basic.ext <;>
      simp only [line, Basic.add_re, Basic.add_im, Basic.mul_re, Basic.mul_im,
        Basic.sub_re, Basic.sub_im, Cast.ofCoordinate_re, Cast.ofCoordinate_im] <;>
      ring1
  exact same.trans hits

/-- Reverse a certified safe Legendre leg, retaining positive clearances from zero and one. -/
def Safe.reverse {start finish : Canonical} (safe : Safe start finish) : Safe finish start :=
  Safe.ofAvoidance (avoids_reverse safe.1.avoids) (avoids_reverse safe.2.avoids)

end Purelib.Curves.Legendre.Paths.AffineLeg

end
