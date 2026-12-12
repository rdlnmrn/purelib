module
meta import Purelib.Elab.ConstructiveInjectivity
public import Purelib.Data.Rat.Fraction
public import Purelib.Data.Gaussian.Basic
public import Purelib.Data.Gaussian.Norm.Basic

public section

/-!
# Numerical control bounds and reply validation failures for replay

Shared finite control bounds and reply-invalidity certificates consumed by both
transducer replay and integration query validation.
-/

namespace Purelib.Data.CCL.Transducer.Replay

open Purelib.Data.Gaussian
open Purelib.Data.Rat

/-- Numerical bounds sufficient to check cached-model replies.

The record retains nonnegative error and center bounds. It contains no stage function and cannot itself query an
integration program. -/
structure Control where
  /-- The nonnegative scale of the geometric error allowance. -/ errorScale : Fraction.Rational
  /-- The error scale is nonnegative. -/ errorScale_nonneg : 0 ≤ errorScale
  /-- The nonnegative upper bound for sample squared norms. -/ centerBound : Fraction.Rational
  /-- The center bound is nonnegative. -/ centerBound_nonneg : 0 ≤ centerBound

constructive_injectivity Control

@[expose] public section

/-- A concrete violated numerical bound in a cached-model reply.

The certificate retains the stage, actual comparison operands and proof that either the allowance or sample-norm bound
fails. -/
inductive InvalidReply where
  /-- The reply's allowance exceeds its permitted geometric radius. -/ | allowance (index : Nat)
    (observed permitted : Fraction.Rational) (violated : ¬ observed ≤ permitted)
  /-- The sample's squared norm exceeds the retained center bound. -/ | center (index : Nat)
    (sample : Basic.Canonical) (permitted : Fraction.Rational)
    (violated : ¬ Norm.Basic.normSq sample ≤ permitted)
deriving DecidableEq

constructive_injectivity InvalidReply

end

end Purelib.Data.CCL.Transducer.Replay
