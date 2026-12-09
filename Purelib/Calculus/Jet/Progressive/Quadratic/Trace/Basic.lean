module

import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
public import Purelib.Data.Rat.Geometric.QuarterRadius
public import Purelib.Calculus.Jet.Quadratic.Basic
meta import Purelib.Elab.ConstructiveInjectivity

open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib.Data.Gaussian.Basic

section
@[expose] public section

/-!
# Synchronized quadratic laws for nonterminating CCL channels

A quadratic trace is one natural-number program which returns an exact
displayed quadratic certificate at every finite stage.  All five displayed
fields share one explicit geometric refinement modulus and one rational
centre bound.  Projecting a field therefore gives an ordinary coherent CCL
name, while retaining the common index at which the quadratic identity was
proved.  This is the semantic certificate missing from a bare value/slope
pair.

The trace never packages a completed value.  A request selects one natural
index, reads five Gaussian rationals, checks the exact identity there, and
starts five persistent ordinary CCL cursors at precisely that index.
-/

namespace Purelib.Calculus.Jet.Progressive.Quadratic

open Purelib.Data in
set_option genInjectivity false in
/-- Geometric closeness laws for five synchronized Gaussian-rational sample sequences. -/
structure TraceClosenessLaws (increment base output slope remainder : Nat → Canonical)
    (errorScale : Rat.Fraction.Rational) : Prop where
  /-- The common geometric error scale is nonnegative. -/
  errorScale_nonneg : 0 ≤ errorScale
  /-- The increment samples at any two ordered indices differ by quadrance at most the earlier geometric allowance. -/
  increment_later_close : ∀ {earlier later : Nat}, earlier ≤ later →
    Canonical.normSq (increment later - increment earlier) ≤ quarterRadius errorScale earlier
  /-- The base samples at any two ordered indices differ by quadrance at most the earlier geometric allowance. -/
  base_later_close : ∀ {earlier later : Nat}, earlier ≤ later →
    Canonical.normSq (base later - base earlier) ≤ quarterRadius errorScale earlier
  /-- The output samples at any two ordered indices differ by quadrance at most the earlier geometric allowance. -/
  output_later_close : ∀ {earlier later : Nat}, earlier ≤ later →
    Canonical.normSq (output later - output earlier) ≤ quarterRadius errorScale earlier
  /-- The slope samples at any two ordered indices differ by quadrance at most the earlier geometric allowance. -/
  slope_later_close : ∀ {earlier later : Nat}, earlier ≤ later →
    Canonical.normSq (slope later - slope earlier) ≤ quarterRadius errorScale earlier
  /-- The remainder samples at any two ordered indices differ by quadrance at most the earlier geometric allowance. -/
  remainder_later_close : ∀ {earlier later : Nat}, earlier ≤ later →
    Canonical.normSq (remainder later - remainder earlier) ≤ quarterRadius errorScale earlier

open Purelib.Data in
set_option genInjectivity false in
/-- Uniform quadrance bounds for five synchronized Gaussian-rational sample sequences. -/
structure TraceBoundLaws (increment base output slope remainder : Nat → Canonical)
    (centerBound : Rat.Fraction.Rational) : Prop where
  /-- The common quadrance bound is nonnegative. -/
  centerBound_nonneg : 0 ≤ centerBound
  /-- Every displayed increment sample has quadrance at most the common center bound. -/
  increment_bounded : ∀ index, Canonical.normSq (increment index) ≤ centerBound
  /-- Every displayed base sample has quadrance at most the common center bound. -/
  base_bounded : ∀ index, Canonical.normSq (base index) ≤ centerBound
  /-- Every displayed output sample has quadrance at most the common center bound. -/
  output_bounded : ∀ index, Canonical.normSq (output index) ≤ centerBound
  /-- Every displayed slope sample has quadrance at most the common center bound. -/
  slope_bounded : ∀ index, Canonical.normSq (slope index) ≤ centerBound
  /-- Every displayed remainder sample has quadrance at most the common center bound. -/
  remainder_bounded : ∀ index, Canonical.normSq (remainder index) ≤ centerBound

open Purelib.Data in
open Purelib.Calculus.Jet.Quadratic.Basic in
set_option genInjectivity false in
/-- A sequence of exact quadratic certificates sharing geometric closeness and quadrance bounds.

At each natural index, the certificate uses the indexed increment. The increment and four certificate fields share one
nonnegative error scale and center bound, with explicit estimates between every pair of ordered indices. -/
structure Trace (increment : Nat → Canonical) where
  /-- The exact quadratic certificate for each indexed increment. -/
  certificate : (index : Nat) → Certificate (increment index)
  /-- The common rational scale of the geometric closeness allowance. -/
  errorScale : Rat.Fraction.Rational
  /-- The common rational upper bound for the five displayed quadrances. -/
  centerBound : Rat.Fraction.Rational
  /-- Geometric closeness laws for the increment, base, output, slope and remainder sequences. -/
  closeness : TraceClosenessLaws increment
    (fun index => (certificate index).base)
    (fun index => (certificate index).output)
    (fun index => (certificate index).slope)
    (fun index => (certificate index).remainder)
    errorScale
  /-- Uniform quadrance bounds for the increment, base, output, slope and remainder sequences. -/
  bounds : TraceBoundLaws increment
    (fun index => (certificate index).base)
    (fun index => (certificate index).output)
    (fun index => (certificate index).slope)
    (fun index => (certificate index).remainder)
    centerBound

constructive_injectivity Trace

namespace Trace

open Purelib.Data in
/-- The common geometric error scale is nonnegative. -/
theorem errorScale_nonneg {increment : Nat → Canonical} (trace : Trace increment) : 0 ≤ trace.errorScale :=
  trace.closeness.errorScale_nonneg

/-- The increment samples at any two ordered indices differ by quadrance at most the earlier geometric allowance. -/
theorem increment_later_close {increment : Nat → Canonical} (trace : Trace increment)
    {earlier later : Nat} (order : earlier ≤ later) :
    Canonical.normSq (increment later - increment earlier) ≤ quarterRadius trace.errorScale earlier :=
  trace.closeness.increment_later_close order

/-- The base samples at any two ordered indices differ by quadrance at most the earlier geometric allowance. -/
theorem base_later_close {increment : Nat → Canonical} (trace : Trace increment)
    {earlier later : Nat} (order : earlier ≤ later) :
    Canonical.normSq ((trace.certificate later).base - (trace.certificate earlier).base) ≤
      quarterRadius trace.errorScale earlier :=
  trace.closeness.base_later_close order

/-- The output samples at any two ordered indices differ by quadrance at most the earlier geometric allowance. -/
theorem output_later_close {increment : Nat → Canonical} (trace : Trace increment)
    {earlier later : Nat} (order : earlier ≤ later) :
    Canonical.normSq ((trace.certificate later).output - (trace.certificate earlier).output) ≤
      quarterRadius trace.errorScale earlier :=
  trace.closeness.output_later_close order

/-- The slope samples at any two ordered indices differ by quadrance at most the earlier geometric allowance. -/
theorem slope_later_close {increment : Nat → Canonical} (trace : Trace increment)
    {earlier later : Nat} (order : earlier ≤ later) :
    Canonical.normSq ((trace.certificate later).slope - (trace.certificate earlier).slope) ≤
      quarterRadius trace.errorScale earlier :=
  trace.closeness.slope_later_close order

/-- The remainder samples at any two ordered indices differ by quadrance at most the earlier geometric allowance. -/
theorem remainder_later_close {increment : Nat → Canonical} (trace : Trace increment)
    {earlier later : Nat} (order : earlier ≤ later) :
    Canonical.normSq ((trace.certificate later).remainder - (trace.certificate earlier).remainder) ≤
      quarterRadius trace.errorScale earlier :=
  trace.closeness.remainder_later_close order

open Purelib.Data in
/-- The common quadrance bound is nonnegative. -/
theorem centerBound_nonneg {increment : Nat → Canonical} (trace : Trace increment) : 0 ≤ trace.centerBound :=
  trace.bounds.centerBound_nonneg

/-- Every displayed increment sample has quadrance at most the common center bound. -/
theorem increment_bounded {increment : Nat → Canonical} (trace : Trace increment) (index : Nat) :
    Canonical.normSq (increment index) ≤ trace.centerBound :=
  trace.bounds.increment_bounded index

/-- Every displayed base sample has quadrance at most the common center bound. -/
theorem base_bounded {increment : Nat → Canonical} (trace : Trace increment) (index : Nat) :
    Canonical.normSq (trace.certificate index).base ≤ trace.centerBound :=
  trace.bounds.base_bounded index

/-- Every displayed output sample has quadrance at most the common center bound. -/
theorem output_bounded {increment : Nat → Canonical} (trace : Trace increment) (index : Nat) :
    Canonical.normSq (trace.certificate index).output ≤ trace.centerBound :=
  trace.bounds.output_bounded index

/-- Every displayed slope sample has quadrance at most the common center bound. -/
theorem slope_bounded {increment : Nat → Canonical} (trace : Trace increment) (index : Nat) :
    Canonical.normSq (trace.certificate index).slope ≤ trace.centerBound :=
  trace.bounds.slope_bounded index

/-- Every displayed remainder sample has quadrance at most the common center bound. -/
theorem remainder_bounded {increment : Nat → Canonical} (trace : Trace increment) (index : Nat) :
    Canonical.normSq (trace.certificate index).remainder ≤ trace.centerBound :=
  trace.bounds.remainder_bounded index

end Trace

end Purelib.Calculus.Jet.Progressive.Quadratic

end

section
@[expose] public section

/-!
# Explicit finite failure states for partial progressive operations

Reciprocal, division, logarithm, chart transition, and branch selection are
not total operations on opaque CCL names.  Their constructors below consume a
finite evidence state and return either a constructed program or a visible
reason why the request cannot proceed.  Thus failure is data; it is never a
silent appeal to a completed nonzero value or a globally chosen branch.
-/

namespace Purelib.CCL.Progressive.PartialCalculus
universe u
end Purelib.CCL.Progressive.PartialCalculus

end
