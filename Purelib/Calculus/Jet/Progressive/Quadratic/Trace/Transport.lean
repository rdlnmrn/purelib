module

import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Geometric.QuarterRadius
public import Purelib.Calculus.Jet.Progressive.Quadratic.Trace.Basic
import Purelib.Calculus.Jet.Quadratic.Basic
meta import Purelib.Elab.ConstructiveInjectivity

open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib.Data.Gaussian.Basic (Canonical)

open Purelib.Calculus.Jet.Progressive.Quadratic (Trace)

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

namespace Purelib.Calculus.Jet.Progressive.Quadratic.Trace
section Trace

/-! ## Pointwise semantic closure with explicit finite transport -/

open Purelib.Data in
open Purelib.Calculus.Jet.Quadratic.Basic in
set_option genInjectivity false in
/-- Geometric closeness and quadrance bounds for a fixed sequence of certificates.

The increment and certificate sequence are parameters, preserving their identity. The retained scale and center bound
control the increment, base, output, slope and remainder at all displayed indices. -/
structure Transport (increment : Nat → Canonical)
    (certificates : (index : Nat) → Certificate (increment index)) where
  /-- The common rational scale of the geometric closeness allowance. -/
  errorScale : Rat.Fraction.Rational
  /-- The common rational upper bound for the five displayed quadrances. -/
  centerBound : Rat.Fraction.Rational
  /-- Geometric closeness laws for the increment, base, output, slope and remainder sequences. -/
  closeness : TraceClosenessLaws increment
    (fun index => (certificates index).base)
    (fun index => (certificates index).output)
    (fun index => (certificates index).slope)
    (fun index => (certificates index).remainder)
    errorScale
  /-- Uniform quadrance bounds for the increment, base, output, slope and remainder sequences. -/
  bounds : TraceBoundLaws increment
    (fun index => (certificates index).base)
    (fun index => (certificates index).output)
    (fun index => (certificates index).slope)
    (fun index => (certificates index).remainder)
    centerBound

constructive_injectivity Transport

namespace Transport

open Purelib.Data in
open Purelib.Calculus.Jet.Quadratic.Basic in
/-- The common geometric error scale is nonnegative. -/
theorem errorScale_nonneg {increment : Nat → Canonical}
    {certificates : (index : Nat) → Certificate (increment index)}
    (transport : Transport increment certificates) : 0 ≤ transport.errorScale :=
  transport.closeness.errorScale_nonneg

open Purelib.Calculus.Jet.Quadratic.Basic in
/-- The increment samples at any two ordered indices differ by quadrance at most the earlier geometric allowance. -/
theorem increment_later_close {increment : Nat → Canonical}
    {certificates : (index : Nat) → Certificate (increment index)}
    (transport : Transport increment certificates) {earlier later : Nat} (order : earlier ≤ later) :
    Canonical.normSq (increment later - increment earlier) ≤ quarterRadius transport.errorScale earlier :=
  transport.closeness.increment_later_close order

open Purelib.Calculus.Jet.Quadratic.Basic in
/-- The base samples at any two ordered indices differ by quadrance at most the earlier geometric allowance. -/
theorem base_later_close {increment : Nat → Canonical}
    {certificates : (index : Nat) → Certificate (increment index)}
    (transport : Transport increment certificates) {earlier later : Nat} (order : earlier ≤ later) :
    Canonical.normSq ((certificates later).base - (certificates earlier).base) ≤
      quarterRadius transport.errorScale earlier :=
  transport.closeness.base_later_close order

open Purelib.Calculus.Jet.Quadratic.Basic in
/-- The output samples at any two ordered indices differ by quadrance at most the earlier geometric allowance. -/
theorem output_later_close {increment : Nat → Canonical}
    {certificates : (index : Nat) → Certificate (increment index)}
    (transport : Transport increment certificates) {earlier later : Nat} (order : earlier ≤ later) :
    Canonical.normSq ((certificates later).output - (certificates earlier).output) ≤
      quarterRadius transport.errorScale earlier :=
  transport.closeness.output_later_close order

open Purelib.Calculus.Jet.Quadratic.Basic in
/-- The slope samples at any two ordered indices differ by quadrance at most the earlier geometric allowance. -/
theorem slope_later_close {increment : Nat → Canonical}
    {certificates : (index : Nat) → Certificate (increment index)}
    (transport : Transport increment certificates) {earlier later : Nat} (order : earlier ≤ later) :
    Canonical.normSq ((certificates later).slope - (certificates earlier).slope) ≤
      quarterRadius transport.errorScale earlier :=
  transport.closeness.slope_later_close order

open Purelib.Calculus.Jet.Quadratic.Basic in
/-- The remainder samples at any two ordered indices differ by quadrance at most the earlier geometric allowance. -/
theorem remainder_later_close {increment : Nat → Canonical}
    {certificates : (index : Nat) → Certificate (increment index)}
    (transport : Transport increment certificates) {earlier later : Nat} (order : earlier ≤ later) :
    Canonical.normSq ((certificates later).remainder - (certificates earlier).remainder) ≤
      quarterRadius transport.errorScale earlier :=
  transport.closeness.remainder_later_close order

open Purelib.Data in
open Purelib.Calculus.Jet.Quadratic.Basic in
/-- The common quadrance bound is nonnegative. -/
theorem centerBound_nonneg {increment : Nat → Canonical}
    {certificates : (index : Nat) → Certificate (increment index)}
    (transport : Transport increment certificates) : 0 ≤ transport.centerBound :=
  transport.bounds.centerBound_nonneg

open Purelib.Calculus.Jet.Quadratic.Basic in
/-- Every displayed increment sample has quadrance at most the common center bound. -/
theorem increment_bounded {increment : Nat → Canonical}
    {certificates : (index : Nat) → Certificate (increment index)}
    (transport : Transport increment certificates) (index : Nat) :
    Canonical.normSq (increment index) ≤ transport.centerBound :=
  transport.bounds.increment_bounded index

open Purelib.Calculus.Jet.Quadratic.Basic in
/-- Every displayed base sample has quadrance at most the common center bound. -/
theorem base_bounded {increment : Nat → Canonical}
    {certificates : (index : Nat) → Certificate (increment index)}
    (transport : Transport increment certificates) (index : Nat) :
    Canonical.normSq (certificates index).base ≤ transport.centerBound :=
  transport.bounds.base_bounded index

open Purelib.Calculus.Jet.Quadratic.Basic in
/-- Every displayed output sample has quadrance at most the common center bound. -/
theorem output_bounded {increment : Nat → Canonical}
    {certificates : (index : Nat) → Certificate (increment index)}
    (transport : Transport increment certificates) (index : Nat) :
    Canonical.normSq (certificates index).output ≤ transport.centerBound :=
  transport.bounds.output_bounded index

open Purelib.Calculus.Jet.Quadratic.Basic in
/-- Every displayed slope sample has quadrance at most the common center bound. -/
theorem slope_bounded {increment : Nat → Canonical}
    {certificates : (index : Nat) → Certificate (increment index)}
    (transport : Transport increment certificates) (index : Nat) :
    Canonical.normSq (certificates index).slope ≤ transport.centerBound :=
  transport.bounds.slope_bounded index

open Purelib.Calculus.Jet.Quadratic.Basic in
/-- Every displayed remainder sample has quadrance at most the common center bound. -/
theorem remainder_bounded {increment : Nat → Canonical}
    {certificates : (index : Nat) → Certificate (increment index)}
    (transport : Transport increment certificates) (index : Nat) :
    Canonical.normSq (certificates index).remainder ≤ transport.centerBound :=
  transport.bounds.remainder_bounded index

end Transport

open Purelib.Data in
open Purelib.Calculus.Jet.Quadratic.Basic in
/-- Package a fixed certificate sequence with its retained transport evidence.

The resulting trace uses exactly the supplied sequence, scale, center bound and estimates; no samples or certificates
are recomputed. -/
def ofTransport {increment : Nat → Canonical}
    {certificates : (index : Nat) → Certificate (increment index)}
    (transport : Transport increment certificates) : Trace increment :=
  { certificate := certificates
    errorScale := transport.errorScale
    centerBound := transport.centerBound
    closeness := transport.closeness
    bounds := transport.bounds }
end Trace

end Purelib.Calculus.Jet.Progressive.Quadratic.Trace

end
