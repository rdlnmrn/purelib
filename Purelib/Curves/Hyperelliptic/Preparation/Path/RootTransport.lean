module

public import Purelib.Curves.Hyperelliptic.Preparation.Path.Exact
public import Purelib.Curves.Hyperelliptic.Preparation.Path.RootTransport.Terminal

/-! # Coefficient-first inspection and continuation on a finite affine leg

The original scalar checks return exact obstructions. On regular input
their retained floors directly pay the complete original root-owner route.
-/

namespace Purelib.Curves.Hyperelliptic.Preparation.Path

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Interval (Bounds)
open Purelib.Polynomial.Dense.Bivariate.Basic (DenseBivariate)

/-- Inspect and continue every original root on a regular affine leg of degree at least two.

The exact coefficient-first checker retains its original affine cache.
Regularity attaches the ordered root-owner continuation to the very
preparation that supplied the positive leading and resultant floors.
A singular leg retains the original certified obstruction.
-/
public def inspectRootContinuation (family : DenseBivariate Canonical) (origin direction : Canonical)
    (interval : Bounds) (degreeAtLeastTwo : 2 ≤ family.coeffs.length - 1) :
    (input : Prepared family origin direction interval) ×
      Sum ((retained : {data : Prepared family origin direction interval // data.Regular}) ×
        retained.val.RootContinuation) input.ExactObstruction :=
  let inspected := inspectExact family origin direction interval
  ⟨inspected.1, match inspected.2 with
    | .inl regular => .inl ⟨regular, regular.property.continueRoots degreeAtLeastTwo⟩
    | .inr obstruction => .inr obstruction⟩

end Purelib.Curves.Hyperelliptic.Preparation.Path
