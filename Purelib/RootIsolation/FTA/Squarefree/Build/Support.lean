module

public import Purelib.RootIsolation.FTA.Squarefree.Build
import Purelib.RootIsolation.Exact.LargeSquare

/-!
# Support of the original squarefree FTA constructor

The actual coefficient-derived box result retains the complete large-square
support used to build its original isolation. Thus every track in that same
ambient square is supported by the original owner-selection operation.
-/

public section

namespace Purelib.RootIsolation.FTA.Squarefree.Build.BoxFTA

open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.RootIsolation

/-- The actual built box result retains the original coefficient-computed large square as support. -/
theorem prove_support {polynomial : CoefficientPolynomial} (input : FTA.Squarefree.Input polynomial)
    (request : Option Rational := none) :
    (prove input request).isolation.support = Dense.Gaussian.Bounds.RootRadius.Box.largeSquareBox polynomial := by
  have same := congrArg (fun boxes : FTA.Squarefree.BoxResult polynomial => boxes.isolation.support)
    (prove_eq_original input request)
  have support : (input.isolation request).support =
      Dense.Gaussian.Bounds.RootRadius.Box.largeSquareBox polynomial :=
    Exact.LargeSquare.isolateLargeSquare_support input.degreeAtLeastTwo input.squarefree input.elimination request
  exact same.trans support

/-- Every same-polynomial track in the original ambient square is supported by the actual built isolation. -/
theorem prove_supported {polynomial : CoefficientPolynomial} (input : FTA.Squarefree.Input polynomial)
    (request : Option Rational)
    (track : Track.Basic.WindingOneTrack polynomial
      (Dense.Gaussian.Bounds.RootRadius.Box.largeSquareBox polynomial)) :
    track.initial.box.Refines (prove input request).isolation.support := by
  rewrite [prove_support input request]
  exact track.initial.refinesAmbient

end Purelib.RootIsolation.FTA.Squarefree.Build.BoxFTA

end
