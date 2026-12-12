module

public import Purelib.Roots.Track.Transport
public import Purelib.Roots.Coherent.CoherentRoot

open Purelib.Roots.Coherent

/-!
# Original root caches under exact track reindexing

Polynomial and ambient equality transport the complete original track.
Its approximation and named process are the same retained objects after
that transport, including their original sample and refinement programs.
-/

public section

namespace Purelib.Roots.Track.Transport

open Purelib
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Purelib.Roots

/-- Exact track reindexing preserves the complete original root approximation. -/
theorem castWindingOneTrack_approximation
    {leftPolynomial rightPolynomial : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial}
    {leftAmbient rightAmbient : Box} (polynomialSame : leftPolynomial = rightPolynomial)
    (ambientSame : leftAmbient = rightAmbient) (track : Basic.WindingOneTrack leftPolynomial leftAmbient) :
    CoherentRoot.approximation (castWindingOneTrack polynomialSame ambientSame track) =
      CoherentRoot.approximation track := by
  subst rightPolynomial
  subst rightAmbient
  rfl

/-- Exact track reindexing preserves the complete original coherent root name. -/
theorem castWindingOneTrack_named
    {leftPolynomial rightPolynomial : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial}
    {leftAmbient rightAmbient : Box} (polynomialSame : leftPolynomial = rightPolynomial)
    (ambientSame : leftAmbient = rightAmbient) (track : Basic.WindingOneTrack leftPolynomial leftAmbient) :
    CoherentRoot.named (castWindingOneTrack polynomialSame ambientSame track) = CoherentRoot.named track := by
  subst rightPolynomial
  subst rightAmbient
  rfl

end Purelib.Roots.Track.Transport
