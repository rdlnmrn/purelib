module

public import Purelib.Approximation.Gaussian.Provenance.Algebraic
public import Purelib.Geometry.Rational.Box.Rotation.Interpolation
import Purelib.Approximation.Gaussian.Provenance.PolynomialRoot
import Purelib.Polynomial.Approximation.Gaussian.Residual
public import Purelib.RootIsolation.FTA.Positive.Input
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Projected algebraic gaps of the original winding roots

The real projection is computed by adding a Gaussian reading to its
conjugate after scaling. Each arithmetic cache consumes the original root
samples at the same index, including in the two endpoint gaps of an inversion.
-/

namespace Purelib.Geometry.Rational.Box.Rotation

open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Provenance
open Purelib.Approximation.Gaussian.Provenance.Rational.Basic (RationalSidecar)
open Purelib.Data.Gaussian
open Basic (Canonical)
open Coordinates.Rotation (rotate_real)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Riemann.RootContinuation
open Purelib.RootIsolation

/-- One algebraic reading with its original channel and retained arithmetic sidecar. -/
public abbrev AlgebraicReading := (channel : CoherentNamed) × Algebraic.Sidecar channel

namespace AlgebraicReading

/-- Read the actual retained algebraic sample at its unchanged original index. -/
@[expose] public def sample (reading : AlgebraicReading) (index : Nat) : Canonical :=
  reading.2.residual.source.sample index

/-- Use the exact original winding root and its positive squarefree fibre input. -/
@[expose] public def ofRoot {polynomial : CoefficientPolynomial} {box : Box}
    {track : CoherentRoot.WindingOneTrack polynomial box} (root : CoherentRoot.CertifiedName track)
    (input : FTA.Positive.Input.PositiveInput polynomial) : AlgebraicReading :=
  ⟨root.value, Algebraic.Sidecar.ofRoot (PolynomialRoot.Sidecar.ofIsolated root input)⟩

/-- The algebraic root sidecar reads the same state-cache sample, including its original stage index. -/
public theorem ofRoot_sample {polynomial : CoefficientPolynomial} {box : Box}
    {track : CoherentRoot.WindingOneTrack polynomial box} (root : CoherentRoot.CertifiedName track)
    (input : FTA.Positive.Input.PositiveInput polynomial) (index : Nat) :
    (ofRoot root input).sample index = root.approximation.sample index :=
  (Algebraic.Sidecar.ofRoot_sample (PolynomialRoot.Sidecar.ofIsolated root input) index).trans
    (PolynomialRoot.Sidecar.ofIsolated_residual_sample root input index)

/-- An exact Gaussian factor has the original constant algebraic sample stream. -/
@[expose] public def ofGaussian (value : Canonical) : AlgebraicReading :=
  ⟨CoherentNamed.Coherence.exact value, Algebraic.Sidecar.ofRational (RationalSidecar.exact value)⟩

/-- Every retained sample of the constant factor is its supplied Gaussian value. -/
public theorem ofGaussian_sample (value : Canonical) (index : Nat) : (ofGaussian value).sample index = value := by
  change ((Purelib.Polynomial.Approximation.Gaussian.Residual.exact value).transport
    (RationalSidecar.exact value).equivalent).source.sample index = value
  exact (congrArg (fun source => source.sample index)
    (Purelib.Polynomial.Approximation.Gaussian.Residual.transport_source
      (Purelib.Polynomial.Approximation.Gaussian.Residual.exact value)
      (RationalSidecar.exact value).equivalent)).trans
    (Purelib.Polynomial.Approximation.Gaussian.Residual.exact_sample value index)

/-- Compute the real projected gap from the two original algebraic input caches.

The difference is scaled by half the rotation multiplier. Adding its
conjugate keeps exactly the real part of the original full projection
and zero imaginary part at each retained sample.
-/
@[expose] public def projectedGap (slope : Rational) (left right : AlgebraicReading) : AlgebraicReading :=
  let difference := right.2.sub left.2
  let factor := ofGaussian ⟨1 / 2, (-slope) * (1 / 2)⟩
  let half := factor.2.mul difference
  ⟨_, half.add half.conj⟩

/-- The algebraic gap reads the exact affine projected difference of those same original samples. -/
public theorem projectedGap_sample (slope : Rational) (left right : AlgebraicReading) (index : Nat) :
    (projectedGap slope left right).sample index =
      (⟨readingGap slope (left.sample index) (right.sample index), 0⟩ : Canonical) := by
  let factor := ofGaussian ⟨1 / 2, (-slope) * (1 / 2)⟩
  let difference := right.2.sub left.2
  let half := factor.2.mul difference
  have diffRead : difference.residual.source.sample index = right.sample index - left.sample index := by
    unfold difference Algebraic.Sidecar.sub
    rw [Algebraic.Sidecar.add_sample, Algebraic.Sidecar.neg_sample]
    change right.sample index + -left.sample index = _
    rfl
  have halfRead : half.residual.source.sample index =
      (⟨1 / 2, (-slope) * (1 / 2)⟩ : Canonical) * (right.sample index - left.sample index) := by
    change (factor.2.arithmetic .mul difference).residual.source.sample index = _
    rw [Algebraic.Sidecar.arithmetic_sample, diffRead]
    change factor.sample index * (right.sample index - left.sample index) = _
    rw [ofGaussian_sample]
  change (half.add half.conj).residual.source.sample index = _
  rw [Algebraic.Sidecar.add_sample, Algebraic.Sidecar.conj_sample, halfRead]
  apply Basic.ext
  · rw [Basic.add_re]
    change ((⟨1 / 2, (-slope) * (1 / 2)⟩ : Canonical) * (right.sample index - left.sample index)).re +
      ((⟨1 / 2, (-slope) * (1 / 2)⟩ : Canonical) * (right.sample index - left.sample index)).re =
      readingGap slope (left.sample index) (right.sample index)
    unfold readingGap
    rw [rotate_real, rotate_real, Basic.mul_re, Basic.sub_re, Basic.sub_im]
    change (1 / 2 * ((right.sample index).re - (left.sample index).re) -
      ((-slope) * (1 / 2)) * ((right.sample index).im - (left.sample index).im)) +
      (1 / 2 * ((right.sample index).re - (left.sample index).re) -
        ((-slope) * (1 / 2)) * ((right.sample index).im - (left.sample index).im)) = _
    calc
      _ = ((1 / 2 : Rational) + 1 / 2) * ((right.sample index).re - (left.sample index).re +
        slope * ((right.sample index).im - (left.sample index).im)) := by ring1
      _ = _ := by rw [show (1 / 2 : Rational) + 1 / 2 = 1 by decide +kernel]; ring1
  · rw [Basic.add_im]
    change ((⟨1 / 2, (-slope) * (1 / 2)⟩ : Canonical) * (right.sample index - left.sample index)).im +
      -((⟨1 / 2, (-slope) * (1 / 2)⟩ : Canonical) * (right.sample index - left.sample index)).im = (0 : Rational)
    ring1

/-- The lower gap from two separated original boxes is the difference of their nearest projected endpoints. -/
@[expose] public def gapFloor (slope : Rational) (left right : Box) : Rational :=
  (realBounds slope right).lower - (realBounds slope left).upper

/-- The strict projected box order pays the retained positive rational gap floor. -/
public theorem gapFloor_pos {slope : Rational} {left right : Box} (ordered : Before slope left right) :
    0 < gapFloor slope left right :=
  Arithmetic.sub_pos_direct ordered

/-- Every retained projected sample is at least the floor from its same original pair of boxes. -/
public theorem projectedGap_floor (slope : Rational) (left right : AlgebraicReading) (leftBox rightBox : Box)
    (index : Nat) (inLeft : leftBox.Contains (left.sample index)) (inRight : rightBox.Contains (right.sample index)) :
    gapFloor slope leftBox rightBox ≤ ((projectedGap slope left right).sample index).re := by
  rw [projectedGap_sample]
  exact Arithmetic.sub_le_sub_direct (realBounds_contains slope rightBox inRight).1
    (realBounds_contains slope leftBox inLeft).2

end AlgebraicReading

end Purelib.Geometry.Rational.Box.Rotation
