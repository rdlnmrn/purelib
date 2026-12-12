module
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Branches.Cuts
public import Purelib.Geometry.Projective.Chordal.Enclosure.Infinity
public import Purelib.Data.Cached
import Purelib.Geometry.Rational.Box.Boundary
import Purelib.Polynomial.Dense.Gaussian.Reciprocal.Bounds

import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalExteriorCollar
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalInnerInverse
import Purelib.Approximation.InverseRootPolynomial
import Purelib.Roots.SquareRoot.Continuation.CertifiedSquareRoot
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Inverse
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.Owners
public import Purelib.Integration.InverseModel.InverseModelRootAgreement
import Purelib.Integration.InverseModel.InverseModelRootChannels
import Init.Prelude
import Mathlib.Order.Defs.PartialOrder
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Field
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Polynomial.Dense.Evaluation

open Purelib.Integration.InverseModel

open Purelib.Roots.SquareRoot.Continuation

open Purelib

open Purelib.Approximation

open Purelib.Curves.Hyperelliptic.Branches

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Inverse

open Purelib.Geometry.Rational.Box

open Purelib.Polynomial.Dense.Gaussian

open Purelib.Curves.Hyperelliptic.Normalization

open Purelib.Integration.InverseModel.InverseModelRootChannels

@[expose] public section

/-!
# Retained regular-factor owners at actual reciprocal disk points

Pointwise certified views reuse the cap polynomial's cached coefficients.
Their operational roots agree with the existing inner-cap roots wherever
both are defined. Inverse outer-boundary points need no guessed sheet label.
-/

namespace Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Owners

open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Approximation.InverseRootPolynomial (Gaussian)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)

variable {genus : Nat} {curve : Purelib.Curves.Hyperelliptic.Basic.HyperellipticCurve genus} {collar :
  Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalExteriorCollar.Data curve}

/-- The retained regular cap-model root channel at an original point of the full reciprocal disk.

Its pointwise model view reuses the original cached polynomial and retains its exact disk containment evidence. -/
structure DiskPoint (data : ReciprocalInnerInverse.Data curve collar) (point : InverseRootPolynomial.Gaussian) where
  /-- The original point lies in the curve polynomial's coefficient-certified reciprocal disk. -/ inside :
    Reciprocal.Bounds.InDisk curve.polynomial point
  /-- The retained root channel of the original cap polynomial's pointwise disk model. -/ channel :
    InverseModelRootChannels.RootChannel
    (Data.diskPointModel data point inside) point

constructive_injectivity DiskPoint

namespace DiskPoint

/-- Construct the original cap-model root channel on its exact pointwise disk view. -/
def build (data : ReciprocalInnerInverse.Data curve collar) (point : InverseRootPolynomial.Gaussian) (inside :
  Reciprocal.Bounds.InDisk curve.polynomial point) :
    Curves.Hyperelliptic.Charts.Reciprocal.Disk.Owners.DiskPoint data point :=
  ⟨inside, RootChannel.build
    (Data.diskPointModel data point inside) le_rfl point
    (Data.pointBox_contains point)⟩

/-- Read the square-root certificate from the retained original disk-model root channel. -/
def certificate {data : ReciprocalInnerInverse.Data curve collar} {point : InverseRootPolynomial.Gaussian} (owned :
  Curves.Hyperelliptic.Charts.Reciprocal.Disk.Owners.DiskPoint data point) :
    CertifiedSquareRoot.Certificate (data.polynomial.eval point) := owned.channel.certificate

/-- The exterior view retains the very root used by the inner cap, despite the different domain certificate and possibly
different residual bounds. -/
def innerEquivalent {data : ReciprocalInnerInverse.Data curve collar} {point : InverseRootPolynomial.Gaussian} (outer :
  Curves.Hyperelliptic.Charts.Reciprocal.Disk.Owners.DiskPoint data point) (inner : Owners.Point data point) :
    Gaussian.Equivalence.NamedEquivalent outer.certificate.value.name inner.certificate.value.name :=
  InverseModelRootAgreement.equivalent_of_value outer.channel inner.channel rfl

end DiskPoint

open Purelib.Geometry.Projective

/-- A finite reciprocal coordinate paid by the original coefficient radius.
The coordinate is retained before any request for a square-root channel. -/
structure ExteriorReading (curve : HyperellipticCurve genus) (x : Line.GaussianLine) where
  /-- The decoded reciprocal, retained for later root and differential requests. -/
  coordinate : Purelib.Data.Cached (x.q / x.p)
  /-- This representative has a nonzero reciprocal denominator. -/
  numerator : x.p ≠ 0
  /-- The retained coordinate lies in the original coefficient disk. -/
  inside : Reciprocal.Bounds.InDisk curve.polynomial coordinate.value

constructive_injectivity ExteriorReading

namespace ExteriorReading

/-- Decode an admitted projective source once, including the zero reciprocal at infinity. -/
def build (curve : HyperellipticCurve genus) {x : Line.GaussianLine} (valid : Line.Gaussian.Proj.HasNonzeroCoordinate x)
    (outside : ReciprocalExteriorCollar.Exterior curve x) : ExteriorReading curve x :=
  let domain := (ReciprocalExteriorCollar.exterior_iff_inDisk curve valid).mp outside
  ⟨Purelib.Data.Cached.of _, domain.1, domain.2⟩

/-- The retained disk reading also certifies the original representative's projective exterior condition. -/
theorem outside {x : Line.GaussianLine} (reading : ExteriorReading curve x) :
    ReciprocalExteriorCollar.Exterior curve x :=
  (ReciprocalExteriorCollar.exterior_iff_inDisk curve (Or.inl reading.numerator)).mpr
    ⟨reading.numerator, reading.coordinate.eq ▸ reading.inside⟩

/-- Inspect the whole saved enclosure before requesting any cap or winding owner.
The admitted branch decodes an original candidate on demand. An unresolved margin retains both failed tests. -/
def inspect (curve : HyperellipticCurve genus) {Candidate : Line.GaussianLine → Sort u}
    (enclosure : Chordal.Enclosure Candidate) :
    Chordal.Enclosure.InfinityDecision Candidate id enclosure.center enclosure.radiusSq
      (1 / (1 + ReciprocalExteriorCollar.radius curve ^ 2)) (∀ {x}, Candidate x → ExteriorReading curve x) :=
  (enclosure.inspectInfinity _).mapWithin fun admitted {_} candidate =>
    build curve (enclosure.valid candidate) (admitted candidate)

/-- Prepare the regular channel of the supplied cap at the same cached reciprocal coordinate. -/
def atCap {x : Line.GaussianLine} (reading : ExteriorReading curve x) (cap : ReciprocalInnerInverse.Data curve collar) :
    DiskPoint cap reading.coordinate.value :=
  DiskPoint.build cap reading.coordinate.value reading.inside

end ExteriorReading

/-- The actual inverse of the fixed affine boundary lies in the certified disk. The cached cap model therefore supplies
its regular-factor root. -/
def atInverseBoundary (data : ReciprocalInnerInverse.Data curve collar) {source : InverseRootPolynomial.Gaussian}
    (boundary : Boundary.OnBoxBoundary (Cuts.Ambient curve) source) :
      Curves.Hyperelliptic.Charts.Reciprocal.Disk.Owners.DiskPoint data source⁻¹ :=
  Curves.Hyperelliptic.Charts.Reciprocal.Disk.Owners.DiskPoint.build data source⁻¹
    (ReciprocalExteriorCollar.inverse_inDisk curve boundary)

end Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Owners
