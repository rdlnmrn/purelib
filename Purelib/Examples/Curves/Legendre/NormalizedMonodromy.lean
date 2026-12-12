module
import Purelib.Examples.Curves.Legendre.Crossings.UpperZero
import Purelib.Examples.Curves.Legendre.Loops.One
public import Purelib.Examples.Curves.Legendre.PeriodTransport

import Purelib.Examples.Curves.Hyperelliptic.ExplicitLegendreNormalizedAcquisition
public import Purelib.Approximation.Gaussian.Equivalence
public import Purelib.Approximation.Gaussian.Name.Coherent
public import Purelib.Curves.Legendre.Acquisition.Automatic.Periods
public import Purelib.Curves.Legendre.Paths
public import Purelib.Curves.Legendre.PeriodMonodromy
import Purelib.Curves.Legendre.Periods.Fibre
public import Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix
public import Purelib.Topology.Knot.Braid.ThreeStrand.Word

public section

/-! Standard-loop monodromy of the corrected periods normalized by the
unconditional curve theorem. -/
namespace Purelib.Examples.Curves.Legendre.NormalizedMonodromy

open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Curves
open Purelib.Curves.Legendre.Acquisition.Automatic
open Purelib.Examples
open Purelib.Curves.Hyperelliptic.Periods
open Purelib.Topology.Knot.Braid

/-- The normalized period owner retained at the common Legendre base frame. -/
@[expose] def base (token : Unit) :
    Legendre.PeriodMonodromy.NormalizedData Curves.Legendre.Crossings.UpperZero.sourceFrame where
  normalized := Curves.Hyperelliptic.ExplicitLegendreNormalizedAcquisition.normalized token

/-- Normalized monodromy and raw period transport retain exactly the same original fibre data. -/
theorem base_toFibreData (token : Unit) :
    (base token).toFibreData = Curves.Legendre.PeriodTransport.baseFibre token := by
  cases token
  rfl

/-- The normalized monodromy data for the displayed common-base standard Legendre loops. -/
@[expose] def monodromyData (token : Unit) :
    Legendre.PeriodMonodromy.Data Curves.Legendre.Loops.One.standardLoops where
  base := base token

/-- The fraction-free monodromy certificate of the original normalized standard-loop data. -/
@[expose] def fractionFreeCertificate (token : Unit) :
    Legendre.PeriodMonodromy.FractionFreeCertificate (monodromyData token) :=
  Legendre.PeriodMonodromy.certificate (monodromyData token)

/-- Pointwise constructive positivity of the normalized period matrix at the common Legendre base frame. -/
@[expose] def pointwisePositivity (token : Unit) :
    PeriodMatrix.PointwisePositivity (base token).normalized :=
  Curves.Hyperelliptic.ExplicitLegendreNormalizedAcquisition.pointwisePositivity token

/-- Unconditional standard-loop denominator preparations derived from the curve theorem's period positivity. -/
@[expose] def standardReady (token : Unit) :
    Legendre.PeriodMonodromy.StandardReady (base token).ratio :=
  Periods.standardReadyOfPeriodPositivity (base token) (pointwisePositivity token)

/-- Unconditional productive standard-loop monodromy certificate at the base Legendre curve, requiring no
caller-supplied denominator preparations. -/
@[expose] def productiveCertificate (token : Unit) :
    Legendre.PeriodMonodromy.ProductiveCertificate (monodromyData token)
      (standardReady token).one (standardReady token).infinity :=
  Periods.productiveCertificateOfPeriodPositivity (monodromyData token) (pointwisePositivity token)

/-- Unconditional productive fractional-linear action for any three-strand braid word at the base Legendre curve. -/
@[expose] def guaranteedWord (token : Unit) (word : ThreeStrand.Word) :
    Legendre.Acquisition.Automatic.Basic.Ready (base token).ratio word :=
  Periods.guaranteedOfPeriodPositivity (base token) (pointwisePositivity token) word

/-- Arbitrary-loop productive period transport at the base Legendre curve with no caller-supplied preparations. -/
@[expose] def guaranteedWord_transport (token : Unit)
    (path : Legendre.Paths.Path Curves.Legendre.Crossings.UpperZero.sourceFrame
      Curves.Legendre.Crossings.UpperZero.sourceFrame) :
    NamedEquivalent
      (CoherentNamed.mul ((base token).periods path 0)
        (guaranteedWord token path.word).output).name
      ((base token).periods path 1).name :=
  Periods.guaranteed_transport_ofPeriodPositivity (base token) (pointwisePositivity token) path

end Purelib.Examples.Curves.Legendre.NormalizedMonodromy
