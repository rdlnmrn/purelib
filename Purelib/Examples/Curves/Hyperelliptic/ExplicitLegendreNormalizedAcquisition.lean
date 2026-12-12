module
import Purelib.Data.Rat.Fraction
public import Purelib.Examples.Curves.Legendre.LoopBaseBranches

public import Purelib.Curves.Hyperelliptic.Periods.PeriodTheorem
import Purelib.Curves.Hyperelliptic.Periods.PreparedNormalization
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Vector.Basic
public import Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix

@[expose] public section

/-! Unconditional normalization of the corrected standard Legendre periods.
The curve theorem computes the inverse tail and positive energy requests;
no caller scan or fixture A-period certificate is needed. -/
namespace Purelib.Examples.Curves.Hyperelliptic.ExplicitLegendreNormalizedAcquisition

open Purelib.Data.Rat
open Purelib.Examples

open Purelib.Examples.Curves.Legendre

open Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix (NormalizedPeriodData PointwisePositivity)
open Purelib.Curves.Hyperelliptic.Periods.PeriodTheorem (Result riemann_period_theorem)
/-- The displayed rational coordinate type. -/
abbrev Coordinate := Fraction.Rational

/-- The retained Riemann period-theorem result for the original base Legendre curve.

The unit argument delays the finite construction until requested. -/
def periodTheorem (_token : Unit) :
    Result LoopBaseBranches.baseCurve :=
  riemann_period_theorem LoopBaseBranches.baseCurve

/-- The normalized period data projected from the retained curve theorem. -/
def normalized (token : Unit) :
    NormalizedPeriodData LoopBaseBranches.baseCurve :=
  (periodTheorem token).normalized

/-- Pointwise constructive positivity of the normalized Legendre period matrix, projected from the
retained curve theorem. -/
def pointwisePositivity (token : Unit) :
    PointwisePositivity (normalized token) where
  certify vector nonzero target positive := by
    unfold normalized
    exact (periodTheorem token).normalized_readback.symm ▸
      (periodTheorem token).omega_positive_request vector nonzero target positive

/-- The sole normalized period ratio projected from an already retained curve theorem. -/
def ratio (result : Result LoopBaseBranches.baseCurve) := result.normalization.omega 0 0

/-- Prepare the genus-one normalized ratio once from the retained theorem result.

The result supplies its center, squared radius and strict accuracy directly from
one cached ball, retaining the theorem's actual inverse and shared factors. -/
def prepareRatio (result : Result LoopBaseBranches.baseCurve)
    (target : Coordinate) (positive : 0 < target) :=
  result.normalization.prepareEntry target positive 0 0

end Purelib.Examples.Curves.Hyperelliptic.ExplicitLegendreNormalizedAcquisition
