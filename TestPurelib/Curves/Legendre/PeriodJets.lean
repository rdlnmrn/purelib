module
import Purelib.Curves.Legendre.Paths
import Purelib.Curves.Legendre.Periods.Fibre
import Purelib.Curves.Legendre.Periods.Jets.Basic
import Purelib.Curves.Legendre.Periods.Jets.Specification
import Purelib.Curves.Legendre.Periods.Jets.Subdivision
import Purelib.Curves.Hyperelliptic.Integration.Algebraic.Period
import Purelib.Data.Gaussian.Basic
import Purelib.Geometry.Path.Gaussian.Lifted.Refinement

/-! Differential indices of a Legendre jet share their original cycle.
These external-client checks reject an unrelated cycle and construct the
geometric subdivision without a supplied comparison certificate. -/

namespace TestPurelib.Curves.Legendre.PeriodJets

open Purelib.Curves.Legendre
open Purelib.Curves.Legendre.Periods
open Purelib.Curves.Legendre.Periods.Jets
open Purelib.Curves.Hyperelliptic.Integration.Algebraic.Period
open Purelib.Geometry.Path.Gaussian.Lifted

/-- Either value channel has the original common cycle as its certified owner. -/
example {parameter : Purelib.Data.Gaussian.Basic.Canonical} {frame : Paths.Frame parameter}
    (jet : Jets.Basic.SynchronizedPeriodJet frame) (differential : Fin 2) :
    Jets.CertifiedPeriodProgram (Fibre.frameCurve frame)
      (Specification.valueSpecification parameter differential) jet.cycle :=
  jet.value differential

/-- A value program on an unrelated cycle cannot be substituted into a connection row. -/
example {parameter : Purelib.Data.Gaussian.Basic.Canonical} {frame : Paths.Frame parameter}
    (_jet : Jets.Basic.SynchronizedPeriodJet frame) (otherCycle : Refinement.LiftedCycleRefinement 2)
    (_otherValue : Jets.CertifiedPeriodProgram (Fibre.frameCurve frame)
      (Specification.valueSpecification parameter 1) otherCycle) : True := by
  fail_if_success
    have wrongCycle : Jets.CertifiedPeriodProgram (Fibre.frameCurve frame)
      (Specification.valueSpecification parameter 1) _jet.cycle := _otherValue
  exact True.intro

/-- All original jet programs produce a common geometric subdivision without additional evidence. -/
example {parameter : Purelib.Data.Gaussian.Basic.Canonical} {frame : Paths.Frame parameter}
    (jet : Jets.Basic.SynchronizedPeriodJet frame) : Subdivision.JetCommonSubdivision jet :=
  Subdivision.JetCommonSubdivision.ofJet jet

end TestPurelib.Curves.Legendre.PeriodJets
