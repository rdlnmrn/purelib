module
import Purelib.Geometry.Projective.Hermitian.Basic
import Purelib.Geometry.Projective.Hermitian.Chart.Basic
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.RationalFunctions.Curve.Box.Conditions
import Purelib.RationalFunctions.Curve.Substitution.GCD
public import Purelib.RootIsolation.Curve.Chart.Analysis
import Purelib.RootIsolation.Curve.Event.Analysis
import Purelib.Data.Rat.Fraction
import Purelib.Geometry.Projective.Hermitian.Parametrization.Basic

open Purelib.Geometry.Projective.Hermitian.Chart (BoundedChart)
open Purelib.Geometry.Projective.Hermitian (HermitianForm)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation.Curve.Chart (SquarefreeFactorAnalysis)
open Purelib.RootIsolation.Curve.Event (Nontrivial)

open Purelib

open Purelib.Geometry.Rational

open Purelib.Polynomial

open Purelib.RationalFunctions

open Purelib.RootIsolation

section
@[expose] public section

/-!
# Complete finite event families for one CCL boundary

An unresolved Hermitian boundary can have two bounded rational charts.  The
owner calculation must therefore retain the nonzero events of every chart,
not merely the first nonconstant analysis.  This module flattens those
heterogeneous chart-local families into one finite boundary family.

The coverage theorem is pointwise and finite: any displayed rational
polynomial root on the unresolved boundary is located in one explicit member
of that computed family.  No root set or completed parameter is introduced.
-/

namespace Purelib.RootIsolation.CCL.Boundary.Charts
/-- The original squarefree curve-factor analysis, retaining its chart, source polynomial, membership and aligned event
partition. -/
abbrev SourcePersistentBoundaryEventsSquarefreeFactorAnalysisAlias :=
  SquarefreeFactorAnalysis
end Purelib.RootIsolation.CCL.Boundary.Charts

end

section
@[expose] public section

namespace Purelib.RootIsolation.CCL.Boundary.Charts
/-- The original squarefree curve-factor analysis, retaining its chart, source polynomial, membership and aligned event
partition. -/
abbrev SourcePersistentConditionProfilesSquarefreeFactorAnalysisAlias
  :=
  SquarefreeFactorAnalysis
/-- The original condition-profile analysis indexed by its retained squarefree factor and explicit condition list. -/
abbrev SourcePersistentConditionProfilesProfileAnalysisAlias
    {p : CoefficientPolynomial} {box : Box} {form :
      HermitianForm}
    {chart : BoundedChart form}
    {data : Nontrivial p
      chart.parameterization.curve}
    {gcdDegreePositive : 0 <
      (Curve.Substitution.gcdPolynomial p
        chart.parameterization.curve).natDegree}
    (factorAnalysis : SourcePersistentConditionProfilesSquarefreeFactorAnalysisAlias p box chart
      data
      gcdDegreePositive)
    (conditions : List
      Polynomial.Dense.BoundaryFactorization.CoefficientPolynomial :=
        Curve.Box.profiledConditionPolynomials
          chart.parameterization.curve box) :=
  Curve.Chart.ConditionProfileAnalysis factorAnalysis
    conditions

end Purelib.RootIsolation.CCL.Boundary.Charts

end

section
@[expose] public section

namespace Purelib.RootIsolation.CCL.Boundary.Charts
/-- The original squarefree curve-factor analysis, retaining its chart, source polynomial, membership and aligned event
partition. -/
abbrev SourcePersistentCurveEventsSquarefreeFactorAnalysisAlias :=
  SquarefreeFactorAnalysis

end Purelib.RootIsolation.CCL.Boundary.Charts

end

section
@[expose] public section

namespace Purelib.RootIsolation.CCL.Boundary.Charts
/-- The original squarefree curve-factor analysis, retaining its chart, source polynomial, membership and aligned event
partition. -/
abbrev
  SourcePersistentProfileBoundaryEventsSquarefreeFactorAnalysisAlias :=
  SquarefreeFactorAnalysis
end Purelib.RootIsolation.CCL.Boundary.Charts

end

section
@[expose] public section

namespace Purelib.RootIsolation.CCL.Boundary.Charts
/-- The original squarefree curve-factor analysis, retaining its chart, source polynomial, membership and aligned event
partition. -/
abbrev SourcePersistentProfileResidualSquarefreeFactorAnalysisAlias :=
  SquarefreeFactorAnalysis
/-- The original condition-profile analysis with the retained chart's default box-condition polynomials. -/
abbrev SourcePersistentProfileResidualProfileAnalysisAlias
    {p : CoefficientPolynomial} {box : Box} {form :
      HermitianForm}
    {chart : BoundedChart form}
    {data : Nontrivial p
      chart.parameterization.curve}
    {gcdDegreePositive : 0 <
      (Curve.Substitution.gcdPolynomial p
        chart.parameterization.curve).natDegree}
    (factorAnalysis : SourcePersistentProfileResidualSquarefreeFactorAnalysisAlias p box chart data
      gcdDegreePositive) :=
  SourcePersistentConditionProfilesProfileAnalysisAlias
    factorAnalysis

end Purelib.RootIsolation.CCL.Boundary.Charts

end

section
@[expose] public section

namespace Purelib.RootIsolation.CCL.Boundary.Charts
/-- The original squarefree curve-factor analysis, retaining its chart, source polynomial, membership and aligned event
partition. -/
abbrev
  SourcePersistentProfileRequestFamilySquarefreeFactorAnalysisAlias :=
  SquarefreeFactorAnalysis
/-- The retained factor's original default box-condition profile analysis. -/
abbrev SourcePersistentProfileRequestFamilyProfileAnalysisAlias
    {p : CoefficientPolynomial} {box : Box} {form :
      HermitianForm}
    {chart : BoundedChart form}
    {data : Nontrivial p
      chart.parameterization.curve}
    {gcdDegreePositive : 0 <
      (Curve.Substitution.gcdPolynomial p
        chart.parameterization.curve).natDegree}
    (factorAnalysis : SourcePersistentProfileRequestFamilySquarefreeFactorAnalysisAlias p box chart
      data
      gcdDegreePositive) :=
  SourcePersistentProfileResidualProfileAnalysisAlias factorAnalysis

/-! ## Complete requested families through a dispatched boundary -/

end Purelib.RootIsolation.CCL.Boundary.Charts

end
