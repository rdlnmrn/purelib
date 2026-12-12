module

import Purelib.Curves.Superelliptic.Periods.DegreeOne
import Purelib.Polynomial.Power.Gaussian
import TestPurelib.Curves.Superelliptic.Inputs

/-! # Empty period channel tables of the retained three-sheet linear sphere -/

namespace TestPurelib.Curves.Superelliptic.Periods.DegreeOne

open Purelib.Curves.Superelliptic
open Purelib.Polynomial.Power
open Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix (PeriodData)
open TestPurelib.Curves.Superelliptic.Inputs (linearCurve)

/-- The retained squarefree equation `y³ = x - 1` has degree one. -/
private theorem degree : linearCurve.polynomial.natDegree = 1 :=
  Gaussian.rootPolynomial_degree 1 ⟨1, by decide⟩

/-- Construct both the original chart sphere and its normalized periods from the same curve. -/
private def periods := linearCurve.toCurve.prepareDegreeOnePeriods degree

/-- The actual retained A and B cycle families have no entries. -/
private theorem cycles_empty :
    List.ofFn periods.2.cycles.aCycle = [] ∧ List.ofFn periods.2.cycles.bCycle = [] :=
  periods.2.cycles_empty

/-- The exact normalized matrix of the three-sheet terminal has no request channels. -/
private theorem normalized_channels_empty : PeriodData.matrixChannels periods.2.omega = [] :=
  periods.2.matrixChannels_empty.2.2

/-- The canonical scaled inverse kept by that same terminal has squared floor one. -/
private theorem inverse_lowerSq : periods.2.inverse.scalarPossibleApart.lowerSq = 1 :=
  linearCurve.toCurve.prepareDegreeOnePeriods_inverse_lowerSq degree

end TestPurelib.Curves.Superelliptic.Periods.DegreeOne
