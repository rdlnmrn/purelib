module
public import Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Approximation.Gaussian.Name.Sampling
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.LinearAlgebra.Matrix.Basic

public import Purelib.Approximation.Matrix.Operational.SampleBounds

@[expose] public section

/-! Cached uniform magnitude bounds for the actual displayed A/B samples. -/
namespace Purelib.Curves.Hyperelliptic.Periods

open Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix
open Purelib.Approximation.Matrix.Operational.Named (NamedMatrix)

open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)

variable {genus : Nat} {curve : HyperellipticCurve genus}

open Purelib.Algebra in
open Purelib.Approximation in
open Purelib.LinearAlgebra in
/-- Cached quadrance bounds for every retained A/B period name and their finite aggregate.

Both matrices read the center bounds of the actual sampling approximations. The aggregate sums all entries and bounds
every displayed sample at every stage. -/
structure PeriodSampleBounds (data : PeriodData curve) where
  /-- The cached matrix of A-period approximation center bounds. -/ a : Purelib.LinearAlgebra.Matrix Coordinate genus
  /-- The cached matrix of B-period approximation center bounds. -/ b : Purelib.LinearAlgebra.Matrix Coordinate genus
  /-- Each A bound is the center bound of the corresponding retained name's approximation. -/ a_eq : ∀ row cycle, a row
    cycle = (Gaussian.Name.Sampling.approximation (data.aMatrix row cycle).name).centerBound
  /-- Each B bound is the center bound of the corresponding retained name's approximation. -/ b_eq : ∀ row cycle, b row
    cycle = (Gaussian.Name.Sampling.approximation (data.bMatrix row cycle).name).centerBound
  /-- The cached total of all A and B center bounds. -/ magnitude : Coordinate
  /-- The total equals the nested finite sum of the two retained bound matrices. -/ magnitude_eq : magnitude =
    FiniteSum.Fin.sumFin (fun row => FiniteSum.Fin.sumFin (fun cycle => a row cycle + b row cycle))

constructive_injectivity PeriodSampleBounds

namespace PeriodSampleBounds

/-- Cache the actual A/B sampling center bounds and their aggregate once. -/
def build (data : PeriodData curve) : PeriodSampleBounds data :=
  let bounds := Approximation.Matrix.Operational.Named.NamedMatrix.SampleBounds.build data.aMatrix data.bMatrix
  ⟨bounds.a, bounds.b, bounds.a_eq, bounds.b_eq, bounds.magnitude, bounds.magnitude_eq⟩

variable {data : PeriodData curve} (bounds : PeriodSampleBounds data)

/-- View the retained period cache as bounds on its original two named matrices. -/
private def namedMatrixBounds :
    Approximation.Matrix.Operational.Named.NamedMatrix.SampleBounds data.aMatrix data.bMatrix :=
  ⟨bounds.a, bounds.b, bounds.a_eq, bounds.b_eq, bounds.magnitude, bounds.magnitude_eq⟩

/-- Every retained A-period center bound is nonnegative. -/
theorem a_nonnegative (row cycle : Fin genus) : 0 ≤ bounds.a row cycle :=
  bounds.namedMatrixBounds.a_nonnegative row cycle

/-- Every retained B-period center bound is nonnegative. -/
theorem b_nonnegative (row cycle : Fin genus) : 0 ≤ bounds.b row cycle :=
  bounds.namedMatrixBounds.b_nonnegative row cycle

/-- The cached aggregate period bound is nonnegative. -/
theorem magnitude_nonnegative : 0 ≤ bounds.magnitude :=
  bounds.namedMatrixBounds.magnitude_nonnegative

open Purelib.Data

/-- Every actual A-period sample has quadrance at most the cached aggregate bound. -/
theorem a_bounded (stage : Nat) (row cycle : Fin genus) :
    Gaussian.Norm.Basic.normSq (sampledMatrix data.aMatrix stage row cycle) ≤ bounds.magnitude :=
  bounds.namedMatrixBounds.a_bounded stage row cycle

/-- Every actual B-period sample has quadrance at most the cached aggregate bound. -/
theorem b_bounded (stage : Nat) (row cycle : Fin genus) :
    Gaussian.Norm.Basic.normSq (sampledMatrix data.bMatrix stage row cycle) ≤ bounds.magnitude :=
  bounds.namedMatrixBounds.b_bounded stage row cycle

end PeriodSampleBounds
end Purelib.Curves.Hyperelliptic.Periods
