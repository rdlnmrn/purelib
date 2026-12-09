module

public import Purelib.Curves.Superelliptic.Charts.Linear.Sphere.Contacts
public import Purelib.Curves.Superelliptic.Charts.Linear.Sphere.Manifold
import Purelib.Geometry.Rational.Box.Square.Sphere
import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Topology.Surface.Triangulation.Preparation

/-! # Geometric readings at the manifold mates of the linear chart sphere -/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.LinearCharts

open Purelib.Geometry.Rational.Box.Square
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} [Curve.Bounds curve] {degree : curve.polynomial.natDegree = 1}
  {saved : LinearCharts curve degree}

/-- The actual manifold mate of a supplied signed side is its other saved contact occurrence.

The finite contact decoder preserves the supplied face and side. The
incidence proof then uses the same original indexed bank of the saved charts.
-/
theorem prepareTopology_mate_at (saved : LinearCharts curve degree) (occurrence : Fin 6 × Fin 3) :
    let route := Sphere.sidePair occurrence
    saved.prepareTopology.2.property.incidence.mate (saved.chartCorner occurrence) =
      some (saved.chartCorner (Sphere.pairOccurrence route.1 (!route.2))) := by
  let route := Sphere.sidePair occurrence
  have source : Sphere.pairOccurrence route.1 route.2 = occurrence :=
    Sphere.pairOccurrence_sidePair occurrence.1 occurrence.2
  exact (congrArg (fun side : Fin 6 × Fin 3 =>
    saved.prepareTopology.2.property.incidence.mate (saved.chartCorner side)) source).symm.trans
      (saved.prepareTopology_pair_mate route.1 route.2)

/-- The opposite occurrence uses the reversed local clock of the actual supplied side. -/
theorem mateClocks_eq (occurrence : Fin 6 × Fin 3) (time : UnitParameter) :
    let route := Sphere.sidePair occurrence
    let pairedTime := if route.2 then reverseTime time else time
    pairClocks route.1 (!route.2) pairedTime =
      sideClocks (Sphere.pairOccurrence route.1 (!route.2)).2 (reverseTime time) := by
  let route := Sphere.sidePair occurrence
  let pairedTime := if route.2 then reverseTime time else time
  have opposite (reversed : Bool) :
      (if !reversed then reverseTime (if reversed then reverseTime time else time)
        else if reversed then reverseTime time else time) = reverseTime time := by
    cases reversed <;> rfl
  exact (pairClocks_eq route.1 (!route.2) pairedTime).trans
    (congrArg (sideClocks (Sphere.pairOccurrence route.1 (!route.2)).2) (opposite route.2))

/-- Prepare the original contact from any signed side at its supplied local clock.

The contact router converts the local clock to the paired clock once.
The result keeps both native face queries and the comparison of those
same values supplied by the original contact constructor.
-/
def prepareSideContact (saved : LinearCharts curve degree)
    (occurrence : Fin 6 × Fin 3) (time : UnitParameter) :
    let route := Sphere.sidePair occurrence
    let pairedTime := if route.2 then reverseTime time else time
    (queries : saved.PairQueries route.1 pairedTime) × PairComparison route.1 pairedTime queries :=
  let route := Sphere.sidePair occurrence
  let pairedTime := if route.2 then reverseTime time else time
  saved.prepareContact route.1 pairedTime

namespace PairQueries

/-- Read one actual face query in an already retained paired contact. -/
private def read (pair : Sphere.SidePair) (time : UnitParameter) (queries : saved.PairQueries pair time) :
    (reversed : Bool) → saved.FaceQuery (Sphere.pairOccurrence pair reversed).1
      (pairClocks pair reversed time).1 (pairClocks pair reversed time).2
  | false => queries.1
  | true => queries.2

/-- Read the original supplied face query at its unchanged signed local clock.

The face index and clock pair are transported through the two exact
router identities. The query is the field of the already prepared pair.
-/
def sideReading (occurrence : Fin 6 × Fin 3) (time : UnitParameter)
    (queries : let route := Sphere.sidePair occurrence
      saved.PairQueries route.1 (if route.2 then reverseTime time else time)) :
    saved.FaceQuery occurrence.1 (sideClocks occurrence.2 time).1 (sideClocks occurrence.2 time).2 := by
  let route := Sphere.sidePair occurrence
  let pairedTime := if route.2 then reverseTime time else time
  have face : (Sphere.pairOccurrence route.1 route.2).1 = occurrence.1 :=
    congrArg Prod.fst (Sphere.pairOccurrence_sidePair occurrence.1 occurrence.2)
  exact Eq.mp (congrArg₂ (fun (index : Fin 6) (clocks : UnitParameter × UnitParameter) =>
    saved.FaceQuery index clocks.1 clocks.2) face (sideClocks_covered occurrence time))
      (read route.1 pairedTime queries route.2)

/-- Read the other stored face query at the original manifold mate and reversed local clock. -/
def mateReading (occurrence : Fin 6 × Fin 3) (time : UnitParameter)
    (queries : let route := Sphere.sidePair occurrence
      saved.PairQueries route.1 (if route.2 then reverseTime time else time)) :
    let route := Sphere.sidePair occurrence
    let mate := Sphere.pairOccurrence route.1 (!route.2)
    let clocks := sideClocks mate.2 (reverseTime time)
    saved.FaceQuery mate.1 clocks.1 clocks.2 := by
  let route := Sphere.sidePair occurrence
  let pairedTime := if route.2 then reverseTime time else time
  let mate := Sphere.pairOccurrence route.1 (!route.2)
  exact Eq.mp (congrArg (fun clocks : UnitParameter × UnitParameter =>
    saved.FaceQuery mate.1 clocks.1 clocks.2) (mateClocks_eq occurrence time))
      (read route.1 pairedTime queries (!route.2))

end PairQueries

end Purelib.Curves.Superelliptic.Charts.Infinity.LinearCharts
