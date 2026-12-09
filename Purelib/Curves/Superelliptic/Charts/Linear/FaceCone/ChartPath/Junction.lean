module

public import Purelib.Curves.Superelliptic.Charts.Linear.FaceCone.ChartPath.Deformation
import Purelib.Curves.Superelliptic.Charts.Linear.Sphere.Contacts
import Purelib.Geometry.Rational.Box.Square.Sphere
import Purelib.Polynomial.Dense.Gaussian.Basic

/-!
# Compare both supplied face readings at a moving native contact

The actual end query of a path piece and the actual start query of its
successor are transported to the same original signed pair. The retained
contact comparison consumes those exact readings, including the inverse
image channels and the separate reciprocal apex branch.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.LinearCharts.ChartPath.Piece

open Purelib.Geometry.Rational.Box.Square
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} [Curve.Bounds curve] {degree : curve.polynomial.natDegree = 1}
  {first middle last : Contact}

/-- A face query at the original signed clocks of a common contact. -/
private abbrev ContactReading (saved : LinearCharts curve degree) (contact : Contact)
    (time : UnitParameter) (reversed : Bool) :=
  let clocks := pairClocks contact.1 reversed time
  saved.FaceQuery (Sphere.pairOccurrence contact.1 reversed).1 clocks.1 clocks.2

/-- Order two supplied endpoint queries by their actual positive and reversed occurrences. -/
private def orderReadings (saved : LinearCharts curve degree) (contact : Contact) (time : UnitParameter) :
    (reversed : Bool) → ContactReading saved contact time reversed →
      ContactReading saved contact time (!reversed) → saved.PairQueries contact.1 time
  | false, positive, negative => ⟨positive, negative⟩
  | true, negative, positive => ⟨positive, negative⟩

/-- Compare the actual, undeformed endpoint readings at the original opposite-face junction.

The supplied pieces' terminal and initial query programs are each read
once, at their original endpoint clocks. The signed order is recovered
before the original contact comparison consumes these same queries.
-/
def compareJoin (saved : LinearCharts curve degree) (before : Piece saved first middle)
    (after : Piece saved middle last) (opposite : after.entering = !before.leaving) :
    (queries : saved.PairQueries middle.1 middle.2) × PairComparison middle.1 middle.2 queries :=
  let Read := ContactReading saved middle middle.2
  let readingType := fun (face : Fin 6) (clocks : UnitParameter × UnitParameter) =>
    saved.FaceQuery face clocks.1 clocks.2
  let ending : Read before.leaving :=
    Eq.mp (congrArg₂ readingType before.leaving_face.symm before.clocks_one)
      (before.reading ⟨1, by decide, by decide⟩)
  let beginning : Read after.entering :=
    Eq.mp (congrArg₂ readingType after.entering_face.symm after.clocks_zero)
      (after.reading ⟨0, by decide, by decide⟩)
  let queries := orderReadings saved middle middle.2 before.leaving ending
    (Eq.mp (congrArg Read opposite) beginning)
  ⟨queries, PairQueries.compare middle.1 middle.2 queries⟩

/-- Compare the original channels on the two actual queries of an opposite-face junction.

The first and second path readings remain in their own face charts. Their
native sign determines their order in the comparison, independently of
which path direction arrived at the shared junction first.
-/
def compareDeformedJoin (saved : LinearCharts curve degree) (before : Piece saved first middle)
    (after : Piece saved middle last) (opposite : after.entering = !before.leaving) (scale : UnitParameter) :
    let time := ContactSlide.timeAt middle.2 scale
    (queries : saved.PairQueries middle.1 time) × PairComparison middle.1 time queries :=
  let time := ContactSlide.timeAt middle.2 scale
  let Read := ContactReading saved middle time
  let readingType := fun (face : Fin 6) (clocks : UnitParameter × UnitParameter) =>
    saved.FaceQuery face clocks.1 clocks.2
  let ending : Read before.leaving :=
    Eq.mp (congrArg₂ readingType before.leaving_face.symm (before.deformedClocks_last scale))
      (prepareDeformed saved before 2 scale ⟨1, by decide, by decide⟩)
  let beginning : Read after.entering :=
    Eq.mp (congrArg₂ readingType after.entering_face.symm (after.deformedClocks_first scale))
      (prepareDeformed saved after 0 scale ⟨0, by decide, by decide⟩)
  let queries := orderReadings saved middle time before.leaving ending
    (Eq.mp (congrArg Read opposite) beginning)
  ⟨queries, PairQueries.compare middle.1 time queries⟩

end Purelib.Curves.Superelliptic.Charts.Infinity.LinearCharts.ChartPath.Piece
