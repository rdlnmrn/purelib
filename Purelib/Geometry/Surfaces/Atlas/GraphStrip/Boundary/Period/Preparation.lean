module

public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.Period
public import Purelib.Polynomial.Clearance.Pair.Basic
public import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
public import Purelib.Data.Vector.Dependent

/-! # Total graph-strip angular preparation from original certified positive clearances -/

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.Frame.Bank

open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Point (RationalMap environment)
open Purelib.Geometry.Plane.Metric (Field)
open Purelib.Geometry.Plane.Metric.Field (DeterminantFactor)
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Polynomial.Clearance.Pair.Basic (Certificate)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared.CoverSources.Chords
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond (Source)
open Purelib.RationalFunctions.Multivariate (RationalFunction)

variable {strip : GraphStrip} {metric : Field} {parameter : Rational} {density : RationalFunction 2}
variable {geometry : Boundary.Bank strip}
variable {sides : ∀ side : Index, Prepared (geometry.get side).differential.tangentCurve 0 1}
variable {corners : ∀ side : Index, Prepared (cornerCurve geometry side) 0 1}

/-- The original native ray, corner, and framed comparison banks are materialized once. -/
public abbrev DirectionScans (saved : Bank metric density geometry sides corners) (parameter : Rational) :=
  DependentVector (fun side => Comparison (sides side).edge parameter) ×
  DependentVector (fun side => Comparison (corners side).edge parameter) ×
  DependentVector (fun slot : Fin word.length => Comparison (saved.get (occurrence slot)).direction.edge parameter)

/-- Read the cached comparison at the original transformed side or corner. -/
public def DirectionScans.frameAt {saved : Bank metric density geometry sides corners}
    (scans : DirectionScans saved parameter) (item : Sum Index Index) :
    Comparison (saved.get item).direction.edge parameter :=
  let original := scans.2.2.get (ordinal item)
  original.cast (congrArg (fun value => (saved.get value).direction.edge) (occurrence_ordinal item))

section

attribute [local irreducible] Purelib.Polynomial.Dense.Basic.DensePolynomial.eval
  Purelib.Data.Rat.Fraction.mul Purelib.Data.Rat.Fraction.sub Purelib.Data.Rat.Fraction.add

set_option genInjectivity false in
/-- The native and framed scan banks retain the original curves, wraps, and calibrated angular source.

The original native side and corner comparisons and the independent target
comparisons keep their distinct exact polynomial edges. The angular bank
is indexed by those same framed scans and the caller's original period.
-/
public structure Angular (saved : Bank metric density geometry sides corners) (canonical : Source parameter)
    (period : CoherentNamed × GeometricApproximation) where
  /-- The original native side direction comparisons. -/
  nativeSides : ∀ side, Comparison (sides side).edge parameter
  /-- The original native corner direction comparisons. -/
  nativeCorners : ∀ side, Comparison (corners side).edge parameter
  /-- The framed side and corner direction comparisons. -/
  scans : ∀ item, Comparison (saved.get item).direction.edge parameter
  /-- The calibrated angular word preparation indexed by those framed scans. -/
  actual : WordInputs.Preparation (fun index => (saved.get (occurrence index)).direction)
    (fun index => scans (occurrence index)) canonical period
  /-- The prepared angular total compares to the caller's original period. -/
  full : NamedEquivalent actual.whole.value.name period.1.name

end

/-- Scan the original directions at positive certified squared floors.

The native side and framed word scans use the supplied certificates.
Native corners keep the construction from the two adjacent tangents.
-/
@[noinline] public def scanClearances (saved : Bank metric density geometry sides corners)
    (positive : 0 < parameter) (regular : strip.Regular) (proper : strip.horizontal.lower < strip.horizontal.upper)
    (expressions : RationalMap.Expressions strip.forward)
    (nativeClearance : ∀ side : Index,
      Certificate (sides side).edge.realPart (sides side).edge.imagPart
        (directionInterval (sides side).edge (Side.direction_proper (sides side))))
    (frameClearance : ∀ item : Sum Index Index,
      Certificate (saved.get item).direction.edge.realPart (saved.get item).direction.edge.imagPart
        (directionInterval (saved.get item).direction.edge (saved.get item).proper)) :
    DirectionScans saved parameter :=
  let native := DependentVector.ofFn fun side : Index =>
    Comparison.scan (sides side).edge positive (Side.direction_proper (sides side)) (nativeClearance side)
  let corners := DependentVector.ofFn fun side : Index =>
    cornerComparison (corners side) positive regular proper expressions
  let framed := DependentVector.ofFn fun slot : Fin word.length =>
    let item := occurrence slot
    Comparison.scan (saved.get item).direction.edge positive (saved.get item).proper (frameClearance item)
  ⟨native, corners, framed⟩

/-- The certified native and framed clearances make angular source preparation total.

The exact squared floors concern the original cleared directions on their
whole clocks. The existing scanner uses these floors to select a finite
resolution. Native corner clearance follows directly from adjacent
tangents. The metric floors pay the comparison of the two independent
original scan banks and the resulting angular period.
-/
@[noinline] public def angularOfClearances (saved : Bank metric density geometry sides corners)
    (factor : DeterminantFactor.On metric parameter density strip.Contains)
    (metricExpressions : Field.Expressions metric)
    (metricAdmitted : ∀ point, strip.Contains point → metric.Admitted point)
    (regular : strip.Regular) (proper : strip.horizontal.lower < strip.horizontal.upper)
    (expressions : RationalMap.Expressions strip.forward)
    (nativeClearance : ∀ side : Index,
      Certificate (sides side).edge.realPart (sides side).edge.imagPart
        (directionInterval (sides side).edge (Side.direction_proper (sides side))))
    (frameClearance : ∀ item : Sum Index Index,
      Certificate (saved.get item).direction.edge.realPart (saved.get item).direction.edge.imagPart
        (directionInterval (saved.get item).direction.edge (saved.get item).proper))
    (lowerA lowerD mixedSquared : Rational) (positiveA : 0 < lowerA) (positiveD : 0 < lowerD)
    (mixedNonnegative : 0 ≤ mixedSquared)
    (bounds : ∀ point, strip.Contains point →
      lowerA ≤ (metric.formAt point).matrix.a ∧ lowerD ≤ density.eval (environment point) ∧
        (metric.formAt point).matrix.b ^ 2 ≤ mixedSquared)
    (canonical : Source parameter) (heads : VectorData CoherentNamed 4)
    (headsOriginal : ∀ index, heads index = (canonical.programs index).output)
    (period : CoherentNamed × GeometricApproximation)
    (periodOriginal : period.1 = RefinementProgram.outputSum canonical.word)
    (periodGeometric : period.2 = RefinementProgram.geometricSum canonical.word) : Angular saved canonical period := by
  let positive := factor.parameter_positive
  let scans := saved.scanClearances positive regular proper expressions nativeClearance frameClearance
  let actual := saved.angular factor metricExpressions metricAdmitted regular proper expressions scans.1.get
    scans.2.1.get scans.frameAt positive lowerA lowerD mixedSquared positiveA positiveD mixedNonnegative
    bounds canonical heads headsOriginal period periodOriginal periodGeometric
  exact ⟨scans.1.get, scans.2.1.get, scans.frameAt, actual.1, actual.2⟩

end Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.Frame.Bank
