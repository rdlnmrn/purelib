module

public import Purelib.Examples.Geometry.Paraboloid.Triangle.Inverse
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Integration.Partition.Interval.Reading
import Purelib.Tactic.Ring

/-! # Exact source and target quarter readings on the original paraboloid graph cell -/

namespace Purelib.Examples.Geometry.Paraboloid.Triangle

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Surfaces
open Purelib.Geometry.Surfaces.Implicit
open Purelib.Geometry.Surfaces.Implicit.GaussMap
open GaussMap.Census (Named)
open Purelib.Geometry.Rational renaming Box → RayBox
open Purelib.Geometry.Rational.Box.CoordinateMap
open Purelib.Geometry.Rational.Box.Content (boxContent)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Integration.Partition renaming Interval → Cell
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

/-- Keep the complete one-leaf census of the actual original accepted interior name. -/
public abbrev interiorCensus (name : NamedPreimage interiorEquations interiorBox) :=
  Named.singleton (.inr name)

/-- The finite source census leaf index retains its unique original occurrence. -/
public abbrev interiorIndex : Fin (Box.Partition.leaf interiorBox).leaves.length :=
  ⟨0, Nat.zero_lt_succ _⟩

/-- The one source occurrence contains this exact retained original name. -/
public theorem interiorCensus_leaf (name : NamedPreimage interiorEquations interiorBox) :
    (interiorCensus name).leaf interiorIndex = .inr name :=
  Named.singleton_leaf (.inr name)

variable {name : NamedPreimage interiorEquations interiorBox}

/-- The source parent is the exact negative half-scale image of the retained projective target. -/
@[expose] public def sourceParent (continued : Named.Continuation (interiorCensus name)) : RayBox :=
  NegativeScale.box continued.target (1 / 2) (by decide +kernel)

/-- The original continued point projects to the actual graph parameter at its target query. -/
public theorem censusRead_projects (continued : Named.Continuation (interiorCensus name))
    (sameAttempt : name.attempt = interiorAttempt) {query : Point Rational}
    (member : continued.target.Contains ⟨query.x, query.y⟩) (request : Rational) :
    let sample := (continued.read member (interiorCensus_leaf name) request).val
    ⟨sample.t, sample.r⟩ = inverseParameter query := by
  let projection := fun value : Vector3 Rational => (⟨value.t, value.r⟩ : Point Rational)
  have read := congrArg (fun lifted => projection lifted.val)
    (continued.read_eq_sheet member (interiorCensus_leaf name) request)
  exact read.trans (continuedRead_projects sameAttempt (continued.sheet (interiorCensus_leaf name))
    (continued.sheet_contains (interiorCensus_leaf name) member) request)

/-- The real source rectangle stays on the original side of all three trim edges. -/
public theorem sourceParent_inside_trim (continued : Named.Continuation (interiorCensus name))
    (sameAttempt : name.attempt = interiorAttempt) {point : Canonical}
    (inside : (sourceParent continued).Contains point) :
    trim.Contains ⟨point.re, point.im⟩ := by
  let factor : Rational := 1 / 2
  have positive : 0 < factor := by decide +kernel
  let q := NegativeScale.point factor⁻¹ point
  have inverse := NegativeScale.point_inv factor positive point
  have target : continued.target.Contains q :=
    (NegativeScale.contains_iff continued.target factor positive q).mp (inverse.symm ▸ inside)
  let sample := continued.read (next := ⟨q.re, q.im⟩) target (interiorCensus_leaf name) (1 / 16)
  have coordinates := censusRead_projects continued sameAttempt (query := ⟨q.re, q.im⟩) target (1 / 16)
  have actual : (⟨sample.val.t, sample.val.r⟩ : Point Rational) = ⟨point.re, point.im⟩ :=
    coordinates.trans (congrArg (fun p : Canonical => (⟨p.re, p.im⟩ : Point Rational)) inverse)
  rw [← actual]
  apply (contains_iff _).mpr
  have x : (7 / 32 : Rational) ≤ sample.val.t ∧ sample.val.t ≤ 9 / 32 := sample.property 0
  have y : (7 / 32 : Rational) ≤ sample.val.r ∧ sample.val.r ≤ 9 / 32 := sample.property 1
  exact ⟨(by decide +kernel : (0 : Rational) ≤ 7 / 32).trans x.1,
    (by decide +kernel : (0 : Rational) ≤ 7 / 32).trans y.1,
    (Arithmetic.add_le_add_direct x.2 y.2).trans (by decide +kernel)⟩

namespace InverseTriangle

variable {continued : Named.Continuation (interiorCensus name)} {cell : RayBox} {upper : Bool} {request : Rational}

local notation "Triangle" => Named.TriangleRead continued (interiorCensus_leaf name) cell upper request

/-- The three actual inverse observations read the three exact original graph parameters. -/
public theorem projects (saved : Triangle) (sameAttempt : name.attempt = interiorAttempt) :
    let q := Named.cellTriangle cell upper
    (⟨saved.points.t.val.t, saved.points.t.val.r⟩ : Point Rational) = inverseParameter q.t ∧
      (⟨saved.points.r.val.t, saved.points.r.val.r⟩ : Point Rational) = inverseParameter q.r ∧
      (⟨saved.points.s.val.t, saved.points.s.val.r⟩ : Point Rational) = inverseParameter q.s := by
  have atVertex {query : Point Rational} (member : continued.target.Contains ⟨query.x, query.y⟩)
      (point : {value : Vector3 Rational //
        ((Box.Partition.leaf interiorBox).leaves.get interiorIndex).Contains (Implicit.spatialCoordinate value)})
      (observed : continued.IsPositiveIterate (interiorCensus_leaf name) member point) :
      (⟨point.val.t, point.val.r⟩ : Point Rational) = inverseParameter query := by
    obtain ⟨depth, actual⟩ := observed
    rw [actual]
    exact continuedIterate_projects sameAttempt (continued.sheet (interiorCensus_leaf name))
      (continued.sheet_contains (interiorCensus_leaf name) member) depth
  have vertices := Named.cellTriangle_inside cell upper
  exact ⟨atVertex (saved.fits.contains vertices.1) saved.points.t saved.iterates.1,
    atVertex (saved.fits.contains vertices.2.1) saved.points.r saved.iterates.2.1,
    atVertex (saved.fits.contains vertices.2.2) saved.points.s saved.iterates.2.2⟩

private theorem chord_eq {start finish : Vector3 Rational} {first last : Point Rational}
    (a : (⟨start.t, start.r⟩ : Point Rational) = inverseParameter first)
    (b : (⟨finish.t, finish.r⟩ : Point Rational) = inverseParameter last) :
    Named.horizontalChord start finish =
      ⟨(1 / 2) * (first.x - last.x), (1 / 2) * (first.y - last.y)⟩ := by
  have ax := congrArg Point.x a
  have ay := congrArg Point.y a
  have bx := congrArg Point.x b
  have by' := congrArg Point.y b
  change start.t = (1 / 2) * -first.x at ax
  change start.r = (1 / 2) * -first.y at ay
  change finish.t = (1 / 2) * -last.x at bx
  change finish.r = (1 / 2) * -last.y at by'
  apply Point.ext
  · change finish.t - start.t = _
    rw [ax, bx]
    ring1
  · change finish.r - start.r = _
    rw [ay, by']
    ring1

/-- Each original inverse half-cell has exact doubled source area one quarter of its target counterpart. -/
public theorem doubledArea_eq (saved : Triangle) (sameAttempt : name.attempt = interiorAttempt) :
    4 * saved.doubledSourceArea = boxContent cell := by
  let q := Named.cellTriangle cell upper
  have projection := projects saved sameAttempt
  have a := chord_eq projection.1 projection.2.1
  have b := chord_eq projection.1 projection.2.2
  rw [saved.doubledSourceArea_eq, a, b]
  calc
    _ = (4 * (1 / 2 : Rational) ^ 2) *
      chordDeterminant (Named.slopeChord q.t q.r) (Named.slopeChord q.t q.s) := by
        dsimp only [chordDeterminant, Named.slopeChord]
        ring1
    _ = _ := by
      rw [show (4 : Rational) * (1 / 2) ^ 2 = 1 by decide +kernel, Fraction.Field.one_mul]
      exact Named.cellTriangle_area cell upper

/-- The finite inverse anchor and the actual original chart lift have identical original curvature density. -/
public theorem anchorPeriod_eq_chart (saved : Triangle) (sameAttempt : name.attempt = interiorAttempt)
    (jet : PolynomialJet (continued.sheet (interiorCensus_leaf name)).derivatives) (time : Rational) :
    let parameter := inverseParameter (Named.cellTriangle cell upper).t
    let chartPoint := Implicit.spatialCoordinate (position parameter)
    Implicit.periodDensity saved.gradient (jet.hessian 2 (Implicit.spatialCoordinate saved.points.t.val)) time =
      Implicit.periodDensity (PolynomialJet.gradient (continued.sheet (interiorCensus_leaf name)).derivatives
        2 chartPoint) (jet.hessian 2 chartPoint) time := by
  let point := saved.points.t.val
  let p := inverseParameter (Named.cellTriangle cell upper).t
  have projected := (projects saved sameAttempt).1
  have x := congrArg Point.x projected
  have y := congrArg Point.y projected
  dsimp only
  rw [saved.gradient_eq, periodDensity_eq jet, periodDensity_eq jet, position_eq]
  change 4 * projectiveAreaSlice ⟨-2 * point.t, -2 * point.r⟩ time =
    4 * projectiveAreaSlice ⟨-2 * p.x, -2 * p.y⟩ time
  change point.t = p.x at x
  change point.r = p.y at y
  rw [x, y]

/-- The same actual original inverse samples give exactly the target quarter reading on this graph. -/
public theorem quarter_eq (saved : Triangle) (sameAttempt : name.attempt = interiorAttempt)
    (jet : PolynomialJet (continued.sheet (interiorCensus_leaf name)).derivatives)
    (grid : QuarterPeriod.Quadrature) :
    saved.sourceQuarter jet grid = Named.TriangleRead.targetQuarter cell upper grid := by
  let target := (Named.cellTriangle cell upper).t
  let p := inverseParameter target
  have direction : (⟨-2 * p.x, -2 * p.y⟩ : Point Rational) = target := by
    have unit : (2 : Rational) * (1 / 2) = 1 := by decide +kernel
    apply Point.ext
    · change -2 * ((1 / 2) * -target.x) = target.x
      rw [show (-2 : Rational) * ((1 / 2) * -target.x) = (2 * (1 / 2)) * target.x by ring1,
        unit, Fraction.Field.one_mul]
    · change -2 * ((1 / 2) * -target.y) = target.y
      rw [show (-2 : Rational) * ((1 / 2) * -target.y) = (2 * (1 / 2)) * target.y by ring1,
        unit, Fraction.Field.one_mul]
  rw [saved.sourceQuarter_eq, Named.TriangleRead.targetQuarter_eq]
  apply Cell.taggedReading_congr
  intro tag _
  rw [anchorPeriod_eq_chart saved sameAttempt jet, periodDensity_eq jet, position_eq]
  change saved.doubledSourceArea * (4 * projectiveAreaSlice ⟨-2 * p.x, -2 * p.y⟩ tag.start) =
    boxContent cell * projectiveAreaSlice target tag.start
  rw [direction]
  calc
    _ = (4 * saved.doubledSourceArea) * projectiveAreaSlice target tag.start := by ring1
    _ = _ := by rw [doubledArea_eq saved sameAttempt]

end InverseTriangle

end Purelib.Examples.Geometry.Paraboloid.Triangle
