module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Lift.Tangent
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Sampling
public import Purelib.Algebra.FiniteSum.Fin
public import Purelib.Geometry.Surfaces.Implicit.Curvature.Period.Transversal
public import Purelib.Geometry.Surfaces.Implicit.Jet.Polynomial
public import Purelib.Geometry.Surfaces.Implicit.Local
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Lift
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Curvature
public import Purelib.Geometry.Triangles.Radial
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod.Quadrature
import Purelib.Data.Rat.Fraction.Field
public import Purelib.Data.Vector.Dependent
import Purelib.Integration.Partition.Interval.Bisection
import Purelib.Tactic.Ring

/-! # Finite signed curvature on an original lifted section triangle

The two dyadic interval grids give actual radial-square midpoint tags.
Each tag retains the original reweighted face, an interior refinement
bracket and a compact curvature evaluator. The common quarter grid
normalizes the signed sum in full-turn units.
-/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_succ sumFin_congr)
open Purelib.Data.Fin (divNat)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Field (zero_mul_direct)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Triangles
open Purelib.Integration.Partition renaming Interval → Cell
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {index : Fin prepared.flat.faceCount} {weights : Fin 3 → Rational}

namespace CurvatureObservation

/-- Read the ordered barycentric weights of the original rational radial map. -/
public def radialWeights (point : Point Rational) : Fin 3 → Rational :=
  let values := Radial.weights point
  Fin.cases values.1 (Fin.cases values.2.1 (Fin.cases values.2.2 Fin.elim0))

/-- The finite coefficient family reads all three actual radial weights in their original order. -/
public theorem radialWeights_eq (point : Point Rational) :
    radialWeights point 0 = 1 - point.x ∧ radialWeights point 1 = point.x * (1 - point.y) ∧
      radialWeights point 2 = point.x * point.y := by
  unfold radialWeights
  rw [Radial.weights_factory]
  exact ⟨rfl, rfl, rfl⟩

/-- The original radial edge at scale zero has the same coefficient family at every chord time. -/
public theorem radialWeights_eq_of_zero (first last : Point Rational)
    (firstZero : first.x = 0) (lastZero : last.x = 0) :
    radialWeights first = radialWeights last := by
  have same : Radial.weights first = Radial.weights last := by
    rw [Radial.weights_factory, Radial.weights_factory, firstZero, lastZero]
    rw [zero_mul_direct, zero_mul_direct, zero_mul_direct, zero_mul_direct]
  let read (values : Rational × Rational × Rational) : Fin 3 → Rational :=
    Fin.cases values.1 (Fin.cases values.2.1 (Fin.cases values.2.2 Fin.elim0))
  exact congrArg read same

/-- Every square tag has nonnegative weights in the original convex triangle. -/
public theorem radialWeights_nonnegative (point : Point Rational)
    (scale : QuarterPeriod.span.Contains point.x) (chord : QuarterPeriod.span.Contains point.y) :
    ∀ slot, 0 ≤ radialWeights point slot :=
  let ordered := Radial.weights_nonnegative point scale.1 scale.2 chord.1 chord.2
  Fin.cases ordered.1 (Fin.cases ordered.2.1 (Fin.cases ordered.2.2 (fun impossible => Fin.elim0 impossible)))

/-- The three original radial weights still sum to one in their finite index order. -/
public theorem radialWeights_total (point : Point Rational) : sumFin (radialWeights point) = 1 := by
  repeat rw [sumFin_succ]
  let values := Radial.weights point
  change values.1 + (values.2.1 + (values.2.2 + 0)) = _
  calc
    _ = values.1 + values.2.1 + values.2.2 := by ring1
    _ = 1 := Radial.weights_normalized point

/-- The spatial tag uses the midpoints of its two exact original cells. -/
public def tag (scale chord : Cell) : Point Rational :=
  ⟨scale.midpoint, chord.midpoint⟩

/-- The radial tag reads the original midpoint on each of its two axes. -/
public theorem tag_eq (scale chord : Cell) :
    tag scale chord = ⟨scale.midpoint, chord.midpoint⟩ := (rfl)

/-- The original radial-square Jacobian contributes its scale at the retained midpoint. -/
public theorem tag_jacobian (scale chord : Cell) (expressions : Point.RationalMap.Expressions Radial.map) :
    expressions.determinant.eval (Point.environment (tag scale chord)) = (tag scale chord).x :=
  Radial.determinant expressions (tag scale chord)

variable {seed : FaceLift prepared index weights}
  {first : DerivativeRanges equation (input.partition.leaves.get (divNat seed.cell))}

set_option genInjectivity false in
/-- The original finite crossing and curvature caches at one retained square tag. -/
public structure Sample (seed : FaceLift prepared index weights)
    {first : DerivativeRanges equation (input.partition.leaves.get (divNat seed.cell))}
    (jet : PolynomialJet first) (quarter : QuarterPeriod.Quadrature) (extraDepth : Nat)
    (scale chord : Cell) where
  /-- The exact square midpoint coordinates of this original pair of cells. -/
  parameter : Point Rational
  /-- The cached parameter uses these same original two cells. -/
  parameter_eq : parameter = tag scale chord
  /-- The original triangle with exactly these three convex weights. -/
  lift : FaceLift prepared index (radialWeights parameter)
  /-- The cached lift is the original chart reweighted at this retained square parameter. -/
  chart_eq : ∃ (scaleInside : QuarterPeriod.span.Contains parameter.x)
    (chordInside : QuarterPeriod.span.Contains parameter.y),
    lift = seed.reweight (radialWeights parameter) (radialWeights_nonnegative parameter scaleInside chordInside)
      (radialWeights_total parameter)
  /-- The lift retains the same original cell as the face's derivative bank. -/
  cell_eq : lift.cell = seed.cell
  /-- The original finite refinement, with the requested extra depth beyond interior admission. -/
  crossing : lift.CrossingSample (lift.interiorDepth + extraDepth)
  /-- The computed compact period source shared by all original auxiliary tags. -/
  period : Rational → Rational
  /-- Every auxiliary reading is the sampled original transversal curvature density. -/
  period_eq : ∀ auxiliary,
    let time := crossing.bracket.interval.lower
    period auxiliary = Transversal.periodDensity (PolynomialJet.gradient first 2 crossing.point)
      lift.clockDirection (lift.chartTangent 0 time) (lift.chartTangent 1 time)
      (jet.hessian 2 crossing.point) auxiliary
  /-- The signed auxiliary sum at these same exact quarter tags. -/
  quarterRead : Rational
  /-- The cached signed sum folds the original auxiliary grid and retained compact period source. -/
  quarterRead_eq : quarterRead = Cell.taggedReading quarter.cells period

namespace Sample

/-- Compute one original lifted sample and reuse its existing period preparation. -/
private def build (seed : FaceLift prepared index weights)
    {first : DerivativeRanges equation (input.partition.leaves.get (divNat seed.cell))}
    (jet : PolynomialJet first) (quarter : QuarterPeriod.Quadrature) (extraDepth : Nat)
    (scale chord : Cell)
    (scaleInside : QuarterPeriod.span.Contains scale.midpoint)
    (chordInside : QuarterPeriod.span.Contains chord.midpoint) :
    Sample seed jet quarter extraDepth scale chord :=
  let parameter := tag scale chord
  let lift := seed.reweight (radialWeights parameter)
    (radialWeights_nonnegative parameter scaleInside chordInside) (radialWeights_total parameter)
  let baseDepth := lift.interiorDepth
  let depth := baseDepth + extraDepth
  let crossing := lift.crossingSample depth
  let saved := crossing.preparePeriodDensity jet (Nat.le_add_right baseDepth extraDepth)
  let reading := Cell.taggedReading quarter.cells saved.val
  ⟨parameter, rfl, lift, ⟨scaleInside, chordInside, rfl⟩, rfl, crossing, saved.val, saved.property, reading, rfl⟩

/-- Read a different auxiliary grid using the original retained spatial observation. -/
@[expose] public def withQuarter {jet : PolynomialJet first} {quarter : QuarterPeriod.Quadrature}
    {extraDepth : Nat} {scale chord : Cell} (sample : Sample seed jet quarter extraDepth scale chord)
    (next : QuarterPeriod.Quadrature) :
    Sample seed jet next extraDepth scale chord :=
  let reading := Cell.taggedReading next.cells sample.period
  ⟨sample.parameter, sample.parameter_eq, sample.lift, sample.chart_eq, sample.cell_eq, sample.crossing, sample.period,
    sample.period_eq, reading, rfl⟩

/-- The auxiliary re-read retains the original radial parameter. -/
public theorem withQuarter_parameter {jet : PolynomialJet first} {quarter : QuarterPeriod.Quadrature}
    {extraDepth : Nat} {scale chord : Cell} (sample : Sample seed jet quarter extraDepth scale chord)
    (next : QuarterPeriod.Quadrature) : (sample.withQuarter next).parameter = sample.parameter := (rfl)

/-- The auxiliary re-read uses the same retained signed density source. -/
public theorem withQuarter_period {jet : PolynomialJet first} {quarter : QuarterPeriod.Quadrature}
    {extraDepth : Nat} {scale chord : Cell} (sample : Sample seed jet quarter extraDepth scale chord)
    (next : QuarterPeriod.Quadrature) : (sample.withQuarter next).period = sample.period := (rfl)

/-- The signed spatial term uses the original box weight and the radial Jacobian. -/
public def term {jet : PolynomialJet first} {quarter : QuarterPeriod.Quadrature}
    {extraDepth : Nat} {scale chord : Cell}
    (sample : Sample seed jet quarter extraDepth scale chord) : Rational :=
  scale.signedLength * chord.signedLength * sample.parameter.x * sample.quarterRead

/-- The cached signed quarter read uses the original radial-weighted rectangle content. -/
public theorem term_factor {jet : PolynomialJet first} {quarter : QuarterPeriod.Quadrature}
    {extraDepth : Nat} {scale chord : Cell}
    (sample : Sample seed jet quarter extraDepth scale chord) :
    sample.term = scale.signedLength * chord.signedLength * sample.parameter.x * sample.quarterRead := (rfl)

/-- The spatial term reads the actual Jacobian and the actual signed quarter fold. -/
public theorem term_eq {jet : PolynomialJet first} {quarter : QuarterPeriod.Quadrature}
    {extraDepth : Nat} {scale chord : Cell}
    (sample : Sample seed jet quarter extraDepth scale chord)
    (expressions : Point.RationalMap.Expressions Radial.map) :
    sample.term = scale.signedLength * chord.signedLength *
      expressions.determinant.eval (Point.environment sample.parameter) *
        Cell.taggedReading quarter.cells sample.period := by
  unfold term
  rw [sample.parameter_eq, tag_jacobian, sample.quarterRead_eq]

end Sample

/-- The actual midpoint of any original dyadic cell lies in the unit parameter interval. -/
private theorem midpoint_inside (depth : Nat) (cell : Cell)
    (member : cell ∈ Cell.dyadic QuarterPeriod.span depth) : QuarterPeriod.span.Contains cell.midpoint := by
  have endpoints := Cell.dyadic_contained QuarterPeriod.span depth member
  have middle := cell.midpoint_bounds (Cell.dyadic_ordered QuarterPeriod.span depth cell member)
  exact ⟨endpoints.1.1.trans middle.1, middle.2.trans endpoints.2.2⟩

end CurvatureObservation

set_option genInjectivity false in
/-- A finite signed curvature observation of one original prepared face.

The same original face's derivative banks serve all retained spatial tags.
The signed result uses the requested spatial grid and auxiliary normalizer.
-/
public structure CurvatureObservation (seed : FaceLift prepared index weights) (spatialDepth extraDepth : Nat)
    (quarter : QuarterPeriod.Quadrature) where
  /-- The original leaf's first derivative bank. -/
  first : DerivativeRanges equation (input.partition.leaves.get (divNat seed.cell))
  /-- The cached Hessian polynomials of the same original leaf. -/
  jet : PolynomialJet first
  /-- The original dyadic unit interval cells used in both radial-square coordinates. -/
  cells : List Cell
  /-- The actual cells realize exactly the requested spatial depth. -/
  cells_eq : cells = Cell.dyadic QuarterPeriod.span spatialDepth
  /-- One materialized original sample at every original ordered pair of spatial indices. -/
  samples : DependentVector (fun row : Fin cells.length => DependentVector
    (fun column : Fin cells.length => CurvatureObservation.Sample seed jet quarter extraDepth
      (cells.get row) (cells.get column)))
  /-- The retained rational signed sum in full-turn units. -/
  value : Rational
  /-- The stored value uses the actual retained spatial terms and the common auxiliary denominator. -/
  value_eq : value = (sumFin (fun row : Fin cells.length =>
    sumFin (fun column : Fin cells.length => ((samples.get row).get column).term))) /
      quarter.fullTurnDenominator

/-- Observe the original triangle using the supplied cache for its exact original leaf. -/
public def observeCurvatureWith (seed : FaceLift prepared index weights)
    {first : DerivativeRanges equation (input.partition.leaves.get (divNat seed.cell))}
    (jet : PolynomialJet first) (spatialDepth extraDepth : Nat)
    (quarter : QuarterPeriod.Quadrature) : CurvatureObservation seed spatialDepth extraDepth quarter :=
  let cells := Cell.dyadic QuarterPeriod.span spatialDepth
  let samples := DependentVector.ofFn (fun row : Fin cells.length =>
    let scale := cells.get row
    let scaleInside := CurvatureObservation.midpoint_inside spatialDepth scale (List.getElem_mem row.isLt)
    DependentVector.ofFn (fun column : Fin cells.length =>
      let chord := cells.get column
      let chordInside := CurvatureObservation.midpoint_inside spatialDepth chord (List.getElem_mem column.isLt)
      CurvatureObservation.Sample.build seed jet quarter extraDepth scale chord scaleInside chordInside))
  let value := (sumFin (fun row : Fin cells.length =>
    let saved := samples.get row
    sumFin (fun column : Fin cells.length => (saved.get column).term))) / quarter.fullTurnDenominator
  ⟨first, jet, cells, rfl, samples, value, rfl⟩

/-- Reading back the derivative banks returns the original supplied cache. -/
public theorem observeCurvatureWith_jet (seed : FaceLift prepared index weights)
    {first : DerivativeRanges equation (input.partition.leaves.get (divNat seed.cell))}
    (jet : PolynomialJet first) (spatialDepth extraDepth : Nat) (quarter : QuarterPeriod.Quadrature) :
    let saved := seed.observeCurvatureWith jet spatialDepth extraDepth quarter
    (⟨saved.first, saved.jet⟩ : Σ first : DerivativeRanges equation
      (input.partition.leaves.get (divNat seed.cell)), PolynomialJet first) = ⟨first, jet⟩ := (rfl)

namespace CurvatureObservation

variable {seed : FaceLift prepared index weights} {quarter : QuarterPeriod.Quadrature} {extraDepth : Nat}

/-- Refine the auxiliary grid without recomputing the original spatial lift or derivative banks. -/
public def withQuarter {spatialDepth : Nat} (reading : CurvatureObservation seed spatialDepth extraDepth quarter)
    (next : QuarterPeriod.Quadrature) : CurvatureObservation seed spatialDepth extraDepth next :=
  let samples := reading.samples.map (fun _row entries _exact =>
    entries.map (fun _column sample _exact => sample.withQuarter next))
  let value := sumFin (fun row : Fin reading.cells.length =>
    let entries := samples.get row
    sumFin (fun column : Fin reading.cells.length => (entries.get column).term))
  ⟨reading.first, reading.jet, reading.cells, reading.cells_eq, samples, value / next.fullTurnDenominator, rfl⟩

/-- Re-reading the auxiliary times preserves the original spatial cells. -/
public theorem withQuarter_cells {spatialDepth : Nat}
    (reading : CurvatureObservation seed spatialDepth extraDepth quarter) (next : QuarterPeriod.Quadrature) :
    (reading.withQuarter next).cells = reading.cells := (rfl)

/-- The new auxiliary grid uses both retained derivative orders of the same original leaf. -/
public theorem withQuarter_jet {spatialDepth : Nat}
    (reading : CurvatureObservation seed spatialDepth extraDepth quarter) (next : QuarterPeriod.Quadrature) :
    let updated := reading.withQuarter next
    (⟨updated.first, updated.jet⟩ : Σ first : DerivativeRanges equation
      (input.partition.leaves.get (divNat seed.cell)), PolynomialJet first) = ⟨reading.first, reading.jet⟩ := (rfl)

/-- Read the updated sum by changing the quarter grid at each retained spatial tag. -/
public theorem withQuarter_value {spatialDepth : Nat}
    (reading : CurvatureObservation seed spatialDepth extraDepth quarter)
    (next : QuarterPeriod.Quadrature) :
    (reading.withQuarter next).value = (sumFin (fun row : Fin reading.cells.length =>
      sumFin (fun column : Fin reading.cells.length =>
        (((reading.samples.get row).get column).withQuarter next).term))) /
        next.fullTurnDenominator := by
  unfold withQuarter
  dsimp only
  apply congrArg (fun value => value / next.fullTurnDenominator)
  apply sumFin_congr
  intro row
  apply sumFin_congr
  intro column
  rw [DependentVector.map_get, DependentVector.map_get]

end CurvatureObservation

/-- Changing the quarter grid of a freshly observed face gives its direct signed reading.

The crossing bracket, derivative bank and compact period source at each
spatial tag are independent of the auxiliary grid.
-/
public theorem observeCurvatureWith_withQuarter_value (seed : FaceLift prepared index weights)
    {first : DerivativeRanges equation (input.partition.leaves.get (divNat seed.cell))}
    (jet : PolynomialJet first) (spatialDepth extraDepth : Nat)
    (quarter next : QuarterPeriod.Quadrature) :
    ((seed.observeCurvatureWith jet spatialDepth extraDepth quarter).withQuarter next).value =
      (seed.observeCurvatureWith jet spatialDepth extraDepth next).value := by
  unfold observeCurvatureWith CurvatureObservation.withQuarter
  dsimp only
  apply congrArg (fun value => value / next.fullTurnDenominator)
  apply sumFin_congr
  intro row
  rw [DependentVector.map_get, DependentVector.ofFn_get, DependentVector.ofFn_get]
  apply sumFin_congr
  intro column
  rw [DependentVector.map_get, DependentVector.ofFn_get, DependentVector.ofFn_get]
  rfl

/-- Construct the finite signed curvature observation on the exact original triangle of this lift. -/
public def observeCurvature (seed : FaceLift prepared index weights) (spatialDepth extraDepth : Nat)
    (quarter : QuarterPeriod.Quadrature) : CurvatureObservation seed spatialDepth extraDepth quarter :=
  let leaf := input.partition.leaves.get (divNat seed.cell)
  let first := DerivativeRanges.ofEquation equation leaf
  seed.observeCurvatureWith (PolynomialJet.ofRanges first) spatialDepth extraDepth quarter

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift
