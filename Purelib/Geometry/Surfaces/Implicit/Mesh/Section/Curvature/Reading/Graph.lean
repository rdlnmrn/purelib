module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Curvature.Reading
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.CurvatureObservation.GraphInspection
import Purelib.Algebra.FiniteSum.Fin.Balanced
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Data.Rat.Fraction.Field

/-! # Graph comparison of an original mesh's retained radial curvature reading -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CurvatureReading

open FaceLift.CurvatureObservation.Sample (GraphInspection)
open Purelib.Algebra.FiniteSum.Fin
open Purelib.Algebra.FiniteSum.Rational.Order.IndexedBudget (sumFin_le)
open Purelib.Data.Fin (Check)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {depth clock : Nat} {quarter : QuarterPeriod.Quadrature}

set_option genInjectivity false in
/-- The candidate and typed checked result at one unchanged original face, row and column. -/
public structure GraphEntry (reading : CurvatureReading prepared depth clock quarter)
    (face : Fin prepared.flat.faceCount) (row column : Fin (reading.faces.get face).2.cells.length) where
  /-- The candidate ambient chart box. -/
  graphBox : Box
  /-- The candidate normal coordinate axis. -/
  normal : Fin 3
  /-- The typed checked graph inspection result at that candidate chart. -/
  inspection : GraphInspection (((reading.faces.get face).2.samples.get row).get column) graphBox normal

/-- The original indexed inspection bank, with every chart, success and unresolved outcome retained. -/
public abbrev GraphAttempts (reading : CurvatureReading prepared depth clock quarter) :=
  DependentVector (fun face : Fin prepared.flat.faceCount =>
    DependentVector (fun row : Fin (reading.faces.get face).2.cells.length =>
      DependentVector (fun column : Fin (reading.faces.get face).2.cells.length =>
        reading.GraphEntry face row column)))

namespace GraphAttempts

variable {reading : CurvatureReading prepared depth clock quarter}

/-- Read a typed outcome on the original face and radial grid. -/
public def atTag (attempts : reading.GraphAttempts) (face : Fin prepared.flat.faceCount)
    (row column : Fin (reading.faces.get face).2.cells.length) : reading.GraphEntry face row column :=
  ((attempts.get face).get row).get column

/-- The typed outcome reads the exact retained original face, row and column. -/
public theorem atTag_eq (attempts : reading.GraphAttempts) (face : Fin prepared.flat.faceCount)
    (row column : Fin (reading.faces.get face).2.cells.length) :
    attempts.atTag face row column = ((attempts.get face).get row).get column :=
  (rfl)

/-- Every original retained tag has an admitted graph and a signed comparison receipt. -/
@[expose] public def Accepted (attempts : reading.GraphAttempts) : Prop :=
  ∀ face row column, (attempts.atTag face row column).inspection.Accepted

end GraphAttempts

set_option genInjectivity false in
/-- The signed full-turn comparison retains its original mesh and all indexed graph receipts.

The reference total is the sum at the actual native radial tags, with
their native weights and signed graph Jacobians. The allowance pays the
native total against that reference.
-/
public structure GraphComparison (reading : CurvatureReading prepared depth clock quarter)
    (attempts : reading.GraphAttempts) where
  /-- Every exact original tag has a certified chart reference. -/
  accepted : attempts.Accepted
  /-- The signed graph pullback total on the whole original radial bank. -/
  value : Rational
  /-- The reference total folds the retained signed graph contributions in the original order. -/
  value_eq : value = sumFin (fun face : Fin prepared.flat.faceCount =>
    sumFin (fun row : Fin (reading.faces.get face).2.cells.length =>
      sumFin (fun column : Fin (reading.faces.get face).2.cells.length =>
        ((attempts.atTag face row column).inspection.reference (accepted face row column)).value)))
  /-- The full-turn allowance sums the actual local calibration charges. -/
  allowance : Rational
  /-- The allowance uses exactly the bounds on the compared original terms. -/
  allowance_eq : allowance = sumFin (fun face : Fin prepared.flat.faceCount =>
    sumFin (fun row : Fin (reading.faces.get face).2.cells.length =>
      sumFin (fun column : Fin (reading.faces.get face).2.cells.length =>
        ((attempts.atTag face row column).inspection.reference (accepted face row column)).allowance)))
  /-- The retained allowance bounds the actual difference of the two signed totals. -/
  paid : Fraction.abs (reading.value - value) ≤ allowance

/-- Distribute the common original normalization across any one finite index. -/
private theorem sumFin_div {size : Nat} (values : Fin size → Rational) (denominator : Rational) :
    sumFin (fun index => values index / denominator) = sumFin values / denominator :=
  (sumFin_congr (fun index => Fraction.Field.div_eq_mul_inv_direct (values index) denominator)).trans
    ((sumFin_mul_right values denominator⁻¹).trans (Fraction.Field.div_eq_mul_inv_direct _ _).symm)

/-- Add absolute allowances for the same original indexed differences. -/
private theorem sumFin_gap_le {size : Nat} {first last paid : Fin size → Rational}
    (localBounds : ∀ index, Fraction.abs (first index - last index) ≤ paid index) :
    Fraction.abs (sumFin first - sumFin last) ≤ sumFin paid := by
  rw [← sumFin_sub]
  apply Basic.max_le
  · exact sumFin_le (fun index => (Basic.le_max_left _ _).trans (localBounds index))
  · rw [← sumFin_neg]
    exact sumFin_le (fun index => (Basic.le_max_right _ _).trans (localBounds index))

/-- Fold the checked graph receipts over the original signed native reading. -/
public def GraphComparison.ofAccepted {reading : CurvatureReading prepared depth clock quarter}
    (attempts : reading.GraphAttempts) (accepted : attempts.Accepted) : GraphComparison reading attempts := by
  let size (face : Fin prepared.flat.faceCount) := (reading.faces.get face).2.cells.length
  let saved (face : Fin prepared.flat.faceCount) (row column : Fin (size face)) :=
    (attempts.atTag face row column).inspection.reference (accepted face row column)
  let graph (face : Fin prepared.flat.faceCount) (row column : Fin (size face)) := (saved face row column).value
  let fee (face : Fin prepared.flat.faceCount) (row column : Fin (size face)) := (saved face row column).allowance
  let value := sumFinBalanced (fun face => sumFinBalanced (fun row => sumFinBalanced (graph face row)))
  let allowance := sumFinBalanced (fun face => sumFinBalanced (fun row => sumFinBalanced (fee face row)))
  have balance (values : (face : Fin prepared.flat.faceCount) → Fin (size face) → Fin (size face) → Rational) :
      sumFinBalanced (fun face => sumFinBalanced (fun row => sumFinBalanced (values face row))) =
        sumFin (fun face => sumFin (fun row => sumFin (values face row))) := by
    rw [sumFinBalanced_eq]
    apply sumFin_congr
    intro face
    rw [sumFinBalanced_eq]
    exact sumFin_congr (fun row => sumFinBalanced_eq (values face row))
  refine ⟨accepted, value, balance graph, allowance, balance fee, ?_⟩
  rw [show value = _ from balance graph, show allowance = _ from balance fee, reading.value_eq]
  apply sumFin_gap_le
  intro face
  let original := (reading.faces.get face).2
  let raw (row column : Fin (size face)) := ((original.samples.get row).get column).term
  have normalized :
      original.value = sumFin (fun row => sumFin (fun column => raw row column / quarter.fullTurnDenominator)) := by
    rw [original.value_eq, ← sumFin_div]
    exact sumFin_congr (fun row => (sumFin_div (raw row) quarter.fullTurnDenominator).symm)
  change Fraction.abs (original.value - sumFin (fun row => sumFin (graph face row))) ≤
    sumFin (fun row => sumFin (fee face row))
  rw [normalized]
  apply sumFin_gap_le
  intro row
  apply sumFin_gap_le
  exact fun column => (saved face row column).paid

set_option genInjectivity false in
/-- A graph pullback check keeps all original attempts and identifies any unresolved original tag. -/
public inductive GraphCheck (reading : CurvatureReading prepared depth clock quarter) where
  /-- The signed graph pullback and paid allowance cover every original retained tag. -/
  | certified (attempts : reading.GraphAttempts) (comparison : GraphComparison reading attempts)
  /-- A specific original face and radial tag still has an unresolved chart check. -/
  | unresolved (attempts : reading.GraphAttempts) (face : Fin prepared.flat.faceCount)
      (row column : Fin (reading.faces.get face).2.cells.length)
      (missing : ¬ (attempts.atTag face row column).inspection.Accepted)

/-- Pay the exact retained chart attempts or report the first unresolved original face and radial tag. -/
public def GraphAttempts.verify {reading : CurvatureReading prepared depth clock quarter}
    (attempts : reading.GraphAttempts) : GraphCheck reading :=
  match Check.check (fun face => ∀ row column, (attempts.atTag face row column).inspection.Accepted) with
  | .valid accepted => .certified attempts (.ofAccepted attempts accepted)
  | .invalid face failed =>
    match Check.check (fun row => ∀ column, (attempts.atTag face row column).inspection.Accepted) with
    | .valid accepted => False.elim (failed accepted)
    | .invalid row missing =>
      match Check.check (fun column => (attempts.atTag face row column).inspection.Accepted) with
      | .valid accepted => False.elim (missing accepted)
      | .invalid column rejected => .unresolved attempts face row column rejected

/-- Check proposed graph charts at every actual retained native radial observation.

Each proposal is computed from the original ambient crossing and
checked on the original polynomial. The native mesh, tags, crossings,
and period grid are reused. Missing chart evidence is reported at the
original face and tag without changing its source observation.
-/
public def inspectGraph (reading : CurvatureReading prepared depth clock quarter)
    (candidate : (Fin 3 → Rational) → Box × Fin 3) (parallel : Bool := false) : GraphCheck reading :=
  let attempts : reading.GraphAttempts := (curvatureFaces parallel fun face =>
    let original := (reading.faces.get face).2
    DependentVector.ofFn fun row => DependentVector.ofFn fun column =>
      let sample := (original.samples.get row).get column
      let chart := candidate sample.crossing.point
      ⟨chart.1, chart.2, sample.inspectGraph chart.1 chart.2⟩).val
  attempts.verify

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CurvatureReading
