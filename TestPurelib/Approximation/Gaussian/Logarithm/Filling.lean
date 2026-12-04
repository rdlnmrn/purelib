module

import Purelib.RationalFunctions.Curve.Canonical.Circle.Logarithm.Period.Filling
import Purelib.Examples.RationalFunctions.CircleQuarterTurning
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Integration.Program.Gaussian.Triangulation
import Purelib.Integration.Program.Gaussian.Admission.Reversal
import Purelib.Integration.Program.Gaussian.Admission.Sum
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Riemann.Periods.PeriodMatrix
import Purelib.Integration.Path.Primitive
import Purelib.Integration.Program.Gaussian.Schedule
import Purelib.Data.List.Permutation
import Purelib.RationalFunctions.Curve.Cayley.Primitive
import Purelib.RationalFunctions.Curve.Logarithm.Product
import Purelib.RationalFunctions.Curve.Turning
import Purelib.Approximation.Gaussian.Logarithm.Chart.Primitive
import Purelib.Approximation.Gaussian.Logarithm.Chart.Product
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Exact
import Purelib.Approximation.Gaussian.Logarithm.Chart.Anchor.Unit
import Purelib.Topology.Surface.Triangulation.Quadrilateral
import Purelib.Geometry.Rational.Plane.Turn.Path.Filling
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Affine
import Purelib.Polynomial.Dense.Rational.Sign.Interval.Prepare
import Purelib.Polynomial.Dense.Rational.CauchyIndex.Events.Prepare
import Purelib.Data.Vector.Dependent
import Purelib.Data.Rat.Fraction.Literal
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-!
# Original common-chart source filling on a two-triangle disk

The original quadrilateral disk has six separate oriented source slots.
Two further actual source occurrences traverse the upper outer path in
the opposite direction. All eight physical curves are the genuine Cayley
images of their retained reduced-coordinate polynomials, with original
quotient derivative caches and full-cell source admissions. Finite FTC
and the original incidence derive equality of the two outer source paths.

The facewise client refines the second face's source depth by one while
retaining all original geometry, endpoint outputs and scan caches. Its
opposite diagonal samples are unequal at depth zero. Actual whole-cell
admissions and reversed polynomial FTC derive their operational cancellation
before the original incidence identifies the two outer source words.
-/

namespace TestPurelib.Approximation.Gaussian.Logarithm.Filling

open Purelib
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction
open Purelib.Data.Rat.Fraction.Literal (rationalLiteral)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Logarithm
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Riemann.Periods
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation
open Purelib.Integration.Polynomial.Gaussian.Cell
open Purelib.Integration.Path.Primitive
open Purelib.Integration.Program.Gaussian
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Algebra.FiniteSum.Fin
open Purelib.RationalFunctions.Curve
open Purelib.RationalFunctions.Curve.RationalCurve
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Polynomial.Dense.Rational.CauchyIndex.Events
open Purelib.Polynomial.Dense.Rational.Sign.Interval.Basic renaming Certificate → StrictSign
open Purelib.Data.Rat (Interval)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Path.Winding (Comparison Resolution)
open Path.Winding (Reversal)

/-- Four genuine reduced vertices use the original diagonal zero-to-one incidence. -/
private def reducedVertex (index : Fin 4) : Canonical :=
  if index.val = 0 then 0 else if index.val = 1 then ⟨1 / 8, 1 / 8⟩
  else if index.val = 2 then ⟨0, 1 / 8⟩ else ⟨1 / 8, 0⟩

/-- The actual physical vertex is its original inverse Cayley fraction. -/
private def vertex (index : Fin 4) : Canonical := (1 + reducedVertex index) / (1 - reducedVertex index)

/-- All four actual physical-plus-one denominators have a fixed original positive lower bound. -/
private theorem denominator_lower : ∀ index : Fin 4,
    (1 : Rational) ≤ Norm.Basic.normSq (1 * vertex index + 1) := by decide

/-- The four actual unit-chart reduced arguments lie in the original guarded local source disk. -/
private theorem reduced_bound : ∀ index : Fin 4,
    Norm.Basic.normSq ((1 * vertex index - 1) / (1 * vertex index + 1)) ≤ 1 / 9 := by decide

/-- Adopt an actual unit-factor chart at the same physical vertex and its original zero correction. -/
private def chart (index : Fin 4) : Chart (Name.Basic.Named.exact (vertex index)) :=
  Chart.ofBounds (Name.Basic.Named.exact (vertex index)) 1 1 (by decide)
    (by
      intro state source possible
      change source = vertex index at possible
      cases possible
      exact denominator_lower index)
    (by
      intro numerator denominator first last
      change numerator = vertex index at first
      change denominator = vertex index at last
      cases first
      cases last
      exact reduced_bound index)
    (Name.Basic.Named.exact 0)

/-- Store the four supplied original anchored charts once in their original dependent-vector owner. -/
private def charts := DependentVector.ofFn fun index : Fin 4 =>
  Chart.Anchor.Unit.ofChart (CoherentNamed.Coherence.exact (vertex index)) (chart index) rfl rfl

/-- Cache the four actual original anchored outputs outside the source-stage producers. -/
private def outputs : VectorData CoherentNamed 4 := vectorOfFn fun index => (charts.get index).output

/-- The original output bank reads the same retained anchored output at each physical vertex. -/
private theorem output_readback (index : Fin 4) : outputs index = (charts.get index).output :=
  vectorOfFn_apply _ _

/-- Read the actual original chart's reduced argument, preserving its original guard. -/
private def reduced (index : Fin 4) := Chart.Exact.Reconstruction.exactReducedValue
  (vertex index) (charts.get index).chart

/-- The original chart's actual reduced coordinate is the displayed reduced vertex. -/
private theorem reduced_readback (index : Fin 4) : reduced index = reducedVertex index := by
  unfold reduced
  rewrite [charts, DependentVector.ofFn_get]
  change (1 * vertex index - 1) / (1 * vertex index + 1) = reducedVertex index
  exact (by decide : ∀ index : Fin 4,
    (1 * vertex index - 1) / (1 * vertex index + 1) = reducedVertex index) index

/-- Both extra upper occurrences retain their actual original edge orientation. -/
private def occurrence (index : Fin 8) : Stokes.OrientedEdge 4 :=
  if bound : index.val < 6 then (Slot.ofCode Quadrilateral.disk ⟨index.val, bound⟩).edge
  else if index.val = 6 then ⟨0, 2⟩ else ⟨2, 1⟩

/-- The first six actual occurrences are exactly the original bounded slot bank. -/
private theorem occurrence_slot (index : Fin 6) :
    occurrence ⟨index.val, by omega0⟩ = (Slot.ofCode Quadrilateral.disk index).edge := by
  dsimp only [occurrence]
  rewrite [dite_eq_left index.isLt]
  rfl

/-- Retain one actual original affine coordinate cache for each distinct source occurrence. -/
private def coordinates := DependentVector.ofFn fun index : Fin 8 =>
  Spatial.Coordinate.build (reduced (occurrence index).start) (reduced (occurrence index).finish)

/-- Store each original reduced endpoint value once, with its original chart-index provenance. -/
private def reducedInputs := DependentVector.ofFn fun index : Fin 4 =>
  (⟨reduced index, rfl⟩ : { value : Canonical // value = reduced index })

/-- Adopt an already constructed source stage through its actual cached endpoint equations. -/
private def adoptStage {first last : Canonical}
    (firstInput : { value : Canonical // value = first }) (lastInput : { value : Canonical // value = last })
    (coordinate : Spatial.Coordinate first last) (depth : Nat)
    (stage : Local.Primitive.Stage
      (firstInput.property.symm ▸ lastInput.property.symm ▸ coordinate) depth) :
    Local.Primitive.Stage coordinate depth := by
  rcases firstInput with ⟨firstInput, first_eq⟩
  rcases lastInput with ⟨lastInput, last_eq⟩
  cases first_eq
  cases last_eq
  exact stage

/-- Build from the actual cached values before applying their proof-only original-index adoption. -/
private def cachedStage {first last : Canonical}
    (firstInput : { value : Canonical // value = first }) (lastInput : { value : Canonical // value = last })
    (coordinate : Spatial.Coordinate first last) (depth : Nat) : Local.Primitive.Stage coordinate depth :=
  adoptStage firstInput lastInput coordinate depth
    (Local.Primitive.Stage.build (firstInput.property.symm ▸ lastInput.property.symm ▸ coordinate) depth)

/-- Each source-stage request reads the same retained endpoint values and original coordinate cache. -/
private def stages := DependentVector.ofFn fun index : Fin 8 =>
  cachedStage (reducedInputs.get (occurrence index).start) (reducedInputs.get (occurrence index).finish)
    (coordinates.get index)

/-- The original four chart corrections are literally the same original exact-zero name. -/
private theorem correction_eq (first last : Fin 4) :
    (charts.get first).chart.correction = (charts.get last).chart.correction := by
  rewrite [charts, DependentVector.ofFn_get, DependentVector.ofFn_get]
  rfl

/-- Store every original primitive edge between the same supplied anchored output caches. -/
private def edges := DependentVector.ofFn fun index : Fin 8 =>
  Chart.Primitive.edgeOfOutputs (vertex (occurrence index).start) (vertex (occurrence index).finish)
    (charts.get (occurrence index).start) (charts.get (occurrence index).finish)
    (outputs (occurrence index).start) (outputs (occurrence index).finish) (output_readback _) (output_readback _)
    (coordinates.get index) (stages.get index)
    (correction_eq _ _ ▸ Equivalence.NamedEquivalent.refl _)

/-- Materialize the actual ordered eight-program source bank by reading the retained original edges. -/
private def programs : VectorData RefinementProgram 8 := vectorOfFn fun index => (edges.get index).program

/-- Every program retains the supplied original source-stage cells, without replacement models. -/
private theorem program_model (index : Fin 8) (depth : Nat) :
    (programs index).model depth = ((stages.get index) depth).path := by
  rewrite (config := {transparency := .default})
    [programs, vectorOfFn_apply, edges, DependentVector.ofFn_get,
    Chart.Primitive.edgeOfOutputs_program]
  rfl

/-- Actual finite FTC reads the original common primitive at each occurrence's original vertices. -/
private theorem program_sample (index : Fin 8) (depth : Nat) :
    ((programs index).model depth).integralSample =
      Local.Horner.Sample.sample (reduced (occurrence index).finish) depth -
        Local.Horner.Sample.sample (reduced (occurrence index).start) depth := by
  rewrite [program_model]
  exact ((stages.get index) depth).path_integralSample

/-- The original six-slot source bank adopts the first six unchanged original program occurrences. -/
private def slotPrograms : Triangulation.Programs Quadrilateral.disk :=
  vectorOfFn fun index : Fin 6 => programs ⟨index.val, by omega0⟩

/-- The source-stage endpoint readbacks use the actual original slot and vertex parents. -/
private theorem slot_samples : Triangulation.PrimitiveSamples slotPrograms
    (fun depth vertex => Local.Horner.Sample.sample (reduced vertex) depth) := by
  intro slot depth
  dsimp only [Triangulation.program, slotPrograms]
  rewrite (config := {transparency := .default})
    [vectorOfFn_apply, program_sample, occurrence_slot, Slot.ofCode_code]
  rfl

/-- Each original face has operationally zero boundary from its actual common finite primitive. -/
theorem face_samples_zero (face : Fin 2) (depth : Nat) :
    ((Triangulation.program slotPrograms
      (Quadrilateral.surface.incidence.slot ⟨face, 0⟩)).model depth).integralSample +
    ((Triangulation.program slotPrograms
      (Quadrilateral.surface.incidence.slot ⟨face, 1⟩)).model depth).integralSample +
    ((Triangulation.program slotPrograms
      (Quadrilateral.surface.incidence.slot ⟨face, 2⟩)).model depth).integralSample = 0 :=
  Triangulation.face_samples_zero Quadrilateral.surface.incidence
    slotPrograms _ slot_samples face depth

/-- The independently retained diagonal programs cancel by actual finite FTC, without literal program equality. -/
theorem diagonal_samples_zero (depth : Nat) :
    ((programs 4).model depth).integralSample + ((programs 5).model depth).integralSample = 0 :=
  Triangulation.opposite_samples_zero slotPrograms _ slot_samples
    ⟨0, by decide⟩ depth

/-- Original finite incidence derives operational zero for the actual four retained outer source programs. -/
def outer_source_zero := Triangulation.boundary_output_zero
  Quadrilateral.surface.incidence slotPrograms _ slot_samples

/-- Retain the original lower physical source word from vertex zero through three to one. -/
private def lowerPath : PrimitivePath (outputs 0) (outputs 1) :=
  .cons (edges.get 2) (.cons (edges.get 3) (.nil _))

/-- Retain a separate original upper source word with its own reversed boundary occurrences. -/
private def upperPath : PrimitivePath (outputs 0) (outputs 1) :=
  .cons (edges.get 6) (.cons (edges.get 7) (.nil _))

/-- The actual lower source word retains its two original ordered program occurrences. -/
private theorem lower_programs : lowerPath.programs = [programs 2, programs 3] := by
  rewrite [programs, vectorOfFn_apply, vectorOfFn_apply]
  rfl

/-- The actual upper source word retains its own separately produced reversed-edge programs. -/
private theorem upper_programs : upperPath.programs = [programs 6, programs 7] := by
  rewrite [programs, vectorOfFn_apply, vectorOfFn_apply]
  rfl

/-- The two actual upper reverse occurrences have opposite finite samples to their original outer slots. -/
private theorem upper_reverse_samples (depth : Nat) :
    ((programs 6).model depth).integralSample = -((programs 1).model depth).integralSample ∧
      ((programs 7).model depth).integralSample = -((programs 0).model depth).integralSample := by
  constructor
  · rewrite [program_sample, program_sample]
    change Local.Horner.Sample.sample (reduced 2) depth - Local.Horner.Sample.sample (reduced 0) depth =
      -(Local.Horner.Sample.sample (reduced 0) depth - Local.Horner.Sample.sample (reduced 2) depth)
    ring1
  · rewrite [program_sample, program_sample]
    change Local.Horner.Sample.sample (reduced 1) depth - Local.Horner.Sample.sample (reduced 2) depth =
      -(Local.Horner.Sample.sample (reduced 2) depth - Local.Horner.Sample.sample (reduced 1) depth)
    ring1

/-- The original incidence cancellation identifies both outer words' actual finite samples. -/
private theorem outer_samples (depth : Nat) :
    ((programs 2).model depth).integralSample + ((programs 3).model depth).integralSample =
      ((programs 6).model depth).integralSample + ((programs 7).model depth).integralSample := by
  have reading := Triangulation.boundary_samples_zero
    Quadrilateral.surface.incidence slotPrograms _ slot_samples depth
  change sumFin (fun index : Fin 4 =>
    ((Triangulation.program slotPrograms (Slot.boundary index)).model
      depth).integralSample) = 0 at reading
  rewrite [sumFin_succ, sumFin_succ, sumFin_succ, sumFin_succ] at reading
  change ((programs 0).model depth).integralSample + (((programs 1).model depth).integralSample +
    (((programs 2).model depth).integralSample + (((programs 3).model depth).integralSample + 0))) = 0 at reading
  rewrite [(upper_reverse_samples depth).1, (upper_reverse_samples depth).2]
  calc
    _ = (((programs 0).model depth).integralSample + (((programs 1).model depth).integralSample +
      (((programs 2).model depth).integralSample + (((programs 3).model depth).integralSample + 0)))) -
        ((programs 0).model depth).integralSample - ((programs 1).model depth).integralSample := by ring1
    _ = _ := by rewrite [reading]; ring1

/-- The two actual anchored outer source paths agree operationally by their original finite filling.

This comparison uses the actual ordered model banks and the incidence-derived
finite FTC sample equality. It does not use endpoint equality as a premise
assigning their integral values, or geometric winding as a source reading.
-/
def outer_paths_equal : Equivalence.NamedEquivalent lowerPath.integralSum.name upperPath.integralSum.name := by
  rewrite [lowerPath.integralSum_eq_outputSum, upperPath.integralSum_eq_outputSum, lower_programs, upper_programs]
  apply RefinementProgram.outputSum_equivalent_of_samples_eq
  intro depth
  change ((programs 2).model depth).integralSample + (((programs 3).model depth).integralSample + 0) =
    ((programs 6).model depth).integralSample + (((programs 7).model depth).integralSample + 0)
  exact (show _ = ((programs 2).model depth).integralSample +
    ((programs 3).model depth).integralSample by ring1).trans
      ((outer_samples depth).trans (by ring1))

/-- Retain each actual physical Cayley curve's original quotient differential once. -/
private def differentials := DependentVector.ofFn fun index : Fin 8 =>
  Differential.ofCurve (Cayley.curve (coordinates.get index).polynomial)

/-- The actual physical source curves meet the retained original anchored vertex points at both unit endpoints. -/
theorem physical_endpoints (index : Fin 8) :
    (Cayley.curve (coordinates.get index).polynomial).point 0 = vertex (occurrence index).start ∧
      (Cayley.curve (coordinates.get index).polynomial).point 1 = vertex (occurrence index).finish := by
  constructor
  · rewrite [Cayley.point, Cayley.Primitive.reduced_value, Geometry.Rational.Affine.line_zero, reduced_readback]
    rfl
  · rewrite [Cayley.point, Cayley.Primitive.reduced_value]
    have terminal : Geometry.Rational.Affine.line (reduced (occurrence index).start)
        (reduced (occurrence index).finish - reduced (occurrence index).start) 1 =
        reduced (occurrence index).finish := by
      change _ + (1 : Canonical) * (_ - _) = _
      ring1
    rewrite [terminal, reduced_readback]
    rfl

/-- Each source program pays the true whole-cell physical logarithmic differential with domain and zero exclusion. -/
theorem physical_admission (index : Fin 8) (depth : Nat) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    (Cayley.curve (coordinates.get index).polynomial).denominatorAt time ≠ 0 ∧
    (Cayley.curve (coordinates.get index).polynomial).point time ≠ 0 ∧
    ∀ cell ∈ ((programs index).model depth).cells,
      Norm.Basic.normSq (cell.displacement * Polynomial.Ascending.Gaussian.Evaluation.eval cell.polynomial
        (Cast.Path.ofCoordinate time) - (differentials.get index).tangent time /
          (Cayley.curve (coordinates.get index).polynomial).point time) ≤ cell.weightedAllowance :=
  Cayley.Primitive.program_admission (stages.get index) (programs index) (program_model index)
    (differentials.get index)
    (Chart.Exact.Reconstruction.exactReducedValue_disk _ _) (Chart.Exact.Reconstruction.exactReducedValue_disk _ _)
    depth time lower upper

/-- Both separately retained diagonal curves have the actual reversed physical parameter relation. -/
theorem diagonal_physical_reverse (time : Rational) :
    (Cayley.curve (coordinates.get 5).polynomial).point time =
      (Cayley.curve (coordinates.get 4).polynomial).point (1 - time) :=
  Cayley.Primitive.reverse_point _ _ time

/-- The two actual original diagonal coefficients have opposite signs after genuine parameter reversal. -/
theorem diagonal_coefficient_reverse (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (differentials.get 5).tangent time / (Cayley.curve (coordinates.get 5).polynomial).point time =
      -((differentials.get 4).tangent (1 - time) /
        (Cayley.curve (coordinates.get 4).polynomial).point (1 - time)) :=
  Cayley.Primitive.reverse_coefficient _ _ (differentials.get 4) (differentials.get 5)
    (Chart.Exact.Reconstruction.exactReducedValue_disk _ _) (Chart.Exact.Reconstruction.exactReducedValue_disk _ _)
    time lower upper

/-- Each turning preparation adopts the supplied original physical derivative cache. -/
private def prepared := DependentVector.ofFn fun index : Fin 8 =>
  Turning.Prepared.ofDifferential (differentials.get index) 0 1

/-- The six incidence slots use the first six occurrences of the complete preparation bank. -/
private def sourceIndex (index : Fin 6) : Fin 8 := ⟨index.val, by omega0⟩

/-- The six original incidence slots read their same actual denominator-cleared physical paths. -/
private def paths : Path.Filling.Paths Quadrilateral.disk := vectorOfFn fun index : Fin 6 =>
  (prepared.get (sourceIndex index)).edge

/-- Read the original physical path from its exact preparation entry. -/
private theorem path_eq_prepared (index : Fin 6) :
    paths index = (prepared.get (sourceIndex index)).edge :=
  vectorOfFn_apply _ index

/-- The indexed preparation owns the literal original quotient edge at its exact curve. -/
private theorem prepared_edge_original (index : Fin 8) :
    (prepared.get index).edge = RationalFunctions.Path.Polynomial.quotientEdge
      (Cayley.curve (coordinates.get index).polynomial).numerator
      (Cayley.curve (coordinates.get index).polynomial).denominator 0 1 0 1 :=
  (prepared.get index).edge_eq

/-- The original physical path is the cleared quotient of that preparation's retained curve. -/
private theorem path_eq_quotient (index : Fin 6) :
    paths index = RationalFunctions.Path.Polynomial.quotientEdge
      (Cayley.curve (coordinates.get (sourceIndex index)).polynomial).numerator
      (Cayley.curve (coordinates.get (sourceIndex index)).polynomial).denominator 0 1 0 1 :=
  (path_eq_prepared index).trans (prepared_edge_original (sourceIndex index))

/-- The actual original path endpoint fields retain their original unit parameters. -/
private theorem path_parameters (index : Fin 6) : (paths index).start = 0 ∧ (paths index).stop = 1 := by
  rewrite [path_eq_quotient index]
  exact ⟨rfl, rfl⟩

/-- Small exact coefficient readbacks keep kernel checks separate from the original chart-cache computations. -/
private def realCoefficients (index : Fin 6) : List Rational :=
  if index.val = 0 then
    [rationalLiteral (-1) 64 (by decide), rationalLiteral 1 32 (by decide), rationalLiteral 31 32 (by decide)]
  else if index.val = 1 then
    [rationalLiteral (-1) 64 (by decide), rationalLiteral 1 32 (by decide), rationalLiteral 63 64 (by decide)]
  else if index.val = 2 then [rationalLiteral (-1) 64 (by decide), 0, 1]
  else if index.val = 3 then [rationalLiteral (-1) 64 (by decide), 0, rationalLiteral 63 64 (by decide)]
  else if index.val = 4 then [rationalLiteral (-1) 32 (by decide), 0, 1] else
    [rationalLiteral (-1) 32 (by decide), rationalLiteral 1 16 (by decide), rationalLiteral 31 32 (by decide)]

/-- The actual original imaginary tables retain their exact constant, linear or zero coefficients. -/
private def imaginaryCoefficients (index : Fin 6) : List Rational :=
  if index.val = 0 then [rationalLiteral 1 4 (by decide)]
  else if index.val = 1 then [rationalLiteral (-1) 4 (by decide), rationalLiteral 1 4 (by decide)]
  else if index.val = 2 then []
  else if index.val = 5 then [rationalLiteral (-1) 4 (by decide), rationalLiteral 1 4 (by decide)]
  else [rationalLiteral 1 4 (by decide), 0]

/-- The source coordinate table is read from its actual original caches before closed coefficient checking. -/
private theorem coordinate_polynomial (index : Fin 8) :
    (coordinates.get index).polynomial =
      ⟨[reducedVertex (occurrence index).finish - reducedVertex (occurrence index).start,
        reducedVertex (occurrence index).start]⟩ := by
  rewrite [(coordinates.get index).polynomial_eq, (coordinates.get index).displacement_eq,
    reduced_readback, reduced_readback]
  rfl

/-- Every exact real coefficient table belongs to the original stored physical path. -/
private theorem real_coefficients : ∀ index : Fin 6,
    (paths index).realPart = ⟨realCoefficients index⟩ := by
  intro index
  rewrite [path_eq_quotient index]
  rewrite [coordinate_polynomial]
  refine Data.Fin.cases_induction ?_ (fun index => ?_) index
  · decide
  refine Data.Fin.cases_induction ?_ (fun index => ?_) index
  · decide
  refine Data.Fin.cases_induction ?_ (fun index => ?_) index
  · decide
  refine Data.Fin.cases_induction ?_ (fun index => ?_) index
  · decide
  refine Data.Fin.cases_induction ?_ (fun index => ?_) index
  · decide
  refine Data.Fin.cases_induction ?_ (fun index => Fin.elim0 index) index
  decide

/-- Every exact imaginary coefficient table belongs to the same original stored physical path. -/
private theorem imaginary_coefficients : ∀ index : Fin 6,
    (paths index).imagPart = ⟨imaginaryCoefficients index⟩ := by decide

/-- All retained physical-path scans concern their complete original unit interval. -/
private def interval : Interval.Bounds := ⟨0, 1, by decide⟩

/-- Retain one actual independent original scanner outcome for every distinct original slot occurrence. -/
private def attempts := DependentVector.ofFn fun index : Fin 6 =>
  Prepare.cauchyEventResolution? (paths index).realPart (paths index).imagPart interval

/-- Every supplied independent scan is certified successful on its own actual original input. -/
private theorem scan_success (index : Fin 6) : (attempts.get index).isSome = true := by
  rewrite [attempts, DependentVector.ofFn_get, real_coefficients, imaginary_coefficients]
  refine Data.Fin.cases_induction ?_ (fun index => ?_) index
  · decide
  refine Data.Fin.cases_induction ?_ (fun index => ?_) index
  · decide
  refine Data.Fin.cases_induction ?_ (fun index => ?_) index
  · decide
  refine Data.Fin.cases_induction ?_ (fun index => ?_) index
  · decide
  refine Data.Fin.cases_induction ?_ (fun index => ?_) index
  · decide
  refine Data.Fin.cases_induction ?_ (fun index => Fin.elim0 index) index
  decide

/-- Adopt the separately retained successful scanner caches without rescanning their original paths. -/
private def comparisons : Path.Filling.Comparisons paths 1 := DependentVector.ofFn fun index : Fin 6 =>
  Comparison.ofResolution (by decide) (path_parameters index).1.symm (path_parameters index).2.symm
    (.cell ((attempts.get index).get (scan_success index)))

/-- Retain each actual whole-edge real-coordinate certificate separately from the independent scan caches. -/
private def realAttempts := DependentVector.ofFn fun index : Fin 6 =>
  Purelib.Polynomial.Dense.Rational.Sign.Interval.Prepare.certificate? (paths index).realPart interval

/-- The actual original cleared physical paths stay strictly in the right coordinate half-plane. -/
private theorem real_success (index : Fin 6) : (realAttempts.get index).isSome = true := by
  rewrite [realAttempts, DependentVector.ofFn_get, real_coefficients]
  refine Data.Fin.cases_induction ?_ (fun index => ?_) index
  · decide
  refine Data.Fin.cases_induction ?_ (fun index => ?_) index
  · decide
  refine Data.Fin.cases_induction ?_ (fun index => ?_) index
  · decide
  refine Data.Fin.cases_induction ?_ (fun index => ?_) index
  · decide
  refine Data.Fin.cases_induction ?_ (fun index => ?_) index
  · decide
  refine Data.Fin.cases_induction ?_ (fun index => Fin.elim0 index) index
  decide

/-- The original complete-interval real certificate is adopted at the same original slot. -/
private def realCertificate (slot : Slot Quadrilateral.disk) :
    StrictSign (Path.Filling.path paths slot).realPart (Path.Filling.comparison comparisons slot).interval := by
  dsimp only [Path.Filling.comparison]
  rewrite (config := {transparency := .default}) [comparisons, DependentVector.ofFn_get]
  exact (realAttempts.get slot.code).get (real_success slot.code)

/-- The actual denominator-cleared vertex pair is read from the same original reduced vertex. -/
private def pairVertex (index : Fin 4) : Pair Rational 1 :=
  ⟨1 - Norm.Basic.normSq (reduced index), 2 * (reduced index).im⟩

/-- Retained original slot codes enumerate every actual bounded original slot. -/
private theorem slots_all {predicate : Slot Quadrilateral.disk → Prop}
    (all : ∀ index : Fin 6, predicate (Slot.ofCode Quadrilateral.disk index))
    (slot : Slot Quadrilateral.disk) : predicate slot := by
  have actual := all slot.code
  rewrite [Slot.ofCode_code] at actual
  exact actual

/-- All original physical paths retain their actual same-vertex denominator-cleared endpoint pairs. -/
private theorem path_endpoints : Path.Filling.Endpoints paths pairVertex := by
  apply slots_all
  exact (by decide : ∀ index : Fin 6,
    Path.value (Path.Filling.path paths (Slot.ofCode Quadrilateral.disk index)) 1
        (Path.Filling.path paths (Slot.ofCode Quadrilateral.disk index)).start =
      pairVertex (Slot.ofCode Quadrilateral.disk index).edge.start ∧
    Path.value (Path.Filling.path paths (Slot.ofCode Quadrilateral.disk index)) 1
        (Path.Filling.path paths (Slot.ofCode Quadrilateral.disk index)).stop =
      pairVertex (Slot.ofCode Quadrilateral.disk index).edge.finish)

/-- Every actual original cleared physical path retains the same original unit endpoints. -/
private theorem unit_parameters : Path.Filling.UnitParameters paths := by
  apply slots_all
  intro index
  dsimp only [Path.Filling.path]
  rewrite (config := {transparency := .default}) [Slot.code_ofCode Quadrilateral.disk index]
  exact path_parameters index

/-- Both actual original diagonal polynomial owners retain the genuine inverse affine parameter relation. -/
private theorem opposite_paths : Path.Filling.Opposite paths := by
  intro occurrence
  have value : occurrence.val = 0 := by
    have bounded := occurrence.isLt
    change occurrence.val < 1 at bounded
    exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ bounded)
  have singleton : occurrence = ⟨0, by decide⟩ := Fin.ext value
  cases singleton
  change paths (5 : Fin 6) = (paths (4 : Fin 6)).affine 1 (-1) 0 1
  have readings (index : Fin 6) :
      paths index = ⟨⟨realCoefficients index⟩, ⟨imaginaryCoefficients index⟩, 0, 1⟩ := by
    conv_lhs => change ⟨(paths index).realPart, (paths index).imagPart, (paths index).start, (paths index).stop⟩
    rewrite [real_coefficients index, imaginary_coefficients index,
      (path_parameters index).1, (path_parameters index).2]
    rfl
  rewrite [readings 5, readings 4]
  decide

/-- Both original faces use their supplied actual complete-edge real half-plane certificates. -/
private def certificates : Path.Filling.Certificates Quadrilateral.surface.incidence comparisons (fun _ => false) :=
  fun corner => realCertificate (Quadrilateral.surface.incidence.slot corner)

/-- Independent original physical boundary scans have zero crossings from their actual half-plane filling. -/
theorem original_crossings_zero : Path.Filling.boundaryCrossings comparisons = 0 :=
  Path.Filling.boundary_crossings_eq_zero Quadrilateral.surface.incidence comparisons path_endpoints
    unit_parameters opposite_paths (fun _ => false) certificates

/-- The actual original raw Cauchy-index readings vanish with the retained factor four and all endpoint phases. -/
theorem original_raw_zero :
    sumFin (fun index => (Path.Filling.path paths (.boundary index)).doubledWinding) = 0 :=
  Path.Filling.boundary_raw_eq_zero Quadrilateral.surface.incidence comparisons path_endpoints
    unit_parameters opposite_paths (fun _ => false) certificates

/-- The two separately retained upper physical paths have the actual reversed original polynomial parents. -/
private theorem upper_reverse_paths :
    (prepared.get 6).edge = (paths (1 : Fin 6)).affine 1 (-1) 0 1 ∧
      (prepared.get 7).edge = (paths (0 : Fin 6)).affine 1 (-1) 0 1 := by decide

/-- Retain both actual original scan outcomes for the separately stored forward upper source occurrences. -/
private def upperAttempts :=
  (Prepare.cauchyEventResolution? (prepared.get 6).edge.realPart (prepared.get 6).edge.imagPart interval,
    Prepare.cauchyEventResolution? (prepared.get 7).edge.realPart (prepared.get 7).edge.imagPart interval)

/-- Both independent upper scans succeed on their actual separately retained polynomial inputs. -/
private theorem upper_success : upperAttempts.1.isSome = true ∧ upperAttempts.2.isSome = true := by
  dsimp only [upperAttempts]
  rewrite [upper_reverse_paths.1, upper_reverse_paths.2]
  dsimp only [Polynomial.Dense.Rational.Pair.Path.Basic.PolynomialEdge.affine]
  rewrite [real_coefficients, real_coefficients, imaginary_coefficients, imaginary_coefficients]
  constructor <;> decide

/-- Adopt the first upper occurrence's actual independent successful scan. -/
private def upperFirst : Comparison (prepared.get 6).edge 1 :=
  Comparison.ofResolution (by decide) rfl rfl (.cell (upperAttempts.1.get upper_success.1))

/-- Adopt the second upper occurrence's actual independent successful scan. -/
private def upperLast : Comparison (prepared.get 7).edge 1 :=
  Comparison.ofResolution (by decide) rfl rfl (.cell (upperAttempts.2.get upper_success.2))

/-- Both additional independent upper scans retain the negative crossings of their reversed original boundary scans. -/
private theorem upper_crossings_readings :
    upperFirst.traversal.crossings = -(comparisons.get (1 : Fin 6)).traversal.crossings ∧
      upperLast.traversal.crossings = -(comparisons.get (0 : Fin 6)).traversal.crossings := by
  have first := (Reversal.ofComparison (comparisons.get (1 : Fin 6))).affine_crossings
    (upperFirst.cast upper_reverse_paths.1) (by decide : (-1 : Rational) ≠ 0)
    (by change 1 + (-1 : Rational) * 0 = (paths (1 : Fin 6)).stop; rewrite [(path_parameters 1).2]; decide)
    (by change 1 + (-1 : Rational) * 1 = (paths (1 : Fin 6)).start; rewrite [(path_parameters 1).1]; decide)
  have last := (Reversal.ofComparison (comparisons.get (0 : Fin 6))).affine_crossings
    (upperLast.cast upper_reverse_paths.2) (by decide : (-1 : Rational) ≠ 0)
    (by change 1 + (-1 : Rational) * 0 = (paths (0 : Fin 6)).stop; rewrite [(path_parameters 0).2]; decide)
    (by change 1 + (-1 : Rational) * 1 = (paths (0 : Fin 6)).start; rewrite [(path_parameters 0).1]; decide)
  rewrite (config := {transparency := .default}) [Comparison.cast_crossings] at first last
  exact ⟨first, last⟩

/-- The two original outer words have equal independently retained signed cut-crossing sums. -/
theorem original_outer_crossings_eq :
    (comparisons.get (2 : Fin 6)).traversal.crossings + (comparisons.get (3 : Fin 6)).traversal.crossings =
      upperFirst.traversal.crossings + upperLast.traversal.crossings := by
  have reading := original_crossings_zero
  change sumFin (fun index : Fin 4 =>
    (comparisons.get (Fin.castAdd 2 index)).traversal.crossings) = 0 at reading
  rewrite [sumFin_succ, sumFin_succ, sumFin_succ, sumFin_succ] at reading
  change (comparisons.get (0 : Fin 6)).traversal.crossings + ((comparisons.get (1 : Fin 6)).traversal.crossings +
    ((comparisons.get (2 : Fin 6)).traversal.crossings +
      ((comparisons.get (3 : Fin 6)).traversal.crossings + 0))) = 0 at reading
  rewrite [upper_crossings_readings.1, upper_crossings_readings.2]
  omega0

/-- Both separately stored upper original raw readings are the negatives of their actual reversed boundary readings. -/
private theorem upper_raw_readings :
    (prepared.get 6).edge.doubledWinding = -(paths (1 : Fin 6)).doubledWinding ∧
      (prepared.get 7).edge.doubledWinding = -(paths (0 : Fin 6)).doubledWinding := by
  have first := (Reversal.ofComparison (comparisons.get (1 : Fin 6))).affine_raw_eq
    (upperFirst.cast upper_reverse_paths.1) (by decide : (-1 : Rational) ≠ 0)
    (by change 1 + (-1 : Rational) * 0 = (paths (1 : Fin 6)).stop; rewrite [(path_parameters 1).2]; decide)
    (by change 1 + (-1 : Rational) * 1 = (paths (1 : Fin 6)).start; rewrite [(path_parameters 1).1]; decide)
  have last := (Reversal.ofComparison (comparisons.get (0 : Fin 6))).affine_raw_eq
    (upperLast.cast upper_reverse_paths.2) (by decide : (-1 : Rational) ≠ 0)
    (by change 1 + (-1 : Rational) * 0 = (paths (0 : Fin 6)).stop; rewrite [(path_parameters 0).2]; decide)
    (by change 1 + (-1 : Rational) * 1 = (paths (0 : Fin 6)).start; rewrite [(path_parameters 0).1]; decide)
  change ((paths (1 : Fin 6)).affine 1 (-1) 0 1).doubledWinding =
    (paths (1 : Fin 6)).reverse.doubledWinding at first
  change ((paths (0 : Fin 6)).affine 1 (-1) 0 1).doubledWinding =
    (paths (0 : Fin 6)).reverse.doubledWinding at last
  rewrite [← upper_reverse_paths.1] at first
  rewrite [← upper_reverse_paths.2] at last
  exact ⟨first.trans (paths (1 : Fin 6)).doubledWinding_reverse, last.trans (paths (0 : Fin 6)).doubledWinding_reverse⟩

/-- Both actual independently scanned outer words have equal raw readings from the same original finite filling. -/
theorem original_outer_raw_eq : (paths (2 : Fin 6)).doubledWinding + (paths (3 : Fin 6)).doubledWinding =
    (prepared.get 6).edge.doubledWinding + (prepared.get 7).edge.doubledWinding := by
  have reading := original_raw_zero
  change sumFin (fun index : Fin 4 => (paths (Fin.castAdd 2 index)).doubledWinding) = 0 at reading
  rewrite [sumFin_succ, sumFin_succ, sumFin_succ, sumFin_succ] at reading
  change (paths (0 : Fin 6)).doubledWinding + ((paths (1 : Fin 6)).doubledWinding +
    ((paths (2 : Fin 6)).doubledWinding + ((paths (3 : Fin 6)).doubledWinding + 0))) = 0 at reading
  rewrite [upper_raw_readings.1, upper_raw_readings.2]
  omega0

/-- The original quadrilateral independently retains its actual four outer and one paired diagonal cells. -/
example : Quadrilateral.disk.boundary.length = 4 ∧ Quadrilateral.disk.internalEdges.length = 1 :=
  Quadrilateral.cell_counts

namespace Facewise

open Purelib.Approximation.Gaussian.Logarithm.Chart.Exact
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum

/-- The retained physical quotient coefficient uses the same original coordinate and differential banks. -/
private def coefficient (index : Fin 8) (parameter : Rational) : Canonical :=
  (differentials.get index).tangent parameter / (Cayley.curve (coordinates.get index).polynomial).point parameter

/-- Every original source occurrence admits its actual physical coefficient on the complete unit interval. -/
private theorem admitted (index : Fin 8) : (programs index).Admits (coefficient index) := by
  apply RefinementProgram.Admits.ofCells
  · intro depth
    refine ⟨((stages.get index) depth).pullback.model, ?_⟩
    rewrite [program_model]
    rfl
  · intro depth parameter lower upper cell member
    exact (physical_admission index depth parameter lower upper).2.2 cell member

/-- Select the original program occurrence through its bounded original slot code. -/
private def sourceIndex (slot : Slot Quadrilateral.disk) : Fin 8 := ⟨slot.code.val, by
  have bound := slot.code.isLt
  change slot.code.val < 6 at bound
  omega0⟩

/-- Each face retains its own positive-stride source schedule, with offsets zero and one. -/
private def schedule (face : Fin 2) : Data.Nat.Schedule.PositiveStride := ⟨face.val, 0⟩

/-- Cache a genuine face-dependent refinement of each separately retained original source program. -/
private def refinedPrograms : Triangulation.Programs Quadrilateral.disk := vectorOfFn fun code =>
  let slot := Slot.ofCode Quadrilateral.disk code
  Schedule.reindexProgram (programs (sourceIndex slot)) (schedule (Quadrilateral.surface.incidence.corner slot).face)

/-- The original bounded slot reads its same cached refined program and retained face schedule. -/
private theorem refined_program (slot : Slot Quadrilateral.disk) :
    Triangulation.program refinedPrograms slot =
      Schedule.reindexProgram (programs (sourceIndex slot))
        (schedule (Quadrilateral.surface.incidence.corner slot).face) := by
  dsimp only [Triangulation.program, refinedPrograms]
  rewrite [vectorOfFn_apply, Slot.ofCode_code]
  rfl

/-- Refinement selects the original admitted cells at its retained source indices, without replacing their payments. -/
private theorem refined_admitted (slot : Slot Quadrilateral.disk) :
    (Triangulation.program refinedPrograms slot).Admits (coefficient (sourceIndex slot)) := by
  rewrite [refined_program]
  intro depth
  exact admitted (sourceIndex slot) ((schedule (Quadrilateral.surface.incidence.corner slot).face).index depth)

/-- Original finite FTC now reads a separate actual primitive stage for each retained original face. -/
private theorem face_samples : Triangulation.FacePrimitiveSamples Quadrilateral.surface.incidence refinedPrograms
    (fun face depth vertex => Local.Horner.Sample.sample (reduced vertex) ((schedule face).index depth)) := by
  intro corner depth
  rewrite [refined_program, Quadrilateral.surface.incidence.corner_slot]
  change ((programs (sourceIndex (Quadrilateral.surface.incidence.slot corner))).model
    ((schedule corner.face).index depth)).integralSample = _
  rewrite [program_sample]
  have occurrence_eq : occurrence (sourceIndex (Quadrilateral.surface.incidence.slot corner)) = corner.edge := by
    exact (occurrence_slot (Quadrilateral.surface.incidence.slot corner).code).trans
      ((Slot.ofCode_code _).symm ▸ Quadrilateral.surface.incidence.slot_edge corner)
  rewrite [occurrence_eq]
  rfl

/-- The internal source sample really changes under the second face's refinement. -/
private theorem diagonal_samples_differ :
    ((Triangulation.program refinedPrograms (.interior ⟨0, by decide⟩ false)).model 0).integralSample ≠
      -((Triangulation.program refinedPrograms (.interior ⟨0, by decide⟩ true)).model 0).integralSample := by
  rewrite [refined_program, refined_program]
  change ((programs 4).model 0).integralSample ≠ -((programs 5).model 1).integralSample
  rewrite [program_sample, program_sample, reduced_readback, reduced_readback, reduced_readback, reduced_readback]
  decide

/-- Their actual whole-cell physical coefficients still have genuine opposite traversal signs. -/
private theorem opposite (index : Fin Quadrilateral.disk.internalEdges.length) (parameter : Rational)
    (lower : 0 ≤ parameter) (upper : parameter ≤ 1) :
    coefficient (sourceIndex (.interior index true)) parameter =
      -coefficient (sourceIndex (.interior index false)) (1 - parameter) := by
  have only : index = ⟨0, by decide⟩ := by
    apply Fin.ext
    change index.val = 0
    have bound := index.isLt
    change index.val < 1 at bound
    omega0
  cases only
  exact diagonal_coefficient_reverse parameter lower upper

/-- Face-specific finite FTC and independently admitted internal sources derive the original outer source zero. -/
def outer_source_zero : Equivalence.NamedEquivalent
    (RefinementProgram.outputSum (Triangulation.boundaryPrograms refinedPrograms)).name
    (CoherentNamed.Coherence.exact 0).name :=
  Triangulation.boundary_output_zero_of_face_primitives Quadrilateral.surface.incidence refinedPrograms _
    face_samples (fun slot => coefficient (sourceIndex slot)) refined_admitted opposite

/-- The original primitive edge retains the already admitted program pointer from the supplied program bank. -/
private theorem edge_admitted (index : Fin 8) : (edges.get index).program.Admits (coefficient index) := by
  have retained := admitted index
  rewrite [programs, vectorOfFn_apply] at retained
  exact retained

/-- Adopt each supplied refined program on the same original anchored output endpoints. -/
private def refinedEdges := DependentVector.ofFn fun index : Fin 6 =>
  let slot := Slot.ofCode Quadrilateral.disk index
  (edges.get (sourceIndex slot)).changeProgram (Triangulation.program refinedPrograms slot)
    ((refined_admitted slot).output_equivalent (edge_admitted (sourceIndex slot)))

/-- Both lower occurrences retain the original anchored outputs while consuming their refined source programs. -/
private def lower : PrimitivePath (outputs 0) (outputs 1) :=
  .cons (refinedEdges.get 2) (.cons (refinedEdges.get 3) (.nil _))

/-- The independently retained upper word keeps its original anchored outputs and original source programs. -/
private def upper : PrimitivePath (outputs 0) (outputs 1) := upperPath

/-- Read the complete retained eight-occurrence program bank, including the separate upper reverse occurrences. -/
private def sourceProgram (index : Fin 8) : RefinementProgram :=
  if bound : index.val < 6 then
    Triangulation.program refinedPrograms (Slot.ofCode Quadrilateral.disk ⟨index.val, bound⟩)
  else programs index

/-- Every retained source occurrence still admits the same actual physical quotient coefficient. -/
private theorem source_admitted (index : Fin 8) : (sourceProgram index).Admits (coefficient index) := by
  dsimp only [sourceProgram]
  split
  · rename_i bound
    have same : sourceIndex (Slot.ofCode Quadrilateral.disk ⟨index.val, bound⟩) = index := by
      apply Fin.ext
      change (Slot.ofCode Quadrilateral.disk ⟨index.val, bound⟩).code.val = index.val
      exact congrArg Fin.val (Slot.code_ofCode _ _)
    exact (refined_admitted _).congr (fun parameter _ _ =>
      congrArg (fun original => coefficient original parameter) same)
  · exact admitted index

/-- The two actual outer source occurrences keep their original opposite physical parameterizations. -/
private theorem reverse_outer (parameter : Rational) (lower : 0 ≤ parameter) (upper : parameter ≤ 1) :
    coefficient 6 parameter = -coefficient 1 (1 - parameter) ∧
      coefficient 7 parameter = -coefficient 0 (1 - parameter) := by
  constructor
  · exact Cayley.Primitive.reverse_coefficient _ _ (differentials.get 1) (differentials.get 6)
      (Reconstruction.exactReducedValue_disk _ _) (Reconstruction.exactReducedValue_disk _ _)
      parameter lower upper
  · exact Cayley.Primitive.reverse_coefficient _ _ (differentials.get 0) (differentials.get 7)
      (Reconstruction.exactReducedValue_disk _ _) (Reconstruction.exactReducedValue_disk _ _)
      parameter lower upper

/-- The refined lower source path retains its same ordered supplied original program occurrences. -/
private theorem lower_programs : lower.programs = [sourceProgram 2, sourceProgram 3] := by
  change [(refinedEdges.get 2).program, (refinedEdges.get 3).program] = _
  rewrite [refinedEdges, DependentVector.ofFn_get, DependentVector.ofFn_get,
    PrimitiveEdge.changeProgram_program, PrimitiveEdge.changeProgram_program]
  rfl

/-- The original upper source path retains its same two separately stored program occurrences. -/
private theorem upper_programs : upper.programs = [sourceProgram 6, sourceProgram 7] := by
  exact Filling.upper_programs

/-- The original boundary source bank is still in its retained four-slot order. -/
private theorem boundary_programs : Triangulation.boundaryPrograms refinedPrograms =
    [sourceProgram 0, sourceProgram 1, sourceProgram 2, sourceProgram 3] := rfl

/-- Actual incidence zero and genuine reversed-source sewing identify the two retained outer anchored source paths. -/
def outer_paths_equal : Equivalence.NamedEquivalent lower.integralSum.name upper.integralSum.name := by
  let left : List (Slot Quadrilateral.disk) := [.boundary ⟨2, by decide⟩, .boundary ⟨3, by decide⟩]
  let pairs : List (Slot Quadrilateral.disk × Fin 8) := [(.boundary ⟨1, by decide⟩, 6), (.boundary ⟨0, by decide⟩, 7)]
  have partition : List.Perm (Slot.boundaryOccurrences Quadrilateral.disk)
      (left ++ pairs.map Prod.fst) := by
    change List.Perm [Slot.boundary ⟨0, by decide⟩, .boundary ⟨1, by decide⟩,
      .boundary ⟨2, by decide⟩, .boundary ⟨3, by decide⟩]
      [.boundary ⟨2, by decide⟩, .boundary ⟨3, by decide⟩, .boundary ⟨1, by decide⟩, .boundary ⟨0, by decide⟩]
    exact (Data.List.Permutation.append_swap
      [Slot.boundary ⟨0, by decide⟩, .boundary ⟨1, by decide⟩]
      [.boundary ⟨2, by decide⟩, .boundary ⟨3, by decide⟩] []).trans
      (.cons (Slot.boundary ⟨2, by decide⟩) (.cons (Slot.boundary ⟨3, by decide⟩)
        (.swap (Slot.boundary ⟨1, by decide⟩) (Slot.boundary ⟨0, by decide⟩) [])))
  have reversedOuter : ∀ pair ∈ pairs, ∀ parameter, 0 ≤ parameter → parameter ≤ 1 →
      coefficient pair.2 parameter = -coefficient (sourceIndex pair.1) (1 - parameter) := by
    intro pair member parameter low high
    by_cases first : pair = ((.boundary ⟨1, by decide⟩, 6) : Slot Quadrilateral.disk × Fin 8)
    · cases first
      exact (reverse_outer parameter low high).1
    · have last : pair = ((.boundary ⟨0, by decide⟩, 7) : Slot Quadrilateral.disk × Fin 8) := by
        change pair ∈ [((.boundary ⟨1, by decide⟩, 6) : Slot Quadrilateral.disk × Fin 8),
          (.boundary ⟨0, by decide⟩, 7)] at member
        cases member with
        | head => exact (first rfl).elim
        | tail _ member =>
            cases member with
            | head => rfl
            | tail _ absent => exact (List.not_mem_nil absent).elim
      cases last
      exact (reverse_outer parameter low high).2
  have sewn := Triangulation.word_output_equivalent Quadrilateral.surface.incidence refinedPrograms _ face_samples
    (fun slot => coefficient (sourceIndex slot)) refined_admitted opposite
    left sourceProgram coefficient source_admitted pairs [6, 7] rfl partition reversedOuter
  rewrite [lower.integralSum_eq_outputSum, upper.integralSum_eq_outputSum, lower_programs, upper_programs]
  exact sewn

end Facewise

namespace Classified

open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Examples.RationalFunctions
open Purelib.RationalFunctions.Curve.RationalCurve.Logarithm.Filling

/-- The six bounded source occurrences read their same original eight-occurrence cache indices. -/
private def originalIndex (index : Fin 6) : Fin 8 := ⟨index.val, by omega0⟩

/-- Retain the original source curve family without replacing any curve or coefficient table. -/
private def sourceCurves (index : Fin 6) : RationalCurve :=
  Cayley.curve (coordinates.get (originalIndex index)).polynomial

/-- Adopt the six original preparation pointers once in the same bounded-slot family. -/
private def sourcePreparations : Preparations sourceCurves :=
  DependentVector.ofFn fun index => prepared.get (originalIndex index)

/-- Every original bounded source path is the edge cached by that same original preparation. -/
private theorem source_paths (index : Fin 6) : paths index = (sourcePreparations.get index).edge := by
  have preparation := DependentVector.ofFn_get
    (fun entry => prepared.get (originalIndex entry)) index
  exact (path_eq_prepared index).trans (congrArg Turning.Prepared.edge preparation).symm

/-- Original source coefficient readback uses the same supplied quotient derivative cache. -/
private theorem source_coefficient (slot : Slot Quadrilateral.disk) (time : Rational) :
    coefficient sourcePreparations slot.code time =
      Facewise.coefficient (Facewise.sourceIndex slot) time := by
  rewrite (config := {transparency := .default})
    [Purelib.RationalFunctions.Curve.RationalCurve.Logarithm.Filling.coefficient,
      sourcePreparations, DependentVector.ofFn_get,
    prepared, DependentVector.ofFn_get, Turning.Prepared.ofDifferential_differential]
  dsimp only [sourceCurves, Facewise.coefficient]
  have same : originalIndex slot.code = Facewise.sourceIndex slot := Fin.ext rfl
  rewrite [same]
  rfl

/-- Every original source curve has its actual whole-cell denominator domain. -/
private theorem source_defined : Defined sourceCurves :=
  fun index time lower upper => (physical_admission (originalIndex index) 0 time lower upper).1

/-- Adopt a bounded original comparison through its exact preparation-edge cache readback. -/
private def sourceComparison (index : Fin 6) : Comparison (prepared.get (originalIndex index)).edge 1 :=
  (comparisons.get index).cast (by
    rewrite (config := {transparency := .default}) [paths, vectorOfFn_apply]
    rfl)

/-- The independent reference family retains all eight original comparison pointers, including both upper scans. -/
private def referenceComparisons : DependentVector (fun index : Fin 8 => Comparison (prepared.get index).edge 1) :=
  .cons (sourceComparison 0) (.cons (sourceComparison 1) (.cons (sourceComparison 2)
    (.cons (sourceComparison 3) (.cons (sourceComparison 4) (.cons (sourceComparison 5)
      (.cons upperFirst (.cons upperLast .nil)))))))

/-- The same original full curve family supplies the reference path and its original derivative caches. -/
private def referenceCurves (index : Fin 8) : RationalCurve := Cayley.curve (coordinates.get index).polynomial

/-- The reference physical coefficient reads the original retained preparation and differential. -/
private theorem reference_coefficient (index : Fin 8) (time : Rational) :
    coefficient prepared index time = Facewise.coefficient index time := by
  rewrite [coefficient, prepared, DependentVector.ofFn_get]
  rfl

/-- Every original reference curve has its genuine retained unit-cell denominator domain. -/
private theorem reference_defined : Defined referenceCurves :=
  fun index time lower upper => (physical_admission index 0 time lower upper).1

/-- The actual retained lower outer word uses the original two bounded boundary occurrences. -/
private def left : List (Slot Quadrilateral.disk) := [.boundary ⟨2, by decide⟩, .boundary ⟨3, by decide⟩]

/-- Both separately retained upper sources pair with the genuine reversed original boundary occurrences. -/
private def pairs : List (Slot Quadrilateral.disk × Fin 8) :=
  [(.boundary ⟨1, by decide⟩, 6), (.boundary ⟨0, by decide⟩, 7)]

/-- The original four boundary slots partition into the actual lower word and the paired upper reverses. -/
private theorem partition : List.Perm (Slot.boundaryOccurrences Quadrilateral.disk) (left ++ pairs.map Prod.fst) := by
  change List.Perm [Slot.boundary ⟨0, by decide⟩, .boundary ⟨1, by decide⟩,
    .boundary ⟨2, by decide⟩, .boundary ⟨3, by decide⟩]
    [.boundary ⟨2, by decide⟩, .boundary ⟨3, by decide⟩, .boundary ⟨1, by decide⟩, .boundary ⟨0, by decide⟩]
  exact (Data.List.Permutation.append_swap
    [Slot.boundary ⟨0, by decide⟩, .boundary ⟨1, by decide⟩]
    [.boundary ⟨2, by decide⟩, .boundary ⟨3, by decide⟩] []).trans
    (.cons (Slot.boundary ⟨2, by decide⟩) (.cons (Slot.boundary ⟨3, by decide⟩)
      (.swap (Slot.boundary ⟨1, by decide⟩) (Slot.boundary ⟨0, by decide⟩) [])))

/-- The actual paired upper coefficients are the negatives of the true reversed lower-boundary coefficients. -/
private theorem opposite : ∀ pair ∈ pairs, ∀ time, 0 ≤ time → time ≤ 1 →
    coefficient prepared pair.2 time =
      -coefficient sourcePreparations pair.1.code (1 - time) := by
  intro pair member time lower upper
  rewrite [reference_coefficient, source_coefficient]
  by_cases first : pair = ((.boundary ⟨1, by decide⟩, 6) : Slot Quadrilateral.disk × Fin 8)
  · cases first
    exact (Facewise.reverse_outer time lower upper).1
  · have last : pair = ((.boundary ⟨0, by decide⟩, 7) : Slot Quadrilateral.disk × Fin 8) := by
      change pair ∈ [((.boundary ⟨1, by decide⟩, 6) : Slot Quadrilateral.disk × Fin 8),
        (.boundary ⟨0, by decide⟩, 7)] at member
      cases member with
      | head => exact (first rfl).elim
      | tail _ member =>
          cases member with
          | head => rfl
          | tail _ absent => exact (List.not_mem_nil absent).elim
    cases last
    exact (Facewise.reverse_outer time lower upper).2

/-- Each original source occurrence keeps its actual admission of the same physical quotient coefficient. -/
private theorem admitted (slot : Slot Quadrilateral.disk) :
    (Triangulation.program Facewise.refinedPrograms slot).Admits
      (coefficient sourcePreparations slot.code) :=
  (Facewise.refined_admitted slot).congr (fun time _ _ => (source_coefficient slot time).symm)

/-- Both true original diagonal coefficients keep their actual reversed physical parameter relation. -/
private theorem internalOpposite (index : Fin Quadrilateral.disk.internalEdges.length) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    coefficient sourcePreparations (Slot.interior index true).code time =
      -coefficient sourcePreparations (Slot.interior index false).code (1 - time) := by
  rewrite [source_coefficient, source_coefficient]
  exact Facewise.opposite index time lower upper

/-- Every retained independent reference program admits its same original physical coefficient. -/
private theorem reference_admitted (index : Fin 8) : (Facewise.sourceProgram index).Admits
    (coefficient prepared index) :=
  (Facewise.source_admitted index).congr (fun time _ _ => (reference_coefficient index time).symm)

/-- Every retained independent reference scan keeps its actual original initial parameter. -/
private theorem initial_time (index : Fin 8) : (referenceComparisons.get index).interval.lower = 0 :=
  (referenceComparisons.get index).start_eq.trans (prepared.get index).edge_start

/-- Every retained independent reference scan keeps its actual original terminal parameter. -/
private theorem terminal_time (index : Fin 8) : (referenceComparisons.get index).interval.upper = 1 :=
  (referenceComparisons.get index).stop_eq.trans (prepared.get index).edge_stop

/-- Select only an actual retained original endpoint parameter. -/
private def endpointTime (index : Fin 8) (terminal : Bool) : Rational :=
  if terminal then (referenceComparisons.get index).interval.upper else (referenceComparisons.get index).interval.lower

/-- Select the original endpoint normalization cache without normalizing any new point. -/
private def endpointSample (index : Fin 8) : (terminal : Bool) →
    Path.Sample (prepared.get index).edge 1 (endpointTime index terminal)
  | false => (referenceComparisons.get index).traversal.initial
  | true => (referenceComparisons.get index).traversal.terminal

/-- The endpoint selector reads its actual original physical vertex. -/
private def endpointVertex (index : Fin 8) (terminal : Bool) : Fin 4 :=
  if terminal then (occurrence index).finish else (occurrence index).start

/-- The original selected endpoint lies in its same physical curve denominator domain. -/
private theorem endpoint_defined (index : Fin 8) (terminal : Bool) :
    (referenceCurves index).denominatorAt (endpointTime index terminal) ≠ 0 := by
  cases terminal
  · dsimp only [endpointTime]
    rewrite [initial_time]
    exact (physical_admission index 0 0 (by decide) (by decide)).1
  · dsimp only [endpointTime]
    rewrite [terminal_time]
    exact (physical_admission index 0 1 (by decide) (by decide)).1

/-- The same original selected physical endpoint reads its actual retained vertex owner. -/
private theorem endpoint_point (index : Fin 8) (terminal : Bool) :
    (referenceCurves index).point (endpointTime index terminal) = vertex (endpointVertex index terminal) := by
  cases terminal
  · dsimp only [endpointTime, endpointVertex]
    rewrite [initial_time]
    exact (physical_endpoints index).1
  · dsimp only [endpointTime, endpointVertex]
    rewrite [terminal_time]
    exact (physical_endpoints index).2

/-- The actual same-vertex endpoint occurrences have equal original cached directions. -/
private theorem endpoint_direction (first second : Fin 8) (firstEnd secondEnd : Bool)
    (same : endpointVertex first firstEnd = endpointVertex second secondEnd) :
    (endpointSample first firstEnd).direction = (endpointSample second secondEnd).direction :=
  (prepared.get first).sample_direction_eq_of_point_eq (prepared.get second) 1 _ _
    (endpointSample first firstEnd) (endpointSample second secondEnd)
    (endpoint_defined first firstEnd) (endpoint_defined second secondEnd)
    ((endpoint_point first firstEnd).trans ((congrArg vertex same).trans (endpoint_point second secondEnd).symm))

/-- Compose only the independently retained original upper-word traversal turns. -/
private def upperTurn := Lifted.sum (by decide : (0 : Rational) < 1)
  (fun index => (referenceComparisons.get index).traversal.turn) [6, 7]

/-- Compose only the original lower-word traversal turns read from the bounded filling slots. -/
private def lowerTurn := Lifted.sum (by decide : (0 : Rational) < 1)
  (fun slot => (Path.Filling.comparison comparisons slot).traversal.turn) left

/-- The retained original quotient endpoint samples preserve all four actual outer-word direction meetings. -/
theorem original_endpoint_directions :
    (endpointSample 2 true).direction = (endpointSample 3 false).direction ∧
    (endpointSample 6 true).direction = (endpointSample 7 false).direction ∧
    (endpointSample 2 false).direction = (endpointSample 6 false).direction ∧
    (endpointSample 3 true).direction = (endpointSample 7 true).direction :=
  ⟨endpoint_direction 2 3 true false (by decide), endpoint_direction 6 7 true false (by decide),
    endpoint_direction 2 6 false false (by decide), endpoint_direction 3 7 true true (by decide)⟩

/-- Both separately retained reference paths are genuine reversals of their paired original filling-edge polynomials. -/
private theorem reference_reverse (pair : Slot Quadrilateral.disk × Fin 8) (member : pair ∈ pairs) :
    (prepared.get pair.2).edge = (Path.Filling.path paths pair.1).affine 1 (-1) 0 1 := by
  change pair ∈ [((.boundary ⟨1, by decide⟩, 6) : Slot Quadrilateral.disk × Fin 8),
    (.boundary ⟨0, by decide⟩, 7)] at member
  cases member with
  | head => exact upper_reverse_paths.1
  | tail _ member =>
      cases member with
      | head => exact upper_reverse_paths.2
      | tail _ absent => exact (List.not_mem_nil absent).elim

/-- The generic original-incidence filling telescope identifies these independently scanned actual outer words. -/
private theorem outer_turns : lowerTurn = upperTurn :=
  Path.Filling.outer_turns_eq (by decide) Quadrilateral.surface.incidence comparisons
    path_endpoints unit_parameters opposite_paths (fun _ => false) certificates left
    (fun index => (prepared.get index).edge) (fun index => referenceComparisons.get index)
    pairs [6, 7] rfl partition reference_reverse

/-- Retain the same original four-quarter independently scanned prefix once. -/
private def prefixTurn := Circle.unitTurn CircleQuarterTurning.reduction0 CircleQuarterTurning.reduction1
  CircleQuarterTurning.reduction2 CircleQuarterTurning.reduction3

/-- The retained original positive prefix is the singleton orientation word over the same scan caches. -/
private theorem prefix_readback : prefixTurn = Circle.prefixTurn CircleQuarterTurning.reduction0
    CircleQuarterTurning.reduction1 CircleQuarterTurning.reduction2 CircleQuarterTurning.reduction3 [false] := by
  change prefixTurn = Lifted.compose prefixTurn (Lifted.zero _)
  exact (Lifted.compose_zero _ _).symm

/-- The target physical word is the actual circle prefix followed by the original lower filling word. -/
private def targetTurn := Lifted.compose prefixTurn lowerTurn

/-- The actual target-word lift differs from the independently scanned source word by one complete turn. -/
private theorem targetTurn_readback : targetTurn = Lifted.compose upperTurn (Lifted.integerTurns (by decide) 1) := by
  change Lifted.compose CircleQuarterTurning.turning lowerTurn = _
  rewrite [CircleQuarterTurning.original_full_turn, outer_turns, Lifted.compose_comm]
  rfl

/-- Compute target minus source from the actual original two word lifts, without supplying an integer. -/
private def correction : Lifted.Correction upperTurn targetTurn :=
  Lifted.Correction.ofDirections upperTurn targetTurn (by
    rewrite [targetTurn_readback, Lifted.compose_integerTurns]
    rfl)

/-- The actual physical word correction is plus one, derived from the original independent scans. -/
theorem correction_value : correction.value = 1 := by
  calc
    correction.value = targetTurn.winding - upperTurn.winding := correction.value_eq
    _ = (Lifted.compose upperTurn (Lifted.integerTurns (by decide) 1)).winding - upperTurn.winding :=
      congrArg (fun turn : Lifted (1 : Rational) => turn.winding - upperTurn.winding) targetTurn_readback
    _ = 1 := by
      rewrite [Lifted.compose_integerTurns]
      change upperTurn.winding + 1 - upperTurn.winding = 1
      omega0

/-- Only after scanning the actual words does their correction agree with the original quarter return's inverse. -/
theorem correction_quarters : correction.value = CircleQuarterTurning.correction.reverse.value := by
  rewrite [correction_value]
  change 1 = -CircleQuarterTurning.correction.value
  rewrite [CircleQuarterTurning.original_return_integer]
  rfl

/-- The same actual prefix and outer raw programs retain factor four and their original open endpoint phases. -/
theorem original_raw_difference :
    (((CircleQuarterTurning.prepared0.edge.doubledWinding + CircleQuarterTurning.prepared1.edge.doubledWinding) +
      (CircleQuarterTurning.prepared2.edge.doubledWinding + CircleQuarterTurning.prepared3.edge.doubledWinding)) +
        ((paths (2 : Fin 6)).doubledWinding + (paths (3 : Fin 6)).doubledWinding)) -
      ((prepared.get 6).edge.doubledWinding + (prepared.get 7).edge.doubledWinding) = 4 * correction.value := by
  have prefixRaw := Circle.unitTurn_raw_eq CircleQuarterTurning.reduction0 CircleQuarterTurning.reduction1
    CircleQuarterTurning.reduction2 CircleQuarterTurning.reduction3
  change _ = 4 * CircleQuarterTurning.turning.winding at prefixRaw
  rewrite [CircleQuarterTurning.original_full_turn] at prefixRaw
  have outer := original_outer_raw_eq
  rewrite [correction_value]
  change _ = 4 * 1
  change _ = 4 * 1 at prefixRaw
  omega0

/-- Adopt the actual first retained chart as a unit-circle seed through its original physical endpoint equation. -/
private def seed := (charts.get 0).castExact (by decide : vertex 0 = (1 : Canonical))

/-- The same unit seed retains the original first cached output. -/
private theorem seed_output : seed.output = outputs 0 :=
  ((charts.get 0).castExact_output (by decide : vertex 0 = (1 : Canonical))).trans (output_readback 0).symm

/-- Retain the original canonical twelve-program source loop once at that original seed. -/
private def period := Circle.Logarithm.unitLoop seed

/-- Read the actual stored terminal output through the original canonical primitive path. -/
private def terminalOutput := period.2.target

/-- The retained terminal output has the same original anchored terminal owner. -/
private theorem terminal_output : terminalOutput = period.1.output := period.2.target_eq

/-- Cache the canonical source increment once for the actual translated branch and primitive data. -/
private def increment := period.2.integralSum

/-- The actual canonical source path joins the original filling start to its retained terminal output. -/
private def joining := period.2.castEndpoints seed_output terminal_output.symm

/-- Exact endpoint adoption preserves the complete canonical ordered source bank. -/
private theorem joining_programs : joining.programs = period.2.programs :=
  period.2.castEndpoints_programs seed_output terminal_output.symm

/-- Exact endpoint adoption preserves the same original cached canonical source increment. -/
private theorem joining_integral : joining.integralSum = increment := by
  change joining.integralSum = period.2.integralSum
  rewrite [joining.integralSum_eq_outputSum, period.2.integralSum_eq_outputSum, joining_programs]
  rfl

/-- Unit exponential validates only the actual retained canonical increment's chart translation. -/
private def unit := Chart.Primitive.closed_increment_unit seed period.1 period.2

/-- Translate the original final chart by the same retained canonical source increment. -/
private def target := (charts.get 1).translateUnit increment unit

/-- Cache the actual translated final anchored output outside all source-model producers. -/
private def targetOutput := target.output

/-- Translate the actual lower path while retaining both refined original programs. -/
private def translated := Facewise.lower.translate increment

/-- The translated actual lower word retains its complete original source bank. -/
private theorem translated_programs : translated.programs = Facewise.lower.programs :=
  Facewise.lower.translate_programs _

/-- The retained canonical source FTC reconstructs the same cached translated initial output. -/
private def translated_start : Equivalence.NamedEquivalent
    (CoherentNamed.add (outputs 0) increment).name terminalOutput.name := by
  have reading := joining.reconstruct
  rewrite [joining_integral] at reading
  exact reading

/-- The actual continued canonical terminal supplies only the starting presentation of the retained translated path. -/
private def continued := translated.changeStart terminalOutput translated_start (by
  rewrite [translated_programs, Facewise.lower_programs]
  intro absent
  cases absent)

/-- The actual continued lower word keeps its original ordered program bank. -/
private theorem continued_programs : continued.programs = Facewise.lower.programs :=
  (translated.changeStart_programs _ _ _).trans translated_programs

/-- The translated lower word finishes at the actual original translated anchored output. -/
private def targetPath := continued.changeFinish targetOutput (by
  have reading := (charts.get 1).translateUnit_output increment unit
  rewrite [← output_readback 1] at reading
  exact reading.symm) (by
    rewrite [continued_programs, Facewise.lower_programs]
    intro absent
    cases absent)

/-- Terminal presentation adoption retains the actual lower source occurrences in their same order. -/
private theorem target_programs : targetPath.programs = left.map (Triangulation.program Facewise.refinedPrograms) := by
  dsimp only [targetPath]
  rewrite (config := {transparency := .default})
    [PrimitivePath.changeFinish_programs, continued_programs, Facewise.lower_programs]
  rfl

/-- Retain the genuine backward source bank of the same supplied canonical path under its actual endpoint caches. -/
private def backward := joining.reverseParameter

/-- The actual joining source path is the singleton forward word of the same cached canonical path. -/
private theorem joining_prefix : joining.programs = Circle.Logarithm.prefixPrograms joining backward [false] := by
  change joining.programs = joining.programs ++ []
  exact (Data.List.Append.append_nil _).symm

/-- The same actual physical vertices are endpoints of each original bounded source curve. -/
private theorem source_points (slot : Slot Quadrilateral.disk) :
    (sourceCurves slot.code).point 0 = vertex slot.edge.start ∧
      (sourceCurves slot.code).point 1 = vertex slot.edge.finish := by
  have edge := occurrence_slot slot.code
  change occurrence (originalIndex slot.code) = (Slot.ofCode Quadrilateral.disk slot.code).edge at edge
  rewrite [Slot.ofCode_code] at edge
  have points := physical_endpoints (originalIndex slot.code)
  exact ⟨points.1.trans (congrArg (fun original : Stokes.OrientedEdge 4 => vertex original.start) edge),
    points.2.trans (congrArg (fun original : Stokes.OrientedEdge 4 => vertex original.finish) edge)⟩

/-- The actual lower physical word traverses the retained zero-to-one vertex path. -/
private theorem left_endpoints : Topology.Chain.PathBoundary.PathEndpoints
    (fun slot : Slot Quadrilateral.disk => slot.edge.start) (fun slot => slot.edge.finish) left 0 1 :=
  .cons (.cons (.nil _))

/-- The actual separately retained upper physical word has its same original zero-to-one vertex path. -/
private theorem reference_endpoints : Topology.Chain.PathBoundary.PathEndpoints
    (fun index : Fin 8 => (occurrence index).start) (fun index => (occurrence index).finish) [6, 7] 0 1 :=
  .cons (.cons (.nil _))

/-- Retain the original canonical terminal branch on the original physical filling start point. -/
private def targetInitial := period.1.castExact (by decide : (1 : Canonical) = vertex 0)

/-- The actual target initial branch keeps the supplied canonical terminal output owner. -/
private theorem target_initial_output : terminalOutput = targetInitial.output :=
  terminal_output.trans (period.1.castExact_output (by decide : (1 : Canonical) = vertex 0)).symm

/-- Genuine physical filling FTC derives the original positive-period anchored discrepancy.

The original same-curve endpoints and `PathEndpoints` certificates retain
both physical source words. The independently computed word correction
selects the exact stored canonical joining source bank.
-/
def reading := Circle.Logarithm.Period.transition_of_filling
  (owner := Quadrilateral.disk) (curves := sourceCurves) (referenceCurves := referenceCurves)
  sourcePreparations paths source_paths comparisons source_defined Quadrilateral.surface.incidence pairVertex
  path_endpoints unit_parameters opposite_paths (fun _ => false) certificates Facewise.refinedPrograms _
  Facewise.face_samples admitted internalOpposite left prepared referenceComparisons reference_defined
  Facewise.sourceProgram reference_admitted pairs [6, 7] rfl partition opposite reference_reverse vertex source_points
  occurrence physical_endpoints 0 1 left_endpoints reference_endpoints (by decide)
  CircleQuarterTurning.reduction0 CircleQuarterTurning.reduction1 CircleQuarterTurning.reduction2
  CircleQuarterTurning.reduction3 [false] prefixTurn prefix_readback correction
  (charts.get 1) target rfl (outputs 1) targetOutput (output_readback 1) rfl (outputs 0) terminalOutput
  Facewise.upper targetPath Facewise.upper_programs target_programs joining seed period.1
  (outputs 0) terminalOutput seed_output.symm terminal_output joining backward rfl joining_programs
  (charts.get 0) targetInitial (output_readback 0) target_initial_output rfl joining_prefix

/-- The actual physical word selects the plus-one reading of the original target-minus-source discrepancy. -/
def original_period : Equivalence.NamedEquivalent (Chart.Transition.transition (charts.get 1) target).name
    (Coherent.Additive.Multiple.intMultiple correction.value period.2.integralSum).name := by
  have actual := reading.val
  rewrite [joining_integral] at actual
  exact actual

/-- The actual original nonzero branch discrepancy cannot be mistaken for operational equality. -/
theorem original_nonzero : ¬ Equivalence.Zero.IsZero (Chart.Transition.transition (charts.get 1) target) := by
  intro zero
  have integerZero := (Circle.Logarithm.Period.isZero_iff_of_reading seed period.1 period.2 rfl
    _ correction.value original_period).mp zero
  rewrite [correction_value] at integerZero
  cases integerZero

/-- The actual source-derived period coefficient is unique for this independently scanned physical word. -/
theorem original_unique (count : Int)
    (other : Equivalence.NamedEquivalent (Chart.Transition.transition (charts.get 1) target).name
      (Coherent.Additive.Multiple.intMultiple count period.2.integralSum).name) : count = 1 := by
  have same := Circle.Logarithm.Period.coefficient_unique_of_readings seed period.1 period.2 rfl _
    count correction.value other original_period
  exact same.trans correction_value

end Classified

namespace Product

/-- Retain each actual physical square curve using its original two numerator and denominator factors. -/
private def curves (index : Fin 8) :=
  let original := Cayley.curve (coordinates.get index).polynomial
  original.mul original

/-- Retain the genuine derivative of each new physical product once, preserving both original source differentials. -/
private def derivatives := DependentVector.ofFn fun index : Fin 8 => Differential.ofCurve (curves index)

/-- The actual squared physical curve uses the retained original point twice. -/
theorem points (index : Fin 8) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (curves index).point time = (Cayley.curve (coordinates.get index).polynomial).point time *
      (Cayley.curve (coordinates.get index).polynomial).point time :=
  RationalCurve.point_mul _ _ time (physical_admission index 0 time lower upper).1
    (physical_admission index 0 time lower upper).1

/-- Both original denominator and zero-exclusion witnesses certify the actual product on the whole cell. -/
theorem domain (index : Fin 8) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (curves index).denominatorAt time ≠ 0 ∧ (curves index).point time ≠ 0 := by
  have actual := physical_admission index 0 time lower upper
  exact ⟨RationalCurve.denominatorAt_mul_ne _ _ time actual.1 actual.1,
    RationalCurve.point_mul_ne _ _ time actual.1 actual.1 actual.2.1 actual.2.1⟩

/-- The actual physical product has twice the original logarithmic differential, by the genuine product rule. -/
theorem coefficient (index : Fin 8) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (derivatives.get index).tangent time / (curves index).point time =
      (2 : Canonical) * ((differentials.get index).tangent time /
        (Cayley.curve (coordinates.get index).polynomial).point time) := by
  have actual := physical_admission index 0 time lower upper
  have product := (differentials.get index).logarithmic_mul (differentials.get index)
    (derivatives.get index) time actual.1 actual.1 actual.2.1 actual.2.1
  exact product.trans (by ring1)

/-- Retain actual source-model scaling after deriving its true physical product coefficient. -/
private def squarePrograms : VectorData RefinementProgram 8 := vectorOfFn fun index => (programs index).scale 2

/-- The actual scaled source cells pay the genuine product differential on the complete original unit interval. -/
private theorem admission (index : Fin 8) : (squarePrograms index).Admits (fun time =>
    (derivatives.get index).tangent time / (curves index).point time) := by
  rewrite [squarePrograms, vectorOfFn_apply]
  exact ((Facewise.admitted index).scale 2).congr
    (fun time lower upper => (coefficient index time lower upper).symm)

/-- Whole-cell product admissions derive the original retained program-output addition. -/
def output (index : Fin 8) : Equivalence.NamedEquivalent (squarePrograms index).output.name
    (CoherentNamed.add (programs index).output (programs index).output).name :=
  RationalCurve.Logarithm.Product.program_output (differentials.get index) (differentials.get index)
    (derivatives.get index) (programs index) (programs index) (squarePrograms index)
    (Facewise.admitted index) (Facewise.admitted index) (admission index)
    (fun time lower upper => (physical_admission index 0 time lower upper).1)
    (fun time lower upper => (physical_admission index 0 time lower upper).1)
    (fun time lower upper => (physical_admission index 0 time lower upper).2.1)
    (fun time lower upper => (physical_admission index 0 time lower upper).2.1)

/-- Retain the supplied physical product program between the actual sums of its original primitive endpoints. -/
private def squareEdges := DependentVector.ofFn fun index : Fin 8 =>
  PrimitiveEdge.ofSum (edges.get index) (edges.get index) (squarePrograms index) (by
    have actual := output index
    rewrite [programs, vectorOfFn_apply] at actual
    exact actual)

/-- The original two-edge upper physical word has its actual squared source path with all occurrences retained. -/
private def squarePath : PrimitivePath (CoherentNamed.add (outputs 0) (outputs 0))
    (CoherentNamed.add (outputs 1) (outputs 1)) :=
  .cons (squareEdges.get 6) (.cons (squareEdges.get 7) (.nil _))

/-- Physical product source sewing preserves the actual ordered two original program occurrences. -/
theorem word : squarePath.programs = [squarePrograms 6, squarePrograms 7] := rfl

/-- Complete the original upper source path once, retaining its ordered original head outputs and FTC. -/
private def upperIntegral : PrimitivePath.Integral upperPath := upperPath.prepareIntegral

/-- Complete the actual physical square path once on its original supplied source programs and endpoints. -/
private def squareIntegral : PrimitivePath.Integral squarePath := squarePath.prepareIntegral

/-- Retain the genuine geometric stream of those same original upper source occurrences once. -/
private def upperGeometric := RefinementProgram.geometricSum upperPath.programs

/-- Retain the actual physical square program stream once, separately from its original factor bank. -/
private def squareGeometric := RefinementProgram.geometricSum squarePath.programs

/-- Adopt the same completed upper Integral head and whole-output caches in their original geometric comparison. -/
private def upperComparison := upperIntegral.geometricComparison upperGeometric rfl

/-- Adopt the same completed square Integral caches without another source output or full fold. -/
private def squareComparison := squareIntegral.geometricComparison squareGeometric rfl

/-- Materialize the genuine original three-bank heterogeneous source payment outside all stage callbacks. -/
private def payment := RefinementProgram.Admits.additionScale [6, 7] squarePrograms programs programs

/-- Cache the exact half-trace of the same original upper whole source stream once. -/
private def upperRadiusGeometric := (GeometricApproximation.exact (⟨1 / 2, 0⟩ : Canonical)).mul
  (upperGeometric.add upperGeometric.conj)

/-- Cache the exact half-trace of the same actual square whole source stream once. -/
private def squareRadiusGeometric := (GeometricApproximation.exact (⟨1 / 2, 0⟩ : Canonical)).mul
  (squareGeometric.add squareGeometric.conj)

/-- Retain the original named reading of the saved upper half-trace stream. -/
private def upperRadius := PeriodMatrix.geometricNamed upperRadiusGeometric

/-- Retain the original named reading of the saved square half-trace stream. -/
private def squareRadius := PeriodMatrix.geometricNamed squareRadiusGeometric

/-- Derive source addition and its radius reading from the same three saved observations and genuine product rule. -/
private def retainedPair := RefinementProgram.Admits.outputSum_real_add_ofObservations
    [6, 7] squarePrograms programs programs
    (fun index time => (derivatives.get index).tangent time /
      (curves index).point time)
    (fun index time => (differentials.get index).tangent time /
      (Cayley.curve (coordinates.get index).polynomial).point time)
    (fun index time => (differentials.get index).tangent time /
      (Cayley.curve (coordinates.get index).polynomial).point time)
    (fun index _ => admission index)
    (fun index _ => Facewise.admitted index) (fun index _ => Facewise.admitted index)
    (fun index _ time lower upper => (differentials.get index).logarithmic_mul
      (differentials.get index) (derivatives.get index) time
      (physical_admission index 0 time lower upper).1 (physical_admission index 0 time lower upper).1
      (physical_admission index 0 time lower upper).2.1 (physical_admission index 0 time lower upper).2.1)
    squareGeometric upperGeometric upperGeometric
    ((rfl : squareGeometric = RefinementProgram.geometricSum squarePath.programs).trans
      (congrArg RefinementProgram.geometricSum word))
    ((rfl : upperGeometric = RefinementProgram.geometricSum upperPath.programs).trans
      (congrArg RefinementProgram.geometricSum upper_programs))
    ((rfl : upperGeometric = RefinementProgram.geometricSum upperPath.programs).trans
      (congrArg RefinementProgram.geometricSum upper_programs))
    squareIntegral.output upperIntegral.output upperIntegral.output
    squareComparison upperComparison upperComparison payment rfl
    squareRadiusGeometric upperRadiusGeometric upperRadiusGeometric rfl rfl rfl
    squareRadius upperRadius upperRadius rfl rfl rfl

/-- Retain the source comparison of the actual same completed product and factor Integrals. -/
private def retainedIncrement := retainedPair.1

/-- The new radius pair preserves the complete previous all-input source comparison value. -/
private theorem retainedIncrement_original : retainedIncrement =
    RationalCurve.Logarithm.Product.path_outputs_ofObservations
    (fun index : Fin 8 => Cayley.curve (coordinates.get index).polynomial)
    (fun index : Fin 8 => Cayley.curve (coordinates.get index).polynomial)
    differentials differentials derivatives programs programs squarePrograms
    Facewise.admitted Facewise.admitted admission
    (fun index time lower upper => (physical_admission index 0 time lower upper).1)
    (fun index time lower upper => (physical_admission index 0 time lower upper).1)
    (fun index time lower upper => (physical_admission index 0 time lower upper).2.1)
    (fun index time lower upper => (physical_admission index 0 time lower upper).2.1)
    [6, 7] upperPath upperPath squarePath upper_programs upper_programs word
    upperIntegral upperIntegral squareIntegral upperGeometric upperGeometric squareGeometric rfl rfl rfl
    upperComparison upperComparison squareComparison rfl rfl rfl payment rfl := by
  have same := RefinementProgram.Admits.outputSum_real_add_ofObservations_source
    [6, 7] squarePrograms programs programs
    (fun index time => (derivatives.get index).tangent time /
      (curves index).point time)
    (fun index time => (differentials.get index).tangent time /
      (Cayley.curve (coordinates.get index).polynomial).point time)
    (fun index time => (differentials.get index).tangent time /
      (Cayley.curve (coordinates.get index).polynomial).point time)
    (fun index _ => admission index)
    (fun index _ => Facewise.admitted index) (fun index _ => Facewise.admitted index)
    (fun index _ time lower upper => (differentials.get index).logarithmic_mul
      (differentials.get index) (derivatives.get index) time
      (physical_admission index 0 time lower upper).1 (physical_admission index 0 time lower upper).1
      (physical_admission index 0 time lower upper).2.1 (physical_admission index 0 time lower upper).2.1)
    squareGeometric upperGeometric upperGeometric
    ((rfl : squareGeometric = RefinementProgram.geometricSum squarePath.programs).trans
      (congrArg RefinementProgram.geometricSum word))
    ((rfl : upperGeometric = RefinementProgram.geometricSum upperPath.programs).trans
      (congrArg RefinementProgram.geometricSum upper_programs))
    ((rfl : upperGeometric = RefinementProgram.geometricSum upperPath.programs).trans
      (congrArg RefinementProgram.geometricSum upper_programs))
    squareIntegral.output upperIntegral.output upperIntegral.output
    squareComparison upperComparison upperComparison payment rfl
    squareRadiusGeometric upperRadiusGeometric upperRadiusGeometric rfl rfl rfl
    squareRadius upperRadius upperRadius rfl rfl rfl
  have source := RefinementProgram.Admits.outputSum_add_ofObservations_original
    [6, 7] squarePrograms programs programs
    (fun index time => (derivatives.get index).tangent time /
      (curves index).point time)
    (fun index time => (differentials.get index).tangent time /
      (Cayley.curve (coordinates.get index).polynomial).point time)
    (fun index time => (differentials.get index).tangent time /
      (Cayley.curve (coordinates.get index).polynomial).point time)
    (fun index _ => admission index)
    (fun index _ => Facewise.admitted index) (fun index _ => Facewise.admitted index)
    (fun index _ time lower upper => (differentials.get index).logarithmic_mul
      (differentials.get index) (derivatives.get index) time
      (physical_admission index 0 time lower upper).1 (physical_admission index 0 time lower upper).1
      (physical_admission index 0 time lower upper).2.1 (physical_admission index 0 time lower upper).2.1)
    squareGeometric upperGeometric upperGeometric
    ((rfl : squareGeometric = RefinementProgram.geometricSum squarePath.programs).trans
      (congrArg RefinementProgram.geometricSum word))
    ((rfl : upperGeometric = RefinementProgram.geometricSum upperPath.programs).trans
      (congrArg RefinementProgram.geometricSum upper_programs))
    ((rfl : upperGeometric = RefinementProgram.geometricSum upperPath.programs).trans
      (congrArg RefinementProgram.geometricSum upper_programs))
    squareIntegral.output upperIntegral.output upperIntegral.output
    squareComparison upperComparison upperComparison payment rfl
  have old := RationalCurve.Logarithm.Product.path_outputs_ofObservations_original
    (fun index : Fin 8 => Cayley.curve (coordinates.get index).polynomial)
    (fun index : Fin 8 => Cayley.curve (coordinates.get index).polynomial)
    differentials differentials derivatives programs programs squarePrograms
    Facewise.admitted Facewise.admitted admission
    (fun index time lower upper => (physical_admission index 0 time lower upper).1)
    (fun index time lower upper => (physical_admission index 0 time lower upper).1)
    (fun index time lower upper => (physical_admission index 0 time lower upper).2.1)
    (fun index time lower upper => (physical_admission index 0 time lower upper).2.1)
    [6, 7] upperPath upperPath squarePath upper_programs upper_programs word
    upperIntegral upperIntegral squareIntegral upperGeometric upperGeometric squareGeometric rfl rfl rfl
    upperComparison upperComparison squareComparison rfl rfl rfl payment rfl
  exact same.trans (source.trans old.symm)

/-- Genuine physical source admissions add the same saved exact-half norm-radius readings. -/
def radius_integral : Equivalence.NamedEquivalent squareRadius.name
    (CoherentNamed.add upperRadius upperRadius).name := retainedPair.2

/-- The radius comparison retains independent starts and the actual positive requested tolerance. -/
example (first last : Nat) (tolerance : Rational) (positive : 0 < tolerance) :
    first ≤ (radius_integral.compare first last tolerance positive).leftIndex ∧
      last ≤ (radius_integral.compare first last tolerance positive).rightIndex :=
  ⟨(radius_integral.compare first last tolerance positive).left_ge,
    (radius_integral.compare first last tolerance positive).right_ge⟩

/-- The actual nonconstant physical product word keeps its original public integral presentation.

Its computing comparison consumes the saved original Integral outputs and
completed geometric controllers. Erased original readbacks retain the old
public indices; no original integral fold or FTC is replayed by the reader.
-/
def integral : Equivalence.NamedEquivalent squarePath.integralSum.name
    (CoherentNamed.add upperPath.integralSum upperPath.integralSum).name := by
  have retained := retainedIncrement
  rewrite [squareIntegral.output_original, upperIntegral.output_original] at retained
  exact retained

/-- The original product-minus-input-sum endpoint discrepancy keeps its same actual initial transition. -/
private def retainedInitial := squareIntegral.addDifferenceComparison upperIntegral upperIntegral retainedIncrement

/-- Literal original sum starts give the actual square output the derived sum of its original factor finishes. -/
private def retainedFinish := squareIntegral.finishAddComparison upperIntegral upperIntegral
  (Equivalence.NamedEquivalent.refl _) retainedIncrement

/-- Both genuine comparisons retain arbitrary independent starting stages and requested positive tolerances. -/
example (first last : Nat) (tolerance : Rational) (positive : 0 < tolerance) :
    first ≤ (retainedInitial.compare first last tolerance positive).leftIndex ∧
      last ≤ (retainedFinish.compare first last tolerance positive).rightIndex :=
  ⟨(retainedInitial.compare first last tolerance positive).left_ge,
    (retainedFinish.compare first last tolerance positive).right_ge⟩

namespace Unit

open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum
open Purelib.Examples.RationalFunctions

/-- The second physical factor is the original exact constant unit curve. -/
private def curve : RationalCurve := ⟨⟨[1]⟩, ⟨[1]⟩⟩

/-- Retain the constant factor's actual derivative cache once. -/
private def derivative := Differential.ofCurve curve

/-- The same original constant curve has its actual unit denominator and point at every parameter. -/
private theorem values (time : Rational) : curve.denominatorAt time = 1 ∧ curve.point time = 1 := by
  have numerator : curve.numeratorAt time = 1 := DensePolynomial.eval_constant _ _
  have denominator : curve.denominatorAt time = 1 := DensePolynomial.eval_constant _ _
  constructor
  · exact denominator
  · dsimp only [RationalCurve.point]
    rewrite [numerator, denominator]
    decide

/-- The same retained constant-factor differential has its true zero tangent. -/
private theorem tangent (time : Rational) : derivative.tangent time = 0 := by
  have constant : (Polynomial.Dense.Gaussian.Derivative.derivative
      (DensePolynomial.constant (1 : Canonical))).eval (Cast.Path.ofCoordinate time) = 0 := by
    change (Polynomial.Dense.Derivative.derivative
      (DensePolynomial.constant (1 : Canonical))).eval (Cast.Path.ofCoordinate time) = 0
    rewrite [Polynomial.Dense.Derivative.eval_derivative]
    change 0 * Cast.Path.ofCoordinate time + 0 = 0
    ring1
  rewrite [derivative.tangent_readback]
  change (((Polynomial.Dense.Gaussian.Derivative.derivative
      (DensePolynomial.constant (1 : Canonical))).eval (Cast.Path.ofCoordinate time) *
        curve.denominatorAt time - curve.numeratorAt time *
      (Polynomial.Dense.Gaussian.Derivative.derivative
        (DensePolynomial.constant (1 : Canonical))).eval (Cast.Path.ofCoordinate time)) /
    (curve.denominatorAt time * curve.denominatorAt time)) = 0
  rewrite [constant, (values time).1]
  rewrite [Data.Gaussian.Basic.mul_zero]
  decide

/-- Retain a genuine independent preparation for the physical unit factor. -/
private def preparation := Turning.Prepared.ofDifferential derivative 0 1

/-- Preserve the actual finite scanner attempt on this same original constant path. -/
private def attempt := Prepare.cauchyEventResolution? preparation.edge.realPart preparation.edge.imagPart interval

/-- The original finite scan succeeds on the complete constant-factor interval. -/
private theorem success : attempt.isSome = true := by decide

/-- Adopt that exact successful original scanner cache, with both original endpoint parameters. -/
private def comparison : Comparison preparation.edge 1 := Comparison.ofResolution (by decide)
  preparation.edge_start.symm preparation.edge_stop.symm (.cell (attempt.get success))

/-- The actual retained constant-factor scan has zero signed lift, including its axis endpoints. -/
private theorem turn : comparison.traversal.turn = Lifted.zero (by decide) := by
  have closed := comparison.turn_of_closed (by decide)
  have crossings : comparison.traversal.crossings = 0 := by decide
  rewrite [closed, crossings]
  rfl

/-- Retain a zero polynomial source once for both actual constant-factor occurrences. -/
private def program := RefinementProgram.exactPolynomial 0 1 ⟨[]⟩

/-- The original constant-factor source pays its genuine zero logarithmic differential on the complete unit cell. -/
private theorem admitted : program.Admits (fun time => derivative.tangent time / curve.point time) := by
  apply (RefinementProgram.Admits.exactPolynomial 0 1 ⟨[]⟩).congr
  intro time _ _
  rewrite [tangent, (values time).2]
  change ((1 - 0) * 0 : Canonical) = 0 / 1
  decide

/-- The actual zero source's retained finite samples give operational zero without a chart/output factory. -/
private def output_zero : Equivalence.NamedEquivalent program.output.name (CoherentNamed.Coherence.exact 0).name := by
  have samples := Integration.Program.Comparison.refinementProgram_output_equivalent_of_samples_eq
    program (RefinementProgram.ofCoherentNamed (CoherentNamed.Coherence.exact 0)) (by
      intro stage
      rewrite [RefinementProgram.ofCoherentNamed_integralSample]
      change (Integration.Polynomial.Gaussian.Path.Basic.PathModel.mk
        [Integration.Polynomial.Gaussian.Cell.Basic.CellModel.exact 0 1 ⟨[]⟩]).integralSample = 0
      rewrite [Integration.Polynomial.Gaussian.Path.Basic.PathModel.singleton_integralSample,
        Integration.Polynomial.Gaussian.Cell.Basic.CellModel.exact_integralSample]
      change ((1 - 0) * 0 : Canonical) = 0
      decide)
  exact samples.trans (Integration.Program.Comparison.ofCoherentNamed_output_equivalent
    (CoherentNamed.Coherence.exact 0)).symm

/-- Retain the same actual zero source at the original unit anchored-output cache. -/
private def edge : PrimitiveEdge (outputs 0) (outputs 0) :=
  ⟨program, output_zero.trans (primitiveDifference_self_zero (outputs 0)).symm⟩

/-- Both original constant-factor occurrences are retained in the same physical word order. -/
private def path : PrimitivePath (outputs 0) (outputs 0) := .cons edge (.cons edge (.nil _))

/-- Its two actual constant-factor source occurrences have the original repeated program word. -/
private theorem word : path.programs = [program, program] := rfl

/-- The actual finite polynomial product by the retained unit curve is the original physical curve owner. -/
private theorem product_curve (index : Fin 8) :
    (Cayley.curve (coordinates.get index).polynomial).mul curve = Cayley.curve (coordinates.get index).polynomial := by
  rewrite [coordinate_polynomial]
  have tables : ∀ index : Fin 8,
      let original := Cayley.curve ⟨[reducedVertex (occurrence index).finish - reducedVertex (occurrence index).start,
        reducedVertex (occurrence index).start]⟩
      (original.mul curve).numerator.coeffs = original.numerator.coeffs ∧
        (original.mul curve).denominator.coeffs = original.denominator.coeffs := by decide
  exact congrArg₂ RationalCurve.mk (DensePolynomial.ext (tables index).1)
    (DensePolynomial.ext (tables index).2)

/-- Curve-index transport adopts the original source derivative bank literally, with no derivative factory. -/
private def productDerivatives : DependentVector (fun index : Fin 8 =>
    Differential ((Cayley.curve (coordinates.get index).polynomial).mul curve)) := DependentVector.ofFn fun index =>
  (differentials.get index).cast (product_curve index).symm

/-- The constant-factor bank reads the same original derivative cache at each retained occurrence. -/
private def rightDerivatives : DependentVector (fun _ : Fin 8 => Differential curve) :=
  DependentVector.ofFn fun _ => derivative

/-- Every original constant-factor occurrence retains its actual whole-cell source admission. -/
private theorem right_admitted (index : Fin 8) : program.Admits (fun time =>
    (rightDerivatives.get index).tangent time / curve.point time) := by
  rewrite [rightDerivatives, DependentVector.ofFn_get]
  exact admitted

/-- Each transported product tangent reads its same original actual source cache. -/
private theorem product_tangent (index : Fin 8) (time : Rational) :
    (productDerivatives.get index).tangent time = (differentials.get index).tangent time := by
  rewrite [productDerivatives, DependentVector.ofFn_get]
  exact Differential.cast_tangent _ _ _

/-- The retained original source programs admit the actual physical products of both original factors. -/
private theorem product_admitted (index : Fin 8) : (Facewise.sourceProgram index).Admits (fun time =>
    (productDerivatives.get index).tangent time /
      ((Cayley.curve (coordinates.get index).polynomial).mul curve).point time) := by
  apply (Facewise.source_admitted index).congr
  intro time _ _
  rewrite [product_tangent, product_curve]
  rfl

/-- Reuse the same completed original upper path through its literal facewise alias, preserving that exact bank. -/
private def upperIntegral : PrimitivePath.Integral Facewise.upper := Product.upperIntegral

/-- Complete the two original constant-factor source occurrences once on their original anchor owner. -/
private def unitIntegral : PrimitivePath.Integral path := path.prepareIntegral

/-- Reuse the same original upper geometric stream through the literal retained facewise path alias. -/
private def upperGeometric := Product.upperGeometric

/-- Retain the actual repeated constant-factor source stream once, without substituting a zero program. -/
private def unitGeometric := RefinementProgram.geometricSum path.programs

/-- Reuse the same completed upper source comparison through its original facewise path alias. -/
private def upperComparison := Product.upperComparison

/-- Adopt the same actual constant-factor Integral caches, rather than rebuilding their output fold. -/
private def unitComparison := unitIntegral.geometricComparison unitGeometric rfl

/-- Retain the actual physical unit-product allowance summary once before any comparison request. -/
private def payment := RefinementProgram.Admits.additionScale [6, 7]
  Facewise.sourceProgram Facewise.sourceProgram (fun _ => program)

/-- Cache the actual repeated unit-source half-trace without substituting a zero programme. -/
private def unitRadiusGeometric := (GeometricApproximation.exact (⟨1 / 2, 0⟩ : Canonical)).mul
  (unitGeometric.add unitGeometric.conj)

/-- Retain the original named reading of the actual repeated unit half-trace. -/
private def unitRadius := PeriodMatrix.geometricNamed unitRadiusGeometric

/-- Derive source addition and its radius reading from the same three saved observations and genuine product rule. -/
private def retainedPair := RefinementProgram.Admits.outputSum_real_add_ofObservations
    [6, 7] Facewise.sourceProgram Facewise.sourceProgram (fun _ => program)
    (fun index time => (productDerivatives.get index).tangent time /
      ((Cayley.curve (coordinates.get index).polynomial).mul curve).point time)
    (fun index time => (differentials.get index).tangent time /
      (Cayley.curve (coordinates.get index).polynomial).point time)
    (fun index time => (rightDerivatives.get index).tangent time /
      (curve).point time)
    (fun index _ => product_admitted index)
    (fun index _ => Facewise.source_admitted index) (fun index _ => right_admitted index)
    (fun index _ time lower upper => (differentials.get index).logarithmic_mul
      (rightDerivatives.get index) (productDerivatives.get index) time
      (physical_admission index 0 time lower upper).1 ((values time).1.symm ▸ (by decide : (1 : Canonical) ≠ 0))
      (physical_admission index 0 time lower upper).2.1
      ((values time).2.symm ▸ (by decide : (1 : Canonical) ≠ 0)))
    upperGeometric upperGeometric unitGeometric
    ((rfl : upperGeometric = RefinementProgram.geometricSum Facewise.upper.programs).trans
      (congrArg RefinementProgram.geometricSum Facewise.upper_programs))
    ((rfl : upperGeometric = RefinementProgram.geometricSum Facewise.upper.programs).trans
      (congrArg RefinementProgram.geometricSum Facewise.upper_programs))
    ((rfl : unitGeometric = RefinementProgram.geometricSum path.programs).trans
      (congrArg RefinementProgram.geometricSum word))
    upperIntegral.output upperIntegral.output unitIntegral.output
    upperComparison upperComparison unitComparison payment rfl
    Product.upperRadiusGeometric Product.upperRadiusGeometric unitRadiusGeometric rfl rfl rfl
    Product.upperRadius Product.upperRadius unitRadius rfl rfl rfl

/-- Retain the source comparison of the actual same completed product and factor Integrals. -/
private def retainedIncrement := retainedPair.1

/-- The new radius pair preserves the complete previous all-input source comparison value. -/
private theorem retainedIncrement_original : retainedIncrement =
    RationalCurve.Logarithm.Product.path_outputs_ofObservations
    (fun index : Fin 8 => Cayley.curve (coordinates.get index).polynomial) (fun _ => curve)
    differentials rightDerivatives productDerivatives
    Facewise.sourceProgram (fun _ => program) Facewise.sourceProgram
    Facewise.source_admitted right_admitted product_admitted
    (fun index time lower upper => (physical_admission index 0 time lower upper).1)
    (fun _ time _ _ => (values time).1.symm ▸ (by decide : (1 : Canonical) ≠ 0))
    (fun index time lower upper => (physical_admission index 0 time lower upper).2.1)
    (fun _ time _ _ => (values time).2.symm ▸ (by decide : (1 : Canonical) ≠ 0))
    [6, 7] Facewise.upper path Facewise.upper Facewise.upper_programs word Facewise.upper_programs
    upperIntegral unitIntegral upperIntegral upperGeometric unitGeometric upperGeometric rfl rfl rfl
    upperComparison unitComparison upperComparison rfl rfl rfl payment rfl := by
  have same := RefinementProgram.Admits.outputSum_real_add_ofObservations_source
    [6, 7] Facewise.sourceProgram Facewise.sourceProgram (fun _ => program)
    (fun index time => (productDerivatives.get index).tangent time /
      ((Cayley.curve (coordinates.get index).polynomial).mul curve).point time)
    (fun index time => (differentials.get index).tangent time /
      (Cayley.curve (coordinates.get index).polynomial).point time)
    (fun index time => (rightDerivatives.get index).tangent time /
      (curve).point time)
    (fun index _ => product_admitted index)
    (fun index _ => Facewise.source_admitted index) (fun index _ => right_admitted index)
    (fun index _ time lower upper => (differentials.get index).logarithmic_mul
      (rightDerivatives.get index) (productDerivatives.get index) time
      (physical_admission index 0 time lower upper).1 ((values time).1.symm ▸ (by decide : (1 : Canonical) ≠ 0))
      (physical_admission index 0 time lower upper).2.1
      ((values time).2.symm ▸ (by decide : (1 : Canonical) ≠ 0)))
    upperGeometric upperGeometric unitGeometric
    ((rfl : upperGeometric = RefinementProgram.geometricSum Facewise.upper.programs).trans
      (congrArg RefinementProgram.geometricSum Facewise.upper_programs))
    ((rfl : upperGeometric = RefinementProgram.geometricSum Facewise.upper.programs).trans
      (congrArg RefinementProgram.geometricSum Facewise.upper_programs))
    ((rfl : unitGeometric = RefinementProgram.geometricSum path.programs).trans
      (congrArg RefinementProgram.geometricSum word))
    upperIntegral.output upperIntegral.output unitIntegral.output
    upperComparison upperComparison unitComparison payment rfl
    Product.upperRadiusGeometric Product.upperRadiusGeometric unitRadiusGeometric rfl rfl rfl
    Product.upperRadius Product.upperRadius unitRadius rfl rfl rfl
  have source := RefinementProgram.Admits.outputSum_add_ofObservations_original
    [6, 7] Facewise.sourceProgram Facewise.sourceProgram (fun _ => program)
    (fun index time => (productDerivatives.get index).tangent time /
      ((Cayley.curve (coordinates.get index).polynomial).mul curve).point time)
    (fun index time => (differentials.get index).tangent time /
      (Cayley.curve (coordinates.get index).polynomial).point time)
    (fun index time => (rightDerivatives.get index).tangent time /
      (curve).point time)
    (fun index _ => product_admitted index)
    (fun index _ => Facewise.source_admitted index) (fun index _ => right_admitted index)
    (fun index _ time lower upper => (differentials.get index).logarithmic_mul
      (rightDerivatives.get index) (productDerivatives.get index) time
      (physical_admission index 0 time lower upper).1 ((values time).1.symm ▸ (by decide : (1 : Canonical) ≠ 0))
      (physical_admission index 0 time lower upper).2.1
      ((values time).2.symm ▸ (by decide : (1 : Canonical) ≠ 0)))
    upperGeometric upperGeometric unitGeometric
    ((rfl : upperGeometric = RefinementProgram.geometricSum Facewise.upper.programs).trans
      (congrArg RefinementProgram.geometricSum Facewise.upper_programs))
    ((rfl : upperGeometric = RefinementProgram.geometricSum Facewise.upper.programs).trans
      (congrArg RefinementProgram.geometricSum Facewise.upper_programs))
    ((rfl : unitGeometric = RefinementProgram.geometricSum path.programs).trans
      (congrArg RefinementProgram.geometricSum word))
    upperIntegral.output upperIntegral.output unitIntegral.output
    upperComparison upperComparison unitComparison payment rfl
  have old := RationalCurve.Logarithm.Product.path_outputs_ofObservations_original
    (fun index : Fin 8 => Cayley.curve (coordinates.get index).polynomial) (fun _ => curve)
    differentials rightDerivatives productDerivatives
    Facewise.sourceProgram (fun _ => program) Facewise.sourceProgram
    Facewise.source_admitted right_admitted product_admitted
    (fun index time lower upper => (physical_admission index 0 time lower upper).1)
    (fun _ time _ _ => (values time).1.symm ▸ (by decide : (1 : Canonical) ≠ 0))
    (fun index time lower upper => (physical_admission index 0 time lower upper).2.1)
    (fun _ time _ _ => (values time).2.symm ▸ (by decide : (1 : Canonical) ≠ 0))
    [6, 7] Facewise.upper path Facewise.upper Facewise.upper_programs word Facewise.upper_programs
    upperIntegral unitIntegral upperIntegral upperGeometric unitGeometric upperGeometric rfl rfl rfl
    upperComparison unitComparison upperComparison rfl rfl rfl payment rfl
  exact same.trans (source.trans old.symm)

/-- Genuine physical source admissions add the same saved exact-half norm-radius readings. -/
def radius_integral : Equivalence.NamedEquivalent Product.upperRadius.name
    (CoherentNamed.add Product.upperRadius unitRadius).name := retainedPair.2

/-- The radius comparison retains independent starts and the actual positive requested tolerance. -/
example (first last : Nat) (tolerance : Rational) (positive : 0 < tolerance) :
    first ≤ (radius_integral.compare first last tolerance positive).leftIndex ∧
      last ≤ (radius_integral.compare first last tolerance positive).rightIndex :=
  ⟨(radius_integral.compare first last tolerance positive).left_ge,
    (radius_integral.compare first last tolerance positive).right_ge⟩

/-- Genuine synchronized product admissions retain the existing public integral indices through saved readbacks. -/
def integral : Equivalence.NamedEquivalent Facewise.upper.integralSum.name
    (CoherentNamed.add Facewise.upper.integralSum path.integralSum).name := by
  have retained := retainedIncrement
  rewrite [upperIntegral.output_original, unitIntegral.output_original] at retained
  exact retained

/-- Every possible original unit-anchor output is zero, using its original guards and exact correction. -/
private theorem anchor_possible {candidate : Canonical}
    (possible : (outputs 0).name.process.Possible (outputs 0).name.state candidate) : candidate = 0 := by
  have factor : (charts.get (0 : Fin 4)).chart.factor = 1 := by
    rewrite [charts, DependentVector.ofFn_get]
    rfl
  have reduced : ∀ {value}, (Chart.Reduction.reduced (Name.Basic.Named.exact (vertex 0))
      (charts.get (0 : Fin 4)).chart.factor (charts.get (0 : Fin 4)).chart.denominatorApart).process.Possible
      (Chart.Reduction.reduced (Name.Basic.Named.exact (vertex 0))
        (charts.get (0 : Fin 4)).chart.factor (charts.get (0 : Fin 4)).chart.denominatorApart).state value →
      Norm.Basic.normSq value ≤ 0 := by
    intro value retained
    obtain ⟨numerator, denominator, first, last, reading⟩ := Chart.Reduction.reduced_possible _ _ _ retained
    change numerator = vertex 0 at first
    change denominator = vertex 0 at last
    cases first
    cases last
    rewrite [factor, (by decide : vertex 0 = (1 : Canonical))] at reading
    have zero : ((1 * 1 - 1) / (1 * 1 + 1) : Canonical) = 0 := by decide
    rewrite [zero] at reading
    rewrite [reading, Norm.Basic.normSq_zero]
    exact Purelib.Data.Rat.Fraction.Order.Basic.le_refl 0
  have correction : ∀ {value}, (charts.get (0 : Fin 4)).chart.correction.process.Possible
      (charts.get (0 : Fin 4)).chart.correction.state value → Norm.Basic.normSq (value - 0) ≤ 0 := by
    intro value retained
    change value = 0 at retained
    cases retained
    decide
  rewrite [output_readback 0] at possible
  have bound := Chart.Name.possible_near _ (charts.get (0 : Fin 4)).chart 0 0 0 reduced correction possible
  rewrite [Data.Gaussian.Basic.sub_zero] at bound
  have scalar : Norm.Basic.normSq candidate ≤ 0 := bound.trans (by decide)
  exact Norm.Basic.normSq_eq_zero.mp
    (Purelib.Data.Rat.Fraction.Order.Basic.le_antisymm _ _ scalar (Norm.Basic.normSq_nonneg candidate))

/-- The original cached unit output is operationally zero without rebuilding its chart or local source. -/
private def anchor_zero : Equivalence.NamedEquivalent (outputs 0).name (CoherentNamed.Coherence.exact 0).name :=
  Equivalence.Equivalent.of_constant_samples _ _ 0
    (fun stage => anchor_possible (Process.Sampling.witnessAt_possible_start (outputs 0).name.process
      (outputs 0).name.state stage)) (fun _ => rfl)

/-- The original initial product-source output is aligned with the sum of the two original factor starts. -/
private def initial : Equivalence.NamedEquivalent (outputs 0).name
    (CoherentNamed.add (outputs 0) (outputs 0)).name :=
  ((Congruence.coherentAdd_respects (outputs 0) (outputs 0) (outputs 0) (CoherentNamed.Coherence.exact 0)
    (Equivalence.NamedEquivalent.refl _) anchor_zero).trans (Arithmetic.Add.coherentAdd_zero_right (outputs 0))).symm

/-- The same completed FTCs preserve the original product-minus-input-sum initial discrepancy explicitly. -/
private def retainedInitial := upperIntegral.addDifferenceComparison upperIntegral unitIntegral retainedIncrement

/-- The genuine original unit-anchor alignment derives the original finishing product-source output relation. -/
private def retainedFinish := upperIntegral.finishAddComparison upperIntegral unitIntegral initial retainedIncrement

/-- The retained source and initial-anchor comparisons remain executable at arbitrary independent requested stages. -/
example (first last : Nat) (tolerance : Rational) (positive : 0 < tolerance) :
    first ≤ (retainedInitial.compare first last tolerance positive).leftIndex ∧
      last ≤ (retainedFinish.compare first last tolerance positive).rightIndex :=
  ⟨(retainedInitial.compare first last tolerance positive).left_ge,
    (retainedFinish.compare first last tolerance positive).right_ge⟩

/-- Both original factor inputs multiply to the same retained physical product-source and target input. -/
private def input : Equivalence.NamedEquivalent (CoherentNamed.Coherence.exact (vertex 1)).name
    (Name.Basic.Named.mul (CoherentNamed.Coherence.exact (vertex 1)).name
      (CoherentNamed.Coherence.exact (vertex 0)).name) := by
  have actual := Name.Coherent.Arithmetic.Product.Exact.exactMul_named_equivalent (vertex 1) (vertex 0)
  rewrite [(by decide : vertex 1 * vertex 0 = vertex 1)] at actual
  exact actual.symm

/-- Actual source addition and original primitive FTC identify the retained product discrepancy's transition.

The target is supplied with its original cached output. The two factor
branches and product-source branch are the original anchored owners; no
desired transition or period reading is an input.
-/
private def discrepancy (selected : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact (vertex 1)))
    (selectedOutput : CoherentNamed) (selected_eq : selectedOutput = selected.output) :=
  Chart.Product.discrepancy_of_integrals_add (charts.get 1) (charts.get 0) (charts.get 1) selected input
    (outputs 1) (outputs 0) (outputs 1) selectedOutput (output_readback 1) (output_readback 0)
    (output_readback 1) selected_eq (outputs 0) (outputs 0) (outputs 0)
    Facewise.upper path Facewise.upper initial integral

/-- The original constant-factor scan is retained at both physical word occurrences. -/
private def rightTurn := Lifted.sum (by decide : (0 : Rational) < 1) (fun _ : Fin 8 => comparison.traversal.turn) [6, 7]

/-- Both actual constant-factor occurrences have their computed zero signed displacement. -/
private theorem right_turn : rightTurn = Lifted.zero (by decide) := by
  dsimp only [rightTurn, Lifted.sum]
  rewrite [turn, Lifted.compose_zero, Lifted.compose_zero]
  rfl

/-- Adopt the original filling's computed plus-one correction with both actual factor-scan folds as indices. -/
private def correction : Lifted.ProductCorrection Classified.upperTurn rightTurn
    Classified.upperTurn Classified.targetTurn :=
  ⟨by rewrite [right_turn, Lifted.compose_zero]; rfl, Classified.correction⟩

/-- The product correction is exactly the original physical filling's computed coefficient. -/
theorem correction_value : correction.value = 1 := Classified.correction_value

/-- Actual physical product-source FTC and the retained finite filling derive the original nonzero product period. -/
def period : Equivalence.NamedEquivalent
    (Chart.Transition.productBranchDiscrepancy _ _ _ (charts.get 1) (charts.get 0) Classified.target).name
    (Coherent.Additive.Multiple.intMultiple correction.value Classified.period.2.integralSum).name :=
  (discrepancy Classified.target Classified.targetOutput rfl).trans Classified.original_period

/-- The original product law holds exactly when its actual geometry-selected filling correction is zero. -/
theorem law_iff : Nonempty (Equivalence.NamedEquivalent Classified.target.output.name
    (CoherentNamed.add (charts.get 1).output (charts.get 0).output).name) ↔ correction.value = 0 :=
  Circle.Logarithm.Period.equivalent_iff_of_reading Classified.seed Classified.period.1 Classified.period.2 rfl
    _ _ correction.value period

/-- The nonzero actual physical product correction rules out equality of these original selected branches. -/
theorem law_fails : ¬ Nonempty (Equivalence.NamedEquivalent Classified.target.output.name
    (CoherentNamed.add (charts.get 1).output (charts.get 0).output).name) := by
  intro same
  have zero := law_iff.mp same
  rewrite [correction_value] at zero
  cases zero

/-- The actual source-derived product discrepancy is operationally zero exactly at its computed integer zero. -/
theorem discrepancy_zero_iff : Equivalence.Zero.IsZero
    (Chart.Transition.productBranchDiscrepancy _ _ _ (charts.get 1) (charts.get 0) Classified.target) ↔
      correction.value = 0 :=
  Circle.Logarithm.Period.isZero_iff_of_reading Classified.seed Classified.period.1 Classified.period.2 rfl
    _ correction.value period

/-- The actual retained product discrepancy has one unique signed canonical-period coefficient. -/
theorem coefficient_unique (count : Int) (other : Equivalence.NamedEquivalent
    (Chart.Transition.productBranchDiscrepancy _ _ _ (charts.get 1) (charts.get 0) Classified.target).name
    (Coherent.Additive.Multiple.intMultiple count Classified.period.2.integralSum).name) : count = 1 :=
  (Circle.Logarithm.Period.coefficient_unique_of_readings Classified.seed Classified.period.1
    Classified.period.2 rfl _ count correction.value other period).trans correction_value

/-- A separately selected original target fold keeps the same actual lower outer scans with an empty prefix. -/
private def zeroTarget := Lifted.compose (Lifted.zero (by decide : (0 : Rational) < 1)) Classified.lowerTurn

/-- Compute the zero product correction from the actual independent outer scans and constant-factor occurrences. -/
private def zeroCorrection : Lifted.ProductCorrection Classified.upperTurn rightTurn Classified.upperTurn zeroTarget :=
  Lifted.ProductCorrection.ofProduct _ _ _ _ (by rewrite [right_turn, Lifted.compose_zero]; rfl)
    (by rewrite [zeroTarget, Lifted.zero_compose, Classified.outer_turns]; rfl)

/-- Retain the empty actual joining source word at its original anchored start output. -/
private def emptyPrefix : PrimitivePath (outputs 0) (outputs 0) := .nil (outputs 0)

/-- The same actual physical filling selects its zero coefficient and derives its unshifted transition period. -/
private def zeroReading := Circle.Logarithm.Period.transition_of_filling
  (owner := Quadrilateral.disk) (curves := Classified.sourceCurves) (referenceCurves := Classified.referenceCurves)
  Classified.sourcePreparations paths Classified.source_paths comparisons Classified.source_defined
  Quadrilateral.surface.incidence pairVertex path_endpoints unit_parameters opposite_paths (fun _ => false)
  certificates Facewise.refinedPrograms _ Facewise.face_samples Classified.admitted Classified.internalOpposite
  Classified.left prepared Classified.referenceComparisons Classified.reference_defined Facewise.sourceProgram
  Classified.reference_admitted Classified.pairs [6, 7] rfl Classified.partition Classified.opposite
  Classified.reference_reverse vertex Classified.source_points occurrence physical_endpoints 0 1
  Classified.left_endpoints Classified.reference_endpoints (by decide)
  CircleQuarterTurning.reduction0 CircleQuarterTurning.reduction1 CircleQuarterTurning.reduction2
  CircleQuarterTurning.reduction3 [] (Lifted.zero (by decide)) rfl zeroCorrection.correction
  (charts.get 1) (charts.get 1) rfl (outputs 1) (outputs 1) (output_readback 1) (output_readback 1)
  (outputs 0) (outputs 0) Facewise.upper Facewise.lower Facewise.upper_programs Facewise.lower_programs
  emptyPrefix Classified.seed Classified.period.1 (outputs 0) Classified.terminalOutput
  Classified.seed_output.symm Classified.terminal_output Classified.joining Classified.backward rfl
  Classified.joining_programs (charts.get 0) (charts.get 0) (output_readback 0) (output_readback 0) rfl rfl

/-- The original finite filling, rather than a proposed coefficient, derives the computed integer zero. -/
theorem zero_correction : zeroCorrection.value = 0 := zeroReading.property.1

/-- Genuine product-source addition and the same retained physical filling derive the zero product period. -/
def zero_period : Equivalence.NamedEquivalent
    (Chart.Transition.productBranchDiscrepancy _ _ _ (charts.get 1) (charts.get 0) (charts.get 1)).name
    (Coherent.Additive.Multiple.intMultiple zeroCorrection.value Classified.period.2.integralSum).name := by
  have actual := (discrepancy (charts.get 1) (outputs 1) (output_readback 1)).trans zeroReading.val
  rewrite [Classified.joining_integral] at actual
  exact actual

/-- The unshifted original product law holds exactly at its computed zero correction. -/
theorem zero_law_iff : Nonempty (Equivalence.NamedEquivalent (charts.get 1).output.name
    (CoherentNamed.add (charts.get 1).output (charts.get 0).output).name) ↔ zeroCorrection.value = 0 :=
  Circle.Logarithm.Period.equivalent_iff_of_reading Classified.seed Classified.period.1 Classified.period.2 rfl
    _ _ zeroCorrection.value zero_period

/-- The original unshifted physical product branches satisfy their operational product law. -/
theorem zero_law : Nonempty (Equivalence.NamedEquivalent (charts.get 1).output.name
    (CoherentNamed.add (charts.get 1).output (charts.get 0).output).name) := zero_law_iff.mpr zero_correction

/-- The same actual product-source branch discrepancy reads its genuine initial product-minus-input-sum value. -/
private def sourceDiscrepancy : Equivalence.NamedEquivalent
    (Chart.Transition.productBranchDiscrepancy _ _ _ (charts.get 1) (charts.get 0) (charts.get 1)).name
    (primitiveDifference (CoherentNamed.add (outputs 0) (outputs 0)) (outputs 0)).name := by
  have reading : Chart.Transition.productBranchDiscrepancy _ _ _
      (charts.get 1) (charts.get 0) (charts.get 1) =
      CoherentNamed.add (outputs 1) (CoherentNamed.neg (CoherentNamed.add (outputs 1) (outputs 0))) := by
    rewrite [output_readback 1, output_readback 0]
    rfl
  rewrite [reading]
  exact (Arithmetic.Add.coherentAdd_comm _ _).trans retainedInitial

/-- Original unit-anchor guards cancel that actual initial discrepancy, rather than an exponential-unit shortcut. -/
private def initialDiscrepancyZero : Equivalence.NamedEquivalent
    (primitiveDifference (CoherentNamed.add (outputs 0) (outputs 0)) (outputs 0)).name
    (CoherentNamed.Coherence.exact 0).name :=
  (primitiveDifference_respects (CoherentNamed.add (outputs 0) (outputs 0)) (outputs 0)
    (outputs 0) (outputs 0) initial.symm (Equivalence.NamedEquivalent.refl _)).trans
      (primitiveDifference_self_zero (outputs 0))

/-- Genuine physical product input and saved source/FTC comparisons construct the original exact product alignment. -/
private def sourceAlignment : Chart.Product.ProductAlignment _ _ _
    (charts.get 1) (charts.get 0) (charts.get 1) :=
  ⟨input, sourceDiscrepancy.trans initialDiscrepancyZero⟩

/-- The actual original aligned product is certified from its true physical sources and initial anchor. -/
example : Chart.Product.ProductAlignment _ _ _ (charts.get 1) (charts.get 0) (charts.get 1) := sourceAlignment

end Unit

end Product

end TestPurelib.Approximation.Gaussian.Logarithm.Filling
