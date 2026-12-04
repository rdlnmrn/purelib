module

import TestPurelib.Approximation.Gaussian.Logarithm.PolynomialPath
import Purelib.RationalFunctions.Curve.Logarithm.Admission
import Purelib.RationalFunctions.Curve.Logarithm.Product
import Purelib.RationalFunctions.Curve.Logarithm.Source.Word
import Purelib.Polynomial.Dense.Rational.CauchyIndex.Events.Prepare
import Purelib.RationalFunctions.Curve.Logarithm.Radius.Potentials
import Purelib.RationalFunctions.Curve.Canonical.Line.Logarithm
import Purelib.RationalFunctions.Curve.Logarithm.Angular.Primitive
import Purelib.RationalFunctions.Curve.Logarithm.Angular
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Map
import Purelib.Algebra.FiniteSum.Rational.Squares
import Purelib.Data.Rat.Interval.ConvexCombination
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.RationalFunctions.Ascending.Rational.Basic
import Purelib.RationalFunctions.Curve.Canonical.Circle.Source.Affine
import Purelib.Integration.Program.Comparison
import Purelib.Integration.Program.Gaussian.Combination
import Purelib.Integration.Program.Gaussian.Rational.Affine
import Purelib.Topology.Chain.PathBoundary
import Purelib.RationalFunctions.Curve.Product
import Purelib.RationalFunctions.Curve.Conjugate
import Purelib.RationalFunctions.Curve.Conjugate.Coordinates
import Purelib.RationalFunctions.Curve.Cayley
import Purelib.RationalFunctions.Curve.Turning.RationalMapScan
import Purelib.RationalFunctions.Curve.Turning.RationalMapProduct
import Purelib.RationalFunctions.Curve.Turning.RationalMapSynchronization
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Stationary
import Purelib.RationalFunctions.Curve.Turning.HalfPlane.Sources.Cover
import Purelib.RationalFunctions.Curve.Turning.HalfPlane.Sources.Cover.Chords
import Purelib.RationalFunctions.Curve.Turning.HalfPlane.Sources
import Purelib.RationalFunctions.Curve.Turning.HalfPlane.Canonical
import Purelib.RationalFunctions.Curve.Turning.Program
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Program.Cells
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Program.Tables
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Primitive.Path.Sample
import Purelib.Polynomial.Dense.Rational.Bounds.Lipschitz
import Purelib.Polynomial.Dense.Gaussian.Components
import Purelib.Polynomial.Dense.Gaussian.Components.Differential
import Purelib.Polynomial.Clearance.Pair.Enclosure
import Purelib.Approximation.Gaussian.Logarithm.Chart.Anchored.Reanchor
import Purelib.Approximation.Gaussian.Logarithm.Real.Progressive.Dyadic.LineCalibration
import Purelib.Data.Vector.Dependent
import Purelib.Data.Gaussian.RationalEmbedding
import Purelib.Tactic.Ring
import Purelib.Tactic.QuotientFreeOmega

/-!
# Nonconstant factor and product logarithm cells

Two forward occurrences of the nonlinear rational path and one occurrence of
its genuine product retain their own primitive programs, branches and mapped
scan banks. Their common identity parameter and physical product laws follow
from the original constructions and whole-cell admissions.
-/

namespace TestPurelib.Approximation.Gaussian.Logarithm.RationalMapProductCells

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational.Plane
open Purelib.Geometry.Rational.Plane.Turn.Path hiding coordinate
open Purelib.Polynomial
open Purelib.Polynomial.Ascending
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.RationalFunctions.Curve
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Curve.Canonical.Line.Logarithm
open Purelib.Approximation.Gaussian.Geometric
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Logarithm
open Purelib.Approximation.Gaussian.Logarithm.Chart.Exact
open Purelib.Integration.Path.Primitive
open Purelib.Integration
open Purelib.Integration.Partition
open Purelib.Topology.Chain
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
open Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared
open Purelib.Integration.Polynomial.Gaussian.Cell
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.RationalFunctions.Curve.RationalCurve
open Purelib.RationalFunctions.Curve.RationalCurve.Logarithm
open TestPurelib.Approximation.Gaussian.Logarithm.PolynomialPath

/-- The original factor source is the transported exact-one anchor output. -/
private theorem factorSeedOriginal : BranchAt.output source = Chart.Anchor.Unit.exactOneAnchor.output := by
  exact source_output

/-- The actual nonlinear logarithm cell, with its original branches and primitive, oriented forward. -/
private def factor := Cell.Oriented.forward cell

/-- The actual forward occurrence retains the original identity map literally. -/
example : Cell.Oriented.map factor = map := cell_map

/-- The original map reads each physical time on the unit parameter interval. -/
example (time : Rational) :
    (Cell.Oriented.map factor).eval (Cast.Path.ofCoordinate time) = Cast.Path.ofCoordinate time := by
  rw [show Cell.Oriented.map factor = map from cell_map]
  exact map_eval time

/-- The actual original formal map derivative is one. -/
example (time : Rational) :
    (Cell.Oriented.map factor).derivativeEval (Cast.Path.ofCoordinate time) = 1 := by
  rw [show Cell.Oriented.map factor = map from cell_map]
  exact map_derivative time

/-- The occurrence has the original forward orientation. -/
example : Cell.Oriented.isBackward factor = false := rfl

/-- Its retained primitive program admits the actual mapped logarithmic differential. -/
example : Admission differential (Cell.Oriented.primitive factor).program (Cell.Oriented.map factor) :=
  Cell.Oriented.admission factor

/-- The physical factor is nonconstant: its two original endpoint values differ. -/
example : curve.point 0 ≠ curve.point 1 := by
  rw [first_point, last_point]
  decide

/-- The factor admission supplies the original denominator and nonzero point on the physical unit interval. -/
private theorem factor_domain (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    curve.denominatorAt time ≠ 0 ∧ curve.point time ≠ 0 := by
  have actual := Cell.Oriented.admission factor 0 time lower upper
  rw [show Cell.Oriented.map factor = map from cell_map, map_eval time] at actual
  exact ⟨actual.1, actual.2.1⟩

/-- The actual product retains both original numerator and denominator factors. -/
private def square := curve.mul curve

/-- Retain the actual product derivative cache. -/
private def squareDifferential := Differential.ofCurve square

/-- The product has its own defined, nonzero physical point on the whole unit interval. -/
private theorem square_domain (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    square.denominatorAt time ≠ 0 ∧ square.point time ≠ 0 := by
  have domain := factor_domain time lower upper
  exact ⟨denominatorAt_mul_ne curve curve time domain.1 domain.1,
    point_mul_ne curve curve time domain.1 domain.1 domain.2 domain.2⟩

/-- The retained product differential is the sum of the two actual factor differentials. -/
example (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    squareDifferential.tangent time / square.point time =
      differential.tangent time / curve.point time + differential.tangent time / curve.point time := by
  have domain := factor_domain time lower upper
  exact differential.logarithmic_mul differential squareDifferential time domain.1 domain.1 domain.2 domain.2

/-- The actual product starts at one and ends at the square of the original terminal point. -/
example : square.point 0 = 1 ∧ square.point 1 = curve.point 1 * curve.point 1 := by
  constructor
  · rw [show square = curve.mul curve from rfl,
      point_mul curve curve 0 (factor_domain 0 (by decide) (by decide)).1
        (factor_domain 0 (by decide) (by decide)).1, first_point]
    decide
  · exact point_mul curve curve 1 (factor_domain 1 (by decide) (by decide)).1
      (factor_domain 1 (by decide) (by decide)).1

/-- The square begins at the original unit point. -/
private theorem square_first : square.point 0 = 1 := by
  rw [show square = curve.mul curve from rfl,
    point_mul curve curve 0 (factor_domain 0 (by decide) (by decide)).1
      (factor_domain 0 (by decide) (by decide)).1, first_point]
  decide

/-- The square has its actual terminal physical point. -/
private theorem square_last : square.point 1 = (⟨25 / 9, 0⟩ : Canonical) := by
  rw [show square = curve.mul curve from rfl,
    point_mul curve curve 1 (factor_domain 1 (by decide) (by decide)).1
      (factor_domain 1 (by decide) (by decide)).1, last_point]
  decide

/-- The product starts with the actual factor seed chart transported to its identical physical point. -/
private def squareSource : BranchAt square := BranchAt.onCurve source square 0 (by
  rw [source_time, first_point, square_first])

/-- The original factor endpoint is nonzero. -/
private theorem factor_target_nonzero : curve.point target.1 ≠ 0 := by
  rw [target_time]
  exact (factor_domain 1 (by decide) (by decide)).2

/-- The actual product endpoint is in the original target chart's reanchoring domain. -/
private theorem square_target_denominator :
    (curve.point target.1)⁻¹ * square.point 1 + 1 ≠ 0 := by
  rw [target_time, last_point, square_last]
  decide

/-- The product endpoint's reduced coordinate lies in the genuine source disk. -/
private theorem square_target_bound :
    Norm.Basic.normSq (((curve.point target.1)⁻¹ * square.point 1 - 1) /
      ((curve.point target.1)⁻¹ * square.point 1 + 1)) ≤ 1 / 9 := by
  rw [target_time, last_point, square_last]
  decide

/-- The product terminal branch retains a genuine reanchor of the original factor target chart. -/
private def squareTarget : BranchAt square := BranchAt.ofChart 1
  ((BranchAt.chart target).reanchorExact factor_target_nonzero (square.point 1)
    square_target_denominator square_target_bound)

/-- The actual product branches retain the physical unit endpoints. -/
example : squareSource.1 = 0 ∧ squareTarget.1 = 1 := ⟨rfl, rfl⟩

/-- Cache the actual reduced coordinate of the reanchored product endpoint. -/
private def squareReduced := Reconstruction.exactReducedValue (square.point 1) (BranchAt.chart squareTarget).chart

/-- The actual continuation's reduced endpoint is one quarter. -/
private theorem squareReduced_eq : squareReduced = (⟨1 / 4, 0⟩ : Canonical) := by
  change ((curve.point target.1)⁻¹ * square.point 1 - 1) /
    ((curve.point target.1)⁻¹ * square.point 1 + 1) = _
  rw [target_time, last_point, square_last]
  decide

/-- The product continuation retains one original source coordinate for every stage. -/
private def squareCoordinate := Spatial.Coordinate.build 0 squareReduced

/-- Each stage is constructed from the same retained product continuation coordinate. -/
private def squareStages (depth : Nat) := Local.Primitive.Stage.build squareCoordinate depth

/-- The original reanchor primitive joins the factor target to the actual product target. -/
private def continuation : PrimitiveEdge (BranchAt.output target) (BranchAt.output squareTarget) :=
  ((BranchAt.chart target).reanchorExactEdge factor_target_nonzero (square.point 1)
    square_target_denominator square_target_bound (BranchAt.chart squareTarget) rfl squareStages).castEndpoints
      (BranchAt.output_eq target).symm (BranchAt.output_eq squareTarget).symm

/-- The original continuation uses exactly its retained affine source cell at each stage. -/
private theorem continuation_singleton (depth : Nat) :
    ∃ model, (continuation.program.model depth).cells = [model] := by
  rw (config := {transparency := .default}) [continuation, PrimitiveEdge.castEndpoints_program,
    Chart.Anchored.AnchoredChart.reanchorExactEdge_program, Local.Primitive.program_model]
  exact ⟨(squareStages depth).pullback.model, rfl⟩

/-- The continuation admits its actual affine reduced-coordinate differential. -/
private theorem continuation_admits : continuation.program.Admits (fun time =>
    squareReduced * (2 / (1 - (Purelib.Geometry.Rational.Affine.line 0 squareReduced time) ^ 2))) := by
  intro depth
  rw (config := {transparency := .default}) [continuation, PrimitiveEdge.castEndpoints_program,
    Chart.Anchored.AnchoredChart.reanchorExactEdge_program, Local.Primitive.program_model]
  refine ⟨(squareStages depth).pullback.model, rfl, ?_⟩
  intro time lower upper
  have paid := (squareStages depth).weighted_cell_differential_error_le (by decide)
    (Reconstruction.exactReducedValue_disk (square.point 1) (BranchAt.chart squareTarget).chart)
    time lower upper
  simpa only [Basic.sub_zero, Cast.Path.ofCoordinate] using paid

/-- The continuation admits the same quarter-coordinate affine differential as the factor source. -/
private theorem continuation_quarter_admits : continuation.program.Admits (fun time =>
    (⟨1 / 4, 0⟩ : Canonical) *
      (2 / (1 - (Purelib.Geometry.Rational.Affine.line 0 ⟨1 / 4, 0⟩ time) ^ 2))) := by
  apply continuation_admits.congr
  intro time _ _
  rw [squareReduced_eq]

/-- The original affine reanchor admits its own retained quarter-coordinate stages. -/
private theorem original_quarter_admits : originalEdge.program.Admits (fun time =>
    (⟨1 / 4, 0⟩ : Canonical) *
      (2 / (1 - (Purelib.Geometry.Rational.Affine.line 0 ⟨1 / 4, 0⟩ time) ^ 2))) :=
  RefinementProgram.Admits.ofCells originalEdge.program _ original_edge_singleton original_affine_error

/-- The two independently retained reanchor programs admit the same whole-cell coefficient. -/
private def originalContinuationComparison :=
  original_quarter_admits.output_equivalent continuation_quarter_admits

/-- The nonlinear factor and the independent continuation have equivalent actual outputs. -/
private def factorContinuationComparison :=
  (Cell.primitive cell).integral_eq_difference.trans
    (originalEdge.integral_eq_difference.symm.trans originalContinuationComparison)

/-- The factor primitive and genuine product continuation retain their original order and endpoint owners. -/
private def continuationPath : PrimitivePath (BranchAt.output source) (BranchAt.output squareTarget) :=
  .cons (Cell.primitive cell) (.cons continuation (.nil _))

/-- The continuation path retains each original primitive program in order. -/
example : continuationPath.programs = [(Cell.primitive cell).program, continuation.program] := rfl

/-- The original factor's genuine singleton stages admit its physical logarithmic differential. -/
private theorem factor_admits : (Cell.primitive cell).program.Admits
    (fun time => differential.tangent time / curve.point time) := by
  apply (Cell.admits cell cell_primitive_singleton).congr
  intro time _ _
  rw [cell_map, map_eval, map_derivative, Basic.mul_one]
  rfl

/-- The independently retained product program scales the original singleton factor models. -/
private def squareProgram := (Cell.primitive cell).program.scale 2

/-- The product's source program keeps the actual scaled singleton at every stage. -/
private theorem squareProgram_singletons (stage : Nat) :
    ∃ model, (squareProgram.model stage).cells = [model] := by
  obtain ⟨model, original⟩ := cell_primitive_singleton stage
  refine ⟨model.scale 2, ?_⟩
  change ((Cell.primitive cell).program.model stage).cells.map (fun item => item.scale 2) = _
  rw [original]
  rfl

/-- The scaled source program admits the actual product logarithmic differential at each physical time. -/
private theorem square_admits : squareProgram.Admits
    (fun time => squareDifferential.tangent time / square.point time) := by
  apply (factor_admits.scale 2).congr
  intro time lower upper
  have domain := factor_domain time lower upper
  have product : squareDifferential.tangent time / square.point time =
      differential.tangent time / curve.point time + differential.tangent time / curve.point time :=
    differential.logarithmic_mul differential squareDifferential time domain.1 domain.1 domain.2 domain.2
  calc
    _ = differential.tangent time / curve.point time + differential.tangent time / curve.point time := by ring1
    _ = _ := product.symm

/-- The genuine physical product rule compares the three retained source outputs. -/
private def squareOutput := Product.program_output differential differential squareDifferential
  (Cell.primitive cell).program (Cell.primitive cell).program squareProgram
  factor_admits factor_admits square_admits
  (fun time lower upper => (factor_domain time lower upper).1)
  (fun time lower upper => (factor_domain time lower upper).1)
  (fun time lower upper => (factor_domain time lower upper).2)
  (fun time lower upper => (factor_domain time lower upper).2)

/-- The independently admitted continuation identifies the actual product endpoint difference. -/
private def squareMeaning : Equivalence.NamedEquivalent squareProgram.output.name
    (primitiveDifference (BranchAt.output squareSource) (BranchAt.output squareTarget)).name := by
  have source_eq : BranchAt.output squareSource = BranchAt.output source := by
    exact BranchAt.onCurve_output source square 0 _
  rw [source_eq]
  apply squareOutput.trans
  apply (Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence.coherentAdd_respects
    _ _ _ _ (Equivalence.NamedEquivalent.refl _) factorContinuationComparison).trans
  apply (Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence.coherentAdd_respects
    _ _ _ _ (Cell.primitive cell).integral_eq_difference continuation.integral_eq_difference).trans
  exact primitiveDifference_compose _ _ _

/-- The actual product program and its endpoint certificate form one retained edge. -/
private def squareEdge : PrimitiveEdge (BranchAt.output squareSource) (BranchAt.output squareTarget) :=
  ⟨squareProgram, squareMeaning⟩

/-- The actual product source covers the same literal unit parameter interval. -/
private theorem square_parameterization : Parameterization map squareSource.1 squareTarget.1 := by
  have original := cell.property.1
  change Parameterization (Cell.map cell) source.1 target.1 at original
  rw [cell_map, source_time, target_time] at original
  exact original

/-- The original product program pays its physical mapped logarithmic differential at every stage. -/
private theorem square_admission : Admission squareDifferential squareEdge.program map := by
  intro depth time lower upper
  rw [map_eval]
  refine ⟨(square_domain time lower upper).1, (square_domain time lower upper).2, ?_⟩
  intro model member
  have admitted := square_admits depth
  obtain ⟨retained, cells, paid⟩ := admitted
  change model ∈ (squareProgram.model depth).cells at member
  rw [cells] at member
  cases member with
  | head =>
    rw [map_derivative, Basic.mul_one]
    exact paid time lower upper
  | tail _ absent => cases absent

/-- The genuine product cell retains its own physical curve, endpoints, edge and scaled program. -/
private def squareCell : Cell squareDifferential squareSource squareTarget :=
  Cell.ofData squareDifferential squareSource squareTarget (map, squareEdge)
    ⟨square_parameterization, square_admission⟩

/-- The forward product occurrence retains the actual product cell. -/
private def squareFactor := Cell.Oriented.forward squareCell

/-- The product occurrence retains the original physical unit parameter map. -/
example : Cell.Oriented.map squareFactor = map := rfl

/-- The product occurrence retains its own original singleton program. -/
private theorem squareFactor_singletons (stage : Nat) :
    ∃ model, ((Cell.Oriented.primitive squareFactor).program.model stage).cells = [model] := by
  rw [squareFactor, Cell.Oriented.forward_primitive]
  rw (config := {transparency := .default}) [squareCell, Cell.ofData_primitive]
  change ∃ model, (squareProgram.model stage).cells = [model]
  exact squareProgram_singletons stage

/-- The product occurrence is oriented forward. -/
example : Cell.Oriented.isBackward squareFactor = false := rfl

/-- Prepare the actual product curve and retain its original differential and cleared path. -/
private def squarePrepared := Turning.Prepared.ofDifferential squareDifferential 0 1

/-- Enclose both coordinates of the product's original cleared path on its physical interval. -/
private def squareEnclosure := Clearance.Pair.Enclosure.Components.prepare
  squarePrepared.edge.realPart squarePrepared.edge.imagPart (⟨0, 1, by decide⟩ : Data.Rat.Interval.Bounds)

/-- The original cleared product path has a positive finite whole-interval clearance. -/
private def squareClearance : Clearance.Pair.Basic.Certificate
    squarePrepared.edge.realPart squarePrepared.edge.imagPart (⟨0, 1, by decide⟩ : Data.Rat.Interval.Bounds) where
  bound := squareEnclosure.normFloor
  positive := by decide +kernel
  lower := fun _ inside => squareEnclosure.normFloor_le inside

/-- Construct a whole physical scan from the supplied original clearance and preparation. -/
private def wholeScan {path : RationalCurve} (prepared : Turning.Prepared path 0 1)
    (clearance : Clearance.Pair.Basic.Certificate prepared.edge.realPart prepared.edge.imagPart
      (⟨0, 1, by decide⟩ : Data.Rat.Interval.Bounds)) : Winding.Comparison prepared.edge 1 := by
  have proper : prepared.edge.start < prepared.edge.stop := by
    rw [prepared.edge_start, prepared.edge_stop]
    decide
  apply Winding.Comparison.ofClearance _ (by decide) proper
  refine ⟨clearance.bound, clearance.positive, ?_⟩
  intro time inside
  apply clearance.lower time
  change prepared.edge.start ≤ time ∧ time ≤ prepared.edge.stop at inside
  rw [prepared.edge_start, prepared.edge_stop] at inside
  exact inside

/-- The independently scanned product retains its actual cleared path and clearance. -/
@[irreducible] private def squareWhole := wholeScan squarePrepared squareClearance

/-- Prepare the factor using its original differential and its physical unit interval. -/
private def factorPrepared := Turning.Prepared.ofDifferential differential 0 1

/-- Enclose both coordinates of the original factor's cleared path. -/
private def factorEnclosure := Clearance.Pair.Enclosure.Components.prepare
  factorPrepared.edge.realPart factorPrepared.edge.imagPart (⟨0, 1, by decide⟩ : Data.Rat.Interval.Bounds)

/-- The original factor's cleared path has its own positive finite clearance. -/
private def factorClearance : Clearance.Pair.Basic.Certificate
    factorPrepared.edge.realPart factorPrepared.edge.imagPart (⟨0, 1, by decide⟩ : Data.Rat.Interval.Bounds) where
  bound := factorEnclosure.normFloor
  positive := by decide +kernel
  lower := fun _ inside => factorEnclosure.normFloor_le inside

/-- The factor's whole scan is built from its own original prepared path and clearance. -/
@[irreducible] private def factorWhole := wholeScan factorPrepared factorClearance

/-- The actual factor cell forms a one-occurrence word with its original nonzero terminal point. -/
private def factorWord : Word.Oriented factorPrepared.differential source [target] :=
  .cons factor (.nil _ factor_target_nonzero)

/-- The genuine product cell forms its own one-occurrence word. -/
private def squareWord : Word.Oriented squarePrepared.differential squareSource [squareTarget] :=
  .cons squareFactor (.nil _ (square_domain 1 (by decide) (by decide)).2)

/-- The sole index of a one-occurrence word is its original first position. -/
private theorem onlyIndex (index : Fin 1) : index = ⟨0, by decide⟩ := by
  rcases index with ⟨index, bound⟩
  cases index with
  | zero => rfl
  | succ index => exact False.elim (Nat.not_lt_zero index (Nat.lt_of_succ_lt_succ bound))

/-- A single actual forward cell and its nonzero endpoint form an indexed word. -/
private def oneWord {path : RationalCurve} (prepared : Turning.Prepared path 0 1)
    (first last : BranchAt path) (item : Cell prepared.differential first last)
    (lastNonzero : path.point last.1 ≠ 0) : Word.Oriented prepared.differential first [last] :=
  .cons (Cell.Oriented.forward item) (.nil _ lastNonzero)

/-- A forward unit word has the actual strict endpoint orientation at its one occurrence. -/
private theorem oneStrict {path : RationalCurve} (prepared : Turning.Prepared path 0 1)
    (first last : BranchAt path) (item : Cell prepared.differential first last)
    (lastNonzero : path.point last.1 ≠ 0) (firstTime : first.1 = 0) (lastTime : last.1 = 1)
    (index : Fin 1) (_different :
      ((oneWord prepared first last item lastNonzero).sourceIndex index).1 ≠
      ((oneWord prepared first last item lastNonzero).targetIndex index).1) :
    Cell.Oriented.Strict
      ((oneWord prepared first last item lastNonzero).step index) := by
  rw [onlyIndex index]
  change first.1 < last.1
  rw [firstTime, lastTime]
  decide

/-- The original source of a unit word lies in the whole scan's retained interval. -/
private theorem oneSourceInside {path : RationalCurve} (prepared : Turning.Prepared path 0 1)
    (first last : BranchAt path) (item : Cell prepared.differential first last)
    (lastNonzero : path.point last.1 ≠ 0) (firstTime : first.1 = 0)
    (whole : Winding.Comparison prepared.edge 1) (index : Fin 1) :
    whole.interval.Contains
      ((oneWord prepared first last item lastNonzero).sourceIndex index).1 := by
  rw [onlyIndex index]
  change whole.interval.Contains first.1
  have start := whole.start_eq.trans prepared.edge_start
  rw [firstTime]
  exact ⟨start.le, start.symm.le.trans whole.interval.valid⟩

/-- The original target of a unit word lies in the whole scan's retained interval. -/
private theorem oneTargetInside {path : RationalCurve} (prepared : Turning.Prepared path 0 1)
    (first last : BranchAt path) (item : Cell prepared.differential first last)
    (lastNonzero : path.point last.1 ≠ 0) (lastTime : last.1 = 1)
    (whole : Winding.Comparison prepared.edge 1) (index : Fin 1) :
    whole.interval.Contains
      ((oneWord prepared first last item lastNonzero).targetIndex index).1 := by
  rw [onlyIndex index]
  change whole.interval.Contains last.1
  have stop := whole.stop_eq.trans prepared.edge_stop
  rw [lastTime]
  exact ⟨whole.interval.valid.trans stop.le, stop.symm.le⟩

/-- Materialize the one original occurrence using its own whole scan and original cell. -/
private def oneBank {path : RationalCurve} (prepared : Turning.Prepared path 0 1)
    (first last : BranchAt path) (item : Cell prepared.differential first last)
    (lastNonzero : path.point last.1 ≠ 0) (firstTime : first.1 = 0) (lastTime : last.1 = 1)
    (whole : Winding.Comparison prepared.edge 1) :=
  Word.Oriented.restrictionBank prepared whole (oneWord prepared first last item lastNonzero)
    (oneStrict prepared first last item lastNonzero firstTime lastTime)
    (oneSourceInside prepared first last item lastNonzero firstTime whole)
    (oneTargetInside prepared first last item lastNonzero lastTime whole)

/-- The factor's original word retains its independently built restriction bank. -/
@[irreducible] private def factorBank := oneBank factorPrepared source target cell factor_target_nonzero
  source_time target_time factorWhole

/-- The product's actual word retains its own independently built restriction bank. -/
@[irreducible] private def squareBank := oneBank squarePrepared squareSource squareTarget squareCell
  (square_domain 1 (by decide) (by decide)).2 rfl rfl squareWhole

/-- Retain the factor's actual mapped occurrence and its original cached entry. -/
@[irreducible] private def factorOccurrence := factorBank.mappedOccurrence ⟨0, by decide⟩

/-- Retain the product's separately scanned mapped occurrence and original cached entry. -/
@[irreducible] private def squareOccurrence := squareBank.mappedOccurrence ⟨0, by decide⟩

/-- The second factor keeps its own unit-scaled source program. -/
private def secondProgram := (Cell.primitive cell).program.scale 1

/-- Every second-factor stage retains its own unit-scaled singleton source model. -/
private theorem second_singletons (stage : Nat) :
    ∃ model, (secondProgram.model stage).cells = [model] := by
  obtain ⟨model, original⟩ := cell_primitive_singleton stage
  refine ⟨model.scale 1, ?_⟩
  change ((Cell.primitive cell).program.model stage).cells.map (fun item => item.scale 1) = _
  rw [original]
  rfl

/-- The second source program admits the actual whole-cell factor differential. -/
private theorem second_admits : secondProgram.Admits
    (fun time => differential.tangent time / curve.point time) := by
  apply (factor_admits.scale 1).congr
  intro time _ _
  exact Basic.one_mul _

/-- The second program's whole-cell admission derives its original endpoint certificate. -/
private def secondMeaning : Equivalence.NamedEquivalent secondProgram.output.name
    (primitiveDifference (BranchAt.output source) (BranchAt.output target)).name :=
  (second_admits.output_equivalent factor_admits).trans (Cell.primitive cell).integral_eq_difference

/-- The second factor retains its own actual source program and original branch endpoints. -/
private def secondEdge : PrimitiveEdge (BranchAt.output source) (BranchAt.output target) :=
  ⟨secondProgram, secondMeaning⟩

/-- The second factor program admits the original physical map and curve differential. -/
private theorem second_admission : Admission differential secondEdge.program map := by
  intro depth time lower upper
  rw [map_eval]
  refine ⟨(factor_domain time lower upper).1, (factor_domain time lower upper).2, ?_⟩
  intro model member
  obtain ⟨retained, cells, paid⟩ := second_admits depth
  change model ∈ (secondProgram.model depth).cells at member
  rw [cells] at member
  cases member with
  | head =>
    rw [map_derivative, Basic.mul_one]
    exact paid time lower upper
  | tail _ absent => cases absent

/-- The second physical factor cell has its own program, edge and admission. -/
private def secondCell : Cell differential source target :=
  Cell.ofData differential source target (map, secondEdge) ⟨by
    have actual := cell.property.1
    change Parameterization (Cell.map cell) source.1 target.1 at actual
    rw [cell_map] at actual
    exact actual, second_admission⟩

/-- The second factor is its own actual forward occurrence. -/
private def secondFactor := Cell.Oriented.forward secondCell

/-- The second original cell forms its own one-occurrence word. -/
private def secondWord : Word.Oriented factorPrepared.differential source [target] :=
  .cons secondFactor (.nil _ factor_target_nonzero)

/-- The second factor's actual mapped program has its own singleton models. -/
private theorem secondFactor_singletons (stage : Nat) :
    ∃ model, ((Cell.Oriented.primitive secondFactor).program.model stage).cells = [model] := by
  rw (config := {transparency := .default})
    [secondFactor, Cell.Oriented.forward_primitive, secondCell, Cell.ofData_primitive]
  change ∃ model, (secondProgram.model stage).cells = [model]
  exact second_singletons stage

/-- The second factor retains the original identity map and forward orientation. -/
example : Cell.Oriented.map secondFactor = map ∧ Cell.Oriented.isBackward secondFactor = false := ⟨rfl, rfl⟩

/-- The second factor performs its own early-success scan of the original prepared edge. -/
@[irreducible] private def secondWhole : Winding.Comparison factorPrepared.edge 1 := by
  have proper : factorPrepared.edge.start < factorPrepared.edge.stop := by
    rw [factorPrepared.edge_start, factorPrepared.edge_stop]
    decide
  apply Winding.Comparison.scan _ (by decide) proper
  refine ⟨factorClearance.bound, factorClearance.positive, ?_⟩
  intro time inside
  apply factorClearance.lower time
  change factorPrepared.edge.start ≤ time ∧ time ≤ factorPrepared.edge.stop at inside
  rw [factorPrepared.edge_start, factorPrepared.edge_stop] at inside
  exact inside

/-- The second factor keeps its own original bank and scanned occurrence. -/
@[irreducible] private def secondBank := oneBank factorPrepared source target secondCell factor_target_nonzero
  source_time target_time secondWhole

/-- The second factor's retained mapped occurrence is produced from its own bank. -/
@[irreducible] private def secondOccurrence := secondBank.mappedOccurrence ⟨0, by decide⟩

/-- The first factor's actual oriented source has its original singleton stage. -/
private theorem factor_singletons (stage : Nat) :
    ∃ model, ((Cell.Oriented.primitive factor).program.model stage).cells = [model] := by
  rw [factor, Cell.Oriented.forward_primitive]
  exact cell_primitive_singleton stage

/-- Each actual occurrence admits its own mapped differential using its own singleton stage. -/
example := Cell.Oriented.admits factor factor_singletons
example := Cell.Oriented.admits secondFactor secondFactor_singletons
example := Cell.Oriented.admits squareFactor squareFactor_singletons

/-- The actual three maps read the same literal physical unit parameter. -/
example (time : Rational) :
    (Cell.Oriented.map factor).eval (Cast.Path.ofCoordinate time) = Cast.Path.ofCoordinate time ∧
    (Cell.Oriented.map secondFactor).eval (Cast.Path.ofCoordinate time) = Cast.Path.ofCoordinate time ∧
    (Cell.Oriented.map squareFactor).eval (Cast.Path.ofCoordinate time) = Cast.Path.ofCoordinate time := by
  rw [show Cell.Oriented.map factor = map from cell_map]
  change map.eval (Cast.Path.ofCoordinate time) = _ ∧ map.eval (Cast.Path.ofCoordinate time) = _ ∧
    map.eval (Cast.Path.ofCoordinate time) = _
  exact ⟨map_eval time, map_eval time, map_eval time⟩

/-- The product occurrence is nonconstant at its original physical endpoints. -/
example : square.point 0 ≠ square.point 1 := by
  rw [square_first, square_last]
  decide

/-- The second factor's source programme is the original unit-scaled programme. -/
private theorem secondFactor_program : (Cell.Oriented.primitive secondFactor).program = secondProgram := by
  rw (config := {transparency := .default})
    [secondFactor, Cell.Oriented.forward_primitive, secondCell, Cell.ofData_primitive]
  rfl

/-- The product's source programme is the original doubled programme. -/
private theorem squareFactor_program : (Cell.Oriented.primitive squareFactor).program = squareProgram := by
  rw (config := {transparency := .default})
    [squareFactor, Cell.Oriented.forward_primitive, squareCell, Cell.ofData_primitive]
  rfl

/-- Intervals with the same original endpoints are the same retained interval. -/
private theorem sameBounds {left right : Data.Rat.Interval.Bounds}
    (lower : left.lower = right.lower) (upper : left.upper = right.upper) : left = right := by
  cases left with
  | mk l₁ u₁ p₁ =>
    cases right with
    | mk l₂ u₂ p₂ =>
      cases lower
      cases upper
      rfl

/-- Independently scanned unit paths retain the same physical interval. -/
private theorem scanInterval {leftCurve rightCurve : RationalCurve}
    (left : Turning.Prepared leftCurve 0 1) (right : Turning.Prepared rightCurve 0 1)
    (leftScan : Winding.Comparison left.edge 1) (rightScan : Winding.Comparison right.edge 1) :
    rightScan.interval = leftScan.interval :=
  sameBounds ((rightScan.start_eq.trans right.edge_start).trans (leftScan.start_eq.trans left.edge_start).symm)
    ((rightScan.stop_eq.trans right.edge_stop).trans (leftScan.stop_eq.trans left.edge_stop).symm)

/-- The original unit word begins at its prepared edge's initial time. -/
private theorem oneFirst {path : RationalCurve} (prepared : Turning.Prepared path 0 1)
    (first : BranchAt path) (firstTime : first.1 = 0) : first.1 = prepared.edge.start :=
  firstTime.trans prepared.edge_start.symm

/-- The original unit word ends at its prepared edge's terminal time. -/
private theorem oneLast {path : RationalCurve} (prepared : Turning.Prepared path 0 1)
    (first last : BranchAt path) (item : Cell prepared.differential first last)
    (lastNonzero : path.point last.1 ≠ 0) (lastTime : last.1 = 1) :
    (Word.Oriented.terminal (oneWord prepared first last item lastNonzero)).1 = prepared.edge.stop := by
  change last.1 = prepared.edge.stop
  exact lastTime.trans prepared.edge_stop.symm

/-- The first original bank starts with the actual initial ray of its own scan. -/
private def factorInitial : Turn.Lifted 1 :=
  Turn.Lifted.positiveTurn (by decide) factorWhole.traversal.initial.direction

/-- The second original bank starts with the actual initial ray of its independent scan. -/
private def secondInitial : Turn.Lifted 1 :=
  Turn.Lifted.positiveTurn (by decide) secondWhole.traversal.initial.direction

/-- The product bank starts with the actual initial ray of its independent scan. -/
private def squareInitial : Turn.Lifted 1 :=
  Turn.Lifted.positiveTurn (by decide) squareWhole.traversal.initial.direction

/-- Construct the first original word's sequential lift from its saved bank. -/
private def factorBranches := factorBank.sequential
  (oneFirst factorPrepared source source_time)
  (oneLast factorPrepared source target cell factor_target_nonzero target_time) factorInitial rfl

/-- The completed integral retains the original factor word and its ordered primitive programs. -/
private def factorIntegral : PrimitivePath.Integral
    (factorWord.primitiveTo factorWord.terminal rfl) :=
  (factorWord.primitiveTo factorWord.terminal rfl).prepareIntegral

/-- The factor integral's geometry is the fold of its actual ordered original programs. -/
private def factorGeometric :=
  RefinementProgram.geometricSum (factorWord.primitiveTo factorWord.terminal rfl).programs

/-- The completed factor integral compares its own saved output with that same geometric fold. -/
private def factorSourceComparison := factorIntegral.geometricComparison factorGeometric rfl

/-- The second word retains its own completed integral and original primitive path. -/
private def secondIntegral : PrimitivePath.Integral
    (secondWord.primitiveTo secondWord.terminal rfl) :=
  (secondWord.primitiveTo secondWord.terminal rfl).prepareIntegral

/-- The second integral's geometric fold uses its unit-scaled occurrence program. -/
private def secondGeometric :=
  RefinementProgram.geometricSum (secondWord.primitiveTo secondWord.terminal rfl).programs

/-- The second integral compares its own output with its retained geometric fold. -/
private def secondSourceComparison := secondIntegral.geometricComparison secondGeometric rfl

/-- The product word retains its own completed integral and original primitive path. -/
private def squareIntegral : PrimitivePath.Integral
    (squareWord.primitiveTo squareWord.terminal rfl) :=
  (squareWord.primitiveTo squareWord.terminal rfl).prepareIntegral

/-- The product integral's geometric fold uses its own product occurrence program. -/
private def squareGeometric :=
  RefinementProgram.geometricSum (squareWord.primitiveTo squareWord.terminal rfl).programs

/-- The product integral compares its saved output with its own geometric fold. -/
private def squareSourceComparison := squareIntegral.geometricComparison squareGeometric rfl

/-- The product integral retains the actual product program as its ordered head. -/
example : squareIntegral.heads = [squareProgram.output] := by
  have actual := squareIntegral.heads_original
  rw [Word.Oriented.primitiveTo_programs] at actual
  cases actual with
  | cons first rest =>
    cases rest
    cases first
    exact congrArg List.singleton (congrArg RefinementProgram.output squareFactor_program)

/-- The product integral's output is the sum of its original ordered programmes. -/
example : squareIntegral.output = (squareWord.primitiveTo squareWord.terminal rfl).integralSum :=
  squareIntegral.output_original

/-- The second integral's ordered heads retain the second occurrence's program. -/
example : secondIntegral.heads = [(Cell.Oriented.primitive secondFactor).program.output] := by
  have actual := secondIntegral.heads_original
  rw [Word.Oriented.primitiveTo_programs] at actual
  cases actual with
  | cons first rest =>
    cases rest
    cases first
    rfl

/-- The completed integral's program heads come from the original factor occurrence. -/
example : factorIntegral.heads = [(Cell.Oriented.primitive factor).program.output] := by
  have actual := factorIntegral.heads_original
  rw [Word.Oriented.primitiveTo_programs] at actual
  cases actual with
  | cons first rest =>
    cases rest
    cases first
    rfl

open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Polynomial.Dense.Rational.Bounds
open Purelib.Data.Rat.Geometric
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source

/-- The factor's actual whole-scan cover retains its original ordered physical leaves. -/
private def factorLeaves := factorWhole.traversal.cover.leaves

/-- Each physical interval is read from its own occurrence in the retained cover. -/
private def factorPhysical (index : Fin factorLeaves.length) : Integration.Partition.Interval :=
  (factorLeaves[index.val]'index.isLt).interval

/-- The factor's original cleared coordinate derivatives. -/
private def factorPartials := factorPrepared.edge.derivatives

/-- Horner bounds retain the real coordinate on the actual scanned interval. -/
private def factorReal := Lipschitz.denseHornerSqBounds factorPrepared.edge.realPart factorWhole.interval

/-- Horner bounds retain the imaginary coordinate on the actual scanned interval. -/
private def factorImaginary := Lipschitz.denseHornerSqBounds factorPrepared.edge.imagPart factorWhole.interval

/-- Horner bounds retain the real partial on the actual scanned interval. -/
private def factorRealDerivative := Lipschitz.denseHornerSqBounds (factorPartials.get 0) factorWhole.interval

/-- Horner bounds retain the imaginary partial on the actual scanned interval. -/
private def factorImaginaryDerivative := Lipschitz.denseHornerSqBounds (factorPartials.get 1) factorWhole.interval

/-- The original cover's strict leaf certificates provide its ordered floor inventory. -/
private def factorFloors := factorLeaves.map (fun leaf => leaf.2.pivotCertificate.squaredFloor)

/-- The shared floor is selected from the same retained cover's certificates. -/
private def factorFloor := Data.Rat.List.Minimum.positiveMinimum factorFloors

/-- The turning expression uses the original prepared path and partials. -/
private def factorRaw := factorPrepared.turningExpression factorPartials 1

/-- The whole and leaf sources use the same reciprocal of the shared coordinate bound. -/
private def factorReciprocal := (factorReal.value + factorImaginary.value)⁻¹

/-- The whole and leaf sources share the same finite contraction block. -/
private def factorBlock := Contraction.block factorFloor (factorReal.value + factorImaginary.value)

/-- The original physical interval starts inside the original scan interval. -/
private theorem factorScanInitial : factorWhole.interval.Contains 0 := by
  have first := factorWhole.start_eq.trans factorPrepared.edge_start
  exact ⟨first.le, first.symm.le.trans factorWhole.interval.valid⟩

/-- The original physical interval ends inside the original scan interval. -/
private theorem factorScanTerminal : factorWhole.interval.Contains 1 := by
  have last := factorWhole.stop_eq.trans factorPrepared.edge_stop
  exact ⟨factorWhole.interval.valid.trans last.le, last.symm.le⟩

/-- The original scan's cover owns its whole and ordered leaf angular sources.

The coordinate bounds, derivatives, floor, reciprocal and contraction
block are shared across the complete retained source bank.
-/
private def factorCoverSources := CoverSources.prepare
  factorPrepared factorWhole.interval factorWhole.traversal.cover factorLeaves rfl factorPhysical (fun _ => rfl)
  factorPartials factorReal factorImaginary factorRealDerivative factorImaginaryDerivative rfl rfl rfl rfl
  factorScanInitial factorScanTerminal factorFloors rfl factorFloor rfl factorRaw rfl factorReciprocal rfl
  factorBlock rfl

/-- The second scan retains its own ordered cover leaves. -/
private def secondLeaves := secondWhole.traversal.cover.leaves

/-- Read each physical interval from the second scan's actual cover. -/
private def secondPhysical (index : Fin secondLeaves.length) : Integration.Partition.Interval :=
  (secondLeaves[index.val]'index.isLt).interval

/-- Bound the prepared real coordinate on the second scan interval. -/
private def secondReal := Lipschitz.denseHornerSqBounds factorPrepared.edge.realPart secondWhole.interval

/-- Bound the prepared imaginary coordinate on the second scan interval. -/
private def secondImaginary := Lipschitz.denseHornerSqBounds factorPrepared.edge.imagPart secondWhole.interval

/-- Bound the real partial on the second scan interval. -/
private def secondRealDerivative := Lipschitz.denseHornerSqBounds (factorPartials.get 0) secondWhole.interval

/-- Bound the imaginary partial on the second scan interval. -/
private def secondImaginaryDerivative := Lipschitz.denseHornerSqBounds (factorPartials.get 1) secondWhole.interval

/-- Retain the second cover's ordered strict floors. -/
private def secondFloors := secondLeaves.map (fun leaf => leaf.2.pivotCertificate.squaredFloor)

/-- Select the shared floor from the second cover's own leaves. -/
private def secondFloor := Data.Rat.List.Minimum.positiveMinimum secondFloors

/-- The second source bank uses this reciprocal of its coordinate bound. -/
private def secondReciprocal := (secondReal.value + secondImaginary.value)⁻¹

/-- The second source bank uses this contraction block. -/
private def secondBlock := Contraction.block secondFloor (secondReal.value + secondImaginary.value)

/-- The physical initial endpoint belongs to the second scan interval. -/
private theorem secondScanInitial : secondWhole.interval.Contains 0 := by
  have first := secondWhole.start_eq.trans factorPrepared.edge_start
  exact ⟨first.le, first.symm.le.trans secondWhole.interval.valid⟩

/-- The physical terminal endpoint belongs to the second scan interval. -/
private theorem secondScanTerminal : secondWhole.interval.Contains 1 := by
  have last := secondWhole.stop_eq.trans factorPrepared.edge_stop
  exact ⟨secondWhole.interval.valid.trans last.le, last.symm.le⟩

/-- Prepare the angular sources from the second scan's actual cover and bounds. -/
private def secondCoverSources := CoverSources.prepare
  factorPrepared secondWhole.interval secondWhole.traversal.cover secondLeaves rfl secondPhysical (fun _ => rfl)
  factorPartials secondReal secondImaginary secondRealDerivative secondImaginaryDerivative rfl rfl rfl rfl
  secondScanInitial secondScanTerminal secondFloors rfl secondFloor rfl factorRaw rfl secondReciprocal rfl
  secondBlock rfl

/-- The product scan retains its own ordered physical leaves. -/
private def squareLeaves := squareWhole.traversal.cover.leaves

/-- Read a physical interval from the product scan's actual cover. -/
private def squarePhysical (index : Fin squareLeaves.length) : Integration.Partition.Interval :=
  (squareLeaves[index.val]'index.isLt).interval

/-- The product's cleared coordinate derivatives belong to its own prepared path. -/
private def squarePartials := squarePrepared.edge.derivatives

/-- Bound the product's real coordinate on its scanned interval. -/
private def squareReal := Lipschitz.denseHornerSqBounds squarePrepared.edge.realPart squareWhole.interval

/-- Bound the product's imaginary coordinate on its scanned interval. -/
private def squareImaginary := Lipschitz.denseHornerSqBounds squarePrepared.edge.imagPart squareWhole.interval

/-- Bound the product's real partial on its scanned interval. -/
private def squareRealDerivative := Lipschitz.denseHornerSqBounds (squarePartials.get 0) squareWhole.interval

/-- Bound the product's imaginary partial on its scanned interval. -/
private def squareImaginaryDerivative := Lipschitz.denseHornerSqBounds (squarePartials.get 1) squareWhole.interval

/-- Retain the product cover's ordered strict floors. -/
private def squareFloors := squareLeaves.map (fun leaf => leaf.2.pivotCertificate.squaredFloor)

/-- Select the shared floor from the product cover's own leaves. -/
private def squareFloor := Data.Rat.List.Minimum.positiveMinimum squareFloors

/-- The product turning expression uses its own prepared path and partials. -/
private def squareRaw := squarePrepared.turningExpression squarePartials 1

/-- The product sources use the reciprocal of their own coordinate bound. -/
private def squareReciprocal := (squareReal.value + squareImaginary.value)⁻¹

/-- The product sources use this contraction block. -/
private def squareBlock := Contraction.block squareFloor (squareReal.value + squareImaginary.value)

/-- The product's initial physical endpoint belongs to its scan interval. -/
private theorem squareScanInitial : squareWhole.interval.Contains 0 := by
  have first := squareWhole.start_eq.trans squarePrepared.edge_start
  exact ⟨first.le, first.symm.le.trans squareWhole.interval.valid⟩

/-- The product's terminal physical endpoint belongs to its scan interval. -/
private theorem squareScanTerminal : squareWhole.interval.Contains 1 := by
  have last := squareWhole.stop_eq.trans squarePrepared.edge_stop
  exact ⟨squareWhole.interval.valid.trans last.le, last.symm.le⟩

/-- Prepare angular sources from the product scan's original cover and bounds. -/
private def squareCoverSources := CoverSources.prepare
  squarePrepared squareWhole.interval squareWhole.traversal.cover squareLeaves rfl squarePhysical (fun _ => rfl)
  squarePartials squareReal squareImaginary squareRealDerivative squareImaginaryDerivative rfl rfl rfl rfl
  squareScanInitial squareScanTerminal squareFloors rfl squareFloor rfl squareRaw rfl squareReciprocal rfl
  squareBlock rfl

/-- The product source bank retains its own scan's ordered leaf inventory. -/
example : squareLeaves = squareWhole.traversal.cover.leaves := squareCoverSources.leaves_original

/-- The second word's sole occurrence retains its own singleton model. -/
private theorem secondWordSingletons (index : Fin 1) (stage : Nat) : ∃ model,
    ((Cell.Oriented.primitive (secondWord.step index)).program.model stage).cells = [model] := by
  rw [onlyIndex index]
  exact secondFactor_singletons stage

/-- The actual factor word has its original singleton model at its only occurrence. -/
private theorem factorWordSingletons (index : Fin 1) (stage : Nat) : ∃ model,
    ((Cell.Oriented.primitive (factorWord.step index)).program.model stage).cells = [model] := by
  rw [onlyIndex index]
  exact factor_singletons stage

/-- The original factor occurrence uses physical time as its normalized parameter. -/
private theorem factorParameterOriginal (index : Fin 1) (time : Rational) :
    time = (1 : Rational) *
      (((Cell.Oriented.map (factorWord.step index)).eval (Cast.Path.ofCoordinate time)).re - 0) := by
  rw [onlyIndex index]
  change time = (1 : Rational) * (((Cell.Oriented.map factor).eval (Cast.Path.ofCoordinate time)).re - 0)
  rw [show Cell.Oriented.map factor = map from cell_map, map_eval]
  change time = (1 : Rational) * (time - 0)
  ring1

/-- The formal derivative of the original normalized parameter is one. -/
private theorem factorTangentOriginal (index : Fin 1) (time : Rational) :
    (1 : Rational) = (1 : Rational) *
      ((Cell.Oriented.map (factorWord.step index)).derivativeEval (Cast.Path.ofCoordinate time)).re := by
  rw [onlyIndex index]
  change (1 : Rational) = (1 : Rational) *
    ((Cell.Oriented.map factor).derivativeEval (Cast.Path.ofCoordinate time)).re
  rw [show Cell.Oriented.map factor = map from cell_map, map_derivative]
  decide

/-- The imaginary projection is computed from the factor integral's own geometric fold. -/
private def factorProjected := (Geometric.GeometricApproximation.exact Constants.inverseTwoI).mul
  (factorGeometric.sub factorGeometric.conj)

/-- Compare the actual factor integral and its imaginary projection with the same whole-cover source.

The one original identity parameter and its formal derivative pay the
finite tangent, displacement and remainder bounds. The integral, source
geometry, whole source and output are the already retained objects.
-/
private def factorSourceMeaning := Word.Oriented.imaginary_whole_outputs_ofObservations
  factorPrepared factorWord factorWord.positions rfl factorPartials rfl factorRaw rfl
  factorFloor (factorReal.value + factorImaginary.value)
  ((1 - 0) ^ 2 * ((factorReal.value + factorImaginary.value) *
    (factorRealDerivative.value + factorImaginaryDerivative.value)))
  factorCoverSources.whole
  (by
    intro time lower upper
    have same : (0 : Rational) + (1 - 0) * time = time := by ring1
    rw [same]
    exact (factor_domain time lower upper).1)
  factorWordSingletons source_time target_time 1 (by decide) (by decide)
  (fun _ time => time) (fun _ _ => 1)
  (fun index time _ _ => factorParameterOriginal index time)
  (fun index time _ _ => factorTangentOriginal index time)
  (fun _ _ lower upper => ⟨lower, upper⟩)
  (fun _ => 1) (fun _ => 1) (fun _ => 0)
  (by intro _ _ _ _; decide)
  (by intro _ x y _ _ _ _; have same : (1 : Rational) * (x - y) ^ 2 = (x - y) ^ 2 := by ring1
      rw [same])
  (by intro _ x y _ _ _ _; have same : (x - y - (1 : Rational) * (x - y)) ^ 2 = 0 := by ring1
      rw [same, Rat.Fraction.Field.zero_mul_direct])
  (factorWord.primitiveTo factorWord.terminal rfl) rfl factorIntegral factorGeometric
  factorCoverSources.whole.program.geometric factorProjected rfl factorSourceComparison rfl rfl
  factorCoverSources.output factorCoverSources.output_original rfl

/-- The second occurrence reads physical time through its own retained map. -/
private theorem secondParameterOriginal (index : Fin 1) (time : Rational) :
    time = (1 : Rational) *
      (((Cell.Oriented.map (secondWord.step index)).eval (Cast.Path.ofCoordinate time)).re - 0) := by
  rw [onlyIndex index]
  change time = (1 : Rational) * ((map.eval (Cast.Path.ofCoordinate time)).re - 0)
  rw [map_eval]
  change time = (1 : Rational) * (time - 0)
  ring1

/-- The second occurrence's normalized parameter has its original unit derivative. -/
private theorem secondTangentOriginal (index : Fin 1) (time : Rational) :
    (1 : Rational) = (1 : Rational) *
      ((Cell.Oriented.map (secondWord.step index)).derivativeEval (Cast.Path.ofCoordinate time)).re := by
  rw [onlyIndex index]
  change (1 : Rational) = (1 : Rational) * (map.derivativeEval (Cast.Path.ofCoordinate time)).re
  rw [map_derivative]
  decide

/-- The second integral's imaginary projection uses its own geometric fold. -/
private def secondProjected := (Geometric.GeometricApproximation.exact Constants.inverseTwoI).mul
  (secondGeometric.sub secondGeometric.conj)

/-- Compare the second integral's projection with its own scan-cover whole source. -/
private def secondSourceMeaning := Word.Oriented.imaginary_whole_outputs_ofObservations
  factorPrepared secondWord secondWord.positions rfl factorPartials rfl factorRaw rfl
  secondFloor (secondReal.value + secondImaginary.value)
  ((1 - 0) ^ 2 * ((secondReal.value + secondImaginary.value) *
    (secondRealDerivative.value + secondImaginaryDerivative.value)))
  secondCoverSources.whole
  (by
    intro time lower upper
    have same : (0 : Rational) + (1 - 0) * time = time := by ring1
    rw [same]
    exact (factor_domain time lower upper).1)
  secondWordSingletons source_time target_time 1 (by decide) (by decide)
  (fun _ time => time) (fun _ _ => 1)
  (fun index time _ _ => secondParameterOriginal index time)
  (fun index time _ _ => secondTangentOriginal index time)
  (fun _ _ lower upper => ⟨lower, upper⟩)
  (fun _ => 1) (fun _ => 1) (fun _ => 0)
  (by intro _ _ _ _; decide)
  (by intro _ x y _ _ _ _; have same : (1 : Rational) * (x - y) ^ 2 = (x - y) ^ 2 := by ring1
      rw [same])
  (by intro _ x y _ _ _ _; have same : (x - y - (1 : Rational) * (x - y)) ^ 2 = 0 := by ring1
      rw [same, Rat.Fraction.Field.zero_mul_direct])
  (secondWord.primitiveTo secondWord.terminal rfl) rfl secondIntegral secondGeometric
  secondCoverSources.whole.program.geometric secondProjected rfl secondSourceComparison rfl rfl
  secondCoverSources.output secondCoverSources.output_original rfl

/-- Every second-cover leaf lies in the original factor's defined domain. -/
private theorem secondLeafDefined (index : Fin secondLeaves.length) (time : Rational)
    (inside : (secondLeaves[index.val]'index.isLt).1.Contains time) : curve.denominatorAt time ≠ 0 := by
  have bounds := secondWhole.traversal.cover.leaves_bounds _ (List.getElem_mem index.isLt)
  have whole : secondWhole.interval.Contains time := ⟨bounds.1.trans inside.1, inside.2.trans bounds.2⟩
  exact (factor_domain time ((secondWhole.start_eq.trans factorPrepared.edge_start).symm.le.trans whole.1)
    (whole.2.trans (secondWhole.stop_eq.trans factorPrepared.edge_stop).le)).1

/-- Prepare the second cover's own endpoint chords and their scans. -/
private def secondChords := CoverSources.Chords.prepareQuadratic secondCoverSources
  1 (by decide) secondLeafDefined

/-- Normalize each original physical leaf interval in its retained occurrence order. -/
private def factorNormalized := List.ofFn (fun index : Fin factorLeaves.length =>
  Partition.Affine.normalize ⟨0, 1⟩ 1 (by decide) (factorPhysical index))

/-- The normalized interval word retains the exact original leaf count. -/
private theorem factorNormalized_length : factorNormalized.length = factorLeaves.length :=
  Data.List.OfFn.Basic.length_ofFn

/-- The ordered source-program word belongs to the actual retained cover bank. -/
private def factorLeafWord := factorCoverSources.word

/-- The retained source-program word supplies its own geometric fold. -/
private def factorLeafGeometric := RefinementProgram.geometricSum factorLeafWord

/-- The original whole-cover source compares with its actual ordered leaf-output fold.

This uses the same factor scan, source bank, interval normalizations,
saved output heads and genuine factor domain as the whole-source comparison.
-/
private def factorCoverComparison := factorCoverSources.output_equivalent_ofObservations
  (positive := Rat.Fraction.Cast.Order.natCast_pos_direct (n := 1) (Nat.zero_lt_succ 0))
  factorPartials rfl rfl (factorWhole.start_eq.trans factorPrepared.edge_start)
  (factorWhole.stop_eq.trans factorPrepared.edge_stop) (by decide)
  (by
    intro time lower upper
    have same : (0 : Rational) + (1 - 0) * time = time := by ring1
    rw [same]
    exact (factor_domain time lower upper).1)
  1 (by decide) factorNormalized factorNormalized_length
  (fun index => Data.List.OfFn.Basic.getElem_ofFn _ (Fin.cast factorNormalized_length index) index.isLt)
  factorLeafWord rfl factorCoverSources.outputSum factorCoverSources.outputSum_original
  factorCoverSources.whole.program.geometric factorLeafGeometric rfl rfl

/-- The original factor integral's imaginary projection reaches its own cover leaf-output fold. -/
private def factorCoveredMeaning := factorSourceMeaning.2.trans factorCoverComparison

/-- The original cover factory retains both completed comparisons and their exact operands. -/
private def factorCoveredPair := Word.Oriented.imaginary_cover_outputs_ofObservations
  (prepared := factorPrepared) (word := factorWord) (positions := factorWord.positions) (positionsOriginal := rfl)
  (partials := factorPartials) (partialsOriginal := rfl) (raw := factorRaw) (rawOriginal := rfl)
  (defined := by
    intro time lower upper
    have same : (0 : Rational) + (1 - 0) * time = time := by ring1
    rw [same]
    exact (factor_domain time lower upper).1)
  (singletons := factorWordSingletons) (firstOriginal := source_time) (lastOriginal := target_time)
  (factor := 1) (factorOriginal := by decide) (spanNonzero := by decide)
  (parameter := fun _ time => time) (tangent := fun _ _ => 1)
  (parameterOriginal := fun index time _ _ => factorParameterOriginal index time)
  (tangentOriginal := fun index time _ _ => factorTangentOriginal index time)
  (inside := fun _ _ lower upper => ⟨lower, upper⟩)
  (tangentBound := fun _ => 1) (displacementBound := fun _ => 1) (remainderBound := fun _ => 0)
  (tangent_le := by intro _ _ _ _; decide)
  (displacement := by
    intro _ x y _ _ _ _
    have same : (1 : Rational) * (x - y) ^ 2 = (x - y) ^ 2 := by ring1
    rw [same])
  (remainder := by
    intro _ x y _ _ _ _
    have same : (x - y - (1 : Rational) * (x - y)) ^ 2 = 0 := by ring1
    rw [same, Rat.Fraction.Field.zero_mul_direct])
  (path := factorWord.primitiveTo factorWord.terminal rfl) (pathOriginal := rfl) (integral := factorIntegral)
  (sourceGeometric := factorGeometric) (referenceGeometric := factorCoverSources.whole.program.geometric)
  (projected := factorProjected) (sourceOriginal := rfl) (sourceComparison := factorSourceComparison)
  (comparisonOriginal := rfl) (projectionOriginal := rfl) (bank := factorCoverSources)
  (referenceGeometricOriginal := rfl) (sourceMeaning := factorSourceMeaning)
  (initial := factorWhole.start_eq.trans factorPrepared.edge_start)
  (terminal := factorWhole.stop_eq.trans factorPrepared.edge_stop) (proper := by decide)
  (reciprocal := 1) (reciprocalOriginal := by decide)
  (normalized := factorNormalized) (countOriginal := factorNormalized_length)
  (normalizedOriginal := fun index => Data.List.OfFn.Basic.getElem_ofFn _
    (Fin.cast factorNormalized_length index) index.isLt)
  (coverWord := factorLeafWord) (coverWordOriginal := rfl)
  (leafOutput := factorCoverSources.outputSum) (leafOutputOriginal := factorCoverSources.outputSum_original)
  (leafGeometric := factorLeafGeometric) (leafGeometricOriginal := rfl)
  (coverComparison := factorCoverComparison) rfl rfl

/-- The original cover factory's projected component is the saved source-to-leaf composition. -/
example : factorCoveredPair.2 = factorCoveredMeaning :=
  congrArg Prod.snd (Word.Oriented.imaginary_cover_outputs_ofObservations_original rfl rfl)

/-- Normalize each original physical leaf interval in its retained occurrence order. -/
private def secondNormalized := List.ofFn (fun index : Fin secondLeaves.length =>
  Partition.Affine.normalize ⟨0, 1⟩ 1 (by decide) (secondPhysical index))

/-- The normalized interval word retains the exact original leaf count. -/
private theorem secondNormalized_length : secondNormalized.length = secondLeaves.length :=
  Data.List.OfFn.Basic.length_ofFn

/-- The ordered source-program word belongs to the actual retained cover bank. -/
private def secondLeafWord := secondCoverSources.word

/-- The retained source-program word supplies its own geometric fold. -/
private def secondLeafGeometric := RefinementProgram.geometricSum secondLeafWord

/-- The original whole-cover source compares with its actual ordered leaf-output fold.

This uses the same second scan, source bank, interval normalizations,
saved output heads and genuine factor domain as the whole-source comparison.
-/
private def secondCoverComparison := secondCoverSources.output_equivalent_ofObservations
  (positive := Rat.Fraction.Cast.Order.natCast_pos_direct (n := 1) (Nat.zero_lt_succ 0))
  factorPartials rfl rfl (secondWhole.start_eq.trans factorPrepared.edge_start)
  (secondWhole.stop_eq.trans factorPrepared.edge_stop) (by decide)
  (by
    intro time lower upper
    have same : (0 : Rational) + (1 - 0) * time = time := by ring1
    rw [same]
    exact (factor_domain time lower upper).1)
  1 (by decide) secondNormalized secondNormalized_length
  (fun index => Data.List.OfFn.Basic.getElem_ofFn _ (Fin.cast secondNormalized_length index) index.isLt)
  secondLeafWord rfl secondCoverSources.outputSum secondCoverSources.outputSum_original
  secondCoverSources.whole.program.geometric secondLeafGeometric rfl rfl

/-- The second factor integral's imaginary projection reaches its own cover leaf-output fold. -/
private def secondCoveredMeaning := secondSourceMeaning.2.trans secondCoverComparison

/-- The original cover factory retains both completed comparisons and their exact operands. -/
private def secondCoveredPair := Word.Oriented.imaginary_cover_outputs_ofObservations
  (prepared := factorPrepared) (word := secondWord) (positions := secondWord.positions) (positionsOriginal := rfl)
  (partials := factorPartials) (partialsOriginal := rfl) (raw := factorRaw) (rawOriginal := rfl)
  (defined := by
    intro time lower upper
    have same : (0 : Rational) + (1 - 0) * time = time := by ring1
    rw [same]
    exact (factor_domain time lower upper).1)
  (singletons := secondWordSingletons) (firstOriginal := source_time) (lastOriginal := target_time)
  (factor := 1) (factorOriginal := by decide) (spanNonzero := by decide)
  (parameter := fun _ time => time) (tangent := fun _ _ => 1)
  (parameterOriginal := fun index time _ _ => secondParameterOriginal index time)
  (tangentOriginal := fun index time _ _ => secondTangentOriginal index time)
  (inside := fun _ _ lower upper => ⟨lower, upper⟩)
  (tangentBound := fun _ => 1) (displacementBound := fun _ => 1) (remainderBound := fun _ => 0)
  (tangent_le := by intro _ _ _ _; decide)
  (displacement := by
    intro _ x y _ _ _ _
    have same : (1 : Rational) * (x - y) ^ 2 = (x - y) ^ 2 := by ring1
    rw [same])
  (remainder := by
    intro _ x y _ _ _ _
    have same : (x - y - (1 : Rational) * (x - y)) ^ 2 = 0 := by ring1
    rw [same, Rat.Fraction.Field.zero_mul_direct])
  (path := secondWord.primitiveTo secondWord.terminal rfl) (pathOriginal := rfl) (integral := secondIntegral)
  (sourceGeometric := secondGeometric) (referenceGeometric := secondCoverSources.whole.program.geometric)
  (projected := secondProjected) (sourceOriginal := rfl) (sourceComparison := secondSourceComparison)
  (comparisonOriginal := rfl) (projectionOriginal := rfl) (bank := secondCoverSources)
  (referenceGeometricOriginal := rfl) (sourceMeaning := secondSourceMeaning)
  (initial := secondWhole.start_eq.trans factorPrepared.edge_start)
  (terminal := secondWhole.stop_eq.trans factorPrepared.edge_stop) (proper := by decide)
  (reciprocal := 1) (reciprocalOriginal := by decide)
  (normalized := secondNormalized) (countOriginal := secondNormalized_length)
  (normalizedOriginal := fun index => Data.List.OfFn.Basic.getElem_ofFn _
    (Fin.cast secondNormalized_length index) index.isLt)
  (coverWord := secondLeafWord) (coverWordOriginal := rfl)
  (leafOutput := secondCoverSources.outputSum) (leafOutputOriginal := secondCoverSources.outputSum_original)
  (leafGeometric := secondLeafGeometric) (leafGeometricOriginal := rfl)
  (coverComparison := secondCoverComparison) rfl rfl

/-- The original cover factory's projected component is the saved source-to-leaf composition. -/
example : secondCoveredPair.2 = secondCoveredMeaning :=
  congrArg Prod.snd (Word.Oriented.imaginary_cover_outputs_ofObservations_original rfl rfl)

/-- The square word's sole occurrence retains its own singleton model. -/
private theorem squareWordSingletons (index : Fin 1) (stage : Nat) : ∃ model,
    ((Cell.Oriented.primitive (squareWord.step index)).program.model stage).cells = [model] := by
  rw [onlyIndex index]
  exact squareFactor_singletons stage

/-- The square occurrence reads physical time through its own retained map. -/
private theorem squareParameterOriginal (index : Fin 1) (time : Rational) :
    time = (1 : Rational) *
      (((Cell.Oriented.map (squareWord.step index)).eval (Cast.Path.ofCoordinate time)).re - 0) := by
  rw [onlyIndex index]
  change time = (1 : Rational) * ((map.eval (Cast.Path.ofCoordinate time)).re - 0)
  rw [map_eval]
  change time = (1 : Rational) * (time - 0)
  ring1

/-- The square occurrence's normalized parameter has its original unit derivative. -/
private theorem squareTangentOriginal (index : Fin 1) (time : Rational) :
    (1 : Rational) = (1 : Rational) *
      ((Cell.Oriented.map (squareWord.step index)).derivativeEval (Cast.Path.ofCoordinate time)).re := by
  rw [onlyIndex index]
  change (1 : Rational) = (1 : Rational) * (map.derivativeEval (Cast.Path.ofCoordinate time)).re
  rw [map_derivative]
  decide

/-- The square integral's imaginary projection uses its own geometric fold. -/
private def squareProjected := (Geometric.GeometricApproximation.exact Constants.inverseTwoI).mul
  (squareGeometric.sub squareGeometric.conj)

/-- Compare the square integral's projection with its own scan-cover whole source. -/
private def squareSourceMeaning := Word.Oriented.imaginary_whole_outputs_ofObservations
  squarePrepared squareWord squareWord.positions rfl squarePartials rfl squareRaw rfl
  squareFloor (squareReal.value + squareImaginary.value)
  ((1 - 0) ^ 2 * ((squareReal.value + squareImaginary.value) *
    (squareRealDerivative.value + squareImaginaryDerivative.value)))
  squareCoverSources.whole
  (by
    intro time lower upper
    have same : (0 : Rational) + (1 - 0) * time = time := by ring1
    rw [same]
    exact (square_domain time lower upper).1)
  squareWordSingletons rfl rfl 1 (by decide) (by decide)
  (fun _ time => time) (fun _ _ => 1)
  (fun index time _ _ => squareParameterOriginal index time)
  (fun index time _ _ => squareTangentOriginal index time)
  (fun _ _ lower upper => ⟨lower, upper⟩)
  (fun _ => 1) (fun _ => 1) (fun _ => 0)
  (by intro _ _ _ _; decide)
  (by intro _ x y _ _ _ _; have same : (1 : Rational) * (x - y) ^ 2 = (x - y) ^ 2 := by ring1
      rw [same])
  (by intro _ x y _ _ _ _; have same : (x - y - (1 : Rational) * (x - y)) ^ 2 = 0 := by ring1
      rw [same, Rat.Fraction.Field.zero_mul_direct])
  (squareWord.primitiveTo squareWord.terminal rfl) rfl squareIntegral squareGeometric
  squareCoverSources.whole.program.geometric squareProjected rfl squareSourceComparison rfl rfl
  squareCoverSources.output squareCoverSources.output_original rfl

/-- Every square-cover leaf lies in the original product's defined domain. -/
private theorem squareLeafDefined (index : Fin squareLeaves.length) (time : Rational)
    (inside : (squareLeaves[index.val]'index.isLt).1.Contains time) : square.denominatorAt time ≠ 0 := by
  have bounds := squareWhole.traversal.cover.leaves_bounds _ (List.getElem_mem index.isLt)
  have whole : squareWhole.interval.Contains time := ⟨bounds.1.trans inside.1, inside.2.trans bounds.2⟩
  exact (square_domain time ((squareWhole.start_eq.trans squarePrepared.edge_start).symm.le.trans whole.1)
    (whole.2.trans (squareWhole.stop_eq.trans squarePrepared.edge_stop).le)).1

/-- Prepare the square cover's own endpoint chords and their scans. -/
private def squareChords := CoverSources.Chords.prepareQuadratic squareCoverSources
  1 (by decide) squareLeafDefined

/-- Normalize each original physical leaf interval in its retained occurrence order. -/
private def squareNormalized := List.ofFn (fun index : Fin squareLeaves.length =>
  Partition.Affine.normalize ⟨0, 1⟩ 1 (by decide) (squarePhysical index))

/-- The normalized interval word retains the exact original leaf count. -/
private theorem squareNormalized_length : squareNormalized.length = squareLeaves.length :=
  Data.List.OfFn.Basic.length_ofFn

/-- The ordered source-program word belongs to the actual retained cover bank. -/
private def squareLeafWord := squareCoverSources.word

/-- The retained source-program word supplies its own geometric fold. -/
private def squareLeafGeometric := RefinementProgram.geometricSum squareLeafWord

/-- The original whole-cover source compares with its actual ordered leaf-output fold.

This uses the same square scan, source bank, interval normalizations,
saved output heads and genuine product domain as the whole-source comparison.
-/
private def squareCoverComparison := squareCoverSources.output_equivalent_ofObservations
  (positive := Rat.Fraction.Cast.Order.natCast_pos_direct (n := 1) (Nat.zero_lt_succ 0))
  squarePartials rfl rfl (squareWhole.start_eq.trans squarePrepared.edge_start)
  (squareWhole.stop_eq.trans squarePrepared.edge_stop) (by decide)
  (by
    intro time lower upper
    have same : (0 : Rational) + (1 - 0) * time = time := by ring1
    rw [same]
    exact (square_domain time lower upper).1)
  1 (by decide) squareNormalized squareNormalized_length
  (fun index => Data.List.OfFn.Basic.getElem_ofFn _ (Fin.cast squareNormalized_length index) index.isLt)
  squareLeafWord rfl squareCoverSources.outputSum squareCoverSources.outputSum_original
  squareCoverSources.whole.program.geometric squareLeafGeometric rfl rfl

/-- The square integral's imaginary projection reaches its own cover leaf-output fold. -/
private def squareCoveredMeaning := squareSourceMeaning.2.trans squareCoverComparison

/-- The original cover factory retains both completed comparisons and their exact operands. -/
private def squareCoveredPair := Word.Oriented.imaginary_cover_outputs_ofObservations
  (prepared := squarePrepared) (word := squareWord) (positions := squareWord.positions) (positionsOriginal := rfl)
  (partials := squarePartials) (partialsOriginal := rfl) (raw := squareRaw) (rawOriginal := rfl)
  (defined := by
    intro time lower upper
    have same : (0 : Rational) + (1 - 0) * time = time := by ring1
    rw [same]
    exact (square_domain time lower upper).1)
  (singletons := squareWordSingletons) (firstOriginal := rfl) (lastOriginal := rfl)
  (factor := 1) (factorOriginal := by decide) (spanNonzero := by decide)
  (parameter := fun _ time => time) (tangent := fun _ _ => 1)
  (parameterOriginal := fun index time _ _ => squareParameterOriginal index time)
  (tangentOriginal := fun index time _ _ => squareTangentOriginal index time)
  (inside := fun _ _ lower upper => ⟨lower, upper⟩)
  (tangentBound := fun _ => 1) (displacementBound := fun _ => 1) (remainderBound := fun _ => 0)
  (tangent_le := by intro _ _ _ _; decide)
  (displacement := by
    intro _ x y _ _ _ _
    have same : (1 : Rational) * (x - y) ^ 2 = (x - y) ^ 2 := by ring1
    rw [same])
  (remainder := by
    intro _ x y _ _ _ _
    have same : (x - y - (1 : Rational) * (x - y)) ^ 2 = 0 := by ring1
    rw [same, Rat.Fraction.Field.zero_mul_direct])
  (path := squareWord.primitiveTo squareWord.terminal rfl) (pathOriginal := rfl) (integral := squareIntegral)
  (sourceGeometric := squareGeometric) (referenceGeometric := squareCoverSources.whole.program.geometric)
  (projected := squareProjected) (sourceOriginal := rfl) (sourceComparison := squareSourceComparison)
  (comparisonOriginal := rfl) (projectionOriginal := rfl) (bank := squareCoverSources)
  (referenceGeometricOriginal := rfl) (sourceMeaning := squareSourceMeaning)
  (initial := squareWhole.start_eq.trans squarePrepared.edge_start)
  (terminal := squareWhole.stop_eq.trans squarePrepared.edge_stop) (proper := by decide)
  (reciprocal := 1) (reciprocalOriginal := by decide)
  (normalized := squareNormalized) (countOriginal := squareNormalized_length)
  (normalizedOriginal := fun index => Data.List.OfFn.Basic.getElem_ofFn _
    (Fin.cast squareNormalized_length index) index.isLt)
  (coverWord := squareLeafWord) (coverWordOriginal := rfl)
  (leafOutput := squareCoverSources.outputSum) (leafOutputOriginal := squareCoverSources.outputSum_original)
  (leafGeometric := squareLeafGeometric) (leafGeometricOriginal := rfl)
  (coverComparison := squareCoverComparison) rfl rfl

/-- The original cover factory's projected component is the saved source-to-leaf composition. -/
example : squareCoveredPair.2 = squareCoveredMeaning :=
  congrArg Prod.snd (Word.Oriented.imaginary_cover_outputs_ofObservations_original rfl rfl)

/-- Every original cover leaf stays in the factor's defined physical domain. -/
private theorem factorLeafDefined (index : Fin factorLeaves.length) (time : Rational)
    (inside : (factorLeaves[index.val]'index.isLt).1.Contains time) : curve.denominatorAt time ≠ 0 := by
  have bounds := factorWhole.traversal.cover.leaves_bounds _ (List.getElem_mem index.isLt)
  have whole : factorWhole.interval.Contains time := ⟨bounds.1.trans inside.1, inside.2.trans bounds.2⟩
  exact (factor_domain time ((factorWhole.start_eq.trans factorPrepared.edge_start).symm.le.trans whole.1)
    (whole.2.trans (factorWhole.stop_eq.trans factorPrepared.edge_stop).le)).1

/-- Each actual cover leaf has its own retained endpoint chord and independent chord scan. -/
private def factorChords := CoverSources.Chords.prepareQuadratic factorCoverSources
  1 (by decide) factorLeafDefined

/-- Each chord expression uses the endpoints retained by the original factor chord bank. -/
private def factorChordExpression (index : Fin factorLeaves.length) :=
  Line.turningExpression (factorChords.first index) (factorChords.last index) 1 0 1

/-- The chord ceiling retains the two original endpoint norms. -/
private def factorChordCeiling (index : Fin factorLeaves.length) : Rational :=
  (⟨(factorChords.first index).re, (factorChords.first index).im⟩ : Algebra.Quadratic.Pair Rational 1).norm +
    (⟨(factorChords.last index).re, (factorChords.last index).im⟩ : Algebra.Quadratic.Pair Rational 1).norm

/-- The chord numerator bound retains the signed determinant of the same endpoints. -/
private def factorChordNumerator (index : Fin factorLeaves.length) : Rational :=
  ((1 - 0) * ((factorChords.first index).re * (factorChords.last index).im -
    (factorChords.first index).im * (factorChords.last index).re)) ^ 2

/-- The chord source and radial cells share this original endpoint ceiling reciprocal. -/
private def factorChordReciprocal (index : Fin factorLeaves.length) := (factorChordCeiling index)⁻¹

/-- The chord source and radial cells share this original finite contraction block. -/
private def factorChordBlock (index : Fin factorLeaves.length) :=
  Contraction.block (min 1 (1 : Rational) * factorChords.minima index) (factorChordCeiling index)

/-- Construct each chord's actual rational source from the retained chord geometry and shared caches. -/
private def factorChordSources := DependentVector.ofFn (fun index : Fin factorLeaves.length =>
  factorChords.prepareQuadraticSource index (by decide) (factorLeafDefined index)
    (factorChordExpression index) rfl (factorChordCeiling index) rfl (factorChordNumerator index) rfl
    (factorChordReciprocal index) rfl
    (Rational.Basic.scale (factorChordReciprocal index) (factorChordExpression index).numerator)
    (Rational.Reciprocal.residual (factorChordExpression index).denominator
      (factorChordReciprocal index)) rfl rfl (factorChordBlock index) rfl)

/-- The original chord geometry proves its lower and upper norm bounds on the full unit segment. -/
private theorem factorChordNormBounds (index : Fin factorLeaves.length) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    min 1 (1 : Rational) * factorChords.minima index ≤
        ((factorChords.preparations.get index).position 1 time).norm ∧
      ((factorChords.preparations.get index).position 1 time).norm ≤ factorChordCeiling index :=
  Turning.Prepared.quadratic_halfPlane_segment_norm (factorChords.source index) (factorChords.cell index)
    (factorChords.first index) (factorChords.last index) (factorChords.first_point index)
    (factorChords.last_point index) (factorLeafDefined index) (factorChords.curves index)
    (factorChords.curves_original index) (factorChords.preparations.get index) (factorChords.pivots index)
    (factorChords.pivots_source index) (factorChords.minima index) (factorChords.minima_source index)
    1 (by decide) time lower upper

/-- The retained chord's strict source cell supplies a positive common radial floor. -/
private theorem factorChordFloorPositive (index : Fin factorLeaves.length) :
    0 < min 1 (1 : Rational) * factorChords.minima index :=
  (Turning.Prepared.quadratic_halfPlane_segment_bounds (factorChords.source index) (factorChords.cell index)
    (factorChords.first index) (factorChords.last index) (factorChords.first_point index)
    (factorChords.last_point index) (factorLeafDefined index) (factorChords.curves index)
    (factorChords.curves_original index) (factorChords.preparations.get index) (factorChords.pivots index)
    (factorChords.pivots_source index) (factorChords.minima index) (factorChords.minima_source index)
    1 (by decide) (factorChordExpression index) rfl (factorChordCeiling index) rfl
    (factorChordNumerator index) rfl).1

/-- Each chord retains the partition at its own original canonical radial cuts. -/
private def factorRadialPartitions := DependentVector.ofFn (fun index : Fin factorLeaves.length =>
  Geometry.Rectangle.AxisPartition.build 0 1 (by decide)
    (Line.Radial.cuts (factorChords.first index) (factorChords.last index)))

/-- The radial-cell bank consumes the same original chord, shared ceiling and contraction caches. -/
private def factorRadial := DependentVector.ofFn (fun index : Fin factorLeaves.length =>
  Line.Radial.CellPrograms.ofBounds (factorChords.curves index) (factorChords.first index)
    (factorChords.last index) (factorChords.curves_original index) 1 (factorRadialPartitions.get index)
    ⟨factorChords.curves index, rfl⟩ (factorChords.preparations.get index)
    (min 1 (1 : Rational) * factorChords.minima index) (factorChordCeiling index)
    (factorChordReciprocal index) (factorChordBlock index) (factorChordFloorPositive index)
    (factorChordNormBounds index) rfl rfl)

open Purelib.RationalFunctions.Curve.Canonical.Line.Radial (CellPrograms)
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)

/-- The original radial bank supplies its retained physical preparations. -/
private def factorRadialPhysicals := DependentVector.ofFn (fun index : Fin factorLeaves.length =>
  CellPrograms.physicals (factorRadial.get index))

/-- The original radial bank supplies its retained ordered program rows. -/
private def factorRadialPrograms := DependentVector.ofFn (fun index : Fin factorLeaves.length =>
  CellPrograms.programs (factorRadial.get index))

/-- The original radial bank supplies its already completed output heads. -/
private def factorRadialHeads := DependentVector.ofFn (fun index : Fin factorLeaves.length =>
  CellPrograms.heads (factorRadial.get index))

/-- Every retained radial program admits its own original physical preparation. -/
private theorem factorRadialAdmitted (index : Fin factorLeaves.length)
    (cell : Fin (factorRadialPartitions.get index).count) :
    ((factorRadialPrograms.get index) cell).Admits
      (((factorRadialPhysicals.get index).get cell).turningCoefficient 1) := by
  rw [show factorRadialPrograms.get index = CellPrograms.programs (factorRadial.get index) from
    DependentVector.ofFn_get _ index,
    show factorRadialPhysicals.get index = CellPrograms.physicals (factorRadial.get index) from
      DependentVector.ofFn_get _ index]
  exact CellPrograms.programs_admitted (factorRadial.get index) cell

/-- Each completed radial head is the output of its same retained program. -/
private theorem factorRadialHeadOriginal (index : Fin factorLeaves.length)
    (cell : Fin (factorRadialPartitions.get index).count) :
    (factorRadialHeads.get index) cell = ((factorRadialPrograms.get index) cell).output := by
  rw [show factorRadialHeads.get index = CellPrograms.heads (factorRadial.get index) from
    DependentVector.ofFn_get _ index,
    show factorRadialPrograms.get index = CellPrograms.programs (factorRadial.get index) from
      DependentVector.ofFn_get _ index]
  exact CellPrograms.heads_original (factorRadial.get index) cell

/-- Enumerate radial cells in the original chord-bank occurrence order. -/
private def factorRadialOccurrences : List ((index : Fin factorLeaves.length) ×
    Fin (factorRadialPartitions.get index).count) :=
  factorChords.positions.flatMap fun index =>
    List.ofFn fun cell : Fin (factorRadialPartitions.get index).count => ⟨index, cell⟩

/-- The radial word retains those actual program pointers in occurrence order. -/
private def factorRadialWord := factorRadialOccurrences.map
  (fun occurrence => (factorRadialPrograms.get occurrence.1) occurrence.2)

/-- Fold the already completed radial heads in the same original occurrence order. -/
private def factorRadialOutput := Sum.sumList (factorRadialOccurrences.map
  (fun occurrence => (factorRadialHeads.get occurrence.1) occurrence.2))

/-- The radial head fold is the output fold of the same retained program word. -/
private theorem factorRadialOutputOriginal : factorRadialOutput = RefinementProgram.outputSum factorRadialWord := by
  dsimp only [factorRadialOutput, factorRadialWord]
  rw [RefinementProgram.outputSum_eq_sumList, Data.List.Map.map_map]
  apply congrArg Sum.sumList
  apply Data.List.Map.map_congr_left
  intro occurrence _
  exact factorRadialHeadOriginal occurrence.1 occurrence.2

/-- The retained chord sources provide their original program column. -/
private def factorChordPrograms := vectorOfFn (fun index : Fin factorLeaves.length =>
  (factorChordSources.get index).program)

/-- Each retained chord program is the original strict-leaf factory program.

The factory uses the same source leaf, endpoint chord and saved reciprocal,
polynomial and contraction caches as the factor's chord source bank.
-/
private theorem factorChordFactoryOriginal (index : Fin factorLeaves.length) :
    Turning.Prepared.segmentProgramOriginal (factorChords.source index) (factorChords.cell index)
      (factorChords.first index) (factorChords.last index) (factorChords.first_point index)
      (factorChords.last_point index) (factorLeafDefined index) (factorChords.curves index)
      (factorChords.curves_original index) (factorChords.preparations.get index) (factorChords.pivots index)
      (factorChords.pivots_source index) (factorChords.minima index) (factorChordCeiling index)
      (factorChords.minima_source index)
      (factorChords.unitQuadraticSource_ceiling index (factorChordCeiling index) rfl)
      (factorChordExpression index) rfl (factorChordNumerator index) rfl (factorChordReciprocal index) rfl
      (Rational.Basic.scale (factorChordReciprocal index) (factorChordExpression index).numerator)
      (Rational.Reciprocal.residual (factorChordExpression index).denominator
        (factorChordReciprocal index)) rfl rfl (factorChordBlock index)
      (by
        change Contraction.block (min 1 (1 : Rational) * factorChords.minima index) _ = _
        rw [min_self, Rat.Fraction.Field.one_mul])
      (factorChordPrograms index) := by
  rw [show factorChordPrograms index = (factorChordSources.get index).program from vectorOfFn_apply _ index]
  rw [show factorChordSources.get index = _ from DependentVector.ofFn_get _ index]
  exact factorChords.prepareQuadraticSource_unit_original index (factorLeafDefined index)
    (factorChordExpression index) rfl (factorChordCeiling index) rfl (factorChordNumerator index) rfl
    (factorChordReciprocal index) rfl
    (Rational.Basic.scale (factorChordReciprocal index) (factorChordExpression index).numerator)
    (Rational.Reciprocal.residual (factorChordExpression index).denominator
      (factorChordReciprocal index)) rfl rfl (factorChordBlock index) rfl

/-- Each retained chord program admits the original prepared chord coefficient. -/
private theorem factorChordAdmitted (index : Fin factorLeaves.length) :
    (factorChordPrograms index).Admits ((factorChords.preparations.get index).turningCoefficient 1) := by
  rw [show factorChordPrograms index = (factorChordSources.get index).program from vectorOfFn_apply _ index]
  exact factorChords.quadraticSource_admitted index (by decide) (factorLeafDefined index)
    (factorChordExpression index) rfl (factorChordCeiling index) rfl (factorChordNumerator index) rfl
    (factorChordSources.get index)

/-- Complete each retained chord program's head once in the original leaf order. -/
private def factorChordHeads := vectorOfFn (fun index : Fin factorLeaves.length =>
  (factorChordPrograms index).output)

/-- Every saved chord head is the output of its same original program. -/
private theorem factorChordHeadOriginal (index : Fin factorLeaves.length) :
    factorChordHeads index = (factorChordPrograms index).output := vectorOfFn_apply _ index

/-- The chord word follows the original retained chord occurrence order. -/
private def factorChordWord := factorChords.positions.map factorChordPrograms

/-- Fold the completed chord heads in that same original order. -/
private def factorChordOutput := Sum.sumList (factorChords.positions.map factorChordHeads)

/-- The completed chord head fold is the original ordered program-output fold. -/
private theorem factorChordOutputOriginal : factorChordOutput = RefinementProgram.outputSum factorChordWord := by
  dsimp only [factorChordOutput, factorChordWord]
  rw [RefinementProgram.outputSum_eq_sumList, Data.List.Map.map_map]
  apply congrArg Sum.sumList
  apply Data.List.Map.map_congr_left
  intro index _
  exact factorChordHeadOriginal index

/-- Each radial row retains its original ordered program pointers. -/
private def factorRadialRows := vectorOfFn (fun index : Fin factorLeaves.length =>
  List.ofFn (fun cell => (factorRadialPrograms.get index) cell))

/-- Each saved radial row is the same original program sequence. -/
private theorem factorRadialRowsOriginal (index : Fin factorLeaves.length) :
    factorRadialRows index = List.ofFn (fun cell => (factorRadialPrograms.get index) cell) :=
  vectorOfFn_apply _ index

/-- The original chord and radial words retain their respective geometric folds. -/
private def factorChordGeometric := RefinementProgram.geometricSum factorChordWord

/-- The radial geometric fold follows the original flattened occurrence word. -/
private def factorRadialGeometric := RefinementProgram.geometricSum factorRadialWord

/-- Compare the retained chord and radial observations through their genuine original partitions. -/
private def factorRadialComparison := Turning.Prepared.partition_word_compare factorChords.curves
  (fun index => Line.Radial.cuts (factorChords.first index) (factorChords.last index)) factorRadialPartitions
  (fun index cell => Line.Radial.cellAt (factorRadialPartitions.get index) cell) (fun _ _ => rfl)
  factorChords.preparations factorRadialPhysicals factorChordPrograms factorRadialPrograms 1
  factorChordAdmitted factorRadialAdmitted factorRadialRows factorRadialRowsOriginal
  factorChords.positions factorRadialOccurrences rfl factorChordHeads factorChordHeadOriginal factorRadialHeads
  factorRadialHeadOriginal factorChordOutput factorRadialOutput factorChordGeometric factorRadialGeometric
  factorChordOutputOriginal factorRadialOutputOriginal rfl rfl

/-- The partition comparison retains the supplied chord and radial whole outputs. -/
private theorem factorRadialComparisonOriginal :
    factorRadialComparison.first = factorChordOutput ∧ factorRadialComparison.last = factorRadialOutput :=
  Turning.Prepared.partition_word_compare_original factorChords.curves
    (fun index => Line.Radial.cuts (factorChords.first index) (factorChords.last index)) factorRadialPartitions
    (fun index cell => Line.Radial.cellAt (factorRadialPartitions.get index) cell) (fun _ _ => rfl)
    factorChords.preparations factorRadialPhysicals factorChordPrograms factorRadialPrograms 1
    factorChordAdmitted factorRadialAdmitted factorRadialRows factorRadialRowsOriginal
    factorChords.positions factorRadialOccurrences rfl factorChordHeads factorChordHeadOriginal factorRadialHeads
    factorRadialHeadOriginal factorChordOutput factorRadialOutput factorChordGeometric factorRadialGeometric
    factorChordOutputOriginal factorRadialOutputOriginal rfl rfl

/-- The same retained chord output compares with the original radial output. -/
private def factorRadialMeaning := factorRadialComparison.onOutputs factorChordOutput factorRadialOutput
  factorRadialComparisonOriginal.1 factorRadialComparisonOriginal.2

/-- Each chord expression uses the endpoints retained by the second scan chord bank. -/
private def secondChordExpression (index : Fin secondLeaves.length) :=
  Line.turningExpression (secondChords.first index) (secondChords.last index) 1 0 1

/-- The chord ceiling retains the two original endpoint norms. -/
private def secondChordCeiling (index : Fin secondLeaves.length) : Rational :=
  (⟨(secondChords.first index).re, (secondChords.first index).im⟩ : Algebra.Quadratic.Pair Rational 1).norm +
    (⟨(secondChords.last index).re, (secondChords.last index).im⟩ : Algebra.Quadratic.Pair Rational 1).norm

/-- The chord numerator bound retains the signed determinant of the same endpoints. -/
private def secondChordNumerator (index : Fin secondLeaves.length) : Rational :=
  ((1 - 0) * ((secondChords.first index).re * (secondChords.last index).im -
    (secondChords.first index).im * (secondChords.last index).re)) ^ 2

/-- The chord source and radial cells share this original endpoint ceiling reciprocal. -/
private def secondChordReciprocal (index : Fin secondLeaves.length) := (secondChordCeiling index)⁻¹

/-- The chord source and radial cells share this original finite contraction block. -/
private def secondChordBlock (index : Fin secondLeaves.length) :=
  Contraction.block (min 1 (1 : Rational) * secondChords.minima index) (secondChordCeiling index)

/-- Construct each chord's actual rational source from the retained chord geometry and shared caches. -/
private def secondChordSources := DependentVector.ofFn (fun index : Fin secondLeaves.length =>
  secondChords.prepareQuadraticSource index (by decide) (secondLeafDefined index)
    (secondChordExpression index) rfl (secondChordCeiling index) rfl (secondChordNumerator index) rfl
    (secondChordReciprocal index) rfl
    (Rational.Basic.scale (secondChordReciprocal index) (secondChordExpression index).numerator)
    (Rational.Reciprocal.residual (secondChordExpression index).denominator
      (secondChordReciprocal index)) rfl rfl (secondChordBlock index) rfl)

/-- The original chord geometry proves its lower and upper norm bounds on the full unit segment. -/
private theorem secondChordNormBounds (index : Fin secondLeaves.length) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    min 1 (1 : Rational) * secondChords.minima index ≤
        ((secondChords.preparations.get index).position 1 time).norm ∧
      ((secondChords.preparations.get index).position 1 time).norm ≤ secondChordCeiling index :=
  Turning.Prepared.quadratic_halfPlane_segment_norm (secondChords.source index) (secondChords.cell index)
    (secondChords.first index) (secondChords.last index) (secondChords.first_point index)
    (secondChords.last_point index) (secondLeafDefined index) (secondChords.curves index)
    (secondChords.curves_original index) (secondChords.preparations.get index) (secondChords.pivots index)
    (secondChords.pivots_source index) (secondChords.minima index) (secondChords.minima_source index)
    1 (by decide) time lower upper

/-- The retained chord's strict source cell supplies a positive common radial floor. -/
private theorem secondChordFloorPositive (index : Fin secondLeaves.length) :
    0 < min 1 (1 : Rational) * secondChords.minima index :=
  (Turning.Prepared.quadratic_halfPlane_segment_bounds (secondChords.source index) (secondChords.cell index)
    (secondChords.first index) (secondChords.last index) (secondChords.first_point index)
    (secondChords.last_point index) (secondLeafDefined index) (secondChords.curves index)
    (secondChords.curves_original index) (secondChords.preparations.get index) (secondChords.pivots index)
    (secondChords.pivots_source index) (secondChords.minima index) (secondChords.minima_source index)
    1 (by decide) (secondChordExpression index) rfl (secondChordCeiling index) rfl
    (secondChordNumerator index) rfl).1

/-- Each chord retains the partition at its own original canonical radial cuts. -/
private def secondRadialPartitions := DependentVector.ofFn (fun index : Fin secondLeaves.length =>
  Geometry.Rectangle.AxisPartition.build 0 1 (by decide)
    (Line.Radial.cuts (secondChords.first index) (secondChords.last index)))

/-- The radial-cell bank consumes the same original chord, shared ceiling and contraction caches. -/
private def secondRadial := DependentVector.ofFn (fun index : Fin secondLeaves.length =>
  Line.Radial.CellPrograms.ofBounds (secondChords.curves index) (secondChords.first index)
    (secondChords.last index) (secondChords.curves_original index) 1 (secondRadialPartitions.get index)
    ⟨secondChords.curves index, rfl⟩ (secondChords.preparations.get index)
    (min 1 (1 : Rational) * secondChords.minima index) (secondChordCeiling index)
    (secondChordReciprocal index) (secondChordBlock index) (secondChordFloorPositive index)
    (secondChordNormBounds index) rfl rfl)

open Purelib.RationalFunctions.Curve.Canonical.Line.Radial (CellPrograms)
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)

/-- The original radial bank supplies its retained physical preparations. -/
private def secondRadialPhysicals := DependentVector.ofFn (fun index : Fin secondLeaves.length =>
  CellPrograms.physicals (secondRadial.get index))

/-- The original radial bank supplies its retained ordered program rows. -/
private def secondRadialPrograms := DependentVector.ofFn (fun index : Fin secondLeaves.length =>
  CellPrograms.programs (secondRadial.get index))

/-- The original radial bank supplies its already completed output heads. -/
private def secondRadialHeads := DependentVector.ofFn (fun index : Fin secondLeaves.length =>
  CellPrograms.heads (secondRadial.get index))

/-- Every retained radial program admits its own original physical preparation. -/
private theorem secondRadialAdmitted (index : Fin secondLeaves.length)
    (cell : Fin (secondRadialPartitions.get index).count) :
    ((secondRadialPrograms.get index) cell).Admits
      (((secondRadialPhysicals.get index).get cell).turningCoefficient 1) := by
  rw [show secondRadialPrograms.get index = CellPrograms.programs (secondRadial.get index) from
    DependentVector.ofFn_get _ index,
    show secondRadialPhysicals.get index = CellPrograms.physicals (secondRadial.get index) from
      DependentVector.ofFn_get _ index]
  exact CellPrograms.programs_admitted (secondRadial.get index) cell

/-- Each completed radial head is the output of its same retained program. -/
private theorem secondRadialHeadOriginal (index : Fin secondLeaves.length)
    (cell : Fin (secondRadialPartitions.get index).count) :
    (secondRadialHeads.get index) cell = ((secondRadialPrograms.get index) cell).output := by
  rw [show secondRadialHeads.get index = CellPrograms.heads (secondRadial.get index) from
    DependentVector.ofFn_get _ index,
    show secondRadialPrograms.get index = CellPrograms.programs (secondRadial.get index) from
      DependentVector.ofFn_get _ index]
  exact CellPrograms.heads_original (secondRadial.get index) cell

/-- Enumerate radial cells in the original chord-bank occurrence order. -/
private def secondRadialOccurrences : List ((index : Fin secondLeaves.length) ×
    Fin (secondRadialPartitions.get index).count) :=
  secondChords.positions.flatMap fun index =>
    List.ofFn fun cell : Fin (secondRadialPartitions.get index).count => ⟨index, cell⟩

/-- The radial word retains those actual program pointers in occurrence order. -/
private def secondRadialWord := secondRadialOccurrences.map
  (fun occurrence => (secondRadialPrograms.get occurrence.1) occurrence.2)

/-- Fold the already completed radial heads in the same original occurrence order. -/
private def secondRadialOutput := Sum.sumList (secondRadialOccurrences.map
  (fun occurrence => (secondRadialHeads.get occurrence.1) occurrence.2))

/-- The radial head fold is the output fold of the same retained program word. -/
private theorem secondRadialOutputOriginal : secondRadialOutput = RefinementProgram.outputSum secondRadialWord := by
  dsimp only [secondRadialOutput, secondRadialWord]
  rw [RefinementProgram.outputSum_eq_sumList, Data.List.Map.map_map]
  apply congrArg Sum.sumList
  apply Data.List.Map.map_congr_left
  intro occurrence _
  exact secondRadialHeadOriginal occurrence.1 occurrence.2

/-- The retained chord sources provide their original program column. -/
private def secondChordPrograms := vectorOfFn (fun index : Fin secondLeaves.length =>
  (secondChordSources.get index).program)

/-- Each retained chord program is the original strict-leaf factory program.

The factory uses the same source leaf, endpoint chord and saved reciprocal,
polynomial and contraction caches as the second scan's chord source bank.
-/
private theorem secondChordFactoryOriginal (index : Fin secondLeaves.length) :
    Turning.Prepared.segmentProgramOriginal (secondChords.source index) (secondChords.cell index)
      (secondChords.first index) (secondChords.last index) (secondChords.first_point index)
      (secondChords.last_point index) (secondLeafDefined index) (secondChords.curves index)
      (secondChords.curves_original index) (secondChords.preparations.get index) (secondChords.pivots index)
      (secondChords.pivots_source index) (secondChords.minima index) (secondChordCeiling index)
      (secondChords.minima_source index)
      (secondChords.unitQuadraticSource_ceiling index (secondChordCeiling index) rfl)
      (secondChordExpression index) rfl (secondChordNumerator index) rfl (secondChordReciprocal index) rfl
      (Rational.Basic.scale (secondChordReciprocal index) (secondChordExpression index).numerator)
      (Rational.Reciprocal.residual (secondChordExpression index).denominator
        (secondChordReciprocal index)) rfl rfl (secondChordBlock index)
      (by
        change Contraction.block (min 1 (1 : Rational) * secondChords.minima index) _ = _
        rw [min_self, Rat.Fraction.Field.one_mul])
      (secondChordPrograms index) := by
  rw [show secondChordPrograms index = (secondChordSources.get index).program from vectorOfFn_apply _ index]
  rw [show secondChordSources.get index = _ from DependentVector.ofFn_get _ index]
  exact secondChords.prepareQuadraticSource_unit_original index (secondLeafDefined index)
    (secondChordExpression index) rfl (secondChordCeiling index) rfl (secondChordNumerator index) rfl
    (secondChordReciprocal index) rfl
    (Rational.Basic.scale (secondChordReciprocal index) (secondChordExpression index).numerator)
    (Rational.Reciprocal.residual (secondChordExpression index).denominator
      (secondChordReciprocal index)) rfl rfl (secondChordBlock index) rfl

/-- Each retained chord program admits the original prepared chord coefficient. -/
private theorem secondChordAdmitted (index : Fin secondLeaves.length) :
    (secondChordPrograms index).Admits ((secondChords.preparations.get index).turningCoefficient 1) := by
  rw [show secondChordPrograms index = (secondChordSources.get index).program from vectorOfFn_apply _ index]
  exact secondChords.quadraticSource_admitted index (by decide) (secondLeafDefined index)
    (secondChordExpression index) rfl (secondChordCeiling index) rfl (secondChordNumerator index) rfl
    (secondChordSources.get index)

/-- Complete each retained chord program's head once in the original leaf order. -/
private def secondChordHeads := vectorOfFn (fun index : Fin secondLeaves.length =>
  (secondChordPrograms index).output)

/-- Every saved chord head is the output of its same original program. -/
private theorem secondChordHeadOriginal (index : Fin secondLeaves.length) :
    secondChordHeads index = (secondChordPrograms index).output := vectorOfFn_apply _ index

/-- The chord word follows the original retained chord occurrence order. -/
private def secondChordWord := secondChords.positions.map secondChordPrograms

/-- Fold the completed chord heads in that same original order. -/
private def secondChordOutput := Sum.sumList (secondChords.positions.map secondChordHeads)

/-- The completed chord head fold is the original ordered program-output fold. -/
private theorem secondChordOutputOriginal : secondChordOutput = RefinementProgram.outputSum secondChordWord := by
  dsimp only [secondChordOutput, secondChordWord]
  rw [RefinementProgram.outputSum_eq_sumList, Data.List.Map.map_map]
  apply congrArg Sum.sumList
  apply Data.List.Map.map_congr_left
  intro index _
  exact secondChordHeadOriginal index

/-- Each radial row retains its original ordered program pointers. -/
private def secondRadialRows := vectorOfFn (fun index : Fin secondLeaves.length =>
  List.ofFn (fun cell => (secondRadialPrograms.get index) cell))

/-- Each saved radial row is the same original program sequence. -/
private theorem secondRadialRowsOriginal (index : Fin secondLeaves.length) :
    secondRadialRows index = List.ofFn (fun cell => (secondRadialPrograms.get index) cell) :=
  vectorOfFn_apply _ index

/-- The original chord and radial words retain their respective geometric folds. -/
private def secondChordGeometric := RefinementProgram.geometricSum secondChordWord

/-- The radial geometric fold follows the original flattened occurrence word. -/
private def secondRadialGeometric := RefinementProgram.geometricSum secondRadialWord

/-- Compare the retained chord and radial observations through their genuine original partitions. -/
private def secondRadialComparison := Turning.Prepared.partition_word_compare secondChords.curves
  (fun index => Line.Radial.cuts (secondChords.first index) (secondChords.last index)) secondRadialPartitions
  (fun index cell => Line.Radial.cellAt (secondRadialPartitions.get index) cell) (fun _ _ => rfl)
  secondChords.preparations secondRadialPhysicals secondChordPrograms secondRadialPrograms 1
  secondChordAdmitted secondRadialAdmitted secondRadialRows secondRadialRowsOriginal
  secondChords.positions secondRadialOccurrences rfl secondChordHeads secondChordHeadOriginal secondRadialHeads
  secondRadialHeadOriginal secondChordOutput secondRadialOutput secondChordGeometric secondRadialGeometric
  secondChordOutputOriginal secondRadialOutputOriginal rfl rfl

/-- The partition comparison retains the supplied chord and radial whole outputs. -/
private theorem secondRadialComparisonOriginal :
    secondRadialComparison.first = secondChordOutput ∧ secondRadialComparison.last = secondRadialOutput :=
  Turning.Prepared.partition_word_compare_original secondChords.curves
    (fun index => Line.Radial.cuts (secondChords.first index) (secondChords.last index)) secondRadialPartitions
    (fun index cell => Line.Radial.cellAt (secondRadialPartitions.get index) cell) (fun _ _ => rfl)
    secondChords.preparations secondRadialPhysicals secondChordPrograms secondRadialPrograms 1
    secondChordAdmitted secondRadialAdmitted secondRadialRows secondRadialRowsOriginal
    secondChords.positions secondRadialOccurrences rfl secondChordHeads secondChordHeadOriginal secondRadialHeads
    secondRadialHeadOriginal secondChordOutput secondRadialOutput secondChordGeometric secondRadialGeometric
    secondChordOutputOriginal secondRadialOutputOriginal rfl rfl

/-- The same retained chord output compares with the original radial output. -/
private def secondRadialMeaning := secondRadialComparison.onOutputs secondChordOutput secondRadialOutput
  secondRadialComparisonOriginal.1 secondRadialComparisonOriginal.2

/-- Each chord expression uses the endpoints retained by the square scan chord bank. -/
private def squareChordExpression (index : Fin squareLeaves.length) :=
  Line.turningExpression (squareChords.first index) (squareChords.last index) 1 0 1

/-- The chord ceiling retains the two original endpoint norms. -/
private def squareChordCeiling (index : Fin squareLeaves.length) : Rational :=
  (⟨(squareChords.first index).re, (squareChords.first index).im⟩ : Algebra.Quadratic.Pair Rational 1).norm +
    (⟨(squareChords.last index).re, (squareChords.last index).im⟩ : Algebra.Quadratic.Pair Rational 1).norm

/-- The chord numerator bound retains the signed determinant of the same endpoints. -/
private def squareChordNumerator (index : Fin squareLeaves.length) : Rational :=
  ((1 - 0) * ((squareChords.first index).re * (squareChords.last index).im -
    (squareChords.first index).im * (squareChords.last index).re)) ^ 2

/-- The chord source and radial cells share this original endpoint ceiling reciprocal. -/
private def squareChordReciprocal (index : Fin squareLeaves.length) := (squareChordCeiling index)⁻¹

/-- The chord source and radial cells share this original finite contraction block. -/
private def squareChordBlock (index : Fin squareLeaves.length) :=
  Contraction.block (min 1 (1 : Rational) * squareChords.minima index) (squareChordCeiling index)

/-- Construct each chord's actual rational source from the retained chord geometry and shared caches. -/
private def squareChordSources := DependentVector.ofFn (fun index : Fin squareLeaves.length =>
  squareChords.prepareQuadraticSource index (by decide) (squareLeafDefined index)
    (squareChordExpression index) rfl (squareChordCeiling index) rfl (squareChordNumerator index) rfl
    (squareChordReciprocal index) rfl
    (Rational.Basic.scale (squareChordReciprocal index) (squareChordExpression index).numerator)
    (Rational.Reciprocal.residual (squareChordExpression index).denominator
      (squareChordReciprocal index)) rfl rfl (squareChordBlock index) rfl)

/-- The original chord geometry proves its lower and upper norm bounds on the full unit segment. -/
private theorem squareChordNormBounds (index : Fin squareLeaves.length) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    min 1 (1 : Rational) * squareChords.minima index ≤
        ((squareChords.preparations.get index).position 1 time).norm ∧
      ((squareChords.preparations.get index).position 1 time).norm ≤ squareChordCeiling index :=
  Turning.Prepared.quadratic_halfPlane_segment_norm (squareChords.source index) (squareChords.cell index)
    (squareChords.first index) (squareChords.last index) (squareChords.first_point index)
    (squareChords.last_point index) (squareLeafDefined index) (squareChords.curves index)
    (squareChords.curves_original index) (squareChords.preparations.get index) (squareChords.pivots index)
    (squareChords.pivots_source index) (squareChords.minima index) (squareChords.minima_source index)
    1 (by decide) time lower upper

/-- The retained chord's strict source cell supplies a positive common radial floor. -/
private theorem squareChordFloorPositive (index : Fin squareLeaves.length) :
    0 < min 1 (1 : Rational) * squareChords.minima index :=
  (Turning.Prepared.quadratic_halfPlane_segment_bounds (squareChords.source index) (squareChords.cell index)
    (squareChords.first index) (squareChords.last index) (squareChords.first_point index)
    (squareChords.last_point index) (squareLeafDefined index) (squareChords.curves index)
    (squareChords.curves_original index) (squareChords.preparations.get index) (squareChords.pivots index)
    (squareChords.pivots_source index) (squareChords.minima index) (squareChords.minima_source index)
    1 (by decide) (squareChordExpression index) rfl (squareChordCeiling index) rfl
    (squareChordNumerator index) rfl).1

/-- Each chord retains the partition at its own original canonical radial cuts. -/
private def squareRadialPartitions := DependentVector.ofFn (fun index : Fin squareLeaves.length =>
  Geometry.Rectangle.AxisPartition.build 0 1 (by decide)
    (Line.Radial.cuts (squareChords.first index) (squareChords.last index)))

/-- The radial-cell bank consumes the same original chord, shared ceiling and contraction caches. -/
private def squareRadial := DependentVector.ofFn (fun index : Fin squareLeaves.length =>
  Line.Radial.CellPrograms.ofBounds (squareChords.curves index) (squareChords.first index)
    (squareChords.last index) (squareChords.curves_original index) 1 (squareRadialPartitions.get index)
    ⟨squareChords.curves index, rfl⟩ (squareChords.preparations.get index)
    (min 1 (1 : Rational) * squareChords.minima index) (squareChordCeiling index)
    (squareChordReciprocal index) (squareChordBlock index) (squareChordFloorPositive index)
    (squareChordNormBounds index) rfl rfl)

/-- The original radial bank supplies its retained physical preparations. -/
private def squareRadialPhysicals := DependentVector.ofFn (fun index : Fin squareLeaves.length =>
  CellPrograms.physicals (squareRadial.get index))

/-- The original radial bank supplies its retained ordered program rows. -/
private def squareRadialPrograms := DependentVector.ofFn (fun index : Fin squareLeaves.length =>
  CellPrograms.programs (squareRadial.get index))

/-- The original radial bank supplies its already completed output heads. -/
private def squareRadialHeads := DependentVector.ofFn (fun index : Fin squareLeaves.length =>
  CellPrograms.heads (squareRadial.get index))

/-- Every retained radial program admits its own original physical preparation. -/
private theorem squareRadialAdmitted (index : Fin squareLeaves.length)
    (cell : Fin (squareRadialPartitions.get index).count) :
    ((squareRadialPrograms.get index) cell).Admits
      (((squareRadialPhysicals.get index).get cell).turningCoefficient 1) := by
  rw [show squareRadialPrograms.get index = CellPrograms.programs (squareRadial.get index) from
    DependentVector.ofFn_get _ index,
    show squareRadialPhysicals.get index = CellPrograms.physicals (squareRadial.get index) from
      DependentVector.ofFn_get _ index]
  exact CellPrograms.programs_admitted (squareRadial.get index) cell

/-- Each completed radial head is the output of its same retained program. -/
private theorem squareRadialHeadOriginal (index : Fin squareLeaves.length)
    (cell : Fin (squareRadialPartitions.get index).count) :
    (squareRadialHeads.get index) cell = ((squareRadialPrograms.get index) cell).output := by
  rw [show squareRadialHeads.get index = CellPrograms.heads (squareRadial.get index) from
    DependentVector.ofFn_get _ index,
    show squareRadialPrograms.get index = CellPrograms.programs (squareRadial.get index) from
      DependentVector.ofFn_get _ index]
  exact CellPrograms.heads_original (squareRadial.get index) cell

/-- Enumerate radial cells in the original chord-bank occurrence order. -/
private def squareRadialOccurrences : List ((index : Fin squareLeaves.length) ×
    Fin (squareRadialPartitions.get index).count) :=
  squareChords.positions.flatMap fun index =>
    List.ofFn fun cell : Fin (squareRadialPartitions.get index).count => ⟨index, cell⟩

/-- The radial word retains those actual program pointers in occurrence order. -/
private def squareRadialWord := squareRadialOccurrences.map
  (fun occurrence => (squareRadialPrograms.get occurrence.1) occurrence.2)

/-- Fold the already completed radial heads in the same original occurrence order. -/
private def squareRadialOutput := Sum.sumList (squareRadialOccurrences.map
  (fun occurrence => (squareRadialHeads.get occurrence.1) occurrence.2))

/-- The radial head fold is the output fold of the same retained program word. -/
private theorem squareRadialOutputOriginal : squareRadialOutput = RefinementProgram.outputSum squareRadialWord := by
  dsimp only [squareRadialOutput, squareRadialWord]
  rw [RefinementProgram.outputSum_eq_sumList, Data.List.Map.map_map]
  apply congrArg Sum.sumList
  apply Data.List.Map.map_congr_left
  intro occurrence _
  exact squareRadialHeadOriginal occurrence.1 occurrence.2

/-- The retained chord sources provide their original program column. -/
private def squareChordPrograms := vectorOfFn (fun index : Fin squareLeaves.length =>
  (squareChordSources.get index).program)

/-- Each retained chord program is the original strict-leaf factory program.

The factory uses the same source leaf, endpoint chord and saved reciprocal,
polynomial and contraction caches as the square scan's chord source bank.
-/
private theorem squareChordFactoryOriginal (index : Fin squareLeaves.length) :
    Turning.Prepared.segmentProgramOriginal (squareChords.source index) (squareChords.cell index)
      (squareChords.first index) (squareChords.last index) (squareChords.first_point index)
      (squareChords.last_point index) (squareLeafDefined index) (squareChords.curves index)
      (squareChords.curves_original index) (squareChords.preparations.get index) (squareChords.pivots index)
      (squareChords.pivots_source index) (squareChords.minima index) (squareChordCeiling index)
      (squareChords.minima_source index)
      (squareChords.unitQuadraticSource_ceiling index (squareChordCeiling index) rfl)
      (squareChordExpression index) rfl (squareChordNumerator index) rfl (squareChordReciprocal index) rfl
      (Rational.Basic.scale (squareChordReciprocal index) (squareChordExpression index).numerator)
      (Rational.Reciprocal.residual (squareChordExpression index).denominator
        (squareChordReciprocal index)) rfl rfl (squareChordBlock index)
      (by
        change Contraction.block (min 1 (1 : Rational) * squareChords.minima index) _ = _
        rw [min_self, Rat.Fraction.Field.one_mul])
      (squareChordPrograms index) := by
  rw [show squareChordPrograms index = (squareChordSources.get index).program from vectorOfFn_apply _ index]
  rw [show squareChordSources.get index = _ from DependentVector.ofFn_get _ index]
  exact squareChords.prepareQuadraticSource_unit_original index (squareLeafDefined index)
    (squareChordExpression index) rfl (squareChordCeiling index) rfl (squareChordNumerator index) rfl
    (squareChordReciprocal index) rfl
    (Rational.Basic.scale (squareChordReciprocal index) (squareChordExpression index).numerator)
    (Rational.Reciprocal.residual (squareChordExpression index).denominator
      (squareChordReciprocal index)) rfl rfl (squareChordBlock index) rfl

/-- Each retained chord program admits the original prepared chord coefficient. -/
private theorem squareChordAdmitted (index : Fin squareLeaves.length) :
    (squareChordPrograms index).Admits ((squareChords.preparations.get index).turningCoefficient 1) := by
  rw [show squareChordPrograms index = (squareChordSources.get index).program from vectorOfFn_apply _ index]
  exact squareChords.quadraticSource_admitted index (by decide) (squareLeafDefined index)
    (squareChordExpression index) rfl (squareChordCeiling index) rfl (squareChordNumerator index) rfl
    (squareChordSources.get index)

/-- Complete each retained chord program's head once in the original leaf order. -/
private def squareChordHeads := vectorOfFn (fun index : Fin squareLeaves.length =>
  (squareChordPrograms index).output)

/-- Every saved chord head is the output of its same original program. -/
private theorem squareChordHeadOriginal (index : Fin squareLeaves.length) :
    squareChordHeads index = (squareChordPrograms index).output := vectorOfFn_apply _ index

/-- The chord word follows the original retained chord occurrence order. -/
private def squareChordWord := squareChords.positions.map squareChordPrograms

/-- Fold the completed chord heads in that same original order. -/
private def squareChordOutput := Sum.sumList (squareChords.positions.map squareChordHeads)

/-- The completed chord head fold is the original ordered program-output fold. -/
private theorem squareChordOutputOriginal : squareChordOutput = RefinementProgram.outputSum squareChordWord := by
  dsimp only [squareChordOutput, squareChordWord]
  rw [RefinementProgram.outputSum_eq_sumList, Data.List.Map.map_map]
  apply congrArg Sum.sumList
  apply Data.List.Map.map_congr_left
  intro index _
  exact squareChordHeadOriginal index

/-- Each radial row retains its original ordered program pointers. -/
private def squareRadialRows := vectorOfFn (fun index : Fin squareLeaves.length =>
  List.ofFn (fun cell => (squareRadialPrograms.get index) cell))

/-- Each saved radial row is the same original program sequence. -/
private theorem squareRadialRowsOriginal (index : Fin squareLeaves.length) :
    squareRadialRows index = List.ofFn (fun cell => (squareRadialPrograms.get index) cell) :=
  vectorOfFn_apply _ index

/-- The original chord and radial words retain their respective geometric folds. -/
private def squareChordGeometric := RefinementProgram.geometricSum squareChordWord

/-- The radial geometric fold follows the original flattened occurrence word. -/
private def squareRadialGeometric := RefinementProgram.geometricSum squareRadialWord

/-- Compare the retained chord and radial observations through their genuine original partitions. -/
private def squareRadialComparison := Turning.Prepared.partition_word_compare squareChords.curves
  (fun index => Line.Radial.cuts (squareChords.first index) (squareChords.last index)) squareRadialPartitions
  (fun index cell => Line.Radial.cellAt (squareRadialPartitions.get index) cell) (fun _ _ => rfl)
  squareChords.preparations squareRadialPhysicals squareChordPrograms squareRadialPrograms 1
  squareChordAdmitted squareRadialAdmitted squareRadialRows squareRadialRowsOriginal
  squareChords.positions squareRadialOccurrences rfl squareChordHeads squareChordHeadOriginal squareRadialHeads
  squareRadialHeadOriginal squareChordOutput squareRadialOutput squareChordGeometric squareRadialGeometric
  squareChordOutputOriginal squareRadialOutputOriginal rfl rfl

/-- The partition comparison retains the supplied chord and radial whole outputs. -/
private theorem squareRadialComparisonOriginal :
    squareRadialComparison.first = squareChordOutput ∧ squareRadialComparison.last = squareRadialOutput :=
  Turning.Prepared.partition_word_compare_original squareChords.curves
    (fun index => Line.Radial.cuts (squareChords.first index) (squareChords.last index)) squareRadialPartitions
    (fun index cell => Line.Radial.cellAt (squareRadialPartitions.get index) cell) (fun _ _ => rfl)
    squareChords.preparations squareRadialPhysicals squareChordPrograms squareRadialPrograms 1
    squareChordAdmitted squareRadialAdmitted squareRadialRows squareRadialRowsOriginal
    squareChords.positions squareRadialOccurrences rfl squareChordHeads squareChordHeadOriginal squareRadialHeads
    squareRadialHeadOriginal squareChordOutput squareRadialOutput squareChordGeometric squareRadialGeometric
    squareChordOutputOriginal squareRadialOutputOriginal rfl rfl

/-- The same retained chord output compares with the original radial output. -/
private def squareRadialMeaning := squareRadialComparison.onOutputs squareChordOutput squareRadialOutput
  squareRadialComparisonOriginal.1 squareRadialComparisonOriginal.2

/-- Each paired source keeps the original strict-cell axis. -/
private def factorSlopeAxes := vectorOfFn (fun index : Fin factorLeaves.length => (factorChords.cell index).axis)

/-- Every saved axis is the axis of its own retained strict source cell. -/
private theorem factorSlopeAxesOriginal (index : Fin factorLeaves.length) :
    factorSlopeAxes index = (factorChords.cell index).axis := vectorOfFn_apply _ index

/-- Pair the retained root partials with each original chord's partials. -/
private def factorSlopePartials := vectorOfFn (fun index : Fin factorLeaves.length => vectorOfFn (fun side : Fin 2 =>
  if side = 0 then factorPartials else (factorChords.preparations.get index).edge.derivatives))

/-- Each saved partial pair belongs to its original source or chord preparation. -/
private theorem factorSlopePartialsOriginal (index : Fin factorLeaves.length) (side : Fin 2) :
    (factorSlopePartials index) side = (factorChords.pairedPreparations index side).edge.derivatives := by
  dsimp only [factorSlopePartials]
  rw [vectorOfFn_apply, vectorOfFn_apply]
  by_cases zero : side = 0
  · subst side
    exact (factorChords.source_derivatives index).symm
  · have one : side = 1 := ((by decide : ∀ value : Fin 2, value = 0 ∨ value = 1) side).resolve_left zero
    subst side
    rfl

/-- Both pivot entries reuse the source-cell and endpoint-chord pivot caches. -/
private def factorSlopePivots := vectorOfFn (fun index : Fin factorLeaves.length => vectorOfFn (fun side : Fin 2 =>
  if side = 0 then (factorChords.cell index).pivot else factorChords.pivots index))

/-- Each saved pivot uses its same original preparation and retained axis. -/
private theorem factorSlopePivotsOriginal (index : Fin factorLeaves.length) (side : Fin 2) :
    (factorSlopePivots index) side = if factorSlopeAxes index then
      (factorChords.pairedPreparations index side).edge.imagPart else
      (factorChords.pairedPreparations index side).edge.realPart := by
  dsimp only [factorSlopePivots]
  rw [vectorOfFn_apply, vectorOfFn_apply, factorSlopeAxesOriginal]
  by_cases zero : side = 0
  · subst side
    exact (factorChords.cell index).pivot_axis
  · have one : side = 1 := ((by decide : ∀ value : Fin 2, value = 0 ∨ value = 1) side).resolve_left zero
    subst side
    exact factorChords.pivots_source index

/-- Retain each missing negative chord coordinate once for the transverse row. -/
private def factorNegativeChordCoordinates := vectorOfFn (fun index : Fin factorLeaves.length =>
  -(factorChords.preparations.get index).edge.realPart)

/-- Each transverse row keeps its original source cell and signed chord coordinate. -/
private def factorSlopeTransverses := vectorOfFn (fun index : Fin factorLeaves.length =>
  vectorOfFn (fun side : Fin 2 => if side = 0 then (factorChords.cell index).transverse else
    if factorSlopeAxes index then factorNegativeChordCoordinates index else
      (factorChords.preparations.get index).edge.imagPart))

/-- Each saved transverse uses the original preparation, axis and sign. -/
private theorem factorSlopeTransversesOriginal (index : Fin factorLeaves.length) (side : Fin 2) :
    (factorSlopeTransverses index) side = if factorSlopeAxes index then
      -(factorChords.pairedPreparations index side).edge.realPart else
      (factorChords.pairedPreparations index side).edge.imagPart := by
  dsimp only [factorSlopeTransverses]
  rw [vectorOfFn_apply, vectorOfFn_apply]
  by_cases zero : side = 0
  · subst side
    rw [factorSlopeAxesOriginal]
    exact (factorChords.cell index).transverse_axis
  · have one : side = 1 := ((by decide : ∀ value : Fin 2, value = 0 ∨ value = 1) side).resolve_left zero
    subst side
    cases chosen : factorSlopeAxes index
    · rfl
    · exact vectorOfFn_apply _ index

/-- The real partial reads the original formal derivative of its paired coordinate. -/
private theorem factorSlopeRealPartial (index : Fin factorLeaves.length) (side : Fin 2) :
    ((factorSlopePartials index) side).get 0 =
      Dense.Derivative.derivative (factorChords.pairedPreparations index side).edge.realPart := by
  rw [factorSlopePartialsOriginal]
  dsimp only [PolynomialEdge.derivatives]
  rw [vectorOfFn_apply, ite_eq_left (by decide)]

/-- The imaginary partial reads the original formal derivative of its paired coordinate. -/
private theorem factorSlopeImaginaryPartial (index : Fin factorLeaves.length) (side : Fin 2) :
    ((factorSlopePartials index) side).get 1 =
      Dense.Derivative.derivative (factorChords.pairedPreparations index side).edge.imagPart := by
  rw [factorSlopePartialsOriginal]
  dsimp only [PolynomialEdge.derivatives]
  rw [vectorOfFn_apply, ite_eq_right (by decide)]

/-- Retain the negative root-coordinate derivative once for all source leaves. -/
private def factorNegativeSourceDerivative := Dense.Derivative.derivative (-factorPrepared.edge.realPart)

/-- Retain each missing negative chord-coordinate derivative once. -/
private def factorNegativeChordDerivatives := vectorOfFn (fun index : Fin factorLeaves.length =>
  Dense.Derivative.derivative (factorNegativeChordCoordinates index))

/-- Each original source leaf reads the same negative root-coordinate derivative. -/
private theorem factorNegativeSourceDerivativeOriginal (index : Fin factorLeaves.length) :
    factorNegativeSourceDerivative = Dense.Derivative.derivative (-(factorChords.source index).edge.realPart) := by
  have viewed := congrArg (fun edge => Dense.Derivative.derivative (-edge.realPart))
    (factorChords.source_edge index)
  have restricted := congrArg (fun value : Turning.Prepared curve (factorPhysical index).start
    (factorPhysical index).finish => Dense.Derivative.derivative (-value.edge.realPart))
      (factorCoverSources.pieces_original index)
  exact (viewed.trans restricted).symm

/-- Each pivot derivative reads its already retained positive-coordinate partial. -/
private def factorSlopePivotDerivatives := vectorOfFn (fun index : Fin factorLeaves.length =>
  vectorOfFn (fun side : Fin 2 => if factorSlopeAxes index then ((factorSlopePartials index) side).get 1 else
    ((factorSlopePartials index) side).get 0))

/-- Each transverse derivative reads its original positive or signed coordinate cache. -/
private def factorSlopeTransverseDerivatives := vectorOfFn (fun index : Fin factorLeaves.length =>
  vectorOfFn (fun side : Fin 2 => if factorSlopeAxes index then
    (if side = 0 then factorNegativeSourceDerivative else factorNegativeChordDerivatives index)
    else ((factorSlopePartials index) side).get 1))

/-- Every saved pivot derivative is the formal derivative of its original pivot. -/
private theorem factorSlopePivotDerivativesOriginal (index : Fin factorLeaves.length) (side : Fin 2) :
    (factorSlopePivotDerivatives index) side = Dense.Derivative.derivative ((factorSlopePivots index) side) := by
  dsimp only [factorSlopePivotDerivatives]
  rw [vectorOfFn_apply, vectorOfFn_apply, factorSlopePivotsOriginal]
  cases chosen : factorSlopeAxes index
  · exact factorSlopeRealPartial index side
  · exact factorSlopeImaginaryPartial index side

/-- Every saved transverse derivative is the formal derivative of its original signed transverse. -/
private theorem factorSlopeTransverseDerivativesOriginal (index : Fin factorLeaves.length) (side : Fin 2) :
    (factorSlopeTransverseDerivatives index) side =
      Dense.Derivative.derivative ((factorSlopeTransverses index) side) := by
  dsimp only [factorSlopeTransverseDerivatives]
  rw [vectorOfFn_apply, vectorOfFn_apply, factorSlopeTransversesOriginal]
  cases chosen : factorSlopeAxes index
  · exact factorSlopeImaginaryPartial index side
  · by_cases zero : side = 0
    · subst side
      exact factorNegativeSourceDerivativeOriginal index
    · have one : side = 1 := ((by decide : ∀ value : Fin 2, value = 0 ∨ value = 1) side).resolve_left zero
      subst side
      change factorNegativeChordDerivatives index =
        Dense.Derivative.derivative (-(factorChords.preparations.get index).edge.realPart)
      exact (vectorOfFn_apply _ index).trans (congrArg Dense.Derivative.derivative (vectorOfFn_apply _ index))

/-- Construct the actual quotient, floor and common-kernel bank on the retained paired rows.

The bank keeps the original source cell, chord and signed coefficient
tables; it computes each missing quotient bound and common source once.
-/
private def factorSlopeBank := Turning.Prepared.SlopeSources.ofCaches
  factorChords.pairedCurves factorChords.pairedIntervals factorChords.pairedPreparations factorChords.cell
  factorChords.first factorChords.last factorSlopeAxes factorSlopePivots factorSlopeTransverses
  factorSlopePivotDerivatives factorSlopeTransverseDerivatives factorSlopeAxesOriginal factorSlopePivotsOriginal
  factorSlopeTransversesOriginal factorSlopePivotDerivativesOriginal factorSlopeTransverseDerivativesOriginal
  (fun index => (factorChords.cell index).pivotCertificate.squaredFloor) factorChords.minima (fun _ => rfl)
  (by
    intro index
    rw [factorSlopeAxesOriginal]
    exact factorChords.minima_source index)

/-- Each shared kernel program retains the same cached source and exact half factor. -/
private def factorSlopeCommon := vectorOfFn (fun index : Fin factorLeaves.length =>
  (factorSlopeBank.sources.get index).program.scale (⟨1 / 2, 0⟩ : Canonical))

/-- Each shared kernel program belongs to its same retained symmetric source. -/
private theorem factorSlopeCommonOriginal (index : Fin factorLeaves.length) :
    factorSlopeCommon index = (factorSlopeBank.sources.get index).program.scale (⟨1 / 2, 0⟩ : Canonical) :=
  vectorOfFn_apply _ index

/-- The paired program rows retain the original leaf source and chord source pointers. -/
private def factorSlopePrograms := vectorOfFn (fun index : Fin factorLeaves.length =>
  vectorOfFn (fun side : Fin 2 => if side = 0 then (factorCoverSources.sources.get index).program else
    factorChordPrograms index))

/-- Each paired program is the same saved physical-source or chord program. -/
private theorem factorSlopeProgramsOriginal (index : Fin factorLeaves.length) (side : Fin 2) :
    (factorSlopePrograms index) side = if side = 0 then (factorCoverSources.sources.get index).program else
      factorChordPrograms index := by
  dsimp only [factorSlopePrograms]
  rw [vectorOfFn_apply, vectorOfFn_apply]

/-- Adopt the original physical source only across its exact retained leaf-interval equation. -/
private def factorSlopeSourceView (index : Fin factorLeaves.length) :=
  (factorCoverSources.sources.get index).cast rfl (factorCoverSources.physical_original index)

/-- The exact interval adoption preserves the original source program. -/
private theorem factorSlopeSourceViewProgram (index : Fin factorLeaves.length) :
    (factorSlopeSourceView index).program = (factorCoverSources.sources.get index).program :=
  (factorCoverSources.sources.get index).cast_program rfl (factorCoverSources.physical_original index)

/-- The source pivot is the same original strict-cell pivot cache. -/
private theorem factorSlopeSourcePivot (index : Fin factorLeaves.length) :
    (factorSlopePivots index) 0 = (factorChords.cell index).pivot := by
  dsimp only [factorSlopePivots]
  rw [vectorOfFn_apply, vectorOfFn_apply]
  rfl

/-- The source transverse is the same original signed strict-cell cache. -/
private theorem factorSlopeSourceTransverse (index : Fin factorLeaves.length) :
    (factorSlopeTransverses index) 0 = (factorChords.cell index).transverse := by
  dsimp only [factorSlopeTransverses]
  rw [vectorOfFn_apply, vectorOfFn_apply]
  rfl

/-- The physical source retains the root turning expression and its original derivative tables. -/
private theorem factorSlopeRawOriginal (index : Fin factorLeaves.length) :
    factorRaw = (factorChords.pairedPreparations index 0).turningExpression ((factorSlopePartials index) 0) 1 := by
  have viewed := (factorChords.source index).turningExpression_eq_of_edge
    (factorCoverSources.pieces.get index) (factorChords.source_edge index) factorPartials 1
  have restricted := congrArg (fun value : Turning.Prepared curve (factorPhysical index).start
    (factorPhysical index).finish => value.turningExpression factorPartials 1)
      (factorCoverSources.pieces_original index)
  have original : (factorChords.source index).turningExpression factorPartials 1 = factorRaw :=
    viewed.trans (restricted.trans (factorPrepared.turningExpression_restrict factorPartials 1
      (factorPhysical index).start (factorPhysical index).finish))
  change factorRaw = (factorChords.source index).turningExpression ((factorSlopePartials index) 0) 1
  have same : (factorSlopePartials index) 0 = factorPartials :=
    (factorSlopePartialsOriginal index 0).trans (factorChords.source_derivatives index)
  rw [same]
  exact original.symm

/-- The actual physical leaf source is defined at every normalized leaf parameter. -/
private theorem factorSlopeLeafDomain (index : Fin factorLeaves.length) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    curve.denominatorAt ((factorPhysical index).start +
      ((factorPhysical index).finish - (factorPhysical index).start) * time) ≠ 0 := by
  have valid := (factorLeaves[index.val]'index.isLt).1.valid
  have inside := Geometry.Rational.Box.coordinate_between
    ⟨Fraction.Order.Basic.le_refl _, valid⟩ ⟨valid, Fraction.Order.Basic.le_refl _⟩ ⟨lower, upper⟩
  have same : (factorPhysical index).start + time * ((factorPhysical index).finish - (factorPhysical index).start) =
      (factorPhysical index).start + ((factorPhysical index).finish - (factorPhysical index).start) * time := by ring1
  change (factorPhysical index).start ≤ (factorPhysical index).start +
      time * ((factorPhysical index).finish - (factorPhysical index).start) ∧
    (factorPhysical index).start + time * ((factorPhysical index).finish - (factorPhysical index).start) ≤
      (factorPhysical index).finish at inside
  rw [same] at inside
  exact factorLeafDefined index _ inside

/-- At parameter one the retained signed transverse is the quadratic source's transverse. -/
private theorem factorSlopeQuadraticTransverse (index : Fin factorLeaves.length) (side : Fin 2) :
    (factorSlopeTransverses index) side = if (factorChords.cell index).axis then
      DensePolynomial.scale (-1 / (1 : Rational))
        (factorChords.pairedPreparations index side).edge.realPart else
      (factorChords.pairedPreparations index side).edge.imagPart := by
  rw [factorSlopeTransversesOriginal, factorSlopeAxesOriginal]
  cases selected : (factorChords.cell index).axis
  · rfl
  · rw [show (-1 : Rational) / 1 = -1 by decide, DensePolynomial.scale_neg_left,
      DensePolynomial.scale_one_left, DensePolynomial.neg_normalize]

/-- The retained common source admits the same symmetric slope kernel at parameter one. -/
private theorem factorSlopeCommonAdmitted (index : Fin factorLeaves.length) :
    (factorSlopeCommon index).Admits (fun time =>
      (⟨2 * factorSlopeBank.radii index /
        (1 + (1 : Rational) * (-factorSlopeBank.radii index + 2 * factorSlopeBank.radii index * time) ^ 2),
        0⟩ : Canonical)) := by
  have actual := Canonical.Circle.Source.interval_half_admits_ofSource
    (-factorSlopeBank.radii index) (factorSlopeBank.radii index) _ _ _ (factorSlopeBank.sources.get index)
    (factorSlopeCommon index) (factorSlopeCommonOriginal index)
  apply actual.congr
  intro time _ _
  rw [show factorSlopeBank.radii index - -factorSlopeBank.radii index = 2 * factorSlopeBank.radii index by ring1,
    Rat.Fraction.Field.one_mul]

/-- Adopt the original physical leaf head and its completed geometric comparison. -/
private def factorSlopeSourceObservation (index : Fin factorLeaves.length) :=
  let program := (factorCoverSources.sources.get index).program
  let head := factorCoverSources.heads index
  let geometric := program.geometric
  let compared := Program.Comparison.output_equivalent_geometric_ofObservations
    program head geometric (factorCoverSources.heads_original index) rfl
  RefinementProgram.Observation.ofCaches program head geometric (factorCoverSources.heads_original index) rfl
    compared rfl

/-- The completed chord head belongs to the same retained chord source program. -/
private theorem factorChordHeadSourceOriginal (index : Fin factorLeaves.length) :
    factorChordHeads index = (factorChordSources.get index).program.output :=
  (factorChordHeadOriginal index).trans (congrArg RefinementProgram.output (vectorOfFn_apply _ index))

/-- Adopt the original chord head and its completed geometric comparison. -/
private def factorSlopeChordObservation (index : Fin factorLeaves.length) :=
  let program := (factorChordSources.get index).program
  let head := factorChordHeads index
  let geometric := program.geometric
  let compared := Program.Comparison.output_equivalent_geometric_ofObservations
    program head geometric (factorChordHeadSourceOriginal index) rfl
  RefinementProgram.Observation.ofCaches program head geometric (factorChordHeadSourceOriginal index) rfl
    compared rfl

/-- The retained quotient bank chooses the radius from its original source floor. -/
private theorem factorSlopeRadiusOriginal (index : Fin factorLeaves.length) :
    factorSlopeBank.radii index = ((factorSlopeBank.values.get index).get 0).numeratorBounds.value /
      (factorChords.cell index).pivotCertificate.squaredFloor + 1 := by
  rw [factorSlopeBank.radius_original, Turn.Path.HalfPlane.ratioRadius_original,
    factorSlopeBank.sourceFloor_original]
  rfl

/-- Compare the actual physical-leaf and endpoint-chord observations using their retained slope bank. -/
private def factorSlopeLeafComparison (index : Fin factorLeaves.length) :=
  factorChords.quadratic_output_equivalent_ofObservations index (by decide) (factorLeafDefined index)
    (factorChordExpression index) rfl (factorChordCeiling index) rfl (factorChordNumerator index) rfl
    (factorChordSources.get index) factorPartials rfl rfl factorSlopeLeafDomain
    (fun side => (factorSlopePartials index) side) (factorSlopePartialsOriginal index)
    (fun side => (factorSlopePivots index) side) (fun side => (factorSlopeTransverses index) side)
    (fun side => (factorSlopePivotDerivatives index) side) (fun side => (factorSlopeTransverseDerivatives index) side)
    (fun side => (factorSlopePivotsOriginal index side).trans (by rw [factorSlopeAxesOriginal]))
    (factorSlopeQuadraticTransverse index) (factorSlopePivotDerivativesOriginal index)
    (factorSlopeTransverseDerivativesOriginal index) (fun side => (factorSlopeBank.values.get index).get side)
    (factorSlopeBank.radii index) (factorSlopeBank.factors index) (factorSlopeRadiusOriginal index)
    (factorSlopeBank.factor_original index) (factorSlopeCommon index) (factorSlopeCommonAdmitted index)
    (factorSlopeSourceObservation index) (factorSlopeChordObservation index)

/-- The source observation keeps the original saved leaf head. -/
private theorem factorSlopeSourceObservationOutput (index : Fin factorLeaves.length) :
    (factorSlopeSourceObservation index).output = factorCoverSources.heads index := by
  dsimp only [factorSlopeSourceObservation]
  apply RefinementProgram.Observation.ofCaches_output

/-- The chord observation keeps the original saved chord head. -/
private theorem factorSlopeChordObservationOutput (index : Fin factorLeaves.length) :
    (factorSlopeChordObservation index).output = factorChordHeads index := by
  dsimp only [factorSlopeChordObservation]
  apply RefinementProgram.Observation.ofCaches_output

/-- The local comparison reads the same two retained source and chord heads. -/
private def factorSlopeHeadComparison (index : Fin factorLeaves.length) :
    Equivalence.NamedEquivalent (factorCoverSources.heads index).name (factorChordHeads index).name := by
  have actual := factorSlopeLeafComparison index
  rw [factorSlopeSourceObservationOutput, factorSlopeChordObservationOutput] at actual
  exact actual

/-- The chord positions select the original physical leaf program word in its retained order. -/
private theorem factorSlopeSourceWord :
    factorChords.positions.map (fun index => (factorCoverSources.sources.get index).program) = factorLeafWord := by
  rw [factorChords.positions_original, Data.List.OfFn.Basic.map_ofFn]
  change List.ofFn (fun index => (factorCoverSources.sources.get index).program) = factorCoverSources.word
  exact factorCoverSources.word_original.symm

/-- The physical source output is the fold of that same ordered word. -/
private theorem factorSlopeSourceOutputOriginal : factorCoverSources.outputSum = RefinementProgram.outputSum
    (factorChords.positions.map (fun index => (factorCoverSources.sources.get index).program)) :=
  factorCoverSources.outputSum_original.trans (congrArg RefinementProgram.outputSum factorSlopeSourceWord.symm)

/-- The paired source word retains the actual physical-source programs. -/
private theorem factorSlopeSourceProgramWord :
    factorChords.positions.map (fun index => (factorSlopePrograms index) 0) =
      factorChords.positions.map (fun index => (factorCoverSources.sources.get index).program) := by
  apply Data.List.Map.map_congr_left
  intro index _
  exact factorSlopeProgramsOriginal index 0

/-- The paired chord word retains the actual chord-source programs. -/
private theorem factorSlopeChordProgramWord :
    factorChords.positions.map (fun index => (factorSlopePrograms index) 1) = factorChordWord := by
  apply Data.List.Map.map_congr_left
  intro index _
  exact factorSlopeProgramsOriginal index 1

/-- The physical head is the output of its retained paired program. -/
private theorem factorSlopeSourceHeadOriginal (index : Fin factorLeaves.length) :
    factorCoverSources.heads index = ((factorSlopePrograms index) 0).output :=
  (factorCoverSources.heads_original index).trans
    (congrArg RefinementProgram.output (factorSlopeProgramsOriginal index 0).symm)

/-- The chord head is the output of its retained paired program. -/
private theorem factorSlopeTargetHeadOriginal (index : Fin factorLeaves.length) :
    factorChordHeads index = ((factorSlopePrograms index) 1).output :=
  (factorChordHeadOriginal index).trans
    (congrArg RefinementProgram.output (factorSlopeProgramsOriginal index 1).symm)

/-- The paired chord program retains its original strict-cell factory provenance. -/
private theorem factorSlopeChordFactoryOriginal (index : Fin factorLeaves.length) :
    Turning.Prepared.segmentProgramOriginal (factorChords.source index) (factorChords.cell index)
      (factorChords.first index) (factorChords.last index) (factorChords.first_point index)
      (factorChords.last_point index) (factorLeafDefined index) (factorChords.curves index)
      (factorChords.curves_original index) (factorChords.preparations.get index) (factorChords.pivots index)
      (factorChords.pivots_source index) (factorChords.minima index) (factorChordCeiling index)
      (factorChords.minima_source index)
      (factorChords.unitQuadraticSource_ceiling index (factorChordCeiling index) rfl)
      (factorChordExpression index) rfl (factorChordNumerator index) rfl (factorChordReciprocal index) rfl
      (Rational.Basic.scale (factorChordReciprocal index) (factorChordExpression index).numerator)
      (Rational.Reciprocal.residual (factorChordExpression index).denominator
        (factorChordReciprocal index)) rfl rfl (factorChordBlock index)
      (by
        change Contraction.block (min 1 (1 : Rational) * factorChords.minima index) _ = _
        rw [min_self, Rat.Fraction.Field.one_mul])
      ((factorSlopePrograms index) 1) := by
  rw [factorSlopeProgramsOriginal index 1]
  exact factorChordFactoryOriginal index

/-- The source and chord whole folds are compared by their original source factory. -/
private def factorStageSourceComparison : RefinementProgram.OutputSumComparison
    (factorChords.positions.map (fun index => (factorSlopePrograms index) 0))
    (factorChords.positions.map (fun index => (factorSlopePrograms index) 1)) :=
  Turning.Prepared.segment_word_compare_ofSourcesAndWholeObservations
  factorChords.pairedCurves factorChords.pairedIntervals factorChords.pairedPreparations factorSlopeAxes
  (fun index side => (factorSlopePartials index) side) factorSlopePartialsOriginal
  (fun index side => (factorSlopePivots index) side) (fun index side => (factorSlopeTransverses index) side)
  (fun index side => (factorSlopePivotDerivatives index) side)
  (fun index side => (factorSlopeTransverseDerivatives index) side)
  factorSlopePivotsOriginal factorSlopeTransversesOriginal factorSlopePivotDerivativesOriginal
  factorSlopeTransverseDerivativesOriginal factorSlopeBank.radii factorSlopeBank.factors
  factorSlopeBank.factor_original factorChords.cell factorSlopeSourcePivot factorSlopeSourceTransverse
  factorChords.first factorChords.last factorChords.first_point factorChords.last_point factorLeafDefined
  factorChords.curves_original (fun _ => rfl)
  (fun index side => (factorSlopeBank.values.get index).get side) (fun index side => factorSlopeBank.floors index side)
  factorSlopeBank.sourceFloor_original factorSlopeBank.targetFloor_original
  (fun index => (factorSlopeBank.radius_original index).symm.le)
  (fun index side => (factorSlopePrograms index) side) factorSlopeCommon factorCoverSources.heads factorChordHeads
  factorSlopeSourceHeadOriginal factorSlopeTargetHeadOriginal
  (fun _ => factorRaw) factorSlopeRawOriginal (fun _ => factorFloor)
  (fun _ => factorReal.value + factorImaginary.value)
  (fun index => ((factorPhysical index).finish - (factorPhysical index).start) ^ 2 *
    ((factorReal.value + factorImaginary.value) * (factorRealDerivative.value + factorImaginaryDerivative.value)))
  factorSlopeSourceView (fun index => (factorSlopeProgramsOriginal index 0).trans
    (factorSlopeSourceViewProgram index).symm)
  (fun index => factorChords.preparations.get index) factorChords.pivots factorChords.pivots_source
  factorChords.minima factorChordCeiling factorChords.minima_source
  (fun index => factorChords.unitQuadraticSource_ceiling index (factorChordCeiling index) rfl)
  factorChordExpression (fun _ => rfl) factorChordNumerator (fun _ => rfl) factorChordReciprocal (fun _ => rfl)
  (fun index => Rational.Basic.scale (factorChordReciprocal index) (factorChordExpression index).numerator)
  (fun index => Rational.Reciprocal.residual (factorChordExpression index).denominator
    (factorChordReciprocal index)) (fun _ => rfl) (fun _ => rfl) factorChordBlock
  (by
    intro index
    change Contraction.block (min 1 (1 : Rational) * factorChords.minima index) _ = _
    rw [min_self, Rat.Fraction.Field.one_mul])
  factorSlopeChordFactoryOriginal
  (fun _ => 1)
  (fun index => 1 + 2 * ((-factorSlopeBank.radii index) ^ 2 +
    (factorSlopeBank.radii index - -factorSlopeBank.radii index) ^ 2))
  (fun index => 4 * (factorSlopeBank.radii index - -factorSlopeBank.radii index) ^ 2)
  (fun index => factorSlopeBank.sources.get index) factorSlopeCommonOriginal
  factorChords.positions factorCoverSources.outputSum factorChordOutput
  (factorSlopeSourceOutputOriginal.trans (congrArg RefinementProgram.outputSum factorSlopeSourceProgramWord.symm))
  (factorChordOutputOriginal.trans (congrArg RefinementProgram.outputSum factorSlopeChordProgramWord.symm))
  factorLeafGeometric factorChordGeometric
  ((congrArg RefinementProgram.geometricSum factorSlopeSourceWord.symm).trans
    (congrArg RefinementProgram.geometricSum factorSlopeSourceProgramWord.symm))
  (congrArg RefinementProgram.geometricSum factorSlopeChordProgramWord.symm)

/-- The retained comparison is exactly the source-derived whole-observation factory call. -/
private theorem factorStageSourceComparisonOriginal : factorStageSourceComparison =
  Turning.Prepared.segment_word_compare_ofSourcesAndWholeObservations
  factorChords.pairedCurves factorChords.pairedIntervals factorChords.pairedPreparations factorSlopeAxes
  (fun index side => (factorSlopePartials index) side) factorSlopePartialsOriginal
  (fun index side => (factorSlopePivots index) side) (fun index side => (factorSlopeTransverses index) side)
  (fun index side => (factorSlopePivotDerivatives index) side)
  (fun index side => (factorSlopeTransverseDerivatives index) side)
  factorSlopePivotsOriginal factorSlopeTransversesOriginal factorSlopePivotDerivativesOriginal
  factorSlopeTransverseDerivativesOriginal factorSlopeBank.radii factorSlopeBank.factors
  factorSlopeBank.factor_original factorChords.cell factorSlopeSourcePivot factorSlopeSourceTransverse
  factorChords.first factorChords.last factorChords.first_point factorChords.last_point factorLeafDefined
  factorChords.curves_original (fun _ => rfl)
  (fun index side => (factorSlopeBank.values.get index).get side) (fun index side => factorSlopeBank.floors index side)
  factorSlopeBank.sourceFloor_original factorSlopeBank.targetFloor_original
  (fun index => (factorSlopeBank.radius_original index).symm.le)
  (fun index side => (factorSlopePrograms index) side) factorSlopeCommon factorCoverSources.heads factorChordHeads
  factorSlopeSourceHeadOriginal factorSlopeTargetHeadOriginal
  (fun _ => factorRaw) factorSlopeRawOriginal (fun _ => factorFloor)
  (fun _ => factorReal.value + factorImaginary.value)
  (fun index => ((factorPhysical index).finish - (factorPhysical index).start) ^ 2 *
    ((factorReal.value + factorImaginary.value) * (factorRealDerivative.value + factorImaginaryDerivative.value)))
  factorSlopeSourceView (fun index => (factorSlopeProgramsOriginal index 0).trans
    (factorSlopeSourceViewProgram index).symm)
  (fun index => factorChords.preparations.get index) factorChords.pivots factorChords.pivots_source
  factorChords.minima factorChordCeiling factorChords.minima_source
  (fun index => factorChords.unitQuadraticSource_ceiling index (factorChordCeiling index) rfl)
  factorChordExpression (fun _ => rfl) factorChordNumerator (fun _ => rfl) factorChordReciprocal (fun _ => rfl)
  (fun index => Rational.Basic.scale (factorChordReciprocal index) (factorChordExpression index).numerator)
  (fun index => Rational.Reciprocal.residual (factorChordExpression index).denominator
    (factorChordReciprocal index)) (fun _ => rfl) (fun _ => rfl) factorChordBlock
  (by
    intro index
    change Contraction.block (min 1 (1 : Rational) * factorChords.minima index) _ = _
    rw [min_self, Rat.Fraction.Field.one_mul])
  factorSlopeChordFactoryOriginal
  (fun _ => 1)
  (fun index => 1 + 2 * ((-factorSlopeBank.radii index) ^ 2 +
    (factorSlopeBank.radii index - -factorSlopeBank.radii index) ^ 2))
  (fun index => 4 * (factorSlopeBank.radii index - -factorSlopeBank.radii index) ^ 2)
  (fun index => factorSlopeBank.sources.get index) factorSlopeCommonOriginal
  factorChords.positions factorCoverSources.outputSum factorChordOutput
  (factorSlopeSourceOutputOriginal.trans (congrArg RefinementProgram.outputSum factorSlopeSourceProgramWord.symm))
  (factorChordOutputOriginal.trans (congrArg RefinementProgram.outputSum factorSlopeChordProgramWord.symm))
  factorLeafGeometric factorChordGeometric
  ((congrArg RefinementProgram.geometricSum factorSlopeSourceWord.symm).trans
    (congrArg RefinementProgram.geometricSum factorSlopeSourceProgramWord.symm))
  (congrArg RefinementProgram.geometricSum factorSlopeChordProgramWord.symm) := rfl

/-- The genuine source factory retains both original whole outputs. -/
private theorem factorStageSourceComparisonFields :
    factorStageSourceComparison.first = factorCoverSources.outputSum ∧
      factorStageSourceComparison.last = factorChordOutput :=
  Turning.Prepared.segment_word_compare_ofSourcesAndWholeObservations_original
  factorChords.pairedCurves factorChords.pairedIntervals factorChords.pairedPreparations factorSlopeAxes
  (fun index side => (factorSlopePartials index) side) factorSlopePartialsOriginal
  (fun index side => (factorSlopePivots index) side) (fun index side => (factorSlopeTransverses index) side)
  (fun index side => (factorSlopePivotDerivatives index) side)
  (fun index side => (factorSlopeTransverseDerivatives index) side)
  factorSlopePivotsOriginal factorSlopeTransversesOriginal factorSlopePivotDerivativesOriginal
  factorSlopeTransverseDerivativesOriginal factorSlopeBank.radii factorSlopeBank.factors
  factorSlopeBank.factor_original factorChords.cell factorSlopeSourcePivot factorSlopeSourceTransverse
  factorChords.first factorChords.last factorChords.first_point factorChords.last_point factorLeafDefined
  factorChords.curves_original (fun _ => rfl)
  (fun index side => (factorSlopeBank.values.get index).get side) (fun index side => factorSlopeBank.floors index side)
  factorSlopeBank.sourceFloor_original factorSlopeBank.targetFloor_original
  (fun index => (factorSlopeBank.radius_original index).symm.le)
  (fun index side => (factorSlopePrograms index) side) factorSlopeCommon factorCoverSources.heads factorChordHeads
  factorSlopeSourceHeadOriginal factorSlopeTargetHeadOriginal
  (fun _ => factorRaw) factorSlopeRawOriginal (fun _ => factorFloor)
  (fun _ => factorReal.value + factorImaginary.value)
  (fun index => ((factorPhysical index).finish - (factorPhysical index).start) ^ 2 *
    ((factorReal.value + factorImaginary.value) * (factorRealDerivative.value + factorImaginaryDerivative.value)))
  factorSlopeSourceView (fun index => (factorSlopeProgramsOriginal index 0).trans
    (factorSlopeSourceViewProgram index).symm)
  (fun index => factorChords.preparations.get index) factorChords.pivots factorChords.pivots_source
  factorChords.minima factorChordCeiling factorChords.minima_source
  (fun index => factorChords.unitQuadraticSource_ceiling index (factorChordCeiling index) rfl)
  factorChordExpression (fun _ => rfl) factorChordNumerator (fun _ => rfl) factorChordReciprocal (fun _ => rfl)
  (fun index => Rational.Basic.scale (factorChordReciprocal index) (factorChordExpression index).numerator)
  (fun index => Rational.Reciprocal.residual (factorChordExpression index).denominator
    (factorChordReciprocal index)) (fun _ => rfl) (fun _ => rfl) factorChordBlock
  (by
    intro index
    change Contraction.block (min 1 (1 : Rational) * factorChords.minima index) _ = _
    rw [min_self, Rat.Fraction.Field.one_mul])
  factorSlopeChordFactoryOriginal
  (fun _ => 1)
  (fun index => 1 + 2 * ((-factorSlopeBank.radii index) ^ 2 +
    (factorSlopeBank.radii index - -factorSlopeBank.radii index) ^ 2))
  (fun index => 4 * (factorSlopeBank.radii index - -factorSlopeBank.radii index) ^ 2)
  (fun index => factorSlopeBank.sources.get index) factorSlopeCommonOriginal
  factorChords.positions factorCoverSources.outputSum factorChordOutput
  (factorSlopeSourceOutputOriginal.trans (congrArg RefinementProgram.outputSum factorSlopeSourceProgramWord.symm))
  (factorChordOutputOriginal.trans (congrArg RefinementProgram.outputSum factorSlopeChordProgramWord.symm))
  factorLeafGeometric factorChordGeometric
  ((congrArg RefinementProgram.geometricSum factorSlopeSourceWord.symm).trans
    (congrArg RefinementProgram.geometricSum factorSlopeSourceProgramWord.symm))
  (congrArg RefinementProgram.geometricSum factorSlopeChordProgramWord.symm)

/-- The stage controller consumes the same factory's retained outputs. -/
private def factorStageSourceController := factorStageSourceComparison.onOutputs
  factorCoverSources.outputSum factorChordOutput factorStageSourceComparisonFields.1
  factorStageSourceComparisonFields.2

/-- The stage controller uses the two fields of that same comparison. -/
private theorem factorStageSourceControllerOriginal : factorStageSourceController =
    factorStageSourceComparison.onOutputs factorCoverSources.outputSum factorChordOutput
      factorStageSourceComparisonFields.1 factorStageSourceComparisonFields.2 := rfl

/-- Compare the original ordered physical and chord head banks through their actual local slope controllers.

Both whole outputs and each local observation are the previously retained
values. Only the necessary ordered tail comparisons are constructed.
-/
private def factorSlopeComparison := RefinementProgram.outputSum_map_compare_ofObservations
  (fun index => (factorCoverSources.sources.get index).program) factorChordPrograms factorCoverSources.heads
  factorChordHeads factorCoverSources.heads_original factorChordHeadOriginal factorSlopeHeadComparison
  factorChords.positions factorCoverSources.outputSum factorChordOutput factorSlopeSourceOutputOriginal
  factorChordOutputOriginal

/-- The ordered slope comparison retains both original whole-output caches. -/
private theorem factorSlopeComparisonOriginal :
    factorSlopeComparison.first = factorCoverSources.outputSum ∧ factorSlopeComparison.last = factorChordOutput :=
  RefinementProgram.outputSum_map_compare_ofObservations_original
    (fun index => (factorCoverSources.sources.get index).program) factorChordPrograms factorCoverSources.heads
    factorChordHeads factorCoverSources.heads_original factorChordHeadOriginal factorSlopeHeadComparison
    factorChords.positions factorCoverSources.outputSum factorChordOutput factorSlopeSourceOutputOriginal
    factorChordOutputOriginal

/-- Adopt the same physical-leaf and chord outputs from the completed ordered slope comparison. -/
private def factorSlopeMeaning := factorSlopeComparison.onOutputs factorCoverSources.outputSum factorChordOutput
  factorSlopeComparisonOriginal.1 factorSlopeComparisonOriginal.2

/-- The original factor integral's imaginary projection reaches its actual retained radial output. -/
private def factorSourceRadialMeaning :=
  (factorCoveredMeaning.trans factorStageSourceController).trans factorRadialMeaning

/-- Each paired source keeps the original strict-cell axis. -/
private def secondSlopeAxes := vectorOfFn (fun index : Fin secondLeaves.length => (secondChords.cell index).axis)

/-- Every saved axis is the axis of its own retained strict source cell. -/
private theorem secondSlopeAxesOriginal (index : Fin secondLeaves.length) :
    secondSlopeAxes index = (secondChords.cell index).axis := vectorOfFn_apply _ index

/-- Pair the retained root partials with each original chord's partials. -/
private def secondSlopePartials := vectorOfFn (fun index : Fin secondLeaves.length => vectorOfFn (fun side : Fin 2 =>
  if side = 0 then factorPartials else (secondChords.preparations.get index).edge.derivatives))

/-- Each saved partial pair belongs to its original source or chord preparation. -/
private theorem secondSlopePartialsOriginal (index : Fin secondLeaves.length) (side : Fin 2) :
    (secondSlopePartials index) side = (secondChords.pairedPreparations index side).edge.derivatives := by
  dsimp only [secondSlopePartials]
  rw [vectorOfFn_apply, vectorOfFn_apply]
  by_cases zero : side = 0
  · subst side
    exact (secondChords.source_derivatives index).symm
  · have one : side = 1 := ((by decide : ∀ value : Fin 2, value = 0 ∨ value = 1) side).resolve_left zero
    subst side
    rfl

/-- Both pivot entries reuse the source-cell and endpoint-chord pivot caches. -/
private def secondSlopePivots := vectorOfFn (fun index : Fin secondLeaves.length => vectorOfFn (fun side : Fin 2 =>
  if side = 0 then (secondChords.cell index).pivot else secondChords.pivots index))

/-- Each saved pivot uses its same original preparation and retained axis. -/
private theorem secondSlopePivotsOriginal (index : Fin secondLeaves.length) (side : Fin 2) :
    (secondSlopePivots index) side = if secondSlopeAxes index then
      (secondChords.pairedPreparations index side).edge.imagPart else
      (secondChords.pairedPreparations index side).edge.realPart := by
  dsimp only [secondSlopePivots]
  rw [vectorOfFn_apply, vectorOfFn_apply, secondSlopeAxesOriginal]
  by_cases zero : side = 0
  · subst side
    exact (secondChords.cell index).pivot_axis
  · have one : side = 1 := ((by decide : ∀ value : Fin 2, value = 0 ∨ value = 1) side).resolve_left zero
    subst side
    exact secondChords.pivots_source index

/-- Retain each missing negative chord coordinate once for the transverse row. -/
private def secondNegativeChordCoordinates := vectorOfFn (fun index : Fin secondLeaves.length =>
  -(secondChords.preparations.get index).edge.realPart)

/-- Each transverse row keeps its original source cell and signed chord coordinate. -/
private def secondSlopeTransverses := vectorOfFn (fun index : Fin secondLeaves.length =>
  vectorOfFn (fun side : Fin 2 => if side = 0 then (secondChords.cell index).transverse else
    if secondSlopeAxes index then secondNegativeChordCoordinates index else
      (secondChords.preparations.get index).edge.imagPart))

/-- Each saved transverse uses the original preparation, axis and sign. -/
private theorem secondSlopeTransversesOriginal (index : Fin secondLeaves.length) (side : Fin 2) :
    (secondSlopeTransverses index) side = if secondSlopeAxes index then
      -(secondChords.pairedPreparations index side).edge.realPart else
      (secondChords.pairedPreparations index side).edge.imagPart := by
  dsimp only [secondSlopeTransverses]
  rw [vectorOfFn_apply, vectorOfFn_apply]
  by_cases zero : side = 0
  · subst side
    rw [secondSlopeAxesOriginal]
    exact (secondChords.cell index).transverse_axis
  · have one : side = 1 := ((by decide : ∀ value : Fin 2, value = 0 ∨ value = 1) side).resolve_left zero
    subst side
    cases chosen : secondSlopeAxes index
    · rfl
    · exact vectorOfFn_apply _ index

/-- The real partial reads the original formal derivative of its paired coordinate. -/
private theorem secondSlopeRealPartial (index : Fin secondLeaves.length) (side : Fin 2) :
    ((secondSlopePartials index) side).get 0 =
      Dense.Derivative.derivative (secondChords.pairedPreparations index side).edge.realPart := by
  rw [secondSlopePartialsOriginal]
  dsimp only [PolynomialEdge.derivatives]
  rw [vectorOfFn_apply, ite_eq_left (by decide)]

/-- The imaginary partial reads the original formal derivative of its paired coordinate. -/
private theorem secondSlopeImaginaryPartial (index : Fin secondLeaves.length) (side : Fin 2) :
    ((secondSlopePartials index) side).get 1 =
      Dense.Derivative.derivative (secondChords.pairedPreparations index side).edge.imagPart := by
  rw [secondSlopePartialsOriginal]
  dsimp only [PolynomialEdge.derivatives]
  rw [vectorOfFn_apply, ite_eq_right (by decide)]

/-- Retain each missing negative chord-coordinate derivative once. -/
private def secondNegativeChordDerivatives := vectorOfFn (fun index : Fin secondLeaves.length =>
  Dense.Derivative.derivative (secondNegativeChordCoordinates index))

/-- Each original source leaf reads the same negative root-coordinate derivative. -/
private theorem secondNegativeSourceDerivativeOriginal (index : Fin secondLeaves.length) :
    factorNegativeSourceDerivative = Dense.Derivative.derivative (-(secondChords.source index).edge.realPart) := by
  have viewed := congrArg (fun edge => Dense.Derivative.derivative (-edge.realPart))
    (secondChords.source_edge index)
  have restricted := congrArg (fun value : Turning.Prepared curve (secondPhysical index).start
    (secondPhysical index).finish => Dense.Derivative.derivative (-value.edge.realPart))
      (secondCoverSources.pieces_original index)
  exact (viewed.trans restricted).symm

/-- Each pivot derivative reads its already retained positive-coordinate partial. -/
private def secondSlopePivotDerivatives := vectorOfFn (fun index : Fin secondLeaves.length =>
  vectorOfFn (fun side : Fin 2 => if secondSlopeAxes index then ((secondSlopePartials index) side).get 1 else
    ((secondSlopePartials index) side).get 0))

/-- Each transverse derivative reads its original positive or signed coordinate cache. -/
private def secondSlopeTransverseDerivatives := vectorOfFn (fun index : Fin secondLeaves.length =>
  vectorOfFn (fun side : Fin 2 => if secondSlopeAxes index then
    (if side = 0 then factorNegativeSourceDerivative else secondNegativeChordDerivatives index)
    else ((secondSlopePartials index) side).get 1))

/-- Every saved pivot derivative is the formal derivative of its original pivot. -/
private theorem secondSlopePivotDerivativesOriginal (index : Fin secondLeaves.length) (side : Fin 2) :
    (secondSlopePivotDerivatives index) side = Dense.Derivative.derivative ((secondSlopePivots index) side) := by
  dsimp only [secondSlopePivotDerivatives]
  rw [vectorOfFn_apply, vectorOfFn_apply, secondSlopePivotsOriginal]
  cases chosen : secondSlopeAxes index
  · exact secondSlopeRealPartial index side
  · exact secondSlopeImaginaryPartial index side

/-- Every saved transverse derivative is the formal derivative of its original signed transverse. -/
private theorem secondSlopeTransverseDerivativesOriginal (index : Fin secondLeaves.length) (side : Fin 2) :
    (secondSlopeTransverseDerivatives index) side =
      Dense.Derivative.derivative ((secondSlopeTransverses index) side) := by
  dsimp only [secondSlopeTransverseDerivatives]
  rw [vectorOfFn_apply, vectorOfFn_apply, secondSlopeTransversesOriginal]
  cases chosen : secondSlopeAxes index
  · exact secondSlopeImaginaryPartial index side
  · by_cases zero : side = 0
    · subst side
      exact secondNegativeSourceDerivativeOriginal index
    · have one : side = 1 := ((by decide : ∀ value : Fin 2, value = 0 ∨ value = 1) side).resolve_left zero
      subst side
      change secondNegativeChordDerivatives index =
        Dense.Derivative.derivative (-(secondChords.preparations.get index).edge.realPart)
      exact (vectorOfFn_apply _ index).trans (congrArg Dense.Derivative.derivative (vectorOfFn_apply _ index))

/-- Construct the actual quotient, floor and common-kernel bank on the retained paired rows.

The bank keeps the original source cell, chord and signed coefficient
tables; it computes each missing quotient bound and common source once.
-/
private def secondSlopeBank := Turning.Prepared.SlopeSources.ofCaches
  secondChords.pairedCurves secondChords.pairedIntervals secondChords.pairedPreparations secondChords.cell
  secondChords.first secondChords.last secondSlopeAxes secondSlopePivots secondSlopeTransverses
  secondSlopePivotDerivatives secondSlopeTransverseDerivatives secondSlopeAxesOriginal secondSlopePivotsOriginal
  secondSlopeTransversesOriginal secondSlopePivotDerivativesOriginal secondSlopeTransverseDerivativesOriginal
  (fun index => (secondChords.cell index).pivotCertificate.squaredFloor) secondChords.minima (fun _ => rfl)
  (by
    intro index
    rw [secondSlopeAxesOriginal]
    exact secondChords.minima_source index)

/-- Each shared kernel program retains the same cached source and exact half factor. -/
private def secondSlopeCommon := vectorOfFn (fun index : Fin secondLeaves.length =>
  (secondSlopeBank.sources.get index).program.scale (⟨1 / 2, 0⟩ : Canonical))

/-- Each shared kernel program belongs to its same retained symmetric source. -/
private theorem secondSlopeCommonOriginal (index : Fin secondLeaves.length) :
    secondSlopeCommon index = (secondSlopeBank.sources.get index).program.scale (⟨1 / 2, 0⟩ : Canonical) :=
  vectorOfFn_apply _ index

/-- The paired program rows retain the original leaf source and chord source pointers. -/
private def secondSlopePrograms := vectorOfFn (fun index : Fin secondLeaves.length =>
  vectorOfFn (fun side : Fin 2 => if side = 0 then (secondCoverSources.sources.get index).program else
    secondChordPrograms index))

/-- Each paired program is the same saved physical-source or chord program. -/
private theorem secondSlopeProgramsOriginal (index : Fin secondLeaves.length) (side : Fin 2) :
    (secondSlopePrograms index) side = if side = 0 then (secondCoverSources.sources.get index).program else
      secondChordPrograms index := by
  dsimp only [secondSlopePrograms]
  rw [vectorOfFn_apply, vectorOfFn_apply]

/-- Adopt the original physical source only across its exact retained leaf-interval equation. -/
private def secondSlopeSourceView (index : Fin secondLeaves.length) :=
  (secondCoverSources.sources.get index).cast rfl (secondCoverSources.physical_original index)

/-- The exact interval adoption preserves the original source program. -/
private theorem secondSlopeSourceViewProgram (index : Fin secondLeaves.length) :
    (secondSlopeSourceView index).program = (secondCoverSources.sources.get index).program :=
  (secondCoverSources.sources.get index).cast_program rfl (secondCoverSources.physical_original index)

/-- The source pivot is the same original strict-cell pivot cache. -/
private theorem secondSlopeSourcePivot (index : Fin secondLeaves.length) :
    (secondSlopePivots index) 0 = (secondChords.cell index).pivot := by
  dsimp only [secondSlopePivots]
  rw [vectorOfFn_apply, vectorOfFn_apply]
  rfl

/-- The source transverse is the same original signed strict-cell cache. -/
private theorem secondSlopeSourceTransverse (index : Fin secondLeaves.length) :
    (secondSlopeTransverses index) 0 = (secondChords.cell index).transverse := by
  dsimp only [secondSlopeTransverses]
  rw [vectorOfFn_apply, vectorOfFn_apply]
  rfl

/-- The physical source retains the root turning expression and its original derivative tables. -/
private theorem secondSlopeRawOriginal (index : Fin secondLeaves.length) :
    factorRaw = (secondChords.pairedPreparations index 0).turningExpression ((secondSlopePartials index) 0) 1 := by
  have viewed := (secondChords.source index).turningExpression_eq_of_edge
    (secondCoverSources.pieces.get index) (secondChords.source_edge index) factorPartials 1
  have restricted := congrArg (fun value : Turning.Prepared curve (secondPhysical index).start
    (secondPhysical index).finish => value.turningExpression factorPartials 1)
      (secondCoverSources.pieces_original index)
  have original : (secondChords.source index).turningExpression factorPartials 1 = factorRaw :=
    viewed.trans (restricted.trans (factorPrepared.turningExpression_restrict factorPartials 1
      (secondPhysical index).start (secondPhysical index).finish))
  change factorRaw = (secondChords.source index).turningExpression ((secondSlopePartials index) 0) 1
  have same : (secondSlopePartials index) 0 = factorPartials :=
    (secondSlopePartialsOriginal index 0).trans (secondChords.source_derivatives index)
  rw [same]
  exact original.symm

/-- The actual physical leaf source is defined at every normalized leaf parameter. -/
private theorem secondSlopeLeafDomain (index : Fin secondLeaves.length) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    curve.denominatorAt ((secondPhysical index).start +
      ((secondPhysical index).finish - (secondPhysical index).start) * time) ≠ 0 := by
  have valid := (secondLeaves[index.val]'index.isLt).1.valid
  have inside := Geometry.Rational.Box.coordinate_between
    ⟨Fraction.Order.Basic.le_refl _, valid⟩ ⟨valid, Fraction.Order.Basic.le_refl _⟩ ⟨lower, upper⟩
  have same : (secondPhysical index).start + time * ((secondPhysical index).finish - (secondPhysical index).start) =
      (secondPhysical index).start + ((secondPhysical index).finish - (secondPhysical index).start) * time := by ring1
  change (secondPhysical index).start ≤ (secondPhysical index).start +
      time * ((secondPhysical index).finish - (secondPhysical index).start) ∧
    (secondPhysical index).start + time * ((secondPhysical index).finish - (secondPhysical index).start) ≤
      (secondPhysical index).finish at inside
  rw [same] at inside
  exact secondLeafDefined index _ inside

/-- At parameter one the retained signed transverse is the quadratic source's transverse. -/
private theorem secondSlopeQuadraticTransverse (index : Fin secondLeaves.length) (side : Fin 2) :
    (secondSlopeTransverses index) side = if (secondChords.cell index).axis then
      DensePolynomial.scale (-1 / (1 : Rational))
        (secondChords.pairedPreparations index side).edge.realPart else
      (secondChords.pairedPreparations index side).edge.imagPart := by
  rw [secondSlopeTransversesOriginal, secondSlopeAxesOriginal]
  cases selected : (secondChords.cell index).axis
  · rfl
  · rw [show (-1 : Rational) / 1 = -1 by decide, DensePolynomial.scale_neg_left,
      DensePolynomial.scale_one_left, DensePolynomial.neg_normalize]

/-- The retained common source admits the same symmetric slope kernel at parameter one. -/
private theorem secondSlopeCommonAdmitted (index : Fin secondLeaves.length) :
    (secondSlopeCommon index).Admits (fun time =>
      (⟨2 * secondSlopeBank.radii index /
        (1 + (1 : Rational) * (-secondSlopeBank.radii index + 2 * secondSlopeBank.radii index * time) ^ 2),
        0⟩ : Canonical)) := by
  have actual := Canonical.Circle.Source.interval_half_admits_ofSource
    (-secondSlopeBank.radii index) (secondSlopeBank.radii index) _ _ _ (secondSlopeBank.sources.get index)
    (secondSlopeCommon index) (secondSlopeCommonOriginal index)
  apply actual.congr
  intro time _ _
  rw [show secondSlopeBank.radii index - -secondSlopeBank.radii index = 2 * secondSlopeBank.radii index by ring1,
    Rat.Fraction.Field.one_mul]

/-- Adopt the original physical leaf head and its completed geometric comparison. -/
private def secondSlopeSourceObservation (index : Fin secondLeaves.length) :=
  let program := (secondCoverSources.sources.get index).program
  let head := secondCoverSources.heads index
  let geometric := program.geometric
  let compared := Program.Comparison.output_equivalent_geometric_ofObservations
    program head geometric (secondCoverSources.heads_original index) rfl
  RefinementProgram.Observation.ofCaches program head geometric (secondCoverSources.heads_original index) rfl
    compared rfl

/-- The completed chord head belongs to the same retained chord source program. -/
private theorem secondChordHeadSourceOriginal (index : Fin secondLeaves.length) :
    secondChordHeads index = (secondChordSources.get index).program.output :=
  (secondChordHeadOriginal index).trans (congrArg RefinementProgram.output (vectorOfFn_apply _ index))

/-- Adopt the original chord head and its completed geometric comparison. -/
private def secondSlopeChordObservation (index : Fin secondLeaves.length) :=
  let program := (secondChordSources.get index).program
  let head := secondChordHeads index
  let geometric := program.geometric
  let compared := Program.Comparison.output_equivalent_geometric_ofObservations
    program head geometric (secondChordHeadSourceOriginal index) rfl
  RefinementProgram.Observation.ofCaches program head geometric (secondChordHeadSourceOriginal index) rfl
    compared rfl

/-- The retained quotient bank chooses the radius from its original source floor. -/
private theorem secondSlopeRadiusOriginal (index : Fin secondLeaves.length) :
    secondSlopeBank.radii index = ((secondSlopeBank.values.get index).get 0).numeratorBounds.value /
      (secondChords.cell index).pivotCertificate.squaredFloor + 1 := by
  rw [secondSlopeBank.radius_original, Turn.Path.HalfPlane.ratioRadius_original,
    secondSlopeBank.sourceFloor_original]
  rfl

/-- Compare the actual physical-leaf and endpoint-chord observations using their retained slope bank. -/
private def secondSlopeLeafComparison (index : Fin secondLeaves.length) :=
  secondChords.quadratic_output_equivalent_ofObservations index (by decide) (secondLeafDefined index)
    (secondChordExpression index) rfl (secondChordCeiling index) rfl (secondChordNumerator index) rfl
    (secondChordSources.get index) factorPartials rfl rfl secondSlopeLeafDomain
    (fun side => (secondSlopePartials index) side) (secondSlopePartialsOriginal index)
    (fun side => (secondSlopePivots index) side) (fun side => (secondSlopeTransverses index) side)
    (fun side => (secondSlopePivotDerivatives index) side) (fun side => (secondSlopeTransverseDerivatives index) side)
    (fun side => (secondSlopePivotsOriginal index side).trans (by rw [secondSlopeAxesOriginal]))
    (secondSlopeQuadraticTransverse index) (secondSlopePivotDerivativesOriginal index)
    (secondSlopeTransverseDerivativesOriginal index) (fun side => (secondSlopeBank.values.get index).get side)
    (secondSlopeBank.radii index) (secondSlopeBank.factors index) (secondSlopeRadiusOriginal index)
    (secondSlopeBank.factor_original index) (secondSlopeCommon index) (secondSlopeCommonAdmitted index)
    (secondSlopeSourceObservation index) (secondSlopeChordObservation index)

/-- The source observation keeps the original saved leaf head. -/
private theorem secondSlopeSourceObservationOutput (index : Fin secondLeaves.length) :
    (secondSlopeSourceObservation index).output = secondCoverSources.heads index := by
  dsimp only [secondSlopeSourceObservation]
  apply RefinementProgram.Observation.ofCaches_output

/-- The chord observation keeps the original saved chord head. -/
private theorem secondSlopeChordObservationOutput (index : Fin secondLeaves.length) :
    (secondSlopeChordObservation index).output = secondChordHeads index := by
  dsimp only [secondSlopeChordObservation]
  apply RefinementProgram.Observation.ofCaches_output

/-- The local comparison reads the same two retained source and chord heads. -/
private def secondSlopeHeadComparison (index : Fin secondLeaves.length) :
    Equivalence.NamedEquivalent (secondCoverSources.heads index).name (secondChordHeads index).name := by
  have actual := secondSlopeLeafComparison index
  rw [secondSlopeSourceObservationOutput, secondSlopeChordObservationOutput] at actual
  exact actual

/-- The chord positions select the original physical leaf program word in its retained order. -/
private theorem secondSlopeSourceWord :
    secondChords.positions.map (fun index => (secondCoverSources.sources.get index).program) = secondLeafWord := by
  rw [secondChords.positions_original, Data.List.OfFn.Basic.map_ofFn]
  change List.ofFn (fun index => (secondCoverSources.sources.get index).program) = secondCoverSources.word
  exact secondCoverSources.word_original.symm

/-- The physical source output is the fold of that same ordered word. -/
private theorem secondSlopeSourceOutputOriginal : secondCoverSources.outputSum = RefinementProgram.outputSum
    (secondChords.positions.map (fun index => (secondCoverSources.sources.get index).program)) :=
  secondCoverSources.outputSum_original.trans (congrArg RefinementProgram.outputSum secondSlopeSourceWord.symm)

/-- The paired source word retains the actual physical-source programs. -/
private theorem secondSlopeSourceProgramWord :
    secondChords.positions.map (fun index => (secondSlopePrograms index) 0) =
      secondChords.positions.map (fun index => (secondCoverSources.sources.get index).program) := by
  apply Data.List.Map.map_congr_left
  intro index _
  exact secondSlopeProgramsOriginal index 0

/-- The paired chord word retains the actual chord-source programs. -/
private theorem secondSlopeChordProgramWord :
    secondChords.positions.map (fun index => (secondSlopePrograms index) 1) = secondChordWord := by
  apply Data.List.Map.map_congr_left
  intro index _
  exact secondSlopeProgramsOriginal index 1

/-- The physical head is the output of its retained paired program. -/
private theorem secondSlopeSourceHeadOriginal (index : Fin secondLeaves.length) :
    secondCoverSources.heads index = ((secondSlopePrograms index) 0).output :=
  (secondCoverSources.heads_original index).trans
    (congrArg RefinementProgram.output (secondSlopeProgramsOriginal index 0).symm)

/-- The chord head is the output of its retained paired program. -/
private theorem secondSlopeTargetHeadOriginal (index : Fin secondLeaves.length) :
    secondChordHeads index = ((secondSlopePrograms index) 1).output :=
  (secondChordHeadOriginal index).trans
    (congrArg RefinementProgram.output (secondSlopeProgramsOriginal index 1).symm)

/-- The paired chord program retains its original strict-cell factory provenance. -/
private theorem secondSlopeChordFactoryOriginal (index : Fin secondLeaves.length) :
    Turning.Prepared.segmentProgramOriginal (secondChords.source index) (secondChords.cell index)
      (secondChords.first index) (secondChords.last index) (secondChords.first_point index)
      (secondChords.last_point index) (secondLeafDefined index) (secondChords.curves index)
      (secondChords.curves_original index) (secondChords.preparations.get index) (secondChords.pivots index)
      (secondChords.pivots_source index) (secondChords.minima index) (secondChordCeiling index)
      (secondChords.minima_source index)
      (secondChords.unitQuadraticSource_ceiling index (secondChordCeiling index) rfl)
      (secondChordExpression index) rfl (secondChordNumerator index) rfl (secondChordReciprocal index) rfl
      (Rational.Basic.scale (secondChordReciprocal index) (secondChordExpression index).numerator)
      (Rational.Reciprocal.residual (secondChordExpression index).denominator
        (secondChordReciprocal index)) rfl rfl (secondChordBlock index)
      (by
        change Contraction.block (min 1 (1 : Rational) * secondChords.minima index) _ = _
        rw [min_self, Rat.Fraction.Field.one_mul])
      ((secondSlopePrograms index) 1) := by
  rw [secondSlopeProgramsOriginal index 1]
  exact secondChordFactoryOriginal index

/-- The source and chord whole folds are compared by their original source factory. -/
private def secondStageSourceComparison : RefinementProgram.OutputSumComparison
    (secondChords.positions.map (fun index => (secondSlopePrograms index) 0))
    (secondChords.positions.map (fun index => (secondSlopePrograms index) 1)) :=
  Turning.Prepared.segment_word_compare_ofSourcesAndWholeObservations
  secondChords.pairedCurves secondChords.pairedIntervals secondChords.pairedPreparations secondSlopeAxes
  (fun index side => (secondSlopePartials index) side) secondSlopePartialsOriginal
  (fun index side => (secondSlopePivots index) side) (fun index side => (secondSlopeTransverses index) side)
  (fun index side => (secondSlopePivotDerivatives index) side)
  (fun index side => (secondSlopeTransverseDerivatives index) side)
  secondSlopePivotsOriginal secondSlopeTransversesOriginal secondSlopePivotDerivativesOriginal
  secondSlopeTransverseDerivativesOriginal secondSlopeBank.radii secondSlopeBank.factors
  secondSlopeBank.factor_original secondChords.cell secondSlopeSourcePivot secondSlopeSourceTransverse
  secondChords.first secondChords.last secondChords.first_point secondChords.last_point secondLeafDefined
  secondChords.curves_original (fun _ => rfl)
  (fun index side => (secondSlopeBank.values.get index).get side) (fun index side => secondSlopeBank.floors index side)
  secondSlopeBank.sourceFloor_original secondSlopeBank.targetFloor_original
  (fun index => (secondSlopeBank.radius_original index).symm.le)
  (fun index side => (secondSlopePrograms index) side) secondSlopeCommon secondCoverSources.heads secondChordHeads
  secondSlopeSourceHeadOriginal secondSlopeTargetHeadOriginal
  (fun _ => factorRaw) secondSlopeRawOriginal (fun _ => secondFloor)
  (fun _ => secondReal.value + secondImaginary.value)
  (fun index => ((secondPhysical index).finish - (secondPhysical index).start) ^ 2 *
    ((secondReal.value + secondImaginary.value) * (secondRealDerivative.value + secondImaginaryDerivative.value)))
  secondSlopeSourceView (fun index => (secondSlopeProgramsOriginal index 0).trans
    (secondSlopeSourceViewProgram index).symm)
  (fun index => secondChords.preparations.get index) secondChords.pivots secondChords.pivots_source
  secondChords.minima secondChordCeiling secondChords.minima_source
  (fun index => secondChords.unitQuadraticSource_ceiling index (secondChordCeiling index) rfl)
  secondChordExpression (fun _ => rfl) secondChordNumerator (fun _ => rfl) secondChordReciprocal (fun _ => rfl)
  (fun index => Rational.Basic.scale (secondChordReciprocal index) (secondChordExpression index).numerator)
  (fun index => Rational.Reciprocal.residual (secondChordExpression index).denominator
    (secondChordReciprocal index)) (fun _ => rfl) (fun _ => rfl) secondChordBlock
  (by
    intro index
    change Contraction.block (min 1 (1 : Rational) * secondChords.minima index) _ = _
    rw [min_self, Rat.Fraction.Field.one_mul])
  secondSlopeChordFactoryOriginal
  (fun _ => 1)
  (fun index => 1 + 2 * ((-secondSlopeBank.radii index) ^ 2 +
    (secondSlopeBank.radii index - -secondSlopeBank.radii index) ^ 2))
  (fun index => 4 * (secondSlopeBank.radii index - -secondSlopeBank.radii index) ^ 2)
  (fun index => secondSlopeBank.sources.get index) secondSlopeCommonOriginal
  secondChords.positions secondCoverSources.outputSum secondChordOutput
  (secondSlopeSourceOutputOriginal.trans (congrArg RefinementProgram.outputSum secondSlopeSourceProgramWord.symm))
  (secondChordOutputOriginal.trans (congrArg RefinementProgram.outputSum secondSlopeChordProgramWord.symm))
  secondLeafGeometric secondChordGeometric
  ((congrArg RefinementProgram.geometricSum secondSlopeSourceWord.symm).trans
    (congrArg RefinementProgram.geometricSum secondSlopeSourceProgramWord.symm))
  (congrArg RefinementProgram.geometricSum secondSlopeChordProgramWord.symm)

/-- The retained comparison is exactly the source-derived whole-observation factory call. -/
private theorem secondStageSourceComparisonOriginal : secondStageSourceComparison =
  Turning.Prepared.segment_word_compare_ofSourcesAndWholeObservations
  secondChords.pairedCurves secondChords.pairedIntervals secondChords.pairedPreparations secondSlopeAxes
  (fun index side => (secondSlopePartials index) side) secondSlopePartialsOriginal
  (fun index side => (secondSlopePivots index) side) (fun index side => (secondSlopeTransverses index) side)
  (fun index side => (secondSlopePivotDerivatives index) side)
  (fun index side => (secondSlopeTransverseDerivatives index) side)
  secondSlopePivotsOriginal secondSlopeTransversesOriginal secondSlopePivotDerivativesOriginal
  secondSlopeTransverseDerivativesOriginal secondSlopeBank.radii secondSlopeBank.factors
  secondSlopeBank.factor_original secondChords.cell secondSlopeSourcePivot secondSlopeSourceTransverse
  secondChords.first secondChords.last secondChords.first_point secondChords.last_point secondLeafDefined
  secondChords.curves_original (fun _ => rfl)
  (fun index side => (secondSlopeBank.values.get index).get side) (fun index side => secondSlopeBank.floors index side)
  secondSlopeBank.sourceFloor_original secondSlopeBank.targetFloor_original
  (fun index => (secondSlopeBank.radius_original index).symm.le)
  (fun index side => (secondSlopePrograms index) side) secondSlopeCommon secondCoverSources.heads secondChordHeads
  secondSlopeSourceHeadOriginal secondSlopeTargetHeadOriginal
  (fun _ => factorRaw) secondSlopeRawOriginal (fun _ => secondFloor)
  (fun _ => secondReal.value + secondImaginary.value)
  (fun index => ((secondPhysical index).finish - (secondPhysical index).start) ^ 2 *
    ((secondReal.value + secondImaginary.value) * (secondRealDerivative.value + secondImaginaryDerivative.value)))
  secondSlopeSourceView (fun index => (secondSlopeProgramsOriginal index 0).trans
    (secondSlopeSourceViewProgram index).symm)
  (fun index => secondChords.preparations.get index) secondChords.pivots secondChords.pivots_source
  secondChords.minima secondChordCeiling secondChords.minima_source
  (fun index => secondChords.unitQuadraticSource_ceiling index (secondChordCeiling index) rfl)
  secondChordExpression (fun _ => rfl) secondChordNumerator (fun _ => rfl) secondChordReciprocal (fun _ => rfl)
  (fun index => Rational.Basic.scale (secondChordReciprocal index) (secondChordExpression index).numerator)
  (fun index => Rational.Reciprocal.residual (secondChordExpression index).denominator
    (secondChordReciprocal index)) (fun _ => rfl) (fun _ => rfl) secondChordBlock
  (by
    intro index
    change Contraction.block (min 1 (1 : Rational) * secondChords.minima index) _ = _
    rw [min_self, Rat.Fraction.Field.one_mul])
  secondSlopeChordFactoryOriginal
  (fun _ => 1)
  (fun index => 1 + 2 * ((-secondSlopeBank.radii index) ^ 2 +
    (secondSlopeBank.radii index - -secondSlopeBank.radii index) ^ 2))
  (fun index => 4 * (secondSlopeBank.radii index - -secondSlopeBank.radii index) ^ 2)
  (fun index => secondSlopeBank.sources.get index) secondSlopeCommonOriginal
  secondChords.positions secondCoverSources.outputSum secondChordOutput
  (secondSlopeSourceOutputOriginal.trans (congrArg RefinementProgram.outputSum secondSlopeSourceProgramWord.symm))
  (secondChordOutputOriginal.trans (congrArg RefinementProgram.outputSum secondSlopeChordProgramWord.symm))
  secondLeafGeometric secondChordGeometric
  ((congrArg RefinementProgram.geometricSum secondSlopeSourceWord.symm).trans
    (congrArg RefinementProgram.geometricSum secondSlopeSourceProgramWord.symm))
  (congrArg RefinementProgram.geometricSum secondSlopeChordProgramWord.symm) := rfl

/-- The genuine source factory retains both original whole outputs. -/
private theorem secondStageSourceComparisonFields :
    secondStageSourceComparison.first = secondCoverSources.outputSum ∧
      secondStageSourceComparison.last = secondChordOutput :=
  Turning.Prepared.segment_word_compare_ofSourcesAndWholeObservations_original
  secondChords.pairedCurves secondChords.pairedIntervals secondChords.pairedPreparations secondSlopeAxes
  (fun index side => (secondSlopePartials index) side) secondSlopePartialsOriginal
  (fun index side => (secondSlopePivots index) side) (fun index side => (secondSlopeTransverses index) side)
  (fun index side => (secondSlopePivotDerivatives index) side)
  (fun index side => (secondSlopeTransverseDerivatives index) side)
  secondSlopePivotsOriginal secondSlopeTransversesOriginal secondSlopePivotDerivativesOriginal
  secondSlopeTransverseDerivativesOriginal secondSlopeBank.radii secondSlopeBank.factors
  secondSlopeBank.factor_original secondChords.cell secondSlopeSourcePivot secondSlopeSourceTransverse
  secondChords.first secondChords.last secondChords.first_point secondChords.last_point secondLeafDefined
  secondChords.curves_original (fun _ => rfl)
  (fun index side => (secondSlopeBank.values.get index).get side) (fun index side => secondSlopeBank.floors index side)
  secondSlopeBank.sourceFloor_original secondSlopeBank.targetFloor_original
  (fun index => (secondSlopeBank.radius_original index).symm.le)
  (fun index side => (secondSlopePrograms index) side) secondSlopeCommon secondCoverSources.heads secondChordHeads
  secondSlopeSourceHeadOriginal secondSlopeTargetHeadOriginal
  (fun _ => factorRaw) secondSlopeRawOriginal (fun _ => secondFloor)
  (fun _ => secondReal.value + secondImaginary.value)
  (fun index => ((secondPhysical index).finish - (secondPhysical index).start) ^ 2 *
    ((secondReal.value + secondImaginary.value) * (secondRealDerivative.value + secondImaginaryDerivative.value)))
  secondSlopeSourceView (fun index => (secondSlopeProgramsOriginal index 0).trans
    (secondSlopeSourceViewProgram index).symm)
  (fun index => secondChords.preparations.get index) secondChords.pivots secondChords.pivots_source
  secondChords.minima secondChordCeiling secondChords.minima_source
  (fun index => secondChords.unitQuadraticSource_ceiling index (secondChordCeiling index) rfl)
  secondChordExpression (fun _ => rfl) secondChordNumerator (fun _ => rfl) secondChordReciprocal (fun _ => rfl)
  (fun index => Rational.Basic.scale (secondChordReciprocal index) (secondChordExpression index).numerator)
  (fun index => Rational.Reciprocal.residual (secondChordExpression index).denominator
    (secondChordReciprocal index)) (fun _ => rfl) (fun _ => rfl) secondChordBlock
  (by
    intro index
    change Contraction.block (min 1 (1 : Rational) * secondChords.minima index) _ = _
    rw [min_self, Rat.Fraction.Field.one_mul])
  secondSlopeChordFactoryOriginal
  (fun _ => 1)
  (fun index => 1 + 2 * ((-secondSlopeBank.radii index) ^ 2 +
    (secondSlopeBank.radii index - -secondSlopeBank.radii index) ^ 2))
  (fun index => 4 * (secondSlopeBank.radii index - -secondSlopeBank.radii index) ^ 2)
  (fun index => secondSlopeBank.sources.get index) secondSlopeCommonOriginal
  secondChords.positions secondCoverSources.outputSum secondChordOutput
  (secondSlopeSourceOutputOriginal.trans (congrArg RefinementProgram.outputSum secondSlopeSourceProgramWord.symm))
  (secondChordOutputOriginal.trans (congrArg RefinementProgram.outputSum secondSlopeChordProgramWord.symm))
  secondLeafGeometric secondChordGeometric
  ((congrArg RefinementProgram.geometricSum secondSlopeSourceWord.symm).trans
    (congrArg RefinementProgram.geometricSum secondSlopeSourceProgramWord.symm))
  (congrArg RefinementProgram.geometricSum secondSlopeChordProgramWord.symm)

/-- The stage controller consumes the same factory's retained outputs. -/
private def secondStageSourceController := secondStageSourceComparison.onOutputs
  secondCoverSources.outputSum secondChordOutput secondStageSourceComparisonFields.1
  secondStageSourceComparisonFields.2

/-- The stage controller uses the two fields of that same comparison. -/
private theorem secondStageSourceControllerOriginal : secondStageSourceController =
    secondStageSourceComparison.onOutputs secondCoverSources.outputSum secondChordOutput
      secondStageSourceComparisonFields.1 secondStageSourceComparisonFields.2 := rfl

/-- Compare the original ordered physical and chord head banks through their actual local slope controllers.

Both whole outputs and each local observation are the previously retained
values. Only the necessary ordered tail comparisons are constructed.
-/
private def secondSlopeComparison := RefinementProgram.outputSum_map_compare_ofObservations
  (fun index => (secondCoverSources.sources.get index).program) secondChordPrograms secondCoverSources.heads
  secondChordHeads secondCoverSources.heads_original secondChordHeadOriginal secondSlopeHeadComparison
  secondChords.positions secondCoverSources.outputSum secondChordOutput secondSlopeSourceOutputOriginal
  secondChordOutputOriginal

/-- The ordered slope comparison retains both original whole-output caches. -/
private theorem secondSlopeComparisonOriginal :
    secondSlopeComparison.first = secondCoverSources.outputSum ∧ secondSlopeComparison.last = secondChordOutput :=
  RefinementProgram.outputSum_map_compare_ofObservations_original
    (fun index => (secondCoverSources.sources.get index).program) secondChordPrograms secondCoverSources.heads
    secondChordHeads secondCoverSources.heads_original secondChordHeadOriginal secondSlopeHeadComparison
    secondChords.positions secondCoverSources.outputSum secondChordOutput secondSlopeSourceOutputOriginal
    secondChordOutputOriginal

/-- Adopt the same physical-leaf and chord outputs from the completed ordered slope comparison. -/
private def secondSlopeMeaning := secondSlopeComparison.onOutputs secondCoverSources.outputSum secondChordOutput
  secondSlopeComparisonOriginal.1 secondSlopeComparisonOriginal.2

/-- The second factor integral's imaginary projection reaches its actual retained radial output. -/
private def secondSourceRadialMeaning :=
  (secondCoveredMeaning.trans secondStageSourceController).trans secondRadialMeaning

/-- Retain the negative derivative of the square source coordinate. -/
private def squareNegativeSourceDerivative := Dense.Derivative.derivative (-squarePrepared.edge.realPart)

/-- Each paired source keeps the original strict-cell axis. -/
private def squareSlopeAxes := vectorOfFn (fun index : Fin squareLeaves.length => (squareChords.cell index).axis)

/-- Every saved axis is the axis of its own retained strict source cell. -/
private theorem squareSlopeAxesOriginal (index : Fin squareLeaves.length) :
    squareSlopeAxes index = (squareChords.cell index).axis := vectorOfFn_apply _ index

/-- Pair the retained root partials with each original chord's partials. -/
private def squareSlopePartials := vectorOfFn (fun index : Fin squareLeaves.length => vectorOfFn (fun side : Fin 2 =>
  if side = 0 then squarePartials else (squareChords.preparations.get index).edge.derivatives))

/-- Each saved partial pair belongs to its original source or chord preparation. -/
private theorem squareSlopePartialsOriginal (index : Fin squareLeaves.length) (side : Fin 2) :
    (squareSlopePartials index) side = (squareChords.pairedPreparations index side).edge.derivatives := by
  dsimp only [squareSlopePartials]
  rw [vectorOfFn_apply, vectorOfFn_apply]
  by_cases zero : side = 0
  · subst side
    exact (squareChords.source_derivatives index).symm
  · have one : side = 1 := ((by decide : ∀ value : Fin 2, value = 0 ∨ value = 1) side).resolve_left zero
    subst side
    rfl

/-- Both pivot entries reuse the source-cell and endpoint-chord pivot caches. -/
private def squareSlopePivots := vectorOfFn (fun index : Fin squareLeaves.length => vectorOfFn (fun side : Fin 2 =>
  if side = 0 then (squareChords.cell index).pivot else squareChords.pivots index))

/-- Each saved pivot uses its same original preparation and retained axis. -/
private theorem squareSlopePivotsOriginal (index : Fin squareLeaves.length) (side : Fin 2) :
    (squareSlopePivots index) side = if squareSlopeAxes index then
      (squareChords.pairedPreparations index side).edge.imagPart else
      (squareChords.pairedPreparations index side).edge.realPart := by
  dsimp only [squareSlopePivots]
  rw [vectorOfFn_apply, vectorOfFn_apply, squareSlopeAxesOriginal]
  by_cases zero : side = 0
  · subst side
    exact (squareChords.cell index).pivot_axis
  · have one : side = 1 := ((by decide : ∀ value : Fin 2, value = 0 ∨ value = 1) side).resolve_left zero
    subst side
    exact squareChords.pivots_source index

/-- Retain each missing negative chord coordinate once for the transverse row. -/
private def squareNegativeChordCoordinates := vectorOfFn (fun index : Fin squareLeaves.length =>
  -(squareChords.preparations.get index).edge.realPart)

/-- Each transverse row keeps its original source cell and signed chord coordinate. -/
private def squareSlopeTransverses := vectorOfFn (fun index : Fin squareLeaves.length =>
  vectorOfFn (fun side : Fin 2 => if side = 0 then (squareChords.cell index).transverse else
    if squareSlopeAxes index then squareNegativeChordCoordinates index else
      (squareChords.preparations.get index).edge.imagPart))

/-- Each saved transverse uses the original preparation, axis and sign. -/
private theorem squareSlopeTransversesOriginal (index : Fin squareLeaves.length) (side : Fin 2) :
    (squareSlopeTransverses index) side = if squareSlopeAxes index then
      -(squareChords.pairedPreparations index side).edge.realPart else
      (squareChords.pairedPreparations index side).edge.imagPart := by
  dsimp only [squareSlopeTransverses]
  rw [vectorOfFn_apply, vectorOfFn_apply]
  by_cases zero : side = 0
  · subst side
    rw [squareSlopeAxesOriginal]
    exact (squareChords.cell index).transverse_axis
  · have one : side = 1 := ((by decide : ∀ value : Fin 2, value = 0 ∨ value = 1) side).resolve_left zero
    subst side
    cases chosen : squareSlopeAxes index
    · rfl
    · exact vectorOfFn_apply _ index

/-- The real partial reads the original formal derivative of its paired coordinate. -/
private theorem squareSlopeRealPartial (index : Fin squareLeaves.length) (side : Fin 2) :
    ((squareSlopePartials index) side).get 0 =
      Dense.Derivative.derivative (squareChords.pairedPreparations index side).edge.realPart := by
  rw [squareSlopePartialsOriginal]
  dsimp only [PolynomialEdge.derivatives]
  rw [vectorOfFn_apply, ite_eq_left (by decide)]

/-- The imaginary partial reads the original formal derivative of its paired coordinate. -/
private theorem squareSlopeImaginaryPartial (index : Fin squareLeaves.length) (side : Fin 2) :
    ((squareSlopePartials index) side).get 1 =
      Dense.Derivative.derivative (squareChords.pairedPreparations index side).edge.imagPart := by
  rw [squareSlopePartialsOriginal]
  dsimp only [PolynomialEdge.derivatives]
  rw [vectorOfFn_apply, ite_eq_right (by decide)]

/-- Retain each missing negative chord-coordinate derivative once. -/
private def squareNegativeChordDerivatives := vectorOfFn (fun index : Fin squareLeaves.length =>
  Dense.Derivative.derivative (squareNegativeChordCoordinates index))

/-- Each original source leaf reads the same negative root-coordinate derivative. -/
private theorem squareNegativeSourceDerivativeOriginal (index : Fin squareLeaves.length) :
    squareNegativeSourceDerivative = Dense.Derivative.derivative (-(squareChords.source index).edge.realPart) := by
  have viewed := congrArg (fun edge => Dense.Derivative.derivative (-edge.realPart))
    (squareChords.source_edge index)
  have restricted := congrArg (fun value : Turning.Prepared square (squarePhysical index).start
    (squarePhysical index).finish => Dense.Derivative.derivative (-value.edge.realPart))
      (squareCoverSources.pieces_original index)
  exact (viewed.trans restricted).symm

/-- Each pivot derivative reads its already retained positive-coordinate partial. -/
private def squareSlopePivotDerivatives := vectorOfFn (fun index : Fin squareLeaves.length =>
  vectorOfFn (fun side : Fin 2 => if squareSlopeAxes index then ((squareSlopePartials index) side).get 1 else
    ((squareSlopePartials index) side).get 0))

/-- Each transverse derivative reads its original positive or signed coordinate cache. -/
private def squareSlopeTransverseDerivatives := vectorOfFn (fun index : Fin squareLeaves.length =>
  vectorOfFn (fun side : Fin 2 => if squareSlopeAxes index then
    (if side = 0 then squareNegativeSourceDerivative else squareNegativeChordDerivatives index)
    else ((squareSlopePartials index) side).get 1))

/-- Every saved pivot derivative is the formal derivative of its original pivot. -/
private theorem squareSlopePivotDerivativesOriginal (index : Fin squareLeaves.length) (side : Fin 2) :
    (squareSlopePivotDerivatives index) side = Dense.Derivative.derivative ((squareSlopePivots index) side) := by
  dsimp only [squareSlopePivotDerivatives]
  rw [vectorOfFn_apply, vectorOfFn_apply, squareSlopePivotsOriginal]
  cases chosen : squareSlopeAxes index
  · exact squareSlopeRealPartial index side
  · exact squareSlopeImaginaryPartial index side

/-- Every saved transverse derivative is the formal derivative of its original signed transverse. -/
private theorem squareSlopeTransverseDerivativesOriginal (index : Fin squareLeaves.length) (side : Fin 2) :
    (squareSlopeTransverseDerivatives index) side =
      Dense.Derivative.derivative ((squareSlopeTransverses index) side) := by
  dsimp only [squareSlopeTransverseDerivatives]
  rw [vectorOfFn_apply, vectorOfFn_apply, squareSlopeTransversesOriginal]
  cases chosen : squareSlopeAxes index
  · exact squareSlopeImaginaryPartial index side
  · by_cases zero : side = 0
    · subst side
      exact squareNegativeSourceDerivativeOriginal index
    · have one : side = 1 := ((by decide : ∀ value : Fin 2, value = 0 ∨ value = 1) side).resolve_left zero
      subst side
      change squareNegativeChordDerivatives index =
        Dense.Derivative.derivative (-(squareChords.preparations.get index).edge.realPart)
      exact (vectorOfFn_apply _ index).trans (congrArg Dense.Derivative.derivative (vectorOfFn_apply _ index))

/-- Construct the actual quotient, floor and common-kernel bank on the retained paired rows.

The bank keeps the original source cell, chord and signed coefficient
tables; it computes each missing quotient bound and common source once.
-/
private def squareSlopeBank := Turning.Prepared.SlopeSources.ofCaches
  squareChords.pairedCurves squareChords.pairedIntervals squareChords.pairedPreparations squareChords.cell
  squareChords.first squareChords.last squareSlopeAxes squareSlopePivots squareSlopeTransverses
  squareSlopePivotDerivatives squareSlopeTransverseDerivatives squareSlopeAxesOriginal squareSlopePivotsOriginal
  squareSlopeTransversesOriginal squareSlopePivotDerivativesOriginal squareSlopeTransverseDerivativesOriginal
  (fun index => (squareChords.cell index).pivotCertificate.squaredFloor) squareChords.minima (fun _ => rfl)
  (by
    intro index
    rw [squareSlopeAxesOriginal]
    exact squareChords.minima_source index)

/-- Each shared kernel program retains the same cached source and exact half factor. -/
private def squareSlopeCommon := vectorOfFn (fun index : Fin squareLeaves.length =>
  (squareSlopeBank.sources.get index).program.scale (⟨1 / 2, 0⟩ : Canonical))

/-- Each shared kernel program belongs to its same retained symmetric source. -/
private theorem squareSlopeCommonOriginal (index : Fin squareLeaves.length) :
    squareSlopeCommon index = (squareSlopeBank.sources.get index).program.scale (⟨1 / 2, 0⟩ : Canonical) :=
  vectorOfFn_apply _ index

/-- The paired program rows retain the original leaf source and chord source pointers. -/
private def squareSlopePrograms := vectorOfFn (fun index : Fin squareLeaves.length =>
  vectorOfFn (fun side : Fin 2 => if side = 0 then (squareCoverSources.sources.get index).program else
    squareChordPrograms index))

/-- Each paired program is the same saved physical-source or chord program. -/
private theorem squareSlopeProgramsOriginal (index : Fin squareLeaves.length) (side : Fin 2) :
    (squareSlopePrograms index) side = if side = 0 then (squareCoverSources.sources.get index).program else
      squareChordPrograms index := by
  dsimp only [squareSlopePrograms]
  rw [vectorOfFn_apply, vectorOfFn_apply]

/-- Adopt the original physical source only across its exact retained leaf-interval equation. -/
private def squareSlopeSourceView (index : Fin squareLeaves.length) :=
  (squareCoverSources.sources.get index).cast rfl (squareCoverSources.physical_original index)

/-- The exact interval adoption preserves the original source program. -/
private theorem squareSlopeSourceViewProgram (index : Fin squareLeaves.length) :
    (squareSlopeSourceView index).program = (squareCoverSources.sources.get index).program :=
  (squareCoverSources.sources.get index).cast_program rfl (squareCoverSources.physical_original index)

/-- The source pivot is the same original strict-cell pivot cache. -/
private theorem squareSlopeSourcePivot (index : Fin squareLeaves.length) :
    (squareSlopePivots index) 0 = (squareChords.cell index).pivot := by
  dsimp only [squareSlopePivots]
  rw [vectorOfFn_apply, vectorOfFn_apply]
  rfl

/-- The source transverse is the same original signed strict-cell cache. -/
private theorem squareSlopeSourceTransverse (index : Fin squareLeaves.length) :
    (squareSlopeTransverses index) 0 = (squareChords.cell index).transverse := by
  dsimp only [squareSlopeTransverses]
  rw [vectorOfFn_apply, vectorOfFn_apply]
  rfl

/-- The physical source retains the root turning expression and its original derivative tables. -/
private theorem squareSlopeRawOriginal (index : Fin squareLeaves.length) :
    squareRaw = (squareChords.pairedPreparations index 0).turningExpression ((squareSlopePartials index) 0) 1 := by
  have viewed := (squareChords.source index).turningExpression_eq_of_edge
    (squareCoverSources.pieces.get index) (squareChords.source_edge index) squarePartials 1
  have restricted := congrArg (fun value : Turning.Prepared square (squarePhysical index).start
    (squarePhysical index).finish => value.turningExpression squarePartials 1)
      (squareCoverSources.pieces_original index)
  have original : (squareChords.source index).turningExpression squarePartials 1 = squareRaw :=
    viewed.trans (restricted.trans (squarePrepared.turningExpression_restrict squarePartials 1
      (squarePhysical index).start (squarePhysical index).finish))
  change squareRaw = (squareChords.source index).turningExpression ((squareSlopePartials index) 0) 1
  have same : (squareSlopePartials index) 0 = squarePartials :=
    (squareSlopePartialsOriginal index 0).trans (squareChords.source_derivatives index)
  rw [same]
  exact original.symm

/-- The actual physical leaf source is defined at every normalized leaf parameter. -/
private theorem squareSlopeLeafDomain (index : Fin squareLeaves.length) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    square.denominatorAt ((squarePhysical index).start +
      ((squarePhysical index).finish - (squarePhysical index).start) * time) ≠ 0 := by
  have valid := (squareLeaves[index.val]'index.isLt).1.valid
  have inside := Geometry.Rational.Box.coordinate_between
    ⟨Fraction.Order.Basic.le_refl _, valid⟩ ⟨valid, Fraction.Order.Basic.le_refl _⟩ ⟨lower, upper⟩
  have same : (squarePhysical index).start + time * ((squarePhysical index).finish - (squarePhysical index).start) =
      (squarePhysical index).start + ((squarePhysical index).finish - (squarePhysical index).start) * time := by ring1
  change (squarePhysical index).start ≤ (squarePhysical index).start +
      time * ((squarePhysical index).finish - (squarePhysical index).start) ∧
    (squarePhysical index).start + time * ((squarePhysical index).finish - (squarePhysical index).start) ≤
      (squarePhysical index).finish at inside
  rw [same] at inside
  exact squareLeafDefined index _ inside

/-- At parameter one the retained signed transverse is the quadratic source's transverse. -/
private theorem squareSlopeQuadraticTransverse (index : Fin squareLeaves.length) (side : Fin 2) :
    (squareSlopeTransverses index) side = if (squareChords.cell index).axis then
      DensePolynomial.scale (-1 / (1 : Rational))
        (squareChords.pairedPreparations index side).edge.realPart else
      (squareChords.pairedPreparations index side).edge.imagPart := by
  rw [squareSlopeTransversesOriginal, squareSlopeAxesOriginal]
  cases selected : (squareChords.cell index).axis
  · rfl
  · rw [show (-1 : Rational) / 1 = -1 by decide, DensePolynomial.scale_neg_left,
      DensePolynomial.scale_one_left, DensePolynomial.neg_normalize]

/-- The retained common source admits the same symmetric slope kernel at parameter one. -/
private theorem squareSlopeCommonAdmitted (index : Fin squareLeaves.length) :
    (squareSlopeCommon index).Admits (fun time =>
      (⟨2 * squareSlopeBank.radii index /
        (1 + (1 : Rational) * (-squareSlopeBank.radii index + 2 * squareSlopeBank.radii index * time) ^ 2),
        0⟩ : Canonical)) := by
  have actual := Canonical.Circle.Source.interval_half_admits_ofSource
    (-squareSlopeBank.radii index) (squareSlopeBank.radii index) _ _ _ (squareSlopeBank.sources.get index)
    (squareSlopeCommon index) (squareSlopeCommonOriginal index)
  apply actual.congr
  intro time _ _
  rw [show squareSlopeBank.radii index - -squareSlopeBank.radii index = 2 * squareSlopeBank.radii index by ring1,
    Rat.Fraction.Field.one_mul]

/-- Adopt the original physical leaf head and its completed geometric comparison. -/
private def squareSlopeSourceObservation (index : Fin squareLeaves.length) :=
  let program := (squareCoverSources.sources.get index).program
  let head := squareCoverSources.heads index
  let geometric := program.geometric
  let compared := Program.Comparison.output_equivalent_geometric_ofObservations
    program head geometric (squareCoverSources.heads_original index) rfl
  RefinementProgram.Observation.ofCaches program head geometric (squareCoverSources.heads_original index) rfl
    compared rfl

/-- The completed chord head belongs to the same retained chord source program. -/
private theorem squareChordHeadSourceOriginal (index : Fin squareLeaves.length) :
    squareChordHeads index = (squareChordSources.get index).program.output :=
  (squareChordHeadOriginal index).trans (congrArg RefinementProgram.output (vectorOfFn_apply _ index))

/-- Adopt the original chord head and its completed geometric comparison. -/
private def squareSlopeChordObservation (index : Fin squareLeaves.length) :=
  let program := (squareChordSources.get index).program
  let head := squareChordHeads index
  let geometric := program.geometric
  let compared := Program.Comparison.output_equivalent_geometric_ofObservations
    program head geometric (squareChordHeadSourceOriginal index) rfl
  RefinementProgram.Observation.ofCaches program head geometric (squareChordHeadSourceOriginal index) rfl
    compared rfl

/-- The retained quotient bank chooses the radius from its original source floor. -/
private theorem squareSlopeRadiusOriginal (index : Fin squareLeaves.length) :
    squareSlopeBank.radii index = ((squareSlopeBank.values.get index).get 0).numeratorBounds.value /
      (squareChords.cell index).pivotCertificate.squaredFloor + 1 := by
  rw [squareSlopeBank.radius_original, Turn.Path.HalfPlane.ratioRadius_original,
    squareSlopeBank.sourceFloor_original]
  rfl

/-- Compare the actual physical-leaf and endpoint-chord observations using their retained slope bank. -/
private def squareSlopeLeafComparison (index : Fin squareLeaves.length) :=
  squareChords.quadratic_output_equivalent_ofObservations index (by decide) (squareLeafDefined index)
    (squareChordExpression index) rfl (squareChordCeiling index) rfl (squareChordNumerator index) rfl
    (squareChordSources.get index) squarePartials rfl rfl squareSlopeLeafDomain
    (fun side => (squareSlopePartials index) side) (squareSlopePartialsOriginal index)
    (fun side => (squareSlopePivots index) side) (fun side => (squareSlopeTransverses index) side)
    (fun side => (squareSlopePivotDerivatives index) side) (fun side => (squareSlopeTransverseDerivatives index) side)
    (fun side => (squareSlopePivotsOriginal index side).trans (by rw [squareSlopeAxesOriginal]))
    (squareSlopeQuadraticTransverse index) (squareSlopePivotDerivativesOriginal index)
    (squareSlopeTransverseDerivativesOriginal index) (fun side => (squareSlopeBank.values.get index).get side)
    (squareSlopeBank.radii index) (squareSlopeBank.factors index) (squareSlopeRadiusOriginal index)
    (squareSlopeBank.factor_original index) (squareSlopeCommon index) (squareSlopeCommonAdmitted index)
    (squareSlopeSourceObservation index) (squareSlopeChordObservation index)

/-- The source observation keeps the original saved leaf head. -/
private theorem squareSlopeSourceObservationOutput (index : Fin squareLeaves.length) :
    (squareSlopeSourceObservation index).output = squareCoverSources.heads index := by
  dsimp only [squareSlopeSourceObservation]
  apply RefinementProgram.Observation.ofCaches_output

/-- The chord observation keeps the original saved chord head. -/
private theorem squareSlopeChordObservationOutput (index : Fin squareLeaves.length) :
    (squareSlopeChordObservation index).output = squareChordHeads index := by
  dsimp only [squareSlopeChordObservation]
  apply RefinementProgram.Observation.ofCaches_output

/-- The local comparison reads the same two retained source and chord heads. -/
private def squareSlopeHeadComparison (index : Fin squareLeaves.length) :
    Equivalence.NamedEquivalent (squareCoverSources.heads index).name (squareChordHeads index).name := by
  have actual := squareSlopeLeafComparison index
  rw [squareSlopeSourceObservationOutput, squareSlopeChordObservationOutput] at actual
  exact actual

/-- The chord positions select the original physical leaf program word in its retained order. -/
private theorem squareSlopeSourceWord :
    squareChords.positions.map (fun index => (squareCoverSources.sources.get index).program) = squareLeafWord := by
  rw [squareChords.positions_original, Data.List.OfFn.Basic.map_ofFn]
  change List.ofFn (fun index => (squareCoverSources.sources.get index).program) = squareCoverSources.word
  exact squareCoverSources.word_original.symm

/-- The physical source output is the fold of that same ordered word. -/
private theorem squareSlopeSourceOutputOriginal : squareCoverSources.outputSum = RefinementProgram.outputSum
    (squareChords.positions.map (fun index => (squareCoverSources.sources.get index).program)) :=
  squareCoverSources.outputSum_original.trans (congrArg RefinementProgram.outputSum squareSlopeSourceWord.symm)

/-- The paired source word retains the actual physical-source programs. -/
private theorem squareSlopeSourceProgramWord :
    squareChords.positions.map (fun index => (squareSlopePrograms index) 0) =
      squareChords.positions.map (fun index => (squareCoverSources.sources.get index).program) := by
  apply Data.List.Map.map_congr_left
  intro index _
  exact squareSlopeProgramsOriginal index 0

/-- The paired chord word retains the actual chord-source programs. -/
private theorem squareSlopeChordProgramWord :
    squareChords.positions.map (fun index => (squareSlopePrograms index) 1) = squareChordWord := by
  apply Data.List.Map.map_congr_left
  intro index _
  exact squareSlopeProgramsOriginal index 1

/-- The physical head is the output of its retained paired program. -/
private theorem squareSlopeSourceHeadOriginal (index : Fin squareLeaves.length) :
    squareCoverSources.heads index = ((squareSlopePrograms index) 0).output :=
  (squareCoverSources.heads_original index).trans
    (congrArg RefinementProgram.output (squareSlopeProgramsOriginal index 0).symm)

/-- The chord head is the output of its retained paired program. -/
private theorem squareSlopeTargetHeadOriginal (index : Fin squareLeaves.length) :
    squareChordHeads index = ((squareSlopePrograms index) 1).output :=
  (squareChordHeadOriginal index).trans
    (congrArg RefinementProgram.output (squareSlopeProgramsOriginal index 1).symm)

/-- The paired chord program retains its original strict-cell factory provenance. -/
private theorem squareSlopeChordFactoryOriginal (index : Fin squareLeaves.length) :
    Turning.Prepared.segmentProgramOriginal (squareChords.source index) (squareChords.cell index)
      (squareChords.first index) (squareChords.last index) (squareChords.first_point index)
      (squareChords.last_point index) (squareLeafDefined index) (squareChords.curves index)
      (squareChords.curves_original index) (squareChords.preparations.get index) (squareChords.pivots index)
      (squareChords.pivots_source index) (squareChords.minima index) (squareChordCeiling index)
      (squareChords.minima_source index)
      (squareChords.unitQuadraticSource_ceiling index (squareChordCeiling index) rfl)
      (squareChordExpression index) rfl (squareChordNumerator index) rfl (squareChordReciprocal index) rfl
      (Rational.Basic.scale (squareChordReciprocal index) (squareChordExpression index).numerator)
      (Rational.Reciprocal.residual (squareChordExpression index).denominator
        (squareChordReciprocal index)) rfl rfl (squareChordBlock index)
      (by
        change Contraction.block (min 1 (1 : Rational) * squareChords.minima index) _ = _
        rw [min_self, Rat.Fraction.Field.one_mul])
      ((squareSlopePrograms index) 1) := by
  rw [squareSlopeProgramsOriginal index 1]
  exact squareChordFactoryOriginal index

/-- The source and chord whole folds are compared by their original source factory. -/
private def squareStageSourceComparison : RefinementProgram.OutputSumComparison
    (squareChords.positions.map (fun index => (squareSlopePrograms index) 0))
    (squareChords.positions.map (fun index => (squareSlopePrograms index) 1)) :=
  Turning.Prepared.segment_word_compare_ofSourcesAndWholeObservations
  squareChords.pairedCurves squareChords.pairedIntervals squareChords.pairedPreparations squareSlopeAxes
  (fun index side => (squareSlopePartials index) side) squareSlopePartialsOriginal
  (fun index side => (squareSlopePivots index) side) (fun index side => (squareSlopeTransverses index) side)
  (fun index side => (squareSlopePivotDerivatives index) side)
  (fun index side => (squareSlopeTransverseDerivatives index) side)
  squareSlopePivotsOriginal squareSlopeTransversesOriginal squareSlopePivotDerivativesOriginal
  squareSlopeTransverseDerivativesOriginal squareSlopeBank.radii squareSlopeBank.factors
  squareSlopeBank.factor_original squareChords.cell squareSlopeSourcePivot squareSlopeSourceTransverse
  squareChords.first squareChords.last squareChords.first_point squareChords.last_point squareLeafDefined
  squareChords.curves_original (fun _ => rfl)
  (fun index side => (squareSlopeBank.values.get index).get side) (fun index side => squareSlopeBank.floors index side)
  squareSlopeBank.sourceFloor_original squareSlopeBank.targetFloor_original
  (fun index => (squareSlopeBank.radius_original index).symm.le)
  (fun index side => (squareSlopePrograms index) side) squareSlopeCommon squareCoverSources.heads squareChordHeads
  squareSlopeSourceHeadOriginal squareSlopeTargetHeadOriginal
  (fun _ => squareRaw) squareSlopeRawOriginal (fun _ => squareFloor)
  (fun _ => squareReal.value + squareImaginary.value)
  (fun index => ((squarePhysical index).finish - (squarePhysical index).start) ^ 2 *
    ((squareReal.value + squareImaginary.value) * (squareRealDerivative.value + squareImaginaryDerivative.value)))
  squareSlopeSourceView (fun index => (squareSlopeProgramsOriginal index 0).trans
    (squareSlopeSourceViewProgram index).symm)
  (fun index => squareChords.preparations.get index) squareChords.pivots squareChords.pivots_source
  squareChords.minima squareChordCeiling squareChords.minima_source
  (fun index => squareChords.unitQuadraticSource_ceiling index (squareChordCeiling index) rfl)
  squareChordExpression (fun _ => rfl) squareChordNumerator (fun _ => rfl) squareChordReciprocal (fun _ => rfl)
  (fun index => Rational.Basic.scale (squareChordReciprocal index) (squareChordExpression index).numerator)
  (fun index => Rational.Reciprocal.residual (squareChordExpression index).denominator
    (squareChordReciprocal index)) (fun _ => rfl) (fun _ => rfl) squareChordBlock
  (by
    intro index
    change Contraction.block (min 1 (1 : Rational) * squareChords.minima index) _ = _
    rw [min_self, Rat.Fraction.Field.one_mul])
  squareSlopeChordFactoryOriginal
  (fun _ => 1)
  (fun index => 1 + 2 * ((-squareSlopeBank.radii index) ^ 2 +
    (squareSlopeBank.radii index - -squareSlopeBank.radii index) ^ 2))
  (fun index => 4 * (squareSlopeBank.radii index - -squareSlopeBank.radii index) ^ 2)
  (fun index => squareSlopeBank.sources.get index) squareSlopeCommonOriginal
  squareChords.positions squareCoverSources.outputSum squareChordOutput
  (squareSlopeSourceOutputOriginal.trans (congrArg RefinementProgram.outputSum squareSlopeSourceProgramWord.symm))
  (squareChordOutputOriginal.trans (congrArg RefinementProgram.outputSum squareSlopeChordProgramWord.symm))
  squareLeafGeometric squareChordGeometric
  ((congrArg RefinementProgram.geometricSum squareSlopeSourceWord.symm).trans
    (congrArg RefinementProgram.geometricSum squareSlopeSourceProgramWord.symm))
  (congrArg RefinementProgram.geometricSum squareSlopeChordProgramWord.symm)

/-- The retained comparison is exactly the source-derived whole-observation factory call. -/
private theorem squareStageSourceComparisonOriginal : squareStageSourceComparison =
  Turning.Prepared.segment_word_compare_ofSourcesAndWholeObservations
  squareChords.pairedCurves squareChords.pairedIntervals squareChords.pairedPreparations squareSlopeAxes
  (fun index side => (squareSlopePartials index) side) squareSlopePartialsOriginal
  (fun index side => (squareSlopePivots index) side) (fun index side => (squareSlopeTransverses index) side)
  (fun index side => (squareSlopePivotDerivatives index) side)
  (fun index side => (squareSlopeTransverseDerivatives index) side)
  squareSlopePivotsOriginal squareSlopeTransversesOriginal squareSlopePivotDerivativesOriginal
  squareSlopeTransverseDerivativesOriginal squareSlopeBank.radii squareSlopeBank.factors
  squareSlopeBank.factor_original squareChords.cell squareSlopeSourcePivot squareSlopeSourceTransverse
  squareChords.first squareChords.last squareChords.first_point squareChords.last_point squareLeafDefined
  squareChords.curves_original (fun _ => rfl)
  (fun index side => (squareSlopeBank.values.get index).get side) (fun index side => squareSlopeBank.floors index side)
  squareSlopeBank.sourceFloor_original squareSlopeBank.targetFloor_original
  (fun index => (squareSlopeBank.radius_original index).symm.le)
  (fun index side => (squareSlopePrograms index) side) squareSlopeCommon squareCoverSources.heads squareChordHeads
  squareSlopeSourceHeadOriginal squareSlopeTargetHeadOriginal
  (fun _ => squareRaw) squareSlopeRawOriginal (fun _ => squareFloor)
  (fun _ => squareReal.value + squareImaginary.value)
  (fun index => ((squarePhysical index).finish - (squarePhysical index).start) ^ 2 *
    ((squareReal.value + squareImaginary.value) * (squareRealDerivative.value + squareImaginaryDerivative.value)))
  squareSlopeSourceView (fun index => (squareSlopeProgramsOriginal index 0).trans
    (squareSlopeSourceViewProgram index).symm)
  (fun index => squareChords.preparations.get index) squareChords.pivots squareChords.pivots_source
  squareChords.minima squareChordCeiling squareChords.minima_source
  (fun index => squareChords.unitQuadraticSource_ceiling index (squareChordCeiling index) rfl)
  squareChordExpression (fun _ => rfl) squareChordNumerator (fun _ => rfl) squareChordReciprocal (fun _ => rfl)
  (fun index => Rational.Basic.scale (squareChordReciprocal index) (squareChordExpression index).numerator)
  (fun index => Rational.Reciprocal.residual (squareChordExpression index).denominator
    (squareChordReciprocal index)) (fun _ => rfl) (fun _ => rfl) squareChordBlock
  (by
    intro index
    change Contraction.block (min 1 (1 : Rational) * squareChords.minima index) _ = _
    rw [min_self, Rat.Fraction.Field.one_mul])
  squareSlopeChordFactoryOriginal
  (fun _ => 1)
  (fun index => 1 + 2 * ((-squareSlopeBank.radii index) ^ 2 +
    (squareSlopeBank.radii index - -squareSlopeBank.radii index) ^ 2))
  (fun index => 4 * (squareSlopeBank.radii index - -squareSlopeBank.radii index) ^ 2)
  (fun index => squareSlopeBank.sources.get index) squareSlopeCommonOriginal
  squareChords.positions squareCoverSources.outputSum squareChordOutput
  (squareSlopeSourceOutputOriginal.trans (congrArg RefinementProgram.outputSum squareSlopeSourceProgramWord.symm))
  (squareChordOutputOriginal.trans (congrArg RefinementProgram.outputSum squareSlopeChordProgramWord.symm))
  squareLeafGeometric squareChordGeometric
  ((congrArg RefinementProgram.geometricSum squareSlopeSourceWord.symm).trans
    (congrArg RefinementProgram.geometricSum squareSlopeSourceProgramWord.symm))
  (congrArg RefinementProgram.geometricSum squareSlopeChordProgramWord.symm) := rfl

/-- The genuine source factory retains both original whole outputs. -/
private theorem squareStageSourceComparisonFields :
    squareStageSourceComparison.first = squareCoverSources.outputSum ∧
      squareStageSourceComparison.last = squareChordOutput :=
  Turning.Prepared.segment_word_compare_ofSourcesAndWholeObservations_original
  squareChords.pairedCurves squareChords.pairedIntervals squareChords.pairedPreparations squareSlopeAxes
  (fun index side => (squareSlopePartials index) side) squareSlopePartialsOriginal
  (fun index side => (squareSlopePivots index) side) (fun index side => (squareSlopeTransverses index) side)
  (fun index side => (squareSlopePivotDerivatives index) side)
  (fun index side => (squareSlopeTransverseDerivatives index) side)
  squareSlopePivotsOriginal squareSlopeTransversesOriginal squareSlopePivotDerivativesOriginal
  squareSlopeTransverseDerivativesOriginal squareSlopeBank.radii squareSlopeBank.factors
  squareSlopeBank.factor_original squareChords.cell squareSlopeSourcePivot squareSlopeSourceTransverse
  squareChords.first squareChords.last squareChords.first_point squareChords.last_point squareLeafDefined
  squareChords.curves_original (fun _ => rfl)
  (fun index side => (squareSlopeBank.values.get index).get side) (fun index side => squareSlopeBank.floors index side)
  squareSlopeBank.sourceFloor_original squareSlopeBank.targetFloor_original
  (fun index => (squareSlopeBank.radius_original index).symm.le)
  (fun index side => (squareSlopePrograms index) side) squareSlopeCommon squareCoverSources.heads squareChordHeads
  squareSlopeSourceHeadOriginal squareSlopeTargetHeadOriginal
  (fun _ => squareRaw) squareSlopeRawOriginal (fun _ => squareFloor)
  (fun _ => squareReal.value + squareImaginary.value)
  (fun index => ((squarePhysical index).finish - (squarePhysical index).start) ^ 2 *
    ((squareReal.value + squareImaginary.value) * (squareRealDerivative.value + squareImaginaryDerivative.value)))
  squareSlopeSourceView (fun index => (squareSlopeProgramsOriginal index 0).trans
    (squareSlopeSourceViewProgram index).symm)
  (fun index => squareChords.preparations.get index) squareChords.pivots squareChords.pivots_source
  squareChords.minima squareChordCeiling squareChords.minima_source
  (fun index => squareChords.unitQuadraticSource_ceiling index (squareChordCeiling index) rfl)
  squareChordExpression (fun _ => rfl) squareChordNumerator (fun _ => rfl) squareChordReciprocal (fun _ => rfl)
  (fun index => Rational.Basic.scale (squareChordReciprocal index) (squareChordExpression index).numerator)
  (fun index => Rational.Reciprocal.residual (squareChordExpression index).denominator
    (squareChordReciprocal index)) (fun _ => rfl) (fun _ => rfl) squareChordBlock
  (by
    intro index
    change Contraction.block (min 1 (1 : Rational) * squareChords.minima index) _ = _
    rw [min_self, Rat.Fraction.Field.one_mul])
  squareSlopeChordFactoryOriginal
  (fun _ => 1)
  (fun index => 1 + 2 * ((-squareSlopeBank.radii index) ^ 2 +
    (squareSlopeBank.radii index - -squareSlopeBank.radii index) ^ 2))
  (fun index => 4 * (squareSlopeBank.radii index - -squareSlopeBank.radii index) ^ 2)
  (fun index => squareSlopeBank.sources.get index) squareSlopeCommonOriginal
  squareChords.positions squareCoverSources.outputSum squareChordOutput
  (squareSlopeSourceOutputOriginal.trans (congrArg RefinementProgram.outputSum squareSlopeSourceProgramWord.symm))
  (squareChordOutputOriginal.trans (congrArg RefinementProgram.outputSum squareSlopeChordProgramWord.symm))
  squareLeafGeometric squareChordGeometric
  ((congrArg RefinementProgram.geometricSum squareSlopeSourceWord.symm).trans
    (congrArg RefinementProgram.geometricSum squareSlopeSourceProgramWord.symm))
  (congrArg RefinementProgram.geometricSum squareSlopeChordProgramWord.symm)

/-- The stage controller consumes the same factory's retained outputs. -/
private def squareStageSourceController := squareStageSourceComparison.onOutputs
  squareCoverSources.outputSum squareChordOutput squareStageSourceComparisonFields.1
  squareStageSourceComparisonFields.2

/-- The stage controller uses the two fields of that same comparison. -/
private theorem squareStageSourceControllerOriginal : squareStageSourceController =
    squareStageSourceComparison.onOutputs squareCoverSources.outputSum squareChordOutput
      squareStageSourceComparisonFields.1 squareStageSourceComparisonFields.2 := rfl

/-- Compare the original ordered physical and chord head banks through their actual local slope controllers.

Both whole outputs and each local observation are the previously retained
values. Only the necessary ordered tail comparisons are constructed.
-/
private def squareSlopeComparison := RefinementProgram.outputSum_map_compare_ofObservations
  (fun index => (squareCoverSources.sources.get index).program) squareChordPrograms squareCoverSources.heads
  squareChordHeads squareCoverSources.heads_original squareChordHeadOriginal squareSlopeHeadComparison
  squareChords.positions squareCoverSources.outputSum squareChordOutput squareSlopeSourceOutputOriginal
  squareChordOutputOriginal

/-- The ordered slope comparison retains both original whole-output caches. -/
private theorem squareSlopeComparisonOriginal :
    squareSlopeComparison.first = squareCoverSources.outputSum ∧ squareSlopeComparison.last = squareChordOutput :=
  RefinementProgram.outputSum_map_compare_ofObservations_original
    (fun index => (squareCoverSources.sources.get index).program) squareChordPrograms squareCoverSources.heads
    squareChordHeads squareCoverSources.heads_original squareChordHeadOriginal squareSlopeHeadComparison
    squareChords.positions squareCoverSources.outputSum squareChordOutput squareSlopeSourceOutputOriginal
    squareChordOutputOriginal

/-- Adopt the same physical-leaf and chord outputs from the completed ordered slope comparison. -/
private def squareSlopeMeaning := squareSlopeComparison.onOutputs squareCoverSources.outputSum squareChordOutput
  squareSlopeComparisonOriginal.1 squareSlopeComparisonOriginal.2

/-- The square integral's imaginary projection reaches its actual retained radial output. -/
private def squareSourceRadialMeaning :=
  (squareCoveredMeaning.trans squareStageSourceController).trans squareRadialMeaning

/-- The quadratic chord floor at parameter one is the retained original chord minimum. -/
private theorem factorChordFloorOne (index : Fin factorLeaves.length) :
    min 1 (1 : Rational) * factorChords.minima index = factorChords.minima index := by
  rw [show min 1 (1 : Rational) = 1 by decide, Rat.Fraction.Field.one_mul]

/-- The quadratic chord ceiling at parameter one is the original endpoint norm ceiling. -/
private theorem factorChordCeilingOne (index : Fin factorLeaves.length) :
    factorChordCeiling index = (factorChords.first index).normSq + (factorChords.last index).normSq := by
  change (factorChords.first index).re * (factorChords.first index).re +
      1 * (factorChords.first index).im * (factorChords.first index).im +
      ((factorChords.last index).re * (factorChords.last index).re +
        1 * (factorChords.last index).im * (factorChords.last index).im) =
    ((factorChords.first index).re * (factorChords.first index).re +
      (factorChords.first index).im * (factorChords.first index).im) +
      ((factorChords.last index).re * (factorChords.last index).re +
        (factorChords.last index).im * (factorChords.last index).im)
  ring1

/-- The stored chord block uses the same unweighted original chord minimum. -/
private theorem factorChordBlockOne (index : Fin factorLeaves.length) :
    (factorChordSources.get index).block =
      Contraction.block (factorChords.minima index) (factorChordCeiling index) := by
  rw [(factorChordSources.get index).block_original, factorChordFloorOne]

/-- Read the original radial matrices from the same retained cell banks. -/
private def factorRadialMatrices := DependentVector.ofFn (fun index : Fin factorLeaves.length =>
  CellPrograms.matrices (factorRadial.get index))

/-- Read the original affine matrix restrictions from the same retained cell banks. -/
private def factorRadialRestrictions := DependentVector.ofFn (fun index : Fin factorLeaves.length =>
  CellPrograms.restrictions (factorRadial.get index))

/-- Read the original radial floors from the same retained cell banks. -/
private def factorRadialMinima := DependentVector.ofFn (fun index : Fin factorLeaves.length =>
  CellPrograms.minima (factorRadial.get index))

/-- The projected preparations keep each same radial bank and its retained matrix row. -/
private def factorRadialProjected := DependentVector.ofFn (fun index : Fin factorLeaves.length =>
  CellPrograms.projections (factorRadial.get index) (factorRadialMatrices.get index) (fun cell => by
    rw [show factorRadialMatrices.get index = CellPrograms.matrices (factorRadial.get index) from
      DependentVector.ofFn_get _ index]
    exact CellPrograms.matrices_get (factorRadial.get index) cell))

/-- The saved flattened radial inventory is the original bounded-cell producer's word. -/
private theorem factorRadialOccurrencesOriginal : factorRadialOccurrences =
    Primitive.wordCells (point := fun point : Canonical => point)
      (starts := factorChords.first) (finishes := factorChords.last) factorRadialPartitions factorChords.positions :=
  (Primitive.wordCells_eq (point := fun point : Canonical => point)
    (starts := factorChords.first) (finishes := factorChords.last) factorRadialPartitions factorChords.positions).symm

/-- Every saved radial physical preparation is the entry of its original cell bank. -/
private theorem factorRadialPhysicalOriginal (index : Fin factorLeaves.length)
    (cell : Fin (factorRadialPartitions.get index).count) :
    (factorRadialPhysicals.get index).get cell = CellPrograms.physical (factorRadial.get index) cell := by
  rw [show factorRadialPhysicals.get index = CellPrograms.physicals (factorRadial.get index) from
    DependentVector.ofFn_get _ index]
  exact CellPrograms.physicals_get (factorRadial.get index) cell

/-- Every saved radial program is the entry of its original cell bank. -/
private theorem factorRadialProgramOriginal (index : Fin factorLeaves.length)
    (cell : Fin (factorRadialPartitions.get index).count) :
    (factorRadialPrograms.get index) cell = CellPrograms.program (factorRadial.get index) cell := by
  rw [show factorRadialPrograms.get index = CellPrograms.programs (factorRadial.get index) from
    DependentVector.ofFn_get _ index]
  exact CellPrograms.programs_get (factorRadial.get index) cell

/-- The chord program column is the chord side of the original paired programs. -/
private theorem factorChordProgramOriginal (index : Fin factorLeaves.length) :
    factorChordPrograms index = (factorSlopePrograms index) 1 :=
  (factorSlopeProgramsOriginal index 1).symm

/-- The original paired chord factory admits the retained chord programs. -/
private theorem factorCanonicalChordAdmitted (index : Fin factorLeaves.length) :
    (factorChordPrograms index).Admits ((factorChords.preparations.get index).turningCoefficient 1) :=
  Turning.Prepared.canonicalChordAdmissions
        (curves := factorChords.pairedCurves) (intervals := factorChords.pairedIntervals)
        (preparations := factorChords.pairedPreparations)
        (cells := factorChords.cell) (firstPoints := factorChords.first) (lastPoints := factorChords.last)
        (firstPoints_original := factorChords.first_point) (lastPoints_original := factorChords.last_point)
        (defined := factorLeafDefined) (chords_original := factorChords.curves_original)
        (programs := fun index side => (factorSlopePrograms index) side)
        (chords := fun index => factorChords.preparations.get index)
        (chordPivots := factorChords.pivots) (chordPivotsOriginal := factorChords.pivots_source)
        (chordMinimum := factorChords.minima) (chordCeiling := factorChordCeiling)
        (chordMinimumOriginal := factorChords.minima_source)
        (chordCeilingOriginal := fun index => factorChords.unitQuadraticSource_ceiling index
          (factorChordCeiling index) rfl)
        (chordExpressions := factorChordExpression) (chordExpressionsOriginal := fun _ => rfl)
        (chordNumeratorBound := factorChordNumerator) (chordNumeratorBoundOriginal := fun _ => rfl)
        (chordReciprocal := factorChordReciprocal) (chordReciprocalOriginal := fun _ => rfl)
        (chordScaled := fun index => Rational.Basic.scale (factorChordReciprocal index)
          (factorChordExpression index).numerator)
        (chordResidual := fun index => Rational.Reciprocal.residual (factorChordExpression index).denominator
          (factorChordReciprocal index)) (chordScaledOriginal := fun _ => rfl)
        (chordResidualOriginal := fun _ => rfl) (chordBlock := factorChordBlock)
        (chordBlockOriginal := by
          intro index
          change Contraction.block (min 1 (1 : Rational) * factorChords.minima index) _ = _
          rw [min_self, Rat.Fraction.Field.one_mul])
        (chordConstructorOriginal := factorSlopeChordFactoryOriginal)
        (point := fun point : Canonical => point) (starts := factorChords.first) (finishes := factorChords.last)
        (pointFirstOriginal := fun _ => rfl) (pointLastOriginal := fun _ => rfl)
        (radialCurves := factorChords.curves) (radialCurvesOriginal := factorChords.curves_original)
        (radialWhole := factorChords.preparations) (chordPrograms := factorChordPrograms)
        (chordProgramsOriginal := factorChordProgramOriginal) index

/-- The original radial cell banks admit their retained programs. -/
private theorem factorCanonicalCellAdmitted (index : Fin factorLeaves.length)
    (cell : Fin (factorRadialPartitions.get index).count) :
    ((factorRadialPrograms.get index) cell).Admits
      (((factorRadialPhysicals.get index).get cell).turningCoefficient 1) :=
  Turning.Prepared.canonicalCellAdmissions (point := fun point : Canonical => point) (starts := factorChords.first)
    (finishes := factorChords.last) (radialCurves := factorChords.curves)
    (radialPartitions := factorRadialPartitions)
        (radialBanks := factorRadial) (radialPhysical := factorRadialPhysicals)
        (radialPhysicalOriginal := factorRadialPhysicalOriginal) (radialPrograms := factorRadialPrograms)
        (radialProgramsOriginal := factorRadialProgramOriginal) index cell

/-- The saved chord output is the fold of the same original chord program column. -/
private theorem factorCanonicalChordOutputOriginal :
    factorChordOutput = RefinementProgram.outputSum (factorChords.positions.map factorChordPrograms) :=
  Turning.Prepared.canonicalChordOutputOriginal (chordPrograms := factorChordPrograms)
        (chordProgramsOriginal := factorChordProgramOriginal) (word := factorChords.positions)
        (chordOutput := factorChordOutput)
        (chordOutputOriginal := factorChordOutputOriginal.trans
          (congrArg RefinementProgram.outputSum factorSlopeChordProgramWord.symm))

/-- The retained radial comparison is the original canonical-admission factory result.

The factory consumes the original paired sources, chords, radial cell banks,
ordered observations and complete output and geometric folds.
-/
private theorem factorRadialComparisonFactoryOriginal : factorRadialComparison =
    Turning.Prepared.partition_word_compare factorChords.curves
      (fun index => Line.Radial.cuts (factorChords.first index) (factorChords.last index))
      factorRadialPartitions (fun index cell => Line.Radial.cellAt (factorRadialPartitions.get index) cell)
      (fun _ _ => rfl) factorChords.preparations factorRadialPhysicals factorChordPrograms factorRadialPrograms 1
      factorCanonicalChordAdmitted factorCanonicalCellAdmitted
      factorRadialRows factorRadialRowsOriginal factorChords.positions factorRadialOccurrences
      (factorRadialOccurrencesOriginal.trans (Primitive.wordCells_eq _ _))
      factorChordHeads factorChordHeadOriginal factorRadialHeads factorRadialHeadOriginal
      factorChordOutput factorRadialOutput factorChordGeometric factorRadialGeometric
      factorCanonicalChordOutputOriginal factorRadialOutputOriginal rfl rfl := rfl

/-- An ordinary consumer can request the comparison with the original canonical factories. -/
example : factorRadialComparison =
    Turning.Prepared.partition_word_compare factorChords.curves
      (fun index => Line.Radial.cuts (factorChords.first index) (factorChords.last index))
      factorRadialPartitions (fun index cell => Line.Radial.cellAt (factorRadialPartitions.get index) cell)
      (fun _ _ => rfl) factorChords.preparations factorRadialPhysicals factorChordPrograms factorRadialPrograms 1
      (Turning.Prepared.canonicalChordAdmissions
        (curves := factorChords.pairedCurves) (intervals := factorChords.pairedIntervals)
        (preparations := factorChords.pairedPreparations)
        (cells := factorChords.cell) (firstPoints := factorChords.first) (lastPoints := factorChords.last)
        (firstPoints_original := factorChords.first_point) (lastPoints_original := factorChords.last_point)
        (defined := factorLeafDefined) (chords_original := factorChords.curves_original)
        (programs := fun index side => (factorSlopePrograms index) side)
        (chords := fun index => factorChords.preparations.get index)
        (chordPivots := factorChords.pivots) (chordPivotsOriginal := factorChords.pivots_source)
        (chordMinimum := factorChords.minima) (chordCeiling := factorChordCeiling)
        (chordMinimumOriginal := factorChords.minima_source)
        (chordCeilingOriginal := fun index => factorChords.unitQuadraticSource_ceiling index
          (factorChordCeiling index) rfl)
        (chordExpressions := factorChordExpression) (chordExpressionsOriginal := fun _ => rfl)
        (chordNumeratorBound := factorChordNumerator) (chordNumeratorBoundOriginal := fun _ => rfl)
        (chordReciprocal := factorChordReciprocal) (chordReciprocalOriginal := fun _ => rfl)
        (chordScaled := fun index => Rational.Basic.scale (factorChordReciprocal index)
          (factorChordExpression index).numerator)
        (chordResidual := fun index => Rational.Reciprocal.residual (factorChordExpression index).denominator
          (factorChordReciprocal index)) (chordScaledOriginal := fun _ => rfl)
        (chordResidualOriginal := fun _ => rfl) (chordBlock := factorChordBlock)
        (chordBlockOriginal := by
          intro index
          change Contraction.block (min 1 (1 : Rational) * factorChords.minima index) _ = _
          rw [min_self, Rat.Fraction.Field.one_mul])
        (chordConstructorOriginal := factorSlopeChordFactoryOriginal)
        (point := fun point : Canonical => point) (starts := factorChords.first) (finishes := factorChords.last)
        (pointFirstOriginal := fun _ => rfl) (pointLastOriginal := fun _ => rfl)
        (radialCurves := factorChords.curves) (radialCurvesOriginal := factorChords.curves_original)
        (radialWhole := factorChords.preparations) (chordPrograms := factorChordPrograms)
        (chordProgramsOriginal := factorChordProgramOriginal))
      (Turning.Prepared.canonicalCellAdmissions (point := fun point : Canonical => point) (starts := factorChords.first)
    (finishes := factorChords.last) (radialCurves := factorChords.curves)
    (radialPartitions := factorRadialPartitions)
        (radialBanks := factorRadial) (radialPhysical := factorRadialPhysicals)
        (radialPhysicalOriginal := factorRadialPhysicalOriginal) (radialPrograms := factorRadialPrograms)
        (radialProgramsOriginal := factorRadialProgramOriginal))
      factorRadialRows factorRadialRowsOriginal factorChords.positions factorRadialOccurrences
      (factorRadialOccurrencesOriginal.trans (Primitive.wordCells_eq _ _))
      factorChordHeads factorChordHeadOriginal factorRadialHeads factorRadialHeadOriginal
      factorChordOutput factorRadialOutput factorChordGeometric factorRadialGeometric
      (Turning.Prepared.canonicalChordOutputOriginal (chordPrograms := factorChordPrograms)
        (chordProgramsOriginal := factorChordProgramOriginal) (word := factorChords.positions)
        (chordOutput := factorChordOutput)
        (chordOutputOriginal := factorChordOutputOriginal.trans
          (congrArg RefinementProgram.outputSum factorSlopeChordProgramWord.symm)))
      factorRadialOutputOriginal rfl rfl :=
  factorRadialComparisonFactoryOriginal

/-- The same retained chord scans read the independent original factor scan's actual crossing count. -/
private theorem factorChordCount : Primitive.wordCrossings factorChords.comparisons factorChords.positions =
    factorWhole.traversal.crossings :=
  factorChords.canonical_count factorWhole rfl rfl factorLeafDefined

/-- View the same retained shared chord cuts at the original leaf-count index. -/
private def factorCuts (index : Fin (factorLeaves.length + 1)) : Canonical :=
  factorChords.points ⟨index.val, by rw [factorChords.word_length]; exact index.isLt⟩

/-- Every original chord starts at its same retained shared cut. -/
private theorem factorCutFirst (index : Fin factorLeaves.length) :
    factorChords.first index = factorCuts index.castSucc :=
  (factorChords.first_original index).trans (congrArg factorChords.points (Fin.ext (factorChords.starts_val index)))

/-- Every original chord finishes at the next retained shared cut. -/
private theorem factorCutLast (index : Fin factorLeaves.length) :
    factorChords.last index = factorCuts index.succ :=
  (factorChords.last_original index).trans (congrArg factorChords.points (Fin.ext (factorChords.finishes_val index)))

/-- The original ordered chord word follows its own shared physical cuts. -/
private theorem factorChordPath : PathBoundary.PathEndpoints factorChords.first factorChords.last
    factorChords.positions (factorCuts 0) (factorCuts (Fin.last factorLeaves.length)) := by
  rw [factorChords.positions_original]
  exact PathBoundary.pathEndpoints_consecutive factorLeaves.length factorCuts factorChords.first
    factorChords.last factorCutFirst factorCutLast

/-- The first shared cut is the original factor scan's physical initial point. -/
private theorem factorInitialCut : factorCuts 0 = curve.point factorWhole.interval.lower :=
  (factorChords.points_original _).trans (congrArg curve.point
    (Interval.Chain.endpoint_initial factorChords.chain))

/-- The last shared cut is the original factor scan's physical terminal point. -/
private theorem factorTerminalCut : factorCuts (Fin.last factorLeaves.length) =
    curve.point factorWhole.interval.upper := by
  have index : (⟨(Fin.last factorLeaves.length).val, by
      rw [factorChords.word_length]; exact (Fin.last factorLeaves.length).isLt⟩ :
      Fin (factorChords.word.length + 1)) = Fin.last factorChords.word.length :=
    Fin.ext factorChords.word_length.symm
  exact (congrArg factorChords.points index).trans ((factorChords.points_original _).trans (congrArg curve.point
    (Interval.Chain.endpoint_last factorChords.word factorWhole.interval.upper)))

/-- The original factor denominator is defined at its scan's initial parameter. -/
private theorem factorInitialDefined : curve.denominatorAt factorWhole.interval.lower ≠ 0 := by
  rw [factorWhole.start_eq, factorPrepared.edge_start]
  exact (factor_domain 0 (by decide) (by decide)).1

/-- The original factor denominator is defined at its scan's terminal parameter. -/
private theorem factorTerminalDefined : curve.denominatorAt factorWhole.interval.upper ≠ 0 := by
  rw [factorWhole.stop_eq, factorPrepared.edge_stop]
  exact (factor_domain 1 (by decide) (by decide)).1

/-- The initial scan direction is the normalization of its same physical initial cut. -/
private theorem factorInitialPhase : factorWhole.traversal.initial.direction.value =
    Turn.Direction.normalizedPair (⟨(factorCuts 0).re, (factorCuts 0).im⟩ : Algebra.Quadratic.Pair Rational 1) := by
  have original := congrArg Turn.Direction.value factorWhole.traversal.initial.direction_eq
  change Turn.Direction.normalizedPair _ = factorWhole.traversal.initial.direction.value at original
  have physical : factorPrepared.position 1 factorWhole.interval.lower =
      (⟨(factorCuts 0).re, (factorCuts 0).im⟩ : Algebra.Quadratic.Pair Rational 1) :=
    Algebra.Quadratic.Pair.ext (congrArg Canonical.re factorInitialCut).symm
      (congrArg Canonical.im factorInitialCut).symm
  exact original.symm.trans ((factorPrepared.normalized_sample 1 _ factorWhole.traversal.initial
    factorInitialDefined).trans (congrArg Turn.Direction.normalizedPair physical))

/-- The terminal scan direction is the normalization of its same physical terminal cut. -/
private theorem factorTerminalPhase : factorWhole.traversal.terminal.direction.value = Turn.Direction.normalizedPair
    (⟨(factorCuts (Fin.last factorLeaves.length)).re, (factorCuts (Fin.last factorLeaves.length)).im⟩ :
      Algebra.Quadratic.Pair Rational 1) := by
  have original := congrArg Turn.Direction.value factorWhole.traversal.terminal.direction_eq
  change Turn.Direction.normalizedPair _ = factorWhole.traversal.terminal.direction.value at original
  have physical : factorPrepared.position 1 factorWhole.interval.upper =
      (⟨(factorCuts (Fin.last factorLeaves.length)).re, (factorCuts (Fin.last factorLeaves.length)).im⟩ :
        Algebra.Quadratic.Pair Rational 1) :=
    Algebra.Quadratic.Pair.ext (congrArg Canonical.re factorTerminalCut).symm
      (congrArg Canonical.im factorTerminalCut).symm
  exact original.symm.trans ((factorPrepared.normalized_sample 1 _ factorWhole.traversal.terminal
    factorTerminalDefined).trans (congrArg Turn.Direction.normalizedPair physical))

/-- The original factor scan's initial physical cut is nonzero. -/
private theorem factorInitialCutNonzero :
    (⟨(factorCuts 0).re, (factorCuts 0).im⟩ : Algebra.Quadratic.Pair Rational 1) ≠ 0 := by
  have original : curve.point factorWhole.interval.lower ≠ 0 := by
    rw [factorWhole.start_eq, factorPrepared.edge_start]
    exact (factor_domain 0 (by decide) (by decide)).2
  intro zero
  apply original
  have real := congrArg Algebra.Quadratic.Pair.re zero
  have imaginary := congrArg Algebra.Quadratic.Pair.im zero
  change (factorCuts 0).re = 0 at real
  change (factorCuts 0).im = 0 at imaginary
  exact factorInitialCut.symm.trans (Gaussian.Basic.ext real imaginary)

/-- The original factor scan's terminal physical cut is nonzero. -/
private theorem factorTerminalCutNonzero :
    (⟨(factorCuts (Fin.last factorLeaves.length)).re, (factorCuts (Fin.last factorLeaves.length)).im⟩ :
      Algebra.Quadratic.Pair Rational 1) ≠ 0 := by
  have original : curve.point factorWhole.interval.upper ≠ 0 := by
    rw [factorWhole.stop_eq, factorPrepared.edge_stop]
    exact (factor_domain 1 (by decide) (by decide)).2
  intro zero
  apply original
  have real := congrArg Algebra.Quadratic.Pair.re zero
  have imaginary := congrArg Algebra.Quadratic.Pair.im zero
  change (factorCuts (Fin.last factorLeaves.length)).re = 0 at real
  change (factorCuts (Fin.last factorLeaves.length)).im = 0 at imaginary
  exact factorTerminalCut.symm.trans (Gaussian.Basic.ext real imaginary)

/-- The four original sides of the unit canonical diamond, in order. -/
private def factorCanonicalCurves := vectorOfFn Line.Radial.diamondSide

/-- Each unit diamond side keeps its own preparation. -/
private def factorCanonicalPreparations := DependentVector.ofFn (fun entry : Fin 4 =>
  Turning.Prepared.ofCurve (factorCanonicalCurves entry) 0 1)

/-- The unit canonical source retains those four original prepared sides. -/
private def factorCanonical := Source.ofPrepared 1 (by decide) factorCanonicalCurves
  (vectorOfFn_apply _) factorCanonicalPreparations

/-- The canonical source's actual quarter-program output heads. -/
private def factorQuarterHeads := vectorOfFn (fun entry : Fin 4 => (factorCanonical.programs entry).output)

/-- The canonical source's original period output and geometric fold. -/
private def factorPeriodFold :=
  (RefinementProgram.outputSum factorCanonical.word, RefinementProgram.geometricSum factorCanonical.word)

/-- The initial observation uses the original factor scan's initial direction. -/
private def factorFirstObservation := Endpoint.Observation.prepare factorCanonical factorPeriodFold factorQuarterHeads
  (fun entry => vectorOfFn_apply _ entry) factorWhole.traversal.initial.direction

/-- The terminal observation uses the same original factor scan's terminal direction. -/
private def factorLastObservation := Endpoint.Observation.prepare factorCanonical factorPeriodFold factorQuarterHeads
  (fun entry => vectorOfFn_apply _ entry) factorWhole.traversal.terminal.direction

/-- The canonical period fold compares the same four retained source outputs and geometric stages. -/
private def factorPeriodCompared := RefinementProgram.outputSum_equivalent_geometricSum_ofObservations
  (fun entry : Fin 4 => factorCanonical.programs entry) factorQuarterHeads
  (fun entry => vectorOfFn_apply _ entry) [0, 1, 2, 3] factorPeriodFold.1 factorPeriodFold.2 rfl rfl

open Purelib.Riemann.Periods

/-- An endpoint fold compares its own saved output with its own saved geometry. -/
private def factorEndpointCompared {phase : Turn.Direction (1 : Rational)}
    (actual : Endpoint.Observation factorCanonical factorPeriodFold phase) :
    Equivalence.NamedEquivalent actual.fold.1.name (PeriodMatrix.geometricNamed actual.fold.2).name :=
  Endpoint.equivalent actual.initial.quadrant actual.initial.time actual.raw factorPeriodFold actual.fold actual.fold_eq
    (Endpoint.folds_equivalent factorCanonical actual.initial.quadrant actual.initial.program factorQuarterHeads
      actual.head (fun entry => vectorOfFn_apply _ entry) actual.head_eq actual.raw actual.raw_output
      actual.raw_geometric) factorPeriodCompared

/-- Adopt the already retained radial columns without rebuilding their cells or tables. -/
private def factorRadialTables : CellPrograms.Tables factorRadial := CellPrograms.Tables.ofCaches factorRadial
  ⟨factorRadialMatrices, fun index => DependentVector.ofFn_get _ index⟩
  ⟨factorRadialRestrictions, fun index => DependentVector.ofFn_get _ index⟩
  ⟨factorRadialMinima, fun index => DependentVector.ofFn_get _ index⟩
  ⟨factorRadialPhysicals, fun index => DependentVector.ofFn_get _ index⟩
  ⟨factorRadialProjected, fun index => DependentVector.ofFn_get _ index⟩
  ⟨factorRadialPrograms, fun index => DependentVector.ofFn_get _ index⟩

/-- Each radial program row is the same original table-adopted row. -/
private theorem factorRadialProgramsTables (index : Fin factorLeaves.length) :
    factorRadialPrograms.get index = (CellPrograms.Tables.programs factorRadial factorRadialTables).get index :=
  (DependentVector.ofFn_get _ index).trans (CellPrograms.Tables.programs_original factorRadial factorRadialTables
    index).symm

/-- Each radial observation adopts the original cell program and its completed head. -/
private def factorRadialObservation (occurrence : (index : Fin factorLeaves.length) ×
    Fin (factorRadialPartitions.get index).count) :=
  let program := (factorRadialPrograms.get occurrence.1) occurrence.2
  let head := (factorRadialHeads.get occurrence.1) occurrence.2
  let geometric := program.geometric
  let compared := Program.Comparison.output_equivalent_geometric_ofObservations program head geometric
    (factorRadialHeadOriginal occurrence.1 occurrence.2) rfl
  RefinementProgram.Observation.ofCaches program head geometric (factorRadialHeadOriginal occurrence.1 occurrence.2)
    rfl compared rfl

/-- Each adopted observation retains its original radial head. -/
private theorem factorRadialObservationOutput (occurrence : (index : Fin factorLeaves.length) ×
    Fin (factorRadialPartitions.get index).count) :
    (factorRadialObservation occurrence).output = (factorRadialHeads.get occurrence.1) occurrence.2 := by
  dsimp only [factorRadialObservation]
  apply RefinementProgram.Observation.ofCaches_output

/-- The original radial output and geometric fold compare through those retained heads. -/
private def factorRadialCompared := RefinementProgram.outputSum_equivalent_geometricSum_ofObservations
  (fun occurrence : (index : Fin factorLeaves.length) × Fin (factorRadialPartitions.get index).count =>
    (factorRadialPrograms.get occurrence.1) occurrence.2)
  (fun occurrence : (index : Fin factorLeaves.length) × Fin (factorRadialPartitions.get index).count =>
    (factorRadialHeads.get occurrence.1) occurrence.2)
  (fun occurrence => factorRadialHeadOriginal occurrence.1 occurrence.2) factorRadialOccurrences
  factorRadialOutput factorRadialGeometric factorRadialOutputOriginal rfl

/-- The actual radial output is the fold of the same adopted observation heads. -/
private theorem factorRadialObservationOutputOriginal : factorRadialOutput = Sum.sumList
    (factorRadialOccurrences.map (fun occurrence => (factorRadialObservation occurrence).output)) := by
  change Sum.sumList (factorRadialOccurrences.map (fun occurrence =>
    (factorRadialHeads.get occurrence.1) occurrence.2)) = _
  apply congrArg Sum.sumList
  apply Data.List.Map.map_congr_left
  intro occurrence _
  exact (factorRadialObservationOutput occurrence).symm

/-- The actual radial geometric fold is the fold of those same adopted views. -/
private theorem factorRadialObservationGeometricOriginal : factorRadialGeometric = Sum.geometricList
    (factorRadialOccurrences.map (fun occurrence => (factorRadialObservation occurrence).geometric)) := by
  change RefinementProgram.geometricSum factorRadialWord = _
  rw [RefinementProgram.geometricSum_eq_geometricList]
  change Sum.geometricList ((factorRadialOccurrences.map
    (fun occurrence => (factorRadialPrograms.get occurrence.1) occurrence.2)).map
      (fun program => program.geometric)) = _
  rw [Data.List.Map.map_map]
  apply congrArg Sum.geometricList
  apply Data.List.Map.map_congr_left
  intro occurrence _
  exact (factorRadialObservation occurrence).geometric_original.symm

/-- The original radial observations retain the existing whole output and geometric fold. -/
private def factorRadialObservedFold : Sum.ObservedFold (fun occurrence => (factorRadialObservation occurrence).output)
    (fun occurrence => (factorRadialObservation occurrence).geometric) factorRadialOccurrences :=
  ⟨factorRadialOutput, factorRadialGeometric, factorRadialCompared, factorRadialObservationOutputOriginal,
    factorRadialObservationGeometricOriginal⟩

/-- The original factor chord/radial caches have their canonical endpoint reading at the same whole scan.

The original radial programs, completed observations, whole output and
canonical period are supplied directly to the existing reading factory.
The crossing index is derived from the retained chord and factor scans.
-/
private def factorCanonicalReading := factorChords.reading_ofObservations factorWhole rfl rfl factorWhole
  (by
    intro time inside
    exact (factor_domain time ((factorWhole.start_eq.trans factorPrepared.edge_start).symm.le.trans inside.1)
      (inside.2.trans (factorWhole.stop_eq.trans factorPrepared.edge_stop).le)).1)
  factorRadialPartitions factorRadial factorRadialTables factorRadialPrograms factorRadialProgramsTables
  factorRadialOccurrences factorRadialOccurrencesOriginal factorRadialObservation factorRadialObservedFold
  factorCanonical factorCanonical.periodProgram rfl factorPeriodFold rfl rfl factorFirstObservation
  factorLastObservation (factorEndpointCompared factorFirstObservation) (factorEndpointCompared factorLastObservation)
  factorPeriodCompared

/-- The original radial word has the canonical endpoint reading with its own chord-scan count. -/
private def factorCanonicalController := Primitive.word_output_equivalent_of_prefixes
  factorCanonical factorCanonical.periodProgram rfl
  (fun point : Canonical => point) factorChords.first factorChords.last factorChords.curves
  factorChords.curves_original factorChords.preparations factorChords.comparisons
  factorRadialPartitions factorRadialMatrices factorRadialRestrictions factorRadialMinima
  (factorChords.saved_matrices factorRadialPartitions factorRadial factorRadialMatrices
    (fun index => DependentVector.ofFn_get _ index))
  (factorChords.saved_restricted factorRadialPartitions factorRadial factorRadialMatrices factorRadialRestrictions
    (fun index => DependentVector.ofFn_get _ index) (fun index => DependentVector.ofFn_get _ index))
  (factorChords.saved_minimum factorRadialPartitions factorRadial factorRadialMinima
    (fun index => DependentVector.ofFn_get _ index))
  factorRadialPhysicals factorRadialProjected factorRadialPrograms
  (factorChords.saved_admitted factorRadialPartitions factorRadial factorRadialPhysicals
    (fun index => DependentVector.ofFn_get _ index) factorRadialPrograms
    (fun index => DependentVector.ofFn_get _ index))
  (factorChords.saved_path (factorChords.points 0) (factorChords.points (Fin.last factorChords.word.length))
    rfl rfl factorChords.positions rfl)
  factorRadialOccurrences factorRadialOccurrencesOriginal factorRadialGeometric rfl
  factorWhole.traversal.initial.direction factorWhole.traversal.terminal.direction
  factorFirstObservation.initial factorLastObservation.initial
  (factorChords.first_nonzero factorWhole rfl _ rfl factorInitialDefined)
  (factorChords.last_nonzero factorWhole rfl _ rfl factorTerminalDefined)
  (factorChords.first_phase factorWhole rfl _ rfl factorInitialDefined)
  (factorChords.last_phase factorWhole rfl _ rfl factorTerminalDefined)
  factorFirstObservation.raw factorLastObservation.raw factorPeriodFold
  factorFirstObservation.fold factorLastObservation.fold
  factorFirstObservation.raw_geometric factorLastObservation.raw_geometric rfl
  factorFirstObservation.fold_eq factorLastObservation.fold_eq
  (fun occurrence => (factorRadialHeads.get occurrence.1) occurrence.2)
  (fun occurrence => factorRadialHeadOriginal occurrence.1 occurrence.2)
  factorQuarterHeads (fun entry => vectorOfFn_apply _ entry)
  factorFirstObservation.head factorLastObservation.head factorFirstObservation.head_eq
  factorLastObservation.head_eq factorRadialOutput factorRadialOutputOriginal
  factorFirstObservation.raw_output factorLastObservation.raw_output rfl

/-- The canonical reading uses the independently scanned original factor's crossing count. -/
private def factorCanonicalScanOutput := CoherentNamed.add
  (subtractName factorLastObservation.fold.1 factorFirstObservation.fold.1)
  (CoherentNamed.mul (CoherentNamed.Coherence.exact (factorWhole.traversal.crossings : Canonical))
    factorPeriodFold.1)

/-- Adopt the original controller using the genuine cover and factor scan. -/
private def factorCanonicalScanner : Equivalence.NamedEquivalent factorRadialOutput.name
    factorCanonicalScanOutput.name :=
  factorChords.output_equivalent_ofPrefixComparison
    (whole := factorWhole) (intervalOriginal := rfl) (coverOriginal := rfl) (domain := factorLeafDefined)
    (firstPoint := factorChords.points 0) (lastPoint := factorChords.points (Fin.last factorChords.word.length))
    (firstPointOriginal := rfl) (lastPointOriginal := rfl)
    (firstDefined := factorInitialDefined) (lastDefined := factorTerminalDefined)
    (partitions := factorRadialPartitions) (radial := factorRadial) (matrices := factorRadialMatrices)
    (restricted := factorRadialRestrictions) (minimum := factorRadialMinima)
    (matrixOriginal := fun index => DependentVector.ofFn_get _ index)
    (restrictedOriginal := fun index => DependentVector.ofFn_get _ index)
    (minimumOriginal := fun index => DependentVector.ofFn_get _ index)
    (physicalRows := factorRadialPhysicals) (physicalOriginal := fun index => DependentVector.ofFn_get _ index)
    (projectedRows := factorRadialProjected) (programs := factorRadialPrograms)
    (programsOriginal := fun index => DependentVector.ofFn_get _ index)
    (word := factorChords.positions) (wordOriginal := rfl)
    (canonical := factorCanonical) (period := factorCanonical.periodProgram) (periodOriginal := rfl)
    (occurrences := factorRadialOccurrences) (occurrencesOriginal := factorRadialOccurrencesOriginal)
    (geometric := factorRadialGeometric) (geometricOriginal := rfl)
    (initial := factorFirstObservation.initial) (terminal := factorLastObservation.initial)
    (firstRaw := factorFirstObservation.raw) (lastRaw := factorLastObservation.raw) (periodFold := factorPeriodFold)
    (firstFold := factorFirstObservation.fold) (lastFold := factorLastObservation.fold)
    (firstRawOriginal := factorFirstObservation.raw_geometric)
    (lastRawOriginal := factorLastObservation.raw_geometric) (periodGeometricOriginal := rfl)
    (firstFoldOriginal := factorFirstObservation.fold_eq) (lastFoldOriginal := factorLastObservation.fold_eq)
    (heads := fun occurrence => (factorRadialHeads.get occurrence.1) occurrence.2)
    (headsOriginal := fun occurrence => factorRadialHeadOriginal occurrence.1 occurrence.2)
    (quarters := factorQuarterHeads) (quartersOriginal := fun entry => vectorOfFn_apply _ entry)
    (initialOutput := factorFirstObservation.head) (terminalOutput := factorLastObservation.head)
    (sourceOutput := factorRadialOutput) (initialOutputOriginal := factorFirstObservation.head_eq)
    (terminalOutputOriginal := factorLastObservation.head_eq) (sourceOutputOriginal := factorRadialOutputOriginal)
    (firstRawOutput := factorFirstObservation.raw_output) (lastRawOutput := factorLastObservation.raw_output)
    (periodOutputOriginal := rfl) (controller := factorCanonicalController) (controllerOriginal := rfl)

/-- An ordinary consumer retains the complete scanner factory value required by radius reading. -/
example : factorCanonicalScanner = Eq.mp
    (congrArg (fun target : CoherentNamed => Equivalence.NamedEquivalent factorRadialOutput.name target.name)
      (show factorCanonicalScanOutput = CoherentNamed.add
        (subtractName factorLastObservation.fold.1 factorFirstObservation.fold.1)
        (CoherentNamed.mul (CoherentNamed.Coherence.exact (factorWhole.traversal.crossings : Canonical))
          factorPeriodFold.1) from rfl).symm)
  (factorChords.output_equivalent_ofPrefixComparison
    (whole := factorWhole) (intervalOriginal := rfl) (coverOriginal := rfl) (domain := factorLeafDefined)
    (firstPoint := factorChords.points 0) (lastPoint := factorChords.points (Fin.last factorChords.word.length))
    (firstPointOriginal := rfl) (lastPointOriginal := rfl)
    (firstDefined := factorInitialDefined) (lastDefined := factorTerminalDefined)
    (partitions := factorRadialPartitions) (radial := factorRadial) (matrices := factorRadialMatrices)
    (restricted := factorRadialRestrictions) (minimum := factorRadialMinima)
    (matrixOriginal := fun index => DependentVector.ofFn_get _ index)
    (restrictedOriginal := fun index => DependentVector.ofFn_get _ index)
    (minimumOriginal := fun index => DependentVector.ofFn_get _ index)
    (physicalRows := factorRadialPhysicals) (physicalOriginal := fun index => DependentVector.ofFn_get _ index)
    (projectedRows := factorRadialProjected) (programs := factorRadialPrograms)
    (programsOriginal := fun index => DependentVector.ofFn_get _ index)
    (word := factorChords.positions) (wordOriginal := rfl)
    (canonical := factorCanonical) (period := factorCanonical.periodProgram) (periodOriginal := rfl)
    (occurrences := factorRadialOccurrences) (occurrencesOriginal := factorRadialOccurrencesOriginal)
    (geometric := factorRadialGeometric) (geometricOriginal := rfl)
    (initial := factorFirstObservation.initial) (terminal := factorLastObservation.initial)
    (firstRaw := factorFirstObservation.raw) (lastRaw := factorLastObservation.raw) (periodFold := factorPeriodFold)
    (firstFold := factorFirstObservation.fold) (lastFold := factorLastObservation.fold)
    (firstRawOriginal := factorFirstObservation.raw_geometric)
    (lastRawOriginal := factorLastObservation.raw_geometric) (periodGeometricOriginal := rfl)
    (firstFoldOriginal := factorFirstObservation.fold_eq) (lastFoldOriginal := factorLastObservation.fold_eq)
    (heads := fun occurrence => (factorRadialHeads.get occurrence.1) occurrence.2)
    (headsOriginal := fun occurrence => factorRadialHeadOriginal occurrence.1 occurrence.2)
    (quarters := factorQuarterHeads) (quartersOriginal := fun entry => vectorOfFn_apply _ entry)
    (initialOutput := factorFirstObservation.head) (terminalOutput := factorLastObservation.head)
    (sourceOutput := factorRadialOutput) (initialOutputOriginal := factorFirstObservation.head_eq)
    (terminalOutputOriginal := factorLastObservation.head_eq) (sourceOutputOriginal := factorRadialOutputOriginal)
    (firstRawOutput := factorFirstObservation.raw_output) (lastRawOutput := factorLastObservation.raw_output)
    (periodOutputOriginal := rfl) (controller := factorCanonicalController) (controllerOriginal := rfl)) := rfl

/-- The original integral's imaginary projection has the same factor-scan endpoint and canonical-period reading. -/
private def factorProjectedReading : Endpoint.Reading (PeriodMatrix.geometricNamed factorProjected)
    factorFirstObservation.fold.1 factorLastObservation.fold.1 factorPeriodFold.1 factorWhole.traversal.crossings :=
  factorSourceRadialMeaning.trans factorCanonicalReading

/-- The quadratic chord floor at parameter one is the retained original chord minimum. -/
private theorem secondChordFloorOne (index : Fin secondLeaves.length) :
    min 1 (1 : Rational) * secondChords.minima index = secondChords.minima index := by
  rw [show min 1 (1 : Rational) = 1 by decide, Rat.Fraction.Field.one_mul]

/-- The quadratic chord ceiling at parameter one is the original endpoint norm ceiling. -/
private theorem secondChordCeilingOne (index : Fin secondLeaves.length) :
    secondChordCeiling index = (secondChords.first index).normSq + (secondChords.last index).normSq := by
  change (secondChords.first index).re * (secondChords.first index).re +
      1 * (secondChords.first index).im * (secondChords.first index).im +
      ((secondChords.last index).re * (secondChords.last index).re +
        1 * (secondChords.last index).im * (secondChords.last index).im) =
    ((secondChords.first index).re * (secondChords.first index).re +
      (secondChords.first index).im * (secondChords.first index).im) +
      ((secondChords.last index).re * (secondChords.last index).re +
        (secondChords.last index).im * (secondChords.last index).im)
  ring1

/-- The stored chord block uses the same unweighted original chord minimum. -/
private theorem secondChordBlockOne (index : Fin secondLeaves.length) :
    (secondChordSources.get index).block =
      Contraction.block (secondChords.minima index) (secondChordCeiling index) := by
  rw [(secondChordSources.get index).block_original, secondChordFloorOne]

/-- Read the original radial matrices from the same retained cell banks. -/
private def secondRadialMatrices := DependentVector.ofFn (fun index : Fin secondLeaves.length =>
  CellPrograms.matrices (secondRadial.get index))

/-- Read the original affine matrix restrictions from the same retained cell banks. -/
private def secondRadialRestrictions := DependentVector.ofFn (fun index : Fin secondLeaves.length =>
  CellPrograms.restrictions (secondRadial.get index))

/-- Read the original radial floors from the same retained cell banks. -/
private def secondRadialMinima := DependentVector.ofFn (fun index : Fin secondLeaves.length =>
  CellPrograms.minima (secondRadial.get index))

/-- The projected preparations keep each same radial bank and its retained matrix row. -/
private def secondRadialProjected := DependentVector.ofFn (fun index : Fin secondLeaves.length =>
  CellPrograms.projections (secondRadial.get index) (secondRadialMatrices.get index) (fun cell => by
    rw [show secondRadialMatrices.get index = CellPrograms.matrices (secondRadial.get index) from
      DependentVector.ofFn_get _ index]
    exact CellPrograms.matrices_get (secondRadial.get index) cell))

/-- The saved flattened radial inventory is the original bounded-cell producer's word. -/
private theorem secondRadialOccurrencesOriginal : secondRadialOccurrences =
    Primitive.wordCells (point := fun point : Canonical => point)
      (starts := secondChords.first) (finishes := secondChords.last) secondRadialPartitions secondChords.positions :=
  (Primitive.wordCells_eq (point := fun point : Canonical => point)
    (starts := secondChords.first) (finishes := secondChords.last) secondRadialPartitions secondChords.positions).symm

/-- Every saved radial physical preparation is the entry of its original cell bank. -/
private theorem secondRadialPhysicalOriginal (index : Fin secondLeaves.length)
    (cell : Fin (secondRadialPartitions.get index).count) :
    (secondRadialPhysicals.get index).get cell = CellPrograms.physical (secondRadial.get index) cell := by
  rw [show secondRadialPhysicals.get index = CellPrograms.physicals (secondRadial.get index) from
    DependentVector.ofFn_get _ index]
  exact CellPrograms.physicals_get (secondRadial.get index) cell

/-- Every saved radial program is the entry of its original cell bank. -/
private theorem secondRadialProgramOriginal (index : Fin secondLeaves.length)
    (cell : Fin (secondRadialPartitions.get index).count) :
    (secondRadialPrograms.get index) cell = CellPrograms.program (secondRadial.get index) cell := by
  rw [show secondRadialPrograms.get index = CellPrograms.programs (secondRadial.get index) from
    DependentVector.ofFn_get _ index]
  exact CellPrograms.programs_get (secondRadial.get index) cell

/-- The chord program column is the chord side of the original paired programs. -/
private theorem secondChordProgramOriginal (index : Fin secondLeaves.length) :
    secondChordPrograms index = (secondSlopePrograms index) 1 :=
  (secondSlopeProgramsOriginal index 1).symm

/-- The original paired chord factory admits the retained chord programs. -/
private theorem secondCanonicalChordAdmitted (index : Fin secondLeaves.length) :
    (secondChordPrograms index).Admits ((secondChords.preparations.get index).turningCoefficient 1) :=
  Turning.Prepared.canonicalChordAdmissions
        (curves := secondChords.pairedCurves) (intervals := secondChords.pairedIntervals)
        (preparations := secondChords.pairedPreparations)
        (cells := secondChords.cell) (firstPoints := secondChords.first) (lastPoints := secondChords.last)
        (firstPoints_original := secondChords.first_point) (lastPoints_original := secondChords.last_point)
        (defined := secondLeafDefined) (chords_original := secondChords.curves_original)
        (programs := fun index side => (secondSlopePrograms index) side)
        (chords := fun index => secondChords.preparations.get index)
        (chordPivots := secondChords.pivots) (chordPivotsOriginal := secondChords.pivots_source)
        (chordMinimum := secondChords.minima) (chordCeiling := secondChordCeiling)
        (chordMinimumOriginal := secondChords.minima_source)
        (chordCeilingOriginal := fun index => secondChords.unitQuadraticSource_ceiling index
          (secondChordCeiling index) rfl)
        (chordExpressions := secondChordExpression) (chordExpressionsOriginal := fun _ => rfl)
        (chordNumeratorBound := secondChordNumerator) (chordNumeratorBoundOriginal := fun _ => rfl)
        (chordReciprocal := secondChordReciprocal) (chordReciprocalOriginal := fun _ => rfl)
        (chordScaled := fun index => Rational.Basic.scale (secondChordReciprocal index)
          (secondChordExpression index).numerator)
        (chordResidual := fun index => Rational.Reciprocal.residual (secondChordExpression index).denominator
          (secondChordReciprocal index)) (chordScaledOriginal := fun _ => rfl)
        (chordResidualOriginal := fun _ => rfl) (chordBlock := secondChordBlock)
        (chordBlockOriginal := by
          intro index
          change Contraction.block (min 1 (1 : Rational) * secondChords.minima index) _ = _
          rw [min_self, Rat.Fraction.Field.one_mul])
        (chordConstructorOriginal := secondSlopeChordFactoryOriginal)
        (point := fun point : Canonical => point) (starts := secondChords.first) (finishes := secondChords.last)
        (pointFirstOriginal := fun _ => rfl) (pointLastOriginal := fun _ => rfl)
        (radialCurves := secondChords.curves) (radialCurvesOriginal := secondChords.curves_original)
        (radialWhole := secondChords.preparations) (chordPrograms := secondChordPrograms)
        (chordProgramsOriginal := secondChordProgramOriginal) index

/-- The original radial cell banks admit their retained programs. -/
private theorem secondCanonicalCellAdmitted (index : Fin secondLeaves.length)
    (cell : Fin (secondRadialPartitions.get index).count) :
    ((secondRadialPrograms.get index) cell).Admits
      (((secondRadialPhysicals.get index).get cell).turningCoefficient 1) :=
  Turning.Prepared.canonicalCellAdmissions (point := fun point : Canonical => point) (starts := secondChords.first)
    (finishes := secondChords.last) (radialCurves := secondChords.curves)
    (radialPartitions := secondRadialPartitions)
        (radialBanks := secondRadial) (radialPhysical := secondRadialPhysicals)
        (radialPhysicalOriginal := secondRadialPhysicalOriginal) (radialPrograms := secondRadialPrograms)
        (radialProgramsOriginal := secondRadialProgramOriginal) index cell

/-- The saved chord output is the fold of the same original chord program column. -/
private theorem secondCanonicalChordOutputOriginal :
    secondChordOutput = RefinementProgram.outputSum (secondChords.positions.map secondChordPrograms) :=
  Turning.Prepared.canonicalChordOutputOriginal (chordPrograms := secondChordPrograms)
        (chordProgramsOriginal := secondChordProgramOriginal) (word := secondChords.positions)
        (chordOutput := secondChordOutput)
        (chordOutputOriginal := secondChordOutputOriginal.trans
          (congrArg RefinementProgram.outputSum secondSlopeChordProgramWord.symm))

/-- The retained radial comparison is the original canonical-admission factory result.

The factory consumes the original paired sources, chords, radial cell banks,
ordered observations and complete output and geometric folds.
-/
private theorem secondRadialComparisonFactoryOriginal : secondRadialComparison =
    Turning.Prepared.partition_word_compare secondChords.curves
      (fun index => Line.Radial.cuts (secondChords.first index) (secondChords.last index))
      secondRadialPartitions (fun index cell => Line.Radial.cellAt (secondRadialPartitions.get index) cell)
      (fun _ _ => rfl) secondChords.preparations secondRadialPhysicals secondChordPrograms secondRadialPrograms 1
      secondCanonicalChordAdmitted secondCanonicalCellAdmitted
      secondRadialRows secondRadialRowsOriginal secondChords.positions secondRadialOccurrences
      (secondRadialOccurrencesOriginal.trans (Primitive.wordCells_eq _ _))
      secondChordHeads secondChordHeadOriginal secondRadialHeads secondRadialHeadOriginal
      secondChordOutput secondRadialOutput secondChordGeometric secondRadialGeometric
      secondCanonicalChordOutputOriginal secondRadialOutputOriginal rfl rfl := rfl

/-- An ordinary consumer can request the comparison with the original canonical factories. -/
example : secondRadialComparison =
    Turning.Prepared.partition_word_compare secondChords.curves
      (fun index => Line.Radial.cuts (secondChords.first index) (secondChords.last index))
      secondRadialPartitions (fun index cell => Line.Radial.cellAt (secondRadialPartitions.get index) cell)
      (fun _ _ => rfl) secondChords.preparations secondRadialPhysicals secondChordPrograms secondRadialPrograms 1
      (Turning.Prepared.canonicalChordAdmissions
        (curves := secondChords.pairedCurves) (intervals := secondChords.pairedIntervals)
        (preparations := secondChords.pairedPreparations)
        (cells := secondChords.cell) (firstPoints := secondChords.first) (lastPoints := secondChords.last)
        (firstPoints_original := secondChords.first_point) (lastPoints_original := secondChords.last_point)
        (defined := secondLeafDefined) (chords_original := secondChords.curves_original)
        (programs := fun index side => (secondSlopePrograms index) side)
        (chords := fun index => secondChords.preparations.get index)
        (chordPivots := secondChords.pivots) (chordPivotsOriginal := secondChords.pivots_source)
        (chordMinimum := secondChords.minima) (chordCeiling := secondChordCeiling)
        (chordMinimumOriginal := secondChords.minima_source)
        (chordCeilingOriginal := fun index => secondChords.unitQuadraticSource_ceiling index
          (secondChordCeiling index) rfl)
        (chordExpressions := secondChordExpression) (chordExpressionsOriginal := fun _ => rfl)
        (chordNumeratorBound := secondChordNumerator) (chordNumeratorBoundOriginal := fun _ => rfl)
        (chordReciprocal := secondChordReciprocal) (chordReciprocalOriginal := fun _ => rfl)
        (chordScaled := fun index => Rational.Basic.scale (secondChordReciprocal index)
          (secondChordExpression index).numerator)
        (chordResidual := fun index => Rational.Reciprocal.residual (secondChordExpression index).denominator
          (secondChordReciprocal index)) (chordScaledOriginal := fun _ => rfl)
        (chordResidualOriginal := fun _ => rfl) (chordBlock := secondChordBlock)
        (chordBlockOriginal := by
          intro index
          change Contraction.block (min 1 (1 : Rational) * secondChords.minima index) _ = _
          rw [min_self, Rat.Fraction.Field.one_mul])
        (chordConstructorOriginal := secondSlopeChordFactoryOriginal)
        (point := fun point : Canonical => point) (starts := secondChords.first) (finishes := secondChords.last)
        (pointFirstOriginal := fun _ => rfl) (pointLastOriginal := fun _ => rfl)
        (radialCurves := secondChords.curves) (radialCurvesOriginal := secondChords.curves_original)
        (radialWhole := secondChords.preparations) (chordPrograms := secondChordPrograms)
        (chordProgramsOriginal := secondChordProgramOriginal))
      (Turning.Prepared.canonicalCellAdmissions (point := fun point : Canonical => point) (starts := secondChords.first)
    (finishes := secondChords.last) (radialCurves := secondChords.curves)
    (radialPartitions := secondRadialPartitions)
        (radialBanks := secondRadial) (radialPhysical := secondRadialPhysicals)
        (radialPhysicalOriginal := secondRadialPhysicalOriginal) (radialPrograms := secondRadialPrograms)
        (radialProgramsOriginal := secondRadialProgramOriginal))
      secondRadialRows secondRadialRowsOriginal secondChords.positions secondRadialOccurrences
      (secondRadialOccurrencesOriginal.trans (Primitive.wordCells_eq _ _))
      secondChordHeads secondChordHeadOriginal secondRadialHeads secondRadialHeadOriginal
      secondChordOutput secondRadialOutput secondChordGeometric secondRadialGeometric
      (Turning.Prepared.canonicalChordOutputOriginal (chordPrograms := secondChordPrograms)
        (chordProgramsOriginal := secondChordProgramOriginal) (word := secondChords.positions)
        (chordOutput := secondChordOutput)
        (chordOutputOriginal := secondChordOutputOriginal.trans
          (congrArg RefinementProgram.outputSum secondSlopeChordProgramWord.symm)))
      secondRadialOutputOriginal rfl rfl :=
  secondRadialComparisonFactoryOriginal

/-- The same retained chord scans read the independent original factor scan's actual crossing count. -/
private theorem secondChordCount : Primitive.wordCrossings secondChords.comparisons secondChords.positions =
    secondWhole.traversal.crossings :=
  secondChords.canonical_count secondWhole rfl rfl secondLeafDefined

/-- View the same retained shared chord cuts at the original leaf-count index. -/
private def secondCuts (index : Fin (secondLeaves.length + 1)) : Canonical :=
  secondChords.points ⟨index.val, by rw [secondChords.word_length]; exact index.isLt⟩

/-- Every original chord starts at its same retained shared cut. -/
private theorem secondCutFirst (index : Fin secondLeaves.length) :
    secondChords.first index = secondCuts index.castSucc :=
  (secondChords.first_original index).trans (congrArg secondChords.points (Fin.ext (secondChords.starts_val index)))

/-- Every original chord finishes at the next retained shared cut. -/
private theorem secondCutLast (index : Fin secondLeaves.length) :
    secondChords.last index = secondCuts index.succ :=
  (secondChords.last_original index).trans (congrArg secondChords.points (Fin.ext (secondChords.finishes_val index)))

/-- The original ordered chord word follows its own shared physical cuts. -/
private theorem secondChordPath : PathBoundary.PathEndpoints secondChords.first secondChords.last
    secondChords.positions (secondCuts 0) (secondCuts (Fin.last secondLeaves.length)) := by
  rw [secondChords.positions_original]
  exact PathBoundary.pathEndpoints_consecutive secondLeaves.length secondCuts secondChords.first
    secondChords.last secondCutFirst secondCutLast

/-- The first shared cut is the original factor scan's physical initial point. -/
private theorem secondInitialCut : secondCuts 0 = curve.point secondWhole.interval.lower :=
  (secondChords.points_original _).trans (congrArg curve.point
    (Interval.Chain.endpoint_initial secondChords.chain))

/-- The last shared cut is the original factor scan's physical terminal point. -/
private theorem secondTerminalCut : secondCuts (Fin.last secondLeaves.length) =
    curve.point secondWhole.interval.upper := by
  have index : (⟨(Fin.last secondLeaves.length).val, by
      rw [secondChords.word_length]; exact (Fin.last secondLeaves.length).isLt⟩ :
      Fin (secondChords.word.length + 1)) = Fin.last secondChords.word.length :=
    Fin.ext secondChords.word_length.symm
  exact (congrArg secondChords.points index).trans ((secondChords.points_original _).trans (congrArg curve.point
    (Interval.Chain.endpoint_last secondChords.word secondWhole.interval.upper)))

/-- The original factor denominator is defined at its scan's initial parameter. -/
private theorem secondInitialDefined : curve.denominatorAt secondWhole.interval.lower ≠ 0 := by
  rw [secondWhole.start_eq, factorPrepared.edge_start]
  exact (factor_domain 0 (by decide) (by decide)).1

/-- The original factor denominator is defined at its scan's terminal parameter. -/
private theorem secondTerminalDefined : curve.denominatorAt secondWhole.interval.upper ≠ 0 := by
  rw [secondWhole.stop_eq, factorPrepared.edge_stop]
  exact (factor_domain 1 (by decide) (by decide)).1

/-- The initial scan direction is the normalization of its same physical initial cut. -/
private theorem secondInitialPhase : secondWhole.traversal.initial.direction.value =
    Turn.Direction.normalizedPair (⟨(secondCuts 0).re, (secondCuts 0).im⟩ : Algebra.Quadratic.Pair Rational 1) := by
  have original := congrArg Turn.Direction.value secondWhole.traversal.initial.direction_eq
  change Turn.Direction.normalizedPair _ = secondWhole.traversal.initial.direction.value at original
  have physical : factorPrepared.position 1 secondWhole.interval.lower =
      (⟨(secondCuts 0).re, (secondCuts 0).im⟩ : Algebra.Quadratic.Pair Rational 1) :=
    Algebra.Quadratic.Pair.ext (congrArg Canonical.re secondInitialCut).symm
      (congrArg Canonical.im secondInitialCut).symm
  exact original.symm.trans ((factorPrepared.normalized_sample 1 _ secondWhole.traversal.initial
    secondInitialDefined).trans (congrArg Turn.Direction.normalizedPair physical))

/-- The terminal scan direction is the normalization of its same physical terminal cut. -/
private theorem secondTerminalPhase : secondWhole.traversal.terminal.direction.value = Turn.Direction.normalizedPair
    (⟨(secondCuts (Fin.last secondLeaves.length)).re, (secondCuts (Fin.last secondLeaves.length)).im⟩ :
      Algebra.Quadratic.Pair Rational 1) := by
  have original := congrArg Turn.Direction.value secondWhole.traversal.terminal.direction_eq
  change Turn.Direction.normalizedPair _ = secondWhole.traversal.terminal.direction.value at original
  have physical : factorPrepared.position 1 secondWhole.interval.upper =
      (⟨(secondCuts (Fin.last secondLeaves.length)).re, (secondCuts (Fin.last secondLeaves.length)).im⟩ :
        Algebra.Quadratic.Pair Rational 1) :=
    Algebra.Quadratic.Pair.ext (congrArg Canonical.re secondTerminalCut).symm
      (congrArg Canonical.im secondTerminalCut).symm
  exact original.symm.trans ((factorPrepared.normalized_sample 1 _ secondWhole.traversal.terminal
    secondTerminalDefined).trans (congrArg Turn.Direction.normalizedPair physical))

/-- The original factor scan's initial physical cut is nonzero. -/
private theorem secondInitialCutNonzero :
    (⟨(secondCuts 0).re, (secondCuts 0).im⟩ : Algebra.Quadratic.Pair Rational 1) ≠ 0 := by
  have original : curve.point secondWhole.interval.lower ≠ 0 := by
    rw [secondWhole.start_eq, factorPrepared.edge_start]
    exact (factor_domain 0 (by decide) (by decide)).2
  intro zero
  apply original
  have real := congrArg Algebra.Quadratic.Pair.re zero
  have imaginary := congrArg Algebra.Quadratic.Pair.im zero
  change (secondCuts 0).re = 0 at real
  change (secondCuts 0).im = 0 at imaginary
  exact secondInitialCut.symm.trans (Gaussian.Basic.ext real imaginary)

/-- The original factor scan's terminal physical cut is nonzero. -/
private theorem secondTerminalCutNonzero :
    (⟨(secondCuts (Fin.last secondLeaves.length)).re, (secondCuts (Fin.last secondLeaves.length)).im⟩ :
      Algebra.Quadratic.Pair Rational 1) ≠ 0 := by
  have original : curve.point secondWhole.interval.upper ≠ 0 := by
    rw [secondWhole.stop_eq, factorPrepared.edge_stop]
    exact (factor_domain 1 (by decide) (by decide)).2
  intro zero
  apply original
  have real := congrArg Algebra.Quadratic.Pair.re zero
  have imaginary := congrArg Algebra.Quadratic.Pair.im zero
  change (secondCuts (Fin.last secondLeaves.length)).re = 0 at real
  change (secondCuts (Fin.last secondLeaves.length)).im = 0 at imaginary
  exact secondTerminalCut.symm.trans (Gaussian.Basic.ext real imaginary)

/-- Observe the second scan's own initial direction using the retained canonical period. -/
private def secondFirstObservation := Endpoint.Observation.prepare factorCanonical factorPeriodFold factorQuarterHeads
  (fun entry => vectorOfFn_apply _ entry) secondWhole.traversal.initial.direction

/-- Observe the second scan's own terminal direction using the retained canonical period. -/
private def secondLastObservation := Endpoint.Observation.prepare factorCanonical factorPeriodFold factorQuarterHeads
  (fun entry => vectorOfFn_apply _ entry) secondWhole.traversal.terminal.direction

/-- Adopt the already retained radial columns without rebuilding their cells or tables. -/
private def secondRadialTables : CellPrograms.Tables secondRadial := CellPrograms.Tables.ofCaches secondRadial
  ⟨secondRadialMatrices, fun index => DependentVector.ofFn_get _ index⟩
  ⟨secondRadialRestrictions, fun index => DependentVector.ofFn_get _ index⟩
  ⟨secondRadialMinima, fun index => DependentVector.ofFn_get _ index⟩
  ⟨secondRadialPhysicals, fun index => DependentVector.ofFn_get _ index⟩
  ⟨secondRadialProjected, fun index => DependentVector.ofFn_get _ index⟩
  ⟨secondRadialPrograms, fun index => DependentVector.ofFn_get _ index⟩

/-- Each radial program row is the same original table-adopted row. -/
private theorem secondRadialProgramsTables (index : Fin secondLeaves.length) :
    secondRadialPrograms.get index = (CellPrograms.Tables.programs secondRadial secondRadialTables).get index :=
  (DependentVector.ofFn_get _ index).trans (CellPrograms.Tables.programs_original secondRadial secondRadialTables
    index).symm

/-- Each radial observation adopts the original cell program and its completed head. -/
private def secondRadialObservation (occurrence : (index : Fin secondLeaves.length) ×
    Fin (secondRadialPartitions.get index).count) :=
  let program := (secondRadialPrograms.get occurrence.1) occurrence.2
  let head := (secondRadialHeads.get occurrence.1) occurrence.2
  let geometric := program.geometric
  let compared := Program.Comparison.output_equivalent_geometric_ofObservations program head geometric
    (secondRadialHeadOriginal occurrence.1 occurrence.2) rfl
  RefinementProgram.Observation.ofCaches program head geometric (secondRadialHeadOriginal occurrence.1 occurrence.2)
    rfl compared rfl

/-- Each adopted observation retains its original radial head. -/
private theorem secondRadialObservationOutput (occurrence : (index : Fin secondLeaves.length) ×
    Fin (secondRadialPartitions.get index).count) :
    (secondRadialObservation occurrence).output = (secondRadialHeads.get occurrence.1) occurrence.2 := by
  dsimp only [secondRadialObservation]
  apply RefinementProgram.Observation.ofCaches_output

/-- The original radial output and geometric fold compare through those retained heads. -/
private def secondRadialCompared := RefinementProgram.outputSum_equivalent_geometricSum_ofObservations
  (fun occurrence : (index : Fin secondLeaves.length) × Fin (secondRadialPartitions.get index).count =>
    (secondRadialPrograms.get occurrence.1) occurrence.2)
  (fun occurrence : (index : Fin secondLeaves.length) × Fin (secondRadialPartitions.get index).count =>
    (secondRadialHeads.get occurrence.1) occurrence.2)
  (fun occurrence => secondRadialHeadOriginal occurrence.1 occurrence.2) secondRadialOccurrences
  secondRadialOutput secondRadialGeometric secondRadialOutputOriginal rfl

/-- The actual radial output is the fold of the same adopted observation heads. -/
private theorem secondRadialObservationOutputOriginal : secondRadialOutput = Sum.sumList
    (secondRadialOccurrences.map (fun occurrence => (secondRadialObservation occurrence).output)) := by
  change Sum.sumList (secondRadialOccurrences.map (fun occurrence =>
    (secondRadialHeads.get occurrence.1) occurrence.2)) = _
  apply congrArg Sum.sumList
  apply Data.List.Map.map_congr_left
  intro occurrence _
  exact (secondRadialObservationOutput occurrence).symm

/-- The actual radial geometric fold is the fold of those same adopted views. -/
private theorem secondRadialObservationGeometricOriginal : secondRadialGeometric = Sum.geometricList
    (secondRadialOccurrences.map (fun occurrence => (secondRadialObservation occurrence).geometric)) := by
  change RefinementProgram.geometricSum secondRadialWord = _
  rw [RefinementProgram.geometricSum_eq_geometricList]
  change Sum.geometricList ((secondRadialOccurrences.map
    (fun occurrence => (secondRadialPrograms.get occurrence.1) occurrence.2)).map
      (fun program => program.geometric)) = _
  rw [Data.List.Map.map_map]
  apply congrArg Sum.geometricList
  apply Data.List.Map.map_congr_left
  intro occurrence _
  exact (secondRadialObservation occurrence).geometric_original.symm

/-- The original radial observations retain the existing whole output and geometric fold. -/
private def secondRadialObservedFold : Sum.ObservedFold (fun occurrence => (secondRadialObservation occurrence).output)
    (fun occurrence => (secondRadialObservation occurrence).geometric) secondRadialOccurrences :=
  ⟨secondRadialOutput, secondRadialGeometric, secondRadialCompared, secondRadialObservationOutputOriginal,
    secondRadialObservationGeometricOriginal⟩

/-- The original factor chord/radial caches have their canonical endpoint reading at the same whole scan.

The original radial programs, completed observations, whole output and
canonical period are supplied directly to the existing reading factory.
The crossing index is derived from the retained chord and factor scans.
-/
private def secondCanonicalReading := secondChords.reading_ofObservations secondWhole rfl rfl secondWhole
  (by
    intro time inside
    exact (factor_domain time ((secondWhole.start_eq.trans factorPrepared.edge_start).symm.le.trans inside.1)
      (inside.2.trans (secondWhole.stop_eq.trans factorPrepared.edge_stop).le)).1)
  secondRadialPartitions secondRadial secondRadialTables secondRadialPrograms secondRadialProgramsTables
  secondRadialOccurrences secondRadialOccurrencesOriginal secondRadialObservation secondRadialObservedFold
  factorCanonical factorCanonical.periodProgram rfl factorPeriodFold rfl rfl secondFirstObservation
  secondLastObservation (factorEndpointCompared secondFirstObservation) (factorEndpointCompared secondLastObservation)
  factorPeriodCompared

/-- The original radial word has the canonical endpoint reading with its own chord-scan count. -/
private def secondCanonicalController := Primitive.word_output_equivalent_of_prefixes
  factorCanonical factorCanonical.periodProgram rfl
  (fun point : Canonical => point) secondChords.first secondChords.last secondChords.curves
  secondChords.curves_original secondChords.preparations secondChords.comparisons
  secondRadialPartitions secondRadialMatrices secondRadialRestrictions secondRadialMinima
  (secondChords.saved_matrices secondRadialPartitions secondRadial secondRadialMatrices
    (fun index => DependentVector.ofFn_get _ index))
  (secondChords.saved_restricted secondRadialPartitions secondRadial secondRadialMatrices secondRadialRestrictions
    (fun index => DependentVector.ofFn_get _ index) (fun index => DependentVector.ofFn_get _ index))
  (secondChords.saved_minimum secondRadialPartitions secondRadial secondRadialMinima
    (fun index => DependentVector.ofFn_get _ index))
  secondRadialPhysicals secondRadialProjected secondRadialPrograms
  (secondChords.saved_admitted secondRadialPartitions secondRadial secondRadialPhysicals
    (fun index => DependentVector.ofFn_get _ index) secondRadialPrograms
    (fun index => DependentVector.ofFn_get _ index))
  (secondChords.saved_path (secondChords.points 0) (secondChords.points (Fin.last secondChords.word.length))
    rfl rfl secondChords.positions rfl)
  secondRadialOccurrences secondRadialOccurrencesOriginal secondRadialGeometric rfl
  secondWhole.traversal.initial.direction secondWhole.traversal.terminal.direction
  secondFirstObservation.initial secondLastObservation.initial
  (secondChords.first_nonzero secondWhole rfl _ rfl secondInitialDefined)
  (secondChords.last_nonzero secondWhole rfl _ rfl secondTerminalDefined)
  (secondChords.first_phase secondWhole rfl _ rfl secondInitialDefined)
  (secondChords.last_phase secondWhole rfl _ rfl secondTerminalDefined)
  secondFirstObservation.raw secondLastObservation.raw factorPeriodFold
  secondFirstObservation.fold secondLastObservation.fold
  secondFirstObservation.raw_geometric secondLastObservation.raw_geometric rfl
  secondFirstObservation.fold_eq secondLastObservation.fold_eq
  (fun occurrence => (secondRadialHeads.get occurrence.1) occurrence.2)
  (fun occurrence => secondRadialHeadOriginal occurrence.1 occurrence.2)
  factorQuarterHeads (fun entry => vectorOfFn_apply _ entry)
  secondFirstObservation.head secondLastObservation.head secondFirstObservation.head_eq
  secondLastObservation.head_eq secondRadialOutput secondRadialOutputOriginal
  secondFirstObservation.raw_output secondLastObservation.raw_output rfl

/-- The canonical reading uses the independently scanned original factor's crossing count. -/
private def secondCanonicalScanOutput := CoherentNamed.add
  (subtractName secondLastObservation.fold.1 secondFirstObservation.fold.1)
  (CoherentNamed.mul (CoherentNamed.Coherence.exact (secondWhole.traversal.crossings : Canonical))
    factorPeriodFold.1)

/-- Adopt the original controller using the genuine cover and factor scan. -/
private def secondCanonicalScanner : Equivalence.NamedEquivalent secondRadialOutput.name
    secondCanonicalScanOutput.name :=
  secondChords.output_equivalent_ofPrefixComparison
    (whole := secondWhole) (intervalOriginal := rfl) (coverOriginal := rfl) (domain := secondLeafDefined)
    (firstPoint := secondChords.points 0) (lastPoint := secondChords.points (Fin.last secondChords.word.length))
    (firstPointOriginal := rfl) (lastPointOriginal := rfl)
    (firstDefined := secondInitialDefined) (lastDefined := secondTerminalDefined)
    (partitions := secondRadialPartitions) (radial := secondRadial) (matrices := secondRadialMatrices)
    (restricted := secondRadialRestrictions) (minimum := secondRadialMinima)
    (matrixOriginal := fun index => DependentVector.ofFn_get _ index)
    (restrictedOriginal := fun index => DependentVector.ofFn_get _ index)
    (minimumOriginal := fun index => DependentVector.ofFn_get _ index)
    (physicalRows := secondRadialPhysicals) (physicalOriginal := fun index => DependentVector.ofFn_get _ index)
    (projectedRows := secondRadialProjected) (programs := secondRadialPrograms)
    (programsOriginal := fun index => DependentVector.ofFn_get _ index)
    (word := secondChords.positions) (wordOriginal := rfl)
    (canonical := factorCanonical) (period := factorCanonical.periodProgram) (periodOriginal := rfl)
    (occurrences := secondRadialOccurrences) (occurrencesOriginal := secondRadialOccurrencesOriginal)
    (geometric := secondRadialGeometric) (geometricOriginal := rfl)
    (initial := secondFirstObservation.initial) (terminal := secondLastObservation.initial)
    (firstRaw := secondFirstObservation.raw) (lastRaw := secondLastObservation.raw) (periodFold := factorPeriodFold)
    (firstFold := secondFirstObservation.fold) (lastFold := secondLastObservation.fold)
    (firstRawOriginal := secondFirstObservation.raw_geometric)
    (lastRawOriginal := secondLastObservation.raw_geometric) (periodGeometricOriginal := rfl)
    (firstFoldOriginal := secondFirstObservation.fold_eq) (lastFoldOriginal := secondLastObservation.fold_eq)
    (heads := fun occurrence => (secondRadialHeads.get occurrence.1) occurrence.2)
    (headsOriginal := fun occurrence => secondRadialHeadOriginal occurrence.1 occurrence.2)
    (quarters := factorQuarterHeads) (quartersOriginal := fun entry => vectorOfFn_apply _ entry)
    (initialOutput := secondFirstObservation.head) (terminalOutput := secondLastObservation.head)
    (sourceOutput := secondRadialOutput) (initialOutputOriginal := secondFirstObservation.head_eq)
    (terminalOutputOriginal := secondLastObservation.head_eq) (sourceOutputOriginal := secondRadialOutputOriginal)
    (firstRawOutput := secondFirstObservation.raw_output) (lastRawOutput := secondLastObservation.raw_output)
    (periodOutputOriginal := rfl) (controller := secondCanonicalController) (controllerOriginal := rfl)

/-- An ordinary consumer retains the complete scanner factory value required by radius reading. -/
example : secondCanonicalScanner = Eq.mp
    (congrArg (fun target : CoherentNamed => Equivalence.NamedEquivalent secondRadialOutput.name target.name)
      (show secondCanonicalScanOutput = CoherentNamed.add
        (subtractName secondLastObservation.fold.1 secondFirstObservation.fold.1)
        (CoherentNamed.mul (CoherentNamed.Coherence.exact (secondWhole.traversal.crossings : Canonical))
          factorPeriodFold.1) from rfl).symm)
  (secondChords.output_equivalent_ofPrefixComparison
    (whole := secondWhole) (intervalOriginal := rfl) (coverOriginal := rfl) (domain := secondLeafDefined)
    (firstPoint := secondChords.points 0) (lastPoint := secondChords.points (Fin.last secondChords.word.length))
    (firstPointOriginal := rfl) (lastPointOriginal := rfl)
    (firstDefined := secondInitialDefined) (lastDefined := secondTerminalDefined)
    (partitions := secondRadialPartitions) (radial := secondRadial) (matrices := secondRadialMatrices)
    (restricted := secondRadialRestrictions) (minimum := secondRadialMinima)
    (matrixOriginal := fun index => DependentVector.ofFn_get _ index)
    (restrictedOriginal := fun index => DependentVector.ofFn_get _ index)
    (minimumOriginal := fun index => DependentVector.ofFn_get _ index)
    (physicalRows := secondRadialPhysicals) (physicalOriginal := fun index => DependentVector.ofFn_get _ index)
    (projectedRows := secondRadialProjected) (programs := secondRadialPrograms)
    (programsOriginal := fun index => DependentVector.ofFn_get _ index)
    (word := secondChords.positions) (wordOriginal := rfl)
    (canonical := factorCanonical) (period := factorCanonical.periodProgram) (periodOriginal := rfl)
    (occurrences := secondRadialOccurrences) (occurrencesOriginal := secondRadialOccurrencesOriginal)
    (geometric := secondRadialGeometric) (geometricOriginal := rfl)
    (initial := secondFirstObservation.initial) (terminal := secondLastObservation.initial)
    (firstRaw := secondFirstObservation.raw) (lastRaw := secondLastObservation.raw) (periodFold := factorPeriodFold)
    (firstFold := secondFirstObservation.fold) (lastFold := secondLastObservation.fold)
    (firstRawOriginal := secondFirstObservation.raw_geometric)
    (lastRawOriginal := secondLastObservation.raw_geometric) (periodGeometricOriginal := rfl)
    (firstFoldOriginal := secondFirstObservation.fold_eq) (lastFoldOriginal := secondLastObservation.fold_eq)
    (heads := fun occurrence => (secondRadialHeads.get occurrence.1) occurrence.2)
    (headsOriginal := fun occurrence => secondRadialHeadOriginal occurrence.1 occurrence.2)
    (quarters := factorQuarterHeads) (quartersOriginal := fun entry => vectorOfFn_apply _ entry)
    (initialOutput := secondFirstObservation.head) (terminalOutput := secondLastObservation.head)
    (sourceOutput := secondRadialOutput) (initialOutputOriginal := secondFirstObservation.head_eq)
    (terminalOutputOriginal := secondLastObservation.head_eq) (sourceOutputOriginal := secondRadialOutputOriginal)
    (firstRawOutput := secondFirstObservation.raw_output) (lastRawOutput := secondLastObservation.raw_output)
    (periodOutputOriginal := rfl) (controller := secondCanonicalController) (controllerOriginal := rfl)) := rfl

/-- The second projection reads the endpoints and crossing count of its own scan. -/
private def secondProjectedReading : Endpoint.Reading (PeriodMatrix.geometricNamed secondProjected)
    secondFirstObservation.fold.1 secondLastObservation.fold.1 factorPeriodFold.1 secondWhole.traversal.crossings :=
  secondSourceRadialMeaning.trans secondCanonicalReading

/-- The quadratic chord floor at parameter one is the retained original chord minimum. -/
private theorem squareChordFloorOne (index : Fin squareLeaves.length) :
    min 1 (1 : Rational) * squareChords.minima index = squareChords.minima index := by
  rw [show min 1 (1 : Rational) = 1 by decide, Rat.Fraction.Field.one_mul]

/-- The quadratic chord ceiling at parameter one is the original endpoint norm ceiling. -/
private theorem squareChordCeilingOne (index : Fin squareLeaves.length) :
    squareChordCeiling index = (squareChords.first index).normSq + (squareChords.last index).normSq := by
  change (squareChords.first index).re * (squareChords.first index).re +
      1 * (squareChords.first index).im * (squareChords.first index).im +
      ((squareChords.last index).re * (squareChords.last index).re +
        1 * (squareChords.last index).im * (squareChords.last index).im) =
    ((squareChords.first index).re * (squareChords.first index).re +
      (squareChords.first index).im * (squareChords.first index).im) +
      ((squareChords.last index).re * (squareChords.last index).re +
        (squareChords.last index).im * (squareChords.last index).im)
  ring1

/-- The stored chord block uses the same unweighted original chord minimum. -/
private theorem squareChordBlockOne (index : Fin squareLeaves.length) :
    (squareChordSources.get index).block =
      Contraction.block (squareChords.minima index) (squareChordCeiling index) := by
  rw [(squareChordSources.get index).block_original, squareChordFloorOne]

/-- Read the original radial matrices from the same retained cell banks. -/
private def squareRadialMatrices := DependentVector.ofFn (fun index : Fin squareLeaves.length =>
  CellPrograms.matrices (squareRadial.get index))

/-- Read the original affine matrix restrictions from the same retained cell banks. -/
private def squareRadialRestrictions := DependentVector.ofFn (fun index : Fin squareLeaves.length =>
  CellPrograms.restrictions (squareRadial.get index))

/-- Read the original radial floors from the same retained cell banks. -/
private def squareRadialMinima := DependentVector.ofFn (fun index : Fin squareLeaves.length =>
  CellPrograms.minima (squareRadial.get index))

/-- The projected preparations keep each same radial bank and its retained matrix row. -/
private def squareRadialProjected := DependentVector.ofFn (fun index : Fin squareLeaves.length =>
  CellPrograms.projections (squareRadial.get index) (squareRadialMatrices.get index) (fun cell => by
    rw [show squareRadialMatrices.get index = CellPrograms.matrices (squareRadial.get index) from
      DependentVector.ofFn_get _ index]
    exact CellPrograms.matrices_get (squareRadial.get index) cell))

/-- The saved flattened radial inventory is the original bounded-cell producer's word. -/
private theorem squareRadialOccurrencesOriginal : squareRadialOccurrences =
    Primitive.wordCells (point := fun point : Canonical => point)
      (starts := squareChords.first) (finishes := squareChords.last) squareRadialPartitions squareChords.positions :=
  (Primitive.wordCells_eq (point := fun point : Canonical => point)
    (starts := squareChords.first) (finishes := squareChords.last) squareRadialPartitions squareChords.positions).symm

/-- Every saved radial physical preparation is the entry of its original cell bank. -/
private theorem squareRadialPhysicalOriginal (index : Fin squareLeaves.length)
    (cell : Fin (squareRadialPartitions.get index).count) :
    (squareRadialPhysicals.get index).get cell = CellPrograms.physical (squareRadial.get index) cell := by
  rw [show squareRadialPhysicals.get index = CellPrograms.physicals (squareRadial.get index) from
    DependentVector.ofFn_get _ index]
  exact CellPrograms.physicals_get (squareRadial.get index) cell

/-- Every saved radial program is the entry of its original cell bank. -/
private theorem squareRadialProgramOriginal (index : Fin squareLeaves.length)
    (cell : Fin (squareRadialPartitions.get index).count) :
    (squareRadialPrograms.get index) cell = CellPrograms.program (squareRadial.get index) cell := by
  rw [show squareRadialPrograms.get index = CellPrograms.programs (squareRadial.get index) from
    DependentVector.ofFn_get _ index]
  exact CellPrograms.programs_get (squareRadial.get index) cell

/-- The chord program column is the chord side of the original paired programs. -/
private theorem squareChordProgramOriginal (index : Fin squareLeaves.length) :
    squareChordPrograms index = (squareSlopePrograms index) 1 :=
  (squareSlopeProgramsOriginal index 1).symm

/-- The original paired chord factory admits the retained chord programs. -/
private theorem squareCanonicalChordAdmitted (index : Fin squareLeaves.length) :
    (squareChordPrograms index).Admits ((squareChords.preparations.get index).turningCoefficient 1) :=
  Turning.Prepared.canonicalChordAdmissions
        (curves := squareChords.pairedCurves) (intervals := squareChords.pairedIntervals)
        (preparations := squareChords.pairedPreparations)
        (cells := squareChords.cell) (firstPoints := squareChords.first) (lastPoints := squareChords.last)
        (firstPoints_original := squareChords.first_point) (lastPoints_original := squareChords.last_point)
        (defined := squareLeafDefined) (chords_original := squareChords.curves_original)
        (programs := fun index side => (squareSlopePrograms index) side)
        (chords := fun index => squareChords.preparations.get index)
        (chordPivots := squareChords.pivots) (chordPivotsOriginal := squareChords.pivots_source)
        (chordMinimum := squareChords.minima) (chordCeiling := squareChordCeiling)
        (chordMinimumOriginal := squareChords.minima_source)
        (chordCeilingOriginal := fun index => squareChords.unitQuadraticSource_ceiling index
          (squareChordCeiling index) rfl)
        (chordExpressions := squareChordExpression) (chordExpressionsOriginal := fun _ => rfl)
        (chordNumeratorBound := squareChordNumerator) (chordNumeratorBoundOriginal := fun _ => rfl)
        (chordReciprocal := squareChordReciprocal) (chordReciprocalOriginal := fun _ => rfl)
        (chordScaled := fun index => Rational.Basic.scale (squareChordReciprocal index)
          (squareChordExpression index).numerator)
        (chordResidual := fun index => Rational.Reciprocal.residual (squareChordExpression index).denominator
          (squareChordReciprocal index)) (chordScaledOriginal := fun _ => rfl)
        (chordResidualOriginal := fun _ => rfl) (chordBlock := squareChordBlock)
        (chordBlockOriginal := by
          intro index
          change Contraction.block (min 1 (1 : Rational) * squareChords.minima index) _ = _
          rw [min_self, Rat.Fraction.Field.one_mul])
        (chordConstructorOriginal := squareSlopeChordFactoryOriginal)
        (point := fun point : Canonical => point) (starts := squareChords.first) (finishes := squareChords.last)
        (pointFirstOriginal := fun _ => rfl) (pointLastOriginal := fun _ => rfl)
        (radialCurves := squareChords.curves) (radialCurvesOriginal := squareChords.curves_original)
        (radialWhole := squareChords.preparations) (chordPrograms := squareChordPrograms)
        (chordProgramsOriginal := squareChordProgramOriginal) index

/-- The original radial cell banks admit their retained programs. -/
private theorem squareCanonicalCellAdmitted (index : Fin squareLeaves.length)
    (cell : Fin (squareRadialPartitions.get index).count) :
    ((squareRadialPrograms.get index) cell).Admits
      (((squareRadialPhysicals.get index).get cell).turningCoefficient 1) :=
  Turning.Prepared.canonicalCellAdmissions (point := fun point : Canonical => point) (starts := squareChords.first)
    (finishes := squareChords.last) (radialCurves := squareChords.curves)
    (radialPartitions := squareRadialPartitions)
        (radialBanks := squareRadial) (radialPhysical := squareRadialPhysicals)
        (radialPhysicalOriginal := squareRadialPhysicalOriginal) (radialPrograms := squareRadialPrograms)
        (radialProgramsOriginal := squareRadialProgramOriginal) index cell

/-- The saved chord output is the fold of the same original chord program column. -/
private theorem squareCanonicalChordOutputOriginal :
    squareChordOutput = RefinementProgram.outputSum (squareChords.positions.map squareChordPrograms) :=
  Turning.Prepared.canonicalChordOutputOriginal (chordPrograms := squareChordPrograms)
        (chordProgramsOriginal := squareChordProgramOriginal) (word := squareChords.positions)
        (chordOutput := squareChordOutput)
        (chordOutputOriginal := squareChordOutputOriginal.trans
          (congrArg RefinementProgram.outputSum squareSlopeChordProgramWord.symm))

/-- The retained radial comparison is the original canonical-admission factory result.

The factory consumes the original paired sources, chords, radial cell banks,
ordered observations and complete output and geometric folds.
-/
private theorem squareRadialComparisonFactoryOriginal : squareRadialComparison =
    Turning.Prepared.partition_word_compare squareChords.curves
      (fun index => Line.Radial.cuts (squareChords.first index) (squareChords.last index))
      squareRadialPartitions (fun index cell => Line.Radial.cellAt (squareRadialPartitions.get index) cell)
      (fun _ _ => rfl) squareChords.preparations squareRadialPhysicals squareChordPrograms squareRadialPrograms 1
      squareCanonicalChordAdmitted squareCanonicalCellAdmitted
      squareRadialRows squareRadialRowsOriginal squareChords.positions squareRadialOccurrences
      (squareRadialOccurrencesOriginal.trans (Primitive.wordCells_eq _ _))
      squareChordHeads squareChordHeadOriginal squareRadialHeads squareRadialHeadOriginal
      squareChordOutput squareRadialOutput squareChordGeometric squareRadialGeometric
      squareCanonicalChordOutputOriginal squareRadialOutputOriginal rfl rfl := rfl

/-- An ordinary consumer can request the comparison with the original canonical factories. -/
example : squareRadialComparison =
    Turning.Prepared.partition_word_compare squareChords.curves
      (fun index => Line.Radial.cuts (squareChords.first index) (squareChords.last index))
      squareRadialPartitions (fun index cell => Line.Radial.cellAt (squareRadialPartitions.get index) cell)
      (fun _ _ => rfl) squareChords.preparations squareRadialPhysicals squareChordPrograms squareRadialPrograms 1
      (Turning.Prepared.canonicalChordAdmissions
        (curves := squareChords.pairedCurves) (intervals := squareChords.pairedIntervals)
        (preparations := squareChords.pairedPreparations)
        (cells := squareChords.cell) (firstPoints := squareChords.first) (lastPoints := squareChords.last)
        (firstPoints_original := squareChords.first_point) (lastPoints_original := squareChords.last_point)
        (defined := squareLeafDefined) (chords_original := squareChords.curves_original)
        (programs := fun index side => (squareSlopePrograms index) side)
        (chords := fun index => squareChords.preparations.get index)
        (chordPivots := squareChords.pivots) (chordPivotsOriginal := squareChords.pivots_source)
        (chordMinimum := squareChords.minima) (chordCeiling := squareChordCeiling)
        (chordMinimumOriginal := squareChords.minima_source)
        (chordCeilingOriginal := fun index => squareChords.unitQuadraticSource_ceiling index
          (squareChordCeiling index) rfl)
        (chordExpressions := squareChordExpression) (chordExpressionsOriginal := fun _ => rfl)
        (chordNumeratorBound := squareChordNumerator) (chordNumeratorBoundOriginal := fun _ => rfl)
        (chordReciprocal := squareChordReciprocal) (chordReciprocalOriginal := fun _ => rfl)
        (chordScaled := fun index => Rational.Basic.scale (squareChordReciprocal index)
          (squareChordExpression index).numerator)
        (chordResidual := fun index => Rational.Reciprocal.residual (squareChordExpression index).denominator
          (squareChordReciprocal index)) (chordScaledOriginal := fun _ => rfl)
        (chordResidualOriginal := fun _ => rfl) (chordBlock := squareChordBlock)
        (chordBlockOriginal := by
          intro index
          change Contraction.block (min 1 (1 : Rational) * squareChords.minima index) _ = _
          rw [min_self, Rat.Fraction.Field.one_mul])
        (chordConstructorOriginal := squareSlopeChordFactoryOriginal)
        (point := fun point : Canonical => point) (starts := squareChords.first) (finishes := squareChords.last)
        (pointFirstOriginal := fun _ => rfl) (pointLastOriginal := fun _ => rfl)
        (radialCurves := squareChords.curves) (radialCurvesOriginal := squareChords.curves_original)
        (radialWhole := squareChords.preparations) (chordPrograms := squareChordPrograms)
        (chordProgramsOriginal := squareChordProgramOriginal))
      (Turning.Prepared.canonicalCellAdmissions (point := fun point : Canonical => point) (starts := squareChords.first)
    (finishes := squareChords.last) (radialCurves := squareChords.curves)
    (radialPartitions := squareRadialPartitions)
        (radialBanks := squareRadial) (radialPhysical := squareRadialPhysicals)
        (radialPhysicalOriginal := squareRadialPhysicalOriginal) (radialPrograms := squareRadialPrograms)
        (radialProgramsOriginal := squareRadialProgramOriginal))
      squareRadialRows squareRadialRowsOriginal squareChords.positions squareRadialOccurrences
      (squareRadialOccurrencesOriginal.trans (Primitive.wordCells_eq _ _))
      squareChordHeads squareChordHeadOriginal squareRadialHeads squareRadialHeadOriginal
      squareChordOutput squareRadialOutput squareChordGeometric squareRadialGeometric
      (Turning.Prepared.canonicalChordOutputOriginal (chordPrograms := squareChordPrograms)
        (chordProgramsOriginal := squareChordProgramOriginal) (word := squareChords.positions)
        (chordOutput := squareChordOutput)
        (chordOutputOriginal := squareChordOutputOriginal.trans
          (congrArg RefinementProgram.outputSum squareSlopeChordProgramWord.symm)))
      squareRadialOutputOriginal rfl rfl :=
  squareRadialComparisonFactoryOriginal

/-- The same retained chord scans read the independent original factor scan's actual crossing count. -/
private theorem squareChordCount : Primitive.wordCrossings squareChords.comparisons squareChords.positions =
    squareWhole.traversal.crossings :=
  squareChords.canonical_count squareWhole rfl rfl squareLeafDefined

/-- View the same retained shared chord cuts at the original leaf-count index. -/
private def squareCuts (index : Fin (squareLeaves.length + 1)) : Canonical :=
  squareChords.points ⟨index.val, by rw [squareChords.word_length]; exact index.isLt⟩

/-- Every original chord starts at its same retained shared cut. -/
private theorem squareCutFirst (index : Fin squareLeaves.length) :
    squareChords.first index = squareCuts index.castSucc :=
  (squareChords.first_original index).trans (congrArg squareChords.points (Fin.ext (squareChords.starts_val index)))

/-- Every original chord finishes at the next retained shared cut. -/
private theorem squareCutLast (index : Fin squareLeaves.length) :
    squareChords.last index = squareCuts index.succ :=
  (squareChords.last_original index).trans (congrArg squareChords.points (Fin.ext (squareChords.finishes_val index)))

/-- The original ordered chord word follows its own shared physical cuts. -/
private theorem squareChordPath : PathBoundary.PathEndpoints squareChords.first squareChords.last
    squareChords.positions (squareCuts 0) (squareCuts (Fin.last squareLeaves.length)) := by
  rw [squareChords.positions_original]
  exact PathBoundary.pathEndpoints_consecutive squareLeaves.length squareCuts squareChords.first
    squareChords.last squareCutFirst squareCutLast

/-- The first shared cut is the original factor scan's physical initial point. -/
private theorem squareInitialCut : squareCuts 0 = square.point squareWhole.interval.lower :=
  (squareChords.points_original _).trans (congrArg square.point
    (Interval.Chain.endpoint_initial squareChords.chain))

/-- The last shared cut is the original factor scan's physical terminal point. -/
private theorem squareTerminalCut : squareCuts (Fin.last squareLeaves.length) =
    square.point squareWhole.interval.upper := by
  have index : (⟨(Fin.last squareLeaves.length).val, by
      rw [squareChords.word_length]; exact (Fin.last squareLeaves.length).isLt⟩ :
      Fin (squareChords.word.length + 1)) = Fin.last squareChords.word.length :=
    Fin.ext squareChords.word_length.symm
  exact (congrArg squareChords.points index).trans ((squareChords.points_original _).trans (congrArg square.point
    (Interval.Chain.endpoint_last squareChords.word squareWhole.interval.upper)))

/-- The original factor denominator is defined at its scan's initial parameter. -/
private theorem squareInitialDefined : square.denominatorAt squareWhole.interval.lower ≠ 0 := by
  rw [squareWhole.start_eq, squarePrepared.edge_start]
  exact (square_domain 0 (by decide) (by decide)).1

/-- The original factor denominator is defined at its scan's terminal parameter. -/
private theorem squareTerminalDefined : square.denominatorAt squareWhole.interval.upper ≠ 0 := by
  rw [squareWhole.stop_eq, squarePrepared.edge_stop]
  exact (square_domain 1 (by decide) (by decide)).1

/-- The initial scan direction is the normalization of its same physical initial cut. -/
private theorem squareInitialPhase : squareWhole.traversal.initial.direction.value =
    Turn.Direction.normalizedPair (⟨(squareCuts 0).re, (squareCuts 0).im⟩ : Algebra.Quadratic.Pair Rational 1) := by
  have original := congrArg Turn.Direction.value squareWhole.traversal.initial.direction_eq
  change Turn.Direction.normalizedPair _ = squareWhole.traversal.initial.direction.value at original
  have physical : squarePrepared.position 1 squareWhole.interval.lower =
      (⟨(squareCuts 0).re, (squareCuts 0).im⟩ : Algebra.Quadratic.Pair Rational 1) :=
    Algebra.Quadratic.Pair.ext (congrArg Canonical.re squareInitialCut).symm
      (congrArg Canonical.im squareInitialCut).symm
  exact original.symm.trans ((squarePrepared.normalized_sample 1 _ squareWhole.traversal.initial
    squareInitialDefined).trans (congrArg Turn.Direction.normalizedPair physical))

/-- The terminal scan direction is the normalization of its same physical terminal cut. -/
private theorem squareTerminalPhase : squareWhole.traversal.terminal.direction.value = Turn.Direction.normalizedPair
    (⟨(squareCuts (Fin.last squareLeaves.length)).re, (squareCuts (Fin.last squareLeaves.length)).im⟩ :
      Algebra.Quadratic.Pair Rational 1) := by
  have original := congrArg Turn.Direction.value squareWhole.traversal.terminal.direction_eq
  change Turn.Direction.normalizedPair _ = squareWhole.traversal.terminal.direction.value at original
  have physical : squarePrepared.position 1 squareWhole.interval.upper =
      (⟨(squareCuts (Fin.last squareLeaves.length)).re, (squareCuts (Fin.last squareLeaves.length)).im⟩ :
        Algebra.Quadratic.Pair Rational 1) :=
    Algebra.Quadratic.Pair.ext (congrArg Canonical.re squareTerminalCut).symm
      (congrArg Canonical.im squareTerminalCut).symm
  exact original.symm.trans ((squarePrepared.normalized_sample 1 _ squareWhole.traversal.terminal
    squareTerminalDefined).trans (congrArg Turn.Direction.normalizedPair physical))

/-- The original factor scan's initial physical cut is nonzero. -/
private theorem squareInitialCutNonzero :
    (⟨(squareCuts 0).re, (squareCuts 0).im⟩ : Algebra.Quadratic.Pair Rational 1) ≠ 0 := by
  have original : square.point squareWhole.interval.lower ≠ 0 := by
    rw [squareWhole.start_eq, squarePrepared.edge_start]
    exact (square_domain 0 (by decide) (by decide)).2
  intro zero
  apply original
  have real := congrArg Algebra.Quadratic.Pair.re zero
  have imaginary := congrArg Algebra.Quadratic.Pair.im zero
  change (squareCuts 0).re = 0 at real
  change (squareCuts 0).im = 0 at imaginary
  exact squareInitialCut.symm.trans (Gaussian.Basic.ext real imaginary)

/-- The original factor scan's terminal physical cut is nonzero. -/
private theorem squareTerminalCutNonzero :
    (⟨(squareCuts (Fin.last squareLeaves.length)).re, (squareCuts (Fin.last squareLeaves.length)).im⟩ :
      Algebra.Quadratic.Pair Rational 1) ≠ 0 := by
  have original : square.point squareWhole.interval.upper ≠ 0 := by
    rw [squareWhole.stop_eq, squarePrepared.edge_stop]
    exact (square_domain 1 (by decide) (by decide)).2
  intro zero
  apply original
  have real := congrArg Algebra.Quadratic.Pair.re zero
  have imaginary := congrArg Algebra.Quadratic.Pair.im zero
  change (squareCuts (Fin.last squareLeaves.length)).re = 0 at real
  change (squareCuts (Fin.last squareLeaves.length)).im = 0 at imaginary
  exact squareTerminalCut.symm.trans (Gaussian.Basic.ext real imaginary)

/-- Observe the square scan's own initial direction using the retained canonical period. -/
private def squareFirstObservation := Endpoint.Observation.prepare factorCanonical factorPeriodFold factorQuarterHeads
  (fun entry => vectorOfFn_apply _ entry) squareWhole.traversal.initial.direction

/-- Observe the square scan's own terminal direction using the retained canonical period. -/
private def squareLastObservation := Endpoint.Observation.prepare factorCanonical factorPeriodFold factorQuarterHeads
  (fun entry => vectorOfFn_apply _ entry) squareWhole.traversal.terminal.direction

/-- Adopt the already retained radial columns without rebuilding their cells or tables. -/
private def squareRadialTables : CellPrograms.Tables squareRadial := CellPrograms.Tables.ofCaches squareRadial
  ⟨squareRadialMatrices, fun index => DependentVector.ofFn_get _ index⟩
  ⟨squareRadialRestrictions, fun index => DependentVector.ofFn_get _ index⟩
  ⟨squareRadialMinima, fun index => DependentVector.ofFn_get _ index⟩
  ⟨squareRadialPhysicals, fun index => DependentVector.ofFn_get _ index⟩
  ⟨squareRadialProjected, fun index => DependentVector.ofFn_get _ index⟩
  ⟨squareRadialPrograms, fun index => DependentVector.ofFn_get _ index⟩

/-- Each radial program row is the same original table-adopted row. -/
private theorem squareRadialProgramsTables (index : Fin squareLeaves.length) :
    squareRadialPrograms.get index = (CellPrograms.Tables.programs squareRadial squareRadialTables).get index :=
  (DependentVector.ofFn_get _ index).trans (CellPrograms.Tables.programs_original squareRadial squareRadialTables
    index).symm

/-- Each radial observation adopts the original cell program and its completed head. -/
private def squareRadialObservation (occurrence : (index : Fin squareLeaves.length) ×
    Fin (squareRadialPartitions.get index).count) :=
  let program := (squareRadialPrograms.get occurrence.1) occurrence.2
  let head := (squareRadialHeads.get occurrence.1) occurrence.2
  let geometric := program.geometric
  let compared := Program.Comparison.output_equivalent_geometric_ofObservations program head geometric
    (squareRadialHeadOriginal occurrence.1 occurrence.2) rfl
  RefinementProgram.Observation.ofCaches program head geometric (squareRadialHeadOriginal occurrence.1 occurrence.2)
    rfl compared rfl

/-- Each adopted observation retains its original radial head. -/
private theorem squareRadialObservationOutput (occurrence : (index : Fin squareLeaves.length) ×
    Fin (squareRadialPartitions.get index).count) :
    (squareRadialObservation occurrence).output = (squareRadialHeads.get occurrence.1) occurrence.2 := by
  dsimp only [squareRadialObservation]
  apply RefinementProgram.Observation.ofCaches_output

/-- The original radial output and geometric fold compare through those retained heads. -/
private def squareRadialCompared := RefinementProgram.outputSum_equivalent_geometricSum_ofObservations
  (fun occurrence : (index : Fin squareLeaves.length) × Fin (squareRadialPartitions.get index).count =>
    (squareRadialPrograms.get occurrence.1) occurrence.2)
  (fun occurrence : (index : Fin squareLeaves.length) × Fin (squareRadialPartitions.get index).count =>
    (squareRadialHeads.get occurrence.1) occurrence.2)
  (fun occurrence => squareRadialHeadOriginal occurrence.1 occurrence.2) squareRadialOccurrences
  squareRadialOutput squareRadialGeometric squareRadialOutputOriginal rfl

/-- The actual radial output is the fold of the same adopted observation heads. -/
private theorem squareRadialObservationOutputOriginal : squareRadialOutput = Sum.sumList
    (squareRadialOccurrences.map (fun occurrence => (squareRadialObservation occurrence).output)) := by
  change Sum.sumList (squareRadialOccurrences.map (fun occurrence =>
    (squareRadialHeads.get occurrence.1) occurrence.2)) = _
  apply congrArg Sum.sumList
  apply Data.List.Map.map_congr_left
  intro occurrence _
  exact (squareRadialObservationOutput occurrence).symm

/-- The actual radial geometric fold is the fold of those same adopted views. -/
private theorem squareRadialObservationGeometricOriginal : squareRadialGeometric = Sum.geometricList
    (squareRadialOccurrences.map (fun occurrence => (squareRadialObservation occurrence).geometric)) := by
  change RefinementProgram.geometricSum squareRadialWord = _
  rw [RefinementProgram.geometricSum_eq_geometricList]
  change Sum.geometricList ((squareRadialOccurrences.map
    (fun occurrence => (squareRadialPrograms.get occurrence.1) occurrence.2)).map
      (fun program => program.geometric)) = _
  rw [Data.List.Map.map_map]
  apply congrArg Sum.geometricList
  apply Data.List.Map.map_congr_left
  intro occurrence _
  exact (squareRadialObservation occurrence).geometric_original.symm

/-- The original radial observations retain the existing whole output and geometric fold. -/
private def squareRadialObservedFold : Sum.ObservedFold (fun occurrence => (squareRadialObservation occurrence).output)
    (fun occurrence => (squareRadialObservation occurrence).geometric) squareRadialOccurrences :=
  ⟨squareRadialOutput, squareRadialGeometric, squareRadialCompared, squareRadialObservationOutputOriginal,
    squareRadialObservationGeometricOriginal⟩

/-- The original factor chord/radial caches have their canonical endpoint reading at the same whole scan.

The original radial programs, completed observations, whole output and
canonical period are supplied directly to the existing reading factory.
The crossing index is derived from the retained chord and factor scans.
-/
private def squareCanonicalReading := squareChords.reading_ofObservations squareWhole rfl rfl squareWhole
  (by
    intro time inside
    exact (square_domain time ((squareWhole.start_eq.trans squarePrepared.edge_start).symm.le.trans inside.1)
      (inside.2.trans (squareWhole.stop_eq.trans squarePrepared.edge_stop).le)).1)
  squareRadialPartitions squareRadial squareRadialTables squareRadialPrograms squareRadialProgramsTables
  squareRadialOccurrences squareRadialOccurrencesOriginal squareRadialObservation squareRadialObservedFold
  factorCanonical factorCanonical.periodProgram rfl factorPeriodFold rfl rfl squareFirstObservation
  squareLastObservation (factorEndpointCompared squareFirstObservation) (factorEndpointCompared squareLastObservation)
  factorPeriodCompared

/-- The original radial word has the canonical endpoint reading with its own chord-scan count. -/
private def squareCanonicalController := Primitive.word_output_equivalent_of_prefixes
  factorCanonical factorCanonical.periodProgram rfl
  (fun point : Canonical => point) squareChords.first squareChords.last squareChords.curves
  squareChords.curves_original squareChords.preparations squareChords.comparisons
  squareRadialPartitions squareRadialMatrices squareRadialRestrictions squareRadialMinima
  (squareChords.saved_matrices squareRadialPartitions squareRadial squareRadialMatrices
    (fun index => DependentVector.ofFn_get _ index))
  (squareChords.saved_restricted squareRadialPartitions squareRadial squareRadialMatrices squareRadialRestrictions
    (fun index => DependentVector.ofFn_get _ index) (fun index => DependentVector.ofFn_get _ index))
  (squareChords.saved_minimum squareRadialPartitions squareRadial squareRadialMinima
    (fun index => DependentVector.ofFn_get _ index))
  squareRadialPhysicals squareRadialProjected squareRadialPrograms
  (squareChords.saved_admitted squareRadialPartitions squareRadial squareRadialPhysicals
    (fun index => DependentVector.ofFn_get _ index) squareRadialPrograms
    (fun index => DependentVector.ofFn_get _ index))
  (squareChords.saved_path (squareChords.points 0) (squareChords.points (Fin.last squareChords.word.length))
    rfl rfl squareChords.positions rfl)
  squareRadialOccurrences squareRadialOccurrencesOriginal squareRadialGeometric rfl
  squareWhole.traversal.initial.direction squareWhole.traversal.terminal.direction
  squareFirstObservation.initial squareLastObservation.initial
  (squareChords.first_nonzero squareWhole rfl _ rfl squareInitialDefined)
  (squareChords.last_nonzero squareWhole rfl _ rfl squareTerminalDefined)
  (squareChords.first_phase squareWhole rfl _ rfl squareInitialDefined)
  (squareChords.last_phase squareWhole rfl _ rfl squareTerminalDefined)
  squareFirstObservation.raw squareLastObservation.raw factorPeriodFold
  squareFirstObservation.fold squareLastObservation.fold
  squareFirstObservation.raw_geometric squareLastObservation.raw_geometric rfl
  squareFirstObservation.fold_eq squareLastObservation.fold_eq
  (fun occurrence => (squareRadialHeads.get occurrence.1) occurrence.2)
  (fun occurrence => squareRadialHeadOriginal occurrence.1 occurrence.2)
  factorQuarterHeads (fun entry => vectorOfFn_apply _ entry)
  squareFirstObservation.head squareLastObservation.head squareFirstObservation.head_eq
  squareLastObservation.head_eq squareRadialOutput squareRadialOutputOriginal
  squareFirstObservation.raw_output squareLastObservation.raw_output rfl

/-- The canonical reading uses the independently scanned original factor's crossing count. -/
private def squareCanonicalScanOutput := CoherentNamed.add
  (subtractName squareLastObservation.fold.1 squareFirstObservation.fold.1)
  (CoherentNamed.mul (CoherentNamed.Coherence.exact (squareWhole.traversal.crossings : Canonical))
    factorPeriodFold.1)

/-- Adopt the original controller using the genuine cover and factor scan. -/
private def squareCanonicalScanner : Equivalence.NamedEquivalent squareRadialOutput.name
    squareCanonicalScanOutput.name :=
  squareChords.output_equivalent_ofPrefixComparison
    (whole := squareWhole) (intervalOriginal := rfl) (coverOriginal := rfl) (domain := squareLeafDefined)
    (firstPoint := squareChords.points 0) (lastPoint := squareChords.points (Fin.last squareChords.word.length))
    (firstPointOriginal := rfl) (lastPointOriginal := rfl)
    (firstDefined := squareInitialDefined) (lastDefined := squareTerminalDefined)
    (partitions := squareRadialPartitions) (radial := squareRadial) (matrices := squareRadialMatrices)
    (restricted := squareRadialRestrictions) (minimum := squareRadialMinima)
    (matrixOriginal := fun index => DependentVector.ofFn_get _ index)
    (restrictedOriginal := fun index => DependentVector.ofFn_get _ index)
    (minimumOriginal := fun index => DependentVector.ofFn_get _ index)
    (physicalRows := squareRadialPhysicals) (physicalOriginal := fun index => DependentVector.ofFn_get _ index)
    (projectedRows := squareRadialProjected) (programs := squareRadialPrograms)
    (programsOriginal := fun index => DependentVector.ofFn_get _ index)
    (word := squareChords.positions) (wordOriginal := rfl)
    (canonical := factorCanonical) (period := factorCanonical.periodProgram) (periodOriginal := rfl)
    (occurrences := squareRadialOccurrences) (occurrencesOriginal := squareRadialOccurrencesOriginal)
    (geometric := squareRadialGeometric) (geometricOriginal := rfl)
    (initial := squareFirstObservation.initial) (terminal := squareLastObservation.initial)
    (firstRaw := squareFirstObservation.raw) (lastRaw := squareLastObservation.raw) (periodFold := factorPeriodFold)
    (firstFold := squareFirstObservation.fold) (lastFold := squareLastObservation.fold)
    (firstRawOriginal := squareFirstObservation.raw_geometric)
    (lastRawOriginal := squareLastObservation.raw_geometric) (periodGeometricOriginal := rfl)
    (firstFoldOriginal := squareFirstObservation.fold_eq) (lastFoldOriginal := squareLastObservation.fold_eq)
    (heads := fun occurrence => (squareRadialHeads.get occurrence.1) occurrence.2)
    (headsOriginal := fun occurrence => squareRadialHeadOriginal occurrence.1 occurrence.2)
    (quarters := factorQuarterHeads) (quartersOriginal := fun entry => vectorOfFn_apply _ entry)
    (initialOutput := squareFirstObservation.head) (terminalOutput := squareLastObservation.head)
    (sourceOutput := squareRadialOutput) (initialOutputOriginal := squareFirstObservation.head_eq)
    (terminalOutputOriginal := squareLastObservation.head_eq) (sourceOutputOriginal := squareRadialOutputOriginal)
    (firstRawOutput := squareFirstObservation.raw_output) (lastRawOutput := squareLastObservation.raw_output)
    (periodOutputOriginal := rfl) (controller := squareCanonicalController) (controllerOriginal := rfl)

/-- An ordinary consumer retains the complete scanner factory value required by radius reading. -/
example : squareCanonicalScanner = Eq.mp
    (congrArg (fun target : CoherentNamed => Equivalence.NamedEquivalent squareRadialOutput.name target.name)
      (show squareCanonicalScanOutput = CoherentNamed.add
        (subtractName squareLastObservation.fold.1 squareFirstObservation.fold.1)
        (CoherentNamed.mul (CoherentNamed.Coherence.exact (squareWhole.traversal.crossings : Canonical))
          factorPeriodFold.1) from rfl).symm)
  (squareChords.output_equivalent_ofPrefixComparison
    (whole := squareWhole) (intervalOriginal := rfl) (coverOriginal := rfl) (domain := squareLeafDefined)
    (firstPoint := squareChords.points 0) (lastPoint := squareChords.points (Fin.last squareChords.word.length))
    (firstPointOriginal := rfl) (lastPointOriginal := rfl)
    (firstDefined := squareInitialDefined) (lastDefined := squareTerminalDefined)
    (partitions := squareRadialPartitions) (radial := squareRadial) (matrices := squareRadialMatrices)
    (restricted := squareRadialRestrictions) (minimum := squareRadialMinima)
    (matrixOriginal := fun index => DependentVector.ofFn_get _ index)
    (restrictedOriginal := fun index => DependentVector.ofFn_get _ index)
    (minimumOriginal := fun index => DependentVector.ofFn_get _ index)
    (physicalRows := squareRadialPhysicals) (physicalOriginal := fun index => DependentVector.ofFn_get _ index)
    (projectedRows := squareRadialProjected) (programs := squareRadialPrograms)
    (programsOriginal := fun index => DependentVector.ofFn_get _ index)
    (word := squareChords.positions) (wordOriginal := rfl)
    (canonical := factorCanonical) (period := factorCanonical.periodProgram) (periodOriginal := rfl)
    (occurrences := squareRadialOccurrences) (occurrencesOriginal := squareRadialOccurrencesOriginal)
    (geometric := squareRadialGeometric) (geometricOriginal := rfl)
    (initial := squareFirstObservation.initial) (terminal := squareLastObservation.initial)
    (firstRaw := squareFirstObservation.raw) (lastRaw := squareLastObservation.raw) (periodFold := factorPeriodFold)
    (firstFold := squareFirstObservation.fold) (lastFold := squareLastObservation.fold)
    (firstRawOriginal := squareFirstObservation.raw_geometric)
    (lastRawOriginal := squareLastObservation.raw_geometric) (periodGeometricOriginal := rfl)
    (firstFoldOriginal := squareFirstObservation.fold_eq) (lastFoldOriginal := squareLastObservation.fold_eq)
    (heads := fun occurrence => (squareRadialHeads.get occurrence.1) occurrence.2)
    (headsOriginal := fun occurrence => squareRadialHeadOriginal occurrence.1 occurrence.2)
    (quarters := factorQuarterHeads) (quartersOriginal := fun entry => vectorOfFn_apply _ entry)
    (initialOutput := squareFirstObservation.head) (terminalOutput := squareLastObservation.head)
    (sourceOutput := squareRadialOutput) (initialOutputOriginal := squareFirstObservation.head_eq)
    (terminalOutputOriginal := squareLastObservation.head_eq) (sourceOutputOriginal := squareRadialOutputOriginal)
    (firstRawOutput := squareFirstObservation.raw_output) (lastRawOutput := squareLastObservation.raw_output)
    (periodOutputOriginal := rfl) (controller := squareCanonicalController) (controllerOriginal := rfl)) := rfl

/-- The square projection reads the endpoints and crossing count of its own scan. -/
private def squareProjectedReading : Endpoint.Reading (PeriodMatrix.geometricNamed squareProjected)
    squareFirstObservation.fold.1 squareLastObservation.fold.1 factorPeriodFold.1 squareWhole.traversal.crossings :=
  squareSourceRadialMeaning.trans squareCanonicalReading

/-- The product projection reads its own endpoint observations and independent whole-scan count. -/
example : Endpoint.Reading (PeriodMatrix.geometricNamed squareProjected)
    squareFirstObservation.fold.1 squareLastObservation.fold.1 factorPeriodFold.1 squareWhole.traversal.crossings :=
  squareProjectedReading

/-- The product chord endpoints read the actual physical endpoints of its retained scan. -/
example : squareCuts 0 = square.point squareWhole.interval.lower ∧
    squareCuts (Fin.last squareLeaves.length) = square.point squareWhole.interval.upper :=
  ⟨squareInitialCut, squareTerminalCut⟩

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Data.Gaussian.RationalEmbedding.PolynomialEmbedding (coordinate)

/-- Retain the original factor's coefficient conjugate once. -/
private def factorConjugated := curve.conjugate

/-- Form the original squared-norm curve from that same retained conjugate. -/
private def factorRadiusCurve := curve.mul factorConjugated

/-- The retained product is the original factor squared-norm curve. -/
private theorem factorRadiusCurveOriginal : factorRadiusCurve = curve.normSq :=
  normSq_of_conjugate curve factorConjugated rfl

/-- The conjugate differential retains the original factor conjugate. -/
private def factorConjugatedDifferential : Differential curve.conjugate := Differential.ofCurve factorConjugated

/-- The norm differential retains the same original squared-norm parent. -/
private def factorRadiusDifferential : Differential curve.normSq :=
  (Differential.ofCurve factorRadiusCurve).cast factorRadiusCurveOriginal

/-- Retain the original squared-norm numerator's real coefficient table. -/
private def factorRadiusNumerator := Components.realPart factorRadiusCurve.numerator

/-- Retain the original squared-norm denominator's real coefficient table. -/
private def factorRadiusDenominator := Components.realPart factorRadiusCurve.denominator

/-- The saved numerator table belongs to the same original squared-norm curve. -/
private theorem factorRadiusNumeratorOriginal : factorRadiusNumerator = Components.realPart curve.normSq.numerator :=
  congrArg (fun actual : RationalCurve => Components.realPart actual.numerator) factorRadiusCurveOriginal

/-- The saved denominator table belongs to the same original squared-norm curve. -/
private theorem factorRadiusDenominatorOriginal :
    factorRadiusDenominator = Components.realPart curve.normSq.denominator :=
  congrArg (fun actual : RationalCurve => Components.realPart actual.denominator) factorRadiusCurveOriginal

/-- Cache the formal derivative of the retained squared-norm numerator. -/
private def factorRadiusNumeratorDerivative := Dense.Derivative.derivative factorRadiusNumerator

/-- Cache the formal derivative of the retained squared-norm denominator. -/
private def factorRadiusDenominatorDerivative := Dense.Derivative.derivative factorRadiusDenominator

/-- The original reduced polynomial reads its actual quadratic coordinate. -/
private theorem factorReducedReading (time : Rational) :
    reduced.eval (Cast.Path.ofCoordinate time) = coordinate ((1 / 4) * time * time) := by
  change ((0 * Cast.Path.ofCoordinate time + (1 / 4 : Canonical)) *
    Cast.Path.ofCoordinate time + 0) * Cast.Path.ofCoordinate time + 0 = _
  rw [Gaussian.Basic.zero_mul, Gaussian.Basic.zero_add, Gaussian.Basic.add_zero, Gaussian.Basic.add_zero]
  have quarter : (1 / 4 : Canonical) = coordinate (1 / 4) := by decide
  rw [quarter, Gaussian.RationalEmbedding.coordinate_mul, Gaussian.RationalEmbedding.coordinate_mul]
  rfl

/-- The actual factor numerator reads one plus its retained quadratic coordinate. -/
private theorem factorNumeratorAt (time : Rational) :
    curve.numeratorAt time = coordinate (1 + (1 / 4) * time * time) := by
  change (Cayley.curve reduced).numeratorAt time = _
  rw [Cayley.numerator, factorReducedReading]
  apply Gaussian.Basic.ext
  · change (1 : Rational) + (1 / 4) * time * time = 1 + (1 / 4) * time * time
    rfl
  · change (0 : Rational) + 0 = 0
    decide

/-- The actual factor denominator reads one minus its retained quadratic coordinate. -/
private theorem factorDenominatorAt (time : Rational) :
    curve.denominatorAt time = coordinate (1 - (1 / 4) * time * time) := by
  change (Cayley.curve reduced).denominatorAt time = _
  rw [Cayley.denominator, factorReducedReading]
  apply Gaussian.Basic.ext
  · change (1 : Rational) - (1 / 4) * time * time = 1 - (1 / 4) * time * time
    rfl
  · change (0 : Rational) - 0 = 0
    decide

/-- The retained radius numerator evaluates to the square of the actual factor numerator. -/
private theorem factorRadiusNumeratorReading (time : Rational) :
    factorRadiusNumerator.eval time = (1 + (1 / 4) * time * time) ^ 2 := by
  rw [factorRadiusNumeratorOriginal, Components.eval_realPart]
  change (curve.normSq.numeratorAt time).re = _
  rw [numeratorAt_normSq, factorNumeratorAt]
  change (1 + (1 / 4 : Rational) * time * time) ^ 2 + 0 ^ 2 = _
  ring1

/-- The retained radius denominator evaluates to the square of the actual factor denominator. -/
private theorem factorRadiusDenominatorReading (time : Rational) :
    factorRadiusDenominator.eval time = (1 - (1 / 4) * time * time) ^ 2 := by
  rw [factorRadiusDenominatorOriginal, Components.eval_realPart]
  change (curve.normSq.denominatorAt time).re = _
  rw [denominatorAt_normSq, factorDenominatorAt]
  change (1 - (1 / 4 : Rational) * time * time) ^ 2 + 0 ^ 2 = _
  ring1

/-- Retain the product curve's own conjugate and squared-norm curve. -/
private def squareConjugated := square.conjugate

/-- The product's squared norm retains the same original conjugate. -/
private def squareRadiusCurve := square.mul squareConjugated

/-- The retained product norm curve is the original product's squared norm. -/
private theorem squareRadiusCurveOriginal : squareRadiusCurve = square.normSq :=
  normSq_of_conjugate square squareConjugated rfl

/-- The conjugate differential belongs to the original product conjugate. -/
private def squareConjugatedDifferential : Differential square.conjugate := Differential.ofCurve squareConjugated

/-- The norm differential belongs to the original product squared norm. -/
private def squareRadiusDifferential : Differential square.normSq :=
  (Differential.ofCurve squareRadiusCurve).cast squareRadiusCurveOriginal

/-- Retain the real numerator table of the product's squared-norm curve. -/
private def squareRadiusNumerator := Components.realPart squareRadiusCurve.numerator

/-- Retain the real denominator table of the product's squared-norm curve. -/
private def squareRadiusDenominator := Components.realPart squareRadiusCurve.denominator

/-- The retained numerator belongs to the product's original squared-norm curve. -/
private theorem squareRadiusNumeratorOriginal : squareRadiusNumerator = Components.realPart square.normSq.numerator :=
  congrArg (fun actual : RationalCurve => Components.realPart actual.numerator) squareRadiusCurveOriginal

/-- The retained denominator belongs to the product's original squared-norm curve. -/
private theorem squareRadiusDenominatorOriginal :
    squareRadiusDenominator = Components.realPart square.normSq.denominator :=
  congrArg (fun actual : RationalCurve => Components.realPart actual.denominator) squareRadiusCurveOriginal

/-- Cache the derivative of the retained product norm numerator. -/
private def squareRadiusNumeratorDerivative := Dense.Derivative.derivative squareRadiusNumerator

/-- Cache the derivative of the retained product norm denominator. -/
private def squareRadiusDenominatorDerivative := Dense.Derivative.derivative squareRadiusDenominator

/-- The actual product numerator is the square of its factor numerator. -/
private theorem squareNumeratorAt (time : Rational) :
    square.numeratorAt time = coordinate ((1 + (1 / 4) * time * time) ^ 2) := by
  rw [show square = curve.mul curve from rfl, numeratorAt_mul, factorNumeratorAt]
  rw [← Gaussian.RationalEmbedding.coordinate_mul]
  congr 1
  ring1

/-- The actual product denominator is the square of its factor denominator. -/
private theorem squareDenominatorAt (time : Rational) :
    square.denominatorAt time = coordinate ((1 - (1 / 4) * time * time) ^ 2) := by
  rw [show square = curve.mul curve from rfl, denominatorAt_mul, factorDenominatorAt]
  rw [← Gaussian.RationalEmbedding.coordinate_mul]
  congr 1
  ring1

/-- The product norm numerator reads the fourth power of its original factor numerator. -/
private theorem squareRadiusNumeratorReading (time : Rational) :
    squareRadiusNumerator.eval time = (1 + (1 / 4) * time * time) ^ 4 := by
  rw [squareRadiusNumeratorOriginal, Components.eval_realPart]
  change (square.normSq.numeratorAt time).re = _
  rw [numeratorAt_normSq, squareNumeratorAt]
  change ((1 + (1 / 4 : Rational) * time * time) ^ 2) ^ 2 + 0 ^ 2 = _
  ring1

/-- The product norm denominator reads the fourth power of its original factor denominator. -/
private theorem squareRadiusDenominatorReading (time : Rational) :
    squareRadiusDenominator.eval time = (1 - (1 / 4) * time * time) ^ 4 := by
  rw [squareRadiusDenominatorOriginal, Components.eval_realPart]
  change (square.normSq.denominatorAt time).re = _
  rw [denominatorAt_normSq, squareDenominatorAt]
  change ((1 - (1 / 4 : Rational) * time * time) ^ 2) ^ 2 + 0 ^ 2 = _
  ring1

/-- The original reduced polynomial's formal derivative reads one half of the parameter. -/
private theorem factorReducedDerivativeReading (time : Rational) :
    (Dense.Derivative.derivative reduced).eval (Cast.Path.ofCoordinate time) = coordinate ((1 / 2) * time) := by
  change (0 * Cast.Path.ofCoordinate time + (1 / 2 : Canonical)) * Cast.Path.ofCoordinate time + 0 = _
  rw [Gaussian.Basic.zero_mul, Gaussian.Basic.zero_add, Gaussian.Basic.add_zero]
  have half : (1 / 2 : Canonical) = coordinate (1 / 2) := by decide
  rw [half, Gaussian.RationalEmbedding.coordinate_mul]
  rfl

/-- The original Cayley numerator and denominator derivatives read the signed reduced derivative. -/
private theorem factorDerivativeReadings (time : Rational) :
    differential.numeratorDerivative.eval (Cast.Path.ofCoordinate time) = coordinate ((1 / 2) * time) ∧
      differential.denominatorDerivative.eval (Cast.Path.ofCoordinate time) = coordinate (-(1 / 2 * time)) := by
  have constant : (Dense.Derivative.derivative (DensePolynomial.constant (1 : Canonical))).eval
      (Cast.Path.ofCoordinate time) = 0 := by
    rw [Dense.Derivative.eval_derivative]
    change 0 * _ + 0 = 0
    rw [Gaussian.Basic.zero_mul, Gaussian.Basic.add_zero]
  constructor
  · rw [differential.numeratorDerivative_eq]
    change (Dense.Derivative.derivative (DensePolynomial.constant 1 + reduced)).eval _ = _
    rw [Dense.Derivative.eval_derivative_add, constant, Gaussian.Basic.zero_add, factorReducedDerivativeReading]
  · rw [differential.denominatorDerivative_eq]
    change (Dense.Derivative.derivative (DensePolynomial.constant 1 - reduced)).eval _ = _
    rw [Dense.Derivative.eval_derivative_sub, constant, Gaussian.Basic.zero_sub, factorReducedDerivativeReading]
    rfl

/-- The original norm numerator applies the product rule to both retained derivative banks. -/
private theorem norm_numerator_product {source : RationalCurve} (original : Differential source)
    (conjugated : Differential source.conjugate) (radius : Differential source.normSq) (time : Rational) :
    radius.numeratorDerivative.eval (Cast.Path.ofCoordinate time) =
      original.numeratorDerivative.eval (Cast.Path.ofCoordinate time) * Canonical.conj (source.numeratorAt time) +
      source.numeratorAt time * Canonical.conj
        (original.numeratorDerivative.eval (Cast.Path.ofCoordinate time)) := by
  have same := (normSq_of_conjugate source source.conjugate rfl).symm
  have product := original.numerator_mul conjugated (radius.cast same) time
  rewrite [Differential.cast_numeratorDerivative radius same, numeratorAt_conjugate source time,
    original.numerator_conjugate conjugated time] at product
  exact product

/-- The original norm denominator applies the product rule to both retained derivative banks. -/
private theorem norm_denominator_product {source : RationalCurve} (original : Differential source)
    (conjugated : Differential source.conjugate) (radius : Differential source.normSq) (time : Rational) :
    radius.denominatorDerivative.eval (Cast.Path.ofCoordinate time) =
      original.denominatorDerivative.eval (Cast.Path.ofCoordinate time) * Canonical.conj (source.denominatorAt time) +
      source.denominatorAt time * Canonical.conj
        (original.denominatorDerivative.eval (Cast.Path.ofCoordinate time)) := by
  have same := (normSq_of_conjugate source source.conjugate rfl).symm
  have product := original.denominator_mul conjugated (radius.cast same) time
  rewrite [Differential.cast_denominatorDerivative radius same, denominatorAt_conjugate source time,
    original.denominator_conjugate conjugated time] at product
  exact product

/-- The retained numerator derivative table reads the formal cubic at every time. -/
private theorem factorRadiusNumeratorDerivativeReading (time : Rational) :
    factorRadiusNumeratorDerivative.eval time = time + (1 / 4) * time ^ 3 := by
  change (Dense.Derivative.derivative factorRadiusNumerator).eval time = _
  rw [factorRadiusNumeratorOriginal, Components.realPart_derivative_eval,
    ← factorRadiusDifferential.numeratorDerivative_eq]
  change (factorRadiusDifferential.numeratorDerivative.eval (Cast.Path.ofCoordinate time)).re = _
  rw [norm_numerator_product differential factorConjugatedDifferential factorRadiusDifferential time,
    factorNumeratorAt, (factorDerivativeReadings time).1]
  dsimp only [Gaussian.Basic.add_re, Gaussian.Basic.mul_re, Canonical.conj, coordinate]
  calc
    _ = ((1 / 2 : Rational) * 2) * time + ((1 / 2 : Rational) * (1 / 4) * 2) * time ^ 3 := by ring1
    _ = _ := by rw [show ((1 / 2 : Rational) * 2) = 1 by decide,
      show ((1 / 2 : Rational) * (1 / 4) * 2) = 1 / 4 by decide]; ring1

/-- The retained denominator derivative table reads the formal cubic at every time. -/
private theorem factorRadiusDenominatorDerivativeReading (time : Rational) :
    factorRadiusDenominatorDerivative.eval time = -time + (1 / 4) * time ^ 3 := by
  change (Dense.Derivative.derivative factorRadiusDenominator).eval time = _
  rw [factorRadiusDenominatorOriginal, Components.realPart_derivative_eval,
    ← factorRadiusDifferential.denominatorDerivative_eq]
  change (factorRadiusDifferential.denominatorDerivative.eval (Cast.Path.ofCoordinate time)).re = _
  rw [norm_denominator_product differential factorConjugatedDifferential factorRadiusDifferential time,
    factorDenominatorAt, (factorDerivativeReadings time).2]
  dsimp only [Gaussian.Basic.add_re, Gaussian.Basic.mul_re, Canonical.conj, coordinate]
  calc
    _ = -(((1 / 2 : Rational) * 2) * time) + ((1 / 2 : Rational) * (1 / 4) * 2) * time ^ 3 := by ring1
    _ = _ := by rw [show ((1 / 2 : Rational) * 2) = 1 by decide,
      show ((1 / 2 : Rational) * (1 / 4) * 2) = 1 / 4 by decide]; ring1

open Purelib.Data.Rat.Fraction.Order

/-- The original quadratic coordinate stays between zero and one quarter on the unit interval.

The bounds use the nonnegative time and its upper bound by one. -/
private theorem factorQuadraticBounds (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    0 ≤ (1 / 4 : Rational) * time * time ∧ (1 / 4 : Rational) * time * time ≤ 1 / 4 := by
  have squareLower : 0 ≤ time * time := Arithmetic.mul_nonneg_direct lower lower
  have squareUpper : time * time ≤ 1 := by
    calc
      time * time ≤ 1 * 1 := Arithmetic.mul_le_mul_direct upper upper lower (by decide)
      _ = 1 := by decide
  constructor
  · have h := Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 1 / 4) squareLower
    exact (show (1 / 4 : Rational) * (time * time) = (1 / 4 : Rational) * time * time by ring1) ▸ h
  · have h := Arithmetic.mul_le_mul_of_nonneg_left_direct squareUpper (by decide : (0 : Rational) ≤ 1 / 4)
    calc
      (1 / 4 : Rational) * time * time = (1 / 4 : Rational) * (time * time) := by ring1
      _ ≤ (1 / 4 : Rational) * 1 := h
      _ = 1 / 4 := by decide

/-- The actual retained radius denominator is strictly positive throughout the unit interval.

Its original square reading has a base at least three quarters. -/
private theorem factorRadiusDenominatorPositive (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    0 < factorRadiusDenominator.eval time := by
  rw [factorRadiusDenominatorReading]
  have q := (factorQuadraticBounds time lower upper).2
  have base : (0 : Rational) < 1 - (1 / 4 : Rational) * time * time := by
    have h := Arithmetic.sub_nonneg_direct q
    have h' := Arithmetic.add_le_add_direct (Basic.le_refl (3 / 4)) h
    exact (show (0 : Rational) < 3 / 4 by decide).trans_le (by
      calc
        (3 / 4 : Rational) = 3 / 4 + 0 := by ring1
        _ ≤ 3 / 4 + (1 / 4 - (1 / 4 : Rational) * time * time) := h'
        _ = (3 / 4 + 1 / 4 : Rational) - (1 / 4 : Rational) * time * time := by ring1
        _ = 1 - (1 / 4 : Rational) * time * time := by
          rw [show (3 / 4 + 1 / 4 : Rational) = 1 by decide])
  exact Arithmetic.pow_pos_direct base 2

/-- The square of the original radius denominator has a positive uniform floor. -/
private theorem factorRadiusDenominatorFloor (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (1 / 4 : Rational) ≤ factorRadiusDenominator.eval time ^ 2 := by
  have q := (factorQuadraticBounds time lower upper).2
  have base : (3 / 4 : Rational) ≤ 1 - (1 / 4 : Rational) * time * time := by
    have h := Arithmetic.add_le_add_direct (Basic.le_refl (3 / 4)) (Arithmetic.sub_nonneg_direct q)
    calc
      (3 / 4 : Rational) = 3 / 4 + 0 := by ring1
      _ ≤ 3 / 4 + (1 / 4 - (1 / 4 : Rational) * time * time) := h
      _ = (3 / 4 + 1 / 4 : Rational) - (1 / 4 : Rational) * time * time := by ring1
      _ = 1 - (1 / 4 : Rational) * time * time := by
        rw [show (3 / 4 + 1 / 4 : Rational) = 1 by decide]
  have denominator : (1 / 2 : Rational) ≤ factorRadiusDenominator.eval time := by
    rw [factorRadiusDenominatorReading]
    exact (show (1 / 2 : Rational) ≤ (3 / 4 : Rational) ^ 2 by decide).trans
      (Arithmetic.pow_le_pow_direct (by decide) base 2)
  exact (show (1 / 4 : Rational) = (1 / 2 : Rational) ^ 2 by decide).trans_le
    (Arithmetic.pow_le_pow_direct (by decide) denominator 2)

/-- The original four coefficient folds determine a finite squared-tangent payment. -/
private def factorRadiusTangentBound (_ : Fin 1) : Rational :=
  (1 / 3 : Rational) ^ 2 * (1 - 0) ^ 2 *
    Quotient.tangentBound
      (Lipschitz.denseHornerSqBounds factorRadiusNumerator Primitive.unitInterval)
      (Lipschitz.denseHornerSqBounds factorRadiusDenominator Primitive.unitInterval)
      (Lipschitz.denseHornerSqBounds factorRadiusNumeratorDerivative Primitive.unitInterval)
      (Lipschitz.denseHornerSqBounds factorRadiusDenominatorDerivative Primitive.unitInterval)
      (1 / 4)

/-- The original oriented factor's actual tangent is paid by its retained-table bound. -/
private theorem factorRadiusTangent_le (index : Fin 1) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    Cell.Oriented.radiusTangent factorRadiusNumerator factorRadiusDenominator factorRadiusNumeratorDerivative
      factorRadiusDenominatorDerivative (1 / 3) (factorWord.step index) time ^ 2 ≤ factorRadiusTangentBound index := by
  have reading : Cell.Oriented.radiusTangent factorRadiusNumerator factorRadiusDenominator
      factorRadiusNumeratorDerivative factorRadiusDenominatorDerivative (1 / 3) (factorWord.step index) time =
    Quotient.normalizeTangent factorRadiusNumerator factorRadiusDenominator
      factorRadiusNumeratorDerivative factorRadiusDenominatorDerivative Primitive.unitInterval (1 / 3) time := by
    rw [Cell.Oriented.radiusTangent_eq, onlyIndex index]
    change Quotient.normalizeTangent factorRadiusNumerator factorRadiusDenominator
      factorRadiusNumeratorDerivative factorRadiusDenominatorDerivative Primitive.unitInterval (1 / 3)
      (((Cell.Oriented.map factor).eval (Cast.Path.ofCoordinate time)).re) *
        (((Cell.Oriented.map factor).derivativeEval (Cast.Path.ofCoordinate time)).re) = _
    rw [show Cell.Oriented.map factor = map from cell_map, map_eval, map_derivative]
    change Quotient.normalizeTangent factorRadiusNumerator factorRadiusDenominator
      factorRadiusNumeratorDerivative factorRadiusDenominatorDerivative Primitive.unitInterval (1 / 3) time *
        (1 : Rational) = _
    ring1
  rw [reading]
  have bound := Quotient.normalizeTangent_sq_le
    factorRadiusNumerator factorRadiusDenominator factorRadiusNumeratorDerivative factorRadiusDenominatorDerivative
    Primitive.unitInterval rfl rfl
    (Lipschitz.denseHornerSqBounds factorRadiusNumerator Primitive.unitInterval)
    (Lipschitz.denseHornerSqBounds factorRadiusDenominator Primitive.unitInterval)
    (Lipschitz.denseHornerSqBounds factorRadiusNumeratorDerivative Primitive.unitInterval)
    (Lipschitz.denseHornerSqBounds factorRadiusDenominatorDerivative Primitive.unitInterval)
    rfl rfl rfl rfl (1 / 4) (by decide) (by
      intro point inside
      exact factorRadiusDenominatorFloor point inside.1 inside.2) (1 / 3) time lower upper
  exact bound

/-- The actual retained word supplies the tangent premise of the observation constructor. -/
example (index : Fin [target].length) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    Cell.Oriented.radiusTangent factorRadiusNumerator factorRadiusDenominator factorRadiusNumeratorDerivative
      factorRadiusDenominatorDerivative (1 / 3) (factorWord.step index) time ^ 2 ≤ factorRadiusTangentBound index :=
  factorRadiusTangent_le index time lower upper

/-- The original squared norm lies between one and four at every unit time.

The original numerator and positive denominator readings give the comparisons by cross multiplication. -/
private theorem factorRadiusQuotientBounds (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    1 ≤ factorRadiusNumerator.eval time / factorRadiusDenominator.eval time ∧
      factorRadiusNumerator.eval time / factorRadiusDenominator.eval time ≤ 4 := by
  have positive := factorRadiusDenominatorPositive time lower upper
  have bounds := factorQuadraticBounds time lower upper
  constructor
  · apply (Field.le_div_iff_pos positive).mpr
    rw [factorRadiusNumeratorReading, factorRadiusDenominatorReading]
    apply Arithmetic.le_of_sub_nonneg_direct
    calc
      0 ≤ 4 * ((1 / 4 : Rational) * time * time) :=
        Arithmetic.mul_nonneg_direct (by decide) bounds.1
      _ = (1 + (1 / 4 : Rational) * time * time) ^ 2 -
          1 * (1 - (1 / 4 : Rational) * time * time) ^ 2 := by ring1
  · apply (Field.div_le_iff_pos positive).mpr
    rw [factorRadiusNumeratorReading, factorRadiusDenominatorReading]
    apply Arithmetic.le_of_sub_nonneg_direct
    have qgap := Arithmetic.sub_nonneg_direct bounds.2
    have square := Arithmetic.sq_nonneg_direct ((1 / 4 : Rational) * time * time)
    have sum := Arithmetic.add_le_add_direct
      (Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 10) qgap)
      (Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 3) square)
    calc
      0 = (0 : Rational) + 0 := by decide
      _ ≤ 10 * (1 / 4 - (1 / 4 : Rational) * time * time) +
          3 * ((1 / 4 : Rational) * time * time) ^ 2 := sum
      _ ≤ 1 / 2 + (10 * (1 / 4 - (1 / 4 : Rational) * time * time) +
          3 * ((1 / 4 : Rational) * time * time) ^ 2) := by
        have h := Arithmetic.add_le_add_direct (show (0 : Rational) ≤ 1 / 2 by decide)
          (Basic.le_refl
            (10 * (1 / 4 - (1 / 4 : Rational) * time * time) +
              3 * ((1 / 4 : Rational) * time * time) ^ 2))
        exact (show (0 : Rational) + _ = _ by ring1).symm.le.trans h
      _ = (1 / 2 + 10 * (1 / 4) : Rational) - 10 * ((1 / 4 : Rational) * time * time) +
          3 * ((1 / 4 : Rational) * time * time) ^ 2 := by ring1
      _ = 4 * (1 - (1 / 4 : Rational) * time * time) ^ 2 -
          (1 + (1 / 4 : Rational) * time * time) ^ 2 := by
        rw [show (1 / 2 + 10 * (1 / 4) : Rational) = 3 by decide]
        ring1

/-- The product norm numerator is the square of the factor norm numerator at each time. -/
private theorem squareRadiusNumerator_eq (time : Rational) :
    squareRadiusNumerator.eval time = factorRadiusNumerator.eval time ^ 2 := by
  rw [squareRadiusNumeratorReading, factorRadiusNumeratorReading]
  ring1

/-- The product norm denominator is the square of the factor norm denominator at each time. -/
private theorem squareRadiusDenominator_eq (time : Rational) :
    squareRadiusDenominator.eval time = factorRadiusDenominator.eval time ^ 2 := by
  rw [squareRadiusDenominatorReading, factorRadiusDenominatorReading]
  ring1

/-- The product norm denominator is positive throughout the original unit interval. -/
private theorem squareRadiusDenominatorPositive (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    0 < squareRadiusDenominator.eval time := by
  rw [squareRadiusDenominator_eq]
  exact Arithmetic.pow_pos_direct (factorRadiusDenominatorPositive time lower upper) 2

/-- The product norm denominator has its own positive uniform squared floor. -/
private theorem squareRadiusDenominatorFloor (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (1 / 16 : Rational) ≤ squareRadiusDenominator.eval time ^ 2 := by
  rw [squareRadiusDenominator_eq]
  exact (show (1 / 16 : Rational) = (1 / 4 : Rational) ^ 2 by decide).trans_le
    (Arithmetic.pow_le_pow_direct (by decide) (factorRadiusDenominatorFloor time lower upper) 2)

/-- The product norm quotient is the square of the factor's actual norm quotient. -/
private theorem squareRadiusQuotient (time : Rational) :
    squareRadiusNumerator.eval time / squareRadiusDenominator.eval time =
      (factorRadiusNumerator.eval time / factorRadiusDenominator.eval time) ^ 2 := by
  rw [squareRadiusNumerator_eq, squareRadiusDenominator_eq]
  have product := Fraction.Field.div_mul_div_direct
    (factorRadiusNumerator.eval time) (factorRadiusDenominator.eval time)
    (factorRadiusNumerator.eval time) (factorRadiusDenominator.eval time)
  calc
    _ = (factorRadiusNumerator.eval time * factorRadiusNumerator.eval time) /
        (factorRadiusDenominator.eval time * factorRadiusDenominator.eval time) := by congr 1 <;> ring1
    _ = (factorRadiusNumerator.eval time / factorRadiusDenominator.eval time) *
        (factorRadiusNumerator.eval time / factorRadiusDenominator.eval time) := product.symm
    _ = _ := by ring1

/-- The original product norm lies between one and sixteen on the unit interval. -/
private theorem squareRadiusQuotientBounds (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    1 ≤ squareRadiusNumerator.eval time / squareRadiusDenominator.eval time ∧
      squareRadiusNumerator.eval time / squareRadiusDenominator.eval time ≤ 16 := by
  rw [squareRadiusQuotient]
  have bounds := factorRadiusQuotientBounds time lower upper
  constructor
  · exact (show (1 : Rational) = 1 ^ 2 by decide).le.trans
      (Arithmetic.pow_le_pow_direct (by decide) bounds.1 2)
  · exact (Arithmetic.pow_le_pow_direct ((show (0 : Rational) ≤ 1 by decide).trans bounds.1) bounds.2 2).trans
      (show (4 : Rational) ^ 2 = 16 by decide).le

/-- The product's original source squared norm is one. -/
private theorem squareRadiusFirstNorm : Gaussian.Norm.Basic.normSq (square.point squareSource.1) = 1 := by
  change Gaussian.Norm.Basic.normSq (square.point 0) = 1
  rw [square_first]
  decide

/-- The product's original terminal squared norm is the square of twenty-five ninths. -/
private theorem squareRadiusLastNorm :
    Gaussian.Norm.Basic.normSq (square.point squareWord.terminal.1) = (25 / 9 : Rational) ^ 2 := by
  change Gaussian.Norm.Basic.normSq (square.point 1) = (25 / 9 : Rational) ^ 2
  rw [square_last]
  change (25 / 9 : Rational) * (25 / 9) + 0 * 0 = (25 / 9 : Rational) ^ 2
  ring1

/-- The original factor word's normalized squared radius stays in the unit interval.

This uses the original step map, retained radius tables and the factor one third. -/
private theorem factorRadiusInside (index : Fin 1) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    0 ≤ Cell.Oriented.radiusValue factorRadiusNumerator factorRadiusDenominator 1 (1 / 3)
      (factorWord.step index) time ∧
    Cell.Oriented.radiusValue factorRadiusNumerator factorRadiusDenominator 1 (1 / 3)
      (factorWord.step index) time ≤ 1 := by
  have reading : Cell.Oriented.radiusValue factorRadiusNumerator factorRadiusDenominator 1 (1 / 3)
      (factorWord.step index) time = (1 / 3 : Rational) *
        (factorRadiusNumerator.eval time / factorRadiusDenominator.eval time + -1) := by
    rw [Cell.Oriented.radiusValue_eq, onlyIndex index]
    change Quotient.normalize factorRadiusNumerator factorRadiusDenominator
      Primitive.unitInterval (-1) (1 / 3)
      (((Cell.Oriented.map factor).eval (Cast.Path.ofCoordinate time)).re) = _
    rw [show Cell.Oriented.map factor = map from cell_map, map_eval]
    change Quotient.normalize factorRadiusNumerator factorRadiusDenominator
      Primitive.unitInterval (-1) (1 / 3) time = _
    rw [Quotient.normalize_eq]
    change (1 / 3 : Rational) *
      (factorRadiusNumerator.eval (0 + (1 - 0) * time) /
        factorRadiusDenominator.eval (0 + (1 - 0) * time) + -1) = _
    rw [show (0 + (1 - 0) * time : Rational) = time by ring1]
  rw [reading]
  have bounds := factorRadiusQuotientBounds time lower upper
  constructor
  · have h := Arithmetic.mul_nonneg_direct (show (0 : Rational) ≤ 1 / 3 by decide)
      (Arithmetic.sub_nonneg_direct bounds.1)
    exact h.trans_eq (by ring1)
  · apply Arithmetic.le_of_sub_nonneg_direct
    have h := Arithmetic.mul_nonneg_direct (show (0 : Rational) ≤ 1 / 3 by decide)
      (Arithmetic.sub_nonneg_direct bounds.2)
    calc
      0 ≤ (1 / 3 : Rational) * (4 - factorRadiusNumerator.eval time / factorRadiusDenominator.eval time) := h
      _ = (1 / 3 : Rational) * 3 - (1 / 3 : Rational) *
          (factorRadiusNumerator.eval time / factorRadiusDenominator.eval time + -1) := by ring1
      _ = 1 - (1 / 3 : Rational) *
          (factorRadiusNumerator.eval time / factorRadiusDenominator.eval time + -1) := by
        rw [show ((1 / 3 : Rational) * 3) = 1 by decide]

/-- The original step supplies the range premise used by the radius-observation constructor. -/
example (index : Fin [target].length) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    0 ≤ Cell.Oriented.radiusValue factorRadiusNumerator factorRadiusDenominator 1 (1 / 3)
      (factorWord.step index) time ∧
    Cell.Oriented.radiusValue factorRadiusNumerator factorRadiusDenominator 1 (1 / 3)
      (factorWord.step index) time ≤ 1 :=
  factorRadiusInside index time lower upper

/-- The original step's normalized radius is the retained quotient at the same physical time. -/
private theorem factorRadiusValueReading (index : Fin 1) (time : Rational) :
    Cell.Oriented.radiusValue factorRadiusNumerator factorRadiusDenominator 1 (1 / 3)
      (factorWord.step index) time = Quotient.normalize factorRadiusNumerator factorRadiusDenominator
        Primitive.unitInterval (-1) (1 / 3) time := by
  rw [Cell.Oriented.radiusValue_eq, onlyIndex index]
  change Quotient.normalize factorRadiusNumerator factorRadiusDenominator Primitive.unitInterval (-1) (1 / 3)
    (((Cell.Oriented.map factor).eval (Cast.Path.ofCoordinate time)).re) = _
  rw [show Cell.Oriented.map factor = map from cell_map, map_eval]
  rfl

/-- The original step's radius tangent uses the same retained formal derivative tables. -/
private theorem factorRadiusTangentReading (index : Fin 1) (time : Rational) :
    Cell.Oriented.radiusTangent factorRadiusNumerator factorRadiusDenominator factorRadiusNumeratorDerivative
      factorRadiusDenominatorDerivative (1 / 3) (factorWord.step index) time =
      Quotient.normalizeTangent factorRadiusNumerator factorRadiusDenominator factorRadiusNumeratorDerivative
        factorRadiusDenominatorDerivative Primitive.unitInterval (1 / 3) time := by
  rw [Cell.Oriented.radiusTangent_eq, onlyIndex index]
  change Quotient.normalizeTangent factorRadiusNumerator factorRadiusDenominator
    factorRadiusNumeratorDerivative factorRadiusDenominatorDerivative Primitive.unitInterval (1 / 3)
    (((Cell.Oriented.map factor).eval (Cast.Path.ofCoordinate time)).re) *
      (((Cell.Oriented.map factor).derivativeEval (Cast.Path.ofCoordinate time)).re) = _
  rw [show Cell.Oriented.map factor = map from cell_map, map_eval, map_derivative]
  change Quotient.normalizeTangent factorRadiusNumerator factorRadiusDenominator
    factorRadiusNumeratorDerivative factorRadiusDenominatorDerivative Primitive.unitInterval (1 / 3) time *
      (1 : Rational) = _
  ring1

/-- The original numerator and denominator Horner folds give a finite displacement budget. -/
private def factorRadiusDisplacementBound (_ : Fin 1) : Rational := (1 / 3 : Rational) ^ 2 *
  Quotient.differenceBound
    (Lipschitz.denseHornerSqBounds factorRadiusNumerator Primitive.unitInterval)
    (Lipschitz.denseHornerSqBounds factorRadiusDenominator Primitive.unitInterval) (1 / 4) *
      (Primitive.unitInterval.upper - Primitive.unitInterval.lower) ^ 2

/-- The original tables and Taylor folds give a finite second-order radius budget. -/
private def factorRadiusRemainderBound (_ : Fin 1) : Rational := (1 / 3 : Rational) ^ 2 *
  Quotient.remainderBound
    (Lipschitz.denseHornerSqBounds factorRadiusNumerator Primitive.unitInterval)
    (Lipschitz.denseHornerSqBounds factorRadiusDenominator Primitive.unitInterval)
    (Lipschitz.denseHornerSqBounds factorRadiusNumeratorDerivative Primitive.unitInterval)
    (Lipschitz.denseHornerSqBounds factorRadiusDenominatorDerivative Primitive.unitInterval)
    (Taylor.taylorRemainderBound factorRadiusNumerator Primitive.unitInterval)
    (Taylor.taylorRemainderBound factorRadiusDenominator Primitive.unitInterval) (1 / 4) *
      (Primitive.unitInterval.upper - Primitive.unitInterval.lower) ^ 4

/-- The original step's radius displacement is paid at every pair of unit times. -/
private theorem factorRadiusDisplacement (index : Fin 1) (x y : Rational)
    (xLower : 0 ≤ x) (xUpper : x ≤ 1) (yLower : 0 ≤ y) (yUpper : y ≤ 1) :
    (Cell.Oriented.radiusValue factorRadiusNumerator factorRadiusDenominator 1 (1 / 3) (factorWord.step index) x -
      Cell.Oriented.radiusValue factorRadiusNumerator factorRadiusDenominator 1 (1 / 3)
        (factorWord.step index) y) ^ 2 ≤ factorRadiusDisplacementBound index * (x - y) ^ 2 := by
  rw [factorRadiusValueReading index x, factorRadiusValueReading index y]
  exact Quotient.normalize_sub_sq_le factorRadiusNumerator factorRadiusDenominator Primitive.unitInterval
    (Lipschitz.denseHornerSqBounds factorRadiusNumerator Primitive.unitInterval)
    (Lipschitz.denseHornerSqBounds factorRadiusDenominator Primitive.unitInterval) rfl rfl
    (1 / 4) (by decide) (fun point inside => factorRadiusDenominatorFloor point inside.1 inside.2)
    (-1) (1 / 3) x y xLower xUpper yLower yUpper

/-- The original step's formal radius tangent pays its second-order remainder at every pair of unit times. -/
private theorem factorRadiusRemainder (index : Fin 1) (x y : Rational)
    (xLower : 0 ≤ x) (xUpper : x ≤ 1) (yLower : 0 ≤ y) (yUpper : y ≤ 1) :
    (Cell.Oriented.radiusValue factorRadiusNumerator factorRadiusDenominator 1 (1 / 3) (factorWord.step index) x -
      Cell.Oriented.radiusValue factorRadiusNumerator factorRadiusDenominator 1 (1 / 3) (factorWord.step index) y -
      Cell.Oriented.radiusTangent factorRadiusNumerator factorRadiusDenominator factorRadiusNumeratorDerivative
        factorRadiusDenominatorDerivative (1 / 3) (factorWord.step index) y * (x - y)) ^ 2 ≤
      factorRadiusRemainderBound index * (x - y) ^ 4 := by
  rw [factorRadiusValueReading index x, factorRadiusValueReading index y, factorRadiusTangentReading index y]
  exact Quotient.normalize_remainder_sq_le factorRadiusNumerator factorRadiusDenominator
    factorRadiusNumeratorDerivative factorRadiusDenominatorDerivative Primitive.unitInterval rfl rfl
    (Lipschitz.denseHornerSqBounds factorRadiusNumerator Primitive.unitInterval)
    (Lipschitz.denseHornerSqBounds factorRadiusDenominator Primitive.unitInterval)
    (Lipschitz.denseHornerSqBounds factorRadiusNumeratorDerivative Primitive.unitInterval)
    (Lipschitz.denseHornerSqBounds factorRadiusDenominatorDerivative Primitive.unitInterval) rfl rfl rfl rfl
    (Taylor.taylorRemainderBound factorRadiusNumerator Primitive.unitInterval)
    (Taylor.taylorRemainderBound factorRadiusDenominator Primitive.unitInterval) rfl rfl
    (1 / 4) (by decide) (fun point inside => factorRadiusDenominatorFloor point inside.1 inside.2)
    (-1) (1 / 3) x y xLower xUpper yLower yUpper

/-- The original four coefficient folds determine a finite squared-tangent payment. -/
private def squareRadiusTangentBound (_ : Fin 1) : Rational :=
  (1 / 15 : Rational) ^ 2 * (1 - 0) ^ 2 *
    Quotient.tangentBound
      (Lipschitz.denseHornerSqBounds squareRadiusNumerator Primitive.unitInterval)
      (Lipschitz.denseHornerSqBounds squareRadiusDenominator Primitive.unitInterval)
      (Lipschitz.denseHornerSqBounds squareRadiusNumeratorDerivative Primitive.unitInterval)
      (Lipschitz.denseHornerSqBounds squareRadiusDenominatorDerivative Primitive.unitInterval)
      (1 / 16)

/-- The original oriented factor's actual tangent is paid by its retained-table bound. -/
private theorem squareRadiusTangent_le (index : Fin 1) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    Cell.Oriented.radiusTangent squareRadiusNumerator squareRadiusDenominator squareRadiusNumeratorDerivative
      squareRadiusDenominatorDerivative (1 / 15) (squareWord.step index) time ^ 2 ≤ squareRadiusTangentBound index := by
  have reading : Cell.Oriented.radiusTangent squareRadiusNumerator squareRadiusDenominator
      squareRadiusNumeratorDerivative squareRadiusDenominatorDerivative (1 / 15) (squareWord.step index) time =
    Quotient.normalizeTangent squareRadiusNumerator squareRadiusDenominator
      squareRadiusNumeratorDerivative squareRadiusDenominatorDerivative Primitive.unitInterval (1 / 15) time := by
    rw [Cell.Oriented.radiusTangent_eq, onlyIndex index]
    change Quotient.normalizeTangent squareRadiusNumerator squareRadiusDenominator
      squareRadiusNumeratorDerivative squareRadiusDenominatorDerivative Primitive.unitInterval (1 / 15)
      (((Cell.Oriented.map squareFactor).eval (Cast.Path.ofCoordinate time)).re) *
        (((Cell.Oriented.map squareFactor).derivativeEval (Cast.Path.ofCoordinate time)).re) = _
    rw [show Cell.Oriented.map squareFactor = map from rfl, map_eval, map_derivative]
    change Quotient.normalizeTangent squareRadiusNumerator squareRadiusDenominator
      squareRadiusNumeratorDerivative squareRadiusDenominatorDerivative Primitive.unitInterval (1 / 15) time *
        (1 : Rational) = _
    ring1
  rw [reading]
  have bound := Quotient.normalizeTangent_sq_le
    squareRadiusNumerator squareRadiusDenominator squareRadiusNumeratorDerivative squareRadiusDenominatorDerivative
    Primitive.unitInterval rfl rfl
    (Lipschitz.denseHornerSqBounds squareRadiusNumerator Primitive.unitInterval)
    (Lipschitz.denseHornerSqBounds squareRadiusDenominator Primitive.unitInterval)
    (Lipschitz.denseHornerSqBounds squareRadiusNumeratorDerivative Primitive.unitInterval)
    (Lipschitz.denseHornerSqBounds squareRadiusDenominatorDerivative Primitive.unitInterval)
    rfl rfl rfl rfl (1 / 16) (by decide) (by
      intro point inside
      exact squareRadiusDenominatorFloor point inside.1 inside.2) (1 / 15) time lower upper
  exact bound

/-- The original product word's normalized squared radius stays in the unit interval.

This uses the original step map, retained radius tables and the factor one fifteenth. -/
private theorem squareRadiusInside (index : Fin 1) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    0 ≤ Cell.Oriented.radiusValue squareRadiusNumerator squareRadiusDenominator 1 (1 / 15)
      (squareWord.step index) time ∧
    Cell.Oriented.radiusValue squareRadiusNumerator squareRadiusDenominator 1 (1 / 15)
      (squareWord.step index) time ≤ 1 := by
  have reading : Cell.Oriented.radiusValue squareRadiusNumerator squareRadiusDenominator 1 (1 / 15)
      (squareWord.step index) time = (1 / 15 : Rational) *
        (squareRadiusNumerator.eval time / squareRadiusDenominator.eval time + -1) := by
    rw [Cell.Oriented.radiusValue_eq, onlyIndex index]
    change Quotient.normalize squareRadiusNumerator squareRadiusDenominator
      Primitive.unitInterval (-1) (1 / 15)
      (((Cell.Oriented.map squareFactor).eval (Cast.Path.ofCoordinate time)).re) = _
    rw [show Cell.Oriented.map squareFactor = map from rfl, map_eval]
    change Quotient.normalize squareRadiusNumerator squareRadiusDenominator
      Primitive.unitInterval (-1) (1 / 15) time = _
    rw [Quotient.normalize_eq]
    change (1 / 15 : Rational) *
      (squareRadiusNumerator.eval (0 + (1 - 0) * time) /
        squareRadiusDenominator.eval (0 + (1 - 0) * time) + -1) = _
    rw [show (0 + (1 - 0) * time : Rational) = time by ring1]
  rw [reading]
  have bounds := squareRadiusQuotientBounds time lower upper
  constructor
  · have h := Arithmetic.mul_nonneg_direct (show (0 : Rational) ≤ 1 / 15 by decide)
      (Arithmetic.sub_nonneg_direct bounds.1)
    exact h.trans_eq (by ring1)
  · apply Arithmetic.le_of_sub_nonneg_direct
    have h := Arithmetic.mul_nonneg_direct (show (0 : Rational) ≤ 1 / 15 by decide)
      (Arithmetic.sub_nonneg_direct bounds.2)
    calc
      0 ≤ (1 / 15 : Rational) * (16 - squareRadiusNumerator.eval time / squareRadiusDenominator.eval time) := h
      _ = (1 / 15 : Rational) * 15 - (1 / 15 : Rational) *
          (squareRadiusNumerator.eval time / squareRadiusDenominator.eval time + -1) := by ring1
      _ = 1 - (1 / 15 : Rational) *
          (squareRadiusNumerator.eval time / squareRadiusDenominator.eval time + -1) := by
        rw [show ((1 / 15 : Rational) * 15) = 1 by decide]

/-- The original step's normalized radius is the retained quotient at the same physical time. -/
private theorem squareRadiusValueReading (index : Fin 1) (time : Rational) :
    Cell.Oriented.radiusValue squareRadiusNumerator squareRadiusDenominator 1 (1 / 15)
      (squareWord.step index) time = Quotient.normalize squareRadiusNumerator squareRadiusDenominator
        Primitive.unitInterval (-1) (1 / 15) time := by
  rw [Cell.Oriented.radiusValue_eq, onlyIndex index]
  change Quotient.normalize squareRadiusNumerator squareRadiusDenominator Primitive.unitInterval (-1) (1 / 15)
    (((Cell.Oriented.map squareFactor).eval (Cast.Path.ofCoordinate time)).re) = _
  rw [show Cell.Oriented.map squareFactor = map from rfl, map_eval]
  rfl

/-- The original step's radius tangent uses the same retained formal derivative tables. -/
private theorem squareRadiusTangentReading (index : Fin 1) (time : Rational) :
    Cell.Oriented.radiusTangent squareRadiusNumerator squareRadiusDenominator squareRadiusNumeratorDerivative
      squareRadiusDenominatorDerivative (1 / 15) (squareWord.step index) time =
      Quotient.normalizeTangent squareRadiusNumerator squareRadiusDenominator squareRadiusNumeratorDerivative
        squareRadiusDenominatorDerivative Primitive.unitInterval (1 / 15) time := by
  rw [Cell.Oriented.radiusTangent_eq, onlyIndex index]
  change Quotient.normalizeTangent squareRadiusNumerator squareRadiusDenominator
    squareRadiusNumeratorDerivative squareRadiusDenominatorDerivative Primitive.unitInterval (1 / 15)
    (((Cell.Oriented.map squareFactor).eval (Cast.Path.ofCoordinate time)).re) *
      (((Cell.Oriented.map squareFactor).derivativeEval (Cast.Path.ofCoordinate time)).re) = _
  rw [show Cell.Oriented.map squareFactor = map from rfl, map_eval, map_derivative]
  change Quotient.normalizeTangent squareRadiusNumerator squareRadiusDenominator
    squareRadiusNumeratorDerivative squareRadiusDenominatorDerivative Primitive.unitInterval (1 / 15) time *
      (1 : Rational) = _
  ring1

/-- The original numerator and denominator Horner folds give a finite displacement budget. -/
private def squareRadiusDisplacementBound (_ : Fin 1) : Rational := (1 / 15 : Rational) ^ 2 *
  Quotient.differenceBound
    (Lipschitz.denseHornerSqBounds squareRadiusNumerator Primitive.unitInterval)
    (Lipschitz.denseHornerSqBounds squareRadiusDenominator Primitive.unitInterval) (1 / 16) *
      (Primitive.unitInterval.upper - Primitive.unitInterval.lower) ^ 2

/-- The original tables and Taylor folds give a finite second-order radius budget. -/
private def squareRadiusRemainderBound (_ : Fin 1) : Rational := (1 / 15 : Rational) ^ 2 *
  Quotient.remainderBound
    (Lipschitz.denseHornerSqBounds squareRadiusNumerator Primitive.unitInterval)
    (Lipschitz.denseHornerSqBounds squareRadiusDenominator Primitive.unitInterval)
    (Lipschitz.denseHornerSqBounds squareRadiusNumeratorDerivative Primitive.unitInterval)
    (Lipschitz.denseHornerSqBounds squareRadiusDenominatorDerivative Primitive.unitInterval)
    (Taylor.taylorRemainderBound squareRadiusNumerator Primitive.unitInterval)
    (Taylor.taylorRemainderBound squareRadiusDenominator Primitive.unitInterval) (1 / 16) *
      (Primitive.unitInterval.upper - Primitive.unitInterval.lower) ^ 4

/-- The original step's radius displacement is paid at every pair of unit times. -/
private theorem squareRadiusDisplacement (index : Fin 1) (x y : Rational)
    (xLower : 0 ≤ x) (xUpper : x ≤ 1) (yLower : 0 ≤ y) (yUpper : y ≤ 1) :
    (Cell.Oriented.radiusValue squareRadiusNumerator squareRadiusDenominator 1 (1 / 15) (squareWord.step index) x -
      Cell.Oriented.radiusValue squareRadiusNumerator squareRadiusDenominator 1 (1 / 15)
        (squareWord.step index) y) ^ 2 ≤ squareRadiusDisplacementBound index * (x - y) ^ 2 := by
  rw [squareRadiusValueReading index x, squareRadiusValueReading index y]
  exact Quotient.normalize_sub_sq_le squareRadiusNumerator squareRadiusDenominator Primitive.unitInterval
    (Lipschitz.denseHornerSqBounds squareRadiusNumerator Primitive.unitInterval)
    (Lipschitz.denseHornerSqBounds squareRadiusDenominator Primitive.unitInterval) rfl rfl
    (1 / 16) (by decide) (fun point inside => squareRadiusDenominatorFloor point inside.1 inside.2)
    (-1) (1 / 15) x y xLower xUpper yLower yUpper

/-- The original step's formal radius tangent pays its second-order remainder at every pair of unit times. -/
private theorem squareRadiusRemainder (index : Fin 1) (x y : Rational)
    (xLower : 0 ≤ x) (xUpper : x ≤ 1) (yLower : 0 ≤ y) (yUpper : y ≤ 1) :
    (Cell.Oriented.radiusValue squareRadiusNumerator squareRadiusDenominator 1 (1 / 15) (squareWord.step index) x -
      Cell.Oriented.radiusValue squareRadiusNumerator squareRadiusDenominator 1 (1 / 15) (squareWord.step index) y -
      Cell.Oriented.radiusTangent squareRadiusNumerator squareRadiusDenominator squareRadiusNumeratorDerivative
        squareRadiusDenominatorDerivative (1 / 15) (squareWord.step index) y * (x - y)) ^ 2 ≤
      squareRadiusRemainderBound index * (x - y) ^ 4 := by
  rw [squareRadiusValueReading index x, squareRadiusValueReading index y, squareRadiusTangentReading index y]
  exact Quotient.normalize_remainder_sq_le squareRadiusNumerator squareRadiusDenominator
    squareRadiusNumeratorDerivative squareRadiusDenominatorDerivative Primitive.unitInterval rfl rfl
    (Lipschitz.denseHornerSqBounds squareRadiusNumerator Primitive.unitInterval)
    (Lipschitz.denseHornerSqBounds squareRadiusDenominator Primitive.unitInterval)
    (Lipschitz.denseHornerSqBounds squareRadiusNumeratorDerivative Primitive.unitInterval)
    (Lipschitz.denseHornerSqBounds squareRadiusDenominatorDerivative Primitive.unitInterval) rfl rfl rfl rfl
    (Taylor.taylorRemainderBound squareRadiusNumerator Primitive.unitInterval)
    (Taylor.taylorRemainderBound squareRadiusDenominator Primitive.unitInterval) rfl rfl
    (1 / 16) (by decide) (fun point inside => squareRadiusDenominatorFloor point inside.1 inside.2)
    (-1) (1 / 15) x y xLower xUpper yLower yUpper

/-- The original source squared norm is exactly one. -/
private theorem factorRadiusFirstNorm : Gaussian.Norm.Basic.normSq (curve.point source.1) = 1 := by
  rw [source_time, first_point]
  decide

/-- The original terminal squared norm is exactly twenty-five ninths. -/
private theorem factorRadiusLastNorm : Gaussian.Norm.Basic.normSq (curve.point factorWord.terminal.1) = 25 / 9 := by
  change Gaussian.Norm.Basic.normSq (curve.point target.1) = 25 / 9
  rw [target_time, last_point]
  decide

/-- The positive-line reference uses a single finite range containing both original endpoint norms. -/
private def squareRadiusReferenceExpression : RationalFunctions.Ascending.Rational.Basic.RationalPolynomial :=
  ⟨Rational.Basic.constant 15, Rational.Basic.linear 1 15⟩

/-- Genuine quotient bounds certify the reference kernel on the original unit parameter cell. -/
private theorem squareRadiusReferenceBounds :
    RefinementProgram.RationalBounds squareRadiusReferenceExpression 1 16 225 := by
  refine ⟨by decide, (Fraction.Cast.Order.natCast_pos_direct (n := 225) (by decide)).le, ?_⟩
  intro time lower upper
  change 1 ≤ 1 + time * (15 + time * 0) ∧ 1 + time * (15 + time * 0) ≤ 16 ∧ (15 + time * 0) ^ 2 ≤ 225
  have reading : 1 + time * (15 + time * 0) = 1 + 15 * time := by ring1
  rw [reading]
  refine ⟨(show (1 : Rational) = 1 + 0 by decide).trans_le
    (Arithmetic.add_le_add_direct (Fraction.Order.Basic.le_refl 1)
      (Arithmetic.mul_nonneg_direct (by decide) lower)),
    (Arithmetic.add_le_add_direct (Fraction.Order.Basic.le_refl 1)
      (Arithmetic.mul_le_mul_of_nonneg_left_direct upper (by decide : (0 : Rational) ≤ 15))).trans_eq
        (by decide), ?_⟩
  exact (show (15 + time * 0) ^ 2 = (225 : Rational) by ring1).le

/-- Retain the finite reference program and its original genuine quotient bounds. -/
private def squareRadiusReference :=
  RefinementProgram.ofRational squareRadiusReferenceExpression 1 16 225 squareRadiusReferenceBounds

/-- The same reference expression reads the actual positive-line kernel. -/
private theorem squareRadiusKernel (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    squareRadiusReferenceExpression.eval (Cast.Path.ofCoordinate time) = (⟨15 / (1 + 15 * time), 0⟩ : Canonical) := by
  have nonzero := (squareRadiusReferenceBounds.1.trans_le (squareRadiusReferenceBounds.2.2 time lower upper).1).ne'
  change squareRadiusReferenceExpression.eval (⟨time, 0⟩ : Canonical) = _
  rw [squareRadiusReferenceExpression.eval_scalar time nonzero]
  change (⟨(15 + time * 0) / (1 + time * (15 + time * 0)), 0⟩ : Canonical) = _
  rw [show (15 + time * 0 : Rational) = 15 by ring1,
    show (1 + time * 15 : Rational) = 1 + 15 * time by ring1]

/-- The product endpoint interval retains its original normalized squared norms. -/
private def squareRadiusEndpointInterval : Integration.Partition.Interval :=
  ⟨Quotient.normalize squareRadiusNumerator squareRadiusDenominator Primitive.unitInterval (-1) (1 / 15)
      squareSource.1,
    Quotient.normalize squareRadiusNumerator squareRadiusDenominator Primitive.unitInterval (-1) (1 / 15)
      squareWord.terminal.1⟩

/-- The product's initial normalized squared norm is zero. -/
private theorem squareRadiusEndpointFirst : squareRadiusEndpointInterval.start = 0 := by
  change Quotient.normalize squareRadiusNumerator squareRadiusDenominator Primitive.unitInterval
    (-1) (1 / 15) 0 = 0
  rw [Quotient.normalize_eq]
  change (1 / 15 : Rational) * (squareRadiusNumerator.eval (0 + (1 - 0) * 0) /
    squareRadiusDenominator.eval (0 + (1 - 0) * 0) + -1) = 0
  rw [show (0 + (1 - 0) * 0 : Rational) = 0 by decide,
    squareRadiusNumeratorReading, squareRadiusDenominatorReading]
  decide

/-- Both product endpoint readings lie in the reference interval in their original order. -/
private theorem squareRadiusEndpointWithin : squareRadiusEndpointInterval.Within 0 1 := by
  change 0 ≤ squareRadiusEndpointInterval.start ∧
    squareRadiusEndpointInterval.start ≤ squareRadiusEndpointInterval.finish ∧
      squareRadiusEndpointInterval.finish ≤ 1
  rw [squareRadiusEndpointFirst]
  have bounds := squareRadiusInside ⟨0, by decide⟩ 1 (by decide) (by decide)
  rw [squareRadiusValueReading] at bounds
  exact ⟨by decide, bounds.1, bounds.2⟩

/-- Every affine parameter between the original endpoints remains in the true unit domain. -/
private theorem squareRadiusEndpointInside (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    0 ≤ Partition.Affine.sourceParameter squareRadiusEndpointInterval time ∧
      Partition.Affine.sourceParameter squareRadiusEndpointInterval time ≤ 1 := by
  have bounds := squareRadiusEndpointWithin.sourceParameter_bounds time lower upper
  exact ⟨squareRadiusEndpointWithin.1.trans bounds.1, bounds.2.trans squareRadiusEndpointWithin.2.2⟩

/-- Restrict the original reference bounds to the actual normalized endpoint interval. -/
private def squareRadiusEndpointSource :=
  RefinementProgram.AffineSource.ofWholeBounds squareRadiusReferenceExpression squareRadiusEndpointInterval
    1 16 225 squareRadiusReferenceBounds squareRadiusEndpointWithin 16⁻¹ rfl
    (Rat.Geometric.Contraction.block 1 16) rfl

/-- Retain the reference program's actual model, singleton cell and primitive at each stage. -/
private def squareRadiusReferenceStage (stage : Nat) :=
  RefinementProgram.PrimitiveStage.prepare squareRadiusReference
    (RefinementProgram.ofRational_admits squareRadiusReferenceExpression 1 16 225 squareRadiusReferenceBounds) stage

/-- The reference cell is the one selected from the original program at the same stage. -/
private def squareRadiusReferenceCell (stage : Nat) := (squareRadiusReferenceStage stage).cell

/-- The original reference model consists of this retained cell. -/
private theorem squareRadiusReferenceCellOriginal (stage : Nat) :
    (squareRadiusReference.model stage).cells = [squareRadiusReferenceCell stage] :=
  (squareRadiusReferenceStage stage).cell_original

/-- The dense primitive belongs to the displaced polynomial of that same retained cell. -/
private def squareRadiusReferencePrimitive (stage : Nat) := (squareRadiusReferenceStage stage).primitive

/-- The retained primitive is the original polynomial primitive factory's result. -/
private theorem squareRadiusReferencePrimitiveOriginal (stage : Nat) :
    squareRadiusReferencePrimitive stage =
      Polynomial.Dense.Gaussian.Primitive.Certificate.DensePrimitive.ofPolynomial
        (Primitive.displacedPolynomial (squareRadiusReferenceCell stage)) Primitive.unitBox :=
  (squareRadiusReferenceStage stage).primitive_original

/-- The endpoint comparison uses the actual restricted program's two retained observations. -/
private def squareRadiusEndpointComparison :=
  Program.Comparison.output_equivalent_geometric_ofObservations squareRadiusEndpointSource.program
    squareRadiusEndpointSource.program.output squareRadiusEndpointSource.program.geometric rfl rfl

/-- The positive-line reference uses a single finite range containing both original endpoint norms. -/
private def factorRadiusReferenceExpression : RationalFunctions.Ascending.Rational.Basic.RationalPolynomial :=
  ⟨Rational.Basic.constant 3, Rational.Basic.linear 1 3⟩

/-- Genuine quotient bounds certify the reference kernel on the original unit parameter cell. -/
private theorem factorRadiusReferenceBounds :
    RefinementProgram.RationalBounds factorRadiusReferenceExpression 1 4 9 := by
  refine ⟨by decide, by decide, ?_⟩
  intro time lower upper
  change 1 ≤ 1 + time * (3 + time * 0) ∧ 1 + time * (3 + time * 0) ≤ 4 ∧ (3 + time * 0) ^ 2 ≤ 9
  have reading : 1 + time * (3 + time * 0) = 1 + 3 * time := by ring1
  rw [reading]
  refine ⟨(show (1 : Rational) = 1 + 0 by decide).trans_le
    (Arithmetic.add_le_add_direct (Fraction.Order.Basic.le_refl 1)
      (Arithmetic.mul_nonneg_direct (by decide) lower)),
    (Arithmetic.add_le_add_direct (Fraction.Order.Basic.le_refl 1)
      (Arithmetic.mul_le_mul_of_nonneg_left_direct upper (by decide : (0 : Rational) ≤ 3))).trans_eq
        (by decide), ?_⟩
  exact (show (3 + time * 0) ^ 2 = (9 : Rational) by ring1).le

/-- Retain the finite reference program and its original genuine quotient bounds. -/
private def factorRadiusReference :=
  RefinementProgram.ofRational factorRadiusReferenceExpression 1 4 9 factorRadiusReferenceBounds

/-- The same reference expression reads the actual positive-line kernel. -/
private theorem factorRadiusKernel (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    factorRadiusReferenceExpression.eval (Cast.Path.ofCoordinate time) = (⟨3 / (1 + 3 * time), 0⟩ : Canonical) := by
  have nonzero := (factorRadiusReferenceBounds.1.trans_le (factorRadiusReferenceBounds.2.2 time lower upper).1).ne'
  change factorRadiusReferenceExpression.eval (⟨time, 0⟩ : Canonical) = _
  rw [factorRadiusReferenceExpression.eval_scalar time nonzero]
  change (⟨(3 + time * 0) / (1 + time * (3 + time * 0)), 0⟩ : Canonical) = _
  rw [show (3 + time * 0 : Rational) = 3 by ring1,
    show (1 + time * 3 : Rational) = 1 + 3 * time by ring1]

/-- The interval retains the normalized radii at the original word endpoints. -/
private def factorRadiusEndpointInterval : Integration.Partition.Interval :=
  ⟨Quotient.normalize factorRadiusNumerator factorRadiusDenominator Primitive.unitInterval (-1) (1 / 3) source.1,
    Quotient.normalize factorRadiusNumerator factorRadiusDenominator Primitive.unitInterval (-1) (1 / 3)
      factorWord.terminal.1⟩

/-- The original normalized endpoint readings are zero and sixteen twenty-sevenths. -/
private theorem factorRadiusEndpointReadings :
    factorRadiusEndpointInterval.start = 0 ∧ factorRadiusEndpointInterval.finish = 16 / 27 := by
  constructor
  · change Quotient.normalize factorRadiusNumerator factorRadiusDenominator Primitive.unitInterval
      (-1) (1 / 3) source.1 = 0
    rw [source_time, Quotient.normalize_eq]
    change (1 / 3 : Rational) *
      (factorRadiusNumerator.eval (0 + (1 - 0) * 0) /
        factorRadiusDenominator.eval (0 + (1 - 0) * 0) + -1) = 0
    rw [show (0 + (1 - 0) * 0 : Rational) = 0 by decide,
      factorRadiusNumeratorReading, factorRadiusDenominatorReading]
    decide
  · change Quotient.normalize factorRadiusNumerator factorRadiusDenominator Primitive.unitInterval
      (-1) (1 / 3) target.1 = 16 / 27
    rw [target_time, Quotient.normalize_eq]
    change (1 / 3 : Rational) *
      (factorRadiusNumerator.eval (0 + (1 - 0) * 1) /
        factorRadiusDenominator.eval (0 + (1 - 0) * 1) + -1) = 16 / 27
    rw [show (0 + (1 - 0) * 1 : Rational) = 1 by decide,
      factorRadiusNumeratorReading, factorRadiusDenominatorReading]
    decide

/-- The actual endpoint interval lies in the reference kernel's unit domain. -/
private theorem factorRadiusEndpointWithin : factorRadiusEndpointInterval.Within 0 1 := by
  change 0 ≤ factorRadiusEndpointInterval.start ∧
    factorRadiusEndpointInterval.start ≤ factorRadiusEndpointInterval.finish ∧
      factorRadiusEndpointInterval.finish ≤ 1
  rw [factorRadiusEndpointReadings.1, factorRadiusEndpointReadings.2]
  exact ⟨by decide, by decide, by decide⟩

/-- Every affine parameter between the original endpoints remains in the true unit domain. -/
private theorem factorRadiusEndpointInside (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    0 ≤ Partition.Affine.sourceParameter factorRadiusEndpointInterval time ∧
      Partition.Affine.sourceParameter factorRadiusEndpointInterval time ≤ 1 := by
  have bounds := factorRadiusEndpointWithin.sourceParameter_bounds time lower upper
  exact ⟨factorRadiusEndpointWithin.1.trans bounds.1, bounds.2.trans factorRadiusEndpointWithin.2.2⟩

/-- Restrict the original reference bounds to the actual normalized endpoint interval. -/
private def factorRadiusEndpointSource :=
  RefinementProgram.AffineSource.ofWholeBounds factorRadiusReferenceExpression factorRadiusEndpointInterval
    1 4 9 factorRadiusReferenceBounds factorRadiusEndpointWithin 4⁻¹ rfl
    (Rat.Geometric.Contraction.block 1 4) rfl

/-- Retain the reference program's actual model, singleton cell and primitive at each stage. -/
private def factorRadiusReferenceStage (stage : Nat) :=
  RefinementProgram.PrimitiveStage.prepare factorRadiusReference
    (RefinementProgram.ofRational_admits factorRadiusReferenceExpression 1 4 9 factorRadiusReferenceBounds) stage

/-- The reference cell is the one selected from the original program at the same stage. -/
private def factorRadiusReferenceCell (stage : Nat) := (factorRadiusReferenceStage stage).cell

/-- The original reference model consists of this retained cell. -/
private theorem factorRadiusReferenceCellOriginal (stage : Nat) :
    (factorRadiusReference.model stage).cells = [factorRadiusReferenceCell stage] :=
  (factorRadiusReferenceStage stage).cell_original

/-- The dense primitive belongs to the displaced polynomial of that same retained cell. -/
private def factorRadiusReferencePrimitive (stage : Nat) := (factorRadiusReferenceStage stage).primitive

/-- The retained primitive is the original polynomial primitive factory's result. -/
private theorem factorRadiusReferencePrimitiveOriginal (stage : Nat) :
    factorRadiusReferencePrimitive stage =
      Polynomial.Dense.Gaussian.Primitive.Certificate.DensePrimitive.ofPolynomial
        (Primitive.displacedPolynomial (factorRadiusReferenceCell stage)) Primitive.unitBox :=
  (factorRadiusReferenceStage stage).primitive_original

/-- The endpoint comparison uses the actual restricted program's two retained observations. -/
private def factorRadiusEndpointComparison :=
  Program.Comparison.output_equivalent_geometric_ofObservations factorRadiusEndpointSource.program
    factorRadiusEndpointSource.program.output factorRadiusEndpointSource.program.geometric rfl rfl

/-- The trace is formed from the original factor integral's geometric fold. -/
private def factorRadiusTrace := factorGeometric.add factorGeometric.conj

/-- The word payment is computed from the original positions and their bounds. -/
private def factorRadiusPayment : Rational :=
  (factorWord.positions.length : Rational) * Algebra.FiniteSum.Rational.Squares.coordinateSum
    (factorWord.positions.map (fun index => 4 * (factorRadiusTangentBound index * factorRadiusReference.errorScale +
      4 * (Cell.Oriented.primitive (factorWord.step index)).program.errorScale)))

/-- Prepare the original word's radius comparison through its actual all-time bounds.

The source and endpoint comparisons retain the original integral and the
restricted endpoint program, while the payment uses the original positions. -/
private def factorRadiusCompared := Word.Oriented.radius_interval_outputs_ofObservations factorWord
  factorConjugatedDifferential factorRadiusDifferential factorRadiusNumerator factorRadiusDenominator
  factorRadiusNumeratorDerivative factorRadiusDenominatorDerivative factorRadiusNumeratorOriginal
  factorRadiusDenominatorOriginal rfl rfl 1 4 (1 / 3) (by decide) (by decide)
  factorRadiusReferenceExpression 1 4 9 factorRadiusReferenceBounds factorRadiusReference rfl
  (fun time lower upper => by
    rw [factorRadiusKernel time lower upper, show (4 - 1 : Rational) = 3 by decide])
  factorWordSingletons factorRadiusInside factorRadiusTangentBound factorRadiusDisplacementBound
  factorRadiusRemainderBound factorRadiusTangent_le factorRadiusDisplacement factorRadiusRemainder
  factorRadiusEndpointInterval rfl rfl factorRadiusEndpointInside 1 4
  (((factorRadiusEndpointInterval.finish - factorRadiusEndpointInterval.start) *
    (factorRadiusEndpointInterval.finish - factorRadiusEndpointInterval.start)) * 9) factorRadiusEndpointSource
  factorRadiusReferenceCell factorRadiusReferenceCellOriginal factorRadiusReferencePrimitive
  factorRadiusReferencePrimitiveOriginal (factorWord.primitiveTo factorWord.terminal rfl) rfl factorIntegral
  factorGeometric factorRadiusEndpointSource.program.geometric factorRadiusTrace
  factorRadiusEndpointSource.program.output
  rfl factorSourceComparison rfl rfl rfl factorRadiusEndpointComparison rfl rfl factorRadiusPayment rfl

/-- The trace is formed from the original product integral's geometric fold. -/
private def squareRadiusTrace := squareGeometric.add squareGeometric.conj

/-- The word payment is computed from the original positions and their bounds. -/
private def squareRadiusPayment : Rational :=
  (squareWord.positions.length : Rational) * Algebra.FiniteSum.Rational.Squares.coordinateSum
    (squareWord.positions.map (fun index => 4 * (squareRadiusTangentBound index * squareRadiusReference.errorScale +
      4 * (Cell.Oriented.primitive (squareWord.step index)).program.errorScale)))

/-- The product reference scale is the reciprocal of its positive interval span. -/
private theorem squareRadiusSpan : (16 - 1 : Rational) = 15 := by
  ring1

/-- The product reference scale is the reciprocal of its positive interval span. -/
private theorem squareRadiusScaleOriginal : (1 / 15 : Rational) = 1 / (16 - 1) := by
  rw [squareRadiusSpan]

/-- The product reference reads the normalized positive-line kernel. -/
private theorem squareRadiusKernelOriginal (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    squareRadiusReferenceExpression.eval (Cast.Path.ofCoordinate time) =
      (⟨(16 - 1) / (1 + (16 - 1) * time), 0⟩ : Canonical) := by
  rw [squareRadiusSpan]
  exact squareRadiusKernel time lower upper

/-- The product trace and endpoint programme retain their original finite comparison. -/
private def squareRadiusCompared :
    Equivalence.NamedEquivalent squareIntegral.output.name (PeriodMatrix.geometricNamed squareGeometric).name ×
      Equivalence.NamedEquivalent (PeriodMatrix.geometricNamed squareRadiusTrace).name
        squareRadiusEndpointSource.program.output.name :=
  Word.Oriented.radius_interval_outputs_ofObservations squareWord
  squareConjugatedDifferential squareRadiusDifferential squareRadiusNumerator squareRadiusDenominator
  squareRadiusNumeratorDerivative squareRadiusDenominatorDerivative squareRadiusNumeratorOriginal
  squareRadiusDenominatorOriginal rfl rfl 1 16 (1 / 15) (by decide) squareRadiusScaleOriginal
  squareRadiusReferenceExpression 1 16 225 squareRadiusReferenceBounds squareRadiusReference rfl
  squareRadiusKernelOriginal
  squareWordSingletons squareRadiusInside squareRadiusTangentBound squareRadiusDisplacementBound
  squareRadiusRemainderBound squareRadiusTangent_le squareRadiusDisplacement squareRadiusRemainder
  squareRadiusEndpointInterval rfl rfl squareRadiusEndpointInside 1 16
  (((squareRadiusEndpointInterval.finish - squareRadiusEndpointInterval.start) *
    (squareRadiusEndpointInterval.finish - squareRadiusEndpointInterval.start)) * 225) squareRadiusEndpointSource
  squareRadiusReferenceCell squareRadiusReferenceCellOriginal squareRadiusReferencePrimitive
  squareRadiusReferencePrimitiveOriginal (squareWord.primitiveTo squareWord.terminal rfl) rfl squareIntegral
  squareGeometric squareRadiusEndpointSource.program.geometric squareRadiusTrace
  squareRadiusEndpointSource.program.output
  rfl squareSourceComparison rfl rfl rfl squareRadiusEndpointComparison rfl rfl squareRadiusPayment rfl

/-- The product trace and endpoint output retain both independently requested starting stages. -/
example (sourceStart endpointStart : Nat) (tolerance : Rational) (positive : 0 < tolerance) :
    sourceStart ≤ (squareRadiusCompared.2.compare sourceStart endpointStart tolerance positive).leftIndex ∧
      endpointStart ≤ (squareRadiusCompared.2.compare sourceStart endpointStart tolerance positive).rightIndex :=
  ⟨(squareRadiusCompared.2.compare sourceStart endpointStart tolerance positive).left_ge,
    (squareRadiusCompared.2.compare sourceStart endpointStart tolerance positive).right_ge⟩

/-- The original word's trace and endpoint output support independent finite requests. -/
example (sourceStart endpointStart : Nat) (tolerance : Rational) (positive : 0 < tolerance) :
    sourceStart ≤ (factorRadiusCompared.2.compare sourceStart endpointStart tolerance positive).leftIndex ∧
      endpointStart ≤ (factorRadiusCompared.2.compare sourceStart endpointStart tolerance positive).rightIndex :=
  ⟨(factorRadiusCompared.2.compare sourceStart endpointStart tolerance positive).left_ge,
    (factorRadiusCompared.2.compare sourceStart endpointStart tolerance positive).right_ge⟩

/-- The canonical reading retains both independently supplied request starts. -/
example (firstStart lastStart : Nat) (tolerance : Rational) (positive : 0 < tolerance) :
    firstStart ≤ (factorProjectedReading.compare firstStart lastStart tolerance positive).leftIndex ∧
      lastStart ≤ (factorProjectedReading.compare firstStart lastStart tolerance positive).rightIndex :=
  ⟨(factorProjectedReading.compare firstStart lastStart tolerance positive).left_ge,
    (factorProjectedReading.compare firstStart lastStart tolerance positive).right_ge⟩

open Purelib.Approximation.Gaussian.Name
open Purelib.Approximation.Gaussian.Name.Basic
open Purelib.Approximation.Gaussian.Logarithm.Real.Progressive

/-- The original product's first squared norm is positive. -/
private theorem squareFirstPositive : 0 < Gaussian.Norm.Basic.normSq (square.point squareSource.1) := by
  rw [squareRadiusFirstNorm]
  decide

/-- The original product's terminal squared norm is positive. -/
private theorem squareLastPositive : 0 < Gaussian.Norm.Basic.normSq (square.point squareWord.terminal.1) := by
  rw [squareRadiusLastNorm]
  exact Arithmetic.pow_pos_direct (by decide : (0 : Rational) < 25 / 9) 2

/-- The product reference is the coefficient of its positive interval from one to sixteen. -/
private theorem squareRadiusReferenceCoefficient :
    squareRadiusReferenceExpression = Line.Logarithm.intervalCoefficient 1 16 := by
  dsimp only [Line.Logarithm.intervalCoefficient, squareRadiusReferenceExpression]
  rw [squareRadiusSpan]

/-- The product's first physical squared norm is positive. -/
private theorem squareRadiusPhysicalFirstPositive : 0 < (1 : Rational) := by
  rw [squareRadiusFirstNorm.symm]
  exact squareFirstPositive

/-- The product's terminal physical squared norm is positive. -/
private theorem squareRadiusPhysicalLastPositive : 0 < (25 / 9 : Rational) ^ 2 := by
  rw [squareRadiusLastNorm.symm]
  exact squareLastPositive

/-- The product's original endpoints retain their actual denominator exclusions. -/
private theorem squareRadiusEndpointsDefined :
    square.denominatorAt squareSource.1 ≠ 0 ∧ square.denominatorAt squareWord.terminal.1 ≠ 0 :=
  ⟨(square_domain 0 (by decide) (by decide)).1, (square_domain 1 (by decide) (by decide)).1⟩

/-- Prepare the directed physical source between the product's actual endpoint norms. -/
private def squareRadiusPhysical :
    IntervalSource.Observed 1 ((25 / 9 : Rational) ^ 2)
      squareRadiusPhysicalFirstPositive squareRadiusPhysicalLastPositive :=
  IntervalSource.Observed.prepare 1 ((25 / 9 : Rational) ^ 2)
    squareRadiusPhysicalFirstPositive squareRadiusPhysicalLastPositive

/-- Retain the directed difference of the product's actual positive endpoint logarithms. -/
private def squareRadiusDifference := CoherentNamed.add
  (Positive.Coherent.positiveLog (Named.exact (coordinate ((25 / 9 : Rational) ^ 2)))
    (PositiveReal.exact _ squareRadiusPhysicalLastPositive))
  (CoherentNamed.neg (Positive.Coherent.positiveLog (Named.exact (coordinate 1))
    (PositiveReal.exact 1 squareRadiusPhysicalFirstPositive)))

/-- The original factor's initial squared norm is positive. -/
private theorem factorFirstPositive : 0 < Gaussian.Norm.Basic.normSq (curve.point source.1) := by
  rw [source_time, first_point]
  decide

/-- The original factor word's terminal squared norm is positive. -/
private theorem factorLastPositive :
    0 < Gaussian.Norm.Basic.normSq (curve.point factorWord.terminal.1) := by
  change 0 < Gaussian.Norm.Basic.normSq (curve.point target.1)
  rw [target_time, last_point]
  decide

/-- The reference polynomial is the genuine coefficient on the positive interval from one to four. -/
private theorem factorRadiusReferenceCoefficient :
    factorRadiusReferenceExpression = Line.Logarithm.intervalCoefficient 1 4 := by
  dsimp only [Line.Logarithm.intervalCoefficient, factorRadiusReferenceExpression]
  rw [show (4 : Rational) - 1 = 3 by decide]

/-- The original first norm supplies the positive physical interval's initial endpoint. -/
private theorem factorRadiusPhysicalFirstPositive : 0 < (1 : Rational) := by
  rw [factorRadiusFirstNorm.symm]
  exact factorFirstPositive

/-- The original terminal norm supplies the positive physical interval's final endpoint. -/
private theorem factorRadiusPhysicalLastPositive : 0 < (25 / 9 : Rational) := by
  rw [factorRadiusLastNorm.symm]
  exact factorLastPositive

/-- Both original word endpoints retain their actual denominator exclusions. -/
private theorem factorRadiusEndpointsDefined :
    curve.denominatorAt source.1 ≠ 0 ∧ curve.denominatorAt factorWord.terminal.1 ≠ 0 := by
  constructor
  · rw [source_time]
    exact (factor_domain 0 (by decide) (by decide)).1
  · change curve.denominatorAt target.1 ≠ 0
    rw [target_time]
    exact (factor_domain 1 (by decide) (by decide)).1

/-- Prepare a separate directed physical source between the original squared norms.

Its source, output, geometric stream and comparison are retained together;
the affine endpoint observation remains a separate original owner. -/
private def factorRadiusPhysical :
    IntervalSource.Observed 1 (25 / 9)
      factorRadiusPhysicalFirstPositive factorRadiusPhysicalLastPositive :=
  IntervalSource.Observed.prepare 1 (25 / 9)
    factorRadiusPhysicalFirstPositive factorRadiusPhysicalLastPositive

/-- Retain the directed last-minus-first expression of the two positive logarithm names. -/
private def factorRadiusDifference := CoherentNamed.add
  (Positive.Coherent.positiveLog (Named.exact (coordinate (25 / 9)))
    (PositiveReal.exact (25 / 9) factorRadiusPhysicalLastPositive))
  (CoherentNamed.neg (Positive.Coherent.positiveLog (Named.exact (coordinate 1))
    (PositiveReal.exact 1 factorRadiusPhysicalFirstPositive)))

/-- The original norm endpoints restore the affine coordinates of the retained reference. -/
private theorem factorRadiusPhysicalEndpoints :
    (1 : Rational) = 1 + (4 - 1) * factorRadiusEndpointInterval.start ∧
      (25 / 9 : Rational) = 1 + (4 - 1) * factorRadiusEndpointInterval.finish := by
  rw [factorRadiusEndpointReadings.1, factorRadiusEndpointReadings.2]
  exact ⟨by decide, by decide⟩

/-- Compare the original affine endpoint output with the separately prepared physical output.

The source uses the retained reference bounds and both actual endpoint
equations. Each side keeps its own original observation and controller. -/
private def factorRadiusPhysicalCompared : Equivalence.NamedEquivalent
    factorRadiusEndpointSource.program.output.name
    (IntervalSource.Observed.output factorRadiusPhysical).name := by
  let affine := factorRadiusEndpointSource.cast factorRadiusReferenceCoefficient rfl
  have program : affine.program = factorRadiusEndpointSource.program :=
    factorRadiusEndpointSource.cast_program factorRadiusReferenceCoefficient rfl
  have output : factorRadiusEndpointSource.program.output = affine.program.output :=
    (congrArg RefinementProgram.output program).symm
  have geometric : factorRadiusEndpointSource.program.geometric = affine.program.geometric :=
    (congrArg RefinementProgram.geometric program).symm
  have transport (before after : RefinementProgram) (same : before = after)
      (head : CoherentNamed) (view : Geometric.GeometricApproximation)
      (beforeHead : head = before.output) (afterHead : head = after.output)
      (beforeView : view = before.geometric) (afterView : view = after.geometric) :
      Program.Comparison.output_equivalent_geometric_ofObservations before head view
        beforeHead beforeView =
      Program.Comparison.output_equivalent_geometric_ofObservations after head view
        afterHead afterView := by
    cases same
    rfl
  have comparison : factorRadiusEndpointComparison =
      Program.Comparison.output_equivalent_geometric_ofObservations affine.program
        factorRadiusEndpointSource.program.output factorRadiusEndpointSource.program.geometric output geometric :=
    transport factorRadiusEndpointSource.program affine.program program.symm
      factorRadiusEndpointSource.program.output factorRadiusEndpointSource.program.geometric rfl output rfl geometric
  have bounds : RefinementProgram.RationalBounds (Line.Logarithm.intervalCoefficient 1 4) 1 4 9 :=
    factorRadiusReferenceCoefficient ▸ factorRadiusReferenceBounds
  exact Line.Logarithm.interval_affine_output_equivalent_ofObservations 1 4 (by decide)
    factorRadiusEndpointInterval 1 4 9 bounds affine
    ⟨factorRadiusEndpointWithin.1, factorRadiusEndpointWithin.2.1.trans factorRadiusEndpointWithin.2.2⟩
    ⟨factorRadiusEndpointWithin.1.trans factorRadiusEndpointWithin.2.1, factorRadiusEndpointWithin.2.2⟩
    1 (25 / 9) factorRadiusPhysicalEndpoints.1 factorRadiusPhysicalEndpoints.2 factorRadiusPhysical.source
    factorRadiusEndpointSource.program.output factorRadiusPhysical.output factorRadiusEndpointSource.program.geometric
    factorRadiusPhysical.geometric output factorRadiusPhysical.output_original geometric
    factorRadiusPhysical.geometric_original factorRadiusEndpointComparison factorRadiusPhysical.comparison
    comparison factorRadiusPhysical.comparison_original

/-- The independently prepared affine and physical outputs honor both request starts. -/
example (affineStart physicalStart : Nat) (tolerance : Rational) (positive : 0 < tolerance) :
    affineStart ≤ (factorRadiusPhysicalCompared.compare affineStart physicalStart tolerance positive).leftIndex ∧
      physicalStart ≤ (factorRadiusPhysicalCompared.compare affineStart physicalStart tolerance positive).rightIndex :=
  ⟨(factorRadiusPhysicalCompared.compare affineStart physicalStart tolerance positive).left_ge,
    (factorRadiusPhysicalCompared.compare affineStart physicalStart tolerance positive).right_ge⟩

/-- The saved word trace compares with the independently retained physical interval output. -/
private def factorRadiusPhysicalTraceCompared := factorRadiusCompared.2.trans factorRadiusPhysicalCompared

/-- The original trace and physical source also retain independent request starts. -/
example (traceStart physicalStart : Nat) (tolerance : Rational) (positive : 0 < tolerance) :
    traceStart ≤ (factorRadiusPhysicalTraceCompared.compare traceStart physicalStart tolerance positive).leftIndex ∧
      physicalStart ≤
        (factorRadiusPhysicalTraceCompared.compare traceStart physicalStart tolerance positive).rightIndex :=
  ⟨(factorRadiusPhysicalTraceCompared.compare traceStart physicalStart tolerance positive).left_ge,
    (factorRadiusPhysicalTraceCompared.compare traceStart physicalStart tolerance positive).right_ge⟩

open Purelib.Approximation.Gaussian.Logarithm.Real.Progressive.Dyadic.LineCalibration

/-- The physical interval output names the actual difference of its positive endpoint logarithms. -/
private def factorRadiusPhysicalLogCompared :=
  IntervalSource.Observed.positive_interval_output_equivalent
    DyadicIntervals.UnitCalibration.calibration DyadicTelescope.namedLogTwo rfl
    DyadicIntervals.UnitCalibration.row rfl 1 (25 / 9)
    factorRadiusPhysicalFirstPositive factorRadiusPhysicalLastPositive factorRadiusPhysical

/-- The original endpoint programme compares with the actual positive logarithm difference. -/
private def factorRadiusPositiveEndpointCompared :=
  Word.Oriented.radius_positive_endpoint_ofObservations
    (unitCalibration := DyadicIntervals.UnitCalibration.calibration)
    (unitPeriodName := DyadicTelescope.namedLogTwo) (unitPeriodOriginal := rfl)
    (unitRow := DyadicIntervals.UnitCalibration.row) (unitRowOriginal := rfl)
    factorWord factorRadiusNumerator factorRadiusDenominator factorRadiusNumeratorOriginal
    factorRadiusDenominatorOriginal 1 4 (1 / 3) (by decide) (by decide)
    factorRadiusReferenceExpression 1 4 9 factorRadiusReferenceBounds factorRadiusReferenceCoefficient
    factorRadiusEndpointInterval rfl rfl factorRadiusEndpointInside 1 4
    (((factorRadiusEndpointInterval.finish - factorRadiusEndpointInterval.start) *
      (factorRadiusEndpointInterval.finish - factorRadiusEndpointInterval.start)) * 9)
    factorRadiusEndpointSource factorRadiusEndpointSource.program.geometric
    factorRadiusEndpointSource.program.output rfl rfl factorRadiusEndpointComparison rfl
    1 (25 / 9) factorRadiusFirstNorm.symm factorRadiusLastNorm.symm
    factorRadiusEndpointsDefined.1 factorRadiusEndpointsDefined.2
    factorRadiusPhysicalFirstPositive factorRadiusPhysicalLastPositive factorRadiusPhysical
    factorRadiusDifference rfl factorRadiusPhysicalLogCompared HEq.rfl

/-- The positive endpoint comparison retains both independently chosen request starts. -/
example (endpointStart differenceStart : Nat) (tolerance : Rational) (positive : 0 < tolerance) :
    endpointStart ≤
        (factorRadiusPositiveEndpointCompared.compare endpointStart differenceStart tolerance positive).leftIndex ∧
      differenceStart ≤
        (factorRadiusPositiveEndpointCompared.compare endpointStart differenceStart tolerance positive).rightIndex :=
  ⟨(factorRadiusPositiveEndpointCompared.compare endpointStart differenceStart tolerance positive).left_ge,
    (factorRadiusPositiveEndpointCompared.compare endpointStart differenceStart tolerance positive).right_ge⟩

/-- The saved radius pair and physical endpoint factory compare the original trace with that difference. -/
private def factorRadiusPositiveTraceCompared :=
  Word.Oriented.radius_trace_outputs_ofObservations
    (unitCalibration := DyadicIntervals.UnitCalibration.calibration)
    (unitPeriodName := DyadicTelescope.namedLogTwo) (unitPeriodOriginal := rfl)
    (unitRow := DyadicIntervals.UnitCalibration.row) (unitRowOriginal := rfl)
    factorWord factorConjugatedDifferential factorRadiusDifferential factorRadiusNumerator factorRadiusDenominator
    factorRadiusNumeratorDerivative factorRadiusDenominatorDerivative factorRadiusNumeratorOriginal
    factorRadiusDenominatorOriginal rfl rfl 1 4 (1 / 3) (by decide) (by decide)
    factorRadiusReferenceExpression 1 4 9 factorRadiusReferenceBounds factorRadiusReference rfl
    (fun time lower upper => by
      rw [factorRadiusKernel time lower upper, show (4 - 1 : Rational) = 3 by decide])
    factorWordSingletons factorRadiusInside factorRadiusTangentBound factorRadiusDisplacementBound
    factorRadiusRemainderBound factorRadiusTangent_le factorRadiusDisplacement factorRadiusRemainder
    factorRadiusEndpointInterval rfl rfl factorRadiusEndpointInside 1 4
    (((factorRadiusEndpointInterval.finish - factorRadiusEndpointInterval.start) *
      (factorRadiusEndpointInterval.finish - factorRadiusEndpointInterval.start)) * 9) factorRadiusEndpointSource
    factorRadiusReferenceCell factorRadiusReferenceCellOriginal factorRadiusReferencePrimitive
    factorRadiusReferencePrimitiveOriginal (factorWord.primitiveTo factorWord.terminal rfl) rfl factorIntegral
    factorGeometric factorRadiusEndpointSource.program.geometric factorRadiusTrace
    factorRadiusEndpointSource.program.output
    rfl factorSourceComparison rfl rfl rfl factorRadiusEndpointComparison rfl rfl factorRadiusPayment rfl
    factorRadiusCompared rfl factorRadiusReferenceCoefficient 1 (25 / 9)
    factorRadiusFirstNorm.symm factorRadiusLastNorm.symm
    factorRadiusEndpointsDefined.1 factorRadiusEndpointsDefined.2
    factorRadiusPhysicalFirstPositive factorRadiusPhysicalLastPositive factorRadiusPhysical
    (PeriodMatrix.geometricNamed factorRadiusTrace) factorRadiusDifference rfl rfl
    factorRadiusPhysicalLogCompared HEq.rfl factorRadiusPositiveEndpointCompared HEq.rfl

/-- The original trace and positive logarithm difference keep independent request starts. -/
example (traceStart differenceStart : Nat) (tolerance : Rational) (positive : 0 < tolerance) :
    traceStart ≤
        (factorRadiusPositiveTraceCompared.2.compare traceStart differenceStart tolerance positive).leftIndex ∧
      differenceStart ≤
        (factorRadiusPositiveTraceCompared.2.compare traceStart differenceStart tolerance positive).rightIndex :=
  ⟨(factorRadiusPositiveTraceCompared.2.compare traceStart differenceStart tolerance positive).left_ge,
    (factorRadiusPositiveTraceCompared.2.compare traceStart differenceStart tolerance positive).right_ge⟩

/-- The physical interval output names the actual difference of its positive endpoint logarithms. -/
private def squareRadiusPhysicalLogCompared :=
  IntervalSource.Observed.positive_interval_output_equivalent
    DyadicIntervals.UnitCalibration.calibration DyadicTelescope.namedLogTwo rfl
    DyadicIntervals.UnitCalibration.row rfl 1 ((25 / 9 : Rational) ^ 2)
    squareRadiusPhysicalFirstPositive squareRadiusPhysicalLastPositive squareRadiusPhysical

/-- The original endpoint programme compares with the actual positive logarithm difference. -/
private def squareRadiusPositiveEndpointCompared :=
  Word.Oriented.radius_positive_endpoint_ofObservations
    (unitCalibration := DyadicIntervals.UnitCalibration.calibration)
    (unitPeriodName := DyadicTelescope.namedLogTwo) (unitPeriodOriginal := rfl)
    (unitRow := DyadicIntervals.UnitCalibration.row) (unitRowOriginal := rfl)
    squareWord squareRadiusNumerator squareRadiusDenominator squareRadiusNumeratorOriginal
    squareRadiusDenominatorOriginal 1 16 (1 / 15) (by decide) squareRadiusScaleOriginal
    squareRadiusReferenceExpression 1 16 225 squareRadiusReferenceBounds squareRadiusReferenceCoefficient
    squareRadiusEndpointInterval rfl rfl squareRadiusEndpointInside 1 16
    (((squareRadiusEndpointInterval.finish - squareRadiusEndpointInterval.start) *
      (squareRadiusEndpointInterval.finish - squareRadiusEndpointInterval.start)) * 225)
    squareRadiusEndpointSource squareRadiusEndpointSource.program.geometric
    squareRadiusEndpointSource.program.output rfl rfl squareRadiusEndpointComparison rfl
    1 ((25 / 9 : Rational) ^ 2) squareRadiusFirstNorm.symm squareRadiusLastNorm.symm
    squareRadiusEndpointsDefined.1 squareRadiusEndpointsDefined.2
    squareRadiusPhysicalFirstPositive squareRadiusPhysicalLastPositive squareRadiusPhysical
    squareRadiusDifference rfl squareRadiusPhysicalLogCompared HEq.rfl

/-- The positive endpoint comparison retains both independently chosen request starts. -/
example (endpointStart differenceStart : Nat) (tolerance : Rational) (positive : 0 < tolerance) :
    endpointStart ≤
        (squareRadiusPositiveEndpointCompared.compare endpointStart differenceStart tolerance positive).leftIndex ∧
      differenceStart ≤
        (squareRadiusPositiveEndpointCompared.compare endpointStart differenceStart tolerance positive).rightIndex :=
  ⟨(squareRadiusPositiveEndpointCompared.compare endpointStart differenceStart tolerance positive).left_ge,
    (squareRadiusPositiveEndpointCompared.compare endpointStart differenceStart tolerance positive).right_ge⟩

/-- The saved radius pair and physical endpoint factory compare the original trace with that difference. -/
private def squareRadiusPositiveTraceCompared :=
  Word.Oriented.radius_trace_outputs_ofObservations
    (unitCalibration := DyadicIntervals.UnitCalibration.calibration)
    (unitPeriodName := DyadicTelescope.namedLogTwo) (unitPeriodOriginal := rfl)
    (unitRow := DyadicIntervals.UnitCalibration.row) (unitRowOriginal := rfl)
    squareWord squareConjugatedDifferential squareRadiusDifferential squareRadiusNumerator squareRadiusDenominator
    squareRadiusNumeratorDerivative squareRadiusDenominatorDerivative squareRadiusNumeratorOriginal
    squareRadiusDenominatorOriginal rfl rfl 1 16 (1 / 15) (by decide) squareRadiusScaleOriginal
    squareRadiusReferenceExpression 1 16 225 squareRadiusReferenceBounds squareRadiusReference rfl
    squareRadiusKernelOriginal
    squareWordSingletons squareRadiusInside squareRadiusTangentBound squareRadiusDisplacementBound
    squareRadiusRemainderBound squareRadiusTangent_le squareRadiusDisplacement squareRadiusRemainder
    squareRadiusEndpointInterval rfl rfl squareRadiusEndpointInside 1 16
    (((squareRadiusEndpointInterval.finish - squareRadiusEndpointInterval.start) *
      (squareRadiusEndpointInterval.finish - squareRadiusEndpointInterval.start)) * 225) squareRadiusEndpointSource
    squareRadiusReferenceCell squareRadiusReferenceCellOriginal squareRadiusReferencePrimitive
    squareRadiusReferencePrimitiveOriginal (squareWord.primitiveTo squareWord.terminal rfl) rfl squareIntegral
    squareGeometric squareRadiusEndpointSource.program.geometric squareRadiusTrace
    squareRadiusEndpointSource.program.output
    rfl squareSourceComparison rfl rfl rfl squareRadiusEndpointComparison rfl rfl squareRadiusPayment rfl
    squareRadiusCompared rfl squareRadiusReferenceCoefficient 1 ((25 / 9 : Rational) ^ 2)
    squareRadiusFirstNorm.symm squareRadiusLastNorm.symm
    squareRadiusEndpointsDefined.1 squareRadiusEndpointsDefined.2
    squareRadiusPhysicalFirstPositive squareRadiusPhysicalLastPositive squareRadiusPhysical
    (PeriodMatrix.geometricNamed squareRadiusTrace) squareRadiusDifference rfl rfl
    squareRadiusPhysicalLogCompared HEq.rfl squareRadiusPositiveEndpointCompared HEq.rfl

/-- The original trace and positive logarithm difference keep independent request starts. -/
example (traceStart differenceStart : Nat) (tolerance : Rational) (positive : 0 < tolerance) :
    traceStart ≤
        (squareRadiusPositiveTraceCompared.2.compare traceStart differenceStart tolerance positive).leftIndex ∧
      differenceStart ≤
        (squareRadiusPositiveTraceCompared.2.compare traceStart differenceStart tolerance positive).rightIndex :=
  ⟨(squareRadiusPositiveTraceCompared.2.compare traceStart differenceStart tolerance positive).left_ge,
    (squareRadiusPositiveTraceCompared.2.compare traceStart differenceStart tolerance positive).right_ge⟩

/-- The initial potential retains the actual factor endpoint and initial scan observation. -/
private def factorFirstPotential := CoherentNamed.add
  (CoherentNamed.mul (CoherentNamed.Coherence.exact Gaussian.Constants.half)
    (Positive.Coherent.positiveLog (Named.exact (coordinate (Gaussian.Norm.Basic.normSq (curve.point source.1))))
      (PositiveReal.exact _ factorFirstPositive)))
  (CoherentNamed.mul (CoherentNamed.Coherence.exact Gaussian.Constants.imaginaryUnit) factorFirstObservation.fold.1)

/-- The terminal potential retains the actual factor endpoint and terminal scan observation. -/
private def factorLastPotential := CoherentNamed.add
  (CoherentNamed.mul (CoherentNamed.Coherence.exact Gaussian.Constants.half)
    (Positive.Coherent.positiveLog
      (Named.exact (coordinate (Gaussian.Norm.Basic.normSq (curve.point factorWord.terminal.1))))
      (PositiveReal.exact _ factorLastPositive)))
  (CoherentNamed.mul (CoherentNamed.Coherence.exact Gaussian.Constants.imaginaryUnit) factorLastObservation.fold.1)

/-- The complex period retains the original canonical four-quarter fold. -/
private def factorComplexPeriod := CoherentNamed.mul
  (CoherentNamed.Coherence.exact Gaussian.Constants.imaginaryUnit) factorPeriodFold.1

/-- The angular comparison follows the retained cover, stage controllers and independent scanner. -/
private def factorAngularCompared :=
  ((factorCoveredPair.2.trans factorStageSourceController).trans factorRadialMeaning).trans factorCanonicalScanner

/-- Adopt the original angular factory on the retained source, banks and scanner. -/
private def factorAngularFactory : Equivalence.NamedEquivalent
    (PeriodMatrix.geometricNamed factorProjected).name factorCanonicalScanOutput.name :=
  Word.Oriented.imaginary_canonical_output_ofObservations
    (prepared := factorPrepared) (word := factorWord) (positions := factorWord.positions) (positionsOriginal := rfl)
    (partials := factorPartials) (partialsOriginal := rfl) (raw := factorRaw) (rawOriginal := rfl)
    (path := factorWord.primitiveTo factorWord.terminal rfl) (pathOriginal := rfl) (integral := factorIntegral)
    (sourceGeometric := factorGeometric) (referenceGeometric := factorCoverSources.whole.program.geometric)
    (projected := factorProjected) (bank := factorCoverSources) (leafOutput := factorCoverSources.outputSum)
    (stageCount := factorLeaves.length) (stageCurves := factorChords.pairedCurves)
    (stageIntervals := factorChords.pairedIntervals) (stagePreparations := factorChords.pairedPreparations)
    (stageImaginary := factorSlopeAxes) (stagePrograms := fun index side => (factorSlopePrograms index) side)
    (stageVertex := Canonical) (stagePoint := fun point => point)
    (stageStarts := factorChords.first) (stageFinishes := factorChords.last)
    (stageFirstPoints := factorChords.first) (stageLastPoints := factorChords.last)
    (stageRadialCurves := factorChords.curves) (stageRadialWhole := factorChords.preparations)
    (stageRadialPartitions := factorRadialPartitions) (stageRadialPhysical := factorRadialPhysicals)
    (stageRadialPrograms := factorRadialPrograms) (stageChordPrograms := factorChordPrograms)
    (stageWord := factorChords.positions) (stageRadialOccurrences := factorRadialOccurrences)
    (stageChordOutput := factorChordOutput) (stageRadialOutput := factorRadialOutput)
    (canonicalChords := factorChords) (canonicalWhole := factorWhole)
    (sourceMeaning := factorSourceMeaning) (coverComparison := factorCoverComparison)
    (coveredPair := factorCoveredPair)
    (stageSourceComparison := factorStageSourceComparison) (stageRadialComparison := factorRadialComparison)
    (stageSourceController := factorStageSourceController) (stageRadialController := factorRadialMeaning)
    (wholeProjected := (factorCoveredPair.2.trans factorStageSourceController).trans factorRadialMeaning)
    (canonicalScanner := factorCanonicalScanner) (canonicalReading := factorCanonicalScanOutput)
    (canonicalReadingOriginal := rfl)
    (stageRadialFields := factorRadialComparisonOriginal) (stageSourceFields := factorStageSourceComparisonFields)
    (stageRadialInventory := factorRadialOccurrencesOriginal)
    (stageChordProgramsOriginal := factorChordProgramOriginal)
    (stageRadialProgramsOriginal := factorRadialProgramOriginal)
    (stageRadialPhysicalOriginal := factorRadialPhysicalOriginal) (stageRadialBanks := factorRadial)
    (stageRadialCurvesOriginal := factorChords.curves_original)
    (stagePointFirstOriginal := fun _ => rfl) (stagePointLastOriginal := fun _ => rfl)
    (sourceMeaningOriginal := rfl) (coverComparisonOriginal := rfl)
    (stageSourceComparisonOriginal := factorStageSourceComparisonOriginal)
    (stageRadialComparisonOriginal := factorRadialComparisonFactoryOriginal)
    (stageSourceControllerOriginal := rfl) (stageRadialControllerOriginal := rfl)
    (canonicalScannerOriginal := rfl) (coveredPairOriginal := rfl) (wholeProjectedOriginal := rfl)

/-- The reconstructed source output keeps the original radius and angular operands. -/
private def factorReconstructedOutput := CoherentNamed.add
  (CoherentNamed.mul (CoherentNamed.Coherence.exact Gaussian.Constants.half) factorRadiusDifference)
  (CoherentNamed.mul (CoherentNamed.Coherence.exact Gaussian.Constants.imaginaryUnit) factorCanonicalScanOutput)

/-- Reconstruct the original integral from its paid radius and independently scanned angular observations. -/
private def factorReconstructed := Coherent.Comparison.coherentFromParts_ofObservations
  factorIntegral.output factorRadiusDifference factorCanonicalScanOutput factorReconstructedOutput
  factorGeometric factorRadiusTrace factorProjected rfl rfl factorSourceComparison
  factorRadiusPositiveTraceCompared.2 factorAngularCompared rfl

/-- The first positive logarithm uses the actual first norm and its positivity proof. -/
private def factorFirstLog := Positive.Coherent.positiveLog
  (Named.exact (coordinate (Gaussian.Norm.Basic.normSq (curve.point source.1))))
  (PositiveReal.exact _ factorFirstPositive)

/-- The last positive logarithm uses the actual terminal norm and its positivity proof. -/
private def factorLastLog := Positive.Coherent.positiveLog
  (Named.exact (coordinate (Gaussian.Norm.Basic.normSq (curve.point factorWord.terminal.1))))
  (PositiveReal.exact _ factorLastPositive)

/-- The physical difference retains the same last-minus-first positive logarithm names. -/
private theorem factorRadiusDifferenceOriginal :
    factorRadiusDifference = CoherentNamed.add factorLastLog (CoherentNamed.neg factorFirstLog) := by
  have sameLog (a b : Rational) (positiveA : 0 < a) (positiveB : 0 < b) (same : a = b) :
      Positive.Coherent.positiveLog (Named.exact (coordinate a)) (PositiveReal.exact a positiveA) =
        Positive.Coherent.positiveLog (Named.exact (coordinate b)) (PositiveReal.exact b positiveB) := by
    cases same
    rfl
  exact congrArg₂ CoherentNamed.add
    (sameLog (25 / 9) _ factorRadiusPhysicalLastPositive factorLastPositive factorRadiusLastNorm.symm)
    (congrArg CoherentNamed.neg
      (sameLog 1 _ factorRadiusPhysicalFirstPositive factorFirstPositive factorRadiusFirstNorm.symm))

/-- Group the reconstructed radius and angular pieces against the retained endpoint potentials. -/
private def factorGrouped := Word.Oriented.canonicalGrouping factorFirstLog factorLastLog factorRadiusDifference
  factorFirstObservation.fold.1 factorLastObservation.fold.1 factorCanonicalScanOutput factorPeriodFold.1
  factorComplexPeriod factorFirstPotential factorLastPotential factorReconstructedOutput
  factorWhole.traversal.crossings factorRadiusDifferenceOriginal rfl rfl rfl rfl rfl

/-- The first endpoint name is the retained positive norm name at the computed value one. -/
private theorem factorFirstLogOriginal : factorFirstLog = Positive.Coherent.positiveLog
    (Named.exact (coordinate 1)) (PositiveReal.exact 1 factorRadiusPhysicalFirstPositive) := by
  have sameLog (a b : Rational) (positiveA : 0 < a) (positiveB : 0 < b) (same : a = b) :
      Positive.Coherent.positiveLog (Named.exact (coordinate a)) (PositiveReal.exact a positiveA) =
        Positive.Coherent.positiveLog (Named.exact (coordinate b)) (PositiveReal.exact b positiveB) := by
    cases same
    rfl
  exact sameLog _ 1 factorFirstPositive factorRadiusPhysicalFirstPositive factorRadiusFirstNorm

/-- The first physical cut is the original unit point. -/
private theorem factorUnitCut : factorCuts 0 = 1 := by
  rw [factorInitialCut, factorWhole.start_eq, factorPrepared.edge_start, first_point]

/-- The original independently scanned direction is the positive unit ray. -/
private theorem factorUnitPhase : factorWhole.traversal.initial.direction.value = ⟨1, 0⟩ := by
  rw [factorInitialPhase, factorUnitCut]
  decide

/-- The original raw endpoint fold compares its saved output and geometry. -/
private def factorFirstRawCompared := Endpoint.folds_equivalent factorCanonical
  factorFirstObservation.initial.quadrant factorFirstObservation.initial.program factorQuarterHeads
  factorFirstObservation.head (fun entry => vectorOfFn_apply _ entry) factorFirstObservation.head_eq
  factorFirstObservation.raw factorFirstObservation.raw_output factorFirstObservation.raw_geometric

/-- The saved first observation is exactly the adoption of its own caches. -/
private theorem factorFirstObservationOriginal : factorFirstObservation = Endpoint.Observation.ofCaches
    factorFirstObservation.initial factorFirstObservation.head factorFirstObservation.head_eq factorFirstObservation.raw
    factorFirstObservation.raw_output factorFirstObservation.raw_geometric factorFirstObservation.fold
    factorFirstObservation.fold_eq := by
  generalize factorFirstObservation = actual
  rcases actual with ⟨initial, ⟨⟨head, head_eq⟩, ⟨⟨raw, raw_output, raw_geometric⟩, ⟨fold, fold_eq⟩⟩⟩⟩
  rw [Endpoint.Observation.ofCaches_original]
  rfl

/-- The original first endpoint fold is zero at the independently checked unit ray. -/
private def factorFirstEndpointZero : Equivalence.NamedEquivalent factorFirstObservation.fold.1.name
    (CoherentNamed.Coherence.exact 0).name :=
  Endpoint.Observation.zero_ofComparison factorCanonical factorCanonical.periodProgram rfl factorPeriodFold rfl
    factorWhole.traversal.initial.direction factorUnitPhase factorFirstObservation
    (factorEndpointCompared factorFirstObservation)

/-- The original positive-log cache is zero at the proved unit norm. -/
private def factorFirstLogZero : Equivalence.NamedEquivalent factorFirstLog.name
    (CoherentNamed.Coherence.exact 0).name :=
  Positive.Coherent.one_ofOutput factorRadiusPhysicalFirstPositive factorFirstLog factorFirstLogOriginal

/-- The actual unit anchor output is zero by its own local programme. -/
private def factorUnitSeedZero : Equivalence.NamedEquivalent Chart.Anchor.Unit.exactOneAnchor.output.name
    (CoherentNamed.Coherence.exact 0).name :=
  (Arithmetic.Add.coherentAdd_zero_right _).trans
    (Chart.Primitive.localOutput_zero 1 Chart.Anchor.Unit.exactOneAnchor.chart (of_decide_eq_true rfl))

/-- The original potential uses the same two completed zero comparisons. -/
private def factorFirstPotentialZero : Equivalence.NamedEquivalent factorFirstPotential.name
    (CoherentNamed.Coherence.exact 0).name :=
  Word.Oriented.unitPotentialZero factorFirstLog factorFirstObservation.fold.1 factorFirstPotential rfl
    factorFirstLogZero factorFirstEndpointZero

/-- Calibrate the actual first potential against the independent unit anchor. -/
private def factorUnitCalibration : Equivalence.NamedEquivalent factorFirstPotential.name
    Chart.Anchor.Unit.exactOneAnchor.output.name :=
  Word.Oriented.unit_potential_ofObservations factorCanonical factorCanonical.periodProgram rfl factorPeriodFold rfl rfl
    factorWhole.traversal.initial.direction factorUnitPhase
    factorFirstObservation.initial factorFirstObservation.head factorFirstObservation.head_eq factorFirstObservation.raw
    factorFirstObservation.raw_output factorFirstObservation.raw_geometric factorFirstObservation.fold
    factorFirstObservation.fold_eq factorFirstObservation factorFirstObservationOriginal rfl
    factorQuarterHeads (fun entry => vectorOfFn_apply _ entry) factorFirstRawCompared rfl
    factorPeriodCompared rfl (factorEndpointCompared factorFirstObservation) rfl
    factorRadiusPhysicalFirstPositive factorFirstLog factorFirstLogOriginal factorFirstLogZero rfl
    factorFirstEndpointZero rfl factorUnitSeedZero rfl factorFirstPotential rfl factorFirstPotentialZero rfl

/-- The calibration retains the original unit, period and endpoint programmes. -/
private theorem factorUnitOriginal : SourceReading.UnitOriginal factorFirstPotential factorUnitCalibration :=
  @SourceReading.UnitOriginal.ofObservations factorCanonical factorCanonical.periodProgram rfl factorPeriodFold rfl rfl
    factorWhole.traversal.initial.direction factorUnitPhase
    factorFirstObservation.initial factorFirstObservation.head factorFirstObservation.head_eq factorFirstObservation.raw
    factorFirstObservation.raw_output factorFirstObservation.raw_geometric factorFirstObservation.fold
    factorFirstObservation.fold_eq factorFirstObservation factorFirstObservationOriginal rfl
    factorQuarterHeads (fun entry => vectorOfFn_apply _ entry) factorFirstRawCompared rfl
    factorPeriodCompared rfl (factorEndpointCompared factorFirstObservation) rfl
    factorRadiusPhysicalFirstPositive factorFirstLog factorFirstLogOriginal factorFirstLogZero rfl
    factorFirstEndpointZero rfl factorUnitSeedZero rfl factorFirstPotential rfl factorFirstPotentialZero rfl
    factorUnitCalibration rfl

/-- The factor's actual source point is nonzero. -/
private theorem factorSourceNonzero : curve.point source.1 ≠ 0 := by
  rw [source_time, first_point]
  decide

/-- The empty word starts at the same original factor source. -/
private def factorEmptyWord : Word differential source [] := .nil source factorSourceNonzero

/-- The original empty word retains its own completed Integral. -/
private def factorEmptyIntegral : PrimitivePath.Integral factorEmptyWord.primitive :=
  factorEmptyWord.primitive.prepareIntegral

/-- Prepare the original differential on its zero-width initial interval. -/
private def factorEmptyPrepared := Turning.Prepared.ofDifferential differential 0 0

/-- Run the finite scanner on the actual prepared factor interval. -/
private def factorEmptyAttempt := Polynomial.Dense.Rational.CauchyIndex.Events.Prepare.cauchyEventResolution?
  factorEmptyPrepared.edge.realPart factorEmptyPrepared.edge.imagPart ⟨0, 0, by decide⟩

/-- The actual bounded scan succeeds on the zero-width factor interval. -/
private theorem factorEmptySuccess : factorEmptyAttempt.isSome = true := by decide

/-- Retain the successful independent scan rather than choosing its winding. -/
private def factorEmptyScan : Winding.Comparison factorEmptyPrepared.edge 1 :=
  Winding.Comparison.ofResolution (by decide) factorEmptyPrepared.edge_start.symm factorEmptyPrepared.edge_stop.symm
    (.cell (factorEmptyAttempt.get factorEmptySuccess))

/-- The original empty word proves the independent scan has no crossings. -/
private theorem factorEmptyCrossings : factorEmptyScan.traversal.crossings = 0 :=
  Word.nil_crossings (differential := differential) source factorSourceNonzero factorEmptyPrepared factorEmptyScan
    source_time source_time

/-- The empty-word source certificate retains the original potential and complex period. -/
private def factorEmptyReading := SourceReading.ofEmptyWord source factorSourceNonzero factorEmptyIntegral
  factorFirstPotential factorComplexPeriod factorEmptyPrepared factorEmptyScan source_time source_time rfl

/-- Each heterogeneous step retains its own original path and Integral. -/
private abbrev FactorChunk (first last : BranchAt curve) :=
  (path : PrimitivePath (BranchAt.output first) (BranchAt.output last)) × PrimitivePath.Integral path

/-- Read the path retained by a factor chunk. -/
private def factorPathSource {first last : BranchAt curve} (step : FactorChunk first last) := step.1

/-- Read the integral retained by the same factor chunk. -/
private def factorObserved {first last : BranchAt curve} (step : FactorChunk first last) :
    PrimitivePath.Integral (factorPathSource step) := step.2

/-- The singleton path retains the original empty Integral at the actual factor source. -/
private def factorEmptyPath : Data.List.Path FactorChunk (fun _ => True) source [source] :=
  .cons ⟨factorEmptyWord.primitive, factorEmptyIntegral⟩ (.nil _ True.intro)

/-- Complete the original empty source with its actual FTC and unit calibration. -/
private def factorEmptyFinishedReading := Endpoint.Reading.finish_ofComparisons factorEmptyIntegral.output
  factorFirstPotential factorFirstPotential factorComplexPeriod (BranchAt.output source) (BranchAt.output source)
  factorEmptyScan.traversal.crossings factorEmptyReading.comparison
  (factorEmptyIntegral.comparison.trans
    (Arithmetic.Add.coherentAdd_comm (CoherentNamed.neg (BranchAt.output source)) (BranchAt.output source)))
  (Word.Oriented.unitSeedCalibration (BranchAt.output source) factorFirstPotential factorSeedOriginal
    factorUnitCalibration)

/-- Certify the same singleton source and its actual finished controller. -/
private def factorEmptyFinished := SourceReading.Finished.ofIntegral
  (endpoint := BranchAt.output) (source := fun step : FactorChunk _ _ => step.1)
  (observed := fun step : FactorChunk _ _ => step.2) (path := factorEmptyPath)
  (potential := factorFirstPotential) (period := factorComplexPeriod) (count := factorEmptyScan.traversal.crossings)
  (step := ⟨factorEmptyWord.primitive, factorEmptyIntegral⟩) (included := True.intro) (pathOriginal := HEq.rfl)
  (initialPotential := factorFirstPotential) (reading := factorEmptyReading.comparison)
  (sourceOriginal := factorEmptyReading.original) (whole := factorEmptyIntegral.comparison) (wholeOriginal := rfl)
  (calibration := factorUnitCalibration) (calibrationOriginal := factorUnitOriginal)
  (seedOriginal := factorSeedOriginal) (actual := factorEmptyFinishedReading) (actualOriginal := rfl)

/-- The original initial winding is zero, as is the independently scanned prefix count. -/
private theorem factorEmptyCount : factorEmptyScan.traversal.crossings = factorInitial.winding := by
  rw [factorEmptyCrossings]
  rfl

/-- The completed prefix retains the same original potential, period and initial winding. -/
example : SourceReading.Finished BranchAt.output (fun step : FactorChunk _ _ => step.1)
    (fun step : FactorChunk _ _ => step.2) factorEmptyPath factorFirstPotential factorComplexPeriod
    factorInitial.winding := by
  rw [← factorEmptyCount]
  exact factorEmptyFinished

/-- The terminal name is the retained positive norm name at the computed terminal value. -/
private theorem factorLastLogOriginal : factorLastLog = Positive.Coherent.positiveLog
    (Named.exact (coordinate (25 / 9))) (PositiveReal.exact (25 / 9) factorRadiusPhysicalLastPositive) := by
  have sameLog (a b : Rational) (positiveA : 0 < a) (positiveB : 0 < b) (same : a = b) :
      Positive.Coherent.positiveLog (Named.exact (coordinate a)) (PositiveReal.exact a positiveA) =
        Positive.Coherent.positiveLog (Named.exact (coordinate b)) (PositiveReal.exact b positiveB) := by
    cases same
    rfl
  exact sameLog _ (25 / 9) factorLastPositive factorRadiusPhysicalLastPositive factorRadiusLastNorm

/-- Both original occurrences retain the same physical parameter map. -/
private theorem secondMapOriginal (index : Fin 1) :
    Cell.Oriented.map (secondWord.step index) = Cell.Oriented.map (factorWord.step index) := by
  rw [onlyIndex index]
  exact cell_map.symm

/-- The second occurrence reads the same radius tables at its actual physical parameter. -/
private theorem secondRadiusValueOriginal (index : Fin 1) (time : Rational) :
    Cell.Oriented.radiusValue factorRadiusNumerator factorRadiusDenominator 1 (1 / 3)
      (secondWord.step index) time =
    Cell.Oriented.radiusValue factorRadiusNumerator factorRadiusDenominator 1 (1 / 3)
      (factorWord.step index) time := by
  rw [Cell.Oriented.radiusValue_eq, Cell.Oriented.radiusValue_eq, secondMapOriginal]

/-- The second occurrence retains the same formal map derivative in its radius tangent. -/
private theorem secondRadiusTangentOriginal (index : Fin 1) (time : Rational) :
    Cell.Oriented.radiusTangent factorRadiusNumerator factorRadiusDenominator factorRadiusNumeratorDerivative
      factorRadiusDenominatorDerivative (1 / 3) (secondWord.step index) time =
    Cell.Oriented.radiusTangent factorRadiusNumerator factorRadiusDenominator factorRadiusNumeratorDerivative
      factorRadiusDenominatorDerivative (1 / 3) (factorWord.step index) time := by
  rw [Cell.Oriented.radiusTangent_eq, Cell.Oriented.radiusTangent_eq, secondMapOriginal]

/-- The second occurrence's normalized radius stays in the unit interval. -/
private theorem secondRadiusInside (index : Fin 1) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    0 ≤ Cell.Oriented.radiusValue factorRadiusNumerator factorRadiusDenominator 1 (1 / 3)
      (secondWord.step index) time ∧
    Cell.Oriented.radiusValue factorRadiusNumerator factorRadiusDenominator 1 (1 / 3)
      (secondWord.step index) time ≤ 1 := by
  rw [secondRadiusValueOriginal]
  exact factorRadiusInside index time lower upper

/-- The second occurrence's actual tangent satisfies the shared scalar radius bound. -/
private theorem secondRadiusTangent_le (index : Fin 1) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    Cell.Oriented.radiusTangent factorRadiusNumerator factorRadiusDenominator factorRadiusNumeratorDerivative
      factorRadiusDenominatorDerivative (1 / 3) (secondWord.step index) time ^ 2 ≤ factorRadiusTangentBound index := by
  rw [secondRadiusTangentOriginal]
  exact factorRadiusTangent_le index time lower upper

/-- The second occurrence's radius displacement satisfies the retained scalar bound. -/
private theorem secondRadiusDisplacement (index : Fin 1) (x y : Rational)
    (xLower : 0 ≤ x) (xUpper : x ≤ 1) (yLower : 0 ≤ y) (yUpper : y ≤ 1) :
    (Cell.Oriented.radiusValue factorRadiusNumerator factorRadiusDenominator 1 (1 / 3) (secondWord.step index) x -
      Cell.Oriented.radiusValue factorRadiusNumerator factorRadiusDenominator 1 (1 / 3)
        (secondWord.step index) y) ^ 2 ≤ factorRadiusDisplacementBound index * (x - y) ^ 2 := by
  rw [secondRadiusValueOriginal, secondRadiusValueOriginal]
  exact factorRadiusDisplacement index x y xLower xUpper yLower yUpper

/-- The second occurrence's radius tangent pays the retained second-order remainder. -/
private theorem secondRadiusRemainder (index : Fin 1) (x y : Rational)
    (xLower : 0 ≤ x) (xUpper : x ≤ 1) (yLower : 0 ≤ y) (yUpper : y ≤ 1) :
    (Cell.Oriented.radiusValue factorRadiusNumerator factorRadiusDenominator 1 (1 / 3) (secondWord.step index) x -
      Cell.Oriented.radiusValue factorRadiusNumerator factorRadiusDenominator 1 (1 / 3) (secondWord.step index) y -
      Cell.Oriented.radiusTangent factorRadiusNumerator factorRadiusDenominator factorRadiusNumeratorDerivative
        factorRadiusDenominatorDerivative (1 / 3) (secondWord.step index) y * (x - y)) ^ 2 ≤
      factorRadiusRemainderBound index * (x - y) ^ 4 := by
  rw [secondRadiusValueOriginal, secondRadiusValueOriginal, secondRadiusTangentOriginal]
  exact factorRadiusRemainder index x y xLower xUpper yLower yUpper

/-- The trace is formed from the original factor integral's geometric fold. -/
private def secondRadiusTrace := secondGeometric.add secondGeometric.conj

/-- The word payment is computed from the original positions and their bounds. -/
private def secondRadiusPayment : Rational :=
  (secondWord.positions.length : Rational) * Algebra.FiniteSum.Rational.Squares.coordinateSum
    (secondWord.positions.map (fun index => 4 * (factorRadiusTangentBound index * factorRadiusReference.errorScale +
      4 * (Cell.Oriented.primitive (secondWord.step index)).program.errorScale)))

/-- Prepare the original word's radius comparison through its actual all-time bounds.

The source and endpoint comparisons retain the original integral and the
restricted endpoint program, while the payment uses the original positions. -/
private def secondRadiusCompared := Word.Oriented.radius_interval_outputs_ofObservations secondWord
  factorConjugatedDifferential factorRadiusDifferential factorRadiusNumerator factorRadiusDenominator
  factorRadiusNumeratorDerivative factorRadiusDenominatorDerivative factorRadiusNumeratorOriginal
  factorRadiusDenominatorOriginal rfl rfl 1 4 (1 / 3) (by decide) (by decide)
  factorRadiusReferenceExpression 1 4 9 factorRadiusReferenceBounds factorRadiusReference rfl
  (fun time lower upper => by
    rw [factorRadiusKernel time lower upper, show (4 - 1 : Rational) = 3 by decide])
  secondWordSingletons secondRadiusInside factorRadiusTangentBound factorRadiusDisplacementBound
  factorRadiusRemainderBound secondRadiusTangent_le secondRadiusDisplacement secondRadiusRemainder
  factorRadiusEndpointInterval rfl rfl factorRadiusEndpointInside 1 4
  (((factorRadiusEndpointInterval.finish - factorRadiusEndpointInterval.start) *
    (factorRadiusEndpointInterval.finish - factorRadiusEndpointInterval.start)) * 9) factorRadiusEndpointSource
  factorRadiusReferenceCell factorRadiusReferenceCellOriginal factorRadiusReferencePrimitive
  factorRadiusReferencePrimitiveOriginal (secondWord.primitiveTo secondWord.terminal rfl) rfl secondIntegral
  secondGeometric factorRadiusEndpointSource.program.geometric secondRadiusTrace
  factorRadiusEndpointSource.program.output
  rfl secondSourceComparison rfl rfl rfl factorRadiusEndpointComparison rfl rfl secondRadiusPayment rfl

/-- The original endpoint programme compares with the actual positive logarithm difference. -/
private def secondRadiusPositiveEndpointCompared :=
  Word.Oriented.radius_positive_endpoint_ofObservations
    (unitCalibration := DyadicIntervals.UnitCalibration.calibration)
    (unitPeriodName := DyadicTelescope.namedLogTwo) (unitPeriodOriginal := rfl)
    (unitRow := DyadicIntervals.UnitCalibration.row) (unitRowOriginal := rfl)
    secondWord factorRadiusNumerator factorRadiusDenominator factorRadiusNumeratorOriginal
    factorRadiusDenominatorOriginal 1 4 (1 / 3) (by decide) (by decide)
    factorRadiusReferenceExpression 1 4 9 factorRadiusReferenceBounds factorRadiusReferenceCoefficient
    factorRadiusEndpointInterval rfl rfl factorRadiusEndpointInside 1 4
    (((factorRadiusEndpointInterval.finish - factorRadiusEndpointInterval.start) *
      (factorRadiusEndpointInterval.finish - factorRadiusEndpointInterval.start)) * 9)
    factorRadiusEndpointSource factorRadiusEndpointSource.program.geometric
    factorRadiusEndpointSource.program.output rfl rfl factorRadiusEndpointComparison rfl
    1 (25 / 9) factorRadiusFirstNorm.symm factorRadiusLastNorm.symm
    factorRadiusEndpointsDefined.1 factorRadiusEndpointsDefined.2
    factorRadiusPhysicalFirstPositive factorRadiusPhysicalLastPositive factorRadiusPhysical
    factorRadiusDifference rfl factorRadiusPhysicalLogCompared HEq.rfl

/-- The saved radius pair and physical endpoint factory compare the original trace with that difference. -/
private def secondRadiusPositiveTraceCompared :=
  Word.Oriented.radius_trace_outputs_ofObservations
    (unitCalibration := DyadicIntervals.UnitCalibration.calibration)
    (unitPeriodName := DyadicTelescope.namedLogTwo) (unitPeriodOriginal := rfl)
    (unitRow := DyadicIntervals.UnitCalibration.row) (unitRowOriginal := rfl)
    secondWord factorConjugatedDifferential factorRadiusDifferential factorRadiusNumerator factorRadiusDenominator
    factorRadiusNumeratorDerivative factorRadiusDenominatorDerivative factorRadiusNumeratorOriginal
    factorRadiusDenominatorOriginal rfl rfl 1 4 (1 / 3) (by decide) (by decide)
    factorRadiusReferenceExpression 1 4 9 factorRadiusReferenceBounds factorRadiusReference rfl
    (fun time lower upper => by
      rw [factorRadiusKernel time lower upper, show (4 - 1 : Rational) = 3 by decide])
    secondWordSingletons secondRadiusInside factorRadiusTangentBound factorRadiusDisplacementBound
    factorRadiusRemainderBound secondRadiusTangent_le secondRadiusDisplacement secondRadiusRemainder
    factorRadiusEndpointInterval rfl rfl factorRadiusEndpointInside 1 4
    (((factorRadiusEndpointInterval.finish - factorRadiusEndpointInterval.start) *
      (factorRadiusEndpointInterval.finish - factorRadiusEndpointInterval.start)) * 9) factorRadiusEndpointSource
    factorRadiusReferenceCell factorRadiusReferenceCellOriginal factorRadiusReferencePrimitive
    factorRadiusReferencePrimitiveOriginal (secondWord.primitiveTo secondWord.terminal rfl) rfl secondIntegral
    secondGeometric factorRadiusEndpointSource.program.geometric secondRadiusTrace
    factorRadiusEndpointSource.program.output
    rfl secondSourceComparison rfl rfl rfl factorRadiusEndpointComparison rfl rfl secondRadiusPayment rfl
    secondRadiusCompared rfl factorRadiusReferenceCoefficient 1 (25 / 9)
    factorRadiusFirstNorm.symm factorRadiusLastNorm.symm
    factorRadiusEndpointsDefined.1 factorRadiusEndpointsDefined.2
    factorRadiusPhysicalFirstPositive factorRadiusPhysicalLastPositive factorRadiusPhysical
    (PeriodMatrix.geometricNamed secondRadiusTrace) factorRadiusDifference rfl rfl
    factorRadiusPhysicalLogCompared HEq.rfl secondRadiusPositiveEndpointCompared HEq.rfl

/-- The initial potential retains the actual factor endpoint and initial scan observation. -/
private def secondFirstPotential := CoherentNamed.add
  (CoherentNamed.mul (CoherentNamed.Coherence.exact Gaussian.Constants.half)
    (Positive.Coherent.positiveLog (Named.exact (coordinate (Gaussian.Norm.Basic.normSq (curve.point source.1))))
      (PositiveReal.exact _ factorFirstPositive)))
  (CoherentNamed.mul (CoherentNamed.Coherence.exact Gaussian.Constants.imaginaryUnit) secondFirstObservation.fold.1)

/-- The terminal potential retains the actual factor endpoint and terminal scan observation. -/
private def secondLastPotential := CoherentNamed.add
  (CoherentNamed.mul (CoherentNamed.Coherence.exact Gaussian.Constants.half)
    (Positive.Coherent.positiveLog
      (Named.exact (coordinate (Gaussian.Norm.Basic.normSq (curve.point secondWord.terminal.1))))
      (PositiveReal.exact _ factorLastPositive)))
  (CoherentNamed.mul (CoherentNamed.Coherence.exact Gaussian.Constants.imaginaryUnit) secondLastObservation.fold.1)

/-- The angular comparison follows the retained cover, stage controllers and independent scanner. -/
private def secondAngularCompared :=
  ((secondCoveredPair.2.trans secondStageSourceController).trans secondRadialMeaning).trans secondCanonicalScanner

/-- Adopt the original angular factory on the retained source, banks and scanner. -/
private def secondAngularFactory : Equivalence.NamedEquivalent
    (PeriodMatrix.geometricNamed secondProjected).name secondCanonicalScanOutput.name :=
  Word.Oriented.imaginary_canonical_output_ofObservations
    (prepared := factorPrepared) (word := secondWord) (positions := secondWord.positions) (positionsOriginal := rfl)
    (partials := factorPartials) (partialsOriginal := rfl) (raw := factorRaw) (rawOriginal := rfl)
    (path := secondWord.primitiveTo secondWord.terminal rfl) (pathOriginal := rfl) (integral := secondIntegral)
    (sourceGeometric := secondGeometric) (referenceGeometric := secondCoverSources.whole.program.geometric)
    (projected := secondProjected) (bank := secondCoverSources) (leafOutput := secondCoverSources.outputSum)
    (stageCount := secondLeaves.length) (stageCurves := secondChords.pairedCurves)
    (stageIntervals := secondChords.pairedIntervals) (stagePreparations := secondChords.pairedPreparations)
    (stageImaginary := secondSlopeAxes) (stagePrograms := fun index side => (secondSlopePrograms index) side)
    (stageVertex := Canonical) (stagePoint := fun point => point)
    (stageStarts := secondChords.first) (stageFinishes := secondChords.last)
    (stageFirstPoints := secondChords.first) (stageLastPoints := secondChords.last)
    (stageRadialCurves := secondChords.curves) (stageRadialWhole := secondChords.preparations)
    (stageRadialPartitions := secondRadialPartitions) (stageRadialPhysical := secondRadialPhysicals)
    (stageRadialPrograms := secondRadialPrograms) (stageChordPrograms := secondChordPrograms)
    (stageWord := secondChords.positions) (stageRadialOccurrences := secondRadialOccurrences)
    (stageChordOutput := secondChordOutput) (stageRadialOutput := secondRadialOutput)
    (canonicalChords := secondChords) (canonicalWhole := secondWhole)
    (sourceMeaning := secondSourceMeaning) (coverComparison := secondCoverComparison)
    (coveredPair := secondCoveredPair)
    (stageSourceComparison := secondStageSourceComparison) (stageRadialComparison := secondRadialComparison)
    (stageSourceController := secondStageSourceController) (stageRadialController := secondRadialMeaning)
    (wholeProjected := (secondCoveredPair.2.trans secondStageSourceController).trans secondRadialMeaning)
    (canonicalScanner := secondCanonicalScanner) (canonicalReading := secondCanonicalScanOutput)
    (canonicalReadingOriginal := rfl)
    (stageRadialFields := secondRadialComparisonOriginal) (stageSourceFields := secondStageSourceComparisonFields)
    (stageRadialInventory := secondRadialOccurrencesOriginal)
    (stageChordProgramsOriginal := secondChordProgramOriginal)
    (stageRadialProgramsOriginal := secondRadialProgramOriginal)
    (stageRadialPhysicalOriginal := secondRadialPhysicalOriginal) (stageRadialBanks := secondRadial)
    (stageRadialCurvesOriginal := secondChords.curves_original)
    (stagePointFirstOriginal := fun _ => rfl) (stagePointLastOriginal := fun _ => rfl)
    (sourceMeaningOriginal := rfl) (coverComparisonOriginal := rfl)
    (stageSourceComparisonOriginal := secondStageSourceComparisonOriginal)
    (stageRadialComparisonOriginal := secondRadialComparisonFactoryOriginal)
    (stageSourceControllerOriginal := rfl) (stageRadialControllerOriginal := rfl)
    (canonicalScannerOriginal := rfl) (coveredPairOriginal := rfl) (wholeProjectedOriginal := rfl)

/-- The reconstructed source output keeps the original radius and angular operands. -/
private def secondReconstructedOutput := CoherentNamed.add
  (CoherentNamed.mul (CoherentNamed.Coherence.exact Gaussian.Constants.half) factorRadiusDifference)
  (CoherentNamed.mul (CoherentNamed.Coherence.exact Gaussian.Constants.imaginaryUnit) secondCanonicalScanOutput)

/-- Reconstruct the original integral from its paid radius and independently scanned angular observations. -/
private def secondReconstructed := Coherent.Comparison.coherentFromParts_ofObservations
  secondIntegral.output factorRadiusDifference secondCanonicalScanOutput secondReconstructedOutput
  secondGeometric secondRadiusTrace secondProjected rfl rfl secondSourceComparison
  secondRadiusPositiveTraceCompared.2 secondAngularCompared rfl

/-- Group the reconstructed radius and angular pieces against the retained endpoint potentials. -/
private def secondGrouped := Word.Oriented.canonicalGrouping factorFirstLog factorLastLog factorRadiusDifference
  secondFirstObservation.fold.1 secondLastObservation.fold.1 secondCanonicalScanOutput factorPeriodFold.1
  factorComplexPeriod secondFirstPotential secondLastPotential secondReconstructedOutput
  secondWhole.traversal.crossings factorRadiusDifferenceOriginal rfl rfl rfl rfl rfl

/-- Reconstruct from the exact retained radius and angular factory results. -/
private def secondFactoryReconstructed := Coherent.Comparison.coherentFromParts_ofObservations
  secondIntegral.output factorRadiusDifference secondCanonicalScanOutput secondReconstructedOutput
  secondGeometric secondRadiusTrace secondProjected rfl rfl secondSourceComparison
  secondRadiusPositiveTraceCompared.2 secondAngularFactory rfl

/-- The first positive logarithm uses the actual first norm and its positivity proof. -/
private def squareFirstLog := Positive.Coherent.positiveLog
  (Named.exact (coordinate (Gaussian.Norm.Basic.normSq (square.point squareSource.1))))
  (PositiveReal.exact _ squareFirstPositive)

/-- The last positive logarithm uses the actual terminal norm and its positivity proof. -/
private def squareLastLog := Positive.Coherent.positiveLog
  (Named.exact (coordinate (Gaussian.Norm.Basic.normSq (square.point squareWord.terminal.1))))
  (PositiveReal.exact _ squareLastPositive)

/-- The physical difference retains the same last-minus-first positive logarithm names. -/
private theorem squareRadiusDifferenceOriginal :
    squareRadiusDifference = CoherentNamed.add squareLastLog (CoherentNamed.neg squareFirstLog) := by
  have sameLog (a b : Rational) (positiveA : 0 < a) (positiveB : 0 < b) (same : a = b) :
      Positive.Coherent.positiveLog (Named.exact (coordinate a)) (PositiveReal.exact a positiveA) =
        Positive.Coherent.positiveLog (Named.exact (coordinate b)) (PositiveReal.exact b positiveB) := by
    cases same
    rfl
  exact congrArg₂ CoherentNamed.add
    (sameLog ((25 / 9 : Rational) ^ 2) _ squareRadiusPhysicalLastPositive squareLastPositive squareRadiusLastNorm.symm)
    (congrArg CoherentNamed.neg
      (sameLog 1 _ squareRadiusPhysicalFirstPositive squareFirstPositive squareRadiusFirstNorm.symm))

/-- The first endpoint name is the retained positive norm name at the computed value one. -/
private theorem squareFirstLogOriginal : squareFirstLog = Positive.Coherent.positiveLog
    (Named.exact (coordinate 1)) (PositiveReal.exact 1 squareRadiusPhysicalFirstPositive) := by
  have sameLog (a b : Rational) (positiveA : 0 < a) (positiveB : 0 < b) (same : a = b) :
      Positive.Coherent.positiveLog (Named.exact (coordinate a)) (PositiveReal.exact a positiveA) =
        Positive.Coherent.positiveLog (Named.exact (coordinate b)) (PositiveReal.exact b positiveB) := by
    cases same
    rfl
  exact sameLog _ 1 squareFirstPositive squareRadiusPhysicalFirstPositive squareRadiusFirstNorm

/-- The terminal name is the retained positive norm name at the computed terminal value. -/
private theorem squareLastLogOriginal : squareLastLog = Positive.Coherent.positiveLog
    (Named.exact (coordinate ((25 / 9 : Rational) ^ 2)))
    (PositiveReal.exact ((25 / 9 : Rational) ^ 2) squareRadiusPhysicalLastPositive) := by
  have sameLog (a b : Rational) (positiveA : 0 < a) (positiveB : 0 < b) (same : a = b) :
      Positive.Coherent.positiveLog (Named.exact (coordinate a)) (PositiveReal.exact a positiveA) =
        Positive.Coherent.positiveLog (Named.exact (coordinate b)) (PositiveReal.exact b positiveB) := by
    cases same
    rfl
  exact sameLog _ ((25 / 9 : Rational) ^ 2) squareLastPositive squareRadiusPhysicalLastPositive squareRadiusLastNorm

/-- The initial potential retains the actual product endpoint and initial scan observation. -/
private def squareFirstPotential := CoherentNamed.add
  (CoherentNamed.mul (CoherentNamed.Coherence.exact Gaussian.Constants.half)
    (Positive.Coherent.positiveLog (Named.exact (coordinate (Gaussian.Norm.Basic.normSq (square.point squareSource.1))))
      (PositiveReal.exact _ squareFirstPositive)))
  (CoherentNamed.mul (CoherentNamed.Coherence.exact Gaussian.Constants.imaginaryUnit) squareFirstObservation.fold.1)

/-- The terminal potential retains the actual product endpoint and terminal scan observation. -/
private def squareLastPotential := CoherentNamed.add
  (CoherentNamed.mul (CoherentNamed.Coherence.exact Gaussian.Constants.half)
    (Positive.Coherent.positiveLog
      (Named.exact (coordinate (Gaussian.Norm.Basic.normSq (square.point squareWord.terminal.1))))
      (PositiveReal.exact _ squareLastPositive)))
  (CoherentNamed.mul (CoherentNamed.Coherence.exact Gaussian.Constants.imaginaryUnit) squareLastObservation.fold.1)

/-- The angular comparison follows the retained cover, stage controllers and independent scanner. -/
private def squareAngularCompared :=
  ((squareCoveredPair.2.trans squareStageSourceController).trans squareRadialMeaning).trans squareCanonicalScanner

/-- Adopt the original angular factory on the retained source, banks and scanner. -/
private def squareAngularFactory : Equivalence.NamedEquivalent
    (PeriodMatrix.geometricNamed squareProjected).name squareCanonicalScanOutput.name :=
  Word.Oriented.imaginary_canonical_output_ofObservations
    (prepared := squarePrepared) (word := squareWord) (positions := squareWord.positions) (positionsOriginal := rfl)
    (partials := squarePartials) (partialsOriginal := rfl) (raw := squareRaw) (rawOriginal := rfl)
    (path := squareWord.primitiveTo squareWord.terminal rfl) (pathOriginal := rfl) (integral := squareIntegral)
    (sourceGeometric := squareGeometric) (referenceGeometric := squareCoverSources.whole.program.geometric)
    (projected := squareProjected) (bank := squareCoverSources) (leafOutput := squareCoverSources.outputSum)
    (stageCount := squareLeaves.length) (stageCurves := squareChords.pairedCurves)
    (stageIntervals := squareChords.pairedIntervals) (stagePreparations := squareChords.pairedPreparations)
    (stageImaginary := squareSlopeAxes) (stagePrograms := fun index side => (squareSlopePrograms index) side)
    (stageVertex := Canonical) (stagePoint := fun point => point)
    (stageStarts := squareChords.first) (stageFinishes := squareChords.last)
    (stageFirstPoints := squareChords.first) (stageLastPoints := squareChords.last)
    (stageRadialCurves := squareChords.curves) (stageRadialWhole := squareChords.preparations)
    (stageRadialPartitions := squareRadialPartitions) (stageRadialPhysical := squareRadialPhysicals)
    (stageRadialPrograms := squareRadialPrograms) (stageChordPrograms := squareChordPrograms)
    (stageWord := squareChords.positions) (stageRadialOccurrences := squareRadialOccurrences)
    (stageChordOutput := squareChordOutput) (stageRadialOutput := squareRadialOutput)
    (canonicalChords := squareChords) (canonicalWhole := squareWhole)
    (sourceMeaning := squareSourceMeaning) (coverComparison := squareCoverComparison)
    (coveredPair := squareCoveredPair)
    (stageSourceComparison := squareStageSourceComparison) (stageRadialComparison := squareRadialComparison)
    (stageSourceController := squareStageSourceController) (stageRadialController := squareRadialMeaning)
    (wholeProjected := (squareCoveredPair.2.trans squareStageSourceController).trans squareRadialMeaning)
    (canonicalScanner := squareCanonicalScanner) (canonicalReading := squareCanonicalScanOutput)
    (canonicalReadingOriginal := rfl)
    (stageRadialFields := squareRadialComparisonOriginal) (stageSourceFields := squareStageSourceComparisonFields)
    (stageRadialInventory := squareRadialOccurrencesOriginal)
    (stageChordProgramsOriginal := squareChordProgramOriginal)
    (stageRadialProgramsOriginal := squareRadialProgramOriginal)
    (stageRadialPhysicalOriginal := squareRadialPhysicalOriginal) (stageRadialBanks := squareRadial)
    (stageRadialCurvesOriginal := squareChords.curves_original)
    (stagePointFirstOriginal := fun _ => rfl) (stagePointLastOriginal := fun _ => rfl)
    (sourceMeaningOriginal := rfl) (coverComparisonOriginal := rfl)
    (stageSourceComparisonOriginal := squareStageSourceComparisonOriginal)
    (stageRadialComparisonOriginal := squareRadialComparisonFactoryOriginal)
    (stageSourceControllerOriginal := rfl) (stageRadialControllerOriginal := rfl)
    (canonicalScannerOriginal := rfl) (coveredPairOriginal := rfl) (wholeProjectedOriginal := rfl)

/-- The reconstructed source output keeps the original radius and angular operands. -/
private def squareReconstructedOutput := CoherentNamed.add
  (CoherentNamed.mul (CoherentNamed.Coherence.exact Gaussian.Constants.half) squareRadiusDifference)
  (CoherentNamed.mul (CoherentNamed.Coherence.exact Gaussian.Constants.imaginaryUnit) squareCanonicalScanOutput)

/-- Reconstruct the original integral from its paid radius and independently scanned angular observations. -/
private def squareReconstructed := Coherent.Comparison.coherentFromParts_ofObservations
  squareIntegral.output squareRadiusDifference squareCanonicalScanOutput squareReconstructedOutput
  squareGeometric squareRadiusTrace squareProjected rfl rfl squareSourceComparison
  squareRadiusPositiveTraceCompared.2 squareAngularCompared rfl

/-- Group the reconstructed radius and angular pieces against the retained endpoint potentials. -/
private def squareGrouped := Word.Oriented.canonicalGrouping squareFirstLog squareLastLog squareRadiusDifference
  squareFirstObservation.fold.1 squareLastObservation.fold.1 squareCanonicalScanOutput factorPeriodFold.1
  factorComplexPeriod squareFirstPotential squareLastPotential squareReconstructedOutput
  squareWhole.traversal.crossings squareRadiusDifferenceOriginal rfl rfl rfl rfl rfl

/-- Reconstruct from the exact retained radius and angular factory results. -/
private def squareFactoryReconstructed := Coherent.Comparison.coherentFromParts_ofObservations
  squareIntegral.output squareRadiusDifference squareCanonicalScanOutput squareReconstructedOutput
  squareGeometric squareRadiusTrace squareProjected rfl rfl squareSourceComparison
  squareRadiusPositiveTraceCompared.2 squareAngularFactory rfl

/-- Reconstruct from the exact retained radius and angular factory results. -/
private def factorFactoryReconstructed := Coherent.Comparison.coherentFromParts_ofObservations
  factorIntegral.output factorRadiusDifference factorCanonicalScanOutput factorReconstructedOutput
  factorGeometric factorRadiusTrace factorProjected rfl rfl factorSourceComparison
  factorRadiusPositiveTraceCompared.2 factorAngularFactory rfl

/-- The genuine word factory uses the original scan and positive radius observations. -/
private def factorFactoryReading : Endpoint.Reading factorIntegral.output factorFirstPotential factorLastPotential
    factorComplexPeriod factorWhole.traversal.crossings :=
  Word.Oriented.radius_canonical_reading_ofObservations
    (unitCalibration := DyadicIntervals.UnitCalibration.calibration)
    (unitPeriodName := DyadicTelescope.namedLogTwo) (unitPeriodOriginal := rfl)
    (unitRow := DyadicIntervals.UnitCalibration.row) (unitRowOriginal := rfl)
    (prepared := factorPrepared) (word := factorWord) (positions := factorWord.positions) (positionsOriginal := rfl)
    (partials := factorPartials) (partialsOriginal := rfl) (raw := factorRaw) (rawOriginal := rfl)
    (path := factorWord.primitiveTo factorWord.terminal rfl) (pathOriginal := rfl) (integral := factorIntegral)
    (sourceGeometric := factorGeometric) (referenceGeometric := factorCoverSources.whole.program.geometric)
    (projected := factorProjected) (bank := factorCoverSources) (leafOutput := factorCoverSources.outputSum)
    (stageCount := factorLeaves.length) (stageCurves := factorChords.pairedCurves)
    (stageIntervals := factorChords.pairedIntervals) (stagePreparations := factorChords.pairedPreparations)
    (stageImaginary := factorSlopeAxes) (stagePrograms := fun index side => (factorSlopePrograms index) side)
    (stageVertex := Canonical) (stagePoint := fun point => point)
    (stageStarts := factorChords.first) (stageFinishes := factorChords.last)
    (stageFirstPoints := factorChords.first) (stageLastPoints := factorChords.last)
    (stageRadialCurves := factorChords.curves) (stageRadialWhole := factorChords.preparations)
    (stageRadialPartitions := factorRadialPartitions) (stageRadialPhysical := factorRadialPhysicals)
    (stageRadialPrograms := factorRadialPrograms) (stageChordPrograms := factorChordPrograms)
    (stageWord := factorChords.positions) (stageRadialOccurrences := factorRadialOccurrences)
    (stageChordOutput := factorChordOutput) (stageRadialOutput := factorRadialOutput)
    (canonicalChords := factorChords) (canonicalWhole := factorWhole)
    (sourceMeaning := factorSourceMeaning) (coverComparison := factorCoverComparison)
    (coveredPair := factorCoveredPair)
    (stageSourceComparison := factorStageSourceComparison) (stageRadialComparison := factorRadialComparison)
    (stageSourceController := factorStageSourceController) (stageRadialController := factorRadialMeaning)
    (wholeProjected := (factorCoveredPair.2.trans factorStageSourceController).trans factorRadialMeaning)
    (canonicalScanner := factorCanonicalScanner) (canonicalReading := factorCanonicalScanOutput)
    (canonicalReadingOriginal := rfl)
    (stageRadialFields := factorRadialComparisonOriginal) (stageSourceFields := factorStageSourceComparisonFields)
    (stageRadialInventory := factorRadialOccurrencesOriginal)
    (stageChordProgramsOriginal := factorChordProgramOriginal)
    (stageRadialProgramsOriginal := factorRadialProgramOriginal)
    (stageRadialPhysicalOriginal := factorRadialPhysicalOriginal) (stageRadialBanks := factorRadial)
    (stageRadialCurvesOriginal := factorChords.curves_original)
    (stagePointFirstOriginal := fun _ => rfl) (stagePointLastOriginal := fun _ => rfl)
    (sourceMeaningOriginal := rfl) (coverComparisonOriginal := rfl)
    (stageSourceComparisonOriginal := factorStageSourceComparisonOriginal)
    (stageRadialComparisonOriginal := factorRadialComparisonFactoryOriginal)
    (stageSourceControllerOriginal := rfl) (stageRadialControllerOriginal := rfl)
    (canonicalScannerOriginal := rfl) (coveredPairOriginal := rfl) (wholeProjectedOriginal := rfl)
    (radiusConjugated := factorConjugatedDifferential) (radiusRadius := factorRadiusDifferential)
    (radiusNumerator := factorRadiusNumerator) (radiusDenominator := factorRadiusDenominator)
    (radiusNumeratorDerivative := factorRadiusNumeratorDerivative)
    (radiusDenominatorDerivative := factorRadiusDenominatorDerivative)
    (radiusNumeratorOriginal := factorRadiusNumeratorOriginal)
    (radiusDenominatorOriginal := factorRadiusDenominatorOriginal)
    (radiusNumeratorDerivativeOriginal := rfl) (radiusDenominatorDerivativeOriginal := rfl)
    (radiusLowerValue := 1) (radiusUpperValue := 4) (radiusFactor := 1 / 3)
    (radiusOrdered := by decide) (radiusFactorOriginal := by decide)
    (radiusExpression := factorRadiusReferenceExpression) (radiusReferenceLower := 1) (radiusReferenceUpper := 4)
    (radiusReferenceBound := 9) (radiusReferenceBounds := factorRadiusReferenceBounds)
    (radiusReference := factorRadiusReference) (radiusReferenceOriginal := rfl)
    (radiusKernel := fun time lower upper => by
      rw [factorRadiusKernel time lower upper, show (4 - 1 : Rational) = 3 by decide])
    (radiusSingletons := factorWordSingletons) (radiusInside := factorRadiusInside)
    (radiusTangentBound := factorRadiusTangentBound) (radiusDisplacementBound := factorRadiusDisplacementBound)
    (radiusRemainderBound := factorRadiusRemainderBound) (radiusTangent_le := factorRadiusTangent_le)
    (radiusDisplacement := factorRadiusDisplacement) (radiusRemainder := factorRadiusRemainder)
    (radiusEndpointInterval := factorRadiusEndpointInterval) (radiusEndpointFirst := rfl) (radiusEndpointLast := rfl)
    (radiusEndpointInside := factorRadiusEndpointInside) (radiusEndpointLower := 1) (radiusEndpointUpper := 4)
    (radiusEndpointBound := (((factorRadiusEndpointInterval.finish - factorRadiusEndpointInterval.start) *
      (factorRadiusEndpointInterval.finish - factorRadiusEndpointInterval.start)) * 9))
    (radiusEndpointSource := factorRadiusEndpointSource) (radiusReferenceCell := factorRadiusReferenceCell)
    (radiusReferenceCellOriginal := factorRadiusReferenceCellOriginal) (radiusActual := factorRadiusReferencePrimitive)
    (radiusActualOriginal := factorRadiusReferencePrimitiveOriginal)
    (radiusEndpointGeometric := factorRadiusEndpointSource.program.geometric) (radiusTrace := factorRadiusTrace)
    (radiusEndpointOutput := factorRadiusEndpointSource.program.output) (radiusEndpointOriginal := rfl)
    (radiusEndpointOutputOriginal := rfl) (radiusEndpointComparison := factorRadiusEndpointComparison)
    (radiusEndpointComparisonOriginal := rfl) (radiusTraceOriginal := rfl)
    (radiusPayment := factorRadiusPayment) (radiusPaymentOriginal := rfl)
    (radiusRadiusCompared := factorRadiusCompared) (radiusRadiusComparedOriginal := rfl)
    (radiusReferenceCoefficient := factorRadiusReferenceCoefficient)
    (radiusFirstNorm := 1) (radiusLastNorm := 25 / 9)
    (radiusFirstNormOriginal := factorRadiusFirstNorm.symm) (radiusLastNormOriginal := factorRadiusLastNorm.symm)
    (radiusFirstDefined := factorRadiusEndpointsDefined.1) (radiusLastDefined := factorRadiusEndpointsDefined.2)
    (radiusFirstPositive := factorRadiusPhysicalFirstPositive) (radiusLastPositive := factorRadiusPhysicalLastPositive)
    (radiusPhysical := factorRadiusPhysical) (radiusTraceOutput := PeriodMatrix.geometricNamed factorRadiusTrace)
    (radiusDifference := factorRadiusDifference) (radiusTraceOutputOriginal := rfl) (radiusDifferenceOriginal := rfl)
    (radiusPhysicalCompared := factorRadiusPhysicalLogCompared) (radiusPhysicalComparedOriginal := HEq.rfl)
    (radiusEndpointCompared := factorRadiusPositiveEndpointCompared) (radiusEndpointComparedOriginal := HEq.rfl)
    (radiusPair := factorRadiusPositiveTraceCompared) (radiusPairOriginal := rfl)
    (angularCompared := factorAngularFactory) (angularComparedOriginal := rfl)
    (firstName := factorFirstLog) (lastName := factorLastLog) (period := factorComplexPeriod)
    (firstPotential := factorFirstPotential) (lastPotential := factorLastPotential)
    (reading := factorReconstructedOutput)
    (firstNameOriginal := factorFirstLogOriginal) (lastNameOriginal := factorLastLogOriginal)
    (periodOriginal := rfl) (firstPotentialOriginal := rfl) (lastPotentialOriginal := rfl) (readingOriginal := rfl)
    (traceCompared := factorRadiusPositiveTraceCompared.2) (traceComparedOriginal := rfl)
    (reconstruction := factorFactoryReconstructed) (reconstructionOriginal := rfl)
    (grouping := factorGrouped) (groupingOriginal := rfl)

/-- The supplied endpoint reading is the original nonstationary word factory result. -/
private theorem factorFactoryOriginal : SourceReading.Original factorIntegral factorFirstPotential factorLastPotential
    factorComplexPeriod factorWhole.traversal.crossings factorFactoryReading :=
  SourceReading.Original.ofWord
    (unitCalibration := DyadicIntervals.UnitCalibration.calibration)
    (unitPeriodName := DyadicTelescope.namedLogTwo) (unitPeriodOriginal := rfl)
    (unitRow := DyadicIntervals.UnitCalibration.row) (unitRowOriginal := rfl)
    (prepared := factorPrepared) (word := factorWord) (positions := factorWord.positions) (positionsOriginal := rfl)
    (partials := factorPartials) (partialsOriginal := rfl) (raw := factorRaw) (rawOriginal := rfl)
    (path := factorWord.primitiveTo factorWord.terminal rfl) (pathOriginal := rfl) (integral := factorIntegral)
    (sourceGeometric := factorGeometric) (referenceGeometric := factorCoverSources.whole.program.geometric)
    (projected := factorProjected) (bank := factorCoverSources) (leafOutput := factorCoverSources.outputSum)
    (stageCount := factorLeaves.length) (stageCurves := factorChords.pairedCurves)
    (stageIntervals := factorChords.pairedIntervals) (stagePreparations := factorChords.pairedPreparations)
    (stageImaginary := factorSlopeAxes) (stagePrograms := fun index side => (factorSlopePrograms index) side)
    (stageVertex := Canonical) (stagePoint := fun point => point)
    (stageStarts := factorChords.first) (stageFinishes := factorChords.last)
    (stageFirstPoints := factorChords.first) (stageLastPoints := factorChords.last)
    (stageRadialCurves := factorChords.curves) (stageRadialWhole := factorChords.preparations)
    (stageRadialPartitions := factorRadialPartitions) (stageRadialPhysical := factorRadialPhysicals)
    (stageRadialPrograms := factorRadialPrograms) (stageChordPrograms := factorChordPrograms)
    (stageWord := factorChords.positions) (stageRadialOccurrences := factorRadialOccurrences)
    (stageChordOutput := factorChordOutput) (stageRadialOutput := factorRadialOutput)
    (canonicalChords := factorChords) (canonicalWhole := factorWhole)
    (sourceMeaning := factorSourceMeaning) (coverComparison := factorCoverComparison)
    (coveredPair := factorCoveredPair)
    (stageSourceComparison := factorStageSourceComparison) (stageRadialComparison := factorRadialComparison)
    (stageSourceController := factorStageSourceController) (stageRadialController := factorRadialMeaning)
    (wholeProjected := (factorCoveredPair.2.trans factorStageSourceController).trans factorRadialMeaning)
    (canonicalScanner := factorCanonicalScanner) (canonicalReading := factorCanonicalScanOutput)
    (canonicalReadingOriginal := rfl)
    (stageRadialFields := factorRadialComparisonOriginal) (stageSourceFields := factorStageSourceComparisonFields)
    (stageRadialInventory := factorRadialOccurrencesOriginal)
    (stageChordProgramsOriginal := factorChordProgramOriginal)
    (stageRadialProgramsOriginal := factorRadialProgramOriginal)
    (stageRadialPhysicalOriginal := factorRadialPhysicalOriginal) (stageRadialBanks := factorRadial)
    (stageRadialCurvesOriginal := factorChords.curves_original)
    (stagePointFirstOriginal := fun _ => rfl) (stagePointLastOriginal := fun _ => rfl)
    (sourceMeaningOriginal := rfl) (coverComparisonOriginal := rfl)
    (stageSourceComparisonOriginal := factorStageSourceComparisonOriginal)
    (stageRadialComparisonOriginal := factorRadialComparisonFactoryOriginal)
    (stageSourceControllerOriginal := rfl) (stageRadialControllerOriginal := rfl)
    (canonicalScannerOriginal := rfl) (coveredPairOriginal := rfl) (wholeProjectedOriginal := rfl)
    (radiusConjugated := factorConjugatedDifferential) (radiusRadius := factorRadiusDifferential)
    (radiusNumerator := factorRadiusNumerator) (radiusDenominator := factorRadiusDenominator)
    (radiusNumeratorDerivative := factorRadiusNumeratorDerivative)
    (radiusDenominatorDerivative := factorRadiusDenominatorDerivative)
    (radiusNumeratorOriginal := factorRadiusNumeratorOriginal)
    (radiusDenominatorOriginal := factorRadiusDenominatorOriginal)
    (radiusNumeratorDerivativeOriginal := rfl) (radiusDenominatorDerivativeOriginal := rfl)
    (radiusLowerValue := 1) (radiusUpperValue := 4) (radiusFactor := 1 / 3)
    (radiusOrdered := by decide) (radiusFactorOriginal := by decide)
    (radiusExpression := factorRadiusReferenceExpression) (radiusReferenceLower := 1) (radiusReferenceUpper := 4)
    (radiusReferenceBound := 9) (radiusReferenceBounds := factorRadiusReferenceBounds)
    (radiusReference := factorRadiusReference) (radiusReferenceOriginal := rfl)
    (radiusKernel := fun time lower upper => by
      rw [factorRadiusKernel time lower upper, show (4 - 1 : Rational) = 3 by decide])
    (radiusSingletons := factorWordSingletons) (radiusInside := factorRadiusInside)
    (radiusTangentBound := factorRadiusTangentBound) (radiusDisplacementBound := factorRadiusDisplacementBound)
    (radiusRemainderBound := factorRadiusRemainderBound) (radiusTangent_le := factorRadiusTangent_le)
    (radiusDisplacement := factorRadiusDisplacement) (radiusRemainder := factorRadiusRemainder)
    (radiusEndpointInterval := factorRadiusEndpointInterval) (radiusEndpointFirst := rfl) (radiusEndpointLast := rfl)
    (radiusEndpointInside := factorRadiusEndpointInside) (radiusEndpointLower := 1) (radiusEndpointUpper := 4)
    (radiusEndpointBound := (((factorRadiusEndpointInterval.finish - factorRadiusEndpointInterval.start) *
      (factorRadiusEndpointInterval.finish - factorRadiusEndpointInterval.start)) * 9))
    (radiusEndpointSource := factorRadiusEndpointSource) (radiusReferenceCell := factorRadiusReferenceCell)
    (radiusReferenceCellOriginal := factorRadiusReferenceCellOriginal) (radiusActual := factorRadiusReferencePrimitive)
    (radiusActualOriginal := factorRadiusReferencePrimitiveOriginal)
    (radiusEndpointGeometric := factorRadiusEndpointSource.program.geometric) (radiusTrace := factorRadiusTrace)
    (radiusEndpointOutput := factorRadiusEndpointSource.program.output) (radiusEndpointOriginal := rfl)
    (radiusEndpointOutputOriginal := rfl) (radiusEndpointComparison := factorRadiusEndpointComparison)
    (radiusEndpointComparisonOriginal := rfl) (radiusTraceOriginal := rfl)
    (radiusPayment := factorRadiusPayment) (radiusPaymentOriginal := rfl)
    (radiusRadiusCompared := factorRadiusCompared) (radiusRadiusComparedOriginal := rfl)
    (radiusReferenceCoefficient := factorRadiusReferenceCoefficient)
    (radiusFirstNorm := 1) (radiusLastNorm := 25 / 9)
    (radiusFirstNormOriginal := factorRadiusFirstNorm.symm) (radiusLastNormOriginal := factorRadiusLastNorm.symm)
    (radiusFirstDefined := factorRadiusEndpointsDefined.1) (radiusLastDefined := factorRadiusEndpointsDefined.2)
    (radiusFirstPositive := factorRadiusPhysicalFirstPositive) (radiusLastPositive := factorRadiusPhysicalLastPositive)
    (radiusPhysical := factorRadiusPhysical) (radiusTraceOutput := PeriodMatrix.geometricNamed factorRadiusTrace)
    (radiusDifference := factorRadiusDifference) (radiusTraceOutputOriginal := rfl) (radiusDifferenceOriginal := rfl)
    (radiusPhysicalCompared := factorRadiusPhysicalLogCompared) (radiusPhysicalComparedOriginal := HEq.rfl)
    (radiusEndpointCompared := factorRadiusPositiveEndpointCompared) (radiusEndpointComparedOriginal := HEq.rfl)
    (radiusPair := factorRadiusPositiveTraceCompared) (radiusPairOriginal := rfl)
    (angularCompared := factorAngularFactory) (angularComparedOriginal := rfl)
    (firstName := factorFirstLog) (lastName := factorLastLog) (period := factorComplexPeriod)
    (firstPotential := factorFirstPotential) (lastPotential := factorLastPotential)
    (reading := factorReconstructedOutput)
    (firstNameOriginal := factorFirstLogOriginal) (lastNameOriginal := factorLastLogOriginal)
    (periodOriginal := rfl) (firstPotentialOriginal := rfl) (lastPotentialOriginal := rfl) (readingOriginal := rfl)
    (traceCompared := factorRadiusPositiveTraceCompared.2) (traceComparedOriginal := rfl)
    (reconstruction := factorFactoryReconstructed) (reconstructionOriginal := rfl)
    (grouping := factorGrouped) (groupingOriginal := rfl)
    factorFactoryReading HEq.rfl

/-- The genuine word factory uses the second scan and positive radius observations. -/
private def secondFactoryReading : Endpoint.Reading secondIntegral.output secondFirstPotential secondLastPotential
    factorComplexPeriod secondWhole.traversal.crossings :=
  Word.Oriented.radius_canonical_reading_ofObservations
    (unitCalibration := DyadicIntervals.UnitCalibration.calibration)
    (unitPeriodName := DyadicTelescope.namedLogTwo) (unitPeriodOriginal := rfl)
    (unitRow := DyadicIntervals.UnitCalibration.row) (unitRowOriginal := rfl)
    (prepared := factorPrepared) (word := secondWord) (positions := secondWord.positions) (positionsOriginal := rfl)
    (partials := factorPartials) (partialsOriginal := rfl) (raw := factorRaw) (rawOriginal := rfl)
    (path := secondWord.primitiveTo secondWord.terminal rfl) (pathOriginal := rfl) (integral := secondIntegral)
    (sourceGeometric := secondGeometric) (referenceGeometric := secondCoverSources.whole.program.geometric)
    (projected := secondProjected) (bank := secondCoverSources) (leafOutput := secondCoverSources.outputSum)
    (stageCount := secondLeaves.length) (stageCurves := secondChords.pairedCurves)
    (stageIntervals := secondChords.pairedIntervals) (stagePreparations := secondChords.pairedPreparations)
    (stageImaginary := secondSlopeAxes) (stagePrograms := fun index side => (secondSlopePrograms index) side)
    (stageVertex := Canonical) (stagePoint := fun point => point)
    (stageStarts := secondChords.first) (stageFinishes := secondChords.last)
    (stageFirstPoints := secondChords.first) (stageLastPoints := secondChords.last)
    (stageRadialCurves := secondChords.curves) (stageRadialWhole := secondChords.preparations)
    (stageRadialPartitions := secondRadialPartitions) (stageRadialPhysical := secondRadialPhysicals)
    (stageRadialPrograms := secondRadialPrograms) (stageChordPrograms := secondChordPrograms)
    (stageWord := secondChords.positions) (stageRadialOccurrences := secondRadialOccurrences)
    (stageChordOutput := secondChordOutput) (stageRadialOutput := secondRadialOutput)
    (canonicalChords := secondChords) (canonicalWhole := secondWhole)
    (sourceMeaning := secondSourceMeaning) (coverComparison := secondCoverComparison)
    (coveredPair := secondCoveredPair)
    (stageSourceComparison := secondStageSourceComparison) (stageRadialComparison := secondRadialComparison)
    (stageSourceController := secondStageSourceController) (stageRadialController := secondRadialMeaning)
    (wholeProjected := (secondCoveredPair.2.trans secondStageSourceController).trans secondRadialMeaning)
    (canonicalScanner := secondCanonicalScanner) (canonicalReading := secondCanonicalScanOutput)
    (canonicalReadingOriginal := rfl)
    (stageRadialFields := secondRadialComparisonOriginal) (stageSourceFields := secondStageSourceComparisonFields)
    (stageRadialInventory := secondRadialOccurrencesOriginal)
    (stageChordProgramsOriginal := secondChordProgramOriginal)
    (stageRadialProgramsOriginal := secondRadialProgramOriginal)
    (stageRadialPhysicalOriginal := secondRadialPhysicalOriginal) (stageRadialBanks := secondRadial)
    (stageRadialCurvesOriginal := secondChords.curves_original)
    (stagePointFirstOriginal := fun _ => rfl) (stagePointLastOriginal := fun _ => rfl)
    (sourceMeaningOriginal := rfl) (coverComparisonOriginal := rfl)
    (stageSourceComparisonOriginal := secondStageSourceComparisonOriginal)
    (stageRadialComparisonOriginal := secondRadialComparisonFactoryOriginal)
    (stageSourceControllerOriginal := rfl) (stageRadialControllerOriginal := rfl)
    (canonicalScannerOriginal := rfl) (coveredPairOriginal := rfl) (wholeProjectedOriginal := rfl)
    (radiusConjugated := factorConjugatedDifferential) (radiusRadius := factorRadiusDifferential)
    (radiusNumerator := factorRadiusNumerator) (radiusDenominator := factorRadiusDenominator)
    (radiusNumeratorDerivative := factorRadiusNumeratorDerivative)
    (radiusDenominatorDerivative := factorRadiusDenominatorDerivative)
    (radiusNumeratorOriginal := factorRadiusNumeratorOriginal)
    (radiusDenominatorOriginal := factorRadiusDenominatorOriginal)
    (radiusNumeratorDerivativeOriginal := rfl) (radiusDenominatorDerivativeOriginal := rfl)
    (radiusLowerValue := 1) (radiusUpperValue := 4) (radiusFactor := 1 / 3)
    (radiusOrdered := by decide) (radiusFactorOriginal := by decide)
    (radiusExpression := factorRadiusReferenceExpression) (radiusReferenceLower := 1) (radiusReferenceUpper := 4)
    (radiusReferenceBound := 9) (radiusReferenceBounds := factorRadiusReferenceBounds)
    (radiusReference := factorRadiusReference) (radiusReferenceOriginal := rfl)
    (radiusKernel := fun time lower upper => by
      rw [factorRadiusKernel time lower upper, show (4 - 1 : Rational) = 3 by decide])
    (radiusSingletons := secondWordSingletons) (radiusInside := secondRadiusInside)
    (radiusTangentBound := factorRadiusTangentBound) (radiusDisplacementBound := factorRadiusDisplacementBound)
    (radiusRemainderBound := factorRadiusRemainderBound) (radiusTangent_le := secondRadiusTangent_le)
    (radiusDisplacement := secondRadiusDisplacement) (radiusRemainder := secondRadiusRemainder)
    (radiusEndpointInterval := factorRadiusEndpointInterval) (radiusEndpointFirst := rfl) (radiusEndpointLast := rfl)
    (radiusEndpointInside := factorRadiusEndpointInside) (radiusEndpointLower := 1) (radiusEndpointUpper := 4)
    (radiusEndpointBound := (((factorRadiusEndpointInterval.finish - factorRadiusEndpointInterval.start) *
      (factorRadiusEndpointInterval.finish - factorRadiusEndpointInterval.start)) * 9))
    (radiusEndpointSource := factorRadiusEndpointSource) (radiusReferenceCell := factorRadiusReferenceCell)
    (radiusReferenceCellOriginal := factorRadiusReferenceCellOriginal) (radiusActual := factorRadiusReferencePrimitive)
    (radiusActualOriginal := factorRadiusReferencePrimitiveOriginal)
    (radiusEndpointGeometric := factorRadiusEndpointSource.program.geometric) (radiusTrace := secondRadiusTrace)
    (radiusEndpointOutput := factorRadiusEndpointSource.program.output) (radiusEndpointOriginal := rfl)
    (radiusEndpointOutputOriginal := rfl) (radiusEndpointComparison := factorRadiusEndpointComparison)
    (radiusEndpointComparisonOriginal := rfl) (radiusTraceOriginal := rfl)
    (radiusPayment := secondRadiusPayment) (radiusPaymentOriginal := rfl)
    (radiusRadiusCompared := secondRadiusCompared) (radiusRadiusComparedOriginal := rfl)
    (radiusReferenceCoefficient := factorRadiusReferenceCoefficient)
    (radiusFirstNorm := 1) (radiusLastNorm := 25 / 9)
    (radiusFirstNormOriginal := factorRadiusFirstNorm.symm) (radiusLastNormOriginal := factorRadiusLastNorm.symm)
    (radiusFirstDefined := factorRadiusEndpointsDefined.1) (radiusLastDefined := factorRadiusEndpointsDefined.2)
    (radiusFirstPositive := factorRadiusPhysicalFirstPositive) (radiusLastPositive := factorRadiusPhysicalLastPositive)
    (radiusPhysical := factorRadiusPhysical) (radiusTraceOutput := PeriodMatrix.geometricNamed secondRadiusTrace)
    (radiusDifference := factorRadiusDifference) (radiusTraceOutputOriginal := rfl) (radiusDifferenceOriginal := rfl)
    (radiusPhysicalCompared := factorRadiusPhysicalLogCompared) (radiusPhysicalComparedOriginal := HEq.rfl)
    (radiusEndpointCompared := secondRadiusPositiveEndpointCompared) (radiusEndpointComparedOriginal := HEq.rfl)
    (radiusPair := secondRadiusPositiveTraceCompared) (radiusPairOriginal := rfl)
    (angularCompared := secondAngularFactory) (angularComparedOriginal := rfl)
    (firstName := factorFirstLog) (lastName := factorLastLog) (period := factorComplexPeriod)
    (firstPotential := secondFirstPotential) (lastPotential := secondLastPotential)
    (reading := secondReconstructedOutput)
    (firstNameOriginal := factorFirstLogOriginal) (lastNameOriginal := factorLastLogOriginal)
    (periodOriginal := rfl) (firstPotentialOriginal := rfl) (lastPotentialOriginal := rfl) (readingOriginal := rfl)
    (traceCompared := secondRadiusPositiveTraceCompared.2) (traceComparedOriginal := rfl)
    (reconstruction := secondFactoryReconstructed) (reconstructionOriginal := rfl)
    (grouping := secondGrouped) (groupingOriginal := rfl)

/-- The supplied endpoint reading is the second nonstationary word factory result. -/
private theorem secondFactoryOriginal : SourceReading.Original secondIntegral secondFirstPotential secondLastPotential
    factorComplexPeriod secondWhole.traversal.crossings secondFactoryReading :=
  SourceReading.Original.ofWord
    (unitCalibration := DyadicIntervals.UnitCalibration.calibration)
    (unitPeriodName := DyadicTelescope.namedLogTwo) (unitPeriodOriginal := rfl)
    (unitRow := DyadicIntervals.UnitCalibration.row) (unitRowOriginal := rfl)
    (prepared := factorPrepared) (word := secondWord) (positions := secondWord.positions) (positionsOriginal := rfl)
    (partials := factorPartials) (partialsOriginal := rfl) (raw := factorRaw) (rawOriginal := rfl)
    (path := secondWord.primitiveTo secondWord.terminal rfl) (pathOriginal := rfl) (integral := secondIntegral)
    (sourceGeometric := secondGeometric) (referenceGeometric := secondCoverSources.whole.program.geometric)
    (projected := secondProjected) (bank := secondCoverSources) (leafOutput := secondCoverSources.outputSum)
    (stageCount := secondLeaves.length) (stageCurves := secondChords.pairedCurves)
    (stageIntervals := secondChords.pairedIntervals) (stagePreparations := secondChords.pairedPreparations)
    (stageImaginary := secondSlopeAxes) (stagePrograms := fun index side => (secondSlopePrograms index) side)
    (stageVertex := Canonical) (stagePoint := fun point => point)
    (stageStarts := secondChords.first) (stageFinishes := secondChords.last)
    (stageFirstPoints := secondChords.first) (stageLastPoints := secondChords.last)
    (stageRadialCurves := secondChords.curves) (stageRadialWhole := secondChords.preparations)
    (stageRadialPartitions := secondRadialPartitions) (stageRadialPhysical := secondRadialPhysicals)
    (stageRadialPrograms := secondRadialPrograms) (stageChordPrograms := secondChordPrograms)
    (stageWord := secondChords.positions) (stageRadialOccurrences := secondRadialOccurrences)
    (stageChordOutput := secondChordOutput) (stageRadialOutput := secondRadialOutput)
    (canonicalChords := secondChords) (canonicalWhole := secondWhole)
    (sourceMeaning := secondSourceMeaning) (coverComparison := secondCoverComparison)
    (coveredPair := secondCoveredPair)
    (stageSourceComparison := secondStageSourceComparison) (stageRadialComparison := secondRadialComparison)
    (stageSourceController := secondStageSourceController) (stageRadialController := secondRadialMeaning)
    (wholeProjected := (secondCoveredPair.2.trans secondStageSourceController).trans secondRadialMeaning)
    (canonicalScanner := secondCanonicalScanner) (canonicalReading := secondCanonicalScanOutput)
    (canonicalReadingOriginal := rfl)
    (stageRadialFields := secondRadialComparisonOriginal) (stageSourceFields := secondStageSourceComparisonFields)
    (stageRadialInventory := secondRadialOccurrencesOriginal)
    (stageChordProgramsOriginal := secondChordProgramOriginal)
    (stageRadialProgramsOriginal := secondRadialProgramOriginal)
    (stageRadialPhysicalOriginal := secondRadialPhysicalOriginal) (stageRadialBanks := secondRadial)
    (stageRadialCurvesOriginal := secondChords.curves_original)
    (stagePointFirstOriginal := fun _ => rfl) (stagePointLastOriginal := fun _ => rfl)
    (sourceMeaningOriginal := rfl) (coverComparisonOriginal := rfl)
    (stageSourceComparisonOriginal := secondStageSourceComparisonOriginal)
    (stageRadialComparisonOriginal := secondRadialComparisonFactoryOriginal)
    (stageSourceControllerOriginal := rfl) (stageRadialControllerOriginal := rfl)
    (canonicalScannerOriginal := rfl) (coveredPairOriginal := rfl) (wholeProjectedOriginal := rfl)
    (radiusConjugated := factorConjugatedDifferential) (radiusRadius := factorRadiusDifferential)
    (radiusNumerator := factorRadiusNumerator) (radiusDenominator := factorRadiusDenominator)
    (radiusNumeratorDerivative := factorRadiusNumeratorDerivative)
    (radiusDenominatorDerivative := factorRadiusDenominatorDerivative)
    (radiusNumeratorOriginal := factorRadiusNumeratorOriginal)
    (radiusDenominatorOriginal := factorRadiusDenominatorOriginal)
    (radiusNumeratorDerivativeOriginal := rfl) (radiusDenominatorDerivativeOriginal := rfl)
    (radiusLowerValue := 1) (radiusUpperValue := 4) (radiusFactor := 1 / 3)
    (radiusOrdered := by decide) (radiusFactorOriginal := by decide)
    (radiusExpression := factorRadiusReferenceExpression) (radiusReferenceLower := 1) (radiusReferenceUpper := 4)
    (radiusReferenceBound := 9) (radiusReferenceBounds := factorRadiusReferenceBounds)
    (radiusReference := factorRadiusReference) (radiusReferenceOriginal := rfl)
    (radiusKernel := fun time lower upper => by
      rw [factorRadiusKernel time lower upper, show (4 - 1 : Rational) = 3 by decide])
    (radiusSingletons := secondWordSingletons) (radiusInside := secondRadiusInside)
    (radiusTangentBound := factorRadiusTangentBound) (radiusDisplacementBound := factorRadiusDisplacementBound)
    (radiusRemainderBound := factorRadiusRemainderBound) (radiusTangent_le := secondRadiusTangent_le)
    (radiusDisplacement := secondRadiusDisplacement) (radiusRemainder := secondRadiusRemainder)
    (radiusEndpointInterval := factorRadiusEndpointInterval) (radiusEndpointFirst := rfl) (radiusEndpointLast := rfl)
    (radiusEndpointInside := factorRadiusEndpointInside) (radiusEndpointLower := 1) (radiusEndpointUpper := 4)
    (radiusEndpointBound := (((factorRadiusEndpointInterval.finish - factorRadiusEndpointInterval.start) *
      (factorRadiusEndpointInterval.finish - factorRadiusEndpointInterval.start)) * 9))
    (radiusEndpointSource := factorRadiusEndpointSource) (radiusReferenceCell := factorRadiusReferenceCell)
    (radiusReferenceCellOriginal := factorRadiusReferenceCellOriginal) (radiusActual := factorRadiusReferencePrimitive)
    (radiusActualOriginal := factorRadiusReferencePrimitiveOriginal)
    (radiusEndpointGeometric := factorRadiusEndpointSource.program.geometric) (radiusTrace := secondRadiusTrace)
    (radiusEndpointOutput := factorRadiusEndpointSource.program.output) (radiusEndpointOriginal := rfl)
    (radiusEndpointOutputOriginal := rfl) (radiusEndpointComparison := factorRadiusEndpointComparison)
    (radiusEndpointComparisonOriginal := rfl) (radiusTraceOriginal := rfl)
    (radiusPayment := secondRadiusPayment) (radiusPaymentOriginal := rfl)
    (radiusRadiusCompared := secondRadiusCompared) (radiusRadiusComparedOriginal := rfl)
    (radiusReferenceCoefficient := factorRadiusReferenceCoefficient)
    (radiusFirstNorm := 1) (radiusLastNorm := 25 / 9)
    (radiusFirstNormOriginal := factorRadiusFirstNorm.symm) (radiusLastNormOriginal := factorRadiusLastNorm.symm)
    (radiusFirstDefined := factorRadiusEndpointsDefined.1) (radiusLastDefined := factorRadiusEndpointsDefined.2)
    (radiusFirstPositive := factorRadiusPhysicalFirstPositive) (radiusLastPositive := factorRadiusPhysicalLastPositive)
    (radiusPhysical := factorRadiusPhysical) (radiusTraceOutput := PeriodMatrix.geometricNamed secondRadiusTrace)
    (radiusDifference := factorRadiusDifference) (radiusTraceOutputOriginal := rfl) (radiusDifferenceOriginal := rfl)
    (radiusPhysicalCompared := factorRadiusPhysicalLogCompared) (radiusPhysicalComparedOriginal := HEq.rfl)
    (radiusEndpointCompared := secondRadiusPositiveEndpointCompared) (radiusEndpointComparedOriginal := HEq.rfl)
    (radiusPair := secondRadiusPositiveTraceCompared) (radiusPairOriginal := rfl)
    (angularCompared := secondAngularFactory) (angularComparedOriginal := rfl)
    (firstName := factorFirstLog) (lastName := factorLastLog) (period := factorComplexPeriod)
    (firstPotential := secondFirstPotential) (lastPotential := secondLastPotential)
    (reading := secondReconstructedOutput)
    (firstNameOriginal := factorFirstLogOriginal) (lastNameOriginal := factorLastLogOriginal)
    (periodOriginal := rfl) (firstPotentialOriginal := rfl) (lastPotentialOriginal := rfl) (readingOriginal := rfl)
    (traceCompared := secondRadiusPositiveTraceCompared.2) (traceComparedOriginal := rfl)
    (reconstruction := secondFactoryReconstructed) (reconstructionOriginal := rfl)
    (grouping := secondGrouped) (groupingOriginal := rfl)
    secondFactoryReading HEq.rfl

/-- The genuine word factory uses the square scan and positive radius observations. -/
private def squareFactoryReading : Endpoint.Reading squareIntegral.output squareFirstPotential squareLastPotential
    factorComplexPeriod squareWhole.traversal.crossings :=
  Word.Oriented.radius_canonical_reading_ofObservations
    (unitCalibration := DyadicIntervals.UnitCalibration.calibration)
    (unitPeriodName := DyadicTelescope.namedLogTwo) (unitPeriodOriginal := rfl)
    (unitRow := DyadicIntervals.UnitCalibration.row) (unitRowOriginal := rfl)
    (prepared := squarePrepared) (word := squareWord) (positions := squareWord.positions) (positionsOriginal := rfl)
    (partials := squarePartials) (partialsOriginal := rfl) (raw := squareRaw) (rawOriginal := rfl)
    (path := squareWord.primitiveTo squareWord.terminal rfl) (pathOriginal := rfl) (integral := squareIntegral)
    (sourceGeometric := squareGeometric) (referenceGeometric := squareCoverSources.whole.program.geometric)
    (projected := squareProjected) (bank := squareCoverSources) (leafOutput := squareCoverSources.outputSum)
    (stageCount := squareLeaves.length) (stageCurves := squareChords.pairedCurves)
    (stageIntervals := squareChords.pairedIntervals) (stagePreparations := squareChords.pairedPreparations)
    (stageImaginary := squareSlopeAxes) (stagePrograms := fun index side => (squareSlopePrograms index) side)
    (stageVertex := Canonical) (stagePoint := fun point => point)
    (stageStarts := squareChords.first) (stageFinishes := squareChords.last)
    (stageFirstPoints := squareChords.first) (stageLastPoints := squareChords.last)
    (stageRadialCurves := squareChords.curves) (stageRadialWhole := squareChords.preparations)
    (stageRadialPartitions := squareRadialPartitions) (stageRadialPhysical := squareRadialPhysicals)
    (stageRadialPrograms := squareRadialPrograms) (stageChordPrograms := squareChordPrograms)
    (stageWord := squareChords.positions) (stageRadialOccurrences := squareRadialOccurrences)
    (stageChordOutput := squareChordOutput) (stageRadialOutput := squareRadialOutput)
    (canonicalChords := squareChords) (canonicalWhole := squareWhole)
    (sourceMeaning := squareSourceMeaning) (coverComparison := squareCoverComparison)
    (coveredPair := squareCoveredPair)
    (stageSourceComparison := squareStageSourceComparison) (stageRadialComparison := squareRadialComparison)
    (stageSourceController := squareStageSourceController) (stageRadialController := squareRadialMeaning)
    (wholeProjected := (squareCoveredPair.2.trans squareStageSourceController).trans squareRadialMeaning)
    (canonicalScanner := squareCanonicalScanner) (canonicalReading := squareCanonicalScanOutput)
    (canonicalReadingOriginal := rfl)
    (stageRadialFields := squareRadialComparisonOriginal) (stageSourceFields := squareStageSourceComparisonFields)
    (stageRadialInventory := squareRadialOccurrencesOriginal)
    (stageChordProgramsOriginal := squareChordProgramOriginal)
    (stageRadialProgramsOriginal := squareRadialProgramOriginal)
    (stageRadialPhysicalOriginal := squareRadialPhysicalOriginal) (stageRadialBanks := squareRadial)
    (stageRadialCurvesOriginal := squareChords.curves_original)
    (stagePointFirstOriginal := fun _ => rfl) (stagePointLastOriginal := fun _ => rfl)
    (sourceMeaningOriginal := rfl) (coverComparisonOriginal := rfl)
    (stageSourceComparisonOriginal := squareStageSourceComparisonOriginal)
    (stageRadialComparisonOriginal := squareRadialComparisonFactoryOriginal)
    (stageSourceControllerOriginal := rfl) (stageRadialControllerOriginal := rfl)
    (canonicalScannerOriginal := rfl) (coveredPairOriginal := rfl) (wholeProjectedOriginal := rfl)
    (radiusConjugated := squareConjugatedDifferential) (radiusRadius := squareRadiusDifferential)
    (radiusNumerator := squareRadiusNumerator) (radiusDenominator := squareRadiusDenominator)
    (radiusNumeratorDerivative := squareRadiusNumeratorDerivative)
    (radiusDenominatorDerivative := squareRadiusDenominatorDerivative)
    (radiusNumeratorOriginal := squareRadiusNumeratorOriginal)
    (radiusDenominatorOriginal := squareRadiusDenominatorOriginal)
    (radiusNumeratorDerivativeOriginal := rfl) (radiusDenominatorDerivativeOriginal := rfl)
    (radiusLowerValue := 1) (radiusUpperValue := 16) (radiusFactor := 1 / 15)
    (radiusOrdered := by decide) (radiusFactorOriginal := squareRadiusScaleOriginal)
    (radiusExpression := squareRadiusReferenceExpression) (radiusReferenceLower := 1) (radiusReferenceUpper := 16)
    (radiusReferenceBound := 225) (radiusReferenceBounds := squareRadiusReferenceBounds)
    (radiusReference := squareRadiusReference) (radiusReferenceOriginal := rfl)
    (radiusKernel := squareRadiusKernelOriginal)
    (radiusSingletons := squareWordSingletons) (radiusInside := squareRadiusInside)
    (radiusTangentBound := squareRadiusTangentBound) (radiusDisplacementBound := squareRadiusDisplacementBound)
    (radiusRemainderBound := squareRadiusRemainderBound) (radiusTangent_le := squareRadiusTangent_le)
    (radiusDisplacement := squareRadiusDisplacement) (radiusRemainder := squareRadiusRemainder)
    (radiusEndpointInterval := squareRadiusEndpointInterval) (radiusEndpointFirst := rfl) (radiusEndpointLast := rfl)
    (radiusEndpointInside := squareRadiusEndpointInside) (radiusEndpointLower := 1) (radiusEndpointUpper := 16)
    (radiusEndpointBound := (((squareRadiusEndpointInterval.finish - squareRadiusEndpointInterval.start) *
      (squareRadiusEndpointInterval.finish - squareRadiusEndpointInterval.start)) * 225))
    (radiusEndpointSource := squareRadiusEndpointSource) (radiusReferenceCell := squareRadiusReferenceCell)
    (radiusReferenceCellOriginal := squareRadiusReferenceCellOriginal) (radiusActual := squareRadiusReferencePrimitive)
    (radiusActualOriginal := squareRadiusReferencePrimitiveOriginal)
    (radiusEndpointGeometric := squareRadiusEndpointSource.program.geometric) (radiusTrace := squareRadiusTrace)
    (radiusEndpointOutput := squareRadiusEndpointSource.program.output) (radiusEndpointOriginal := rfl)
    (radiusEndpointOutputOriginal := rfl) (radiusEndpointComparison := squareRadiusEndpointComparison)
    (radiusEndpointComparisonOriginal := rfl) (radiusTraceOriginal := rfl)
    (radiusPayment := squareRadiusPayment) (radiusPaymentOriginal := rfl)
    (radiusRadiusCompared := squareRadiusCompared) (radiusRadiusComparedOriginal := rfl)
    (radiusReferenceCoefficient := squareRadiusReferenceCoefficient)
    (radiusFirstNorm := 1) (radiusLastNorm := (25 / 9 : Rational) ^ 2)
    (radiusFirstNormOriginal := squareRadiusFirstNorm.symm) (radiusLastNormOriginal := squareRadiusLastNorm.symm)
    (radiusFirstDefined := squareRadiusEndpointsDefined.1) (radiusLastDefined := squareRadiusEndpointsDefined.2)
    (radiusFirstPositive := squareRadiusPhysicalFirstPositive) (radiusLastPositive := squareRadiusPhysicalLastPositive)
    (radiusPhysical := squareRadiusPhysical) (radiusTraceOutput := PeriodMatrix.geometricNamed squareRadiusTrace)
    (radiusDifference := squareRadiusDifference) (radiusTraceOutputOriginal := rfl) (radiusDifferenceOriginal := rfl)
    (radiusPhysicalCompared := squareRadiusPhysicalLogCompared) (radiusPhysicalComparedOriginal := HEq.rfl)
    (radiusEndpointCompared := squareRadiusPositiveEndpointCompared) (radiusEndpointComparedOriginal := HEq.rfl)
    (radiusPair := squareRadiusPositiveTraceCompared) (radiusPairOriginal := rfl)
    (angularCompared := squareAngularFactory) (angularComparedOriginal := rfl)
    (firstName := squareFirstLog) (lastName := squareLastLog) (period := factorComplexPeriod)
    (firstPotential := squareFirstPotential) (lastPotential := squareLastPotential)
    (reading := squareReconstructedOutput)
    (firstNameOriginal := squareFirstLogOriginal) (lastNameOriginal := squareLastLogOriginal)
    (periodOriginal := rfl) (firstPotentialOriginal := rfl) (lastPotentialOriginal := rfl) (readingOriginal := rfl)
    (traceCompared := squareRadiusPositiveTraceCompared.2) (traceComparedOriginal := rfl)
    (reconstruction := squareFactoryReconstructed) (reconstructionOriginal := rfl)
    (grouping := squareGrouped) (groupingOriginal := rfl)

/-- The supplied endpoint reading is the square nonstationary word factory result. -/
private theorem squareFactoryOriginal : SourceReading.Original squareIntegral squareFirstPotential squareLastPotential
    factorComplexPeriod squareWhole.traversal.crossings squareFactoryReading :=
  SourceReading.Original.ofWord
    (unitCalibration := DyadicIntervals.UnitCalibration.calibration)
    (unitPeriodName := DyadicTelescope.namedLogTwo) (unitPeriodOriginal := rfl)
    (unitRow := DyadicIntervals.UnitCalibration.row) (unitRowOriginal := rfl)
    (prepared := squarePrepared) (word := squareWord) (positions := squareWord.positions) (positionsOriginal := rfl)
    (partials := squarePartials) (partialsOriginal := rfl) (raw := squareRaw) (rawOriginal := rfl)
    (path := squareWord.primitiveTo squareWord.terminal rfl) (pathOriginal := rfl) (integral := squareIntegral)
    (sourceGeometric := squareGeometric) (referenceGeometric := squareCoverSources.whole.program.geometric)
    (projected := squareProjected) (bank := squareCoverSources) (leafOutput := squareCoverSources.outputSum)
    (stageCount := squareLeaves.length) (stageCurves := squareChords.pairedCurves)
    (stageIntervals := squareChords.pairedIntervals) (stagePreparations := squareChords.pairedPreparations)
    (stageImaginary := squareSlopeAxes) (stagePrograms := fun index side => (squareSlopePrograms index) side)
    (stageVertex := Canonical) (stagePoint := fun point => point)
    (stageStarts := squareChords.first) (stageFinishes := squareChords.last)
    (stageFirstPoints := squareChords.first) (stageLastPoints := squareChords.last)
    (stageRadialCurves := squareChords.curves) (stageRadialWhole := squareChords.preparations)
    (stageRadialPartitions := squareRadialPartitions) (stageRadialPhysical := squareRadialPhysicals)
    (stageRadialPrograms := squareRadialPrograms) (stageChordPrograms := squareChordPrograms)
    (stageWord := squareChords.positions) (stageRadialOccurrences := squareRadialOccurrences)
    (stageChordOutput := squareChordOutput) (stageRadialOutput := squareRadialOutput)
    (canonicalChords := squareChords) (canonicalWhole := squareWhole)
    (sourceMeaning := squareSourceMeaning) (coverComparison := squareCoverComparison)
    (coveredPair := squareCoveredPair)
    (stageSourceComparison := squareStageSourceComparison) (stageRadialComparison := squareRadialComparison)
    (stageSourceController := squareStageSourceController) (stageRadialController := squareRadialMeaning)
    (wholeProjected := (squareCoveredPair.2.trans squareStageSourceController).trans squareRadialMeaning)
    (canonicalScanner := squareCanonicalScanner) (canonicalReading := squareCanonicalScanOutput)
    (canonicalReadingOriginal := rfl)
    (stageRadialFields := squareRadialComparisonOriginal) (stageSourceFields := squareStageSourceComparisonFields)
    (stageRadialInventory := squareRadialOccurrencesOriginal)
    (stageChordProgramsOriginal := squareChordProgramOriginal)
    (stageRadialProgramsOriginal := squareRadialProgramOriginal)
    (stageRadialPhysicalOriginal := squareRadialPhysicalOriginal) (stageRadialBanks := squareRadial)
    (stageRadialCurvesOriginal := squareChords.curves_original)
    (stagePointFirstOriginal := fun _ => rfl) (stagePointLastOriginal := fun _ => rfl)
    (sourceMeaningOriginal := rfl) (coverComparisonOriginal := rfl)
    (stageSourceComparisonOriginal := squareStageSourceComparisonOriginal)
    (stageRadialComparisonOriginal := squareRadialComparisonFactoryOriginal)
    (stageSourceControllerOriginal := rfl) (stageRadialControllerOriginal := rfl)
    (canonicalScannerOriginal := rfl) (coveredPairOriginal := rfl) (wholeProjectedOriginal := rfl)
    (radiusConjugated := squareConjugatedDifferential) (radiusRadius := squareRadiusDifferential)
    (radiusNumerator := squareRadiusNumerator) (radiusDenominator := squareRadiusDenominator)
    (radiusNumeratorDerivative := squareRadiusNumeratorDerivative)
    (radiusDenominatorDerivative := squareRadiusDenominatorDerivative)
    (radiusNumeratorOriginal := squareRadiusNumeratorOriginal)
    (radiusDenominatorOriginal := squareRadiusDenominatorOriginal)
    (radiusNumeratorDerivativeOriginal := rfl) (radiusDenominatorDerivativeOriginal := rfl)
    (radiusLowerValue := 1) (radiusUpperValue := 16) (radiusFactor := 1 / 15)
    (radiusOrdered := by decide) (radiusFactorOriginal := squareRadiusScaleOriginal)
    (radiusExpression := squareRadiusReferenceExpression) (radiusReferenceLower := 1) (radiusReferenceUpper := 16)
    (radiusReferenceBound := 225) (radiusReferenceBounds := squareRadiusReferenceBounds)
    (radiusReference := squareRadiusReference) (radiusReferenceOriginal := rfl)
    (radiusKernel := squareRadiusKernelOriginal)
    (radiusSingletons := squareWordSingletons) (radiusInside := squareRadiusInside)
    (radiusTangentBound := squareRadiusTangentBound) (radiusDisplacementBound := squareRadiusDisplacementBound)
    (radiusRemainderBound := squareRadiusRemainderBound) (radiusTangent_le := squareRadiusTangent_le)
    (radiusDisplacement := squareRadiusDisplacement) (radiusRemainder := squareRadiusRemainder)
    (radiusEndpointInterval := squareRadiusEndpointInterval) (radiusEndpointFirst := rfl) (radiusEndpointLast := rfl)
    (radiusEndpointInside := squareRadiusEndpointInside) (radiusEndpointLower := 1) (radiusEndpointUpper := 16)
    (radiusEndpointBound := (((squareRadiusEndpointInterval.finish - squareRadiusEndpointInterval.start) *
      (squareRadiusEndpointInterval.finish - squareRadiusEndpointInterval.start)) * 225))
    (radiusEndpointSource := squareRadiusEndpointSource) (radiusReferenceCell := squareRadiusReferenceCell)
    (radiusReferenceCellOriginal := squareRadiusReferenceCellOriginal) (radiusActual := squareRadiusReferencePrimitive)
    (radiusActualOriginal := squareRadiusReferencePrimitiveOriginal)
    (radiusEndpointGeometric := squareRadiusEndpointSource.program.geometric) (radiusTrace := squareRadiusTrace)
    (radiusEndpointOutput := squareRadiusEndpointSource.program.output) (radiusEndpointOriginal := rfl)
    (radiusEndpointOutputOriginal := rfl) (radiusEndpointComparison := squareRadiusEndpointComparison)
    (radiusEndpointComparisonOriginal := rfl) (radiusTraceOriginal := rfl)
    (radiusPayment := squareRadiusPayment) (radiusPaymentOriginal := rfl)
    (radiusRadiusCompared := squareRadiusCompared) (radiusRadiusComparedOriginal := rfl)
    (radiusReferenceCoefficient := squareRadiusReferenceCoefficient)
    (radiusFirstNorm := 1) (radiusLastNorm := (25 / 9 : Rational) ^ 2)
    (radiusFirstNormOriginal := squareRadiusFirstNorm.symm) (radiusLastNormOriginal := squareRadiusLastNorm.symm)
    (radiusFirstDefined := squareRadiusEndpointsDefined.1) (radiusLastDefined := squareRadiusEndpointsDefined.2)
    (radiusFirstPositive := squareRadiusPhysicalFirstPositive) (radiusLastPositive := squareRadiusPhysicalLastPositive)
    (radiusPhysical := squareRadiusPhysical) (radiusTraceOutput := PeriodMatrix.geometricNamed squareRadiusTrace)
    (radiusDifference := squareRadiusDifference) (radiusTraceOutputOriginal := rfl) (radiusDifferenceOriginal := rfl)
    (radiusPhysicalCompared := squareRadiusPhysicalLogCompared) (radiusPhysicalComparedOriginal := HEq.rfl)
    (radiusEndpointCompared := squareRadiusPositiveEndpointCompared) (radiusEndpointComparedOriginal := HEq.rfl)
    (radiusPair := squareRadiusPositiveTraceCompared) (radiusPairOriginal := rfl)
    (angularCompared := squareAngularFactory) (angularComparedOriginal := rfl)
    (firstName := squareFirstLog) (lastName := squareLastLog) (period := factorComplexPeriod)
    (firstPotential := squareFirstPotential) (lastPotential := squareLastPotential)
    (reading := squareReconstructedOutput)
    (firstNameOriginal := squareFirstLogOriginal) (lastNameOriginal := squareLastLogOriginal)
    (periodOriginal := rfl) (firstPotentialOriginal := rfl) (lastPotentialOriginal := rfl) (readingOriginal := rfl)
    (traceCompared := squareRadiusPositiveTraceCompared.2) (traceComparedOriginal := rfl)
    (reconstruction := squareFactoryReconstructed) (reconstructionOriginal := rfl)
    (grouping := squareGrouped) (groupingOriginal := rfl)
    squareFactoryReading HEq.rfl

/-- The first physical cut is the original unit point. -/
private theorem secondUnitCut : secondCuts 0 = 1 := by
  rw [secondInitialCut, secondWhole.start_eq, factorPrepared.edge_start, first_point]

/-- The original independently scanned direction is the positive unit ray. -/
private theorem secondUnitPhase : secondWhole.traversal.initial.direction.value = ⟨1, 0⟩ := by
  rw [secondInitialPhase, secondUnitCut]
  decide

/-- The original raw endpoint fold compares its saved output and geometry. -/
private def secondFirstRawCompared := Endpoint.folds_equivalent factorCanonical
  secondFirstObservation.initial.quadrant secondFirstObservation.initial.program factorQuarterHeads
  secondFirstObservation.head (fun entry => vectorOfFn_apply _ entry) secondFirstObservation.head_eq
  secondFirstObservation.raw secondFirstObservation.raw_output secondFirstObservation.raw_geometric

/-- The saved first observation is exactly the adoption of its own caches. -/
private theorem secondFirstObservationOriginal : secondFirstObservation = Endpoint.Observation.ofCaches
    secondFirstObservation.initial secondFirstObservation.head secondFirstObservation.head_eq secondFirstObservation.raw
    secondFirstObservation.raw_output secondFirstObservation.raw_geometric secondFirstObservation.fold
    secondFirstObservation.fold_eq := by
  generalize secondFirstObservation = actual
  rcases actual with ⟨initial, ⟨⟨head, head_eq⟩, ⟨⟨raw, raw_output, raw_geometric⟩, ⟨fold, fold_eq⟩⟩⟩⟩
  rw [Endpoint.Observation.ofCaches_original]
  rfl

/-- The original first endpoint fold is zero at the independently checked unit ray. -/
private def secondFirstEndpointZero : Equivalence.NamedEquivalent secondFirstObservation.fold.1.name
    (CoherentNamed.Coherence.exact 0).name :=
  Endpoint.Observation.zero_ofComparison factorCanonical factorCanonical.periodProgram rfl factorPeriodFold rfl
    secondWhole.traversal.initial.direction secondUnitPhase secondFirstObservation
    (factorEndpointCompared secondFirstObservation)

/-- The original potential uses the same two completed zero comparisons. -/
private def secondFirstPotentialZero : Equivalence.NamedEquivalent secondFirstPotential.name
    (CoherentNamed.Coherence.exact 0).name :=
  Word.Oriented.unitPotentialZero factorFirstLog secondFirstObservation.fold.1 secondFirstPotential rfl
    factorFirstLogZero secondFirstEndpointZero

/-- Calibrate the actual first potential against the independent unit anchor. -/
private def secondUnitCalibration : Equivalence.NamedEquivalent secondFirstPotential.name
    Chart.Anchor.Unit.exactOneAnchor.output.name :=
  Word.Oriented.unit_potential_ofObservations factorCanonical factorCanonical.periodProgram rfl factorPeriodFold rfl rfl
    secondWhole.traversal.initial.direction secondUnitPhase
    secondFirstObservation.initial secondFirstObservation.head secondFirstObservation.head_eq secondFirstObservation.raw
    secondFirstObservation.raw_output secondFirstObservation.raw_geometric secondFirstObservation.fold
    secondFirstObservation.fold_eq secondFirstObservation secondFirstObservationOriginal rfl
    factorQuarterHeads (fun entry => vectorOfFn_apply _ entry) secondFirstRawCompared rfl
    factorPeriodCompared rfl (factorEndpointCompared secondFirstObservation) rfl
    factorRadiusPhysicalFirstPositive factorFirstLog factorFirstLogOriginal factorFirstLogZero rfl
    secondFirstEndpointZero rfl factorUnitSeedZero rfl secondFirstPotential rfl secondFirstPotentialZero rfl

/-- The calibration retains the original unit, period and endpoint programmes. -/
private theorem secondUnitOriginal : SourceReading.UnitOriginal secondFirstPotential secondUnitCalibration :=
  @SourceReading.UnitOriginal.ofObservations factorCanonical factorCanonical.periodProgram rfl factorPeriodFold rfl rfl
    secondWhole.traversal.initial.direction secondUnitPhase
    secondFirstObservation.initial secondFirstObservation.head secondFirstObservation.head_eq secondFirstObservation.raw
    secondFirstObservation.raw_output secondFirstObservation.raw_geometric secondFirstObservation.fold
    secondFirstObservation.fold_eq secondFirstObservation secondFirstObservationOriginal rfl
    factorQuarterHeads (fun entry => vectorOfFn_apply _ entry) secondFirstRawCompared rfl
    factorPeriodCompared rfl (factorEndpointCompared secondFirstObservation) rfl
    factorRadiusPhysicalFirstPositive factorFirstLog factorFirstLogOriginal factorFirstLogZero rfl
    secondFirstEndpointZero rfl factorUnitSeedZero rfl secondFirstPotential rfl secondFirstPotentialZero rfl
    secondUnitCalibration rfl

/-- The empty-word source certificate retains the original potential and complex period. -/
private def secondEmptyReading := SourceReading.ofEmptyWord source factorSourceNonzero factorEmptyIntegral
  secondFirstPotential factorComplexPeriod factorEmptyPrepared factorEmptyScan source_time source_time rfl

/-- Complete the original empty source with its actual FTC and unit calibration. -/
private def secondEmptyFinishedReading := Endpoint.Reading.finish_ofComparisons factorEmptyIntegral.output
  secondFirstPotential secondFirstPotential factorComplexPeriod (BranchAt.output source) (BranchAt.output source)
  factorEmptyScan.traversal.crossings secondEmptyReading.comparison
  (factorEmptyIntegral.comparison.trans
    (Arithmetic.Add.coherentAdd_comm (CoherentNamed.neg (BranchAt.output source)) (BranchAt.output source)))
  (Word.Oriented.unitSeedCalibration (BranchAt.output source) secondFirstPotential factorSeedOriginal
    secondUnitCalibration)

/-- Certify the same singleton source and its actual finished controller. -/
private def secondEmptyFinished := SourceReading.Finished.ofIntegral
  (endpoint := BranchAt.output) (source := fun step : FactorChunk _ _ => step.1)
  (observed := fun step : FactorChunk _ _ => step.2) (path := factorEmptyPath)
  (potential := secondFirstPotential) (period := factorComplexPeriod) (count := factorEmptyScan.traversal.crossings)
  (step := ⟨factorEmptyWord.primitive, factorEmptyIntegral⟩) (included := True.intro) (pathOriginal := HEq.rfl)
  (initialPotential := secondFirstPotential) (reading := secondEmptyReading.comparison)
  (sourceOriginal := secondEmptyReading.original) (whole := factorEmptyIntegral.comparison) (wholeOriginal := rfl)
  (calibration := secondUnitCalibration) (calibrationOriginal := secondUnitOriginal)
  (seedOriginal := factorSeedOriginal) (actual := secondEmptyFinishedReading) (actualOriginal := rfl)

/-- The original initial winding is zero, as is the independently scanned prefix count. -/
private theorem secondEmptyCount : factorEmptyScan.traversal.crossings = secondInitial.winding := by
  rw [factorEmptyCrossings]
  rfl

/-- The product seed is the original factor anchor transported to the same unit point. -/
private theorem squareSeedOriginal : BranchAt.output squareSource = Chart.Anchor.Unit.exactOneAnchor.output :=
  (BranchAt.onCurve_output source square 0 _).trans factorSeedOriginal

/-- The product's initial positive-log cache vanishes at its actual unit norm. -/
private def squareFirstLogZero : Equivalence.NamedEquivalent squareFirstLog.name
    (CoherentNamed.Coherence.exact 0).name :=
  Positive.Coherent.one_ofOutput squareRadiusPhysicalFirstPositive squareFirstLog squareFirstLogOriginal

/-- The first physical cut is the original unit point. -/
private theorem squareUnitCut : squareCuts 0 = 1 := by
  rw [squareInitialCut, squareWhole.start_eq, squarePrepared.edge_start, square_first]

/-- The original independently scanned direction is the positive unit ray. -/
private theorem squareUnitPhase : squareWhole.traversal.initial.direction.value = ⟨1, 0⟩ := by
  rw [squareInitialPhase, squareUnitCut]
  decide

/-- The original raw endpoint fold compares its saved output and geometry. -/
private def squareFirstRawCompared := Endpoint.folds_equivalent factorCanonical
  squareFirstObservation.initial.quadrant squareFirstObservation.initial.program factorQuarterHeads
  squareFirstObservation.head (fun entry => vectorOfFn_apply _ entry) squareFirstObservation.head_eq
  squareFirstObservation.raw squareFirstObservation.raw_output squareFirstObservation.raw_geometric

/-- The saved first observation is exactly the adoption of its own caches. -/
private theorem squareFirstObservationOriginal : squareFirstObservation = Endpoint.Observation.ofCaches
    squareFirstObservation.initial squareFirstObservation.head squareFirstObservation.head_eq squareFirstObservation.raw
    squareFirstObservation.raw_output squareFirstObservation.raw_geometric squareFirstObservation.fold
    squareFirstObservation.fold_eq := by
  generalize squareFirstObservation = actual
  rcases actual with ⟨initial, ⟨⟨head, head_eq⟩, ⟨⟨raw, raw_output, raw_geometric⟩, ⟨fold, fold_eq⟩⟩⟩⟩
  rw [Endpoint.Observation.ofCaches_original]
  rfl

/-- The original first endpoint fold is zero at the independently checked unit ray. -/
private def squareFirstEndpointZero : Equivalence.NamedEquivalent squareFirstObservation.fold.1.name
    (CoherentNamed.Coherence.exact 0).name :=
  Endpoint.Observation.zero_ofComparison factorCanonical factorCanonical.periodProgram rfl factorPeriodFold rfl
    squareWhole.traversal.initial.direction squareUnitPhase squareFirstObservation
    (factorEndpointCompared squareFirstObservation)

/-- The original potential uses the same two completed zero comparisons. -/
private def squareFirstPotentialZero : Equivalence.NamedEquivalent squareFirstPotential.name
    (CoherentNamed.Coherence.exact 0).name :=
  Word.Oriented.unitPotentialZero squareFirstLog squareFirstObservation.fold.1 squareFirstPotential rfl
    squareFirstLogZero squareFirstEndpointZero

/-- Calibrate the actual first potential against the independent unit anchor. -/
private def squareUnitCalibration : Equivalence.NamedEquivalent squareFirstPotential.name
    Chart.Anchor.Unit.exactOneAnchor.output.name :=
  Word.Oriented.unit_potential_ofObservations factorCanonical factorCanonical.periodProgram rfl factorPeriodFold rfl rfl
    squareWhole.traversal.initial.direction squareUnitPhase
    squareFirstObservation.initial squareFirstObservation.head squareFirstObservation.head_eq squareFirstObservation.raw
    squareFirstObservation.raw_output squareFirstObservation.raw_geometric squareFirstObservation.fold
    squareFirstObservation.fold_eq squareFirstObservation squareFirstObservationOriginal rfl
    factorQuarterHeads (fun entry => vectorOfFn_apply _ entry) squareFirstRawCompared rfl
    factorPeriodCompared rfl (factorEndpointCompared squareFirstObservation) rfl
    squareRadiusPhysicalFirstPositive squareFirstLog squareFirstLogOriginal squareFirstLogZero rfl
    squareFirstEndpointZero rfl factorUnitSeedZero rfl squareFirstPotential rfl squareFirstPotentialZero rfl

/-- The calibration retains the original unit, period and endpoint programmes. -/
private theorem squareUnitOriginal : SourceReading.UnitOriginal squareFirstPotential squareUnitCalibration :=
  @SourceReading.UnitOriginal.ofObservations factorCanonical factorCanonical.periodProgram rfl factorPeriodFold rfl rfl
    squareWhole.traversal.initial.direction squareUnitPhase
    squareFirstObservation.initial squareFirstObservation.head squareFirstObservation.head_eq squareFirstObservation.raw
    squareFirstObservation.raw_output squareFirstObservation.raw_geometric squareFirstObservation.fold
    squareFirstObservation.fold_eq squareFirstObservation squareFirstObservationOriginal rfl
    factorQuarterHeads (fun entry => vectorOfFn_apply _ entry) squareFirstRawCompared rfl
    factorPeriodCompared rfl (factorEndpointCompared squareFirstObservation) rfl
    squareRadiusPhysicalFirstPositive squareFirstLog squareFirstLogOriginal squareFirstLogZero rfl
    squareFirstEndpointZero rfl factorUnitSeedZero rfl squareFirstPotential rfl squareFirstPotentialZero rfl
    squareUnitCalibration rfl

/-- The square's actual source point is nonzero. -/
private theorem squareSourceNonzero : square.point squareSource.1 ≠ 0 := by
  change square.point 0 ≠ 0
  rw [square_first]
  decide

/-- The empty word starts at the same original product source. -/
private def squareEmptyWord : Word squareDifferential squareSource [] := .nil squareSource squareSourceNonzero

/-- The original empty word retains its own completed Integral. -/
private def squareEmptyIntegral : PrimitivePath.Integral squareEmptyWord.primitive :=
  squareEmptyWord.primitive.prepareIntegral

/-- Prepare the original differential on its zero-width initial interval. -/
private def squareEmptyPrepared := Turning.Prepared.ofDifferential squareDifferential 0 0

/-- The retained product clearance applies to its whole scan interval. -/
private def squareWholeClearance : Clearance.Pair.Basic.Certificate
    squarePrepared.edge.realPart squarePrepared.edge.imagPart squareWhole.interval where
  bound := squareClearance.bound
  positive := squareClearance.positive
  lower := by
    intro time inside
    apply squareClearance.lower time
    exact ⟨((squareWhole.start_eq.trans squarePrepared.edge_start).symm.le.trans inside.1),
      inside.2.trans (squareWhole.stop_eq.trans squarePrepared.edge_stop).le⟩

/-- The original whole scan and its clearance construct the actual singleton comparison. -/
private def squareEmptyScan : Winding.Comparison squareEmptyPrepared.edge 1 := by
  change Winding.Comparison (squarePrepared.edge.restrict 0 0) 1
  exact Winding.Stationary.comparison (by decide) squareWhole squareWholeClearance 0 squareScanInitial

/-- The original empty word proves the independent scan has no crossings. -/
private theorem squareEmptyCrossings : squareEmptyScan.traversal.crossings = 0 :=
  Word.nil_crossings (differential := squareDifferential) squareSource squareSourceNonzero
    squareEmptyPrepared squareEmptyScan rfl rfl

/-- The empty-word source certificate retains the original potential and complex period. -/
private def squareEmptyReading := SourceReading.ofEmptyWord squareSource squareSourceNonzero squareEmptyIntegral
  squareFirstPotential factorComplexPeriod squareEmptyPrepared squareEmptyScan rfl rfl rfl

/-- Each heterogeneous step retains its own original path and Integral. -/
private abbrev SquareChunk (first last : BranchAt square) :=
  (path : PrimitivePath (BranchAt.output first) (BranchAt.output last)) × PrimitivePath.Integral path

/-- Read the path retained by a square chunk. -/
private def squarePathSource {first last : BranchAt square} (step : SquareChunk first last) := step.1

/-- Read the integral retained by the same square chunk. -/
private def squareObserved {first last : BranchAt square} (step : SquareChunk first last) :
    PrimitivePath.Integral (squarePathSource step) := step.2

/-- The singleton path retains the original empty Integral at the actual product source. -/
private def squareEmptyPath : Data.List.Path SquareChunk (fun _ => True) squareSource [squareSource] :=
  .cons ⟨squareEmptyWord.primitive, squareEmptyIntegral⟩ (.nil _ True.intro)

/-- Complete the original empty source with its actual FTC and unit calibration. -/
private def squareEmptyFinishedReading := Endpoint.Reading.finish_ofComparisons squareEmptyIntegral.output
  squareFirstPotential squareFirstPotential factorComplexPeriod (BranchAt.output squareSource)
  (BranchAt.output squareSource)
  squareEmptyScan.traversal.crossings squareEmptyReading.comparison
  (squareEmptyIntegral.comparison.trans
    (Arithmetic.Add.coherentAdd_comm (CoherentNamed.neg (BranchAt.output squareSource)) (BranchAt.output squareSource)))
  (Word.Oriented.unitSeedCalibration (BranchAt.output squareSource) squareFirstPotential squareSeedOriginal
    squareUnitCalibration)

/-- Certify the same singleton source and its actual finished controller. -/
private def squareEmptyFinished := SourceReading.Finished.ofIntegral
  (endpoint := BranchAt.output) (source := fun step : SquareChunk _ _ => step.1)
  (observed := fun step : SquareChunk _ _ => step.2) (path := squareEmptyPath)
  (potential := squareFirstPotential) (period := factorComplexPeriod) (count := squareEmptyScan.traversal.crossings)
  (step := ⟨squareEmptyWord.primitive, squareEmptyIntegral⟩) (included := True.intro) (pathOriginal := HEq.rfl)
  (initialPotential := squareFirstPotential) (reading := squareEmptyReading.comparison)
  (sourceOriginal := squareEmptyReading.original) (whole := squareEmptyIntegral.comparison) (wholeOriginal := rfl)
  (calibration := squareUnitCalibration) (calibrationOriginal := squareUnitOriginal)
  (seedOriginal := squareSeedOriginal) (actual := squareEmptyFinishedReading) (actualOriginal := rfl)

/-- The original initial winding is zero, as is the independently scanned prefix count. -/
private theorem squareEmptyCount : squareEmptyScan.traversal.crossings = squareInitial.winding := by
  rw [squareEmptyCrossings]
  rfl

/-- The completed prefix retains the same original potential, period and initial winding. -/
example : SourceReading.Finished BranchAt.output (fun step : SquareChunk _ _ => step.1)
    (fun step : SquareChunk _ _ => step.2) squareEmptyPath squareFirstPotential factorComplexPeriod
    squareInitial.winding := by
  rw [← squareEmptyCount]
  exact squareEmptyFinished

/-- Adopt the genuine completed reading and its original factory provenance without replay. -/
private def factorSourceReading := SourceReading.ofCaches factorFactoryReading factorFactoryOriginal

/-- The retained prefix ends at the original source of the nonempty factor word. -/
private theorem factorEmptyTerminal : factorEmptyPath.terminal = source := rfl

/-- The append step retains the original word primitive and its completed integral. -/
private def factorAppendStep : FactorChunk factorEmptyPath.terminal factorWord.terminal :=
  ⟨factorWord.primitiveTo factorWord.terminal rfl, factorIntegral⟩

/-- The callback path is the original factor word's primitive. -/
private theorem factorAppendPath : factorPathSource factorAppendStep = factorWord.primitive := rfl

/-- Transport the completed original prefix to its actual initial lift's winding. -/
private def factorInitialFinished : SourceReading.Finished BranchAt.output factorPathSource factorObserved
    factorEmptyPath factorFirstPotential factorComplexPeriod factorInitial.winding := by
  rw [← factorEmptyCount]
  exact factorEmptyFinished

/-- Append the original nonempty factor word using its retained integral and source reading. -/
private def factorAppended := SourceReading.Finished.appendWord factorPathSource factorObserved factorEmptyPath
  factorPrepared factorWhole factorWord factorBank (oneFirst factorPrepared source source_time)
  (oneLast factorPrepared source target cell factor_target_nonzero target_time) factorAppendStep True.intro
  factorAppendPath factorFirstPotential factorLastPotential factorComplexPeriod factorInitial rfl
  factorInitialFinished factorSourceReading

/-- The appended controller finishes the actual two-step path at the original scanned count. -/
example : SourceReading.Finished BranchAt.output factorPathSource factorObserved
    (factorEmptyPath.append (.cons factorAppendStep (.nil _ True.intro))) factorLastPotential factorComplexPeriod
    (factorInitial.winding + factorWhole.traversal.crossings) := factorAppended.1

/-- The appended branch is exactly the original factor bank's sequential construction. -/
example : factorAppended.2 = factorBranches :=
  SourceReading.Finished.appendWord_branches factorPathSource factorObserved factorEmptyPath factorPrepared
    factorWhole factorWord factorBank (oneFirst factorPrepared source source_time)
    (oneLast factorPrepared source target cell factor_target_nonzero target_time) factorAppendStep True.intro
    factorAppendPath factorFirstPotential factorLastPotential factorComplexPeriod factorInitial rfl
    factorInitialFinished factorSourceReading

/-- The retained branch winding reads the original whole scan. -/
example : factorAppended.2.final.winding = factorInitial.winding + factorWhole.traversal.crossings :=
  SourceReading.Finished.appendWord_winding factorPathSource factorObserved factorEmptyPath factorPrepared
    factorWhole factorWord factorBank (oneFirst factorPrepared source source_time)
    (oneLast factorPrepared source target cell factor_target_nonzero target_time) factorAppendStep True.intro
    factorAppendPath factorFirstPotential factorLastPotential factorComplexPeriod factorInitial rfl
    factorInitialFinished factorSourceReading

/-- The same winding reads the original mapped occurrences in their signed order. -/
example : factorAppended.2.final.winding = factorInitial.winding +
    (factorWord.positions.map (fun index => (factorBank.mappedWord.get index).crossings)).foldl Int.add 0 :=
  SourceReading.Finished.appendWord_mapped_fold factorPathSource factorObserved factorEmptyPath factorPrepared
    factorWhole factorWord factorBank (oneFirst factorPrepared source source_time)
    (oneLast factorPrepared source target cell factor_target_nonzero target_time) factorAppendStep True.intro
    factorAppendPath factorFirstPotential factorLastPotential factorComplexPeriod factorInitial rfl
    factorInitialFinished factorSourceReading factorBank.mappedWord

/-- The retained prefix terminal and the callback path preserve the original indices. -/
example : factorEmptyPath.terminal = source ∧ factorPathSource factorAppendStep = factorWord.primitive :=
  ⟨factorEmptyTerminal, factorAppendPath⟩

/-- The callback retains the original completed factor integral. -/
example : factorObserved factorAppendStep = factorIntegral := rfl

/-- Adoption retains the supplied original endpoint comparison literally. -/
example : factorSourceReading.comparison = factorFactoryReading :=
  SourceReading.ofCaches_comparison factorFactoryReading factorFactoryOriginal

/-- The adopted factory reading retains the original integral output and independent scan count. -/
example : Endpoint.Reading factorIntegral.output factorFirstPotential factorLastPotential
    factorComplexPeriod factorWhole.traversal.crossings := factorSourceReading.comparison

/-- The adopted reading uses the original whole integral and chronological signed occurrence heads. -/
example : factorIntegral.output = (factorWord.primitiveTo factorWord.terminal rfl).integralSum ∧
    factorIntegral.heads = [(Cell.Oriented.primitive factor).program.output] := by
  refine ⟨factorIntegral.output_original, ?_⟩
  have actual := factorIntegral.heads_original
  rw [Word.Oriented.primitiveTo_programs] at actual
  cases actual with
  | cons first rest =>
    cases rest
    cases first
    rfl

/-- The adopted comparison uses terminal minus initial potential and the actual signed complex period. -/
example : Equivalence.NamedEquivalent factorIntegral.output.name
    (CoherentNamed.add (subtractName factorLastPotential factorFirstPotential)
      (CoherentNamed.mul (CoherentNamed.Coherence.exact (factorWhole.traversal.crossings : Canonical))
        (CoherentNamed.mul (CoherentNamed.Coherence.exact Gaussian.Constants.imaginaryUnit)
          factorPeriodFold.1))).name :=
  factorSourceReading.comparison

/-- Both independent requested starts are preserved by the adopted original factory reading. -/
example (sourceStart endpointStart : Nat) (tolerance : Rational) (positive : 0 < tolerance) :
    sourceStart ≤ (factorSourceReading.comparison.compare sourceStart endpointStart tolerance positive).leftIndex ∧
      endpointStart ≤
        (factorSourceReading.comparison.compare sourceStart endpointStart tolerance positive).rightIndex :=
  ⟨(factorSourceReading.comparison.compare sourceStart endpointStart tolerance positive).left_ge,
    (factorSourceReading.comparison.compare sourceStart endpointStart tolerance positive).right_ge⟩

/-- The original integral compares with the scanned last-minus-first potential and signed period. -/
private def factorComplexEndpointCompared := factorReconstructed.trans factorGrouped

/-- The actual comparison uses the original scan count and the complex period in endpoint order. -/
example : Endpoint.Reading factorIntegral.output factorFirstPotential factorLastPotential
    factorComplexPeriod factorWhole.traversal.crossings := factorComplexEndpointCompared

/-- The reconstructed comparison preserves both independently requested starting stages. -/
example (sourceStart endpointStart : Nat) (tolerance : Rational) (positive : 0 < tolerance) :
    sourceStart ≤ (factorComplexEndpointCompared.compare sourceStart endpointStart tolerance positive).leftIndex ∧
      endpointStart ≤ (factorComplexEndpointCompared.compare sourceStart endpointStart tolerance positive).rightIndex :=
  ⟨(factorComplexEndpointCompared.compare sourceStart endpointStart tolerance positive).left_ge,
    (factorComplexEndpointCompared.compare sourceStart endpointStart tolerance positive).right_ge⟩

/-- The original cover source bank retains exactly the factor scan's leaf inventory. -/
example : factorLeaves = factorWhole.traversal.cover.leaves := factorCoverSources.leaves_original

/-- The initial and terminal observations compare their own retained folds. -/
example :
    Equivalence.NamedEquivalent factorFirstObservation.fold.1.name
        (PeriodMatrix.geometricNamed factorFirstObservation.fold.2).name ×
      Equivalence.NamedEquivalent factorLastObservation.fold.1.name
        (PeriodMatrix.geometricNamed factorLastObservation.fold.2).name :=
  ⟨factorEndpointCompared factorFirstObservation, factorEndpointCompared factorLastObservation⟩

/-- Construct the second original word's sequential lift from its own saved bank. -/
private def secondBranches := secondBank.sequential
  (oneFirst factorPrepared source source_time)
  (oneLast factorPrepared source target secondCell factor_target_nonzero target_time) secondInitial rfl

/-- Adopt the second word's actual factory reading and provenance. -/
private def secondSourceReading := SourceReading.ofCaches secondFactoryReading secondFactoryOriginal

/-- The append step retains the original word primitive and its completed integral. -/
private def secondAppendStep : FactorChunk factorEmptyPath.terminal secondWord.terminal :=
  ⟨secondWord.primitiveTo secondWord.terminal rfl, secondIntegral⟩

/-- The callback path is the original second word's primitive. -/
private theorem secondAppendPath : factorPathSource secondAppendStep = secondWord.primitive := rfl

/-- Transport the completed original prefix to its actual initial lift's winding. -/
private def secondInitialFinished : SourceReading.Finished BranchAt.output factorPathSource factorObserved
    factorEmptyPath secondFirstPotential factorComplexPeriod secondInitial.winding := by
  rw [← secondEmptyCount]
  exact secondEmptyFinished

/-- Append the original nonempty second word using its retained integral and source reading. -/
private def secondAppended := SourceReading.Finished.appendWord factorPathSource factorObserved factorEmptyPath
  factorPrepared secondWhole secondWord secondBank (oneFirst factorPrepared source source_time)
  (oneLast factorPrepared source target secondCell factor_target_nonzero target_time) secondAppendStep True.intro
  secondAppendPath secondFirstPotential secondLastPotential factorComplexPeriod secondInitial rfl
  secondInitialFinished secondSourceReading

/-- The appended controller finishes the actual two-step path at the original scanned count. -/
example : SourceReading.Finished BranchAt.output factorPathSource factorObserved
    (factorEmptyPath.append (.cons secondAppendStep (.nil _ True.intro))) secondLastPotential factorComplexPeriod
    (secondInitial.winding + secondWhole.traversal.crossings) := secondAppended.1

/-- The appended branch is exactly the original second bank's sequential construction. -/
example : secondAppended.2 = secondBranches :=
  SourceReading.Finished.appendWord_branches factorPathSource factorObserved factorEmptyPath factorPrepared
    secondWhole secondWord secondBank (oneFirst factorPrepared source source_time)
    (oneLast factorPrepared source target secondCell factor_target_nonzero target_time) secondAppendStep True.intro
    secondAppendPath secondFirstPotential secondLastPotential factorComplexPeriod secondInitial rfl
    secondInitialFinished secondSourceReading

/-- The retained branch winding reads the original whole scan. -/
example : secondAppended.2.final.winding = secondInitial.winding + secondWhole.traversal.crossings :=
  SourceReading.Finished.appendWord_winding factorPathSource factorObserved factorEmptyPath factorPrepared
    secondWhole secondWord secondBank (oneFirst factorPrepared source source_time)
    (oneLast factorPrepared source target secondCell factor_target_nonzero target_time) secondAppendStep True.intro
    secondAppendPath secondFirstPotential secondLastPotential factorComplexPeriod secondInitial rfl
    secondInitialFinished secondSourceReading

/-- The same winding reads the original mapped occurrences in their signed order. -/
example : secondAppended.2.final.winding = secondInitial.winding +
    (secondWord.positions.map (fun index => (secondBank.mappedWord.get index).crossings)).foldl Int.add 0 :=
  SourceReading.Finished.appendWord_mapped_fold factorPathSource factorObserved factorEmptyPath factorPrepared
    secondWhole secondWord secondBank (oneFirst factorPrepared source source_time)
    (oneLast factorPrepared source target secondCell factor_target_nonzero target_time) secondAppendStep True.intro
    secondAppendPath secondFirstPotential secondLastPotential factorComplexPeriod secondInitial rfl
    secondInitialFinished secondSourceReading secondBank.mappedWord

/-- The callback retains the second word's original completed integral. -/
example : factorObserved secondAppendStep = secondIntegral := rfl

/-- The adopted source comparison is exactly the second word's genuine factory result. -/
example : secondSourceReading.comparison = secondFactoryReading :=
  SourceReading.ofCaches_comparison secondFactoryReading secondFactoryOriginal

/-- The factory reads the second integral, endpoint potentials, period and independent scan count. -/
example : Endpoint.Reading secondIntegral.output secondFirstPotential secondLastPotential
    factorComplexPeriod secondWhole.traversal.crossings := secondSourceReading.comparison

/-- The original second cover source retains exactly its scan's leaf inventory. -/
example : secondLeaves = secondWhole.traversal.cover.leaves := secondCoverSources.leaves_original

/-- The second source reads terminal minus initial potential and its actual signed complex period. -/
example : Equivalence.NamedEquivalent secondIntegral.output.name
    (CoherentNamed.add (subtractName secondLastPotential secondFirstPotential)
      (CoherentNamed.mul (CoherentNamed.Coherence.exact (secondWhole.traversal.crossings : Canonical))
        (CoherentNamed.mul (CoherentNamed.Coherence.exact Gaussian.Constants.imaginaryUnit)
          factorPeriodFold.1))).name := secondSourceReading.comparison

/-- The second integral retains its original output and unit-scaled occurrence head. -/
example : secondIntegral.output = (secondWord.primitiveTo secondWord.terminal rfl).integralSum ∧
    secondIntegral.heads = [secondProgram.output] := by
  refine ⟨secondIntegral.output_original, ?_⟩
  have actual := secondIntegral.heads_original
  rw [Word.Oriented.primitiveTo_programs] at actual
  cases actual with
  | cons first rest =>
    cases rest
    cases first
    rfl

/-- The second endpoint observations compare their own retained output and geometric folds. -/
example :
    Equivalence.NamedEquivalent secondFirstObservation.fold.1.name
        (PeriodMatrix.geometricNamed secondFirstObservation.fold.2).name ×
      Equivalence.NamedEquivalent secondLastObservation.fold.1.name
        (PeriodMatrix.geometricNamed secondLastObservation.fold.2).name :=
  ⟨factorEndpointCompared secondFirstObservation, factorEndpointCompared secondLastObservation⟩

/-- The adopted second reading preserves both independently requested starting stages. -/
example (sourceStart endpointStart : Nat) (tolerance : Rational) (positive : 0 < tolerance) :
    sourceStart ≤ (secondSourceReading.comparison.compare sourceStart endpointStart tolerance positive).leftIndex ∧
      endpointStart ≤
        (secondSourceReading.comparison.compare sourceStart endpointStart tolerance positive).rightIndex :=
  ⟨(secondSourceReading.comparison.compare sourceStart endpointStart tolerance positive).left_ge,
    (secondSourceReading.comparison.compare sourceStart endpointStart tolerance positive).right_ge⟩

/-- Construct the original product word's sequential lift from its saved bank. -/
private def squareBranches := squareBank.sequential
  (oneFirst squarePrepared squareSource rfl)
  (oneLast squarePrepared squareSource squareTarget squareCell
    (square_domain 1 (by decide) (by decide)).2 rfl) squareInitial rfl

/-- Adopt the square word's actual factory reading and provenance. -/
private def squareSourceReading := SourceReading.ofCaches squareFactoryReading squareFactoryOriginal

/-- The append step retains the original word primitive and its completed integral. -/
private def squareAppendStep : SquareChunk squareEmptyPath.terminal squareWord.terminal :=
  ⟨squareWord.primitiveTo squareWord.terminal rfl, squareIntegral⟩

/-- The callback path is the original square word's primitive. -/
private theorem squareAppendPath : squarePathSource squareAppendStep = squareWord.primitive := rfl

/-- Transport the completed original prefix to its actual initial lift's winding. -/
private def squareInitialFinished : SourceReading.Finished BranchAt.output squarePathSource squareObserved
    squareEmptyPath squareFirstPotential factorComplexPeriod squareInitial.winding := by
  rw [← squareEmptyCount]
  exact squareEmptyFinished

/-- Append the original nonempty square word using its retained integral and source reading. -/
private def squareAppended := SourceReading.Finished.appendWord squarePathSource squareObserved squareEmptyPath
  squarePrepared squareWhole squareWord squareBank (oneFirst squarePrepared squareSource rfl)
  (oneLast squarePrepared squareSource squareTarget squareCell
    (square_domain 1 (by decide) (by decide)).2 rfl) squareAppendStep True.intro
  squareAppendPath squareFirstPotential squareLastPotential factorComplexPeriod squareInitial rfl
  squareInitialFinished squareSourceReading

/-- The appended controller finishes the actual two-step path at the original scanned count. -/
example : SourceReading.Finished BranchAt.output squarePathSource squareObserved
    (squareEmptyPath.append (.cons squareAppendStep (.nil _ True.intro))) squareLastPotential factorComplexPeriod
    (squareInitial.winding + squareWhole.traversal.crossings) := squareAppended.1

/-- The appended branch is exactly the original square bank's sequential construction. -/
example : squareAppended.2 = squareBranches :=
  SourceReading.Finished.appendWord_branches squarePathSource squareObserved squareEmptyPath squarePrepared
    squareWhole squareWord squareBank (oneFirst squarePrepared squareSource rfl)
    (oneLast squarePrepared squareSource squareTarget squareCell
      (square_domain 1 (by decide) (by decide)).2 rfl) squareAppendStep True.intro
    squareAppendPath squareFirstPotential squareLastPotential factorComplexPeriod squareInitial rfl
    squareInitialFinished squareSourceReading

/-- The retained branch winding reads the original whole scan. -/
example : squareAppended.2.final.winding = squareInitial.winding + squareWhole.traversal.crossings :=
  SourceReading.Finished.appendWord_winding squarePathSource squareObserved squareEmptyPath squarePrepared
    squareWhole squareWord squareBank (oneFirst squarePrepared squareSource rfl)
    (oneLast squarePrepared squareSource squareTarget squareCell
      (square_domain 1 (by decide) (by decide)).2 rfl) squareAppendStep True.intro
    squareAppendPath squareFirstPotential squareLastPotential factorComplexPeriod squareInitial rfl
    squareInitialFinished squareSourceReading

/-- The same winding reads the original mapped occurrences in their signed order. -/
example : squareAppended.2.final.winding = squareInitial.winding +
    (squareWord.positions.map (fun index => (squareBank.mappedWord.get index).crossings)).foldl Int.add 0 :=
  SourceReading.Finished.appendWord_mapped_fold squarePathSource squareObserved squareEmptyPath squarePrepared
    squareWhole squareWord squareBank (oneFirst squarePrepared squareSource rfl)
    (oneLast squarePrepared squareSource squareTarget squareCell
      (square_domain 1 (by decide) (by decide)).2 rfl) squareAppendStep True.intro
    squareAppendPath squareFirstPotential squareLastPotential factorComplexPeriod squareInitial rfl
    squareInitialFinished squareSourceReading squareBank.mappedWord

/-- The callback retains the square word's original completed integral. -/
example : squareObserved squareAppendStep = squareIntegral := rfl

/-- The adopted source comparison is exactly the square word's genuine factory result. -/
example : squareSourceReading.comparison = squareFactoryReading :=
  SourceReading.ofCaches_comparison squareFactoryReading squareFactoryOriginal

/-- The factory reads the square integral, endpoint potentials, period and independent scan count. -/
example : Endpoint.Reading squareIntegral.output squareFirstPotential squareLastPotential
    factorComplexPeriod squareWhole.traversal.crossings := squareSourceReading.comparison

/-- The square source reads terminal minus initial potential and its actual signed complex period. -/
example : Equivalence.NamedEquivalent squareIntegral.output.name
    (CoherentNamed.add (subtractName squareLastPotential squareFirstPotential)
      (CoherentNamed.mul (CoherentNamed.Coherence.exact (squareWhole.traversal.crossings : Canonical))
        (CoherentNamed.mul (CoherentNamed.Coherence.exact Gaussian.Constants.imaginaryUnit)
          factorPeriodFold.1))).name := squareSourceReading.comparison

/-- The square endpoint observations compare their own retained output and geometric folds. -/
example :
    Equivalence.NamedEquivalent squareFirstObservation.fold.1.name
        (PeriodMatrix.geometricNamed squareFirstObservation.fold.2).name ×
      Equivalence.NamedEquivalent squareLastObservation.fold.1.name
        (PeriodMatrix.geometricNamed squareLastObservation.fold.2).name :=
  ⟨factorEndpointCompared squareFirstObservation, factorEndpointCompared squareLastObservation⟩

/-- The adopted square reading preserves both independently requested starting stages. -/
example (sourceStart endpointStart : Nat) (tolerance : Rational) (positive : 0 < tolerance) :
    sourceStart ≤ (squareSourceReading.comparison.compare sourceStart endpointStart tolerance positive).leftIndex ∧
      endpointStart ≤
        (squareSourceReading.comparison.compare sourceStart endpointStart tolerance positive).rightIndex :=
  ⟨(squareSourceReading.comparison.compare sourceStart endpointStart tolerance positive).left_ge,
    (squareSourceReading.comparison.compare sourceStart endpointStart tolerance positive).right_ge⟩

/-- The first target lift retains the terminal ray of the first independent scan. -/
private def factorTerminal : Turn.Lifted 1 :=
  Turn.Lifted.positiveTurn (by decide) factorWhole.traversal.terminal.direction

/-- The second target lift retains the terminal ray of the second independent scan. -/
private def secondTerminal : Turn.Lifted 1 :=
  Turn.Lifted.positiveTurn (by decide) secondWhole.traversal.terminal.direction

/-- The product target lift retains the terminal ray of the product's independent scan. -/
private def squareTerminal : Turn.Lifted 1 :=
  Turn.Lifted.positiveTurn (by decide) squareWhole.traversal.terminal.direction

/-- Retain the actual product of the independently selected factor target lifts. -/
private def terminalProduct := Turn.Lifted.compose factorTerminal secondTerminal

/-- Retain the product of the two original final word lifts. -/
private def finalProduct := Turn.Lifted.compose factorBranches.final secondBranches.final

/-- The independently retained original scans satisfy the genuine physical product turn law. -/
private theorem scan_product :
    Turn.Lifted.compose factorWhole.traversal.turn secondWhole.traversal.turn = squareWhole.traversal.turn ∧
    squareWhole.traversal.crossings = factorWhole.traversal.crossings + secondWhole.traversal.crossings +
      Turn.Direction.carry factorWhole.traversal.positive factorWhole.traversal.terminal.direction
        secondWhole.traversal.terminal.direction -
      Turn.Direction.carry factorWhole.traversal.positive factorWhole.traversal.initial.direction
        secondWhole.traversal.initial.direction :=
  Turning.Prepared.product_readings factorPrepared factorPrepared squarePrepared
  factorWhole secondWhole squareWhole (scanInterval factorPrepared factorPrepared factorWhole secondWhole)
  (scanInterval factorPrepared squarePrepared factorWhole squareWhole) (by
    have first := factorWhole.start_eq.trans factorPrepared.edge_start
    have last := factorWhole.stop_eq.trans factorPrepared.edge_stop
    rw [first, last]
    decide)
  (fun time inside => (factor_domain time
    ((factorWhole.start_eq.trans factorPrepared.edge_start).symm.le.trans inside.1)
    (inside.2.trans (factorWhole.stop_eq.trans factorPrepared.edge_stop).le)).1)
  (fun time inside => (factor_domain time
    ((factorWhole.start_eq.trans factorPrepared.edge_start).symm.le.trans inside.1)
    (inside.2.trans (factorWhole.stop_eq.trans factorPrepared.edge_stop).le)).1)

/-- The original factor denominator is defined throughout its retained whole scan. -/
private theorem factorDefinedOnWhole (time : Rational) (inside : factorWhole.interval.Contains time) :
    curve.denominatorAt time ≠ 0 :=
  (factor_domain time ((factorWhole.start_eq.trans factorPrepared.edge_start).symm.le.trans inside.1)
    (inside.2.trans (factorWhole.stop_eq.trans factorPrepared.edge_stop).le)).1

/-- The actual scan baseline retains the three selected terminal lifts and their product. -/
private def actualBaseline := Word.Oriented.scanProductBaseline
  factorPrepared factorPrepared squarePrepared factorWhole secondWhole squareWhole
  (scanInterval factorPrepared factorPrepared factorWhole secondWhole)
  (scanInterval factorPrepared squarePrepared factorWhole squareWhole)
  factorDefinedOnWhole factorDefinedOnWhole factorTerminal secondTerminal squareTerminal terminalProduct
  rfl rfl rfl rfl

/-- Construct the product correction from the three actual scans, banks and sequential lifts. -/
private def actualCorrection := Word.Oriented.scanProductCorrection
  factorPrepared factorPrepared squarePrepared factorWhole secondWhole squareWhole
  (scanInterval factorPrepared factorPrepared factorWhole secondWhole)
  (scanInterval factorPrepared squarePrepared factorWhole squareWhole)
  factorDefinedOnWhole factorDefinedOnWhole factorTerminal secondTerminal squareTerminal terminalProduct
  rfl rfl rfl rfl factorBank secondBank squareBank
  (oneFirst factorPrepared source source_time)
  (oneLast factorPrepared source target cell factor_target_nonzero target_time)
  (oneFirst factorPrepared source source_time)
  (oneLast factorPrepared source target secondCell factor_target_nonzero target_time)
  (oneFirst squarePrepared squareSource rfl)
  (oneLast squarePrepared squareSource squareTarget squareCell
    (square_domain 1 (by decide) (by decide)).2 rfl)
  rfl rfl rfl factorBranches secondBranches squareBranches finalProduct rfl

/-- The actual correction reads the three original mapped crossing folds with their signed roles. -/
example : actualCorrection.value = actualBaseline.value +
    -(squareTerminal.winding - (squareInitial.winding + squareBank.mappedWord.crossings)) -
    -(factorTerminal.winding - (factorInitial.winding + factorBank.mappedWord.crossings)) -
    -(secondTerminal.winding - (secondInitial.winding + secondBank.mappedWord.crossings)) :=
  Word.Oriented.scanProductCorrection_value
    factorPrepared factorPrepared squarePrepared factorWhole secondWhole squareWhole
    (scanInterval factorPrepared factorPrepared factorWhole secondWhole)
    (scanInterval factorPrepared squarePrepared factorWhole squareWhole)
    factorDefinedOnWhole factorDefinedOnWhole factorTerminal secondTerminal squareTerminal terminalProduct
    rfl rfl rfl rfl factorBank secondBank squareBank
    (oneFirst factorPrepared source source_time)
    (oneLast factorPrepared source target cell factor_target_nonzero target_time)
    (oneFirst factorPrepared source source_time)
    (oneLast factorPrepared source target secondCell factor_target_nonzero target_time)
    (oneFirst squarePrepared squareSource rfl)
    (oneLast squarePrepared squareSource squareTarget squareCell
      (square_domain 1 (by decide) (by decide)).2 rfl)
    rfl rfl rfl factorBranches secondBranches squareBranches finalProduct rfl
    factorBank.mappedWord secondBank.mappedWord squareBank.mappedWord

/-- The actual correction vanishes precisely when the saved product lift is the product word's final lift. -/
example : actualCorrection.value = 0 ↔ finalProduct = squareBranches.final :=
  actualCorrection.value_eq_zero_iff

/-- The factor's oriented projection keeps the original physical cell's program. -/
private theorem factor_program : (Cell.Oriented.primitive factor).program = (Cell.primitive cell).program := by
  rw [factor, Cell.Oriented.forward_primitive]

/-- The physical product law compares the three actual oriented programs. -/
private def actualProgramProduct : Equivalence.NamedEquivalent
    (Cell.Oriented.primitive squareFactor).program.output.name
    (Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed.add
      (Cell.Oriented.primitive factor).program.output (Cell.Oriented.primitive secondFactor).program.output).name :=
  Cell.Oriented.commonMap_product_output factor secondFactor squareFactor cell_map.symm cell_map.symm
    factor_singletons secondFactor_singletons squareFactor_singletons

/-- Each assembled word reads the program of its own original occurrence. -/
example : (factorWord.primitiveTo factorWord.terminal rfl).programs =
      [(Cell.Oriented.primitive factor).program] ∧
    (secondWord.primitiveTo secondWord.terminal rfl).programs =
      [(Cell.Oriented.primitive secondFactor).program] ∧
    (squareWord.primitiveTo squareWord.terminal rfl).programs =
      [(Cell.Oriented.primitive squareFactor).program] := by
  rw [Word.Oriented.primitiveTo_programs, Word.Oriented.primitiveTo_programs,
    Word.Oriented.primitiveTo_programs]
  exact ⟨rfl, rfl, rfl⟩

/-- A shared readback for the existing product constructor on three original one-cell words. -/
private def compareSingleCells {original : RationalCurve}
    {factorDifferential : Differential original} {productDifferential : Differential (original.mul original)}
    {factorSource factorTarget : BranchAt original}
    {productSource productTarget : BranchAt (original.mul original)}
    (left right : Word.Oriented factorDifferential factorSource [factorTarget])
    (product : Word.Oriented productDifferential productSource [productTarget])
    (rightMap : ∀ index : Fin 1, Cell.Oriented.map (right.step index) = Cell.Oriented.map (left.step index))
    (productMap : ∀ index : Fin 1, Cell.Oriented.map (product.step index) = Cell.Oriented.map (left.step index))
    (leftSingletons : ∀ (index : Fin 1) stage, ∃ model,
      ((Cell.Oriented.primitive (left.step index)).program.model stage).cells = [model])
    (rightSingletons : ∀ (index : Fin 1) stage, ∃ model,
      ((Cell.Oriented.primitive (right.step index)).program.model stage).cells = [model])
    (productSingletons : ∀ (index : Fin 1) stage, ∃ model,
      ((Cell.Oriented.primitive (product.step index)).program.model stage).cells = [model]) :
    Equivalence.NamedEquivalent
      (RefinementProgram.outputSum (product.primitiveTo product.terminal rfl).programs).name
      (Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed.add
        (RefinementProgram.outputSum (left.primitiveTo left.terminal rfl).programs)
        (RefinementProgram.outputSum (right.primitiveTo right.terminal rfl).programs)).name :=
  Word.Oriented.commonMap_product_output left right product left.terminal right.terminal product.terminal
    rfl rfl rfl rfl rfl rightMap productMap leftSingletons rightSingletons productSingletons

/-- The product occurrence uses the same physical parameter as the original factor. -/
private theorem squareMapOriginal (index : Fin 1) :
    Cell.Oriented.map (squareWord.step index) = Cell.Oriented.map (factorWord.step index) := by
  rw [onlyIndex index]
  exact cell_map.symm

/-- The actual three words compare their original ordered primitive-program outputs. -/
example : Equivalence.NamedEquivalent
    (RefinementProgram.outputSum (squareWord.primitiveTo squareWord.terminal rfl).programs).name
    (Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed.add
      (RefinementProgram.outputSum (factorWord.primitiveTo factorWord.terminal rfl).programs)
      (RefinementProgram.outputSum (secondWord.primitiveTo secondWord.terminal rfl).programs)).name :=
  compareSingleCells (original := curve) (factorDifferential := factorPrepared.differential)
    (productDifferential := squarePrepared.differential) (factorSource := source) (factorTarget := target)
    (productSource := squareSource) (productTarget := squareTarget) factorWord secondWord squareWord
    secondMapOriginal squareMapOriginal factorWordSingletons secondWordSingletons squareWordSingletons

/-- The original admissions supply all three physical domains at the selected map reading. -/
example (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :=
  Cell.Oriented.commonMap_product_domains factor secondFactor squareFactor cell_map.symm cell_map.symm
    time lower upper

/-- The three original cells read their actual product position at the same sorted time. -/
example (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    squarePrepared.position 1 (Cell.Oriented.sortedReading squareFactor time) =
      factorPrepared.position 1 (Cell.Oriented.sortedReading factor time) *
        factorPrepared.position 1 (Cell.Oriented.sortedReading secondFactor time) := by
  have rightMap : Cell.Oriented.map secondFactor = Cell.Oriented.map factor := cell_map.symm
  have productMap : Cell.Oriented.map squareFactor = Cell.Oriented.map factor := cell_map.symm
  have rightDirection : secondFactor.isBackward = factor.isBackward := rfl
  have factorForward : factor.isBackward = false := rfl
  have productForward : squareFactor.isBackward = false := rfl
  have productDirection : squareFactor.isBackward = factor.isBackward :=
    productForward.trans factorForward.symm
  exact Turning.Prepared.product_position_at_cells
    (leftSource := source) (leftTarget := target) (rightSource := source) (rightTarget := target)
    (productSource := squareSource) (productTarget := squareTarget)
    factorPrepared factorPrepared squarePrepared factor secondFactor squareFactor
    rightMap productMap rightDirection productDirection time lower upper

/-- A forward cell with the original map reads the supplied physical time. -/
private theorem identity_reading {path : RationalCurve} {derivative : Differential path}
    {first last : BranchAt path} (item : Cell derivative first last) (same : Cell.map item = map)
    (time : Rational) : Cell.Oriented.sortedReading (Cell.Oriented.forward item) time = time := by
  rw [Cell.Oriented.sortedReading_forward, same, map_eval]
  rfl

/-- All three original forward occurrences read the same physical time. -/
example (time : Rational) : Cell.Oriented.sortedReading factor time = time ∧
    Cell.Oriented.sortedReading secondFactor time = time ∧
    Cell.Oriented.sortedReading squareFactor time = time :=
  ⟨identity_reading cell cell_map time, identity_reading secondCell rfl time,
    identity_reading squareCell rfl time⟩

/-- The first retained clearing reads the original factor path at the common physical time. -/
example (axis time : Rational) (inside : Cell.unitBounds.Contains time) :=
  factorOccurrence.synchronized_value factor rfl rfl axis time inside

/-- The second retained clearing reads its own factor path at the common physical time. -/
example (axis time : Rational) (inside : Cell.unitBounds.Contains time) :=
  secondOccurrence.synchronized_value factor cell_map.symm rfl axis time inside

/-- The retained product clearing reads its own product path at the common physical time. -/
example (axis time : Rational) (inside : Cell.unitBounds.Contains time) :=
  squareOccurrence.synchronized_value squareFactor rfl rfl axis time inside

/-- The three original banks synchronize their retained clearings and product position. -/
example (time : Rational) (inside : Cell.unitBounds.Contains time) := by
  have rightMap : Cell.Oriented.map secondFactor = Cell.Oriented.map factor := cell_map.symm
  have productMap : Cell.Oriented.map squareFactor = Cell.Oriented.map factor := cell_map.symm
  have rightDirection : secondFactor.isBackward = factor.isBackward := rfl
  have factorForward : factor.isBackward = false := rfl
  have productForward : squareFactor.isBackward = false := rfl
  have productDirection : squareFactor.isBackward = factor.isBackward :=
    productForward.trans factorForward.symm
  exact Word.Oriented.mappedProduct_values factorPrepared factorPrepared squarePrepared
    factorWhole secondWhole squareWhole factorBank secondBank squareBank
    factorOccurrence secondOccurrence squareOccurrence rightMap productMap rightDirection productDirection
    time inside

/-- Each separately retained occurrence reads the actual entry and mapped scan of its own bank. -/
example := factorOccurrence.readings
example := secondOccurrence.readings
example := squareOccurrence.readings

/-- The product's two physical squared norms have the same retained value. -/
private def productNorm : Rational := 25 / 9

/-- The original product norm observation is indexed by the two factor norms. -/
private def productNormWhole : IntervalSource.Observed 1 (productNorm * productNorm)
    (by decide) (by decide) := squareRadiusPhysical

/-- The scaled interval retains its own completed observation between the original norm endpoints. -/
private def productNormScaled := IntervalSource.Observed.prepare productNorm (productNorm * productNorm)
  (by decide) (by decide)

/-- A single positive interval contains one, the factor norm and the product norm. -/
private def productNormReference := Line.Logarithm.intervalSource 1 8 (by decide) (by decide)

/-- Each common-reference stage retains its original primitive and source. -/
private def productNormStages (depth : Nat) :=
  RefinementProgram.RationalSource.PrimitiveStage.prepare productNormReference depth

/-- The retained norm observations compare through their actual common reference and scaled interval. -/
private def productNormSourceCompared := IntervalSource.Observed.mul_output_equivalent_ofObservations
  productNorm productNorm (by decide) (by decide) factorRadiusPhysical factorRadiusPhysical
  productNormWhole productNormScaled 1 8 (by decide) (by decide) productNormReference
  (by decide) (by decide) (by decide) productNormStages

open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Plane.Metric (Gram)

/-- The terminal phase of the original square is the product of the two independently scanned phases. -/
private theorem productTerminalPhase : squareWhole.traversal.terminal.direction =
    Turn.Direction.multiply factorCanonical.positive factorWhole.traversal.terminal.direction
      secondWhole.traversal.terminal.direction :=
  (Turning.Prepared.product_directions factorPrepared factorPrepared squarePrepared
    factorWhole secondWhole squareWhole (scanInterval factorPrepared factorPrepared factorWhole secondWhole)
    (scanInterval factorPrepared squarePrepared factorWhole squareWhole)
    factorDefinedOnWhole factorDefinedOnWhole).2

/-- The Euclidean form supplies the original canonical quarter-image geometry. -/
private def productForm := Gram.ofCoefficients (1 : Rational) 0 1

/-- The quarter image starts from the first original terminal observation's prefix. -/
private def productSourcePoints := Endpoint.points factorCanonical factorWhole.traversal.terminal.direction
  factorLastObservation.initial

/-- The quarter image retains the canonical source curves at that same prefix. -/
private def productSourceCurves := Endpoint.curves factorCanonical factorWhole.traversal.terminal.direction
  factorLastObservation.initial productSourcePoints (fun _ => rfl)

/-- Each image quarter reads the corresponding original canonical curve. -/
private theorem productSourceQuarters (entry : Quadrant) :
    productSourceCurves (Endpoint.edgeIndex (some entry)) = factorCanonical.curves entry :=
  Endpoint.curves_quarter factorCanonical factorWhole.traversal.terminal.direction
    factorLastObservation.initial productSourcePoints (fun _ => rfl) entry

/-- The quarter comparisons use the original prepared canonical curves and the same prefix image. -/
private def productQuarterComparisons : DependentVector fun entry : Quadrant =>
    Turn.Path.Winding.Comparison (factorCanonical.preparations.get entry).edge 1 :=
  DependentVector.ofFn fun entry =>
    let prepared := (factorCanonical.preparations.get entry).cast (productSourceQuarters entry).symm
    let actual := Endpoint.Product.comparison factorCanonical factorWhole.traversal.terminal.direction
      factorLastObservation.initial productForm rfl Turn.Direction.one productSourcePoints (fun _ => rfl)
      productSourcePoints (fun vertex => (Line.metricPoint_one productForm rfl (productSourcePoints vertex)).symm)
      productSourceCurves (Endpoint.curves_endpoints factorCanonical factorWhole.traversal.terminal.direction
        factorLastObservation.initial productSourcePoints (fun _ => rfl) productSourceCurves productSourceQuarters
        (Endpoint.curves_prefix factorCanonical factorWhole.traversal.terminal.direction
          factorLastObservation.initial productSourcePoints (fun _ => rfl)))
      (Endpoint.edgeIndex (some entry)) prepared
    actual.cast ((factorCanonical.preparations.get entry).cast_edge (productSourceQuarters entry).symm)

/-- The three original terminal observations and quarter scans derive their angular product reading. -/
private def productAngularCompared := Endpoint.Product.prepareCompositionFromQuarters factorCanonical
  secondWhole.traversal.terminal.direction factorWhole.traversal.terminal.direction
  squareWhole.traversal.terminal.direction factorPeriodFold secondLastObservation factorLastObservation
  squareLastObservation productForm rfl productTerminalPhase productQuarterComparisons factorQuarterHeads
  (fun entry => vectorOfFn_apply _ entry) factorCanonical.periodProgram rfl rfl rfl

open Purelib.Approximation.Gaussian.Logarithm.Real.Progressive
open Purelib.Approximation.Gaussian.Logarithm.Real.Progressive.Dyadic.LineCalibration.Reference
open Purelib.Approximation.Gaussian.Logarithm.Real.Progressive.Dyadic.LineCalibration.DyadicIntervals

/-- The common factor norm retains its original total positive-log name. -/
private def productNormName := Positive.Coherent.positiveLog (Named.exact (coordinate productNorm))
  (PositiveReal.exact productNorm (by decide))

/-- The product norm retains its own total positive-log name. -/
private def productNormProductName := Positive.Coherent.positiveLog
  (Named.exact (coordinate (productNorm * productNorm)))
  (PositiveReal.exact (productNorm * productNorm) (by decide))

/-- The common unit endpoint retains its original positive-log name. -/
private def productNormOne := Positive.Coherent.positiveLog (Named.exact (coordinate 1))
  (PositiveReal.exact 1 (by decide))

/-- The original positive-log-one controller compares that same unit name with zero. -/
private def productNormOneZero := Positive.Coherent.one_ofOutput (by decide) productNormOne rfl

/-- Keep the complete actual calibration indices behind the exact original interval-factory proposition. -/
private def productNormIntervalOriginal (value : Rational) (positive : 0 < value)
    (bank : IntervalSource.Observed 1 value (of_decide_eq_true rfl) positive)
    (target : CoherentNamed)
    (targetOriginal : target = Positive.Coherent.positiveLog (Named.exact (coordinate value))
      (Name.PositiveReal.exact value positive))
    (actual : Equivalence.NamedEquivalent (IntervalSource.Observed.output bank).name
      (CoherentNamed.add target (CoherentNamed.neg productNormOne)).name) : Prop :=
  IntervalSource.Observed.IntervalOriginal
    (reference := Reference.reference)
    (unit := UnitCalibration.source)
    (localProgram := DyadicReference.program)
    (first := fun time => referenceExpression.eval (Gaussian.Cast.Path.ofCoordinate time))
    (second := fun time => coordinate (1 / (1 + time)))
    (third := DyadicTelescope.coefficients UnitCalibration.occurrence)
    (referenceAdmitted := reference_admitted)
    (unitAdmitted := UnitCalibration.admitted)
    (reduced := DyadicReference.reduced)
    (reducedOriginal := by decide)
    (bound := DyadicReference.bound)
    (sourceCoordinate := DyadicReference.reducedCoordinate)
    (localStages := DyadicReference.stages)
    (localProgramOriginal := rfl)
    (thirdOriginal := UnitCalibration.coefficientOriginal)
    (referenceStages := referenceStage)
    (map := DyadicTelescope.maps 0)
    (tangent := DyadicTelescope.tangents 0)
    (initial := 0)
    (terminal := 1 / 3)
    (initial_eq := UnitCalibration.initial)
    (terminal_eq := UnitCalibration.terminal)
    (inside := DyadicTelescope.maps_inside 0)
    (tangentBound := DyadicTelescope.tangentBounds 0)
    (displacementBound := DyadicTelescope.displacementBounds 0)
    (remainderBound := DyadicTelescope.remainderBounds 0)
    (tangentNonnegative := UnitCalibration.tangentNonnegative)
    (remainderNonnegative := UnitCalibration.remainderNonnegative)
    (tangent_le := DyadicTelescope.tangent_bound 0)
    (displacement := DyadicTelescope.displacement_bound 0)
    (remainder := DyadicTelescope.remainder_bound 0)
    (intervalChain := UnitCalibration.intervalChain)
    (mappedChain := UnitCalibration.mappedChain)
    (payment := UnitCalibration.payment)
    (paymentOriginal := rfl)
    (unitHead := UnitCalibration.head)
    (localHead := DyadicReference.head)
    (localGeometric := DyadicReference.geometric)
    (localHeadOriginal := rfl)
    (localGeometricOriginal := rfl)
    (unitCompared := UnitCalibration.comparison)
    (unitComparedOriginal := rfl)
    (localCompared := DyadicReference.comparison)
    (localComparedOriginal := rfl)
    (localSource := DyadicReference.source)
    (localSourceOriginal := rfl)
    (primitiveMeaning := DyadicReference.primitiveMeaning)
    (primitiveMeaningOriginal := rfl)
    (sourceMeaning := DyadicReference.sourceMeaning)
    (sourceMeaningOriginal := rfl)
    (unitMeaning := UnitCalibration.outputMeaning)
    (localMeaning := DyadicReference.meaning)
    (unitView := UnitCalibration.geometric)
    (unitViewOriginal := rfl)
    (unitMeaningOriginal := rfl)
    (unitOriginal := rfl)
    (localMeaningOriginal := rfl)
    (calibration := UnitCalibration.calibration)
    (periodName := DyadicTelescope.namedLogTwo)
    (periodOriginal := rfl)
    (row := UnitCalibration.row)
    (rowOriginal := rfl)
    value positive bank target productNormOne targetOriginal rfl actual

/-- The saved factor observation retains its original interval naming factory. -/
private theorem productNormFactorOriginal :
    productNormIntervalOriginal productNorm (by decide) factorRadiusPhysical productNormName rfl
      factorRadiusPhysicalLogCompared := by
  apply IntervalSource.Observed.IntervalOriginal.ofEquation
  rfl

/-- The saved product observation retains its original interval naming factory. -/
private theorem productNormWholeOriginal :
    productNormIntervalOriginal (productNorm * productNorm) (by decide) productNormWhole productNormProductName rfl
      squareRadiusPhysicalLogCompared := by
  apply IntervalSource.Observed.IntervalOriginal.ofEquation
  rfl

/-- The actual factor and product interval factories derive their shared norm-product comparison. -/
private def productNormCompared :=
  IntervalSource.Observed.positive_mul_interval_output_equivalent_ofObservations
    (reference := Reference.reference)
    (unit := UnitCalibration.source)
    (localProgram := DyadicReference.program)
    (first := fun time => referenceExpression.eval (Gaussian.Cast.Path.ofCoordinate time))
    (second := fun time => coordinate (1 / (1 + time)))
    (third := DyadicTelescope.coefficients UnitCalibration.occurrence)
    (referenceAdmitted := reference_admitted)
    (unitAdmitted := UnitCalibration.admitted)
    (reduced := DyadicReference.reduced)
    (reducedOriginal := by decide)
    (bound := DyadicReference.bound)
    (sourceCoordinate := DyadicReference.reducedCoordinate)
    (localStages := DyadicReference.stages)
    (localProgramOriginal := rfl)
    (thirdOriginal := UnitCalibration.coefficientOriginal)
    (referenceStages := referenceStage)
    (map := DyadicTelescope.maps 0)
    (tangent := DyadicTelescope.tangents 0)
    (initial := 0)
    (terminal := 1 / 3)
    (initial_eq := UnitCalibration.initial)
    (terminal_eq := UnitCalibration.terminal)
    (inside := DyadicTelescope.maps_inside 0)
    (tangentBound := DyadicTelescope.tangentBounds 0)
    (displacementBound := DyadicTelescope.displacementBounds 0)
    (remainderBound := DyadicTelescope.remainderBounds 0)
    (tangentNonnegative := UnitCalibration.tangentNonnegative)
    (remainderNonnegative := UnitCalibration.remainderNonnegative)
    (tangent_le := DyadicTelescope.tangent_bound 0)
    (displacement := DyadicTelescope.displacement_bound 0)
    (remainder := DyadicTelescope.remainder_bound 0)
    (intervalChain := UnitCalibration.intervalChain)
    (mappedChain := UnitCalibration.mappedChain)
    (payment := UnitCalibration.payment)
    (paymentOriginal := rfl)
    (unitHead := UnitCalibration.head)
    (localHead := DyadicReference.head)
    (localGeometric := DyadicReference.geometric)
    (localHeadOriginal := rfl)
    (localGeometricOriginal := rfl)
    (unitCompared := UnitCalibration.comparison)
    (unitComparedOriginal := rfl)
    (localCompared := DyadicReference.comparison)
    (localComparedOriginal := rfl)
    (localSource := DyadicReference.source)
    (localSourceOriginal := rfl)
    (primitiveMeaning := DyadicReference.primitiveMeaning)
    (primitiveMeaningOriginal := rfl)
    (sourceMeaning := DyadicReference.sourceMeaning)
    (sourceMeaningOriginal := rfl)
    (unitMeaning := UnitCalibration.outputMeaning)
    (localMeaning := DyadicReference.meaning)
    (unitView := UnitCalibration.geometric)
    (unitViewOriginal := rfl)
    (unitMeaningOriginal := rfl)
    (unitOriginal := rfl)
    (localMeaningOriginal := rfl)
    (calibration := UnitCalibration.calibration)
    (periodName := DyadicTelescope.namedLogTwo)
    (periodOriginal := rfl)
    (row := UnitCalibration.row)
    (rowOriginal := rfl)
    productNorm productNorm (by decide) (by decide) factorRadiusPhysical factorRadiusPhysical
    productNormWhole productNormScaled
    1 8 (of_decide_eq_true rfl) (by decide) productNormReference (by decide) (by decide) (by decide) productNormStages
    productNormSourceCompared rfl productNormName productNormName productNormProductName rfl rfl rfl
    productNormOne rfl productNormOneZero rfl
    factorRadiusPhysicalLogCompared factorRadiusPhysicalLogCompared squareRadiusPhysicalLogCompared
    productNormFactorOriginal productNormFactorOriginal productNormWholeOriginal

/-- The first saved terminal potential uses the factor norm and its own angular observation. -/
private theorem productLeftPotentialOriginal : factorLastPotential = CoherentNamed.add
    (CoherentNamed.mul (CoherentNamed.Coherence.exact Gaussian.Constants.half) productNormName)
    (CoherentNamed.mul (CoherentNamed.Coherence.exact Gaussian.Constants.imaginaryUnit)
      factorLastObservation.fold.1) := by
  change CoherentNamed.add (CoherentNamed.mul _ factorLastLog) _ = _
  rw [factorLastLogOriginal]
  rfl

/-- The second saved terminal potential uses the same norm and its distinct angular observation. -/
private theorem productRightPotentialOriginal : secondLastPotential = CoherentNamed.add
    (CoherentNamed.mul (CoherentNamed.Coherence.exact Gaussian.Constants.half) productNormName)
    (CoherentNamed.mul (CoherentNamed.Coherence.exact Gaussian.Constants.imaginaryUnit)
      secondLastObservation.fold.1) := by
  change CoherentNamed.add (CoherentNamed.mul _ factorLastLog) _ = _
  rw [factorLastLogOriginal]
  rfl

/-- The saved square potential uses its original product norm and angular observation. -/
private theorem productTargetPotentialOriginal : squareLastPotential = CoherentNamed.add
    (CoherentNamed.mul (CoherentNamed.Coherence.exact Gaussian.Constants.half) productNormProductName)
    (CoherentNamed.mul (CoherentNamed.Coherence.exact Gaussian.Constants.imaginaryUnit)
      squareLastObservation.fold.1) := by
  change CoherentNamed.add (CoherentNamed.mul _ squareLastLog) _ = _
  rw [squareLastLogOriginal]
  rfl

/-- The original norm and angular controllers derive the saved baseline potential discrepancy. -/
private def productPotentialCompared :=
  Product.potential_product_ofIntervalObservations
    (reference := Reference.reference)
    (unit := UnitCalibration.source)
    (localProgram := DyadicReference.program)
    (first := fun time => referenceExpression.eval (Gaussian.Cast.Path.ofCoordinate time))
    (second := fun time => coordinate (1 / (1 + time)))
    (third := DyadicTelescope.coefficients UnitCalibration.occurrence)
    (referenceAdmitted := reference_admitted)
    (unitAdmitted := UnitCalibration.admitted)
    (reduced := DyadicReference.reduced)
    (reducedOriginal := by decide)
    (bound := DyadicReference.bound)
    (sourceCoordinate := DyadicReference.reducedCoordinate)
    (localStages := DyadicReference.stages)
    (localProgramOriginal := rfl)
    (thirdOriginal := UnitCalibration.coefficientOriginal)
    (referenceStages := referenceStage)
    (map := DyadicTelescope.maps 0)
    (tangent := DyadicTelescope.tangents 0)
    (initial := 0)
    (terminal := 1 / 3)
    (initial_eq := UnitCalibration.initial)
    (terminal_eq := UnitCalibration.terminal)
    (inside := DyadicTelescope.maps_inside 0)
    (tangentBound := DyadicTelescope.tangentBounds 0)
    (displacementBound := DyadicTelescope.displacementBounds 0)
    (remainderBound := DyadicTelescope.remainderBounds 0)
    (tangentNonnegative := UnitCalibration.tangentNonnegative)
    (remainderNonnegative := UnitCalibration.remainderNonnegative)
    (tangent_le := DyadicTelescope.tangent_bound 0)
    (displacement := DyadicTelescope.displacement_bound 0)
    (remainder := DyadicTelescope.remainder_bound 0)
    (intervalChain := UnitCalibration.intervalChain)
    (mappedChain := UnitCalibration.mappedChain)
    (payment := UnitCalibration.payment)
    (paymentOriginal := rfl)
    (unitHead := UnitCalibration.head)
    (localHead := DyadicReference.head)
    (localGeometric := DyadicReference.geometric)
    (localHeadOriginal := rfl)
    (localGeometricOriginal := rfl)
    (unitCompared := UnitCalibration.comparison)
    (unitComparedOriginal := rfl)
    (localCompared := DyadicReference.comparison)
    (localComparedOriginal := rfl)
    (localSource := DyadicReference.source)
    (localSourceOriginal := rfl)
    (primitiveMeaning := DyadicReference.primitiveMeaning)
    (primitiveMeaningOriginal := rfl)
    (sourceMeaning := DyadicReference.sourceMeaning)
    (sourceMeaningOriginal := rfl)
    (unitMeaning := UnitCalibration.outputMeaning)
    (localMeaning := DyadicReference.meaning)
    (unitView := UnitCalibration.geometric)
    (unitViewOriginal := rfl)
    (unitMeaningOriginal := rfl)
    (unitOriginal := rfl)
    (localMeaningOriginal := rfl)
    (calibration := UnitCalibration.calibration)
    (periodName := DyadicTelescope.namedLogTwo)
    (periodOriginal := rfl)
    (row := UnitCalibration.row)
    (rowOriginal := rfl)
    productNorm productNorm (by decide) (by decide)
    factorRadiusPhysical factorRadiusPhysical productNormWhole productNormScaled
    1 8 (of_decide_eq_true rfl) (by decide) productNormReference
    (by decide) (by decide) (by decide) productNormStages
    productNormSourceCompared rfl productNormName productNormName productNormProductName rfl rfl rfl
    productNormOne rfl productNormOneZero rfl
    factorRadiusPhysicalLogCompared factorRadiusPhysicalLogCompared squareRadiusPhysicalLogCompared
    productNormFactorOriginal productNormFactorOriginal productNormWholeOriginal productNormCompared rfl
    factorCanonical secondWhole.traversal.terminal.direction factorWhole.traversal.terminal.direction
    squareWhole.traversal.terminal.direction factorPeriodFold secondLastObservation factorLastObservation
    squareLastObservation productForm rfl productTerminalPhase productQuarterComparisons factorQuarterHeads
    (fun entry => vectorOfFn_apply _ entry) factorCanonical.periodProgram rfl rfl rfl
    productAngularCompared rfl factorComplexPeriod factorLastPotential secondLastPotential squareLastPotential
    rfl productLeftPotentialOriginal productRightPotentialOriginal productTargetPotentialOriginal
    terminalProduct actualBaseline

open Purelib.Approximation.Gaussian.Name.Coherent.Exact.Arithmetic

/-- The three anchored inputs are the original physical factor and product points. -/
private def productInputsCompared : Equivalence.NamedEquivalent
    (CoherentNamed.Coherence.exact (square.point squareWord.terminal.1)).name
    (CoherentNamed.mul (CoherentNamed.Coherence.exact (curve.point factorWord.terminal.1))
      (CoherentNamed.Coherence.exact (curve.point secondWord.terminal.1))).name := by
  have physical : curve.point factorWord.terminal.1 * curve.point secondWord.terminal.1 =
      square.point squareWord.terminal.1 := by
    change curve.point target.1 * curve.point target.1 = square.point 1
    rw [target_time]
    exact (point_mul curve curve 1 (factor_domain 1 (by decide) (by decide)).1
      (factor_domain 1 (by decide) (by decide)).1).symm
  exact Eq.ndrec (motive := fun point : Canonical => Equivalence.NamedEquivalent
    (CoherentNamed.Coherence.exact point).name
    (CoherentNamed.mul (CoherentNamed.Coherence.exact (curve.point factorWord.terminal.1))
      (CoherentNamed.Coherence.exact (curve.point secondWord.terminal.1))).name)
    (exact_mul (curve.point factorWord.terminal.1) (curve.point secondWord.terminal.1)).symm physical

/-- The whole-scan branch view retains the first word's actual sequential final lift. -/
private def factorScanBranch : Turn.Path.Branch factorWhole.traversal factorInitial := by
  let whole := Turn.Path.Branch.ofComparison factorWhole factorInitial rfl
  have same : factorBranches.final = whole.final := factorBank.sequential_final
    (oneFirst factorPrepared source source_time)
    (oneLast factorPrepared source target cell factor_target_nonzero target_time) factorInitial rfl
  exact ⟨rfl, factorBranches.final, same.trans whole.final_eq,
    (congrArg Turn.Lifted.direction same).trans whole.terminal_eq,
    (congrArg Turn.Lifted.winding same).trans whole.winding_eq⟩

/-- The whole-scan view retains the second word's distinct sequential final lift. -/
private def secondScanBranch : Turn.Path.Branch secondWhole.traversal secondInitial := by
  let whole := Turn.Path.Branch.ofComparison secondWhole secondInitial rfl
  have same : secondBranches.final = whole.final := secondBank.sequential_final
    (oneFirst factorPrepared source source_time)
    (oneLast factorPrepared source target secondCell factor_target_nonzero target_time) secondInitial rfl
  exact ⟨rfl, secondBranches.final, same.trans whole.final_eq,
    (congrArg Turn.Lifted.direction same).trans whole.terminal_eq,
    (congrArg Turn.Lifted.winding same).trans whole.winding_eq⟩

/-- The whole-scan view retains the square word's actual sequential final lift. -/
private def squareScanBranch : Turn.Path.Branch squareWhole.traversal squareInitial := by
  let whole := Turn.Path.Branch.ofComparison squareWhole squareInitial rfl
  have same : squareBranches.final = whole.final := squareBank.sequential_final
    (oneFirst squarePrepared squareSource rfl)
    (oneLast squarePrepared squareSource squareTarget squareCell
      (square_domain 1 (by decide) (by decide)).2 rfl) squareInitial rfl
  exact ⟨rfl, squareBranches.final, same.trans whole.final_eq,
    (congrArg Turn.Lifted.direction same).trans whole.terminal_eq,
    (congrArg Turn.Lifted.winding same).trans whole.winding_eq⟩

/-- The first retained branch's lift has its independently scanned terminal ray and winding. -/
private theorem productLeftTurnOriginal : factorBranches.final =
    ⟨factorCanonical.positive, factorWhole.traversal.terminal.direction,
      factorInitial.winding + factorWhole.traversal.crossings⟩ := by
  apply Turn.Lifted.ext
  · exact factorScanBranch.terminal_eq
  · exact factorScanBranch.winding_eq

/-- The second retained branch's lift has its own independently scanned ray and winding. -/
private theorem productRightTurnOriginal : secondBranches.final =
    ⟨factorCanonical.positive, secondWhole.traversal.terminal.direction,
      secondInitial.winding + secondWhole.traversal.crossings⟩ := by
  apply Turn.Lifted.ext
  · exact secondScanBranch.terminal_eq
  · exact secondScanBranch.winding_eq

/-- The square branch's lift has the original product scan's ray and winding. -/
private theorem productTargetTurnOriginal : squareBranches.final =
    ⟨factorCanonical.positive, squareWhole.traversal.terminal.direction,
      squareInitial.winding + squareWhole.traversal.crossings⟩ := by
  apply Turn.Lifted.ext
  · exact squareScanBranch.terminal_eq
  · exact squareScanBranch.winding_eq

/-- The original three finished paths derive their actual anchored product discrepancy. -/
private def productBranchController :=
  Product.branch_product_ofObservations
    (reference := Reference.reference)
    (unit := UnitCalibration.source)
    (localProgram := DyadicReference.program)
    (first := fun time => referenceExpression.eval (Gaussian.Cast.Path.ofCoordinate time))
    (second := fun time => coordinate (1 / (1 + time)))
    (third := DyadicTelescope.coefficients UnitCalibration.occurrence)
    (referenceAdmitted := reference_admitted)
    (unitAdmitted := UnitCalibration.admitted)
    (reduced := DyadicReference.reduced)
    (reducedOriginal := by decide)
    (bound := DyadicReference.bound)
    (sourceCoordinate := DyadicReference.reducedCoordinate)
    (localStages := DyadicReference.stages)
    (localProgramOriginal := rfl)
    (thirdOriginal := UnitCalibration.coefficientOriginal)
    (referenceStages := referenceStage)
    (map := DyadicTelescope.maps 0)
    (tangent := DyadicTelescope.tangents 0)
    (initial := 0)
    (terminal := 1 / 3)
    (initial_eq := UnitCalibration.initial)
    (terminal_eq := UnitCalibration.terminal)
    (inside := DyadicTelescope.maps_inside 0)
    (tangentBound := DyadicTelescope.tangentBounds 0)
    (displacementBound := DyadicTelescope.displacementBounds 0)
    (remainderBound := DyadicTelescope.remainderBounds 0)
    (tangentNonnegative := UnitCalibration.tangentNonnegative)
    (remainderNonnegative := UnitCalibration.remainderNonnegative)
    (tangent_le := DyadicTelescope.tangent_bound 0)
    (displacement := DyadicTelescope.displacement_bound 0)
    (remainder := DyadicTelescope.remainder_bound 0)
    (intervalChain := UnitCalibration.intervalChain)
    (mappedChain := UnitCalibration.mappedChain)
    (payment := UnitCalibration.payment)
    (paymentOriginal := rfl)
    (unitHead := UnitCalibration.head)
    (localHead := DyadicReference.head)
    (localGeometric := DyadicReference.geometric)
    (localHeadOriginal := rfl)
    (localGeometricOriginal := rfl)
    (unitCompared := UnitCalibration.comparison)
    (unitComparedOriginal := rfl)
    (localCompared := DyadicReference.comparison)
    (localComparedOriginal := rfl)
    (localSource := DyadicReference.source)
    (localSourceOriginal := rfl)
    (primitiveMeaning := DyadicReference.primitiveMeaning)
    (primitiveMeaningOriginal := rfl)
    (sourceMeaning := DyadicReference.sourceMeaning)
    (sourceMeaningOriginal := rfl)
    (unitMeaning := UnitCalibration.outputMeaning)
    (localMeaning := DyadicReference.meaning)
    (unitView := UnitCalibration.geometric)
    (unitViewOriginal := rfl)
    (unitMeaningOriginal := rfl)
    (unitOriginal := rfl)
    (localMeaningOriginal := rfl)
    (calibration := UnitCalibration.calibration)
    (periodName := DyadicTelescope.namedLogTwo)
    (periodOriginal := rfl)
    (row := UnitCalibration.row)
    (rowOriginal := rfl)
    productNorm productNorm (by decide) (by decide)
    factorRadiusPhysical factorRadiusPhysical productNormWhole productNormScaled
    1 8 (of_decide_eq_true rfl) (by decide) productNormReference
    (by decide) (by decide) (by decide) productNormStages
    productNormSourceCompared rfl productNormName productNormName productNormProductName rfl rfl rfl
    productNormOne rfl productNormOneZero rfl
    factorRadiusPhysicalLogCompared factorRadiusPhysicalLogCompared squareRadiusPhysicalLogCompared
    productNormFactorOriginal productNormFactorOriginal productNormWholeOriginal productNormCompared rfl
    factorCanonical secondWhole.traversal.terminal.direction factorWhole.traversal.terminal.direction
    squareWhole.traversal.terminal.direction factorPeriodFold secondLastObservation factorLastObservation
    squareLastObservation productForm rfl productTerminalPhase productQuarterComparisons factorQuarterHeads
    (fun entry => vectorOfFn_apply _ entry) factorCanonical.periodProgram rfl rfl rfl
    productAngularCompared rfl factorComplexPeriod factorLastPotential secondLastPotential squareLastPotential
    rfl productLeftPotentialOriginal productRightPotentialOriginal productTargetPotentialOriginal
    terminalProduct actualBaseline productPotentialCompared rfl
    BranchAt.output factorPathSource factorObserved
    (factorEmptyPath.append (.cons factorAppendStep (.nil _ True.intro)))
    (factorInitial.winding + factorWhole.traversal.crossings) factorAppended.1
    BranchAt.output factorPathSource factorObserved
    (factorEmptyPath.append (.cons secondAppendStep (.nil _ True.intro)))
    (secondInitial.winding + secondWhole.traversal.crossings) secondAppended.1
    BranchAt.output squarePathSource squareObserved
    (squareEmptyPath.append (.cons squareAppendStep (.nil _ True.intro)))
    (squareInitial.winding + squareWhole.traversal.crossings) squareAppended.1
    (CoherentNamed.Coherence.exact (curve.point factorWord.terminal.1))
    (CoherentNamed.Coherence.exact (curve.point secondWord.terminal.1))
    (CoherentNamed.Coherence.exact (square.point squareWord.terminal.1))
    (BranchAt.chart factorWord.terminal) (BranchAt.chart secondWord.terminal) (BranchAt.chart squareWord.terminal)
    productInputsCompared (BranchAt.output_eq factorWord.terminal) (BranchAt.output_eq secondWord.terminal)
    (BranchAt.output_eq squareWord.terminal)
    factorBranches.final secondBranches.final squareBranches.final finalProduct
    productLeftTurnOriginal productRightTurnOriginal productTargetTurnOriginal rfl

/-- Adopt the three original scan branches without replacing their saved final lifts. -/
private def actualProductReading := Product.BranchProductReading.ofBranches productBranchController
  factorWhole secondWhole squareWhole factorScanBranch secondScanBranch squareScanBranch
  factorScanBranch.terminal_eq secondScanBranch.terminal_eq squareScanBranch.terminal_eq
  factorScanBranch.winding_eq secondScanBranch.winding_eq squareScanBranch.winding_eq

/-- Branch adoption retains the original anchored controller and its completed observations. -/
example : HEq actualProductReading productBranchController :=
  Product.BranchProductReading.ofBranches_original productBranchController
    factorWhole secondWhole squareWhole factorScanBranch secondScanBranch squareScanBranch
    factorScanBranch.terminal_eq secondScanBranch.terminal_eq squareScanBranch.terminal_eq
    factorScanBranch.winding_eq secondScanBranch.winding_eq squareScanBranch.winding_eq

/-- The computed correction is product branch minus the actual product of the two input lifts. -/
example : actualProductReading.1.value = squareBranches.final.winding - finalProduct.winding :=
  actualProductReading.1.correction.value_eq

/-- The same correction is the original baseline plus target count minus the two input counts. -/
example : actualProductReading.1.value = actualBaseline.value +
    (squareInitial.winding + squareWhole.traversal.crossings) -
    (factorInitial.winding + factorWhole.traversal.crossings) -
    (secondInitial.winding + secondWhole.traversal.crossings) := actualProductReading.2.property.1

/-- The anchored product controller and the original scan correction compute the same integer. -/
private theorem actualProductCorrection : actualProductReading.1.value = actualCorrection.value :=
  actualProductReading.1.correction.value_eq.trans actualCorrection.correction.value_eq.symm

/-- Two product corrections with the same integer retain the same complete certificate. -/
private theorem productCorrection_eq {left right product target : Turn.Lifted 1}
    (first second : Turn.Lifted.ProductCorrection left right product target)
    (same : first.value = second.value) : first = second := by
  cases first with
  | mk firstProduct firstCorrection =>
    cases second with
    | mk secondProduct secondCorrection =>
      cases firstCorrection with
      | mk firstDirection firstValue firstReading firstSound =>
        cases secondCorrection with
        | mk secondDirection secondValue secondReading secondSound =>
          change firstValue = secondValue at same
          cases same
          rfl

/-- The anchored controller retains the original scan's complete product correction. -/
example : actualProductReading.1 = actualCorrection :=
  productCorrection_eq actualProductReading.1 actualCorrection actualProductCorrection

/-- The common initial unit direction and independent product scans make the actual correction vanish. -/
private theorem actualProductZero : actualProductReading.1.value = 0 := by
  have carried := scan_product.2
  have unit : factorWhole.traversal.initial.direction = Turn.Direction.one :=
    Turn.Direction.ext factorUnitPhase
  rw [unit, Turn.Direction.carry_one_left] at carried
  have leftWinding : factorBranches.final.winding = factorInitial.winding + factorWhole.traversal.crossings :=
    factorScanBranch.winding_eq
  have rightWinding : secondBranches.final.winding = secondInitial.winding + secondWhole.traversal.crossings :=
    secondScanBranch.winding_eq
  have targetWinding : squareBranches.final.winding = squareInitial.winding + squareWhole.traversal.crossings :=
    squareScanBranch.winding_eq
  have leftDirection : factorBranches.final.direction = factorWhole.traversal.terminal.direction :=
    factorScanBranch.terminal_eq
  have rightDirection : secondBranches.final.direction = secondWhole.traversal.terminal.direction :=
    secondScanBranch.terminal_eq
  have productWinding : finalProduct.winding =
      (factorInitial.winding + factorWhole.traversal.crossings) +
      (secondInitial.winding + secondWhole.traversal.crossings) +
        Turn.Direction.carry factorWhole.traversal.positive factorWhole.traversal.terminal.direction
          secondWhole.traversal.terminal.direction := by
    change (Turn.Lifted.compose factorBranches.final secondBranches.final).winding = _
    rw [Turn.Lifted.compose_winding, leftWinding, rightWinding, leftDirection, rightDirection]
  have difference : squareBranches.final.winding - finalProduct.winding = 0 := by
    rw [targetWinding, productWinding]
    change (0 + squareWhole.traversal.crossings) -
      ((0 + factorWhole.traversal.crossings) + (0 + secondWhole.traversal.crossings) +
        Turn.Direction.carry factorWhole.traversal.positive factorWhole.traversal.terminal.direction
          secondWhole.traversal.terminal.direction) = 0
    omega0
  exact actualProductCorrection.trans (actualCorrection.correction.value_eq.trans difference)

/-- The original three anchored outputs therefore have zero computed product correction. -/
example : actualProductReading.1.value = 0 := actualProductZero

/-- The anchored discrepancy uses the original scan correction and original complex-period output. -/
example : Equivalence.NamedEquivalent
    (Chart.Transition.productBranchDiscrepancy
      (CoherentNamed.Coherence.exact (curve.point factorWord.terminal.1))
      (CoherentNamed.Coherence.exact (curve.point secondWord.terminal.1))
      (CoherentNamed.Coherence.exact (square.point squareWord.terminal.1))
      (BranchAt.chart factorWord.terminal) (BranchAt.chart secondWord.terminal)
      (BranchAt.chart squareWord.terminal)).name
    (CoherentNamed.mul (CoherentNamed.Coherence.exact (actualCorrection.value : Canonical))
      factorComplexPeriod).name :=
  Eq.ndrec (motive := fun count : Int => Equivalence.NamedEquivalent
    (Chart.Transition.productBranchDiscrepancy
      (CoherentNamed.Coherence.exact (curve.point factorWord.terminal.1))
      (CoherentNamed.Coherence.exact (curve.point secondWord.terminal.1))
      (CoherentNamed.Coherence.exact (square.point squareWord.terminal.1))
      (BranchAt.chart factorWord.terminal) (BranchAt.chart secondWord.terminal)
      (BranchAt.chart squareWord.terminal)).name
    (CoherentNamed.mul (CoherentNamed.Coherence.exact (count : Canonical)) factorComplexPeriod).name)
    actualProductReading.2.val actualProductCorrection

/-- The same zero correction compares the original product chart output with the two factor outputs. -/
example : Equivalence.NamedEquivalent (BranchAt.chart squareWord.terminal).output.name
    (CoherentNamed.add (BranchAt.chart factorWord.terminal).output
      (BranchAt.chart secondWord.terminal).output).name :=
  Product.BranchProductReading.output_of_zero actualProductReading
    (CoherentNamed.add (BranchAt.chart factorWord.terminal).output (BranchAt.chart secondWord.terminal).output)
    (BranchAt.chart squareWord.terminal).output rfl rfl actualProductZero

/-- Retain the original scan correction as the certificate of the already completed anchored reading.

The comparison and coefficient laws come from the same product controller;
only their dependent indices are transported through its proved equality
with the original correction. -/
private def retainedProductReading : Product.BranchProductReading
    (BranchAt.chart factorWord.terminal) (BranchAt.chart secondWord.terminal) (BranchAt.chart squareWord.terminal)
    factorBranches.final secondBranches.final finalProduct squareBranches.final factorComplexPeriod
    actualBaseline.value (factorInitial.winding + factorWhole.traversal.crossings)
    (secondInitial.winding + secondWhole.traversal.crossings)
    (squareInitial.winding + squareWhole.traversal.crossings) := by
  let compared := Eq.ndrec (motive := fun count : Int => Equivalence.NamedEquivalent
    (Chart.Transition.productBranchDiscrepancy
      (CoherentNamed.Coherence.exact (curve.point factorWord.terminal.1))
      (CoherentNamed.Coherence.exact (curve.point secondWord.terminal.1))
      (CoherentNamed.Coherence.exact (square.point squareWord.terminal.1))
      (BranchAt.chart factorWord.terminal) (BranchAt.chart secondWord.terminal)
      (BranchAt.chart squareWord.terminal)).name
    (CoherentNamed.mul (CoherentNamed.Coherence.exact (count : Canonical)) factorComplexPeriod).name)
    actualProductReading.2.val actualProductCorrection
  refine ⟨actualCorrection, compared, actualProductCorrection.symm.trans actualProductReading.2.property.1, ?_⟩
  constructor
  · intro zero
    exact actualProductReading.2.property.2.mp (actualProductCorrection.trans zero)
  · intro zero
    exact actualProductCorrection.symm.trans (actualProductReading.2.property.2.mpr zero)

/-- The retained reading uses the original correction process as its literal certificate. -/
example : retainedProductReading.1 = actualCorrection := rfl

/-- The retained reading's original correction vanishes on these actual three paths. -/
example : retainedProductReading.1.value = 0 := actualProductCorrection.symm.trans actualProductZero

/-- All three actual occurrences retain the same original identity rational map. -/
example : Cell.Oriented.map factor = map ∧ Cell.Oriented.map secondFactor = map ∧
    Cell.Oriented.map squareFactor = map := ⟨cell_map, rfl, rfl⟩

/-- Each retained occurrence has the original forward orientation. -/
example : Cell.Oriented.isBackward factor = false ∧ Cell.Oriented.isBackward secondFactor = false ∧
    Cell.Oriented.isBackward squareFactor = false := ⟨rfl, rfl, rfl⟩

end TestPurelib.Approximation.Gaussian.Logarithm.RationalMapProductCells
