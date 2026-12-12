module
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Primitive.Interval

public import Purelib.RationalFunctions.Curve.Canonical.Circle.Parameter.Partition
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Prefix
public import Purelib.RationalFunctions.Curve.Canonical.Circle.Source.Affine
import Purelib.Integration.Program.Gaussian.Admission.Reparameterization
import Purelib.Integration.Program.Gaussian.Admission.Restriction
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Gaussian.Norm.Sum.Bounds
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Integration.Program.Comparison
import Purelib.Approximation.Gaussian.Geometric.Coherent.Comparison
import Purelib.Approximation.Matrix.Operational.Named
import Purelib.Algebra.FiniteSum.Rational.Squares
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Integration.Polynomial.Gaussian.Path.Basic
import Purelib.Polynomial.Ascending.Gaussian.Evaluation
import Purelib.Tactic.Ring

/-!
# Genuine circle sources and retained diamond endpoint primitives

Original partial circle quarters pull the same retained canonical quarter
primitive through their actual signed rational radial coordinate. The true
matrix quotient bounds and independent source-cell admissions pay the finite
sample comparison before any period or winding interpretation is made.
-/

public section

namespace Purelib.RationalFunctions.Curve.Canonical.Circle.Source

open Purelib.Approximation.Matrix.Operational

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Projective
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.Integration
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Integration.Polynomial.Gaussian
open Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate (DensePrimitive)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Curve.Canonical.Line
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Algebra.FiniteSum.Rational
open Purelib.Data.List
open Purelib.Data.List.OfFn.Basic
open Purelib.Approximation.Gaussian.Geometric.Coherent.Comparison

/-- A genuine partial-circle source compares with the same retained original diamond-quarter primitive.

The actual circle preparation, canonical source, period preparation, cells,
primitive bank and original restricted parameter matrix remain inputs.
Whole-cell admissions and the actual quotient derivative derive the bound;
no primitive, period, winding or integral equality is supplied.
-/
theorem quarter_primitive_sample_le (canonical : Diamond.Source 1)
    (period : CertifiedProgram.Program Diamond.Source.periodOperations)
    (period_original : period = canonical.periodProgram)
    {request : CertifiedProgram.Request} (prepared : period.Prepared request)
    (cells : Primitive.Cells)
    (cells_original : ∀ entry, cells entry = canonical.preparedCell period period_original prepared entry)
    (bank : Primitive.Bank cells)
    (bank_original : ∀ entry, bank.get entry =
      DensePrimitive.ofPolynomial (Cell.Primitive.displacedPolynomial (cells entry)) Cell.Primitive.unitBox)
    (entry : Quadrant) (first last : Rational)
    (initial : Parameter.quadrantDomain entry first) (terminal : Parameter.quadrantDomain entry last)
    (matrix : Matrix2 Rational)
    (matrix_original : matrix = Homography.Parameter.restrict (Parameter.quadrantMatrix entry) first last)
    (physical : Prepared (circle 1) first last)
    (program : RefinementProgram) (admitted : program.Admits (physical.turningCoefficient 1)) :
    Norm.Basic.normSq ((bank.get entry).value.eval (⟨Parameter.quadrantValue entry last, 0⟩ : Canonical) -
      (bank.get entry).value.eval (⟨Parameter.quadrantValue entry first, 0⟩ : Canonical) -
        (program.model prepared.index).integralSample) ≤
      quarterRadius (4 * ((16 * (matrix.determinant ^ 2 / (1 : Rational) ^ 4)) *
        (canonical.programs entry).errorScale + program.errorScale)) prepared.index := by
  let map := fun time : Rational => Parameter.quadrantValue entry (first + (last - first) * time)
  let tangent := fun time : Rational => (last - first) *
    Parameter.quadrantTangent entry (first + (last - first) * time)
  have inside (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) : 0 ≤ map time ∧ map time ≤ 1 :=
    Parameter.quadrantValue_inside entry _
      (Parameter.quadrantDomain_between entry first last time initial terminal lower upper)
  have singleton : ((canonical.programs entry).model prepared.index).cells = [cells entry] :=
    (congrArg Path.Basic.PathModel.cells (canonical.prepared_model period period_original prepared entry).symm).trans
      ((canonical.preparedCell_original period period_original prepared entry).trans
        (congrArg (fun actual : Cell.Basic.CellModel => [actual]) (cells_original entry).symm))
  have paid (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
      Norm.Basic.normSq ((cells entry).displacement *
        Purelib.Polynomial.Ascending.Gaussian.Evaluation.eval (cells entry).polynomial ⟨time, 0⟩ -
          (canonical.preparations.get entry).turningCoefficient 1 time) ≤ (cells entry).weightedAllowance := by
    have original := canonical.preparedCell_paid period period_original prepared entry time lower upper
    rewrite [← cells_original entry] at original
    exact original
  have chain (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
      physical.turningCoefficient 1 time =
        (canonical.preparations.get entry).turningCoefficient 1 (map time) *
          (⟨tangent time, 0⟩ : Canonical) := by
    have contained := inside time lower upper
    rewrite [canonical.unit_coefficient entry (map time) contained.1 contained.2]
    have physicalReading := turning_pullback 1 (by decide) physical.differential
      (first + (last - first) * time)
    have actual := Parameter.quadrant_kernel entry (first + (last - first) * time)
      (Parameter.quadrantDomain_between entry first last time initial terminal lower upper)
    change (⟨(last - first) * _, 0⟩ : Canonical) = _
    dsimp only [Prepared.position, Prepared.tangent]
    rewrite [physicalReading]
    apply Purelib.Data.Gaussian.Basic.ext
    · change (last - first) * (2 / (1 + (first + (last - first) * time) ^ 2)) =
        (1 / ((1 - map time) ^ 2 + map time ^ 2)) * tangent time - 0 * 0
      exact (congrArg (fun value : Rational => (last - first) * value) actual.symm).trans
        (by dsimp only [map, tangent]; ring1)
    · change 0 = (1 / ((1 - map time) ^ 2 + map time ^ 2)) * 0 + 0 * tangent time
      ring1
  have tangentNonnegative : 0 ≤ 16 * (matrix.determinant ^ 2 / (1 : Rational) ^ 4) :=
    Arithmetic.mul_nonneg_direct (by decide) (Parameter.Diamond.homography_budget_nonneg matrix 1 (by decide))
  have remainderNonnegative : 0 ≤ 32 * ((matrix.determinant ^ 2 / (1 : Rational) ^ 4) ^ 2 +
      (matrix.determinant * matrix.c) ^ 2 / (1 : Rational) ^ 6) :=
    Parameter.Diamond.homography_remainder_budget_nonneg matrix 1 (by decide)
  have actual := RefinementProgram.Admits.reparameterization_cell_sample_le admitted map tangent inside
    (16 * (matrix.determinant ^ 2 / (1 : Rational) ^ 4))
    (16 * (matrix.determinant ^ 2 / (1 : Rational) ^ 4))
    (32 * ((matrix.determinant ^ 2 / (1 : Rational) ^ 4) ^ 2 +
      (matrix.determinant * matrix.c) ^ 2 / (1 : Rational) ^ 6)) tangentNonnegative remainderNonnegative
    (fun time lower upper => Parameter.quadrant_interval_tangent_bound entry first last matrix matrix_original
      initial terminal time lower upper)
    (fun x y xLower xUpper yLower yUpper =>
      Parameter.quadrant_interval_displacement_bound entry first last matrix matrix_original
        initial terminal x y xLower xUpper yLower yUpper)
    (fun x y xLower xUpper yLower yUpper =>
      Parameter.quadrant_interval_remainder_bound entry first last matrix matrix_original
        initial terminal x y xLower xUpper yLower yUpper)
    chain prepared.index (cells entry) singleton paid
  dsimp only at actual
  have first_eq : map 0 = Parameter.quadrantValue entry first := by
    dsimp only [map]
    exact congrArg (Parameter.quadrantValue entry) (by ring1)
  have last_eq : map 1 = Parameter.quadrantValue entry last := by
    dsimp only [map]
    exact congrArg (Parameter.quadrantValue entry) (by ring1)
  rewrite [first_eq, last_eq] at actual
  rewrite [bank_original entry]
  exact actual

/-- Genuine physical circle restrictions reassemble the supplied whole signed source observations.

Each bounded occurrence retains its own original curve preparation, admitted
program and head observation. The original unit endpoint chain supplies all
physical parameter identities; both whole output and geometric folds are
adopted unchanged. No integral, endpoint-potential or period equality is an
input to the finite comparison.
-/
def affine_chain_output_equivalent (endpoint : Rational)
    (source : RefinementProgram.AffineSource kernel (⟨0, endpoint⟩ : Partition.Interval)
      1 (1 + endpoint ^ 2) (4 * endpoint ^ 2))
    (intervals : List Partition.Interval) (chain : Partition.Interval.Chain 0 1 intervals)
    (bounds : ∀ interval ∈ intervals, interval.Within 0 1)
    (physical : ∀ index : Fin intervals.length,
      Prepared (circle 1) (endpoint * (intervals[index.val]'index.isLt).start)
        (endpoint * (intervals[index.val]'index.isLt).finish))
    (programs : Fin intervals.length → RefinementProgram)
    (admitted : ∀ index, (programs index).Admits ((physical index).turningCoefficient 1))
    (word : List RefinementProgram) (word_original : word = List.ofFn programs)
    (heads : Fin intervals.length → CoherentNamed)
    (heads_original : ∀ index, heads index = (programs index).output)
    (whole output : CoherentNamed) (whole_original : whole = source.program.output)
    (output_original : output = RefinementProgram.outputSum word)
    (wholeGeometric wordGeometric : Geometric.GeometricApproximation)
    (wholeGeometric_original : wholeGeometric = source.program.geometric)
    (wordGeometric_original : wordGeometric = RefinementProgram.geometricSum word) :
    Equivalence.NamedEquivalent whole.name output.name :=
  RefinementProgram.Admits.chain_output_equivalent_ofObservations chain bounds
    (affine_admits endpoint source) programs (fun index => index) (by
      intro index
      apply (admitted index).congr
      intro time _ _
      exact (affine_restriction_coefficient endpoint
        (intervals[index.val]'index.isLt).start (intervals[index.val]'index.isLt).finish
          time (physical index)).symm)
    (List.ofFn (fun index => index)) rfl word
    (word_original.trans Purelib.Data.List.OfFn.Basic.map_ofFn.symm)
    heads heads_original whole output whole_original output_original wholeGeometric wordGeometric
      wholeGeometric_original wordGeometric_original

/-- Sum actual original cached quarter-primitive increments over the retained signed physical occurrence word. -/
def primitiveSum {cells : Primitive.Cells} (bank : Primitive.Bank cells)
    (items : List (Quadrant × Partition.Interval)) : Canonical :=
  Norm.Sum.Basic.gaussianSum (items.map (fun item =>
    (bank.get item.1).value.eval (⟨Parameter.quadrantValue item.1 item.2.finish, 0⟩ : Canonical) -
      (bank.get item.1).value.eval (⟨Parameter.quadrantValue item.1 item.2.start, 0⟩ : Canonical)))

/-- The genuine finite source-error scale of the retained original quarter occurrences and parameter matrices. -/
def quarterScale (canonical : Diamond.Source 1) {count : Nat} (matrices : Fin count → Matrix2 Rational)
    (programs : Fin count → RefinementProgram) (entries : Fin count → Quadrant) : Rational :=
  (count : Rational) * Squares.coordinateSum (List.ofFn (fun index =>
    4 * ((16 * ((matrices index).determinant ^ 2 / (1 : Rational) ^ 4)) *
      (canonical.programs (entries index)).errorScale + (programs index).errorScale)))

/-- The actual finite quarter-source comparison scale is nonnegative from its retained program and matrix data. -/
theorem quarterScale_nonnegative (canonical : Diamond.Source 1) {count : Nat} (matrices : Fin count → Matrix2 Rational)
    (programs : Fin count → RefinementProgram) (entries : Fin count → Quadrant) :
    0 ≤ quarterScale canonical matrices programs entries := by
  have weight_nonnegative (budget canonicalScale sourceScale : Rational)
      (budgetNonnegative : 0 ≤ budget) (canonicalNonnegative : 0 ≤ canonicalScale)
      (sourceNonnegative : 0 ≤ sourceScale) : 0 ≤ 4 * (16 * budget * canonicalScale + sourceScale) :=
    Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 4)
      (Arithmetic.add_le_add_direct
        (Arithmetic.mul_nonneg_direct
          (Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 16) budgetNonnegative) canonicalNonnegative)
        sourceNonnegative)
  let weight (index : Fin count) : Rational :=
    4 * ((16 * ((matrices index).determinant ^ 2 / (1 : Rational) ^ 4)) *
      (canonical.programs (entries index)).errorScale + (programs index).errorScale)
  have nonnegative (index : Fin count) : 0 ≤ weight index :=
    weight_nonnegative _ _ _ (Parameter.Diamond.homography_budget_nonneg (matrices index) 1 (by decide))
      (canonical.programs (entries index)).errorScale_nonneg (programs index).errorScale_nonneg
  have sum := Squares.coordinateSum_map_nonnegative weight (List.ofFn (fun index : Fin count => index))
    (fun index _ => nonnegative index)
  rewrite [map_ofFn] at sum
  have countNonnegative : (0 : Rational) ≤ (count : Rational) :=
    Fraction.Cast.Order.natCast_le_direct (Nat.zero_le count)
  exact Arithmetic.mul_nonneg_direct countNonnegative sum

/-- An original physical quadrant occurrence has the same coefficient as its actual whole-source unit restriction. -/
private theorem quadrant_restriction_coefficient (endpoint : Rational) (item : Quadrant × Partition.Interval)
    (included : item ∈ Parameter.quadrantIntervals endpoint)
    (physical : Prepared (circle 1) item.2.start item.2.finish) (time : Rational) :
    ((⟨endpoint, 0⟩ : Canonical) * kernel.eval (Cast.Path.ofCoordinate
      (endpoint * ((Parameter.quadrantWindow endpoint item.2).start +
        ((Parameter.quadrantWindow endpoint item.2).finish -
          (Parameter.quadrantWindow endpoint item.2).start) * time)))) *
      (⟨(Parameter.quadrantWindow endpoint item.2).finish -
        (Parameter.quadrantWindow endpoint item.2).start, 0⟩ : Canonical) =
          physical.turningCoefficient 1 time := by
  have parameter := Parameter.quadrantWindow_affine endpoint item included time
  have actual := turning_pullback 1 (by decide) physical.differential
    (item.2.start + (item.2.finish - item.2.start) * time)
  rewrite [kernel_eval, parameter.1]
  change ((⟨endpoint, 0⟩ : Canonical) * (⟨2 / (1 + _ ^ 2), 0⟩ : Canonical)) *
    (⟨_, 0⟩ : Canonical) = (⟨(item.2.finish - item.2.start) * _, 0⟩ : Canonical)
  dsimp only [Prepared.position, Prepared.tangent]
  rewrite [actual]
  apply Purelib.Data.Gaussian.Basic.ext
  · change (endpoint * (2 / (1 + _ ^ 2)) - 0 * 0) * _ - (endpoint * 0 + 0 * _) * 0 = _
    calc
      _ = (endpoint * ((Parameter.quadrantWindow endpoint item.2).finish -
        (Parameter.quadrantWindow endpoint item.2).start)) *
          (2 / (1 + (item.2.start + (item.2.finish - item.2.start) * time) ^ 2)) := by ring1
      _ = _ := by rewrite [parameter.2]; rfl
  · change _ * 0 + (endpoint * 0 + 0 * _) * _ = 0
    ring1

/-- Adopt the actual whole signed circle source and its same one- or two-quadrant physical word observations.

The original normalized window inventory is supplied once with its exact
materialization equation. Genuine signed physical coefficient laws and the
original finite chain telescope derive operational equivalence while every
program, head observation and both whole folds remain supplied caches.
-/
def quadrant_output_equivalent {count : Nat} (endpoint : Rational)
    (source : RefinementProgram.AffineSource kernel (⟨0, endpoint⟩ : Partition.Interval)
      1 (1 + endpoint ^ 2) (4 * endpoint ^ 2))
    (items : List (Quadrant × Partition.Interval)) (original : items = Parameter.quadrantIntervals endpoint)
    (occurrences : Fin count → Quadrant × Partition.Interval) (inventory : items = List.ofFn occurrences)
    (windows : List Partition.Interval) (windows_original : windows = Parameter.quadrantWindows endpoint items)
    (physical : ∀ index, Prepared (circle 1) (occurrences index).2.start (occurrences index).2.finish)
    (programs : Fin count → RefinementProgram)
    (admitted : ∀ index, (programs index).Admits ((physical index).turningCoefficient 1))
    (heads : Fin count → CoherentNamed) (heads_original : ∀ index, heads index = (programs index).output)
    (whole output : CoherentNamed) (whole_original : whole = source.program.output)
    (output_original : output = RefinementProgram.outputSum (List.ofFn programs))
    (wholeGeometric wordGeometric : Geometric.GeometricApproximation)
    (wholeGeometric_original : wholeGeometric = source.program.geometric)
    (wordGeometric_original : wordGeometric = RefinementProgram.geometricSum (List.ofFn programs)) :
    Equivalence.NamedEquivalent whole.name output.name := by
  have chain : Partition.Interval.Chain 0 1 windows := by
    rewrite [windows_original]
    exact Parameter.quadrantWindows_chain endpoint items original
  have bounds (interval : Partition.Interval) (included : interval ∈ windows) : interval.Within 0 1 :=
    Parameter.quadrantWindows_within endpoint items original interval (windows_original ▸ included)
  have windows_inventory : windows = List.ofFn (fun index : Fin count =>
      Parameter.quadrantWindow endpoint (occurrences index).2) := by
    rewrite [windows_original, Parameter.quadrantWindows, inventory, map_ofFn]
    rfl
  have count_eq : windows.length = count := (congrArg List.length windows_inventory).trans length_ofFn
  have included (index : Fin count) : occurrences index ∈ Parameter.quadrantIntervals endpoint := by
    have actual : occurrences index ∈ items := by
      rewrite [inventory]
      exact mem_ofFn.mpr ⟨index, rfl⟩
    exact original ▸ actual
  have reading (index : Fin windows.length) : windows[index.val]'index.isLt =
      Parameter.quadrantWindow endpoint (occurrences (Fin.cast count_eq index)).2 := by
    exact (getElem_congr windows_inventory (Eq.refl index.val) index.isLt).trans
      (getElem_ofFn _ (Fin.cast count_eq index) _)
  exact RefinementProgram.Admits.chain_output_equivalent_ofObservations chain bounds
    (affine_admits endpoint source) programs (fun index => Fin.cast count_eq index) (by
      intro index
      apply (admitted (Fin.cast count_eq index)).congr
      intro time _ _
      rewrite [reading index]
      exact (quadrant_restriction_coefficient endpoint (occurrences (Fin.cast count_eq index))
        (included (Fin.cast count_eq index)) (physical (Fin.cast count_eq index)) time).symm)
    (List.ofFn (fun index : Fin count => index)) (ofFn_cast count_eq (fun index => index)).symm
    (List.ofFn programs) map_ofFn.symm heads heads_original whole output whole_original output_original
    wholeGeometric wordGeometric wholeGeometric_original wordGeometric_original

section Primitive

variable (canonical : Diamond.Source 1)
  (period : CertifiedProgram.Program Diamond.Source.periodOperations)
  (period_original : period = canonical.periodProgram)
  {request : CertifiedProgram.Request} (prepared : period.Prepared request)
  (cells : Primitive.Cells)
  (cells_original : ∀ entry, cells entry = canonical.preparedCell period period_original prepared entry)
  (bank : Primitive.Bank cells)
  (bank_original : ∀ entry, bank.get entry =
    DensePrimitive.ofPolynomial (Cell.Primitive.displacedPolynomial (cells entry)) Cell.Primitive.unitBox)

include canonical period_original cells_original bank_original

/-- The genuine same-point circle radial coordinate reads the retained canonical included-cut endpoint potential. -/
theorem circle_branchValue (entry : Quadrant) (time : Rational) (inside : Parameter.quadrantDomain entry time) :
    Primitive.branchValue bank prepared entry (Parameter.quadrantValue entry time) =
      Primitive.pointValue bank prepared
        ⟨((circle 1).point time).re, ((circle 1).point time).im⟩ := by
  let point := (circle 1).point time
  have coordinates : Radial.coordinates point point 0 =
      (⟨point.re, point.im⟩ : Purelib.Geometry.Plane.Point Rational) := by
    rewrite [Radial.coordinates_eq]
    apply Purelib.Geometry.Plane.Point.ext <;> ring1
  have actual := Primitive.pointValue_at canonical period period_original prepared
    cells cells_original bank bank_original entry point point 0
    (coordinates.symm ▸ Parameter.quadrant_point_contains entry time inside)
    (coordinates.symm ▸ Parameter.quadrant_point_nonzero time)
  rewrite [Radial.parameterMatrix_value, coordinates,
    ← Parameter.quadrantValue_radial entry time inside] at actual
  exact actual

/-- The same retained point potential is zero at the original unit circle's actual initial positive axis. -/
theorem circle_pointValue_zero : Primitive.pointValue bank prepared
    ⟨((circle 1).point 0).re, ((circle 1).point 0).im⟩ = 0 := by
  have actual := circle_branchValue canonical period period_original prepared cells cells_original bank bank_original
    0 0 (by decide)
  rewrite [show Parameter.quadrantValue 0 0 = 0 by decide,
    Primitive.branchValue_zero] at actual
  exact actual.symm

/-- The signed circle occurrence word telescopes to its same endpoint potential and actual included-cut period.

The original one- or two-quarter physical inventory determines every local
primitive endpoint. Shared actual circle points cancel their branch values;
only a negative departure from the included positive cut contributes the
negative original period. No scan, source equality or candidate winding is
supplied to derive this finite primitive identity.
-/
theorem primitiveSum_eq (endpoint : Rational) (items : List (Quadrant × Partition.Interval))
    (original : items = Parameter.quadrantIntervals endpoint) :
    primitiveSum bank items = Primitive.pointValue bank prepared
        ⟨((circle 1).point endpoint).re, ((circle 1).point endpoint).im⟩ +
      (if endpoint < 0 then (-1 : Canonical) else 0) * prepared.cache.sample := by
  have initial := circle_pointValue_zero canonical period period_original prepared cells cells_original
    bank bank_original
  have fourthInitial : Primitive.branchCorrection prepared.cache.sample 3
      (Parameter.quadrantValue 3 0) = prepared.cache.sample := by
    rewrite [show Parameter.quadrantValue 3 0 = 1 by decide,
      Primitive.branchCorrection_eq]
    rfl
  have fourthAxis : Primitive.branchCorrection prepared.cache.sample 3
      (Parameter.quadrantValue 3 (-1)) = 0 := by
    rewrite [show Parameter.quadrantValue 3 (-1) = 0 by decide,
      Primitive.branchCorrection_eq]
    rfl
  rewrite [original]
  by_cases nonnegative : 0 ≤ endpoint
  · have notNegative : ¬ endpoint < 0 := not_lt_of_ge nonnegative
    rewrite [ite_eq_right notNegative]
    by_cases bounded : endpoint ≤ 1
    · rewrite [Parameter.quadrantIntervals, ite_eq_left nonnegative, ite_eq_left bounded]
      change ((bank.get 0).value.eval (⟨Parameter.quadrantValue 0 endpoint, 0⟩ : Canonical) -
        (bank.get 0).value.eval (⟨Parameter.quadrantValue 0 0, 0⟩ : Canonical)) + 0 = _
      rewrite [Primitive.branchValue_increment bank prepared,
        circle_branchValue canonical period period_original prepared cells cells_original bank bank_original
          0 endpoint ⟨nonnegative, bounded⟩,
        circle_branchValue canonical period period_original prepared cells cells_original bank bank_original
          0 0 (by decide), initial, Primitive.branchCorrection_eq,
        Primitive.branchCorrection_eq]
      change _ - 0 + (0 - 0) + 0 = _ + 0 * _
      ring1
    · rewrite [Parameter.quadrantIntervals, ite_eq_left nonnegative, ite_eq_right bounded]
      change ((bank.get 0).value.eval (⟨Parameter.quadrantValue 0 1, 0⟩ : Canonical) -
          (bank.get 0).value.eval (⟨Parameter.quadrantValue 0 0, 0⟩ : Canonical)) +
        (((bank.get 1).value.eval (⟨Parameter.quadrantValue 1 endpoint, 0⟩ : Canonical) -
          (bank.get 1).value.eval (⟨Parameter.quadrantValue 1 1, 0⟩ : Canonical)) + 0) = _
      rewrite [Primitive.branchValue_increment bank prepared,
        Primitive.branchValue_increment bank prepared,
        circle_branchValue canonical period period_original prepared cells cells_original bank bank_original
          0 1 (by decide),
        circle_branchValue canonical period period_original prepared cells cells_original bank bank_original
          0 0 (by decide),
        circle_branchValue canonical period period_original prepared cells cells_original bank bank_original
          1 endpoint (Arithmetic.lt_of_not_ge_direct bounded).le,
        circle_branchValue canonical period period_original prepared cells cells_original bank bank_original
          1 1 (by decide), initial]
      simp only [-eq_self, -iff_self, Primitive.branchCorrection_eq,
        ite_eq_right (show (0 : Quadrant).val ≠ 3 by decide),
        ite_eq_right (show (1 : Quadrant).val ≠ 3 by decide)]
      ring1
  · have negative : endpoint < 0 := Arithmetic.lt_of_not_ge_direct nonnegative
    rewrite [ite_eq_left negative]
    by_cases bounded : -1 ≤ endpoint
    · have domain : Parameter.quadrantDomain 3 endpoint := ⟨bounded, negative.le⟩
      have notCut : Parameter.quadrantValue 3 endpoint ≠ 1 :=
        fun equal => negative.ne ((Parameter.quadrantValue_three_eq_one endpoint domain).mp equal)
      rewrite [Parameter.quadrantIntervals, ite_eq_right nonnegative, ite_eq_left bounded]
      change ((bank.get 3).value.eval (⟨Parameter.quadrantValue 3 endpoint, 0⟩ : Canonical) -
        (bank.get 3).value.eval (⟨Parameter.quadrantValue 3 0, 0⟩ : Canonical)) + 0 = _
      rewrite [Primitive.branchValue_increment bank prepared,
        circle_branchValue canonical period period_original prepared cells cells_original bank bank_original
          3 endpoint domain,
        circle_branchValue canonical period period_original prepared cells cells_original bank bank_original
          3 0 (by decide), initial, fourthInitial, Primitive.branchCorrection_eq]
      change _ - 0 + ((if Parameter.quadrantValue 3 endpoint = 1 then _ else 0) - _) + 0 = _
      rewrite [ite_eq_right notCut]
      ring1
    · rewrite [Parameter.quadrantIntervals, ite_eq_right nonnegative, ite_eq_right bounded]
      change ((bank.get 3).value.eval (⟨Parameter.quadrantValue 3 (-1), 0⟩ : Canonical) -
          (bank.get 3).value.eval (⟨Parameter.quadrantValue 3 0, 0⟩ : Canonical)) +
        (((bank.get 2).value.eval (⟨Parameter.quadrantValue 2 endpoint, 0⟩ : Canonical) -
          (bank.get 2).value.eval (⟨Parameter.quadrantValue 2 (-1), 0⟩ : Canonical)) + 0) = _
      rewrite [Primitive.branchValue_increment bank prepared,
        Primitive.branchValue_increment bank prepared,
        circle_branchValue canonical period period_original prepared cells cells_original bank bank_original
          3 (-1) (by decide),
        circle_branchValue canonical period period_original prepared cells cells_original bank bank_original
          3 0 (by decide),
        circle_branchValue canonical period period_original prepared cells cells_original bank bank_original
          2 endpoint (Arithmetic.lt_of_not_ge_direct bounded).le,
        circle_branchValue canonical period period_original prepared cells cells_original bank bank_original
          2 (-1) (by decide), initial, fourthInitial, fourthAxis]
      simp only [-eq_self, -iff_self, Primitive.branchCorrection_eq,
        ite_eq_right (show (2 : Quadrant).val ≠ 3 by decide)]
      ring1

/-- The same actual physical circle scan supplies the signed period coefficient in the finite primitive telescope.

The original prepared unit-time curve, true denominator evidence and actual
point readback identify the physical path. Its independently retained cover
computes the coefficient; no count, raw normalization or desired source
relation is an input.
-/
theorem primitiveSum_eq_crossings (endpoint : Rational) (items : List (Quadrant × Partition.Interval))
    (original : items = Parameter.quadrantIntervals endpoint)
    {curve : RationalCurve} (physical : Prepared curve 0 1)
    (defined : ∀ time, 0 ≤ time → time ≤ 1 → curve.denominatorAt time ≠ 0)
    (points : ∀ time, 0 ≤ time → time ≤ 1 → curve.point time = (circle 1).point (endpoint * (time - 0)))
    (comparison : Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison physical.edge (1 : Rational)) :
    primitiveSum bank items = Primitive.pointValue bank prepared
        ⟨((circle 1).point endpoint).re, ((circle 1).point endpoint).im⟩ +
      (comparison.traversal.crossings : Canonical) * prepared.cache.sample := by
  have actual := primitiveSum_eq canonical period period_original prepared cells cells_original bank bank_original
    endpoint items original
  rewrite [parameter_crossings physical (by decide) endpoint defined points comparison]
  by_cases negative : endpoint < 0
  · rewrite [ite_eq_left negative] at actual ⊢
    exact actual
  · rewrite [ite_eq_right negative] at actual ⊢
    exact actual

/-- Admitted partial-circle programs pay the same retained primitive word at every prepared source stage.

The bounded inventory preserves the original signed physical intervals,
matrices and preparations. The genuine quotient/secant bounds pay each
source discrepancy, and the original finite Gaussian sum law pays their
ordered sum. Source stage and physical parameter partition remain distinct.
-/
theorem quarter_word_sample_le {count : Nat} (items : List (Quadrant × Partition.Interval))
    (occurrences : Fin count → Quadrant × Partition.Interval) (inventory : items = List.ofFn occurrences)
    (domains : ∀ index, Parameter.quadrantDomain (occurrences index).1 (occurrences index).2.start ∧
      Parameter.quadrantDomain (occurrences index).1 (occurrences index).2.finish)
    (matrices : Fin count → Matrix2 Rational)
    (matrices_original : ∀ index, matrices index = Homography.Parameter.restrict
      (Parameter.quadrantMatrix (occurrences index).1) (occurrences index).2.start (occurrences index).2.finish)
    (physical : ∀ index, Prepared (circle 1) (occurrences index).2.start (occurrences index).2.finish)
    (programs : Fin count → RefinementProgram)
    (admitted : ∀ index, (programs index).Admits ((physical index).turningCoefficient 1))
    (geometric : Geometric.GeometricApproximation)
    (geometric_original : geometric = RefinementProgram.geometricSum (List.ofFn programs)) :
    Norm.Basic.normSq (primitiveSum bank items - geometric.sample prepared.index) ≤
      quarterRadius (quarterScale canonical matrices programs (fun index => (occurrences index).1)) prepared.index := by
  let indices := List.ofFn (fun index : Fin count => index)
  let increment := fun index : Fin count =>
    (bank.get (occurrences index).1).value.eval
        (⟨Parameter.quadrantValue (occurrences index).1 (occurrences index).2.finish, 0⟩ : Canonical) -
      (bank.get (occurrences index).1).value.eval
        (⟨Parameter.quadrantValue (occurrences index).1 (occurrences index).2.start, 0⟩ : Canonical)
  let sample := fun index : Fin count => ((programs index).model prepared.index).integralSample
  let budget := fun index : Fin count =>
    4 * ((16 * ((matrices index).determinant ^ 2 / (1 : Rational) ^ 4)) *
      (canonical.programs (occurrences index).1).errorScale + (programs index).errorScale)
  have paid := Norm.Sum.Bounds.normSq_gaussianSum_map_sub_le_sum indices increment sample
    (fun index => quarterRadius (budget index) prepared.index) (by
      intro index _
      exact quarter_primitive_sample_le canonical period period_original prepared cells cells_original
        bank bank_original
        (occurrences index).1 (occurrences index).2.start (occurrences index).2.finish
        (domains index).1 (domains index).2 (matrices index) (matrices_original index)
        (physical index) (programs index) (admitted index))
  have actualPrimitive : primitiveSum bank items = Norm.Sum.Basic.gaussianSum (indices.map increment) := by
    dsimp only [primitiveSum]
    rewrite [inventory, map_ofFn, map_ofFn]
    rfl
  have actualSample : geometric.sample prepared.index = Norm.Sum.Basic.gaussianSum (indices.map sample) := by
    rewrite [geometric_original, RefinementProgram.geometricSum_sample_eq_gaussianSum, map_ofFn, map_ofFn]
    rfl
  rewrite [actualPrimitive, actualSample]
  exact paid.trans_eq (by
    rewrite [Primitive.sum_decay, map_ofFn, length_ofFn]
    change (count : Rational) * quarterRadius (Squares.coordinateSum (List.ofFn budget)) prepared.index =
      quarterRadius ((count : Rational) * Squares.coordinateSum (List.ofFn budget)) prepared.index
    rewrite [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]
    generalize (1 / 4 : Rational) ^ prepared.index = decay
    ring1)

end Primitive

/-- The circle word and original endpoint source differ by its independently scanned period, with finite payment.

Every source program, original preparation, endpoint prefix, canonical
quarter and supplied geometric fold is retained. True whole-cell admissions
and the original finite primitive estimates pay the source comparison; the
signed coefficient is read from the actual independent geometric scan.
-/
theorem endpoint_samples_le {count : Nat} (endpoint : Rational)
    (canonical : Diamond.Source 1)
    (period : CertifiedProgram.Program Diamond.Source.periodOperations)
    (period_original : period = canonical.periodProgram)
    (items : List (Quadrant × Partition.Interval)) (original : items = Parameter.quadrantIntervals endpoint)
    (occurrences : Fin count → Quadrant × Partition.Interval) (inventory : items = List.ofFn occurrences)
    (matrices : Fin count → Matrix2 Rational)
    (matrices_original : ∀ index, matrices index = Homography.Parameter.restrict
      (Parameter.quadrantMatrix (occurrences index).1) (occurrences index).2.start (occurrences index).2.finish)
    (partials : ∀ index, Prepared (circle 1) (occurrences index).2.start (occurrences index).2.finish)
    (programs : Fin count → RefinementProgram)
    (admitted : ∀ index, (programs index).Admits ((partials index).turningCoefficient 1))
    (geometric : Geometric.GeometricApproximation)
    (geometric_original : geometric = RefinementProgram.geometricSum (List.ofFn programs))
    {curve : RationalCurve} (physical : Prepared curve 0 1)
    (defined : ∀ time, 0 ≤ time → time ≤ 1 → curve.denominatorAt time ≠ 0)
    (points : ∀ time, 0 ≤ time → time ≤ 1 → curve.point time = (circle 1).point (endpoint * (time - 0)))
    (comparison : Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison physical.edge (1 : Rational))
    (entry : Quadrant) (inside : Parameter.quadrantDomain entry endpoint)
    (radial : Rational) (radial_original : radial = Parameter.quadrantValue entry endpoint)
    (initialPreparation : Prepared (canonical.curves entry) 0 radial)
    (prefixProgram : RefinementProgram)
    (prefixAdmitted : prefixProgram.Admits (initialPreparation.turningCoefficient 1))
    (raw periodFold actual : CoherentNamed × Geometric.GeometricApproximation)
    (raw_original : raw.2 = RefinementProgram.geometricSum
      ((Endpoint.occurrences entry).map (Endpoint.program canonical prefixProgram)))
    (period_original_fold : periodFold.2 = RefinementProgram.geometricSum canonical.word)
    (actual_original : actual = Endpoint.ofFolds entry radial raw periodFold)
    (stage : Nat) :
    Norm.Basic.normSq (actual.2.sample stage + (comparison.traversal.crossings : Canonical) *
      periodFold.2.sample stage - geometric.sample stage) ≤
      quarterRadius (2 * (quarterScale canonical matrices programs (fun index => (occurrences index).1) +
        4 * ((radial - 0) ^ 2 *
          (canonical.programs entry).errorScale + prefixProgram.errorScale))) stage := by
  let cache := period.stage stage
  let radius := quarterRadius period.errorScale stage
  have fine : radius < radius + 1 :=
    (show radius = radius + 0 by ring1).trans_lt
      (Arithmetic.add_lt_add_left_direct (by decide : (0 : Rational) < 1) radius)
  have positive : 0 < radius + 1 := (quarterRadius_nonneg period.errorScale_nonneg stage).trans_lt fine
  let prepared := CertifiedProgram.Program.Prepared.ofCache period stage cache rfl (radius + 1) positive fine
  let primitive := Primitive.ofPrepared canonical period period_original prepared
  have periodSample : periodFold.2.sample stage = prepared.cache.sample := by
    rewrite [period_original_fold]
    exact ((congrArg (fun original : CertifiedProgram.Program Diamond.Source.periodOperations =>
      (original.stage stage).sample) period_original).trans (canonical.periodProgram_sample stage)).symm
  have endpointPaid := Endpoint.point_sample_le canonical period period_original prepared primitive.1
    (Primitive.ofPrepared_cells canonical period period_original prepared) primitive.2
    (Primitive.ofPrepared_bank canonical period period_original prepared)
    ⟨((circle 1).point endpoint).re, ((circle 1).point endpoint).im⟩ entry
    (Parameter.quadrant_point_contains entry endpoint inside) (Parameter.quadrant_point_nonzero endpoint)
    radial (radial_original.trans (Parameter.quadrantValue_radial entry endpoint inside))
    initialPreparation prefixProgram prefixAdmitted raw periodFold actual raw_original periodSample actual_original
  have domains (index : Fin count) :
      Parameter.quadrantDomain (occurrences index).1 (occurrences index).2.start ∧
        Parameter.quadrantDomain (occurrences index).1 (occurrences index).2.finish := by
    have included : occurrences index ∈ items := by
      rewrite [inventory]
      exact mem_ofFn.mpr ⟨index, rfl⟩
    exact Parameter.quadrantIntervals_domains endpoint (occurrences index) (original ▸ included)
  have physicalPaid := quarter_word_sample_le canonical period period_original prepared primitive.1
    (Primitive.ofPrepared_cells canonical period period_original prepared) primitive.2
    (Primitive.ofPrepared_bank canonical period period_original prepared)
    items occurrences inventory domains matrices matrices_original partials programs admitted geometric
      geometric_original
  rewrite [primitiveSum_eq_crossings canonical period period_original prepared primitive.1
    (Primitive.ofPrepared_cells canonical period period_original prepared) primitive.2
    (Primitive.ofPrepared_bank canonical period period_original prepared)
    endpoint items original physical defined points comparison] at physicalPaid
  let pointValue := Primitive.pointValue primitive.2 prepared
    ⟨((circle 1).point endpoint).re, ((circle 1).point endpoint).im⟩
  let endpointError := pointValue - actual.2.sample stage
  let wordError := pointValue + (comparison.traversal.crossings : Canonical) * prepared.cache.sample -
    geometric.sample stage
  change Norm.Basic.normSq endpointError ≤ quarterRadius
    (4 * ((radial - 0) ^ 2 *
      (canonical.programs entry).errorScale + prefixProgram.errorScale)) stage at endpointPaid
  change Norm.Basic.normSq wordError ≤ quarterRadius
    (quarterScale canonical matrices programs (fun index => (occurrences index).1)) stage at physicalPaid
  have paid := (Norm.Bounds.normSq_sub_le_two wordError endpointError).trans
    (Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct physicalPaid endpointPaid)
      (by decide : (0 : Rational) ≤ 2))
  have same : actual.2.sample stage + (comparison.traversal.crossings : Canonical) *
      periodFold.2.sample stage - geometric.sample stage = wordError - endpointError := by
    rewrite [periodSample]
    dsimp only [wordError, endpointError]
    ring1
  exact (congrArg Norm.Basic.normSq same).trans_le (paid.trans_eq (by
    rewrite [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]
    generalize (1 / 4 : Rational) ^ stage = decay
    ring1))

/-- Adopt the finite circle word and endpoint-period observations through genuine geometry and source payments.

All original head and whole observations and the supplied radial endpoint
coordinate remain runtime caches. Its readback binds the original endpoint
prefix without reconstructing the coordinate. The actual
geometric scan supplies the signed period coefficient. Independent source
admissions, finite nonlinear pullbacks and the original endpoint primitive
derive operational equivalence; no output, integral or carry identity is a
premise, and no curve, stage or program factory is invoked by this adopter.
-/
def endpoint_output_equivalent {count : Nat} (endpoint : Rational)
    (canonical : Diamond.Source 1)
    (period : CertifiedProgram.Program Diamond.Source.periodOperations)
    (period_original : period = canonical.periodProgram)
    (items : List (Quadrant × Partition.Interval)) (original : items = Parameter.quadrantIntervals endpoint)
    (occurrences : Fin count → Quadrant × Partition.Interval) (inventory : items = List.ofFn occurrences)
    (matrices : Fin count → Matrix2 Rational)
    (matrices_original : ∀ index, matrices index = Homography.Parameter.restrict
      (Parameter.quadrantMatrix (occurrences index).1) (occurrences index).2.start (occurrences index).2.finish)
    (partials : ∀ index, Prepared (circle 1) (occurrences index).2.start (occurrences index).2.finish)
    (programs : Fin count → RefinementProgram)
    (admitted : ∀ index, (programs index).Admits ((partials index).turningCoefficient 1))
    (geometric : Geometric.GeometricApproximation)
    (geometric_original : geometric = RefinementProgram.geometricSum (List.ofFn programs))
    {curve : RationalCurve} (physical : Prepared curve 0 1)
    (defined : ∀ time, 0 ≤ time → time ≤ 1 → curve.denominatorAt time ≠ 0)
    (points : ∀ time, 0 ≤ time → time ≤ 1 → curve.point time = (circle 1).point (endpoint * (time - 0)))
    (comparison : Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison physical.edge (1 : Rational))
    (entry : Quadrant) (inside : Parameter.quadrantDomain entry endpoint)
    (radial : Rational) (radial_original : radial = Parameter.quadrantValue entry endpoint)
    (initialPreparation : Prepared (canonical.curves entry) 0 radial)
    (prefixProgram : RefinementProgram)
    (prefixAdmitted : prefixProgram.Admits (initialPreparation.turningCoefficient 1))
    (raw periodFold actual : CoherentNamed × Geometric.GeometricApproximation)
    (raw_original : raw.2 = RefinementProgram.geometricSum
      ((Endpoint.occurrences entry).map (Endpoint.program canonical prefixProgram)))
    (period_original_fold : periodFold.2 = RefinementProgram.geometricSum canonical.word)
    (actual_original : actual = Endpoint.ofFolds entry radial raw periodFold)
    (headOutputs : Fin count → CoherentNamed)
    (heads_original : ∀ index, headOutputs index = (programs index).output)
    (sourceOutput : CoherentNamed)
    (sourceOutput_original : sourceOutput = RefinementProgram.outputSum (List.ofFn programs))
    (quarterOutputs : VectorData CoherentNamed 4)
    (quarters_original : ∀ position, quarterOutputs position = (canonical.programs position).output)
    (prefixOutput : CoherentNamed) (prefixOutput_original : prefixOutput = prefixProgram.output)
    (rawOutput_original : raw.1 = RefinementProgram.outputSum
      ((Endpoint.occurrences entry).map (Endpoint.program canonical prefixProgram)))
    (periodOutput_original : periodFold.1 = RefinementProgram.outputSum canonical.word)
    (result : CoherentNamed × Geometric.GeometricApproximation)
    (resultOutput_original : result.1 = CoherentNamed.add actual.1
      (CoherentNamed.mul (CoherentNamed.Coherence.exact (comparison.traversal.crossings : Canonical)) periodFold.1))
    (resultGeometric_original : result.2 = actual.2.add
      ((Geometric.GeometricApproximation.exact (comparison.traversal.crossings : Canonical)).mul periodFold.2)) :
    Equivalence.NamedEquivalent sourceOutput.name result.1.name := by
  let factor : Canonical := (comparison.traversal.crossings : Canonical)
  let exact := Geometric.GeometricApproximation.exact factor
  let product := exact.mul periodFold.2
  let scale := 2 * (quarterScale canonical matrices programs (fun index => (occurrences index).1) +
    4 * ((radial - 0) ^ 2 *
      (canonical.programs entry).errorScale + prefixProgram.errorScale))
  have paid (stage : Nat) : Norm.Basic.normSq (result.2.sample stage - geometric.sample stage) ≤
      quarterRadius scale stage := by
    rewrite [resultGeometric_original]
    exact endpoint_samples_le endpoint canonical period period_original items original occurrences inventory
      matrices matrices_original partials programs admitted geometric geometric_original physical defined points
      comparison entry inside radial radial_original initialPreparation prefixProgram prefixAdmitted
        raw periodFold actual raw_original
      period_original_fold actual_original stage
  have nonnegative : 0 ≤ scale := by
    have actual := (Norm.Basic.normSq_nonneg (result.2.sample 0 - geometric.sample 0)).trans (paid 0)
    rewrite [quarterRadius_eq_mul_pow] at actual
    exact actual.trans_eq (by ring1)
  let source := RefinementProgram.outputSum_equivalent_geometricSum_ofObservations
    programs headOutputs heads_original (List.ofFn (fun index => index)) sourceOutput geometric
    (sourceOutput_original.trans (congrArg RefinementProgram.outputSum map_ofFn.symm))
    (geometric_original.trans (congrArg RefinementProgram.geometricSum map_ofFn.symm))
  let canonicalSource := RefinementProgram.outputSum_equivalent_geometricSum_ofObservations
    canonical.programs quarterOutputs quarters_original [0, 1, 2, 3] periodFold.1 periodFold.2
    periodOutput_original period_original_fold
  let endpoint := Endpoint.equivalent entry radial raw periodFold actual
    actual_original (Endpoint.folds_equivalent canonical entry prefixProgram quarterOutputs prefixOutput
      quarters_original prefixOutput_original raw rawOutput_original raw_original) canonicalSource
  let multiplication := Named.ScaledInverseCertificate.coherentMul_equivalent_geometricMul
    (CoherentNamed.Coherence.exact factor) periodFold.1 exact periodFold.2
    (geometricExact_equivalent_exact factor).symm canonicalSource
  let operation := coherentAdd_equivalent_geometricAdd actual.1
    (CoherentNamed.mul (CoherentNamed.Coherence.exact factor) periodFold.1) actual.2 product endpoint multiplication
  have resultOperation : Equivalence.NamedEquivalent result.1.name (Named.geometricNamed result.2).name := by
    rewrite [resultOutput_original, resultGeometric_original]
    exact operation
  let compared := Program.Comparison.geometricNamed_equivalent_of_samples_close
    result.2 geometric scale nonnegative paid
  exact source.trans (compared.symm.trans resultOperation.symm)

/-- The independent signed circle source has its actual canonical endpoint potential and scanned period meaning.

The supplied physical quarter inventory joins the two already-derived
finite comparisons. Both source constructions, every original preparation
and scan, all head observations and both whole folds remain retained.
True coefficient admissions derive the result for arbitrary rational signed
endpoints, including the stationary case, without a desired source identity.
-/
def affine_endpoint_output_equivalent {count : Nat} (endpoint : Rational)
    (canonical : Diamond.Source 1)
    (period : CertifiedProgram.Program Diamond.Source.periodOperations)
    (period_original : period = canonical.periodProgram)
    (items : List (Quadrant × Partition.Interval)) (original : items = Parameter.quadrantIntervals endpoint)
    (occurrences : Fin count → Quadrant × Partition.Interval) (inventory : items = List.ofFn occurrences)
    (matrices : Fin count → Matrix2 Rational)
    (matrices_original : ∀ index, matrices index = Homography.Parameter.restrict
      (Parameter.quadrantMatrix (occurrences index).1) (occurrences index).2.start (occurrences index).2.finish)
    (partials : ∀ index, Prepared (circle 1) (occurrences index).2.start (occurrences index).2.finish)
    (programs : Fin count → RefinementProgram)
    (admitted : ∀ index, (programs index).Admits ((partials index).turningCoefficient 1))
    (geometric : Geometric.GeometricApproximation)
    (geometric_original : geometric = RefinementProgram.geometricSum (List.ofFn programs))
    {curve : RationalCurve} (physical : Prepared curve 0 1)
    (defined : ∀ time, 0 ≤ time → time ≤ 1 → curve.denominatorAt time ≠ 0)
    (points : ∀ time, 0 ≤ time → time ≤ 1 → curve.point time = (circle 1).point (endpoint * (time - 0)))
    (comparison : Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison physical.edge (1 : Rational))
    (entry : Quadrant) (inside : Parameter.quadrantDomain entry endpoint)
    (radial : Rational) (radial_original : radial = Parameter.quadrantValue entry endpoint)
    (initialPreparation : Prepared (canonical.curves entry) 0 radial)
    (prefixProgram : RefinementProgram)
    (prefixAdmitted : prefixProgram.Admits (initialPreparation.turningCoefficient 1))
    (raw periodFold actual : CoherentNamed × Geometric.GeometricApproximation)
    (raw_original : raw.2 = RefinementProgram.geometricSum
      ((Endpoint.occurrences entry).map (Endpoint.program canonical prefixProgram)))
    (period_original_fold : periodFold.2 = RefinementProgram.geometricSum canonical.word)
    (actual_original : actual = Endpoint.ofFolds entry radial raw periodFold)
    (headOutputs : Fin count → CoherentNamed)
    (heads_original : ∀ index, headOutputs index = (programs index).output)
    (sourceOutput : CoherentNamed)
    (sourceOutput_original : sourceOutput = RefinementProgram.outputSum (List.ofFn programs))
    (quarterOutputs : VectorData CoherentNamed 4)
    (quarters_original : ∀ position, quarterOutputs position = (canonical.programs position).output)
    (prefixOutput : CoherentNamed) (prefixOutput_original : prefixOutput = prefixProgram.output)
    (rawOutput_original : raw.1 = RefinementProgram.outputSum
      ((Endpoint.occurrences entry).map (Endpoint.program canonical prefixProgram)))
    (periodOutput_original : periodFold.1 = RefinementProgram.outputSum canonical.word)
    (result : CoherentNamed × Geometric.GeometricApproximation)
    (resultOutput_original : result.1 = CoherentNamed.add actual.1
      (CoherentNamed.mul (CoherentNamed.Coherence.exact (comparison.traversal.crossings : Canonical)) periodFold.1))
    (resultGeometric_original : result.2 = actual.2.add
      ((Geometric.GeometricApproximation.exact (comparison.traversal.crossings : Canonical)).mul periodFold.2))
    (wholeSource : RefinementProgram.AffineSource kernel (⟨0, endpoint⟩ : Partition.Interval)
      1 (1 + endpoint ^ 2) (4 * endpoint ^ 2))
    (windows : List Partition.Interval) (windows_original : windows = Parameter.quadrantWindows endpoint items)
    (wholeOutput : CoherentNamed) (wholeOutput_original : wholeOutput = wholeSource.program.output)
    (wholeGeometric : Geometric.GeometricApproximation)
    (wholeGeometric_original : wholeGeometric = wholeSource.program.geometric) :
    Equivalence.NamedEquivalent wholeOutput.name result.1.name :=
  (quadrant_output_equivalent endpoint wholeSource items original occurrences inventory windows windows_original
    partials programs admitted headOutputs heads_original wholeOutput sourceOutput wholeOutput_original
    sourceOutput_original wholeGeometric geometric wholeGeometric_original geometric_original).trans
      (endpoint_output_equivalent endpoint canonical period period_original items original occurrences inventory
        matrices matrices_original partials programs admitted geometric geometric_original physical defined points
        comparison entry inside radial radial_original initialPreparation prefixProgram prefixAdmitted
        raw periodFold actual raw_original
        period_original_fold actual_original headOutputs heads_original sourceOutput sourceOutput_original
        quarterOutputs quarters_original prefixOutput prefixOutput_original rawOutput_original periodOutput_original
        result resultOutput_original resultGeometric_original)

open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Rational.Plane.Turn (Direction)
open Purelib.Geometry.Plane (Point)

/-- The quadratic coordinates of the original unit-circle point exclude zero. -/
private theorem endpoint_pair_nonzero (endpoint : Rational) :
    (⟨((circle 1).point endpoint).re, ((circle 1).point endpoint).im⟩ : Pair Rational 1) ≠ 0 := by
  intro vanished
  have coordinateZero := congrArg (fun point : Pair Rational 1 => (⟨point.re, point.im⟩ : Point Rational)) vanished
  exact Parameter.quadrant_point_nonzero endpoint coordinateZero

/-- A signed small circle endpoint selects the corresponding actual right-half-plane prefix quadrant. -/
private theorem small_prefix_quadrant (canonical : Diamond.Source 1) (endpoint : Rational)
    (small : endpoint ^ 2 ≤ 1 / 9) (phase : Direction 1)
    (phase_original : phase.value = Direction.normalizedPair
      (⟨((circle 1).point endpoint).re, ((circle 1).point endpoint).im⟩ : Pair Rational 1))
    (endpointPrefix : Endpoint.Prefix canonical phase) :
    endpointPrefix.quadrant = if endpoint < 0 then 3 else 0 := by
  have nonzero := endpoint_pair_nonzero endpoint
  have quadrant := endpointPrefix.quadrant_eq_pair _ nonzero phase_original
  have real : 0 ≤ ((circle 1).point endpoint).re :=
    (by decide : (0 : Rational) ≤ 4 / 5).trans (point_real_lower endpoint small)
  have denominator : 0 < endpoint ^ 2 + 1 :=
    Arithmetic.add_pos_of_nonneg_of_pos_direct (Arithmetic.sq_nonneg_direct endpoint) (by decide)
  by_cases negative : endpoint < 0
  · have imaginary : ¬ 0 ≤ ((circle 1).point endpoint).im := by
      intro nonnegative
      have paid := Arithmetic.mul_nonneg_direct nonnegative denominator.le
      rewrite [(point_coordinates endpoint).2] at paid
      exact (Arithmetic.mul_neg_of_pos_of_neg_direct (by decide : (0 : Rational) < 2) negative).not_ge paid
    rewrite [ite_eq_left negative]
    exact quadrant.trans (by
      simp only [-eq_self, -iff_self, Quadrant.select, dite_eq_left real, dite_eq_right imaginary]
      rfl)
  · have nonnegative : 0 ≤ endpoint := Arithmetic.le_of_not_gt_direct negative
    have imaginary : 0 ≤ ((circle 1).point endpoint).im := by
      apply Arithmetic.le_of_mul_le_mul_right_direct (c := endpoint ^ 2 + 1) _ denominator
      rewrite [Fraction.Field.zero_mul_direct, (point_coordinates endpoint).2]
      exact Arithmetic.mul_nonneg_direct (by decide) nonnegative
    rewrite [ite_eq_right negative]
    exact quadrant.trans (by
      simp only [-eq_self, -iff_self, Quadrant.select, dite_eq_left real, dite_eq_left imaginary]
      rfl)

/-- The actual endpoint chord reads its retained canonical prefix and genuine included-cut period.

The supplied source cell and primitive bank, original endpoint prefix,
positive endpoint weight and admitted chord programme determine the finite
sample estimate. The signed cut is derived from the original circle word;
no scanner, output identity or integer reading is assumed.
-/
theorem chord_endpoint_sample_le (canonical : Diamond.Source 1)
    (period : CertifiedProgram.Program Diamond.Source.periodOperations)
    (period_original : period = canonical.periodProgram)
    {request : CertifiedProgram.Request} (prepared : period.Prepared request)
    (cells : Primitive.Cells)
    (cells_original : ∀ entry, cells entry = canonical.preparedCell period period_original prepared entry)
    (bank : Primitive.Bank cells) (bank_original : ∀ entry, bank.get entry =
      DensePrimitive.ofPolynomial (Cell.Primitive.displacedPolynomial (cells entry)) Cell.Primitive.unitBox)
    (endpoint : Rational) (small : endpoint ^ 2 ≤ 1 / 9) (phase : Direction 1)
    (phase_original : phase.value = Direction.normalizedPair
      (⟨((circle 1).point endpoint).re, ((circle 1).point endpoint).im⟩ : Pair Rational 1))
    (endpointPrefix : Endpoint.Prefix canonical phase) (length : Rational)
    (length_original : length =
      (⟨((circle 1).point endpoint).re, ((circle 1).point endpoint).im⟩ : Pair Rational 1).l1Norm)
    (finish : Canonical) (finish_original : finish = (circle 1).point endpoint)
    (physical : Prepared (Line.segment 1 finish) 0 1)
    (matrix : Matrix2 Rational) (matrix_original : matrix = Homography.Parameter.endpointWeights 1 length)
    (floor tangentBound remainderBound : Rational) (floor_original : floor = min 1 length)
    (tangent_original : tangentBound = matrix.determinant ^ 2 / floor ^ 4)
    (remainder_original : remainderBound = (matrix.determinant * matrix.c) ^ 2 / floor ^ 6)
    (program : RefinementProgram) (admitted : program.Admits (physical.turningCoefficient 1)) :
    Norm.Basic.normSq (Primitive.pointValue bank prepared
        ⟨((circle 1).point endpoint).re, ((circle 1).point endpoint).im⟩ +
      (if endpoint < 0 then (-1 : Canonical) else 0) * prepared.cache.sample -
        (program.model prepared.index).integralSample) ≤
      quarterRadius (4 * ((endpointPrefix.time - Parameter.quadrantValue endpointPrefix.quadrant 0) ^ 2 * tangentBound *
        (canonical.programs endpointPrefix.quadrant).errorScale + program.errorScale)) prepared.index := by
  have nonzero := endpoint_pair_nonzero endpoint
  have lengthPositive : 0 < length := length_original ▸ Pair.l1Norm_pos _ nonzero
  have bounded : -1 ≤ endpoint ∧ endpoint ≤ 1 := by
    have square : endpoint ^ 2 ≤ (1 : Rational) ^ 2 := small.trans (by decide)
    exact ⟨Arithmetic.neg_le_of_sq_le_sq_direct (by decide) square,
      Arithmetic.le_of_sq_le_sq_direct (by decide) square⟩
  have quadrant := small_prefix_quadrant canonical endpoint small phase phase_original endpointPrefix
  have domain : Parameter.quadrantDomain endpointPrefix.quadrant endpoint := by
    rewrite [quadrant]
    by_cases negative : endpoint < 0
    · rewrite [ite_eq_left negative]
      exact ⟨bounded.1, negative.le⟩
    · rewrite [ite_eq_right negative]
      exact ⟨Arithmetic.le_of_not_gt_direct negative, bounded.2⟩
  have initialDomain : Parameter.quadrantDomain endpointPrefix.quadrant 0 := by
    rewrite [quadrant]
    by_cases negative : endpoint < 0
    · rewrite [ite_eq_left negative]
      decide
    · rewrite [ite_eq_right negative]
      decide
  have terminalTime : endpointPrefix.time = Parameter.quadrantValue endpointPrefix.quadrant endpoint :=
    (endpointPrefix.parameter_eq_pair _ nonzero phase_original).trans
      (Parameter.quadrantValue_radial endpointPrefix.quadrant endpoint domain).symm
  have firstPoint : (1 : Canonical) =
      ⟨1 * ((canonical.curves endpointPrefix.quadrant).point
        (Parameter.quadrantValue endpointPrefix.quadrant 0)).re,
      1 * ((canonical.curves endpointPrefix.quadrant).point
        (Parameter.quadrantValue endpointPrefix.quadrant 0)).im⟩ := by
    rewrite [canonical.curves_eq, quadrant]
    by_cases negative : endpoint < 0
    · rewrite [ite_eq_left negative]
      decide
    · rewrite [ite_eq_right negative]
      decide
  have lastPoint := endpointPrefix.point_rescale _ nonzero phase_original length length_original
  have finishPoint := finish_original.trans lastPoint
  have paid := Primitive.weighted_interval_sample_le canonical period prepared cells bank
    endpointPrefix.quadrant (Parameter.quadrantValue endpointPrefix.quadrant 0) endpointPrefix.time 1 length
    1 finish physical matrix floor tangentBound remainderBound program
    period_original cells_original bank_original
    (Parameter.quadrantValue_inside endpointPrefix.quadrant 0 initialDomain) endpointPrefix.bounds
    firstPoint finishPoint matrix_original (by decide) lengthPositive
    floor_original tangent_original remainder_original admitted
  have sum : primitiveSum bank (Parameter.quadrantIntervals endpoint) =
      (bank.get endpointPrefix.quadrant).value.eval (⟨endpointPrefix.time, 0⟩ : Canonical) -
        (bank.get endpointPrefix.quadrant).value.eval
          (⟨Parameter.quadrantValue endpointPrefix.quadrant 0, 0⟩ : Canonical) := by
    rewrite [terminalTime, quadrant]
    by_cases negative : endpoint < 0
    · have notNonnegative : ¬ 0 ≤ endpoint := negative.not_ge
      rewrite [ite_eq_left negative, Parameter.quadrantIntervals, ite_eq_right notNonnegative, ite_eq_left bounded.1]
      change (_ - _) + 0 = _ - _
      ring1
    · rewrite [ite_eq_right negative, Parameter.quadrantIntervals,
        ite_eq_left (Arithmetic.le_of_not_gt_direct negative), ite_eq_left bounded.2]
      change (_ - _) + 0 = _ - _
      ring1
  rewrite [← sum, primitiveSum_eq canonical period period_original prepared cells cells_original
    bank bank_original endpoint (Parameter.quadrantIntervals endpoint) rfl] at paid
  exact paid

end Purelib.RationalFunctions.Curve.Canonical.Circle.Source
