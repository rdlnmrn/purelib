module

public import Purelib.Geometry.Rational.Polygon.Vertical.Chart.Square.Green
import Purelib.Geometry.Rational.Polygon.Vertical.Chart.Square.Side.Occurrences
public import Purelib.Geometry.Rational.Polygon.Vertical.Chart.Square.PeriodBoundary
public import Purelib.Geometry.Plane.Metric.Curvature.Constant
import Purelib.Geometry.Rational.Polygon.Vertical.Chart.Square.Side.Tagged
import Purelib.Geometry.Plane.RationalForm.Green.Directed
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Mesh
import Purelib.Data.List.Rat.Linear
import Purelib.Data.List.Rat.Sum
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Fold
import Purelib.Data.List.Flatten
import Purelib.Geometry.Triangles.Crossing.Chain
import Purelib.Data.List.Map
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Field
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Polynomial.Multivariate.Sparse.Constant
import Purelib.Tactic.Ring

/-! # The rational-period Green estimate on the original square cover of a polygonal region -/

public section

namespace Purelib.Geometry.Rational.Polygon.Vertical.Triangles.Surface

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.List
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List.Rat.Linear
open Purelib.Data.List.Rat (sum_sub_le)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Point (RationalMap environment)
open Purelib.Geometry.Plane.Metric (Field Connection Curvature)
open Purelib.Geometry.Plane.Metric.Connection.Geodesic (weightedConnectionCoefficient)
open Purelib.Geometry.Plane.Metric.Curvature.Expressions.Density
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)
open Purelib.Geometry.Triangles
open Purelib.Geometry.Triangles.Crossing
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.Integration.Partition renaming Interval → Cell
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

variable {loops : List (List (Point Rational))} {saved : Prepared loops} {triangles : Triangles saved}
variable {surface : triangles.Surface} {metric : Field} {partials : Field.Expressions metric}
variable {connection : Connection.Expressions metric partials}

/-- The original directed square-side coefficient of one actual auxiliary period slice. -/
private def sliceCoefficient
    (charts : (cell : SquareCell triangles) → RationalMap.Expressions (surface.squareMap cell))
    (original : Curvature.Expressions connection) (tag : Rational) (side : SquareSide triangles)
    (time : Rational) : Rational :=
  (Box.unit.sideCoefficient (Period.pulledForms (charts side.1) original tag) side.2 time).re

/-- A single actual physical connection slice on each displayed original exterior side. -/
private def exteriorSlice
    (charts : (cell : SquareCell triangles) → RationalMap.Expressions (surface.squareMap cell))
    (original : Curvature.Expressions connection) (clock : QuarterPeriod.Quadrature) (tag : Rational) : Rational :=
  (surface.squareExterior.flatten.map (fun side =>
    Cell.taggedReading clock.cells (sliceCoefficient charts original tag side))).sum

/-- The exact original signed endpoint differences of the same paired slice on the original square seams. -/
private def seamSlice
    (charts : (cell : SquareCell triangles) → RationalMap.Expressions (surface.squareMap cell))
    (original : Curvature.Expressions connection) (tag : Rational) : Rational :=
  (surface.squareSeamPairs.map (fun pair =>
    sliceCoefficient charts original tag pair.1 0 - sliceCoefficient charts original tag pair.1 1)).sum

/-- The actual physical exterior connection sums the unchanged square side clocks in the original boundary order. -/
@[noinline] def squareExteriorConnection
    (charts : (cell : SquareCell triangles) → RationalMap.Expressions (surface.squareMap cell))
    (original : Curvature.Expressions connection) (grid clock : QuarterPeriod.Quadrature) : Rational :=
  Cell.taggedReading grid.cells (exteriorSlice charts original clock)

/-- The unscaled original seam correction uses the same original auxiliary period average and signed endpoints. -/
@[noinline] def squareSeamCorrection
    (charts : (cell : SquareCell triangles) → RationalMap.Expressions (surface.squareMap cell))
    (original : Curvature.Expressions connection) (grid : QuarterPeriod.Quadrature) : Rational :=
  Cell.taggedReading grid.cells (seamSlice charts original)

/-- Sum the original signed physical curvature density through each actual generated chart and native mesh. -/
@[expose, noinline] def squareCurvature
    (charts : (cell : SquareCell triangles) → RationalMap.Expressions (surface.squareMap cell))
    (original : Curvature.Expressions connection) (grid clock : QuarterPeriod.Quadrature) : Rational :=
  let mesh := Mesh.uniform Box.unit clock.depth
  ((squareCells triangles).map (fun cell => mesh.reading (Period.mappedCurvature (charts cell) original grid))).sum

/-- Read each original square's paid local Green error in the original retained cell order. -/
@[noinline] def squareGreenBound
    (charts : (cell : SquareCell triangles) → RationalMap.Expressions (surface.squareMap cell))
    (original : Curvature.Expressions connection)
    (admission : ∀ cell, metric.Admission (surface.squareImage cell))
    (grid clock : QuarterPeriod.Quadrature) : Rational :=
  ((squareCells triangles).map fun cell =>
    (surface.squareGreen cell (charts cell) original (admission cell) grid clock).val).sum

/-- The original Green fold separates the auxiliary and native rates on its exact indexed cells. -/
theorem squareGreenBound_rate_eq
    (charts : (cell : SquareCell triangles) → RationalMap.Expressions (surface.squareMap cell))
    (original : Curvature.Expressions connection)
    (admission : ∀ cell, metric.Admission (surface.squareImage cell))
    (grid clock : QuarterPeriod.Quadrature) :
    let rates := fun cell => surface.squareGreenRates cell (charts cell) original (admission cell)
    squareGreenBound charts original admission grid clock =
      ((squareCells triangles).map fun cell => (rates cell).periodRate).sum * (1 / 2 : Rational) ^ grid.depth +
      ((squareCells triangles).map fun cell => (rates cell).nativeRate grid).sum *
        (1 / 2 : Rational) ^ clock.depth := by
  let rates := fun cell => surface.squareGreenRates cell (charts cell) original (admission cell)
  let periodWidth := (1 / 2 : Rational) ^ grid.depth
  let nativeWidth := (1 / 2 : Rational) ^ clock.depth
  let cells := squareCells triangles
  have localRate (cell : SquareCell triangles) (_ : cell ∈ cells) :
      (surface.squareGreen cell (charts cell) original (admission cell) grid clock).val =
        (rates cell).periodRate * periodWidth + (rates cell).nativeRate grid * nativeWidth :=
    surface.squareGreen_rate_eq cell (charts cell) original (admission cell) grid clock
  change ((cells.map fun cell => (surface.squareGreen cell (charts cell) original
    (admission cell) grid clock).val).sum) = _
  exact (sum_congr _ _ cells localRate).trans
    ((sum_add _ _ cells).trans (congrArg₂ (· + ·)
      (sum_mul_right (fun cell => (rates cell).periodRate) periodWidth cells)
      (sum_mul_right (fun cell => (rates cell).nativeRate grid) nativeWidth cells)))

/-- Fold the same finite original tagged intervals before or after the same displayed side occurrences. -/
private theorem tagged_sum {Item : Type} (cells : List Cell) (items : List Item) (read : Item → Rational → Rational) :
    (items.map (fun item => Cell.taggedReading cells (read item))).sum =
      Cell.taggedReading cells (fun time => (items.map (fun item => read item time)).sum) := by
  let term (item : Item) (interval : Cell) := interval.signedLength * read item interval.start
  change (items.map (fun item => (cells.map (term item)).sum)).sum = _
  rw [sum_swap]
  unfold Cell.taggedReading
  apply sum_congr
  intro interval _
  change _ = interval.signedLength * (items.map (fun item => read item interval.start)).sum
  calc
    _ = (items.map (fun item => read item interval.start * interval.signedLength)).sum := by
      apply sum_congr
      intro item _
      exact Fraction.Field.mul_comm _ _
    _ = _ := (sum_mul_right _ _ _).trans (Fraction.Field.mul_comm _ _)

/-- Combine two original tagged sums with a constant on the second one. -/
private theorem tagged_add_mul (cells : List Cell) (first last : Rational → Rational) (scale : Rational) :
    Cell.taggedReading cells (fun time => first time + last time * scale) =
      Cell.taggedReading cells first + Cell.taggedReading cells last * scale := by
  unfold Cell.taggedReading
  rw [← sum_mul_right, ← sum_add]
  apply sum_congr
  intro interval _
  ring1

/-- Sum one actual signed native connection slice over all the original generated squares. -/
private theorem slice_reading_eq
    (charts : (cell : SquareCell triangles) → RationalMap.Expressions (surface.squareMap cell))
    (original : Curvature.Expressions connection)
    (admission : ∀ cell, metric.Admission (surface.squareImage cell))
    (clock : QuarterPeriod.Quadrature) (tag : Rational) :
    ((squareCells triangles).map (fun cell =>
      RationalForm.Green.directedReading Box.unit (Period.pulledForms (charts cell) original tag) clock.cells)).sum =
      exteriorSlice charts original clock tag + seamSlice charts original tag * (1 / 2 : Rational) ^ clock.depth := by
  let pairs := surface.squareSeamPairs
  let read (side : SquareSide triangles) := Cell.taggedReading clock.cells
    (sliceCoefficient charts original tag side)
  let endpoint (pair : SquareSide triangles × SquareSide triangles) :=
    sliceCoefficient charts original tag pair.1 0 - sliceCoefficient charts original tag pair.1 1
  let scale := (1 / 2 : Rational) ^ clock.depth
  have same : ((squareCells triangles).map (fun cell =>
      RationalForm.Green.directedReading Box.unit (Period.pulledForms (charts cell) original tag) clock.cells)).sum =
      ((squareSides triangles).map read).sum := by
    unfold squareSides
    rw [flatMap_sum]
    apply sum_congr
    intro cell _
    unfold RationalForm.Green.directedReading
    rw [Map.map_map, OfFn.Basic.map_ofFn]
    rfl
  have ordered := sum_permutation read surface.squareSide_occurrence_permutation
  rw [same, ordered, Map.map_append, Fold.sum_append Fraction.Field.zero_add Fraction.Field.add_assoc, flatMap_sum]
  change exteriorSlice charts original clock tag +
    (pairs.map (fun pair => read pair.1 + (read pair.2 + 0))).sum = _
  apply congrArg (exteriorSlice charts original clock tag + ·)
  have each (pair : SquareSide triangles × SquareSide triangles) (belongs : pair ∈ pairs) :
      read pair.1 + (read pair.2 + 0) = endpoint pair * scale := by
    have matched := surface.squareSeamPairs_mate pair belongs
    have actual := (surface.squareMate_reversed pair.1 pair.2 matched).taggedPullback_add_eq
      (charts pair.1.1) (charts pair.2.1) (periodConnection original tag) clock
      (fun time low high => by
        let native := pair.2.nativePoint time
        have inside := pair.2.nativePoint_mem time low high
        have image : surface.squareImage pair.2.1 (pair.2.point surface time) := ⟨native, inside, rfl⟩
        exact periodConnection_defined original tag _ ((admission pair.2.1).admitted _ image))
    change read pair.1 + read pair.2 = scale * endpoint pair at actual
    exact (show read pair.1 + (read pair.2 + 0) = read pair.1 + read pair.2 by ring1).trans
      (actual.trans (Fraction.Field.mul_comm _ _))
  exact (sum_congr _ _ pairs each).trans (sum_mul_right endpoint scale pairs)

/-- All exact native box connections equal the actual exterior connection plus their signed dyadic seam correction. -/
theorem squareConnection_eq
    (charts : (cell : SquareCell triangles) → RationalMap.Expressions (surface.squareMap cell))
    (original : Curvature.Expressions connection)
    (admission : ∀ cell, metric.Admission (surface.squareImage cell))
    (grid clock : QuarterPeriod.Quadrature) :
    ((squareCells triangles).map (fun cell =>
      Period.directedPeriod Box.unit (charts cell) original grid clock.cells)).sum =
      squareExteriorConnection charts original grid clock +
        squareSeamCorrection charts original grid * (1 / 2 : Rational) ^ clock.depth := by
  let read (cell : SquareCell triangles) (tag : Rational) :=
    RationalForm.Green.directedReading Box.unit (Period.pulledForms (charts cell) original tag) clock.cells
  change ((squareCells triangles).map (fun cell => Cell.taggedReading grid.cells (read cell))).sum = _
  rw [tagged_sum]
  have exactSlices := Cell.taggedReading_congr grid.cells
    (first := fun time => ((squareCells triangles).map (fun cell => read cell time)).sum)
    (last := fun time => exteriorSlice charts original clock time +
      seamSlice charts original time * (1 / 2 : Rational) ^ clock.depth)
    (fun interval _ => slice_reading_eq charts original admission clock interval.start)
  exact exactSlices.trans (tagged_add_mul _ _ _ _)

/-- Pay the exact original chart curvature and exterior connection on the original polygon square cover.

Each local error uses the same stated independent auxiliary and spatial
grids. The only extra term is the exact paired endpoint correction in
the common spatial clock. All physical quotient domains are the exact
generated square images.
-/
theorem squareCurvature_add_exterior_le
    (charts : (cell : SquareCell triangles) → RationalMap.Expressions (surface.squareMap cell))
    (original : Curvature.Expressions connection)
    (admission : ∀ cell, metric.Admission (surface.squareImage cell))
    (grid clock : QuarterPeriod.Quadrature) :
    Fraction.abs (squareCurvature charts original grid clock + squareExteriorConnection charts original grid clock) ≤
      squareGreenBound charts original admission grid clock +
        (1 / 2 : Rational) ^ clock.depth * Fraction.abs (squareSeamCorrection charts original grid) := by
  let cells := squareCells triangles
  let mesh := Mesh.uniform Box.unit clock.depth
  let area (cell : SquareCell triangles) := mesh.reading (Period.mappedCurvature (charts cell) original grid)
  let curve (cell : SquareCell triangles) := Period.directedPeriod Box.unit (charts cell) original grid clock.cells
  let paid (cell : SquareCell triangles) :=
    (surface.squareGreen cell (charts cell) original (admission cell) grid clock).val
  let exterior := squareExteriorConnection charts original grid clock
  let seam := squareSeamCorrection charts original grid
  let scale := (1 / 2 : Rational) ^ clock.depth
  have entire := sum_sub_le (fun cell => area cell + curve cell) (fun _ => 0) paid cells
    (fun cell _ => by
      rw [show area cell + curve cell - 0 = area cell + curve cell by ring1]
      exact (surface.squareGreen cell (charts cell) original (admission cell) grid clock).property.2)
  rw [sum_zero, sum_add, show (cells.map area).sum + (cells.map curve).sum - 0 =
    (cells.map area).sum + (cells.map curve).sum by ring1] at entire
  have exactSides : (cells.map curve).sum = exterior + seam * scale :=
    squareConnection_eq charts original admission grid clock
  have retained : Fraction.abs ((cells.map area).sum + (cells.map curve).sum) ≤
      squareGreenBound charts original admission grid clock := entire
  change Fraction.abs ((cells.map area).sum + exterior) ≤ _ + scale * Fraction.abs seam
  rw [show (cells.map area).sum + exterior =
    ((cells.map area).sum + (cells.map curve).sum) + -(seam * scale) by rw [exactSides]; ring1]
  refine (abs_add_le_direct _ _).trans ?_
  rw [abs_neg_direct, abs_mul_direct, abs_of_nonnegative (Arithmetic.pow_nonneg_direct (by decide) clock.depth),
    Fraction.Field.mul_comm (Fraction.abs seam) scale]
  exact Arithmetic.add_le_add_direct retained (Basic.le_refl _)

/-- Evaluate the original Gaussian density with the exact scalar Jacobian of the same original square chart. -/
private def curvatureTag (surface : triangles.Surface) (cell : SquareCell triangles)
    (original : Curvature.Expressions connection) (grid : QuarterPeriod.Quadrature) (tag : Canonical) : Rational :=
  let source : Point Rational := ⟨tag.re, tag.im⟩
  let physical := surface.squarePoint cell source
  let normal := BarycentricSquare.normalizer source
  let determinant := signedArea (triangles.faces[cell.1.val]'cell.1.isLt) * (1 / (normal * normal * normal))
  (original.gaussian.eval (environment physical) * determinant) *
    grid.density (metric.determinant.eval (environment physical))

/-- The exact area samples run with the scalar barycentric Jacobian on the original spatial mesh. -/
@[noinline] def readSquareCurvature (surface : triangles.Surface) (original : Curvature.Expressions connection)
    (grid clock : QuarterPeriod.Quadrature) : Rational :=
  if original.gaussian.numerator.terms.isEmpty then 0 else
    let mesh := Mesh.uniform Box.unit clock.depth
    ((squareCells triangles).map fun cell => mesh.reading (curvatureTag surface cell original grid)).sum

/-- Evaluate the same curvature sample using the original numeric metric differential on an admitted square. -/
private def curvatureTagOfAdmission (surface : triangles.Surface) (cell : SquareCell triangles)
    (original : Curvature.Expressions connection) (admission : metric.Admission (surface.squareImage cell))
    (constant : Option (Curvature.ConstantGaussian metric))
    (grid : QuarterPeriod.Quadrature) (tag : Canonical) : Rational :=
  let source : Point Rational := ⟨tag.re, tag.im⟩
  if inside : BarycentricSquare.Domain source then
    let physical := surface.squarePoint cell source
    have member : surface.squareImage cell physical :=
      ⟨source, inside, (surface.squarePoint_eq cell source inside).symm⟩
    let weighted := match constant with
      | some known => (known.val, (metric.formAt physical).determinant)
      | none =>
        let values := Curvature.Values.ofExpressions connection physical (admission.admitted physical member)
        (values.curvature.gaussian, values.data.form.determinant)
    let normal := BarycentricSquare.normalizer source
    let determinant := signedArea (triangles.faces[cell.1.val]'cell.1.isLt) * (1 / (normal * normal * normal))
    (weighted.1 * determinant) * grid.densityFast weighted.2
  else curvatureTag surface cell original grid tag

/-- The numeric differential gives the original Gaussian coefficient at the same original physical point. -/
private theorem curvatureTagOfAdmission_eq (surface : triangles.Surface) (cell : SquareCell triangles)
    (original : Curvature.Expressions connection) (admission : metric.Admission (surface.squareImage cell))
    (constant : Option (Curvature.ConstantGaussian metric))
    (grid : QuarterPeriod.Quadrature) (tag : Canonical) :
    curvatureTagOfAdmission surface cell original admission constant grid tag =
      curvatureTag surface cell original grid tag := by
  dsimp only [curvatureTagOfAdmission]
  split
  · rename_i inside
    let source : Point Rational := ⟨tag.re, tag.im⟩
    let physical := surface.squarePoint cell source
    have member : surface.squareImage cell physical :=
      ⟨source, inside, (surface.squarePoint_eq cell source inside).symm⟩
    have admitted := admission.admitted physical member
    cases constant with
    | some known =>
      dsimp only [curvatureTag]
      rw [grid.densityFast_eq, known.property original physical admitted, ← connection.determinant_eq,
        connection.determinant_eval physical admitted.1]
    | none =>
      let values := Curvature.Values.ofExpressions connection physical admitted
      have exactGaussian := original.gaussian_eval values.curvature
      have exactDeterminant : values.data.form.determinant = metric.determinant.eval (environment physical) := by
        rw [values.data.form_eq, ← connection.determinant_eq, connection.determinant_eval physical admitted.1]
      dsimp only [curvatureTag]
      rw [grid.densityFast_eq, exactGaussian, exactDeterminant]
  · rfl

/-- Reading the identically zero source gives zero on any retained mesh. -/
private theorem zeroMeshReading {box : Box} (mesh : Mesh box) :
    mesh.reading (fun _ => 0) = 0 := by
  induction mesh with
  | leaf tag =>
    change 0 * Box.Content.boxContent _ = 0
    exact Fraction.Field.zero_mul_direct _
  | vertical cut inside left right leftZero rightZero => rw [Mesh.reading, leftZero, rightZero]; ring1
  | horizontal cut inside lower upper lowerZero upperZero => rw [Mesh.reading, lowerZero, upperZero]; ring1

/-- The scalar sample has the same weight as the original symbolic square-chart Jacobian. -/
private theorem curvatureTag_eq (surface : triangles.Surface) (cell : SquareCell triangles)
    (map : RationalMap.Expressions (surface.squareMap cell)) (original : Curvature.Expressions connection)
    (grid : QuarterPeriod.Quadrature) (tag : Canonical) (member : Box.unit.Contains tag) :
    curvatureTag surface cell original grid tag = Period.mappedCurvature map original grid tag := by
  let source : Point Rational := ⟨tag.re, tag.im⟩
  have inside : BarycentricSquare.Domain source := member
  dsimp only [curvatureTag, Period.mappedCurvature]
  rw [surface.squarePoint_eq cell source inside, surface.squareDeterminant_eq cell map source inside,
    BarycentricSquare.determinant _ source inside]
  rfl

/-- Fast curvature readback equals the same literal chart and symbolic Jacobian observations. -/
theorem readSquareCurvature_eq
    (charts : (cell : SquareCell triangles) → RationalMap.Expressions (surface.squareMap cell))
    (original : Curvature.Expressions connection) (grid clock : QuarterPeriod.Quadrature) :
    surface.readSquareCurvature original grid clock = squareCurvature charts original grid clock := by
  unfold readSquareCurvature squareCurvature
  split
  · rename_i zero
    have empty : original.gaussian.numerator.terms = [] := by
      cases shape : original.gaussian.numerator.terms with
      | nil => rfl
      | cons head tail =>
        rw [shape] at zero
        exact False.elim (Bool.false_ne_true zero)
    rw [← sum_zero (squareCells triangles)]
    apply sum_congr
    intro cell _
    rw [← zeroMeshReading (Mesh.uniform Box.unit clock.depth)]
    apply Mesh.reading_congr
    intro tag _
    unfold Period.mappedCurvature RationalFunction.eval Purelib.Polynomial.Multivariate.Sparse.eval
    rw [empty]
    change (0 : Rational) = (0 / _) * _ * _
    rw [Fraction.Field.zero_div_direct, Fraction.Field.zero_mul_direct, Fraction.Field.zero_mul_direct]
  · apply sum_congr
    intro cell _
    apply Mesh.reading_congr
    intro tag member
    exact curvatureTag_eq surface cell (charts cell) original grid tag member

/-- Screen for constant coefficient tables before choosing the original flat-field shortcut. -/
private def constantCoefficientTables (metric : Field) : Bool :=
  let constant (coefficient : RationalFunction 2) : Bool :=
    match coefficient.numerator.constantView, coefficient.denominator.constantView with
    | .exact .., .exact .. => true
    | _, _ => false
  constant metric.xx && constant metric.xy && constant metric.yy

/-- Read the original area mesh with one numeric curvature calculation per admitted tag.

Each tag keeps its original physical point, rational determinant weighting
and scalar square-chart Jacobian.
-/
@[noinline] def readSquareCurvatureOfAdmissions (surface : triangles.Surface)
    (original : Curvature.Expressions connection)
    (admission : ∀ cell, metric.Admission (surface.squareImage cell))
    (constant : Option (Curvature.ConstantGaussian metric))
    (grid clock : QuarterPeriod.Quadrature) : Rational :=
  if constantCoefficientTables metric then surface.readSquareCurvature original grid clock else
    let mesh := Mesh.uniform Box.unit clock.depth
    ((squareCells triangles).map fun cell => mesh.reading (curvatureTagOfAdmission surface cell original
      (admission cell) constant grid)).sum

/-- Reading admitted tags numerically preserves every original term and the exact area sum. -/
theorem readSquareCurvatureOfAdmissions_eq (surface : triangles.Surface) (original : Curvature.Expressions connection)
    (admission : ∀ cell, metric.Admission (surface.squareImage cell))
    (constant : Option (Curvature.ConstantGaussian metric)) (grid clock : QuarterPeriod.Quadrature) :
    surface.readSquareCurvatureOfAdmissions original admission constant grid clock =
      surface.readSquareCurvature original grid clock := by
  unfold readSquareCurvatureOfAdmissions
  split
  · rfl
  · let charts := fun cell => RationalMap.Expressions.ofMap (surface.squareMap cell)
    rw [surface.readSquareCurvature_eq charts original grid clock]
    unfold squareCurvature
    apply sum_congr
    intro cell _
    apply Mesh.reading_congr
    intro tag member
    exact (curvatureTagOfAdmission_eq surface cell original (admission cell) constant grid tag).trans
      (curvatureTag_eq surface cell (charts cell) original grid tag member)

/-- Contract the actual physical original one-form using the compact original side evaluators. -/
private def physicalCoefficient (surface : triangles.Surface) (forms : VectorData (RationalFunction 2) 2)
    (side : SquareSide triangles) (time : Rational) : Rational :=
  RationalForm.value forms (side.physicalPoint surface time) (side.physicalVelocity surface time)

/-- Read the exact exterior connection on both retained clocks with the compact original chart geometry. -/
@[noinline] def readSquareExteriorConnection (surface : triangles.Surface)
    (original : Curvature.Expressions connection) (grid clock : QuarterPeriod.Quadrature) : Rational :=
  Cell.taggedReading grid.cells (fun tag =>
    let forms := periodConnection original tag
    (surface.squareExterior.flatten.map (fun side =>
      Cell.taggedReading clock.cells (physicalCoefficient surface forms side))).sum)

/-- Read the same original paired endpoint correction through the compact original side positions and velocities. -/
@[noinline] def readSquareSeamCorrection (surface : triangles.Surface)
    (original : Curvature.Expressions connection) (grid : QuarterPeriod.Quadrature) : Rational :=
  Cell.taggedReading grid.cells (fun tag =>
    let forms := periodConnection original tag
    (surface.squareSeamPairs.map (fun pair => physicalCoefficient surface forms pair.1 0 -
      physicalCoefficient surface forms pair.1 1)).sum)

/-- Each directly observed side coefficient agrees with the original box pullback at its actual tag. -/
private theorem physicalCoefficient_eq
    (charts : (cell : SquareCell triangles) → RationalMap.Expressions (surface.squareMap cell))
    (original : Curvature.Expressions connection) (admission : ∀ cell, metric.Admission (surface.squareImage cell))
    (tag time : Rational) (side : SquareSide triangles) (low : 0 ≤ time) (high : time ≤ 1) :
    physicalCoefficient surface (periodConnection original tag) side time =
      sliceCoefficient charts original tag side time := by
  let native := side.nativePoint time
  have inside := side.nativePoint_mem time low high
  have image : surface.squareImage side.1 (side.point surface time) := ⟨native, inside, rfl⟩
  have domain := periodConnection_defined original tag _ ((admission side.1).admitted _ image)
  unfold physicalCoefficient sliceCoefficient
  rw [side.physicalPoint_eq surface time low high, side.physicalVelocity_eq surface (charts side.1) time low high]
  exact (side.pullbackCoefficient_eq surface (charts side.1) (periodConnection original tag) time low high domain).symm

/-- A retained scalar factor can be read after each original rational interval contribution. -/
private theorem tagged_mul (cells : List Cell) (read : Rational → Rational) (factor : Rational) :
    Cell.taggedReading cells (fun time => read time * factor) = Cell.taggedReading cells read * factor := by
  unfold Cell.taggedReading
  rw [← sum_mul_right]
  apply sum_congr
  intro cell _
  ring1

/-- Interchange the original two finite directed tag sums. -/
private theorem tagged_swap (first last : List Cell) (read : Rational → Rational → Rational) :
    Cell.taggedReading first (fun x => Cell.taggedReading last (fun y => read x y)) =
      Cell.taggedReading last (fun y => Cell.taggedReading first (fun x => read x y)) := by
  unfold Cell.taggedReading
  let term (x y : Cell) := x.signedLength * y.signedLength * read x.start y.start
  calc
    _ = (first.map fun x => (last.map fun y => term x y).sum).sum := by
      apply sum_congr
      intro x _
      rw [Fraction.Field.mul_comm, ← sum_mul_right]
      apply sum_congr
      intro y _
      dsimp only [term]
      ring1
    _ = (last.map fun y => (first.map fun x => term x y).sum).sum :=
      (sum_swap term first last).symm
    _ = _ := by
      apply sum_congr
      intro y _
      rw [Fraction.Field.mul_comm, ← sum_mul_right]
      apply sum_congr
      intro x _
      dsimp only [term]
      ring1

/-- The retained geodesic connection coefficient is the exact finite average of the original pointwise slices. -/
private theorem jetConnection_eq (original : Curvature.Expressions connection) (side : SquareSide triangles)
    (jets : side.Jets surface) (admission : metric.Admission (surface.squareImage side.1))
    (grid : QuarterPeriod.Quadrature) (time : Rational) (low : 0 ≤ time) (high : time ≤ 1) :
    weightedConnectionCoefficient jets.first connection grid.density time =
      Cell.taggedReading grid.cells
        (fun tag => physicalCoefficient surface (periodConnection original tag) side time) := by
  let point := side.physicalPoint surface time
  let velocity := side.physicalVelocity surface time
  have image : surface.squareImage side.1 point :=
    ⟨side.nativePoint time, side.nativePoint_mem time low high, (side.physicalPoint_eq surface time low high).symm⟩
  unfold weightedConnectionCoefficient
  change grid.density (metric.formAt (Chain.point (jets.curve.point time))).determinant *
    ((connection.along (Chain.point (jets.curve.point time)) (Chain.point (jets.first.tangent time))).c /
      (metric.formAt (Chain.point (jets.curve.point time))).matrix.a) = _
  rw [jets.point time low high, jets.tangent time low high, grid.density_eq_tagged, ← tagged_mul]
  apply Cell.taggedReading_congr
  intro tag _
  exact (periodConnection_value original tag.start point (admission.admitted point image) velocity).symm

/-- The connection in the original numerical boundary terms is exactly the exterior term in the Green fold. -/
theorem SquareBoundaryJets.readConnection_eq (jets : SquareBoundaryJets surface)
    (original : Curvature.Expressions connection) (admission : ∀ cell, metric.Admission (surface.squareImage cell))
    (grid clock : QuarterPeriod.Quadrature) :
    jets.readConnection connection grid clock = surface.readSquareExteriorConnection original grid clock := by
  let read (side : SquareSide triangles) (tag time : Rational) :=
    physicalCoefficient surface (periodConnection original tag) side time
  let observed (side : SquareSide triangles) :=
    Cell.taggedReading clock.cells (fun time => Cell.taggedReading grid.cells (fun tag => read side tag time))
  have viaSides : surface.readSquareExteriorConnection original grid clock =
      (surface.squareExterior.flatten.map observed).sum := by
    unfold readSquareExteriorConnection
    change Cell.taggedReading grid.cells (fun tag =>
      (surface.squareExterior.flatten.map fun side => Cell.taggedReading clock.cells (read side tag)).sum) = _
    rw [← tagged_sum]
    apply sum_congr
    intro side _
    exact tagged_swap grid.cells clock.cells (read side)
  rw [viaSides]
  have sides : surface.squareExterior.flatten = (SquareBoundaryJets.slots surface).flatMap surface.squareExteriorAt :=
    (Flatten.flatMap_eq _ _).symm.trans (Flatten.flatMap_assoc_direct _ _ _).symm
  rw [sides, flatMap_sum]
  rw [jets.readConnection_eq_weighted]
  apply sum_congr
  intro slot _
  let corner := surface.exteriorCorner slot
  change _ = observed (SquareSide.firstHalf corner) + (observed (SquareSide.lastHalf corner) + 0)
  rw [show observed (SquareSide.lastHalf corner) + 0 = observed (SquareSide.lastHalf corner) by ring1]
  apply congrArg₂ (· + ·) <;> apply Cell.taggedReading_congr <;> intro tag member
  · have inside := (clock.contained member).1
    exact jetConnection_eq original _ (jets.first.get slot) (admission _) grid tag.start inside.1 inside.2
  · have inside := (clock.contained member).1
    exact jetConnection_eq original _ (jets.last.get slot) (admission _) grid tag.start inside.1 inside.2

/-- Fast exterior readback equals the exact same original pulled coefficients on both retained clocks. -/
theorem readSquareExteriorConnection_eq
    (charts : (cell : SquareCell triangles) → RationalMap.Expressions (surface.squareMap cell))
    (original : Curvature.Expressions connection) (admission : ∀ cell, metric.Admission (surface.squareImage cell))
    (grid clock : QuarterPeriod.Quadrature) :
    surface.readSquareExteriorConnection original grid clock = squareExteriorConnection charts original grid clock := by
  unfold readSquareExteriorConnection squareExteriorConnection
  apply Cell.taggedReading_congr
  intro auxiliary _
  unfold exteriorSlice
  apply sum_congr
  intro side _
  apply Cell.taggedReading_congr
  intro interval member
  have inside := (clock.contained member).1
  exact physicalCoefficient_eq charts original admission auxiliary.start interval.start side inside.1 inside.2

/-- Fast endpoint correction reads the same original paired signed endpoints as the Green comparison. -/
theorem readSquareSeamCorrection_eq
    (charts : (cell : SquareCell triangles) → RationalMap.Expressions (surface.squareMap cell))
    (original : Curvature.Expressions connection) (admission : ∀ cell, metric.Admission (surface.squareImage cell))
    (grid : QuarterPeriod.Quadrature) :
    surface.readSquareSeamCorrection original grid = squareSeamCorrection charts original grid := by
  unfold readSquareSeamCorrection squareSeamCorrection
  apply Cell.taggedReading_congr
  intro auxiliary _
  unfold seamSlice
  apply sum_congr
  intro pair _
  exact congrArg₂ (· - ·)
    (physicalCoefficient_eq charts original admission auxiliary.start 0 pair.1 (by decide) (by decide))
    (physicalCoefficient_eq charts original admission auxiliary.start 1 pair.1 (by decide) (by decide))

/-- The compact original finite observations satisfy the same paid Green bound. -/
theorem readSquareCurvature_add_exterior_le
    (charts : (cell : SquareCell triangles) → RationalMap.Expressions (surface.squareMap cell))
    (original : Curvature.Expressions connection) (admission : ∀ cell, metric.Admission (surface.squareImage cell))
    (grid clock : QuarterPeriod.Quadrature) :
    Fraction.abs (surface.readSquareCurvature original grid clock +
      surface.readSquareExteriorConnection original grid clock) ≤
      squareGreenBound charts original admission grid clock +
        (1 / 2 : Rational) ^ clock.depth * Fraction.abs (surface.readSquareSeamCorrection original grid) := by
  rw [readSquareCurvature_eq charts original grid clock, readSquareExteriorConnection_eq charts original admission,
    readSquareSeamCorrection_eq charts original admission]
  exact squareCurvature_add_exterior_le charts original admission grid clock

end Purelib.Geometry.Rational.Polygon.Vertical.Triangles.Surface

end
