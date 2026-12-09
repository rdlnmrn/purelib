module

public import Purelib.Geometry.Plane.Metric.Curvature.Area.Bank
public import Purelib.Polynomial.Multivariate.Rational.Integral.Subdivision
public import Purelib.Algebra.FiniteSum.Rational.Squares
public import Purelib.Data.Gaussian.Norm.Sum.Basic
public import Purelib.Integration.CertifiedProgram.Process
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.List.Membership
import Purelib.Data.Rat.Bounds.Square
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.List.Map
import Purelib.Geometry.Plane.Metric.Curvature.Area.Density
import Purelib.Geometry.Plane.Metric.Curvature.Area.Sample
import Purelib.Geometry.Plane.Metric.Curvature.Area.Refinement
import Purelib.Geometry.Plane.Metric.Curvature.Values
import Purelib.Geometry.Plane.Point.Basic
import Purelib.Integration.Cell.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-!
# Original polynomial moments in retained physical area cells

Exact coefficient moments telescope across the same cached physical child
boxes. Genuine whole-cell signed residuals place those moments in the
weighted original integration-cell enclosures. The retained metric samples,
cut caches and controller ranges remain the original objects.
-/

public section

namespace Purelib.Geometry.Plane.Metric.Curvature.Values.Area

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Geometry.Rectangle.Partition
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Data.Gaussian

variable {metric : Field} {partials : Field.Expressions metric}
    {expressions : Connection.Expressions metric partials}

namespace Sample

/-- A genuinely paid whole-cell discrepancy places the actual moment inside the same original weighted cell bounds.

The polynomial coefficient has the negative curvature orientation. The
original sample supplies its signed reading, weight and cell; no moment,
area or source comparison is assumed. Zero coordinate weights are allowed.
-/
theorem moment_bounds (sample : Sample expressions) (polynomial : Sparse Rational 2) (radius : Rational)
    (radiusNonnegative : 0 ≤ radius)
    (uniform : ∀ abscissa ordinate : Rational,
      sample.box.xLower ≤ abscissa → abscissa ≤ sample.box.xUpper →
      sample.box.yLower ≤ ordinate → ordinate ≤ sample.box.yUpper →
      (polynomial.eval (fun component => if component.val = 0 then abscissa else ordinate) +
        sample.signed) ^ 2 ≤ (radius / 2) ^ 2) :
    -((sample.cell radius radiusNonnegative).upper * sample.weight) ≤
        Sparse.rectangleIntegral sample.box polynomial ∧
      Sparse.rectangleIntegral sample.box polynomial ≤
        -((sample.cell radius radiusNonnegative).lower * sample.weight) := by
  have residual := sample.moment_error_sq_le polynomial ((radius / 2) ^ 2) uniform
  have scalar (weight radius : Rational) :
      4 * (radius / 2) ^ 2 * weight ^ 2 = (radius * weight) ^ 2 := by
    have half : (2 : Rational) * (2 : Rational)⁻¹ = 1 := by decide
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    calc
      _ = (radius * weight) ^ 2 * (2 * (2 : Rational)⁻¹) ^ 2 := by ring1
      _ = _ := by rewrite [half]; ring1
  rewrite [scalar] at residual
  have paid := Arithmetic.mul_nonneg_direct radiusNonnegative sample.weight_nonnegative
  have lower := Arithmetic.neg_le_of_sq_le_sq_direct paid residual
  have upper := Arithmetic.le_of_sq_le_sq_direct paid residual
  rewrite [sample.cell_eq]
  change -((reading sample.values sample.bracket + radius) * sample.weight) ≤ _ ∧
    _ ≤ -((reading sample.values sample.bracket - radius) * sample.weight)
  rewrite [← sample.signed_original]
  constructor
  · have shifted := Arithmetic.add_le_add_right_direct lower (-sample.signed * sample.weight)
    exact (show -((sample.signed + radius) * sample.weight) =
      -(radius * sample.weight) + -sample.signed * sample.weight by ring1).trans_le
      (shifted.trans_eq (by ring1))
  · have shifted := Arithmetic.add_le_add_right_direct upper (-sample.signed * sample.weight)
    exact (show Sparse.rectangleIntegral sample.box polynomial =
      (Sparse.rectangleIntegral sample.box polynomial + sample.signed * sample.weight) +
        -sample.signed * sample.weight by ring1).trans_le (shifted.trans_eq (by ring1))

namespace Children

/-- The exact original cut and child-sample caches partition the same physical rectangle moment in retained order. -/
theorem moment_partition {parent : Sample expressions} (saved : parent.Children)
    (polynomial : Sparse Rational 2) :
    Sparse.rectangleIntegral parent.box polynomial =
      Sparse.rectangleIntegral (saved.get false false).box polynomial +
        Sparse.rectangleIntegral (saved.get true false).box polynomial +
        Sparse.rectangleIntegral (saved.get false true).box polynomial +
        Sparse.rectangleIntegral (saved.get true true).box polynomial := by
  have actual := Sparse.rectangleIntegral_quarters parent.box
    (PreparedBoxPartitions.midpoint parent.box.xLower parent.box.xUpper)
    (PreparedBoxPartitions.midpoint parent.box.yLower parent.box.yUpper)
    (PreparedBoxPartitions.midpoint_between parent.box.x_valid)
    (PreparedBoxPartitions.midpoint_between parent.box.y_valid) polynomial
  rewrite [saved.box_original, saved.box_original, saved.box_original, saved.box_original]
  exact actual

end Children

end Sample

namespace Bank

open Purelib.Integration
open Purelib.Data.List
open Purelib.Algebra.FiniteSum.Rational.Squares (coordinateSum coordinateSum_append)

/-- Whole-cell residual payments sum through the same original ordered samples and supplied moment occurrences. -/
private theorem moment_list_bounds (factor : Rational) (nonnegative : 0 ≤ factor)
    (polynomial : Sparse Rational 2) {samples : List (Sample expressions)} {readings : List Rational}
    (aligned : List.Forall₂ (fun sample reading => reading = Sparse.rectangleIntegral sample.box polynomial)
      samples readings)
    (uniform : ∀ sample ∈ samples, ∀ abscissa ordinate : Rational,
      sample.box.xLower ≤ abscissa → abscissa ≤ sample.box.xUpper →
      sample.box.yLower ≤ ordinate → ordinate ≤ sample.box.yUpper →
      (polynomial.eval (fun component => if component.val = 0 then abscissa else ordinate) + sample.signed) ^ 2 ≤
        ((factor * sample.span) / 2) ^ 2) :
    -upperIntegral (cellsOf factor nonnegative samples) ≤ coordinateSum readings ∧
      coordinateSum readings ≤ -lowerIntegral (cellsOf factor nonnegative samples) := by
  induction aligned with
  | nil =>
      change -(0 : Rational) ≤ 0 ∧ 0 ≤ -0
      decide
  | @cons sample value samples readings original remaining hypothesis =>
      have head := sample.moment_bounds polynomial (factor * sample.span)
        (Arithmetic.mul_nonneg_direct nonnegative sample.span_nonnegative)
        (uniform sample List.mem_cons_self)
      have tail := hypothesis
        (fun candidate member => uniform candidate (List.mem_cons_of_mem sample member))
      cases original
      dsimp only [coordinateSum, cellsOf, upperIntegral, lowerIntegral]
      rewrite [(sample.cell_original _ _).2]
      constructor
      · have sum := Arithmetic.add_le_add_direct head.1 tail.1
        exact (show -(sample.weight *
          (sample.cell (factor * sample.span)
            (Arithmetic.mul_nonneg_direct nonnegative sample.span_nonnegative)).upper +
          upperIntegral (cellsOf factor nonnegative samples)) =
          -((sample.cell (factor * sample.span)
            (Arithmetic.mul_nonneg_direct nonnegative sample.span_nonnegative)).upper * sample.weight) +
            -upperIntegral (cellsOf factor nonnegative samples) by ring1).trans_le sum
      · have sum := Arithmetic.add_le_add_direct head.2 tail.2
        exact sum.trans_eq (by ring1)

/-- Genuine whole-cell payments bound a supplied retained whole moment by the same original bank enclosure.

The two lists retain the actual ordered physical samples and corresponding
moment observations, including repeated occurrences. Their alignment and
whole-fold equation are exact cache provenance; the enclosure follows from
the genuine polynomial residual payments, never from a desired area balance.
-/
theorem moment_bounds (bank : Bank expressions factor nonnegative) (polynomial : Sparse Rational 2)
    (readings : List Rational)
    (aligned : List.Forall₂ (fun sample reading => reading = Sparse.rectangleIntegral sample.box polynomial)
      bank.samples readings) (whole : Rational) (whole_eq : whole = coordinateSum readings)
    (uniform : ∀ sample ∈ bank.samples, ∀ abscissa ordinate : Rational,
      sample.box.xLower ≤ abscissa → abscissa ≤ sample.box.xUpper →
      sample.box.yLower ≤ ordinate → ordinate ≤ sample.box.yUpper →
      (polynomial.eval (fun component => if component.val = 0 then abscissa else ordinate) + sample.signed) ^ 2 ≤
        ((factor * sample.span) / 2) ^ 2) :
    -bank.bound.upper ≤ whole ∧ whole ≤ -bank.bound.lower := by
  have result := moment_list_bounds factor nonnegative polynomial aligned uniform
  rewrite [bank.bound_original, bank.cells_original, whole_eq]
  exact result

namespace Children

/-- The same retained ordered four-child bank partitions the whole original polynomial moment exactly.

Structural recursion follows the actual parent occurrences and saved child
payloads, including repetitions. Only finite coefficient FTC and the original
child-box equations enter; no source, area or refinement balance is supplied.
-/
theorem moment_partition (polynomial : Sparse Rational 2) :
    {parents : List (Sample expressions)} → (saved : Children parents) →
      coordinateSum (parents.map (fun sample => Sparse.rectangleIntegral sample.box polynomial)) =
        coordinateSum (saved.samples.map (fun sample => Sparse.rectangleIntegral sample.box polynomial))
  | [], _ => rfl
  | parent :: _, saved => by
      change Sparse.rectangleIntegral parent.box polynomial +
        coordinateSum ((List.map _ _)) =
        coordinateSum ((saved.1.samples ++ saved.2.samples).map _)
      rewrite [Map.map_append, coordinateSum_append, ← moment_partition polynomial saved.2]
      have head := saved.1.moment_partition polynomial
      dsimp only [Sample.Children.samples]
      simp only [List.map_cons, List.map_nil, coordinateSum]
      exact congrArg (fun value : Rational => value + _) (head.trans (by ring1))

/-- A common original parent span halves on every actual retained child occurrence. -/
theorem span_uniform (span : Rational) : {parents : List (Sample expressions)} →
    (saved : Children parents) → (∀ parent ∈ parents, parent.span = span) →
      saved.All (fun child => child.span = span / 2)
  | [], _, _ => True.intro
  | parent :: _, saved, uniform =>
      ⟨fun xHigh yHigh => (saved.1.span_eq xHigh yHigh).trans
        (congrArg (fun value : Rational => value / 2) (uniform parent List.mem_cons_self)),
        span_uniform span saved.2 (fun sample member => uniform sample (List.mem_cons_of_mem parent member))⟩

end Children

/-- The actual saved next bank preserves the whole polynomial moment on the original physical cells. -/
theorem refine_moment_partition (bank : Bank expressions factor nonnegative)
    (children : Children bank.samples) (paid : children.Paid factor) (polynomial : Sparse Rational 2) :
    coordinateSum (bank.samples.map (fun sample => Sparse.rectangleIntegral sample.box polynomial)) =
      coordinateSum ((refine bank children paid).val.2.samples.map
        (fun sample => Sparse.rectangleIntegral sample.box polynomial)) := by
  rewrite [(refine_original bank children paid).2]
  exact children.moment_partition polynomial

/-- Exact ordered per-sample moment and supplied whole-fold provenance for the same original bank. -/
@[expose] def MomentReadbacks (bank : Bank expressions factor nonnegative)
    (polynomial : Sparse Rational 2) (readings : List Rational) (whole : Rational) : Prop :=
  List.Forall₂ (fun sample reading => reading = Sparse.rectangleIntegral sample.box polynomial)
    bank.samples readings ∧ whole = coordinateSum readings

/-- Genuine whole-cell residuals pay half the original sample radius throughout the actual retained bank. -/
@[expose] def MomentResiduals (bank : Bank expressions factor nonnegative) (polynomial : Sparse Rational 2) : Prop :=
  ∀ sample ∈ bank.samples, ∀ abscissa ordinate : Rational,
    sample.box.xLower ≤ abscissa → abscissa ≤ sample.box.xUpper →
    sample.box.yLower ≤ ordinate → ordinate ≤ sample.box.yUpper →
    (polynomial.eval (fun component => if component.val = 0 then abscissa else ordinate) + sample.signed) ^ 2 ≤
      ((factor * sample.span) / 2) ^ 2

/-- Actual original-cell moment heads and their retained whole coordinate sum.

Only exact provenance is stored. The original bank and polynomial remain
indices; true physical residuals and refinement meaning are derived
separately from the original moment and cell laws.
-/
@[expose] def Moments (bank : Bank expressions factor nonnegative) (polynomial : Sparse Rational 2) : Type :=
  (readings : {values : List Rational // List.Forall₂
    (fun sample value => value = Sparse.rectangleIntegral sample.box polynomial) bank.samples values}) ×
    {whole : Rational // whole = coordinateSum readings.val}

namespace Moments

variable {factor : Rational} {nonnegative : 0 ≤ factor}
    {bank : Bank expressions factor nonnegative} {polynomial : Sparse Rational 2}

/-- Read the same original ordered per-cell moment heads without evaluating them again. -/
@[expose] def readings (saved : Moments bank polynomial) : List Rational := saved.1.val

/-- Read the actual saved whole moment without refolding its heads. -/
@[expose] def whole (saved : Moments bank polynomial) : Rational := saved.2.val

/-- Both saved original observations have their exact ordered moment and whole-fold equations. -/
theorem original (saved : Moments bank polynomial) : MomentReadbacks bank polynomial saved.readings saved.whole :=
  ⟨saved.1.property, saved.2.property⟩

/-- Adopt supplied original moment heads and whole fold through their exact provenance, without factories. -/
def ofReadings (readings : List Rational) (whole : Rational)
    (original : MomentReadbacks bank polynomial readings whole) : Moments bank polynomial :=
  ⟨⟨readings, original.1⟩, ⟨whole, original.2⟩⟩

/-- The adopting constructor retains both actual supplied observation objects literally. -/
theorem ofReadings_original (readings : List Rational) (whole : Rational)
    (original : MomentReadbacks bank polynomial readings whole) :
    (ofReadings readings whole original).readings = readings ∧
      (ofReadings readings whole original).whole = whole := ⟨rfl, rfl⟩

/-- Compute each actual original-cell moment and its whole coordinate sum once, retaining both observations. -/
def build (bank : Bank expressions factor nonnegative) (polynomial : Sparse Rational 2) : Moments bank polynomial :=
  let readings : List Rational := List.map
    (fun sample : Sample expressions => Sparse.rectangleIntegral sample.box polynomial) bank.samples
  let whole := coordinateSum readings
  have aligned : List.Forall₂
      (fun (sample : Sample expressions) (value : Rational) => value = Sparse.rectangleIntegral sample.box polynomial)
      bank.samples readings := by
    change List.Forall₂ (fun (sample : Sample expressions) (value : Rational) =>
      value = Sparse.rectangleIntegral sample.box polynomial) bank.samples
        (List.map (fun sample : Sample expressions => Sparse.rectangleIntegral sample.box polynomial) bank.samples)
    exact Map.forall₂_map
      (fun sample : Sample expressions => Sparse.rectangleIntegral sample.box polynomial) bank.samples
  ofReadings (bank := bank) (polynomial := polynomial) readings whole ⟨aligned, rfl⟩

/-- Exact original per-occurrence alignment identifies the corresponding retained moment list. -/
private theorem aligned_readings (polynomial : Sparse Rational 2)
    {samples : List (Sample expressions)} {values : List Rational}
    (aligned : List.Forall₂ (fun sample value => value = Sparse.rectangleIntegral sample.box polynomial)
      samples values) : values = samples.map (fun sample => Sparse.rectangleIntegral sample.box polynomial) := by
  induction aligned with
  | nil => rfl
  | @cons sample value samples values original remaining hypothesis =>
      rewrite [List.map_cons, original]
      exact congrArg (List.cons _) hypothesis

/-- The actual ordered head provenance identifies the saved list with its original moment map. -/
theorem readings_original (saved : Moments bank polynomial) :
    saved.readings = bank.samples.map (fun sample => Sparse.rectangleIntegral sample.box polynomial) :=
  aligned_readings polynomial saved.original.1

/-- Genuine actual coefficient residuals enclose the same retained whole moment in the original physical bank. -/
theorem bounds (saved : Moments bank polynomial) (residuals : MomentResiduals bank polynomial) :
    -bank.bound.upper ≤ saved.whole ∧ saved.whole ≤ -bank.bound.lower :=
  bank.moment_bounds polynomial saved.readings saved.original.1 saved.whole saved.original.2 residuals

end Moments

/-- Genuine residuals on two actual later frontiers compare their supplied whole polynomial moments.

Both later original frontiers genuinely refine the same saved ancestor. Each
moment is admitted by its own true local residuals and cache provenance; the
comparison follows from that original ancestor's two-sided width, with no
cross-polynomial, area or limiting integral equality as an input.
-/
theorem moment_difference_le (earlier first last : Bank expressions factor nonnegative)
    (firstRefines : IntegrationFrontierRefines first.cells earlier.cells)
    (lastRefines : IntegrationFrontierRefines last.cells earlier.cells)
    (firstPolynomial lastPolynomial : Sparse Rational 2) (firstReadings lastReadings : List Rational)
    (firstAligned : List.Forall₂
      (fun sample reading => reading = Sparse.rectangleIntegral sample.box firstPolynomial)
      first.samples firstReadings)
    (lastAligned : List.Forall₂
      (fun sample reading => reading = Sparse.rectangleIntegral sample.box lastPolynomial)
      last.samples lastReadings)
    (firstWhole lastWhole : Rational)
    (firstWhole_eq : firstWhole = coordinateSum firstReadings)
    (lastWhole_eq : lastWhole = coordinateSum lastReadings)
    (firstUniform : ∀ sample ∈ first.samples, ∀ abscissa ordinate : Rational,
      sample.box.xLower ≤ abscissa → abscissa ≤ sample.box.xUpper →
      sample.box.yLower ≤ ordinate → ordinate ≤ sample.box.yUpper →
      (firstPolynomial.eval (fun component => if component.val = 0 then abscissa else ordinate) +
        sample.signed) ^ 2 ≤ ((factor * sample.span) / 2) ^ 2)
    (lastUniform : ∀ sample ∈ last.samples, ∀ abscissa ordinate : Rational,
      sample.box.xLower ≤ abscissa → abscissa ≤ sample.box.xUpper →
      sample.box.yLower ≤ ordinate → ordinate ≤ sample.box.yUpper →
      (lastPolynomial.eval (fun component => if component.val = 0 then abscissa else ordinate) +
        sample.signed) ^ 2 ≤ ((factor * sample.span) / 2) ^ 2) :
    firstWhole - lastWhole ≤ earlier.bound.width ∧ lastWhole - firstWhole ≤ earlier.bound.width := by
  have firstBounds := first.moment_bounds firstPolynomial firstReadings firstAligned firstWhole
    firstWhole_eq firstUniform
  have lastBounds := last.moment_bounds lastPolynomial lastReadings lastAligned lastWhole
    lastWhole_eq lastUniform
  have negative_bounds (bank : Bank expressions factor nonnegative) (value : Rational)
      (bounds : -bank.bound.upper ≤ value ∧ value ≤ -bank.bound.lower) : bank.bound.Contains (-value) := by
    constructor
    · exact (show bank.bound.lower = -(-bank.bound.lower) by ring1).trans_le
        (Arithmetic.neg_le_neg_direct bounds.2)
    · exact (Arithmetic.neg_le_neg_direct bounds.1).trans_eq (by ring1)
  have pair := Interval.pairwise_difference_le
    ((bound_refines firstRefines).contains (negative_bounds first firstWhole firstBounds))
    ((bound_refines lastRefines).contains (negative_bounds last lastWhole lastBounds))
  exact ⟨(show firstWhole - lastWhole = -lastWhole - -firstWhole by ring1).trans_le pair.2,
    (show lastWhole - firstWhole = -firstWhole - -lastWhole by ring1).trans_le pair.1⟩

end Bank

namespace Sample

/-- An independently retained density reading belongs to this physical cell and has genuine metric/stage payments.

Only original points, curvature values and root brackets enter the existing
variation certificate. The final scalar payment concerns the supplied radius;
no reading-range, weighted-integral or source relation is included.
-/
@[expose] def DensityVariation (sample : Sample expressions) (point : Point Rational)
    (admitted : metric.Admitted point) (values : Values expressions point admitted) {stage : Nat}
    (bracket : Bracket values stage) (radius : Rational) : Prop :=
  sample.box.Contains ⟨point.x, point.y⟩ ∧
    ∃ floor determinantVariation rootRadius curvatureVariation rootBound curvatureBound : Rational,
      Area.Variation (parentScale := sample.stage) sample.values values bracket floor determinantVariation
        rootRadius curvatureVariation rootBound curvatureBound radius

/-- Genuine metric variation and independent bracket payments put the physical density in the original cell. -/
theorem cell_contains_density (sample : Sample expressions) (point : Point Rational)
    (admitted : metric.Admitted point) (values : Values expressions point admitted) {stage : Nat}
    (bracket : Bracket values stage) (radius : Rational) (nonnegative : 0 ≤ radius)
    (variation : sample.DensityVariation point admitted values bracket radius) :
    (sample.cell radius nonnegative).lower ≤ reading values bracket ∧
      reading values bracket ≤ (sample.cell radius nonnegative).upper := by
  obtain ⟨floor, determinantVariation, rootRadius, curvatureVariation, rootBound, curvatureBound,
    a, b, c, d, e, f, g, h, i, j, k, l, m⟩ := variation.2
  rewrite [sample.cell_eq]
  exact cell_contains_of_variation sample.values values sample.bracket bracket sample sample.weight radius floor
    determinantVariation rootRadius curvatureVariation rootBound curvatureBound sample.weight_nonnegative
    nonnegative a b c d e f g h i j k l m

/-- Every independently later bracket stage inherits the original sample's genuine mesh-relative payment. -/
theorem stage_payment (sample : Sample expressions) (allowance : Rational) (nonnegative : 0 ≤ allowance)
    (paid : allowance / ((sample.stage + 1 : Nat) : Rational) ≤ sample.span) {later : Nat}
    (ordered : sample.stage ≤ later) : allowance / ((later + 1 : Nat) : Rational) ≤ sample.span :=
  (Fraction.Order.Field.div_le_div_of_nonneg_left_direct nonnegative
    (Fraction.Cast.Order.natCast_pos_direct (Nat.succ_pos sample.stage))
    (Fraction.Cast.Order.natCast_le_direct (Nat.succ_le_succ ordered))).trans paid

end Sample

namespace Bank

open Purelib.Integration
open Purelib.Data.List

/-- A retained moment and any reading in the same enclosure share its exact width. -/
private theorem Moments.error_sq_le_of_contains {bank : Bank expressions factor nonnegative}
    {polynomial : Sparse Rational 2} (moments : Moments bank polynomial)
    (residuals : MomentResiduals bank polynomial) (whole : Rational)
    (physical : bank.bound.Contains whole) :
    (moments.whole + whole) ^ 2 ≤ bank.bound.width ^ 2 := by
  have actual := moments.bounds residuals
  have negative : bank.bound.Contains (-moments.whole) := by
    constructor
    · exact (show bank.bound.lower = -(-bank.bound.lower) by ring1).trans_le
        (Arithmetic.neg_le_neg_direct actual.2)
    · exact (Arithmetic.neg_le_neg_direct actual.1).trans_eq (by ring1)
  have pair := Interval.pairwise_difference_le negative physical
  have lower : -bank.bound.width ≤ moments.whole + whole :=
    (Arithmetic.neg_le_neg_direct pair.1).trans_eq (by ring1)
  have upper : moments.whole + whole ≤ bank.bound.width :=
    (show moments.whole + whole = whole - -moments.whole by ring1).trans_le pair.2
  exact Bounds.Square.sq_le_sq_of_bounds lower upper

/-- One paid source sample and one finite physical discrepancy bound the original output ball. -/
private theorem Moments.output_error_sq_le {bank : Bank expressions factor nonnegative}
    {polynomial : Sparse Rational 2} (moments : Moments bank polynomial) (whole : Rational)
    (physical : (moments.whole + whole) ^ 2 ≤ bank.bound.width ^ 2)
    {Model : Type} {operations : CertifiedProgram.ModelOperations Model}
    {program : CertifiedProgram.Program operations} {request : CertifiedProgram.Request}
    (prepared : CertifiedProgram.Program.Prepared program request)
    (sample_eq : prepared.cache.sample = ⟨moments.whole, 0⟩)
    (output : CoherentNamed) (original : output = CoherentNamed.ofApproximation program.approximation)
    (state : output.name.process.State) (ball : Enclosure.Ball)
    (ball_eq : ball = output.name.process.ball state) :
    Norm.Basic.normSq (ball.center - ⟨-whole, 0⟩) ≤
      8 * (prepared.radiusSq + ball.radiusSq) + 2 * bank.bound.width ^ 2 := by
  have source := prepared.output_center_le output original state ball ball_eq
  have reverse := (Norm.Bounds.normSq_sub_symm ball.center
    prepared.cache.sample).trans_le source
  have physicalSource : Norm.Basic.normSq
      (prepared.cache.sample - ⟨-whole, 0⟩) ≤ bank.bound.width ^ 2 := by
    rewrite [sample_eq]
    change (moments.whole - -whole) ^ 2 + (0 - 0 : Rational) ^ 2 ≤ _
    exact (show _ = (moments.whole + whole) ^ 2 by ring1).trans_le physical
  have triangle := Norm.Bounds.normSq_sub_le_via ball.center
    prepared.cache.sample (⟨-whole, 0⟩ : Basic.Canonical)
  exact triangle.trans ((Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Arithmetic.add_le_add_direct reverse physicalSource) (by decide : (0 : Rational) ≤ 2)).trans_eq
      (by ring1))

/-- The original saved moment and signed physical whole differ by at most the retained enclosure width.

The signed whole is the original weighted fold of the bank's own samples
and root brackets. Genuine moment residuals give its comparison without
constructing another physical reading or tagged-density family.
-/
theorem Moments.signed_error_sq_le {bank : Bank expressions factor nonnegative}
    {polynomial : Sparse Rational 2} (moments : Moments bank polynomial)
    (residuals : MomentResiduals bank polynomial) :
    (moments.whole + bank.signed) ^ 2 ≤ bank.bound.width ^ 2 :=
  moments.error_sq_le_of_contains residuals bank.signed bank.signed_contains

/-- An original prepared source output is quantitatively tied to the same bank's retained signed whole.

The supplied source sample is the actual saved polynomial moment. The
independent original output ball and physical bank width pay the comparison;
no observation, source cache or completed physical integral is reconstructed.
-/
theorem Moments.output_signed_error_sq_le {bank : Bank expressions factor nonnegative}
    {polynomial : Sparse Rational 2} (moments : Moments bank polynomial)
    (residuals : MomentResiduals bank polynomial)
    {Model : Type} {operations : CertifiedProgram.ModelOperations Model}
    {program : CertifiedProgram.Program operations} {request : CertifiedProgram.Request}
    (prepared : CertifiedProgram.Program.Prepared program request)
    (sample_eq : prepared.cache.sample = ⟨moments.whole, 0⟩)
    (output : CoherentNamed) (original : output = CoherentNamed.ofApproximation program.approximation)
    (state : output.name.process.State) (ball : Enclosure.Ball)
    (ball_eq : ball = output.name.process.ball state) :
    Norm.Basic.normSq (ball.center - ⟨-bank.signed, 0⟩) ≤
      8 * (prepared.radiusSq + ball.radiusSq) + 2 * bank.bound.width ^ 2 :=
  moments.output_error_sq_le bank.signed (moments.signed_error_sq_le residuals)
    prepared sample_eq output original state ball ball_eq

section Density

variable (points : Sample expressions → Point Rational)
    (admitted : ∀ sample, metric.Admitted (points sample))
    (values : ∀ sample, Values expressions (points sample) (admitted sample))
    (stages : Sample expressions → Nat) (brackets : ∀ sample, Bracket (values sample) (stages sample))
    (readings : Sample expressions → Rational)

/-- Actual original density assignments are contained in every corresponding original finite cell occurrence. -/
private theorem density_cells_contain (factor : Rational) (nonnegative : 0 ≤ factor)
    {samples : List (Sample expressions)}
    (readbacks : ∀ sample ∈ samples, readings sample = reading (values sample) (brackets sample))
    (variation : ∀ sample ∈ samples,
      sample.DensityVariation (points sample) (admitted sample) (values sample) (brackets sample)
        (factor * sample.span)) {cell : IntegrationCell (Sample expressions)}
    (member : cell ∈ cellsOf factor nonnegative samples) :
    cell.lower ≤ readings cell.item ∧ readings cell.item ≤ cell.upper := by
  induction samples with
  | nil => nomatch member
  | cons sample rest hypothesis =>
      rcases Membership.mem_cons.mp member with original | remaining
      · cases original
        have actual := sample.cell_contains_density (points sample) (admitted sample) (values sample)
          (brackets sample) (factor * sample.span)
          (Arithmetic.mul_nonneg_direct nonnegative sample.span_nonnegative) (variation sample List.mem_cons_self)
        rewrite [← readbacks sample List.mem_cons_self] at actual
        rewrite [(sample.cell_original _ _).1]
        exact actual
      · exact hypothesis
          (fun current occurs => readbacks current (List.mem_cons_of_mem sample occurs))
          (fun current occurs => variation current (List.mem_cons_of_mem sample occurs)) remaining

/-- The same physical bank encloses a supplied whole tagged-density sum through genuine whole-cell admissions.

Each actual reading uses its own point, original metric/curvature values and
independently retained root bracket. Repeated ordered occurrences and their
cached coordinate weights remain in the original frontier; the supplied
whole equation adopts its actual weighted fold without computing it again.
-/
theorem density_bounds (bank : Bank expressions factor nonnegative)
    (readbacks : ∀ sample ∈ bank.samples, readings sample = reading (values sample) (brackets sample))
    (variation : ∀ sample ∈ bank.samples,
      sample.DensityVariation (points sample) (admitted sample) (values sample) (brackets sample)
        (factor * sample.span)) (whole : Rational) (whole_eq : whole = weightedEvaluation readings bank.cells) :
    bank.bound.Contains whole := by
  rewrite [bank.bound_original, whole_eq]
  apply weightedEvaluation_mem_integralBound readings
  intro cell member
  rewrite [bank.cells_original] at member
  exact density_cells_contain points admitted values stages brackets readings factor nonnegative
    readbacks variation member

/-- True polynomial moments and genuine tagged physical densities share the same finite integration enclosure.

The signed source moment uses the original negative-curvature convention.
Its discrepancy from the negative independently tagged curvature-density sum
is bounded by the square of the same saved physical enclosure width.
-/
theorem Moments.density_error_sq_le {bank : Bank expressions factor nonnegative}
    {polynomial : Sparse Rational 2} (moments : Moments bank polynomial)
    (residuals : MomentResiduals bank polynomial)
    (readbacks : ∀ sample ∈ bank.samples, readings sample = reading (values sample) (brackets sample))
    (variation : ∀ sample ∈ bank.samples,
      sample.DensityVariation (points sample) (admitted sample) (values sample) (brackets sample)
        (factor * sample.span)) (whole : Rational) (whole_eq : whole = weightedEvaluation readings bank.cells) :
    (moments.whole + whole) ^ 2 ≤ bank.bound.width ^ 2 := by
  have physical := bank.density_bounds points admitted values stages brackets readings readbacks variation whole
    whole_eq
  exact moments.error_sq_le_of_contains residuals whole physical

/-- The original canonical output ball is quantitatively tied to the same admitted physical density sum.

The supplied preparation retains its actual source model, whose sample is
this saved signed polynomial moment. Original program coherence pays the
independent output-ball discrepancy; genuine whole-cell curvature and root
admissions pay the physical discrepancy. Every radius and original cache
remains separate, and no completed integral or output relation is assumed.
-/
theorem Moments.output_density_error_sq_le {bank : Bank expressions factor nonnegative}
    {polynomial : Sparse Rational 2} (moments : Moments bank polynomial)
    (residuals : MomentResiduals bank polynomial)
    (readbacks : ∀ sample ∈ bank.samples, readings sample = reading (values sample) (brackets sample))
    (variation : ∀ sample ∈ bank.samples,
      sample.DensityVariation (points sample) (admitted sample) (values sample) (brackets sample)
        (factor * sample.span)) (whole : Rational) (whole_eq : whole = weightedEvaluation readings bank.cells)
    {Model : Type} {operations : CertifiedProgram.ModelOperations Model}
    {program : CertifiedProgram.Program operations} {request : CertifiedProgram.Request}
    (prepared : CertifiedProgram.Program.Prepared program request)
    (sample_eq : prepared.cache.sample = ⟨moments.whole, 0⟩)
    (output : CoherentNamed)
    (original : output = CoherentNamed.ofApproximation
      program.approximation)
    (state : output.name.process.State) (ball : Enclosure.Ball)
    (ball_eq : ball = output.name.process.ball state) :
    Norm.Basic.normSq (ball.center - ⟨-whole, 0⟩) ≤
      8 * (prepared.radiusSq + ball.radiusSq) + 2 * bank.bound.width ^ 2 := by
  exact moments.output_error_sq_le whole
    (moments.density_error_sq_le points admitted values stages brackets readings residuals
      readbacks variation whole whole_eq) prepared sample_eq output original state ball ball_eq

/-- Genuine density assignments on a retained descendant frontier remain in the same ancestor enclosure.

The supplied frontier refinement is the original finite cell-split witness.
Actual density admissions belong to the descendant's same points, metric
values and independent brackets; neither desired containment nor an integral
comparison is an input. Both retained whole bounds and weighted sums are read.
-/
theorem density_bounds_of_refines (ancestor descendant : Bank expressions factor nonnegative)
    (refines : IntegrationFrontierRefines descendant.cells ancestor.cells)
    (readbacks : ∀ sample ∈ descendant.samples, readings sample = reading (values sample) (brackets sample))
    (variation : ∀ sample ∈ descendant.samples,
      sample.DensityVariation (points sample) (admitted sample) (values sample) (brackets sample)
        (factor * sample.span)) (whole : Rational)
    (whole_eq : whole = weightedEvaluation readings descendant.cells) : ancestor.bound.Contains whole :=
  (bound_refines refines).contains (descendant.density_bounds points admitted values stages brackets readings
    readbacks variation whole whole_eq)

/-- The actual ancestor source moment pays every genuinely admitted tagged sum on a retained descendant mesh.

Original finite polynomial FTC places the signed moment in the ancestor's
same enclosure. True descendant-frontier evidence transfers the physical
density sum into that enclosure independently of the descendant model or its
program index, giving a uniform error paid by the ancestor's original width.
-/
theorem Moments.density_error_sq_le_of_refines {ancestor : Bank expressions factor nonnegative}
    {polynomial : Sparse Rational 2} (moments : Moments ancestor polynomial)
    (residuals : MomentResiduals ancestor polynomial) (descendant : Bank expressions factor nonnegative)
    (refines : IntegrationFrontierRefines descendant.cells ancestor.cells)
    (readbacks : ∀ sample ∈ descendant.samples, readings sample = reading (values sample) (brackets sample))
    (variation : ∀ sample ∈ descendant.samples,
      sample.DensityVariation (points sample) (admitted sample) (values sample) (brackets sample)
        (factor * sample.span)) (whole : Rational)
    (whole_eq : whole = weightedEvaluation readings descendant.cells) :
    (moments.whole + whole) ^ 2 ≤ ancestor.bound.width ^ 2 := by
  have physical := density_bounds_of_refines points admitted values stages brackets readings ancestor descendant
    refines readbacks variation whole whole_eq
  have source := moments.bounds residuals
  have negative : ancestor.bound.Contains (-moments.whole) := by
    constructor
    · exact (show ancestor.bound.lower = -(-ancestor.bound.lower) by ring1).trans_le
        (Arithmetic.neg_le_neg_direct source.2)
    · exact (Arithmetic.neg_le_neg_direct source.1).trans_eq (by ring1)
  have pair := Interval.pairwise_difference_le negative physical
  have lower : -ancestor.bound.width ≤ moments.whole + whole :=
    (Arithmetic.neg_le_neg_direct pair.1).trans_eq (by ring1)
  have upper : moments.whole + whole ≤ ancestor.bound.width :=
    (show moments.whole + whole = whole - -moments.whole by ring1).trans_le pair.2
  exact Bounds.Square.sq_le_sq_of_bounds lower upper

/-- The same original canonical output ball uniformly interprets density tags on every certified descendant mesh.

Its actual prepared source sample is the retained ancestor moment. Genuine
whole-cell density admissions and finite frontier refinement pay the physical
term; original program coherence pays the independent retained output ball.
The request, output, start, ball and both original banks remain unchanged.
-/
theorem Moments.output_density_error_sq_le_of_refines {ancestor : Bank expressions factor nonnegative}
    {polynomial : Sparse Rational 2} (moments : Moments ancestor polynomial)
    (residuals : MomentResiduals ancestor polynomial) (descendant : Bank expressions factor nonnegative)
    (refines : IntegrationFrontierRefines descendant.cells ancestor.cells)
    (readbacks : ∀ sample ∈ descendant.samples, readings sample = reading (values sample) (brackets sample))
    (variation : ∀ sample ∈ descendant.samples,
      sample.DensityVariation (points sample) (admitted sample) (values sample) (brackets sample)
        (factor * sample.span)) (whole : Rational)
    (whole_eq : whole = weightedEvaluation readings descendant.cells)
    {Model : Type} {operations : CertifiedProgram.ModelOperations Model}
    {program : CertifiedProgram.Program operations} {request : CertifiedProgram.Request}
    (prepared : CertifiedProgram.Program.Prepared program request)
    (sample_eq : prepared.cache.sample = ⟨moments.whole, 0⟩) (output : CoherentNamed)
    (original : output = CoherentNamed.ofApproximation program.approximation)
    (state : output.name.process.State) (ball : Enclosure.Ball) (ball_eq : ball = output.name.process.ball state) :
    Norm.Basic.normSq (ball.center - ⟨-whole, 0⟩) ≤
      8 * (prepared.radiusSq + ball.radiusSq) + 2 * ancestor.bound.width ^ 2 := by
  have source := prepared.output_center_le output original state ball ball_eq
  have reverse := (Norm.Bounds.normSq_sub_symm ball.center prepared.cache.sample).trans_le source
  have physical := moments.density_error_sq_le_of_refines points admitted values stages brackets readings residuals
    descendant refines readbacks variation whole whole_eq
  have physicalSource : Norm.Basic.normSq (prepared.cache.sample - ⟨-whole, 0⟩) ≤ ancestor.bound.width ^ 2 := by
    rewrite [sample_eq]
    change (moments.whole - -whole) ^ 2 + (0 - 0 : Rational) ^ 2 ≤ _
    exact (show _ = (moments.whole + whole) ^ 2 by ring1).trans_le physical
  have triangle := Norm.Bounds.normSq_sub_le_via ball.center prepared.cache.sample (⟨-whole, 0⟩ : Basic.Canonical)
  exact triangle.trans ((Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Arithmetic.add_le_add_direct reverse physicalSource) (by decide : (0 : Rational) ≤ 2)).trans_eq
      (by ring1))

end Density

end Bank

namespace Bank.Moments

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.FiniteSum.Rational.Squares (coordinateSum)

variable {factor : Rational} {nonnegative : 0 ≤ factor}
    {bank : Bank expressions factor nonnegative} {polynomial : Sparse Rational 2}

/-- Exact Gaussian cell readings retain their real moment alignment and zero imaginary whole sum. -/
private theorem gaussian_readbacks {samples : List (Sample expressions)} {heads : List Canonical}
    (aligned : List.Forall₂ (fun (sample : Sample expressions) (head : Canonical) => head =
      (⟨Sparse.rectangleIntegral sample.box polynomial, 0⟩ : Canonical)) samples heads) :
    List.Forall₂ (fun (sample : Sample expressions) (value : Rational) =>
      value = Sparse.rectangleIntegral sample.box polynomial) samples (heads.map (fun head => head.re)) ∧
      Norm.Sum.Basic.gaussianSum heads = ⟨coordinateSum (heads.map (fun head => head.re)), 0⟩ := by
  induction aligned with
  | nil => exact ⟨List.Forall₂.nil, rfl⟩
  | @cons sample head samples heads original remaining inductionHypothesis =>
      constructor
      · exact List.Forall₂.cons (congrArg (fun value : Canonical => value.re) original) inductionHypothesis.1
      · change head + Norm.Sum.Basic.gaussianSum heads =
          ⟨head.re + coordinateSum (heads.map (fun value => value.re)), 0⟩
        rewrite [original, inductionHypothesis.2]
        apply Basic.ext
        · rfl
        · exact (by decide : (0 : Rational) + 0 = 0)

/-- Adopt actual cached Gaussian cell readings as moments of the same original physical bank.

The per-cell equations come from the original polynomial FTC, with exact
ordered alignment to the retained Samples. Only their real-coordinate list
is materialized; the supplied whole reading contributes its cached real
coordinate. No polynomial moment, source model or whole Gaussian fold is
recomputed, and no physical residual or integral comparison is assumed.
-/
def ofGaussianReadings (heads : List Canonical) (whole : Canonical)
    (aligned : List.Forall₂ (fun (sample : Sample expressions) (head : Canonical) => head =
      (⟨Sparse.rectangleIntegral sample.box polynomial, 0⟩ : Canonical)) bank.samples heads)
    (whole_eq : whole = Norm.Sum.Basic.gaussianSum heads) : Moments bank polynomial :=
  have original := gaussian_readbacks (polynomial := polynomial) aligned
  ofReadings (bank := bank) (polynomial := polynomial) (heads.map (fun head => head.re)) whole.re
    ⟨original.1, congrArg (fun value : Canonical => value.re) (whole_eq.trans original.2)⟩

/-- The Gaussian adopter retains exactly the supplied head coordinates and whole real coordinate. -/
theorem ofGaussianReadings_original (heads : List Canonical) (whole : Canonical)
    (aligned : List.Forall₂ (fun (sample : Sample expressions) (head : Canonical) => head =
      (⟨Sparse.rectangleIntegral sample.box polynomial, 0⟩ : Canonical)) bank.samples heads)
    (whole_eq : whole = Norm.Sum.Basic.gaussianSum heads) :
    let retained : Moments bank polynomial := ofGaussianReadings
      (metric := metric) (partials := partials) (expressions := expressions)
      (factor := factor) (nonnegative := nonnegative) (bank := bank) (polynomial := polynomial)
      heads whole aligned whole_eq
    retained.readings = heads.map (fun head => head.re) ∧ retained.whole = whole.re := ⟨rfl, rfl⟩

/-- The supplied Gaussian whole is the same retained real moment, with zero imaginary coordinate derived from FTC. -/
theorem ofGaussianReadings_sample (heads : List Canonical) (whole : Canonical)
    (aligned : List.Forall₂ (fun (sample : Sample expressions) (head : Canonical) => head =
      (⟨Sparse.rectangleIntegral sample.box polynomial, 0⟩ : Canonical)) bank.samples heads)
    (whole_eq : whole = Norm.Sum.Basic.gaussianSum heads) :
    let retained : Moments bank polynomial := ofGaussianReadings
      (metric := metric) (partials := partials) (expressions := expressions)
      (factor := factor) (nonnegative := nonnegative) (bank := bank) (polynomial := polynomial)
      heads whole aligned whole_eq
    whole = ⟨retained.whole, 0⟩ := by
  have original := whole_eq.trans (gaussian_readbacks (polynomial := polynomial) aligned).2
  have real := congrArg (fun value : Canonical => value.re) original
  exact original.trans (congrArg (fun value : Rational => (⟨value, 0⟩ : Canonical)) real.symm)

open Purelib.Integration

/-- Two original prepared source caches obey the same retained physical ancestor's finite moment bound.

Each program keeps its own actual stage, polynomial, moments and whole-cell
residual proof. Genuine frontier refinement and the original finite moment
enclosures derive the comparison, without identifying the programs, counts,
outputs or canonical geometric views.
-/
theorem prepared_difference_sq_le {ancestor firstBank lastBank : Bank expressions factor nonnegative}
    (firstRefines : IntegrationFrontierRefines firstBank.cells ancestor.cells)
    (lastRefines : IntegrationFrontierRefines lastBank.cells ancestor.cells)
    {firstPolynomial lastPolynomial : Sparse Rational 2}
    (firstMoments : Moments firstBank firstPolynomial) (lastMoments : Moments lastBank lastPolynomial)
    (firstResiduals : MomentResiduals firstBank firstPolynomial)
    (lastResiduals : MomentResiduals lastBank lastPolynomial)
    {FirstModel LastModel : Type} {firstOperations : CertifiedProgram.ModelOperations FirstModel}
    {lastOperations : CertifiedProgram.ModelOperations LastModel}
    {firstProgram : CertifiedProgram.Program firstOperations} {lastProgram : CertifiedProgram.Program lastOperations}
    {firstRequest lastRequest : CertifiedProgram.Request}
    (first : CertifiedProgram.Program.Prepared firstProgram firstRequest)
    (last : CertifiedProgram.Program.Prepared lastProgram lastRequest)
    (firstOriginal : first.cache.sample = (⟨firstMoments.whole, 0⟩ : Canonical))
    (lastOriginal : last.cache.sample = (⟨lastMoments.whole, 0⟩ : Canonical)) :
    Norm.Basic.normSq (first.cache.sample - last.cache.sample) ≤ ancestor.bound.width ^ 2 := by
  have compared := Bank.moment_difference_le ancestor firstBank lastBank firstRefines lastRefines
    firstPolynomial lastPolynomial firstMoments.readings lastMoments.readings
    firstMoments.original.1 lastMoments.original.1 firstMoments.whole lastMoments.whole
    firstMoments.original.2 lastMoments.original.2 firstResiduals lastResiduals
  have lower : -ancestor.bound.width ≤ firstMoments.whole - lastMoments.whole :=
    (Arithmetic.neg_le_neg_direct compared.2).trans_eq (by ring1)
  have square := Bounds.Square.sq_le_sq_of_bounds lower compared.1
  rewrite [firstOriginal, lastOriginal]
  change (firstMoments.whole - lastMoments.whole) ^ 2 + (0 - 0 : Rational) ^ 2 ≤ _
  exact (show (firstMoments.whole - lastMoments.whole) ^ 2 + (0 - 0 : Rational) ^ 2 =
    (firstMoments.whole - lastMoments.whole) ^ 2 by ring1).trans_le square

/-- Genuine physical moment enclosures compare two independently retained original output histories.

Both preparations, their cached samples/radii and the supplied output balls
remain original. Each program's finite coherence pays its own two operational
radii; actual physical moment residuals pay the middle term. No output or
completed-integral relation is assumed and no observer or sampler is run.
-/
theorem output_difference_sq_le {ancestor firstBank lastBank : Bank expressions factor nonnegative}
    (firstRefines : IntegrationFrontierRefines firstBank.cells ancestor.cells)
    (lastRefines : IntegrationFrontierRefines lastBank.cells ancestor.cells)
    {firstPolynomial lastPolynomial : Sparse Rational 2}
    (firstMoments : Moments firstBank firstPolynomial) (lastMoments : Moments lastBank lastPolynomial)
    (firstResiduals : MomentResiduals firstBank firstPolynomial)
    (lastResiduals : MomentResiduals lastBank lastPolynomial)
    {FirstModel LastModel : Type} {firstOperations : CertifiedProgram.ModelOperations FirstModel}
    {lastOperations : CertifiedProgram.ModelOperations LastModel}
    {firstProgram : CertifiedProgram.Program firstOperations} {lastProgram : CertifiedProgram.Program lastOperations}
    {firstRequest lastRequest : CertifiedProgram.Request}
    (first : CertifiedProgram.Program.Prepared firstProgram firstRequest)
    (last : CertifiedProgram.Program.Prepared lastProgram lastRequest)
    (firstOriginal : first.cache.sample = (⟨firstMoments.whole, 0⟩ : Canonical))
    (lastOriginal : last.cache.sample = (⟨lastMoments.whole, 0⟩ : Canonical))
    (firstOutput lastOutput : CoherentNamed)
    (firstOutputOriginal : firstOutput = CoherentNamed.ofApproximation firstProgram.approximation)
    (lastOutputOriginal : lastOutput = CoherentNamed.ofApproximation lastProgram.approximation) :
    ∀ (firstState : firstOutput.name.process.State) (lastState : lastOutput.name.process.State)
      (firstBall lastBall : Enclosure.Ball),
    firstBall = firstOutput.name.process.ball firstState →
    lastBall = lastOutput.name.process.ball lastState →
    Norm.Basic.normSq (firstBall.center - lastBall.center) ≤
      2 * (4 * (first.radiusSq + firstBall.radiusSq) +
        2 * (ancestor.bound.width ^ 2 + 4 * (last.radiusSq + lastBall.radiusSq))) := by
  intro firstState lastState firstBall lastBall firstBallOriginal lastBallOriginal
  have middle := prepared_difference_sq_le firstRefines lastRefines firstMoments lastMoments
    firstResiduals lastResiduals first last firstOriginal lastOriginal
  have forward := first.output_center_le firstOutput firstOutputOriginal firstState firstBall firstBallOriginal
  have backward := last.output_center_le lastOutput lastOutputOriginal lastState lastBall lastBallOriginal
  exact Norm.Bounds.normSq_sub_le_weighted_sum _ _ _ _ _ _ _
    ((Norm.Bounds.normSq_sub_symm _ _).trans_le forward) middle backward

end Bank.Moments

end Purelib.Geometry.Plane.Metric.Curvature.Values.Area
