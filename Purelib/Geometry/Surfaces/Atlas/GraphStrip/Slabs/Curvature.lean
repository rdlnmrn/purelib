module

public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs
public import Purelib.Geometry.Plane.Metric.Connection.Scaled
public import Purelib.Geometry.Plane.PolynomialForm.Pullback
public import Purelib.Geometry.Rational.Box.Polynomial.Integral
public import Purelib.Geometry.Rational.Box.Polynomial.Rational.Source
public import Purelib.Geometry.Rational.Box.Polynomial.Rational.Source.Curve
import Purelib.Geometry.Rational.Box.Polynomial.Green.Subdivision.Programs
import Purelib.Integration.Program.Gaussian.Combination
import Purelib.Integration.CertifiedProgram.Comparison
import Purelib.Approximation.Gaussian.Sequence.Equivalence
import Purelib.Approximation.Gaussian.Sequence.Name.Equivalence
import Purelib.Approximation.Matrix.Operational.Named
import Purelib.Data.Vector.Basic
import Purelib.Geometry.Plane.Metric.Curvature.Values
import Purelib.Polynomial.Multivariate.Rational.Partial
import Purelib.RationalFunctions.Multivariate.Identity
import Purelib.RationalFunctions.Multivariate.Differential
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-!
# Exact signed curvature sources on original graph slabs

The original strip map and connection coefficient tables supply one pullback
for every retained slab. Each child's actual box restricts that same polynomial
connection. Exact metric coefficient identities identify its Green curl with
negative scaled curvature at the original image times the original signed
Jacobian.
-/

public section

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs

open Purelib.Approximation.Matrix.Operational

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Metric
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box (PolynomialBoundary)
open Purelib.Geometry.Rational.Box.PolynomialBoundary (Family)
open Purelib.Integration.Program.Gaussian.Cached.Basic (CachedProgram)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius_nonneg)

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Data.Gaussian.Norm.Sum.Basic (gaussianSum)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Integration.CertifiedProgram.Program (output_equivalent_geometric)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)

variable {strip : GraphStrip} {cuts : List Rational}

/-- Restricting only the horizontal extent retains the exact parent map on every child. -/
theorem forwardAt (slabs : Slabs strip cuts) (cell : slabs.Cell) :
    (slabs.stripAt cell).forward = strip.forward :=
  forward_eq_of_ordinates rfl rfl

/-- All retained slab families restrict the same original polynomial connection pullback.

The actual expression bank is indexed by the original forward map. One
pullback gives both coefficient tables before any slab is selected. Each
family adopts the four oriented polynomial sides of its original child box.
-/
@[expose] def curvatureFamilies (slabs : Slabs strip cuts) (expressions : RationalMap.Expressions strip.forward)
    (original : VectorData (Sparse Rational 2) 2) : (cell : slabs.Cell) →
    Family (box := (slabs.stripAt cell).box)
      (fun _ => PolynomialForm.Pullback.coefficients expressions original 0)
      (fun _ => PolynomialForm.Pullback.coefficients expressions original 1) :=
  let pulled := PolynomialForm.Pullback.coefficients expressions original
  fun cell =>
    let boundary := PolynomialBoundary.ofPolynomials (slabs.stripAt cell).box (pulled 0) (pulled 1)
    fun _ => boundary

/-- Every stage reads the same cached exact polynomial boundary in that slab. -/
private theorem curvatureCoherent (slabs : Slabs strip cuts) (expressions : RationalMap.Expressions strip.forward)
    (original : VectorData (Sparse Rational 2) 2) (cell : slabs.Cell) :
    Family.Coherent (slabs.curvatureFamilies expressions original cell) 0 := by
  intro earlier later _
  have same : (slabs.curvatureFamilies expressions original cell later).integral =
      (slabs.curvatureFamilies expressions original cell earlier).integral := rfl
  rewrite [same, Data.Gaussian.Basic.sub_self, Data.Gaussian.Norm.Basic.normSq_zero]
  exact quarterRadius_nonneg (by decide) earlier

/-- Prepare the signed Green program on each original slab from one retained pullback.

The original slab index selects its unscaled parameter box and four directed
side restrictions. The exact polynomial connection gives zero refinement
error at every stage.
-/
def curvaturePrograms (slabs : Slabs strip cuts) (expressions : RationalMap.Expressions strip.forward)
    (original : VectorData (Sparse Rational 2) 2) : slabs.Cell → CachedProgram :=
  let families := slabs.curvatureFamilies expressions original
  fun cell => Family.program (families cell) 0 (by decide) (curvatureCoherent slabs expressions original cell)

/-- Each sampled area program reads its own original polynomial Green boundary stage. -/
theorem curvaturePrograms_sample (slabs : Slabs strip cuts)
    (expressions : RationalMap.Expressions strip.forward) (original : VectorData (Sparse Rational 2) 2)
    (cell : slabs.Cell) (stage : Nat) :
    (slabs.curvaturePrograms expressions original cell).geometric.sample stage =
      (slabs.curvatureFamilies expressions original cell stage).integral :=
  Family.program_sample (slabs.curvatureFamilies expressions original cell) 0 (by decide)
    (curvatureCoherent slabs expressions original cell) stage

/-- Every original polynomial chart program has the exact zero error scale. -/
theorem curvaturePrograms_errorScale (slabs : Slabs strip cuts) (expressions : RationalMap.Expressions strip.forward)
    (original : VectorData (Sparse Rational 2) 2) (cell : slabs.Cell) :
    (slabs.curvaturePrograms expressions original cell).errorScale = 0 := (rfl)

/-- The original polynomial slab area agrees with its four directed connection programs.

The retained pullback builds one constant boundary family at the original
slab index. Its same coefficient tables give the area and all ordered side
samples, so their original output comparison follows at every stage.
-/
def curvatureSources (slabs : Slabs strip cuts) (expressions : RationalMap.Expressions strip.forward)
    (original : VectorData (Sparse Rational 2) 2) (cell : slabs.Cell) :
    (sides : VectorData RefinementProgram 4) ×
      Family.SourceComparison (slabs.curvaturePrograms expressions original cell) sides := by
  let family := slabs.curvatureFamilies expressions original cell
  let boundary := family 0
  let area := Family.program family 0 (by decide) (curvatureCoherent slabs expressions original cell)
  let sides := vectorOfFn boundary.sideProgram
  let word := Family.sidePrograms sides
  let exterior := RefinementProgram.geometricSum word
  let exteriorOutput := RefinementProgram.outputSum word
  have atSide (side : Fin 4) (stage : Nat) :
      ((sides.get side).model stage).integralSample = boundary.sideIntegral side := by
    have saved := vectorOfFn_apply boundary.sideProgram side
    change sides.get side = boundary.sideProgram side at saved
    rewrite [saved]
    exact boundary.sideProgram_sample side stage
  have samples (stage : Nat) : area.geometric.sample stage = exterior.sample stage := by
    calc
      _ = (family stage).integral := Family.program_sample family _ _ _ stage
      _ = boundary.integral := rfl
      _ = gaussianSum ([0, 1, 2, 3].map boundary.sideIntegral) := boundary.sideIntegral_sum.symm
      _ = exterior.sample stage := by
        rewrite [show exterior = RefinementProgram.geometricSum word from rfl,
          RefinementProgram.geometricSum_sample_eq_gaussianSum]
        change boundary.sideIntegral 0 + (boundary.sideIntegral 1 + (boundary.sideIntegral 2 +
          (boundary.sideIntegral 3 + 0))) =
          ((sides.get 0).model stage).integralSample + (((sides.get 1).model stage).integralSample +
          (((sides.get 2).model stage).integralSample + (((sides.get 3).model stage).integralSample + 0)))
        rewrite [atSide 0 stage, atSide 1 stage, atSide 2 stage, atSide 3 stage]
        rfl
  have compared : NamedEquivalent (Named.geometricNamed area.geometric).name
      (Named.geometricNamed exterior).name :=
    Sequence.Name.Equivalence.approximationEquivalent_toNamed
      (Sequence.Equivalence.approximationEquivalentOfSamplesEq
        area.geometric.toApproximation exterior.toApproximation samples)
  let retained := (output_equivalent_geometric area).trans
    (compared.trans (RefinementProgram.outputSum_equivalent_geometricSum_ofOutputs word
      exteriorOutput exterior rfl rfl).symm)
  exact ⟨sides, Family.SourceComparison.ofOutputs area.output exteriorOutput rfl rfl retained⟩

/-- Each returned connection program admits the same signed native slab coefficient.

The comparison's original retained side program uses the exact restriction
of the polynomial pullback at that side. Its unit clock includes the
original signed displacement.
-/
theorem curvatureSources_admits (slabs : Slabs strip cuts) (expressions : RationalMap.Expressions strip.forward)
    (original : VectorData (Sparse Rational 2) 2) (cell : slabs.Cell) (side : Fin 4) :
    let pulled := PolynomialForm.Pullback.coefficients expressions original
    ((slabs.curvatureSources expressions original cell).1.get side).Admits
      (Box.sideCoefficient (slabs.stripAt cell).box
        (vectorOfFn fun index : Fin 2 => RationalFunction.ofPolynomial
          (if index.val = 0 then pulled 0 else pulled 1)) side) := by
  let boundary := slabs.curvatureFamilies expressions original cell 0
  have kept : (slabs.curvatureSources expressions original cell).1.get side = boundary.sideProgram side :=
    vectorOfFn_apply boundary.sideProgram side
  change ((slabs.curvatureSources expressions original cell).1.get side).Admits _
  rewrite [kept]
  exact boundary.sideProgram_admits side

variable {metric : Field} {partials : Field.Expressions metric} {connection : Connection.Expressions metric partials}
    {curvature : Curvature.Expressions connection} {parameter : Rational} {density : RationalFunction 2}
    {factor : Field.DeterminantFactor.Factorization metric parameter density}

/-- Evaluate the original negative scaled curvature at the true chart image with its signed Jacobian. -/
@[expose] def curvatureIntegrand (strip : GraphStrip) (expressions : RationalMap.Expressions strip.forward)
    (scaled : Connection.Scaled curvature factor) (tag : Canonical) : Rational :=
  let point : Point Rational := ⟨tag.re, tag.im⟩
  (-scaled.curvatureCoefficient.eval (Point.environment (strip.forward.eval point))) *
    expressions.determinant.eval (Point.environment point)

/-- The original scaled connection's finite coefficient identities identify the exact polynomial exterior. -/
private theorem exterior_read (scaled : Connection.Scaled curvature factor)
    (original : VectorData (Sparse Rational 2) 2)
    (identity : ∀ direction, (RationalFunction.ofPolynomial (original direction)).Identity (scaled.forms.get direction))
    (point : Point Rational) (admitted : metric.Admitted point)
    (densityDefined : density.Defined point.environment) :
    (PolynomialForm.exterior original).eval point.environment =
      -scaled.curvatureCoefficient.eval point.environment := by
  have actual := scaled.exterior_eval densityDefined
    (Curvature.Values.ofExpressions connection point admitted).curvature
  rewrite [scaled.exteriorCoefficient_eq, RationalFunction.eval_sub _ _ _
    (scaled.derivatives_defined point admitted densityDefined 0 1)
    (scaled.derivatives_defined point admitted densityDefined 1 0),
    scaled.derivatives_eq, scaled.derivatives_eq] at actual
  have derivativeRead (direction component : Fin 2) :
      (Sparse.derivative direction (original component)).eval point.environment =
      ((scaled.forms.get component).derivative direction).eval point.environment :=
    (RationalFunction.derivative_eval_ofPolynomial _ _ _).symm.trans
      ((identity component).derivative_eval direction _ (RationalFunction.defined_ofPolynomial _ _)
        (scaled.forms_defined point admitted densityDefined component))
  rewrite [PolynomialForm.exterior, Sparse.eval_sub, derivativeRead 0 1, derivativeRead 1 0]
  exact actual

/-- Integrate the original signed curvature using admission of the actual native images.

The polynomial pullback requires the original coefficient identities and
admission at every mapped tag of the original slab. The forward map and
signed determinant are used directly, including at a collapsed fibre.
-/
theorem curvature_integrates_of_images (slabs : Slabs strip cuts)
    (lower : strip.lower.denominator = Sparse.constant 1) (upper : strip.upper.denominator = Sparse.constant 1)
    (expressions : RationalMap.Expressions strip.forward) (scaled : Connection.Scaled curvature factor)
    (original : VectorData (Sparse Rational 2) 2)
    (identity : ∀ direction, (RationalFunction.ofPolynomial (original direction)).Identity (scaled.forms.get direction))
    (cell : slabs.Cell)
    (admitted : ∀ point : Point Rational, (slabs.stripAt cell).box.Contains ⟨point.x, point.y⟩ →
      metric.Admitted (strip.forward.eval point) ∧ density.Defined (strip.forward.eval point).environment) :
    Family.Integrates (slabs.curvatureFamilies expressions original cell) (curvatureIntegrand strip expressions scaled)
      0 (slabs.curvaturePrograms expressions original cell) := by
  apply Family.Integrates.ofProgram (slabs.curvatureFamilies expressions original cell)
    (curvatureIntegrand strip expressions scaled) 0 (by decide) 0 (by decide)
    (curvatureCoherent slabs expressions original cell) (by decide)
    (slabs.curvaturePrograms expressions original cell) rfl
  intro depth tag inside
  let point : Point Rational := ⟨tag.re, tag.im⟩
  let image := strip.forward.eval point
  have mapped := admitted point inside
  have readback := PolynomialForm.Pullback.exterior_eval (strip.forward_unit lower upper) expressions original point
  have actual : (PolynomialForm.exterior original).eval image.environment =
      -scaled.curvatureCoefficient.eval image.environment :=
    exterior_read scaled original identity image mapped.1 mapped.2
  change (PolynomialForm.exterior (PolynomialForm.Pullback.coefficients expressions original)).eval point.environment =
    expressions.determinant.eval point.environment *
      (PolynomialForm.exterior original).eval image.environment at readback
  rewrite [actual] at readback
  change (curvatureIntegrand strip expressions scaled tag -
    (PolynomialForm.exterior (PolynomialForm.Pullback.coefficients expressions original)).eval
      point.environment) ^ 2 ≤ _
  rewrite [readback]
  let curvatureValue := scaled.curvatureCoefficient.eval image.environment
  let jacobian := expressions.determinant.eval point.environment
  change ((-curvatureValue * jacobian) - (jacobian * -curvatureValue)) ^ 2 ≤ _
  rewrite [show ((-curvatureValue * jacobian) - (jacobian * -curvatureValue)) ^ 2 = 0 by ring1]
  exact quarterRadius_nonneg (by decide) depth

/-- The exact child program integrates the same negative scaled curvature through the genuine graph chart.

Polynomial ordinate denominators and finite coefficient identities admit the
original pullback. Metric and density domains are checked in the declared
physical strip. The actual child chart maps its box into that strip, and
its forward map is exactly the one used by the retained derivative bank.
-/
theorem curvature_integrates (slabs : Slabs strip cuts) (regular : strip.Regular)
    (lower : strip.lower.denominator = Sparse.constant 1) (upper : strip.upper.denominator = Sparse.constant 1)
    (expressions : RationalMap.Expressions strip.forward) (scaled : Connection.Scaled curvature factor)
    (original : VectorData (Sparse Rational 2) 2)
    (identity : ∀ direction, (RationalFunction.ofPolynomial (original direction)).Identity (scaled.forms.get direction))
    (admitted : ∀ point, strip.Contains point → metric.Admitted point)
    (densityDefined : ∀ point, strip.Contains point → density.Defined point.environment) (cell : slabs.Cell) :
    Family.Integrates (slabs.curvatureFamilies expressions original cell) (curvatureIntegrand strip expressions scaled)
      0 (slabs.curvaturePrograms expressions original cell) := by
  apply slabs.curvature_integrates_of_images lower upper expressions scaled original identity cell
  intro point source
  have image := slabs.contains_parent cell ((chart (slabs.regularAt regular cell)).image_mem point source)
  rewrite [slabs.forwardAt cell] at image
  exact ⟨admitted _ image, densityDefined _ image⟩

end Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs
