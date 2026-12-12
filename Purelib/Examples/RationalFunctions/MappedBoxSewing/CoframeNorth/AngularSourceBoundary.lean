module
import Purelib.Approximation.Matrix.Operational.Named

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Coframe.North.Angular
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeNorth.AngularSource
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeNorth.AngularSourceHorizontal
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeNorth.AngularSourceLeft
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeNorth.AngularSourceRight

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Coframe.North.Mesh

import Purelib.Geometry.Rational.Box.Polynomial.Green

import Purelib.Data.Gaussian.Norm.Basic
public import Purelib.Integration.Program.Gaussian.Admission
public import Purelib.Integration.Program.Comparison
public import Purelib.Approximation.Gaussian.Geometric
public import Purelib.Integration.Program.Gaussian.Rational.Affine
public import Purelib.Approximation.Gaussian.Coherent.Additive.Sum
public import Purelib.Integration.Program.Gaussian.Combination
public import Purelib.Data.Vector.Dependent
public import Purelib.Data.Vector.Basic
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Geometry.Rational.Box.Polynomial.Integral
public import Purelib.Approximation.Gaussian.Coherent.Additive.Sum.Observation
import Purelib.RationalFunctions.Ascending.Rational.Basic
public import Purelib.Geometry.Rational.Box.Polynomial.Rational.Source
import Purelib.RationalFunctions.Multivariate.Reciprocal.Box
public import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Data.Gaussian.Basic
public import Purelib.Approximation.Gaussian.Equivalence

open Purelib.Approximation.Matrix.Operational.Named (geometricNamed)

/-!
# Local positive frame density on the original radial chart
The original chart and pullback caches remain private in their parent, whose
bodies are needed for the actual finite determinant identity. The same signed
Jacobian is positive on the retained unit box and negative on another admitted
component of this same source metric. A local factor constructs the original
parameter map and frame there without asserting a positive global extension.
The retained scalar, map and frame caches are built once outside readers.
-/
open Purelib.Data.Rat.Fraction.Cast.Order (natCast_pos_direct)

namespace Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain

namespace Coframe.North.Angular.Source.Boundary

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary (Family)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Integration.Program
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.RationalFunctions.Multivariate.RationalFunction

/-- Retain exactly the actual increasing bottom/right and descending top/left programme owners. -/
@[expose] public def programs : VectorData RefinementProgram 4 :=
  .cons (Horizontal.sources.get 0).program (.cons Right.program
    (.cons (Horizontal.sources.get 1).program (.cons Left.program .nil)))

/-- The complete source programme bank has its original ordered cache-adoption equation. -/
private theorem programs_original : programs =
    .cons (Horizontal.sources.get 0).program (.cons Right.program
      (.cons (Horizontal.sources.get 1).program (.cons Left.program .nil))) := by rfl

/-- Adopt all four complete observations; only their stored owners are read and no observation is completed again. -/
@[expose] public def observations : DependentVector (fun side : Fin 4 => (programs.get side).Observation) :=
  .cons (Horizontal.observations.get 0) (.cons Right.observation
    (.cons (Horizontal.observations.get 1) (.cons Left.observation .nil)))

/-- Both original vertical and genuinely new horizontal complete observations remain the same original values. -/
private theorem observations_original : observations =
    .cons (Horizontal.observations.get 0) (.cons Right.observation
      (.cons (Horizontal.observations.get 1) (.cons Left.observation .nil))) := by rfl

/-- Read every actual saved productive head without a source-output factory. -/
@[expose] public def heads (side : Fin 4) : CoherentNamed := (observations.get side).output

/-- Read every actual saved finite sampler without a programme-geometric factory. -/
@[expose] public def views (side : Fin 4) : GeometricApproximation := (observations.get side).geometric

/-- Each head retains its exact same original programme-output certificate. -/
private theorem head_original (side : Fin 4) : heads side = (programs.get side).output :=
  (observations.get side).output_original

/-- Each sampler retains its exact same original programme-geometric certificate. -/
private theorem view_original (side : Fin 4) : views side = (programs.get side).geometric :=
  (observations.get side).geometric_original

/-- Preserve the actual four signed boundary occurrences in their original chronological order. -/
@[expose] public def word : List (Fin 4) := [0, 1, 2, 3]

/-- Construct only the missing whole productive fold from those four saved heads. -/
@[expose] public def output : CoherentNamed := Sum.sumList (word.map heads)

/-- Construct only the missing whole finite-sampler fold from the same four saved samplers. -/
@[expose] public def geometric : GeometricApproximation := Sum.geometricList (word.map views)

/-- Four scalar cache identities identify the whole source fold with its original ordered programme word. -/
public theorem output_original : output = RefinementProgram.outputSum (Family.sidePrograms programs) :=
  congrArg₂ CoherentNamed.add (head_original 0) (congrArg₂ CoherentNamed.add (head_original 1)
    (congrArg₂ CoherentNamed.add (head_original 2) (congrArg₂ CoherentNamed.add (head_original 3) rfl)))

/-- Four scalar cache identities identify the whole sampler with the same original programme geometry. -/
public theorem geometric_original : geometric = RefinementProgram.geometricSum (Family.sidePrograms programs) := by
  change Sum.geometricList [views 0, views 1, views 2, views 3] = _
  rewrite [Sum.geometricList_cons, Sum.geometricList_cons, Sum.geometricList_cons,
    Sum.geometricList_cons, Sum.geometricList_nil]
  exact congrArg₂ GeometricApproximation.add (view_original 0) (congrArg₂ GeometricApproximation.add (view_original 1)
    (congrArg₂ GeometricApproximation.add (view_original 2)
      (congrArg₂ GeometricApproximation.add (view_original 3) rfl)))

/-- Adopt the original bottom programme's genuine increasing coefficient admission. -/
public theorem bottom : (programs.get 0).Admits (Box.bottomCoefficient Box.unit (forms.get 0)) :=
  Horizontal.bottom_admitted

/-- Adopt the same old Relative programme's genuine terminal polynomial/jet admission. -/
public theorem right : (programs.get 1).Admits (Box.rightCoefficient Box.unit (forms.get 1)) := Right.admitted

/-- Adopt the original top programme's genuine negative horizontal speed and coefficient admission. -/
public theorem top : (programs.get 2).Admits (Box.topCoefficient Box.unit (forms.get 0)) := Horizontal.top_admitted

/-- Adopt the old stationary programme only through its true initial jets and signed coefficient admission. -/
public theorem left : (programs.get 3).Admits (Box.leftCoefficient Box.unit (forms.get 1)) := Left.admitted

/-- The actual whole-fold controller consumes all four original completed head-comparison pointers. -/
@[expose] public def wholeMeaning : NamedEquivalent output.name geometric.toApproximation.toNamed :=
  Sum.equivalent_geometric_ofHeadComparisons heads views (fun side => (observations.get side).comparison)
    word output geometric rfl rfl

/-- The whole controller retains its full supplied-observation factory equation. -/
private theorem wholeMeaning_original : wholeMeaning =
    Sum.equivalent_geometric_ofHeadComparisons heads views (fun side => (observations.get side).comparison)
      word output geometric rfl rfl := by rfl

/-- Read the actual source/model allowance and two genuine reciprocal approximation budgets. -/
private def scale : Rational := Family.sideComparisonScale Box.unit
  (Reciprocal.valueScale (data.get 0)) (Reciprocal.valueScale (data.get 1)) programs

/-- Both true reciprocal budgets and the four original programme allowances make the comparison budget nonnegative. -/
private theorem scale_nonnegative : 0 ≤ scale :=
  Family.sideComparisonScale_nonnegative Box.unit (Reciprocal.valueScale_nonnegative bounds.1)
    (Reciprocal.valueScale_nonnegative bounds.2) programs

/-- Original finite Green models and true signed source admissions pay the same retained four-side sampler. -/
private theorem sample_le (stage : Nat) :
    Norm.Basic.normSq (Source.geometric.sample stage - geometric.sample stage) ≤ quarterRadius scale stage := by
  have actual := Family.reciprocal_side_sample_error_le family bounds models programs bottom right top left stage
  have first : Source.geometric.sample stage = (family stage).integral := integrates.sample stage
  have last := congrArg (fun value : GeometricApproximation => value.sample stage) geometric_original
  exact (congrArg₂ (fun before after : Canonical => Norm.Basic.normSq (before - after)) first last).trans_le actual

/-- Cache the genuine finite-sample payment between the original area sampler and this same boundary sampler. -/
public def sampleMeaning := Comparison.geometricNamed_equivalent_of_samples_close
  Source.geometric geometric scale scale_nonnegative sample_le

/-- The sample controller keeps the exact original samplers, computed scale and actual paid error relation. -/
private theorem sampleMeaning_original : sampleMeaning = Comparison.geometricNamed_equivalent_of_samples_close
    Source.geometric geometric scale scale_nonnegative sample_le := by rfl

/-- The cached area output is already the original geometric programme name, with no head factor rebuilt. -/
private theorem area_name : Source.output.name = (geometricNamed Source.geometric).name := rfl

/-- Adopt the same area head through its exact original name equation, without reconstructing a controller. -/
public def areaMeaning : NamedEquivalent Source.output.name (geometricNamed Source.geometric).name :=
  Eq.ndrec (motive := fun endpoint => NamedEquivalent Source.output.name endpoint)
    (NamedEquivalent.refl Source.output.name) area_name

/-- Actual coefficient/model admissions and saved controllers derive the original area-to-boundary source payment. -/
@[expose] public def compared : Family.SourceComparison Source.program programs :=
  Family.SourceComparison.ofOutputs Source.output output Source.output_original output_original
    (areaMeaning.trans (sampleMeaning.trans wholeMeaning.symm))

/-- Both supplied whole source owners and the actual retained controller composition remain complete. -/
private theorem compared_original : compared =
    Family.SourceComparison.ofOutputs Source.output output Source.output_original output_original
      (areaMeaning.trans (sampleMeaning.trans wholeMeaning.symm)) := by rfl

/-- Genuine zero curl and paid signed boundary sources relate this same boundary output to exact zero. -/
@[expose] public def zeroMeaning : NamedEquivalent output.name (CoherentNamed.Coherence.exact 0).name :=
  compared.comparison.symm.trans Source.zeroMeaning

/-- The zero-boundary controller retains its exact genuine source comparison and original zero-curl payment. -/
private theorem zeroMeaning_original : zeroMeaning = compared.comparison.symm.trans Source.zeroMeaning := by rfl

end Coframe.North.Angular.Source.Boundary

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
