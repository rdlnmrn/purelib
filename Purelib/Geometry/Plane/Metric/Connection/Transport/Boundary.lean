module
public import Purelib.Geometry.Plane.Metric.Connection.Transport.Step.Coframe
import Purelib.Geometry.Plane.Point.RationalMap.Curve
import Purelib.Geometry.Plane.Metric.Connection.Transport.Step.Bounds
import Purelib.Integration.Program.Gaussian.Admission.Reparameterization.Chain
import Purelib.Data.Rat.Interval.Partition.Chain
import Purelib.Tactic.Ring

public import Purelib.Geometry.Plane.Metric.Connection.Transport.Word.Source
public import Purelib.Geometry.Plane.Metric.Connection.Scaled.Conformal.Square
public import Purelib.Geometry.Plane.Metric.Connection.Transport.Word.Dyadic.Proportional
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Integration.Program.Comparison
import Purelib.Integration.Partition.Uniform.Grid

/-!
# Source realizations on the same physical transport boundary

An exact dependent tuple retains the original bank's physical prefix path,
its frozen angular source table and affine restrictions of an independently
retained boundary integrand. Whole-unit bounds derive every actual source
cell's payment. Operational comparisons adopt supplied original heads and
whole folds; they construct no path, source or observation cache.
-/

public section

namespace Purelib.Geometry.Plane.Metric.Connection.Transport.Boundary

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Integration.Partition
open Purelib.Integration.Partition.Uniform
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.RationalFunctions.Curve.Canonical

variable {scale : RationalFunction 2} {map : RationalMap}
  {horizontal : RationalMap.Horizontal map 0} {differential : horizontal.curve.Differential}

set_option genInjectivity false in
/-- Actual physical prefix and source caches indexed by the same original bank and independent integrand.

The record stores three distinct construction boundaries. Each affine source
uses the span already stored by its original angular source; neither metric,
curve, interval nor physical step values are copied into a new owner.
-/
structure Sources (bank : Word.Bank scale horizontal differential) (integrand : RationalPolynomial)
    (lower upper numeratorBound : Rational) : Type 1 where
  /-- The same retained original physical prefix path. -/
  path : Word.Path bank
  /-- The same retained original frozen angular source table. -/
  angular : Word.Bank.AngularSources bank
  /-- The same retained original affine integrand source table. -/
  affine : Word.Bank.AffineSources bank integrand (fun _ => lower) (fun _ => upper)
    (fun index => numeratorBound * (angular.get index).width ^ 2)

namespace Sources

variable {bank : Word.Bank scale horizontal differential} {integrand : RationalPolynomial}
  {lower upper numeratorBound : Rational}

/-- Read an actual stored connection source program at its original physical occurrence. -/
@[expose] def connectionProgram (sources : Sources bank integrand lower upper numeratorBound)
    (index : Word.Path.Index bank) : RefinementProgram := (sources.affine.get index).program

/-- Read an actual stored angular source program at its same original physical occurrence. -/
@[expose] def angularProgram (sources : Sources bank integrand lower upper numeratorBound)
    (index : Word.Path.Index bank) : RefinementProgram := (sources.angular.get index).program

/-- Adopt the three supplied original physical/source cache objects without rebuilding any of them. -/
@[expose] def ofCaches (reading : Word.Path bank) (angular : Word.Bank.AngularSources bank)
    (affine : Word.Bank.AffineSources bank integrand (fun _ => lower) (fun _ => upper)
      (fun index => numeratorBound * (angular.get index).width ^ 2)) :
    Sources bank integrand lower upper numeratorBound := ⟨reading, angular, affine⟩

/-- The source adopter returns the actual supplied original physical prefix path. -/
theorem ofCaches_path (reading : Word.Path bank) (angular : Word.Bank.AngularSources bank)
    (affine : Word.Bank.AffineSources bank integrand (fun _ => lower) (fun _ => upper)
      (fun index => numeratorBound * (angular.get index).width ^ 2)) :
    (ofCaches reading angular affine).path = reading := rfl

/-- The source adopter returns the actual supplied original frozen angular table. -/
theorem ofCaches_angular (reading : Word.Path bank) (angular : Word.Bank.AngularSources bank)
    (affine : Word.Bank.AffineSources bank integrand (fun _ => lower) (fun _ => upper)
      (fun index => numeratorBound * (angular.get index).width ^ 2)) :
    (ofCaches reading angular affine).angular = angular := rfl

/-- The source adopter returns the actual supplied original affine source table. -/
theorem ofCaches_affine (reading : Word.Path bank) (angular : Word.Bank.AngularSources bank)
    (affine : Word.Bank.AffineSources bank integrand (fun _ => lower) (fun _ => upper)
      (fun index => numeratorBound * (angular.get index).width ^ 2)) :
    (ofCaches reading angular affine).affine = affine := rfl

/-- Construct each prefix and source table once over the same supplied original bank with genuine whole-unit bounds. -/
def ofBank (bank : Word.Bank scale horizontal differential) (integrand : RationalPolynomial)
    (lower upper numeratorBound : Rational)
    (bounds : RefinementProgram.RationalBounds integrand lower upper numeratorBound)
    (within : ∀ entry ∈ bank.entries, entry.interval.Within 0 1) :
    Sources bank integrand lower upper numeratorBound :=
  let reading := Word.Path.ofBank bank
  let angular := Word.Bank.AngularSources.ofBank bank
  let affine := Word.Bank.AffineSources.ofBounds bank angular integrand lower upper numeratorBound bounds within
  ofCaches reading angular affine

/-- Construct source tables only on the actual returned Paid bank, adopting its original seed provenance in proofs.

The initial values and saved-stage equation derive the returned inventory's
whole-unit membership. Runtime construction reads that actual returned bank
and constructs its source caches; it does not replay the seed or refinement.
-/
def ofPaid {saved : Word.Bank scale horizontal differential} {current : Nat} {movement target : Rational}
    (values : Word.At scale horizontal differential Grid.unitInterval)
    (original : saved = (Word.Bank.ofUnit values).advance current)
    (paid : Word.Bank.Paid saved current movement target) (integrand : RationalPolynomial)
    (lower upper numeratorBound : Rational)
    (bounds : RefinementProgram.RationalBounds integrand lower upper numeratorBound) :
    Sources paid.bank integrand lower upper numeratorBound :=
  ofBank paid.bank integrand lower upper numeratorBound bounds (by
    rewrite [paid.seed_eq original]
    exact (Word.Bank.ofUnit values).advance_within 0 1 (Word.Bank.ofUnit_within values) paid.index)

/-- The requested source constructor keeps the physical path built over that same original returned bank. -/
theorem ofPaid_path {saved : Word.Bank scale horizontal differential} {current : Nat} {movement target : Rational}
    (values : Word.At scale horizontal differential Grid.unitInterval)
    (original : saved = (Word.Bank.ofUnit values).advance current)
    (paid : Word.Bank.Paid saved current movement target) (integrand : RationalPolynomial)
    (lower upper numeratorBound : Rational)
    (bounds : RefinementProgram.RationalBounds integrand lower upper numeratorBound) :
    (ofPaid values original paid integrand lower upper numeratorBound bounds).path = Word.Path.ofBank paid.bank :=
  Eq.trans (show _ = Word.Path.ofBank paid.bank from rfl) (Eq.refl _)

/-- Actual integrand readbacks give the original stored affine programs their physical connection admissions.

The coefficient equality is pointwise at the same physical curve. In a
square-conformal chart it follows from the original scaled-form law and
the actual boundary expression readback; it assumes no integral meaning.
-/
theorem connection_admitted (sources : Sources bank integrand lower upper numeratorBound)
    (within : ∀ entry ∈ bank.entries, entry.interval.Within 0 1)
    (domain : ∀ time : Rational, 0 ≤ time → time ≤ 1 → integrand.Defined ⟨time, 0⟩)
    (value : ∀ time : Rational, 0 ≤ time → time ≤ 1 →
      integrand.eval ⟨time, 0⟩ = (⟨Conformal.Square.curveAngular scale differential time, 0⟩ : Canonical)) :
    sources.path.ConnectionAdmission sources.connectionProgram := by
  intro index
  have retained := sources.path.entry_within index 0 1 within
  apply sources.path.connectionSource_admits_of_eval index integrand lower upper
    (numeratorBound * (sources.angular.get index).width ^ 2) (sources.affine.get index)
  · intro parameter first last
    have time := retained.sourceParameter_bounds parameter first last
    exact domain _ (retained.1.trans time.1) (time.2.trans retained.2.2)
  · intro parameter first last
    have time := retained.sourceParameter_bounds parameter first last
    exact value _ (retained.1.trans time.1) (time.2.trans retained.2.2)

/-- The same stored angular programs admit the negative physical turning differential of each original occurrence. -/
theorem angular_admitted (sources : Sources bank integrand lower upper numeratorBound)
    (circleDifferential : (Circle.circle 1).Differential)
    (chain : Interval.Chain 0 1 (bank.entries.map Word.Entry.interval))
    (within : ∀ entry ∈ bank.entries, entry.interval.Within 0 1)
    (domain : ∀ time, 0 ≤ time → time ≤ 1 → Step.Domain scale map time) :
    sources.path.AngularAdmission sources.angularProgram := by
  intro index
  apply (sources.angular.get index).admits sources.path index circleDifferential 0 1 chain
    (domain 0 (by decide) (by decide))
  · intro entry member
    have actual := within entry member
    exact ⟨domain _ actual.1 (actual.2.1.trans actual.2.2),
      domain _ (actual.1.trans actual.2.1) actual.2.2⟩
  · intro parameter first last
    have actual := sources.path.entry_within index 0 1 within
    have time := actual.sourceParameter_bounds parameter first last
    exact domain _ (actual.1.trans time.1) (time.2.trans actual.2.2)

/-- The independent original whole-boundary source agrees with these actual stored connection sources.

All per-occurrence heads and both whole output/geometric folds are supplied
original caches. The actual chain, true admissions and finite primitive
telescope derive their operational equivalence without any source factory.
-/
def connection_output_equivalent (sources : Sources bank integrand lower upper numeratorBound)
    (indices : List (Word.Path.Index bank)) (inventory : indices = List.ofFn (fun index => index))
    (chain : Interval.Chain 0 1 (bank.entries.map Word.Entry.interval))
    (within : ∀ entry ∈ bank.entries, entry.interval.Within 0 1)
    (domain : ∀ time : Rational, 0 ≤ time → time ≤ 1 → integrand.Defined ⟨time, 0⟩)
    (value : ∀ time : Rational, 0 ≤ time → time ≤ 1 →
      integrand.eval ⟨time, 0⟩ = (⟨Conformal.Square.curveAngular scale differential time, 0⟩ : Canonical))
    (whole : RefinementProgram) (wholeAdmitted : whole.Admits (fun time => integrand.eval ⟨time, 0⟩))
    (heads : Word.Path.Index bank → CoherentNamed)
    (heads_eq : ∀ index, heads index = (sources.connectionProgram index).output)
    (wholeOutput wordOutput : CoherentNamed) (whole_output : wholeOutput = whole.output)
    (word_output : wordOutput = RefinementProgram.outputSum (indices.map sources.connectionProgram))
    (wholeGeometric wordGeometric : GeometricApproximation) (whole_eq : wholeGeometric = whole.geometric)
    (word_eq : wordGeometric = RefinementProgram.geometricSum (indices.map sources.connectionProgram)) :
    Equivalence.NamedEquivalent wholeOutput.name wordOutput.name :=
  sources.path.connection_output_equivalent indices inventory sources.connectionProgram
    (sources.connection_admitted within domain value) chain within whole (wholeAdmitted.congr value)
    heads heads_eq wholeOutput wordOutput whole_output word_output wholeGeometric wordGeometric whole_eq word_eq

section

variable {saved : Word.Bank scale horizontal differential} {current : Nat}
variable (values : Word.At scale horizontal differential Grid.unitInterval)
    (initial : Rational)
    (initialOriginal : initial = scale.eval (Point.environment (map.eval ⟨0, 0⟩)))
    (expression : RationalPolynomial) (expressionOriginal : expression = Step.angularExpression scale map)
    (floor secantBound valueBound : Rational)
    (bounds : Word.UnitBounds scale map expression floor secantBound valueBound)
    (epsilon : Rational) (positive : 0 < epsilon)
    (paid : Word.Bank.Paid saved current
      (initial ^ 2 * (4 * Word.refinementScale floor secantBound valueBound))
      (initial ^ 2 * (epsilon / 512)))
    (savedOriginal : saved = (Word.Bank.ofUnit values).advance current)
    (sources : Sources paid.bank integrand lower upper numeratorBound)
    (indices : List (Word.Path.Index paid.bank)) (inventory : indices = List.ofFn (fun index => index))
    (circleDifferential : (Circle.circle 1).Differential)
    (partials : Field.Expressions (Field.conformal (RationalFunction.mul scale scale)))
    (domain : ∀ time, 0 ≤ time → time ≤ 1 → Step.Domain scale map time)
    (integrandDomain : ∀ time : Rational, 0 ≤ time → time ≤ 1 → integrand.Defined ⟨time, 0⟩)
    (integrandValue : ∀ time : Rational, 0 ≤ time → time ≤ 1 →
      integrand.eval ⟨time, 0⟩ = (⟨Conformal.Square.curveAngular scale differential time, 0⟩ : Canonical))
    (first : Word.Observations sources.connectionProgram indices)
    (last : Word.Observations sources.angularProgram indices)

/-- Compare the two saved source observations using their same original paid physical bank.

The returned bank's genuine seed equation derives its ordered unit chain
and all cell memberships. Original whole-curve coefficient and domain laws
then derive both source admissions. The comparison consumes both retained
observation controllers and their genuine factories, without reconstructing
any source, programme, head or geometric fold.
-/
def compare_source_ofObservations (sourceStart leftStart rightStart : Nat) :
    Equivalence.Comparison (Name.Sampling.approximation first.output.name)
      (Name.Sampling.approximation last.output.name) leftStart rightStart epsilon := by
  have chain : Interval.Chain 0 1 (paid.bank.entries.map Word.Entry.interval) := by
    rewrite [paid.seed_eq savedOriginal]
    exact (Word.Bank.ofUnit values).advance_chain 0 1 (Word.Bank.ofUnit_chain values) paid.index
  have within : ∀ entry ∈ paid.bank.entries, entry.interval.Within 0 1 := by
    rewrite [paid.seed_eq savedOriginal]
    exact (Word.Bank.ofUnit values).advance_within 0 1 (Word.Bank.ofUnit_within values) paid.index
  exact Word.Bank.Paid.source_output_comparison_ofObservations values initial initialOriginal
    expression expressionOriginal floor secantBound valueBound bounds epsilon positive paid savedOriginal
    0 paid.bank (by rewrite [Word.Bank.advance_zero]; rfl) sources.path indices inventory
    sources.connectionProgram sources.angularProgram
    (sources.connection_admitted within integrandDomain integrandValue)
    (sources.angular_admitted circleDifferential chain within domain) circleDifferential partials
    first.heads last.heads first.heads_original last.heads_original
    first.output last.output first.output_original last.output_original
    first.geometric last.geometric first.geometric_original last.geometric_original
    first.meaning last.meaning first.meaning_original last.meaning_original sourceStart leftStart rightStart

/-- The paid source operation retains the complete original comparison, including both computed indices. -/
theorem compare_source_ofObservations_original (sourceStart leftStart rightStart : Nat)
    (chain : Interval.Chain 0 1 (paid.bank.entries.map Word.Entry.interval))
    (within : ∀ entry ∈ paid.bank.entries, entry.interval.Within 0 1) :
    compare_source_ofObservations values initial initialOriginal expression expressionOriginal
      floor secantBound valueBound bounds epsilon positive paid savedOriginal sources indices inventory
      circleDifferential partials domain integrandDomain integrandValue first last sourceStart leftStart rightStart =
    Word.Bank.Paid.source_output_comparison_ofObservations values initial initialOriginal
      expression expressionOriginal floor secantBound valueBound bounds epsilon positive paid savedOriginal
      0 paid.bank (by rewrite [Word.Bank.advance_zero]; rfl) sources.path indices inventory
      sources.connectionProgram sources.angularProgram
      (sources.connection_admitted within integrandDomain integrandValue)
      (sources.angular_admitted circleDifferential chain within domain) circleDifferential partials
      first.heads last.heads first.heads_original last.heads_original
      first.output last.output first.output_original last.output_original
      first.geometric last.geometric first.geometric_original last.geometric_original
      first.meaning last.meaning first.meaning_original last.meaning_original sourceStart leftStart rightStart := by
  rfl

end

/-- Exact original restriction-factory provenance of a completed whole physical source controller.

The witnesses retain the same ordered chain, cell bounds and original head
and whole-geometric caches. Their
existence certifies the supplied controller's actual original construction;
no desired whole-source equivalence is accepted independently of that factory.
-/
def WholeOriginal (sources : Sources bank integrand lower upper numeratorBound)
    (indices : List (Word.Path.Index bank)) (inventory : indices = List.ofFn (fun index => index))
    (domain : ∀ time : Rational, 0 ≤ time → time ≤ 1 → integrand.Defined ⟨time, 0⟩)
    (value : ∀ time : Rational, 0 ≤ time → time ≤ 1 →
      integrand.eval ⟨time, 0⟩ = (⟨Conformal.Square.curveAngular scale differential time, 0⟩ : Canonical))
    (target : CoherentNamed)
    (whole : RefinementProgram) (wholeAdmitted : whole.Admits (fun time => integrand.eval ⟨time, 0⟩))
    (output : CoherentNamed) (outputOriginal : output = whole.output)
    (geometric : GeometricApproximation) (geometricOriginal : geometric = whole.geometric)
    (meaning : Equivalence.NamedEquivalent output.name target.name) : Prop :=
  ∃ (chain : Interval.Chain 0 1 (bank.entries.map Word.Entry.interval))
    (within : ∀ entry ∈ bank.entries, entry.interval.Within 0 1)
    (heads : Word.Path.Index bank → CoherentNamed)
    (headsOriginal : ∀ index, heads index = (sources.connectionProgram index).output)
    (wordOutput : CoherentNamed)
    (wordOutputOriginal : wordOutput = RefinementProgram.outputSum (indices.map sources.connectionProgram))
    (wordGeometric : GeometricApproximation)
    (wordGeometricOriginal : wordGeometric = RefinementProgram.geometricSum (indices.map sources.connectionProgram))
    (same : target = wordOutput),
    meaning = Eq.ndrec (motive := fun name => Equivalence.NamedEquivalent output.name name)
      (sources.connection_output_equivalent indices inventory chain within domain value whole wholeAdmitted
        heads headsOriginal output wordOutput outputOriginal wordOutputOriginal
        geometric wordGeometric geometricOriginal wordGeometricOriginal)
      (congrArg (fun value : CoherentNamed => value.name) same.symm)

/-- Certify the same saved whole controller from its exact original factory before transporting its output.

All original source, head and fold owners remain explicit. The equality
transport changes only the endpoint name in the completed controller's type;
this proof constructs no controller or other runtime data.
-/
theorem whole_original_ofFactory (sources : Sources bank integrand lower upper numeratorBound)
    (indices : List (Word.Path.Index bank)) (inventory : indices = List.ofFn (fun index => index))
    (domain : ∀ time : Rational, 0 ≤ time → time ≤ 1 → integrand.Defined ⟨time, 0⟩)
    (value : ∀ time : Rational, 0 ≤ time → time ≤ 1 →
      integrand.eval ⟨time, 0⟩ = (⟨Conformal.Square.curveAngular scale differential time, 0⟩ : Canonical))
    (target : CoherentNamed)
    (whole : RefinementProgram) (wholeAdmitted : whole.Admits (fun time => integrand.eval ⟨time, 0⟩))
    (output : CoherentNamed) (outputOriginal : output = whole.output)
    (geometric : GeometricApproximation) (geometricOriginal : geometric = whole.geometric)
    (chain : Interval.Chain 0 1 (bank.entries.map Word.Entry.interval))
    (within : ∀ entry ∈ bank.entries, entry.interval.Within 0 1)
    (heads : Word.Path.Index bank → CoherentNamed)
    (headsOriginal : ∀ index, heads index = (sources.connectionProgram index).output)
    (wordOutput : CoherentNamed)
    (wordOutputOriginal : wordOutput = RefinementProgram.outputSum (indices.map sources.connectionProgram))
    (wordGeometric : GeometricApproximation)
    (wordGeometricOriginal : wordGeometric = RefinementProgram.geometricSum (indices.map sources.connectionProgram))
    (original : Equivalence.NamedEquivalent output.name wordOutput.name)
    (originalFactory : original = sources.connection_output_equivalent indices inventory chain within domain value
      whole wholeAdmitted heads headsOriginal output wordOutput outputOriginal wordOutputOriginal
      geometric wordGeometric geometricOriginal wordGeometricOriginal)
    (same : target = wordOutput) :
    WholeOriginal sources indices inventory domain value target whole wholeAdmitted output outputOriginal
      geometric geometricOriginal
      (Eq.ndrec (motive := fun name => Equivalence.NamedEquivalent output.name name) original
        (congrArg (fun retained : CoherentNamed => retained.name) same.symm)) := by
  refine ⟨chain, within, heads, headsOriginal, wordOutput, wordOutputOriginal,
    wordGeometric, wordGeometricOriginal, same, ?_⟩
  exact congrArg (fun controller => Eq.ndrec (motive := fun name =>
    Equivalence.NamedEquivalent output.name name) controller
      (congrArg (fun retained : CoherentNamed => retained.name) same.symm)) originalFactory

/-- Adopt the same original whole controller together with its erased exact-factory certificate.

The only runtime value is the supplied completed controller. Its name
transport and provenance retain all original source, head and fold owners;
no restriction, comparison, observation or stage search is executed.
-/
def whole_ofFactory (sources : Sources bank integrand lower upper numeratorBound)
    (indices : List (Word.Path.Index bank)) (inventory : indices = List.ofFn (fun index => index))
    (domain : ∀ time : Rational, 0 ≤ time → time ≤ 1 → integrand.Defined ⟨time, 0⟩)
    (value : ∀ time : Rational, 0 ≤ time → time ≤ 1 →
      integrand.eval ⟨time, 0⟩ = (⟨Conformal.Square.curveAngular scale differential time, 0⟩ : Canonical))
    (target : CoherentNamed)
    (whole : RefinementProgram) (wholeAdmitted : whole.Admits (fun time => integrand.eval ⟨time, 0⟩))
    (output : CoherentNamed) (outputOriginal : output = whole.output)
    (geometric : GeometricApproximation) (geometricOriginal : geometric = whole.geometric)
    (chain : Interval.Chain 0 1 (bank.entries.map Word.Entry.interval))
    (within : ∀ entry ∈ bank.entries, entry.interval.Within 0 1)
    (heads : Word.Path.Index bank → CoherentNamed)
    (headsOriginal : ∀ index, heads index = (sources.connectionProgram index).output)
    (wordOutput : CoherentNamed)
    (wordOutputOriginal : wordOutput = RefinementProgram.outputSum (indices.map sources.connectionProgram))
    (wordGeometric : GeometricApproximation)
    (wordGeometricOriginal : wordGeometric = RefinementProgram.geometricSum (indices.map sources.connectionProgram))
    (original : Equivalence.NamedEquivalent output.name wordOutput.name)
    (originalFactory : original = sources.connection_output_equivalent indices inventory chain within domain value
      whole wholeAdmitted heads headsOriginal output wordOutput outputOriginal wordOutputOriginal
      geometric wordGeometric geometricOriginal wordGeometricOriginal)
    (same : target = wordOutput) :
    { meaning : Equivalence.NamedEquivalent output.name target.name //
      WholeOriginal sources indices inventory domain value target whole wholeAdmitted output outputOriginal
        geometric geometricOriginal meaning } :=
  ⟨Eq.ndrec (motive := fun name => Equivalence.NamedEquivalent output.name name) original
      (congrArg (fun retained : CoherentNamed => retained.name) same.symm),
    whole_original_ofFactory
      (sources := sources)
      (indices := indices)
      (inventory := inventory)
      (domain := domain)
      (value := value)
      (target := target)
      (whole := whole)
      (wholeAdmitted := wholeAdmitted)
      (output := output)
      (outputOriginal := outputOriginal)
      (geometric := geometric)
      (geometricOriginal := geometricOriginal)
      (chain := chain)
      (within := within)
      (heads := heads)
      (headsOriginal := headsOriginal)
      (wordOutput := wordOutput)
      (wordOutputOriginal := wordOutputOriginal)
      (wordGeometric := wordGeometric)
      (wordGeometricOriginal := wordGeometricOriginal)
      (original := original)
      (originalFactory := originalFactory)
      (same := same)⟩

/-- The certified adopter preserves the entire original completed controller after its same output-name cast. -/
theorem whole_ofFactory_value (sources : Sources bank integrand lower upper numeratorBound)
    (indices : List (Word.Path.Index bank)) (inventory : indices = List.ofFn (fun index => index))
    (domain : ∀ time : Rational, 0 ≤ time → time ≤ 1 → integrand.Defined ⟨time, 0⟩)
    (value : ∀ time : Rational, 0 ≤ time → time ≤ 1 →
      integrand.eval ⟨time, 0⟩ = (⟨Conformal.Square.curveAngular scale differential time, 0⟩ : Canonical))
    (target : CoherentNamed)
    (whole : RefinementProgram) (wholeAdmitted : whole.Admits (fun time => integrand.eval ⟨time, 0⟩))
    (output : CoherentNamed) (outputOriginal : output = whole.output)
    (geometric : GeometricApproximation) (geometricOriginal : geometric = whole.geometric)
    (chain : Interval.Chain 0 1 (bank.entries.map Word.Entry.interval))
    (within : ∀ entry ∈ bank.entries, entry.interval.Within 0 1)
    (heads : Word.Path.Index bank → CoherentNamed)
    (headsOriginal : ∀ index, heads index = (sources.connectionProgram index).output)
    (wordOutput : CoherentNamed)
    (wordOutputOriginal : wordOutput = RefinementProgram.outputSum (indices.map sources.connectionProgram))
    (wordGeometric : GeometricApproximation)
    (wordGeometricOriginal : wordGeometric = RefinementProgram.geometricSum (indices.map sources.connectionProgram))
    (original : Equivalence.NamedEquivalent output.name wordOutput.name)
    (originalFactory : original = sources.connection_output_equivalent indices inventory chain within domain value
      whole wholeAdmitted heads headsOriginal output wordOutput outputOriginal wordOutputOriginal
      geometric wordGeometric geometricOriginal wordGeometricOriginal)
    (same : target = wordOutput) :
    (whole_ofFactory
      (sources := sources)
      (indices := indices)
      (inventory := inventory)
      (domain := domain)
      (value := value)
      (target := target)
      (whole := whole)
      (wholeAdmitted := wholeAdmitted)
      (output := output)
      (outputOriginal := outputOriginal)
      (geometric := geometric)
      (geometricOriginal := geometricOriginal)
      (chain := chain)
      (within := within)
      (heads := heads)
      (headsOriginal := headsOriginal)
      (wordOutput := wordOutput)
      (wordOutputOriginal := wordOutputOriginal)
      (wordGeometric := wordGeometric)
      (wordGeometricOriginal := wordGeometricOriginal)
      (original := original)
      (originalFactory := originalFactory)
      (same := same)).val =
    Eq.ndrec (motive := fun name => Equivalence.NamedEquivalent output.name name) original
      (congrArg (fun retained : CoherentNamed => retained.name) same.symm) := by
  rfl

section

variable {saved : Word.Bank scale horizontal differential} {current : Nat}
variable (values : Word.At scale horizontal differential Grid.unitInterval)
    (initial : Rational)
    (initialOriginal : initial = scale.eval (Point.environment (map.eval ⟨0, 0⟩)))
    (expression : RationalPolynomial) (expressionOriginal : expression = Step.angularExpression scale map)
    (floor secantBound valueBound : Rational)
    (bounds : Word.UnitBounds scale map expression floor secantBound valueBound)
    (epsilon : Rational) (positive : 0 < epsilon)
    (paid : Word.Bank.Paid saved current
      (initial ^ 2 * (4 * Word.refinementScale floor secantBound valueBound))
      (initial ^ 2 * (epsilon / 512)))
    (savedOriginal : saved = (Word.Bank.ofUnit values).advance current)
    (sources : Sources paid.bank integrand lower upper numeratorBound)
    (indices : List (Word.Path.Index paid.bank)) (inventory : indices = List.ofFn (fun index => index))
    (circleDifferential : (Circle.circle 1).Differential)
    (partials : Field.Expressions (Field.conformal (RationalFunction.mul scale scale)))
    (domain : ∀ time, 0 ≤ time → time ≤ 1 → Step.Domain scale map time)
    (integrandDomain : ∀ time : Rational, 0 ≤ time → time ≤ 1 → integrand.Defined ⟨time, 0⟩)
    (integrandValue : ∀ time : Rational, 0 ≤ time → time ≤ 1 →
      integrand.eval ⟨time, 0⟩ = (⟨Conformal.Square.curveAngular scale differential time, 0⟩ : Canonical))
    (first : Word.Observations sources.connectionProgram indices)
    (last : Word.Observations sources.angularProgram indices)
    (whole : RefinementProgram) (wholeAdmitted : whole.Admits (fun time => integrand.eval ⟨time, 0⟩))
    (output : CoherentNamed) (outputOriginal : output = whole.output)
    (geometric : GeometricApproximation) (geometricOriginal : geometric = whole.geometric)
    (meaning : Equivalence.NamedEquivalent output.name first.output.name)
    (_meaningOriginal : WholeOriginal sources indices inventory integrandDomain integrandValue first.output
      whole wholeAdmitted output outputOriginal geometric geometricOriginal meaning)
    (sourceStart rightStart : Nat)
    (compared : Equivalence.Comparison (Name.Sampling.approximation first.output.name)
      (Name.Sampling.approximation last.output.name) 0 rightStart epsilon)
    (_comparedOriginal : compared = compare_source_ofObservations values initial initialOriginal
      expression expressionOriginal floor secantBound valueBound bounds epsilon positive paid savedOriginal
      sources indices inventory circleDifferential partials domain integrandDomain integrandValue
      first last sourceStart 0 rightStart)

/-- Extend the same paid source comparison through its retained original whole restriction controller.

The two completed controllers are runtime operands. Their exact original
factories retain the genuine paid bank, geometry, domains and observations.
Only the missing outer comparison is constructed, at the true common middle
stage and the supplied original starts; neither controller is replayed.
-/
def compare_whole_ofObservations
    (values : Word.At scale horizontal differential Grid.unitInterval)
    (initial : Rational)
    (initialOriginal : initial = scale.eval (Point.environment (map.eval ⟨0, 0⟩)))
    (expression : RationalPolynomial) (expressionOriginal : expression = Step.angularExpression scale map)
    (floor secantBound valueBound : Rational)
    (bounds : Word.UnitBounds scale map expression floor secantBound valueBound)
    (epsilon : Rational) (positive : 0 < epsilon)
    (paid : Word.Bank.Paid saved current
      (initial ^ 2 * (4 * Word.refinementScale floor secantBound valueBound))
      (initial ^ 2 * (epsilon / 512)))
    (savedOriginal : saved = (Word.Bank.ofUnit values).advance current)
    (sources : Sources paid.bank integrand lower upper numeratorBound)
    (indices : List (Word.Path.Index paid.bank)) (inventory : indices = List.ofFn (fun index => index))
    (circleDifferential : (Circle.circle 1).Differential)
    (partials : Field.Expressions (Field.conformal (RationalFunction.mul scale scale)))
    (domain : ∀ time, 0 ≤ time → time ≤ 1 → Step.Domain scale map time)
    (integrandDomain : ∀ time : Rational, 0 ≤ time → time ≤ 1 → integrand.Defined ⟨time, 0⟩)
    (integrandValue : ∀ time : Rational, 0 ≤ time → time ≤ 1 →
      integrand.eval ⟨time, 0⟩ = (⟨Conformal.Square.curveAngular scale differential time, 0⟩ : Canonical))
    (first : Word.Observations sources.connectionProgram indices)
    (last : Word.Observations sources.angularProgram indices)
    (whole : RefinementProgram) (wholeAdmitted : whole.Admits (fun time => integrand.eval ⟨time, 0⟩))
    (output : CoherentNamed) (outputOriginal : output = whole.output)
    (geometric : GeometricApproximation) (geometricOriginal : geometric = whole.geometric)
    (meaning : Equivalence.NamedEquivalent output.name first.output.name)
    (_meaningOriginal : WholeOriginal sources indices inventory integrandDomain integrandValue first.output
      whole wholeAdmitted output outputOriginal geometric geometricOriginal meaning)
    (sourceStart rightStart : Nat)
    (compared : Equivalence.Comparison (Name.Sampling.approximation first.output.name)
      (Name.Sampling.approximation last.output.name) 0 rightStart epsilon)
    (_comparedOriginal : compared = compare_source_ofObservations values initial initialOriginal
      expression expressionOriginal floor secantBound valueBound bounds epsilon positive paid savedOriginal
      sources indices inventory circleDifferential partials domain integrandDomain integrandValue
      first last sourceStart 0 rightStart)

    (leftStart : Nat) (target : Rational)
    (budget : 2 * (epsilon + epsilon) = target) :
    Equivalence.Comparison (Name.Sampling.approximation output.name)
      (Name.Sampling.approximation last.output.name) leftStart rightStart target :=
  let before := meaning.compare leftStart compared.leftIndex epsilon positive
  Eq.ndrec (motive := fun bound => Equivalence.Comparison (Name.Sampling.approximation output.name)
    (Name.Sampling.approximation last.output.name) leftStart rightStart bound) (before.trans compared) budget

/-- The whole-source adopter preserves the complete old outer comparison at every original input.

The equality includes both computed indices and the original completed
controller operands. Its erased provenance certificates do not introduce
source, head, stage-search or restriction-factory calls.
-/
theorem compare_whole_ofObservations_original (leftStart : Nat) (target : Rational)
    (budget : 2 * (epsilon + epsilon) = target) :
    compare_whole_ofObservations
      (values := values)
      (initial := initial)
      (initialOriginal := initialOriginal)
      (expression := expression)
      (expressionOriginal := expressionOriginal)
      (floor := floor)
      (secantBound := secantBound)
      (valueBound := valueBound)
      (bounds := bounds)
      (epsilon := epsilon)
      (positive := positive)
      (paid := paid)
      (savedOriginal := savedOriginal)
      (sources := sources)
      (indices := indices)
      (inventory := inventory)
      (circleDifferential := circleDifferential)
      (partials := partials)
      (domain := domain)
      (integrandDomain := integrandDomain)
      (integrandValue := integrandValue)
      (first := first)
      (last := last)
      (whole := whole)
      (wholeAdmitted := wholeAdmitted)
      (output := output)
      (outputOriginal := outputOriginal)
      (geometric := geometric)
      (geometricOriginal := geometricOriginal)
      (meaning := meaning)
      (_meaningOriginal := _meaningOriginal)
      (sourceStart := sourceStart)
      (rightStart := rightStart)
      (compared := compared)
      (_comparedOriginal := _comparedOriginal)
      (leftStart := leftStart)
      (target := target)
      (budget := budget) =
    (let before := meaning.compare leftStart compared.leftIndex epsilon positive
     Eq.ndrec (motive := fun bound => Equivalence.Comparison (Name.Sampling.approximation output.name)
       (Name.Sampling.approximation last.output.name) leftStart rightStart bound) (before.trans compared) budget) := by
  rfl

end

/-- Exact paid physical-source provenance of a completed whole comparison.

The witnesses retain the original bank, independent source subdivisions,
whole programme, observations and both completed controllers. The final
equation is the actual factory application, including its starts and paid
budget; no source-reading or target-closeness hypothesis is a witness.
-/
def ComparisonOriginal (output targetHead : CoherentNamed) (leftStart rightStart : Nat) (target : Rational)
    (comparison : Equivalence.Comparison (Name.Sampling.approximation output.name)
      (Name.Sampling.approximation targetHead.name) leftStart rightStart target) : Prop :=
  ∃ (integrand : RationalPolynomial) (lower upper numeratorBound : Rational)
    (saved : Word.Bank scale horizontal differential) (current : Nat),
  ∃ (values : Word.At scale horizontal differential Grid.unitInterval)
    (initial : Rational)
    (initialOriginal : initial = scale.eval (Point.environment (map.eval ⟨0, 0⟩)))
    (expression : RationalPolynomial)
    (expressionOriginal : expression = Step.angularExpression scale map)
    (floor secantBound valueBound : Rational)
    (bounds : Word.UnitBounds scale map expression floor secantBound valueBound)
    (epsilon : Rational)
    (positive : 0 < epsilon)
    (paid : Word.Bank.Paid saved current
      (initial ^ 2 * (4 * Word.refinementScale floor secantBound valueBound))
      (initial ^ 2 * (epsilon / 512)))
    (savedOriginal : saved = (Word.Bank.ofUnit values).advance current)
    (sources : Sources paid.bank integrand lower upper numeratorBound)
    (indices : List (Word.Path.Index paid.bank))
    (inventory : indices = List.ofFn (fun index => index))
    (circleDifferential : (Circle.circle 1).Differential)
    (partials : Field.Expressions (Field.conformal (RationalFunction.mul scale scale)))
    (domain : ∀ time, 0 ≤ time → time ≤ 1 → Step.Domain scale map time)
    (integrandDomain : ∀ time : Rational, 0 ≤ time → time ≤ 1 → integrand.Defined ⟨time, 0⟩)
    (integrandValue : ∀ time : Rational, 0 ≤ time → time ≤ 1 →
      integrand.eval ⟨time, 0⟩ = (⟨Conformal.Square.curveAngular scale differential time, 0⟩ : Canonical))
    (first : Word.Observations sources.connectionProgram indices)
    (last : Word.Observations sources.angularProgram indices)
    (whole : RefinementProgram)
    (wholeAdmitted : whole.Admits (fun time => integrand.eval ⟨time, 0⟩))
    (outputOriginal : output = whole.output)
    (geometric : GeometricApproximation)
    (geometricOriginal : geometric = whole.geometric)
    (meaning : Equivalence.NamedEquivalent output.name first.output.name)
    (_meaningOriginal : WholeOriginal sources indices inventory integrandDomain integrandValue first.output
      whole wholeAdmitted output outputOriginal geometric geometricOriginal meaning)
    (sourceStart : Nat)
    (compared : Equivalence.Comparison (Name.Sampling.approximation first.output.name)
      (Name.Sampling.approximation last.output.name) 0 rightStart epsilon)
    (_comparedOriginal : compared = compare_source_ofObservations values initial initialOriginal
      expression expressionOriginal floor secantBound valueBound bounds epsilon positive paid savedOriginal
      sources indices inventory circleDifferential partials domain integrandDomain integrandValue
      first last sourceStart 0 rightStart)
    (budget : 2 * (epsilon + epsilon) = target),
  ∃ same : targetHead = last.output, comparison = Eq.ndrec (motive := fun head : CoherentNamed =>
      Equivalence.Comparison (Name.Sampling.approximation output.name)
        (Name.Sampling.approximation head.name) leftStart rightStart target)
    (compare_whole_ofObservations
      (values := values)
      (initial := initial)
      (initialOriginal := initialOriginal)
      (expression := expression)
      (expressionOriginal := expressionOriginal)
      (floor := floor)
      (secantBound := secantBound)
      (valueBound := valueBound)
      (bounds := bounds)
      (epsilon := epsilon)
      (positive := positive)
      (paid := paid)
      (savedOriginal := savedOriginal)
      (sources := sources)
      (indices := indices)
      (inventory := inventory)
      (circleDifferential := circleDifferential)
      (partials := partials)
      (domain := domain)
      (integrandDomain := integrandDomain)
      (integrandValue := integrandValue)
      (first := first)
      (last := last)
      (whole := whole)
      (wholeAdmitted := wholeAdmitted)
      (output := output)
      (outputOriginal := outputOriginal)
      (geometric := geometric)
      (geometricOriginal := geometricOriginal)
      (meaning := meaning)
      (_meaningOriginal := _meaningOriginal)
      (sourceStart := sourceStart)
      (rightStart := rightStart)
      (compared := compared)
      (_comparedOriginal := _comparedOriginal)
      (leftStart := leftStart)
      (target := target)
      (budget := budget)) same.symm

/-- Certify a saved comparison by its genuine complete paid-source factory equation.

Only erased witnesses are assembled. The supplied completed comparison,
physical path, original programmes and observation caches are unchanged.
-/
theorem comparison_original_ofFactory
    (integrand : RationalPolynomial) (lower upper numeratorBound : Rational)
    (saved : Word.Bank scale horizontal differential) (current : Nat)
    (values : Word.At scale horizontal differential Grid.unitInterval)
    (initial : Rational)
    (initialOriginal : initial = scale.eval (Point.environment (map.eval ⟨0, 0⟩)))
    (expression : RationalPolynomial) (expressionOriginal : expression = Step.angularExpression scale map)
    (floor secantBound valueBound : Rational)
    (bounds : Word.UnitBounds scale map expression floor secantBound valueBound)
    (epsilon : Rational) (positive : 0 < epsilon)
    (paid : Word.Bank.Paid saved current
      (initial ^ 2 * (4 * Word.refinementScale floor secantBound valueBound))
      (initial ^ 2 * (epsilon / 512)))
    (savedOriginal : saved = (Word.Bank.ofUnit values).advance current)
    (sources : Sources paid.bank integrand lower upper numeratorBound)
    (indices : List (Word.Path.Index paid.bank)) (inventory : indices = List.ofFn (fun index => index))
    (circleDifferential : (Circle.circle 1).Differential)
    (partials : Field.Expressions (Field.conformal (RationalFunction.mul scale scale)))
    (domain : ∀ time, 0 ≤ time → time ≤ 1 → Step.Domain scale map time)
    (integrandDomain : ∀ time : Rational, 0 ≤ time → time ≤ 1 → integrand.Defined ⟨time, 0⟩)
    (integrandValue : ∀ time : Rational, 0 ≤ time → time ≤ 1 →
      integrand.eval ⟨time, 0⟩ = (⟨Conformal.Square.curveAngular scale differential time, 0⟩ : Canonical))
    (first : Word.Observations sources.connectionProgram indices)
    (last : Word.Observations sources.angularProgram indices)
    (whole : RefinementProgram) (wholeAdmitted : whole.Admits (fun time => integrand.eval ⟨time, 0⟩))
    (output : CoherentNamed) (outputOriginal : output = whole.output)
    (geometric : GeometricApproximation) (geometricOriginal : geometric = whole.geometric)
    (meaning : Equivalence.NamedEquivalent output.name first.output.name)
    (_meaningOriginal : WholeOriginal sources indices inventory integrandDomain integrandValue first.output
      whole wholeAdmitted output outputOriginal geometric geometricOriginal meaning)
    (sourceStart rightStart : Nat)
    (compared : Equivalence.Comparison (Name.Sampling.approximation first.output.name)
      (Name.Sampling.approximation last.output.name) 0 rightStart epsilon)
    (_comparedOriginal : compared = compare_source_ofObservations values initial initialOriginal
      expression expressionOriginal floor secantBound valueBound bounds epsilon positive paid savedOriginal
      sources indices inventory circleDifferential partials domain integrandDomain integrandValue
      first last sourceStart 0 rightStart)

    (leftStart : Nat) (target : Rational)
    (budget : 2 * (epsilon + epsilon) = target)
    (targetHead : CoherentNamed) (same : targetHead = last.output)
    (comparison : Equivalence.Comparison (Name.Sampling.approximation output.name)
      (Name.Sampling.approximation targetHead.name) leftStart rightStart target)
    (factory : comparison = Eq.ndrec (motive := fun head : CoherentNamed =>
      Equivalence.Comparison (Name.Sampling.approximation output.name)
        (Name.Sampling.approximation head.name) leftStart rightStart target)
    (compare_whole_ofObservations
      (values := values)
      (initial := initial)
      (initialOriginal := initialOriginal)
      (expression := expression)
      (expressionOriginal := expressionOriginal)
      (floor := floor)
      (secantBound := secantBound)
      (valueBound := valueBound)
      (bounds := bounds)
      (epsilon := epsilon)
      (positive := positive)
      (paid := paid)
      (savedOriginal := savedOriginal)
      (sources := sources)
      (indices := indices)
      (inventory := inventory)
      (circleDifferential := circleDifferential)
      (partials := partials)
      (domain := domain)
      (integrandDomain := integrandDomain)
      (integrandValue := integrandValue)
      (first := first)
      (last := last)
      (whole := whole)
      (wholeAdmitted := wholeAdmitted)
      (output := output)
      (outputOriginal := outputOriginal)
      (geometric := geometric)
      (geometricOriginal := geometricOriginal)
      (meaning := meaning)
      (_meaningOriginal := _meaningOriginal)
      (sourceStart := sourceStart)
      (rightStart := rightStart)
      (compared := compared)
      (_comparedOriginal := _comparedOriginal)
      (leftStart := leftStart)
      (target := target)
      (budget := budget)) same.symm) :
    ComparisonOriginal (scale := scale) (horizontal := horizontal) (differential := differential)
      output targetHead leftStart rightStart target comparison := by
  exact ⟨integrand, lower, upper, numeratorBound, saved, current,
    values, initial, initialOriginal, expression, expressionOriginal, floor,
    secantBound, valueBound, bounds, epsilon, positive, paid,
    savedOriginal, sources, indices, inventory, circleDifferential, partials,
    domain, integrandDomain, integrandValue, first, last, whole,
    wholeAdmitted, outputOriginal, geometric, geometricOriginal, meaning, _meaningOriginal,
    sourceStart, compared, _comparedOriginal, budget, same, factory⟩

/-- Adopt a completed paid whole comparison with its exact erased physical-source factory certificate.

The supplied comparison is the sole runtime value. The original banks,
programmes and completed controller operands remain unchanged; no stage
search, observation or source factory is executed by the adopter.
-/
def comparison_ofFactory
    (integrand : RationalPolynomial) (lower upper numeratorBound : Rational)
    (saved : Word.Bank scale horizontal differential) (current : Nat)
    (values : Word.At scale horizontal differential Grid.unitInterval)
    (initial : Rational)
    (initialOriginal : initial = scale.eval (Point.environment (map.eval ⟨0, 0⟩)))
    (expression : RationalPolynomial) (expressionOriginal : expression = Step.angularExpression scale map)
    (floor secantBound valueBound : Rational)
    (bounds : Word.UnitBounds scale map expression floor secantBound valueBound)
    (epsilon : Rational) (positive : 0 < epsilon)
    (paid : Word.Bank.Paid saved current
      (initial ^ 2 * (4 * Word.refinementScale floor secantBound valueBound))
      (initial ^ 2 * (epsilon / 512)))
    (savedOriginal : saved = (Word.Bank.ofUnit values).advance current)
    (sources : Sources paid.bank integrand lower upper numeratorBound)
    (indices : List (Word.Path.Index paid.bank)) (inventory : indices = List.ofFn (fun index => index))
    (circleDifferential : (Circle.circle 1).Differential)
    (partials : Field.Expressions (Field.conformal (RationalFunction.mul scale scale)))
    (domain : ∀ time, 0 ≤ time → time ≤ 1 → Step.Domain scale map time)
    (integrandDomain : ∀ time : Rational, 0 ≤ time → time ≤ 1 → integrand.Defined ⟨time, 0⟩)
    (integrandValue : ∀ time : Rational, 0 ≤ time → time ≤ 1 →
      integrand.eval ⟨time, 0⟩ = (⟨Conformal.Square.curveAngular scale differential time, 0⟩ : Canonical))
    (first : Word.Observations sources.connectionProgram indices)
    (last : Word.Observations sources.angularProgram indices)
    (whole : RefinementProgram) (wholeAdmitted : whole.Admits (fun time => integrand.eval ⟨time, 0⟩))
    (output : CoherentNamed) (outputOriginal : output = whole.output)
    (geometric : GeometricApproximation) (geometricOriginal : geometric = whole.geometric)
    (meaning : Equivalence.NamedEquivalent output.name first.output.name)
    (_meaningOriginal : WholeOriginal sources indices inventory integrandDomain integrandValue first.output
      whole wholeAdmitted output outputOriginal geometric geometricOriginal meaning)
    (sourceStart rightStart : Nat)
    (compared : Equivalence.Comparison (Name.Sampling.approximation first.output.name)
      (Name.Sampling.approximation last.output.name) 0 rightStart epsilon)
    (_comparedOriginal : compared = compare_source_ofObservations values initial initialOriginal
      expression expressionOriginal floor secantBound valueBound bounds epsilon positive paid savedOriginal
      sources indices inventory circleDifferential partials domain integrandDomain integrandValue
      first last sourceStart 0 rightStart)

    (leftStart : Nat) (target : Rational)
    (budget : 2 * (epsilon + epsilon) = target)
    (targetHead : CoherentNamed) (same : targetHead = last.output)
    (comparison : Equivalence.Comparison (Name.Sampling.approximation output.name)
      (Name.Sampling.approximation targetHead.name) leftStart rightStart target)
    (factory : comparison = Eq.ndrec (motive := fun head : CoherentNamed =>
      Equivalence.Comparison (Name.Sampling.approximation output.name)
        (Name.Sampling.approximation head.name) leftStart rightStart target)
    (compare_whole_ofObservations
      (values := values)
      (initial := initial)
      (initialOriginal := initialOriginal)
      (expression := expression)
      (expressionOriginal := expressionOriginal)
      (floor := floor)
      (secantBound := secantBound)
      (valueBound := valueBound)
      (bounds := bounds)
      (epsilon := epsilon)
      (positive := positive)
      (paid := paid)
      (savedOriginal := savedOriginal)
      (sources := sources)
      (indices := indices)
      (inventory := inventory)
      (circleDifferential := circleDifferential)
      (partials := partials)
      (domain := domain)
      (integrandDomain := integrandDomain)
      (integrandValue := integrandValue)
      (first := first)
      (last := last)
      (whole := whole)
      (wholeAdmitted := wholeAdmitted)
      (output := output)
      (outputOriginal := outputOriginal)
      (geometric := geometric)
      (geometricOriginal := geometricOriginal)
      (meaning := meaning)
      (_meaningOriginal := _meaningOriginal)
      (sourceStart := sourceStart)
      (rightStart := rightStart)
      (compared := compared)
      (_comparedOriginal := _comparedOriginal)
      (leftStart := leftStart)
      (target := target)
      (budget := budget)) same.symm) :
    { actual : Equivalence.Comparison (Name.Sampling.approximation output.name)
        (Name.Sampling.approximation targetHead.name) leftStart rightStart target //
      ComparisonOriginal (scale := scale) (horizontal := horizontal) (differential := differential)
        output targetHead leftStart rightStart target actual } :=
  ⟨comparison, comparison_original_ofFactory
    (integrand := integrand)
    (lower := lower)
    (upper := upper)
    (numeratorBound := numeratorBound)
    (saved := saved)
    (current := current)
    (values := values)
    (initial := initial)
    (initialOriginal := initialOriginal)
    (expression := expression)
    (expressionOriginal := expressionOriginal)
    (floor := floor)
    (secantBound := secantBound)
    (valueBound := valueBound)
    (bounds := bounds)
    (epsilon := epsilon)
    (positive := positive)
    (paid := paid)
    (savedOriginal := savedOriginal)
    (sources := sources)
    (indices := indices)
    (inventory := inventory)
    (circleDifferential := circleDifferential)
    (partials := partials)
    (domain := domain)
    (integrandDomain := integrandDomain)
    (integrandValue := integrandValue)
    (first := first)
    (last := last)
    (whole := whole)
    (wholeAdmitted := wholeAdmitted)
    (output := output)
    (outputOriginal := outputOriginal)
    (geometric := geometric)
    (geometricOriginal := geometricOriginal)
    (meaning := meaning)
    (_meaningOriginal := _meaningOriginal)
    (sourceStart := sourceStart)
    (rightStart := rightStart)
    (compared := compared)
    (_comparedOriginal := _comparedOriginal)
    (leftStart := leftStart)
    (target := target)
    (budget := budget)
    (targetHead := targetHead)
    (same := same)
    (comparison := comparison)
    (factory := factory)⟩

/-- The certified paid comparison adopter returns the entire supplied original comparison unchanged. -/
theorem comparison_ofFactory_value
    (integrand : RationalPolynomial) (lower upper numeratorBound : Rational)
    (saved : Word.Bank scale horizontal differential) (current : Nat)
    (values : Word.At scale horizontal differential Grid.unitInterval)
    (initial : Rational)
    (initialOriginal : initial = scale.eval (Point.environment (map.eval ⟨0, 0⟩)))
    (expression : RationalPolynomial) (expressionOriginal : expression = Step.angularExpression scale map)
    (floor secantBound valueBound : Rational)
    (bounds : Word.UnitBounds scale map expression floor secantBound valueBound)
    (epsilon : Rational) (positive : 0 < epsilon)
    (paid : Word.Bank.Paid saved current
      (initial ^ 2 * (4 * Word.refinementScale floor secantBound valueBound))
      (initial ^ 2 * (epsilon / 512)))
    (savedOriginal : saved = (Word.Bank.ofUnit values).advance current)
    (sources : Sources paid.bank integrand lower upper numeratorBound)
    (indices : List (Word.Path.Index paid.bank)) (inventory : indices = List.ofFn (fun index => index))
    (circleDifferential : (Circle.circle 1).Differential)
    (partials : Field.Expressions (Field.conformal (RationalFunction.mul scale scale)))
    (domain : ∀ time, 0 ≤ time → time ≤ 1 → Step.Domain scale map time)
    (integrandDomain : ∀ time : Rational, 0 ≤ time → time ≤ 1 → integrand.Defined ⟨time, 0⟩)
    (integrandValue : ∀ time : Rational, 0 ≤ time → time ≤ 1 →
      integrand.eval ⟨time, 0⟩ = (⟨Conformal.Square.curveAngular scale differential time, 0⟩ : Canonical))
    (first : Word.Observations sources.connectionProgram indices)
    (last : Word.Observations sources.angularProgram indices)
    (whole : RefinementProgram) (wholeAdmitted : whole.Admits (fun time => integrand.eval ⟨time, 0⟩))
    (output : CoherentNamed) (outputOriginal : output = whole.output)
    (geometric : GeometricApproximation) (geometricOriginal : geometric = whole.geometric)
    (meaning : Equivalence.NamedEquivalent output.name first.output.name)
    (_meaningOriginal : WholeOriginal sources indices inventory integrandDomain integrandValue first.output
      whole wholeAdmitted output outputOriginal geometric geometricOriginal meaning)
    (sourceStart rightStart : Nat)
    (compared : Equivalence.Comparison (Name.Sampling.approximation first.output.name)
      (Name.Sampling.approximation last.output.name) 0 rightStart epsilon)
    (_comparedOriginal : compared = compare_source_ofObservations values initial initialOriginal
      expression expressionOriginal floor secantBound valueBound bounds epsilon positive paid savedOriginal
      sources indices inventory circleDifferential partials domain integrandDomain integrandValue
      first last sourceStart 0 rightStart)

    (leftStart : Nat) (target : Rational)
    (budget : 2 * (epsilon + epsilon) = target)
    (targetHead : CoherentNamed) (same : targetHead = last.output)
    (comparison : Equivalence.Comparison (Name.Sampling.approximation output.name)
      (Name.Sampling.approximation targetHead.name) leftStart rightStart target)
    (factory : comparison = Eq.ndrec (motive := fun head : CoherentNamed =>
      Equivalence.Comparison (Name.Sampling.approximation output.name)
        (Name.Sampling.approximation head.name) leftStart rightStart target)
    (compare_whole_ofObservations
      (values := values)
      (initial := initial)
      (initialOriginal := initialOriginal)
      (expression := expression)
      (expressionOriginal := expressionOriginal)
      (floor := floor)
      (secantBound := secantBound)
      (valueBound := valueBound)
      (bounds := bounds)
      (epsilon := epsilon)
      (positive := positive)
      (paid := paid)
      (savedOriginal := savedOriginal)
      (sources := sources)
      (indices := indices)
      (inventory := inventory)
      (circleDifferential := circleDifferential)
      (partials := partials)
      (domain := domain)
      (integrandDomain := integrandDomain)
      (integrandValue := integrandValue)
      (first := first)
      (last := last)
      (whole := whole)
      (wholeAdmitted := wholeAdmitted)
      (output := output)
      (outputOriginal := outputOriginal)
      (geometric := geometric)
      (geometricOriginal := geometricOriginal)
      (meaning := meaning)
      (_meaningOriginal := _meaningOriginal)
      (sourceStart := sourceStart)
      (rightStart := rightStart)
      (compared := compared)
      (_comparedOriginal := _comparedOriginal)
      (leftStart := leftStart)
      (target := target)
      (budget := budget)) same.symm) :
    (comparison_ofFactory
    (integrand := integrand)
    (lower := lower)
    (upper := upper)
    (numeratorBound := numeratorBound)
    (saved := saved)
    (current := current)
    (values := values)
    (initial := initial)
    (initialOriginal := initialOriginal)
    (expression := expression)
    (expressionOriginal := expressionOriginal)
    (floor := floor)
    (secantBound := secantBound)
    (valueBound := valueBound)
    (bounds := bounds)
    (epsilon := epsilon)
    (positive := positive)
    (paid := paid)
    (savedOriginal := savedOriginal)
    (sources := sources)
    (indices := indices)
    (inventory := inventory)
    (circleDifferential := circleDifferential)
    (partials := partials)
    (domain := domain)
    (integrandDomain := integrandDomain)
    (integrandValue := integrandValue)
    (first := first)
    (last := last)
    (whole := whole)
    (wholeAdmitted := wholeAdmitted)
    (output := output)
    (outputOriginal := outputOriginal)
    (geometric := geometric)
    (geometricOriginal := geometricOriginal)
    (meaning := meaning)
    (_meaningOriginal := _meaningOriginal)
    (sourceStart := sourceStart)
    (rightStart := rightStart)
    (compared := compared)
    (_comparedOriginal := _comparedOriginal)
    (leftStart := leftStart)
    (target := target)
    (budget := budget)
    (targetHead := targetHead)
    (same := same)
    (comparison := comparison)
    (factory := factory)).val = comparison := by
  rfl

end Sources

end Purelib.Geometry.Plane.Metric.Connection.Transport.Boundary

public section

namespace Purelib.Geometry.Plane.Metric.Connection.Transport.Boundary.Sources

section

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Rational.Plane

/-- Original numeric connection values retain the same admitted physical points at unit-row parameters. -/
abbrev FramedValues {Item : Type} {metric : Field} {partials : Field.Expressions metric}
    (expressions : Connection.Expressions metric partials) (points : Item → Rational → Point Rational)
    (admitted : ∀ item parameter, 0 ≤ parameter → parameter ≤ 1 → metric.Admitted (points item parameter)) :=
  ∀ item parameter (lower : 0 ≤ parameter) (upper : parameter ≤ 1),
    Connection.Values expressions (points item parameter) (admitted item parameter lower upper)

open Purelib.Geometry.Plane.Point.Vector (transform)

/-- A genuine retained metric frame pays its rational-form and image angular coefficients with the sharp residual bound.

The supplied scaled form, original numeric connection and both curve jets
identify the two actual coefficients. The same positive quadratic parameter,
field quadrance floor and signed interval normalize the complete covariant
residual. The frame density readback is explicit; no image, frame, source or
observation cache is constructed.
-/
theorem frame_coefficient_normSq_le
    {metric : Field} {partials : Field.Expressions metric} {expressions : Connection.Expressions metric partials}
    {curvature : Curvature.Expressions expressions} {density : RationalFunction 2} {quadratic : Rational}
    {factor : Field.DeterminantFactor.Factorization metric quadratic density}
    (scaled : Scaled curvature factor) {sourceCurve : RationalCurve}
    (sourceDifferential : sourceCurve.Differential) {imageCurve : RationalCurve} {start stop : Rational}
    (image : Prepared imageCurve start stop) (parameter time : Rational)
    (timeOriginal : start + (stop - start) * parameter = time)
    (point : Point Rational) (admitted : metric.Admitted point)
    (values : Connection.Values expressions point admitted)
    (pointOriginal : (⟨(sourceCurve.point time).re, (sourceCurve.point time).im⟩ : Point Rational) = point)
    (parameterMap : Pair.ParameterMap Rational values.data.form.determinant quadratic)
    (frame : Gram.Frame values.data.form parameterMap (⟨1, 0⟩ : Point Rational))
    (densityOriginal : frame.map.matrix.d = density.eval (Point.environment point))
    (velocity value derivative : Point Rational)
    (velocityOriginal : (⟨(sourceDifferential.tangent time).re,
      (sourceDifferential.tangent time).im⟩ : Point Rational) = velocity)
    (nonzero : value ≠ ⟨0, 0⟩)
    (positionOriginal : image.position quadratic time =
      (⟨(transform frame.map.matrix value).x, (transform frame.map.matrix value).y⟩ : Pair Rational quadratic))
    (tangentOriginal : image.tangent quadratic time =
      (⟨(transform (Frame.variation values.connection frame velocity) value).x +
          (transform frame.map.matrix derivative).x,
        (transform (Frame.variation values.connection frame velocity) value).y +
          (transform frame.map.matrix derivative).y⟩ : Pair Rational quadratic))
    (floor allowance : Rational) (quadraticPositive : 0 < quadratic) (floorPositive : 0 < floor)
    (fieldFloor : floor ≤ values.data.form.quadrance value)
    (residualPaid : (stop - start) ^ 2 * values.data.form.quadrance
      (values.connection.covariantDerivative velocity value derivative) ≤ allowance) :
    Norm.Basic.normSq
      (RationalForm.coefficient scaled.forms sourceCurve sourceDifferential time *
        (⟨stop - start, 0⟩ : Canonical) - (-1 : Canonical) * image.turningCoefficient quadratic parameter) ≤
      allowance / (quadratic * floor) := by
  have bound := Frame.turning_source_normSq_le values.connection parameterMap frame velocity value derivative
    nonzero (stop - start) floor allowance quadraticPositive floorPositive fieldFloor residualPaid
  have coefficient := scaled.forms_value (differential := values.differential) velocity
  have source : RationalForm.coefficient scaled.forms sourceCurve sourceDifferential time =
      (⟨(frame.map.matrix.d / values.data.form.matrix.a) * (values.connection.along velocity).c,
        0⟩ : Canonical) := by
    change (⟨RationalForm.value scaled.forms _ _, 0⟩ : Canonical) = _
    rewrite [pointOriginal, velocityOriginal, coefficient, densityOriginal]
    rfl
  rewrite [source]
  dsimp only [Prepared.turningCoefficient]
  rewrite [timeOriginal, positionOriginal, tangentOriginal]
  have scalar (width omega eta : Rational) :
      (⟨omega, 0⟩ : Canonical) * ⟨width, 0⟩ - (-1 : Canonical) * ⟨width * eta, 0⟩ =
        ⟨width * omega, 0⟩ - ⟨-width * eta, 0⟩ := by
    apply Canonical.ext <;>
      simp only [-eq_self, -iff_self, Basic.sub_re, Basic.sub_im, Basic.mul_re, Basic.mul_im,
        Basic.neg_re, Basic.neg_im, Basic.one_re, Basic.one_im] <;> ring1
  exact (congrArg Norm.Basic.normSq (scalar _ _ _)).trans_le bound

open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Integration
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Algebra.FiniteSum.Rational

/-- Original frame maps retain each row's actual metric datum and the same quadratic parameter. -/
abbrev FrameMaps {Item : Type} {metric : Field} {partials : Field.Expressions metric}
    {expressions : Connection.Expressions metric partials} (points : Item → Rational → Point Rational)
    (admitted : ∀ item parameter, 0 ≤ parameter → parameter ≤ 1 → metric.Admitted (points item parameter))
    (numeric : FramedValues expressions points admitted) (quadratic : Rational) :=
  ∀ item parameter (lower : 0 ≤ parameter) (upper : parameter ≤ 1),
    Pair.ParameterMap Rational (numeric item parameter lower upper).data.form.determinant quadratic

/-- Actual frame rows retain source and field jets with their original covariant residual payment.

The metric and image are independent original owners. Their genuine
position and first-jet equations bind the supplied frame, while its density
reading binds the local determinant factorization. The positive field
floor and signed-width residual bound concern the same physical field.
No coefficient discrepancy or output comparison is an assumption.
-/
@[expose] def FrameBounds
    {Item : Type} {metric : Field} {partials : Field.Expressions metric}
    {expressions : Connection.Expressions metric partials} {quadratic : Rational}
    (density : RationalFunction 2) {sourceCurve : RationalCurve}
    (sourceDifferential : sourceCurve.Differential) (intervals : Item → Partition.Interval)
    (imageCurves : Item → RationalCurve)
    (images : ∀ item, Prepared (imageCurves item) (intervals item).start (intervals item).finish)
    (fieldCurves : Item → RationalCurve)
    (fields : ∀ item, Prepared (fieldCurves item) (intervals item).start (intervals item).finish)
    (points velocities : Item → Rational → Point Rational)
    (admitted : ∀ item parameter, 0 ≤ parameter → parameter ≤ 1 → metric.Admitted (points item parameter))
    (numeric : FramedValues expressions points admitted)
    (parameterMaps : FrameMaps points admitted numeric quadratic)
    (frames : ∀ item parameter lower upper, Gram.Frame (numeric item parameter lower upper).data.form
      (parameterMaps item parameter lower upper) (⟨1, 0⟩ : Point Rational))
    (floor allowance : Item → Rational) : Prop :=
  ∀ item parameter (lower : 0 ≤ parameter) (upper : parameter ≤ 1),
    let width := (intervals item).finish - (intervals item).start
    let time := (intervals item).start + width * parameter
    let actual := numeric item parameter lower upper
    let frame := frames item parameter lower upper
    let velocity := velocities item parameter
    let value : Point Rational := ⟨((fieldCurves item).point time).re, ((fieldCurves item).point time).im⟩
    let derivative : Point Rational :=
      ⟨((fields item).differential.tangent time).re, ((fields item).differential.tangent time).im⟩
    sourceCurve.denominatorAt time ≠ 0 ∧ (imageCurves item).denominatorAt time ≠ 0 ∧
    (fieldCurves item).denominatorAt time ≠ 0 ∧
    (⟨(sourceCurve.point time).re, (sourceCurve.point time).im⟩ : Point Rational) = points item parameter ∧
    (⟨(sourceDifferential.tangent time).re, (sourceDifferential.tangent time).im⟩ : Point Rational) = velocity ∧
    value ≠ ⟨0, 0⟩ ∧ frame.map.matrix.d = density.eval (Point.environment (points item parameter)) ∧
    (images item).position quadratic time =
      (⟨(transform frame.map.matrix value).x, (transform frame.map.matrix value).y⟩ : Pair Rational quadratic) ∧
    (images item).tangent quadratic time =
      (⟨(transform (Frame.variation actual.connection frame velocity) value).x +
          (transform frame.map.matrix derivative).x,
        (transform (Frame.variation actual.connection frame velocity) value).y +
          (transform frame.map.matrix derivative).y⟩ : Pair Rational quadratic) ∧
    0 < floor item ∧ floor item ≤ actual.data.form.quadrance value ∧
    width ^ 2 * actual.data.form.quadrance
      (actual.connection.covariantDerivative velocity value derivative) ≤ allowance item

/-- Genuine local frame jets derive every signed angular coefficient payment in the original row word. -/
theorem frame_coefficients_le
    {Item : Type} {metric : Field} {partials : Field.Expressions metric}
    {expressions : Connection.Expressions metric partials} {curvature : Curvature.Expressions expressions}
    {density : RationalFunction 2} {quadratic : Rational}
    {factor : Field.DeterminantFactor.Factorization metric quadratic density}
    (scaled : Scaled curvature factor) {sourceCurve : RationalCurve}
    (sourceDifferential : sourceCurve.Differential) (intervals : Item → Partition.Interval)
    (imageCurves : Item → RationalCurve)
    (images : ∀ item, Prepared (imageCurves item) (intervals item).start (intervals item).finish)
    (fieldCurves : Item → RationalCurve)
    (fields : ∀ item, Prepared (fieldCurves item) (intervals item).start (intervals item).finish)
    (points velocities : Item → Rational → Point Rational)
    (admitted : ∀ item parameter, 0 ≤ parameter → parameter ≤ 1 → metric.Admitted (points item parameter))
    (numeric : FramedValues expressions points admitted)
    (parameterMaps : FrameMaps points admitted numeric quadratic)
    (frames : ∀ item parameter lower upper, Gram.Frame (numeric item parameter lower upper).data.form
      (parameterMaps item parameter lower upper) (⟨1, 0⟩ : Point Rational))
    (floor allowance : Item → Rational) (quadraticPositive : 0 < quadratic)
    (bounds : FrameBounds density sourceDifferential intervals imageCurves images fieldCurves fields points velocities
      admitted numeric parameterMaps frames floor allowance) :
    ∀ item parameter, 0 ≤ parameter → parameter ≤ 1 →
      Norm.Basic.normSq
        (RationalForm.coefficient scaled.forms sourceCurve sourceDifferential
          ((intervals item).start + ((intervals item).finish - (intervals item).start) * parameter) *
          (⟨(intervals item).finish - (intervals item).start, 0⟩ : Canonical) -
          (-1 : Canonical) * (images item).turningCoefficient quadratic parameter) ≤
        allowance item / (quadratic * floor item) := by
  intro item parameter lower upper
  rcases bounds item parameter lower upper with
    ⟨sourceDefined, imageDefined, fieldDefined, pointOriginal, velocityOriginal, nonzero, densityOriginal,
      positionOriginal, tangentOriginal, floorPositive, fieldFloor, residualPaid⟩
  exact frame_coefficient_normSq_le scaled sourceDifferential (images item) parameter _ rfl
    (points item parameter) (admitted item parameter lower upper) (numeric item parameter lower upper)
    pointOriginal (parameterMaps item parameter lower upper) (frames item parameter lower upper) densityOriginal
    (velocities item parameter) _ _ velocityOriginal nonzero positionOriginal tangentOriginal
    (floor item) (allowance item) quadraticPositive floorPositive fieldFloor residualPaid

/-- Pay the same retained physical source word through actual local metric frames and genuine field residuals.

The original source and image programmes, complete observations and saved
ordered fold remain unchanged. Frame jets derive their coefficient budget;
the original finite-chain engine pays the comparison. Arbitrary positive
quadratic parameters and signed intervals are retained. This operation
requires actual field jets and residual payments; it does not construct a
transport field in an arbitrary curved metric.
-/
def compare_frame_ofObservedFold
    {Item : Type} {metric : Field} {partials : Field.Expressions metric}
    {expressions : Connection.Expressions metric partials} {curvature : Curvature.Expressions expressions}
    {density : RationalFunction 2} {quadratic : Rational}
    {factor : Field.DeterminantFactor.Factorization metric quadratic density}
    (scaled : Scaled curvature factor) {sourceCurve : RationalCurve}
    (sourceDifferential : sourceCurve.Differential) (intervals : Item → Partition.Interval)
    (imageCurves : Item → RationalCurve)
    (images : ∀ item, Prepared (imageCurves item) (intervals item).start (intervals item).finish)
    (fieldCurves : Item → RationalCurve)
    (fields : ∀ item, Prepared (fieldCurves item) (intervals item).start (intervals item).finish)
    (points velocities : Item → Rational → Point Rational)
    (admitted : ∀ item parameter, 0 ≤ parameter → parameter ≤ 1 → metric.Admitted (points item parameter))
    (numeric : FramedValues expressions points admitted)
    (parameterMaps : FrameMaps points admitted numeric quadratic)
    (frames : ∀ item parameter lower upper, Gram.Frame (numeric item parameter lower upper).data.form
      (parameterMaps item parameter lower upper) (⟨1, 0⟩ : Point Rational))
    (floor allowance : Item → Rational) (quadraticPositive : 0 < quadratic)
    (bounds : FrameBounds density sourceDifferential intervals imageCurves images fieldCurves fields points velocities
      admitted numeric parameterMaps frames floor allowance)
    {source : RefinementProgram}
    (sourceAdmitted : source.Admits (RationalForm.coefficient scaled.forms sourceCurve sourceDifferential))
    (programs : Item → RefinementProgram)
    (programsAdmitted : ∀ item, (programs item).Admits (fun parameter =>
      (-1 : Canonical) * (images item).turningCoefficient quadratic parameter))
    (items : List Item) (chain : Partition.Interval.Chain 0 1 (items.map intervals))
    (inside : ∀ item parameter, 0 ≤ parameter → parameter ≤ 1 →
      0 ≤ (intervals item).start + ((intervals item).finish - (intervals item).start) * parameter ∧
        (intervals item).start + ((intervals item).finish - (intervals item).start) * parameter ≤ 1)
    (sourceOutput : CoherentNamed) (sourceOutputOriginal : sourceOutput = source.output)
    (whole : source.Observation) (observations : ∀ item, (programs item).Observation)
    (fold : Sum.ObservedFold (fun item => (observations item).output)
      (fun item => (observations item).geometric) items)
    (scale totalError : Rational) (scaleNonnegative : 0 ≤ scale)
    (scaleOriginal : scale = (items.length : Rational) * Squares.coordinateSum (items.map (fun item =>
      8 * (((intervals item).finish - (intervals item).start) ^ 2 * source.errorScale +
        (programs item).errorScale))))
    (errorOriginal : totalError = 8 * (items.length : Rational) *
      Squares.coordinateSum (items.map (fun item => allowance item / (quadratic * floor item))))
    (epsilon : Rational) (positive : 0 < epsilon) (paid : totalError ≤ epsilon / 512)
    (sourceStart leftStart rightStart : Nat) :
    Equivalence.Comparison (Name.Sampling.approximation sourceOutput.name)
      (Name.Sampling.approximation fold.value.name) leftStart rightStart epsilon := by
  let width := fun item => (intervals item).finish - (intervals item).start
  let time := fun item parameter => (intervals item).start + width item * parameter
  have affine := Partition.Interval.Chain.affine_data intervals items chain
  have originalChain : Partition.Interval.Chain 0 1
      (items.map (fun item => (⟨time item 0, time item 1⟩ : Partition.Interval))) := affine.1
  exact RefinementProgram.Admits.chain_reparameterization_comparison_ofObservedFold
    sourceAdmitted programs items time (fun item _ => width item) originalChain
    (fun item => width item ^ 2) (fun item => width item ^ 2) (fun _ => 0)
    (fun item parameter => (-1 : Canonical) * (images item).turningCoefficient quadratic parameter) programsAdmitted
    (fun item => allowance item / (quadratic * floor item))
    (frame_coefficients_le scaled sourceDifferential intervals imageCurves images fieldCurves fields points velocities
      admitted numeric parameterMaps frames floor allowance quadraticPositive bounds) inside
    (fun item => Fraction.Order.Arithmetic.sq_nonneg_direct (width item))
    (fun _ => Fraction.Order.Basic.le_refl 0)
    (fun item _ _ _ => Fraction.Order.Basic.le_refl (width item ^ 2))
    (by
      intro item x y _ _ _ _
      exact (congrArg (fun value : Rational => value ^ 2) (affine.2.1 item x y)).trans_le
        ((Fraction.Field.mul_pow_direct _ _ 2).trans_le (Fraction.Order.Basic.le_refl _)))
    (by
      intro item x y _ _ _ _
      exact (congrArg (fun value : Rational => value ^ 2) (affine.2.2 item x y)).trans_le
        ((show (0 : Rational) ^ 2 = 0 by decide).trans_le
          ((Fraction.Field.zero_mul_direct _).symm.trans_le (Fraction.Order.Basic.le_refl _))))
    sourceOutput sourceOutputOriginal whole observations fold scale totalError scaleNonnegative
    scaleOriginal errorOriginal epsilon positive paid sourceStart leftStart rightStart

/-- A saved comparison retains its exact general-frame source factory and all original physical jet witnesses.

Only erased witnesses bind the completed comparison to the original
programmes, local metric factorization, genuine frame jets, residual
payments and supplied observation fold. No curve, field, programme,
observation or comparison is constructed by this proposition.
-/
def FrameComparisonOriginal {metric : Field} {sourceCurve : RationalCurve}
    (sourceDifferential : sourceCurve.Differential) (source : RefinementProgram)
    (output target : CoherentNamed) (leftStart rightStart : Nat) (epsilon : Rational)
    (comparison : Equivalence.Comparison (Name.Sampling.approximation output.name)
      (Name.Sampling.approximation target.name) leftStart rightStart epsilon) : Prop :=
  ∃ (partials : Field.Expressions metric) (expressions : Connection.Expressions metric partials)
    (curvature : Curvature.Expressions expressions) (density : RationalFunction 2) (quadratic : Rational)
    (factor : Field.DeterminantFactor.Factorization metric quadratic density) (scaled : Scaled curvature factor)
    (count : Nat) (intervals : Fin count → Partition.Interval) (imageCurves : Fin count → RationalCurve)
    (images : ∀ item, Prepared (imageCurves item) (intervals item).start (intervals item).finish)
    (fieldCurves : Fin count → RationalCurve)
    (fields : ∀ item, Prepared (fieldCurves item) (intervals item).start (intervals item).finish)
    (points velocities : Fin count → Rational → Point Rational)
    (admitted : ∀ item parameter, 0 ≤ parameter → parameter ≤ 1 → metric.Admitted (points item parameter))
    (numeric : FramedValues expressions points admitted)
    (parameterMaps : FrameMaps points admitted numeric quadratic)
    (frames : ∀ item parameter lower upper, Gram.Frame (numeric item parameter lower upper).data.form
      (parameterMaps item parameter lower upper) (⟨1, 0⟩ : Point Rational))
    (floor allowance : Fin count → Rational) (quadraticPositive : 0 < quadratic)
    (bounds : FrameBounds density sourceDifferential intervals imageCurves images fieldCurves fields points velocities
      admitted numeric parameterMaps frames floor allowance)
    (sourceAdmitted : source.Admits (RationalForm.coefficient scaled.forms sourceCurve sourceDifferential))
    (programs : Fin count → RefinementProgram)
    (programsAdmitted : ∀ item, (programs item).Admits (fun parameter =>
      (-1 : Canonical) * (images item).turningCoefficient quadratic parameter))
    (items : List (Fin count)) (chain : Partition.Interval.Chain 0 1 (items.map intervals))
    (inside : ∀ item parameter, 0 ≤ parameter → parameter ≤ 1 →
      0 ≤ (intervals item).start + ((intervals item).finish - (intervals item).start) * parameter ∧
        (intervals item).start + ((intervals item).finish - (intervals item).start) * parameter ≤ 1)
    (outputOriginal : output = source.output) (whole : source.Observation)
    (observations : ∀ item, (programs item).Observation)
    (fold : Sum.ObservedFold (fun item => (observations item).output)
      (fun item => (observations item).geometric) items)
    (scale totalError : Rational) (scaleNonnegative : 0 ≤ scale)
    (scaleOriginal : scale = (items.length : Rational) * Squares.coordinateSum (items.map (fun item =>
      8 * (((intervals item).finish - (intervals item).start) ^ 2 * source.errorScale +
        (programs item).errorScale))))
    (errorOriginal : totalError = 8 * (items.length : Rational) *
      Squares.coordinateSum (items.map (fun item => allowance item / (quadratic * floor item))))
    (positive : 0 < epsilon) (paid : totalError ≤ epsilon / 512) (sourceStart : Nat)
    (same : target = fold.value),
    comparison = Eq.ndrec (motive := fun head : CoherentNamed =>
      Equivalence.Comparison (Name.Sampling.approximation output.name)
        (Name.Sampling.approximation head.name) leftStart rightStart epsilon)
      (compare_frame_ofObservedFold scaled sourceDifferential intervals imageCurves images fieldCurves fields
        points velocities admitted numeric parameterMaps frames floor allowance quadraticPositive bounds
        sourceAdmitted programs programsAdmitted items chain inside output outputOriginal whole observations fold
        scale totalError scaleNonnegative scaleOriginal errorOriginal epsilon positive paid
        sourceStart leftStart rightStart) same.symm

/-- Certify the same completed general-frame comparison from its exact original paid factory. -/
theorem frame_comparison_original_ofFactory
    {count : Nat} {metric : Field} {partials : Field.Expressions metric}
    {expressions : Connection.Expressions metric partials} {curvature : Curvature.Expressions expressions}
    {density : RationalFunction 2} {quadratic : Rational}
    {factor : Field.DeterminantFactor.Factorization metric quadratic density}
    (scaled : Scaled curvature factor) {sourceCurve : RationalCurve}
    (sourceDifferential : sourceCurve.Differential) (intervals : Fin count → Partition.Interval)
    (imageCurves : Fin count → RationalCurve)
    (images : ∀ item, Prepared (imageCurves item) (intervals item).start (intervals item).finish)
    (fieldCurves : Fin count → RationalCurve)
    (fields : ∀ item, Prepared (fieldCurves item) (intervals item).start (intervals item).finish)
    (points velocities : Fin count → Rational → Point Rational)
    (admitted : ∀ item parameter, 0 ≤ parameter → parameter ≤ 1 → metric.Admitted (points item parameter))
    (numeric : FramedValues expressions points admitted)
    (parameterMaps : FrameMaps points admitted numeric quadratic)
    (frames : ∀ item parameter lower upper, Gram.Frame (numeric item parameter lower upper).data.form
      (parameterMaps item parameter lower upper) (⟨1, 0⟩ : Point Rational))
    (floor allowance : Fin count → Rational) (quadraticPositive : 0 < quadratic)
    (bounds : FrameBounds density sourceDifferential intervals imageCurves images fieldCurves fields points velocities
      admitted numeric parameterMaps frames floor allowance)
    {source : RefinementProgram}
    (sourceAdmitted : source.Admits (RationalForm.coefficient scaled.forms sourceCurve sourceDifferential))
    (programs : Fin count → RefinementProgram)
    (programsAdmitted : ∀ item, (programs item).Admits (fun parameter =>
      (-1 : Canonical) * (images item).turningCoefficient quadratic parameter))
    (items : List (Fin count)) (chain : Partition.Interval.Chain 0 1 (items.map intervals))
    (inside : ∀ item parameter, 0 ≤ parameter → parameter ≤ 1 →
      0 ≤ (intervals item).start + ((intervals item).finish - (intervals item).start) * parameter ∧
        (intervals item).start + ((intervals item).finish - (intervals item).start) * parameter ≤ 1)
    (sourceOutput : CoherentNamed) (sourceOutputOriginal : sourceOutput = source.output)
    (whole : source.Observation) (observations : ∀ item, (programs item).Observation)
    (fold : Sum.ObservedFold (fun item => (observations item).output)
      (fun item => (observations item).geometric) items)
    (scale totalError : Rational) (scaleNonnegative : 0 ≤ scale)
    (scaleOriginal : scale = (items.length : Rational) * Squares.coordinateSum (items.map (fun item =>
      8 * (((intervals item).finish - (intervals item).start) ^ 2 * source.errorScale +
        (programs item).errorScale))))
    (errorOriginal : totalError = 8 * (items.length : Rational) *
      Squares.coordinateSum (items.map (fun item => allowance item / (quadratic * floor item))))
    (epsilon : Rational) (positive : 0 < epsilon) (paid : totalError ≤ epsilon / 512)
    (sourceStart leftStart rightStart : Nat)
    (target : CoherentNamed) (same : target = fold.value)
    (comparison : Equivalence.Comparison (Name.Sampling.approximation sourceOutput.name)
      (Name.Sampling.approximation target.name) leftStart rightStart epsilon)
    (factory : comparison = Eq.ndrec (motive := fun head : CoherentNamed =>
      Equivalence.Comparison (Name.Sampling.approximation sourceOutput.name)
        (Name.Sampling.approximation head.name) leftStart rightStart epsilon)
      (compare_frame_ofObservedFold scaled sourceDifferential intervals imageCurves images fieldCurves fields
        points velocities admitted numeric parameterMaps frames floor allowance quadraticPositive bounds
        sourceAdmitted programs programsAdmitted items chain inside sourceOutput sourceOutputOriginal
        whole observations fold scale totalError scaleNonnegative scaleOriginal errorOriginal epsilon positive paid
        sourceStart leftStart rightStart) same.symm) :
    FrameComparisonOriginal (metric := metric) sourceDifferential source sourceOutput target
      leftStart rightStart epsilon comparison := by
  exact ⟨_, _, _, _, _, _, scaled, count, intervals, imageCurves, images, fieldCurves, fields,
    points, velocities, admitted, numeric, parameterMaps, frames, floor, allowance, quadraticPositive,
    bounds, sourceAdmitted, programs, programsAdmitted, items, chain, inside, sourceOutputOriginal,
    whole, observations, fold, scale, totalError, scaleNonnegative, scaleOriginal, errorOriginal,
    positive, paid, sourceStart, same, factory⟩

end

end Purelib.Geometry.Plane.Metric.Connection.Transport.Boundary.Sources

end
