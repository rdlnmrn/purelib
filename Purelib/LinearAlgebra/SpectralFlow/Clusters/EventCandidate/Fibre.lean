module

public import Purelib.LinearAlgebra.SpectralFlow.Clusters.EventCandidate.Bounds
public import Purelib.LinearAlgebra.SpectralFlow.Clusters.QuadraticEvent
import Purelib.Approximation.Gaussian.Geometric.Zero
import Purelib.Approximation.Gaussian.Division.Obstruction.Zero
import Purelib.Approximation.Gaussian.Name.Apart.Exact
import Purelib.Data.Rat.Fraction.Order.Arithmetic
meta import Purelib.Elab.ConstructiveInjectivity

/-! Quantitative candidate residuals from original coherent characteristic fibres. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Clusters

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.LinearAlgebra.Matrix.Determinant.Coherent (Reading)
open Purelib.LinearAlgebra.Matrix.Hermitian.Path (RawPiece RootIsolationInventory FactorRootCaches IsolationRootCaches)
open Purelib.LinearAlgebra.PolynomialMatrix.Characteristic (CoefficientCache ResultIndex RootIndex)
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Approximation.Gaussian (Residual)
open Purelib.Polynomial.Approximation.Gaussian.Localization (Preparation)
open Purelib.Polynomial.Dense.Gaussian.Coefficient.Progressive.Table (CoefficientTable)
open Purelib.Riemann.RootContinuation.CoherentRoot (GaussianPolynomial Box WindingOneTrack CertifiedName)
open Purelib.RootIsolation

/-- A zero-dimensional characteristic fibre cannot be operationally zero.

Its original characteristic tail is empty, so the retained reading is exact
one for every spectral reading and parameter source. -/
theorem characteristicFibre_zero_dimension
    {piece : RawPiece 0} {cache : CoefficientCache piece}
    (view : NormalizedCache cache) (parameter : CoherentNamed)
    (source : Purelib.Approximation.Gaussian.Geometric.GeometricApproximation)
    (agreement : Equivalence.NamedEquivalent parameter.name source.toApproximation.toNamed)
    (table : CoefficientTable) (tableEq : table = progressiveTail view parameter) (spectral : Reading)
    (zero : Equivalence.NamedEquivalent
      (characteristicReadingAt view parameter source agreement table tableEq spectral).channel.name
      (CoherentNamed.Coherence.exact 0).name) : False := by
  rw [characteristicReadingAt_zero_dimension] at zero
  exact Purelib.Approximation.Gaussian.Division.Obstruction.Zero.ZeroIdentity.incompatible_apart zero
    (Purelib.Approximation.Gaussian.Name.Apart.Exact.exactApart 1
      Purelib.Data.Gaussian.BoundaryCanonical.one_ne_zero)

/-- View the original candidate isolation through its polynomial inventory without rerunning isolation.

The positive branch reuses the factor-root cache retained by the candidate source. -/
@[expose] def EventCandidateSource.isolationInventory {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    (source : EventCandidateSource root view input) : RootIsolationInventory source.pencil.polynomial := by
  refine ⟨source.isolation, source.pencilLaws.isolation_eq, ?_⟩
  have roots := source.roots
  cases branch : source.isolation with
  | zero _ => exact PUnit.unit
  | constant _ _ => exact PUnit.unit
  | positive _ _ _ _ =>
    rw [branch] at roots
    exact roots

/-- Read a root name from the original isolation result and its dependent cache. -/
private def isolationRootName {polynomial : GaussianPolynomial} :
    (result : FTA.Multiplicity.Basic.BoxResult polynomial) → IsolationRootCaches result →
      ResultIndex result → Name.Basic.Named
  | .zero _, _, index => nomatch index
  | .constant _ _, _, index => nomatch index
  | .positive _ _ _ _, roots, index => FactorRootCaches.name (roots.get index.factor) index.factorRoot

/-- Read a candidate's original cached root at its original isolation index. -/
def EventCandidateSource.rootName {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    (source : EventCandidateSource root view input) (index : ResultIndex source.isolation) : Name.Basic.Named :=
  isolationRootName source.isolationInventory.result source.isolationInventory.roots index

set_option genInjectivity false in
/-- The actual positive branch of one retained candidate isolation. -/
structure CandidatePositiveBranch {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    (source : EventCandidateSource root view input) where
  /-- The original positive preprocessing. -/
  preprocessing : Purelib.Polynomial.Dense.Gaussian.Squarefree.Decomposition.Compute.PositivePreprocessing
    source.pencil.polynomial
  /-- The original returned factors. -/
  factors : List FTA.Multiplicity.Basic.BoxFactor
  /-- The returned factor list is nonempty. -/
  nonempty : factors ≠ []
  /-- The returned factors retain their pairwise coprimality. -/
  pairwise : factors.Pairwise fun left right =>
    Purelib.Polynomial.Dense.Gaussian.Multiplicity.CoprimeRelation
      (Gaussian.Squarefree.Part.Factor.toPart left.factor) (Gaussian.Squarefree.Part.Factor.toPart right.factor)
  /-- The branch is exactly the original candidate isolation result. -/
  observed : source.isolation = .positive preprocessing factors nonempty pairwise

constructive_injectivity CandidatePositiveBranch

/-- Positive residual degree and the retained pencil's nonzero proof identify its actual positive branch. -/
def EventCandidateSource.positiveBranch {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    (source : EventCandidateSource root view input) (positive : 0 < source.pencil.polynomial.natDegree) :
    CandidatePositiveBranch source := by
  cases branch : source.isolation with
  | zero certificate =>
    have impossible := source.polynomial_nonzero
    rw [certificate] at impossible
    contradiction
  | constant _ degree =>
    rw [degree] at positive
    exact (Nat.lt_irrefl 0 positive).elim
  | positive preprocessing factors nonempty pairwise =>
    exact ⟨preprocessing, factors, nonempty, pairwise, branch⟩

/-- The result-index readback is the original cached root on its positive branch. -/
theorem EventCandidateSource.rootName_positive {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    (source : EventCandidateSource root view input) (branch : CandidatePositiveBranch source)
    (original : RootIndex branch.factors) :
    source.rootName (branch.observed.symm ▸ original) =
      FactorRootCaches.name
        ((source.isolationInventory.positiveRoots branch.preprocessing branch.factors branch.nonempty
          branch.pairwise branch.observed).get original.factor) original.factorRoot := by
  let inventory := source.isolationInventory
  have general : ∀ (result : FTA.Multiplicity.Basic.BoxResult source.pencil.polynomial)
      (roots : IsolationRootCaches result)
      (observed : result = .positive branch.preprocessing branch.factors branch.nonempty branch.pairwise),
      isolationRootName result roots (observed.symm ▸ original) =
        FactorRootCaches.name
          ((show FactorRootCaches branch.factors from by rw [observed] at roots; exact roots).get
            original.factor) original.factorRoot := by
    intro result roots observed
    cases observed
    rfl
  unfold EventCandidateSource.rootName RootIsolationInventory.positiveRoots
  exact general inventory.result inventory.roots branch.observed

section
variable {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
  {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
  {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}

set_option genInjectivity false in
/-- Branch, localization, selection and index-location laws for `CandidateLocation`. -/
structure CandidateLocationLaws
    (source : EventCandidateSource root view input) (spectral : Reading)
    (residual : Residual source.pencil.polynomial spectral.channel)
    (branch : CandidatePositiveBranch source)
    (preparation : Preparation source.pencil.polynomial residual.source)
    (selection : preparation.Selection)
    (located : (index : RootIndex branch.factors) ×' Equivalence.NamedEquivalent
      residual.source.toApproximation.toNamed
      (FactorRootCaches.name
        ((source.isolationInventory.positiveRoots branch.preprocessing branch.factors branch.nonempty
          branch.pairwise branch.observed).get index.factor) index.factorRoot)) : Prop where
  /-- The branch is computed from the residual's degree certificate. -/
  branch_eq : branch = source.positiveBranch residual.degreePositive
  /-- The preparation uses the original branch's decomposition and residual. -/
  preparation_eq : preparation = Preparation.ofDecomposition
    source.pencil.polynomial branch.preprocessing.decomposition residual.source residual.scale
    residual.scale_nonnegative residual.bound
  /-- The preparation retains that same decomposition. -/
  decomposition_eq : preparation.decomposition = branch.preprocessing.decomposition
  /-- The selection is computed on the retained preparation. -/
  selection_eq : selection = preparation.select
  /-- The location consumes precisely the retained preparation and selection. -/
  located_eq : located = source.isolationInventory.locateSourceIndex branch.observed preparation
    decomposition_eq selection

set_option genInjectivity false in
/-- A candidate residual located using its original isolation and retained localization work.

The preparation, stable selection and located branch index are computed once;
all comparisons refer to the supplied residual and the original root caches. -/
structure CandidateLocation
    (source : EventCandidateSource root view input) (spectral : Reading)
    (residual : Residual source.pencil.polynomial spectral.channel) where
  /-- The actual positive branch of the retained isolation. -/
  branch : CandidatePositiveBranch source
  /-- The localization of the same residual source. -/
  preparation : Preparation source.pencil.polynomial residual.source
  /-- The actual stable selection from the retained preparation. -/
  selection : preparation.Selection
  /-- The original factor/root index and comparison from the retained selection. -/
  located : (index : RootIndex branch.factors) ×' Equivalence.NamedEquivalent
    residual.source.toApproximation.toNamed
    (FactorRootCaches.name
      ((source.isolationInventory.positiveRoots branch.preprocessing branch.factors branch.nonempty
        branch.pairwise branch.observed).get index.factor) index.factorRoot)
  /-- Branch, localization, selection and index-location laws. -/
  laws : CandidateLocationLaws source spectral residual branch preparation selection located

constructive_injectivity CandidateLocation

/-- The branch is computed from the residual's degree certificate. -/
theorem CandidateLocation.branch_eq
    {source : EventCandidateSource root view input} {spectral : Reading}
    {residual : Residual source.pencil.polynomial spectral.channel}
    (location : CandidateLocation source spectral residual) :
    location.branch = source.positiveBranch residual.degreePositive :=
  location.laws.branch_eq

/-- The preparation uses the original branch's decomposition and residual. -/
theorem CandidateLocation.preparation_eq
    {source : EventCandidateSource root view input} {spectral : Reading}
    {residual : Residual source.pencil.polynomial spectral.channel}
    (location : CandidateLocation source spectral residual) :
    location.preparation = Preparation.ofDecomposition
      source.pencil.polynomial location.branch.preprocessing.decomposition residual.source residual.scale
      residual.scale_nonnegative residual.bound :=
  location.laws.preparation_eq

/-- The preparation retains that same decomposition. -/
theorem CandidateLocation.decomposition_eq
    {source : EventCandidateSource root view input} {spectral : Reading}
    {residual : Residual source.pencil.polynomial spectral.channel}
    (location : CandidateLocation source spectral residual) :
    location.preparation.decomposition = location.branch.preprocessing.decomposition :=
  location.laws.decomposition_eq

/-- The selection is computed on the retained preparation. -/
theorem CandidateLocation.selection_eq
    {source : EventCandidateSource root view input} {spectral : Reading}
    {residual : Residual source.pencil.polynomial spectral.channel}
    (location : CandidateLocation source spectral residual) :
    location.selection = location.preparation.select :=
  location.laws.selection_eq

/-- The location consumes precisely the retained preparation and selection. -/
theorem CandidateLocation.located_eq
    {source : EventCandidateSource root view input} {spectral : Reading}
    {residual : Residual source.pencil.polynomial spectral.channel}
    (location : CandidateLocation source spectral residual) :
    location.located = source.isolationInventory.locateSourceIndex location.branch.observed location.preparation
      location.decomposition_eq location.selection :=
  location.laws.located_eq

/-- Compute a candidate location, retaining its original preparation and selection. -/
def EventCandidateSource.prepareLocation
    (source : EventCandidateSource root view input) (spectral : Reading)
    (residual : Residual source.pencil.polynomial spectral.channel) :
    CandidateLocation source spectral residual := by
  let branch := source.positiveBranch residual.degreePositive
  let preparation := Preparation.ofDecomposition
    source.pencil.polynomial branch.preprocessing.decomposition residual.source residual.scale
    residual.scale_nonnegative residual.bound
  let selection := preparation.select
  let located := source.isolationInventory.locateSourceIndex branch.observed preparation rfl selection
  exact ⟨branch, preparation, selection, located, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩

end

/-- The located factor/root index transported to the original complete isolation result. -/
def CandidateLocation.resultIndex {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    {source : EventCandidateSource root view input} {spectral : Reading}
    {residual : Residual source.pencil.polynomial spectral.channel}
    (location : CandidateLocation source spectral residual) : ResultIndex source.isolation :=
  location.branch.observed.symm ▸ location.located.1

/-- Compare the original spectral channel with the cached name at the returned isolation index.

The comparison composes the retained residual agreement and located root
comparison; it does not repeat localization or root selection. -/
def CandidateLocation.readback {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    {source : EventCandidateSource root view input} {spectral : Reading}
    {residual : Residual source.pencil.polynomial spectral.channel}
    (location : CandidateLocation source spectral residual) :
    Equivalence.NamedEquivalent spectral.channel.name (source.rootName location.resultIndex) := by
  unfold CandidateLocation.resultIndex
  rw [source.rootName_positive]
  exact residual.equivalent.trans location.located.2

/-- A coherent characteristic fibre equation bounds the actual synchronized samples.

The parameter samples are those of the original event's residual certificate,
and the spectral samples are those of the original supplied reading. -/
theorem characteristicFibre_sample_bound {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    (root : CertifiedName track) (view : NormalizedCache cache) (table : CoefficientTable)
    (tableEq : table = progressiveTail view root.value) (spectral : Reading)
    (zero : Equivalence.NamedEquivalent
      (characteristicReadingAt view root.value root.residualCertificate.source
        root.residualCertificate.equivalent table tableEq spectral).channel.name
      (CoherentNamed.Coherence.exact 0).name) (index : Nat) :
    normSq (Bivariate.Basic.eval view.table (spectral.source.sample index)
      (root.residualCertificate.source.sample index)) ≤
      quarterRadius (2 * ((characteristicReadingAt view root.value root.residualCertificate.source
        root.residualCertificate.equivalent table tableEq spectral).source.errorScale + 1)) index := by
  let reading := characteristicReadingAt view root.value root.residualCertificate.source
    root.residualCertificate.equivalent table tableEq spectral
  have sourceZero := reading.agreement.symm.trans zero
  have bound := reading.source.geometric_zero_bound sourceZero index
  rw [characteristicReadingAt_sample] at bound
  exact bound

/-- Transport a characteristic fibre equation into a residual of the retained candidate pencil.

The supplied disk bounds are the original candidate caches, while the
characteristic error scale and every same-index bound are derived from the
actual fibre reading and its operational equation. -/
def CandidateInverseBounds.residualFromFibre {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    {source : EventCandidateSource root view input} {positive : 0 < n} {spectralRadius parameterRadius : Rational}
    (inverse : CandidateInverseBounds source positive spectralRadius)
    (errors : CandidateErrorBounds source parameterRadius) (table : CoefficientTable)
    (tableEq : table = progressiveTail view root.value) (spectral : Reading)
    (spectralContained : spectral.source.centerBound ≤ spectralRadius)
    (parameterContained : root.residualCertificate.source.centerBound ≤ parameterRadius)
    (zero : Equivalence.NamedEquivalent
      (characteristicReadingAt view root.value root.residualCertificate.source
        root.residualCertificate.equivalent table tableEq spectral).channel.name
      (CoherentNamed.Coherence.exact 0).name) :
    Residual source.pencil.polynomial spectral.channel := by
  let reading := characteristicReadingAt view root.value root.residualCertificate.source
    root.residualCertificate.equivalent table tableEq spectral
  have nonnegative : 0 ≤ 2 * (reading.source.errorScale + 1) :=
    mul_nonneg_direct (by decide) (add_nonneg reading.source.errorScale_nonneg (by decide))
  exact inverse.residualFromCharacteristicBound errors spectral spectralContained parameterContained
    (2 * (reading.source.errorScale + 1)) nonnegative
    (characteristicFibre_sample_bound root view table tableEq spectral zero)

section
variable {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
  {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
  {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}

set_option genInjectivity false in
/-- Preparation, residual and location-construction laws for `CandidateFibreLocation`. -/
structure CandidateFibreLocationLaws
    (source : EventCandidateSource root view input) (positive : 0 < n) (table : CoefficientTable)
    (tableEq : table = progressiveTail view root.value) (spectral : Reading)
    (zero : Equivalence.NamedEquivalent
      (characteristicReadingAt view root.value root.residualCertificate.source
        root.residualCertificate.equivalent table tableEq spectral).channel.name
      (CoherentNamed.Coherence.exact 0).name)
    (inverse : CandidateInverseBounds source positive spectral.source.centerBound)
    (errors : CandidateErrorBounds source root.residualCertificate.source.centerBound)
    (residual : Residual source.pencil.polynomial spectral.channel)
    (location : CandidateLocation source spectral residual) : Prop where
  /-- The inverse bounds are prepared for that same source. -/
  inverse_eq : inverse = CandidateInverseBounds.prepare source positive spectral.source.centerBound
    spectral.source.centerBound_nonneg
  /-- The coefficient bounds are prepared for that same source. -/
  errors_eq : errors = CandidateErrorBounds.prepare source root.residualCertificate.source.centerBound
    root.residualCertificate.source.centerBound_nonneg
  /-- The residual consumes the retained inverse and coefficient caches. -/
  residual_eq : residual = inverse.residualFromFibre errors table tableEq spectral le_rfl le_rfl zero
  /-- The location uses that exact retained residual. -/
  location_eq : location = source.prepareLocation spectral residual

set_option genInjectivity false in
/-- Locate an actual characteristic-fibre zero among the original candidate owners.

The computed inverse and coefficient bounds, residual and location retain the
same parameter, spectral reading and candidate source. The candidate index is
an owner location; its pencil multiplicity is not a fibre multiplicity. -/
structure CandidateFibreLocation
    (source : EventCandidateSource root view input) (positive : 0 < n) (table : CoefficientTable)
    (tableEq : table = progressiveTail view root.value) (spectral : Reading)
    (zero : Equivalence.NamedEquivalent
      (characteristicReadingAt view root.value root.residualCertificate.source
        root.residualCertificate.equivalent table tableEq spectral).channel.name
      (CoherentNamed.Coherence.exact 0).name) where
  /-- The computed inverse-row bounds for the original spectral source. -/
  inverse : CandidateInverseBounds source positive spectral.source.centerBound
  /-- The computed coefficient bounds for the original event source. -/
  errors : CandidateErrorBounds source root.residualCertificate.source.centerBound
  /-- The original characteristic equation produces this candidate-pencil residual. -/
  residual : Residual source.pencil.polynomial spectral.channel
  /-- The same residual is located among the original candidate factors and roots. -/
  location : CandidateLocation source spectral residual
  /-- Preparation, residual and location-construction laws. -/
  laws : CandidateFibreLocationLaws source positive table tableEq spectral zero inverse errors residual location

constructive_injectivity CandidateFibreLocation

/-- The inverse bounds are prepared for that same source. -/
theorem CandidateFibreLocation.inverse_eq
    {source : EventCandidateSource root view input} {positive : 0 < n} {table : CoefficientTable}
    {tableEq : table = progressiveTail view root.value} {spectral : Reading}
    {zero : Equivalence.NamedEquivalent
      (characteristicReadingAt view root.value root.residualCertificate.source
        root.residualCertificate.equivalent table tableEq spectral).channel.name
      (CoherentNamed.Coherence.exact 0).name}
    (located : CandidateFibreLocation source positive table tableEq spectral zero) :
    located.inverse = CandidateInverseBounds.prepare source positive spectral.source.centerBound
      spectral.source.centerBound_nonneg :=
  located.laws.inverse_eq

/-- The coefficient bounds are prepared for that same source. -/
theorem CandidateFibreLocation.errors_eq
    {source : EventCandidateSource root view input} {positive : 0 < n} {table : CoefficientTable}
    {tableEq : table = progressiveTail view root.value} {spectral : Reading}
    {zero : Equivalence.NamedEquivalent
      (characteristicReadingAt view root.value root.residualCertificate.source
        root.residualCertificate.equivalent table tableEq spectral).channel.name
      (CoherentNamed.Coherence.exact 0).name}
    (located : CandidateFibreLocation source positive table tableEq spectral zero) :
    located.errors = CandidateErrorBounds.prepare source root.residualCertificate.source.centerBound
      root.residualCertificate.source.centerBound_nonneg :=
  located.laws.errors_eq

/-- The residual consumes the retained inverse and coefficient caches. -/
theorem CandidateFibreLocation.residual_eq
    {source : EventCandidateSource root view input} {positive : 0 < n} {table : CoefficientTable}
    {tableEq : table = progressiveTail view root.value} {spectral : Reading}
    {zero : Equivalence.NamedEquivalent
      (characteristicReadingAt view root.value root.residualCertificate.source
        root.residualCertificate.equivalent table tableEq spectral).channel.name
      (CoherentNamed.Coherence.exact 0).name}
    (located : CandidateFibreLocation source positive table tableEq spectral zero) :
    located.residual = located.inverse.residualFromFibre located.errors table tableEq spectral le_rfl le_rfl zero :=
  located.laws.residual_eq

/-- The location uses that exact retained residual. -/
theorem CandidateFibreLocation.location_eq
    {source : EventCandidateSource root view input} {positive : 0 < n} {table : CoefficientTable}
    {tableEq : table = progressiveTail view root.value} {spectral : Reading}
    {zero : Equivalence.NamedEquivalent
      (characteristicReadingAt view root.value root.residualCertificate.source
        root.residualCertificate.equivalent table tableEq spectral).channel.name
      (CoherentNamed.Coherence.exact 0).name}
    (located : CandidateFibreLocation source positive table tableEq spectral zero) :
    located.location = source.prepareLocation spectral located.residual :=
  located.laws.location_eq

/-- Compute the cached original-owner location of a supplied characteristic-fibre zero. -/
@[noinline] def EventCandidateSource.locateFibreRoot
    (source : EventCandidateSource root view input) (positive : 0 < n) (table : CoefficientTable)
    (tableEq : table = progressiveTail view root.value) (spectral : Reading)
    (zero : Equivalence.NamedEquivalent
      (characteristicReadingAt view root.value root.residualCertificate.source
        root.residualCertificate.equivalent table tableEq spectral).channel.name
      (CoherentNamed.Coherence.exact 0).name) : CandidateFibreLocation source positive table tableEq spectral zero :=
  let inverse := CandidateInverseBounds.prepare source positive spectral.source.centerBound
    spectral.source.centerBound_nonneg
  let errors := CandidateErrorBounds.prepare source root.residualCertificate.source.centerBound
    root.residualCertificate.source.centerBound_nonneg
  let residual := inverse.residualFromFibre errors table tableEq spectral le_rfl le_rfl zero
  let location := source.prepareLocation spectral residual
  ⟨inverse, errors, residual, location, ⟨rfl, rfl, rfl, rfl⟩⟩

end

/-- The located characteristic zero has an index in the original candidate enumeration. -/
theorem CandidateFibreLocation.mem_indices {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    {source : EventCandidateSource root view input} {positive : 0 < n} {table : CoefficientTable}
    {tableEq : table = progressiveTail view root.value} {spectral : Reading}
    {zero : Equivalence.NamedEquivalent
      (characteristicReadingAt view root.value root.residualCertificate.source
        root.residualCertificate.equivalent table tableEq spectral).channel.name
      (CoherentNamed.Coherence.exact 0).name}
    (located : CandidateFibreLocation source positive table tableEq spectral zero) :
    located.location.resultIndex ∈ source.indices :=
  source.mem_indices located.location.resultIndex

/-- The located original candidate has the same spectral name as the supplied fibre zero. -/
def CandidateFibreLocation.readback {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    {source : EventCandidateSource root view input} {positive : 0 < n} {table : CoefficientTable}
    {tableEq : table = progressiveTail view root.value} {spectral : Reading}
    {zero : Equivalence.NamedEquivalent
      (characteristicReadingAt view root.value root.residualCertificate.source
        root.residualCertificate.equivalent table tableEq spectral).channel.name
      (CoherentNamed.Coherence.exact 0).name}
    (located : CandidateFibreLocation source positive table tableEq spectral zero) :
    Equivalence.NamedEquivalent spectral.channel.name (source.rootName located.location.resultIndex) :=
  located.location.readback

end Purelib.LinearAlgebra.SpectralFlow.Clusters
