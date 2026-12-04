module

public import Purelib.LinearAlgebra.SpectralFlow.Clusters.LocalContinuation
public import Purelib.LinearAlgebra.SpectralFlow.Clusters.HigherInventory
public import Purelib.RootIsolation.Multiplicity.Site.Realization
import Purelib.Polynomial.Dense.Gaussian.Coprime.Operations
public import Purelib.Polynomial.Dense.Gaussian.Unit

/-! Protected sites from original characteristic factor and root indices. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Clusters

open Purelib.Data
open Rat.Fraction (Rational)
open Purelib.LinearAlgebra.Matrix.Hermitian.Path (RawPiece)
open Purelib.LinearAlgebra.PolynomialMatrix.Characteristic
open Purelib.Polynomial
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Gaussian.Squarefree.Decomposition
open Purelib.RootIsolation

variable {n : Nat} {piece : RawPiece n} {t : Rational}
variable (spectrum : RationalSpectrum piece t)
variable (preprocessing : Compute.PositivePreprocessing (atParameter piece.entries ⟨t, 0⟩))
variable (factors : List FTA.Multiplicity.Basic.BoxFactor) (nonempty : factors ≠ [])
variable (pairwise : factors.Pairwise fun left right =>
  Gaussian.Multiplicity.CoprimeRelation left.entry.part right.entry.part)
variable (observed : spectrum.result = .positive preprocessing factors nonempty pairwise)
variable (factor : Fin factors.length)
variable (boxes : FTA.Squarefree.BoxResult (factors.get factor).entry.part.polynomial)
variable (degree : 2 ≤ (factors.get factor).entry.part.polynomial.natDegree)
variable (branch : (factors.get factor).result = .higher boxes degree)
variable (index : Fin (factors.get factor).entry.part.polynomial.natDegree)

/-- Prepare a protected site from the actual indexed higher characteristic root.

The factor context and coherent root cache come from the retained spectrum.
The constant-one opposite polynomial introduces no extra spectral condition.
The result retains the same cached root in the site's original realization.
-/
@[expose] def indexedHigherSite :
    (site : Multiplicity.Site.Basic.TrackSiteInput (atParameter piece.entries ⟨t, 0⟩)
      Gaussian.Unit.unitDenominator) ×' Multiplicity.Site.Realization site := by
  let readback := higherReadback spectrum preprocessing factors nonempty pairwise observed factor
  let retained := readback.contextHigherRoot boxes degree branch index
  let normalizedSite : Multiplicity.Site.Basic.TrackSiteInput
      (atParameter piece.entries ⟨t, 0⟩).normalize Gaussian.Unit.unitDenominator :=
    { decomposition := preprocessing.decomposition
      pairwise := preprocessing.decomposition.positiveMultiplicityEntries_pairwise
      context := readback.context
      oppositeNonzero := Gaussian.Unit.unitDenominator_isZero
      focusOppositeCoprime := Gaussian.Coprime.Operations.CoprimeCertificate.constantRight
        readback.context.focus.part.nonzero
      track := retained.1
      current := retained.1.initial }
  let normalizedRealization := Multiplicity.Site.Realization.ofRoot normalizedSite retained.2
  have normalization : (atParameter piece.entries ⟨t, 0⟩).normalize = atParameter piece.entries ⟨t, 0⟩ :=
    Basic.DensePolynomial.normalize_normalize _
  exact normalization ▸ ⟨normalizedSite, normalizedRealization⟩

end Purelib.LinearAlgebra.SpectralFlow.Clusters
