module

public import Purelib.LinearAlgebra.SpectralFlow.Clusters.ProgressiveDeflation
public import Purelib.Polynomial.Dense.Gaussian.Division
public import Purelib.Riemann.RootContinuation.CoherentRoot.Polynomial
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box
import Purelib.Data.Gaussian.Field
meta import Purelib.Elab.ConstructiveInjectivity

/-! Finite trailing-coefficient certification at the original determinant root. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Clusters

open Purelib.Data
open Gaussian.Basic (Canonical)
open Rat.Fraction (Rational)
open Purelib.LinearAlgebra.Matrix.Hermitian.Path
open Purelib.LinearAlgebra.PolynomialMatrix.Characteristic (CoefficientCache SpectralSlice)
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Approximation.Gaussian.Evaluation
open Purelib.Polynomial.Dense.Gaussian.Squarefree
open Purelib.Polynomial.Dense.Gaussian.Squarefree.Decomposition
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Riemann.RootContinuation.CoherentRoot (GaussianPolynomial Box WindingOneTrack CertifiedName)
open Purelib.RootIsolation

set_option genInjectivity false in
/-- Consecutive coefficient zeros or the first unresolved exact division.

The list is the original ascending coefficient list. Each successful entry retains the same
finite division, its quotient bound and the derived coherent zero. The unresolved branch
retains the actual nonzero remainder and the entire unprocessed original suffix. -/
inductive EventZeroScan {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    (root : CertifiedName track) : List GaussianPolynomial → Type 1 where
  /-- The original coefficient list was exhausted. -/
  | nil : EventZeroScan root []
  /-- The actual division has zero remainder, and this coefficient is zero at the original root. -/
  | zero {coefficient : GaussianPolynomial} {remaining : List GaussianPolynomial}
      (division : Basic.DensePolynomial.DivResult coefficient q) (division_eq : division = coefficient.divMod q)
      (remainderZero : division.remainder.isZero = true)
      (bound : Rational) (bound_eq : bound = Gaussian.Bounds.Box.denseEvalNormBound division.quotient ambient)
      (zero : Equivalence.NamedEquivalent (Horner.polynomialEval coefficient root.value).name
        (CoherentNamed.Coherence.exact 0).name)
      (tail : EventZeroScan root remaining) : EventZeroScan root (coefficient :: remaining)
  /-- A nonzero remainder leaves this coefficient and the original suffix unresolved. -/
  | unresolved {coefficient : GaussianPolynomial} {remaining : List GaussianPolynomial}
      (division : Basic.DensePolynomial.DivResult coefficient q) (division_eq : division = coefficient.divMod q)
      (remainderNonzero : division.remainder.isZero = false) : EventZeroScan root (coefficient :: remaining)

constructive_injectivity EventZeroScan

/-- Divide the original coefficients once in order and certify zeros until the first unresolved remainder. -/
def EventZeroScan.prepare {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    (root : CertifiedName track) : (coefficients : List GaussianPolynomial) → EventZeroScan root coefficients
  | [] => .nil
  | coefficient :: remaining => by
    let division := coefficient.divMod q
    if zero : division.remainder.isZero = true then
      let bound := Gaussian.Bounds.Box.denseEvalNormBound division.quotient ambient
      have nonnegative : 0 ≤ bound :=
        (Gaussian.Bounds.Box.denseHornerNormBounds_nonneg division.quotient _).1
      have factorization (point : Canonical) :
          coefficient.eval point = q.eval point * division.quotient.eval point := by
        have reconstructed := Gaussian.Division.division_evaluation_equation coefficient q point
        have vanished := Basic.DensePolynomial.eval_eq_zero_of_isZero zero point
        rw [vanished, Gaussian.Basic.zero_add] at reconstructed
        exact reconstructed.symm
      have bounded (index : Nat) : Gaussian.Norm.Basic.normSq
          (division.quotient.eval (root.approximation.sample index)) ≤ bound :=
        Gaussian.Bounds.Box.normSq_eval_le_denseEvalNormBound division.quotient (root.sample_inside index)
      exact .zero division rfl zero bound rfl
        (root.factor_zero coefficient division.quotient factorization bound nonnegative bounded)
        (prepare root remaining)
    else
      have nonzero : division.remainder.isZero = false := by
        cases result : division.remainder.isZero with
        | false => rfl
        | true => exact (zero result).elim
      exact .unresolved division rfl nonzero

/-- Number of consecutive original coefficients certified zero. -/
@[expose] def EventZeroScan.count {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} : {coefficients : List GaussianPolynomial} → EventZeroScan root coefficients → Nat
  | _, .nil => 0
  | _, .zero _ _ _ _ _ _ tail => tail.count + 1
  | _, .unresolved _ _ _ => 0

/-- The exact original suffix at which the finite scan stopped. -/
@[expose] def EventZeroScan.unresolvedCoefficients {q : GaussianPolynomial} {ambient : Box}
    {track : WindingOneTrack q ambient} {root : CertifiedName track} :
    {coefficients : List GaussianPolynomial} → EventZeroScan root coefficients → List GaussianPolynomial
  | _, .nil => []
  | _, .zero _ _ _ _ _ _ tail => tail.unresolvedCoefficients
  | coefficient :: remaining, .unresolved _ _ _ => coefficient :: remaining

/-- The certified prefix cannot exceed the original coefficient count. -/
theorem EventZeroScan.count_le {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} : {coefficients : List GaussianPolynomial} →
    (scan : EventZeroScan root coefficients) → scan.count ≤ coefficients.length
  | _, .nil => Nat.le_refl _
  | _, .zero _ _ _ _ _ _ tail => Nat.succ_le_succ tail.count_le
  | _, .unresolved _ _ _ => Nat.zero_le _

/-- Read the zero certificate at an original bounded prefix position. -/
def EventZeroScan.zeroAt {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} : {coefficients : List GaussianPolynomial} →
    (scan : EventZeroScan root coefficients) → (index : Fin scan.count) →
      Equivalence.NamedEquivalent
        (Horner.polynomialEval
          (coefficients.get ⟨index.val, Nat.lt_of_lt_of_le index.isLt scan.count_le⟩) root.value).name
        (CoherentNamed.Coherence.exact 0).name
  | _, .nil, index => Fin.elim0 index
  | _, .unresolved _ _ _, index => Fin.elim0 index
  | _, .zero _ _ _ _ _ certificate _, ⟨0, _⟩ => certificate
  | _, .zero _ _ _ _ _ _ tail, ⟨index + 1, bound⟩ =>
      tail.zeroAt ⟨index, Nat.lt_of_succ_lt_succ bound⟩

/-- Certify a trailing characteristic prefix at a retained original determinant-root scan.

The output retains the original bounded attempt and selected first-fitting cell occurrence. On
success it scans the same cached normalized characteristic table in ascending spectral order;
a failed divisibility check preserves the remaining original coefficients as unresolved. -/
def trackedFactor_zeroScan {n : Nat} {pieces : List (RawPiece n)}
    (meshes : PieceMeshes pieces) (pieceIndex : Fin pieces.length)
    (inventory : PieceDeterminantInventory (pieces.get pieceIndex))
    {preprocessing : Compute.PositivePreprocessing inventory.polynomial}
    {factors : List FTA.Multiplicity.Basic.BoxFactor} {nonempty : factors ≠ []}
    {pairwise : factors.Pairwise fun left right => Gaussian.Multiplicity.CoprimeRelation
      (Part.Factor.toPart left.factor) (Part.Factor.toPart right.factor)}
    (observed : inventory.isolation.result = .positive preprocessing factors nonempty pairwise)
    (factor : Fin factors.length)
    (boxes : FTA.Squarefree.BoxResult (factors.get factor).entry.part.polynomial)
    (degree : 2 ≤ (factors.get factor).entry.part.polynomial.natDegree)
    (branch : (factors.get factor).result = .higher boxes degree)
    (index : Fin (factors.get factor).entry.part.polynomial.natDegree)
    (cache : CoefficientCache (pieces.get pieceIndex)) (view : NormalizedCache cache)
    {start budget : Nat} :
    let roots := inventory.isolation.positiveRoots preprocessing factors nonempty pairwise observed
    let root := FactorRootCaches.higherRoot (roots.get factor) boxes degree branch index
    (attempt : RootCellAttempt root pieceIndex (meshes.atIndex pieceIndex) start budget) →
      (retained : RootCellAttempt root pieceIndex (meshes.atIndex pieceIndex) start budget) ×'
      (retained = attempt) ×'
      (location : Option (RootCellLocation root pieceIndex (meshes.atIndex pieceIndex))) ×'
      (location = retained.location root pieceIndex (meshes.atIndex pieceIndex)) ×'
      match location with
      | none => PUnit
      | some located =>
          {occurrence : Purelib.Data.List.Search.Occurrence
            (cellFits (root.stateAt located.stage).box) (meshes.atIndex pieceIndex).cells //
              occurrence.entry = located.cell} ×'
          (scan : EventZeroScan root view.table.coeffs.reverse) ×'
          (scan = EventZeroScan.prepare root view.table.coeffs.reverse) := by
  dsimp only
  intro attempt
  let roots := inventory.isolation.positiveRoots preprocessing factors nonempty pairwise observed
  let root := FactorRootCaches.higherRoot (roots.get factor) boxes degree branch index
  cases located : attempt.location root pieceIndex (meshes.atIndex pieceIndex) with
  | none => exact ⟨attempt, rfl, none, located.symm, PUnit.unit⟩
  | some position =>
    have occurrence := attempt.selectedOccurrence root pieceIndex (meshes.atIndex pieceIndex)
    rw [located] at occurrence
    exact ⟨attempt, rfl, some position, located.symm, occurrence,
      EventZeroScan.prepare root view.table.coeffs.reverse, rfl⟩

end Purelib.LinearAlgebra.SpectralFlow.Clusters
