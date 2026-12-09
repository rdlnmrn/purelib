module

public import Purelib.LinearAlgebra.SpectralFlow.Clusters.EventCandidate.Cofactor
public import Purelib.LinearAlgebra.SpectralFlow.Clusters.EventCandidate.Reading
import Purelib.Approximation.Gaussian.Arithmetic.Add
import Purelib.Approximation.Gaussian.Arithmetic.Mul
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Data.List.Append
import Purelib.Data.List.Reverse
import Purelib.LinearAlgebra.SpectralFlow.Clusters.MonicShape

/-! Deflation at an original tracked determinant event. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Clusters

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.LinearAlgebra.Matrix.Determinant.Coherent (Reading)
open Purelib.LinearAlgebra.Matrix.Hermitian.Path
open Purelib.LinearAlgebra.PolynomialMatrix.Characteristic (CoefficientCache SpectralSlice)
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Gaussian.Squarefree
open Purelib.Polynomial.Dense.Gaussian.Squarefree.Decomposition
open Purelib.Polynomial.Dense.Gaussian.Coefficient.Progressive.Table (CoefficientTable)
open Purelib.Riemann.RootContinuation.CoherentRoot (GaussianPolynomial Box WindingOneTrack CertifiedName)
open Purelib.RootIsolation

/-- Evaluate the original ascending coefficient tail after removing its constant occurrence. -/
def eventDeflatedReading {n : Nat} {piece : RawPiece (n + 1)} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    (root : CertifiedName track) (view : NormalizedCache cache) (spectral : Reading) : Reading :=
  eventPolynomial root spectral view.table.coeffs.reverse.tail

/-- The original ascending characteristic table has a constant occurrence. -/
theorem characteristicAscending_nonempty {n : Nat} {piece : RawPiece (n + 1)}
    {cache : CoefficientCache piece} (view : NormalizedCache cache) : view.table.coeffs.reverse ≠ [] := by
  obtain ⟨head, tail, shape, _, _⟩ := characteristic_outer_monic piece.entries
  have original : view.table.coeffs ≠ [] := by
    rw [view.table_eq, cache.table_eq, shape]
    intro impossible
    cases impossible
  intro empty
  have reversed := congrArg List.reverse empty
  rw [Purelib.Data.List.Reverse.reverse_reverse] at reversed
  exact original reversed

/-- Removing the constant leaves exactly the original positive dimension's coefficient occurrences. -/
theorem eventDeflatedCoefficients_length {n : Nat} {piece : RawPiece (n + 1)}
    {cache : CoefficientCache piece} (view : NormalizedCache cache) :
    view.table.coeffs.reverse.tail.length = n + 1 := by
  obtain ⟨head, tail, shape, length, _⟩ := characteristic_outer_monic piece.entries
  have size : view.table.coeffs.reverse.length = (n + 1) + 1 := by
    rw [Purelib.Data.List.Reverse.length_reverse, view.table_eq, cache.table_eq, shape]
    change tail.length + 1 = (n + 1) + 1
    rw [length]
  cases same : view.table.coeffs.reverse with
  | nil => exact (characteristicAscending_nonempty view same).elim
  | cons first rest =>
    rw [same] at size
    change rest.length + 1 = (n + 1) + 1 at size
    change rest.length = n + 1
    exact Nat.add_right_cancel size

/-- The reduced table retains the original monic leading coefficient.

The coefficient is the actual last occurrence of the retained ascending
tail and evaluates to one at every Gaussian parameter. -/
theorem eventDeflatedCoefficients_leading {n : Nat} {piece : RawPiece (n + 1)}
    {cache : CoefficientCache piece} (view : NormalizedCache cache) :
    ∃ leading, view.table.coeffs.reverse.tail.getLast? = some leading ∧
      ∀ parameter, leading.eval parameter = 1 := by
  obtain ⟨head, tail, shape, length, monic⟩ := characteristic_outer_monic piece.entries
  have nonempty : tail.reverse ≠ [] := by
    intro empty
    have size := congrArg List.length empty
    rw [Purelib.Data.List.Reverse.length_reverse, length] at size
    cases size
  cases reversed : tail.reverse with
  | nil => exact (nonempty reversed).elim
  | cons first rest =>
    refine ⟨head, ?_, monic⟩
    rw [view.table_eq, cache.table_eq, shape, Purelib.Data.List.Reverse.reverse_cons, reversed]
    change (rest ++ [head]).getLast? = some head
    rw [Purelib.Data.List.Append.getLast_append_nonempty rest (by intro impossible; cases impossible)]
    rfl

/-- A zero slice factors the actual characteristic at every coherent spectral coordinate.

The residual uses the original coefficient tail, retaining its order and
leading coefficient. No simple-root or residual nonzero claim is made. -/
def characteristicAt_zeroFactor {n : Nat} {piece : RawPiece (n + 1)} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    (root : CertifiedName track) (view : NormalizedCache cache) (slice : SpectralSlice cache 0)
    (table : CoefficientTable) (tableEq : table = progressiveTail view root.value)
    (zero : Equivalence.NamedEquivalent (slice.coherent root.value).name (CoherentNamed.Coherence.exact 0).name)
    (spectral : Reading) : Equivalence.NamedEquivalent
      (characteristicReadingAt view root.value root.geometric root.geometric_agrees table tableEq spectral).channel.name
      (spectral.mul (eventDeflatedReading root view spectral)).channel.name := by
  have fibreZero := (characteristicAt_zeroSlice root view slice table tableEq).trans zero
  have originalZero := (eventCandidate_characteristic root view table tableEq (Reading.exact 0)).symm.trans fibreZero
  cases shape : view.table.coeffs.reverse with
  | nil => exact (characteristicAscending_nonempty view shape).elim
  | cons first rest =>
    rw [shape] at originalZero
    have firstZero : Equivalence.NamedEquivalent (eventCoefficient root first).channel.name
        (CoherentNamed.Coherence.exact 0).name := by
      let residual := eventPolynomial root (Reading.exact 0) rest
      have vanished := Arithmetic.Mul.coherentMul_zero_left residual.channel
      have sum := Name.Coherent.Arithmetic.Sum.Congruence.coherentAdd_respects
        (eventCoefficient root first).channel (eventCoefficient root first).channel
        ((Reading.exact 0).mul residual).channel (CoherentNamed.Coherence.exact 0)
        (Equivalence.NamedEquivalent.refl _) vanished
      have reading : Equivalence.NamedEquivalent (eventPolynomial root (Reading.exact 0) (first :: rest)).channel.name
          (eventCoefficient root first).channel.name :=
        sum.trans (Arithmetic.Add.coherentAdd_zero_right _)
      exact reading.symm.trans originalZero
    have reading := eventCandidate_characteristic root view table tableEq spectral
    rw [shape] at reading
    have replace := Name.Coherent.Arithmetic.Sum.Congruence.coherentAdd_respects
      (eventCoefficient root first).channel (CoherentNamed.Coherence.exact 0)
      (spectral.mul (eventPolynomial root spectral rest)).channel
      (spectral.mul (eventPolynomial root spectral rest)).channel firstZero (Equivalence.NamedEquivalent.refl _)
    have factor := reading.trans (replace.trans (Arithmetic.Add.coherentAdd_zero_left _))
    unfold eventDeflatedReading
    rw [shape]
    exact factor

/-- The tracked original determinant factor gives a coherent characteristic zero at spectral zero. -/
def trackedFactor_characteristicZero {n : Nat} {piece : RawPiece (n + 1)}
    (inventory : PieceDeterminantInventory piece)
    {preprocessing : Compute.PositivePreprocessing inventory.polynomial}
    {factors : List FTA.Multiplicity.Basic.BoxFactor} {nonempty : factors ≠ []}
    {pairwise : factors.Pairwise fun left right => Gaussian.Multiplicity.CoprimeRelation
      (Part.Factor.toPart left.factor) (Part.Factor.toPart right.factor)}
    (observed : inventory.isolation.result = .positive preprocessing factors nonempty pairwise)
    (factor : Fin factors.length) (boxes : FTA.Squarefree.BoxResult (factors.get factor).entry.part.polynomial)
    (degree : 2 ≤ (factors.get factor).entry.part.polynomial.natDegree)
    (branch : (factors.get factor).result = .higher boxes degree)
    (index : Fin (factors.get factor).entry.part.polynomial.natDegree)
    (cache : CoefficientCache piece) (view : NormalizedCache cache) (slice : SpectralSlice cache 0) :
    let roots := inventory.isolation.positiveRoots preprocessing factors nonempty pairwise observed
    let root := FactorRootCaches.higherRoot (roots.get factor) boxes degree branch index
    (table : CoefficientTable) → (tableEq : table = progressiveTail view root.value) →
      Equivalence.NamedEquivalent
        (characteristicReadingAt view root.value root.residualCertificate.source
          root.residualCertificate.equivalent table tableEq (Reading.exact 0)).channel.name
        (CoherentNamed.Coherence.exact 0).name := by
  dsimp only
  intro table tableEq
  let roots := inventory.isolation.positiveRoots preprocessing factors nonempty pairwise observed
  let root := FactorRootCaches.higherRoot (roots.get factor) boxes degree branch index
  rw [characteristicReadingAt_channel_source view root.value root.residualCertificate.source root.geometric
    root.residualCertificate.equivalent root.geometric_agrees table tableEq (Reading.exact 0)]
  exact (characteristicAt_zeroSlice root view slice table tableEq).trans
    (trackedFactor_slice_zero inventory observed factor boxes degree branch index cache slice)

/-- The tracked original determinant event supplies its actual one-coordinate characteristic factor. -/
def trackedFactor_characteristicFactor {n : Nat} {piece : RawPiece (n + 1)}
    (inventory : PieceDeterminantInventory piece)
    {preprocessing : Compute.PositivePreprocessing inventory.polynomial}
    {factors : List FTA.Multiplicity.Basic.BoxFactor} {nonempty : factors ≠ []}
    {pairwise : factors.Pairwise fun left right => Gaussian.Multiplicity.CoprimeRelation
      (Part.Factor.toPart left.factor) (Part.Factor.toPart right.factor)}
    (observed : inventory.isolation.result = .positive preprocessing factors nonempty pairwise)
    (factor : Fin factors.length) (boxes : FTA.Squarefree.BoxResult (factors.get factor).entry.part.polynomial)
    (degree : 2 ≤ (factors.get factor).entry.part.polynomial.natDegree)
    (branch : (factors.get factor).result = .higher boxes degree)
    (index : Fin (factors.get factor).entry.part.polynomial.natDegree)
    (cache : CoefficientCache piece) (view : NormalizedCache cache) (slice : SpectralSlice cache 0) :
    let roots := inventory.isolation.positiveRoots preprocessing factors nonempty pairwise observed
    let root := FactorRootCaches.higherRoot (roots.get factor) boxes degree branch index
    (table : CoefficientTable) → (tableEq : table = progressiveTail view root.value) → (spectral : Reading) →
      Equivalence.NamedEquivalent
        (characteristicReadingAt view root.value root.geometric root.geometric_agrees
          table tableEq spectral).channel.name
        (spectral.mul (eventDeflatedReading root view spectral)).channel.name := by
  dsimp only
  intro table tableEq spectral
  exact characteristicAt_zeroFactor _ view slice table tableEq
    (trackedFactor_slice_zero inventory observed factor boxes degree branch index cache slice) spectral

/-- Transfer a retained residual zero to the original characteristic's residual-source channel.

The scan retains all extracted zero-coefficient occurrences. The transfer uses
the same spectral reading and does not require it to be apart from zero. -/
def EventZeroScan.characteristic_zero_of_residualSource {n : Nat} {piece : RawPiece n}
    {cache : CoefficientCache piece} {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    (root : CertifiedName track) (view : NormalizedCache cache) (table : CoefficientTable)
    (tableEq : table = progressiveTail view root.value) (scan : EventZeroScan root view.table.coeffs.reverse)
    (spectral : Reading)
    (zero : Equivalence.Zero.ZeroIdentity (eventPolynomial root spectral scan.unresolvedCoefficients).channel) :
    Equivalence.Zero.ZeroIdentity
      (characteristicReadingAt view root.value root.residualCertificate.source
        root.residualCertificate.equivalent table tableEq spectral).channel := by
  rw [characteristicReadingAt_channel_source view root.value root.residualCertificate.source root.geometric
    root.residualCertificate.equivalent root.geometric_agrees table tableEq spectral]
  exact scan.characteristic_zero_of_residual root view table tableEq spectral zero

/-- Locate a retained residual zero in the same original candidate inventory.

The characteristic equation is derived from the scan's actual factorization,
including repeated zero roots. The residual reading and its zero proof remain
inputs; this operation does not construct or choose a residual root. -/
@[noinline] def EventCandidateSource.locateScanResidualRoot {n : Nat} {piece : RawPiece n}
    {cache : CoefficientCache piece} {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    (source : EventCandidateSource root view input) (positive : 0 < n) (table : CoefficientTable)
    (tableEq : table = progressiveTail view root.value) (scan : EventZeroScan root view.table.coeffs.reverse)
    (spectral : Reading)
    (zero : Equivalence.Zero.ZeroIdentity (eventPolynomial root spectral scan.unresolvedCoefficients).channel) :
    CandidateFibreLocation source positive table tableEq spectral
      (scan.characteristic_zero_of_residualSource root view table tableEq spectral zero) :=
  source.locateFibreRoot positive table tableEq spectral
    (scan.characteristic_zero_of_residualSource root view table tableEq spectral zero)

/-- Construct and locate an original monic linear residual root when the scan exposes one.

The successful result retains the selector's exact original suffix and zero
proof, then locates that same coherent reading in the source's candidate
inventory. A different unresolved suffix returns none without excluding it. -/
@[noinline] def EventCandidateSource.locateLinearScanResidualRoot? {n : Nat} {piece : RawPiece n}
    {cache : CoefficientCache piece} {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    (source : EventCandidateSource root view input) (positive : 0 < n) (table : CoefficientTable)
    (tableEq : table = progressiveTail view root.value) (scan : EventZeroScan root view.table.coeffs.reverse) :
    Option ((constant : GaussianPolynomial) ×'
      (shape : scan.unresolvedCoefficients = [constant, normalizedHead view]) ×'
      (zero : Equivalence.Zero.ZeroIdentity
        (eventPolynomial root (eventLinearRoot root constant) scan.unresolvedCoefficients).channel) ×'
      (scan.linearResidualRoot? root view = some ⟨constant, shape, zero⟩) ×'
      CandidateFibreLocation source positive table tableEq (eventLinearRoot root constant)
        (scan.characteristic_zero_of_residualSource root view table tableEq (eventLinearRoot root constant) zero)) := by
  cases selected : scan.linearResidualRoot? root view with
  | none => exact none
  | some retained =>
    rcases retained with ⟨constant, shape, zero⟩
    exact some ⟨constant, shape, zero, rfl,
      source.locateScanResidualRoot positive table tableEq scan (eventLinearRoot root constant) zero⟩

/-- Locate the zero of the original tracked determinant event in its computed pencil inventory.

The event factor constructs the zero proof from the retained determinant
preprocessing. The candidate source, its bounds and original index are
computed by the existing locator; no characteristic-zero premise is supplied. -/
@[noinline] def trackedFactor_locateZero {n : Nat} {piece : RawPiece (n + 1)}
    (inventory : PieceDeterminantInventory piece)
    {preprocessing : Compute.PositivePreprocessing inventory.polynomial}
    {factors : List FTA.Multiplicity.Basic.BoxFactor} {nonempty : factors ≠ []}
    {pairwise : factors.Pairwise fun left right => Gaussian.Multiplicity.CoprimeRelation
      (Part.Factor.toPart left.factor) (Part.Factor.toPart right.factor)}
    (observed : inventory.isolation.result = .positive preprocessing factors nonempty pairwise)
    (factor : Fin factors.length) (boxes : FTA.Squarefree.BoxResult (factors.get factor).entry.part.polynomial)
    (degree : 2 ≤ (factors.get factor).entry.part.polynomial.natDegree)
    (branch : (factors.get factor).result = .higher boxes degree)
    (index : Fin (factors.get factor).entry.part.polynomial.natDegree)
    (cache : CoefficientCache piece) (view : NormalizedCache cache) (slice : SpectralSlice cache 0) :
    let roots := inventory.isolation.positiveRoots preprocessing factors nonempty pairwise observed
    let root := FactorRootCaches.higherRoot (roots.get factor) boxes degree branch index
    (source : EventCandidateSource root view (FactorRootCaches.input (factors.get factor))) →
    (table : CoefficientTable) → (tableEq : table = progressiveTail view root.value) →
      CandidateFibreLocation source (Nat.zero_lt_succ n) table tableEq (Reading.exact 0)
        (trackedFactor_characteristicZero inventory observed factor boxes degree branch index cache view slice
          table tableEq) := by
  dsimp only
  intro source table tableEq
  exact source.locateFibreRoot
    (Nat.zero_lt_succ n) table tableEq (Reading.exact 0)
    (trackedFactor_characteristicZero inventory observed factor boxes degree branch index cache view slice
      table tableEq)

end Purelib.LinearAlgebra.SpectralFlow.Clusters
