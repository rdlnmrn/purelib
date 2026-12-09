module

public import Purelib.LinearAlgebra.SpectralFlow.Clusters.RootFamily
public import Purelib.LinearAlgebra.PolynomialMatrix.Characteristic.Coherent
public import Purelib.Data.List.Search
import Purelib.LinearAlgebra.Matrix.Determinant.Schur
import Purelib.Polynomial.Dense.Gaussian.Factorization.Identity
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box
import Purelib.Data.List.Map
import Purelib.Tactic.Ring

/-! Characteristic zeroes at original tracked determinant roots. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Clusters

open Purelib.Data
open Purelib.Data.List.Search
open Gaussian.Basic (Canonical)
open Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Matrix.Hermitian.Path
open Purelib.LinearAlgebra.Matrix.Determinant.Laplace
open Purelib.LinearAlgebra.Matrix.Multiplication (mul scaleIdentity scaleIdentity_mul)
open Purelib.LinearAlgebra.PolynomialMatrix.Characteristic
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Gaussian.Squarefree
open Purelib.Polynomial.Dense.Gaussian.Squarefree.Decomposition
open Purelib.Polynomial.Dense.Gaussian.Multiplicity.Basis.Context.Basic
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Riemann.RootContinuation.CoherentRoot (GaussianPolynomial WindingOneTrack CertifiedName)
open Purelib.RootIsolation

/-- The displayed box's real interval fits inside this original parameter cell. -/
@[expose] def cellFits {n : Nat} {piece : RawPiece n} (box : Box) (cell : ParameterCell piece) : Prop :=
  cell.lower ≤ box.xLower ∧ box.xUpper ≤ cell.upper

/-- Fitting is decidable from the original rational endpoints. -/
instance {n : Nat} {piece : RawPiece n} (box : Box) (cell : ParameterCell piece) :
    Decidable (cellFits box cell) :=
  inferInstanceAs (Decidable (cell.lower ≤ box.xLower ∧ box.xUpper ≤ cell.upper))

/-- Forgetting the original box lookup's proof fields reads the same first fitting cell.

The two finite searches traverse the same ordered list and use the same fit
decision. Neither a later equal cell nor a later fitting cell is substituted. -/
theorem findBoxCell_firstValue {n : Nat} {piece : RawPiece n}
    (cells : List (ParameterCell piece)) (box : Box) :
    (findBoxCell cells box).map Subtype.val =
      firstValue (cellFits box) (fun cell => inferInstanceAs (Decidable (cellFits box cell))) cells := by
  induction cells with
  | nil =>
    rw [findBoxCell, firstValue_nil]
    rfl
  | cons head tail ih =>
    by_cases fit : cellFits box head
    · have accepted : head.lower ≤ box.xLower ∧ box.xUpper ≤ head.upper := fit
      rw [findBoxCell, dite_eq_left accepted, firstValue_cons_pos _ _ _ _ fit]
      rfl
    · have rejected : ¬ (head.lower ≤ box.xLower ∧ box.xUpper ≤ head.upper) := fit
      rw [findBoxCell, dite_eq_right rejected, firstValue_cons_neg _ _ _ _ fit]
      rw [← ih]
      cases findBoxCell tail box <;> rfl

/-- Recover the first fitting bounded occurrence selected by the original box lookup.

The exact returned cell, original list and prior rejections are retained. The
finite occurrence scan is derived from the existing selected value and its
fit evidence, without choosing from an erased existence proof. -/
def findBoxCellOccurrence {n : Nat} {piece : RawPiece n}
    (cells : List (ParameterCell piece)) (box : Box)
    (found : {cell : ParameterCell piece // cell ∈ cells ∧ cellFits box cell})
    (selection : findBoxCell cells box = some found) :
    {occurrence : Occurrence (cellFits box) cells // occurrence.entry = found.val ∧
      firstOccurrence (cellFits box) (fun cell => inferInstanceAs (Decidable (cellFits box cell))) cells =
        some occurrence} := by
  let occurrence := firstAccepted (cellFits box) (fun cell => inferInstanceAs (Decidable (cellFits box cell))) cells
    ⟨found.val, found.property.1, found.property.2⟩
  have values := findBoxCell_firstValue cells box
  rw [selection] at values
  rw [firstValue_eq_occurrence, occurrence.property] at values
  have same : occurrence.val.entry = found.val := by
    exact (Option.some.inj values).symm
  exact ⟨occurrence.val, same, occurrence.property⟩

/-- Read the first-fitting bounded cell occurrence of the original root scan.

The result follows the scan's retained found/next branches. A scan with no
location returns no occurrence, while a found location keeps the exact cell,
root-box stage and the proof that every earlier cell failed the same fit test. -/
def RootCellAttempt.selectedOccurrence {n : Nat} {pieces : List (RawPiece n)}
    {polynomial : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack polynomial ambient}
    (root : CertifiedName track) (index : Fin pieces.length) (mesh : PieceCellMesh (pieces.get index)) :
    {start budget : Nat} → (attempt : RootCellAttempt root index mesh start budget) →
      match attempt.location root index mesh with
      | none => PUnit
      | some located => {occurrence : Occurrence (cellFits (root.stateAt located.stage).box) mesh.cells //
          occurrence.entry = located.cell}
  | _, _, .exhausted => PUnit.unit
  | _, _, .found box boxEq located stageEq selection => by
    have sameBox : box = (root.stateAt located.stage).box := by
      rw [stageEq]
      exact boxEq
    let found : {cell : ParameterCell (pieces.get index) // cell ∈ mesh.cells ∧ cellFits box cell} :=
      ⟨located.cell, located.member, by rw [sameBox]; exact located.fit⟩
    have selected : findBoxCell mesh.cells box = some found := selection
    let occurrence := findBoxCellOccurrence mesh.cells box found selected
    cases sameBox
    exact ⟨occurrence.val, occurrence.property.1⟩
  | _, _, .next _ _ _ rest => selectedOccurrence root index mesh rest

/-- The zero spectral slice evaluates to the same determinant with its dimension sign.

Both polynomials come from the original piece, and the equality applies to
all Gaussian parameter samples, including non-real approximants. -/
theorem zeroSlice_eval {n : Nat} {piece : RawPiece n}
    (inventory : PieceDeterminantInventory piece) (cache : CoefficientCache piece)
    (slice : SpectralSlice cache 0) (parameter : Canonical) :
    slice.coefficients.eval parameter = (-1 : Canonical) ^ n * inventory.polynomial.eval parameter := by
  have pencil : SquareMatrix.matrixOfFn (fun row column =>
      (if row = column then (0 : Canonical) else 0) - (piece.entries row column).eval parameter) =
      mul (scaleIdentity (-1)) (SquareMatrix.matrixOfFn fun row column =>
        (piece.entries row column).eval parameter) := by
    rw [scaleIdentity_mul]
    apply SquareMatrix.matrix_ext
    intro row column
    rw [SquareMatrix.matrixOfFn_apply, SquareMatrix.matrixOfFn_apply, SquareMatrix.matrixOfFn_apply]
    by_cases equal : row = column
    · rw [ite_eq_left equal]
      ring1
    · rw [ite_eq_right equal]
      ring1
  rw [slice.eval_eq_pencil, pencil, scalarDeterminant_mul, scalarDeterminant_scaleIdentity,
    inventory.polynomial_eq, RawPiece.determinant, PolynomialMatrix.Determinant.eval_determinant]

/-- An original higher factor root zeros the actual coherent characteristic slice.

The retained preprocessing supplies the factorization, and the cofactor bound
is computed on the original root box. No finite parameter sample is assumed
to be an exact zero. -/
def trackedFactor_slice_zero {n : Nat} {piece : RawPiece n}
    (inventory : PieceDeterminantInventory piece)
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
    (cache : CoefficientCache piece) (slice : SpectralSlice cache 0) :
    let roots := inventory.isolation.positiveRoots preprocessing factors nonempty pairwise observed
    let root := FactorRootCaches.higherRoot (roots.get factor) boxes degree branch index
    Equivalence.NamedEquivalent (slice.coherent root.value).name (CoherentNamed.Coherence.exact 0).name := by
  let roots := inventory.isolation.positiveRoots preprocessing factors nonempty pairwise observed
  let root := FactorRootCaches.higherRoot (roots.get factor) boxes degree branch index
  let entries := factors.map fun boxed => boxed.entry
  let entryIndex : Fin entries.length := ⟨factor.val, by
    change factor.val < (factors.map fun boxed => boxed.entry).length
    rw [Purelib.Data.List.Map.length_map]
    exact factor.isLt⟩
  let context := (positiveContexts entries).get (Fin.cast (positiveContexts_length entries).symm entryIndex)
  have focus : context.focus = (factors.get factor).entry := by
    have selected := positiveContexts_get_focus entries (Fin.cast (positiveContexts_length entries).symm entryIndex)
    have same : Fin.cast (positiveContexts_length entries)
        (Fin.cast (positiveContexts_length entries).symm entryIndex) = entryIndex := Fin.ext rfl
    rw [same] at selected
    have mapped := Purelib.Data.List.Map.getElem_map (fun boxed : FTA.Multiplicity.Basic.BoxFactor => boxed.entry)
      factors factor.val factor.isLt entryIndex.isLt
    exact selected.trans mapped
  let cofactor := Basic.DensePolynomial.scale ((-1 : Canonical) ^ n)
    (context.singleCofactor preprocessing.decomposition)
  have identity (point : Canonical) : slice.coefficients.eval point =
      (factors.get factor).entry.part.polynomial.eval point * cofactor.eval point := by
    rw [zeroSlice_eval inventory cache slice point,
      ← Basic.DensePolynomial.eval_normalize inventory.polynomial point,
      Gaussian.Factorization.Identity.eval_factorization
        (context.focusFactorization preprocessing.decomposition (inventory.isolation.positive_entries observed)),
      focus, Basic.DensePolynomial.eval_scale]
    ring1
  let ambient := Gaussian.Bounds.RootRadius.Box.largeSquareBox (factors.get factor).entry.part.polynomial
  let bound := Gaussian.Bounds.Box.denseEvalNormBound cofactor ambient
  have nonnegative : 0 ≤ bound := (Gaussian.Bounds.Box.denseHornerNormBounds_nonneg cofactor _).1
  have bounded (stage : Nat) : Gaussian.Norm.Basic.normSq
      (cofactor.eval (root.approximation.sample stage)) ≤ bound :=
    Gaussian.Bounds.Box.normSq_eval_le_denseEvalNormBound cofactor (root.sample_inside stage)
  have zero := root.factor_zero slice.coefficients cofactor identity bound nonnegative bounded
  have sliceAgreement := slice.coherent_agrees root.value root.geometric root.geometric_agrees
  have hornerAgreement := Purelib.Polynomial.Approximation.CoherentEvaluation.evaluate_agrees
    slice.coefficients root.value root.geometric root.geometric_agrees
  exact sliceAgreement.trans (hornerAgreement.symm.trans zero)

section TrackedCell

variable {n : Nat} {pieces : List (RawPiece n)}
variable (meshes : PieceMeshes pieces) (pieceIndex : Fin pieces.length)
variable (inventory : PieceDeterminantInventory (pieces.get pieceIndex))
variable {preprocessing : Compute.PositivePreprocessing inventory.polynomial}
variable {factors : List FTA.Multiplicity.Basic.BoxFactor} {nonempty : factors ≠ []}
variable {pairwise : factors.Pairwise fun left right => Gaussian.Multiplicity.CoprimeRelation
  (Part.Factor.toPart left.factor) (Part.Factor.toPart right.factor)}
variable (observed : inventory.isolation.result = .positive preprocessing factors nonempty pairwise)
variable (factor : Fin factors.length)
variable (boxes : FTA.Squarefree.BoxResult (factors.get factor).entry.part.polynomial)
variable (degree : 2 ≤ (factors.get factor).entry.part.polynomial.natDegree)
variable (branch : (factors.get factor).result = .higher boxes degree)
variable (index : Fin (factors.get factor).entry.part.polynomial.natDegree)
variable (cache : CoefficientCache (pieces.get pieceIndex)) (slice : SpectralSlice cache 0)

/-- Preserve a bounded root-cell scan while deriving its tracked zero when a cell is found.

The original scan, its location equation and all exhausted or unresolved
stages remain in the result. A found cell additionally retains its original
first-fitting original cell occurrence and the computed coherent zero comparison. -/
def trackedFactor_attemptZero {start budget : Nat} :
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
          Equivalence.NamedEquivalent (slice.coherent root.value).name (CoherentNamed.Coherence.exact 0).name := by
  dsimp only
  intro attempt
  let roots := inventory.isolation.positiveRoots preprocessing factors nonempty pairwise observed
  let root := FactorRootCaches.higherRoot (roots.get factor) boxes degree branch index
  cases reading : attempt.location root pieceIndex (meshes.atIndex pieceIndex) with
  | none => exact ⟨attempt, rfl, none, reading.symm, PUnit.unit⟩
  | some located =>
      have occurrence := attempt.selectedOccurrence root pieceIndex (meshes.atIndex pieceIndex)
      rw [reading] at occurrence
      exact ⟨attempt, rfl, some located, reading.symm, occurrence,
        trackedFactor_slice_zero inventory observed factor boxes degree branch index cache slice⟩

end TrackedCell

end Purelib.LinearAlgebra.SpectralFlow.Clusters

end
