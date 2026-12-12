module

public import Purelib.LinearAlgebra.SpectralFlow.Clusters.Boundary.Coherent
public import Purelib.Approximation.Gaussian.Geometric.Comparison
import Purelib.Data.Nat.Order
meta import Purelib.Elab.ConstructiveInjectivity

/-! Bounded placement of an original algebraic parameter in a spectral cell. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Clusters

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.LinearAlgebra.Matrix.Hermitian.Path
open Purelib.LinearAlgebra.Matrix.Hermitian.Diagonalization
open Purelib.LinearAlgebra.PolynomialMatrix.Characteristic
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Roots.Coherent.CoherentRoot

/-- A cached box fitting the cell places every sample of its original selected tail there. -/
theorem selected_cell_bounds {n : Nat} {piece : RawPiece n}
    {polynomial : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack polynomial ambient}
    (root : CertifiedName track) (source : GeometricApproximation)
    (sameReal : ∀ stage, (source.sample stage).re = (root.approximation.sample stage).re)
    (cell : ParameterCell piece) (floor : Nat)
    (fit : cell.lower ≤ (root.stateAt floor).box.xLower ∧
      (root.stateAt floor).box.xUpper ≤ cell.upper) :
    ∀ stage, cell.lower ≤ ((source.selectStages (fun stage => floor + stage)
      (fun stage => Nat.le_add_left stage floor)).sample stage).re ∧
      ((source.selectStages (fun stage => floor + stage)
        (fun stage => Nat.le_add_left stage floor)).sample stage).re ≤ cell.upper := by
  intro stage
  have inside := root.sample_state_inside floor (floor + stage) (Nat.le_add_right floor stage)
  rw [GeometricApproximation.selectStages_sample, sameReal (floor + stage)]
  exact ⟨fit.1.trans inside.1, inside.2.1.trans fit.2⟩

/-- Locate the same root and retain a proof that its selected source lies in the cell. -/
@[expose] def locatedFromCellBox {n : Nat} {pieces : List (RawPiece n)}
    {polynomial : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack polynomial ambient}
    (root : CertifiedName track) (chain : Chain pieces) (source : GeometricApproximation)
    (agreement : Equivalence.NamedEquivalent root.value.name source.toApproximation.toNamed)
    (real : ∀ stage, (source.sample stage).im = 0)
    (sameReal : ∀ stage, (source.sample stage).re = (root.approximation.sample stage).re)
    (index : Fin pieces.length) (cell : ParameterCell (pieces.get index)) (floor : Nat)
    (fit : cell.lower ≤ (root.stateAt floor).box.xLower ∧
      (root.stateAt floor).box.xUpper ≤ cell.upper) :
    {location : RootLocation pieces root // location.index = index ∧
      ∀ stage, cell.lower ≤ (location.source.sample stage).re ∧
        (location.source.sample stage).re ≤ cell.upper} := by
  let stages := fun stage : Nat => floor + stage
  have above : ∀ stage, stage ≤ stages stage := fun stage => Nat.le_add_left stage floor
  let selected := source.selectStages stages above
  have inside := selected_cell_bounds root source sameReal cell floor fit
  let location := RootLocation.ofBounds chain index selected
    (agreement.trans (source.selectedStages_equivalent stages above).toNamed)
    (fun stage => by
      change ((source.selectStages stages above).sample stage).im = 0
      rw [GeometricApproximation.selectStages_sample]
      exact real (stages stage))
    (fun stage => ⟨cell.lower_in_piece.trans (inside stage).1,
      (inside stage).2.trans cell.upper_in_piece⟩)
  exact ⟨location, rfl, inside⟩

/-- A finite scan retains each original box until it fits the requested cell or the budget ends. -/
inductive CellFitAttempt {n : Nat} {pieces : List (RawPiece n)}
    {polynomial : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack polynomial ambient}
    (root : CertifiedName track) (index : Fin pieces.length) (cell : ParameterCell (pieces.get index)) :
    Nat → Nat → Type where
  /-- The finite budget is exhausted without asserting a fit. -/
  | exhausted {start} : CellFitAttempt root index cell start 0
  /-- The original cached box fits the same requested cell. -/
  | found {start budget} (current : WindingOneState polynomial ambient)
      (current_eq : current = root.stateAt start)
      (fit : cell.lower ≤ current.box.xLower ∧ current.box.xUpper ≤ cell.upper) :
      CellFitAttempt root index cell start (budget + 1)
  /-- This original cached box failed the fit test; retain it and the remaining attempt. -/
  | next {start budget} (current : WindingOneState polynomial ambient)
      (current_eq : current = root.stateAt start)
      (unresolved : ¬ (cell.lower ≤ current.box.xLower ∧ current.box.xUpper ≤ cell.upper))
      (rest : CellFitAttempt root index cell (start + 1) budget) :
      CellFitAttempt root index cell start (budget + 1)

constructive_injectivity CellFitAttempt

/-- Scan at most the requested number of the original cached root boxes. -/
@[expose] def attemptCellFit {n : Nat} {pieces : List (RawPiece n)}
    {polynomial : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack polynomial ambient}
    (root : CertifiedName track) (index : Fin pieces.length) (cell : ParameterCell (pieces.get index)) :
    (start budget : Nat) → CellFitAttempt root index cell start budget
  | _, 0 => .exhausted
  | start, budget + 1 =>
      let current := root.stateAt start
      if fit : cell.lower ≤ current.box.xLower ∧ current.box.xUpper ≤ cell.upper then
        .found current rfl fit
      else
        .next current rfl fit (attemptCellFit root index cell (start + 1) budget)

/-- Count the original cache stages inspected by the bounded cell scan. -/
@[expose] def CellFitAttempt.spent {n : Nat} {pieces : List (RawPiece n)}
    {polynomial : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack polynomial ambient}
    {root : CertifiedName track} {index : Fin pieces.length} {cell : ParameterCell (pieces.get index)} :
    {start budget : Nat} → CellFitAttempt root index cell start budget → Nat
  | _, _, .exhausted => 0
  | _, _, .found _ _ _ => 1
  | _, _, .next _ _ _ rest => rest.spent + 1

/-- The scan cannot spend more original stages than requested. -/
theorem CellFitAttempt.spent_le {n : Nat} {pieces : List (RawPiece n)}
    {polynomial : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack polynomial ambient}
    {root : CertifiedName track} {index : Fin pieces.length} {cell : ParameterCell (pieces.get index)}
    {start budget : Nat} (attempt : CellFitAttempt root index cell start budget) : attempt.spent ≤ budget := by
  induction attempt with
  | exhausted => exact Nat.le_refl 0
  | found => exact Nat.succ_le_succ (Nat.zero_le _)
  | next _ _ _ _ previous => exact Nat.succ_le_succ previous

/-- Read the fitted original stage and its actual box inequalities, if the scan found one. -/
@[expose] def CellFitAttempt.fittingStage {n : Nat} {pieces : List (RawPiece n)}
    {polynomial : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack polynomial ambient}
    {root : CertifiedName track} {index : Fin pieces.length} {cell : ParameterCell (pieces.get index)} :
    {start budget : Nat} → CellFitAttempt root index cell start budget →
      Option {floor : Nat // cell.lower ≤ (root.stateAt floor).box.xLower ∧
        (root.stateAt floor).box.xUpper ≤ cell.upper}
  | _, _, .exhausted => none
  | start, _, .found _ currentEq fit => some ⟨start, by rw [← currentEq]; exact fit⟩
  | _, _, .next _ _ _ rest => rest.fittingStage

/-- Read the same original root's selected location and cell membership from the bounded scan. -/
@[expose] def CellFitAttempt.location {n : Nat} {pieces : List (RawPiece n)}
    {polynomial : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack polynomial ambient}
    {root : CertifiedName track} {index : Fin pieces.length} {cell : ParameterCell (pieces.get index)}
    {start budget : Nat} (attempt : CellFitAttempt root index cell start budget)
    (chain : Chain pieces) (source : GeometricApproximation)
    (agreement : Equivalence.NamedEquivalent root.value.name source.toApproximation.toNamed)
    (real : ∀ stage, (source.sample stage).im = 0)
    (sameReal : ∀ stage, (source.sample stage).re = (root.approximation.sample stage).re) :
    Option (Nat × {location : RootLocation pieces root // location.index = index ∧
      ∀ stage, cell.lower ≤ (location.source.sample stage).re ∧
        (location.source.sample stage).re ≤ cell.upper}) :=
  attempt.fittingStage.map fun found =>
    (found.val, locatedFromCellBox root chain source agreement real sameReal index cell found.val found.property)

/-- A fitted cached box supplies the membership used by the boundary exclusion. -/
theorem cellBox_slice_not_zero {n : Nat} {piece : RawPiece n}
    {polynomial : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack polynomial ambient}
    (root : CertifiedName track) (source : GeometricApproximation)
    (agreement : Equivalence.NamedEquivalent root.value.name source.toApproximation.toNamed)
    (real : ∀ stage, (source.sample stage).im = 0)
    (sameReal : ∀ stage, (source.sample stage).re = (root.approximation.sample stage).re)
    (cell : ParameterCell piece) (floor : Nat)
    (fit : cell.lower ≤ (root.stateAt floor).box.xLower ∧
      (root.stateAt floor).box.xUpper ≤ cell.upper)
    {hermitian : CoefficientHermitian piece} {boundary : Rational}
    (prepared : BoundaryWitness piece hermitian cell boundary)
    (clear : EndpointClear prepared.anchor.diagonalization)
    (paid : 4 * ((n : Rational) * prepared.variation) ≤ clear.inverse.actionGap)
    (cache : CoefficientCache piece) (slice : SpectralSlice cache (⟨boundary, 0⟩ : Canonical)) :
    ¬ Nonempty (Equivalence.NamedEquivalent (slice.coherent root.value).name
      (CoherentNamed.Coherence.exact 0).name) := by
  let stages := fun stage : Nat => floor + stage
  have above : ∀ stage, stage ≤ stages stage := fun stage => Nat.le_add_left stage floor
  let selected := source.selectStages stages above
  exact prepared.slice_not_zero clear paid cache slice root.value selected
    (agreement.trans (source.selectedStages_equivalent stages above).toNamed)
    (fun stage => by
      change ((source.selectStages stages above).sample stage).im = 0
      rw [GeometricApproximation.selectStages_sample]
      exact real (stages stage))
    (selected_cell_bounds root source sameReal cell floor fit)

/-- A stage returned by the actual bounded scan excludes a paid characteristic boundary zero. -/
theorem CellFitAttempt.fitted_slice_not_zero {n : Nat} {pieces : List (RawPiece n)}
    {polynomial : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack polynomial ambient}
    {root : CertifiedName track} {index : Fin pieces.length} {cell : ParameterCell (pieces.get index)}
    {start budget : Nat} (_attempt : CellFitAttempt root index cell start budget)
    (found : {floor : Nat // cell.lower ≤ (root.stateAt floor).box.xLower ∧
      (root.stateAt floor).box.xUpper ≤ cell.upper})
    (source : GeometricApproximation)
    (agreement : Equivalence.NamedEquivalent root.value.name source.toApproximation.toNamed)
    (real : ∀ stage, (source.sample stage).im = 0)
    (sameReal : ∀ stage, (source.sample stage).re = (root.approximation.sample stage).re)
    {hermitian : CoefficientHermitian (pieces.get index)} {boundary : Rational}
    (prepared : BoundaryWitness (pieces.get index) hermitian cell boundary)
    (clear : EndpointClear prepared.anchor.diagonalization)
    (paid : 4 * ((n : Rational) * prepared.variation) ≤ clear.inverse.actionGap)
    (cache : CoefficientCache (pieces.get index)) (slice : SpectralSlice cache (⟨boundary, 0⟩ : Canonical)) :
    ¬ Nonempty (Equivalence.NamedEquivalent (slice.coherent root.value).name
      (CoherentNamed.Coherence.exact 0).name) :=
  cellBox_slice_not_zero root source agreement real sameReal cell found.val found.property
    prepared clear paid cache slice

end Purelib.LinearAlgebra.SpectralFlow.Clusters
