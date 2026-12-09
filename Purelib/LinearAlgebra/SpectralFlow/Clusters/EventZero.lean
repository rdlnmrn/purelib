module

public import Purelib.LinearAlgebra.SpectralFlow.Clusters.RootFamily
public import Purelib.LinearAlgebra.PolynomialMatrix.Characteristic.Spectrum
import Purelib.LinearAlgebra.SpectralFlow.Clusters.Rectangle
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Polynomial.Dense.Gaussian.Factorization.Identity
import Purelib.Data.List.Map

/-! Event-time characteristic zeroes of the original matrix path. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Clusters

open Purelib.Data
open Gaussian.Basic (Canonical)
open Rat.Fraction (Rational)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Matrix.Hermitian (shifted)
open Purelib.LinearAlgebra.Matrix.Hermitian.Path
open Purelib.LinearAlgebra.Matrix.Determinant.Laplace (scalarDeterminant)
open Purelib.LinearAlgebra.PolynomialMatrix.Characteristic
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius quarterRadius_nonneg)
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Gaussian.Squarefree
open Purelib.Polynomial.Dense.Gaussian.Squarefree.Decomposition
open Purelib.Polynomial.Dense.Gaussian.Multiplicity.Basis.Context.Basic
open Purelib.RootIsolation

/-- A singular original matrix has zero in its actual characteristic polynomial.

The specialization and determinant come from the same piece and rational
parameter. This applies in every dimension and uses the existing norm identity. -/
theorem characteristic_zero_of_determinant_zero {n : Nat} (piece : RawPiece n) (value : Rational)
    (singular : scalarDeterminant n (piece.eval value) = 0) :
    (atParameter piece.entries ⟨value, 0⟩).eval 0 = 0 := by
  apply Gaussian.Norm.Basic.normSq_eq_zero.mp
  rw [characteristic_normSq_shifted]
  have same : shifted (piece.eval value) 0 = piece.eval value := by
    apply SquareMatrix.matrix_ext
    intro row column
    rw [shifted, SquareMatrix.add_apply, SquareMatrix.Multiplication.scaleIdentity_apply, neg_zero]
    by_cases equal : row = column
    · rw [ite_eq_left equal, add_zero]
    · rw [ite_eq_right equal, add_zero]
  rw [same, singular, Gaussian.Norm.Basic.normSq_zero]

/-- An exact root of a returned factor zeros the original evaluated matrix determinant.

The factor and its bounded position belong to the inventory's actual positive
isolation. Its focused cofactor comes from that same preprocessing. -/
theorem exactFactor_determinant_zero {n : Nat} {piece : RawPiece n}
    (inventory : PieceDeterminantInventory piece)
    {preprocessing : Compute.PositivePreprocessing inventory.polynomial}
    {factors : List FTA.Multiplicity.Basic.BoxFactor} {nonempty : factors ≠ []}
    {pairwise : factors.Pairwise fun left right => Gaussian.Multiplicity.CoprimeRelation
      (Part.Factor.toPart left.factor) (Part.Factor.toPart right.factor)}
    (observed : inventory.isolation.result = .positive preprocessing factors nonempty pairwise)
    (index : Fin factors.length)
    (root : Gaussian.Roots.Certificate.ExactRoot (factors.get index).entry.part.polynomial)
    (real : root.point.im = 0) : scalarDeterminant n (piece.eval root.point.re) = 0 := by
  let entries := factors.map fun factor => factor.entry
  let entryIndex : Fin entries.length := ⟨index.val, by
    change index.val < (factors.map fun factor => factor.entry).length
    rw [Purelib.Data.List.Map.length_map]
    exact index.isLt⟩
  let contexts := positiveContexts entries
  let context := contexts.get (Fin.cast (positiveContexts_length entries).symm entryIndex)
  have focus : context.focus = (factors.get index).entry := by
    have selected := positiveContexts_get_focus entries (Fin.cast (positiveContexts_length entries).symm entryIndex)
    have identity : Fin.cast (positiveContexts_length entries)
        (Fin.cast (positiveContexts_length entries).symm entryIndex) = entryIndex := Fin.ext rfl
    rw [identity] at selected
    have mapped := Purelib.Data.List.Map.getElem_map (fun factor : FTA.Multiplicity.Basic.BoxFactor => factor.entry)
      factors index.val index.isLt entryIndex.isLt
    exact selected.trans mapped
  have focused : context.focus.part.polynomial.eval root.point = 0 := by
    rw [focus]
    exact root.root
  have polynomialZero : inventory.polynomial.eval root.point = 0 := by
    rw [← Basic.DensePolynomial.eval_normalize inventory.polynomial root.point]
    rw [Gaussian.Factorization.Identity.eval_factorization
      (context.focusFactorization preprocessing.decomposition (inventory.isolation.positive_entries observed)),
      focused, zero_mul]
  have pointEq : (⟨root.point.re, 0⟩ : Canonical) = root.point := by
    apply Gaussian.Basic.ext
    · rfl
    · exact real.symm
  have evaluated := inventory.eval root.point.re
  rw [pointEq, polynomialZero] at evaluated
  exact evaluated.symm

/-- The exact zero source has the residual forced by the original matrix determinant. -/
theorem characteristic_zero_residual {n : Nat} {piece : RawPiece n} {value : Rational}
    (singular : scalarDeterminant n (piece.eval value) = 0) (index : Nat) :
    Gaussian.Norm.Basic.normSq ((atParameter piece.entries ⟨value, 0⟩).eval
      ((GeometricApproximation.exact 0).sample index)) ≤ quarterRadius 0 index := by
  change Gaussian.Norm.Basic.normSq ((atParameter piece.entries ⟨value, 0⟩).eval 0) ≤ _
  rw [characteristic_zero_of_determinant_zero piece value singular, Gaussian.Norm.Basic.normSq_zero]
  exact quarterRadius_nonneg (by decide) index

set_option genInjectivity false in
/-- Retained positive determinant-factor isolation branch for an event-time zero. -/
structure EventZeroFactor {n : Nat} {piece : RawPiece n} (inventory : PieceDeterminantInventory piece) where
  /-- The original positive multiplicity preprocessing. -/
  preprocessing : Compute.PositivePreprocessing inventory.polynomial
  /-- The ordered factors returned by that isolation. -/
  factors : List FTA.Multiplicity.Basic.BoxFactor
  /-- The positive branch has at least one factor. -/
  nonempty : factors ≠ []
  /-- The original factors retain their pairwise coprimality. -/
  pairwise : factors.Pairwise fun left right => Gaussian.Multiplicity.CoprimeRelation
    (Part.Factor.toPart left.factor) (Part.Factor.toPart right.factor)
  /-- The factors and preprocessing are the actual retained isolation result. -/
  observed : inventory.isolation.result = .positive preprocessing factors nonempty pairwise

set_option genInjectivity false in
/-- Selected linear determinant factor and its real exact root at the event parameter. -/
structure EventZeroRoot (factors : List FTA.Multiplicity.Basic.BoxFactor) (value : Rational) where
  /-- The original factor occurrence. -/
  factorIndex : Fin factors.length
  /-- The exact root returned by that factor. -/
  root : Gaussian.Roots.Certificate.ExactRoot (factors.get factorIndex).entry.part.polynomial
  /-- The returned factor is linear. -/
  degree : (factors.get factorIndex).entry.part.polynomial.natDegree = 1
  /-- The exact root is the actual returned branch. -/
  branch : (factors.get factorIndex).result = .linear root degree
  /-- The original parameter root is real. -/
  real : root.point.im = 0
  /-- The event parameter is the real coordinate of that original root. -/
  atValue : root.point.re = value

set_option genInjectivity false in
/-- The original event-time spectrum and its selected zero root.

The location retains the original residual-selection cache and factor/root
index. Its determinant proof concerns the same original piece and parameter. -/
structure EventZero {n : Nat} (piece : RawPiece n) (value : Rational) where
  /-- The original determinant inventory. -/
  inventory : PieceDeterminantInventory piece
  /-- The retained positive determinant-factor isolation branch. -/
  factor : EventZeroFactor inventory
  /-- The selected linear factor and real exact root at `value`. -/
  selected : EventZeroRoot factor.factors value
  /-- The computed characteristic isolation at the event time. -/
  spectrum : RationalSpectrum piece value
  /-- The original evaluated matrix is singular. -/
  singular : scalarDeterminant n (piece.eval value) = 0
  /-- The located zero uses the retained spectrum and exact source. -/
  location : RationalSpectrum.ResidualCache spectrum (GeometricApproximation.exact 0) 0 (by decide)
    (characteristic_zero_residual singular)

/-- Construct an event-time zero from an original positive determinant-factor root.

The selected incidence identifies the original piece and cell, while the
factor root and its real coordinate determine the time. No endpoint spectrum
is substituted for the computed event-time spectrum. -/
def ExactIncidences.eventZero {n : Nat} {pieces : List (RawPiece n)}
    {left right epsilon : Rational} (positive : 0 < epsilon) (budget : Nat) (ordered : left ≤ right)
    (height : Rational) (heightPositive : 0 < height)
    (proper : (spectralRectangle left right height ordered heightPositive).Proper)
    {attempts : PathMeshAttempts positive budget ordered height heightPositive proper pieces}
    {value : Rational}
    (incidences : ExactIncidences positive budget ordered height heightPositive proper attempts value)
    (slot : Fin incidences.occurrences.length)
    (inventory : PieceDeterminantInventory (pieces.get (incidences.occurrences.get slot).1))
    {preprocessing : Compute.PositivePreprocessing inventory.polynomial}
    {factors : List FTA.Multiplicity.Basic.BoxFactor} {nonempty : factors ≠ []}
    {pairwise : factors.Pairwise fun left right => Gaussian.Multiplicity.CoprimeRelation
      (Part.Factor.toPart left.factor) (Part.Factor.toPart right.factor)}
    (observed : inventory.isolation.result = .positive preprocessing factors nonempty pairwise)
    (index : Fin factors.length)
    (root : Gaussian.Roots.Certificate.ExactRoot (factors.get index).entry.part.polynomial)
    (degree : (factors.get index).entry.part.polynomial.natDegree = 1)
    (_branch : (factors.get index).result = .linear root degree)
    (real : root.point.im = 0) (atValue : root.point.re = value) :
    EventZero (pieces.get (incidences.occurrences.get slot).1) value := by
  have singular := exactFactor_determinant_zero inventory observed index root real
  rw [atValue] at singular
  let spectrum := RationalSpectrum.prepare (pieces.get (incidences.occurrences.get slot).1) value
  exact ⟨inventory, ⟨preprocessing, factors, nonempty, pairwise, observed⟩,
    ⟨index, root, degree, _branch, real, atValue⟩,
    spectrum, singular, spectrum.locateResidual (GeometricApproximation.exact 0) 0 (by decide)
      (characteristic_zero_residual singular)⟩

end Purelib.LinearAlgebra.SpectralFlow.Clusters
