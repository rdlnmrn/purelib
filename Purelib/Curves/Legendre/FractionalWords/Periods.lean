module
public import Purelib.Approximation.Gaussian.Process.Homography
public import Purelib.Approximation.Gaussian.Name.Coherent.Homography.Preparation
public import Purelib.Approximation.Gaussian.FractionalAction.Integral.Words.Product
import Purelib.Topology.Knot.Braid.Word.Basic
import Purelib.Approximation.Gaussian.FractionalAction.Integral.Comparison
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence
import Purelib.Approximation.Matrix.Operational.Integral.Action
import Purelib.LinearAlgebra.Matrix.Multiplication
public import Purelib.Topology.Knot.Braid.ThreeStrand.Integral.Dual

import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.FractionalAction.Integral.Words.Fold.Basic
import Purelib.Approximation.Gaussian.FractionalAction.Integral.Words.Fold.Comparison
import Purelib.Approximation.Gaussian.FractionalAction.Integral.Words.Fold.Reversal
public import Purelib.Approximation.Gaussian.FractionalAction.Integral.Words.Homogeneous
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Approximation.Gaussian.Vector.Operational.Basic
import Purelib.Approximation.Matrix.Operational.Integral.Word
public import Purelib.Curves.Legendre.FractionalWords.Braid
import Purelib.LinearAlgebra.Matrix.Basic
import Purelib.LinearAlgebra.Matrix.Integral.Word
import Purelib.Approximation.Gaussian.FractionalAction.Integral.Basic
import Init.Prelude
import Purelib.Approximation.Gaussian.FractionalAction.Integral.Composition.Basic
import Purelib.Approximation.Gaussian.Division.Prepared.Denominator

namespace Purelib.Curves.Legendre.FractionalWords.Periods

open Purelib
open Purelib.Approximation.Gaussian.Division
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Approximation.Gaussian.FractionalAction.Integral
open Purelib.Approximation.Gaussian.FractionalAction.Integral.Words
open Purelib.Approximation.Gaussian.FractionalAction.Integral.Words.Fold
open Purelib.Approximation.Gaussian.FractionalAction.Integral.Words.Fold.Basic
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product
open Purelib.Approximation.Gaussian.Vector.Operational.Basic
open Purelib.Approximation.Matrix.Operational.Integral
open Purelib.Curves.Legendre.FractionalWords
open Purelib.LinearAlgebra.Matrix
open Purelib.LinearAlgebra.Matrix.Integral
open Purelib.Topology.Knot
open Purelib.Topology.Knot.Braid.ThreeStrand.Integral

public section

/-!
# Finite-word Legendre fractional transport

This module folds convention-locked integral matrices and their precisely
indexed denominator preparations.  It keeps the unconditional homogeneous
matrix product separate from stepwise productive division, then proves that a
fully prepared fold agrees with one prepared quotient by the folded matrix.
For period transport it also reverses the generator list while transposing
each homology matrix, and proves that this finite fold is exactly the dual
`periodMatrix` action.
-/

open Purelib.Approximation

open Purelib.Approximation.Gaussian.FractionalAction.Integral.Basic

/-- Transposed generator matrices in the reverse list order forced by dual period transport.

The reversal is essential: transposition reverses the homology matrix product. -/
@[expose] def periodBraidMatrices (word : Braid.Word 3) :
    List IntegralMatrix :=
  Word.dualMatrices (Braid.braidMatrices word)

/-- The finite fold of the reversed transposed generators is exactly the dual matrix acting on the period column. -/
theorem matrixProduct_periodBraidMatrices
    (word : Braid.Word 3) :
    Word.matrixProduct (periodBraidMatrices word) =
      Dual.periodMatrix word := by
  rw [periodBraidMatrices, Word.matrixProduct_dualMatrices,
    Braid.matrixProduct_braidMatrices]
  rfl

open Purelib.Geometry.Projective
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → ChartMatrix

/-- Observe a whole dual period braid on one input cursor state without choosing intermediate affine charts.

The reverse braid certifies that the folded matrix is nonsingular, so the caller supplies only the word and
the original input state. Poles of any individual generator remain valid projective readings. -/
@[expose] def projectivePeriodObservation (word : Braid.Word 3) (source : Gaussian.Process)
    (s : source.State) : Approximation.Observation Line.GaussianLine Chordal.Basic.chordalSq :=
  source.homography (ChartMatrix.ofIntegralMatrix (Dual.periodMatrix word))
    (ChartMatrix.ofIntegralMatrix_nonsingular (Dual.periodMatrix_inverse_identities word).2) s

/-- The observed period witness reads the original witness through the convention-locked traversal word. -/
theorem projectivePeriodObservation_witness (word : Braid.Word 3) (source : Gaussian.Process)
    (s : source.State) :
    (projectivePeriodObservation word source s).witness =
      Gaussian.FractionalAction.Integral.Words.Product.projectiveWord (periodBraidMatrices word)
        (Line.Proj.affine (source.witness s).val) := by
  unfold Gaussian.FractionalAction.Integral.Words.Product.projectiveWord
  rw [matrixProduct_periodBraidMatrices]
  rfl

/-- A prepared final chart reads the homogeneous word observation at its original source state. -/
theorem projectivePeriodObservation_affine (word : Braid.Word 3) (tau : CoherentNamed)
    (chart : Gaussian.Process.Homography.PreparedChart tau (ChartMatrix.ofIntegralMatrix (Dual.periodMatrix word)))
    (s : chart.output.name.process.State) :
    (chart.output.name.process.witness s).val =
      Line.Gaussian.Proj.affineReading (projectivePeriodObservation word tau.name.process s.source).witness :=
  chart.output_witness (ChartMatrix.ofIntegralMatrix_nonsingular (Dual.periodMatrix_inverse_identities word).2) s

/-- The inverse braid recovers the original affine witness from the projective observation at every source state. -/
theorem projectivePeriodObservation_reverse (word : Braid.Word 3) (source : Gaussian.Process) (s : source.State) :
    Gaussian.FractionalAction.Integral.Words.Product.projectiveWord (periodBraidMatrices word.inverse)
      (projectivePeriodObservation word source s).witness = Line.Proj.affine (source.witness s).val := by
  rw [projectivePeriodObservation_witness]
  apply Gaussian.FractionalAction.Integral.Words.Product.projectiveWord_reversal
  rw [matrixProduct_periodBraidMatrices, matrixProduct_periodBraidMatrices]
  exact (Dual.periodMatrix_inverse_identities word).2

/-- For an arbitrary finite braid word, its dual homogeneous period rows are the stepwise action of the reversed
transposed generator list. -/
@[expose] def periodBraidRows_word (word : Braid.Word 3)
    (tau : CoherentNamed) :
    Gaussian.Vector.Operational.Basic.VectorEquivalent
      (Action.matrixAction
        (Dual.periodMatrix word)
        (fractionalVector tau))
      (Word.blockAction (periodBraidMatrices word) (fractionalVector tau)) := by
  rw [← matrixProduct_periodBraidMatrices word]
  exact Homogeneous.fractionalRows_word (periodBraidMatrices word) tau

/-- The preparations needed to execute the dual action of every generator and compare it with the one exact folded
period matrix. -/
@[expose] def PeriodFoldPreparations (word : Braid.Word 3)
    (tau : CoherentNamed) : Type 1 :=
  FoldPreparations tau (periodBraidMatrices word)

/-- Reindex the retained combined preparation by the proved equality between the finite dual fold and `periodMatrix`. -/
@[expose] def PeriodFoldPreparations.periodPreparation
    (word : Braid.Word 3) (tau : CoherentNamed)
    (preparations : PeriodFoldPreparations word tau) :
    Prepared.DenominatorPreparation
      (fractionalDenominator
        (Dual.periodMatrix word) tau) := by
  rw [← matrixProduct_periodBraidMatrices word]
  exact FoldPreparations.combined (periodBraidMatrices word) preparations

/-- One productive quotient by the exact dual period matrix agrees with the actual stepwise execution of all reversed
transposed generators. -/
@[expose] def periodOutput_equivalent_foldAction
    (word : Braid.Word 3) (tau : CoherentNamed)
    (preparations : PeriodFoldPreparations word tau) :
    NamedEquivalent
      (fractionalLinear
        (Dual.periodMatrix word) tau
        (preparations.periodPreparation word tau)).name
      (foldAction tau (periodBraidMatrices word) preparations).name
        :=
  NamedEquivalent.trans
    (Comparison.fractionalLinear_of_matrix_eq
      (matrixProduct_periodBraidMatrices word).symm tau
      (preparations.periodPreparation word tau)
      (FoldPreparations.combined (periodBraidMatrices word) preparations))
    (Comparison.productOutput_equivalent_foldAction
      (periodBraidMatrices word) tau preparations)

/-- The stepwise productive dual word satisfies the fraction-free quotient equation for the exact period matrix. -/
@[expose] def periodFold_denominator_mul
    (word : Braid.Word 3) (tau : CoherentNamed)
    (preparations : PeriodFoldPreparations word tau) :
    NamedEquivalent
      (CoherentNamed.mul
        (fractionalDenominator
          (Dual.periodMatrix word) tau)
        (foldAction tau (periodBraidMatrices word)
          preparations)).name
      (fractionalNumerator
        (Dual.periodMatrix word) tau).name := by
  let matrix := Dual.periodMatrix word
  let denominator := fractionalDenominator matrix tau
  let direct := fractionalLinear matrix tau
    (preparations.periodPreparation word tau)
  let folded := foldAction tau (periodBraidMatrices word)
    preparations
  have directToFold : NamedEquivalent direct.name folded.name := by
    simpa only [matrix, direct, folded] using
      periodOutput_equivalent_foldAction word tau preparations
  have replaceFold : NamedEquivalent
      (CoherentNamed.mul denominator folded).name
      (CoherentNamed.mul denominator direct).name :=
    Congruence.coherentMul_respects
      denominator denominator folded direct
      (NamedEquivalent.refl denominator.name)
      (NamedEquivalent.symm directToFold)
  exact NamedEquivalent.trans replaceFold
    (by
      simpa only [matrix, denominator, direct] using
        denominator_mul_fractionalLinear matrix tau
          (preparations.periodPreparation word tau))

/-- The dual period fold of the inverse braid is a left inverse of the dual period fold of the original braid. -/
theorem periodBraidMatrices_inverse_left
    (word : Braid.Word 3) :
    Multiplication.mul
        (Word.matrixProduct (periodBraidMatrices word.inverse))
        (Word.matrixProduct (periodBraidMatrices word)) =
      Multiplication.identity := by
  rw [matrixProduct_periodBraidMatrices,
    matrixProduct_periodBraidMatrices]
  exact
    (Dual.periodMatrix_inverse_identities
      word).2

/-- The corresponding dual period folds are inverse in the other multiplication order as well. -/
theorem periodBraidMatrices_inverse_right
    (word : Braid.Word 3) :
    Multiplication.mul
        (Word.matrixProduct (periodBraidMatrices word))
        (Word.matrixProduct (periodBraidMatrices word.inverse)) =
      Multiplication.identity := by
  rw [matrixProduct_periodBraidMatrices,
    matrixProduct_periodBraidMatrices]
  exact
    (Dual.periodMatrix_inverse_identities
      word).1

open Purelib.Approximation.Gaussian.FractionalAction.Integral.Words.Product (projectiveWord projectiveWord_reversal)

/-- Concatenated dual braids act on possible readings in reverse word order, including intermediate poles. -/
theorem projectivePeriodObservation_append (first second : Braid.Word 3) (source : Gaussian.Process)
    (s : source.State) (point : Line.GaussianLine) :
    (projectivePeriodObservation (first ++ second) source s).Possible point ↔
      ∃ middle, (projectivePeriodObservation second source s).Possible middle ∧
        point = projectiveWord (periodBraidMatrices first) middle := by
  unfold projectiveWord
  rw [matrixProduct_periodBraidMatrices]
  apply source.homography_possible_mul_iff
  rw [Dual.periodMatrix_append, ChartMatrix.ofIntegralMatrix_mul]

/-- Reversing the braid recovers the unique input pair a homogeneous reading must have come from.

Its second coordinate must return to one and its first must be possible at the original state. -/
theorem projectivePeriodObservation_possible_iff_reverse (word : Braid.Word 3) (source : Gaussian.Process)
    (s : source.State) (point : Line.GaussianLine) :
    (projectivePeriodObservation word source s).Possible point ↔
      let back := projectiveWord (periodBraidMatrices word.inverse) point
      back.q = 1 ∧ source.Possible s back.p := by
  let forward := projectiveWord (periodBraidMatrices word)
  let reverse := projectiveWord (periodBraidMatrices word.inverse)
  have readings : (projectivePeriodObservation word source s).Possible point ↔
      ∃ x, source.Possible s x ∧ point = forward (Line.Proj.affine x) := by
    dsimp only [forward, projectiveWord]
    rw [matrixProduct_periodBraidMatrices]
    rfl
  refine readings.trans ?_
  change _ ↔ (reverse point).q = 1 ∧ source.Possible s (reverse point).p
  constructor
  · rintro ⟨x, member, rfl⟩
    rw [show reverse (forward (Line.Proj.affine x)) = Line.Proj.affine x from
      projectiveWord_reversal _ _ (periodBraidMatrices_inverse_left word) _]
    exact ⟨rfl, member⟩
  · rintro ⟨unit, member⟩
    have affine : reverse point = Line.Proj.affine (reverse point).p := Line.Proj.ext rfl unit
    exact ⟨_, member, (projectiveWord_reversal _ _ (periodBraidMatrices_inverse_right word) point).symm.trans
      (congrArg forward affine)⟩

/-- For every finite braid word, a prepared stepwise dual action followed by the prepared dual action of the inverse
word returns the original normalized period ratio operationally. -/
@[expose] def periodBraidWord_foldReversal (word : Braid.Word 3)
    (tau : CoherentNamed)
    (preparations : Reversal.FoldReversalPreparations
      (periodBraidMatrices word)
        (periodBraidMatrices word.inverse) tau) :
    NamedEquivalent
      (foldAction
        (foldAction tau (periodBraidMatrices word)
          preparations.forward)
        (periodBraidMatrices word.inverse) preparations.reverse).name
      tau.name :=
  Reversal.foldAction_reversal (periodBraidMatrices word)
    (periodBraidMatrices word.inverse) tau preparations
    (periodBraidMatrices_inverse_left word)

end

end Purelib.Curves.Legendre.FractionalWords.Periods
