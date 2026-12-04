module

public import Purelib.LinearAlgebra.PolynomialMatrix.Characteristic.Roots
public import Purelib.LinearAlgebra.Matrix.Hermitian.Path.Piece
import Purelib.LinearAlgebra.Matrix.Hermitian.Coercivity.Determinant
import Purelib.LinearAlgebra.Matrix.Arithmetic
public import Purelib.Polynomial.Dense.Gaussian.Multiplicity.Basis.Context.Cofactor
public import Purelib.Polynomial.Dense.Gaussian.Bounds.Box
public import Purelib.RootIsolation.Track.Exclusion.Uniform
public import Purelib.RootIsolation.Exact.Basic
public import Purelib.Geometry.Rational.Box.Intervals
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Geometry.Rational.Box.Sample
import Purelib.Data.List.Map
import Purelib.Tactic.Ring

/-! Quantitative clearance of the original Hermitian characteristic family. -/

public section

namespace Purelib.LinearAlgebra.PolynomialMatrix.Characteristic

open Purelib.Data.Gaussian.Basic (Canonical conj)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Matrix.Hermitian (IsHermitian shifted shifted_determinant_lower)
open Purelib.LinearAlgebra.Matrix.Hermitian.Path (RawPiece CoefficientHermitian)
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Gaussian.Squarefree.Decomposition
open Purelib.Polynomial.Dense.Gaussian.Multiplicity.Basis.Context.Basic (PositiveContext
  positiveContexts positiveContexts_length positiveContexts_get_focus positiveContexts_focuses)
open Purelib.Polynomial.Dense.Gaussian.Bounds.Box (denseEvalNormMajorant
  denseEvalNormMajorant_pos normSq_eval_le_denseEvalNormMajorant)
open Purelib.Data.Rat.Fraction.Order.Arithmetic (mul_le_mul_of_nonneg_left_direct
  le_of_mul_le_mul_right_direct exact_rational_sq_pos pow_pos_direct
  pow_le_pow_direct sq_nonneg_direct neg_le_neg_direct neg_lt_neg_direct lt_of_not_ge_direct)
open Purelib.Geometry.Rational (Box)
open Purelib.RootIsolation.Track.Exclusion.Uniform (refinePastUniformMargin
  refinePastUniformMargin_refines refinePastUniformMargin_separated)

/-- The original Hermitian characteristic specialization has imaginary-height clearance.

The bound refers to the actual normalized characteristic polynomial of the
given piece at its displayed real parameter. It includes dimension zero and
does not assume the spectral argument is nonreal. -/
theorem atParameter_normSq_lower {n : Nat} (piece : RawPiece n)
    (hermitian : CoefficientHermitian piece) (t : Rational) (z : Canonical) :
    (z.im ^ 2) ^ n ≤
      Purelib.Data.Gaussian.Norm.Basic.normSq
        ((atParameter piece.entries ⟨t, 0⟩).eval z) := by
  let matrix := piece.eval t
  let negative := SquareMatrix.Arithmetic.neg matrix
  have negativeHermitian : IsHermitian negative := by
    intro row column
    rw [SquareMatrix.Arithmetic.neg_apply, SquareMatrix.Arithmetic.neg_apply]
    have original := piece.eval_hermitian hermitian t row column
    rw [original]
    apply Purelib.Data.Gaussian.Basic.ext <;> rfl
  have bound := shifted_determinant_lower negativeHermitian (-z)
  have same : shifted negative (-z) = SquareMatrix.matrixOfFn (fun row column =>
      (if row = column then z else 0) - (piece.entries row column).eval ⟨t, 0⟩) := by
    apply SquareMatrix.matrix_ext
    intro row column
    rw [shifted, SquareMatrix.add_apply, SquareMatrix.Arithmetic.neg_apply,
      SquareMatrix.Multiplication.scaleIdentity_apply, SquareMatrix.matrixOfFn_apply,
      show matrix row column = (piece.entries row column).eval ⟨t, 0⟩ from
        Evaluation.evalMatrix_apply _ _ _ _]
    by_cases equal : row = column
    · rw [ite_eq_left equal, ite_eq_left equal, neg_neg]
      ring1
    · rw [ite_eq_right equal, ite_eq_right equal]
      ring1
  rw [same, Purelib.Data.Gaussian.Basic.neg_im, show (-z.im) ^ 2 = z.im ^ 2 by ring1] at bound
  rw [atParameter, DensePolynomial.eval_normalize, eval_specialization]
  exact bound

/-- A retained factor controls the original characteristic clearance on a box.

The factor is the focused occurrence in the exact positive preprocessing of
the characteristic polynomial. The other original factors, including the
unit and remaining multiplicity, supply the computed cofactor majorant. -/
theorem factor_normSq_lower {n : Nat} (piece : RawPiece n)
    (hermitian : CoefficientHermitian piece) (t : Rational)
    (preprocessing : Compute.PositivePreprocessing
      (atParameter piece.entries ⟨t, 0⟩))
    (context : PositiveContext preprocessing.decomposition.positiveMultiplicityEntries)
    (box : Box) (z : Canonical) (inside : box.Contains z) :
    (z.im ^ 2) ^ n ≤
      Purelib.Data.Gaussian.Norm.Basic.normSq (context.focus.part.polynomial.eval z) *
        denseEvalNormMajorant (context.singleCofactor preprocessing.decomposition) box := by
  have factor := context.focusFactorization preprocessing.decomposition rfl
  have identity := Gaussian.Factorization.Identity.eval_factorization factor z
  rw [DensePolynomial.eval_normalize] at identity
  have bound := atParameter_normSq_lower piece hermitian t z
  rw [identity, Purelib.Data.Gaussian.Norm.Basic.normSq_mul] at bound
  exact bound.trans (mul_le_mul_of_nonneg_left_direct
    (normSq_eval_le_denseEvalNormMajorant _ inside)
    (Purelib.Data.Gaussian.Norm.Basic.normSq_nonneg _))

/-- An exact root of a retained positive factor has zero imaginary coordinate.

The factor is an occurrence in the original characteristic preprocessing.
The result applies to its displayed exact root without selecting an
eigenvector or assuming that any other root has been classified. -/
theorem factor_exactRoot_im_zero {n : Nat} (piece : RawPiece n)
    (hermitian : CoefficientHermitian piece) (t : Rational)
    (preprocessing : Compute.PositivePreprocessing
      (atParameter piece.entries ⟨t, 0⟩))
    (context : PositiveContext preprocessing.decomposition.positiveMultiplicityEntries)
    (root : Gaussian.Roots.Certificate.ExactRoot
      context.focus.part.polynomial) : root.point.im = 0 := by
  have factor := context.focusFactorization preprocessing.decomposition rfl
  have identity := Gaussian.Factorization.Identity.eval_factorization
    factor root.point
  rw [DensePolynomial.eval_normalize, root.root, zero_mul] at identity
  have bound := atParameter_normSq_lower piece hermitian t root.point
  rw [identity, Purelib.Data.Gaussian.Norm.Basic.normSq_zero] at bound
  by_cases zero : root.point.im = 0
  · exact zero
  · have positive := pow_pos_direct (exact_rational_sq_pos zero) n
    exact False.elim ((not_lt_of_ge bound) positive)

/-- Read the factor context at the same bounded positive-entry index.

The context comes from the original ordered preprocessing list, with the
same index reinterpreted through its proved context-list length equality. -/
@[expose] def positiveContextAt {n : Nat} (piece : RawPiece n) (t : Rational)
    (preprocessing : Compute.PositivePreprocessing
      (atParameter piece.entries ⟨t, 0⟩))
    (index : Fin preprocessing.decomposition.positiveMultiplicityEntries.length) :
    PositiveContext preprocessing.decomposition.positiveMultiplicityEntries :=
  (positiveContexts preprocessing.decomposition.positiveMultiplicityEntries).get
    (Fin.cast (positiveContexts_length _).symm index)

/-- The indexed context focuses the original entry at that same index. -/
theorem positiveContextAt_focus {n : Nat} (piece : RawPiece n) (t : Rational)
    (preprocessing : Compute.PositivePreprocessing
      (atParameter piece.entries ⟨t, 0⟩))
    (index : Fin preprocessing.decomposition.positiveMultiplicityEntries.length) :
    (positiveContextAt piece t preprocessing index).focus =
      preprocessing.decomposition.positiveMultiplicityEntries.get index := by
  have identity : Fin.cast (positiveContexts_length _)
      (Fin.cast (positiveContexts_length _).symm index) = index := Fin.ext rfl
  have focus := positiveContexts_get_focus preprocessing.decomposition.positiveMultiplicityEntries
    (Fin.cast (positiveContexts_length _).symm index)
  rw [identity] at focus
  exact focus

/-- Every exact root at an original positive-entry index is real.

The root retains its exact polynomial owner, identified by the indexed
context readback, and the original characteristic piece and preprocessing. -/
theorem positiveEntry_exactRoot_im_zero {n : Nat} (piece : RawPiece n)
    (hermitian : CoefficientHermitian piece) (t : Rational)
    (preprocessing : Compute.PositivePreprocessing
      (atParameter piece.entries ⟨t, 0⟩))
    (index : Fin preprocessing.decomposition.positiveMultiplicityEntries.length)
    (root : Gaussian.Roots.Certificate.ExactRoot
      (preprocessing.decomposition.positiveMultiplicityEntries.get index).part.polynomial) :
    root.point.im = 0 := by
  let converted : Gaussian.Roots.Certificate.ExactRoot
      (positiveContextAt piece t preprocessing index).focus.part.polynomial :=
    ⟨root.point, by
      rw [positiveContextAt_focus]
      exact root.root⟩
  exact factor_exactRoot_im_zero piece hermitian t preprocessing
    (positiveContextAt piece t preprocessing index) converted

/-- Every exact linear root returned by the actual characteristic isolator is real.

The positive result's original factor-list equation identifies each returned
box factor with an occurrence in the computed preprocessing. Higher-degree
box owners retain their separate track obligations. -/
theorem isolate_linearRoots_real {n : Nat} (piece : RawPiece n)
    (hermitian : CoefficientHermitian piece) (t : Rational) :
    match isolate piece.entries ⟨t, 0⟩ with
    | .positive _ factors _ _ =>
        ∀ boxed ∈ factors, match boxed.result with
          | .linear root _ => root.point.im = 0
          | .higher _ _ => True
    | _ => True := by
  have computed := isolate_factors piece.entries ⟨t, 0⟩
  cases observed : isolate piece.entries ⟨t, 0⟩ with
  | zero certificate => exact True.intro
  | constant nonzero degree => exact True.intro
  | positive preprocessing factors nonempty pairwise =>
      rw [observed] at computed
      intro boxed member
      rw [computed] at member
      obtain ⟨entry, member, entryEq⟩ := Purelib.Data.List.Map.mem_map.mp member
      have focusMember : entry ∈ (positiveContexts
          preprocessing.decomposition.positiveMultiplicityEntries).map
            (fun context => context.focus) := by
        rw [positiveContexts_focuses]
        exact member
      obtain ⟨context, _, focusEq⟩ := Purelib.Data.List.Map.mem_map.mp focusMember
      subst boxed
      cases result : (Purelib.RootIsolation.FTA.Multiplicity.Build.isolateBoxFactor entry).result with
      | linear root degree =>
          let converted : Gaussian.Roots.Certificate.ExactRoot
              context.focus.part.polynomial := ⟨root.point, by rw [focusEq]; exact root.root⟩
          exact factor_exactRoot_im_zero piece hermitian t preprocessing context converted
      | higher boxes degree => exact True.intro

/-- Refine an original factor track away from a region with certified imaginary clearance.

The region is contained in the same ambient box used for the cofactor
majorant. Its supplied positive height margin pays that majorant uniformly;
the resulting separation concerns the same factor and original track. -/
theorem factor_track_separated {n : Nat} (piece : RawPiece n)
    (hermitian : CoefficientHermitian piece) (t : Rational)
    (preprocessing : Compute.PositivePreprocessing
      (atParameter piece.entries ⟨t, 0⟩))
    (context : PositiveContext preprocessing.decomposition.positiveMultiplicityEntries)
    (ambient region : Box)
    (track : Purelib.RootIsolation.Track.Basic.WindingOneTrack context.focus.part.polynomial ambient)
    (current : Purelib.RootIsolation.State.WindingOne.Basic.WindingOneState
      context.focus.part.polynomial ambient)
    (lower : Rational) (positive : 0 < lower)
    (contained : ∀ z, region.Contains z → ambient.Contains z)
    (margin : ∀ z, region.Contains z →
      lower * denseEvalNormMajorant (context.singleCofactor preprocessing.decomposition) ambient ≤
        (z.im ^ 2) ^ n) :
    (refinePastUniformMargin track current lower positive).box.Separated region := by
  apply refinePastUniformMargin_separated context.focus.degreePositive track current lower positive
  intro z inRegion
  apply le_of_mul_le_mul_right_direct _
    (denseEvalNormMajorant_pos (context.singleCofactor preprocessing.decomposition) ambient)
  exact (margin z inRegion).trans
    (factor_normSq_lower piece hermitian t preprocessing context ambient z (contained z inRegion))

private theorem factor_track_no_height {n : Nat} (piece : RawPiece n)
    (hermitian : CoefficientHermitian piece) (t : Rational)
    (preprocessing : Compute.PositivePreprocessing (atParameter piece.entries ⟨t, 0⟩))
    (context : PositiveContext preprocessing.decomposition.positiveMultiplicityEntries)
    (ambient : Box)
    (track : Purelib.RootIsolation.Track.Basic.WindingOneTrack context.focus.part.polynomial ambient)
    (current : Purelib.RootIsolation.State.WindingOne.Basic.WindingOneState
      context.focus.part.polynomial ambient)
    (height : Rational) (heightPositive : 0 < height)
    (heightBound : ∀ z, current.box.Contains z → height ≤ z.im ∨ height ≤ -z.im) : False := by
  let majorant := denseEvalNormMajorant (context.singleCofactor preprocessing.decomposition) ambient
  have majorantPositive : 0 < majorant := denseEvalNormMajorant_pos _ _
  let lower := (height ^ 2) ^ n / majorant
  have lowerPositive : 0 < lower := Purelib.Data.Rat.Fraction.Order.Field.div_pos_direct
    (pow_pos_direct (exact_rational_sq_pos heightPositive.ne') n) majorantPositive
  have margin : ∀ z, current.box.Contains z → lower * majorant ≤ (z.im ^ 2) ^ n := by
    intro z inside
    have squareBound : height ^ 2 ≤ z.im ^ 2 := by
      rcases heightBound z inside with upper | below
      · exact pow_le_pow_direct heightPositive.le upper 2
      · have bound := pow_le_pow_direct heightPositive.le below 2
        rw [show (-z.im) ^ 2 = z.im ^ 2 by ring1] at bound
        exact bound
    have powers := pow_le_pow_direct (sq_nonneg_direct height) squareBound n
    rw [show lower * majorant = (height ^ 2) ^ n from
      Purelib.Data.Rat.Fraction.Field.div_mul_cancel_of_ne _ _ majorantPositive.ne']
    exact powers
  have separated := factor_track_separated piece hermitian t preprocessing context ambient
    current.box track current lower lowerPositive (fun _ inside => current.refinesAmbient.contains inside)
    margin
  have nested := refinePastUniformMargin_refines track current lower lowerPositive
  have anchorInside := (refinePastUniformMargin track current lower lowerPositive).box.contains_anchor
  exact (separated.points_ne anchorInside (nested.contains anchorInside)) rfl

/-- Every state of a retained characteristic factor track meets the real axis.

The original winding-one track and current state remain unchanged. If either
imaginary endpoint lay strictly on one side of zero, its rational distance
and the original cofactor majorant would give a positive exclusion request;
the resulting nested refinement cannot be separated from its own parent. -/
theorem factor_track_meets_realAxis {n : Nat} (piece : RawPiece n)
    (hermitian : CoefficientHermitian piece) (t : Rational)
    (preprocessing : Compute.PositivePreprocessing (atParameter piece.entries ⟨t, 0⟩))
    (context : PositiveContext preprocessing.decomposition.positiveMultiplicityEntries)
    (ambient : Box)
    (track : Purelib.RootIsolation.Track.Basic.WindingOneTrack context.focus.part.polynomial ambient)
    (current : Purelib.RootIsolation.State.WindingOne.Basic.WindingOneState
      context.focus.part.polynomial ambient) : current.box.yLower ≤ 0 ∧ 0 ≤ current.box.yUpper := by
  constructor
  · by_contra notBelow
    have positive : 0 < current.box.yLower := lt_of_not_ge_direct notBelow
    exact factor_track_no_height piece hermitian t preprocessing context ambient track current
      current.box.yLower positive (fun _ inside => Or.inl inside.2.2.1)
  · by_contra notAbove
    have negative : current.box.yUpper < 0 := lt_of_not_ge_direct notAbove
    have positive : 0 < -current.box.yUpper := by
      have reverse := neg_lt_neg_direct negative
      rw [neg_zero] at reverse
      exact reverse
    apply factor_track_no_height piece hermitian t preprocessing context ambient track current
      (-current.box.yUpper) positive
    intro z inside
    exact Or.inr (neg_le_neg_direct inside.2.2.2)

/-- A characteristic track state reads back as a real interval in its original box.

The equivalence concerns the exact rational horizontal projection; it does not
assert that an arbitrary point in that interval is a polynomial root. -/
theorem factor_track_realInterval_contains {n : Nat} (piece : RawPiece n)
    (hermitian : CoefficientHermitian piece) (t : Rational)
    (preprocessing : Compute.PositivePreprocessing (atParameter piece.entries ⟨t, 0⟩))
    (context : PositiveContext preprocessing.decomposition.positiveMultiplicityEntries)
    (ambient : Box)
    (track : Purelib.RootIsolation.Track.Basic.WindingOneTrack context.focus.part.polynomial ambient)
    (current : Purelib.RootIsolation.State.WindingOne.Basic.WindingOneState
      context.focus.part.polynomial ambient) (x : Rational) :
    (Purelib.Geometry.Rational.Box.Intervals.horizontalInterval current.box).Contains x ↔
      current.box.Contains ⟨x, 0⟩ := by
  have axis := factor_track_meets_realAxis piece hermitian t preprocessing context ambient track current
  constructor
  · intro inside
    exact ⟨inside.1, inside.2, axis.1, axis.2⟩
  · intro inside
    exact ⟨inside.1, inside.2.1⟩

/-- A track refinement gives nested real interval bounds with the requested accuracy.

Both intervals are the existing horizontal projections of the exact input and
output states. The squared width bound follows from the retained diagonal bound. -/
theorem factor_track_realInterval_refine {n : Nat} (piece : RawPiece n)
    (hermitian : CoefficientHermitian piece) (t : Rational)
    (preprocessing : Compute.PositivePreprocessing (atParameter piece.entries ⟨t, 0⟩))
    (context : PositiveContext preprocessing.decomposition.positiveMultiplicityEntries)
    (ambient : Box)
    (track : Purelib.RootIsolation.Track.Basic.WindingOneTrack context.focus.part.polynomial ambient)
    (current : Purelib.RootIsolation.State.WindingOne.Basic.WindingOneState
      context.focus.part.polynomial ambient) (epsilon : Rational) (positive : 0 < epsilon) :
    let refined := track.refine current epsilon positive
    let interval := Purelib.Geometry.Rational.Box.Intervals.horizontalInterval refined.box
    interval.Refines (Purelib.Geometry.Rational.Box.Intervals.horizontalInterval current.box) ∧
      (interval.upper - interval.lower) ^ 2 ≤ epsilon ^ 2 ∧
      refined.box.Contains ⟨interval.lower, 0⟩ := by
  have nested := track.nested current epsilon positive
  have axis := factor_track_meets_realAxis piece hermitian t preprocessing context ambient track
    (track.refine current epsilon positive)
  let box := (track.refine current epsilon positive).box
  have width : (box.xUpper - box.xLower) ^ 2 ≤ box.diagonalSq := by
    calc
      (box.xUpper - box.xLower) ^ 2 = 0 + (box.xUpper - box.xLower) ^ 2 :=
        (zero_add _).symm
      _ ≤ (box.yUpper - box.yLower) ^ 2 + (box.xUpper - box.xLower) ^ 2 :=
        Purelib.Data.Rat.Fraction.Order.Arithmetic.add_le_add_right_direct
          (sq_nonneg_direct _) _
      _ = (box.xUpper - box.xLower) ^ 2 + (box.yUpper - box.yLower) ^ 2 := add_comm _ _
      _ = box.diagonalSq := (Purelib.Geometry.Rational.Box.diagonalSq_eq_original box).symm
  exact ⟨⟨nested.1, nested.2.1⟩, width.trans (track.accurate current epsilon positive),
    le_refl _, box.x_valid, axis.1, axis.2⟩

/-- Every higher-degree track returned by the characteristic isolator meets the real axis.

The original returned factor supplies its retained multiplicity and exact
degree index. The box result's own isolation selects the corresponding
track; no independently supplied track or nonreal-region margin is used. -/
theorem isolate_higherTracks_meet_realAxis {n : Nat} (piece : RawPiece n)
    (hermitian : CoefficientHermitian piece) (t : Rational) :
    match isolate piece.entries ⟨t, 0⟩ with
    | .positive _ factors _ _ =>
        ∀ boxed ∈ factors, match boxed.result with
          | .linear _ _ => True
          | .higher boxes _ => ∀ index,
              let state := (boxes.isolation.trackAt index).initial
              state.box.yLower ≤ 0 ∧ 0 ≤ state.box.yUpper
    | _ => True := by
  have computed := isolate_factors piece.entries ⟨t, 0⟩
  cases observed : isolate piece.entries ⟨t, 0⟩ with
  | zero certificate => exact True.intro
  | constant nonzero degree => exact True.intro
  | positive preprocessing factors nonempty pairwise =>
      rw [observed] at computed
      intro boxed member
      rw [computed] at member
      obtain ⟨entry, member, entryEq⟩ := Purelib.Data.List.Map.mem_map.mp member
      have focusMember : entry ∈ (positiveContexts
          preprocessing.decomposition.positiveMultiplicityEntries).map
            (fun context => context.focus) := by
        rw [positiveContexts_focuses]
        exact member
      obtain ⟨context, _, focusEq⟩ := Purelib.Data.List.Map.mem_map.mp focusMember
      subst boxed
      subst entry
      cases result : (Purelib.RootIsolation.FTA.Multiplicity.Build.isolateBoxFactor context.focus).result with
      | linear root degree => exact True.intro
      | higher boxes degree =>
          intro index
          exact factor_track_meets_realAxis piece hermitian t preprocessing context _
            (boxes.isolation.trackAt index) (boxes.isolation.trackAt index).initial

/-- Every requested refinement of each returned higher-degree track meets the real axis.

The factor membership and degree index are those returned by the original
isolator, and the refined state retains that factor and its ambient box. -/
theorem isolate_higherTrack_refinements_meet_realAxis {n : Nat} (piece : RawPiece n)
    (hermitian : CoefficientHermitian piece) (t : Rational) :
    match isolate piece.entries ⟨t, 0⟩ with
    | .positive _ factors _ _ =>
        ∀ boxed ∈ factors, match boxed.result with
          | .linear _ _ => True
          | .higher boxes _ => ∀ index epsilon (positive : 0 < epsilon),
              let track := boxes.isolation.trackAt index
              let refined := track.refine track.initial epsilon positive
              refined.box.yLower ≤ 0 ∧ 0 ≤ refined.box.yUpper
    | _ => True := by
  have computed := isolate_factors piece.entries ⟨t, 0⟩
  cases observed : isolate piece.entries ⟨t, 0⟩ with
  | zero certificate => exact True.intro
  | constant nonzero degree => exact True.intro
  | positive preprocessing factors nonempty pairwise =>
      rw [observed] at computed
      intro boxed member
      rw [computed] at member
      obtain ⟨entry, member, entryEq⟩ := Purelib.Data.List.Map.mem_map.mp member
      have focusMember : entry ∈ (positiveContexts
          preprocessing.decomposition.positiveMultiplicityEntries).map
            (fun context => context.focus) := by
        rw [positiveContexts_focuses]
        exact member
      obtain ⟨context, _, focusEq⟩ := Purelib.Data.List.Map.mem_map.mp focusMember
      subst boxed
      subst entry
      cases result : (Purelib.RootIsolation.FTA.Multiplicity.Build.isolateBoxFactor context.focus).result with
      | linear root degree => exact True.intro
      | higher boxes degree =>
          intro index epsilon positive
          exact factor_track_meets_realAxis piece hermitian t preprocessing context _
            (boxes.isolation.trackAt index)
            ((boxes.isolation.trackAt index).refine (boxes.isolation.trackAt index).initial epsilon positive)

/-- The actual characteristic owner list has its full weight and real-axis readings.

Exact linear owners have real points. Each higher owner retains its original
degree-indexed track, and every requested refinement meets the real axis.
The weighted count uses those same returned factors and multiplicities; it
does not assert that an arbitrary rational point of a box is a root. -/
theorem isolate_weighted_realOwners {n : Nat} (piece : RawPiece n)
    (hermitian : CoefficientHermitian piece) (t : Rational) :
    match isolate piece.entries ⟨t, 0⟩ with
    | .positive _ factors _ _ =>
        weightedOwnerCount factors = n ∧
        ∀ boxed ∈ factors, match boxed.result with
          | .linear root _ => root.point.im = 0
          | .higher boxes _ => ∀ index epsilon (positive : 0 < epsilon),
              let track := boxes.isolation.trackAt index
              let refined := track.refine track.initial epsilon positive
              refined.box.yLower ≤ 0 ∧ 0 ≤ refined.box.yUpper
    | _ => True := by
  have count := isolate_weightedOwnerCount piece.entries ⟨t, 0⟩
  have linear := isolate_linearRoots_real piece hermitian t
  have higher := isolate_higherTrack_refinements_meet_realAxis piece hermitian t
  cases observed : isolate piece.entries ⟨t, 0⟩ with
  | zero certificate => exact True.intro
  | constant nonzero degree => exact True.intro
  | positive preprocessing factors nonempty pairwise =>
      rw [observed] at count linear higher
      constructor
      · exact count
      · intro boxed member
        have linearBox := linear boxed member
        have higherBox := higher boxed member
        cases result : boxed.result with
        | linear root degree =>
            rw [result] at linearBox
            exact linearBox
        | higher boxes degree =>
            rw [result] at higherBox
            exact higherBox

end Purelib.LinearAlgebra.PolynomialMatrix.Characteristic
