module

public import Purelib.LinearAlgebra.PolynomialMatrix.Characteristic.Specialization
public import Purelib.RootIsolation.FTA.Multiplicity.Build

/-! Original characteristic specializations and their multiplicity-box owners. -/

public section

namespace Purelib.LinearAlgebra.PolynomialMatrix.Characteristic

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Gaussian.Multiplicity.Basis
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.RootIsolation

/-- The normalized actual characteristic polynomial at the original parameter. -/
@[expose] def atParameter {n : Nat} (entries : Basic.Matrix Canonical n) (t : Canonical) :
    DensePolynomial Canonical :=
  (Bivariate.Specialization.atInner t (polynomial entries)).normalize

/-- Run the original multiplicity-box constructor on the actual characteristic specialization.

The returned result is indexed by the same normalized coefficient polynomial;
its positive branch retains the original preprocessing and box-factor owners. -/
@[expose] def isolate {n : Nat} (entries : Basic.Matrix Canonical n) (t : Canonical) :
    FTA.Multiplicity.Basic.BoxResult (atParameter entries t) :=
  FTA.Multiplicity.Build.isolateByBoxes (atParameter entries t)

/-- The original characteristic specialization is monic with the displayed matrix dimension. -/
theorem atParameter_leading {n : Nat} (entries : Basic.Matrix Canonical n) (t : Canonical) :
    Leading.LeadingTerm (atParameter entries t) n 1 :=
  specialization_monicLeading entries t

/-- The actual result cannot be zero; the constant and positive branches retain the dimension test. -/
theorem isolate_shape {n : Nat} (entries : Basic.Matrix Canonical n) (t : Canonical) :
    match isolate entries t with
    | .zero _ => False
    | .constant _ _ => n = 0
    | .positive _ _ _ _ => 0 < n := by
  have leading := atParameter_leading entries t
  cases observed : isolate entries t with
  | zero zero =>
      rw [leading.nonzero] at zero
      exact Bool.noConfusion zero
  | constant _ degreeZero =>
      exact leading.degree_eq.symm.trans degreeZero
  | positive preprocessing _ _ _ =>
      have positive := preprocessing.degreePositive
      rw [leading.degree_eq] at positive
      exact positive

/-- The factor list in the actual positive box result is the original computed list.

This equation concerns the result of `isolateByBoxes` itself. It does not
assert coverage for an arbitrary independently supplied `BoxResult`. -/
theorem isolate_factors {n : Nat} (entries : Basic.Matrix Canonical n) (t : Canonical) :
    match isolate entries t with
    | .positive preprocessing factors _ _ =>
        factors = preprocessing.decomposition.positiveMultiplicityEntries.map
          FTA.Multiplicity.Build.isolateBoxFactor
    | _ => True := by
  unfold isolate FTA.Multiplicity.Build.isolateByBoxes
  cases observed : Gaussian.Squarefree.Decomposition.Compute.preprocess (atParameter entries t) with
  | zero certificate =>
      exact True.intro
  | constant nonzero degreeZero =>
      exact True.intro
  | positive preprocessing =>
      rfl

/-- The preprocessing retained by the actual positive box result is the constructor's original preprocessing.

The equation links the positive branch to the same characteristic polynomial
used by the executable isolator, rather than to an independently supplied result. -/
theorem isolate_preprocessing {n : Nat} (entries : Basic.Matrix Canonical n) (t : Canonical) :
    match isolate entries t with
    | .positive preprocessing _ _ _ =>
        Gaussian.Squarefree.Decomposition.Compute.preprocess (atParameter entries t) =
          .positive preprocessing
    | _ => True := by
  unfold isolate FTA.Multiplicity.Build.isolateByBoxes
  cases observed : Gaussian.Squarefree.Decomposition.Compute.preprocess (atParameter entries t) with
  | zero certificate => exact True.intro
  | constant nonzero degreeZero => exact True.intro
  | positive preprocessing => rfl

/-- The original positive preprocessing has weighted multiplicity degree equal to the dimension.

The identity uses the exact decomposition belonging to this same normalized
characteristic specialization, before any individual root is classified. -/
theorem positive_degree {n : Nat} (entries : Basic.Matrix Canonical n) (t : Canonical)
    (preprocessing : Gaussian.Squarefree.Decomposition.Compute.PositivePreprocessing
      (atParameter entries t)) :
    Product.positiveDegree
      preprocessing.decomposition.positiveMultiplicityEntries = n := by
  calc
    _ = (atParameter entries t).normalize.natDegree :=
      preprocessing.decomposition.positiveMultiplicityDegree
    _ = (atParameter entries t).natDegree := DensePolynomial.natDegree_normalize _
    _ = n := (atParameter_leading entries t).degree_eq

/-- Count the actual root owners retained by one characteristic box factor.

An exact linear result retains one root, while a higher result retains the
original isolation's complete list of winding-one tracks. -/
@[expose] def ownerCount (boxed : FTA.Multiplicity.Basic.BoxFactor) : Nat :=
  match boxed.result with
  | .linear _ _ => 1
  | .higher boxes _ => boxes.isolation.tracks.length

/-- The number of retained owners equals the degree of this same factor. -/
theorem ownerCount_eq_degree (boxed : FTA.Multiplicity.Basic.BoxFactor) :
    ownerCount boxed = boxed.entry.part.polynomial.natDegree := by
  cases observed : boxed.result with
  | linear root degree =>
      unfold ownerCount
      rw [observed]
      exact degree.symm
  | higher boxes degree =>
      unfold ownerCount
      rw [observed]
      exact boxes.isolation.tracks_length

/-- Count the actual returned characteristic owners with their original multiplicities.

The fold uses each factor's retained multiplicity and either its exact linear
root or its original complete isolation track list, in the returned order. -/
@[expose] def weightedOwnerCount : List FTA.Multiplicity.Basic.BoxFactor → Nat
  | [] => 0
  | boxed :: rest => boxed.entry.multiplicity * ownerCount boxed + weightedOwnerCount rest

/-- The original boxed factor owners retain the weighted degrees of their input entries. -/
theorem weightedOwnerCount_isolateBoxFactors
    (entries : List Positive.PositiveEntry) :
    weightedOwnerCount (entries.map FTA.Multiplicity.Build.isolateBoxFactor) =
      Product.positiveDegree entries := by
  induction entries with
  | nil => rfl
  | cons entry rest inductionHypothesis =>
      change entry.multiplicity * ownerCount (FTA.Multiplicity.Build.isolateBoxFactor entry) +
          weightedOwnerCount (rest.map FTA.Multiplicity.Build.isolateBoxFactor) =
        entry.multiplicity * entry.part.polynomial.natDegree +
          Product.positiveDegree rest
      rw [ownerCount_eq_degree, inductionHypothesis]
      rfl

/-- The returned positive characteristic result has exactly the dimension's weighted owner count.

The count reads the actual ordered factor list, each original multiplicity and
each exact root or degree-sized isolation. It is independent of any later
classification of those owners as real or nonreal. -/
theorem isolate_weightedOwnerCount {n : Nat} (entries : Basic.Matrix Canonical n) (t : Canonical) :
    match isolate entries t with
    | .positive _ factors _ _ => weightedOwnerCount factors = n
    | _ => True := by
  have computed := isolate_factors entries t
  cases observed : isolate entries t with
  | zero certificate => exact True.intro
  | constant nonzero degree => exact True.intro
  | positive preprocessing factors nonempty pairwise =>
      rw [observed] at computed
      change weightedOwnerCount factors = n
      rw [computed, weightedOwnerCount_isolateBoxFactors]
      exact positive_degree entries t preprocessing

/-- Assert the weighted owner count of a positive characteristic isolation result.

The predicate retains the original result and does not replace or recompute
its factor list. Other result branches impose no count assertion. -/
@[expose] def OwnerCountCorrect (dimension : Nat) {p : DensePolynomial Canonical}
    (result : FTA.Multiplicity.Basic.BoxResult p) : Prop :=
  match result with
  | .positive _ factors _ _ => weightedOwnerCount factors = dimension
  | _ => True

/-- The named owner-count assertion holds for the actual characteristic isolation. -/
theorem isolate_ownerCountCorrect {n : Nat} (entries : Basic.Matrix Canonical n) (t : Canonical) :
    OwnerCountCorrect n (isolate entries t) := by
  unfold OwnerCountCorrect
  have computed := isolate_factors entries t
  cases observed : isolate entries t with
  | zero certificate => exact True.intro
  | constant nonzero degree => exact True.intro
  | positive preprocessing factors nonempty pairwise =>
      rw [observed] at computed
      change weightedOwnerCount factors = n
      rw [computed, weightedOwnerCount_isolateBoxFactors]
      exact positive_degree entries t preprocessing

/-- The retained original positive factors reproduce the characteristic value.

The same decomposition supplies the nonzero unit and the ordered powered
factor values. No assertion about the location or reality of their roots is made. -/
theorem positive_product {n : Nat} (entries : Basic.Matrix Canonical n) (t z : Canonical)
    (preprocessing : Gaussian.Squarefree.Decomposition.Compute.PositivePreprocessing
      (atParameter entries t)) :
    (atParameter entries t).eval z =
      Positive.unitValue preprocessing.decomposition.multiplicityBasis.entries *
        Positive.positiveValue
          preprocessing.decomposition.positiveMultiplicityEntries z := by
  rw [← DensePolynomial.eval_normalize (atParameter entries t) z]
  exact preprocessing.decomposition.eval_positiveMultiplicityEntries z

end Purelib.LinearAlgebra.PolynomialMatrix.Characteristic
