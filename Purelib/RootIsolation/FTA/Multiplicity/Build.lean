module
public import Purelib.Data.List.Map.Nonempty
import Purelib.Data.List.Pairwise
import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Polynomial.Dense.Gaussian.Multiplicity.Basis.Positive
import Purelib.Polynomial.Dense.Gaussian.Squarefree.Decomposition.Compute
import Purelib.Polynomial.Dense.Gaussian.Squarefree.Part
public import Purelib.RootIsolation.FTA.Multiplicity.Basic
public import Purelib.RootIsolation.FTA.Positive.Build
public import Purelib.Polynomial.Dense.Gaussian.Multiplicity.Decomposition
import Purelib.Data.Gaussian.Basic
import Purelib.Polynomial.Dense.Basic
public import Purelib.Polynomial.Dense.Gaussian.Multiplicity.CoprimeRelation
import Purelib.Polynomial.Dense.Gaussian.Squarefree.Decomposition.Basic
import Purelib.RootIsolation.FTA.Positive.Input

open Purelib

open Purelib.Polynomial

open Purelib.RootIsolation

section
@[expose] public section

/-!
# Box-only general-polynomial isolation after squarefree preprocessing

This is the Paper-I general-polynomial layer.  It computes the exact
pairwise-coprime positive multiplicity basis and runs the standalone box
theorem once for every displayed basis factor.  No finite-name or cylinder
module is imported.
-/

namespace Purelib.RootIsolation.FTA.Multiplicity.Build

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Multiplicity.Basis
open Purelib.RootIsolation.FTA.Multiplicity.Basic (BoxFactor BoxResult)

/-- Run the positive-degree box construction for the exact squarefree factor of a retained positive multiplicity entry.
-/
def isolateBoxFactor (entry : Positive.PositiveEntry) : BoxFactor :=
  { entry := entry
    result := FTA.Positive.Build.provePositive
      { squarefree := entry.factor.squarefree
        degreePositive := entry.factor.degreePositive } }

/-- Run the standalone box theorem once for each positive multiplicity-basis
factor. -/
def isolateByBoxes (p : CoefficientPolynomial) : BoxResult p :=
  match _preprocessing : Squarefree.Decomposition.Compute.preprocess p with
  | .zero certificate => .zero certificate
  | .constant nonzero degreeZero => .constant nonzero degreeZero
  | .positive positive =>
      let entries := positive.decomposition.positiveMultiplicityEntries
      .positive positive (entries.map isolateBoxFactor)
        (Data.List.Map.Nonempty.map_ne_nil isolateBoxFactor
          positive.decomposition.positiveMultiplicityEntries_nonempty)
        (by
          apply Data.List.Pairwise.pairwise_map.mpr
          apply List.Pairwise.imp (R := fun left right =>
            Multiplicity.CoprimeRelation left.part right.part) ?_
              positive.decomposition.positiveMultiplicityEntries_pairwise
          intro left right related
          simpa only [isolateBoxFactor, BoxFactor.factor,
            Positive.PositiveEntry.factor,
            Squarefree.Part.toFactor,
            Squarefree.Part.Factor.toPart, -eq_self, -iff_self] using related)

private theorem map_entry_isolateBoxFactor :
    ∀ entries : List Positive.PositiveEntry,
      (entries.map isolateBoxFactor).map BoxFactor.entry = entries
  | [] => rfl
  | _ :: remaining => congrArg (_ :: ·) (map_entry_isolateBoxFactor remaining)

private theorem weightedDegreeSum_eq_positiveDegree :
    ∀ entries : List Positive.PositiveEntry,
      (entries.map fun entry =>
        entry.multiplicity * entry.part.polynomial.natDegree).sum =
        Product.positiveDegree entries
  | [] => rfl
  | entry :: remaining => by
      simp only [List.map_cons, List.sum_cons, Product.positiveDegree]
      rw [weightedDegreeSum_eq_positiveDegree remaining]

private theorem factorDegreeSum_eq_entries :
    ∀ factors : List BoxFactor,
      (factors.map fun boxed =>
        boxed.occurrenceCount * boxed.factor.polynomial.natDegree).sum =
        ((factors.map BoxFactor.entry).map fun entry =>
          entry.multiplicity * entry.part.polynomial.natDegree).sum
  | [] => rfl
  | head :: remaining => by
      change head.occurrenceCount * head.factor.polynomial.natDegree +
          (remaining.map fun boxed =>
            boxed.occurrenceCount * boxed.factor.polynomial.natDegree).sum =
        head.entry.multiplicity * head.entry.part.polynomial.natDegree +
          ((remaining.map BoxFactor.entry).map fun entry =>
            entry.multiplicity * entry.part.polynomial.natDegree).sum
      exact congrArg (head.entry.multiplicity * head.entry.part.polynomial.natDegree + ·)
        (factorDegreeSum_eq_entries remaining)

/-- Every positive result returned by `isolateByBoxes` isolates exactly the
positive multiplicity entries of its retained squarefree preprocessing. -/
theorem isolateByBoxes_positive_factors_entries
    {p : CoefficientPolynomial}
    {preprocessing : Squarefree.Decomposition.Compute.PositivePreprocessing p}
    {factors : List BoxFactor}
    {factorsNonempty : factors ≠ []}
    {factorsPairwiseCoprime : factors.Pairwise fun left right =>
      Multiplicity.CoprimeRelation
        (Squarefree.Part.Factor.toPart left.factor)
        (Squarefree.Part.Factor.toPart right.factor)}
    (observed : isolateByBoxes p =
      .positive preprocessing factors factorsNonempty factorsPairwiseCoprime) :
    factors.map BoxFactor.entry =
      preprocessing.decomposition.positiveMultiplicityEntries := by
  unfold isolateByBoxes at observed
  cases hPre : Squarefree.Decomposition.Compute.preprocess p with
  | zero certificate =>
      rw [hPre] at observed
      cases observed
  | constant nonzero degreeZero =>
      rw [hPre] at observed
      cases observed
  | positive positive =>
      rw [hPre] at observed
      cases observed
      exact map_entry_isolateBoxFactor preprocessing.decomposition.positiveMultiplicityEntries

/-- The multiplicity-weighted degrees of the factors returned by `isolateByBoxes`
sum exactly to the degree of the input polynomial. -/
theorem isolateByBoxes_positive_degree_sum
    {p : CoefficientPolynomial}
    {preprocessing : Squarefree.Decomposition.Compute.PositivePreprocessing p}
    {factors : List BoxFactor}
    {factorsNonempty : factors ≠ []}
    {factorsPairwiseCoprime : factors.Pairwise fun left right =>
      Multiplicity.CoprimeRelation
        (Squarefree.Part.Factor.toPart left.factor)
        (Squarefree.Part.Factor.toPart right.factor)}
    (observed : isolateByBoxes p =
      .positive preprocessing factors factorsNonempty factorsPairwiseCoprime) :
    (factors.map fun boxed =>
      boxed.occurrenceCount * boxed.factor.polynomial.natDegree).sum = p.natDegree := by
  calc
    (factors.map fun boxed =>
        boxed.occurrenceCount * boxed.factor.polynomial.natDegree).sum =
      ((factors.map BoxFactor.entry).map fun entry =>
        entry.multiplicity * entry.part.polynomial.natDegree).sum :=
      factorDegreeSum_eq_entries factors
    _ = (preprocessing.decomposition.positiveMultiplicityEntries.map fun entry =>
          entry.multiplicity * entry.part.polynomial.natDegree).sum := by
        rw [isolateByBoxes_positive_factors_entries observed]
    _ = Product.positiveDegree preprocessing.decomposition.positiveMultiplicityEntries :=
        weightedDegreeSum_eq_positiveDegree _
    _ = p.normalize.natDegree := preprocessing.decomposition.positiveMultiplicityDegree
    _ = p.natDegree := Dense.Basic.DensePolynomial.natDegree_normalize p

end Purelib.RootIsolation.FTA.Multiplicity.Build

end
