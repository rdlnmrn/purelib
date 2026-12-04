module

public import Purelib.LinearAlgebra.SpectralFlow.Clusters.RootIncidence
public import Purelib.LinearAlgebra.Matrix.Hermitian.Path.Inventory

/-! Mesh selections for every retained original determinant-factor root. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Clusters

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.LinearAlgebra.Matrix.Hermitian.Path
open Purelib.LinearAlgebra.PolynomialMatrix.Characteristic
open Purelib.RootIsolation
open Purelib.RootIsolation.FTA.Positive
open Purelib.Polynomial.Dense.Gaussian.Roots.Certificate (ExactRoot)

variable {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
variable {left right epsilon : Rational} (positive : 0 < epsilon) (budget : Nat)
variable (ordered : left ≤ right) (height : Rational) (heightPositive : 0 < height)
variable (proper : (spectralRectangle left right height ordered heightPositive).Proper)
variable {chain : Chain (piece :: tail)} {start classificationBudget : Nat}
variable (attempts : PathMeshAttempts positive budget ordered height heightPositive proper (piece :: tail))

/-- Mesh selection for one retained position, preserving the position's actual classification.

A tracked root retains the bounded scan and both cached preparation selections.
An exact inside root retains every incident occurrence and its cached
preparation, while its original position retains the join scan. -/
@[expose] def RootMeshOutcome {boxed : FTA.Multiplicity.Basic.BoxFactor}
    (roots : FactorRoots boxed) (root : FactorRoot boxed)
    (source : FactorRootCaches.Source roots root)
    (position : FactorRootCaches.PositionWith roots root source chain start classificationBudget)
    (cellStart cellBudget : Nat) : Type 1 := by
  cases root with
  | linear exactRoot degree observed =>
    cases position with
    | up position =>
      cases position with
      | inside real location joins joins_eq =>
        exact ExactIncidences positive budget ordered height heightPositive proper attempts exactRoot.point.re
      | nonreal _ => exact PUnit
      | before _ _ => exact PUnit
      | after _ _ => exact PUnit
  | higher boxes degree observed index =>
    let tracked := FactorRootCaches.higherRoot roots boxes degree observed index
    let cache := position.1
    let classification := position.2
    exact (scan : ClassifiedRootCellAttempt tracked cache
      (attempts.meshes positive budget ordered height heightPositive proper) cellStart cellBudget classification) ×
      ClassifiedBoundaryPreparation tracked positive budget ordered height heightPositive proper
        cache attempts classification ×
      ClassifiedInteriorPreparation tracked positive budget ordered height heightPositive proper
        cache attempts cellStart cellBudget classification scan

/-- Select a mesh result from one original cached position without reclassifying it. -/
@[expose] def prepareRootMeshOutcome {boxed : FTA.Multiplicity.Basic.BoxFactor}
    (roots : FactorRoots boxed) (root : FactorRoot boxed)
    (source : FactorRootCaches.Source roots root)
    (position : FactorRootCaches.PositionWith roots root source chain start classificationBudget)
    (cellStart cellBudget : Nat) :
    RootMeshOutcome positive budget ordered height heightPositive proper attempts roots root source position
      cellStart cellBudget := by
  cases root with
  | linear exactRoot degree observed =>
    cases position with
    | up position =>
      cases position with
      | inside real location joins joins_eq =>
        exact attempts.exactIncidences positive budget ordered height heightPositive proper exactRoot.point.re
      | nonreal _ => exact PUnit.unit
      | before _ _ => exact PUnit.unit
      | after _ _ => exact PUnit.unit
  | higher boxes degree observed index =>
    let tracked := FactorRootCaches.higherRoot roots boxes degree observed index
    let cache := position.1
    let classification := position.2
    let scan := prepareClassifiedRootCells tracked cache
      (attempts.meshes positive budget ordered height heightPositive proper) cellStart cellBudget classification
    exact ⟨scan,
      attempts.classifiedBoundary tracked positive budget ordered height heightPositive proper cache classification,
      attempts.classifiedInterior tracked positive budget ordered height heightPositive proper cache
        cellStart cellBudget classification scan⟩

/-- An exact inside root returns the complete incidence selection of the retained path attempts. -/
theorem prepareRootMeshOutcome_linear_inside {boxed : FTA.Multiplicity.Basic.BoxFactor}
    (roots : FactorRoots boxed) (root : ExactRoot boxed.entry.part.polynomial)
    (degree : boxed.entry.part.polynomial.natDegree = 1) (observed : boxed.result = .linear root degree)
    (real : root.point.im = 0) (location : Location (piece :: tail) root.point.re)
    (joins : ExactRootJoinAttempt root chain) (joins_eq : joins = chain.locateExactRootJoin root)
    (cellStart cellBudget : Nat) :
    prepareRootMeshOutcome (start := start) (classificationBudget := classificationBudget)
      positive budget ordered height heightPositive proper attempts roots (.linear root degree observed)
      PUnit.unit ⟨.inside real location joins joins_eq⟩ cellStart cellBudget =
      attempts.exactIncidences positive budget ordered height heightPositive proper root.point.re := rfl

/-- One mesh outcome for every position in the original retained index list.

The recursive type follows the position cache itself, so no owner or unresolved
classification can be removed by filtering the returned family. -/
@[expose] def RootMeshFamily.Outcomes {left right epsilon : Rational} (positive : 0 < epsilon) (budget : Nat)
    (ordered : left ≤ right) (height : Rational) (heightPositive : 0 < height)
    (proper : (spectralRectangle left right height ordered heightPositive).Proper)
    (attempts : PathMeshAttempts positive budget ordered height heightPositive proper (piece :: tail))
    {factors : List FTA.Multiplicity.Basic.BoxFactor}
    {roots : FactorRootCaches factors} (cellStart cellBudget : Nat) :
    {indices : List (RootIndex factors)} → RootPositions roots chain start classificationBudget indices → Type 1
  | _, .nil => PUnit
  | _, .cons (head := head) source position rest =>
    RootMeshOutcome positive budget ordered height heightPositive proper attempts
      (roots.get head.factor) head.factorRoot source position cellStart cellBudget ×
      RootMeshFamily.Outcomes positive budget ordered height heightPositive proper attempts cellStart cellBudget rest

/-- Traverse the original position cache once and select each root's mesh outcome. -/
def RootMeshFamily.prepare {left right epsilon : Rational} (positive : 0 < epsilon) (budget : Nat)
    (ordered : left ≤ right) (height : Rational) (heightPositive : 0 < height)
    (proper : (spectralRectangle left right height ordered heightPositive).Proper)
    (attempts : PathMeshAttempts positive budget ordered height heightPositive proper (piece :: tail))
    {factors : List FTA.Multiplicity.Basic.BoxFactor}
    {roots : FactorRootCaches factors} (cellStart cellBudget : Nat) :
    {indices : List (RootIndex factors)} → (positions : RootPositions roots chain start classificationBudget indices) →
      RootMeshFamily.Outcomes positive budget ordered height heightPositive proper attempts
        cellStart cellBudget positions
  | _, .nil => PUnit.unit
  | _, .cons (head := head) source position rest =>
    ⟨prepareRootMeshOutcome positive budget ordered height heightPositive proper attempts
        (roots.get head.factor) head.factorRoot source position cellStart cellBudget,
      RootMeshFamily.prepare positive budget ordered height heightPositive proper attempts
        cellStart cellBudget rest⟩

/-- Read one outcome using its bounded position in the original index list.

The result is indexed by the very source and classification stored at that
position; no root classification or mesh preparation is repeated. -/
@[expose] def RootMeshFamily.get {left right epsilon : Rational}
    (positive : 0 < epsilon) (budget : Nat) (ordered : left ≤ right)
    (height : Rational) (heightPositive : 0 < height)
    (proper : (spectralRectangle left right height ordered heightPositive).Proper)
    (attempts : PathMeshAttempts positive budget ordered height heightPositive proper (piece :: tail))
    {factors : List FTA.Multiplicity.Basic.BoxFactor} {roots : FactorRootCaches factors}
    (cellStart cellBudget : Nat) :
    {indices : List (RootIndex factors)} →
    (positions : RootPositions roots chain start classificationBudget indices) →
    RootMeshFamily.Outcomes positive budget ordered height heightPositive proper attempts
      cellStart cellBudget positions →
    (index : Fin indices.length) →
      RootMeshOutcome positive budget ordered height heightPositive proper attempts
        (roots.get (indices.get index).factor) (indices.get index).factorRoot
        (positions.get index).1 (positions.get index).2 cellStart cellBudget
  | [], .nil, _, index => Fin.elim0 index
  | _ :: _, .cons _ _ _, outcomes, ⟨0, _⟩ => outcomes.1
  | _ :: _, .cons _ _ rest, outcomes, ⟨index + 1, bound⟩ =>
    RootMeshFamily.get positive budget ordered height heightPositive proper attempts
      cellStart cellBudget rest outcomes.2 ⟨index, Nat.lt_of_succ_lt_succ bound⟩

/-- The indexed outcome is exactly the selection made for the stored position. -/
theorem RootMeshFamily.get_prepare {left right epsilon : Rational}
    (positive : 0 < epsilon) (budget : Nat) (ordered : left ≤ right)
    (height : Rational) (heightPositive : 0 < height)
    (proper : (spectralRectangle left right height ordered heightPositive).Proper)
    (attempts : PathMeshAttempts positive budget ordered height heightPositive proper (piece :: tail))
    {factors : List FTA.Multiplicity.Basic.BoxFactor} {roots : FactorRootCaches factors}
    (cellStart cellBudget : Nat) :
    {indices : List (RootIndex factors)} →
    (positions : RootPositions roots chain start classificationBudget indices) →
    (index : Fin indices.length) →
    RootMeshFamily.get positive budget ordered height heightPositive proper attempts
        cellStart cellBudget positions
        (RootMeshFamily.prepare positive budget ordered height heightPositive proper attempts
          cellStart cellBudget positions) index =
      prepareRootMeshOutcome positive budget ordered height heightPositive proper attempts
        (roots.get (indices.get index).factor) (indices.get index).factorRoot
        (positions.get index).1 (positions.get index).2 cellStart cellBudget
  | [], .nil, index => Fin.elim0 index
  | _ :: _, .cons _ _ _, ⟨0, _⟩ => rfl
  | _ :: _, .cons _ _ rest, ⟨index + 1, bound⟩ =>
    RootMeshFamily.get_prepare positive budget ordered height heightPositive proper attempts
      cellStart cellBudget rest ⟨index, Nat.lt_of_succ_lt_succ bound⟩

/-- Read the mesh outcome of any original factor/root owner in the complete enumeration.

The bounded position is computed by the existing complete lookup, while the
outcome is read from the family built over the same original position cache. -/
def RootMeshFamily.lookupComplete {left right epsilon : Rational}
    (positive : 0 < epsilon) (budget : Nat) (ordered : left ≤ right)
    (height : Rational) (heightPositive : 0 < height)
    (proper : (spectralRectangle left right height ordered heightPositive).Proper)
    (attempts : PathMeshAttempts positive budget ordered height heightPositive proper (piece :: tail))
    {factors : List FTA.Multiplicity.Basic.BoxFactor} {roots : FactorRootCaches factors}
    (cellStart cellBudget : Nat)
    (positions : RootPositions roots chain start classificationBudget (RootIndex.enumerate factors))
    (outcomes : RootMeshFamily.Outcomes positive budget ordered height heightPositive proper attempts
      cellStart cellBudget positions) (wanted : RootIndex factors) :
    (index : {index : Fin (RootIndex.enumerate factors).length //
      (RootIndex.enumerate factors).get index = wanted}) ×
    RootMeshOutcome positive budget ordered height heightPositive proper attempts
      (roots.get ((RootIndex.enumerate factors).get index.val).factor)
      ((RootIndex.enumerate factors).get index.val).factorRoot
      (positions.get index.val).1 (positions.get index.val).2 cellStart cellBudget :=
  let index := (positions.lookupComplete wanted).1
  ⟨index, RootMeshFamily.get positive budget ordered height heightPositive proper attempts
    cellStart cellBudget positions outcomes index.val⟩

end Purelib.LinearAlgebra.SpectralFlow.Clusters
