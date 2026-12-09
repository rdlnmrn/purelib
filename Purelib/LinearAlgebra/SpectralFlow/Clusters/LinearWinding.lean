module

public import Purelib.LinearAlgebra.SpectralFlow.Clusters.IndexedInventory
-- Reduction identifies the original linear degree index with its retained factor root.
import Purelib.Polynomial.Winding.Box.Affine.Outside
import Purelib.LinearAlgebra.SpectralFlow.Clusters.ExactCount
import Purelib.Polynomial.Dense.Gaussian.Roots.Linear.Evaluation
import Purelib.Geometry.Rational.Box.Outside
import Purelib.Tactic.QuotientFreeOmega

/-! Winding counts for the retained linear factor and its actual rectangle scan. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Clusters

open Purelib.Data
open Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.LinearAlgebra.Matrix.Hermitian.Path (RawPiece)
open Purelib.LinearAlgebra.PolynomialMatrix.Characteristic
open Purelib.RootIsolation
open Purelib.Polynomial
open Dense.Gaussian.Squarefree.Decomposition

/-- A resolved rectangle classification counts its original owner; exhaustion has no count. -/
@[expose] def RectangleStatus.insideCount : RectangleStatus → Option Nat
  | .inside => some 1
  | .outside => some 0
  | .unresolved => none

/-- The retained numerical box of a linear factor is its exact point box. -/
theorem resultOwnerBox_linear {n : Nat} {piece : RawPiece n} {t : Rational}
    (spectrum : BoxSpectrum piece t)
    (preprocessing : Compute.PositivePreprocessing (atParameter piece.entries ⟨t, 0⟩))
    (factors : List FTA.Multiplicity.Basic.BoxFactor) (nonempty : factors ≠ [])
    (pairwise : factors.Pairwise fun left right =>
      Dense.Gaussian.Multiplicity.CoprimeRelation left.entry.part right.entry.part)
    (observed : spectrum.result = .positive preprocessing factors nonempty pairwise)
    (factor : Fin factors.length)
    (root : Dense.Gaussian.Roots.Certificate.ExactRoot (factors.get factor).entry.part.polynomial)
    (degree : (factors.get factor).entry.part.polynomial.natDegree = 1)
    (branch : (factors.get factor).result = .linear root degree)
    (index : Fin (factors.get factor).entry.part.polynomial.natDegree) (stage : Nat) :
    spectrum.ownerBoxes (observed.symm ▸ (⟨factor, index⟩ : RootIndex factors)) stage =
      Box.Point.pointBox root.point := by
  rw [spectrum.ownerBoxes_factor preprocessing factors nonempty pairwise observed]
  have indexEq : index = (FactorRoot.linear root degree branch).toFin := by
    apply Fin.ext
    have bound : index.val < 1 := index.isLt.trans_eq degree
    change index.val = 0
    omega0
  rw [indexEq]
  change (spectrum.factorStates preprocessing factors nonempty pairwise observed factor).ownerBox
    (FactorRoot.ofFin (factors.get factor) (FactorRoot.linear root degree branch).toFin) stage = _
  rw [FactorRoot.ofFin_toFin]
  rfl

/-- A linear factor has raw winding four when its retained exact root lies strictly inside. -/
private theorem linearFactor_winding_inside {boxed : FTA.Multiplicity.Basic.BoxFactor}
    (root : Dense.Gaussian.Roots.Certificate.ExactRoot boxed.entry.part.polynomial)
    (degree : boxed.entry.part.polynomial.natDegree = 1)
    (target : Box)
    (inside : (Box.Point.pointBox root.point).StrictInterior target) :
    Winding.Box.Basic.quadrupledBoxWinding boxed.entry.part.polynomial target = 4 := by
  change (Box.Point.pointBox root.point).StrictInterior target at inside
  exact linearWinding_inside root degree ⟨inside.left, inside.right, inside.bottom, inside.top⟩

/-- A linear factor has zero raw winding when its retained exact root box is separated. -/
private theorem linearFactor_winding_outside {boxed : FTA.Multiplicity.Basic.BoxFactor}
    (root : Dense.Gaussian.Roots.Certificate.ExactRoot boxed.entry.part.polynomial)
    (degree : boxed.entry.part.polynomial.natDegree = 1)
    (target : Box) (proper : target.Proper)
    (outside : (Box.Point.pointBox root.point).Separated target) :
    Winding.Box.Basic.quadrupledBoxWinding boxed.entry.part.polynomial target = 0 := by
  let data := Dense.Gaussian.Roots.Linear.rootData degree
  have same : root.point = data.point := data.point_eq_of_root root.point root.root
  change (Box.Point.pointBox root.point).Separated target at outside
  have excluded : ¬ target.Contains root.point := by
    intro contained
    exact outside.points_ne (Box.Point.pointBox_contains root.point) contained rfl
  have side : target.OutsideSide data.point := same ▸ Box.outsideSide excluded
  exact Winding.Box.Affine.Outside.quadrupledBoxWinding_linear_of_outside data proper side

/-- A resolved actual scan of a linear factor computes its original box winding.

The count is read from the retained scan, while the winding is independently
computed from the factor polynomial. Exhausted scans have no count and cannot
satisfy the resolution premise.
-/
theorem linearScan_winding {n : Nat} {piece : RawPiece n} {t : Rational}
    (spectrum : BoxSpectrum piece t)
    (preprocessing : Compute.PositivePreprocessing (atParameter piece.entries ⟨t, 0⟩))
    (factors : List FTA.Multiplicity.Basic.BoxFactor) (nonempty : factors ≠ [])
    (pairwise : factors.Pairwise fun left right =>
      Dense.Gaussian.Multiplicity.CoprimeRelation left.entry.part right.entry.part)
    (observed : spectrum.result = .positive preprocessing factors nonempty pairwise)
    (factor : Fin factors.length)
    (root : Dense.Gaussian.Roots.Certificate.ExactRoot (factors.get factor).entry.part.polynomial)
    (degree : (factors.get factor).entry.part.polynomial.natDegree = 1)
    (branch : (factors.get factor).result = .linear root degree)
    (index : Fin (factors.get factor).entry.part.polynomial.natDegree)
    (target : Box) (proper : target.Proper) {start budget : Nat}
    (attempt : RectangleAttempt spectrum
      (observed.symm ▸ (⟨factor, index⟩ : RootIndex factors))
      target start budget) (count : Nat) (resolved : attempt.status.insideCount = some count) :
    Winding.Box.Basic.quadrupledBoxWinding (factors.get factor).entry.part.polynomial target = 4 * (count : Int) := by
  induction attempt with
  | exhausted => cases resolved
  | inside current currentEq interior =>
    cases resolved
    change Winding.Box.Basic.quadrupledBoxWinding (factors.get factor).entry.part.polynomial target = 4
    apply linearFactor_winding_inside root degree target
    rw [currentEq, resultOwnerBox_linear spectrum preprocessing factors nonempty pairwise
      observed factor root degree branch index] at interior
    exact interior
  | outside current currentEq separation =>
    cases resolved
    change Winding.Box.Basic.quadrupledBoxWinding (factors.get factor).entry.part.polynomial target = 0
    apply linearFactor_winding_outside root degree target proper
    rw [currentEq, resultOwnerBox_linear spectrum preprocessing factors nonempty pairwise
      observed factor root degree branch index] at separation
    exact separation
  | next _ _ _ _ _ inductionHypothesis => exact inductionHypothesis resolved

/-- Read a linear factor's count from its original retained rectangle inventory.

The unique degree index selects an existing scan. An exhausted scan returns
none, while inside and outside scans return one and zero respectively.
-/
@[expose] def linearInventoryCount {n : Nat} {piece : RawPiece n} {t : Rational}
    (spectrum : BoxSpectrum piece t)
    (preprocessing : Compute.PositivePreprocessing (atParameter piece.entries ⟨t, 0⟩))
    (factors : List FTA.Multiplicity.Basic.BoxFactor) (nonempty : factors ≠ [])
    (pairwise : factors.Pairwise fun left right =>
      Dense.Gaussian.Multiplicity.CoprimeRelation left.entry.part right.entry.part)
    (observed : spectrum.result = .positive preprocessing factors nonempty pairwise)
    (factor : Fin factors.length) (degree : (factors.get factor).entry.part.polynomial.natDegree = 1)
    (target : Box) (budget : Nat) (entries : List (IndexedRectangleAttempt spectrum target budget))
    (actual : entries = rectangleInventory spectrum target budget) : Option Nat :=
  let index : Fin (factors.get factor).entry.part.polynomial.natDegree := ⟨0, degree.symm ▸ Nat.zero_lt_one⟩
  let original : ResultIndex spectrum.result := observed.symm ▸ (⟨factor, index⟩ : RootIndex factors)
  let selected := rectangleInventoryLookup spectrum target budget entries actual original
  (rectangleInventoryLookupScan selected.val).status.insideCount

/-- A resolved cached linear inventory count equals its independently computed factor winding. -/
theorem linearInventory_winding {n : Nat} {piece : RawPiece n} {t : Rational}
    (spectrum : BoxSpectrum piece t)
    (preprocessing : Compute.PositivePreprocessing (atParameter piece.entries ⟨t, 0⟩))
    (factors : List FTA.Multiplicity.Basic.BoxFactor) (nonempty : factors ≠ [])
    (pairwise : factors.Pairwise fun left right =>
      Dense.Gaussian.Multiplicity.CoprimeRelation left.entry.part right.entry.part)
    (observed : spectrum.result = .positive preprocessing factors nonempty pairwise)
    (factor : Fin factors.length)
    (root : Dense.Gaussian.Roots.Certificate.ExactRoot (factors.get factor).entry.part.polynomial)
    (degree : (factors.get factor).entry.part.polynomial.natDegree = 1)
    (branch : (factors.get factor).result = .linear root degree)
    (target : Box) (proper : target.Proper) (budget : Nat)
    (entries : List (IndexedRectangleAttempt spectrum target budget))
    (actual : entries = rectangleInventory spectrum target budget) (count : Nat)
    (resolved : linearInventoryCount spectrum preprocessing factors nonempty pairwise observed factor degree
      target budget entries actual = some count) :
    Winding.Box.Basic.quadrupledBoxWinding (factors.get factor).entry.part.polynomial target = 4 * (count : Int) := by
  let index : Fin (factors.get factor).entry.part.polynomial.natDegree := ⟨0, degree.symm ▸ Nat.zero_lt_one⟩
  let original : ResultIndex spectrum.result := observed.symm ▸ (⟨factor, index⟩ : RootIndex factors)
  let selected := rectangleInventoryLookup spectrum target budget entries actual original
  exact linearScan_winding spectrum preprocessing factors nonempty pairwise observed factor root degree branch index
    target proper (rectangleInventoryLookupScan selected.val) count resolved

end Purelib.LinearAlgebra.SpectralFlow.Clusters
