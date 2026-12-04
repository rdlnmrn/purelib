module

public import Purelib.LinearAlgebra.SpectralFlow.Clusters.Classification
public import Purelib.LinearAlgebra.SpectralFlow.Clusters.IndexedInventory
-- Reduction identifies the original linear degree index with its retained factor root.
import Purelib.LinearAlgebra.PolynomialMatrix.Characteristic.Coverage
import Purelib.Polynomial.Winding.Box.Affine.Outside
import Purelib.Polynomial.Winding.Box.Product
import Purelib.Polynomial.Winding.Box.Constant
import Purelib.Polynomial.Clearance.Box.Boundary.Constant
import Purelib.Polynomial.Clearance.Box.Boundary.Translated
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

/-- The result-indexed linear owner is the retained exact point box at every stage. -/
theorem resultOwnerBox_linear {n : Nat} {piece : RawPiece n} {t : Rational}
    (result : FTA.Multiplicity.Basic.BoxResult (atParameter piece.entries ⟨t, 0⟩))
    (readbacks : ResultReadbacks piece t result)
    (preprocessing : Compute.PositivePreprocessing (atParameter piece.entries ⟨t, 0⟩))
    (factors : List FTA.Multiplicity.Basic.BoxFactor) (nonempty : factors ≠ [])
    (pairwise : factors.Pairwise fun left right =>
      Dense.Gaussian.Multiplicity.CoprimeRelation left.entry.part right.entry.part)
    (observed : result = .positive preprocessing factors nonempty pairwise)
    (factor : Fin factors.length)
    (root : Dense.Gaussian.Roots.Certificate.ExactRoot (factors.get factor).entry.part.polynomial)
    (degree : (factors.get factor).entry.part.polynomial.natDegree = 1)
    (branch : (factors.get factor).result = .linear root degree)
    (index : Fin (factors.get factor).entry.part.polynomial.natDegree) (stage : Nat) :
    resultOwnerBox result readbacks
      (observed.symm ▸ (⟨factor, index⟩ : RootIndex factors)) stage =
        Box.Point.pointBox root.point := by
  cases observed
  have indexEq : index = (FactorRoot.linear root degree branch).toFin := by
    apply Fin.ext
    have bound : index.val < 1 := index.isLt.trans_eq degree
    change index.val = 0
    omega0
  rw [indexEq]
  change factorOwnerBox (readbacks.get factor)
    (FactorRoot.ofFin (factors.get factor) (FactorRoot.linear root degree branch).toFin) stage = _
  rw [FactorRoot.ofFin_toFin (.linear root degree branch)]
  rfl

/-- A linear factor has raw winding four when its retained exact root lies strictly inside. -/
theorem linearFactor_winding_inside {n : Nat} {piece : RawPiece n} {t : Rational}
    {preprocessing : Compute.PositivePreprocessing (atParameter piece.entries ⟨t, 0⟩)}
    {boxed : FTA.Multiplicity.Basic.BoxFactor} (readback : FactorReadback piece t preprocessing boxed)
    (root : Dense.Gaussian.Roots.Certificate.ExactRoot boxed.entry.part.polynomial)
    (degree : boxed.entry.part.polynomial.natDegree = 1) (branch : boxed.result = .linear root degree)
    (target : Box) (stage : Nat)
    (inside : (factorOwnerBox readback (.linear root degree branch) stage).StrictInterior target) :
    Winding.Box.Basic.quadrupledBoxWinding boxed.entry.part.polynomial target = 4 := by
  let data := Dense.Gaussian.Roots.Linear.rootData degree
  have same : root.point = data.point := data.point_eq_of_root root.point root.root
  change (Box.Point.pointBox root.point).StrictInterior target at inside
  have left : target.xLower < data.point.re := same ▸ inside.left
  have right : data.point.re < target.xUpper := same ▸ inside.right
  have below : target.yLower < data.point.im := same ▸ inside.bottom
  have above : data.point.im < target.yUpper := same ▸ inside.top
  have proper : target.Proper := ⟨left.trans right, below.trans above⟩
  let constant := Clearance.Box.Boundary.Constant.gaussianConstant_boundaryClearance data.leadingNonzero target
  let translated := Clearance.Box.Boundary.Translated.Affine.translatedCoordinate_boundaryClearanceBox
    data.point left right below above
  have winding := Winding.Box.Product.quadrupledBoxWinding_of_productIdentity target proper
    data.factorization constant translated
  rw [Winding.Box.Constant.quadrupledBoxWinding_gaussianConstant data.leadingNonzero target,
    Winding.Box.Affine.quadrupledBoxWinding_translatedCoordinate data.point left right below above,
    Int.zero_add] at winding
  exact winding

/-- A linear factor has zero raw winding when its retained exact root box is separated. -/
theorem linearFactor_winding_outside {n : Nat} {piece : RawPiece n} {t : Rational}
    {preprocessing : Compute.PositivePreprocessing (atParameter piece.entries ⟨t, 0⟩)}
    {boxed : FTA.Multiplicity.Basic.BoxFactor} (readback : FactorReadback piece t preprocessing boxed)
    (root : Dense.Gaussian.Roots.Certificate.ExactRoot boxed.entry.part.polynomial)
    (degree : boxed.entry.part.polynomial.natDegree = 1) (branch : boxed.result = .linear root degree)
    (target : Box) (proper : target.Proper) (stage : Nat)
    (outside : (factorOwnerBox readback (.linear root degree branch) stage).Separated target) :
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
    (spectrum : RationalSpectrum piece t)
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
  let readback := (spectrum.readbacks.positiveFactors preprocessing factors nonempty pairwise observed).get factor
  induction attempt with
  | exhausted => cases resolved
  | inside current currentEq interior =>
    cases resolved
    change Winding.Box.Basic.quadrupledBoxWinding (factors.get factor).entry.part.polynomial target = 4
    apply linearFactor_winding_inside readback root degree branch target 0
    change (Box.Point.pointBox root.point).StrictInterior target
    rw [currentEq, resultOwnerBox_linear spectrum.result spectrum.readbacks preprocessing factors nonempty pairwise
      observed factor root degree branch index] at interior
    exact interior
  | outside current currentEq separation =>
    cases resolved
    change Winding.Box.Basic.quadrupledBoxWinding (factors.get factor).entry.part.polynomial target = 0
    apply linearFactor_winding_outside readback root degree branch target proper 0
    change (Box.Point.pointBox root.point).Separated target
    rw [currentEq, resultOwnerBox_linear spectrum.result spectrum.readbacks preprocessing factors nonempty pairwise
      observed factor root degree branch index] at separation
    exact separation
  | next _ _ _ _ _ inductionHypothesis => exact inductionHypothesis resolved

/-- Read a linear factor's count from its original retained rectangle inventory.

The unique degree index selects an existing scan. An exhausted scan returns
none, while inside and outside scans return one and zero respectively.
-/
@[expose] def linearInventoryCount {n : Nat} {piece : RawPiece n} {t : Rational}
    (spectrum : RationalSpectrum piece t)
    (preprocessing : Compute.PositivePreprocessing (atParameter piece.entries ⟨t, 0⟩))
    (factors : List FTA.Multiplicity.Basic.BoxFactor) (nonempty : factors ≠ [])
    (pairwise : factors.Pairwise fun left right =>
      Dense.Gaussian.Multiplicity.CoprimeRelation left.entry.part right.entry.part)
    (observed : spectrum.result = .positive preprocessing factors nonempty pairwise)
    (factor : Fin factors.length) (degree : (factors.get factor).entry.part.polynomial.natDegree = 1)
    (target : Box) (budget : Nat) (entries : List (IndexedRectangleAttempt spectrum target budget))
    (actual : entries = rectangleInventory spectrum target budget) : Option Nat :=
  let index : Fin (factors.get factor).entry.part.polynomial.natDegree := ⟨0, degree.symm ▸ (by decide : 0 < 1)⟩
  let original : ResultIndex spectrum.result := observed.symm ▸ (⟨factor, index⟩ : RootIndex factors)
  let selected := rectangleInventoryLookup spectrum target budget entries actual original
  (rectangleInventoryLookupScan selected.val).status.insideCount

/-- A resolved cached linear inventory count equals its independently computed factor winding. -/
theorem linearInventory_winding {n : Nat} {piece : RawPiece n} {t : Rational}
    (spectrum : RationalSpectrum piece t)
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
  let index : Fin (factors.get factor).entry.part.polynomial.natDegree := ⟨0, degree.symm ▸ (by decide : 0 < 1)⟩
  let original : ResultIndex spectrum.result := observed.symm ▸ (⟨factor, index⟩ : RootIndex factors)
  let selected := rectangleInventoryLookup spectrum target budget entries actual original
  exact linearScan_winding spectrum preprocessing factors nonempty pairwise observed factor root degree branch index
    target proper (rectangleInventoryLookupScan selected.val) count resolved

end Purelib.LinearAlgebra.SpectralFlow.Clusters
