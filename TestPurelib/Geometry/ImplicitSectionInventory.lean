module

import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Flatten
meta import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Flatten
meta import Purelib.Data.Rat.Fraction
meta import Purelib.Data.Rat.Fraction.Field

/-! # Exact section shapes, diagonal locations and flattened face occurrences -/

namespace TestPurelib.Geometry.ImplicitSectionInventory

open Purelib.Algebra.FiniteSum.Fin
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Space.Tetrahedron (Barycentric)
open Purelib.Geometry.Surfaces.Implicit
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3

/-- The original ordered tetrahedron has the orthogonal Cartesian basis. -/
private def positions (vertex : Fin 4) : Vector3 Rational :=
  if vertex.val = 0 then ⟨0, 0, 0⟩
  else if vertex.val = 1 then ⟨1, 0, 0⟩
  else if vertex.val = 2 then ⟨0, 1, 0⟩
  else ⟨0, 0, 1⟩

/-- Read the four original displayed sign labels. -/
private def labelsOf (first second third fourth : Bool) : Fin 4 → Bool :=
  Fin.cases first (Fin.cases second (Fin.cases third (Fin.cases fourth Fin.elim0)))

/-- The original test values are one or negative one according to the displayed sign labels. -/
private def values (labels : Fin 4 → Bool) (vertex : Fin 4) : Rational :=
  if labels vertex then 1 else -1

/-- The actual original basis is nonsingular. -/
private theorem nonzero : EdgeRoot.tetrahedronDeterminant id positions ≠ 0 := by decide +kernel

/-- Pass the original value signs to the actual local inventory constructor. -/
private def inventory (labels : Fin 4 → Bool) : SectionInventory id (values labels) positions :=
  SectionInventory.prepare id (values labels) positions labels
    (fun vertex side => by
      change (if labels vertex then (1 : Rational) else -1) < 0
      rewrite [ite_eq_right (fun opposite => Bool.false_ne_true (side.symm.trans opposite))]
      decide +kernel)
    (fun vertex side => by
      change 0 < (if labels vertex then (1 : Rational) else -1)
      rewrite [ite_eq_left side]
      decide +kernel) nonzero

/-- The number of positive labels independently specifies the local triangle count. -/
private def expected (first second third fourth : Bool) : Nat :=
  let count := first.toNat + second.toNat + third.toNat + fourth.toNat
  if count = 0 ∨ count = 4 then 0 else if count = 2 then 2 else 1

/-- The actual inventory agrees with the count for each of the sixteen sign patterns. -/
private def allCounts : Bool :=
  decide (∀ first second third fourth : Bool,
    (inventory (labelsOf first second third fourth)).faceCount = expected first second third fourth)

#guard allCounts

/-- Distinct interior section points fall strictly on the two sides of the original diagonal. -/
private def quadWeights (firstSide : Bool) (vertex : Fin 4) : Rational :=
  if vertex.val = 0 ∨ vertex.val = 3 then
    if firstSide then 3 / 8 else 1 / 8
  else if firstSide then 1 / 8 else 3 / 8

/-- Keep the two original tetrahedral weight assignments. -/
private def originalPoint (firstSide : Bool) : Barycentric :=
  ⟨quadWeights firstSide,
    (show ∀ side : Bool, ∀ vertex : Fin 4, 0 ≤ quadWeights side vertex by decide +kernel) firstSide,
    (show ∀ side : Bool, sumFin (quadWeights side) = 1 by decide +kernel) firstSide⟩

/-- Both original points vanish under the same two-plus-two interpolant. -/
private theorem originalZero :
    ∀ side : Bool, (originalPoint side).affine (values (labelsOf false false true true)) = 0 := by decide +kernel

/-- The actual locator distinguishes both open triangles of the same diagonal. -/
private def bothLocations : Bool :=
  let saved := inventory (labelsOf false false true true)
  let first := saved.locateOriginal (originalPoint true) (originalZero true)
  let second := saved.locateOriginal (originalPoint false) (originalZero false)
  let firstRead := saved.pointOnFace first.1 first.2.val first.2.property.1 first.2.property.2.1
  let secondRead := saved.pointOnFace second.1 second.2.val second.2.property.1 second.2.property.2.1
  decide (first.1.val = 0 ∧ second.1.val = 1 ∧
    (∀ index : Fin 4, firstRead.val.weight index = (originalPoint true).weight index) ∧
    (∀ index : Fin 4, secondRead.val.weight index = (originalPoint false).weight index))

#guard bothLocations

/-- Three original tetrahedra have a one-face row, an empty row and a two-face row. -/
private def tetrahedra (cell : Fin 3) (vertex : Fin 4) : Fin 6 :=
  if vertex.val = 0 then 0
  else if vertex.val = 1 then 1
  else if vertex.val = 2 then (if cell.val = 2 then 4 else 2)
  else if cell.val = 1 then 5 else 3

/-- The common positions give each original row three independent coordinate directions. -/
private def bankPositions (vertex : Fin 6) : Vector3 Rational :=
  if vertex.val = 0 then ⟨0, 0, 0⟩
  else if vertex.val = 1 then ⟨1, 0, 0⟩
  else if vertex.val = 2 then ⟨0, 1, 0⟩
  else if vertex.val = 3 then ⟨0, 0, 1⟩
  else if vertex.val = 4 then ⟨0, 2, 0⟩
  else ⟨0, 0, 2⟩

/-- The common vertex labels mark exactly the two outside alternate endpoints negative. -/
private def bankLabels (vertex : Fin 6) : Bool := decide (vertex.val ≠ 3 ∧ vertex.val ≠ 4)

/-- Each original common sample has the strict sign of its retained label. -/
private def bankValues (vertex : Fin 6) : Rational := if bankLabels vertex then 1 else -1

/-- The actual indexed sample bank produces the three complete local inventories. -/
private def bank : DependentVector (fun cell => SectionInventory (tetrahedra cell) bankValues bankPositions) :=
  DependentVector.ofFn fun cell =>
    SectionInventory.prepare (tetrahedra cell) bankValues bankPositions
      (fun vertex => bankLabels (tetrahedra cell vertex))
      (fun vertex side =>
        (show ∀ index : Fin 6, bankLabels index = false → bankValues index < 0 by decide +kernel) _ side)
      (fun vertex side =>
        (show ∀ index : Fin 6, bankLabels index = true → 0 < bankValues index by decide +kernel) _ side)
      ((show ∀ index : Fin 3, EdgeRoot.tetrahedronDeterminant (tetrahedra index) bankPositions ≠ 0
        by decide +kernel) cell)

/-- Both directions of lookup preserve original occurrences across an intervening empty row. -/
private def flattenedOccurrences : Bool :=
  let flat := SectionInventory.flatten bank
  let check := fun (cell : Fin 3) (localIndex expected : Nat) =>
    if bounded : localIndex < (bank.get cell).faceCount then
      let face : Fin (bank.get cell).faceCount := ⟨localIndex, bounded⟩
      let index := (flat.position cell face).val
      let found := flat.locate index
      decide (index.val = expected ∧ found.1 = cell ∧ found.2.val.val = localIndex ∧
        ∀ slot : Fin 3, (flat.source index slot).val.start = ((bank.get cell).keys face slot).val.start ∧
          (flat.source index slot).val.finish = ((bank.get cell).keys face slot).val.finish)
    else false
  decide (flat.faceCount = 3) && check 0 0 0 && check 2 0 1 && check 2 1 2

#guard flattenedOccurrences

end TestPurelib.Geometry.ImplicitSectionInventory
