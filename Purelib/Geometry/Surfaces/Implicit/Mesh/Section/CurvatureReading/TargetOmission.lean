module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.CurvatureReading.TargetLeafRetag
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Geometry.Space.Tetrahedron.Fiber.Stability
import Purelib.Geometry.Triangles.ClippedTriangle.Fan.Rectangle.Bounds
import Purelib.Tactic.Ring

/-! # Quantify forward curvature on omitted original target atoms -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CurvatureReading.AtlasClipping

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr sumFin_mul_right)
open Purelib.Algebra.FiniteSum.Rational.Order.IndexedBudget (sumFin_le)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction renaming abs → ratAbs
open Fraction.Order
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Content (boxContent boxContent_nonneg)
open Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions (cells)
open Purelib.Geometry.Space.Tetrahedron (abs_sumFin_le)
open Purelib.Geometry.Triangles.ClippedTriangle.Fan (cellArea cellArea_abs_le_boxContent)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

variable {ambient : Space.Box} {input : SectionInput ambient} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {spatialDepth extraDepth : Nat} {quarter : QuarterPeriod.Quadrature}
  {original : CurvatureReading prepared spatialDepth extraDepth quarter} {cornerDepth vertexDepth : Nat}
  {rows : List (ProjectedRow original cornerDepth)} {target : Box} {depth : Nat}
  {samples : AtlasVertices original vertexDepth}

/-- Count the original triangle occurrences that can contribute on one original chart and ambient leaf. -/
public def leafSupportCount (rows : List (ProjectedRow original cornerDepth)) (axis : Fin 3)
    (leaf : Fin input.partition.leaves.length) (active : TriangleSlot rows → Bool) : Rational :=
  let slots := leafSlots rows axis leaf
  sumFin (fun i : Fin slots.length => if active (slots.get i) then 1 else 0)

/-- The absolute clipped mass is bounded by target content times its original active multiplicity.

An excluded slot needs a certificate of zero signed clipping in this
exact atom. The estimate retains both orientations and every repeated
original occurrence.
-/
public theorem absoluteLeafMass_le_supportContent (bank : AtlasClipping rows target depth) (axis : Fin 3)
    (j : Fin (cells (depth + 1) target).length) (leaf : Fin input.partition.leaves.length)
    (active : TriangleSlot rows → Bool)
    (excluded : ∀ slot ∈ leafSlots rows axis leaf, active slot = false →
      cellArea ((cells (depth + 1) target).get j) (triangleAt rows slot) = 0) :
    bank.absoluteLeafMass axis j leaf ≤
      leafSupportCount rows axis leaf active * (256 * boxContent ((cells (depth + 1) target).get j)) := by
  let box := (cells (depth + 1) target).get j
  let slots := leafSlots rows axis leaf
  rw [bank.absoluteLeafMass_eq_sum_slots]
  unfold leafSupportCount
  rw [← sumFin_mul_right]
  apply sumFin_le
  intro index
  let slot := slots.get index
  change ratAbs (cellArea box (triangleAt rows slot)) ≤
    (if active slot then 1 else 0) * (256 * boxContent box)
  by_cases selected : active slot = true
  · rw [ite_eq_left selected, Fraction.Field.one_mul]
    exact cellArea_abs_le_boxContent box (triangleAt rows slot)
  · have inactive : active slot = false := by
      cases value : active slot with
      | false => rfl
      | true => exact (selected value).elim
    rw [excluded slot (List.getElem_mem index.isLt) inactive,
      ite_eq_right selected, Fraction.Field.zero_mul_direct]
    decide +kernel

/-- The corresponding full-turn source contribution has the same target-content bound. -/
public theorem abs_fullTurnLeafAtom_le_supportContent (bank : AtlasClipping rows target depth) (axis : Fin 3)
    (j : Fin (cells (depth + 1) target).length) (leaf : Fin input.partition.leaves.length)
    (active : TriangleSlot rows → Bool)
    (excluded : ∀ slot ∈ leafSlots rows axis leaf, active slot = false →
      cellArea ((cells (depth + 1) target).get j) (triangleAt rows slot) = 0) :
    ratAbs (bank.fullTurnLeafAtom axis j leaf) ≤ leafSupportCount rows axis leaf active *
      ((512 * boxContent ((cells (depth + 1) target).get j)) / quarter.fullTurnDenominator) := by
  have mass := bank.absoluteLeafMass_le_supportContent axis j leaf active excluded
  have denominator : 0 < quarter.fullTurnDenominator :=
    (show (0 : Rational) < 4 by decide +kernel).trans_le quarter.four_le_fullTurnDenominator
  refine (bank.abs_fullTurnLeafAtom_le_mass axis j leaf).trans ((Field.divide_mono
    (Arithmetic.mul_le_mul_of_nonneg_left_direct mass (by decide +kernel : (0 : Rational) ≤ 2))
    denominator).trans_eq ?_)
  rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- An actually omitted inverse leaf can be paid from the same original forward support count. -/
public theorem abs_fullTurnLeafAtom_sub_countWeight_le_of_omits (bank : AtlasClipping rows target depth)
    (inverse : InverseAtlas samples depth target) (axis : Fin 3)
    (j : Fin (cells (depth + 1) target).length) (leaf : Fin input.partition.leaves.length)
    (omitted : inverse.omits axis j = true)
    (active : TriangleSlot rows → Bool)
    (excluded : ∀ slot ∈ leafSlots rows axis leaf, active slot = false →
      cellArea ((cells (depth + 1) target).get j) (triangleAt rows slot) = 0) :
    ratAbs (bank.fullTurnLeafAtom axis j leaf - inverse.leafCountWeight axis j leaf quarter) ≤
      leafSupportCount rows axis leaf active *
        ((512 * boxContent ((cells (depth + 1) target).get j)) / quarter.fullTurnDenominator) := by
  rw [inverse.leafCountWeight_eq, inverse.leafCount_eq_zero_of_omits axis j leaf omitted]
  change ratAbs (bank.fullTurnLeafAtom axis j leaf - 0 * _) ≤ _
  rw [show bank.fullTurnLeafAtom axis j leaf - 0 * _ = bank.fullTurnLeafAtom axis j leaf by ring1]
  exact bank.abs_fullTurnLeafAtom_le_supportContent axis j leaf active excluded

/-- One target rectangle's complete original forward contribution is paid by its total active multiplicity. -/
public theorem abs_fullTurnAtom_le_supportContent (bank : AtlasClipping rows target depth) (axis : Fin 3)
    (j : Fin (cells (depth + 1) target).length) (active : TriangleSlot rows → Bool)
    (excluded : ∀ leaf, ∀ slot ∈ leafSlots rows axis leaf, active slot = false →
      cellArea ((cells (depth + 1) target).get j) (triangleAt rows slot) = 0) :
    ratAbs (bank.fullTurnAtom axis j) ≤
      sumFin (fun leaf => leafSupportCount rows axis leaf active) *
        ((512 * boxContent ((cells (depth + 1) target).get j)) / quarter.fullTurnDenominator) := by
  rw [bank.fullTurnAtom_eq_sum_leaves, ← sumFin_mul_right]
  exact (abs_sumFin_le _).trans (sumFin_le (fun leaf =>
    bank.abs_fullTurnLeafAtom_le_supportContent axis j leaf active (excluded leaf)))

/-- A common active multiplicity ceiling pays forward mass on exactly the omitted target rectangles.

Only actual omitted atoms require a support proof and multiplicity
bound. The same three chart axes and original rectangle indices
determine both the forward reading and the omitted-content sum.
-/
public theorem abs_omittedAtoms_le_supportContent (bank : AtlasClipping rows target depth)
    (inverse : InverseAtlas samples depth target) (ceiling : Rational)
    (active : Fin 3 → Fin (cells (depth + 1) target).length → TriangleSlot rows → Bool)
    (excluded : ∀ axis j, inverse.omits axis j = true →
      ∀ leaf, ∀ slot ∈ leafSlots rows axis leaf, active axis j slot = false →
        cellArea ((cells (depth + 1) target).get j) (triangleAt rows slot) = 0)
    (bounded : ∀ axis j, inverse.omits axis j = true →
      sumFin (fun leaf => leafSupportCount rows axis leaf (active axis j)) ≤ ceiling) :
    ratAbs (sumFin (fun axis => sumFin (fun j =>
      if inverse.omits axis j then bank.fullTurnAtom axis j else 0))) ≤
        (512 * ceiling / quarter.fullTurnDenominator) * inverse.omittedContent := by
  let forward := fun axis j => if inverse.omits axis j then bank.fullTurnAtom axis j else 0
  let content := fun axis j => if inverse.omits axis j then
    boxContent ((cells (depth + 1) target).get j) else 0
  let rate := 512 * ceiling / quarter.fullTurnDenominator
  have denominator : 0 < quarter.fullTurnDenominator :=
    (show (0 : Rational) < 4 by decide +kernel).trans_le quarter.four_le_fullTurnDenominator
  have locally (axis : Fin 3) (j : Fin (cells (depth + 1) target).length) :
      ratAbs (forward axis j) ≤ content axis j * rate := by
    by_cases omitted : inverse.omits axis j = true
    · unfold forward content
      rw [ite_eq_left omitted, ite_eq_left omitted]
      have paid := bank.abs_fullTurnAtom_le_supportContent axis j (active axis j) (excluded axis j omitted)
      have factor := Field.div_nonneg_direct (Arithmetic.mul_nonneg_direct
        (by decide +kernel : (0 : Rational) ≤ 512)
        (boxContent_nonneg ((cells (depth + 1) target).get j))) denominator.le
      refine paid.trans ((Arithmetic.mul_le_mul_of_nonneg_right_direct
        (bounded axis j omitted) factor).trans_eq ?_)
      unfold rate
      rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
      ring1
    · unfold forward content
      rw [ite_eq_right omitted, ite_eq_right omitted, Fraction.Field.zero_mul_direct]
      decide +kernel
  rw [inverse.omittedContent_eq]
  change ratAbs (sumFin (fun axis => sumFin (forward axis))) ≤ rate * sumFin (fun axis => sumFin (content axis))
  calc
    _ ≤ sumFin (fun axis => sumFin (fun j => content axis j * rate)) :=
      (abs_sumFin_le _).trans (sumFin_le (fun axis => (abs_sumFin_le _).trans (sumFin_le (locally axis))))
    _ = sumFin (fun axis => sumFin (content axis) * rate) :=
      sumFin_congr (fun axis => sumFin_mul_right (content axis) rate)
    _ = _ := (sumFin_mul_right _ _).trans (by ring1)

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CurvatureReading.AtlasClipping
