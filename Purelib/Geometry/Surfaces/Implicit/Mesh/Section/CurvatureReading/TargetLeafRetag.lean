module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.CurvatureReading.TargetLeafClip
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.CurvatureReading.TargetComparison
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Geometry.Rational.Box.Dimensions
import Purelib.Geometry.Space.Tetrahedron.Fiber.Stability
import Purelib.Geometry.Triangles.ClippedTriangle.Fan.Rectangle
import Purelib.Tactic.Ring

/-! # Compare a projected leaf's original period tags with its signed clipped area -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CurvatureReading

open GaussMap (abs_projectiveQuarterArea_retag_le projectiveQuarterArea projectiveQuarterArea_bounds)
open GaussMap.Census.Named (CellBank cellTriangle)
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr sumFin_mul_right sumFin_sub)
open Purelib.Algebra.FiniteSum.Rational.Order.IndexedBudget (sumFin_le)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Content (boxContent)
open Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions (cells)
open Purelib.Geometry.Space.Tetrahedron (abs_sumFin_le)
open Purelib.Geometry.Triangles.ClippedTriangle.Fan (cellArea)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

variable {ambient : Space.Box} {input : SectionInput ambient} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {spatialDepth extraDepth : Nat} {quarter : QuarterPeriod.Quadrature}
  {original : CurvatureReading prepared spatialDepth extraDepth quarter} {cornerDepth : Nat}
  {rows : List (ProjectedRow original cornerDepth)} {target : Box} {depth : Nat}

namespace AtlasClipping

/-- Count clipped mass with both the original triangle orientation and the original outward hemisphere. -/
public def signedLeafMass (bank : AtlasClipping rows target depth) (axis : Fin 3)
    (j : Fin (cells (depth + 1) target).length) (leaf : Fin input.partition.leaves.length) : Rational :=
  bank.foldLeaf axis j leaf (fun i => (rows.get i).source.projectedHemisphere)

/-- The signed mass reads the same original triangle slots and outward signs. -/
public theorem signedLeafMass_eq_sum_slots (bank : AtlasClipping rows target depth) (axis : Fin 3)
    (j : Fin (cells (depth + 1) target).length) (leaf : Fin input.partition.leaves.length) :
    bank.signedLeafMass axis j leaf = sumFin (fun i : Fin (leafSlots rows axis leaf).length =>
      let slot := (leafSlots rows axis leaf).get i
      cellArea ((cells (depth + 1) target).get j) (triangleAt rows slot) *
        (rows.get slot.1).source.projectedHemisphere) :=
  bank.foldLeaf_eq_sum_slots axis j leaf _

/-- Sum actual retained absolute clipped masses on the original leaf and chart. -/
public def absoluteLeafMass (bank : AtlasClipping rows target depth) (axis : Fin 3)
    (j : Fin (cells (depth + 1) target).length) (leaf : Fin input.partition.leaves.length) : Rational :=
  sumFin fun i => if leaf = (rows.get i).ambientLeaf then
    (if axis = (rows.get i).axis then bank.absoluteWeight i j else 0) else 0

/-- The actual retained mass accounts for each original triangle independently. -/
public theorem absoluteLeafMass_eq_sum_slots (bank : AtlasClipping rows target depth) (axis : Fin 3)
    (j : Fin (cells (depth + 1) target).length) (leaf : Fin input.partition.leaves.length) :
    bank.absoluteLeafMass axis j leaf = sumFin (fun i : Fin (leafSlots rows axis leaf).length =>
      Fraction.abs (cellArea ((cells (depth + 1) target).get j)
        (triangleAt rows ((leafSlots rows axis leaf).get i)))) := by
  let value := fun slot : TriangleSlot rows => Fraction.abs
    (cellArea ((cells (depth + 1) target).get j) (triangleAt rows slot))
  change _ = sumFin (fun i : Fin (leafSlots rows axis leaf).length => value ((leafSlots rows axis leaf).get i))
  rw [sum_leafSlots_eq_rows axis leaf value]
  unfold absoluteLeafMass
  apply sumFin_congr
  intro i
  by_cases inLeaf : leaf = (rows.get i).ambientLeaf
  · rw [ite_eq_left inLeaf, ite_eq_left inLeaf]
    by_cases inAxis : axis = (rows.get i).axis
    · rw [ite_eq_left inAxis, ite_eq_left inAxis, bank.absoluteWeight_eq_sum_slots]
    · rw [ite_eq_right inAxis, ite_eq_right inAxis]
  · rw [ite_eq_right inLeaf, ite_eq_right inLeaf]

/-- Retag the actual signed leaf reading with its own clipped mass and one common rational tag.

Only nonzero triangle clips need their original source tags in the
enclosure. The bound holds with mixed original orientations and
hemispheres, with no change to the original signed weights.
-/
public theorem abs_leafAtom_sub_taggedMass_le (bank : AtlasClipping rows target depth) (axis : Fin 3)
    (j : Fin (cells (depth + 1) target).length) (leaf : Fin input.partition.leaves.length)
    (enclosure : Box) (anchor : Point Rational) (inside : enclosure.Contains ⟨anchor.x, anchor.y⟩)
    (allInside : ∀ i : Fin (leafSlots rows axis leaf).length,
      let slot := (leafSlots rows axis leaf).get i
      let tag := tagAt rows slot
      cellArea ((cells (depth + 1) target).get j) (triangleAt rows slot) ≠ 0 →
        enclosure.Contains ⟨tag.x, tag.y⟩)
    (bounded : ∀ p : Point Rational, enclosure.Contains ⟨p.x, p.y⟩ → Fraction.abs p.x ≤ 1 ∧ Fraction.abs p.y ≤ 1) :
    Fraction.abs (bank.leafAtom axis j leaf -
      bank.signedLeafMass axis j leaf * projectiveQuarterArea quarter anchor) ≤
      bank.absoluteLeafMass axis j leaf * (56 * (enclosure.widthX + enclosure.widthY)) := by
  let box := (cells (depth + 1) target).get j
  let slots := leafSlots rows axis leaf
  let area (i : Fin slots.length) := cellArea box (triangleAt rows (slots.get i))
  let side (i : Fin slots.length) := (rows.get (slots.get i).1).source.projectedHemisphere
  let tag (i : Fin slots.length) := tagAt rows (slots.get i)
  let coefficient (i : Fin slots.length) := (rows.get (slots.get i).1).coefficient
  let rate := 56 * (enclosure.widthX + enclosure.widthY)
  let read := projectiveQuarterArea quarter
  change Fraction.abs (bank.leafAtom axis j leaf - bank.signedLeafMass axis j leaf * read anchor) ≤ _
  rw [bank.leafAtom_eq_sum_slots, bank.signedLeafMass_eq_sum_slots, bank.absoluteLeafMass_eq_sum_slots,
    ← sumFin_mul_right, ← sumFin_sub]
  change Fraction.abs (sumFin (fun i => area i * coefficient i - (area i * side i) * read anchor)) ≤
    (sumFin (fun i => Fraction.abs (area i))) * rate
  rw [← sumFin_mul_right]
  apply (abs_sumFin_le _).trans
  apply sumFin_le
  intro i
  have factor_eq : coefficient i = side i * read (tag i) := by
    change _ = side i * read (tagAt rows _)
    rw [tagAt_eq]
    exact ((rows.get (slots.get i).1).coefficient_eq).trans
      (rows.get (slots.get i).1).source.projectedCoefficient_eq
  rw [factor_eq, show area i * (side i * read (tag i)) - (area i * side i) * read anchor =
      (area i * side i) * (read (tag i) - read anchor) by ring1,
    Bounds.Abs.abs_mul_direct, Bounds.Abs.abs_mul_direct,
    (rows.get (slots.get i).1).source.abs_projectedHemisphere_eq_one, Fraction.Field.mul_one_direct]
  by_cases zero : area i = 0
  · rw [zero, show Fraction.abs (0 : Rational) = 0 by decide +kernel,
      Fraction.Field.zero_mul_direct, Fraction.Field.zero_mul_direct]
  · have tagInside := allInside i zero
    have ta := bounded (tag i) tagInside
    have ca := bounded anchor inside
    exact Arithmetic.mul_le_mul_of_nonneg_left_direct
      (abs_projectiveQuarterArea_retag_le quarter enclosure tagInside inside ta.1 ta.2 ca.1 ca.2)
      (Arithmetic.abs_nonneg_direct _)

/-- Pay the complete original clipped reading when a local orientation or tag comparison is unresolved.

The same cached absolute pieces pay for every contributing slot. This
bound also applies to tags outside the dominant square.
-/
public theorem abs_fullTurnLeafAtom_le_mass (bank : AtlasClipping rows target depth) (axis : Fin 3)
    (j : Fin (cells (depth + 1) target).length) (leaf : Fin input.partition.leaves.length) :
    Fraction.abs (bank.fullTurnLeafAtom axis j leaf) ≤
      (2 * bank.absoluteLeafMass axis j leaf) / quarter.fullTurnDenominator := by
  let box := (cells (depth + 1) target).get j
  let denominator := quarter.fullTurnDenominator
  let slots := leafSlots rows axis leaf
  let area (i : Fin slots.length) := cellArea box (triangleAt rows (slots.get i))
  let coefficient (i : Fin slots.length) := (rows.get (slots.get i).1).coefficient
  have raw : Fraction.abs (bank.leafAtom axis j leaf) ≤ 2 * bank.absoluteLeafMass axis j leaf := by
    rw [bank.leafAtom_eq_sum_slots, bank.absoluteLeafMass_eq_sum_slots]
    change Fraction.abs (sumFin (fun i => area i * coefficient i)) ≤ 2 * sumFin (fun i => Fraction.abs (area i))
    rw [show 2 * sumFin (fun i => Fraction.abs (area i)) = sumFin (fun i => Fraction.abs (area i)) * 2 by ring1,
      ← sumFin_mul_right]
    apply (abs_sumFin_le _).trans
    apply sumFin_le
    intro i
    let row := rows.get (slots.get i).1
    have coefficient_eq : coefficient i = row.source.projectedHemisphere *
        projectiveQuarterArea quarter row.source.projectedTag :=
      row.coefficient_eq.trans row.source.projectedCoefficient_eq
    have bounded := projectiveQuarterArea_bounds quarter row.source.projectedTag
    rw [coefficient_eq, Bounds.Abs.abs_mul_direct, Bounds.Abs.abs_mul_direct,
      row.source.abs_projectedHemisphere_eq_one, Fraction.Field.one_mul,
      Bounds.Abs.abs_of_nonnegative bounded.1]
    exact Arithmetic.mul_le_mul_of_nonneg_left_direct bounded.2 (Arithmetic.abs_nonneg_direct _)
  have positive : 0 < denominator :=
    (show (0 : Rational) < 4 by decide +kernel).trans_le quarter.four_le_fullTurnDenominator
  have invPositive := (Field.inv_pos_direct positive).le
  rw [bank.fullTurnLeafAtom_eq]
  simp only [Fraction.Field.div_eq_mul_inv_direct]
  rw [Bounds.Abs.abs_mul_direct, Bounds.Abs.abs_of_nonnegative invPositive]
  exact Arithmetic.mul_le_mul_of_nonneg_right_direct raw invPositive

/-- The full absolute allowance for an unresolved source and inverse leaf comparison. -/
public def unresolvedLeafAllowance {vertexDepth : Nat} (bank : AtlasClipping rows target depth)
    (samples : AtlasVertices original vertexDepth) (inverse : InverseAtlas samples depth target) (axis : Fin 3)
    (j : Fin (cells (depth + 1) target).length) (leaf : Fin input.partition.leaves.length) : Rational :=
  let box := (cells (depth + 1) target).get j
  let denominator := quarter.fullTurnDenominator
  (2 * bank.absoluteLeafMass axis j leaf) / denominator +
    Fraction.abs (inverse.leafCount axis j leaf : Rational) * ((2 * boxContent box) / denominator)

/-- Pay both actual magnitudes when a leaf's signed geometry comparison is unresolved.

The source mass uses the retained clipped pieces. The inverse part
charges precisely the signed census occurrence's absolute count, so an
omitted target cell or excluded leaf contributes zero on that side.
-/
public theorem abs_fullTurnLeafAtom_sub_countWeight_le_unresolved {vertexDepth : Nat}
    (bank : AtlasClipping rows target depth) (samples : AtlasVertices original vertexDepth)
    (inverse : InverseAtlas samples depth target) (axis : Fin 3)
    (j : Fin (cells (depth + 1) target).length) (leaf : Fin input.partition.leaves.length) :
    Fraction.abs (bank.fullTurnLeafAtom axis j leaf - inverse.leafCountWeight axis j leaf quarter) ≤
      bank.unresolvedLeafAllowance samples inverse axis j leaf := by
  let box := (cells (depth + 1) target).get j
  let count : Rational := inverse.leafCount axis j leaf
  let weight := CellBank.targetWeight box quarter
  let forward := bank.fullTurnLeafAtom axis j leaf
  have target := CellBank.targetWeight_bounds box quarter
  have inverseMass := Arithmetic.mul_le_mul_of_nonneg_left_direct target.2 (Arithmetic.abs_nonneg_direct count)
  rw [inverse.leafCountWeight_eq]
  change Fraction.abs (forward - count * weight) ≤
    (2 * bank.absoluteLeafMass axis j leaf) / quarter.fullTurnDenominator +
      Fraction.abs count * ((2 * boxContent box) / quarter.fullTurnDenominator)
  rw [show forward - count * weight = forward + -(count * weight) by ring1]
  apply (Bounds.Abs.abs_add_le_direct _ _).trans
  apply Arithmetic.add_le_add_direct (bank.abs_fullTurnLeafAtom_le_mass axis j leaf)
  rw [Bounds.Abs.abs_neg_direct, Bounds.Abs.abs_mul_direct, Bounds.Abs.abs_of_nonnegative target.1]
  exact inverseMass

/-- Total error from retagging both readings and comparing actual signed area with the signed census. -/
public def countRetagAllowance (bank : AtlasClipping rows target depth) (axis : Fin 3)
    (j : Fin (cells (depth + 1) target).length) (leaf : Fin input.partition.leaves.length)
    (enclosure : Box) (anchor : Point Rational) (count massError : Rational) : Rational :=
  let box := (cells (depth + 1) target).get j
  let span := enclosure.widthX + enclosure.widthY
  let denominator := quarter.fullTurnDenominator
  (bank.absoluteLeafMass axis j leaf * (56 * span) +
    massError * Fraction.abs (projectiveQuarterArea quarter anchor)) / denominator +
    Fraction.abs count * ((112 * span / (2 * denominator)) * boxContent box)

/-- A signed clipped area comparison yields a full-turn comparison with its exact named target count.

This uses the actual signed area from the original projected triangle
slots. Only the signed area comparison, plus the retained source and
target tag memberships, is needed from the geometric certificate.
-/
public theorem abs_leafAtom_div_sub_count_le (bank : AtlasClipping rows target depth) (axis : Fin 3)
    (j : Fin (cells (depth + 1) target).length) (leaf : Fin input.partition.leaves.length)
    (enclosure : Box) (anchor : Point Rational) (inside : enclosure.Contains ⟨anchor.x, anchor.y⟩)
    (allInside : ∀ i : Fin (leafSlots rows axis leaf).length,
      let slot := (leafSlots rows axis leaf).get i
      let tag := tagAt rows slot
      cellArea ((cells (depth + 1) target).get j) (triangleAt rows slot) ≠ 0 →
        enclosure.Contains ⟨tag.x, tag.y⟩)
    (bounded : ∀ p : Point Rational, enclosure.Contains ⟨p.x, p.y⟩ → Fraction.abs p.x ≤ 1 ∧ Fraction.abs p.y ≤ 1)
    (count massError : Rational)
    (firstInside : let point := (cellTriangle ((cells (depth + 1) target).get j) false).t
      enclosure.Contains ⟨point.x, point.y⟩)
    (lastInside : let point := (cellTriangle ((cells (depth + 1) target).get j) true).t
      enclosure.Contains ⟨point.x, point.y⟩)
    (massPaid : let box := (cells (depth + 1) target).get j
      Fraction.abs (bank.signedLeafMass axis j leaf - count * boxContent box) ≤ massError) :
    let box := (cells (depth + 1) target).get j
    Fraction.abs (bank.leafAtom axis j leaf / quarter.fullTurnDenominator -
      count * CellBank.targetWeight box quarter) ≤
      bank.countRetagAllowance axis j leaf enclosure anchor count massError := by
  let box := (cells (depth + 1) target).get j
  let area := boxContent box
  let reading := bank.leafAtom axis j leaf
  let mass := bank.signedLeafMass axis j leaf
  let coefficient := projectiveQuarterArea quarter anchor
  let tagged := CellBank.weightAt box quarter anchor
  let denominator := quarter.fullTurnDenominator
  let step := bank.absoluteLeafMass axis j leaf * (56 * (enclosure.widthX + enclosure.widthY))
  let targetRate := (112 * (enclosure.widthX + enclosure.widthY) / (2 * denominator)) * area
  have retagged : Fraction.abs (reading - mass * coefficient) ≤ step :=
    bank.abs_leafAtom_sub_taggedMass_le axis j leaf enclosure anchor inside allInside bounded
  have massWeight := Arithmetic.mul_le_mul_of_nonneg_right_direct massPaid
    (Arithmetic.abs_nonneg_direct coefficient)
  rw [← Bounds.Abs.abs_mul_direct] at massWeight
  have raw : Fraction.abs (reading - count * area * coefficient) ≤ step + massError * Fraction.abs coefficient := by
    rw [show reading - count * area * coefficient =
      (reading - mass * coefficient) + (mass - count * area) * coefficient by ring1]
    exact (Bounds.Abs.abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct retagged massWeight)
  have positive : 0 < denominator :=
    (show (0 : Rational) < 4 by decide +kernel).trans_le quarter.four_le_fullTurnDenominator
  have normalizer : 0 ≤ denominator⁻¹ := (Field.inv_pos_direct positive).le
  have tagged_eq : tagged = area * coefficient / denominator := CellBank.weightAt_formula box quarter anchor
  have normalized : Fraction.abs (reading / denominator - count * tagged) ≤
      (step + massError * Fraction.abs coefficient) / denominator := by
    rw [tagged_eq]
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    rw [show reading * denominator⁻¹ - count * (area * coefficient * denominator⁻¹) =
      (reading - count * area * coefficient) * denominator⁻¹ by ring1,
      Bounds.Abs.abs_mul_direct, Bounds.Abs.abs_of_nonnegative normalizer]
    exact Arithmetic.mul_le_mul_of_nonneg_right_direct raw normalizer
  have targetPaid := CellBank.abs_targetWeight_sub_retagged_le box enclosure quarter anchor
    firstInside lastInside inside bounded
  rw [← CellBank.weightAt_eq, Bounds.Abs.abs_sub_comm_direct] at targetPaid
  have weighted := Arithmetic.mul_le_mul_of_nonneg_left_direct targetPaid (Arithmetic.abs_nonneg_direct count)
  rw [← Bounds.Abs.abs_mul_direct] at weighted
  change Fraction.abs (reading / denominator - count * CellBank.targetWeight box quarter) ≤
    (step + massError * Fraction.abs coefficient) / denominator + Fraction.abs count * targetRate
  rw [show reading / denominator - count * CellBank.targetWeight box quarter =
    (reading / denominator - count * tagged) + count * (tagged - CellBank.targetWeight box quarter) by ring1]
  exact (Bounds.Abs.abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct normalized weighted)

/-- Signed geometric area on the same original leaf pays its actual inverse atlas count comparison. -/
public theorem abs_fullTurnLeafAtom_sub_countWeight_le {vertexDepth : Nat}
    (bank : AtlasClipping rows target depth) (samples : AtlasVertices original vertexDepth)
    (inverse : InverseAtlas samples depth target) (axis : Fin 3)
    (j : Fin (cells (depth + 1) target).length) (leaf : Fin input.partition.leaves.length)
    (enclosure : Box) (anchor : Point Rational) (inside : enclosure.Contains ⟨anchor.x, anchor.y⟩)
    (allInside : ∀ i : Fin (leafSlots rows axis leaf).length,
      let slot := (leafSlots rows axis leaf).get i
      let tag := tagAt rows slot
      cellArea ((cells (depth + 1) target).get j) (triangleAt rows slot) ≠ 0 →
        enclosure.Contains ⟨tag.x, tag.y⟩)
    (bounded : ∀ p : Point Rational, enclosure.Contains ⟨p.x, p.y⟩ → Fraction.abs p.x ≤ 1 ∧ Fraction.abs p.y ≤ 1)
    (massError : Rational)
    (firstInside : let point := (cellTriangle ((cells (depth + 1) target).get j) false).t
      enclosure.Contains ⟨point.x, point.y⟩)
    (lastInside : let point := (cellTriangle ((cells (depth + 1) target).get j) true).t
      enclosure.Contains ⟨point.x, point.y⟩)
    (massPaid : Fraction.abs (bank.signedLeafMass axis j leaf -
      (inverse.leafCount axis j leaf : Rational) * boxContent ((cells (depth + 1) target).get j)) ≤ massError) :
    Fraction.abs (bank.fullTurnLeafAtom axis j leaf - inverse.leafCountWeight axis j leaf quarter) ≤
      bank.countRetagAllowance axis j leaf enclosure anchor
        (inverse.leafCount axis j leaf : Rational) massError := by
  rw [bank.fullTurnLeafAtom_eq, inverse.leafCountWeight_eq]
  exact bank.abs_leafAtom_div_sub_count_le axis j leaf enclosure anchor inside allInside bounded _
    massError firstInside lastInside massPaid

end AtlasClipping

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CurvatureReading
