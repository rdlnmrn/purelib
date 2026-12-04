module

public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.PhysicalGrid.PieceMesh
public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.PhysicalGrid.ChordCover
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.PhysicalGrid.PieceWidth
import Purelib.Tactic.Ring

/-! # Cap readings on original mesh overlaps

The local comparison retains the original observation, overlap occurrence and
physical piece tag. Chord contacts use the closed chord cover; sector-mask
changes use the supplied circle-cover witnesses.
-/

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Sector.PhysicalGrid

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.GridOverlap

/-- The original leaf pays four at a closed chord contact, otherwise its sector payment. -/
@[expose] def capMeshSamplePayment {quarter : Quadrant} {depth : Nat} (tagged : Tagged quarter depth)
    {mesh : Mesh Box.unit} (observation : Mesh.Observation mesh (capReading quarter))
    (circleCover : List Box) (margin : Rational) (index : Fin observation.samples.length) : Rational :=
  if Mesh.meetsCover (observation.samples.get index).box tagged.reading.chordCover = true then 4
  else meshSamplePayment observation circleCover margin index

/-- The cap discrepancy uses the original sample and the same reading's original piece tag. -/
@[expose] def capMeshOverlapDifference {quarter : Quadrant} {depth : Nat} (tagged : Tagged quarter depth)
    {mesh : Mesh Box.unit} (observation : Mesh.Observation mesh (capReading quarter))
    (index : Index observation tagged.reading.grid.productPartition) : Rational :=
  (capReading quarter (GridOverlap.sample index).tag.point -
    capReading quarter (tagged.reading.pieceTag (Cell.build quarter (meshGridIndex tagged observation index)))) *
      content index

/-- The local payment retains actual overlap content and original cap-cell oscillation. -/
@[expose] def capMeshOverlapPayment {quarter : Quadrant} {depth : Nat} (tagged : Tagged quarter depth)
    {mesh : Mesh Box.unit} (observation : Mesh.Observation mesh (capReading quarter))
    (circleCover : List Box) (margin : Rational)
    (index : Index observation tagged.reading.grid.productPartition) : Rational :=
  content index * (capMeshSamplePayment tagged observation circleCover margin index.1 +
    ((tagged.reading.capCell (Cell.build quarter (meshGridIndex tagged observation index))).upper -
      (tagged.reading.capCell (Cell.build quarter (meshGridIndex tagged observation index))).lower))

/-- The original leaf's cap difference is paid by its closed chord and sector selections. -/
theorem capMeshSample_paid {quarter : Quadrant} {depth : Nat} (tagged : Tagged quarter depth)
    {mesh : Mesh Box.unit} (observation : Mesh.Observation mesh (capReading quarter))
    (circleCover : List Box) {margin : Rational} (nonnegative : 0 ≤ margin) (fine : mesh.Fine (margin ^ 2))
    (index : Index observation tagged.reading.grid.productPartition)
    (overlap : ¬ (GridOverlap.sample index).box.Separated (targetBox index))
    (forward : let point := Box.overlapPoint (GridOverlap.sample index).box (targetBox index)
      Contains quarter (Quadrant.rotate quarter
        (⟨(GridOverlap.sample index).tag.point.re, (GridOverlap.sample index).tag.point.im⟩ : Point Rational)) →
      ¬ Contains quarter (Quadrant.rotate quarter (⟨point.re, point.im⟩ : Point Rational)) →
      Mesh.meetsCover (GridOverlap.sample index).box circleCover = true)
    (reverse : let point := Box.overlapPoint (GridOverlap.sample index).box (targetBox index)
      ¬ Contains quarter (Quadrant.rotate quarter
        (⟨(GridOverlap.sample index).tag.point.re, (GridOverlap.sample index).tag.point.im⟩ : Point Rational)) →
      Contains quarter (Quadrant.rotate quarter (⟨point.re, point.im⟩ : Point Rational)) →
      Mesh.meetsCover (GridOverlap.sample index).box circleCover = true) :
    let point := Box.overlapPoint (GridOverlap.sample index).box (targetBox index);
    -capMeshSamplePayment tagged observation circleCover margin index.1 ≤
        capReading quarter (GridOverlap.sample index).tag.point - capReading quarter point ∧
      capReading quarter (GridOverlap.sample index).tag.point - capReading quarter point ≤
        capMeshSamplePayment tagged observation circleCover margin index.1 := by
  let point := Box.overlapPoint (GridOverlap.sample index).box (targetBox index)
  dsimp only
  by_cases hit : Mesh.meetsCover (observation.samples.get index.1).box tagged.reading.chordCover = true
  · have first := capReading_range quarter (GridOverlap.sample index).tag.point
    have last := capReading_range quarter point
    have lower := Arithmetic.sub_le_sub_direct first.1 last.2
    have upper := Arithmetic.sub_le_sub_direct first.2 last.1
    unfold capMeshSamplePayment
    rw [ite_eq_left hit]
    constructor
    · have equal : (-4 : Rational) = -4 - 0 := by ring1
      exact equal.trans_le lower
    · have equal : (0 : Rational) - (-4) = 4 := by ring1
      exact upper.trans_eq equal
  · have classified := (mesh_overlap_cap_classification tagged observation index overlap).1
    have notCrossing : ¬ BoxChordCrossing (GridOverlap.sample index).box := by
      intro crossing
      exact hit (tagged.reading.sample_meets_chordCover observation index.1 crossing)
    have sector := mesh_sample_reading_paid (quarter := quarter) observation circleCover nonnegative fine index.1 point
      (mesh_overlap_inside tagged observation index overlap).1 forward reverse
    have paymentNonnegative : 0 ≤ meshSamplePayment observation circleCover margin index.1 := by
      unfold meshSamplePayment
      split
      · exact (show (0 : Rational) ≤ 4 by decide)
      · have coefficient : (0 : Rational) ≤ 2000 := by
          rw [show (2000 : Rational) = Fraction.Cast.fromInt 2000 from Fraction.Cast.natCast_eq_fromInt 2000]
          decide
        exact Arithmetic.mul_nonneg_direct coefficient nonnegative
    unfold capMeshSamplePayment
    rw [ite_eq_right hit]
    rcases classified.resolve_left notCrossing with zero | signed
    · rw [zero.1, zero.2]
      have neg := Arithmetic.neg_le_neg_direct paymentNonnegative
      have negZero : -(0 : Rational) = 0 := by ring1
      rw [negZero] at neg
      have diff : (0 : Rational) - 0 = 0 := by ring1
      rw [diff]
      exact ⟨neg, paymentNonnegative⟩
    · rw [signed.1, signed.2]
      exact sector

/-- The original cap-cell oscillation is paid by the retained circle and closed chord tests. -/
theorem capMesh_grid_oscillation_paid {quarter : Quadrant} {depth : Nat} (tagged : Tagged quarter depth)
    {mesh : Mesh Box.unit} (observation : Mesh.Observation mesh (capReading quarter))
    (index : Index observation tagged.reading.grid.productPartition) :
    let cell := Cell.build quarter (meshGridIndex tagged observation index)
    (tagged.reading.capCell cell).upper - (tagged.reading.capCell cell).lower ≤
      (tagged.reading.childPayment cell.index + tagged.reading.meshRadius) +
        (if ChordCrossing cell.index then 4 else 0) := by
  let cell := Cell.build quarter (meshGridIndex tagged observation index)
  exact (tagged.reading.pieceCell_oscillation_le cell).2.trans
    (Arithmetic.add_le_add_direct (tagged.reading.boxCell_oscillation_le cell) (le_refl _))

/-- The actual weighted cap-cell payment is controlled by the retained circle and chord charges. -/
theorem capMesh_overlap_payment_le {quarter : Quadrant} {depth : Nat} (tagged : Tagged quarter depth)
    {mesh : Mesh Box.unit} (observation : Mesh.Observation mesh (capReading quarter))
    (circleCover : List Box) (margin : Rational)
    (index : Index observation tagged.reading.grid.productPartition) :
    let cell := Cell.build quarter (meshGridIndex tagged observation index)
    capMeshOverlapPayment tagged observation circleCover margin index ≤
      content index * (capMeshSamplePayment tagged observation circleCover margin index.1 +
        ((tagged.reading.childPayment cell.index + tagged.reading.meshRadius) +
          (if ChordCrossing cell.index then 4 else 0))) := by
  have bound := capMesh_grid_oscillation_paid tagged observation index
  have add := Arithmetic.add_le_add_direct
    (show capMeshSamplePayment tagged observation circleCover margin index.1 ≤ _ from le_rfl) bound
  exact Arithmetic.mul_le_mul_of_nonneg_left_direct add (content_nonnegative index)

/-- Each original overlap pays its signed cap discrepancy, including collapsed contacts.

The circle implications concern the actual leaf tag and its actual overlap point.
The square payment is the oscillation of the retained cap cell; its separate
circle and chord bound is `capMesh_grid_oscillation_paid`.
-/
theorem capMesh_overlap_paid {quarter : Quadrant} {depth : Nat} (tagged : Tagged quarter depth)
    {mesh : Mesh Box.unit} (observation : Mesh.Observation mesh (capReading quarter))
    (circleCover : List Box) {margin : Rational} (nonnegative : 0 ≤ margin) (fine : mesh.Fine (margin ^ 2))
    (index : Index observation tagged.reading.grid.productPartition)
    (forward : ¬ (GridOverlap.sample index).box.Separated (targetBox index) →
      let point := Box.overlapPoint (GridOverlap.sample index).box (targetBox index)
      Contains quarter (Quadrant.rotate quarter
        (⟨(GridOverlap.sample index).tag.point.re, (GridOverlap.sample index).tag.point.im⟩ : Point Rational)) →
      ¬ Contains quarter (Quadrant.rotate quarter (⟨point.re, point.im⟩ : Point Rational)) →
      Mesh.meetsCover (GridOverlap.sample index).box circleCover = true)
    (reverse : ¬ (GridOverlap.sample index).box.Separated (targetBox index) →
      let point := Box.overlapPoint (GridOverlap.sample index).box (targetBox index)
      ¬ Contains quarter (Quadrant.rotate quarter
        (⟨(GridOverlap.sample index).tag.point.re, (GridOverlap.sample index).tag.point.im⟩ : Point Rational)) →
      Contains quarter (Quadrant.rotate quarter (⟨point.re, point.im⟩ : Point Rational)) →
      Mesh.meetsCover (GridOverlap.sample index).box circleCover = true) :
    -capMeshOverlapPayment tagged observation circleCover margin index ≤
        capMeshOverlapDifference tagged observation index ∧
      capMeshOverlapDifference tagged observation index ≤
        capMeshOverlapPayment tagged observation circleCover margin index := by
  by_cases separated : (GridOverlap.sample index).box.Separated (targetBox index)
  · have disjoint : (targetBox index).InteriorSeparated (GridOverlap.sample index).box := by
      rcases separated with left | right | lower | upper
      · exact Or.inr (Or.inl left.le)
      · exact Or.inl right.le
      · exact Or.inr (Or.inr (Or.inr lower.le))
      · exact Or.inr (Or.inr (Or.inl upper.le))
    have zero := content_zero_of_separated index disjoint
    unfold capMeshOverlapPayment capMeshOverlapDifference
    rw [zero]
    have negZero : -(0 : Rational) = 0 := by ring1
    have mulZero (x : Rational) : x * 0 = 0 := by ring1
    have zeroMul (x : Rational) : (0 : Rational) * x = 0 := by ring1
    rw [mulZero, zeroMul, negZero]
    exact ⟨le_rfl, le_rfl⟩
  · let point := Box.overlapPoint (GridOverlap.sample index).box (targetBox index)
    let cell := Cell.build quarter (meshGridIndex tagged observation index)
    let samplePay := capMeshSamplePayment tagged observation circleCover margin index.1
    let gridPay := (tagged.reading.capCell cell).upper - (tagged.reading.capCell cell).lower
    have first := capMeshSample_paid tagged observation circleCover nonnegative fine index separated
      (forward separated) (reverse separated)
    have classified := mesh_overlap_cap_classification tagged observation index separated
    have lastLower := Arithmetic.sub_le_sub_direct classified.2.2.1 classified.2.2.2.2.2
    have lastUpper := Arithmetic.sub_le_sub_direct classified.2.2.2.1 classified.2.2.2.2.1
    have last : -gridPay ≤ capReading quarter point - capReading quarter (tagged.reading.pieceTag cell) ∧
        capReading quarter point - capReading quarter (tagged.reading.pieceTag cell) ≤ gridPay := by
      constructor
      · have equal : -gridPay = (tagged.reading.capCell cell).lower - (tagged.reading.capCell cell).upper := by
          dsimp [gridPay]
          ring1
        exact equal.trans_le lastLower
      · exact lastUpper
    have lower := Arithmetic.add_le_add_direct first.1 last.1
    have upper := Arithmetic.add_le_add_direct first.2 last.2
    have negative : -samplePay + -gridPay = -(samplePay + gridPay) := by ring1
    have combine : (capReading quarter (GridOverlap.sample index).tag.point - capReading quarter point) +
        (capReading quarter point - capReading quarter (tagged.reading.pieceTag cell)) =
        capReading quarter (GridOverlap.sample index).tag.point -
          capReading quarter (tagged.reading.pieceTag cell) := by ring1
    change -samplePay + -gridPay ≤ _ at lower
    rw [negative, combine] at lower
    rw [combine] at upper
    have weightedLower := Arithmetic.mul_le_mul_of_nonneg_left_direct lower (content_nonnegative index)
    have weightedUpper := Arithmetic.mul_le_mul_of_nonneg_left_direct upper (content_nonnegative index)
    have lowerEq : content index * -(samplePay + gridPay) =
        -capMeshOverlapPayment tagged observation circleCover margin index := by
      unfold capMeshOverlapPayment
      dsimp [samplePay, gridPay, cell]
      ring1
    have diffEq : content index * (capReading quarter (GridOverlap.sample index).tag.point -
        capReading quarter (tagged.reading.pieceTag cell)) =
        capMeshOverlapDifference tagged observation index := by
      unfold capMeshOverlapDifference
      dsimp [cell]
      ring1
    rw [lowerEq, diffEq] at weightedLower
    rw [diffEq] at weightedUpper
    exact ⟨weightedLower, weightedUpper⟩

end Purelib.Geometry.Space.Sphere.Stereographic.Sector.PhysicalGrid

end
