module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Curvature.Reading
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.CurvatureObservation.SpatialChordQuarterProjected
public import Purelib.Geometry.Triangles.ClippedTriangle.Fan.Overlap.Prepared
import Purelib.Algebra.FiniteSum.Rational.Squares
import Purelib.Geometry.Triangles.ClippedTriangle.Fan.Overlap.Mass
import Purelib.Data.Fin
import Purelib.Data.List.Map
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring
import Purelib.Geometry.Triangles.SignedArea

/-! # Clip the original signed projected fans against the actual atlas grid -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CurvatureReading

open FaceLift.CurvatureObservation (CornerCrossings)
open FaceLift.CurvatureObservation.CornerCrossings (ChartedCorners)
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_add sumFin_congr sumFin_ite_eq sumFin_mul_right sumFin_swap)
open Purelib.Algebra.FiniteSum.Rational.Squares (coordinateSum coordinateSum_map_ofFn)
open Purelib.Data.Fin (divNat)
open Purelib.Data.List
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction renaming abs → ratAbs
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Polygons.SignedArea
open Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions (cells)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Triangles.ClippedTriangle.Fan
  (PreparedOverlaps OverlapEntry Overlaps absoluteAreaSum boxCuts cellArea continueCuts
    abs_area_sub_continueCuts_le continueCuts_mass_le)
open Purelib.Geometry.Triangles.SignedArea (coordinateTriangleArea)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

variable {ambient : Space.Box} {input : SectionInput ambient} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {spatialDepth extraDepth : Nat} {quarter : QuarterPeriod.Quadrature}

set_option genInjectivity false in
/-- A projected fan of an original face cell, with its exact signed quarter coefficient.

The radial corner and chart indices refer to the original retained
curvature observation. The checked caches hold its triangles and
coefficient once for all target atoms.
-/
public structure ProjectedRow (original : CurvatureReading prepared spatialDepth extraDepth quarter)
    (cornerDepth : Nat) where
  /-- The original physical mesh face. -/
  face : Fin prepared.flat.faceCount
  /-- The original radial row. -/
  row : Fin (original.faces.get face).2.cells.length
  /-- The original radial column. -/
  column : Fin (original.faces.get face).2.cells.length
  /-- The cyclic normal chart used to project this row. -/
  axis : Fin 3
  /-- The original radial corners at this same face and cell. -/
  corners : CornerCrossings (original.faces.get face).2 row column cornerDepth
  /-- The actual original corner samples expressed in the retained chart. -/
  source : ChartedCorners corners axis
  /-- The four original projected fan triangles, in original slot order. -/
  fan : List CoordinateTriangle
  /-- Every cached triangle is the corresponding original projected triangle. -/
  fan_eq : fan = List.ofFn source.projectedTriangle
  /-- The signed period coefficient evaluated once at the original source tag. -/
  coefficient : Rational
  /-- The cached coefficient belongs to the very same original charted source. -/
  coefficient_eq : coefficient = source.projectedCoefficient

namespace ProjectedRow

variable {original : CurvatureReading prepared spatialDepth extraDepth quarter} {cornerDepth : Nat}

/-- Retain the actual original face cell's charted corners and evaluate their fan and coefficient once. -/
public def ofCorners (face : Fin prepared.flat.faceCount)
    (row column : Fin (original.faces.get face).2.cells.length) (axis : Fin 3)
    (corners : CornerCrossings (original.faces.get face).2 row column cornerDepth)
    (source : ChartedCorners corners axis) : ProjectedRow original cornerDepth :=
  ⟨face, row, column, axis, corners, source, List.ofFn source.projectedTriangle, rfl,
    source.projectedCoefficient, rfl⟩

/-- Reading the new row's source term uses exactly the supplied original charted fan. -/
public theorem ofCorners_term (face : Fin prepared.flat.faceCount)
    (row column : Fin (original.faces.get face).2.cells.length) (axis : Fin 3)
    (corners : CornerCrossings (original.faces.get face).2 row column cornerDepth)
    (source : ChartedCorners corners axis) :
    (ofCorners face row column axis corners source).source.projectedQuarterTerm = source.projectedQuarterTerm :=
  (rfl)

/-- The ambient leaf occurrence is read directly from the original physical mesh face. -/
public def ambientLeaf (saved : ProjectedRow original cornerDepth) :
    Fin input.partition.leaves.length :=
  divNat (original.faces.get saved.face).1.cell

/-- The structural signed fan reading agrees with the finite sum of its original triangle areas. -/
private theorem areaSum_eq_coordinateSum (triangles : List CoordinateTriangle) :
    CoordinateFan.areaSum triangles =
      coordinateSum (triangles.map fun triangle =>
        coordinateTriangleArea triangle.first triangle.second triangle.third) := by
  induction triangles with
  | nil => rfl
  | cons first rest kept =>
    change coordinateTriangleArea first.first first.second first.third + CoordinateFan.areaSum rest =
      coordinateTriangleArea first.first first.second first.third +
        coordinateSum (rest.map fun triangle => coordinateTriangleArea triangle.first triangle.second triangle.third)
    rw [kept]

/-- The weighted cached fan is exactly the actual charted quarter term on this same original face cell. -/
public theorem weighted_area (saved : ProjectedRow original cornerDepth) :
    CoordinateFan.areaSum saved.fan * saved.coefficient = saved.source.projectedQuarterTerm := by
  rw [saved.fan_eq, saved.coefficient_eq, areaSum_eq_coordinateSum, coordinateSum_map_ofFn,
    ← sumFin_mul_right, saved.source.projectedQuarterTerm_eq_sum]

/-- Materialize the original fan's parent selection once with its exact signed area. -/
public def clipRoot (saved : ProjectedRow original cornerDepth) (target : Box) : OverlapEntry saved.fan target :=
  let pieces := continueCuts (boxCuts target) saved.fan
  ⟨⟨pieces, rfl⟩, ⟨CoordinateFan.areaSum pieces, rfl⟩⟩

/-- The signed weighted part of this original fan discarded outside the parent. -/
public def outsideTerm (saved : ProjectedRow original cornerDepth) {target : Box}
    (root : OverlapEntry saved.fan target) : Rational :=
  (CoordinateFan.areaSum saved.fan - root.2.val) * saved.coefficient

/-- The absolute discarded triangle area pays the signed weighted outside contribution. -/
public theorem abs_outsideTerm_le (saved : ProjectedRow original cornerDepth) {target : Box}
    (root : OverlapEntry saved.fan target) :
    ratAbs (saved.outsideTerm root) ≤
      (absoluteAreaSum saved.fan - absoluteAreaSum root.1.val) * ratAbs saved.coefficient := by
  unfold outsideTerm
  rw [Bounds.Abs.abs_mul_direct, root.2.property, root.1.property]
  exact Arithmetic.mul_le_mul_of_nonneg_right_direct
    (abs_area_sub_continueCuts_le (boxCuts target) saved.fan) (Arithmetic.abs_nonneg_direct _)

end ProjectedRow

variable {original : CurvatureReading prepared spatialDepth extraDepth quarter} {cornerDepth : Nat}
  {rows : List (ProjectedRow original cornerDepth)} {target : Box} {depth : Nat}

/-- Every original projected row clipped once against the same exact quadtree atoms as the inverse atlas. -/
public abbrev AtlasClipping (rows : List (ProjectedRow original cornerDepth)) (target : Box) (depth : Nat) :=
  PreparedOverlaps (rows.map ProjectedRow.fan) id target (depth + 1)

namespace AtlasClipping

/-- Clip the actual retained fans against every actual target atom, with one cached matrix entry per pair. -/
public def build (rows : List (ProjectedRow original cornerDepth)) (target : Box) (depth : Nat) :
    AtlasClipping rows target depth :=
  PreparedOverlaps.build (rows.map ProjectedRow.fan) id target (depth + 1)

/-- The cached fan projection preserves this original row's position. -/
private def fanIndex (i : Fin rows.length) : Fin (rows.map ProjectedRow.fan).length :=
  Fin.cast (Map.length_map ProjectedRow.fan rows).symm i

/-- The original row and the stored clipping table refer to exactly the same cached fan. -/
private theorem fan_at (i : Fin rows.length) :
    (rows.map ProjectedRow.fan).get (fanIndex i) = (rows.get i).fan :=
  Map.getElem_map ProjectedRow.fan rows i.val i.isLt (fanIndex i).isLt

/-- Read the exact signed clipped area at the original source row and target occurrence. -/
public def weight (bank : AtlasClipping rows target depth) (i : Fin rows.length)
    (j : Fin (cells (depth + 1) target).length) : Rational :=
  Overlaps.weight bank (fanIndex i) j

/-- The actual weight reads the independent rectangle cuts of this original fan. -/
public theorem weight_original (bank : AtlasClipping rows target depth) (i : Fin rows.length)
    (j : Fin (cells (depth + 1) target).length) :
    bank.weight i j = CoordinateFan.areaSum
      (continueCuts (boxCuts ((cells (depth + 1) target).get j)) (rows.get i).fan) :=
  (Overlaps.weight_original bank (fanIndex i) j).trans
    (congrArg (fun fan => CoordinateFan.areaSum (continueCuts
      (boxCuts ((cells (depth + 1) target).get j)) fan)) (fan_at i))

/-- Read the absolute area of this row's actual retained rectangle overlap. -/
public def absoluteWeight (bank : AtlasClipping rows target depth) (i : Fin rows.length)
    (j : Fin (cells (depth + 1) target).length) : Rational :=
  Overlaps.absoluteMass bank (fanIndex i) j

/-- Absolute mass keeps every original clipped triangle, even when their signed weights cancel. -/
public theorem absoluteWeight_eq_sum (bank : AtlasClipping rows target depth) (i : Fin rows.length)
    (j : Fin (cells (depth + 1) target).length) :
    bank.absoluteWeight i j = ((rows.get i).fan.map fun triangle =>
      ratAbs (cellArea ((cells (depth + 1) target).get j) triangle)).sum :=
  (Overlaps.absoluteMass_original bank (fanIndex i) j).trans
    (congrArg (fun fan => (fan.map fun triangle =>
      ratAbs (cellArea ((cells (depth + 1) target).get j) triangle)).sum) (fan_at i))

/-- The same original row's cached absolute weights conserve its entire root-selected absolute mass. -/
public theorem row_absoluteWeight_eq (bank : AtlasClipping rows target depth) (i : Fin rows.length) :
    sumFin (bank.absoluteWeight i) = absoluteAreaSum (continueCuts (boxCuts target) (rows.get i).fan) :=
  (PreparedOverlaps.row_absoluteMass_eq bank (fanIndex i)).trans
    (congrArg (fun faces => absoluteAreaSum (continueCuts (boxCuts target) faces)) (fan_at i))

/-- Absolute clipped row mass has no cancellation between oppositely oriented source slots. -/
public theorem row_absoluteWeight_le (bank : AtlasClipping rows target depth) (i : Fin rows.length) :
    sumFin (bank.absoluteWeight i) ≤ absoluteAreaSum (rows.get i).fan :=
  (bank.row_absoluteWeight_eq i).trans_le (continueCuts_mass_le _ _)

/-- Each original row's weighted clips recover its actual signed quarter term. -/
public theorem row_term (bank : AtlasClipping rows target depth) (i : Fin rows.length)
    (covered : ∀ face ∈ (rows.get i).fan,
      target.Contains face.first ∧ target.Contains face.second ∧ target.Contains face.third) :
    sumFin (fun j => bank.weight i j * (rows.get i).coefficient) =
      (rows.get i).source.projectedQuarterTerm := by
  rw [sumFin_mul_right]
  have total := PreparedOverlaps.row_area bank (fanIndex i) (fun triangle member =>
    covered triangle ((fan_at i) ▸ member))
  exact (congrArg (· * (rows.get i).coefficient) (total.trans (congrArg CoordinateFan.areaSum (fan_at i)))).trans
    (rows.get i).weighted_area

/-- The original weighted row sums to its cached root-clip reading even at the chart boundary. -/
public theorem row_root_term (bank : AtlasClipping rows target depth) (i : Fin rows.length)
    (root : OverlapEntry (rows.get i).fan target) :
    sumFin (fun j => bank.weight i j * (rows.get i).coefficient) = root.2.val * (rows.get i).coefficient := by
  rw [sumFin_mul_right]
  apply congrArg (· * (rows.get i).coefficient)
  exact (PreparedOverlaps.row_clipped_area bank (fanIndex i)).trans
    ((congrArg (fun fan => CoordinateFan.areaSum (continueCuts (boxCuts target) fan)) (fan_at i)).trans
      (root.2.property.trans (congrArg CoordinateFan.areaSum root.1.property)).symm)

/-- The actual clipped atoms with the signed outside term recover the original weighted source fan. -/
public theorem row_term_add_outside (bank : AtlasClipping rows target depth) (i : Fin rows.length)
    (root : OverlapEntry (rows.get i).fan target) :
    sumFin (fun j => bank.weight i j * (rows.get i).coefficient) + (rows.get i).outsideTerm root =
      (rows.get i).source.projectedQuarterTerm := by
  rw [bank.row_root_term i root, ProjectedRow.outsideTerm, ← (rows.get i).weighted_area]
  ring1

/-- The total absolute clipped row mass is bounded even if the original fan crosses the root boundary. -/
public theorem row_clipped_mass_le (bank : AtlasClipping rows target depth) (i : Fin rows.length) :
    sumFin (fun j => ratAbs (bank.weight i j)) ≤ absoluteAreaSum (rows.get i).fan :=
  (PreparedOverlaps.row_clipped_mass_le bank (fanIndex i)).trans_eq (congrArg absoluteAreaSum (fan_at i))

/-- The actual target row's absolute clipped area is bounded by its original absolute triangle mass. -/
public theorem row_mass_le (bank : AtlasClipping rows target depth) (i : Fin rows.length)
    (covered : ∀ face ∈ (rows.get i).fan,
      target.Contains face.first ∧ target.Contains face.second ∧ target.Contains face.third) :
    sumFin (fun j => ratAbs (bank.weight i j)) ≤ absoluteAreaSum (rows.get i).fan := by
  have mass := PreparedOverlaps.row_mass_le bank (fanIndex i) (fun triangle member =>
    covered triangle ((fan_at i) ▸ member))
  exact mass.trans_eq (congrArg absoluteAreaSum (fan_at i))

/-- The absolute weighted row mass includes exactly the original signed coefficient's magnitude. -/
public theorem row_weighted_mass_le (bank : AtlasClipping rows target depth) (i : Fin rows.length)
    (covered : ∀ face ∈ (rows.get i).fan,
      target.Contains face.first ∧ target.Contains face.second ∧ target.Contains face.third) :
    sumFin (fun j => ratAbs (bank.weight i j * (rows.get i).coefficient)) ≤
      absoluteAreaSum (rows.get i).fan * ratAbs (rows.get i).coefficient := by
  let factor := ratAbs (rows.get i).coefficient
  calc
    _ = sumFin (fun j => ratAbs (bank.weight i j) * factor) :=
      sumFin_congr (fun j => Bounds.Abs.abs_mul_direct _ _)
    _ = sumFin (fun j => ratAbs (bank.weight i j)) * factor := sumFin_mul_right _ _
    _ ≤ _ := Arithmetic.mul_le_mul_of_nonneg_right_direct
      (bank.row_mass_le i covered) (Arithmetic.abs_nonneg_direct _)

/-- Read every original source contribution on the retained axis against the same target rectangle. -/
public def atom (bank : AtlasClipping rows target depth) (axis : Fin 3)
    (j : Fin (cells (depth + 1) target).length) : Rational :=
  sumFin fun i => if axis = (rows.get i).axis then bank.weight i j * (rows.get i).coefficient else 0

/-- Read the exact row fold used at this original axis and target rectangle. -/
public theorem atom_eq (bank : AtlasClipping rows target depth) (axis : Fin 3)
    (j : Fin (cells (depth + 1) target).length) : bank.atom axis j =
    sumFin (fun i => if axis = (rows.get i).axis then bank.weight i j * (rows.get i).coefficient else 0) :=
  (rfl)

/-- Fold the retained source row clips with the supplied row coefficients at their exact axis and leaf. -/
public def foldLeaf (bank : AtlasClipping rows target depth) (axis : Fin 3)
    (j : Fin (cells (depth + 1) target).length) (leaf : Fin input.partition.leaves.length)
    (coefficient : Fin rows.length → Rational) : Rational :=
  sumFin fun i => if leaf = (rows.get i).ambientLeaf then
    (if axis = (rows.get i).axis then bank.weight i j * coefficient i else 0) else 0

/-- Read those same source contributions at their actual original ambient leaf occurrence. -/
public def leafAtom (bank : AtlasClipping rows target depth) (axis : Fin 3)
    (j : Fin (cells (depth + 1) target).length) (leaf : Fin input.partition.leaves.length) : Rational :=
  bank.foldLeaf axis j leaf (fun i => (rows.get i).coefficient)

/-- The weighted leaf atom uses the exact cached original coefficient at every retained row. -/
public theorem leafAtom_eq_fold (bank : AtlasClipping rows target depth) (axis : Fin 3)
    (j : Fin (cells (depth + 1) target).length) (leaf : Fin input.partition.leaves.length) :
    bank.leafAtom axis j leaf = bank.foldLeaf axis j leaf (fun i => (rows.get i).coefficient) := (rfl)

/-- The row fold reads only the clipped rows on the selected original axis and ambient leaf. -/
public theorem foldLeaf_eq (bank : AtlasClipping rows target depth) (axis : Fin 3)
    (j : Fin (cells (depth + 1) target).length) (leaf : Fin input.partition.leaves.length)
    (coefficient : Fin rows.length → Rational) :
    bank.foldLeaf axis j leaf coefficient = sumFin (fun i => if leaf = (rows.get i).ambientLeaf then
      (if axis = (rows.get i).axis then bank.weight i j * coefficient i else 0) else 0) := (rfl)

/-- Folding the actual ambient leaves recovers the original-face contributions to that atom. -/
public theorem atom_eq_sum_leaves (bank : AtlasClipping rows target depth) (axis : Fin 3)
    (j : Fin (cells (depth + 1) target).length) :
    bank.atom axis j = sumFin (fun leaf => bank.leafAtom axis j leaf) := by
  unfold atom leafAtom foldLeaf
  rw [sumFin_swap]
  apply sumFin_congr
  intro i
  exact (sumFin_ite_eq (rows.get i).ambientLeaf (fun _ =>
    if axis = (rows.get i).axis then bank.weight i j * (rows.get i).coefficient else 0)).symm

/-- Folding all chart axes recovers the full signed weighted source reading on the exact target atom. -/
public theorem sum_axes (bank : AtlasClipping rows target depth)
    (j : Fin (cells (depth + 1) target).length) :
    sumFin (fun axis => bank.atom axis j) =
      sumFin (fun i => bank.weight i j * (rows.get i).coefficient) := by
  unfold atom
  rw [sumFin_swap]
  apply sumFin_congr
  intro i
  exact sumFin_ite_eq (rows.get i).axis (fun _ => bank.weight i j * (rows.get i).coefficient)

/-- All actual grid atoms recover the signed projected quarter sum in the original source row order. -/
public theorem sum_atoms (bank : AtlasClipping rows target depth)
    (covered : ∀ i : Fin rows.length, ∀ face ∈ (rows.get i).fan,
      target.Contains face.first ∧ target.Contains face.second ∧ target.Contains face.third) :
    sumFin (fun axis => sumFin (bank.atom axis)) =
      sumFin (fun i => (rows.get i).source.projectedQuarterTerm) := by
  rw [sumFin_swap]
  calc
    _ = sumFin (fun j => sumFin fun i => bank.weight i j * (rows.get i).coefficient) :=
      sumFin_congr bank.sum_axes
    _ = sumFin (fun i => sumFin fun j => bank.weight i j * (rows.get i).coefficient) :=
      sumFin_swap _
    _ = _ := sumFin_congr (fun i => bank.row_term i (covered i))

/-- The actual signed atlas sum plus the same original rows' outside readings recovers the full source. -/
public theorem sum_atoms_add_outside (bank : AtlasClipping rows target depth)
    (root : (i : Fin rows.length) → OverlapEntry (rows.get i).fan target) :
    (sumFin (fun axis => sumFin (bank.atom axis))) + sumFin (fun i => (rows.get i).outsideTerm (root i)) =
      sumFin (fun i => (rows.get i).source.projectedQuarterTerm) := by
  have grouped :
      sumFin (fun axis => sumFin (bank.atom axis)) =
        sumFin (fun i => sumFin fun j => bank.weight i j * (rows.get i).coefficient) := by
    rw [sumFin_swap]
    exact (sumFin_congr bank.sum_axes).trans (sumFin_swap _)
  rw [grouped, ← sumFin_add]
  exact sumFin_congr (fun i => bank.row_term_add_outside i (root i))

end AtlasClipping
end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CurvatureReading
