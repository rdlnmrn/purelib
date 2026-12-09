module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.CurvatureReading.TargetLeafRetag
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.CurvatureObservation.SpatialChordCoverageIncidence
public import Purelib.Geometry.Triangles.ClippedTriangle.Fan.PlanarTarget.Signed
import Purelib.Algebra.FiniteSum.Rational.Squares
import Purelib.Data.List.Fold
import Purelib.Data.List.Map
import Purelib.Data.List.Rat.Linear
import Purelib.Tactic.Ring
import Purelib.Geometry.Triangles.SignedArea

/-! # Exact signed leaf mass from the same original projected source occurrences -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CurvatureReading.AtlasClipping

open FaceLift.CurvatureObservation (ProjectedFanBank)
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr sumFin_mul_right)
open Purelib.Algebra.FiniteSum.Rational.Squares (coordinateSum_eq_sum coordinateSum_map_eq_sumFin
  coordinateSum_map_ofFn)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Content (boxContent)
open Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions (cells)
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Geometry.Triangles.ClippedTriangle.Fan (cellArea)
open Purelib.Geometry.Triangles.ClippedTriangle.Fan.PlanarTarget (orientedFaces signed_cellArea_sum)
open Purelib.Geometry.Triangles.SignedArea (coordinateTriangleArea)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

variable {ambient : Space.Box} {input : SectionInput ambient} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {spatialDepth extraDepth : Nat} {quarter : QuarterPeriod.Quadrature}
  {original : CurvatureReading prepared spatialDepth extraDepth quarter} {cornerDepth : Nat}
  {rows : List (ProjectedRow original cornerDepth)} {target : Box} {depth : Nat}

/-- The original leaf mass is the selected raw clipped area times its original outward hemisphere.

The displayed permutation certifies every original leaf slot, including
repeated coordinate values. Omitted slots must have zero signed clipped
area in this same atom. The retained triangles and hemisphere signs read
from their exact original row and triangle addresses.
-/
public theorem signedLeafMass_eq_selected {count : Nat} (bank : AtlasClipping rows target depth) (axis : Fin 3)
    (j : Fin (cells (depth + 1) target).length) (leaf : Fin input.partition.leaves.length)
    (faces : Fin count → CoordinateTriangle) (hemisphere : Rational)
    (selected : Fin count → TriangleSlot rows) (omitted : List (TriangleSlot rows))
    (inventory : List.Perm (leafSlots rows axis leaf) (List.ofFn selected ++ omitted))
    (reads : ∀ i, triangleAt rows (selected i) = faces i)
    (sameHemisphere : ∀ i, (rows.get (selected i).1).source.projectedHemisphere = hemisphere)
    (zero : ∀ slot ∈ omitted, cellArea ((cells (depth + 1) target).get j) (triangleAt rows slot) = 0) :
    bank.signedLeafMass axis j leaf =
      (sumFin fun i => cellArea ((cells (depth + 1) target).get j) (faces i)) * hemisphere := by
  let box := (cells (depth + 1) target).get j
  let value (slot : TriangleSlot rows) :=
    cellArea box (triangleAt rows slot) * (rows.get slot.1).source.projectedHemisphere
  have removed : (omitted.map value).sum = 0 := by
    refine (Rat.Linear.sum_congr value (fun _ => 0) omitted ?_).trans (Rat.Linear.sum_zero omitted)
    intro slot member
    change cellArea box (triangleAt rows slot) * _ = 0
    rw [zero slot member, Fraction.Field.zero_mul_direct]
  rw [bank.signedLeafMass_eq_sum_slots]
  change (sumFin fun i : Fin (leafSlots rows axis leaf).length => value ((leafSlots rows axis leaf)[i.val]'i.isLt)) = _
  rw [← coordinateSum_map_eq_sumFin, coordinateSum_eq_sum, Rat.Linear.sum_permutation value inventory,
    Map.map_append, Fold.sum_append Fraction.Field.zero_add Fraction.Field.add_assoc, removed, _root_.add_zero,
    ← coordinateSum_eq_sum,
    coordinateSum_map_ofFn]
  exact (sumFin_congr (fun i => by
    change cellArea box (triangleAt rows (selected i)) * (rows.get (selected i).1).source.projectedHemisphere =
      cellArea box (faces i) * hemisphere
    rw [reads i, sameHemisphere i])).trans (sumFin_mul_right _ _)

/-- An exact checked projected fan pays the signed leaf mass in the original target atom.

The fan may retain a suffix of the original radial rows. Other atlas slots
are accounted for by the displayed original inventory and zero clip test.
The sign is the original projected triangle orientation multiplied by the
actual outward hemisphere shared by the selected original source slots.
-/
public theorem signedLeafMass_eq_fan (bank : AtlasClipping rows target depth) (axis : Fin 3)
    (j : Fin (cells (depth + 1) target).length) (leaf : Fin input.partition.leaves.length)
    {face : Fin prepared.flat.faceCount} {rowSkip : Nat}
    (fan : ProjectedFanBank (original.faces.get face).2 cornerDepth rowSkip)
    (incidence : fan.Incidence) (reverse : Bool) (hemisphere : Rational)
    (selected : Fin (((original.faces.get face).2.cells.length - rowSkip) *
      (original.faces.get face).2.cells.length * 4) → TriangleSlot rows)
    (omitted : List (TriangleSlot rows))
    (inventory : List.Perm (leafSlots rows axis leaf) (List.ofFn selected ++ omitted))
    (reads : ∀ i, triangleAt rows (selected i) = fan.triangle i)
    (sameHemisphere : ∀ i, (rows.get (selected i).1).source.projectedHemisphere = hemisphere)
    (zero : ∀ slot ∈ omitted, cellArea ((cells (depth + 1) target).get j) (triangleAt rows slot) = 0)
    (proper : ((cells (depth + 1) target).get j).Proper)
    (cover : RectangleCover.Scans fan.triangle ((cells (depth + 1) target).get j))
    (covered : ∀ half child, ((cover half).placements.get child).Complete)
    (positive : ∀ i, let tri := orientedFaces fan.triangle reverse i
      0 < coordinateTriangleArea tri.first tri.second tri.third)
    (separated : ∀ i k, ∀ inside : FaceInterior (orientedFaces fan.triangle reverse i),
      FaceContains (orientedFaces fan.triangle reverse k) inside.point → i = k)
    (distant : ∀ edge ∈ incidence.outer, ∀ p : Canonical,
      DiagonalCrossing.SegmentPosition p (sourceCoordinates (List.ofFn fan.triangle) edge.val).1
        (sourceCoordinates (List.ofFn fan.triangle) edge.val).2 → ¬ ((cells (depth + 1) target).get j).Contains p) :
    bank.signedLeafMass axis j leaf = ((if reverse then -1 else 1) * hemisphere) *
      boxContent ((cells (depth + 1) target).get j) := by
  let box := (cells (depth + 1) target).get j
  rw [bank.signedLeafMass_eq_selected axis j leaf fan.triangle hemisphere selected omitted inventory reads
    sameHemisphere zero, signed_cellArea_sum box proper fan.triangle reverse cover covered positive separated
    incidence.outer incidence.seams incidence.outerDistinct incidence.pairedDistinct incidence.separated
    incidence.exhaustive distant]
  ring1

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CurvatureReading.AtlasClipping
