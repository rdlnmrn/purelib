module

public import Purelib.Geometry.Triangles.ClippedTriangle.Fan.Overlap.Uniform
public import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Uniform.Partition
import Purelib.Algebra.FiniteSum.Rational.Squares
import Purelib.Data.List.Map
import Purelib.Data.List.Permutation

/-! # Signed fan clipping on the actual prepared dyadic rectangle order -/

namespace Purelib.Geometry.Triangles.ClippedTriangle.Fan

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr sumFin_mul_right sumFin_swap)
open Purelib.Algebra.FiniteSum.Rational.Squares (coordinateSum_map_eq_sumFin coordinateSum_eq_sum)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction renaming abs → ratAbs
open Purelib.Data.Rat.Interval (Bounds)
open Purelib.Geometry.Polygons.SignedArea
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)
open Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions (cells)
open Purelib.Integration.Partition (Interval)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

/-- The actual prepared target occurrences have the exact dyadic Cartesian cut words.

The comparison uses the uniform traversal only to prove the permutation.
The actual target indices and rectangle order remain those of the
prepared list, including repeated or degenerate rectangles.
-/
public theorem prepared_cutWords_perm (target : Box) (depth : Nat) :
    List.Perm ((cells depth target).map boxCuts)
      (gridCutWords (Interval.dyadic ⟨target.xLower, target.xUpper, target.x_valid⟩ depth)
        (Interval.dyadic ⟨target.yLower, target.yUpper, target.y_valid⟩ depth)) := by
  let dummy := fun _ : Canonical => (0 : Rational)
  have boxes := Mesh.samples_uniform_boxes_perm target depth dummy
  have words := Permutation.map boxCuts boxes
  rw [Map.map_map] at words
  exact (Permutation.symm words).trans (uniform_samples_cutWords_perm target depth dummy)

/-- The exact original source fans clipped against every retained prepared rectangle occurrence. -/
public abbrev PreparedOverlaps {Source : Type} (sources : List Source) (sourceFaces : Source → List CoordinateTriangle)
    (target : Box) (depth : Nat) :=
  Overlaps sources (cells depth target) sourceFaces id

namespace PreparedOverlaps

variable {Source : Type} {sources : List Source} {sourceFaces : Source → List CoordinateTriangle}
  {target : Box} {depth : Nat}

/-- Materialize each original source-target cut once, in the actual prepared enumeration. -/
public def build (sources : List Source) (sourceFaces : Source → List CoordinateTriangle)
    (target : Box) (depth : Nat) : PreparedOverlaps sources sourceFaces target depth :=
  Overlaps.build sources (cells depth target) sourceFaces id

/-- The signed row of actual target clips recovers the original fan's signed area.

The enclosing target box contains this fan's original vertices, while
individual target atoms can meet any portion of the fan.
-/
public theorem row_area (saved : PreparedOverlaps sources sourceFaces target depth) (i : Fin sources.length)
    (covered : ∀ face ∈ sourceFaces (sources.get i),
      target.Contains face.first ∧ target.Contains face.second ∧ target.Contains face.third) :
    sumFin (saved.weight i) = CoordinateFan.areaSum (sourceFaces (sources.get i)) := by
  let horizontal : Bounds := ⟨target.xLower, target.xUpper, target.x_valid⟩
  let vertical : Bounds := ⟨target.yLower, target.yUpper, target.y_valid⟩
  exact saved.source_area_of_perm target (Interval.dyadic_chain horizontal depth)
    (Interval.dyadic_chain vertical depth) (Interval.dyadic_ordered horizontal depth)
    (Interval.dyadic_ordered vertical depth) (prepared_cutWords_perm target depth) i covered

/-- The actual target row recovers the signed area selected by the parent rectangle.

The original source fan may cross the outer rectangle boundary. The
stored atom entries are unchanged individual clips of the original fan.
-/
public theorem row_clipped_area (saved : PreparedOverlaps sources sourceFaces target depth)
    (i : Fin sources.length) :
    sumFin (saved.weight i) =
      CoordinateFan.areaSum (continueCuts (boxCuts target) (sourceFaces (sources.get i))) := by
  let boxes := cells depth target
  let read := fun box =>
    CoordinateFan.areaSum (continueCuts (boxCuts box) (sourceFaces (sources.get i)))
  let horizontal : Bounds := ⟨target.xLower, target.xUpper, target.x_valid⟩
  let vertical : Bounds := ⟨target.yLower, target.yUpper, target.y_valid⟩
  calc
    _ = sumFin (fun j : Fin boxes.length => read (boxes.get j)) := sumFin_congr (saved.weight_original i)
    _ = (boxes.map read).sum := (coordinateSum_map_eq_sumFin boxes read).symm.trans (coordinateSum_eq_sum _)
    _ = _ := overlap_clipped_area_of_perm boxes id target (Interval.dyadic_chain horizontal depth)
      (Interval.dyadic_chain vertical depth) (Interval.dyadic_ordered horizontal depth)
      (Interval.dyadic_ordered vertical depth) (prepared_cutWords_perm target depth) _

/-- The sum of exact cached absolute clip masses recovers the root-selected absolute fan mass. -/
public theorem row_absoluteMass_eq (saved : PreparedOverlaps sources sourceFaces target depth)
    (i : Fin sources.length) :
    sumFin (saved.absoluteMass i) =
      absoluteAreaSum (continueCuts (boxCuts target) (sourceFaces (sources.get i))) := by
  let boxes := cells depth target
  let read := fun box => absoluteAreaSum (continueCuts (boxCuts box) (sourceFaces (sources.get i)))
  let horizontal : Bounds := ⟨target.xLower, target.xUpper, target.x_valid⟩
  let vertical : Bounds := ⟨target.yLower, target.yUpper, target.y_valid⟩
  calc
    _ = sumFin (fun j : Fin boxes.length => read (boxes.get j)) :=
      sumFin_congr (fun j => (saved.absoluteMass_original i j).trans
        (absoluteAreaSum_cells (boxes.get j) (sourceFaces (sources.get i))).symm)
    _ = (boxes.map read).sum := (coordinateSum_map_eq_sumFin boxes read).symm.trans (coordinateSum_eq_sum _)
    _ = _ := overlap_clipped_absoluteMass_eq_of_perm boxes id target (Interval.dyadic_chain horizontal depth)
      (Interval.dyadic_chain vertical depth) (Interval.dyadic_ordered horizontal depth)
      (Interval.dyadic_ordered vertical depth) (prepared_cutWords_perm target depth) _

/-- The absolute mass of an actual clipped row is at most the original fan's absolute occurrence mass. -/
public theorem row_clipped_mass_le (saved : PreparedOverlaps sources sourceFaces target depth)
    (i : Fin sources.length) :
    sumFin (fun j => ratAbs (saved.weight i j)) ≤ absoluteAreaSum (sourceFaces (sources.get i)) := by
  let boxes := cells depth target
  let read := fun box => ratAbs
    (CoordinateFan.areaSum (continueCuts (boxCuts box) (sourceFaces (sources.get i))))
  let horizontal : Bounds := ⟨target.xLower, target.xUpper, target.x_valid⟩
  let vertical : Bounds := ⟨target.yLower, target.yUpper, target.y_valid⟩
  calc
    _ = sumFin (fun j : Fin boxes.length => read (boxes.get j)) :=
      sumFin_congr (fun j => congrArg ratAbs (saved.weight_original i j))
    _ = (boxes.map read).sum := (coordinateSum_map_eq_sumFin boxes read).symm.trans (coordinateSum_eq_sum _)
    _ ≤ _ := overlap_clipped_mass_le_of_perm boxes id target (Interval.dyadic_chain horizontal depth)
      (Interval.dyadic_chain vertical depth) (Interval.dyadic_ordered horizontal depth)
      (Interval.dyadic_ordered vertical depth) (prepared_cutWords_perm target depth) _

/-- A covered fan has the same absolute clipped row mass bound. -/
public theorem row_mass_le (saved : PreparedOverlaps sources sourceFaces target depth) (i : Fin sources.length)
    (_covered : ∀ face ∈ sourceFaces (sources.get i),
      target.Contains face.first ∧ target.Contains face.second ∧ target.Contains face.third) :
    sumFin (fun j => ratAbs (saved.weight i j)) ≤ absoluteAreaSum (sourceFaces (sources.get i)) :=
  saved.row_clipped_mass_le i

/-- Read the signed original source coefficient fold at this exact target atom. -/
public def weightedAtom (saved : PreparedOverlaps sources sourceFaces target depth)
    (coefficient : Fin sources.length → Rational) (j : Fin (cells depth target).length) : Rational :=
  sumFin fun i => saved.weight i j * coefficient i

/-- Regrouping the actual target atoms preserves the signed source-weighted area fold. -/
public theorem sum_weightedAtoms (saved : PreparedOverlaps sources sourceFaces target depth)
    (coefficient : Fin sources.length → Rational)
    (covered : ∀ i : Fin sources.length, ∀ face ∈ sourceFaces (sources.get i),
      target.Contains face.first ∧ target.Contains face.second ∧ target.Contains face.third) :
    sumFin (saved.weightedAtom coefficient) =
      sumFin (fun i => CoordinateFan.areaSum (sourceFaces (sources.get i)) * coefficient i) := by
  unfold weightedAtom
  rw [sumFin_swap]
  apply sumFin_congr
  intro i
  rw [sumFin_mul_right, saved.row_area i (covered i)]

end PreparedOverlaps
end Purelib.Geometry.Triangles.ClippedTriangle.Fan
