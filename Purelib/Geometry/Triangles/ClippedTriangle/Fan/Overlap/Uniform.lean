module

public import Purelib.Geometry.Triangles.ClippedTriangle.Fan.Overlap.Mass
public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Uniform
public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Observation
public import Purelib.Integration.Partition.Interval.Dyadic
import Purelib.Data.List.Append
import Purelib.Data.List.Flatten
import Purelib.Data.List.Map
import Purelib.Data.List.Permutation

/-! # Exact source conservation for independently observed uniform target meshes

The permutation follows the original midpoint quadrants. It groups the actual
target cut words by their coordinate intervals while retaining every occurrence
of the observation and the original indices of the stored overlap matrix.
-/

namespace Purelib.Geometry.Triangles.ClippedTriangle.Fan

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Data.Rat.Interval (Bounds)
open Data.Rat.Interval.Bisection (leftHalf rightHalf)
open Purelib.Geometry.Polygons.SignedArea
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)
open Purelib.Geometry.Rational (Box)
open Purelib.Integration.Partition (Interval)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)
open Purelib.Algebra.FiniteSum.Fin (sumFin)

/-- Separating two adjacent row blocks preserves every original cut word in the columns. -/
private theorem gridCutWords_rows (columns lower upper : List Interval) :
    List.Perm (gridCutWords columns (lower ++ upper))
      (gridCutWords columns lower ++ gridCutWords columns upper) := by
  induction columns with
  | nil => exact .nil
  | cons column remaining retained =>
      let low := lower.map (fun row => intervalCuts .x column ++ intervalCuts .y row)
      let high := upper.map (fun row => intervalCuts .x column ++ intervalCuts .y row)
      change List.Perm
        (((lower ++ upper).map (fun row => intervalCuts .x column ++ intervalCuts .y row)) ++
          gridCutWords remaining (lower ++ upper))
        ((low ++ gridCutWords remaining lower) ++ (high ++ gridCutWords remaining upper))
      rw [Map.map_append]
      have grouped := Permutation.append_left (low ++ high) retained
      have moved := Permutation.append_left low
        (Permutation.append_swap high (gridCutWords remaining lower) (gridCutWords remaining upper))
      exact grouped.trans (by simpa only [Append.append_assoc] using moved)

/-- The four actual quadrant blocks permute to the Cartesian word of the same two split axes. -/
private theorem gridCutWords_quadrants (left right lower upper : List Interval) :
    List.Perm ((gridCutWords left lower ++ gridCutWords left upper) ++
      (gridCutWords right lower ++ gridCutWords right upper))
      (gridCutWords (left ++ right) (lower ++ upper)) := by
  change List.Perm _ ((left ++ right).flatMap _)
  rw [Flatten.flatMap_append]
  exact (Permutation.symm (gridCutWords_rows left lower upper)).append
    (Permutation.symm (gridCutWords_rows right lower upper))

/-- The original independent uniform target words permute to the exact dyadic grid cut words.

The proof follows the original midpoint quadrants at every depth. Repeated
or stationary intervals retain their original multiplicities.
-/
public theorem uniform_samples_cutWords_perm (box : Box) (depth : Nat)
    (source : Canonical → Rational) :
    List.Perm (((Mesh.uniform box depth).samples source).map (fun sample => boxCuts sample.box))
      (gridCutWords (Interval.dyadic ⟨box.xLower, box.xUpper, box.x_valid⟩ depth)
        (Interval.dyadic ⟨box.yLower, box.yUpper, box.y_valid⟩ depth)) := by
  induction depth generalizing box with
  | zero =>
      change List.Perm [boxCuts box] [boxCuts box]
      exact Permutation.refl _
  | succ depth retained =>
      let x := Mesh.xMidpoint box
      let y := Mesh.yMidpoint box
      let hx := Mesh.xMidpoint_inside box
      let hy := Mesh.yMidpoint_inside box
      let left := box.verticalLeft x hx
      let right := box.verticalRight x hx
      let lowerLeft := left.horizontalLower y hy
      let upperLeft := left.horizontalUpper y hy
      let lowerRight := right.horizontalLower y hy
      let upperRight := right.horizontalUpper y hy
      let words (child : Box) := (Mesh.uniform child depth).samples source
      change List.Perm (((words lowerLeft ++ words upperLeft) ++
        (words lowerRight ++ words upperRight)).map (fun sample => boxCuts sample.box)) _
      rw [Map.map_append, Map.map_append, Map.map_append, Interval.dyadic_split, Interval.dyadic_split]
      let columns : Bounds := ⟨box.xLower, box.xUpper, box.x_valid⟩
      let rows : Bounds := ⟨box.yLower, box.yUpper, box.y_valid⟩
      have grouped := ((retained lowerLeft).append (retained upperLeft)).append
        ((retained lowerRight).append (retained upperRight))
      have quadrants := gridCutWords_quadrants (Interval.dyadic (leftHalf columns) depth)
        (Interval.dyadic (rightHalf columns) depth) (Interval.dyadic (leftHalf rows) depth)
        (Interval.dyadic (rightHalf rows) depth)
      exact grouped.trans quadrants

namespace Overlaps

variable {Source : Type} {sources : List Source} {sourceFaces : Source → List CoordinateTriangle}
  {physical : Box} {depth : Nat} {target : Canonical → Rational}
  {observed : Mesh.Observation (Mesh.uniform physical depth) target}

/-- The actual independently retained uniform target matrix row recovers its original signed source area. -/
public theorem source_area_uniform
    (overlaps : Overlaps sources observed.samples sourceFaces Mesh.Sample.box) (i : Fin sources.length)
    (covered : ∀ face ∈ sourceFaces (sources[i.val]'i.isLt),
      physical.Contains face.first ∧ physical.Contains face.second ∧ physical.Contains face.third) :
    sumFin (overlaps.weight i) = CoordinateFan.areaSum (sourceFaces (sources[i.val]'i.isLt)) := by
  let columns : Bounds := ⟨physical.xLower, physical.xUpper, physical.x_valid⟩
  let rows : Bounds := ⟨physical.yLower, physical.yUpper, physical.y_valid⟩
  have words := uniform_samples_cutWords_perm physical depth target
  rw [← observed.samples_eq] at words
  exact overlaps.source_area_of_perm physical (Interval.dyadic_chain columns depth)
    (Interval.dyadic_chain rows depth) (Interval.dyadic_ordered columns depth)
    (Interval.dyadic_ordered rows depth) words i covered

/-- The actual independently retained uniform targets conserve the signed readings of the original source fans. -/
public theorem source_reading_uniform
    (overlaps : Overlaps sources observed.samples sourceFaces Mesh.Sample.box)
    (covered : ∀ i : Fin sources.length, ∀ face ∈ sourceFaces (sources[i.val]'i.isLt),
      physical.Contains face.first ∧ physical.Contains face.second ∧ physical.Contains face.third)
    (reading : Source → Rational) :
    sumFin (fun i : Fin sources.length => sumFin (overlaps.weight i) * reading (sources[i.val]'i.isLt)) =
      sumFin (fun i : Fin sources.length =>
        CoordinateFan.areaSum (sourceFaces (sources[i.val]'i.isLt)) * reading (sources[i.val]'i.isLt)) := by
  let columns : Bounds := ⟨physical.xLower, physical.xUpper, physical.x_valid⟩
  let rows : Bounds := ⟨physical.yLower, physical.yUpper, physical.y_valid⟩
  have words := uniform_samples_cutWords_perm physical depth target
  rw [← observed.samples_eq] at words
  exact overlaps.source_reading_of_perm physical (Interval.dyadic_chain columns depth)
    (Interval.dyadic_chain rows depth) (Interval.dyadic_ordered columns depth)
    (Interval.dyadic_ordered rows depth) words covered reading

/-- The actual independently retained uniform target matrix has at most the original source fans' absolute mass. -/
public theorem source_mass_le_uniform
    (overlaps : Overlaps sources observed.samples sourceFaces Mesh.Sample.box)
    (covered : ∀ i : Fin sources.length, ∀ face ∈ sourceFaces (sources[i.val]'i.isLt),
      physical.Contains face.first ∧ physical.Contains face.second ∧ physical.Contains face.third) :
    sumFin (fun i : Fin sources.length => sumFin (fun j : Fin observed.samples.length =>
      Data.Rat.Fraction.abs (overlaps.weight i j))) ≤
      sumFin (fun i : Fin sources.length => absoluteAreaSum (sourceFaces (sources[i.val]'i.isLt))) := by
  let columns : Bounds := ⟨physical.xLower, physical.xUpper, physical.x_valid⟩
  let rows : Bounds := ⟨physical.yLower, physical.yUpper, physical.y_valid⟩
  have words := uniform_samples_cutWords_perm physical depth target
  rw [← observed.samples_eq] at words
  exact overlaps.source_mass_le_of_perm physical (Interval.dyadic_chain columns depth)
    (Interval.dyadic_chain rows depth) (Interval.dyadic_ordered columns depth)
    (Interval.dyadic_ordered rows depth) words covered

end Overlaps

end Purelib.Geometry.Triangles.ClippedTriangle.Fan
