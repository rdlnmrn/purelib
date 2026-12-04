module

public import Purelib.Geometry.Surfaces.Implicit.GaussMap.Census.Area.Grid.Atlas
public import Purelib.Geometry.Surfaces.Implicit.GaussMap.Census.Area.Inspection
import Purelib.Geometry.Rational.Box.Refinement

/-! # Check the named inverse census on every original target rectangle -/

namespace Purelib.Geometry.Surfaces.Implicit.GaussMap.Census.Named

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions (cells)
open Purelib.Geometry.Rational renaming Box → RayBox
open Purelib.Geometry.Space (Box)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (LinkOrder)
open PolynomialSystem.Contraction (Attempt)

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
variable {equation : Sparse Rational 3} {ambient : Box} {partition : ambient.Partition}
variable {orders : VectorData (LinkOrder owner) vertexCount} {points : Fin vertexCount → Vector3 Rational}
variable {depth : Nat} {target cell : RayBox}

namespace GridCell

set_option genInjectivity false in
/-- The outcome of checking one original rectangle with its submitted ray and inverse request.

A failure identifies the first obstructed stage. Stages with unresolved
leaf or anchor readings retain their full original occurrence tables.
-/
public inductive Outcome (equation : Sparse Rational 3) (partition : ambient.Partition)
    (orders : VectorData (LinkOrder owner) vertexCount) (points : Fin vertexCount → Vector3 Rational)
    (cell : RayBox) (ray : Point Rational) (request : Rational) where
  /-- The submitted inverse tolerance was not strictly positive. -/
  | request (nonpositive : ¬ 0 < request)
  /-- The original leaf scan could not resolve at least one original occurrence. -/
  | census (scan : NamedScan (NormalEquations.build equation ray) partition)
      (index : Fin partition.leaves.length) (failed : ¬ (scan.get index).Resolved)
  /-- The physical height check reported an obstruction on the original mesh. -/
  | height (census : Named (NormalEquations.build equation ray) partition)
      (inspection : HeightInspection census orders points)
      (failed : ∀ receipt, inspection ≠ .checked receipt)
  /-- The checked census count and independently counted Euler characteristic differ. -/
  | countMismatch (census : Named (NormalEquations.build equation ray) partition)
      (inspection : HeightInspection census orders points)
      (failed : ∀ receipt, inspection ≠ .checked receipt)
      (signed euler : Int) (signed_eq : signed = census.signedCount true + census.signedCount false)
      (euler_eq : euler = owner.eulerCharacteristic) (different : signed ≠ euler)
  /-- The continuation's certified neighborhood did not contain the whole rectangle. -/
  | neighborhood (census : Named (NormalEquations.build equation ray) partition)
      (count : CountEvidence census orders points) (continued : Continuation census)
      (failed : ¬ cell.Refines continued.target)
  /-- At least one original inverse triangle failed its anchor or bounded correction checks. -/
  | anchors (census : Named (NormalEquations.build equation ray) partition)
      (count : CountEvidence census orders points) (continued : Continuation census)
      (fits : cell.Refines continued.target) (observed : CellBank.Inspections continued cell request)
      (index : Fin partition.leaves.length) (failed : ¬ (observed.get index).Accepted)
  /-- The cell retains its checked signed count and both inverse anchors on every name. -/
  | ready (census : Named (NormalEquations.build equation ray) partition)
      (count : CountEvidence census orders points) (continued : Continuation census)
      (positive : 0 < request) (bank : CellBank continued cell request)

set_option genInjectivity false in
/-- One retained target rectangle attempt with its exact ray, tolerance, and checked result. -/
public structure Inspection (equation : Sparse Rational 3) (partition : ambient.Partition)
    (orders : VectorData (LinkOrder owner) vertexCount) (points : Fin vertexCount → Vector3 Rational)
    (cell : RayBox) where
  /-- The actual submitted projective ray. -/
  ray : Point Rational
  /-- The actual submitted inverse tolerance. -/
  request : Rational
  /-- The finite result at that same ray and tolerance. -/
  outcome : Outcome equation partition orders points cell ray request

/-- Read an accepted inverse cell without redoing its census, count, or anchor checks. -/
public def Inspection.entry (inspection : Inspection equation partition orders points cell) :
    Option (GridCell equation partition orders points cell) :=
  match inspection.outcome with
  | .ready census count continued positive bank =>
    some ⟨inspection.ray, census, continued, inspection.request, positive, bank, count⟩
  | _ => none

/-- Check the original inverse neighborhood and anchors using the retained count evidence. -/
private def finish {ray : Point Rational} {request : Rational}
    (census : Named (NormalEquations.build equation ray) partition)
    (count : CountEvidence census orders points) (cell : RayBox) (positive : 0 < request)
    (bounded : Option Nat := none) :
    Outcome equation partition orders points cell ray request :=
  let continued := Continuation.prepare census
  letI := RayBox.refinesDecidable cell continued.target
  if fits : cell.Refines continued.target then
    match CellBank.inspect continued cell fits request bounded with
    | .ready bank => .ready census count continued positive bank
    | .unresolved observed index failed => .anchors census count continued fits observed index failed
  else .neighborhood census count continued fits

/-- Optionally compare the exact original signed and Euler counts after a physical assignment fails. -/
private def afterFailedAssignment {ray : Point Rational} {request : Rational}
    (census : Named (NormalEquations.build equation ray) partition)
    (inspection : HeightInspection census orders points) (failed : ∀ receipt, inspection ≠ .checked receipt)
    (cell : RayBox) (positive : 0 < request) (checkIndependentCount : Bool) :
    Outcome equation partition orders points cell ray request :=
  if checkIndependentCount then
    let signed := census.signedCount true + census.signedCount false
    let euler := owner.eulerCharacteristic
    if agrees : signed = euler then
      finish census (.independent inspection failed agrees) cell positive (some 8)
    else .countMismatch census inspection failed signed euler rfl rfl agrees
  else .height census inspection failed

/-- Check the submitted ray and inverse request on this original rectangle.

All proposals face the exact census checks. The physical check can match
named leaves by the exact physical index of an original interior vertex.
An optional integer comparison can pay an exhausted physical assignment
when both exact counts agree. This route checks up to eight actual
corrections at each original vertex, retaining the original samples when
that budget is exhausted. Every accepted cell checks both original inverse
triangles on every retained name.
-/
public def inspect (equation : Sparse Rational 3) (partition : ambient.Partition)
    (orders : VectorData (LinkOrder owner) vertexCount) (points : Fin vertexCount → Vector3 Rational)
    (cell : RayBox) (ray : Point Rational) (request : Rational)
    (proposals : ∀ index : Fin partition.leaves.length,
      Option (Attempt (NormalEquations.build equation ray).rows (partition.leaves.get index)))
    (matchHeightIndex : Bool := false) (checkIndependentCount : Bool := false) :
    Inspection equation partition orders points cell := by
  refine ⟨ray, request, ?_⟩
  if positive : 0 < request then
    let scan := NamedScan.inspect (NormalEquations.build equation ray) partition proposals
    match scan.inspectHeight orders points matchHeightIndex with
    | .unresolved index failed => exact .census scan index failed
    | .inspected resolved inspection =>
      let census := (⟨scan, resolved⟩ : Named (NormalEquations.build equation ray) partition)
      match inspection with
      | .openLink vertex failed =>
        exact .height census (.openLink vertex failed) (fun _ impossible => nomatch impossible)
      | .tied first last different equal =>
        exact .height census (.tied first last different equal) (fun _ impossible => nomatch impossible)
      | .leaf leaves index failed =>
        have rejected (receipt : HeightReceipt census orders points) :
            HeightInspection.leaf leaves index failed ≠ .checked receipt := by
          intro impossible
          cases impossible
        exact afterFailedAssignment census (.leaf leaves index failed) rejected cell positive checkIndependentCount
      | .vertex leaves checked vertices vertex failed =>
        have rejected (receipt : HeightReceipt census orders points) :
            HeightInspection.vertex leaves checked vertices vertex failed ≠ .checked receipt := by
          intro impossible
          cases impossible
        exact afterFailedAssignment census (.vertex leaves checked vertices vertex failed) rejected
          cell positive checkIndependentCount
      | .checked height =>
        exact finish census (.physical height) cell positive
  else exact .request positive

end GridCell

namespace DyadicGrid

/-- The retained finite checks in the exact original dyadic rectangle order. -/
public abbrev Inspection (equation : Sparse Rational 3) (partition : ambient.Partition)
    (orders : VectorData (LinkOrder owner) vertexCount) (points : Fin vertexCount → Vector3 Rational)
    (depth : Nat) (target : RayBox) :=
  DependentVector fun index : Fin (cells depth target).length =>
    GridCell.Inspection equation partition orders points ((cells depth target).get index)

/-- Inspect every occurrence of the supplied dyadic subdivision using its indexed ray and proposals. -/
public def inspect (equation : Sparse Rational 3) (partition : ambient.Partition)
    (orders : VectorData (LinkOrder owner) vertexCount) (points : Fin vertexCount → Vector3 Rational)
    (depth : Nat) (target : RayBox) (ray : Fin (cells depth target).length → Point Rational)
    (request : Fin (cells depth target).length → Rational)
    (proposals : ∀ (index : Fin (cells depth target).length) (leaf : Fin partition.leaves.length),
      Option (Attempt (NormalEquations.build equation (ray index)).rows (partition.leaves.get leaf)))
    (matchHeightIndex : Bool := false) : Inspection equation partition orders points depth target :=
  let rectangles := cells depth target
  DependentVector.ofFn fun index =>
    GridCell.inspect equation partition orders points (rectangles.get index) (ray index) (request index)
      (proposals index) matchHeightIndex

/-- Project every retained outcome to the existing partial inverse grid in one traversal. -/
public def Inspection.grid (inspection : Inspection equation partition orders points depth target) :
    DyadicGrid equation partition orders points depth target :=
  inspection.map fun _ outcome _ => outcome.entry

/-- The projected grid reads exactly the accepted result from the same original rectangle. -/
public theorem Inspection.grid_get (inspection : Inspection equation partition orders points depth target)
    (index : Fin (cells depth target).length) :
    inspection.grid.get index = (inspection.get index).entry :=
  DependentVector.map_get _ _ index

end DyadicGrid

namespace AtlasGrid

/-- The retained dyadic outcomes for each exact cyclic image of the original mesh and ambient partition. -/
public abbrev Inspection (equation : Sparse Rational 3) (partition : ambient.Partition)
    (orders : VectorData (LinkOrder owner) vertexCount) (points : Fin vertexCount → Vector3 Rational)
    (depth : Nat) (target : RayBox) :=
  DependentVector fun axis : Fin 3 =>
    DyadicGrid.Inspection (chartEquation axis equation) (chartPartition axis partition).partition
      orders (fun vertex => chartPoint axis (points vertex)) (depth + 1) target

/-- Inspect all three dominant ray grids of the original mesh.

The submitted leaf proposals use original ambient indices. Each check
uses the exact rotated original equation, cut tree and physical vertex
bank for its axis, retaining the same mesh incidence and link orders.
-/
public def inspect (equation : Sparse Rational 3) (partition : ambient.Partition)
    (orders : VectorData (LinkOrder owner) vertexCount) (points : Fin vertexCount → Vector3 Rational)
    (depth : Nat) (target : RayBox)
    (ray : Fin 3 → Fin (cells (depth + 1) target).length → Point Rational)
    (request : Fin 3 → Fin (cells (depth + 1) target).length → Rational)
    (proposals : ∀ (axis : Fin 3) (index : Fin (cells (depth + 1) target).length)
      (leaf : Fin partition.leaves.length),
      let rotated := chartPartition axis partition
      Option (Attempt (NormalEquations.build (chartEquation axis equation) (ray axis index)).rows
        (rotated.partition.leaves.get (rotated.leaf leaf))))
    (matchHeightIndex : Bool := false) : Inspection equation partition orders points depth target :=
  DependentVector.ofFn fun axis =>
    let rotated := chartPartition axis partition
    DyadicGrid.inspect (chartEquation axis equation) rotated.partition orders
      (fun vertex => chartPoint axis (points vertex)) (depth + 1) target (ray axis) (request axis)
      (fun index leaf => rotated.leaf_originalLeaf leaf ▸ proposals axis index (rotated.originalLeaf leaf))
      matchHeightIndex

/-- Project all the retained attempts to the existing three-axis partial inverse grid. -/
public def Inspection.grid (inspection : Inspection equation partition orders points depth target) :
    AtlasGrid equation partition orders points depth target :=
  inspection.map fun _ outcome _ => outcome.grid

/-- The projected atlas reads the exact retained dyadic grid of its original axis. -/
public theorem Inspection.grid_get (inspection : Inspection equation partition orders points depth target)
    (axis : Fin 3) : inspection.grid.get axis = (inspection.get axis).grid :=
  DependentVector.map_get _ _ axis

end AtlasGrid

end Purelib.Geometry.Surfaces.Implicit.GaussMap.Census.Named
