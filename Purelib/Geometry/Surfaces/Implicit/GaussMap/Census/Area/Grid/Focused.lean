module

public import Purelib.Geometry.Surfaces.Implicit.GaussMap.Census.Area.Grid.Centered
public import Purelib.Geometry.Surfaces.Implicit.GaussMap.Census.Height.Direction
public import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions.Focused
import Purelib.Geometry.Rational.Box.Basic

/-! # Check one exact deep inverse atlas occurrence without materializing its level -/

namespace Purelib.Geometry.Surfaces.Implicit.GaussMap.Census.Named.AtlasGrid

open PolynomialSystem.Contraction (CenterProposal)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational renaming Box → RayBox
open Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions (Focused)
open Purelib.Geometry.Space (Box)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (LinkOrder)

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {ambient : Box}

/-- The actual midpoint proposals for a single direction in one original cyclic chart. -/
public abbrev FocusedProposals (equation : Sparse Rational 3) (partition : ambient.Partition)
    (axis : Fin 3) (ray : Point Rational) :=
  DependentVector fun index : Fin partition.leaves.length =>
    let rotated := chartPartition axis partition
    CenterProposal (NormalEquations.build (chartEquation axis equation) ray).rows
      (rotated.partition.leaves.get (rotated.leaf index))

set_option genInjectivity false in
/-- A checked direction on one retained target rectangle, with its original indexed midpoint proposals. -/
public structure FocusedRayInspection (equation : Sparse Rational 3) (partition : ambient.Partition)
    (orders : VectorData (LinkOrder owner) vertexCount) (points : Fin vertexCount → Vector3 Rational)
    (cell : RayBox) (axis : Fin 3) (ray : Point Rational) (request : Rational)
    (matchHeightIndex checkIndependentCount : Bool) where
  /-- The same original ambient leaf order supplies every exact midpoint proposal. -/
  proposals : FocusedProposals equation partition axis ray
  /-- The ordinary checked inverse result for this exact ray and cell. -/
  inspected : GridCell.Inspection (chartEquation axis equation) (chartPartition axis partition).partition
    orders (fun vertex => chartPoint axis (points vertex)) cell
  /-- The original cell checker read these same retained proposals at this direction. -/
  inspected_eq :
    let rotated := chartPartition axis partition
    inspected = GridCell.inspect (chartEquation axis equation) rotated.partition
      orders (fun vertex => chartPoint axis (points vertex)) cell ray request
      (fun index => rotated.leaf_originalLeaf index ▸ (proposals.get (rotated.originalLeaf index)).attempt?)
      matchHeightIndex checkIndependentCount

/-- Run the original finite inverse check on a retained cell at one supplied chart direction. -/
private def inspectCellRay (equation : Sparse Rational 3) (partition : ambient.Partition)
    (orders : VectorData (LinkOrder owner) vertexCount) (points : Fin vertexCount → Vector3 Rational)
    (cell : RayBox) (axis : Fin 3) (ray : Point Rational) (request : Rational)
    (matchHeightIndex checkIndependentCount : Bool) :
    FocusedRayInspection equation partition orders points cell axis ray request
      matchHeightIndex checkIndependentCount :=
  let rotated := chartPartition axis partition
  let charted := chartEquation axis equation
  let system := NormalEquations.build charted ray
  let proposals : FocusedProposals equation partition axis ray :=
    DependentVector.ofFn fun leaf => CenterProposal.build system.rows
      (rotated.partition.leaves.get (rotated.leaf leaf))
  let observed := GridCell.inspect charted rotated.partition orders
    (fun vertex => chartPoint axis (points vertex)) cell ray request
    (fun index => rotated.leaf_originalLeaf index ▸ (proposals.get (rotated.originalLeaf index)).attempt?)
    matchHeightIndex checkIndependentCount
  ⟨proposals, observed, rfl⟩

/-- The original finite cell inspection reports a tie of two original physical height occurrences. -/
@[expose] public def hasHeightTie {equation : Sparse Rational 3} {partition : ambient.Partition}
    {orders : VectorData (LinkOrder owner) vertexCount} {points : Fin vertexCount → Vector3 Rational}
    {cell : RayBox} (original : GridCell.Inspection equation partition orders points cell) : Prop :=
  match original.outcome with
  | .height _ (.tied _ _ _ _) _ => True
  | _ => False

/-- Detect an original height tie by the checked cell's retained constructor. -/
private def hasHeightTieDecidable {equation : Sparse Rational 3} {partition : ambient.Partition}
    {orders : VectorData (LinkOrder owner) vertexCount} {points : Fin vertexCount → Vector3 Rational}
    {cell : RayBox} (original : GridCell.Inspection equation partition orders points cell) :
    Decidable (hasHeightTie original) := by
  unfold hasHeightTie
  split <;> infer_instance

set_option genInjectivity false in
/-- The exact same-cell follow-up to an original cell's physical height tie. -/
public inductive FocusedHeightRetry (equation : Sparse Rational 3) (partition : ambient.Partition)
    (orders : VectorData (LinkOrder owner) vertexCount) (points : Fin vertexCount → Vector3 Rational)
    (cell : RayBox) (axis : Fin 3) (request : Rational) (matchHeightIndex checkIndependentCount : Bool)
    (original : GridCell.Inspection (chartEquation axis equation) (chartPartition axis partition).partition
      orders (fun vertex => chartPoint axis (points vertex)) cell) where
  /-- The original check reported a result other than a physical height tie. -/
  | kept (untied : ¬ hasHeightTie original)
  /-- The actual tied cell does not have a strictly interior direction. -/
  | degenerate (tied : hasHeightTie original) (failed : ¬ cell.Proper)
  /-- The actual tied cell's original sample bank contains identical physical points at distinct indices. -/
  | coincident (tied : hasHeightTie original) (first last : Fin vertexCount) (different : first ≠ last)
      (equal : chartPoint axis (points first) = chartPoint axis (points last))
  /-- A verified interior ray was checked using the same original cell and the same request. -/
  | checked (tied : hasHeightTie original)
      (selected : HeightDirection.Selected cell (fun vertex => chartPoint axis (points vertex)))
      (alternate : FocusedRayInspection equation partition orders points cell axis selected.ray request
        matchHeightIndex checkIndependentCount)

/-- Try the original cell at a strictly interior direction only after its exact height-tie outcome. -/
private def retryHeight (equation : Sparse Rational 3) (partition : ambient.Partition)
    (orders : VectorData (LinkOrder owner) vertexCount) (points : Fin vertexCount → Vector3 Rational)
    (cell : RayBox) (axis : Fin 3) (request : Rational) (matchHeightIndex checkIndependentCount : Bool)
    (original : GridCell.Inspection (chartEquation axis equation) (chartPartition axis partition).partition
      orders (fun vertex => chartPoint axis (points vertex)) cell) :
    FocusedHeightRetry equation partition orders points cell axis request
      matchHeightIndex checkIndependentCount original :=
  letI := hasHeightTieDecidable original
  if tied : hasHeightTie original then
    match HeightDirection.inspect cell (fun vertex => chartPoint axis (points vertex)) with
    | .degenerate failed => .degenerate tied failed
    | .coincident first last different equal => .coincident tied first last different equal
    | .separated selected =>
      .checked tied selected
        (inspectCellRay equation partition orders points cell axis selected.ray request
          matchHeightIndex checkIndependentCount)
  else .kept tied

set_option genInjectivity false in
/-- Check the exact deep target cell containing one original chart direction.

The cell keeps its original dyadic ordinal and rectangle. Every proposal
refers to its exact original ambient leaf, and the result keeps all
ordinary census, physical height, neighborhood and anchor outcomes.
-/
public structure FocusedInspection (equation : Sparse Rational 3) (partition : ambient.Partition)
    (orders : VectorData (LinkOrder owner) vertexCount) (points : Fin vertexCount → Vector3 Rational)
    (target : RayBox) (axis : Fin 3) (ray : Point Rational) (depth : Nat)
    (request : Rational) (matchHeightIndex checkIndependentCount : Bool) where
  /-- The single exact original dyadic rectangle containing the submitted direction. -/
  targetCell : Focused target ⟨ray.x, ray.y⟩ depth
  /-- The actual proposals and singularity diagnostics at the original ambient-leaf indices. -/
  proposals : FocusedProposals equation partition axis ray
  /-- The ordinary inverse inspection for the one retained cell. -/
  inspected : GridCell.Inspection (chartEquation axis equation) (chartPartition axis partition).partition
    orders (fun vertex => chartPoint axis (points vertex)) targetCell.box
  /-- The actual check used these same retained midpoint proposals. -/
  inspected_eq :
    let rotated := chartPartition axis partition
    inspected = GridCell.inspect (chartEquation axis equation) rotated.partition
      orders (fun vertex => chartPoint axis (points vertex)) targetCell.box ray request
      (fun index => rotated.leaf_originalLeaf index ▸ (proposals.get (rotated.originalLeaf index)).attempt?)
      matchHeightIndex checkIndependentCount
  /-- The original cell's complete conditional retry, preserving its exact target rectangle. -/
  retry : FocusedHeightRetry equation partition orders points targetCell.box axis request
    matchHeightIndex checkIndependentCount inspected

/-- Select the accepted inverse result at its unchanged original target rectangle. -/
public def FocusedInspection.entry {equation : Sparse Rational 3} {partition : ambient.Partition}
    {orders : VectorData (LinkOrder owner) vertexCount} {points : Fin vertexCount → Vector3 Rational}
    {target : RayBox} {axis : Fin 3} {ray : Point Rational} {depth : Nat} {request : Rational}
    {matchHeightIndex checkIndependentCount : Bool}
    (saved : FocusedInspection equation partition orders points target axis ray depth request
      matchHeightIndex checkIndependentCount) :
    Option (GridCell (chartEquation axis equation) (chartPartition axis partition).partition
      orders (fun vertex => chartPoint axis (points vertex)) saved.targetCell.box) :=
  match saved.retry with
  | .checked _ _ alternate => alternate.inspected.entry
  | _ => saved.inspected.entry

set_option genInjectivity false in
/-- A focused probe either retains the original outside direction or the exact cell inspection. -/
public inductive FocusedOutcome (equation : Sparse Rational 3) (partition : ambient.Partition)
    (orders : VectorData (LinkOrder owner) vertexCount) (points : Fin vertexCount → Vector3 Rational)
    (target : RayBox) (axis : Fin 3) (ray : Point Rational) (depth : Nat)
    (request : Rational) (matchHeightIndex checkIndependentCount : Bool) where
  /-- The submitted direction lies outside the original chart target. -/
  | outside (failed : ¬ target.Contains ⟨ray.x, ray.y⟩)
  /-- One actual original occurrence was prepared and inspected. -/
  | inspected (saved : FocusedInspection equation partition orders points target axis ray depth request
      matchHeightIndex checkIndependentCount)

/-- Inspect one focused dyadic occurrence using only its original path and original ambient leaf proposals. -/
public def inspectFocused (equation : Sparse Rational 3) (partition : ambient.Partition)
    (orders : VectorData (LinkOrder owner) vertexCount) (points : Fin vertexCount → Vector3 Rational)
    (target : RayBox) (axis : Fin 3) (ray : Point Rational) (depth : Nat) (request : Rational)
    (matchHeightIndex : Bool := false) (checkIndependentCount : Bool := false) :
    FocusedOutcome equation partition orders points target axis ray depth request
      matchHeightIndex checkIndependentCount :=
  letI := RayBox.containsDecidable target ⟨ray.x, ray.y⟩
  if inside : target.Contains ⟨ray.x, ray.y⟩ then
    let chosen := Focused.build ⟨ray.x, ray.y⟩ depth target inside
    let original := inspectCellRay equation partition orders points chosen.box axis ray request
      matchHeightIndex checkIndependentCount
    let retry := retryHeight equation partition orders points chosen.box axis request
      matchHeightIndex checkIndependentCount original.inspected
    .inspected ⟨chosen, original.proposals, original.inspected, original.inspected_eq, retry⟩
  else .outside inside

end Purelib.Geometry.Surfaces.Implicit.GaussMap.Census.Named.AtlasGrid
