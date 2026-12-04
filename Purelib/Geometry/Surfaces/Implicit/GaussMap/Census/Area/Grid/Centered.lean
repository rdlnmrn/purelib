module

public import Purelib.Geometry.Surfaces.Implicit.GaussMap.Census.Area.Grid.Inspection
public import Purelib.Geometry.Surfaces.Implicit.PolynomialSystem.Contraction.Center
import Purelib.Geometry.Rational.Box.Neighborhood

/-! # Propose the inverse atlas from the original rational rectangle and leaf midpoints -/

namespace Purelib.Geometry.Surfaces.Implicit.GaussMap.Census.Named.AtlasGrid

open PolynomialSystem.Contraction (CenterProposal)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational renaming Box → RayBox
open Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions (cells)
open Purelib.Geometry.Space (Box)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (LinkOrder)

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {ambient : Box}

/-- Select the nominal ray from the exact midpoint of the original target occurrence. -/
public def midpointRay (target : RayBox) (depth : Nat)
    (index : Fin (cells (depth + 1) target).length) : Point Rational :=
  let point := ((cells (depth + 1) target).get index).midpoint
  ⟨point.re, point.im⟩

/-- Keep the exact midpoint proposal on each original axis, rectangle and ambient leaf. -/
public abbrev MidpointProposals (equation : Sparse Rational 3) (partition : ambient.Partition)
    (target : RayBox) (depth : Nat) :=
  DependentVector fun axis : Fin 3 =>
    DependentVector fun index : Fin (cells (depth + 1) target).length =>
      DependentVector fun leaf : Fin partition.leaves.length =>
        let rotated := chartPartition axis partition
        CenterProposal (NormalEquations.build (chartEquation axis equation) (midpointRay target depth index)).rows
          (rotated.partition.leaves.get (rotated.leaf leaf))

set_option genInjectivity false in
/-- An inverse atlas attempt using only the original geometry and a finite midpoint recipe.

The attempt keeps both original midpoint obstructions and the census,
height, continuation and anchor outcomes reached by the ordinary atlas
checker on those same proposals.
-/
public structure MidpointInspection (equation : Sparse Rational 3) (partition : ambient.Partition)
    (orders : VectorData (LinkOrder owner) vertexCount) (points : Fin vertexCount → Vector3 Rational)
    (depth : Nat) (target : RayBox) (request : Rational) (matchHeightIndex : Bool := false) where
  /-- The actual original midpoint proposals indexed by the unchanged ambient occurrences. -/
  proposals : MidpointProposals equation partition target depth
  /-- The existing three-axis inspection of those same proposals. -/
  inspected : Inspection equation partition orders points depth target
  /-- Every census and continuation used the original retained midpoint proposal. -/
  inspected_eq : inspected = inspect equation partition orders points depth target (fun _ => midpointRay target depth)
    (fun _ _ => request) (fun axis index leaf => (((proposals.get axis).get index).get leaf).attempt?) matchHeightIndex

/-- Build a finite candidate inverse atlas using only original geometric and numerical inputs.

The optional height mode matches original vertices by their exact local
index and strict named-leaf ownership. The default searches for exact
mesh representatives of the original zeros.
-/
public def inspectMidpoint (equation : Sparse Rational 3) (partition : ambient.Partition)
    (orders : VectorData (LinkOrder owner) vertexCount) (points : Fin vertexCount → Vector3 Rational)
    (depth : Nat) (target : RayBox) (request : Rational) (matchHeightIndex : Bool := false) :
    MidpointInspection equation partition orders points depth target request matchHeightIndex :=
  let proposals : MidpointProposals equation partition target depth :=
    DependentVector.ofFn fun axis =>
      let rotated := chartPartition axis partition
      let charted := chartEquation axis equation
      DependentVector.ofFn fun index =>
        let system := (NormalEquations.build charted (midpointRay target depth index)).rows
        DependentVector.ofFn fun leaf => CenterProposal.build system (rotated.partition.leaves.get (rotated.leaf leaf))
  ⟨proposals, inspect equation partition orders points depth target (fun _ => midpointRay target depth)
    (fun _ _ => request) (fun axis index leaf => (((proposals.get axis).get index).get leaf).attempt?)
    matchHeightIndex, rfl⟩

end Purelib.Geometry.Surfaces.Implicit.GaussMap.Census.Named.AtlasGrid
