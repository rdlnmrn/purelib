module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Transfer.RegionComparison
import Purelib.Data.Fin.Check

/-! # Checked closed comparison from retained target images -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut.TargetImages

open Purelib.Data.Fin (Check)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Surfaces.Triangulation.AffineCut (CoordinateInspection Stage)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Polygon.Stokes (Triangulation)

universe u

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {next : Prepared input equation} {proposal : MeshProposal next.flat.source}
  {vertices faces : Nat} {original : Triangulation vertices faces}
  {originalPoints : Fin vertices → Vector3 Rational} {stage : Stage original originalPoints}

set_option genInjectivity false in
/-- The actual projected face reports, including any obstruction to comparing the two closed meshes. -/
public inductive Comparison (images : TargetImages stage next) (right : SectionMesh proposal) where
  /-- The actual opposite source seam endpoints have incompatible projected coordinates. -/
  | seam (pair : Fin stage.owner.internalEdges.length) (failed : ¬ images.SeamMatches pair)
  /-- One exact source triangle image left its original target face. -/
  | face (bank : TargetBank images) (child : Fin stage.faceCount) (slot : Fin 3)
      (failed : ¬ CoordinateInspection.Located ((bank.get child).2.corners.get slot))
  /-- All original target face rows were admitted and the existing comparison was checked. -/
  | checked (bank : TargetBank images) (ready : ∀ child, bank.Located child)
      (checked : TargetBank.ComparisonOutcome bank ready right)

set_option genInjectivity false in
/-- The retained placement diagnostics and exact Euler comparison of the two closed meshes. -/
public inductive TopologyComparison (images : TargetImages stage next) (right : SectionMesh proposal) where
  /-- The actual opposite source seam endpoints have incompatible projected coordinates. -/
  | seam (pair : Fin stage.owner.internalEdges.length) (failed : ¬ images.SeamMatches pair)
  /-- One exact source triangle image left its original target face. -/
  | face (bank : TargetBank images) (child : Fin stage.faceCount) (slot : Fin 3)
      (failed : ¬ CoordinateInspection.Located ((bank.get child).2.corners.get slot))
  /-- The retained target face rows and the checked compact region and seam comparison. -/
  | checked (bank : TargetBank images) (ready : ∀ child, bank.Located child)
      (checked : TargetBank.TopologyOutcome bank ready right)

/-- Read the same checked original seam endpoints and target placement for either closed comparison. -/
private def withPlacement {Result : Type u} (images : TargetImages stage next)
    (seam : (pair : Fin stage.owner.internalEdges.length) → ¬ images.SeamMatches pair → Result)
    (face : (bank : TargetBank images) → (child : Fin stage.faceCount) → (slot : Fin 3) →
      (¬ CoordinateInspection.Located ((bank.get child).2.corners.get slot)) → Result)
    (located : (bank : TargetBank images) → (∀ child, bank.Located child) →
      (∀ pair, images.SeamMatches pair) → Result) : Result :=
  match images.verify with
  | .invalid pair failed => seam pair failed
  | .valid joined =>
    let bank := TargetBank.inspect images
    match bank.verify with
    | .rejected child slot failed => face bank child slot failed
    | .located ready => located bank ready joined

/-- Check both original seam agreement and target placement before comparing the actual closed meshes. -/
public def compare (images : TargetImages stage next) (right : SectionMesh proposal)
    (closed : stage.owner.boundary.length = 0) : Comparison images right :=
  withPlacement images Comparison.seam Comparison.face fun bank ready joined =>
    Comparison.checked bank ready (bank.compareClosedStage ready right joined closed)

/-- Compare Euler counts from the original images and retained compact region and seam certificates. -/
public def compareTopology (images : TargetImages stage next) (right : SectionMesh proposal)
    (closed : stage.owner.boundary.length = 0) : TopologyComparison images right :=
  withPlacement images TopologyComparison.seam TopologyComparison.face fun bank ready joined =>
    TopologyComparison.checked bank ready (bank.compareTopology ready right joined closed)

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut.TargetImages
