module

public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.Interpolant.Homotopy.Mesh

/-! # Read a successful original phase mesh without rebuilding it -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionVolume.Homotopy.Samples.AtTime

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Box.Partition (CommonRefinement)
open Purelib.Polynomial.Multivariate (Sparse)

variable {box : Box} {first last : box.Partition} {equation : Sparse Rational 3}
  {source : SectionVolume equation first} {target : SectionVolume equation last}
  {shared : CommonRefinement first last} {saved : Samples source target shared}
  {time : Rational} {sample : AtTime saved time} {proper : box.Proper}

set_option genInjectivity false in
/-- A successful read of the same retained original phase-mesh attempt. -/
public structure RetainedMesh (attempt : MeshCheck sample proper) where
  /-- Every actual original vertex of this phase has nonzero level. -/
  nonzero : ∀ vertex, sample.values.get vertex ≠ 0
  /-- The previously prepared original tetrahedral inventory. -/
  inventory : sample.Inventory
  /-- This is the actual endpoint sample's original prepared bank. -/
  built : inventory = sample.inventory proper nonzero
  /-- The same exact saved original flattened face table. -/
  flat : SectionInventory.Flattened inventory
  /-- The same ready closed and oriented mesh. -/
  mesh : SectionMesh (MeshProposal.ofSource flat.source)
  /-- The successful view is read directly from the supplied original attempt. -/
  original : attempt = .prepared nonzero inventory built flat (.ready mesh)

/-- Recover the actual successful mesh and its exact original inventory and face table. -/
public def MeshCheck.retain (attempt : MeshCheck sample proper) : Option (RetainedMesh attempt) :=
  match attempt with
  | .prepared nonzero inventory built flat (.ready mesh) =>
    some ⟨nonzero, inventory, built, flat, mesh, rfl⟩
  | _ => none

/-- Recovering the original attempt reads exactly this same retained successful phase. -/
public theorem RetainedMesh.retain_eq {attempt : MeshCheck sample proper} (phase : RetainedMesh attempt) :
    attempt.retain = some phase := by
  rcases phase with ⟨nonzero, inventory, built, flat, mesh, original⟩
  cases original
  rfl

end Purelib.Geometry.Surfaces.Implicit.SectionVolume.Homotopy.Samples.AtTime
