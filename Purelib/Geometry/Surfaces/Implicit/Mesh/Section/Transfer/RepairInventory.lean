module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Transfer.Repair
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Transfer.ProjectionFacet
import Purelib.Data.List.Flatten
import Purelib.Data.List.Map
import Purelib.Data.List.OfFn.Basic

/-! # Fixed original inventory for right-facet repairs -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut.RightFacetSweep

open Purelib.Data.Fin (divNat modNat)
open Purelib.Data.List
open Purelib.Data.List.OfFn
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Box.Partition (CommonRefinement)
open Purelib.Geometry.Space.Metric (Plane3)
open Purelib.Geometry.Surfaces.Triangulation
open AffineCut (Stage facetPlane)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open TransferSurvey (CutTransition ProjectionFacetFailure RightFacetFailure)

variable {box : Box} {input nextInput : SectionInput box} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {proposal : MeshProposal prepared.flat.source}
  {mesh : SectionMesh proposal} {shared : CommonRefinement input.partition nextInput.partition}
  {next : Prepared nextInput equation}
  {stage : Stage mesh.owner (AffineFaceCut.oldPosition prepared proposal)} {survey : Survey shared stage}
  {located : ∀ child, (survey.get child).Located} {direction : Fin stage.faceCount → Fin 3 → Rational}
  {checked : TransferSurvey next survey located direction}

/-- The original source face, target cell, and target facet identifying a candidate cut. -/
public abbrev Candidate (sourceFaces targets slots : Nat) := Fin sourceFaces × Fin targets × Fin slots

/-- Enumerate the original target faces and their original facet positions. -/
private def targetFacets (faceCount slots : Nat) : List (Fin faceCount × Fin slots) :=
  (List.ofFn (fun face : Fin faceCount => face)).flatMap
    (fun face => (List.ofFn (fun slot : Fin slots => slot)).map (fun slot => (face, slot)))

/-- Every original source face contributes all indexed facets of each original target cell. -/
public def candidateSources (sourceFaces targets slots : Nat) : List (Candidate sourceFaces targets slots) :=
  (List.ofFn (fun source : Fin sourceFaces => source)).flatMap
    (fun source => (targetFacets targets slots).map (fun facet => (source, facet)))

/-- Every triple of original indices occurs in the fixed inventory. -/
public theorem source_mem_candidates {sourceFaces targets slots : Nat} (owner : Candidate sourceFaces targets slots) :
    owner ∈ candidateSources sourceFaces targets slots := by
  have chosen : owner.2 ∈ targetFacets targets slots := Flatten.mem_flatMap.mpr
    ⟨owner.2.1, Basic.mem_ofFn.mpr ⟨owner.2.1, rfl⟩,
      Map.mem_map.mpr ⟨owner.2.2, Basic.mem_ofFn.mpr ⟨owner.2.2, rfl⟩, rfl⟩⟩
  exact Flatten.mem_flatMap.mpr ⟨owner.1, Basic.mem_ofFn.mpr ⟨owner.1, rfl⟩,
    Map.mem_map.mpr ⟨owner.2, chosen, rfl⟩⟩

/-- The fixed bound retains all original index occurrences, including duplicate plane coefficients. -/
public def sufficientFuel (sourceFaces targetFaces : Nat) : Nat := sourceFaces * (targetFaces * 3)

/-- The original index inventory has exactly the advertised finite size. -/
public theorem candidateSources_length (sourceFaces targets slots : Nat) :
    (candidateSources sourceFaces targets slots).length = sourceFaces * (targets * slots) := by
  unfold candidateSources targetFacets
  rw [Flatten.length_flatMap_map, Basic.length_ofFn]
  congr 1
  rw [Flatten.length_flatMap_map, Basic.length_ofFn, Basic.length_ofFn]

/-- Read an exact right facet plane from its three fixed original indices and direction bank. -/
public def candidatePlane {sourceFaces : Nat} (next : Prepared nextInput equation)
    (original : Fin sourceFaces → Fin 3 → Rational) (owner : Candidate sourceFaces next.flat.faceCount 3) :
    Plane3 Rational :=
  let corners := fun slot => (next.flat.source owner.2.1 slot).position next.ambient.proposal.positions
  facetPlane corners owner.2.2 (TargetFace.spatialVector (original owner.1))

/-- The fixed original plane inventory in source-major face and facet order. -/
public def candidatePlanes {sourceFaces : Nat} (next : Prepared nextInput equation)
    (original : Fin sourceFaces → Fin 3 → Rational) : List (Plane3 Rational) :=
  (candidateSources sourceFaces next.flat.faceCount 3).map (candidatePlane next original)

/-- The exact plane bank preserves its source occurrence count. -/
public theorem candidatePlanes_length {sourceFaces : Nat} (next : Prepared nextInput equation)
    (original : Fin sourceFaces → Fin 3 → Rational) :
    (candidatePlanes next original).length = sufficientFuel sourceFaces next.flat.faceCount :=
  (Map.length_map _ _).trans (candidateSources_length _ _ _)

/-- Every current direction reads the same direction of its actual original source face. -/
public abbrev InheritedDirections (stage : Stage mesh.owner (AffineFaceCut.oldPosition prepared proposal))
    (original : Fin prepared.flat.faceCount → Fin 3 → Rational) (directions : Fin stage.faceCount → Fin 3 → Rational) :=
  ∀ child axis, directions child axis = original (stage.parent child) axis

/-- An actual accepted repair preserves its previous directions, indexed by the same original source faces. -/
public theorem inherits_cut_directions {plane : Plane3 Rational} (cut : CutTransition stage plane)
    {original : Fin prepared.flat.faceCount → Fin 3 → Rational}
    (before : InheritedDirections stage original direction) : InheritedDirections cut.after original
      (cut.directions direction) :=
  fun child axis => (congrFun (cut.directions_read direction child) axis).trans
    ((before (cut.parent child) axis).trans
      (congrArg (fun source => original source axis) (cut.parent_read child).symm))

/-- The actual failed row requests the exact plane of its original source/target/facet triple. -/
public theorem failure_mem_candidates (failure : RightFacetFailure checked)
    {original : Fin prepared.flat.faceCount → Fin 3 → Rational}
    (inherited : InheritedDirections stage original direction) : failure.plane ∈ candidatePlanes next original := by
  let owner : Candidate prepared.flat.faceCount next.flat.faceCount 3 :=
    (stage.parent failure.child, failure.face.index, failure.facet)
  have ray : TargetFace.spatialVector (direction failure.child) =
      TargetFace.spatialVector (original owner.1) :=
    Vector3.ext (inherited failure.child 0) (inherited failure.child 1) (inherited failure.child 2)
  have reads : failure.plane = candidatePlane next original owner := by
    rw [failure.plane_read, failure.face.sourceCutPlane_eq_facetPlane, ray]
    rfl
  exact Map.mem_map.mpr ⟨owner, source_mem_candidates owner, reads.symm⟩

/-- A direction parallel to the sampled section contributes a zero placeholder in the fixed inventory. -/
private def projectionPlane {sourceFaces : Nat} (next : Prepared nextInput equation)
    (original : Fin sourceFaces → Fin 3 → Rational)
    (owner : Candidate sourceFaces (nextInput.partition.leaves.length * 6) 4) : Plane3 Rational :=
  let leaf := divNat owner.2.1
  let cell := modNat owner.2.1
  let direction := original owner.1
  if transverse : next.sections.affineDirectionalSlope leaf cell direction ≠ 0 then
    next.sections.projectedFacetPlane leaf cell owner.2.2 direction transverse
  else ⟨⟨0, 0, 0⟩, 0⟩

/-- The original target tetrahedron facets and original source directions form a finite plane inventory. -/
public def projectionPlanes {sourceFaces : Nat} (next : Prepared nextInput equation)
    (original : Fin sourceFaces → Fin 3 → Rational) : List (Plane3 Rational) :=
  (candidateSources sourceFaces (nextInput.partition.leaves.length * 6) 4).map (projectionPlane next original)

/-- The exact pulled-back failure uses an original source/target tetrahedron/facet triple. -/
public theorem projection_mem_candidates {child : Fin stage.faceCount} (failure : ProjectionFacetFailure checked child)
    {original : Fin prepared.flat.faceCount → Fin 3 → Rational}
    (inherited : InheritedDirections stage original direction) : failure.plane ∈ projectionPlanes next original := by
  let target := (checked.get child).1
  let owner : Candidate prepared.flat.faceCount (nextInput.partition.leaves.length * 6) 4 :=
    (stage.parent child, target, failure.facet)
  let leaf := divNat target
  let cell := modNat target
  let parentRay := original (stage.parent child)
  have sameRay : (⟨direction child 0, direction child 1, direction child 2⟩ : Vector3 Rational) =
      ⟨parentRay 0, parentRay 1, parentRay 2⟩ :=
    Vector3.ext (inherited child 0) (inherited child 1) (inherited child 2)
  have sameSlope : next.sections.affineDirectionalSlope leaf cell (direction child) =
      next.sections.affineDirectionalSlope leaf cell parentRay :=
    (next.sections.affineExtensionPlane_slope leaf cell (direction child)).symm.trans
      ((congrArg (next.sections.affineExtensionPlane leaf cell).normal.dot sameRay).trans
        (next.sections.affineExtensionPlane_slope leaf cell parentRay))
  have transverse : next.sections.affineDirectionalSlope leaf cell parentRay ≠ 0 :=
    fun zero => failure.step.property.1 (sameSlope.trans zero)
  have read : failure.plane = projectionPlane next original owner := by
    rw [failure.plane_eq]
    unfold projectionPlane
    dsimp only [owner]
    rw [dite_eq_left transverse]
    exact next.sections.projectedFacetPlane_congr leaf cell failure.facet (direction child) parentRay
      (inherited child) failure.step.property.1 transverse
  exact Map.mem_map.mpr ⟨owner, source_mem_candidates owner, read.symm⟩

/-- The fixed source-direction inventory contains both right-face and projected tetrahedron facet occurrences. -/
public def repairPlanes {sourceFaces : Nat} (next : Prepared nextInput equation)
    (original : Fin sourceFaces → Fin 3 → Rational) : List (Plane3 Rational) :=
  candidatePlanes next original ++ projectionPlanes next original

/-- The combined inventory keeps the original right-face and tetrahedron facet lists in order. -/
public theorem repairPlanes_read {sourceFaces : Nat} (next : Prepared nextInput equation)
    (original : Fin sourceFaces → Fin 3 → Rational) :
    repairPlanes next original = candidatePlanes next original ++ projectionPlanes next original := (rfl)

/-- The finite allowance counts every indexed target face and tetrahedron facet for each original source face. -/
public def transferFuel (sourceFaces targetFaces targetCells : Nat) : Nat :=
  sufficientFuel sourceFaces targetFaces + sourceFaces * (targetCells * 4)

/-- The combined inventory has exactly the advertised number of original occurrences. -/
public theorem repairPlanes_length {sourceFaces : Nat} (next : Prepared nextInput equation)
    (original : Fin sourceFaces → Fin 3 → Rational) :
    (repairPlanes next original).length =
      transferFuel sourceFaces next.flat.faceCount (nextInput.partition.leaves.length * 6) := by
  unfold repairPlanes transferFuel projectionPlanes
  rw [List.length_append, candidatePlanes_length, Map.length_map, candidateSources_length]

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut.RightFacetSweep
