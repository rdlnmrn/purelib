module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Matching

/-! # Physical matching of retained closed sections at their original indices -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionMesh

open Purelib.Data.Fin (Check)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Topology.Surface.Triangulation (Corner)

variable {firstAmbient lastAmbient firstCount lastCount : Nat}
  {firstValues : Fin firstAmbient → Rational} {lastValues : Fin lastAmbient → Rational}
  {firstSource : Fin firstCount → Fin 3 → EdgeRoot firstValues}
  {lastSource : Fin lastCount → Fin 3 → EdgeRoot lastValues}
  {firstProposal : MeshProposal firstSource} {lastProposal : MeshProposal lastSource}

variable (first : SectionMesh firstProposal) (last : SectionMesh lastProposal)
  (firstPositions : Fin firstAmbient → Vector3 Rational) (lastPositions : Fin lastAmbient → Vector3 Rational)

/-- The two original retained vertex keys evaluate to the same physical point at their corresponding indices. -/
@[expose] public def PhysicalVertex (vertices : firstProposal.vertexCount = lastProposal.vertexCount)
    (vertex : Fin firstProposal.vertexCount) : Prop :=
  (firstProposal.keys vertex).position firstPositions =
    (lastProposal.keys (Fin.cast vertices vertex)).position lastPositions

/-- The original cyclic corner reads the corresponding indexed vertex, with the same actual opposite corner. -/
@[expose] public def PhysicalIncidence (vertices : firstProposal.vertexCount = lastProposal.vertexCount)
    (faces : firstCount = lastCount) (code : Fin (firstCount * 3)) : Prop :=
  let corner := Corner.ofCode first.owner code
  let moved := first.cornerAt last faces corner
  Fin.cast vertices corner.vertex = moved.vertex ∧
    (first.manifold.incidence.mate corner).map (first.cornerAt last faces) = last.manifold.incidence.mate moved

set_option genInjectivity false in
/-- The two independent physical sections agree at their original indexed vertices and face occurrences.

Each retained vertex evaluates at its own original ambient coordinates
and exact crossing clock. The corner condition compares their original
cyclic triangle incidences and opposite corners.
-/
public structure PhysicalAlignment where
  /-- The two exact original vertex banks have equal lengths. -/
  vertexCount : firstProposal.vertexCount = lastProposal.vertexCount
  /-- The two exact original cyclic face banks have equal lengths. -/
  faceCount : firstCount = lastCount
  /-- Each transported original vertex reads the same physical root point. -/
  vertices : ∀ vertex, PhysicalVertex firstPositions lastPositions vertexCount vertex
  /-- Each original directed corner retains its index and exact paired occurrence. -/
  incidence : ∀ code, first.PhysicalIncidence last vertexCount faceCount code

set_option genInjectivity false in
/-- The two original indexed sections align or a particular original condition obstructs this matching. -/
public inductive PhysicalCheck
  /-- The two original vertex bank lengths differ. -/
  | vertexCount (different : firstProposal.vertexCount ≠ lastProposal.vertexCount)
  /-- The two original face bank lengths differ. -/
  | faceCount (different : firstCount ≠ lastCount)
  /-- An original vertex and its indexed counterpart evaluate to different physical points. -/
  | vertex (vertices : firstProposal.vertexCount = lastProposal.vertexCount)
      (index : Fin firstProposal.vertexCount)
      (different : ¬ PhysicalVertex firstPositions lastPositions vertices index)
  /-- An original corner has a different indexed vertex or opposite corner. -/
  | corner (vertices : firstProposal.vertexCount = lastProposal.vertexCount) (faces : firstCount = lastCount)
      (index : Fin (firstCount * 3)) (different : ¬ first.PhysicalIncidence last vertices faces index)
  /-- The exact indexed original physical sections agree. -/
  | aligned (saved : first.PhysicalAlignment last firstPositions lastPositions)

/-- Check exact physical point and cyclic incidence matching at the original indices. -/
public def checkPhysicalAlignment : first.PhysicalCheck last firstPositions lastPositions := by
  if vertices : firstProposal.vertexCount = lastProposal.vertexCount then
    if faces : firstCount = lastCount then
      letI (vertex : Fin firstProposal.vertexCount) :
          Decidable (PhysicalVertex firstPositions lastPositions vertices vertex) := by
        unfold PhysicalVertex
        infer_instance
      match Check.check (PhysicalVertex firstPositions lastPositions vertices) with
      | .invalid index different => exact .vertex vertices index different
      | .valid equal =>
        letI (code : Fin (firstCount * 3)) : Decidable (first.PhysicalIncidence last vertices faces code) := by
          unfold PhysicalIncidence
          infer_instance
        match Check.check (first.PhysicalIncidence last vertices faces) with
        | .invalid index different => exact .corner vertices faces index different
        | .valid matched => exact .aligned ⟨vertices, faces, equal, matched⟩
    else exact .faceCount faces
  else exact .vertexCount vertices

namespace PhysicalAlignment

variable {first last firstPositions lastPositions}

/-- The matched original closed geometries have equal independently counted Euler characteristics. -/
public theorem euler_eq (saved : first.PhysicalAlignment last firstPositions lastPositions) :
    first.euler = last.euler :=
  first.euler_eq_of_counts last saved.vertexCount saved.faceCount

/-- Each actual matched cyclic corner reads the same physical crossing in both original meshes. -/
public theorem corner_eq (saved : first.PhysicalAlignment last firstPositions lastPositions)
    (corner : Corner first.owner) :
    (firstSource corner.face corner.position).position firstPositions =
      (lastSource (first.cornerAt last saved.faceCount corner).face
        (first.cornerAt last saved.faceCount corner).position).position lastPositions := by
  have original := saved.incidence corner.code
  unfold PhysicalIncidence at original
  rw [Corner.ofCode_code] at original
  have points := saved.vertices corner.vertex
  unfold PhysicalVertex at points
  rw [original.1] at points
  exact (first.corner_position firstPositions corner).symm.trans
    (points.trans (last.corner_position lastPositions (first.cornerAt last saved.faceCount corner)))

end PhysicalAlignment

end Purelib.Geometry.Surfaces.Implicit.SectionMesh
