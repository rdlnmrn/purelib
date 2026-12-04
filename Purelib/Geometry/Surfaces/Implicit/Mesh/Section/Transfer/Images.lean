module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.AffineCut.Common
public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.Interpolant.Triangle
import Purelib.Data.Fin.Check
import Purelib.Geometry.Surfaces.Triangulation.AffineCut.Stage

/-! # Original triangle images on the retained common-cut mesh -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut

open Purelib.Data.Fin (Check)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Surfaces.Triangulation
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Corner Gluing Incidence)
open SectionVolume (ZeroTriangle)

variable {box : Box} {nextInput : SectionInput box} {equation : Sparse Rational 3}
  {vertices faces : Nat} {original : Stokes.Triangulation vertices faces}
  {originalPoints : Fin vertices → Vector3 Rational}

set_option genInjectivity false in
/-- The exact ordered target zero triangles indexed by the retained source stage.

Each child retains a triangle in one actual right tetrahedron. The image
lookup reads those checked placements, and the seam check compares
their common original source occurrences.
-/
public structure TargetImages (stage : AffineCut.Stage original originalPoints)
    (next : Prepared nextInput equation) where
  /-- The retained image of each actual source triangle in its original cyclic order. -/
  get : Fin stage.faceCount → ZeroTriangle next.sections next.proper

namespace TargetImages

/-- Attach exact original triangle images to a fresh stage on a checked finite triangulation.

Each row is retained at its original face index on the submitted incidence
owner, with the same ordered spatial positions.
-/
public def ofIncidence {gluing : Gluing original} (incidence : Incidence gluing)
    (points : Fin vertices → Vector3 Rational) (next : Prepared nextInput equation)
    (get : Fin faces → ZeroTriangle next.sections next.proper) :
    TargetImages (AffineCut.Stage.start incidence points) next :=
  ⟨fun child => get (Fin.cast (AffineCut.Stage.start_faceCount incidence points) child)⟩

/-- The fresh stage reads exactly the supplied image of the same original face. -/
public theorem ofIncidence_get {gluing : Gluing original} (incidence : Incidence gluing)
    (points : Fin vertices → Vector3 Rational) (next : Prepared nextInput equation)
    (get : Fin faces → ZeroTriangle next.sections next.proper)
    (child : Fin (AffineCut.Stage.start incidence points).faceCount) :
    (ofIncidence incidence points next get).get child =
      get (Fin.cast (AffineCut.Stage.start_faceCount incidence points) child) := (rfl)

variable {stage : AffineCut.Stage original originalPoints}
  {next : Prepared nextInput equation}

/-- The exact rational spatial coordinates of the image of one original corner. -/
@[expose] public def coordinates (images : TargetImages stage next) (corner : Corner stage.owner) :
    Fin 3 → Rational :=
  (images.get corner.face).targetPoints corner.position

/-- The ambient vector of the image of one original corner. -/
public abbrev corner (images : TargetImages stage next) (source : Corner stage.owner) : Vector3 Rational :=
  (images.get source.face).corner source.position

/-- Both occurrences of the original edge have the same image endpoints in reverse order. -/
@[expose] public def SeamMatches (images : TargetImages stage next)
    (pair : Fin stage.owner.internalEdges.length) : Prop :=
  let first := stage.incidence.corner (.interior pair false)
  let last := stage.incidence.corner (.interior pair true)
  (∀ axis, images.coordinates first axis = images.coordinates last.next axis) ∧
    (∀ axis, images.coordinates first.next axis = images.coordinates last axis)

/-- Decide seam agreement by comparing the two actual original endpoint positions. -/
private def seamDecidable (images : TargetImages stage next)
    (pair : Fin stage.owner.internalEdges.length) : Decidable (images.SeamMatches pair) := by
  unfold SeamMatches
  infer_instance

/-- Verify each original internal edge. Failure retains the actual pair and its failed endpoint agreement. -/
public def verify (images : TargetImages stage next) : Check images.SeamMatches :=
  letI := seamDecidable images
  Check.check images.SeamMatches

end TargetImages
end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut
