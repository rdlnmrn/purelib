module

public import Purelib.Geometry.Surfaces.Triangulation.Realization
public import Purelib.Geometry.Surfaces.Triangulation.Face.Cache
import Purelib.Data.Vector.Dependent

/-!
# Prepared-face cache adoption

The dependent bank stores supplied prepared faces and proves agreement with
the original executable procedure. Reading this bank consumes those exact
prepared caches without running face preparation again.
-/

public section

namespace Purelib.Geometry.Surfaces.Triangulation.FaceBank

open Purelib.Topology.Polygon
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {inputs : VectorData FaceData faceCount}

/-- Cache supplied prepared original faces once and certify the exact original procedure result at every index. -/
@[expose] def ofFaces (prepared : (index : Fin faceCount) → Face owner index (inputs index)) : FaceBank owner inputs :=
  let outcomes := DependentVector.ofFn (fun index => Face.Preparation.face (prepared index))
  let equations := DependentVector.ofFn_get (fun index => Face.Preparation.face (prepared index))
  { outcomes
    outcome_eq := fun index => (equations index).trans (Face.prepare_of_face (prepared index)).symm
    accepted := fun index => by rewrite [equations index]; exact True.intro }

/-- Reading an adopted prepared-face bank executes that exact supplied face and all its retained caches. -/
theorem ofFaces_get (prepared : (index : Fin faceCount) → Face owner index (inputs index)) (index : Fin faceCount) :
    (ofFaces prepared).get index = prepared index := by
  unfold get
  apply Face.Preparation.value_of_face
  exact DependentVector.ofFn_get (fun index => Face.Preparation.face (prepared index)) index

end Purelib.Geometry.Surfaces.Triangulation.FaceBank
