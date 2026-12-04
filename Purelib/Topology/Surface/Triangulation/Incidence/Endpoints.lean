module

public import Purelib.Topology.Surface.Triangulation.Preparation
public import Purelib.Topology.Surface.Triangulation.Incidence.Permutation
import Purelib.Topology.Polygon.Stokes
import Purelib.Data.Fin.Check
import Purelib.Data.Vector.Basic
meta import Purelib.Elab.ConstructiveInjectivity

/-! # Surface preparation directly from the original indexed triangles -/

public section

namespace Purelib.Topology.Surface.Triangulation.Manifold

open Purelib.Topology.Polygon
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector.Basic (vectorOfFn)

variable {vertexCount faceCount : Nat}

set_option genInjectivity false in
/-- Exact validation of the original faces and the vertex links derived from their occurrence correspondence.

The original triangulation determines the complete incidence inventory. Its
oriented endpoints and occurrence ranks produce the checked correspondence
used to construct the successor orders. Each failure retains its original
bounded diagnostic.
-/
inductive TriangulationPreparation (owner : Stokes.Triangulation vertexCount faceCount) where
  /-- A face has a repeated original vertex label. -/
  | repeatedFace (face : Fin faceCount) (violation : ¬ Gluing.DistinctFace owner face)
  /-- The retained incidence provides the exact successor orders of the original vertices. -/
  | links (gluing : Gluing owner) (incidence : Incidence gluing)
      (orders : VectorData (LinkOrder owner) vertexCount) (original : orders = vectorOfFn incidence.linkOrder)
      (result : Preparation gluing orders)

constructive_injectivity TriangulationPreparation

/-- Check distinct original face vertices, then construct the incidence and check its successor orders. -/
@[expose] def prepareTriangulation (owner : Stokes.Triangulation vertexCount faceCount) :
    TriangulationPreparation owner :=
  match Purelib.Data.Fin.Check.check (Gluing.DistinctFace owner) with
  | .invalid face violation => .repeatedFace face violation
  | .valid distinct =>
      let matched := Gluing.ofTriangulation owner distinct
      let saved := prepareFromIncidenceUsingCorners matched.property
      .links matched.val matched.property saved.val.1 saved.property saved.val.2

end Purelib.Topology.Surface.Triangulation.Manifold
