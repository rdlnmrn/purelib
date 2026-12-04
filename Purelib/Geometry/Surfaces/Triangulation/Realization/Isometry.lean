module

public import Purelib.Geometry.Surfaces.Triangulation.Face.Isometry
public import Purelib.Geometry.Surfaces.Triangulation.FaceBank
import Purelib.Data.Vector.Dependent
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Actual chart-isometry transport of whole original metric banks

The comparison retains the original realization, supplied target inputs,
actual matrix and translation banks, and the same original Gram-isometry
certificates. Each transformed face is constructed once and retained in its
original dependent face-comparison bank. The target realization adopts those
exact faces through the original FaceBank constructor and derives every seam
match from its same original cached quadrances.
-/

public section

namespace Purelib.Geometry.Surfaces.Triangulation.Realization

open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Gluing LinkOrder Manifold Corner)
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Plane.Point.Vector (transform)
open Purelib.Geometry.Rational.Plane.Turn (Direction Lifted)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat.Fraction (Rational)

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Gluing owner} {orders : VectorData (LinkOrder owner) vertexCount}
  {surface : Manifold gluing orders} {sourceInputs targetInputs : VectorData FaceData faceCount}

set_option genInjectivity false in
/-- A whole-chart isometry comparison retains actual original face transports and the target bank that adopts them.

The original source, target inputs and supplied map/isometry/translation banks
remain indices. The stored face comparisons keep each original source face
and its actual target cache. This comparison adds provenance and whole-bank
seam compatibility to the existing single-face isometry; it is not another
surface, metric or face-bank owner.
-/
structure Isometry (original : Realization surface sourceInputs) (targetInputs : VectorData FaceData faceCount)
    (maps : VectorData (Matrix2.Invertible Rational) faceCount)
    (changes : DependentVector (fun index => Gram.Isometry (sourceInputs index).form (targetInputs index).form
      (maps index))) (shifts : VectorData (Point Rational) faceCount) where
  /-- Every same original face retains its actual source/target chart-isometry certificate and transformed cache. -/
  faces : DependentVector (fun index => Face.Isometry (original.face index) owner index (targetInputs index)
    (maps index) (changes.get index) (shifts index))
  /-- The actual target metric realization uses the same unchanged original topology owner and incidence. -/
  realization : Realization surface targetInputs
  /-- Each actual target lookup consumes the exact retained transformed face, without reconstructing it. -/
  face_eq : ∀ index, realization.face index = (faces.get index).face

constructive_injectivity Isometry

namespace Isometry

variable {original : Realization surface sourceInputs}
  {maps : VectorData (Matrix2.Invertible Rational) faceCount}
  {changes : DependentVector (fun index => Gram.Isometry (sourceInputs index).form (targetInputs index).form
    (maps index))} {shifts : VectorData (Point Rational) faceCount}

/-- Construct each original face's supplied target chart once and adopt those same caches in a whole realization.

The source bank and all supplied map/isometry/shift banks remain retained
parents. Original face quadrance vectors are adopted literally. Hence each
actual original paired cell obtains its target match from the same cached
source match; target face preparation is not executed again.
-/
@[expose] def ofRealization (original : Realization surface sourceInputs)
    (targetInputs : VectorData FaceData faceCount) (maps : VectorData (Matrix2.Invertible Rational) faceCount)
    (changes : DependentVector (fun index => Gram.Isometry (sourceInputs index).form (targetInputs index).form
      (maps index))) (shifts : VectorData (Point Rational) faceCount)
    (positive : ∀ index, (targetInputs index).form.Positive)
    (points : ∀ index, (sourceInputs index).IsometricPoints (targetInputs index) (maps index) (shifts index)) :
    Isometry original targetInputs maps changes shifts :=
  let faces := DependentVector.ofFn (fun index => Face.Isometry.ofFace (original.face index) owner index
    (targetInputs index) (maps index) (changes.get index) (shifts index) (positive index) rfl (points index))
  let prepared := fun index => (faces.get index).face
  let bank := FaceBank.ofFaces prepared
  have quadrances : ∀ index, (bank.get index).quadrances = (original.face index).quadrances := by
    intro index
    exact (congrArg Face.quadrances (FaceBank.ofFaces_get prepared index)).trans (faces.get index).quadrances_eq
  let realization : Realization surface targetInputs := Realization.ofBank bank (by
    intro index
    let first := surface.incidence.corner (.interior index false)
    let last := surface.incidence.corner (.interior index true)
    change (bank.get first.face).quadrances first.position = (bank.get last.face).quadrances last.position
    exact (congrArg (fun values => values first.position) (quadrances first.face)).trans
      ((original.matched index).trans (congrArg (fun values => values last.position) (quadrances last.face)).symm))
  ⟨faces, realization, fun index => FaceBank.ofFaces_get prepared index⟩

/-- Every actual target face keeps its exact original source quadrance cache through its same retained comparison. -/
theorem face_quadrances (value : Isometry original targetInputs maps changes shifts) (index : Fin faceCount) :
    (value.realization.face index).quadrances = (original.face index).quadrances :=
  (congrArg Face.quadrances (value.face_eq index)).trans (value.faces.get index).quadrances_eq

/-- Each actual target corner direction is the retained parameter transport of the same original cached direction. -/
theorem face_directions (value : Isometry original targetInputs maps changes shifts)
    (index : Fin faceCount) (position : Fin 3) : (value.realization.face index).directions position =
    Direction.transport (changes.get index).parameterMap ((original.face index).directions position) :=
  (congrArg (fun face => face.directions position) (value.face_eq index)).trans
    ((value.faces.get index).direction_eq position)

/-- The actual target outgoing cached vector uses the same supplied original matrix and same original source vector. -/
theorem face_edgeVector (value : Isometry original targetInputs maps changes shifts)
    (index : Fin faceCount) (position : Fin 3) : (value.realization.face index).triangle.edgeVectorAt position =
    transform (maps index).matrix ((original.face index).triangle.edgeVectorAt position) :=
  (congrArg (fun face => face.triangle.edgeVectorAt position) (value.face_eq index)).trans
    ((value.faces.get index).edgeVector position)

/-- The actual target incoming cached vector uses the same original matrix and original retained incoming ray. -/
theorem face_rightVector (value : Isometry original targetInputs maps changes shifts)
    (index : Fin faceCount) (position : Fin 3) : (value.realization.face index).triangle.rightVectorAt position =
    transform (maps index).matrix ((original.face index).triangle.rightVectorAt position) :=
  (congrArg (fun face => face.triangle.rightVectorAt position) (value.face_eq index)).trans
    ((value.faces.get index).rightVector position)

/-- Each target lifted corner follows its same retained source lift with the actual chart parameter factor. -/
theorem face_cornerTurn (value : Isometry original targetInputs maps changes shifts)
    (index : Fin faceCount) (position : Fin 3) : (value.realization.face index).cornerTurn position =
    Lifted.transport (changes.get index).parameterMap (changes.get index).positive
      (value.realization.face index).positive.2 ((original.face index).cornerTurn position) :=
  (congrArg (fun face => face.cornerTurn position) (value.face_eq index)).trans
    ((value.faces.get index).cornerTurn position)

/-- Every original topological corner reads the same literal source quadrance bank after the actual chart change. -/
theorem edgeQuadrance (value : Isometry original targetInputs maps changes shifts) (corner : Corner owner) :
    Realization.edgeQuadrance value.realization.bank corner = Realization.edgeQuadrance original.bank corner :=
  congrArg (fun values => values corner.position) (value.face_quadrances corner.face)

end Isometry

end Purelib.Geometry.Surfaces.Triangulation.Realization
