module

public import Purelib.Geometry.Surfaces.Triangulation.Occurrence.Refinement
public import Purelib.Topology.Surface.Triangulation.Occurrence.Refinement.Manifold

/-! # Metric realization of an occurrence refinement

The original incidence and link orders determine the ordinary target manifold.
The metric realization adopts the target matching built from the supplied
original matching and the same retained family of local subdivisions.
-/

public section

namespace Purelib.Geometry.Surfaces.Triangulation.Occurrence.Refinement

open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Corner Gluing LinkOrder OccurrenceIncidence)
open Purelib.Topology.Surface.Triangulation.OccurrenceRefinement
  (childCount child parentCorner parentCorner_child childSide childSide_child manifold triangulation)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn_apply)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Rational.Plane.Turn (Lifted)

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Gluing owner} {inputs : VectorData FaceData faceCount}

/-- The target matching and ordinary manifold read each seam from the same gluing table. -/
theorem matched (incidence : OccurrenceIncidence gluing)
    (orders : Fin vertexCount → LinkOrder owner)
    (links : ∀ index, incidence.VertexLink index (orders index))
    (original : Matching incidence inputs) (saved : Locals original.bank)
    (index : Fin (triangulation incidence).internalEdges.length) :
    Realization.MatchedEdge (manifold incidence orders links) (matching incidence original saved).bank index := by
  exact (matching incidence original saved).matched index

/-- Adopt the supplied original matching and local subdivision caches as an ordinary realization.

The manifold uses the same original incidence and link family as the target
matching. Every seam certificate reads the target matching's retained bank.
-/
@[expose] def realization (incidence : OccurrenceIncidence gluing)
    (orders : Fin vertexCount → LinkOrder owner)
    (links : ∀ index, incidence.VertexLink index (orders index))
    (original : Matching incidence inputs) (saved : Locals original.bank) :
    Realization (manifold incidence orders links) (targetInputs owner inputs) :=
  Realization.ofBank (matching incidence original saved).bank (matched incidence orders links original saved)

/-- The realization retains exactly the bank of the matching built from the supplied local family. -/
theorem realization_bank (incidence : OccurrenceIncidence gluing)
    (orders : Fin vertexCount → LinkOrder owner)
    (links : ∀ index, incidence.VertexLink index (orders index))
    (original : Matching incidence inputs) (saved : Locals original.bank) :
    (realization incidence orders links original saved).bank = (matching incidence original saved).bank := by
  rfl

/-- The target matching retains the bank assembled from the supplied original bank and locals. -/
theorem matching_bank (incidence : OccurrenceIncidence gluing)
    (original : Matching incidence inputs) (saved : Locals original.bank) :
    (matching incidence original saved).bank = bank incidence original.bank saved := by
  cases faceCount <;> rfl

/-- Read the ordinary realization's exact target bank through its original bank and locals. -/
theorem realization_bank_eq (incidence : OccurrenceIncidence gluing)
    (orders : Fin vertexCount → LinkOrder owner)
    (links : ∀ index, incidence.VertexLink index (orders index))
    (original : Matching incidence inputs) (saved : Locals original.bank) :
    (realization incidence orders links original saved).bank = bank incidence original.bank saved :=
  matching_bank incidence original saved

/-- An adopted insertion face reads the insertion's own retained lifted corner. -/
theorem insertedFaceOf_cornerTurn {remaining : Nat}
    {source : Stokes.Triangulation vertexCount (remaining + 1)}
    {sourceInputs : VectorData FaceData (remaining + 1)}
    (original : FaceBank source sourceInputs) (index : Fin (remaining + 1))
    (value : Face.Insertion (original.get index) (center (sourceInputs index)))
    (position corner : Fin 3) :
    (insertedFaceOf original index value position).cornerTurn corner = value.cornerTurn position corner := by
  unfold Face.cornerTurn insertedFaceOf Face.Insertion.cornerTurn
  change Lifted.positiveTurn _ ((Purelib.Data.Vector.Basic.vectorOfFn
    (value.triangle position).directionAt) corner) = _
  rewrite [vectorOfFn_apply]
  rfl

/-- The saved midpoint splits preserve both sectors of the original lifted corner.

The outgoing split supplies its first endpoint and the preceding split its
second endpoint. Their composition includes the original winding and carry.
-/
theorem local_corner_split {remaining : Nat}
    {source : Stokes.Triangulation vertexCount (remaining + 1)}
    {sourceInputs : VectorData FaceData (remaining + 1)}
    (original : FaceBank source sourceInputs)
    (saved : DependentVector (fun index => Local original index)) (corner : Corner source) :
    Lifted.compose (((saved.get corner.face).split corner.position).cornerTurn 0 0)
      (((saved.get corner.face).split (Corner.previousPosition corner.position)).cornerTurn 1 1) =
      (original.get corner.face).cornerTurn corner.position := by
  have first := ((saved.get corner.face).split corner.position).first_corner
  have second := ((saved.get corner.face).split (Corner.previousPosition corner.position)).second_corner
  refine (congrArg₂ Lifted.compose first second).trans ?_
  rewrite [insertedFaceOf_cornerTurn, insertedFaceOf_cornerTurn]
  exact (saved.get corner.face).insertion.corner_split corner.position

/-- Every refined input retains its decoded original face's Gram form. -/
theorem targetInput_form {remaining : Nat}
    {source : Stokes.Triangulation vertexCount (remaining + 1)}
    (sourceInputs : VectorData FaceData (remaining + 1)) (index : Fin (childCount source)) :
    (targetInputs source sourceInputs index).form = (sourceInputs (parentCorner index).face).form := by
  unfold targetInputs
  rewrite [vectorOfFn_apply]
  rfl

/-- Read an actual target bank corner in the parameter of its decoded original face.

The positive unit map is cast along the exact inherited Gram form equality;
the retained target face supplies the direction and complete lifted winding.
-/
@[expose] def targetCornerTurn {remaining : Nat}
    {source : Stokes.Triangulation vertexCount (remaining + 1)}
    {sourceInputs : VectorData FaceData (remaining + 1)} {sourceGluing : Gluing source}
    (incidence : OccurrenceIncidence sourceGluing) (original : FaceBank source sourceInputs)
    (saved : DependentVector (fun index => Local original index))
    (index : Fin (childCount source)) (position : Fin 3) :
    Lifted (sourceInputs (parentCorner index).face).form.determinant :=
  let same := congrArg (fun form => form.determinant) (targetInput_form sourceInputs index)
  let map := Pair.ParameterMap.castSource same.symm
    (Pair.ParameterMap.identity _ (by decide : (1 : Rational) ≠ 0))
  Lifted.transport map (by rewrite [Pair.ParameterMap.castSource_factor]; change (0 : Rational) < 1; decide)
    (original.get (parentCorner index).face).positive.2
    (((targetBank incidence original saved).get index).cornerTurn position)

/-- The actual target bank reads the saved split corner, including its lifted winding. -/
theorem targetCornerTurn_saved {remaining : Nat}
    {source : Stokes.Triangulation vertexCount (remaining + 1)}
    {sourceInputs : VectorData FaceData (remaining + 1)} {sourceGluing : Gluing source}
    (incidence : OccurrenceIncidence sourceGluing) (original : FaceBank source sourceInputs)
    (saved : DependentVector (fun index => Local original index))
    (index : Fin (childCount source)) (position : Fin 3) :
    targetCornerTurn incidence original saved index position =
      ((saved.get (parentCorner index).face).split (parentCorner index).position).cornerTurn
        (childSide index) position := by
  let value := (saved.get (parentCorner index).face).split (parentCorner index).position
  let retained : Face (triangulation incidence) index (targetData source sourceInputs index) :=
    Face.ofCaches (original.get (parentCorner index).face).positive (value.oriented (childSide index))
      (value.triangle (childSide index)) (value.directions (childSide index))
      (value.directions_readback (childSide index)) (value.quadrances (childSide index))
      (value.quadrance_eq (childSide index))
  have bridge := Face.castData_transport_corner
    (vectorOfFn_apply (targetData source sourceInputs) index).symm retained
    (Pair.ParameterMap.identity _ (by decide : (1 : Rational) ≠ 0))
    (by change (0 : Rational) < 1; decide) (original.get (parentCorner index).face).positive.2 position
  unfold targetCornerTurn targetBank
  rewrite [FaceBank.ofFaces_get]
  change Lifted.transport _ _ _ ((Face.castData _ retained).cornerTurn position) = _
  apply bridge.trans
  rewrite (config := {transparency := .default}) [Lifted.transport_identity]
  unfold Face.cornerTurn Face.EdgeSplit.cornerTurn
  change Lifted.positiveTurn _ (value.directions (childSide index) position) = _
  rewrite [value.directions_readback]
  rfl

/-- Read an encoded child corner in its explicitly supplied original face parameter. -/
@[expose] def childCornerTurn {remaining : Nat}
    {source : Stokes.Triangulation vertexCount (remaining + 1)}
    {sourceInputs : VectorData FaceData (remaining + 1)} {sourceGluing : Gluing source}
    (incidence : OccurrenceIncidence sourceGluing) (original : FaceBank source sourceInputs)
    (saved : DependentVector (fun index => Local original index))
    (corner : Corner source) (side : Fin 2) (position : Fin 3) :
    Lifted (sourceInputs corner.face).form.determinant :=
  cast (congrArg (fun parent => Lifted (sourceInputs parent.face).form.determinant)
    (parentCorner_child corner side)) (targetCornerTurn incidence original saved (child corner side) position)

/-- An encoded child reads the corresponding saved split corner. -/
theorem childCornerTurn_saved {remaining : Nat}
    {source : Stokes.Triangulation vertexCount (remaining + 1)}
    {sourceInputs : VectorData FaceData (remaining + 1)} {sourceGluing : Gluing source}
    (incidence : OccurrenceIncidence sourceGluing) (original : FaceBank source sourceInputs)
    (saved : DependentVector (fun index => Local original index))
    (corner : Corner source) (side : Fin 2) (position : Fin 3) :
    childCornerTurn incidence original saved corner side position =
      ((saved.get corner.face).split corner.position).cornerTurn side position := by
  unfold childCornerTurn
  rewrite [targetCornerTurn_saved]
  apply eq_of_heq
  apply HEq.trans (cast_heq _ _)
  rewrite [parentCorner_child, childSide_child]
  rfl

/-- The actual outgoing and incoming target corners compose to the original lifted corner.

The target bank uses the supplied original face bank and the same saved local
subdivisions. Equality retains the full lift, including the branch carry.
-/
theorem target_corner_split {remaining : Nat}
    {source : Stokes.Triangulation vertexCount (remaining + 1)}
    {sourceInputs : VectorData FaceData (remaining + 1)} {sourceGluing : Gluing source}
    (incidence : OccurrenceIncidence sourceGluing) (original : FaceBank source sourceInputs)
    (saved : DependentVector (fun index => Local original index)) (corner : Corner source) :
    Lifted.compose (childCornerTurn incidence original saved corner 0 0)
      (childCornerTurn incidence original saved corner.previous 1 1) =
      (original.get corner.face).cornerTurn corner.position := by
  rewrite [childCornerTurn_saved, childCornerTurn_saved]
  exact local_corner_split original saved corner

/-- Read the ordinary realization's actual child corner in its original face parameter. -/
@[expose] def realizationChildCornerTurn {remaining : Nat}
    {source : Stokes.Triangulation vertexCount (remaining + 1)}
    {sourceInputs : VectorData FaceData (remaining + 1)} {sourceGluing : Gluing source}
    (incidence : OccurrenceIncidence sourceGluing) (orders : Fin vertexCount → LinkOrder source)
    (links : ∀ index, incidence.VertexLink index (orders index))
    (original : Matching incidence sourceInputs) (saved : Locals original.bank)
    (corner : Corner source) (side : Fin 2) (position : Fin 3) :
    Lifted (sourceInputs corner.face).form.determinant :=
  let index := child corner side
  let same := congrArg (fun form => form.determinant) (targetInput_form sourceInputs index)
  let map := Pair.ParameterMap.castSource same.symm
    (Pair.ParameterMap.identity _ (by decide : (1 : Rational) ≠ 0))
  let turn := Lifted.transport map
    (by rewrite [Pair.ParameterMap.castSource_factor]; change (0 : Rational) < 1; decide)
    (original.bank.get (parentCorner index).face).positive.2
    (((realization incidence orders links original saved).bank.get index).cornerTurn position)
  cast (congrArg (fun parent => Lifted (sourceInputs parent.face).form.determinant)
    (parentCorner_child corner side)) turn

/-- The ordinary realization reads the same child corner as its retained target bank. -/
theorem realizationChildCornerTurn_eq {remaining : Nat}
    {source : Stokes.Triangulation vertexCount (remaining + 1)}
    {sourceInputs : VectorData FaceData (remaining + 1)} {sourceGluing : Gluing source}
    (incidence : OccurrenceIncidence sourceGluing) (orders : Fin vertexCount → LinkOrder source)
    (links : ∀ index, incidence.VertexLink index (orders index))
    (original : Matching incidence sourceInputs) (saved : Locals original.bank)
    (corner : Corner source) (side : Fin 2) (position : Fin 3) :
    realizationChildCornerTurn incidence orders links original saved corner side position =
      childCornerTurn incidence original.bank saved corner side position := by
  unfold realizationChildCornerTurn childCornerTurn targetCornerTurn
  rewrite [realization_bank_eq]
  rfl

/-- Each original corner is the complete lifted composition of its two ordinary target corners. -/
theorem realization_corner_split {remaining : Nat}
    {source : Stokes.Triangulation vertexCount (remaining + 1)}
    {sourceInputs : VectorData FaceData (remaining + 1)} {sourceGluing : Gluing source}
    (incidence : OccurrenceIncidence sourceGluing) (orders : Fin vertexCount → LinkOrder source)
    (links : ∀ index, incidence.VertexLink index (orders index))
    (original : Matching incidence sourceInputs) (saved : Locals original.bank) (corner : Corner source) :
    Lifted.compose (realizationChildCornerTurn incidence orders links original saved corner 0 0)
      (realizationChildCornerTurn incidence orders links original saved corner.previous 1 1) =
      (original.bank.get corner.face).cornerTurn corner.position := by
  rewrite [realizationChildCornerTurn_eq, realizationChildCornerTurn_eq]
  exact target_corner_split incidence original.bank saved corner

end Purelib.Geometry.Surfaces.Triangulation.Occurrence.Refinement

end
