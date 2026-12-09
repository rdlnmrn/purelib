module

public import Purelib.Topology.Mesh.IndexedQuadrilaterals.Rows
public import Purelib.Geometry.Rational.Affine.Triangle
public import Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision.EndpointWord
import Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision.Interpolation.Interval
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction

/-!
# Domain coverage by the original retained row faces

The original transverse clock word orders the rows. Each row retains its
own radial clock word and complete payloads. The two oriented strip fans
select a face of that same mesh whose actual payload coordinates contain
the supplied domain point, without replacing any physical query owner.
-/

public section

namespace Purelib.Topology.Mesh.IndexedQuadrilaterals.IndexedQuadrilateral.Rows.Triangulation

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Topology.Polygon
open Purelib.Geometry.Rational.Affine
open Purelib.Riemann.Branches.ClearSheetContinuation

universe u v

/-- Fixed face and vertex readbacks transport containment through the same domain map and mesh. -/
private theorem contains_at_face {vertexCount faces : Nat}
    (coordinates : Fin vertexCount → Canonical) (mesh : Stokes.Triangulation vertexCount faces)
    (index : Fin faces) (first second third : Fin vertexCount) (a b c point : Canonical)
    (faceRead : mesh.faces index = ⟨first, second, third⟩)
    (firstRead : coordinates first = a) (secondRead : coordinates second = b)
    (thirdRead : coordinates third = c) (inside : Triangle.Contains a b c point) :
    Triangle.Contains (coordinates (mesh.faces index).first)
      (coordinates (mesh.faces index).second) (coordinates (mesh.faces index).third) point := by
  have firstPoint := (congrArg coordinates (congrArg Stokes.OrientedTriangle.first faceRead)).trans firstRead
  have secondPoint := (congrArg coordinates (congrArg Stokes.OrientedTriangle.second faceRead)).trans secondRead
  have thirdPoint := (congrArg coordinates (congrArg Stokes.OrientedTriangle.third faceRead)).trans thirdRead
  have verticesRead := congrArg₂
    (fun first : Canonical => fun remaining : Canonical × Canonical => (first, remaining))
    firstPoint (congrArg₂ (fun second third : Canonical => (second, third)) secondPoint thirdPoint)
  exact Eq.mpr (congrArg (fun vertices : Canonical × Canonical × Canonical =>
    Triangle.Contains vertices.1 vertices.2.1 vertices.2.2 point) verticesRead) inside

variable {Row : Type u} {Payload : Type v} {count : Nat}
  {length : Row → Fin count → Nat}
  {read : (values : Row) → (row : Fin count) → Fin (length values row) → Payload}
  {minimum : ∀ values row, 2 ≤ length values row} {first : Fin count}
  (retained : Triangulation length read minimum first)

/-- Every point between two original transverse clocks lies in an actual retained domain face.

The row and radial clock identities keep all original bounded labels and
complete payloads. Their exact coordinate readings transport the two
possibly unequal EndpointWord fans to the same globally indexed face.
This is domain-coordinate coverage; it asserts no affine physical image.
-/
theorem covers_strip {crossDepth : Nat}
    (transverse : Subdivision.EndpointWord crossDepth
      ⟨0, by constructor <;> decide⟩ ⟨1, by constructor <;> decide⟩)
    (countRead : count = transverse.val.length)
    (original : Row) (same : retained.rowValues = original)
    (radialDepth : Fin count → Nat)
    (radialTimes : (row : Fin count) → Subdivision.EndpointWord (radialDepth row)
      ⟨0, by constructor <;> decide⟩ ⟨1, by constructor <;> decide⟩)
    (lengthRead : ∀ row, length original row = (radialTimes row).val.length)
    (coordinates : Payload → Canonical)
    (coordinateRead : ∀ row position, coordinates (read original row position) =
      ⟨(transverse.get (Fin.cast countRead row)).parameter,
        ((radialTimes row).get (Fin.cast (lengthRead row) position)).parameter⟩)
    (strip : Fin (Subdivision.dyadicEdges crossDepth
      ⟨0, by constructor <;> decide⟩ ⟨1, by constructor <;> decide⟩).length)
    (point : Canonical)
    (horizontal : (transverse.get (transverse.leftIndex strip)).parameter ≤ point.re ∧
      point.re ≤ (transverse.get (transverse.rightIndex strip)).parameter)
    (vertical : 0 ≤ point.im ∧ point.im ≤ 1) :
    ∃ face : Fin retained.faceCount,
      Triangle.Contains (coordinates (retained.vertices (retained.mesh.faces face).first))
        (coordinates (retained.vertices (retained.mesh.faces face).second))
        (coordinates (retained.vertices (retained.mesh.faces face).third)) point := by
  let leftRow : Fin count := Fin.cast countRead.symm (transverse.leftIndex strip)
  let rightRow : Fin count := Fin.cast countRead.symm (transverse.rightIndex strip)
  let leftWord := radialTimes leftRow
  let rightWord := radialTimes rightRow
  let family : Fin (count - 1) := Fin.cast
    ((congrArg (fun value => value - 1) countRead).trans
      ((congrArg (fun value => value - 1) transverse.length_eq).trans
        (show (Subdivision.dyadicEdges crossDepth
          ⟨0, by constructor <;> decide⟩ ⟨1, by constructor <;> decide⟩).length + 1 - 1 =
            (Subdivision.dyadicEdges crossDepth
              ⟨0, by constructor <;> decide⟩ ⟨1, by constructor <;> decide⟩).length from rfl))).symm strip
  let position (row : Fin count) (node : Fin (radialTimes row).val.length) : Fin (length original row) :=
    Fin.cast (lengthRead row).symm node
  have clockAt (row : Fin count) (node : Fin (radialTimes row).val.length) :
      coordinates (read original row (position row node)) =
        ⟨(transverse.get (Fin.cast countRead row)).parameter, ((radialTimes row).get node).parameter⟩ := by
    have restore : Fin.cast (lengthRead row) (position row node) = node := Fin.ext rfl
    exact (coordinateRead row (position row node)).trans
      (congrArg (fun actual => (⟨(transverse.get (Fin.cast countRead row)).parameter,
        ((radialTimes row).get actual).parameter⟩ : Canonical)) restore)
  have leftClock : Fin.cast countRead leftRow = transverse.leftIndex strip := Fin.ext rfl
  have rightClock : Fin.cast countRead rightRow = transverse.rightIndex strip := Fin.ext rfl
  have leftAt (node : Fin leftWord.val.length) :
      coordinates (read original leftRow (position leftRow node)) =
        ⟨(transverse.get (transverse.leftIndex strip)).parameter, (leftWord.get node).parameter⟩ :=
    (clockAt leftRow node).trans (congrArg (fun actual =>
      (⟨(transverse.get actual).parameter, (leftWord.get node).parameter⟩ : Canonical)) leftClock)
  have rightAt (node : Fin rightWord.val.length) :
      coordinates (read original rightRow (position rightRow node)) =
        ⟨(transverse.get (transverse.rightIndex strip)).parameter, (rightWord.get node).parameter⟩ :=
    (clockAt rightRow node).trans (congrArg (fun actual =>
      (⟨(transverse.get actual).parameter, (rightWord.get node).parameter⟩ : Canonical)) rightClock)
  have originalStrict := Subdivision.dyadicEdges_strict crossDepth
    (⟨0, by constructor <;> decide⟩ : Subdivision.Endpoint) ⟨1, by constructor <;> decide⟩
    (by decide) _ (List.getElem_mem strip.isLt)
  have ordered : (transverse.get (transverse.leftIndex strip)).parameter <
      (transverse.get (transverse.rightIndex strip)).parameter :=
    Eq.mpr (congrArg₂ (fun a b : Subdivision.Endpoint => a.parameter < b.parameter)
      (transverse.get_leftIndex strip) (transverse.get_rightIndex strip)) originalStrict
  rcases Subdivision.EndpointWord.rectangle_fans leftWord rightWord ordered point horizontal vertical with
    upper | lower
  · obtain ⟨edge, inside⟩ := upper
    have lastRead : (position leftRow leftWord.last).val = length original leftRow - 1 :=
      congrArg (fun value => value - 1) (lengthRead leftRow).symm
    obtain ⟨face, firstPayload, secondPayload, thirdPayload⟩ :=
      retained.right_face_payloads original same family leftRow rightRow rfl rfl
        (position rightRow (rightWord.leftIndex edge)) (position rightRow (rightWord.rightIndex edge)) rfl
        (position leftRow leftWord.last) lastRead
    have a := (congrArg coordinates firstPayload).trans (rightAt (rightWord.leftIndex edge))
    have b := (congrArg coordinates secondPayload).trans (rightAt (rightWord.rightIndex edge))
    have c := (congrArg coordinates thirdPayload).trans
      ((leftAt leftWord.last).trans (congrArg (fun endpoint : Subdivision.Endpoint =>
        (⟨(transverse.get (transverse.leftIndex strip)).parameter, endpoint.parameter⟩ : Canonical))
          leftWord.get_last))
    exact ⟨face, contains_at_face (fun label => coordinates (retained.vertices label)) retained.mesh face
      (retained.mesh.faces face).first (retained.mesh.faces face).second (retained.mesh.faces face).third
      _ _ _ point rfl a b c inside⟩
  · obtain ⟨edge, inside⟩ := lower
    obtain ⟨face, firstPayload, secondPayload, thirdPayload⟩ :=
      retained.left_face_payloads original same family leftRow rightRow rfl rfl
        (position leftRow (leftWord.leftIndex edge)) (position leftRow (leftWord.rightIndex edge)) rfl
        (position rightRow rightWord.first) rfl
    have a := (congrArg coordinates firstPayload).trans (leftAt (leftWord.rightIndex edge))
    have b := (congrArg coordinates secondPayload).trans (leftAt (leftWord.leftIndex edge))
    have c := (congrArg coordinates thirdPayload).trans
      ((rightAt rightWord.first).trans (congrArg (fun endpoint : Subdivision.Endpoint =>
        (⟨(transverse.get (transverse.rightIndex strip)).parameter, endpoint.parameter⟩ : Canonical))
          rightWord.get_first))
    exact ⟨face, contains_at_face (fun label => coordinates (retained.vertices label)) retained.mesh face
      (retained.mesh.faces face).first (retained.mesh.faces face).second (retained.mesh.faces face).third
      _ _ _ point rfl a b c inside⟩

/-- The original retained row mesh covers its closed unit-square domain.

The actual transverse word supplies a bounded strip containing the
horizontal clock. The selected global face retains the three complete
original payloads and uses only their supplied domain coordinates.
-/
theorem covers_rectangle {crossDepth : Nat}
    (transverse : Subdivision.EndpointWord crossDepth
      ⟨0, by constructor <;> decide⟩ ⟨1, by constructor <;> decide⟩)
    (countRead : count = transverse.val.length)
    (original : Row) (same : retained.rowValues = original)
    (radialDepth : Fin count → Nat)
    (radialTimes : (row : Fin count) → Subdivision.EndpointWord (radialDepth row)
      ⟨0, by constructor <;> decide⟩ ⟨1, by constructor <;> decide⟩)
    (lengthRead : ∀ row, length original row = (radialTimes row).val.length)
    (coordinates : Payload → Canonical)
    (coordinateRead : ∀ row position, coordinates (read original row position) =
      ⟨(transverse.get (Fin.cast countRead row)).parameter,
        ((radialTimes row).get (Fin.cast (lengthRead row) position)).parameter⟩)
    (point : Canonical) (horizontal : 0 ≤ point.re ∧ point.re ≤ 1)
    (vertical : 0 ≤ point.im ∧ point.im ≤ 1) :
    ∃ face : Fin retained.faceCount,
      Triangle.Contains (coordinates (retained.vertices (retained.mesh.faces face).first))
        (coordinates (retained.vertices (retained.mesh.faces face).second))
        (coordinates (retained.vertices (retained.mesh.faces face).third)) point := by
  obtain ⟨strip, bounded⟩ := transverse.cover point.re horizontal
  exact retained.covers_strip transverse countRead original same radialDepth radialTimes lengthRead
    coordinates coordinateRead strip point bounded vertical

end Purelib.Topology.Mesh.IndexedQuadrilaterals.IndexedQuadrilateral.Rows.Triangulation

end
