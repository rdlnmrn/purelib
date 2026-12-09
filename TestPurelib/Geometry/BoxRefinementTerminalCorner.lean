module

import Purelib.Geometry.Triangles.BoxRefinement.CornerClosure
import Purelib.Geometry.Triangles.BoxRefinement.RecoveryIncidence.BankSequence
meta import Purelib.Geometry.Triangles.BoxRefinement.RecoveryIncidence.BankSequence
import Purelib.Geometry.Triangles.SignedArea

/-! Ordinary-import side locations on the original faces of a terminal bank sequence. -/

namespace TestPurelib.Geometry.BoxRefinementTerminalCorner

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Gaussian
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Geometry.Triangles.Crossing.Chain (point)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)
open Purelib.Geometry.Triangles.SignedArea (coordinateTriangleArea)

/-- An arbitrary retained terminal sequence supplies the actual indexed face at the side point. -/
example {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} {retained : work.OriginalIncidenceWork}
    {faces : List CoordinateTriangle} {previous : Refinement triangle faces}
    {bank : retained.CurrentBank faces} {requests : List RecoveryBankRequest}
    (sequence : RecoveryBankSequence retained requests faces previous bank)
    (box : Box) (proper : box.Proper)
    (corners : ∀ i : Fin 4, FaceContains triangle (point (Corners.sideStart box i)))
    (side : Fin 4) (accuracy : Rational) (positive : 0 < accuracy) :
    let result := sequence.refinement.locate_cornerSide box proper corners side accuracy positive
    let selected := result.2.val
    sequence.faces[selected.faceIndex.val]'selected.faceIndex.isLt = selected.parent ∧
    box.StrictContains result.1.point ∧
    Purelib.Data.Rat.Fraction.abs (result.1.point.re - (cornerSidePoint box side sequence.faces).re) < accuracy ∧
    Purelib.Data.Rat.Fraction.abs (result.1.point.im - (cornerSidePoint box side sequence.faces).im) < accuracy ∧
    coordinateTriangleArea selected.parent.first selected.parent.second selected.parent.third ≠ 0 ∧
    FaceContains selected.parent (point (cornerSidePoint box side sequence.faces)) := by
  let result := sequence.refinement.locate_cornerSide box proper corners side accuracy positive
  exact ⟨result.2.val.face_at, result.2.property.1, result.2.property.2.2.1,
    result.2.property.2.2.2.1, result.2.property.2.2.2.2⟩

/-- A triangle enclosing the unit box. -/
private def enclosing : CoordinateTriangle := ⟨⟨0, 0⟩, ⟨3, 0⟩, ⟨0, 3⟩⟩

/-- The four actual box corners have weights in the enclosing triangle. -/
private theorem enclosingCorners : ∀ i : Fin 4, FaceContains enclosing (point (Corners.sideStart Box.unit i)) := by
  intro i
  refine Fin.cases ?_ (fun s => Fin.cases ?_ (fun s => Fin.cases ?_
    (fun s => Fin.cases ?_ (fun empty => Fin.elim0 empty) s) s) s) i
  · exact ⟨1, 0, 0, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨2 / 3, 1 / 3, 0, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨1 / 3, 1 / 3, 1 / 3, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨2 / 3, 0, 1 / 3, by decide, by decide, by decide, by decide, by decide⟩

/-- The initial retained incidence work has one original face and no cuts. -/
private def work : LineSequence [] [enclosing] := .nil

/-- The original refinement of the actual initial leaves. -/
private def previous : Refinement enclosing work.leaves := by
  simpa only [List.nil_append, List.append_nil] using work.refine [] [] .original

/-- A bounded request that stops with no strict crossings. -/
private def stopped := RecoveryBankSequence.build work.originalIncidenceWork
  [((⟨0, 0⟩, ⟨0, 0⟩), 0)] work.leaves previous work.originalIncidenceWork.currentBank

/-- info: ([Purelib.Geometry.Triangles.BoxRefinement.RecoveryBankStopKind.zero], 1) -/
#guard_msgs in
#eval (stopped.stops.map Prod.snd, stopped.remaining.length)

/-- The actual stopped refinement selects an original indexed face containing its side point. -/
example (side : Fin 4) :
    let result := stopped.refinement.locate_cornerSide Box.unit ⟨by decide, by decide⟩
      enclosingCorners side (1 / 10) (by decide)
    let selected := result.2.val
    stopped.faces[selected.faceIndex.val]'selected.faceIndex.isLt = selected.parent ∧
    coordinateTriangleArea selected.parent.first selected.parent.second selected.parent.third ≠ 0 ∧
    FaceContains selected.parent (point (cornerSidePoint Box.unit side stopped.faces)) := by
  let result := stopped.refinement.locate_cornerSide Box.unit ⟨by decide, by decide⟩
    enclosingCorners side (1 / 10) (by decide)
  exact ⟨result.2.val.face_at, result.2.property.2.2.2.2⟩

end TestPurelib.Geometry.BoxRefinementTerminalCorner
