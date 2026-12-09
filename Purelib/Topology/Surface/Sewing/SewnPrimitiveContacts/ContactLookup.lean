module

public import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts
import Purelib.Geometry.Rational.Affine.Triangle.Parameters

/-! # Locate a junction on the exact two signed occurrences of a native contact -/

namespace Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts.SourceContact

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational
open Purelib.Topology.Polygon.Stokes (OrientedTriangle)

variable {vertexCount faceCount : Nat} {faces : Fin faceCount → OrientedTriangle vertexCount}

/-- Whether the two actual contact faces occur in the given order. -/
@[expose] public def Ordered (contact : SourceContact faces) (first last : Fin faceCount) : Bool → Prop
  | false => contact.left.source = first ∧ contact.right.source = last
  | true => contact.right.source = first ∧ contact.left.source = last

/-- A junction keeps its original contact direction and the canonical first-side clock.

The clock refers to the same first signed source even when the
geometric path enters through the second original face.
-/
@[expose] public def AtPoint (contact : SourceContact faces) (coordinates : Fin vertexCount → Canonical)
    (first last : Fin faceCount) (point : Canonical) :=
  {reading : Bool × Rational //
    let edge := contact.left.project faces
    contact.Ordered first last reading.1 ∧ (0 ≤ reading.2 ∧ reading.2 ≤ 1) ∧
      Affine.line (coordinates edge.start) (coordinates edge.finish - coordinates edge.start) reading.2 = point}

/-- Locate a supplied junction using the original face indices and exact affine edge solver.

The two ordered face cases are checked first, so an unrelated contact
does not normalize any clock. Rejection rules out this exact requested
junction on the given stored contact.
-/
public def locatePoint (contact : SourceContact faces) (coordinates : Fin vertexCount → Canonical)
    (first last : Fin faceCount) (point : Canonical) :
    PSum (contact.AtPoint coordinates first last point)
      (∀ _ : contact.AtPoint coordinates first last point, False) := by
  have order : PSum {reversed : Bool // contact.Ordered first last reversed}
      (∀ reversed, ¬contact.Ordered first last reversed) := by
    if forward : contact.left.source = first ∧ contact.right.source = last then
      exact .inl ⟨false, forward⟩
    else if backward : contact.right.source = first ∧ contact.left.source = last then
      exact .inl ⟨true, backward⟩
    else
      exact .inr (fun reversed => Bool.rec forward backward reversed)
  cases order with
  | inr excluded =>
      exact .inr (fun reading => excluded reading.val.1 reading.property.1)
  | inl ordered =>
      let edge := contact.left.project faces
      let first := coordinates edge.start
      let last := coordinates edge.finish
      cases Affine.Triangle.locateSide first last point with
      | inl found => exact .inl ⟨(ordered.val, found.val), ordered.property, found.property⟩
      | inr excluded =>
          exact .inr (fun reading => excluded ⟨reading.val.2, reading.property.2⟩)

/-- Read the first original candidate that realizes the requested directed junction.

A successful lookup retains the same complete entry and its certified
clock. Exhaustion rejects every examined occurrence independently of
other atlas candidates that were outside the supplied finite prefix.
-/
public def locateFirst {Item : Type} (sourceOf : Item → SourceContact faces)
    (coordinates : Fin vertexCount → Canonical) (first last : Fin faceCount) (point : Canonical) :
    (entries : List Item) →
      PSum ((entry : {value : Item // value ∈ entries}) × (sourceOf entry.val).AtPoint coordinates first last point)
        (∀ entry ∈ entries, ∀ _ : (sourceOf entry).AtPoint coordinates first last point, False)
  | [] => .inr (fun _ member => (List.not_mem_nil member).elim)
  | head :: tail =>
      match (sourceOf head).locatePoint coordinates first last point with
      | .inl checked => .inl ⟨⟨head, List.mem_cons_self⟩, checked⟩
      | .inr rejected =>
          match locateFirst sourceOf coordinates first last point tail with
          | .inl checked =>
              .inl ⟨⟨checked.1.val, List.mem_cons_of_mem head checked.1.property⟩, checked.2⟩
          | .inr exhausted => .inr (by
              intro entry member reading
              cases member with
              | head => exact rejected reading
              | tail _ remaining => exact exhausted entry remaining reading)

end Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts.SourceContact
