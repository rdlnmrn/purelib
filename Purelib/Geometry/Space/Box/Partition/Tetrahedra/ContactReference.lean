module

public import Purelib.Geometry.Space.Box.Tetrahedra
public import Purelib.Geometry.Space.Metric
public import Purelib.Data.Fin
public import Purelib.Geometry.Space.Tetrahedron.CommonFace.Proposal.Automatic
import Purelib.Data.Rat.Fraction.Arithmetic

/-! # Unit contact patterns of two original staircase cells -/

namespace Purelib.Geometry.Space.Box.Partition.Tetrahedra.ContactReference

open Purelib.Data.Fin (Bijection)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Interval (Bounds)
open Purelib.Geometry.Space.Metric (Plane3)
open Purelib.Geometry.Space.Tetrahedron (CommonFace)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3

/-- The reference intervals for an identical axis or a one-unit displacement in either direction. -/
@[expose] public def interval (relative : Fin 3) : Bounds :=
  Fin.cases ⟨0, 1, by decide +kernel⟩
    (Fin.cases ⟨1, 2, by decide +kernel⟩ (fun _ => ⟨-1, 0, by decide +kernel⟩)) relative

/-- The fixed first reference box for the original contact candidate. -/
@[expose] public def firstBox : Box := ⟨fun _ => interval 0⟩

/-- Read the three relative intervals of the actual candidate's last reference box. -/
@[expose] public def lastBox (x y z : Fin 3) : Box :=
  ⟨fun axis => interval (Fin.cases x (Fin.cases y (fun _ => z)) axis)⟩

set_option genInjectivity false in
/-- Candidate vertex orders and plane coefficients reusable for each original contact pattern. -/
public structure Proposal where
  /-- Reference vertex pairing. -/
  order : Bijection 4 4
  /-- Exactly the reference matches checked on the actual original vertices. -/
  shared : Fin 4 → Bool
  /-- The supporting plane in the reference coordinates. -/
  plane : Plane3 Rational
  /-- A strict upper bound on the affine reading with every reference coordinate between zero and one. -/
  magnitude : Rational

/-- Evaluate one finite affine plane on an original rational spatial vertex. -/
@[expose] public def reading (plane : Plane3 Rational) (point : Vector3 Rational) : Rational :=
  plane.normal.dot point + plane.constant

/-- Strict coefficient magnitude for evaluating an affine plane on the unit box. -/
@[expose] public def magnitude (plane : Plane3 Rational) : Rational :=
  1 + Purelib.Data.Rat.Fraction.abs plane.constant + Purelib.Data.Rat.Fraction.abs plane.normal.t +
    Purelib.Data.Rat.Fraction.abs plane.normal.r + Purelib.Data.Rat.Fraction.abs plane.normal.s

/-- Compute one candidate in the unit-grid reference. -/
@[expose] public def proposal (x y z : Fin 3) (left right : Fin 6) : Proposal :=
  let first := firstBox
  let last := lastBox x y z
  let proposal := CommonFace.Proposal.automatic (first.tetrahedronVertices left) (last.tetrahedronVertices right)
  let plane := (List.ofFn proposal.planes).foldl (fun saved plane =>
    ⟨saved.normal.add plane.normal, saved.constant + plane.constant⟩) ⟨⟨0, 0, 0⟩, 0⟩
  ⟨proposal.order, proposal.shared, plane, magnitude plane⟩

/-- The original reference plane weakly separates both vertex banks and strictly separates unshared pairs. -/
@[expose] public def Signs (saved : Proposal) (first last : Fin 4 → Vector3 Rational) : Prop :=
  ∀ slot,
    let below := reading saved.plane (first slot)
    let above := reading saved.plane (last (saved.order.forward slot))
    below ≤ 0 ∧ 0 ≤ above ∧ (saved.shared slot = false → below < 0 ∧ 0 < above)

/-- Replay the exact signs using the four original first slots and their retained matches. -/
public instance (saved : Proposal) (first last : Fin 4 → Vector3 Rational) :
    Decidable (Signs saved first last) := by
  unfold Signs
  infer_instance

/-- The finite candidate's signs on its two actual reference tetrahedra. -/
@[expose] public def signed (x y z : Fin 3) (left right : Fin 6) : Prop :=
  Signs (proposal x y z left right)
    (firstBox.tetrahedronVertices left) ((lastBox x y z).tetrahedronVertices right)

/-- Check the actual generated candidate at all four original reference vertex pairs. -/
public instance (x y z : Fin 3) (left right : Fin 6) : Decidable (signed x y z left right) := by
  unfold signed
  infer_instance

/-- The candidate's coefficient magnitude is built from exactly its retained plane. -/
public theorem proposal_magnitude (x y z : Fin 3) (left right : Fin 6) :
    (proposal x y z left right).magnitude = magnitude (proposal x y z left right).plane := by
  unfold proposal
  rfl

/-- Each reference mask entry reads the original position match in the candidate's retained order. -/
public theorem proposal_shared (x y z : Fin 3) (left right : Fin 6) (slot : Fin 4) :
    (proposal x y z left right).shared slot =
      decide (firstBox.tetrahedronVertices left slot =
        (lastBox x y z).tetrahedronVertices right ((proposal x y z left right).order.forward slot)) := by
  exact CommonFace.Proposal.automatic_shared (firstBox.tetrahedronVertices left)
    ((lastBox x y z).tetrahedronVertices right) slot

end Purelib.Geometry.Space.Box.Partition.Tetrahedra.ContactReference
