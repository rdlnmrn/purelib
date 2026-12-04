module

public import Purelib.Geometry.Space.Tetrahedron.SeparatingPlane
public import Purelib.Data.Fin.Check
import Purelib.Algebra.FiniteSum.Bijection
import Purelib.Data.Rat.Fraction.Arithmetic

/-!
# Common faces of tetrahedra

The common vertices keep their original indices and exact positions.
Separating planes force the weights outside the common face to vanish
at every spatial point represented in both tetrahedra.
-/

namespace Purelib.Geometry.Space.Tetrahedron

open Purelib.Algebra.FiniteSum.Fin
open Purelib.Data.Fin (Bijection Check)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3

set_option genInjectivity false in
/-- Matching vertices and supporting-plane witnesses for the intersection of two tetrahedra. -/
public structure CommonFace (first last : Fin 4 → Vector3 Rational) where
  /-- Match the original first indices to the original last indices. -/
  order : Bijection 4 4
  /-- Select the common vertices in the first tetrahedron's order. -/
  shared : Fin 4 → Bool
  /-- The two spatial realizations of each selected vertex agree. -/
  vertex_eq : ∀ index, shared index = true → first index = last (order.forward index)
  /-- Each original first vertex outside the face has a strict separating plane. -/
  firstOutside : ∀ index, shared index = false → ∃ plane : Separation first last,
    plane.plane.normal.dot (first index) + plane.plane.constant < 0
  /-- Each matched last vertex outside the face has a strict separating plane. -/
  lastOutside : ∀ index, shared index = false → ∃ plane : Separation first last,
    0 < plane.plane.normal.dot (last (order.forward index)) + plane.plane.constant

namespace CommonFace

variable {first last : Fin 4 → Vector3 Rational}

/-- A shared index needs a position match. An unshared index needs a strict plane on each side. -/
@[expose] public def Obligation {count : Nat} (order : Bijection 4 4) (shared : Fin 4 → Bool)
    (planes : Fin count → Separation first last) (index : Fin 4) : Prop :=
  match shared index with
  | true => first index = last (order.forward index)
  | false =>
    (∃ plane : Fin count, (planes plane).plane.normal.dot (first index) + (planes plane).plane.constant < 0) ∧
    (∃ plane : Fin count,
      0 < (planes plane).plane.normal.dot (last (order.forward index)) + (planes plane).plane.constant)

/-- An exact shared vertex position pays its original matching obligation. -/
public theorem Obligation.ofShared {count : Nat} {order : Bijection 4 4} {shared : Fin 4 → Bool}
    {planes : Fin count → Separation first last} {index : Fin 4}
    (included : shared index = true) (matched : first index = last (order.forward index)) :
    Obligation order shared planes index := by
  rw [Obligation, included]
  exact matched

/-- The two strict original plane witnesses pay an unshared vertex obligation. -/
public theorem Obligation.ofOutside {count : Nat} {order : Bijection 4 4} {shared : Fin 4 → Bool}
    {planes : Fin count → Separation first last} {index : Fin 4} (excluded : shared index = false)
    (firstStrict : ∃ plane, (planes plane).plane.normal.dot (first index) + (planes plane).plane.constant < 0)
    (lastStrict : ∃ plane, 0 < (planes plane).plane.normal.dot (last (order.forward index)) +
      (planes plane).plane.constant) :
    Obligation order shared planes index := by
  rw [Obligation, excluded]
  exact ⟨firstStrict, lastStrict⟩

/-- Search the original finite plane bank for a witness. -/
@[expose] public def decideExists {count : Nat} (holds : Fin count → Prop) [DecidablePred holds] :
    Decidable (∃ plane, holds plane) :=
  match Check.check (fun plane => ¬ holds plane) with
  | .valid missing => isFalse (fun ⟨plane, found⟩ => missing plane found)
  | .invalid plane witness =>
    if found : holds plane then isTrue ⟨plane, found⟩ else False.elim (witness found)

/-- Verify the matched vertices and separating planes at each original first index. -/
@[expose] public def check {count : Nat} (order : Bijection 4 4) (shared : Fin 4 → Bool)
    (planes : Fin count → Separation first last) : Check (Obligation order shared planes) :=
  letI : DecidablePred (Obligation order shared planes) := fun index => by
    unfold Obligation
    cases shared index
    · letI := decideExists (fun plane =>
        (planes plane).plane.normal.dot (first index) + (planes plane).plane.constant < 0)
      letI := decideExists (fun plane =>
        0 < (planes plane).plane.normal.dot (last (order.forward index)) + (planes plane).plane.constant)
      infer_instance
    · infer_instance
  Check.check (Obligation order shared planes)

/-- Build a common face from the verified obligations of the original vertex matching and plane bank. -/
public def ofChecked {count : Nat} (order : Bijection 4 4) (shared : Fin 4 → Bool)
    (planes : Fin count → Separation first last) (checked : ∀ index, Obligation order shared planes index) :
    CommonFace first last where
  order := order
  shared := shared
  vertex_eq index inside := by
    have matchAt := checked index
    rw [Obligation, inside] at matchAt
    exact matchAt
  firstOutside index outside := by
    have separation := checked index
    rw [Obligation, outside] at separation
    obtain ⟨plane, strict⟩ := separation.1
    exact ⟨planes plane, strict⟩
  lastOutside index outside := by
    have separation := checked index
    rw [Obligation, outside] at separation
    obtain ⟨plane, strict⟩ := separation.2
    exact ⟨planes plane, strict⟩

/-- The checked face uses the submitted vertex order. -/
public theorem ofChecked_order {count : Nat} (order : Bijection 4 4) (shared : Fin 4 → Bool)
    (planes : Fin count → Separation first last) (checked : ∀ index, Obligation order shared planes index) :
    (ofChecked order shared planes checked).order = order := (rfl)

/-- The checked face uses the submitted selection at each original index. -/
public theorem ofChecked_shared {count : Nat} (order : Bijection 4 4) (shared : Fin 4 → Bool)
    (planes : Fin count → Separation first last) (checked : ∀ index, Obligation order shared planes index)
    (index : Fin 4) : (ofChecked order shared planes checked).shared index = shared index := (rfl)

/-- A common spatial point has zero first weight at an unshared vertex. -/
public theorem firstWeight_eq_zero (face : CommonFace first last) {left right : Barycentric}
    (common : left.position first = right.position last) (index : Fin 4) (outside : face.shared index = false) :
    left.weight index = 0 := by
  obtain ⟨plane, strict⟩ := face.firstOutside index outside
  exact plane.firstWeight_eq_zero common index strict

/-- A common spatial point has zero last weight at the matched unshared vertex. -/
public theorem lastWeight_eq_zero (face : CommonFace first last) {left right : Barycentric}
    (common : left.position first = right.position last) (index : Fin 4) (outside : face.shared index = false) :
    right.weight (face.order.forward index) = 0 := by
  obtain ⟨plane, strict⟩ := face.lastOutside index outside
  exact plane.lastWeight_eq_zero common (face.order.forward index) strict

/-- Every active first weight selects a matched spatial vertex. -/
public theorem active_vertex_eq (face : CommonFace first last) {left right : Barycentric}
    (common : left.position first = right.position last) (index : Fin 4) (active : left.weight index ≠ 0) :
    first index = last (face.order.forward index) := by
  cases shared : face.shared index with
  | false => exact False.elim (active (face.firstWeight_eq_zero common index shared))
  | true => exact face.vertex_eq index shared

/-- Read the original last weights in the first tetrahedron's index order. -/
public def reindexLast (face : CommonFace first last) (right : Barycentric) : Barycentric :=
  ⟨fun index => right.weight (face.order.forward index),
    fun index => right.nonnegative (face.order.forward index),
    (sumFin_bijection face.order right.weight).trans right.total⟩

/-- The reindexed weights use the original last weight at its matched vertex. -/
public theorem reindexLast_weight (face : CommonFace first last) (right : Barycentric) (index : Fin 4) :
    (face.reindexLast right).weight index = right.weight (face.order.forward index) := (rfl)

/-- A common point has the same affine reading of sampled vertex values after reindexing. -/
public theorem reindexLast_affine (face : CommonFace first last) {left right : Barycentric}
    (common : left.position first = right.position last) (reading : Vector3 Rational → Rational) :
    (face.reindexLast right).affine (fun index => reading (first index)) =
      right.affine (fun index => reading (last index)) := by
  calc
    _ = sumFin (fun index =>
        right.weight (face.order.forward index) * reading (last (face.order.forward index))) := by
      apply sumFin_congr
      intro index
      change right.weight (face.order.forward index) * reading (first index) = _
      cases shared : face.shared index with
      | false => rw [face.lastWeight_eq_zero common index shared, zero_mul, zero_mul]
      | true => rw [face.vertex_eq index shared]
    _ = _ := sumFin_bijection face.order (fun index => right.weight index * reading (last index))

/-- A common point retains its original position when its last weights are read in the first tetrahedron. -/
public theorem reindexLast_position (face : CommonFace first last) {left right : Barycentric}
    (common : left.position first = right.position last) :
    (face.reindexLast right).position first = right.position last :=
  Vector3.ext (face.reindexLast_affine common Vector3.t) (face.reindexLast_affine common Vector3.r)
    (face.reindexLast_affine common Vector3.s)

end CommonFace

end Purelib.Geometry.Space.Tetrahedron
