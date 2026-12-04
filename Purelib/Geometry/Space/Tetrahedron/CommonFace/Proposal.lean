module

public import Purelib.Geometry.Space.Tetrahedron.CommonFace
public import Purelib.Data.Vector.Dependent

/-!
# Checking proposed tetrahedral intersections

Each submitted plane is checked against both original vertex families.
The same retained plane checks then justify the matched vertex and
strict separation obligations at every original index.
-/

namespace Purelib.Geometry.Space.Tetrahedron.CommonFace

open Purelib.Data.Fin (Bijection Check)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Space.Metric (Plane3)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3

set_option genInjectivity false in
/-- A proposed vertex match and finite plane bank for two original tetrahedra. -/
public structure Proposal (first last : Fin 4 → Vector3 Rational) where
  /-- The proposed bijection from first to last vertex indices. -/
  order : Bijection 4 4
  /-- The proposed shared vertices in the first order. -/
  shared : Fin 4 → Bool
  /-- The number of submitted separating planes. -/
  planeCount : Nat
  /-- The original submitted planes. -/
  planes : Fin planeCount → Plane3 Rational

namespace Proposal

variable {first last : Fin 4 → Vector3 Rational}

/-- Each submitted plane retains its actual check on both original tetrahedra. -/
public abbrev Attempt (proposal : Proposal first last) :=
  DependentVector (fun index => Separation.Outcome first last (proposal.planes index))

/-- Check each submitted plane once, retaining every original result. -/
public def inspect (proposal : Proposal first last) : proposal.Attempt :=
  DependentVector.ofFn fun index => Separation.check first last (proposal.planes index)

/-- Read the verified plane bank from the exact original checks. -/
public def checkedPlanes {proposal : Proposal first last} (attempt : proposal.Attempt)
    (accepted : ∀ index, (attempt.get index).Accepted) : Fin proposal.planeCount → Separation first last :=
  fun index => ((attempt.get index).checkedPlane (accepted index)).val

set_option genInjectivity false in
/-- The matched face or the original condition that prevented certification. -/
public inductive Outcome (proposal : Proposal first last) (attempt : proposal.Attempt) where
  /-- The certified face retains the actual submitted indices and shared vertices. -/
  | certified (face : CommonFace first last) (order_eq : face.order = proposal.order)
      (shared_eq : ∀ index, face.shared index = proposal.shared index)
  /-- The retained plane check identifies a violated original vertex comparison. -/
  | rejectedPlane (index : Fin proposal.planeCount) (rejected : ¬ (attempt.get index).Accepted)
  /-- All planes checked, and an original matching or separation obligation remains unresolved. -/
  | unresolvedVertex (accepted : ∀ index, (attempt.get index).Accepted) (index : Fin 4)
      (unresolved : ¬ Obligation proposal.order proposal.shared (checkedPlanes attempt accepted) index)

namespace Outcome

variable {proposal : Proposal first last} {attempt : proposal.Attempt}

/-- A successful outcome identifies a certified intersection of the original tetrahedra. -/
@[expose] public def Accepted : Outcome proposal attempt → Prop
  | .certified _ _ _ => True
  | .rejectedPlane _ _ => False
  | .unresolvedVertex _ _ _ => False

/-- Decide acceptance using the retained original result. -/
public instance (outcome : Outcome proposal attempt) : Decidable outcome.Accepted := by
  cases outcome
  · exact isTrue True.intro
  · exact isFalse id
  · exact isFalse id

/-- Read the certified face with its exact submitted order and vertex selection. -/
public def checkedFace (outcome : Outcome proposal attempt) (accepted : outcome.Accepted) :
    { face : CommonFace first last // face.order = proposal.order ∧
      ∀ index, face.shared index = proposal.shared index } :=
  match outcome with
  | .certified face order shared => ⟨face, order, shared⟩
  | .rejectedPlane _ _ => False.elim accepted
  | .unresolvedVertex _ _ _ => False.elim accepted

end Outcome

/-- Verify the original matching using exactly the accepted plane checks. -/
public def verify {proposal : Proposal first last} (attempt : proposal.Attempt) : Outcome proposal attempt :=
  match Check.check (fun index => (attempt.get index).Accepted) with
  | .invalid index rejected => .rejectedPlane index rejected
  | .valid accepted =>
    let planes := checkedPlanes attempt accepted
    match CommonFace.check proposal.order proposal.shared planes with
    | .invalid index unresolved => .unresolvedVertex accepted index unresolved
    | .valid checked =>
      .certified (CommonFace.ofChecked proposal.order proposal.shared planes checked)
        (CommonFace.ofChecked_order _ _ _ _) (CommonFace.ofChecked_shared _ _ _ _)

/-- Plane signs and exact matched positions imply acceptance of the actual finite proposal check.

Every strict witness reads an original submitted plane. The theorem
uses the unchanged inspection outcome and its exact submitted plane
identity when establishing each original vertex obligation.
-/
public theorem verify_inspect_accepted (proposal : Proposal first last)
    (below : ∀ plane index, (proposal.planes plane).normal.dot (first index) +
      (proposal.planes plane).constant ≤ 0)
    (above : ∀ plane index, 0 ≤ (proposal.planes plane).normal.dot (last index) +
      (proposal.planes plane).constant)
    (position : ∀ index, proposal.shared index = true → first index = last (proposal.order.forward index))
    (firstStrict : ∀ index, proposal.shared index = false → ∃ plane,
      (proposal.planes plane).normal.dot (first index) + (proposal.planes plane).constant < 0)
    (lastStrict : ∀ index, proposal.shared index = false → ∃ plane,
      0 < (proposal.planes plane).normal.dot (last (proposal.order.forward index)) +
        (proposal.planes plane).constant) :
    (verify proposal.inspect).Accepted := by
  have accepted (index : Fin proposal.planeCount) : (proposal.inspect.get index).Accepted := by
    unfold inspect
    rw [DependentVector.ofFn_get]
    exact Separation.check_accepted _ (below index) (above index)
  unfold verify
  cases checked : Check.check (fun index => (proposal.inspect.get index).Accepted) with
  | invalid index rejected => exact (rejected (accepted index)).elim
  | valid checkedSigns =>
    let planes := checkedPlanes proposal.inspect checkedSigns
    cases checkedVertices : CommonFace.check proposal.order proposal.shared planes with
    | invalid index unresolved =>
      apply (unresolved ?_).elim
      cases shared : proposal.shared index with
      | true => exact Obligation.ofShared shared (position index shared)
      | false =>
        obtain ⟨firstPlane, firstSign⟩ := firstStrict index shared
        obtain ⟨lastPlane, lastSign⟩ := lastStrict index shared
        have plane_eq (slot : Fin proposal.planeCount) : (planes slot).plane = proposal.planes slot :=
          ((proposal.inspect.get slot).checkedPlane (checkedSigns slot)).property
        exact Obligation.ofOutside shared ⟨firstPlane, by rw [plane_eq]; exact firstSign⟩
          ⟨lastPlane, by rw [plane_eq]; exact lastSign⟩
    | valid checkedObligations =>
      dsimp only [planes] at checkedVertices
      dsimp only
      rw [checkedVertices]
      exact True.intro

end Proposal

end Purelib.Geometry.Space.Tetrahedron.CommonFace
