module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Embedding
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Lift
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Algebra.FiniteSum.Fin.Rational
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Data.Fin.Check
import Purelib.Data.Rat.Fraction.Order.Arithmetic

/-! # Active original ambient edges of a convex section point -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift

open Purelib.Algebra.FiniteSum.Fin
open Purelib.Algebra.FiniteSum.Fin.Rational (entry_le_sum)
open Purelib.Algebra.FiniteSum.Rational.Order.IndexedBudget (sumFin_le)
open Purelib.Data.Fin (Check divNat divNat_mkDivMod modNat modNat_mkDivMod mkDivMod_divNat_modNat)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Box.Partition.Tetrahedra (vertices vertices_mkDivMod)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {firstFace lastFace : Fin prepared.flat.faceCount}
  {firstWeights lastWeights : Fin 3 → Rational}

/-- Read the actual emitted section corner key of the retained original local face. -/
@[expose] public def sectionKey (lifted : FaceLift prepared firstFace firstWeights) (slot : Fin 3) :
    EdgeRoot prepared.samples.values.get :=
  (prepared.inventories.get lifted.cell).keys lifted.face slot

/-- The local section key is exactly the corresponding original global face key. -/
public theorem sectionKey_eq (lifted : FaceLift prepared firstFace firstWeights) (slot : Fin 3) :
    lifted.sectionKey slot = prepared.flat.source firstFace slot :=
  (congrFun (prepared.flat.position lifted.cell lifted.face).property.1 slot).symm.trans
    (congrArg (fun index => prepared.flat.source index slot) lifted.index_eq)

/-- An original ambient index is active exactly when some positive edge-root corner contributes to it. -/
public theorem ambientWeight_pos_iff (lifted : FaceLift prepared firstFace firstWeights) (vertex : Fin 4) :
    0 < lifted.point.weight vertex ↔ ∃ slot, 0 < firstWeights slot ∧
      0 < ((prepared.inventories.get lifted.cell).originalCorner lifted.face slot).weight vertex := by
  let corner := fun slot => (prepared.inventories.get lifted.cell).originalCorner lifted.face slot
  let terms := fun slot => lifted.coordinates.val slot * (corner slot).weight vertex
  have weak (slot : Fin 3) : 0 ≤ terms slot :=
    Arithmetic.mul_nonneg_direct (lifted.coordinates.property.1 slot) ((corner slot).nonnegative vertex)
  have total : sumFin terms = lifted.point.weight vertex := lifted.coordinates.property.2.2 vertex
  constructor
  · intro active
    match Check.check (fun slot => terms slot ≤ 0) with
    | .valid zero =>
      have vanishes := sumFin_le zero
      rw [total, sumFin_zero] at vanishes
      exact (active.trans_le vanishes).false.elim
    | .invalid slot found =>
      have positive := Arithmetic.lt_of_not_ge_direct found
      have readWeight : 0 < lifted.coordinates.val slot := by
        if pos : 0 < lifted.coordinates.val slot then exact pos
        else
          have zero := Basic.le_antisymm _ _ (Arithmetic.le_of_not_gt_direct pos) (lifted.coordinates.property.1 slot)
          change 0 < lifted.coordinates.val slot * (corner slot).weight vertex at positive
          rw [zero, zero_mul] at positive
          exact positive.false.elim
      have readCorner : 0 < (corner slot).weight vertex := by
        if pos : 0 < (corner slot).weight vertex then exact pos
        else
          have zero := Basic.le_antisymm _ _ (Arithmetic.le_of_not_gt_direct pos) ((corner slot).nonnegative vertex)
          change 0 < lifted.coordinates.val slot * (corner slot).weight vertex at positive
          rw [zero, mul_zero] at positive
          exact positive.false.elim
      exact ⟨slot, readWeight.trans_eq (lifted.weights_eq slot), readCorner⟩
  · rintro ⟨slot, active, weight⟩
    have positive : 0 < terms slot := Arithmetic.mul_pos_direct
      (active.trans_eq (lifted.weights_eq slot).symm) weight
    exact positive.trans_le ((entry_le_sum terms weak slot).trans_eq total)

/-- Any positive corner coefficient makes both of its exact original ambient edge endpoints active. -/
public theorem activeKey_endpoints (lifted : FaceLift prepared firstFace firstWeights) (slot : Fin 3)
    (active : 0 < firstWeights slot) :
    let key := lifted.sectionKey slot
    ∃ first last : Fin 4,
      key.val.start = prepared.ambient.proposal.corner lifted.cell first ∧
      key.val.finish = prepared.ambient.proposal.corner lifted.cell last ∧
      0 < lifted.point.weight first ∧ 0 < lifted.point.weight last := by
  obtain ⟨first, last, starts, ends, firstPos, lastPos, _⟩ :=
    prepared.originalCorner_support lifted.cell lifted.face slot
  exact ⟨first, last, starts, ends, (lifted.ambientWeight_pos_iff first).mpr ⟨slot, active, firstPos⟩,
    (lifted.ambientWeight_pos_iff last).mpr ⟨slot, active, lastPos⟩⟩

/-- An active ambient vertex is an endpoint of some actual positive original root corner. -/
public theorem activeKey_at (lifted : FaceLift prepared firstFace firstWeights) (vertex : Fin 4)
    (active : 0 < lifted.point.weight vertex) :
    ∃ (slot : Fin 3) (first last : Fin 4), let key := lifted.sectionKey slot
      0 < firstWeights slot ∧
      key.val.start = prepared.ambient.proposal.corner lifted.cell first ∧
      key.val.finish = prepared.ambient.proposal.corner lifted.cell last ∧
      0 < lifted.point.weight first ∧ 0 < lifted.point.weight last ∧ (vertex = first ∨ vertex = last) := by
  obtain ⟨slot, weight, cornerActive⟩ := (lifted.ambientWeight_pos_iff vertex).mp active
  obtain ⟨first, last, starts, ends, firstPos, lastPos, supported⟩ :=
    prepared.originalCorner_support lifted.cell lifted.face slot
  exact ⟨slot, first, last, weight, starts, ends,
    (lifted.ambientWeight_pos_iff first).mpr ⟨slot, weight, firstPos⟩,
    (lifted.ambientWeight_pos_iff last).mpr ⟨slot, weight, lastPos⟩, supported vertex cornerActive.ne'⟩

/-- The actual barycentric point reads the same position in the original packed tetrahedron. -/
public theorem packedPosition_eq (lifted : FaceLift prepared firstFace firstWeights) :
    lifted.point.position (vertices input.partition lifted.cell) = prepared.linearPosition firstFace firstWeights :=
  (congrArg lifted.point.position ((congrArg (vertices input.partition)
    (mkDivMod_divNat_modNat lifted.cell)).symm.trans (vertices_mkDivMod _ _ _))).trans lifted.linearPosition_eq

/-- Coincident original section points have the same ambient coefficient at each checked matched index. -/
public theorem coincidentWeight_eq (first : FaceLift prepared firstFace firstWeights)
    (last : FaceLift prepared lastFace lastWeights)
    (same : prepared.linearPosition firstFace firstWeights = prepared.linearPosition lastFace lastWeights)
    (slot : Fin 4) :
    first.point.weight slot = last.point.weight ((prepared.checkedFaces first.cell last.cell).order.forward slot) :=
  prepared.commonAmbientWeights first.cell last.cell
    (first.packedPosition_eq.trans (same.trans last.packedPosition_eq.symm)) slot

/-- A positive original coefficient identifies the same checked ambient vertex at a coincident section point. -/
public theorem coincidentAmbient_eq (first : FaceLift prepared firstFace firstWeights)
    (last : FaceLift prepared lastFace lastWeights)
    (same : prepared.linearPosition firstFace firstWeights = prepared.linearPosition lastFace lastWeights)
    (slot : Fin 4) (active : 0 < first.point.weight slot) :
    prepared.ambient.proposal.corner first.cell slot = prepared.ambient.proposal.corner last.cell
      ((prepared.checkedFaces first.cell last.cell).order.forward slot) :=
  prepared.ambient.corner_eq_of_position_eq first.cell last.cell slot _
    ((prepared.checkedFaces first.cell last.cell).active_vertex_eq
      (first.packedPosition_eq.trans (same.trans last.packedPosition_eq.symm)) slot active.ne')

/-- The original signed sample at the retained tetrahedron's ambient vertex. -/
@[expose] public def ambientValue (lifted : FaceLift prepared firstFace firstWeights) (vertex : Fin 4) : Rational :=
  prepared.samples.values.get (prepared.ambient.proposal.corner lifted.cell vertex)

/-- An active original local coefficient has the indicated strict sample sign. -/
@[expose] public def ActiveSign (lifted : FaceLift prepared firstFace firstWeights) (positive : Bool)
    (vertex : Fin 4) : Prop :=
  0 < lifted.point.weight vertex ∧
    if positive then 0 < lifted.ambientValue vertex else lifted.ambientValue vertex < 0

/-- At most one active original vertex has the indicated strict sample sign. -/
public abbrev UniqueActiveSign (lifted : FaceLift prepared firstFace firstWeights) (positive : Bool) :=
  ∀ first last, lifted.ActiveSign positive first → lifted.ActiveSign positive last → first = last

/-- Four mutually distinct original tetrahedron indices include any supplied original index. -/
private theorem four_hits (missing a b c d : Fin 4) (ab : a ≠ b) (cd : c ≠ d)
    (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) :
    a = missing ∨ b = missing ∨ c = missing ∨ d = missing :=
  (by decide +kernel : ∀ missing a b c d : Fin 4, a ≠ b → c ≠ d →
    a ≠ c → a ≠ d → b ≠ c → b ≠ d → a = missing ∨ b = missing ∨ c = missing ∨ d = missing)
    missing a b c d ab cd ac ad bc bd

/-- A zero ambient coefficient leaves at most one vertex active on at least one of the two strict sign sides. -/
public theorem uniqueActiveSign_of_zero (lifted : FaceLift prepared firstFace firstWeights) (missing : Fin 4)
    (zero : lifted.point.weight missing = 0) : lifted.UniqueActiveSign false ∨ lifted.UniqueActiveSign true := by
  let passes (pair : Fin (4 * 4)) := lifted.ActiveSign false (divNat pair) →
    lifted.ActiveSign false (modNat pair) → divNat pair = modNat pair
  let _ : DecidablePred passes := fun pair => by unfold passes ActiveSign; infer_instance
  match Check.check passes with
  | .valid all =>
    apply Or.inl
    intro a b first last
    have original := all (Fin.mkDivMod a b)
    unfold passes at original
    rw [divNat_mkDivMod, modNat_mkDivMod] at original
    exact original first last
  | .invalid pair missingPair =>
    let a := divNat pair
    let b := modNat pair
    have both : lifted.ActiveSign false a ∧ lifted.ActiveSign false b := by
      let _ (vertex : Fin 4) : Decidable (lifted.ActiveSign false vertex) := by unfold ActiveSign; infer_instance
      if both : lifted.ActiveSign false a ∧ lifted.ActiveSign false b then exact both
      else exact (missingPair fun left right => (both ⟨left, right⟩).elim).elim
    have ab : a ≠ b := fun equality => missingPair (fun _ _ => equality)
    apply Or.inr
    intro c d first last
    if same : c = d then exact same
    else
      have opposite {negative positive : Fin 4} (neg : lifted.ActiveSign false negative)
          (pos : lifted.ActiveSign true positive) : negative ≠ positive := by
        intro same
        cases same
        exact neg.2.2 pos.2.le
      have hit := four_hits missing a b c d ab same (opposite both.1 first) (opposite both.1 last)
        (opposite both.2 first) (opposite both.2 last)
      have cannot {vertex : Fin 4} (active : 0 < lifted.point.weight vertex) (same : vertex = missing) : False :=
        ((active.trans_eq ((congrArg lifted.point.weight same).trans zero)).false)
      exact (hit.elim (cannot both.1.1) (fun rest =>
        rest.elim (cannot both.2.1) (fun remaining => remaining.elim (cannot first.1) (cannot last.1)))).elim

/-- A single active sign class matches every positive original section root across a spatial coincidence.

The retained checked ambient vertex correspondence transports the two
original endpoint labels. At the end of opposite sign, the second row
must receive positive mass from an actual original corner. Uniqueness
on the other sign side identifies its same directed root.
-/
public theorem activeKey_matches_of_uniqueSign (first : FaceLift prepared firstFace firstWeights)
    (last : FaceLift prepared lastFace lastWeights)
    (same : prepared.linearPosition firstFace firstWeights = prepared.linearPosition lastFace lastWeights)
    (unique : first.UniqueActiveSign false ∨ first.UniqueActiveSign true)
    (slot : Fin 3) (positive : 0 < firstWeights slot) :
    ∃ other : Fin 3, 0 < lastWeights other ∧ first.sectionKey slot = last.sectionKey other := by
  let order := (prepared.checkedFaces first.cell last.cell).order
  let ambient := prepared.ambient.proposal.corner
  let sample := prepared.samples.values.get
  let leftKey := first.sectionKey slot
  obtain ⟨start, finish, leftStart, leftEnd, startActive, finishActive⟩ := first.activeKey_endpoints slot positive
  have leftNeg : first.ambientValue start < 0 :=
    Eq.mp (congrArg (fun index => sample index < 0) leftStart) leftKey.property.1
  have leftPos : 0 < first.ambientValue finish :=
    Eq.mp (congrArg (fun index => 0 < sample index) leftEnd) leftKey.property.2
  have forward (vertex : Fin 4) (active : 0 < first.point.weight vertex) :
      0 < last.point.weight (order.forward vertex) := active.trans_eq (first.coincidentWeight_eq last same vertex)
  have backward (vertex : Fin 4) (active : 0 < last.point.weight vertex) :
      0 < first.point.weight (order.backward vertex) := by
    have read := first.coincidentWeight_eq last same (order.backward vertex)
    change first.point.weight (order.backward vertex) =
      last.point.weight (order.forward (order.backward vertex)) at read
    rw [order.forward_backward] at read
    exact active.trans_eq read.symm
  have own (vertex : Fin 4) (active : 0 < last.point.weight vertex) :
      ambient first.cell (order.backward vertex) = ambient last.cell vertex := by
    have read := first.coincidentAmbient_eq last same (order.backward vertex) (backward vertex active)
    change ambient first.cell (order.backward vertex) =
      ambient last.cell (order.forward (order.backward vertex)) at read
    rwa [order.forward_backward] at read
  rcases unique with negative | positive
  · obtain ⟨other, initial, terminal, active, rightStart, rightEnd, initialActive, _, location⟩ :=
      last.activeKey_at (order.forward finish) (forward finish finishActive)
    let rightKey := last.sectionKey other
    have shared := first.coincidentAmbient_eq last same finish finishActive
    have ends : leftKey.val.finish = rightKey.val.finish := by
      have notStart : order.forward finish ≠ initial := by
        intro bad
        have wrong := leftEnd.trans (shared.trans ((congrArg (ambient last.cell) bad).trans rightStart.symm))
        exact rightKey.property.1.2 (Eq.mp (congrArg (fun index => 0 ≤ sample index) wrong) leftKey.property.2.le)
      exact leftEnd.trans (shared.trans ((congrArg (ambient last.cell) (location.resolve_left notStart)).trans
        rightEnd.symm))
    have rightNeg : first.ambientValue (order.backward initial) < 0 := by
      exact Eq.mp (congrArg (fun index => sample index < 0)
        (rightStart.trans (own initial initialActive).symm)) rightKey.property.1
    have picks := negative start (order.backward initial) ⟨startActive, leftNeg⟩
      ⟨backward initial initialActive, rightNeg⟩
    have starts := leftStart.trans ((congrArg (ambient first.cell) picks).trans
      ((own initial initialActive).trans rightStart.symm))
    exact ⟨other, active, MeshProposal.sameKey_eq ⟨starts, ends⟩⟩
  · obtain ⟨other, initial, terminal, active, rightStart, rightEnd, _, terminalActive, location⟩ :=
      last.activeKey_at (order.forward start) (forward start startActive)
    let rightKey := last.sectionKey other
    have shared := first.coincidentAmbient_eq last same start startActive
    have starts : leftKey.val.start = rightKey.val.start := by
      have notEnd : order.forward start ≠ terminal := by
        intro bad
        have wrong := leftStart.trans (shared.trans ((congrArg (ambient last.cell) bad).trans rightEnd.symm))
        exact leftKey.property.1.2 (Eq.mp (congrArg (fun index => 0 ≤ sample index) wrong.symm) rightKey.property.2.le)
      exact leftStart.trans (shared.trans ((congrArg (ambient last.cell) (location.resolve_right notEnd)).trans
        rightStart.symm))
    have rightPos : 0 < first.ambientValue (order.backward terminal) := by
      exact Eq.mp (congrArg (fun index => 0 < sample index)
        (rightEnd.trans (own terminal terminalActive).symm)) rightKey.property.2
    have picks := positive finish (order.backward terminal) ⟨finishActive, leftPos⟩
      ⟨backward terminal terminalActive, rightPos⟩
    have ends := leftEnd.trans ((congrArg (ambient first.cell) picks).trans
      ((own terminal terminalActive).trans rightEnd.symm))
    exact ⟨other, active, MeshProposal.sameKey_eq ⟨starts, ends⟩⟩

/-- Coincident points with an inactive ambient vertex have the same positively weighted section keys. -/
public theorem activeKeys_agree_of_zero (first : FaceLift prepared firstFace firstWeights)
    (last : FaceLift prepared lastFace lastWeights)
    (same : prepared.linearPosition firstFace firstWeights = prepared.linearPosition lastFace lastWeights)
    (missing : Fin 4) (zero : first.point.weight missing = 0) :
    (∀ slot, 0 < firstWeights slot →
      ∃ other, 0 < lastWeights other ∧ first.sectionKey slot = last.sectionKey other) ∧
    (∀ slot, 0 < lastWeights slot →
      ∃ other, 0 < firstWeights other ∧ last.sectionKey slot = first.sectionKey other) := by
  have aligned := first.coincidentWeight_eq last same missing
  exact ⟨first.activeKey_matches_of_uniqueSign last same (first.uniqueActiveSign_of_zero missing zero),
    last.activeKey_matches_of_uniqueSign first same.symm (last.uniqueActiveSign_of_zero _
      (aligned.symm.trans zero))⟩

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift
