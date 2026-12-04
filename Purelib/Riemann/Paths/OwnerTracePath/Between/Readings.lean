module

public import Purelib.Riemann.Paths.OwnerTracePath.Between
public import Purelib.Riemann.Paths.OwnerTracePath.Split.Links
public import Purelib.Data.Vector.Dependent
import Purelib.Data.Gaussian.Basic
import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Riemann.Paths.OwnerTracePath
import Purelib.Riemann.Paths.OwnerTraceReadings
import Purelib.Data.Nat.Order
import Purelib.Riemann.RootContinuation.SquareRootTrace

/-! # Actual paired readings and checked edges of one supplied realization

Every bounded occurrence projects its original link, complete endpoint
reading objects and checked Edge from the GIVEN path/interior/Chain caches.
No Owner, tail, comparison, sample or link realization is constructed.
-/

public section

namespace Purelib.Riemann.Paths.OwnerTracePath.OwnerPath

open Purelib
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Riemann.Paths.OwnerTraceReadings (Owner)
open Purelib.Riemann.RootContinuation.SquareRootTrace (Chain Edge)
open Purelib.Data.Vector (DependentVector)

variable {polynomial : CoefficientPolynomial}

namespace InteriorReadings

/-- Read the SAME complete native object at one bounded original vertex, retaining the actual split suffix Owner. -/
@[expose] def atVertex : {start finish : Canonical} → {left : Owner (polynomial.eval start)} →
    {right : Owner (polynomial.eval finish)} → (path : OwnerPath polynomial start left finish right) →
    (initial : OwnerReading left) → (terminal : OwnerReading right) → (observed : InteriorReadings path) →
    (index : Fin (path.vertices.length + 1)) → OwnerReading (path.splitAt index.val).owner
  | _, _, _, _, .nil _ _, initial, _, _, index =>
      Fin.cases initial (fun impossible => Fin.elim0 impossible) index
  | _, _, _, _, .cons _ (.nil _ _), initial, terminal, _, index =>
      Fin.cases initial (Fin.cases terminal (fun impossible => Fin.elim0 impossible)) index
  | _, _, _, _, .cons _ (.cons following remaining), initial, terminal, observed, index =>
      Fin.cases initial
        (fun index => atVertex (.cons following remaining) observed.1.val terminal observed.2 index) index
termination_by structural _ _ _ _ path _ _ _ _ => path

/-- The first vertex reader retains the SAME complete supplied initial reading. -/
theorem atVertex_zero {start finish : Canonical} {left : Owner (polynomial.eval start)}
    {right : Owner (polynomial.eval finish)} (path : OwnerPath polynomial start left finish right)
    (initial : OwnerReading left) (terminal : OwnerReading right) (observed : InteriorReadings path) :
    atVertex path initial terminal observed 0 = initial := by
  cases path with
  | nil => rfl
  | cons link tail => cases tail <;> rfl

/-- The original checked-edge type for one bounded pair of SAME complete native readings. -/
@[expose] def EdgeAt {start finish : Canonical} {left : Owner (polynomial.eval start)}
    {right : Owner (polynomial.eval finish)} (path : OwnerPath polynomial start left finish right)
    (initial : OwnerReading left) (terminal : OwnerReading right) (observed : InteriorReadings path)
    (index : Fin path.vertices.length) : Type :=
  Edge polynomial (atVertex path initial terminal observed index.castSucc).value
    (atVertex path initial terminal observed index.succ).value
    (path.splitAt index.val).point (path.splitAt index.succ.val).point

/-- Both actual native indices satisfy their SAME bounded original link's retained thresholds. -/
theorem floors : {start finish : Canonical} → {left : Owner (polynomial.eval start)} →
    {right : Owner (polynomial.eval finish)} → (path : OwnerPath polynomial start left finish right) →
    (initial : OwnerReading left) → (terminal : OwnerReading right) → (observed : InteriorReadings path) →
    sourceMinimum path ≤ initial.index → targetMinimum path ≤ terminal.index →
    (index : Fin path.vertices.length) →
      (path.linkAt index).leftIndex ≤ (atVertex path initial terminal observed index.castSucc).index ∧
        (path.linkAt index).rightIndex ≤ (atVertex path initial terminal observed index.succ).index
  | _, _, _, _, .nil _ _, _, _, _, _, _, index => Fin.elim0 index
  | _, _, _, _, .cons _ (.nil _ _), _, _, _, initialLater, terminalLater, index =>
      Fin.cases ⟨initialLater, terminalLater⟩ (fun impossible => Fin.elim0 impossible) index
  | _, _, _, _, .cons link (.cons following remaining), _initial, terminal, observed,
      initialLater, terminalLater, index =>
      Fin.cases
        (by
          refine ⟨initialLater, ?_⟩
          change link.rightIndex ≤
            (atVertex (.cons following remaining) observed.1.val terminal observed.2 0).index
          have middleLater : link.rightIndex ≤ observed.1.val.index :=
            (Data.Nat.Order.le_max_left link.rightIndex following.leftIndex).trans_eq observed.1.property.2.symm
          exact Eq.mpr (congrArg (fun reading => link.rightIndex ≤ reading.index)
            (atVertex_zero (.cons following remaining) observed.1.val terminal observed.2)) middleLater)
        (fun index => floors (.cons following remaining) observed.1.val terminal observed.2
          ((Data.Nat.Order.le_max_right link.rightIndex following.leftIndex).trans_eq observed.1.property.2.symm)
          terminalLater index) index
termination_by structural _ _ _ _ path _ _ _ _ _ _ => path

/-- Read the original checked constructor while following the SAME path, interior and paired-Chain spines. -/
@[expose] def edgeFrom : {start finish : Canonical} → {left : Owner (polynomial.eval start)} →
    {right : Owner (polynomial.eval finish)} → (path : OwnerPath polynomial start left finish right) →
    (initial : OwnerReading left) → (terminal : OwnerReading right) → (observed : InteriorReadings path) →
    Chain polynomial initial.value (values path observed ++ [terminal.value]) start path.vertices →
    (index : Fin path.vertices.length) → EdgeAt path initial terminal observed index
  | _, _, _, _, .nil _ _, _, _, _, _, index => Fin.elim0 index
  | _, _, _, _, .cons _ (.nil _ _), initial, terminal, observed, chain, index => by
      change Chain polynomial initial.value [terminal.value] _ [_] at chain
      cases chain with
      | cons edge after =>
          cases after with
          | nil => exact Fin.cases edge (fun impossible => Fin.elim0 impossible) index
  | _, _, _, _, .cons _ (.cons following remaining), initial, terminal, observed, chain, index => by
      change Chain polynomial initial.value
        (observed.1.val.value :: (values (.cons following remaining) observed.2 ++ [terminal.value]))
        _ (_ :: _) at chain
      cases chain with
      | cons edge after =>
          exact Fin.cases
            (by
              change Edge polynomial initial.value
                (atVertex (.cons following remaining) observed.1.val terminal observed.2 0).value _ _
              exact Eq.mpr (congrArg (fun root => Edge polynomial initial.value root _ _)
                (congrArg OwnerReading.value
                  (atVertex_zero (.cons following remaining) observed.1.val terminal observed.2))) edge)
            (fun index => edgeFrom (.cons following remaining) observed.1.val terminal observed.2 after index) index
termination_by structural _ _ _ _ path _ _ _ _ _ => path

end InteriorReadings

namespace Between

variable {start finish : Canonical} {left : Owner (polynomial.eval start)}
    {right : Owner (polynomial.eval finish)} {path : OwnerPath polynomial start left finish right}
    {initial : OwnerReading left} {terminal : OwnerReading right} (cached : Between path initial terminal)

/-- Read the SAME complete native source object at the bounded original link occurrence. -/
@[expose] def firstAt (index : Fin path.vertices.length) :
    OwnerReading (path.splitAt index.val).owner :=
  InteriorReadings.atVertex path initial terminal cached.interiors index.castSucc

/-- Read the SAME complete native target object, including the separate stationary final handoff occurrence. -/
@[expose] def lastAt (index : Fin path.vertices.length) :
    OwnerReading (path.splitAt index.succ.val).owner :=
  InteriorReadings.atVertex path initial terminal cached.interiors index.succ

/-- Read the SAME checked original Edge through exact first/root-list transports of the GIVEN realization. -/
def checkedAt (index : Fin path.vertices.length) :
    Edge polynomial (cached.firstAt index).value (cached.lastAt index).value
      (path.splitAt index.val).point (path.splitAt index.succ.val).point :=
  let original : Chain polynomial initial.value (InteriorReadings.values path cached.interiors ++ [terminal.value])
      start path.vertices :=
    Eq.mp (congrArg₂ (fun root roots => Chain polynomial root roots start path.vertices)
      (congrArg OwnerReading.value cached.first_eq) cached.roots_eq) cached.realization.chain
  InteriorReadings.edgeFrom path initial terminal cached.interiors original index

/-- The original bounded checked-edge reader consumes the SAME exact transported given Chain and native spine. -/
theorem checkedAt_eq (index : Fin path.vertices.length) :
    cached.checkedAt index =
      let original : Chain polynomial initial.value (InteriorReadings.values path cached.interiors ++ [terminal.value])
          start path.vertices :=
        Eq.mp (congrArg₂ (fun root roots => Chain polynomial root roots start path.vertices)
          (congrArg OwnerReading.value cached.first_eq) cached.roots_eq) cached.realization.chain
      InteriorReadings.edgeFrom path initial terminal cached.interiors original index := by
  unfold checkedAt
  rfl

/-- One original link, both complete native objects and its SAME checked Edge, with their exact extraction factories. -/
@[expose] def Read (index : Fin path.vertices.length) : Type _ :=
  (_link : { value : LinkAt path index // value = path.linkAt index }) ×
  (first : { value : OwnerReading (path.splitAt index.val).owner // value = cached.firstAt index }) ×
  (last : { value : OwnerReading (path.splitAt index.succ.val).owner // value = cached.lastAt index }) ×
    { value : Edge polynomial first.val.value last.val.value
        (path.splitAt index.val).point (path.splitAt index.succ.val).point //
      HEq value (cached.checkedAt index) ∧
        _link.val.leftIndex ≤ first.val.index ∧ _link.val.rightIndex ≤ last.val.index }

/-- Project the actual bounded original link, paired readings and checked Edge without any producer replay. -/
def read (initialLater : sourceMinimum path ≤ initial.index)
    (terminalLater : targetMinimum path ≤ terminal.index) (index : Fin path.vertices.length) : Read cached index :=
  let link := path.linkAt index
  let first := cached.firstAt index
  let last := cached.lastAt index
  let checked := cached.checkedAt index
  have paid := InteriorReadings.floors path initial terminal cached.interiors initialLater terminalLater index
  ⟨⟨link, rfl⟩, ⟨first, rfl⟩, ⟨last, rfl⟩, ⟨checked, HEq.rfl, paid⟩⟩

namespace Read

variable {cached} {index : Fin path.vertices.length} (kept : Read cached index)

/-- Read the SAME original bounded link, preserving its tails, thresholds and realization operation. -/
@[expose] def link : LinkAt path index := kept.1.val

/-- The complete link is the original owned lookup on that SAME retained path. -/
theorem link_eq : kept.link = path.linkAt index := kept.1.property

/-- Read the SAME complete original first native object at its exact source Owner. -/
@[expose] def first : OwnerReading (path.splitAt index.val).owner := kept.2.1.val

/-- The first complete native object is the original given-bank projection. -/
theorem first_eq : kept.first = cached.firstAt index := kept.2.1.property

/-- Read the SAME complete original last native object at its exact target Owner. -/
@[expose] def last : OwnerReading (path.splitAt index.succ.val).owner := kept.2.2.1.val

/-- The last complete native object is the original given-bank projection. -/
theorem last_eq : kept.last = cached.lastAt index := kept.2.2.1.property

/-- Read the SAME checked original edge, including all original norm/residual/movement caches. -/
@[expose] def checked : Edge polynomial kept.first.value kept.last.value
    (path.splitAt index.val).point (path.splitAt index.succ.val).point := kept.2.2.2.val

/-- The whole checked edge is the original realization's projected constructor under its exact root-index transport. -/
theorem checked_heq : HEq kept.checked (cached.checkedAt index) := kept.2.2.2.property.1

/-- The complete actual source sample pays this SAME original link threshold. -/
theorem first_later : kept.link.leftIndex ≤ kept.first.index := kept.2.2.2.property.2.1

/-- The complete actual target sample pays this SAME original link threshold. -/
theorem last_later : kept.link.rightIndex ≤ kept.last.index := kept.2.2.2.property.2.2

end Read

/-- A materialized occurrence bank of the SAME original link/readings/checked-edge projections. -/
@[expose] def Reads (initialLater : sourceMinimum path ≤ initial.index)
    (terminalLater : targetMinimum path ≤ terminal.index) : Type _ :=
  DependentVector (fun index : Fin path.vertices.length =>
    { value : Read cached index // value = cached.read initialLater terminalLater index })

/-- Retain each bounded original edge view once, without another observation, request, Owner or checked-edge builder. -/
def reads (initialLater : sourceMinimum path ≤ initial.index)
    (terminalLater : targetMinimum path ≤ terminal.index) : Reads cached initialLater terminalLater :=
  DependentVector.ofFn (fun index =>
    let value := cached.read initialLater terminalLater index
    ⟨value, rfl⟩)

namespace Reads

variable {cached} {initialLater : sourceMinimum path ≤ initial.index}
    {terminalLater : targetMinimum path ≤ terminal.index} (retained : Reads cached initialLater terminalLater)

/-- Read the SAME stored complete occurrence view at its actual bounded path index. -/
@[expose] def get (index : Fin path.vertices.length) : Read cached index := (DependentVector.get retained index).val

/-- Every complete retained view has its actual projection factory on the SAME given realization. -/
theorem get_eq (index : Fin path.vertices.length) :
    Reads.get retained index = cached.read initialLater terminalLater index :=
  (DependentVector.get retained index).property

end Reads

end Between

end Purelib.Riemann.Paths.OwnerTracePath.OwnerPath

end
