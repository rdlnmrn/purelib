module

import Batteries.Data.List.Basic

import Purelib.Riemann.RootContinuation.SquareRootTrace
public import Purelib.Riemann.Paths.OwnerTracePath
import Purelib.Data.Gaussian.Basic
import Purelib.Geometry.Rational.Polygon.Chain
import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Tactic.QuotientFreeOmega

/-! # Bounded occurrences of actual checked root-trace edges

An occurrence identifies the complete original Edge at its literal finite
constructor position. The reader only follows the GIVEN Chain; all cached
norm, residual, variation and movement data remain original. Repeated and
stationary scalar endpoints never select or erase an occurrence.
-/

public section

namespace Purelib.Riemann.RootContinuation.SquareRootTrace

open Purelib
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Riemann.Paths

variable {polynomial : CoefficientPolynomial}

namespace Edge

/-- Reindex the SAME complete checked edge only through exact equalities of its four retained scalar endpoints. -/
def castEndpoints {first last baseFirst baseLast nextFirst nextLast nextBaseFirst nextBaseLast : Canonical}
    (edge : Edge polynomial first last baseFirst baseLast)
    (firstEq : first = nextFirst) (lastEq : last = nextLast)
    (baseFirstEq : baseFirst = nextBaseFirst) (baseLastEq : baseLast = nextBaseLast) :
    Edge polynomial nextFirst nextLast nextBaseFirst nextBaseLast := by
  cases firstEq
  cases lastEq
  cases baseFirstEq
  cases baseLastEq
  exact edge

/-- Exact endpoint transport preserves the entire original checked edge heterogeneously. -/
theorem castEndpoints_heq {first last baseFirst baseLast nextFirst nextLast nextBaseFirst nextBaseLast : Canonical}
    (edge : Edge polynomial first last baseFirst baseLast)
    (firstEq : first = nextFirst) (lastEq : last = nextLast)
    (baseFirstEq : baseFirst = nextBaseFirst) (baseLastEq : baseLast = nextBaseLast) :
    HEq (castEndpoints edge firstEq lastEq baseFirstEq baseLastEq) edge := by
  cases firstEq
  cases lastEq
  cases baseFirstEq
  cases baseLastEq
  rfl

/-- Whole checked-edge identity and exact scalar index transports retain the original distance/norm/residual caches. -/
theorem caches_eq {first last baseFirst baseLast nextFirst nextLast nextBaseFirst nextBaseLast : Canonical}
    (edge : Edge polynomial first last baseFirst baseLast)
    (next : Edge polynomial nextFirst nextLast nextBaseFirst nextBaseLast)
    (firstEq : first = nextFirst) (lastEq : last = nextLast)
    (baseFirstEq : baseFirst = nextBaseFirst) (baseLastEq : baseLast = nextBaseLast)
    (same : HEq edge next) :
    edge.data.distance = next.data.distance ∧ edge.data.rootNorm = next.data.rootNorm ∧
      edge.data.residual = next.data.residual := by
  cases firstEq
  cases lastEq
  cases baseFirstEq
  cases baseLastEq
  cases eq_of_heq same
  exact ⟨rfl, rfl, rfl⟩

end Edge

namespace Chain

/-- A literal constructor occurrence retains all four scalar indices and the complete SAME checked edge. -/
@[expose] def Occurs {first last baseFirst baseLast : Canonical}
    (edge : Edge polynomial first last baseFirst baseLast) :
    {start : Canonical} → {roots : List Canonical} → {base : Canonical} → {bases : List Canonical} →
    Chain polynomial start roots base bases → Nat → Prop
  | _, _, _, _, .nil _ _, _ => False
  | start, finish :: _, base, target :: _, .cons head _tail, 0 =>
      first = start ∧ last = finish ∧ baseFirst = base ∧ baseLast = target ∧ HEq edge head
  | _, _, _, _, .cons _ tail, index + 1 => Occurs edge tail index
termination_by structural _ _ _ _ chain _ => chain

/-- A literal checked edge is its actual head occurrence, independently of any endpoint coincidence. -/
theorem Occurs.head {first last baseFirst baseLast : Canonical}
    (edge : Edge polynomial first last baseFirst baseLast)
    {roots bases : List Canonical} (tail : Chain polynomial last roots baseLast bases) :
    Occurs edge (.cons edge tail) 0 := ⟨rfl, rfl, rfl, rfl, HEq.rfl⟩

/-- Every actual checked-edge occurrence lies within the original finite paired constructor word. -/
theorem Occurs.bounded {first last baseFirst baseLast : Canonical}
    (edge : Edge polynomial first last baseFirst baseLast) :
    {start : Canonical} → {roots : List Canonical} → {base : Canonical} → {bases : List Canonical} →
    (chain : Chain polynomial start roots base bases) → (index : Nat) → Occurs edge chain index → index < bases.length
  | _, _, _, _, .nil _ _, _, absent => False.elim absent
  | _, _, _, _, .cons _ _, 0, _ => Nat.zero_lt_succ _
  | _, _, _, _, .cons _ tail, index + 1, present => Nat.succ_lt_succ (Occurs.bounded edge tail index present)
termination_by structural _ _ _ _ chain _ _ => chain

/-- An adjacent relation on the original base word holds at this literal checked occurrence.

The checked constructor determines both endpoints even when coordinates
repeat or successive points coincide. The proof follows the original
constructor and list certificates in the same order.
-/
theorem Occurs.adjacent {relation : Canonical → Canonical → Prop} {first last baseFirst baseLast : Canonical}
    (edge : Edge polynomial first last baseFirst baseLast) :
    {start : Canonical} → {roots : List Canonical} → {base : Canonical} → {bases : List Canonical} →
    (chain : Chain polynomial start roots base bases) → (index : Nat) → Occurs edge chain index →
    (base :: bases).IsChain relation → relation baseFirst baseLast
  | _, _, _, _, .nil _ _, _, absent, _ => False.elim absent
  | _, _, _, _, .cons _ _, 0, present, adjacent => by
      cases adjacent with
      | cons_cons head _ => exact present.2.2.1.symm ▸ present.2.2.2.1.symm ▸ head
  | _, _, _, _, .cons _ tail, index + 1, present, adjacent => by
      cases adjacent with
      | cons_cons _ remaining => exact Occurs.adjacent edge tail index present remaining
termination_by structural _ _ _ _ chain _ _ _ => chain

/-- Two original occurrences at one constructor position retain identical endpoints and the SAME complete Edge. -/
theorem Occurs.unique : {first last baseFirst baseLast nextFirst nextLast nextBaseFirst nextBaseLast : Canonical} →
    (edge : Edge polynomial first last baseFirst baseLast) →
    (next : Edge polynomial nextFirst nextLast nextBaseFirst nextBaseLast) →
    {start : Canonical} → {roots : List Canonical} → {base : Canonical} → {bases : List Canonical} →
    (chain : Chain polynomial start roots base bases) → (index : Nat) →
    Occurs edge chain index → Occurs next chain index →
      first = nextFirst ∧ last = nextLast ∧ baseFirst = nextBaseFirst ∧ baseLast = nextBaseLast ∧ HEq edge next
  | _, _, _, _, _, _, _, _, _, _, _, _, _, _, .nil _ _, _, absent, _ => False.elim absent
  | _, _, _, _, _, _, _, _, _, _, _, _, _, _, .cons _ _, 0, first, second =>
      ⟨first.1.trans second.1.symm, first.2.1.trans second.2.1.symm,
        first.2.2.1.trans second.2.2.1.symm, first.2.2.2.1.trans second.2.2.2.1.symm,
        first.2.2.2.2.trans second.2.2.2.2.symm⟩
  | _, _, _, _, _, _, _, _, edge, next, _, _, _, _, .cons _ tail, index + 1, first, second =>
      Occurs.unique edge next tail index first second
termination_by structural _ _ _ _ _ _ _ _ _ _ _ _ _ _ chain _ _ _ => chain

/-- Read the actual checked constructor in a frame already certified to occur at that finite position.

The existential is eliminated only into endpoint-equality propositions.
The returned DATA comes solely from the GIVEN Chain constructor; no
witness edge is selected from a proposition. All root/base word arguments
are used only in types/proofs, so extraction needs no reconstructed path.
-/
@[expose] def extract {first last baseFirst baseLast : Canonical} :
    {start : Canonical} → {roots : List Canonical} → {base : Canonical} → {bases : List Canonical} →
    (chain : Chain polynomial start roots base bases) → (index : Nat) →
    (present : ∃ edge : Edge polynomial first last baseFirst baseLast, Occurs edge chain index) →
      { edge : Edge polynomial first last baseFirst baseLast // Occurs edge chain index }
  | _, _, _, _, .nil _ _, _, present => False.elim (by
      rcases present with ⟨_edge, absent⟩
      exact absent)
  | _, _, _, _, .cons (start := headFirst) (finish := headLast)
      (baseStart := headBaseFirst) (baseFinish := headBaseLast) head _tail, 0, present => by
      have endpoints : first = headFirst ∧ last = headLast ∧
          baseFirst = headBaseFirst ∧ baseLast = headBaseLast := by
        rcases present with ⟨_edge, retained⟩
        exact ⟨retained.1, retained.2.1, retained.2.2.1, retained.2.2.2.1⟩
      let actual := Edge.castEndpoints head endpoints.1.symm endpoints.2.1.symm
        endpoints.2.2.1.symm endpoints.2.2.2.symm
      exact ⟨actual, endpoints.1, endpoints.2.1, endpoints.2.2.1, endpoints.2.2.2,
        Edge.castEndpoints_heq head endpoints.1.symm endpoints.2.1.symm
          endpoints.2.2.1.symm endpoints.2.2.2.symm⟩
  | _, _, _, _, .cons _ tail, index + 1, present =>
      let selected := extract tail index present
      ⟨selected.val, selected.property⟩
termination_by structural _ _ _ _ _ index _ => index

/-- Exact index transport preserves the original constructor occurrence and complete edge. -/
theorem Occurs.index {first last baseFirst baseLast start base : Canonical} {roots bases : List Canonical}
    {edge : Edge polynomial first last baseFirst baseLast} {chain : Chain polynomial start roots base bases}
    {index next : Nat} (same : index = next) (present : Occurs edge chain index) : Occurs edge chain next := by
  cases same
  exact present

/-- Exact whole-Chain transport preserves an original occurrence, without identifying endpoints from scalar names. -/
theorem Occurs.cast {first last baseFirst baseLast start base nextStart nextBase : Canonical}
    {roots bases nextRoots nextBases : List Canonical} {edge : Edge polynomial first last baseFirst baseLast}
    (chain : Chain polynomial start roots base bases)
    (startEq : start = nextStart) (rootsEq : roots = nextRoots)
    (baseEq : base = nextBase) (basesEq : bases = nextBases) {index : Nat}
    (present : Occurs edge chain index) :
    Occurs edge (Eq.mp (congrArg₂ (fun values points =>
      Chain polynomial values.1 values.2 points.1 points.2)
      (congrArg₂ Prod.mk startEq rootsEq) (congrArg₂ Prod.mk baseEq basesEq)) chain) index := by
  cases startEq
  cases rootsEq
  cases baseEq
  cases basesEq
  exact present

/-- Appending a GIVEN tail retains every original checked edge in the unchanged prefix at its SAME position. -/
theorem Occurs.append_left {first last baseFirst baseLast : Canonical}
    (edge : Edge polynomial first last baseFirst baseLast) :
    {start : Canonical} → {roots : List Canonical} → {base : Canonical} → {bases : List Canonical} →
    (before : Chain polynomial start roots base bases) → {moreRoots moreBases : List Canonical} →
    (after : Chain polynomial (Geometry.Rational.Polygon.Chain.terminal start roots) moreRoots
      (Geometry.Rational.Polygon.Chain.terminal base bases) moreBases) →
    (index : Nat) → Occurs edge before index → Occurs edge (OwnerTracePath.Chain.append before after) index
  | _, _, _, _, .nil _ _, _, _, _, _, absent => False.elim absent
  | _, _, _, _, .cons _ _, _, _, _, 0, present => present
  | _, _, _, _, .cons _ tail, _, _, after, index + 1, present =>
      Occurs.append_left edge tail after index present
termination_by structural _ _ _ _ before _ _ _ _ _ => before

/-- Appending retains every original checked suffix edge at its exact prefix-length-shifted position. -/
theorem Occurs.append_right {first last baseFirst baseLast : Canonical}
    (edge : Edge polynomial first last baseFirst baseLast) :
    {start : Canonical} → {roots : List Canonical} → {base : Canonical} → {bases : List Canonical} →
    (before : Chain polynomial start roots base bases) → {moreRoots moreBases : List Canonical} →
    (after : Chain polynomial (Geometry.Rational.Polygon.Chain.terminal start roots) moreRoots
      (Geometry.Rational.Polygon.Chain.terminal base bases) moreBases) →
    (index : Nat) → Occurs edge after index →
      Occurs edge (OwnerTracePath.Chain.append before after) (bases.length + index)
  | _, _, _, _, .nil _ _, _, _, after, index, present => by
      change Occurs edge after (0 + index)
      exact Occurs.index (Nat.zero_add index).symm present
  | _, _, _, _ :: remainingBases, .cons head tail, _, _, after, index, present => by
      have previous := Occurs.append_right edge tail after index present
      have retained : Occurs edge (OwnerTracePath.Chain.append (.cons head tail) after)
          ((remainingBases.length + index) + 1) := previous
      have scalar : (remainingBases.length + index) + 1 = (remainingBases.length + 1) + index := by omega0
      exact Occurs.index scalar retained
termination_by structural _ _ _ _ before _ _ _ _ _ => before

end Chain

end Purelib.Riemann.RootContinuation.SquareRootTrace

end
