module

import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Frame
import Purelib.Data.Fin.Bijection.Decomposition.Complete
import Purelib.Data.Fin.Bijection.Iteration
import Purelib.Data.Fin.Bijection.Orbit
import Purelib.Data.List.Append
import Purelib.Data.List.Flatten
import Purelib.Data.List.Membership
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Curves.Superelliptic.Topology.Profile
import Purelib.Curves.Superelliptic.Branches.Closure.Compact.InfinityVertices.Incidence
import Purelib.Curves.Superelliptic.Branches.Closure.Compact
-- The original fixture bodies reduce the exact dependent owner identities checked here.
import TestPurelib.Curves.Superelliptic.Infinity.ClosedCubic.Fixture

/-!
# The retained closed three-sheet cubic

The original squarefree cubic polynomial defines `y³ = x³ - 1`. The
production general-curve radius selects the paid frame and its matching
bank. All three infinity components persist on the actual fine return,
which fixes every sheet. The compact closure consumes all signed boundary
occurrences and has Euler characteristic zero.
-/

namespace TestPurelib.Curves.Superelliptic.Infinity.ClosedCubic

open Purelib.Curves.Superelliptic
open Purelib.Curves.Superelliptic.Charts.Infinity
open RootProducts.ComponentCoordinates
open Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
open LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter
open PuncturedFaces.CellMeshes.Refinement
open Exteriors.Sewing.Vertices.Meshes.Incidence.BoundaryPreparation
open Purelib.Data.Fin (Bijection)
open Purelib.Data.Fin.Bijection.CompleteDecomposition (Position)
open Purelib.Topology.Surface.Boundary
open Purelib.Topology.Surface.Sewing
open Purelib.Data.List

/-- The original sheet and degree have common divisor three. -/
private theorem divisor : cubicInput.ramificationDivisor = 3 := by
  change (Purelib.Data.Nat.GCD.Extended.compute 3 cubicInput.polynomial.natDegree).gcd = 3
  rewrite [cubicDegree]
  decide

/-- All three original infinity chart components are present. -/
private theorem chartComponents : products.components.components.length = 3 :=
  products.components.components_length.trans divisor

/-- The actual fine return keeps all three original components of the paid chart frame. -/
private theorem fineComponents : perimeter.decomposition.components.length = 3 :=
  (BoundaryGrid.SourcePayments.attached_components_length payments sameOwner perimeter).trans divisor

/-- Every actual closed cubic disk carries its full original local infinity degree. -/
private theorem paidDiskDegree (index : Fin perimeter.decomposition.components.length) :
    (perimeter.decomposition.components[index.val]'index.isLt).2.labels.length = cubicInput.infinityBasePower :=
  (attachedMatch.property index).1

/-- Each original chart's selected cubic disk traverses the actual signed perimeter once. -/
private theorem chartDisk_faces (chart : Fin products.components.components.length) :
    let component := attachedMatch.val.backward chart
    (closed.1.get component).1.length = capped.2.1.positions.length := by
  let component := attachedMatch.val.backward chart
  have power : cubicInput.infinityBasePower = 1 := by
    change 3 / cubicInput.ramificationDivisor = 1
    rewrite [divisor]
    decide
  have width := (paidDiskDegree component).trans power
  exact (infinityDisk_faces_length closed component).trans
    ((congrArg (· * capped.2.1.positions.length) width).trans (Nat.one_mul _))

/-- Distinct paid infinity charts have distinct vertices in the same retained cubic closure. -/
private theorem compactChartVertex_injective :
    Function.Injective
      (fun chart => compactInfinityVertex closed (attachedMatch.val.backward chart)) := by
  intro first last same
  have disk := compactInfinityVertex_injective closed same
  exact (attachedMatch.val.forward_backward first).symm.trans
    ((congrArg attachedMatch.val.forward disk).trans (attachedMatch.val.forward_backward last))

/-- Every original cubic infinity label is read in the actual disk assigned to its chart. -/
private theorem originalPositionCovered (position : Position products.components.decomposition) :
    let index := attachedMatch.val.backward position.1
    let packet := perimeter.decomposition.components[index.val]'index.isLt
    ∃ localIndex : Fin packet.2.labels.length,
      BoundaryGrid.SourcePayments.anchorPosition payments (packet.2.get localIndex) = position :=
  (attachedMatch.property (attachedMatch.val.backward position.1)).2.2
    position (attachedMatch.val.forward_backward position.1).symm

/-- Every retained orbit contributes at least one label to its complete word. -/
private theorem components_le_labels {count : Nat} {action : Bijection count count} :
    ∀ components : List ((base : Fin count) × action.Orbit base),
      components.length ≤ (components.flatMap (fun component => component.2.labels)).length
  | [] => Nat.le_refl 0
  | first :: rest => by
      have firstPositive := first.2.labels_positive
      have restBound := components_le_labels rest
      rewrite [Flatten.flatMap_cons, Append.length_append, List.length_cons]
      omega0

/-- A complete word with one label per stored component has only singleton orbits. -/
private theorem component_singleton {count : Nat} {action : Bijection count count} :
    ∀ (components : List ((base : Fin count) × action.Orbit base)),
      (components.flatMap (fun component => component.2.labels)).length = components.length →
      ∀ component ∈ components, component.2.labels.length = 1
  | [], _, _, member => (List.not_mem_nil member).elim
  | first :: rest, same, component, member => by
      have firstPositive := first.2.labels_positive
      have restBound := components_le_labels rest
      rewrite [Flatten.flatMap_cons, Append.length_append, List.length_cons] at same
      have firstOne : first.2.labels.length = 1 := by omega0
      have restExact : (rest.flatMap (fun part => part.2.labels)).length = rest.length := by omega0
      rcases Membership.mem_cons.mp member with atFirst | atRest
      · exact (congrArg (fun part => part.2.labels.length) atFirst).trans firstOne
      · exact component_singleton rest restExact component atRest

/-- Exhaustive singleton components fix each original sheet in the supplied return. -/
private theorem fixes_of_full_components {count : Nat} {action : Bijection count count}
    (decomposition : action.CompleteDecomposition) (complete : decomposition.components.length = count)
    (sheet : Fin count) : action.forward sheet = sheet := by
  have wordLength := (congrArg List.length decomposition.labels_eq).symm.trans
    (decomposition.labels_length.trans complete.symm)
  obtain ⟨component, retained, member⟩ := decomposition.component_contains sheet
  let orbit := component.2
  have one := component_singleton decomposition.components wordLength component retained
  obtain ⟨index, read⟩ := orbit.mem_iff.mp member
  have below : index.val < 1 := index.isLt.trans_eq one
  have first : index = ⟨0, orbit.labels_positive⟩ :=
    Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ below))
  have base : sheet = component.1 := read.symm.trans ((congrArg orbit.get first).trans orbit.first)
  have fixed : action.forward component.1 = component.1 :=
    (Bijection.Iteration.iterateForward_one action component.1).symm.trans
      ((congrArg (fun width : Nat => Bijection.iterateForward action width component.1) one).symm.trans orbit.returns)
  exact (congrArg action.forward base).trans (fixed.trans base.symm)

/-- The original chart infinity action fixes all three sheets. -/
private theorem chartFixed (sheet : Fin 3) : products.components.action.forward sheet = sheet :=
  fixes_of_full_components products.components.decomposition chartComponents sheet

/-- The actual return action of the fine capped perimeter fixes all three sheets. -/
private theorem fineFixed (sheet : Fin 3) :
    (FrameSources.Prefixes.returned perimeter.2.2.2.1).forward sheet = sheet :=
  fixes_of_full_components perimeter.decomposition fineComponents sheet

/-- The exact cubic defect is six, all from the finite branch points. -/
private theorem defect : cubicInput.branchProfile.totalDefect = 6 := by
  rewrite [cubicInput.branchProfile_totalDefect, cubicDegree, divisor]
  decide

/-- The paid compact cubic has its exact Euler characteristic and empty boundary. -/
private theorem compact_invariants :
    let surface := compactClosure (perimeter := perimeter) closed
    surface.eulerCharacteristic = 2 * (3 : Int) - (cubicInput.branchProfile.totalDefect : Int) ∧
      surface.eulerCharacteristic = 0 ∧ surface.boundary = [] := by
  let surface := compactClosure (perimeter := perimeter) closed
  have paidEuler : surface.eulerCharacteristic = 2 * (3 : Int) - (cubicInput.branchProfile.totalDefect : Int) :=
    BoundaryGrid.SourcePayments.compactClosure_eulerCharacteristic_eq_riemannHurwitz
      (perimeter := perimeter) payments sameOwner closed
  exact ⟨paidEuler, paidEuler.trans
    ((congrArg (fun value : Nat => 2 * (3 : Int) - (value : Int)) defect).trans (by decide)),
    compactClosure_boundary (perimeter := perimeter) closed⟩

end TestPurelib.Curves.Superelliptic.Infinity.ClosedCubic
