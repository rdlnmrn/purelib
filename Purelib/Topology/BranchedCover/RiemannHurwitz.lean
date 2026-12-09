module

public import Purelib.Data.Fin.Bijection.Decomposition.Complete
public import Purelib.Data.Fin.Bijection.Power.Orbits
public import Purelib.Topology.BranchedCover.Ramified.Monodromy
import Purelib.Data.List.Append
import Purelib.Data.List.Flatten
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Nat.Division
import Purelib.Data.Nat.Divisibility
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-!
# Standalone Riemann–Hurwitz formula for sewn finite branched covers

A closed oriented base surface is represented by its finite cell counts
`(V, E, F)` with all branch values placed at vertices. A checked degree-`d`
sewn cover retains its local sheet permutation at every base vertex together
with a complete disjoint first-return orbit decomposition. Each cycle
(including length-1 fixed sheets) supplies one lifted vertex, while each open
base edge and face has `d` lifts, yielding

  χ(cover) = d · χ(base) − Σ_v (d − #cycles(v)).
-/

namespace Purelib.Topology.BranchedCover

open Purelib.Data.Fin
open Purelib.Data.Fin.Bijection
open Purelib.Data.List
open Purelib.Data.Nat

/-- Two finite bijections with the same forward map agree on all forward iterates. -/
private theorem iterateForward_eq_of_same {count : Nat} {first second : Bijection count count}
    (same : ∀ label, first.forward label = second.forward label) :
    ∀ steps label, iterateForward first steps label = iterateForward second steps label
  | 0, _ => rfl
  | steps + 1, label =>
      (congrArg first.forward (iterateForward_eq_of_same same steps label)).trans (same _)

/-- A fixed sheet of a permutation has an orbit of length one. -/
public theorem orbit_length_of_fixed {count : Nat} {matching : Bijection count count}
    {base : Fin count} (fixed : matching.forward base = base) (orbit : matching.Orbit base) :
    orbit.labels.length = 1 := by
  have upper : orbit.labels.length ≤ 1 := orbit.length_le_of_return 1 (by decide) fixed
  have lower : 0 < orbit.labels.length := orbit.labels_positive
  omega0

/-- A complete decomposition has at most `count` components because every orbit is nonempty. -/
public theorem components_length_le {count : Nat} {matching : Bijection count count}
    (decomposition : matching.CompleteDecomposition) :
    decomposition.components.length ≤ count := by
  have flatBound : ∀ (components : List ((base : Fin count) × matching.Orbit base)),
      components.length ≤ (components.flatMap (fun component => component.2.labels)).length := by
    intro components
    induction components with
    | nil => exact Nat.le_refl 0
    | cons head tail ih =>
        rw [Flatten.flatMap_cons, Append.length_append, List.length_cons]
        have headPos : 0 < head.2.labels.length := head.2.labels_positive
        omega0
  have total := flatBound decomposition.components
  rw [← decomposition.labels_eq, decomposition.labels_length] at total
  exact total

/-- If a permutation fixes every sheet, its complete decomposition has `count` length-1 cycles. -/
public theorem components_length_of_all_fixed {count : Nat} {matching : Bijection count count}
    (allFixed : ∀ label, matching.forward label = label)
    (decomposition : matching.CompleteDecomposition) :
    decomposition.components.length = count := by
  have mulOne := decomposition.components_length_mul 1
    (fun component _ => orbit_length_of_fixed (allFixed component.1) component.2)
  rw [Nat.mul_one] at mulOne
  exact mulOne

/-- A permutation agreeing pointwise with any power of a single cycle has `gcd(count, exponent)` cycles. -/
public theorem components_length_power_of_same {count : Nat} {matching single : Bijection count count}
    (cycle : IsSingleCycle single) (exponent : Nat) (countPos : 0 < count)
    (same : ∀ label, matching.forward label = (Bijection.power single exponent).forward label)
    (decomposition : matching.CompleteDecomposition) :
    decomposition.components.length = (GCD.Extended.compute count exponent).gcd := by
  let divisor := (GCD.Extended.compute count exponent).gcd
  let orbitLen := count / divisor
  have spec := GCD.Extended.compute_spec count exponent
  have divisorPos : 0 < divisor := by
    cases exponent with
    | zero => exact countPos
    | succ pred => exact GCD.Extended.compute_gcd_positive_right count (Nat.zero_lt_succ pred)
  have lenPos : 0 < orbitLen :=
    Division.div_pos (Divisibility.le_of_dvd countPos spec.2.1) divisorPos
  have uniform : ∀ component ∈ decomposition.components, component.2.labels.length = orbitLen := by
    intro component _
    have retIff : ∀ steps, iterateForward matching steps component.1 = component.1 ↔ steps % orbitLen = 0 := by
      intro steps
      rw [iterateForward_eq_of_same same steps component.1]
      exact cycle.power_return_iff exponent steps component.1
    apply Nat.le_antisymm
    · exact component.2.length_le_of_return orbitLen lenPos
        ((retIff orbitLen).mpr (Divisibility.mod_eq_zero_of_dvd (Divisibility.refl orbitLen)))
    · exact Divisibility.le_of_dvd component.2.labels_positive
        (Divisibility.of_mod_eq_zero ((retIff component.2.labels.length).mp component.2.returns))
  have balance := decomposition.components_length_mul orbitLen uniform
  have original : divisor * orbitLen = count :=
    (Nat.mul_comm divisor orbitLen).trans (Division.div_mul_cancel spec.2.1)
  exact Nat.eq_of_mul_eq_mul_right lenPos (balance.trans original.symm)

set_option genInjectivity false in
/-- Finite cell counts `(V, E, F)` of a closed oriented base surface with all branch values at vertices. -/
public structure BaseCellDecomposition where
  /-- Number of base vertices (containing all branch values). -/
  vertices : Nat
  /-- Number of open base edges. -/
  edges : Nat
  /-- Number of open base faces. -/
  faces : Nat

namespace BaseCellDecomposition

/-- Euler characteristic `V - E + F` of the base cell decomposition. -/
@[expose] public def eulerCharacteristic (base : BaseCellDecomposition) : Int :=
  (base.vertices : Int) - (base.edges : Int) + (base.faces : Int)

/-- Two-hemisphere polygon cell decomposition of the Riemann sphere with `baseCount` vertices on the equator. -/
@[expose] public def spherePolygon (baseCount : Nat) : BaseCellDecomposition :=
  { vertices := baseCount, edges := baseCount, faces := 2 }

/-- Every equatorial polygon cell decomposition of the sphere has Euler characteristic two. -/
public theorem spherePolygon_eulerCharacteristic (baseCount : Nat) :
    (spherePolygon baseCount).eulerCharacteristic = 2 := by
  change (baseCount : Int) - (baseCount : Int) + 2 = 2
  omega0

end BaseCellDecomposition

set_option genInjectivity false in
/-- Checked degree-`d` sewn branched cover over a base cell decomposition, retaining each local vertex permutation
and its complete disjoint cycle decomposition. -/
public structure SewnBranchedCover (degree : Nat) (base : BaseCellDecomposition) where
  /-- The cover has at least one sheet. -/
  degreePositive : 0 < degree
  /-- Local sheet permutation extracted from the cover's attachments around each base vertex. -/
  localPermutation : Fin base.vertices → Bijection degree degree
  /-- Executable complete disjoint cycle decomposition of each local vertex permutation. -/
  decomposition : (vertex : Fin base.vertices) → (localPermutation vertex).CompleteDecomposition

namespace SewnBranchedCover

variable {degree : Nat} {base : BaseCellDecomposition}

/-- Sum of a `Fin n`-indexed natural-number family. -/
@[expose] public def finSum {n : Nat} (f : Fin n → Nat) : Nat :=
  (List.ofFn f).sum

/-- Sum of `List.ofFn` on `n + 1` splits off the head `f 0`. -/
private theorem finSum_succ {n : Nat} (f : Fin (n + 1) → Nat) :
    finSum f = f 0 + finSum (fun i : Fin n => f i.succ) := by
  unfold finSum
  rw [OfFn.Basic.ofFn_succ, List.sum_cons]

/-- Pointwise addition commutes with `finSum`. -/
private theorem finSum_add {n : Nat} (f g : Fin n → Nat) :
    finSum f + finSum g = finSum (fun i => f i + g i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [finSum_succ f, finSum_succ g, finSum_succ (fun i => f i + g i)]
      have tail := ih (fun i => f i.succ) (fun i => g i.succ)
      omega0

/-- Summing a constant `c` over `Fin n` equals `n * c`. -/
private theorem finSum_const (n c : Nat) : finSum (fun _ : Fin n => c) = n * c := by
  induction n with
  | zero => exact (Nat.zero_mul c).symm
  | succ n ih =>
      rw [finSum_succ, ih, Nat.succ_mul]
      omega0

/-- Pointwise equality implies equality of `finSum`. -/
private theorem finSum_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  unfold finSum
  exact congrArg List.sum (OfFn.Basic.ofFn_congr h)

/-- Flattening a ragged `List.ofFn` table has length equal to the sum of the row lengths. -/
private theorem length_flatten_ofFn_ragged {n : Nat} {Alpha : Type _} (rows : Fin n → List Alpha) :
    (List.ofFn rows).flatten.length = finSum (fun i => (rows i).length) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [OfFn.Basic.ofFn_succ, List.flatten_cons, Append.length_append, ih, finSum_succ]

/-- Number of permutation cycles (lifted vertices) above a base vertex. -/
@[expose] public def cycleCount (cover : SewnBranchedCover degree base) (vertex : Fin base.vertices) : Nat :=
  (cover.decomposition vertex).components.length

/-- Ramification defect `d - #cycles` at a base vertex. -/
@[expose] public def ramificationDefect (cover : SewnBranchedCover degree base) (vertex : Fin base.vertices) : Nat :=
  degree - cover.cycleCount vertex

/-- Total number of lifted vertices across all base vertices. -/
@[expose] public def totalCycleCount (cover : SewnBranchedCover degree base) : Nat :=
  finSum cover.cycleCount

/-- Total ramification defect `Σ_v (d - #cycles(v))` summed over all base vertices. -/
@[expose] public def totalRamificationDefect (cover : SewnBranchedCover degree base) : Nat :=
  finSum cover.ramificationDefect

/-- A lifted vertex is a base vertex together with one retained cycle of its local sheet permutation. -/
@[expose] public def LiftedVertex (cover : SewnBranchedCover degree base) : Type :=
  (vertex : Fin base.vertices) × Fin (cover.cycleCount vertex)

/-- Concrete enumeration of all lifted vertices: one per permutation cycle at each base vertex,
including length-1 fixed sheets. -/
@[expose] public def liftedVertices (cover : SewnBranchedCover degree base) : List cover.LiftedVertex :=
  (List.ofFn fun vertex : Fin base.vertices =>
    List.ofFn fun cycle : Fin (cover.cycleCount vertex) => (⟨vertex, cycle⟩ : cover.LiftedVertex)).flatten

/-- Concrete enumeration of all lifted open edges: `d` sheet lifts above each open base edge. -/
@[expose] public def liftedEdges (_cover : SewnBranchedCover degree base) : List (Fin base.edges × Fin degree) :=
  (List.ofFn fun edge : Fin base.edges => List.ofFn fun sheet : Fin degree => (edge, sheet)).flatten

/-- Concrete enumeration of all lifted open faces: `d` sheet lifts above each open base face. -/
@[expose] public def liftedFaces (_cover : SewnBranchedCover degree base) : List (Fin base.faces × Fin degree) :=
  (List.ofFn fun face : Fin base.faces => List.ofFn fun sheet : Fin degree => (face, sheet)).flatten

/-- Every base vertex has at least one lifted cycle. -/
public theorem cycleCount_pos (cover : SewnBranchedCover degree base) (vertex : Fin base.vertices) :
    0 < cover.cycleCount vertex := by
  have neNil := (cover.decomposition vertex).components_ne_nil cover.degreePositive
  cases h : (cover.decomposition vertex).components with
  | nil => exact (neNil h).elim
  | cons _ _ =>
      unfold cycleCount
      rw [h]
      exact Nat.zero_lt_succ _

/-- The cycle count above a base vertex never exceeds the cover degree `d`. -/
public theorem cycleCount_le_degree (cover : SewnBranchedCover degree base) (vertex : Fin base.vertices) :
    cover.cycleCount vertex ≤ degree :=
  components_length_le (cover.decomposition vertex)

/-- A fixed sheet at a base vertex contributes a length-1 orbit cycle, hence its own lifted vertex. -/
public theorem fixedSheet_gives_singleton_cycle (cover : SewnBranchedCover degree base)
    (vertex : Fin base.vertices) (sheet : Fin degree)
    (fixed : (cover.localPermutation vertex).forward sheet = sheet) :
    ∃ component ∈ (cover.decomposition vertex).components,
      sheet ∈ component.2.labels ∧ component.2.labels.length = 1 := by
  rcases (cover.decomposition vertex).component_contains sheet with ⟨component, hMem, hIn⟩
  have hBaseEq : component.1 = sheet := by
    have hBack := component.2.base_mem_of_common (Orbit.ofPermutation (cover.localPermutation vertex) sheet)
      hIn (Orbit.ofPermutation (cover.localPermutation vertex) sheet).base_mem
    have hSingle : (Orbit.ofPermutation (cover.localPermutation vertex) sheet).labels.length = 1 :=
      orbit_length_of_fixed fixed _
    have hBaseIn : component.1 ∈ [sheet] := by
      have hEq := (Orbit.ofPermutation (cover.localPermutation vertex) sheet).labels_eq
      rw [hSingle] at hEq
      have hOfFn : List.ofFn (fun index : Fin 1 =>
          iterateForward (cover.localPermutation vertex) index.val sheet) = [sheet] := rfl
      rw [hEq, hOfFn] at hBack
      exact hBack
    cases hBaseIn with
    | head => rfl
    | tail _ hNil => nomatch hNil
  have hFixedBase : (cover.localPermutation vertex).forward component.1 = component.1 :=
    hBaseEq.symm ▸ fixed
  exact ⟨component, hMem, hIn, orbit_length_of_fixed hFixedBase component.2⟩

/-- When the local permutation fixes every sheet, there are `d` lifted vertices and ramification defect zero. -/
public theorem cycleCount_of_all_fixed (cover : SewnBranchedCover degree base) (vertex : Fin base.vertices)
    (allFixed : ∀ sheet, (cover.localPermutation vertex).forward sheet = sheet) :
    cover.cycleCount vertex = degree ∧ cover.ramificationDefect vertex = 0 := by
  have hCycles : cover.cycleCount vertex = degree :=
    components_length_of_all_fixed allFixed (cover.decomposition vertex)
  refine ⟨hCycles, ?_⟩
  unfold ramificationDefect
  rw [hCycles]
  omega0

/-- When the local permutation is a single cycle, there is one lifted vertex and defect `d - 1`. -/
public theorem cycleCount_of_singleCycle (cover : SewnBranchedCover degree base) (vertex : Fin base.vertices)
    (single : IsSingleCycle (cover.localPermutation vertex)) :
    cover.cycleCount vertex = 1 ∧ cover.ramificationDefect vertex = degree - 1 := by
  have hCycles : cover.cycleCount vertex = 1 :=
    (cover.decomposition vertex).components_length_singleCycle cover.degreePositive single
  refine ⟨hCycles, ?_⟩
  unfold ramificationDefect
  rw [hCycles]

/-- The lifted vertex enumeration has one entry per local permutation cycle across all base vertices. -/
public theorem liftedVertices_length (cover : SewnBranchedCover degree base) :
    cover.liftedVertices.length = cover.totalCycleCount := by
  unfold liftedVertices totalCycleCount
  exact (length_flatten_ofFn_ragged (Alpha := cover.LiftedVertex) _).trans
    (finSum_congr (fun _ => OfFn.Basic.length_ofFn))

/-- Each open base edge has exactly `d` lifts. -/
public theorem liftedEdges_length (cover : SewnBranchedCover degree base) :
    cover.liftedEdges.length = base.edges * degree :=
  Flatten.length_flatten_ofFn (fun edge sheet => (edge, sheet))

/-- Each open base face has exactly `d` lifts. -/
public theorem liftedFaces_length (cover : SewnBranchedCover degree base) :
    cover.liftedFaces.length = base.faces * degree :=
  Flatten.length_flatten_ofFn (fun face sheet => (face, sheet))

/-- Total lifted vertices plus total ramification defect equals `V · d`. -/
public theorem totalCycleCount_add_defect (cover : SewnBranchedCover degree base) :
    cover.totalCycleCount + cover.totalRamificationDefect = base.vertices * degree := by
  unfold totalCycleCount totalRamificationDefect
  rw [finSum_add]
  have hPoint : ∀ v : Fin base.vertices, cover.cycleCount v + cover.ramificationDefect v = degree := by
    intro v
    have hLe := cover.cycleCount_le_degree v
    unfold ramificationDefect
    omega0
  rw [finSum_congr hPoint, finSum_const]

/-- Euler characteristic `V_cover - E_cover + F_cover` of the sewn branched cover. -/
@[expose] public def eulerCharacteristic (cover : SewnBranchedCover degree base) : Int :=
  (cover.liftedVertices.length : Int) - (cover.liftedEdges.length : Int) + (cover.liftedFaces.length : Int)

/-- Standalone Riemann–Hurwitz theorem for a checked degree-`d` sewn branched cover over an arbitrary closed
oriented base surface: `χ(cover) = d · χ(base) − Σ_v (d − #cycles(v))`. -/
public theorem eulerCharacteristic_eq_riemannHurwitz (cover : SewnBranchedCover degree base) :
    cover.eulerCharacteristic =
      (degree : Int) * base.eulerCharacteristic - (cover.totalRamificationDefect : Int) := by
  unfold eulerCharacteristic BaseCellDecomposition.eulerCharacteristic
  rw [cover.liftedVertices_length, cover.liftedEdges_length, cover.liftedFaces_length]
  have hVert : (cover.totalCycleCount : Int) + (cover.totalRamificationDefect : Int) =
      (base.vertices : Int) * (degree : Int) :=
    (Int.natCast_add _ _).symm.trans
      ((congrArg Int.ofNat cover.totalCycleCount_add_defect).trans (Int.natCast_mul _ _))
  have hEdge : ((base.edges * degree : Nat) : Int) = (base.edges : Int) * (degree : Int) :=
    Int.natCast_mul base.edges degree
  have hFace : ((base.faces * degree : Nat) : Int) = (base.faces : Int) * (degree : Int) :=
    Int.natCast_mul base.faces degree
  rw [hEdge, hFace]
  have hLinear : (cover.totalCycleCount : Int) =
      (base.vertices : Int) * (degree : Int) - (cover.totalRamificationDefect : Int) := by
    omega0
  rw [hLinear]
  ring1

/-- Local ramification index `e_P` (orbit length) at a lifted vertex `P`. -/
@[expose] public def ramificationIndex (cover : SewnBranchedCover degree base)
    (point : cover.LiftedVertex) : Nat :=
  ((cover.decomposition point.1).components.get point.2).2.labels.length

/-- Every lifted vertex has a positive ramification index `e_P ≥ 1`. -/
public theorem ramificationIndex_pos (cover : SewnBranchedCover degree base)
    (point : cover.LiftedVertex) :
    0 < cover.ramificationIndex point :=
  ((cover.decomposition point.1).components.get point.2).2.labels_positive

/-- Helper: mapping over a list append and summing distributes over addition. -/
private theorem sum_map_append {Alpha : Type _} (f : Alpha → Nat) (xs ys : List Alpha) :
    ((xs ++ ys).map f).sum = (xs.map f).sum + (ys.map f).sum := by
  induction xs with
  | nil =>
      rw [List.nil_append, List.map_nil, List.sum_nil, Nat.zero_add]
  | cons head tail ih =>
      rw [List.cons_append, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih, Nat.add_assoc]

/-- Helper: summing `f` over `List.ofFn (fun i => xs.get i)` equals `(xs.map f).sum`. -/
private theorem sum_map_ofFn_get {Alpha : Type _} (xs : List Alpha) (f : Alpha → Nat) :
    ((List.ofFn fun i : Fin xs.length => xs.get i).map f).sum = (xs.map f).sum := by
  induction xs with
  | nil => rfl
  | cons head tail ih =>
      rw [OfFn.Basic.ofFn_succ, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
      exact congrArg (f head + ·) ih

/-- Helper: summing `f` over a flattened `List.ofFn` table equals the `finSum` of row sums. -/
private theorem sum_map_flatten_ofFn {n : Nat} {Alpha : Type _} (rows : Fin n → List Alpha)
    (f : Alpha → Nat) :
    (((List.ofFn rows).flatten).map f).sum = finSum (fun i => ((rows i).map f).sum) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [OfFn.Basic.ofFn_succ, List.flatten_cons, sum_map_append, ih, finSum_succ]

/-- The ramification defect `d - #cycles(v)` at a base vertex equals `Σ_{P ↦ v} (e_P - 1)`. -/
public theorem ramificationDefect_eq_sum_ramificationIndex_pred (cover : SewnBranchedCover degree base)
    (vertex : Fin base.vertices) :
    cover.ramificationDefect vertex =
      ((cover.decomposition vertex).components.map (fun c => c.2.labels.length - 1)).sum := by
  have flatSum : ∀ (components : List ((b : Fin degree) × (cover.localPermutation vertex).Orbit b)),
      (components.map (fun c => c.2.labels.length - 1)).sum + components.length =
        (components.flatMap (fun c => c.2.labels)).length := by
    intro components
    induction components with
    | nil => rfl
    | cons head tail ih =>
        rw [List.map_cons, List.sum_cons, List.length_cons, Flatten.flatMap_cons, Append.length_append]
        have hPos : 0 < head.2.labels.length := head.2.labels_positive
        omega0
  have total := flatSum (cover.decomposition vertex).components
  rw [← (cover.decomposition vertex).labels_eq, (cover.decomposition vertex).labels_length] at total
  have hLe := cover.cycleCount_le_degree vertex
  unfold ramificationDefect cycleCount at *
  omega0

/-- The total ramification defect equals `Σ_{P ∈ cover} (e_P - 1)` summed over all lifted vertices. -/
public theorem totalRamificationDefect_eq_sum_lifted (cover : SewnBranchedCover degree base) :
    cover.totalRamificationDefect =
      (cover.liftedVertices.map (fun point => cover.ramificationIndex point - 1)).sum := by
  let rows : Fin base.vertices → List cover.LiftedVertex := fun vertex =>
    List.ofFn fun cycle : Fin (cover.cycleCount vertex) => (⟨vertex, cycle⟩ : cover.LiftedVertex)
  have hFlat : (cover.liftedVertices.map (fun point => cover.ramificationIndex point - 1)).sum =
      finSum (fun vertex => ((rows vertex).map (fun point => cover.ramificationIndex point - 1)).sum) :=
    sum_map_flatten_ofFn rows (fun point => cover.ramificationIndex point - 1)
  rw [hFlat]
  unfold totalRamificationDefect
  apply finSum_congr
  intro vertex
  rw [cover.ramificationDefect_eq_sum_ramificationIndex_pred vertex]
  have hRow : ((rows vertex).map (fun point => cover.ramificationIndex point - 1)).sum =
      ((List.ofFn fun cycle : Fin (cover.decomposition vertex).components.length =>
        (cover.decomposition vertex).components.get cycle).map (fun c => c.2.labels.length - 1)).sum := by
    have hMap : ∀ {m : Nat} {A B : Type _} (g : Fin m → A) (h : A → B),
        (List.ofFn g).map h = List.ofFn (fun i => h (g i)) := by
      intro m A B g h
      induction m with
      | zero => rfl
      | succ m ih => rw [OfFn.Basic.ofFn_succ, List.map_cons, OfFn.Basic.ofFn_succ, ih]
    have hLeft : (rows vertex).map (fun point => cover.ramificationIndex point - 1) =
        List.ofFn (fun cycle : Fin (cover.cycleCount vertex) =>
          cover.ramificationIndex ⟨vertex, cycle⟩ - 1) :=
      hMap (fun cycle : Fin (cover.cycleCount vertex) => (⟨vertex, cycle⟩ : cover.LiftedVertex))
        (fun point => cover.ramificationIndex point - 1)
    have hRight : (List.ofFn fun cycle : Fin (cover.decomposition vertex).components.length =>
          (cover.decomposition vertex).components.get cycle).map (fun c => c.2.labels.length - 1) =
        List.ofFn (fun cycle : Fin (cover.decomposition vertex).components.length =>
          ((cover.decomposition vertex).components.get cycle).2.labels.length - 1) :=
      hMap (fun cycle : Fin (cover.decomposition vertex).components.length =>
        (cover.decomposition vertex).components.get cycle)
        (fun c => c.2.labels.length - 1)
    exact congrArg List.sum (hLeft.trans hRight.symm)
  rw [hRow, sum_map_ofFn_get]

/-- Standalone Riemann–Hurwitz theorem in ramification-index form:
`χ(cover) = d · χ(base) − Σ_{P ∈ cover} (e_P − 1)`. -/
public theorem eulerCharacteristic_eq_riemannHurwitz_ramificationIndex (cover : SewnBranchedCover degree base) :
    cover.eulerCharacteristic =
      (degree : Int) * base.eulerCharacteristic -
        ((cover.liftedVertices.map (fun point => cover.ramificationIndex point - 1)).sum : Int) := by
  rw [← cover.totalRamificationDefect_eq_sum_lifted]
  exact cover.eulerCharacteristic_eq_riemannHurwitz

/-- Over a sphere polygon base (`χ(base) = 2`), Riemann–Hurwitz simplifies to `χ(cover) = 2d - defect`. -/
public theorem eulerCharacteristic_spherePolygon {baseCount : Nat}
    (cover : SewnBranchedCover degree (BaseCellDecomposition.spherePolygon baseCount)) :
    cover.eulerCharacteristic = 2 * (degree : Int) - (cover.totalRamificationDefect : Int) := by
  rw [cover.eulerCharacteristic_eq_riemannHurwitz, BaseCellDecomposition.spherePolygon_eulerCharacteristic]
  omega0

/-- Extract a checked `SewnBranchedCover` directly from the actual lower-edge attachments of a sewn sphere polygon
via `Ramified.Polygon.vertexLink`. -/
@[expose] public def ofPolygon {sheets baseCount : Nat} (sheetsPos : 0 < sheets) (basePos : 0 < baseCount)
    (lower : Fin baseCount → Bijection sheets sheets) :
    SewnBranchedCover sheets (BaseCellDecomposition.spherePolygon baseCount) where
  degreePositive := sheetsPos
  localPermutation := Ramified.Polygon.vertexLink basePos lower
  decomposition := fun vertex => CompleteDecomposition.ofBijection (Ramified.Polygon.vertexLink basePos lower vertex)

/-- The local permutation extracted by `ofPolygon` at each base vertex is `Ramified.Polygon.vertexLink`. -/
public theorem ofPolygon_localPermutation {sheets baseCount : Nat} (sheetsPos : 0 < sheets) (basePos : 0 < baseCount)
    (lower : Fin baseCount → Bijection sheets sheets) (vertex : Fin baseCount) :
    (ofPolygon sheetsPos basePos lower).localPermutation vertex =
      Ramified.Polygon.vertexLink basePos lower vertex :=
  rfl

end SewnBranchedCover

end Purelib.Topology.BranchedCover
