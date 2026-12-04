module

public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Overlap.Boundary.Residual
public import Purelib.Geometry.Triangles.BoxRefinement.LineCuts.RectangleCover
public import Purelib.Algebra.FiniteSum.Rational.Squares
import Purelib.Data.Fin
import Purelib.Data.List.Filter
import Purelib.Data.List.Map
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Rat.Fraction

/-! # Assign actual independent target atoms to projected source faces or original boundary strips -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Boundary.Subedge

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_add sumFin_congr sumFin_ite_eq sumFin_swap sumFin_zero)
open Purelib.Algebra.FiniteSum.Rational.Squares
  (coordinateSum coordinateSum_map_ofFn coordinateSum_map_flatten_ofFn)
open Purelib.Data.Fin (addCases addCases_left addCases_right divNat modNat divNat_mkDivMod modNat_mkDivMod)
open Purelib.Data.List.Filter (mem_filter filter_cons_of_pos filter_cons_of_neg)
open Purelib.Data.List.OfFn.Basic (mem_ofFn)
open Purelib.Data.List.Map (map_map)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar (Triangle)
open Purelib.Geometry.Triangles
open BoxRefinement.RectangleCover (TriangleScan VerticesIn)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

variable {equation : Sparse Rational 3} {sourceBox targetBox : Box} {source target : Fin 3}
  {patch : Patch equation sourceBox source} {ranges : DerivativeRanges equation sourceBox} {residual : Rational}
  {sourceCount stripCount : Nat} {triangles : Fin stripCount → Triangle} {sides : Fin stripCount → Fin 3}
  {edges : ∀ index, Subedge patch (triangles index) (sides index)}

/-- A checked target child keeps either its projected source-face index or its original side and strip-face index. -/
public abbrev PlacementOwner (sourceCount stripCount : Nat) :=
  Sum (Fin sourceCount) (Fin stripCount × Fin 2)

/-- Read the actual face of a projected-source or original strip occurrence. -/
@[expose] public def ownerFace (projected : Fin sourceCount → CoordinateTriangle)
    (bounds : ∀ index, Bound (edges index) ranges residual) (chart : Patch equation targetBox target) :
    PlacementOwner sourceCount stripCount → CoordinateTriangle
  | .inl face => projected face
  | .inr (index, slot) => AffineStrip.face (fixedAxis source target) (chart.project (edges index).start)
    (chart.project (edges index).finish) (bounds index).radius slot

/-- Decode the retained finite scan index into its original projected face or strip occurrence. -/
@[expose] public def indexedOwner : Fin (sourceCount + stripCount * 2) → PlacementOwner sourceCount stripCount :=
  addCases Sum.inl (fun index => Sum.inr (divNat index, modNat index))

/-- The scanner uses the actual projected source faces before searching actual envelope faces. -/
@[expose] public def placementFaces (projected : Fin sourceCount → CoordinateTriangle)
    (bounds : ∀ index, Bound (edges index) ranges residual) (chart : Patch equation targetBox target)
    (index : Fin (sourceCount + stripCount * 2)) : CoordinateTriangle :=
  ownerFace projected bounds chart (indexedOwner index)

/-- The finite scan recovers every exact original projected source face at its own index. -/
public theorem placementFaces_source (projected : Fin sourceCount → CoordinateTriangle)
    (bounds : ∀ index, Bound (edges index) ranges residual) (chart : Patch equation targetBox target)
    (index : Fin sourceCount) :
    placementFaces projected bounds chart (Fin.castAdd (stripCount * 2) index) = projected index := by
  unfold placementFaces indexedOwner
  rw [addCases_left]
  rfl

/-- The finite scan recovers both exact envelope triangles at each original side occurrence. -/
public theorem placementFaces_strip (projected : Fin sourceCount → CoordinateTriangle)
    (bounds : ∀ index, Bound (edges index) ranges residual) (chart : Patch equation targetBox target)
    (index : Fin stripCount) (slot : Fin 2) :
    placementFaces projected bounds chart (Fin.natAdd sourceCount (Fin.mkDivMod index slot)) =
      ownerFace projected bounds chart (.inr (index, slot)) := by
  unfold placementFaces indexedOwner
  rw [addCases_right, divNat_mkDivMod, modNat_mkDivMod]

/-- Cut an original target face with the actual source and strip lines, keeping its indexed placement outcomes.

A covering result proves geometric containment of each actual target
atom in its selected original occurrence. The underlying scan keeps
each unresolved cut atom with the failed original containment checks.
-/
public def inspectPlacements (projected : Fin sourceCount → CoordinateTriangle)
    (bounds : ∀ index, Bound (edges index) ranges residual) (chart : Patch equation targetBox target)
    (face : CoordinateTriangle) : TriangleScan (placementFaces projected bounds chart) face :=
  TriangleScan.inspect (placementFaces projected bounds chart) face

variable {projected : Fin sourceCount → CoordinateTriangle}
  {bounds : ∀ index, Bound (edges index) ranges residual} {chart : Patch equation targetBox target}
  {face : CoordinateTriangle}

/-- Read the actual source or strip occurrence of one accepted original target child. -/
public def placedOwner (scan : TriangleScan (placementFaces projected bounds chart) face)
    (atom : Fin scan.work.leaves.length) (complete : (scan.placements.get atom).Complete) :
    {owner : PlacementOwner sourceCount stripCount //
      VerticesIn (scan.work.leaves.get atom) (ownerFace projected bounds chart owner)} :=
  let saved := (scan.placements.get atom).sourceIndex complete
  ⟨indexedOwner saved.val, saved.property⟩

/-- Select exact cut indices using their actual checked original geometric owners. -/
private def selectedLeaves (scan : TriangleScan (placementFaces projected bounds chart) face)
    (complete : ∀ atom, (scan.placements.get atom).Complete)
    (choose : PlacementOwner sourceCount stripCount → Bool) : List (Fin scan.work.leaves.length) :=
  (List.ofFn fun index : Fin scan.work.leaves.length => index).filter
    fun atom => choose (placedOwner scan atom (complete atom)).val

/-- Recognize the exact returned owner of a given boundary strip. -/
private def belongsToStrip (strip : Fin stripCount) : PlacementOwner sourceCount stripCount → Bool
  | .inl _ => false
  | .inr (index, _) => decide (index = strip)

/-- The finite residue of one original target face retains exactly its assigned subedge leaf indices. -/
public def residueLeaves (scan : TriangleScan (placementFaces projected bounds chart) face)
    (complete : ∀ atom, (scan.placements.get atom).Complete) (strip : Fin stripCount) :
    List (Fin scan.work.leaves.length) :=
  selectedLeaves scan complete (belongsToStrip strip)

/-- Every selected target residue leaf keeps the exact indexed strip triangle that contains it. -/
public theorem mem_residueLeaves_iff (scan : TriangleScan (placementFaces projected bounds chart) face)
    (complete : ∀ atom, (scan.placements.get atom).Complete) (strip : Fin stripCount)
    (atom : Fin scan.work.leaves.length) :
    atom ∈ residueLeaves scan complete strip ↔
      ∃ slot, (placedOwner scan atom (complete atom)).val = .inr (strip, slot) := by
  unfold residueLeaves selectedLeaves
  let known := (placedOwner scan atom (complete atom)).val
  constructor
  · intro present
    have retained := (mem_filter.mp present).2
    change (match known with | .inl _ => false | .inr (index, _) => decide (index = strip)) = true at retained
    cases read : known with
    | inl index =>
      rw [read] at retained
      cases retained
    | inr entry =>
      obtain ⟨index, slot⟩ := entry
      rw [read] at retained
      have same : index = strip := of_decide_eq_true retained
      exact ⟨slot, read.trans (congrArg (fun i => Sum.inr (i, slot)) same)⟩
  · rintro ⟨slot, read⟩
    apply mem_filter.mpr
    refine ⟨mem_ofFn.mpr ⟨atom, rfl⟩, ?_⟩
    rw [read]
    exact decide_eq_true rfl

/-- Gather the actual target parent and retained child indices under one selected group of placement owners. -/
private def selectedOccurrences {faceCount : Nat} {faces : Fin faceCount → CoordinateTriangle}
    (scans : ∀ i, TriangleScan (placementFaces projected bounds chart) (faces i))
    (complete : ∀ i atom, ((scans i).placements.get atom).Complete)
    (choose : PlacementOwner sourceCount stripCount → Bool) :
    List ((i : Fin faceCount) × Fin (scans i).work.leaves.length) :=
  (List.ofFn fun i => (selectedLeaves (scans i) (complete i) choose).map fun atom => ⟨i, atom⟩).flatten

/-- Gather the actual target-face and cut-leaf occurrences assigned to one original strip.

The target faces retain their original list order. The dependent pair
keeps every original parent face and that exact scan's atom index.
-/
public def residueOccurrences {faceCount : Nat} {faces : Fin faceCount → CoordinateTriangle}
    (scans : ∀ i, TriangleScan (placementFaces projected bounds chart) (faces i))
    (complete : ∀ i atom, ((scans i).placements.get atom).Complete) (strip : Fin stripCount) :
    List ((i : Fin faceCount) × Fin (scans i).work.leaves.length) :=
  selectedOccurrences scans complete (belongsToStrip strip)

/-- Read the very same assigned target geometry from its retained parent and leaf occurrences. -/
@[expose] public def residueFaces {faceCount : Nat} {faces : Fin faceCount → CoordinateTriangle}
    (scans : ∀ i, TriangleScan (placementFaces projected bounds chart) (faces i))
    (complete : ∀ i atom, ((scans i).placements.get atom).Complete) (strip : Fin stripCount) :
    List CoordinateTriangle :=
  (residueOccurrences scans complete strip).map fun atom => (scans atom.1).work.leaves.get atom.2

/-- Recognize the exact returned owner of one original projected source face. -/
private def belongsToSource (sourceFace : Fin sourceCount) : PlacementOwner sourceCount stripCount → Bool
  | .inl index => decide (index = sourceFace)
  | .inr _ => false

/-- Gather target pieces paired to the same original projected source triangle.

Every occurrence retains its actual target parent and retained cut
index. Strip occurrences stay in their independently assigned groups.
-/
public def sourceOccurrences {faceCount : Nat} {faces : Fin faceCount → CoordinateTriangle}
    (scans : ∀ i, TriangleScan (placementFaces projected bounds chart) (faces i))
    (complete : ∀ i atom, ((scans i).placements.get atom).Complete) (sourceFace : Fin sourceCount) :
    List ((i : Fin faceCount) × Fin (scans i).work.leaves.length) :=
  selectedOccurrences scans complete (belongsToSource sourceFace)

/-- Check the exact original projected source mass against its assigned target pieces.

The actual directed boundary check provides the signed mass equality
when the independent target pieces cover this entire original source
face in its own orientation. Any surviving segment stays in the
original typed outcome.
-/
public def inspectProjectedSource {faceCount : Nat} {faces : Fin faceCount → CoordinateTriangle}
    (scans : ∀ i, TriangleScan (placementFaces projected bounds chart) (faces i))
    (complete : ∀ i atom, ((scans i).placements.get atom).Complete) (sourceFace : Fin sourceCount) :
    BoxRefinement.AreaAlignment.BoundaryInspection [projected sourceFace]
      ((sourceOccurrences scans complete sourceFace).map fun atom => (scans atom.1).work.leaves.get atom.2) :=
  BoxRefinement.AreaAlignment.inspectSegments [projected sourceFace]
    ((sourceOccurrences scans complete sourceFace).map fun atom => (scans atom.1).work.leaves.get atom.2)

/-- Folding a selected list is equivalently folding the same original occurrences with zero for each refusal. -/
private theorem coordinateSum_filter {Item : Type} (selected : Item → Bool) (read : Item → Rational) :
    ∀ items : List Item, coordinateSum ((items.filter selected).map read) =
      coordinateSum (items.map fun item => if selected item then read item else 0)
  | [] => rfl
  | head :: tail => by
    by_cases keep : selected head = true
    · rw [filter_cons_of_pos keep]
      change read head + coordinateSum ((tail.filter selected).map read) =
        (if selected head then read head else 0) + _
      rw [ite_eq_left keep, coordinateSum_filter selected read tail]
    · rw [filter_cons_of_neg keep]
      change coordinateSum ((tail.filter selected).map read) = (if selected head then read head else 0) + _
      rw [ite_eq_right keep, zero_add, coordinateSum_filter selected read tail]

/-- Move the existing finite group scan inside the original parent and child sums. -/
private theorem sum_selectedOccurrences {faceCount groupCount : Nat} {faces : Fin faceCount → CoordinateTriangle}
    (scans : ∀ i, TriangleScan (placementFaces projected bounds chart) (faces i))
    (complete : ∀ i atom, ((scans i).placements.get atom).Complete)
    (choose : Fin groupCount → PlacementOwner sourceCount stripCount → Bool)
    (read : ((i : Fin faceCount) × Fin (scans i).work.leaves.length) → Rational) :
    sumFin (fun group => coordinateSum ((selectedOccurrences scans complete (choose group)).map read)) =
      sumFin (fun i => sumFin (fun atom => sumFin (fun group =>
        if choose group (placedOwner (scans i) atom (complete i atom)).val then read ⟨i, atom⟩ else 0))) := by
  let entry := fun group i (atom : Fin (scans i).work.leaves.length) =>
    if choose group (placedOwner (scans i) atom (complete i atom)).val then read ⟨i, atom⟩ else 0
  calc
    _ = sumFin (fun group => sumFin (fun i => sumFin (entry group i))) := by
      apply sumFin_congr
      intro group
      unfold selectedOccurrences
      rw [coordinateSum_map_flatten_ofFn]
      apply sumFin_congr
      intro i
      unfold selectedLeaves
      rw [map_map, coordinateSum_filter, coordinateSum_map_ofFn]
      rfl
    _ = sumFin (fun i => sumFin (fun group => sumFin (entry group i))) := sumFin_swap _
    _ = _ := sumFin_congr (fun i => sumFin_swap (fun group atom => entry group i atom))

/-- Every actual placement pays exactly one original source or strip group. -/
private theorem sum_owner_read (owner : PlacementOwner sourceCount stripCount) (reading : Rational) :
    sumFin (fun source => if belongsToSource source owner then reading else 0) +
      sumFin (fun strip => if belongsToStrip strip owner then reading else 0) = reading := by
  cases owner with
  | inl source =>
    have left : sumFin (fun i =>
        if belongsToSource (stripCount := stripCount) i (.inl source) then reading else 0) = reading := by
      refine (sumFin_congr ?_).trans (sumFin_ite_eq source (fun _ => reading))
      intro i
      by_cases same : i = source
      · change (if decide (source = i) then reading else 0) = _
        rw [ite_eq_left same, decide_eq_true same.symm, ite_eq_left rfl]
      · change (if decide (source = i) then reading else 0) = _
        rw [ite_eq_right same]
        have other : ¬ source = i := fun equal => same equal.symm
        rw [decide_eq_false other]
        rfl
    have right : sumFin (fun i : Fin stripCount => if belongsToStrip i (.inl source) then reading else 0) = 0 :=
      sumFin_zero
    rw [left, right, add_zero]
  | inr piece =>
    let strip := piece.1
    have left : sumFin (fun i : Fin sourceCount => if belongsToSource i (.inr piece) then reading else 0) = 0 :=
      sumFin_zero
    have right : sumFin (fun i =>
        if belongsToStrip (sourceCount := sourceCount) i (.inr piece) then reading else 0) = reading := by
      refine (sumFin_congr ?_).trans (sumFin_ite_eq strip (fun _ => reading))
      intro i
      by_cases same : i = strip
      · change (if decide (strip = i) then reading else 0) = _
        rw [ite_eq_left same, decide_eq_true same.symm, ite_eq_left rfl]
      · change (if decide (strip = i) then reading else 0) = _
        rw [ite_eq_right same]
        have other : ¬ strip = i := fun equal => same equal.symm
        rw [decide_eq_false other]
        rfl
    rw [left, right, zero_add]

/-- Regroup an original target reading by the actual accepted source and strip assignments.

Each term keeps its target parent and exact cut atom index through
both sums. One accepted atom has one original assigned owner, so
there are no omitted or duplicated target contributions in the fold.
-/
public theorem sum_assigned_readings {faceCount : Nat} {faces : Fin faceCount → CoordinateTriangle}
    (scans : ∀ i, TriangleScan (placementFaces projected bounds chart) (faces i))
    (complete : ∀ i atom, ((scans i).placements.get atom).Complete)
    (read : ((i : Fin faceCount) × Fin (scans i).work.leaves.length) → Rational) :
    sumFin (fun source => coordinateSum ((sourceOccurrences scans complete source).map read)) +
      sumFin (fun strip => coordinateSum ((residueOccurrences scans complete strip).map read)) =
        sumFin (fun i => sumFin (fun atom => read ⟨i, atom⟩)) := by
  unfold sourceOccurrences residueOccurrences
  rw [sum_selectedOccurrences scans complete belongsToSource read,
    sum_selectedOccurrences scans complete belongsToStrip read, ← sumFin_add]
  apply sumFin_congr
  intro i
  rw [← sumFin_add]
  exact sumFin_congr (fun atom => sum_owner_read (placedOwner (scans i) atom (complete i atom)).val (read ⟨i, atom⟩))

end Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Boundary.Subedge
