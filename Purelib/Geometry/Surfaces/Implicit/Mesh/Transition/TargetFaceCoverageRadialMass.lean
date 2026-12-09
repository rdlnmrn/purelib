module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Transition.TargetFace.Coverage.Radial
public import Purelib.Geometry.Triangles.BoxRefinement.Halfspaces.Area
import Purelib.Geometry.Triangles.BoxRefinement.Halfspaces.Area.Refinement
public import Purelib.Data.Fin.Check
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Algebra.FiniteSum.Fin.Balanced
import Purelib.Data.Fin
import Purelib.Data.List.OfFn.Basic

/-! # Owned signed mass and the original cached curvature over a complete radial grid -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.TargetFaceRows.Coverage

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr sumFin_ite_eq sumFin_mul_right sumFin_swap
  sumListBalanced sumListBalanced_eq)
open Purelib.Data.Fin (Check divNat modNat divNat_mkDivMod modNat_mkDivMod)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Polygons.SignedArea
open Purelib.Geometry.Triangles.BoxRefinement (HalfspaceClip areaSum_flatten_ofFn)
open Purelib.Geometry.Triangles.BoxRefinement.RectangleCover (ChildPlacement)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond
open FaceLift (CurvatureObservation)

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {mesh : Prepared input equation} {index : Fin mesh.flat.faceCount}
  {count : Nat} {children : Fin count → Fin 3 → Vector3 Rational}
  {rows : ∀ child, TargetFaceRows mesh index (children child)} {saved : Coverage rows}
  {weights : Fin 3 → Rational} {seed : FaceLift mesh index weights}
  {spatial extra : Nat} {quarter : QuarterPeriod.Quadrature}
  {original : CurvatureObservation seed spatial extra quarter} {row column : Fin original.cells.length}

set_option genInjectivity false in
/-- The exact signed areas of an original radial cell's already owned clips.

Each area is read from the same retained cut leaves. The total keeps
these areas, including zero contacts, in their original atom order.
-/
public structure CellMass (saved : Coverage rows) (original : CurvatureObservation seed spatial extra quarter)
    (row column : Fin original.cells.length) where
  /-- The actual radial clip of every originally placed cover atom. -/
  clips : RadialClips saved original row column
  /-- The materialized signed areas in the order of the original cover atoms. -/
  areas : DependentVector fun _ : Fin saved.cover.work.leaves.length => Rational
  /-- Read each cached value using the same original selected clip leaves. -/
  area_eq : ∀ atom, areas.get atom = (clips.get atom).selectedArea
  /-- The cached signed total of every stored atom area. -/
  total : Rational
  /-- The cached total folds exactly the same signed atom areas. -/
  total_eq : total = sumFin areas.get

namespace CellMass

/-- Map clipped leaves to their selected areas by walking the leaf and clip spines in lockstep. -/
private def mapClipsToArea {lines : List (Canonical × Canonical)} :
    (leaves : List CoordinateTriangle) →
    DependentVector (fun atom : Fin leaves.length =>
      HalfspaceClip lines (leaves.get atom)) →
    DependentVector (fun _ : Fin leaves.length => Rational)
  | [], .nil => .nil
  | _ :: rest, .cons clip tail => .cons clip.selectedArea (mapClipsToArea rest tail)

/-- Reading an entry from `mapClipsToArea` recovers `selectedArea` of the corresponding clip. -/
private theorem mapClipsToArea_get {lines : List (Canonical × Canonical)} :
    (leaves : List CoordinateTriangle) →
    (clips : DependentVector (fun atom : Fin leaves.length =>
      HalfspaceClip lines (leaves.get atom))) →
    (atom : Fin leaves.length) →
    (mapClipsToArea leaves clips).get atom = (clips.get atom).selectedArea
  | [], .nil, atom => Fin.elim0 atom
  | _ :: _, .cons _ _, ⟨0, _⟩ => rfl
  | _ :: rest, .cons _ tail, ⟨k + 1, bound⟩ =>
      mapClipsToArea_get rest tail ⟨k, Nat.lt_of_succ_lt_succ bound⟩

/-- Transport lockstep clip-to-area mapping across a leaf-list equality without recomputing `leaves`. -/
private def mapClipsToAreaOn {lines : List (Canonical × Canonical)}
    {fast orig : List CoordinateTriangle} (h : fast = orig)
    (clips : DependentVector (fun atom : Fin orig.length => HalfspaceClip lines (orig.get atom))) :
    DependentVector (fun _ : Fin orig.length => Rational) :=
  h ▸ mapClipsToArea fast (h.symm ▸ clips)

/-- Reading an entry from `mapClipsToAreaOn` recovers `selectedArea` of the corresponding clip. -/
private theorem mapClipsToAreaOn_get {lines : List (Canonical × Canonical)}
    {fast orig : List CoordinateTriangle} (h : fast = orig)
    (clips : DependentVector (fun atom : Fin orig.length => HalfspaceClip lines (orig.get atom)))
    (atom : Fin orig.length) :
    (mapClipsToAreaOn h clips).get atom = (clips.get atom).selectedArea := by
  cases h
  exact mapClipsToArea_get fast clips atom

/-- Materialize a rational dependent vector as a list in one linear pass without reading `n`. -/
private def toRationalList {n : Nat} (vec : DependentVector (fun _ : Fin n => Rational)) : List Rational :=
  match vec with
  | .nil => []
  | .cons head tail => head :: toRationalList tail

/-- Linear list conversion matches `List.ofFn` of the stored entries. -/
private theorem toRationalList_eq : {n : Nat} →
    (vec : DependentVector (fun _ : Fin n => Rational)) →
    toRationalList vec = List.ofFn vec.get
  | 0, .nil => by rw [List.ofFn_zero]; rfl
  | _ + 1, .cons head tail => by
      rw [Purelib.Data.List.OfFn.Basic.ofFn_succ]
      exact congrArg (head :: ·) (toRationalList_eq tail)

/-- Zip leaves, placements, and clips in one linear pass without recomputing `LineSequence.leaves`. -/
private def collectOwnerFaces {lines : List (Canonical × Canonical)} {count : Nat}
    {source : Fin count → CoordinateTriangle} (owner : Fin count) :
    (leaves : List CoordinateTriangle) →
    (placements : DependentVector (fun atom : Fin leaves.length =>
      ChildPlacement source (leaves.get atom))) →
    (∀ atom, (placements.get atom).Complete) →
    DependentVector (fun atom : Fin leaves.length =>
      HalfspaceClip lines (leaves.get atom)) →
    List (List CoordinateTriangle)
  | [], .nil, _, .nil => []
  | _ :: rest, .cons pHead pTail, hp, .cons cHead cTail =>
      let piece := if owner = (pHead.sourceIndex (hp 0)).val then cHead.selectedFaces else []
      piece :: collectOwnerFaces owner rest pTail (fun i => hp i.succ) cTail

/-- Linear lockstep owner-face collection agrees with `List.ofFn`. -/
private theorem collectOwnerFaces_eq {lines : List (Canonical × Canonical)} {count : Nat}
    {source : Fin count → CoordinateTriangle} (owner : Fin count) :
    (leaves : List CoordinateTriangle) →
    (placements : DependentVector (fun atom : Fin leaves.length =>
      ChildPlacement source (leaves.get atom))) →
    (hp : ∀ atom, (placements.get atom).Complete) →
    (clips : DependentVector (fun atom : Fin leaves.length =>
      HalfspaceClip lines (leaves.get atom))) →
    collectOwnerFaces owner leaves placements hp clips =
      List.ofFn (fun atom =>
        if owner = ((placements.get atom).sourceIndex (hp atom)).val then
          (clips.get atom).selectedFaces
        else [])
  | [], .nil, _, .nil => by rw [List.ofFn_zero]; rfl
  | _ :: rest, .cons pHead pTail, hp, .cons cHead cTail => by
      rw [Purelib.Data.List.OfFn.Basic.ofFn_succ]
      exact congrArg (_ :: ·) (collectOwnerFaces_eq owner rest pTail (fun i => hp i.succ) cTail)

/-- Transport lockstep owner-face collection across a leaf-list equality without recomputing `leaves`. -/
private def collectOwnerFacesOn {lines : List (Canonical × Canonical)} {count : Nat}
    {source : Fin count → CoordinateTriangle} (owner : Fin count)
    {fast orig : List CoordinateTriangle} (h : fast = orig)
    (placements : DependentVector (fun atom : Fin orig.length => ChildPlacement source (orig.get atom)))
    (hp : ∀ atom, (placements.get atom).Complete)
    (clips : DependentVector (fun atom : Fin orig.length => HalfspaceClip lines (orig.get atom))) :
    List (List CoordinateTriangle) :=
  collectOwnerFaces owner fast (h.symm ▸ placements) (by cases h; exact hp) (h.symm ▸ clips)

/-- Transporting the leaf list equality preserves lockstep owner-face collection. -/
private theorem collectOwnerFacesOn_eq {lines : List (Canonical × Canonical)} {count : Nat}
    {source : Fin count → CoordinateTriangle} (owner : Fin count)
    {fast orig : List CoordinateTriangle} (h : fast = orig)
    (placements : DependentVector (fun atom : Fin orig.length => ChildPlacement source (orig.get atom)))
    (hp : ∀ atom, (placements.get atom).Complete)
    (clips : DependentVector (fun atom : Fin orig.length => HalfspaceClip lines (orig.get atom))) :
    collectOwnerFacesOn owner h placements hp clips =
      collectOwnerFaces owner orig placements hp clips := by
  cases h
  rfl

/-- Build the original clips, read each signed area once, and materialize their original total. -/
public def build (saved : Coverage rows) (original : CurvatureObservation seed spatial extra quarter)
    (row column : Fin original.cells.length) : CellMass saved original row column :=
  let clips := saved.clipRadial original row column
  let areas := mapClipsToAreaOn saved.cover.work.leavesFast_eq clips
  ⟨clips, areas, mapClipsToAreaOn_get saved.cover.work.leavesFast_eq clips,
    sumListBalanced (toRationalList areas), by
      rw [sumListBalanced_eq, toRationalList_eq]
      rfl⟩

/-- Collect matching rational entries from two dependent vectors in one linear pass, skipping zeros. -/
private def collectMatching.{u} {n : Nat} {A : Fin n → Type u}
    {P : (i : Fin n) → A i → Prop}
    (keep : (i : Fin n) → (a : A i) → P i a → Bool)
    (first : DependentVector A) (hp : ∀ i, P i (first.get i))
    (second : DependentVector (fun _ : Fin n => Rational)) : List Rational :=
  match first with
  | .nil => []
  | .cons aHead aTail =>
      match second with
      | .cons bHead bTail =>
          let rest := collectMatching (fun i => keep i.succ) aTail (fun i => hp i.succ) bTail
          if keep 0 aHead (hp 0) then bHead :: rest else rest

/-- Folding matching rational entries agrees with folding conditional zeros over `List.ofFn`. -/
private theorem collectMatching_foldl.{u} : {n : Nat} → {A : Fin n → Type u} →
    {P : (i : Fin n) → A i → Prop} →
    (keep : (i : Fin n) → (a : A i) → P i a → Bool) →
    (first : DependentVector A) → (hp : ∀ i, P i (first.get i)) →
    (second : DependentVector (fun _ : Fin n => Rational)) → (acc : Rational) →
    (collectMatching keep first hp second).foldl (· + ·) acc =
      (List.ofFn (fun i => if keep i (first.get i) (hp i) then second.get i else 0)).foldl (· + ·) acc
  | 0, _, _, _, .nil, _, .nil, _ => by rw [List.ofFn_zero]; rfl
  | _ + 1, _, _, keep, .cons aHead aTail, hp, .cons bHead bTail, acc => by
      rw [Purelib.Data.List.OfFn.Basic.ofFn_succ]
      change (if keep 0 aHead (hp 0) then
            bHead :: collectMatching (fun i => keep i.succ) aTail (fun i => hp i.succ) bTail
          else collectMatching (fun i => keep i.succ) aTail (fun i => hp i.succ) bTail).foldl (· + ·) acc =
        (List.ofFn (fun i => if keep i.succ (aTail.get i) (hp i.succ) then bTail.get i else 0)).foldl (· + ·)
          (acc + if keep 0 aHead (hp 0) then bHead else 0)
      cases keep 0 aHead (hp 0)
      · change (collectMatching (fun i => keep i.succ) aTail (fun i => hp i.succ) bTail).foldl (· + ·) acc =
          (List.ofFn _).foldl (· + ·) (acc + 0)
        rw [add_zero]
        exact collectMatching_foldl (fun i => keep i.succ) aTail (fun i => hp i.succ) bTail acc
      · exact collectMatching_foldl (fun i => keep i.succ) aTail (fun i => hp i.succ) bTail (acc + bHead)

/-- The original mass assigned to the given original common child, in native signed area units. -/
public def ownerArea (cell : CellMass saved original row column) (owner : Fin count) : Rational :=
  sumListBalanced (collectMatching (P := fun _ placement => placement.Complete)
    (fun _ placement complete => decide (owner = (placement.sourceIndex complete).val))
    saved.cover.placements saved.covered cell.areas)

/-- The linear balanced `ownerArea` agrees with the original `sumFin` definition. -/
private theorem ownerArea_eq_sumFin (cell : CellMass saved original row column) (owner : Fin count) :
    cell.ownerArea owner =
      sumFin fun atom => if owner = (saved.radialAtomOwner atom).val then cell.areas.get atom else 0 := by
  unfold ownerArea
  rw [sumListBalanced_eq, collectMatching_foldl]
  change sumFin (fun atom =>
      if decide (owner = ((saved.cover.placements.get atom).sourceIndex (saved.covered atom)).val) = true
      then cell.areas.get atom else 0) = _
  exact sumFin_congr fun atom => by
    rw [saved.radialAtomOwner_eq atom]
    by_cases same : owner = ((saved.cover.placements.get atom).sourceIndex (saved.covered atom)).val
    · rw [decide_eq_true same, ite_eq_left rfl, ite_eq_left same]
    · rw [decide_eq_false same, ite_eq_right (by decide), ite_eq_right same]

/-- The actual selected native faces of the original atoms assigned to this child. -/
public def ownerFaces (cell : CellMass saved original row column) (owner : Fin count) : List CoordinateTriangle :=
  (collectOwnerFacesOn owner saved.cover.work.leavesFast_eq saved.cover.placements
    saved.covered cell.clips).flatten

/-- The stored native child's signed atom masses read exactly through those same selected triangles. -/
public theorem ownerFaces_area (cell : CellMass saved original row column) (owner : Fin count) :
    CoordinateFan.areaSum (cell.ownerFaces owner) = cell.ownerArea owner := by
  rw [ownerArea_eq_sumFin]
  unfold ownerFaces
  rw [collectOwnerFacesOn_eq owner saved.cover.work.leavesFast_eq saved.cover.placements
      saved.covered cell.clips,
    collectOwnerFaces_eq, areaSum_flatten_ofFn]
  apply sumFin_congr
  intro atom
  rw [saved.radialAtomOwner_eq atom]
  by_cases same : owner = ((saved.cover.placements.get atom).sourceIndex (saved.covered atom)).val
  · rw [ite_eq_left same, ite_eq_left same, (cell.clips.get atom).selectedFaces_area, cell.area_eq atom]
  · rw [ite_eq_right same, ite_eq_right same]
    rfl

/-- Summing the original child assignments counts each actual clipped mass exactly once. -/
public theorem sum_ownerArea (cell : CellMass saved original row column) :
    sumFin cell.ownerArea = cell.total := by
  rw [sumFin_congr cell.ownerArea_eq_sumFin, sumFin_swap, cell.total_eq]
  exact sumFin_congr (fun atom => sumFin_ite_eq (saved.radialAtomOwner atom).val (fun _ => cell.areas.get atom))

end CellMass

/-- The original two-dimensional sample grid retains one exact signed mass bank per original cell. -/
public abbrev RadialMass (saved : Coverage rows) (original : CurvatureObservation seed spatial extra quarter) :=
  DependentVector fun slot : Fin (original.cells.length * original.cells.length) =>
    CellMass saved original (divNat slot) (modNat slot)

namespace RadialMass

/-- Check exact area conservation of a single original cell with its originally retained radial weight. -/
@[expose] public def Conserved (bank : RadialMass saved original)
    (slot : Fin (original.cells.length * original.cells.length)) : Prop :=
  (bank.get slot).total = original.spatialWeight (divNat slot) (modNat slot)

/-- Original cell mass conservation is an exact comparison of the two actual rational weights. -/
public instance conservedDecidable (bank : RadialMass saved original)
    (slot : Fin (original.cells.length * original.cells.length)) : Decidable (bank.Conserved slot) := by
  change Decidable ((bank.get slot).total = original.spatialWeight (divNat slot) (modNat slot))
  infer_instance

/-- Fold one child's original signed quarter terms without recomputing any original density.

The original sample and its sign remain the coefficient of all of its
owned area pieces. Full-turn normalization is applied after the complete
child sum.
-/
public def ownerQuarter (bank : RadialMass saved original) (owner : Fin count) : Rational :=
  original.sumGrid fun row column =>
    (bank.get (Fin.mkDivMod row column)).ownerArea owner * ((original.samples.get row).get column).quarterRead

/-- Read the exact signed native area and cached quarter coefficient of every original cell owned by this child. -/
public theorem ownerQuarter_eq (bank : RadialMass saved original) (owner : Fin count) :
    bank.ownerQuarter owner = original.sumGrid (fun row column =>
      (bank.get (Fin.mkDivMod row column)).ownerArea owner * ((original.samples.get row).get column).quarterRead) :=
  (rfl)

/-- The signed child sum in the original reading's full-turn units. -/
public def value (bank : RadialMass saved original) : Rational :=
  sumFin bank.ownerQuarter / quarter.fullTurnDenominator

/-- Read the normalized value as the exact sum of its original child quarters. -/
public theorem value_eq_ownerQuarter (bank : RadialMass saved original) :
    bank.value = sumFin bank.ownerQuarter / quarter.fullTurnDenominator := (rfl)

/-- Exact conservation of every original cell recovers the whole original normalized reading.

The proof permutes the finite owner and cell folds, counts each signed
piece once, and applies the same original cached quarter value to the
unchanged original spatial weight.
-/
public theorem value_eq_original (bank : RadialMass saved original)
    (paid : ∀ slot, bank.Conserved slot) : bank.value = original.value := by
  unfold value
  rw [original.value_eq_grid, original.sumGrid_eq]
  apply congrArg (fun area : Rational => area / quarter.fullTurnDenominator)
  let term := fun owner row column =>
    (bank.get (Fin.mkDivMod row column)).ownerArea owner * ((original.samples.get row).get column).quarterRead
  calc
    _ = sumFin (fun owner => sumFin (fun row => sumFin (term owner row))) :=
      sumFin_congr (fun owner => original.sumGrid_eq (term owner))
    _ = sumFin (fun row => sumFin (fun column => sumFin (fun owner => term owner row column))) := by
      rw [sumFin_swap]
      exact sumFin_congr fun row => sumFin_swap (fun owner column => term owner row column)
    _ = _ := by
      apply sumFin_congr
      intro row
      apply sumFin_congr
      intro column
      dsimp only [term]
      rw [sumFin_mul_right, CellMass.sum_ownerArea]
      apply congrArg (fun area => area * ((original.samples.get row).get column).quarterRead)
      have same := paid (Fin.mkDivMod row column)
      unfold Conserved at same
      exact same.trans (congrArg₂ original.spatialWeight
        (divNat_mkDivMod row column) (modNat_mkDivMod row column))

end RadialMass

/-- Retain the exact original mass bank and the result of checking all of its original cells.

Failure names an actual original row-major occurrence and preserves
both its materialized clip mass and the original radial weight used in
its comparison.
-/
public def inspectRadialMass (saved : Coverage rows) (original : CurvatureObservation seed spatial extra quarter) :
    (bank : RadialMass saved original) × Check bank.Conserved :=
  let bank : RadialMass saved original := DependentVector.ofFn fun slot =>
    CellMass.build saved original (divNat slot) (modNat slot)
  ⟨bank, Check.check bank.Conserved⟩

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.TargetFaceRows.Coverage
