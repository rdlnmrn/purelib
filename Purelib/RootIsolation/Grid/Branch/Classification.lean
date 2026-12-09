module

import Purelib.RootIsolation.State.WindingOne.Transport
public import Purelib.RootIsolation.Grid.Branch.Location
public import Purelib.Polynomial.Dense.Gaussian.Squarefree.Basic
public import Purelib.Polynomial.Elimination.Axis.Certificate
import Purelib.Polynomial.Clearance.Box.Region.Basic
import Purelib.Polynomial.Winding.Box.Nonnegative.Squarefree
import Purelib.Polynomial.Winding.Box.Region.Complement
import Purelib.Polynomial.Winding.Box.Region.Selection
import Purelib.Polynomial.Winding.Box.Region.Sum
import Purelib.Polynomial.Geometry.Grid.CellSeparation
import Purelib.RootIsolation.Exact.Extraction
import Purelib.RootIsolation.Exact.Ownership.Cardinality
import Purelib.RootIsolation.State.WindingOne.Count
import Purelib.RootIsolation.Track.Newton.Build
import Purelib.Data.Fin
import Purelib.Geometry.Rational.Box.Refinement
import Purelib.Geometry.Rational.Box.Sample
import Purelib.Tactic.QuotientFreeOmega

open Purelib.Polynomial.Dense.Gaussian.Bounds

/-!
# Exact winding classification from degree-complete branch placements

The original state and cell families remain explicit inputs. Degree-many
separated winding-one occurrences exclude an additional separated state.
Finite extraction then gives winding four in every selected cell and zero
in every other retained grid cell, independent of any covering sheet count.
-/

public section

namespace Purelib.RootIsolation.Grid.Branch.Classification

open Purelib
open Purelib.Data
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Purelib.Polynomial.Clearance.Box
open Purelib.Polynomial.Winding.Box.Region
open Purelib.RootIsolation

variable {polynomial : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial}
  {count degreeBound : Nat} {ambient : Box}

/-- A degree-complete original state family placed strictly in distinct retained grid cells. -/
@[expose] def Placement
    (grid : Geometry.Grid.ClearGrid polynomial ambient)
    (states : Fin count → State.WindingOne.Basic.WindingOneState polynomial
      (RootRadius.Box.largeSquareBox polynomial))
    (cells : Fin count → Geometry.Grid.ClearGrid.Cell polynomial ambient) : Prop :=
  count = polynomial.natDegree ∧ (∀ index, cells index ∈ grid.cells) ∧
    (∀ index, (states index).box.StrictInterior (cells index).box) ∧
      (∀ first second, first ≠ second → (cells first).box.Separated (cells second).box) ∧
      (RootRadius.Box.largeSquareBox polynomial).Refines ambient ∧
        ∀ index, (cells index).box.Refines (RootRadius.Box.largeSquareBox polynomial)

variable {grid : Geometry.Grid.ClearGrid polynomial ambient}
  {states : Fin count → State.WindingOne.Basic.WindingOneState polynomial
    (RootRadius.Box.largeSquareBox polynomial)}
  {cells : Fin count → Geometry.Grid.ClearGrid.Cell polynomial ambient}

/-- The original strictly enclosed state boxes inherit separation from their same selected cells. -/
theorem states_separated (placement : Placement grid states cells) (first second : Fin count)
    (different : first ≠ second) : (states first).box.Separated (states second).box :=
  (placement.2.2.2.1 first second different).of_refines
    (Box.Refinement.StrictInterior.refines (placement.2.2.1 first))
    (Box.Refinement.StrictInterior.refines (placement.2.2.1 second))

/-- A degree-complete separated family excludes an additional winding-one occurrence in the retained grid ambient.

Actual extended line clearances put the original state boxes and the extra
box in one common ambient. The finite degree-sharp cardinality theorem is
used inside this proposition proof; the supplied track bank is unchanged.
-/
theorem no_additional_state (higher : 2 ≤ polynomial.natDegree)
    (squarefree : Dense.Gaussian.Squarefree.Basic.SquarefreeCertificate polynomial)
    (elimination : Elimination.Axis.Certificate.AxisSafeCuts.AxisEliminationCertificate polynomial degreeBound)
    (placement : Placement grid states cells) {extraAmbient : Box}
    (extra : State.WindingOne.Basic.WindingOneState polynomial extraAmbient)
    (extraRoot : (RootRadius.Box.largeSquareBox polynomial).Refines extraAmbient)
    (extraIncluded : extraAmbient.Refines ambient)
    (separated : ∀ index, extra.box.Separated (states index).box) : False := by
  have degreePositive : 0 < polynomial.natDegree := (by decide : (0 : Nat) < 2).trans_le higher
  let bound := Clearance.Box.Dominance.Leading.exteriorClearanceBound polynomial ambient
  have boundPositive := Clearance.Box.Dominance.Leading.exteriorClearanceBound_positive degreePositive ambient
  let shared := fun index => State.WindingOne.Transport.enclose (states index) degreePositive ambient
    (Box.refines_refl _) placement.2.2.2.2.1 bound boundPositive rfl
  let extraShared := State.WindingOne.Transport.enclose extra degreePositive ambient
    extraRoot extraIncluded bound boundPositive rfl
  have sharedRead (index : Fin count) : (shared index).box = (states index).box :=
    State.WindingOne.Transport.enclose_box (states index) degreePositive ambient
      (Box.refines_refl _) placement.2.2.2.2.1 bound boundPositive rfl
  have extraRead : extraShared.box = extra.box :=
    State.WindingOne.Transport.enclose_box extra degreePositive ambient
      extraRoot extraIncluded bound boundPositive rfl
  let extended := Data.Fin.cases extraShared shared
  let family := fun index => Track.Newton.Build.ofInitial higher squarefree elimination (extended index)
  have pairwise : ∀ first second, first ≠ second →
      (family first).initial.box.Separated (family second).initial.box := by
    intro first
    refine Data.Fin.cases_induction ?_ (fun first => ?_) first
    · intro second
      refine Data.Fin.cases_induction ?_ (fun second => ?_) second
      · intro different
        exact (different rfl).elim
      · intro _
        change extraShared.box.Separated (shared second).box
        exact Eq.mpr (congrArg₂ (fun left right : Box => left.Separated right) extraRead (sharedRead second))
          (separated second)
    · intro second
      refine Data.Fin.cases_induction ?_ (fun second => ?_) second
      · intro _
        change (shared first).box.Separated extraShared.box
        exact Eq.mpr (congrArg₂ (fun left right : Box => left.Separated right) (sharedRead first) extraRead)
          (Box.separated_symm (separated first))
      · intro different
        change (shared first).box.Separated (shared second).box
        exact Eq.mpr (congrArg₂ (fun left right : Box => left.Separated right) (sharedRead first) (sharedRead second))
          (states_separated placement first second (fun equal => different (congrArg Fin.succ equal)))
  have bound := Exact.Ownership.Cardinality.family_card_le_natDegree higher squarefree elimination
    placement.2.2.2.2.1 family pairwise
  have degreeCount := placement.1
  omega0

/-- Retain a grid cell as its exact clear region without changing its original box or clearance payload. -/
private def region (cell : Geometry.Grid.ClearGrid.Cell polynomial ambient) :
    Region.ClearRegion polynomial ambient :=
  ⟨cell.box, cell.box_refines, cell.box_proper, cell.boundaryClearance⟩

/-- Every retained clear grid cell has nonnegative polynomial winding under the same squarefree input. -/
theorem winding_nonnegative (higher : 2 ≤ polynomial.natDegree)
    (squarefree : Dense.Gaussian.Squarefree.Basic.SquarefreeCertificate polynomial)
    (elimination : Elimination.Axis.Certificate.AxisSafeCuts.AxisEliminationCertificate polynomial degreeBound)
    (cell : Geometry.Grid.ClearGrid.Cell polynomial ambient) :
    0 ≤ Winding.Box.Basic.quadrupledBoxWinding polynomial cell.box :=
  Winding.Box.Nonnegative.Squarefree.quadrupledBoxWinding_nonnegative higher squarefree elimination
    cell.box_refines cell.box_proper cell.boundaryClearance

/-- Each selected cell's original strict interior winding-one occurrence contributes at least four raw winding units. -/
theorem selected_winding_ge_four (higher : 2 ≤ polynomial.natDegree)
    (squarefree : Dense.Gaussian.Squarefree.Basic.SquarefreeCertificate polynomial)
    (elimination : Elimination.Axis.Certificate.AxisSafeCuts.AxisEliminationCertificate polynomial degreeBound)
    (placement : Placement grid states cells) (index : Fin count) :
    4 ≤ Winding.Box.Basic.quadrupledBoxWinding polynomial (cells index).box :=
  let selected : Region.ClearRegion polynomial (RootRadius.Box.largeSquareBox polynomial) :=
    ⟨(cells index).box, placement.2.2.2.2.2 index, (cells index).box_proper, (cells index).boundaryClearance⟩
  State.WindingOne.Count.region_rawWinding_ge_four_of_strictInterior higher squarefree elimination
    (states index) selected (placement.2.2.1 index)

/-- A retained cell outside the original selected family has winding zero by degree-sharp finite maximality. -/
theorem unassigned_winding_zero (higher : 2 ≤ polynomial.natDegree)
    (squarefree : Dense.Gaussian.Squarefree.Basic.SquarefreeCertificate polynomial)
    (elimination : Elimination.Axis.Certificate.AxisSafeCuts.AxisEliminationCertificate polynomial degreeBound)
    (placement : Placement grid states cells)
    (cell : Geometry.Grid.ClearGrid.Cell polynomial ambient)
    (member : cell ∈ grid.cells) (unassigned : ∀ index, cell ≠ cells index) :
    Winding.Box.Basic.quadrupledBoxWinding polynomial cell.box = 0 := by
  by_cases zero : Winding.Box.Basic.quadrupledBoxWinding polynomial cell.box = 0
  · exact zero
  · have nonnegative := winding_nonnegative higher squarefree elimination cell
    have positive : 0 < Winding.Box.Basic.quadrupledBoxWinding polynomial cell.box := by omega0
    let extra := Exact.Extraction.extractRegion higher squarefree elimination (region cell) positive
    exact (no_additional_state higher squarefree elimination placement extra.track.initial
      placement.2.2.2.2.1 (Box.refines_refl ambient) (fun index =>
      (Geometry.Grid.CellSeparation.cells_interiorSeparated grid member
        (placement.2.1 index) (unassigned index)).strict_refinements extra.centerStrict (placement.2.2.1 index))).elim

/-- Different original indices select different actual cells of the same placed family. -/
private theorem cells_ne (placement : Placement grid states cells) (first second : Fin count)
    (different : first ≠ second) : cells first ≠ cells second := by
  intro equal
  have separated := placement.2.2.2.1 first second different
  rw [equal] at separated
  exact separated.points_ne (cells second).box.contains_anchor (cells second).box.contains_anchor rfl

/-- Every original selected cell has winding exactly four; an additional positive complement is excluded finitely. -/
theorem selected_winding_four (higher : 2 ≤ polynomial.natDegree)
    (squarefree : Dense.Gaussian.Squarefree.Basic.SquarefreeCertificate polynomial)
    (elimination : Elimination.Axis.Certificate.AxisSafeCuts.AxisEliminationCertificate polynomial degreeBound)
    (placement : Placement grid states cells) (index : Fin count) :
    Winding.Box.Basic.quadrupledBoxWinding polynomial (cells index).box = 4 := by
  by_cases four : Winding.Box.Basic.quadrupledBoxWinding polynomial (cells index).box = 4
  · exact four
  · let original := states index
    let cell := cells index
    let complement := Winding.Box.Grid.Central.Build.build cell.boundaryClearance original.proper
      (placement.2.2.1 index)
      (original.ambientLeftClearance.restrict (placement.2.2.2.2.2 index))
      (original.ambientRightClearance.restrict (placement.2.2.2.2.2 index))
      (original.ambientBottomClearance.restrict (placement.2.2.2.2.2 index))
      (original.ambientTopClearance.restrict (placement.2.2.2.2.2 index))
    let regions := Complement.complementRegions complement (placement.2.2.2.2.2 index)
    have totalPositive : 0 < Winding.Box.Region.Sum.totalRaw regions := by
      have additive := Complement.totalRaw_complementRegions complement (placement.2.2.2.2.2 index)
      have lower := selected_winding_ge_four higher squarefree elimination placement index
      rw [original.rawWindingFour] at additive
      change Winding.Box.Region.Sum.totalRaw regions =
        Winding.Box.Basic.quadrupledBoxWinding polynomial (cells index).box - 4 at additive
      omega0
    have nonnegative : ∀ candidateRegion ∈ regions,
        0 ≤ Winding.Box.Basic.quadrupledBoxWinding polynomial candidateRegion.box := by
      intro candidateRegion _
      exact Winding.Box.Nonnegative.Squarefree.quadrupledBoxWinding_nonnegative higher squarefree elimination
        candidateRegion.refinesAmbient candidateRegion.proper candidateRegion.clearance
    let selected := Selection.selectPositive regions nonnegative totalPositive
    have selectedMember : selected.selected ∈ regions := by
      apply Eq.mpr (congrArg (fun values => selected.selected ∈ values) selected.decomposition)
      exact List.mem_append_right _ List.mem_cons_self
    let extra := Exact.Extraction.extractRegion higher squarefree elimination selected.selected selected.positive
    have strict : extra.track.initial.box.StrictInterior cell.box :=
      Box.Refinement.StrictInterior.Boxes.trans_refines extra.centerStrict
        (Complement.complementRegions_refine_outer complement (placement.2.2.2.2.2 index) selectedMember)
    apply (no_additional_state higher squarefree elimination placement extra.track.initial
      (Box.refines_refl _) placement.2.2.2.2.1 ?_).elim
    intro other
    by_cases same : index = other
    · subst other
      exact Box.separated_symm
        (Complement.center_separated_from_complement_strictInterior complement
          (placement.2.2.2.2.2 index) selectedMember
          extra.centerStrict)
    · exact (Geometry.Grid.CellSeparation.cells_interiorSeparated grid (placement.2.1 index) (placement.2.1 other)
        (cells_ne placement index other same)).strict_refinements strict (placement.2.2.1 other)

end Purelib.RootIsolation.Grid.Branch.Classification
