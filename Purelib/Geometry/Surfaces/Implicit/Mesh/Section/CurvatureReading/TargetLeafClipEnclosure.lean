module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.CurvatureReading.TargetLeafClip
public import Purelib.Geometry.Surfaces.Implicit.GaussMap.Census.Area
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Data.Fin.Check
import Purelib.Data.List.Filter
import Purelib.Data.List.Map
import Purelib.Data.List.Membership
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Geometry.Rational.Box.Hull
import Purelib.Geometry.Triangles.ClippedTriangle.Fan.Rectangle

/-! # Exact source and target tag hulls for one original clipped atlas leaf -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CurvatureReading.AtlasClipping

open GaussMap.Census.Named (cellTriangle)
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr sumFin_zero)
open Purelib.Algebra.FiniteSum.Rational.Order (entry_le_sumFin)
open Purelib.Data.Fin renaming Check → FiniteCheck
open Purelib.Data
open List.OfFn.Basic (mem_ofFn)
open Rat
open Rat.Fraction (Rational)
open Rat.Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions (cells)
open Purelib.Geometry.Triangles.ClippedTriangle.Fan (cellArea)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

variable {ambient : Space.Box} {input : SectionInput ambient} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {spatialDepth extraDepth : Nat} {quarter : QuarterPeriod.Quadrature}
  {original : CurvatureReading prepared spatialDepth extraDepth quarter} {cornerDepth depth : Nat}
  {rows : List (ProjectedRow original cornerDepth)} {target : Box}

/-- The closed projective coordinate square for one dominant normal chart. -/
public def projectiveSquare : Box := ⟨-1, 1, -1, 1, by decide +kernel, by decide +kernel⟩

/-- The retained projective target has the four exact dominant-chart endpoints. -/
public theorem projectiveSquare_endpoints :
    projectiveSquare.xLower = -1 ∧ projectiveSquare.xUpper = 1 ∧
      projectiveSquare.yLower = -1 ∧ projectiveSquare.yUpper = 1 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- A row contributes exactly when the retained absolute overlap identifies a nonzero original slot.

Absolute overlap detects original nonzero slots even for a row whose
mixed signed clips cancel. All four slots have the same original tag.
-/
private theorem contributes_iff (bank : AtlasClipping rows target depth) (j : Fin (cells (depth + 1) target).length)
    (row : Fin rows.length) :
    bank.absoluteWeight row j ≠ 0 ↔
      ∃ slot : Fin 4, cellArea ((cells (depth + 1) target).get j) (triangleAt rows (row, slot)) ≠ 0 := by
  let area (slot : Fin 4) := cellArea ((cells (depth + 1) target).get j) (triangleAt rows (row, slot))
  have mass : bank.absoluteWeight row j = sumFin (fun slot => Fraction.abs (area slot)) :=
    bank.absoluteWeight_eq_sum_slots row j
  constructor
  · intro nonzero
    cases FiniteCheck.check (fun slot => area slot = 0) with
    | invalid slot fails => exact ⟨slot, fails⟩
    | valid zero =>
      have absZero : Fraction.abs (0 : Rational) = 0 := (rfl)
      have sumZero : sumFin (fun slot => Fraction.abs (area slot)) = 0 :=
        (sumFin_congr fun slot => (congrArg Fraction.abs (zero slot)).trans absZero).trans sumFin_zero
      exact False.elim (nonzero (mass.trans sumZero))
  · rintro ⟨slot, nonzero⟩ zero
    have leMass := entry_le_sumFin (fun slot => Fraction.abs (area slot))
      (fun slot => Arithmetic.abs_nonneg_direct (area slot)) slot
    rw [← mass, zero] at leMass
    exact (not_lt_of_ge leMass) (Bounds.Abs.abs_pos_direct nonzero)

/-- A row's exact original projected tag, shared by all its radial triangles. -/
private def rowTag (rows : List (ProjectedRow original cornerDepth)) (row : Fin rows.length) : Point Rational :=
  tagAt rows (row, 0)

/-- The exact contributing row indices, selected with one read of the stored overlap per matching row. -/
private def contributingRows (bank : AtlasClipping rows target depth) (axis : Fin 3)
    (j : Fin (cells (depth + 1) target).length) (leaf : Fin input.partition.leaves.length) :
    List (Fin rows.length) :=
  (List.ofFn (fun row : Fin rows.length => row)).filter fun row =>
    decide (leaf = (rows.get row).ambientLeaf ∧ axis = (rows.get row).axis ∧ bank.absoluteWeight row j ≠ 0)

/-- The contributing row filter contains exactly rows with some nonzero original slot. -/
private theorem contributingRows_spec (bank : AtlasClipping rows target depth) (axis : Fin 3)
    (j : Fin (cells (depth + 1) target).length) (leaf : Fin input.partition.leaves.length) (row : Fin rows.length) :
    row ∈ contributingRows bank axis j leaf ↔
      leaf = (rows.get row).ambientLeaf ∧ axis = (rows.get row).axis ∧
        ∃ slot : Fin 4, cellArea ((cells (depth + 1) target).get j) (triangleAt rows (row, slot)) ≠ 0 := by
  constructor
  · intro member
    have passes := (List.Filter.mem_filter.mp member).2
    obtain ⟨inLeaf, inAxis, active⟩ := of_decide_eq_true passes
    exact ⟨inLeaf, inAxis, (contributes_iff bank j row).mp active⟩
  · rintro ⟨inLeaf, inAxis, active⟩
    exact List.Filter.mem_filter.mpr ⟨mem_ofFn.mpr ⟨row, rfl⟩,
      decide_eq_true ⟨inLeaf, inAxis, (contributes_iff bank j row).mpr active⟩⟩

/-- A point box refines any box containing the exact original point. -/
private theorem pointBox_refines {outer : Box} {point : Gaussian.Basic.Canonical} (inside : outer.Contains point) :
    (Box.Point.pointBox point).Refines outer :=
  inside

/-- The retained coordinatewise list hull refines every box containing its inputs. -/
private theorem hullList_refines {base outer : Box} (baseInside : base.Refines outer) (parts : List Box)
    (partInside : ∀ part ∈ parts, part.Refines outer) : (Box.Hull.hullList base parts).Refines outer := by
  induction parts with
  | nil => exact baseInside
  | cons part tail known =>
    exact Box.Hull.refines (partInside part List.mem_cons_self)
      (known fun other member => partInside other (List.mem_cons_of_mem part member))

/-- The retained coordinatewise list hull contains its original starting box. -/
private theorem base_refines_hullList (base : Box) (parts : List Box) :
    base.Refines (Box.Hull.hullList base parts) := by
  induction parts with
  | nil => exact Box.refines_refl base
  | cons part tail known => exact known.trans (Box.Hull.right_refines part (Box.Hull.hullList base tail))

set_option genInjectivity false in
/-- Exact readback, coverage and tightness laws for `TagEnclosure`. -/
public structure TagEnclosureLaws (bank : AtlasClipping rows target depth) (axis : Fin 3)
    (j : Fin (cells (depth + 1) target).length) (leaf : Fin input.partition.leaves.length)
    (lower upper : Point Rational) (contributors : List (Fin rows.length)) (box : Box) : Prop where
  /-- Exact readback at the lower triangle's original tag. -/
  lower_eq : lower = (cellTriangle ((cells (depth + 1) target).get j) false).t
  /-- Exact readback at the upper triangle's original tag. -/
  upper_eq : upper = (cellTriangle ((cells (depth + 1) target).get j) true).t
  /-- The retained rows are exactly the rows with nonzero original clips on the supplied axis and leaf. -/
  contributors_exact : ∀ row, row ∈ contributors ↔
    leaf = (rows.get row).ambientLeaf ∧ axis = (rows.get row).axis ∧
      ∃ slot : Fin 4, cellArea ((cells (depth + 1) target).get j) (triangleAt rows (row, slot)) ≠ 0
  /-- The box contains the retained lower target tag. -/
  lower_inside : box.Contains ⟨lower.x, lower.y⟩
  /-- The box contains the retained upper target tag. -/
  upper_inside : box.Contains ⟨upper.x, upper.y⟩
  /-- The box contains every contributing original row's shared tag. -/
  source_inside : ∀ row ∈ contributors,
    let tag := tagAt rows (row, 0)
    box.Contains ⟨tag.x, tag.y⟩
  /-- Every box containing these same original tags contains the computed hull. -/
  tight : ∀ candidate : Box,
    candidate.Contains ⟨lower.x, lower.y⟩ → candidate.Contains ⟨upper.x, upper.y⟩ →
    (∀ row ∈ contributors,
      let tag := tagAt rows (row, 0)
      candidate.Contains ⟨tag.x, tag.y⟩) → box.Refines candidate

set_option genInjectivity false in
/-- The smallest coordinatewise box enclosing both target tags and all nonzero source tags.

Each source row retains its original bounded index. An occurrence
contributes precisely when some original radial triangle has nonzero
clipped area, including rows whose signed clipped area cancels.
-/
public structure TagEnclosure (bank : AtlasClipping rows target depth) (axis : Fin 3)
    (j : Fin (cells (depth + 1) target).length) (leaf : Fin input.partition.leaves.length) where
  /-- The actual tag of the lower target triangle. -/
  lower : Point Rational
  /-- The actual tag of the upper target triangle. -/
  upper : Point Rational
  /-- All contributing original row indices in the retained enumeration. -/
  contributors : List (Fin rows.length)
  /-- The exact coordinatewise minimum and maximum bounds of these tags. -/
  box : Box
  /-- Exact readback, coverage and tightness laws for the retained hull. -/
  laws : TagEnclosureLaws bank axis j leaf lower upper contributors box

/-- Inspect all original rows once to compute the exact leaf tag hull from their retained clipped pieces. -/
public def encloseTags (bank : AtlasClipping rows target depth) (axis : Fin 3)
    (j : Fin (cells (depth + 1) target).length) (leaf : Fin input.partition.leaves.length) :
    TagEnclosure bank axis j leaf := by
  let rect := (cells (depth + 1) target).get j
  let lower := (cellTriangle rect false).t
  let upper := (cellTriangle rect true).t
  let selected := contributingRows bank axis j leaf
  let lowerBox := Box.Point.pointBox ⟨lower.x, lower.y⟩
  let upperBox := Box.Point.pointBox ⟨upper.x, upper.y⟩
  let base := Box.Hull.hull lowerBox upperBox
  let sourceBox (row : Fin rows.length) := Box.Point.pointBox ⟨(rowTag rows row).x, (rowTag rows row).y⟩
  let parts := selected.map sourceBox
  let whole := Box.Hull.hullList base parts
  refine ⟨lower, upper, selected, whole, ⟨rfl, rfl, contributingRows_spec bank axis j leaf, ?_, ?_, ?_, ?_⟩⟩
  · exact (base_refines_hullList base parts).contains (Box.Hull.hull_contains_left (Box.Point.pointBox_contains _))
  · exact (base_refines_hullList base parts).contains (Box.Hull.hull_contains_right (Box.Point.pointBox_contains _))
  · intro row present
    exact Box.Hull.hullList_contains_of_mem (List.Map.mem_map_of_mem present) (Box.Point.pointBox_contains _)
  · intro candidate first last originalInside
    refine hullList_refines (Box.Hull.refines (pointBox_refines first) (pointBox_refines last)) parts ?_
    intro part member
    obtain ⟨row, rowMember, rfl⟩ := List.Map.mem_map.mp member
    exact pointBox_refines (originalInside row rowMember)

namespace TagEnclosure

variable {bank : AtlasClipping rows target depth} {axis : Fin 3} {j : Fin (cells (depth + 1) target).length}
  {leaf : Fin input.partition.leaves.length}

/-- Exact readback at the lower triangle's original tag. -/
public theorem lower_eq (saved : TagEnclosure bank axis j leaf) :
    saved.lower = (cellTriangle ((cells (depth + 1) target).get j) false).t :=
  saved.laws.lower_eq

/-- Exact readback at the upper triangle's original tag. -/
public theorem upper_eq (saved : TagEnclosure bank axis j leaf) :
    saved.upper = (cellTriangle ((cells (depth + 1) target).get j) true).t :=
  saved.laws.upper_eq

/-- The retained rows are exactly the rows with nonzero original clips on the supplied axis and leaf. -/
public theorem contributors_exact (saved : TagEnclosure bank axis j leaf) :
    ∀ row, row ∈ saved.contributors ↔
      leaf = (rows.get row).ambientLeaf ∧ axis = (rows.get row).axis ∧
        ∃ slot : Fin 4, cellArea ((cells (depth + 1) target).get j) (triangleAt rows (row, slot)) ≠ 0 :=
  saved.laws.contributors_exact

/-- The box contains the retained lower target tag. -/
public theorem lower_inside (saved : TagEnclosure bank axis j leaf) :
    saved.box.Contains ⟨saved.lower.x, saved.lower.y⟩ :=
  saved.laws.lower_inside

/-- The box contains the retained upper target tag. -/
public theorem upper_inside (saved : TagEnclosure bank axis j leaf) :
    saved.box.Contains ⟨saved.upper.x, saved.upper.y⟩ :=
  saved.laws.upper_inside

/-- The box contains every contributing original row's shared tag. -/
public theorem source_inside (saved : TagEnclosure bank axis j leaf) :
    ∀ row ∈ saved.contributors,
      let tag := tagAt rows (row, 0)
      saved.box.Contains ⟨tag.x, tag.y⟩ :=
  saved.laws.source_inside

/-- Every box containing these same original tags contains the computed hull. -/
public theorem tight (saved : TagEnclosure bank axis j leaf) :
    ∀ candidate : Box,
      candidate.Contains ⟨saved.lower.x, saved.lower.y⟩ →
      candidate.Contains ⟨saved.upper.x, saved.upper.y⟩ →
      (∀ row ∈ saved.contributors,
        let tag := tagAt rows (row, 0)
        candidate.Contains ⟨tag.x, tag.y⟩) → saved.box.Refines candidate :=
  saved.laws.tight

/-- The retained hull contains the tag of every nonzero exact original slot at this leaf and atom. -/
public theorem slot_inside (saved : TagEnclosure bank axis j leaf) (i : Fin (leafSlots rows axis leaf).length)
    (nonzero : cellArea ((cells (depth + 1) target).get j) (triangleAt rows ((leafSlots rows axis leaf).get i)) ≠ 0) :
    let tag := tagAt rows ((leafSlots rows axis leaf).get i)
    saved.box.Contains ⟨tag.x, tag.y⟩ := by
  let slot := (leafSlots rows axis leaf).get i
  have selecting := (mem_leafSlots rows axis leaf slot).mp (List.get_mem _ i)
  have retained := (saved.contributors_exact slot.1).mpr ⟨selecting.1, selecting.2, slot.2, nonzero⟩
  simpa only [tagAt_eq] using saved.source_inside slot.1 retained

/-- The lower triangle's actual target tag is inside the retained hull. -/
public theorem lowerTag_inside (saved : TagEnclosure bank axis j leaf) :
    let tag := (cellTriangle ((cells (depth + 1) target).get j) false).t
    saved.box.Contains ⟨tag.x, tag.y⟩ :=
  saved.lower_eq ▸ saved.lower_inside

/-- The upper triangle's actual target tag is inside the retained hull. -/
public theorem upperTag_inside (saved : TagEnclosure bank axis j leaf) :
    let tag := (cellTriangle ((cells (depth + 1) target).get j) true).t
    saved.box.Contains ⟨tag.x, tag.y⟩ :=
  saved.upper_eq ▸ saved.upper_inside

set_option genInjectivity false in
/-- The outcome either certifies the complete hull or identifies an offending original tag. -/
public inductive Inspection (saved : TagEnclosure bank axis j leaf) where
  /-- Every enclosed tag lies within the closed projective square. -/
  | bounded (inside : saved.box.Refines projectiveSquare)
  /-- The actual lower triangle's tag lies outside the projective square. -/
  | lower (outside : ¬ projectiveSquare.Contains ⟨saved.lower.x, saved.lower.y⟩)
  /-- The actual upper triangle's tag lies outside the projective square. -/
  | upper (outside : ¬ projectiveSquare.Contains ⟨saved.upper.x, saved.upper.y⟩)
  /-- A contributing original row's tag lies outside the projective square. -/
  | source (row : Fin rows.length) (contributes : row ∈ saved.contributors)
      (outside : let tag := tagAt rows (row, 0); ¬ projectiveSquare.Contains ⟨tag.x, tag.y⟩)

/-- Certify all coordinates or return an exact offending target or contributing source tag. -/
public def inspect (saved : TagEnclosure bank axis j leaf) : Inspection saved := by
  letI := Box.refinesDecidable saved.box projectiveSquare
  if fits : saved.box.Refines projectiveSquare then
    exact .bounded fits
  else
    letI (point : Gaussian.Basic.Canonical) := Box.containsDecidable projectiveSquare point
    if first : projectiveSquare.Contains ⟨saved.lower.x, saved.lower.y⟩ then
      if last : projectiveSquare.Contains ⟨saved.upper.x, saved.upper.y⟩ then
        let good (i : Fin saved.contributors.length) : Prop :=
          let tag := rowTag rows (saved.contributors.get i)
          projectiveSquare.Contains ⟨tag.x, tag.y⟩
        letI (i : Fin saved.contributors.length) : Decidable (good i) :=
          Box.containsDecidable projectiveSquare _
        cases FiniteCheck.check good with
        | invalid i outside => exact .source (saved.contributors.get i) (List.get_mem _ i) outside
        | valid checked =>
          refine False.elim (fits (saved.tight projectiveSquare first last ?_))
          intro row member
          obtain ⟨i, bound, same⟩ := List.Membership.getElem_of_mem member
          exact same ▸ checked ⟨i, bound⟩
      else exact .upper last
    else exact .lower first

/-- Refinement of the projective square bounds both absolute coordinates of every enclosed point. -/
public theorem boundedCoordinates (saved : TagEnclosure bank axis j leaf)
    (fits : saved.box.Refines projectiveSquare) (point : Point Rational)
    (inside : saved.box.Contains ⟨point.x, point.y⟩) :
    Fraction.abs point.x ≤ 1 ∧ Fraction.abs point.y ≤ 1 := by
  have square := fits.contains inside
  have lowerX : (-1 : Rational) ≤ point.x := square.1
  have lowerY : (-1 : Rational) ≤ point.y := square.2.2.1
  exact ⟨Basic.max_le square.2.1 (Arithmetic.neg_le_neg_direct lowerX),
    Basic.max_le square.2.2.2 (Arithmetic.neg_le_neg_direct lowerY)⟩

end TagEnclosure

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CurvatureReading.AtlasClipping
