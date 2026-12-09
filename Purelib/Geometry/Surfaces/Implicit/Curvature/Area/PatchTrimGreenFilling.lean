module
import Purelib.Data.List.Membership

public import Purelib.Geometry.Surfaces.Implicit.Curvature.Area.Patch.Trim.Green
public import Purelib.Geometry.Surfaces.Implicit.Curvature.Area.Patch.Trim.Omission
public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Filling.SideSewing
public import Purelib.Data.List.Permutation
-- The comparison follows the retained original corner lifts and the original kept-mask fold.
import Purelib.Geometry.Surfaces.Implicit.Curvature.Area.Patch.Trim
import Purelib.Geometry.Rational.Box.Gaussian.Corners
import Purelib.Data.List.Flatten
import Purelib.Data.List.Fold
import Purelib.Data.List.Map
import Purelib.Data.List.Rat.Sum
import Purelib.Data.List.Rat.Linear
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Tactic.Ring

/-! # Marked kept-cell fillings with exact reciprocal slope chord cancellation -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List
open Purelib.Data.List.Rat (sum_sub_le)
open Purelib.Data.List.Rat.Linear (sum_add sum_congr sum_permutation sum_zero)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs (abs_add_le_direct)
open Purelib.Geometry.Rational.Box.Gaussian.Corners (sideStart sideStart_inside)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Space (Box)
open Purelib.Integration (IntegrationCell weightedEvaluation_eq_sum)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)
open FirstAxisConnection (RectangleCorners slopeTag chordPeriod chordPeriod_reverse)

variable {equation trim : Sparse Rational 3} {ambient : Box} {normal : Fin 3}
  {patch : Patch equation ambient normal} {first : DerivativeRanges equation ambient}
  {jet : PolynomialJet first} {grid : Quadrature} {depth : Nat} {mesh : Mesh patch.parameterBox}

/-- A cached graph slope of the original tag on the common area patch. -/
public abbrev LiftedSlopeAt (patch : Patch equation ambient normal) (derivatives : DerivativeRanges equation ambient)
    (depth : Nat) (tag : Canonical) :=
  {value : Point Rational //
    value = slopeTag derivatives normal (patch.prepareTaggedLift depth tag).val}

/-- Compute the common patch's exact finite graph slope at the supplied original tag. -/
public def prepareLiftedSlope (patch : Patch equation ambient normal) (derivatives : DerivativeRanges equation ambient)
    (depth : Nat) (tag : Canonical) : LiftedSlopeAt patch derivatives depth tag :=
  let lift := patch.prepareTaggedLift depth tag
  ⟨slopeTag derivatives normal lift.val, rfl⟩

/-- Read the original two slope tags along the exact directed planar chord of a shared patch. -/
@[expose] public def liftedChord (patch : Patch equation ambient normal) (first : DerivativeRanges equation ambient)
    (grid : Quadrature) (depth : Nat) (edge : Canonical × Canonical) : Rational :=
  let start := patch.prepareTaggedLift depth edge.1
  let finish := patch.prepareTaggedLift depth edge.2
  chordPeriod grid (slopeTag first normal start.val) (slopeTag first normal finish.val)

/-- The common patch chord uses its exact prepared lifts at both original planar endpoints. -/
public theorem liftedChord_read (patch : Patch equation ambient normal) (first : DerivativeRanges equation ambient)
    (grid : Quadrature) (depth : Nat) (edge : Canonical × Canonical) :
    liftedChord patch first grid depth edge =
      chordPeriod grid (slopeTag first normal (patch.prepareTaggedLift depth edge.1).val)
        (slopeTag first normal (patch.prepareTaggedLift depth edge.2).val) := (rfl)

/-- A reciprocal planar chord joins the same two graph fibers with opposite orientation. -/
public theorem liftedChord_swap (patch : Patch equation ambient normal) (first : DerivativeRanges equation ambient)
    (grid : Quadrature) (depth : Nat) (edge : Canonical × Canonical) :
    liftedChord patch first grid depth edge.swap + liftedChord patch first grid depth edge = 0 := by
  unfold liftedChord
  dsimp only [Prod.swap]
  rw [chordPeriod_reverse grid
    (slopeTag first normal (patch.prepareTaggedLift depth edge.1).val)
    (slopeTag first normal (patch.prepareTaggedLift depth edge.2).val)]
  ring1

namespace AreaLeaf

/-- The actual four directed sides of the original area leaf, in counterclockwise order. -/
@[expose] public def greenSides (leaf : AreaLeaf patch trim jet grid depth) : List FillingSide.Occurrence :=
  [⟨leaf.cell, .ofBoxFace leaf.cell .x false⟩, ⟨leaf.cell, .ofBoxFace leaf.cell .y true⟩,
    ⟨leaf.cell, .ofBoxFace leaf.cell .x true⟩, ⟨leaf.cell, .ofBoxFace leaf.cell .y false⟩]

/-- The four exact side occurrences read the very same four corner lifts as the original Green estimate. -/
public theorem greenSides_reading (leaf : AreaLeaf patch trim jet grid depth) :
    (leaf.greenSides.map fun side => liftedChord patch first grid depth side.2.endpoints).sum =
      leaf.greenBoundary leaf.greenCorners := by
  let read := liftedChord patch first grid depth
  let point := sideStart leaf.cell
  let segment (a b : Fin 4) := read (point a, point b)
  have same (side : Fin 4) :
      (patch.prepareTaggedLift depth (point side)).val =
        patch.liftAt ⟨(point side).re, (point side).im⟩
          (contains_tag_of_refines patch leaf.height.nested ⟨point side, sideStart_inside leaf.cell side⟩) depth :=
    (patch.prepareTaggedLift depth (point side)).property.trans
      (patch.taggedLift_eq depth (point side) (leaf.height.nested.contains (sideStart_inside leaf.cell side)))
  calc
    _ = segment 0 1 + segment 1 2 + segment 2 3 + segment 3 0 := by
      change segment 0 1 + (segment 1 2 + (segment 2 3 + (segment 3 0 + 0))) = _
      ring1
    _ = _ := by
      unfold segment read liftedChord
      simp only [-eq_self, same]
      rfl

end AreaLeaf

namespace AreaReading

private abbrev Row (patch : Patch equation ambient normal) (trim : Sparse Rational 3)
    (jet : PolynomialJet first) (grid : Quadrature) (depth : Nat) :=
  IntegrationCell (AreaLeaf patch trim jet grid depth)

/-- Keep exactly the four original occurrences on each source cell whose actual trim stays nonpositive. -/
private def keepSides (row : Row patch trim jet grid depth) : List FillingSide.Occurrence :=
  match row.item.mask with
  | .kept _ => row.item.greenSides
  | .discarded _ | .unresolved _ _ => []

/-- The original source box is retained by each selected face occurrence. -/
private theorem keepSides_owner (row : Row patch trim jet grid depth) {side : FillingSide.Occurrence}
    (found : side ∈ keepSides row) : side.1 = row.item.cell := by
  unfold keepSides at found
  cases observed : row.item.mask <;> rw [observed] at found
  case kept =>
    unfold AreaLeaf.greenSides at found
    rcases Membership.mem_cons.mp found with head | tail
    · exact congrArg Sigma.fst head
    rcases Membership.mem_cons.mp tail with head | tail
    · exact congrArg Sigma.fst head
    rcases Membership.mem_cons.mp tail with head | tail
    · exact congrArg Sigma.fst head
    exact congrArg Sigma.fst (Membership.mem_singleton.mp tail)
  case discarded => exact (List.not_mem_nil found).elim
  case unresolved => exact (List.not_mem_nil found).elim

/-- The original Cartesian sides of the actually kept original area pieces. -/
public def greenSides (saved : AreaReading patch trim jet grid depth mesh) : List FillingSide.Occurrence :=
  saved.cells.flatMap keepSides

/-- Every selected Cartesian occurrence retains its source box inside the original graph chart. -/
public theorem greenSide_boxRefines (saved : AreaReading patch trim jet grid depth mesh)
    {side : FillingSide.Occurrence} (original : side ∈ saved.greenSides) :
    side.1.Refines patch.parameterBox := by
  obtain ⟨row, _, selected⟩ := Flatten.mem_flatMap.mp original
  exact (keepSides_owner row selected).symm ▸ row.item.height.nested

/-- Add the local original Green allowances only for the certified kept source cells. -/
public def greenAllowance (saved : AreaReading patch trim jet grid depth mesh) : Rational :=
  (saved.cells.map fun row =>
    match row.item.mask with
    | .kept _ => row.item.greenAllowance row.item.greenCorners
    | .discarded _ | .unresolved _ _ => 0).sum

/-- Expand the exact original ordered Cartesian side contributions by their existing source row. -/
private theorem sum_sides (read : FillingSide.Occurrence → Rational)
    (rows : List (Row patch trim jet grid depth)) :
    ((rows.flatMap keepSides).map read).sum = (rows.map fun row => ((keepSides row).map read).sum).sum := by
  induction rows with
  | nil => rfl
  | cons head tail ih =>
    rw [Flatten.flatMap_cons, Map.map_append, Fold.sum_append Fraction.Field.zero_add Fraction.Field.add_assoc, ih]
    rfl

/-- The exact kept area and unsewn original boundary satisfy the sum of their local Green inequalities. -/
public theorem interior_add_greenSides_le (saved : AreaReading patch trim jet grid depth mesh) :
    Fraction.abs (saved.interior AreaLeaf.value +
      (saved.greenSides.map fun side => liftedChord patch first grid depth side.2.endpoints).sum) ≤
      saved.greenAllowance := by
  let read := fun side : FillingSide.Occurrence => liftedChord patch first grid depth side.2.endpoints
  let area := fun row : Row patch trim jet grid depth => row.weight * row.item.interior row.item.value
  let boundary := fun row : Row patch trim jet grid depth => ((keepSides row).map read).sum
  let cost := fun row : Row patch trim jet grid depth => match row.item.mask with
    | .kept _ => row.item.greenAllowance row.item.greenCorners
    | .discarded _ | .unresolved _ _ => 0
  have paid (row : Row patch trim jet grid depth) (member : row ∈ saved.cells) :
      Fraction.abs ((area row + boundary row) - 0) ≤ cost row := by
    have localRead := saved.weight_range row member
    have weight : row.weight = (row.item.integrationCell).weight := congrArg IntegrationCell.weight localRead
    unfold area boundary cost keepSides AreaLeaf.interior
    cases row.item.mask with
    | kept kept =>
      rw [weight, row.item.greenSides_reading]
      have equality : row.item.integrationCell.weight * row.item.value +
          row.item.greenBoundary row.item.greenCorners - 0 =
          row.item.greenBoundary row.item.greenCorners + row.item.greenArea := by
        change row.item.greenArea + _ - 0 = _
        ring1
      rw [equality]
      exact row.item.green_le kept
    | discarded _ | unresolved _ _ =>
      change Fraction.abs (row.weight * 0 + 0 - 0) ≤ 0
      rw [Fraction.Field.mul_zero_direct]
      decide +kernel
  have total := sum_sub_le (fun row => area row + boundary row) (fun _ => 0) cost saved.cells paid
  rw [sum_zero, sum_add, show ∀ value : Rational, value - 0 = value by intro value; ring1] at total
  unfold interior greenSides greenAllowance
  rw [weightedEvaluation_eq_sum, sum_sides]
  exact total

/-- The reciprocal directed pairs and all exposed sides of the actual original kept filling. -/
public def greenSewing (saved : AreaReading patch trim jet grid depth mesh) : FillingSide.Sewing saved.greenSides :=
  FillingSide.matchFragments saved.greenSides

/-- The directed exterior retains the actual remaining source occurrences after exact seam cancellation. -/
public def greenExterior (saved : AreaReading patch trim jet grid depth mesh)
    (sewing : FillingSide.Sewing saved.greenSides) : List (Canonical × Canonical) :=
  sewing.exposed.map (fun row => row.2.endpoints)

/-- The surviving physical endpoints each use a genuine original graph lift. -/
public theorem greenExterior_inside (saved : AreaReading patch trim jet grid depth mesh)
    (sewing : FillingSide.Sewing saved.greenSides) {edge : Canonical × Canonical}
    (member : edge ∈ saved.greenExterior sewing) :
    patch.parameterBox.Contains edge.1 ∧ patch.parameterBox.Contains edge.2 := by
  obtain ⟨side, found, same⟩ := Map.mem_map.mp member
  have original := (Permutation.mem_iff sewing.complete side).mpr (Membership.mem_append.mpr (.inr found))
  have inside := saved.greenSide_boxRefines original
  rw [← same]
  exact ⟨inside.contains side.2.endpoints_inside.1, inside.contains side.2.endpoints_inside.2⟩

/-- The kept tagged area and the actual exposed word satisfy the same local error sum after cancellation. -/
public theorem interior_add_greenExterior_le (saved : AreaReading patch trim jet grid depth mesh)
    (sewing : FillingSide.Sewing saved.greenSides) :
    Fraction.abs (saved.interior AreaLeaf.value +
      ((saved.greenExterior sewing).map (liftedChord patch first grid depth)).sum) ≤ saved.greenAllowance := by
  unfold greenExterior
  rw [Map.map_map]
  exact (congrArg (fun boundary => Fraction.abs (saved.interior AreaLeaf.value + boundary))
    (sewing.endpointSum_eq_exposed _ (liftedChord_swap patch first grid depth))) ▸
      saved.interior_add_greenSides_le

/-- Match the marked common exterior without replacing any occurrence by an unmarked or reversed side.

Failure retains the missing or excess directed physical occurrence,
including the extraction history. The geometry test does not hide
terminal connectors in the independent mixed-cell area fee.
-/
public def certifyGreenExterior (saved : AreaReading patch trim jet grid depth mesh)
    (sewing : FillingSide.Sewing saved.greenSides) (marked : List (Canonical × Canonical)) :
    Except (Permutation.Invalid (saved.greenExterior sewing) marked)
      (Permutation.Certificate (saved.greenExterior sewing) marked) :=
  Permutation.certify (saved.greenExterior sewing) marked

/-- The original signed masked area and certified marked chord exterior retain both independent errors. -/
public theorem value_add_markedGreen_le (saved : AreaReading patch trim jet grid depth mesh)
    (sewing : FillingSide.Sewing saved.greenSides) {marked : List (Canonical × Canonical)}
    (common : Permutation.Certificate (saved.greenExterior sewing) marked) :
    Fraction.abs (saved.value + (marked.map (liftedChord patch first grid depth)).sum) ≤
      saved.omissionBound + saved.greenAllowance := by
  let read := liftedChord patch first grid depth
  let actual := ((saved.greenExterior sewing).map read).sum
  let inside := saved.interior AreaLeaf.value
  rw [← sum_permutation read common.permutation]
  change Fraction.abs (saved.value + actual) ≤ _
  rw [show saved.value + actual = (saved.value - inside) + (inside + actual) by ring1]
  exact (abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct
    saved.value_sub_interior_le (saved.interior_add_greenExterior_le sewing))

end AreaReading
end Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim
