module

public import Purelib.Examples.Geometry.Sphere.ParallelHolonomy.Chart
public import Purelib.Examples.Geometry.Sphere.Reference.Curved.Phi.Area
public import Purelib.Geometry.Rational.Box.Polynomial.Integral.Restriction
public import Purelib.Geometry.Rational.Box.Subdivision.Sewing
public import Purelib.Geometry.Surfaces.Atlas.Refinement
import Purelib.Examples.Geometry.Sphere.Reference.Curved.Phi.ChartArea.NativeSewing.ChartSources
public import Purelib.Examples.Geometry.Sphere.Reference.Curved.Phi.Physical
import Purelib.Examples.Geometry.Sphere.Reference.Curved.Phi.Jets
import Purelib.Geometry.Space.Sphere.Stereographic.Cells
public import Purelib.Geometry.Plane.Metric.Connection.Scaled.Integral.Sewing
import Purelib.Integration.CCL.Program
import Purelib.Geometry.Rational.Box.Polynomial.Rational.Sewing
import Purelib.Approximation.Gaussian.Arithmetic.Add
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Data.List.Path
import Purelib.Data.List.Flatten
import Purelib.Data.List.Map
import Purelib.Data.List.Permutation
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # The same mixed-period walk on coordinate-refined sphere cells -/

public section

namespace Purelib.Examples.Geometry.Sphere.ParallelHolonomy.Chart

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence (coherentAdd_respects)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian
open Purelib.Data.List
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric.Connection.Scaled (Sources)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box (CoordinateCut)
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Geometry.Rational.Box.Gaussian.Corners
  (sideStart sideFinish sideParameter sideParameter_start sideParameter_finish sideParameter_line)
open Purelib.Geometry.Surfaces.Atlas
open Purelib.Examples.Geometry.Sphere.Reference.Curved
open Purelib.Examples.Geometry.Sphere.Reference.Curved.Phi

/-- Bisect each original radial triangle vertically and each cap horizontally.

Both cuts leave the whole original shared chord on one child, while each
active exterior side splits into two positively directed halves.
-/
@[expose] def fillingCut (cell : Fin 2) : CoordinateCut Box.unit :=
  if cell = 0 then .vertical (1 / 2) (by decide) else .horizontal (1 / 2) (by decide)

/-- The original physical source-region inverse selects the same parameter point in its actual refined cell. -/
def refinedCoverage := nativeRegionCoverage.cut (fun cell => fillingCut cell.2)

/-- The selected child retains the original physical chart, cell and parameter at every rational point. -/
theorem refinedCoverage_original (face : Fin 8) (ambient : Purelib.LinearAlgebra.Coordinates3.Vector Rational)
    (inside : Cells.Region face ambient) :
    (refinedCoverage face ambient inside).1.1 = (nativeRegionCoverage face ambient inside).1 ∧
      (refinedCoverage face ambient inside).2.val = (nativeRegionCoverage face ambient inside).2.val :=
  by
    unfold refinedCoverage
    rw [CellCoverage.cut_at]
    exact CellPreimage.cut_original _ _

/-- The refined original sphere cells retain disjoint interiors in their same physical face. -/
theorem refinedFilling_disjoint :
    CellDisjoint nativeRegionPosition (fun child : (Fin 8 × Fin 2) × Fin 2 => child.1.1)
      (fun child => (fillingCut child.1.2).child child.2) (fun child => nativeRegionMap child.1)
      (coordinateCutWord nativeRegionWord) :=
  nativeRegion_cells_disjoint.cut (fun cell => fillingCut cell.2) nativeRegion_cells_injective

/-- The original side occurrence retains its parent cell, child and side indices. -/
abbrev RefinedSide := (Fin 2 × Fin 2) × Fin 4

/-- Qualify an actual cut occurrence with its original parent cell. -/
private def qualifySide (cell : Fin 2) (piece : Fin 2 × Fin 4) : RefinedSide :=
  ((cell, piece.1), piece.2)

/-- Read the actual ordered exterior children of an original side. -/
private def refineSide (occurrence : Fin 2 × Fin 4) : List RefinedSide :=
  ((fillingCut occurrence.1).exterior occurrence.2).map (qualifySide occurrence.1)

/-- Read the refined directed exterior from the actual original ordered boundary steps.

Each original step contributes its own checked exterior children with
their original cell index, preserving the traversal order of the original side.
-/
def refinedBoundary : List RefinedSide :=
  (nativeBoundaryWalk.readSteps (fun step => step.val)).flatMap refineSide

/-- The actual refined exterior reads both halves of each active side, in original traversal order. -/
theorem refinedBoundary_order :
    refinedBoundary = [((0, 0), 0), ((0, 1), 0), ((1, 0), 1), ((1, 1), 1), ((0, 1), 2), ((0, 0), 2)] := by
  unfold refinedBoundary
  rw [nativeBoundaryWalk_labels]
  rfl

/-- Restrict exactly the original triangle center and two cap-axis collapses. -/
def refinedCollapsed : List RefinedSide :=
  ([(0, 3), (1, 0), (1, 3)] : List (Fin 2 × Fin 4)).flatMap refineSide

/-- Each refined collapsed occurrence belongs to an original checked collapse and its directed restriction. -/
theorem refinedCollapsed_original {piece : RefinedSide} (member : piece ∈ refinedCollapsed) :
    ∃ occurrence : Fin 2 × Fin 4, occurrence ∈ ([(0, 3), (1, 0), (1, 3)] : List (Fin 2 × Fin 4)) ∧
      piece.1.1 = occurrence.1 ∧ (piece.1.2, piece.2) ∈ (fillingCut occurrence.1).exterior occurrence.2 ∧
      Sources.CollapsedGeometry (boxes := fun _ : Fin 2 => Box.unit)
        (maps := fun cell => ((nativeTwoRegions 0).get cell).1)
        (expressions := fun cell => ((nativeTwoRegions 0).get cell).2) occurrence.1 occurrence.2 := by
  obtain ⟨occurrence, original, present⟩ := Flatten.mem_flatMap.mp member
  obtain ⟨child, inside, same⟩ := Map.mem_map.mp present
  cases same
  exact ⟨occurrence, original, rfl, inside, nativeTwo_collapsed_geometry 0 occurrence original⟩

/-- Evaluate one original native map on its own Gaussian parameter. -/
private def nativeParameter (cell : Fin 2) (parameter : Canonical) : Point Rational :=
  ((nativeTwoRegions 0).get cell).1.eval ⟨parameter.re, parameter.im⟩

/-- The original native boundary curve is the image of the actual directed side parameter. -/
private theorem nativeParameter_side (cell : Fin 2) (side : Fin 4) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    let original := nativeParameter cell (Box.unit.sidePoint side time)
    (⟨original.x, original.y⟩ : Canonical) = (((nativeTwoCurves 0).get cell).get side).point time := by
  rcases nativeTwo_geometry 0 cell side time lower upper with ⟨point, _, _, onSide, _, reading, _⟩
  have parameter : (⟨point.x, point.y⟩ : Canonical) = Box.unit.sidePoint side time := onSide
  dsimp only [nativeParameter]
  rw [← parameter]
  exact reading.symm

/-- The original chord clocks remain whole in the upper child of each cut. -/
theorem refinedChord_parameters (time : Rational) :
    ((fillingCut 0).child 1).sidePoint 1 time = Box.unit.sidePoint 1 time ∧
      ((fillingCut 1).child 1).sidePoint 2 time = Box.unit.sidePoint 2 time :=
  ⟨rfl, rfl⟩

/-- Refinement keeps the actual opposed triangle and cap chord points at their original reversed clocks. -/
theorem refinedChord_opposite (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    let triangle := ((fillingCut 0).child 1).sidePoint 1 (1 - time)
    let cap := ((fillingCut 1).child 1).sidePoint 2 time
    ((nativeTwoRegions 0).get 1).1.eval ⟨cap.re, cap.im⟩ =
      ((nativeTwoRegions 0).get 0).1.eval ⟨triangle.re, triangle.im⟩ := by
  have first : 0 ≤ 1 - time := Arithmetic.sub_nonneg_direct upper
  have last : 1 - time ≤ 1 := (Arithmetic.sub_le_sub_left_direct lower 1).trans_eq (by ring1)
  have triangle := nativeParameter_side 0 1 (1 - time) first last
  have cap := nativeParameter_side 1 2 time lower upper
  have opposite := ((native_inner_opposite 0).2 time lower upper).1
  have same := cap.trans (opposite.trans triangle.symm)
  dsimp only
  rw [(refinedChord_parameters (1 - time)).1, (refinedChord_parameters time).2]
  exact Point.ext (congrArg Canonical.re same) (congrArg Canonical.im same)

/-- Keep the same whole original chord and the two new opposed banks. -/
def refinedPairs : List (RefinedSide × RefinedSide) :=
  nativePairs.map (fun pair =>
    (qualifySide pair.1.1 (1, pair.1.2), qualifySide pair.2.1 (1, pair.2.2))) ++
      List.ofFn (fun cell : Fin 2 =>
        (qualifySide cell (0, (fillingCut cell).bank 0), qualifySide cell (1, (fillingCut cell).bank 1)))

/-- Each generated cut bank reads the same points in reverse in its original native map. -/
theorem refinedBank_opposite (cell : Fin 2) (time : Rational) :
    let cut := fillingCut cell
    let map := ((nativeTwoRegions 0).get cell).1
    let first := (cut.child 0).sidePoint (cut.bank 0) (1 - time)
    let last := (cut.child 1).sidePoint (cut.bank 1) time
    map.eval ⟨last.re, last.im⟩ = map.eval ⟨first.re, first.im⟩ :=
  (fillingCut cell).bank_image
    (fun point : Canonical => ((nativeTwoRegions 0).get cell).1.eval ⟨point.re, point.im⟩) time

/-- Every side of each actual refined cell, in original cell and child order. -/
def refinedCellSides : List RefinedSide :=
  ([0, 1] : List (Fin 2)).flatMap (fun cell => CoordinateCut.childSides.map (qualifySide cell))

/-- Every refined side appears among the directed exterior, original collapses or paired banks.

The two actual cut incidence proofs account for all child sides. Regrouping
their exterior and cut banks preserves occurrences and keeps the ordered
boundary walk together.
-/
theorem refinedBoundary_incidence :
    List.Perm refinedCellSides
      ((refinedBoundary ++ refinedCollapsed) ++ refinedPairs.flatMap (fun pair => [pair.1, pair.2])) := by
  let original (cell : Fin 2) := CoordinateCut.childSides.map (qualifySide cell)
  let expanded (cell : Fin 2) :=
    let cut := fillingCut cell
    (cut.exteriorWord ++ [(0, cut.bank 0), (1, cut.bank 1)]).map (qualifySide cell)
  have triangle : List.Perm (original 0) (expanded 0) :=
    Permutation.map (qualifySide 0) (fillingCut 0).incidence
  have cap : List.Perm (original 1) (expanded 1) :=
    Permutation.map (qualifySide 1) (fillingCut 1).incidence
  have expand : List.Perm refinedCellSides (expanded 0 ++ expanded 1) :=
    (Permutation.append_right (original 1) triangle).trans (Permutation.append_left (expanded 0) cap)
  rw [refinedBoundary_order]
  let regrouped := Permutation.certify (expanded 0 ++ expanded 1)
    (([((0, 0), 0), ((0, 1), 0), ((1, 0), 1), ((1, 1), 1), ((0, 1), 2), ((0, 0), 2)] ++
      refinedCollapsed) ++ refinedPairs.flatMap (fun pair => [pair.1, pair.2]))
  have accepted : regrouped.isOk = true := by decide
  cases read : regrouped with
  | ok certificate => exact expand.trans certificate.permutation
  | error invalid =>
    rw [read] at accepted
    cases accepted

/-- Each active side has two original directed child sides. -/
theorem refinedBoundary_halves (side : Fin 3) :
    ((fillingCut (nativeBoundaryLabel side).1).exterior (nativeBoundaryLabel side).2).length = 2 := by
  have sides : ∀ side : Fin 3, side = 0 ∨ side = 1 ∨ side = 2 := by decide
  rcases sides side with rfl | rfl | rfl <;> decide

/-- The two child sides of an original active side use their original first and second half clocks. -/
theorem refinedBoundary_parameter (side : Fin 3) (half : Fin 2) (time : Rational) :
    let occurrence := nativeBoundaryLabel side
    let cut := fillingCut occurrence.1
    let piece := (cut.exterior occurrence.2).get
      ⟨half.val, (refinedBoundary_halves side).symm ▸ half.isLt⟩
    (cut.child piece.1).sidePoint piece.2 time =
      Box.unit.sidePoint occurrence.2 (((half.val : Rational) + time) / 2) := by
  let occurrence := nativeBoundaryLabel side
  let cut := fillingCut occurrence.1
  let index : Fin (cut.exterior occurrence.2).length :=
    ⟨half.val, (refinedBoundary_halves side).symm ▸ half.isLt⟩
  let piece := (cut.exterior occurrence.2).get index
  let first := sideParameter Box.unit occurrence.2 (sideStart (cut.child piece.1) piece.2)
  let last := sideParameter Box.unit occurrence.2 (sideFinish (cut.child piece.1) piece.2)
  have sides : ∀ side : Fin 3, side = 0 ∨ side = 1 ∨ side = 2 := by decide
  have halves : ∀ half : Fin 2, half = 0 ∨ half = 1 := by decide
  have proper : Box.unit.Proper := ⟨by decide, by decide⟩
  have clockReadback (clock : Rational) :
      sideParameter Box.unit occurrence.2 (Box.unit.sidePoint occurrence.2 clock) = clock := by
    unfold Box.sidePoint
    rw [sideParameter_line, sideParameter_start, sideParameter_finish _ proper]
    ring1
  have clockFirst : sideStart (cut.child piece.1) piece.2 =
      Box.unit.sidePoint occurrence.2 ((half.val : Rational) / 2) := by
    rcases sides side with rfl | rfl | rfl <;> rcases halves half with rfl | rfl <;> decide +kernel
  have clockLast : sideFinish (cut.child piece.1) piece.2 =
      Box.unit.sidePoint occurrence.2 (((half.val : Rational) + 1) / 2) := by
    rcases sides side with rfl | rfl | rfl <;> rcases halves half with rfl | rfl <;> decide +kernel
  have initial : first = (half.val : Rational) / 2 := by
    dsimp only [first]
    rw [clockFirst, clockReadback]
  have width : last - first = 1 / 2 := by
    dsimp only [last]
    rw [initial, clockLast, clockReadback]
    rcases halves half with rfl | rfl <;> decide +kernel
  change (cut.child piece.1).sidePoint piece.2 time = _
  have read := cut.exterior_sidePoint proper occurrence.2 piece (List.getElem_mem index.isLt) time
  change _ = Box.unit.sidePoint occurrence.2 (first + time * (last - first)) at read
  rw [read, width, initial]
  apply congrArg (Box.unit.sidePoint occurrence.2)
  rw [Purelib.Data.Rat.Fraction.Field.div_eq_mul_inv_direct (half.val : Rational) 2,
    Purelib.Data.Rat.Fraction.Field.div_eq_mul_inv_direct ((half.val : Rational) + time) 2,
    Purelib.Data.Rat.Fraction.Field.div_eq_mul_inv_direct 1 2]
  ring1

/-- Each refined side reads the actual original walk's native point at the same directed half clock. -/
theorem refinedBoundary_point (side : Fin 3) (half : Fin 2) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    let occurrence := nativeBoundaryLabel side
    let cut := fillingCut occurrence.1
    let piece := (cut.exterior occurrence.2).get
      ⟨half.val, (refinedBoundary_halves side).symm ▸ half.isLt⟩
    let point := (cut.child piece.1).sidePoint piece.2 time
    ((nativeTwoRegions 0).get occurrence.1).1.eval ⟨point.re, point.im⟩ =
      (nativeSide 0 side).2.1.chartPoint (((half.val : Rational) + time) / 2) := by
  let clock := ((half.val : Rational) + time) / 2
  let occurrence := nativeBoundaryLabel side
  have first : (0 : Rational) ≤ (half.val : Rational) := by
    have halves : ∀ half : Fin 2, half = 0 ∨ half = 1 := by decide
    rcases halves half with rfl | rfl <;> decide
  have last : (half.val : Rational) ≤ 1 := by
    have halves : ∀ half : Fin 2, half = 0 ∨ half = 1 := by decide
    rcases halves half with rfl | rfl <;> decide
  have two : (0 : Rational) < 2 := by decide
  have clockLower : 0 ≤ clock :=
    Field.div_nonneg_direct
      ((show (0 : Rational) = 0 + 0 by decide).trans_le (Arithmetic.add_le_add_direct first lower)) two.le
  have clockUpper : clock ≤ 1 :=
    (Field.div_le_iff_pos two).mpr
      ((Arithmetic.add_le_add_direct last upper).trans_eq (by decide))
  have same := (nativeParameter_side occurrence.1 occurrence.2 clock clockLower clockUpper).trans
    (nativeBoundaryLabel_jets 0 side clock).1.symm
  dsimp only
  rw [refinedBoundary_parameter side half time]
  exact Point.ext (congrArg Canonical.re same) (congrArg Canonical.im same)

/-- Restrict the actual original native source bank and retain its paid ordered comparison.

Both original integrand certificates use the original native filling
maps, curvature fields and saved signed area programs. The four children
restrict those same sources in those same coordinates.
-/
private def refinedAreaRelation :
    (refined : CoherentNamed) × NamedEquivalent refined.name nativeArea.name := by
  let sources := nativeTwoSources 0
  let triangle := sources.integrates 0
  let cap := sources.integrates 1
  let triangleCut := fillingCut 0
  let capCut := fillingCut 1
  let lowerTriangle := triangle.cutProgram triangleCut 0
  let upperTriangle := triangle.cutProgram triangleCut 1
  let lowerCap := cap.cutProgram capCut 0
  let upperCap := cap.cutProgram capCut 1
  let refinedTriangle := CoherentNamed.add lowerTriangle.val.output upperTriangle.val.output
  let refinedCap := CoherentNamed.add lowerCap.val.output upperCap.val.output
  have triangleMeaning := triangle.cut_output_equivalent triangleCut lowerTriangle.property upperTriangle.property
  have capMeaning := cap.cut_output_equivalent capCut lowerCap.property upperCap.property
  let originalTriangle := ((nativeTwoAreas 0).get 0).output
  let originalCap := ((nativeTwoAreas 0).get 1).output
  have original : nativeArea =
      CoherentNamed.add originalTriangle (CoherentNamed.add originalCap (CoherentNamed.Coherence.exact 0)) := by
    change (nativeTwoSums.get 0).area = _
    exact (nativeTwoSums.get 0).area_eq.trans (sources.bank.area_word_eq [0, 1])
  refine ⟨CoherentNamed.add refinedTriangle refinedCap, ?_⟩
  rw [original]
  exact coherentAdd_respects _ _ _ _ triangleMeaning.symm
    (capMeaning.symm.trans (Arithmetic.Add.coherentAdd_zero_right originalCap).symm)

/-- The original four child curvature outputs retain the sign of the original filled walk. -/
def refinedArea : CoherentNamed := refinedAreaRelation.1

/-- The same four executable child integrators agree with the actual original two-cell signed area. -/
def refinedArea_equivalent : NamedEquivalent refinedArea.name nativeArea.name :=
  refinedAreaRelation.2

set_option genInjectivity false in
/-- The same mixed-period walk with finite paid observations from both actual fillings. -/
structure MixedFilling (target : Rational) (refinedStart endpointStart : Nat) where
  /-- The original native paid reading. -/
  reading : Reading
  /-- The original transition, chronological join and returned lift. -/
  walk : MixedReturn reading
  /-- The two-cell original signed curvature comparison. -/
  original : Equivalence.Comparison (Name.Sampling.approximation nativeArea.name)
    (Name.Sampling.approximation (endpointWithCount reading (-walk.terminal.winding)).name)
    0 endpointStart target
  /-- The four-cell refined signed curvature comparison. -/
  refined : Equivalence.Comparison (Name.Sampling.approximation refinedArea.name)
    (Name.Sampling.approximation (endpointWithCount reading (-walk.terminal.winding)).name)
    refinedStart endpointStart target
  /-- The paid endpoint index is exactly the same for both fillings. -/
  endpointSame : original.rightIndex = refined.rightIndex

/-- The two-cell and four-cell fillings pay one common mixed-period signed endpoint.

One call selects the actual original chronological passage and returning
lift. The refined comparison keeps the same endpoint sample floor, signed
count, transition and period units.
-/
def compareMixedWithFillings (target : Rational) (positive : 0 < target) (refinedStart endpointStart : Nat) :
    MixedFilling target refinedStart endpointStart := by
  let share := target / 10
  have sharePositive : 0 < share := Field.div_pos_direct positive (by decide)
  let native := compareMixedWithArea share sharePositive endpointStart
  let refined := refinedArea_equivalent.compare refinedStart 0 share sharePositive
  let combined := refined.trans native.2.2
  have paid : share * 10 = target := Data.Rat.Fraction.Field.div_mul_cancel_of_ne _ _ (by decide)
  have originalBudget : 4 * share ≤ target :=
    (Arithmetic.mul_le_mul_of_nonneg_right_direct (by decide : (4 : Rational) ≤ 10) sharePositive.le).trans_eq
      ((show (10 : Rational) * share = share * 10 by ring1).trans paid)
  have allowance : 2 * (share + 4 * share) = target :=
    (show 2 * (share + 4 * share) = share * 10 by ring1).trans paid
  exact ⟨native.1, native.2.1, native.2.2.weaken target originalBudget, combined.castTarget allowance,
    (combined.castTarget_rightIndex allowance).symm⟩

end Purelib.Examples.Geometry.Sphere.ParallelHolonomy.Chart

end
