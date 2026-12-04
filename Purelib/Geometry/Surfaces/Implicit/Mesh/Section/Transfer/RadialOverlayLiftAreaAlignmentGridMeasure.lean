module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Transfer.RadialOverlayLiftAreaAlignmentGrid
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Data.Fin
import Purelib.Data.Rat.Fraction.Field
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Curvature.Observation
import Purelib.Geometry.Space.Tetrahedron.Fiber.Stability

/-! # Dual signed measure and original quarter fold on one retained pair grid -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut.Overlay.PairedCellGrid

open Purelib.Algebra.FiniteSum.Fin
  (sumFin sumFin_congr sumFin_mul_right sumFin_product sumFin_sub sumFin_swap)
open Purelib.Algebra.FiniteSum.Rational.Order.IndexedBudget (sumFin_le)
open Purelib.Data.Fin (Check divNat modNat divNat_mkDivMod modNat_mkDivMod mkDivMod_divNat_modNat)
open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Polygons.SignedArea
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Tetrahedron (abs_sumFin_le)
open Purelib.Geometry.Triangles.BoxRefinement (AreaAlignment)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)
open FaceLift (CurvatureObservation)
open Projection (Placed)

variable {box : Box} {firstInput lastInput : SectionInput box} {equation : Sparse Rational 3}
  {first : Prepared firstInput equation} {last : Prepared lastInput equation} {center : Vector3 Rational}
  {points : Fin 3 → Vector3 Rational}
  {firstTarget : OverlapBoundary.Face first center} {lastTarget : OverlapBoundary.Face last center}
  {firstIndex : Fin first.flat.faceCount} {lastIndex : Fin last.flat.faceCount}
  {firstWeights lastWeights : Fin 3 → Rational}
  {firstSeed : FaceLift first firstIndex firstWeights} {lastSeed : FaceLift last lastIndex lastWeights}
  {firstSpatial lastSpatial firstExtra lastExtra : Nat} {firstQuarter lastQuarter : QuarterPeriod.Quadrature}
  {firstPlaced : Placed firstTarget points} {lastPlaced : Placed lastTarget points}
  {firstCount lastCount : Nat} {firstChildren : Fin firstCount → Fin 3 → Vector3 Rational}
  {lastChildren : Fin lastCount → Fin 3 → Vector3 Rational}
  {firstCoverRows : ∀ child, TargetFaceRows first firstIndex (firstChildren child)}
  {lastCoverRows : ∀ child, TargetFaceRows last lastIndex (lastChildren child)}
  {firstCover : TargetFaceRows.Coverage firstCoverRows} {lastCover : TargetFaceRows.Coverage lastCoverRows}
  {firstRead : CurvatureObservation firstSeed firstSpatial firstExtra firstQuarter}
  {lastRead : CurvatureObservation lastSeed lastSpatial lastExtra lastQuarter}
  {firstMass : firstCover.RadialMass firstRead} {lastMass : lastCover.RadialMass lastRead}
  {firstChild : Fin firstCount} {lastChild : Fin lastCount}
  {firstImage : ∀ corner, firstChildren firstChild corner = firstPlaced.2.targetImage.corner corner}
  {lastImage : ∀ corner, lastChildren lastChild corner = lastPlaced.2.targetImage.corner corner}

/-- The retained native cell boundary comparison against the same paired clip grid. -/
public abbrev CellAlignment (original mapped : List CoordinateTriangle) :=
  AreaAlignment.BoundaryInspection original mapped

set_option genInjectivity false in
/-- Compare both original owned refinements to the rows and columns of one common clip bank.

Every pair is built in the original first-then-last line order. Each
native cell keeps both exact selected lists from its own alignment,
including any residual edges. The two native views read the same
stored selected-leaf indices of each common pair.
-/
public structure Inspection (firstMass : firstCover.RadialMass firstRead)
    (lastMass : lastCover.RadialMass lastRead) (firstChild : Fin firstCount) (lastChild : Fin lastCount)
    (firstImage : ∀ corner, firstChildren firstChild corner = firstPlaced.2.targetImage.corner corner)
    (lastImage : ∀ corner, lastChildren lastChild corner = lastPlaced.2.targetImage.corner corner) where
  /-- The actual shared work, with both original native grid dimensions. -/
  grid : PairedCellGrid firstPlaced lastPlaced (fun corner => firstImage corner ▸ firstCoverRows firstChild corner)
    (fun corner => lastImage corner ▸ lastCoverRows lastChild corner) firstRead lastRead
  /-- Each lookup recovers its actual original ordered pair clip. -/
  grid_eq : grid = build firstPlaced lastPlaced (fun corner => firstImage corner ▸ firstCoverRows firstChild corner)
    (fun corner => lastImage corner ▸ lastCoverRows lastChild corner) firstRead lastRead
  /-- Every original first-side row compared to this same shared grid. -/
  first : DependentVector fun slot : RadialSlot firstRead =>
    CellAlignment ((firstMass.get slot).ownerFaces firstChild) (grid.firstFaces slot)
  /-- Every original last-side column compared to this same shared grid. -/
  last : DependentVector fun slot : RadialSlot lastRead =>
    CellAlignment ((lastMass.get slot).ownerFaces lastChild) (grid.lastFaces slot)

/-- Build one paired clip matrix, then check each original native row and column against that same matrix. -/
public def inspect (firstMass : firstCover.RadialMass firstRead)
    (lastMass : lastCover.RadialMass lastRead) (firstChild : Fin firstCount) (lastChild : Fin lastCount)
    (firstImage : ∀ corner, firstChildren firstChild corner = firstPlaced.2.targetImage.corner corner)
    (lastImage : ∀ corner, lastChildren lastChild corner = lastPlaced.2.targetImage.corner corner) :
    Inspection firstMass lastMass firstChild lastChild firstImage lastImage :=
  let grid := build firstPlaced lastPlaced (fun corner => firstImage corner ▸ firstCoverRows firstChild corner)
    (fun corner => lastImage corner ▸ lastCoverRows lastChild corner) firstRead lastRead
  ⟨grid, rfl,
    DependentVector.ofFn (fun slot => AreaAlignment.inspectSegments
      ((firstMass.get slot).ownerFaces firstChild) (grid.firstFaces slot)),
    DependentVector.ofFn (fun slot => AreaAlignment.inspectSegments
      ((lastMass.get slot).ownerFaces lastChild) (grid.lastFaces slot))⟩

namespace Inspection

variable (saved : Inspection firstMass lastMass firstChild lastChild firstImage lastImage)

/-- Whether the exact retained first-side residual is empty at this original cell. -/
public abbrev FirstMatched (slot : RadialSlot firstRead) : Prop :=
  (saved.first.get slot).residual = []

/-- Whether the exact retained last-side residual is empty at this original cell. -/
public abbrev LastMatched (slot : RadialSlot lastRead) : Prop :=
  (saved.last.get slot).residual = []

/-- Check both stored residual banks, naming an original slot on each side that fails. -/
public def verify : Check saved.FirstMatched × Check saved.LastMatched :=
  letI : DecidablePred saved.FirstMatched := fun slot => (saved.first.get slot).checked
  letI : DecidablePred saved.LastMatched := fun slot => (saved.last.get slot).checked
  ⟨Check.check saved.FirstMatched, Check.check saved.LastMatched⟩

/-- The matched row reads the original first child mass in its first native chart. -/
public theorem firstArea_eq (slot : RadialSlot firstRead) (matched : saved.FirstMatched slot) :
    (firstMass.get slot).ownerArea firstChild = CoordinateFan.areaSum (saved.grid.firstFaces slot) :=
  ((firstMass.get slot).ownerFaces_area firstChild).symm.trans ((saved.first.get slot).area_eq matched)

/-- The matched column reads the original last child mass in its last native chart. -/
public theorem lastArea_eq (slot : RadialSlot lastRead) (matched : saved.LastMatched slot) :
    (lastMass.get slot).ownerArea lastChild = CoordinateFan.areaSum (saved.grid.lastFaces slot) :=
  ((lastMass.get slot).ownerFaces_area lastChild).symm.trans ((saved.last.get slot).area_eq matched)

/-- First native coefficient times its signed area at the same selected original common leaf. -/
public def firstTerm (left : RadialSlot firstRead) (right : RadialSlot lastRead)
    (leaf : Fin (saved.grid.get left right).work.leaves.length) : Rational :=
  if ((saved.grid.get left right).cells.get leaf).whole then
    firstPlaced.nativeLeafDoubleArea
      (fun corner => firstImage corner ▸ firstCoverRows firstChild corner) leaf / 2 *
      ((firstRead.samples.get (divNat left)).get (modNat left)).quarterRead
  else 0

/-- Last native coefficient times its signed area at the same selected original common leaf. -/
public def lastTerm (left : RadialSlot firstRead) (right : RadialSlot lastRead)
    (leaf : Fin (saved.grid.get left right).work.leaves.length) : Rational :=
  if ((saved.grid.get left right).cells.get leaf).whole then
    lastPlaced.nativeLeafDoubleArea
      (fun corner => lastImage corner ▸ lastCoverRows lastChild corner) leaf / 2 *
      ((lastRead.samples.get (divNat right)).get (modNat right)).quarterRead
  else 0

/-- When selected, both native weighted terms share exactly this original common leaf. -/
public theorem terms_eq_of_whole (left : RadialSlot firstRead) (right : RadialSlot lastRead)
    (leaf : Fin (saved.grid.get left right).work.leaves.length)
    (whole : ((saved.grid.get left right).cells.get leaf).whole = true) :
    saved.firstTerm left right leaf =
      firstPlaced.nativeLeafDoubleArea
      (fun corner => firstImage corner ▸ firstCoverRows firstChild corner) leaf / 2 *
        ((firstRead.samples.get (divNat left)).get (modNat left)).quarterRead ∧
    saved.lastTerm left right leaf =
      lastPlaced.nativeLeafDoubleArea
      (fun corner => lastImage corner ▸ lastCoverRows lastChild corner) leaf / 2 *
        ((lastRead.samples.get (divNat right)).get (modNat right)).quarterRead := by
  unfold firstTerm lastTerm
  exact ⟨ite_eq_left whole, ite_eq_left whole⟩

/-- An unselected common leaf contributes zero in both original weighted folds. -/
public theorem terms_eq_zero_of_not_whole (left : RadialSlot firstRead) (right : RadialSlot lastRead)
    (leaf : Fin (saved.grid.get left right).work.leaves.length)
    (empty : ¬ ((saved.grid.get left right).cells.get leaf).whole = true) :
    saved.firstTerm left right leaf = 0 ∧ saved.lastTerm left right leaf = 0 := by
  unfold firstTerm lastTerm
  exact ⟨ite_eq_right empty, ite_eq_right empty⟩

/-- Fold an original row-major reading over the same two native axes, preserving the original slot IDs. -/
private theorem sum_radial (read : CurvatureObservation firstSeed firstSpatial firstExtra firstQuarter)
    (rows : Fin read.cells.length → Fin read.cells.length → Rational) :
    read.sumGrid rows = sumFin (fun slot : RadialSlot read => rows (divNat slot) (modNat slot)) := by
  rw [read.sumGrid_eq, sumFin_product]
  apply sumFin_congr
  intro row
  apply sumFin_congr
  intro column
  rw [divNat_mkDivMod, modNat_mkDivMod]

/-- The first original child quarter equals its fold over rows of the retained shared pair grid. -/
public theorem firstQuarter_eq (matched : ∀ slot, saved.FirstMatched slot) :
    firstMass.ownerQuarter firstChild =
      sumFin (fun left : RadialSlot firstRead =>
        sumFin (fun right : RadialSlot lastRead => sumFin (saved.firstTerm left right))) := by
  rw [TargetFaceRows.Coverage.RadialMass.ownerQuarter_eq, sum_radial]
  apply sumFin_congr
  intro left
  rw [mkDivMod_divNat_modNat, saved.firstArea_eq left (matched left), saved.grid.firstFaces_area left,
    ← sumFin_mul_right]
  apply sumFin_congr
  intro right
  dsimp only
  rw [← sumFin_mul_right]
  apply sumFin_congr
  intro leaf
  unfold firstTerm
  by_cases whole : ((saved.grid.get left right).cells.get leaf).whole = true
  · rw [ite_eq_left whole, ite_eq_left whole]
  · rw [ite_eq_right whole, ite_eq_right whole, Fraction.Field.zero_mul_direct]

/-- The last original child quarter equals its fold over columns of the very same retained pair grid. -/
public theorem lastQuarter_eq (matched : ∀ slot, saved.LastMatched slot) :
    lastMass.ownerQuarter lastChild =
      sumFin (fun right : RadialSlot lastRead =>
        sumFin (fun left : RadialSlot firstRead => sumFin (saved.lastTerm left right))) := by
  rw [TargetFaceRows.Coverage.RadialMass.ownerQuarter_eq, sum_radial]
  apply sumFin_congr
  intro right
  rw [mkDivMod_divNat_modNat, saved.lastArea_eq right (matched right), saved.grid.lastFaces_area right,
    ← sumFin_mul_right]
  apply sumFin_congr
  intro left
  dsimp only
  rw [← sumFin_mul_right]
  apply sumFin_congr
  intro leaf
  unfold lastTerm
  by_cases whole : ((saved.grid.get left right).cells.get leaf).whole = true
  · rw [ite_eq_left whole, ite_eq_left whole]
  · rw [ite_eq_right whole, ite_eq_right whole, Fraction.Field.zero_mul_direct]

/-- The difference of original signed child quarters is the exact same-leaf paired difference.

The transpose here only permutes the finite scalar sums. Both terms
refer to the literally same selected common leaf and each term uses the
unchanged cached quarter of its own original native cell.
-/
public theorem quarterGap_eq (firstMatched : ∀ slot, saved.FirstMatched slot)
    (lastMatched : ∀ slot, saved.LastMatched slot) :
    lastMass.ownerQuarter lastChild - firstMass.ownerQuarter firstChild =
      sumFin (fun left : RadialSlot firstRead => sumFin (fun right : RadialSlot lastRead =>
        sumFin (fun leaf => saved.lastTerm left right leaf - saved.firstTerm left right leaf))) := by
  rw [saved.lastQuarter_eq lastMatched, saved.firstQuarter_eq firstMatched,
    sumFin_swap (fun right left => sumFin (saved.lastTerm left right)), ← sumFin_sub]
  apply sumFin_congr
  intro left
  rw [← sumFin_sub]
  apply sumFin_congr
  intro right
  exact (sumFin_sub _ _).symm

/-- Sum the actual leaf allowances over this same pair grid to bound the original signed child gap. -/
public theorem abs_quarterGap_le (firstMatched : ∀ slot, saved.FirstMatched slot)
    (lastMatched : ∀ slot, saved.LastMatched slot)
    (allowance : ∀ (left : RadialSlot firstRead) (right : RadialSlot lastRead),
      Fin (saved.grid.get left right).work.leaves.length → Rational)
    (paid : ∀ left right leaf,
      Fraction.abs (saved.lastTerm left right leaf - saved.firstTerm left right leaf) ≤ allowance left right leaf) :
    Fraction.abs (lastMass.ownerQuarter lastChild - firstMass.ownerQuarter firstChild) ≤
      sumFin (fun left : RadialSlot firstRead => sumFin (fun right : RadialSlot lastRead =>
        sumFin (allowance left right))) := by
  rw [saved.quarterGap_eq firstMatched lastMatched]
  exact (abs_sumFin_le _).trans (sumFin_le fun left =>
    (abs_sumFin_le _).trans (sumFin_le fun right =>
      (abs_sumFin_le _).trans (sumFin_le (paid left right))))

end Inspection
end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut.Overlay.PairedCellGrid
