module

public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Loop.GreenFillingArc
public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Loop.FillingAreaRetag
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Filling.SideComparisonSewing
-- Expand the exact area and side folds of the retained observations.
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Filling.SideSewing
import Purelib.Data.List.Fold
import Purelib.Data.List.Map
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Rat.Linear
import Purelib.Data.List.Rat.Sum
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Tactic.Ring

/-! # Whole finite signed Green reading of the actual retained trimmed filling -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.ContactLoop.Filling

open Purelib.Data.List
open Purelib.Data.List.Rat.Linear (flatMap_sum sum_add sum_zero sum_congr)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs (abs_add_le_direct abs_neg_direct)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

variable {root : Box} {mesh : Mesh root} {height : Sparse Rational 2} {normal : Fin 3} {ambient : Sparse Rational 3}
variable {grid : Quadrature} {original : Observation mesh (graphGaussianPeriodSource height grid)} {contactDepth : Nat}
variable {clip : ClipObservation original (ambientTrimPolynomial height normal ambient)}
variable {bank : PieceBank clip contactDepth} {cycle : OrderedContact bank}
variable {clockDepth rootDepth : Nat} {saved : Filling cycle clockDepth rootDepth}

set_option genInjectivity false in
/-- One independently measured original arc's area, boundary and actual terminal connector terms. -/
public structure GreenRow where
  /-- The cached whole, independently tagged central, terminal and far masked areas. -/
  area : AreaRetagRow
  /-- Every exact original exposed Cartesian face, before reciprocal whole-word overlay. -/
  sides : List FillingSide.Occurrence
  /-- The original signed unrefined face tags on those exact sides. -/
  flux : Rational
  /-- The original central smooth geodesic reading at the actual bracket samples. -/
  geodesic : Rational
  /-- The angular part at those same tags. -/
  angular : Rational
  /-- The actual outgoing terminal bracket connector, where there is a turn. -/
  connector : Rational

namespace GreenRow

/-- The signed connection term keeps its original geodesic, angular, and connector readings separately. -/
@[expose] public def curve (saved : GreenRow) : Rational := saved.geodesic - saved.angular + saved.connector

/-- The measured local residual on this exact independently retagged original arc. -/
public def residue (saved : GreenRow) : Rational := saved.area.total + saved.flux + saved.curve

end GreenRow

variable {spatial : Quadrature}

/-- The area bank itself retains exactly one entry at every original contact index. -/
private theorem areaLength (area : AreaRetag saved spatial.depth) : cycle.word.length = area.rows.length := by
  rw [area.rows_eq, OfFn.Basic.length_ofFn]

/-- Read the original measured contact area at its exact selected contact index. -/
private def areaAt (area : AreaRetag saved spatial.depth) (index : Fin cycle.word.length) : AreaRetagRow :=
  area.rows.get (Fin.cast (areaLength area) index)

/-- Compute one row from its existing area cache and its exact checked original window geometry. -/
public def readRow (area : AreaRetag saved spatial.depth) (index : Fin cycle.word.length)
    (arc : GreenArc saved index) : GreenRow :=
  let sides := arc.sides
  ⟨areaAt area index, sides, FillingSide.fluxSum sides spatial.depth (axisConnection height grid),
    arc.geodesic grid, arc.angular grid, arc.connector grid spatial⟩

/-- One row's signed connection term keeps the exact geodesic, angular and connector readings of its arc. -/
public theorem readRow_curve (area : AreaRetag saved spatial.depth) (index : Fin cycle.word.length)
    (arc : GreenArc saved index) :
    (readRow area index arc).curve = arc.geodesic grid - arc.angular grid + arc.connector grid spatial := by
  rfl

set_option genInjectivity false in
/-- Exact readback laws for the cached rows, sides, overlay and fluxes of `GreenReading`. -/
public structure GreenReadingLaws (saved : Filling cycle clockDepth rootDepth) (spatial : Quadrature)
    (overlayDepth : Nat) (area : AreaRetag saved spatial.depth)
    (arcs : (index : Fin cycle.word.length) → GreenArc saved index) (rows : List GreenRow)
    (sides : List FillingSide.Occurrence) (sewn : FillingSide.Sewing (FillingSide.refineAll sides))
    (keptFlux exposedFlux : Rational) : Prop where
  /-- Every cache row reads exactly its original arc and area occurrence. -/
  rows_eq : rows = List.ofFn (fun index => readRow area index (arcs index))
  /-- Every original side is retained exactly once in the sewn input word. -/
  sides_eq : sides = saved.keptSides ++ rows.flatMap GreenRow.sides
  /-- The overlay was computed on the same exact original side word. -/
  sewn_eq : sewn = FillingSide.sew sides
  /-- The cached kept-side sum uses the complete same retained kept word. -/
  keptFlux_eq : keptFlux = FillingSide.fluxSum saved.keptSides spatial.depth (axisConnection height grid)
  /-- The cached exposed term uses exactly the output occurrences of the checked overlay. -/
  exposedFlux_eq : exposedFlux = FillingSide.fluxSum sewn.exposed overlayDepth (axisConnection height grid)

set_option genInjectivity false in
/-- One whole finite Green observation keeps both original area and actual refined exposed side readings.

All fields are computed from the actual retained filling. The original
and independent area words remain visible alongside the geodesic,
angular, connector and Cartesian side components.
-/
public structure GreenReading (saved : Filling cycle clockDepth rootDepth) (spatial : Quadrature)
    (overlayDepth : Nat) where
  /-- The actual cached independent retag of the original true physical area. -/
  area : AreaRetag saved spatial.depth
  /-- Every original arc has the checked same filled window and terminal data. -/
  arcs : (index : Fin cycle.word.length) → GreenArc saved index
  /-- The cached independently observed resulting original rows. -/
  rows : List GreenRow
  /-- The actual aggregate original Cartesian side word, including the strict kept leaves. -/
  sides : List FillingSide.Occurrence
  /-- The actual reciprocal overlay on these exact original occurrences. -/
  sewn : FillingSide.Sewing (FillingSide.refineAll sides)
  /-- The retained strict kept-side reading on the original physical tags. -/
  keptFlux : Rational
  /-- The actual refined exposed signed Cartesian term of the entire filling. -/
  exposedFlux : Rational
  /-- Exact readback laws for the retained caches. -/
  laws : GreenReadingLaws saved spatial overlayDepth area arcs rows sides sewn keptFlux exposedFlux

namespace GreenReading

variable {overlayDepth : Nat} (read : GreenReading saved spatial overlayDepth)

/-- Every cache row reads exactly its original arc and area occurrence. -/
public theorem rows_eq : read.rows = List.ofFn (fun index => readRow read.area index (read.arcs index)) :=
  read.laws.rows_eq

/-- Every original side is retained exactly once in the sewn input word. -/
public theorem sides_eq : read.sides = saved.keptSides ++ read.rows.flatMap GreenRow.sides :=
  read.laws.sides_eq

/-- The overlay was computed on the same exact original side word. -/
public theorem sewn_eq : read.sewn = FillingSide.sew read.sides :=
  read.laws.sewn_eq

/-- The cached kept-side sum uses the complete same retained kept word. -/
public theorem keptFlux_eq :
    read.keptFlux = FillingSide.fluxSum saved.keptSides spatial.depth (axisConnection height grid) :=
  read.laws.keptFlux_eq

/-- The cached exposed term uses exactly the output occurrences of the checked overlay. -/
public theorem exposedFlux_eq :
    read.exposedFlux = FillingSide.fluxSum read.sewn.exposed overlayDepth (axisConnection height grid) :=
  read.laws.exposedFlux_eq

/-- Read precisely the original cached true Gaussian area mask. -/
public def originalArea : Rational := saved.keptArea + (read.area.rows.map AreaRetagRow.original).sum

/-- The exact original physical ambient inequality, with the untouched original area tags. -/
public theorem originalArea_eq : read.originalArea = maskedArea height normal ambient original :=
  read.area.original_eq.symm

/-- The original central connection and exact terminal connector word retain their signed order. -/
@[expose] public def curve : Rational := (read.rows.map GreenRow.curve).sum

/-- The whole original finite Green value retains actual exposed sides and the original connection word. -/
public def value : Rational := read.originalArea + read.exposedFlux + read.curve

/-- This finite value uses the untouched original Gaussian mask, the original curved terms and the actual exterior. -/
public theorem value_eq_original :
    read.value = maskedArea height normal ambient original + read.exposedFlux + read.curve :=
  congrArg (fun area => area + read.exposedFlux + read.curve) read.originalArea_eq

/-- Each independently retained row's measured discrepancy is paid before any global cancellation. -/
public def localAllowance : Rational :=
  Fraction.abs (saved.keptArea + read.keptFlux) + (read.rows.map (fun row => Fraction.abs row.residue)).sum

/-- Pay the difference between original area tags, actual local terms and the exact sewn exposed tags. -/
public def allowance : Rational :=
  (read.localAllowance + read.area.allowance) +
    FillingSide.sewingRetagAllowance read.sides spatial.depth overlayDepth (axisConnection height grid)

/-- Area readback through all original rows, in exactly the same order as their original retag observation. -/
private theorem areas_eq : (read.rows.map (fun row => row.area.total)).sum =
    (read.area.rows.map AreaRetagRow.total).sum := by
  rw [read.rows_eq, OfFn.Basic.map_ofFn]
  exact congrArg List.sum (OfFn.Basic.ofFn_map_cast read.area.rows (areaLength read.area) AreaRetagRow.total)

/-- Cartesian readback before the global overlay cancels any original side. -/
private theorem kept_add_flux_eq :
    read.keptFlux + (read.rows.map GreenRow.flux).sum =
      FillingSide.fluxSum read.sides spatial.depth (axisConnection height grid) := by
  rw [read.keptFlux_eq, read.sides_eq]
  unfold FillingSide.fluxSum
  rw [Map.map_append, Fold.sum_append Fraction.Field.zero_add Fraction.Field.add_assoc, flatMap_sum]
  apply congrArg ((saved.keptSides.map _).sum + ·)
  apply sum_congr
  intro row member
  rw [read.rows_eq] at member
  obtain ⟨index, actual⟩ := OfFn.Basic.mem_ofFn.mp member
  cases actual
  rfl

/-- The separated whole finite area, side and curve reading is paid on the exact original geometry.

The proof first pays each retained local contribution independently,
then transports the original area and refined exposed side schedules.
The returned exposed occurrences remain available for the caller.
-/
public theorem value_abs_le : Fraction.abs read.value ≤ read.allowance := by
  let old := read.originalArea
  let fresh := read.area.total
  let current := FillingSide.fluxSum read.sides spatial.depth (axisConnection height grid)
  let attached := read.exposedFlux
  let curved := read.curve
  let kept := saved.keptArea + read.keptFlux
  let contactSum := (read.rows.map GreenRow.residue).sum
  have local_eq : kept + contactSum = fresh + current + curved := by
    unfold contactSum GreenRow.residue
    rw [sum_add, sum_add, read.areas_eq]
    change (saved.keptArea + read.keptFlux) + ((read.area.rows.map AreaRetagRow.total).sum +
      (read.rows.map GreenRow.flux).sum + curved) =
        (saved.keptArea + (read.area.rows.map AreaRetagRow.total).sum) + current + curved
    have same : current = read.keptFlux + (read.rows.map GreenRow.flux).sum :=
      read.kept_add_flux_eq.symm
    rw [same]
    ring1
  have localBound : Fraction.abs (kept + contactSum) ≤ read.localAllowance := by
    have charges := Rat.sum_sub_le GreenRow.residue (fun _ => 0) (fun row => Fraction.abs row.residue)
      read.rows (fun row _ => by
        rw [show row.residue - 0 = row.residue by ring1])
    rw [sum_zero, show contactSum - 0 = contactSum by ring1] at charges
    exact (abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct le_rfl charges)
  have oldBound : Fraction.abs (old - fresh) ≤ read.area.allowance := by
    change Fraction.abs (read.originalArea - read.area.total) ≤ _
    rw [read.originalArea_eq, show maskedArea height normal ambient original - read.area.total =
      -(read.area.total - maskedArea height normal ambient original) by ring1, abs_neg_direct]
    exact read.area.sub_original_le
  have sideBound : Fraction.abs (attached - current) ≤
      FillingSide.sewingRetagAllowance read.sides spatial.depth overlayDepth (axisConnection height grid) := by
    change Fraction.abs (read.exposedFlux - current) ≤ _
    rw [read.exposedFlux_eq, read.sewn_eq]
    rw [show FillingSide.fluxSum (FillingSide.sew read.sides).exposed overlayDepth (axisConnection height grid) -
      current = -(current - FillingSide.fluxSum (FillingSide.sew read.sides).exposed overlayDepth
        (axisConnection height grid)) by ring1, abs_neg_direct]
    exact FillingSide.flux_sub_sewn_le read.sides spatial.depth overlayDepth (axisConnection height grid)
  change Fraction.abs (old + attached + curved) ≤ _
  rw [show old + attached + curved = ((kept + contactSum) + (old - fresh)) + (attached - current) by
    rw [local_eq]
    ring1]
  exact (abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct
    ((abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct localBound oldBound)) sideBound)

end GreenReading

/-- Measure all actual original arcs once and overlay their exact shared Cartesian sides. -/
public def readGreen (area : AreaRetag saved spatial.depth)
    (arcs : (index : Fin cycle.word.length) → GreenArc saved index) (overlayDepth : Nat) :
    GreenReading saved spatial overlayDepth :=
  let rows := List.ofFn (fun index => readRow area index (arcs index))
  let sides := saved.keptSides ++ rows.flatMap GreenRow.sides
  let sewn := FillingSide.sew sides
  let coefficient := axisConnection height grid
  ⟨area, arcs, rows, sides, sewn,
    FillingSide.fluxSum saved.keptSides spatial.depth coefficient,
    FillingSide.fluxSum sewn.exposed overlayDepth coefficient,
    ⟨rfl, rfl, rfl, rfl, rfl⟩⟩

end Purelib.Geometry.Surfaces.Implicit.Graph.ContactLoop.Filling
