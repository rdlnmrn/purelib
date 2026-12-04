module

public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Loop.FillingArea
public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Loop.GreenWindowAreaExit
public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.ContactTube.FillBankReadback
-- The exact first and last masks use the old retained cached contact value.
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Rat.Sum
import Purelib.Tactic.Ring

/-! # Compare the independent original masked area with all original contact submeshes -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.ContactLoop.Filling

open Purelib.Data.Fin (Check)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh
open ContactPiece.Clock (afterExit exitAreaMesh)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

set_option genInjectivity false in
/-- Compare one original cached area tag with its three independently retagged physical submeshes. -/
public structure AreaRetagRow where
  /-- The cached signed contribution of the original untouched area tag. -/
  original : Rational
  /-- The actual independently tagged central masked rectangle. -/
  central : Rational
  /-- The actual independently tagged original uncertain exit ribbon. -/
  ribbon : Rational
  /-- The actual independently tagged far-tail masked rectangle. -/
  tail : Rational

namespace AreaRetagRow

/-- Add these three independent physical submeshes on one common original leaf. -/
public def total (row : AreaRetagRow) : Rational := (row.central + row.ribbon) + row.tail

/-- The measured local area retag charge on the actual original leaf. -/
public def allowance (row : AreaRetagRow) : Rational := Fraction.abs (row.total - row.original)

end AreaRetagRow

variable {root : Box} {mesh : Mesh root} {height : Sparse Rational 2} {normal : Fin 3} {ambient : Sparse Rational 3}
variable {grid : Quadrature} {original : Observation mesh (graphGaussianPeriodSource height grid)} {contactDepth : Nat}
variable {clip : ClipObservation original (ambientTrimPolynomial height normal ambient)}
variable {bank : PieceBank clip contactDepth} {cycle : OrderedContact bank}
variable {clockDepth rootDepth : Nat} (saved : Filling cycle clockDepth rootDepth)

/-- Read the actual independent central, exit and tail meshes of precisely one original retained area occurrence. -/
public def areaRow (spatial : Nat) (index : Fin cycle.word.length)
    (present : (saved.arcs.get index).clock?.isSome = true) : AreaRetagRow :=
  let arc := cycle.word.get index
  let clock := ((saved.arcs.get index).clock?.get present).down
  ⟨ClipCell.maskedWeight (ambientTrimPolynomial height normal ambient) arc.1.sample,
    periodWindowCartesianMaskArea arc.2 (clock.span arc.2) height grid (clockDepth + spatial),
    periodWindowCartesianMaskArea arc.2 arc.2.exitClock height grid spatial,
    periodWindowCartesianMaskArea arc.2 (afterExit arc.2 clock) height grid spatial⟩

/-- The split contact row reads a single independent mesh of the same exact original area occurrence. -/
public theorem areaRow_total_eq (spatial : Nat) (index : Fin cycle.word.length)
    (present : (saved.arcs.get index).clock?.isSome = true) :
    let arc := cycle.word.get index
    let clock := ((saved.arcs.get index).clock?.get present).down
    (saved.areaRow spatial index present).total =
      (exitAreaMesh arc.2 clock (clockDepth + spatial) spatial spatial).reading (fun tag =>
        if clipValue (ambientTrimPolynomial height normal ambient) tag ≤ 0 then
          graphGaussianPeriodSource height grid tag else 0) :=
  (periodContactLeafArea_eq_windows _ _ height grid (clockDepth + spatial) spatial spatial).symm

set_option genInjectivity false in
/-- The measured original area and its independent physical contact submeshes on the same retained filling.

Each row keeps all three original intervals and is tied to the checked
clock in the same original contact occurrence. The strict retained area
continues to use the actual original leaf observations.
-/
public structure AreaRetag (spatial : Nat) where
  /-- The original closed traversal accounts for every retained contact occurrence. -/
  complete : ∀ index : Fin bank.rows.length, index ∈ cycle.order
  /-- Each independent local subdivision uses its original checked area clock. -/
  clocks : ∀ index : Fin cycle.word.length, (saved.arcs.get index).clock?.isSome = true
  /-- The cached original and independent masked readings, in the actual order. -/
  rows : List AreaRetagRow
  /-- Every measured row is exactly the original signed contact row at the displayed spatial depth. -/
  rows_eq : rows = List.ofFn (fun index => areaRow saved spatial index (clocks index))

namespace AreaRetag

variable {saved} {spatial : Nat} (read : AreaRetag saved spatial)

/-- The new original masked area keeps the strict tags and every independently subdivided contact tag. -/
@[expose] public def total : Rational := saved.keptArea + (read.rows.map AreaRetagRow.total).sum

/-- The computed area payment sums exactly the retained original per-contact retag charges. -/
public def allowance : Rational := (read.rows.map AreaRetagRow.allowance).sum

/-- Each cached reading in the independent area sum comes from an actual original contact occurrence. -/
public theorem original_eq :
    maskedArea height normal ambient original = saved.keptArea + (read.rows.map AreaRetagRow.original).sum := by
  rw [saved.maskedArea_eq_kept_add_contact read.complete]
  apply congrArg (saved.keptArea + ·)
  unfold contactArea
  apply congrArg List.sum
  rw [read.rows_eq, OfFn.Basic.map_ofFn]
  let contribution := fun (arc : Sigma fun cell : ClipCell (ambientTrimPolynomial height normal ambient)
      (graphGaussianPeriodSource height grid) => ContactPiece cell contactDepth) =>
    ClipCell.maskedWeight (ambientTrimPolynomial height normal ambient) arc.1.sample
  calc
    _ = (List.ofFn (fun index : Fin cycle.word.length => cycle.word.get index)).map contribution :=
      congrArg (List.map contribution) (OfFn.Basic.ofFn_getElem cycle.word).symm
    _ = _ := OfFn.Basic.map_ofFn

/-- The independent original area lies within the sum of its actual separately cached local discrepancies. -/
public theorem sub_original_le : Fraction.abs (read.total - maskedArea height normal ambient original) ≤
    read.allowance := by
  rw [read.original_eq]
  unfold total allowance
  rw [show ∀ a b c : Rational, (a + b) - (a + c) = b - c from fun a b c => by ring1]
  exact Rat.sum_sub_le AreaRetagRow.total AreaRetagRow.original AreaRetagRow.allowance read.rows
    (fun _ _ => le_rfl)

end AreaRetag

set_option genInjectivity false in
/-- The finite independent area read retains the original unresolved support or clock. -/
public inductive AreaRetagResult (spatial : Nat)
  | supportUnresolved (index : Fin bank.rows.length) (missing : index ∉ cycle.order)
  | clockUnresolved (index : Fin cycle.word.length) (failed : ¬ (saved.arcs.get index).clock?.isSome = true)
  | ready (observed : AreaRetag saved spatial)

/-- Evaluate the actual independent contact meshes only after original support and clock validation. -/
public def readAreaRetag (spatial : Nat) : AreaRetagResult saved spatial :=
  match saved.support with
  | .invalid index missing => .supportUnresolved index missing
  | .valid complete =>
    match Check.check (fun index : Fin cycle.word.length => (saved.arcs.get index).clock?.isSome = true) with
    | .invalid index failed => .clockUnresolved index failed
    | .valid clocks =>
      let rows := List.ofFn (fun index => areaRow saved spatial index (clocks index))
      .ready ⟨complete, clocks, rows, rfl⟩

end Purelib.Geometry.Surfaces.Implicit.Graph.ContactLoop.Filling
