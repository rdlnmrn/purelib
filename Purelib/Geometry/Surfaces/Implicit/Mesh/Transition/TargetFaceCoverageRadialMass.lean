module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Transition.TargetFace.Coverage.Radial
public import Purelib.Geometry.Triangles.BoxRefinement.Halfspaces.Area
import Purelib.Geometry.Triangles.BoxRefinement.Halfspaces.Area.Refinement
public import Purelib.Data.Fin.Check
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Fin

/-! # Owned signed mass and the original cached curvature over a complete radial grid -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.TargetFaceRows.Coverage

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr sumFin_ite_eq sumFin_mul_right sumFin_swap)
open Purelib.Data.Fin (Check divNat modNat divNat_mkDivMod modNat_mkDivMod)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Polygons.SignedArea
open Purelib.Geometry.Triangles.BoxRefinement (areaSum_flatten_ofFn)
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

/-- Build the original clips, read each signed area once, and materialize their original total. -/
public def build (saved : Coverage rows) (original : CurvatureObservation seed spatial extra quarter)
    (row column : Fin original.cells.length) : CellMass saved original row column :=
  let clips := saved.clipRadial original row column
  let read := fun atom => (clips.get atom).selectedArea
  let areas := DependentVector.ofFn read
  ⟨clips, areas, DependentVector.ofFn_get read, sumFin areas.get, rfl⟩

/-- The original mass assigned to the given original common child, in native signed area units. -/
public def ownerArea (cell : CellMass saved original row column) (owner : Fin count) : Rational :=
  sumFin fun atom => if owner = (saved.radialAtomOwner atom).val then cell.areas.get atom else 0

/-- The actual selected native faces of the original atoms assigned to this child. -/
public def ownerFaces (cell : CellMass saved original row column) (owner : Fin count) : List CoordinateTriangle :=
  let pieces := List.ofFn fun atom => if owner = (saved.radialAtomOwner atom).val then
    (cell.clips.get atom).selectedFaces else []
  pieces.flatten

/-- The stored native child's signed atom masses read exactly through those same selected triangles. -/
public theorem ownerFaces_area (cell : CellMass saved original row column) (owner : Fin count) :
    CoordinateFan.areaSum (cell.ownerFaces owner) = cell.ownerArea owner := by
  unfold ownerFaces ownerArea
  dsimp only
  rw [areaSum_flatten_ofFn]
  apply sumFin_congr
  intro atom
  by_cases same : owner = (saved.radialAtomOwner atom).val
  · rw [ite_eq_left same, ite_eq_left same, (cell.clips.get atom).selectedFaces_area, cell.area_eq atom]
  · rw [ite_eq_right same, ite_eq_right same]
    rfl

/-- Summing the original child assignments counts each actual clipped mass exactly once. -/
public theorem sum_ownerArea (cell : CellMass saved original row column) :
    sumFin cell.ownerArea = cell.total := by
  unfold ownerArea
  rw [sumFin_swap, cell.total_eq]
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
