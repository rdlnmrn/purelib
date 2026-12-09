module

public import Purelib.Curves.Superelliptic.Infinity.Radial
public import Purelib.Geometry.Gaussian.UnitCircle.Quarter
public import Purelib.Geometry.Rational.Affine
import Purelib.Polynomial.Geometry.Grid.FramedClearGrid.BoundaryCells
import Purelib.Polynomial.Geometry.Grid.Walks.Refinement.Paths
import Purelib.Topology.Chain.PathBoundary.Cyclic
import Purelib.Geometry.Rectangle.Partition.PreparedBoxBoundary.Walk
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Gaussian.Field
import Purelib.Tactic.Ring

/-! # The original reflected bottom prefix on the clockwise quarter chord -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.SourcePayments.Radial

open Purelib
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open Purelib.Data.Gaussian.Basic hiding point
open Purelib.Data.Gaussian.Components.Basic (point)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Gaussian.UnitCircle
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational
open Purelib.Geometry.Rectangle.Partition
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial.Geometry.Grid.FramedClearGrid
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes.Incidence
open BoundaryPreparation.FrameSources
open SourceOccurrences (ReciprocalReflection)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart} {initial requested : Nat}
  {payments : SourcePayments saved initial requested}

/-- The original normalizer is the lower-left corner of the same retained frame. -/
private theorem base_corner (radial : Radial payments) :
    radial.reflection.base = point saved.framed.bank.ambient.xLower saved.framed.bank.ambient.yLower := by
  let source := saved.occurrences.firstSource
  let occurrence := saved.occurrences.get source
  let anchor := point saved.framed.bank.ambient.xLower saved.framed.bank.ambient.yLower
  let index : Fin saved.sources.keys.length := Fin.cast saved.sources.positions_length source
  have path : PathEndpoints Prod.fst Prod.snd saved.sources.keys anchor anchor :=
    Eq.mpr (congrArg (fun keys => PathEndpoints Prod.fst Prod.snd keys anchor anchor) saved.sources.keys_walk)
      (saved.framed.exterior.refinedKeys_endpoints saved.meshes.refined.depth)
  have first := path.get_first index (show index.val = 0 from rfl)
  exact radial.reflection.base_eq.trans ((occurrence.point_eq 0).trans
    ((Affine.line_zero _ _).trans ((congrArg Prod.fst (saved.occurrences.key_eq source)).trans first)))

/-- Each original signed bottom key is directed right on the retained lower frame line. -/
private theorem bottom_key (index : Fin saved.sources.keys.length)
    (below : index.val < (2 ^ saved.meshes.refined.depth) * saved.framed.bank.grid.xIntervals.length) :
    let key := (saved.occurrences.get (ReciprocalReflection.sourceAt index)).key
    let lower := saved.framed.bank.ambient.yLower
    key.1.re < key.2.re ∧ key.1.im = lower ∧ key.2.im = lower := by
  let sources := saved.sources
  let occurrences := saved.occurrences
  let bank := saved.framed.bank
  let depth := saved.meshes.refined.depth
  let width := 2 ^ depth
  let source := ReciprocalReflection.sourceAt index
  let coordinate := sources.coordinate width rfl source
  let original := sources.entries[coordinate.1.val]'coordinate.1.isLt
  let key := (occurrences.get source).key
  let native := sources.nativeIndex width rfl coordinate.1 coordinate.2
  have ordinal : native.val = source.val :=
    congrArg (fun atSource : Fin sources.positions.length => atSource.val)
      (sources.sourceIndex_coordinate width rfl source)
  have nativeKey : key = sources.keys[native.val]'native.isLt :=
    (occurrences.key_eq source).trans (getElem_congr (Eq.refl sources.keys) ordinal.symm
      (source.isLt.trans_eq sources.positions_length))
  have keyRead := nativeKey.trans (sources.nativeIndex_key width rfl coordinate.1 coordinate.2)
  have included : key ∈ original.2.edges depth original.1.box :=
    Eq.mpr (congrArg (fun edge => edge ∈ original.2.edges depth original.1.box) keyRead)
      (List.getElem_mem _)
  have side : original.2 = .bottom := sources.coordinate_bottom_of_lt width rfl source below
  have member : original ∈ AmbientFrame.boundaryCells sources.endpoints.1 sources.endpoints.2.1
      sources.endpoints.2.2.1 sources.endpoints.2.2.2 :=
    Eq.mp (congrArg (fun entries => original ∈ entries) sources.entries_eq) (List.getElem_mem coordinate.1.isLt)
  have exterior := (AmbientFrame.mem_boundaryCells sources.endpoints.1 sources.endpoints.2.1
    sources.endpoints.2.2.1 sources.endpoints.2.2.2 original).mp member
  have lower : original.1.box.yLower = bank.ambient.yLower := by
    have edge := exterior.2
    rw [side] at edge
    exact edge
  have horizontal : key ∈ PreparedBoxBoundary.horizontalEdges depth
      original.1.box.xLower original.1.box.xUpper original.1.box.yLower := by
    rw [side] at included
    exact included
  have geometry := PreparedBoxBoundary.horizontalEdges_geometry depth _ _ _ original.1.box_proper.1 horizontal
  exact ⟨geometry.1, geometry.2.1.trans lower, geometry.2.2.trans lower⟩

/-- The actual signed bottom occurrence stays on the retained lower frame line. -/
private theorem bottom_im (index : Fin saved.sources.keys.length)
    (below : index.val < (2 ^ saved.meshes.refined.depth) * saved.framed.bank.grid.xIntervals.length)
    (time : Rational) :
    ((saved.occurrences.get (ReciprocalReflection.sourceAt index)).point time).im =
      saved.framed.bank.ambient.yLower := by
  let original := saved.occurrences.get (ReciprocalReflection.sourceAt index)
  let key := original.key
  let lower := saved.framed.bank.ambient.yLower
  have geometry := bottom_key index below
  have first : key.1.im = lower := geometry.2.1
  have last : key.2.im = lower := geometry.2.2
  have along : (Affine.line key.1 (key.2 - key.1) time).im = lower := by
    simp only [Affine.line, add_im, mul_im, sub_im, sub_re, Data.Gaussian.Cast.ofCoordinate_re,
      Data.Gaussian.Cast.ofCoordinate_im, first, last, -eq_self, -iff_self]
    ring1
  exact (congrArg Canonical.im (original.point_eq time)).trans along

/-- Conjugating a linear segment after multiplication preserves its affine clock. -/
private theorem reflect_line (first last multiplier : Canonical) (time : Rational) :
    conj (Affine.line first (last - first) time * multiplier) =
      Affine.line (conj (first * multiplier)) (conj (last * multiplier) - conj (first * multiplier)) time := by
  apply ext <;>
    simp only [Affine.line, conj, add_re, add_im, sub_re, sub_im, mul_re, mul_im,
      Data.Gaussian.Cast.ofCoordinate_re, Data.Gaussian.Cast.ofCoordinate_im, -eq_self, -iff_self] <;> ring1

/-- The normalized right corner is the actual terminal multiplier of the clockwise first quarter. -/
private theorem bottom_turn (radial : Radial payments) :
    conj (point saved.framed.bank.ambient.xUpper saved.framed.bank.ambient.yLower * radial.reflection.base⁻¹) =
      Quarter.unitCircuitMultiplier .fourth := by
  let bank := saved.framed.bank
  let base := radial.reflection.base
  let right := point bank.ambient.xUpper bank.ambient.yLower
  let turn := Quarter.unitCircuitMultiplier .fourth
  have rotate : right = conj turn * base := by
    have baseRead : base = point bank.ambient.xLower bank.ambient.yLower := radial.base_corner
    rw [baseRead]
    change point bank.ambient.xUpper bank.ambient.yLower =
      conj turn * point bank.ambient.xLower bank.ambient.yLower
    rw [bank.ambient_eq]
    apply ext <;> simp only [Box.symmetric, Quarter.unitCircuitMultiplier, turn, conj, mul_re, mul_im,
      Data.Gaussian.Components.Basic.point, -eq_self, -iff_self] <;> ring1
  have cancelled : right * base⁻¹ = conj turn :=
    (congrArg (· * base⁻¹) rotate).trans ((Data.Gaussian.Basic.mul_assoc (conj turn) base base⁻¹).trans
      ((congrArg (conj turn * ·) (Canonical.mul_inv_cancel base radial.reflection.base_nonzero)).trans
        (Data.Gaussian.Basic.mul_one (conj turn))))
  exact (congrArg conj cancelled).trans (conj_conj turn)

/-- Each actual reflected row in the native bottom prefix has its exact clockwise quarter clock.

The clock is the physical abscissa in the same retained frame width. The
native bound selects the original bottom block. The actual target-row
program, its original clock, and its retained normalizer give the
normalized reading on the chord from one to the fourth quarter start.
-/
public theorem target_bottomQuarter (radial : Radial payments) (index : Fin saved.sources.keys.length)
    (below : index.val < (2 ^ saved.meshes.refined.depth) * saved.framed.bank.grid.xIntervals.length)
    (time : Rational) (unit : 0 ≤ time ∧ time ≤ 1) :
    let ambient := saved.framed.bank.ambient
    let actual := (saved.occurrences.get (ReciprocalReflection.sourceAt index)).point time
    let clock := (actual.re - ambient.xLower) / (ambient.xUpper - ambient.xLower)
    0 ≤ clock ∧ clock ≤ 1 ∧
      (radial.perimeter.rows.get index).2.val.program time * radial.reflection.base =
        Affine.line 1 (Quarter.unitCircuitMultiplier .fourth - 1) clock := by
  let bank := saved.framed.bank
  let ambient := bank.ambient
  let source := ReciprocalReflection.sourceAt index
  let actual := (saved.occurrences.get source).point time
  let width := ambient.xUpper - ambient.xLower
  let clock := (actual.re - ambient.xLower) / width
  let base := radial.reflection.base
  let right := point ambient.xUpper ambient.yLower
  have inside := (saved.occurrences.point_boundary source unit).1
  have nonnegative : 0 ≤ actual.re - ambient.xLower := Arithmetic.sub_nonneg_direct inside.1
  have positive : 0 < width := Arithmetic.sub_pos_direct bank.ambient_proper.1
  have upper : actual.re - ambient.xLower ≤ width := Arithmetic.sub_le_sub_right_direct inside.2.1 _
  have clockUpper : clock ≤ 1 := (Field.div_le_iff_pos positive).mpr
    (upper.trans_eq (show width = 1 * width by ring1))
  have widthRead : clock * width = actual.re - ambient.xLower :=
    Data.Rat.Fraction.Field.div_mul_cancel_of_ne _ _ positive.ne'
  have geometry : actual = Affine.line base (right - base) clock := by
    have baseRead : base = point bank.ambient.xLower bank.ambient.yLower := radial.base_corner
    rw [baseRead]
    apply ext
    · change actual.re = (Affine.line (point ambient.xLower ambient.yLower)
        (right - point ambient.xLower ambient.yLower) clock).re
      have translated : ambient.xLower + clock * width = actual.re :=
        (congrArg (ambient.xLower + ·) widthRead).trans (by ring1)
      exact translated.symm.trans (by
        simp only [Affine.line, add_re, mul_re, sub_im, sub_re, Data.Gaussian.Cast.ofCoordinate_re,
          Data.Gaussian.Cast.ofCoordinate_im, right, Data.Gaussian.Components.Basic.point, width, -eq_self, -iff_self]
        ring1)
    · exact (bottom_im index below time).trans (by
        simp only [Affine.line, add_im, mul_im, sub_re, sub_im, Data.Gaussian.Cast.ofCoordinate_re,
          Data.Gaussian.Cast.ofCoordinate_im, right, Data.Gaussian.Components.Basic.point, -eq_self, -iff_self]
        ring1)
  have first : conj (base * base⁻¹) = 1 :=
    (congrArg conj (Canonical.mul_inv_cancel base radial.reflection.base_nonzero)).trans (by decide)
  have normalized := radial.perimeter.target_normalized index time
  exact ⟨Field.div_nonneg_direct nonnegative positive.le, clockUpper,
    normalized.trans ((congrArg (fun value => conj (value * base⁻¹)) geometry).trans
      ((reflect_line base right base⁻¹ clock).trans
        (congrArg₂ (fun left finish => Affine.line left (finish - left) clock) first radial.bottom_turn)))⟩

/-- The quarter clock increases with the original local parameter on every signed bottom occurrence. -/
public theorem bottomQuarter_clock_lt (index : Fin saved.sources.keys.length)
    (below : index.val < (2 ^ saved.meshes.refined.depth) * saved.framed.bank.grid.xIntervals.length)
    {first last : Rational} (ordered : first < last) :
    let ambient := saved.framed.bank.ambient
    let original := saved.occurrences.get (ReciprocalReflection.sourceAt index)
    let clock := fun time => ((original.point time).re - ambient.xLower) / (ambient.xUpper - ambient.xLower)
    clock first < clock last := by
  let bank := saved.framed.bank
  let ambient := bank.ambient
  let original := saved.occurrences.get (ReciprocalReflection.sourceAt index)
  let key := original.key
  let width := ambient.xUpper - ambient.xLower
  let numerator := fun time => (original.point time).re - ambient.xLower
  have read (time : Rational) : (original.point time).re = key.1.re + time * (key.2.re - key.1.re) :=
    (congrArg Canonical.re (original.point_eq time)).trans (by
      simp only [Affine.line, add_re, mul_re, sub_re, sub_im, Data.Gaussian.Cast.ofCoordinate_re,
        Data.Gaussian.Cast.ofCoordinate_im, -eq_self, -iff_self]
      ring1)
  have slope : 0 < key.2.re - key.1.re := Arithmetic.sub_pos_direct (bottom_key index below).1
  have linear := Arithmetic.add_lt_add_left_direct
    (Arithmetic.mul_lt_mul_of_pos_right_direct ordered slope) key.1.re
  have increasing := (read first).trans_lt (linear.trans_eq (read last).symm)
  have positive : 0 < width := Arithmetic.sub_pos_direct bank.ambient_proper.1
  exact (Field.div_lt_iff_pos positive).mpr
    ((Arithmetic.sub_lt_sub_right_direct increasing ambient.xLower).trans_eq
      (Data.Rat.Fraction.Field.div_mul_cancel_of_ne (numerator last) width positive.ne').symm)

/-- The last original bottom row reaches the fourth-quarter parameter at its actual signed target clock. -/
public theorem target_bottomRight (radial : Radial payments) (row : saved.sources.BottomRightRow)
    (width : Nat) (sameWidth : width = 2 ^ saved.meshes.refined.depth) :
    let index := Fin.cast saved.sources.positions_length (row.source width sameWidth)
    (radial.perimeter.rows.get index).2.val.program 1 * radial.reflection.base =
      Quarter.unitCircuitMultiplier .fourth := by
  let source := row.source width sameWidth
  let index := Fin.cast saved.sources.positions_length source
  let base := radial.reflection.base
  have sameSource : ReciprocalReflection.sourceAt index = source := Fin.ext rfl
  have target := (congrArg (fun atSource => (saved.occurrences.get atSource).point 1) sameSource).trans
    (saved.occurrences.bottomRight_point row width sameWidth)
  exact (radial.perimeter.target_normalized index 1).trans
    ((congrArg (fun value => conj (value * base⁻¹)) target).trans radial.bottom_turn)

end BoundaryGrid.SourcePayments.Radial
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
