module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Curvature.Observation.Boundary
public import Purelib.Geometry.Polygons.SignedArea.CoordinateFan
public import Purelib.Geometry.Rational.Box.Basic
public import Purelib.Geometry.Triangles.ClippedTriangle.Fan.Overlap.Prepared
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Fin
import Purelib.Data.List.OfFn.Basic
import Purelib.Geometry.Triangles.Radial
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Integration.Energy.AffineTriangle
import Purelib.Integration.Partition.Interval.Bisection
import Purelib.Integration.Partition.Interval.Dyadic
import Purelib.Integration.Partition.Length
import Purelib.Tactic.Ring

/-! # Radial image area of an original curvature cell

The actual tagged radial weight is already the signed plane area of the two
oriented triangles on its four radial corner images. This includes the
degenerate inner edge of a cell meeting zero radial scale.
-/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift.CurvatureObservation

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_cast sumFin_congr sumFin_product)
open Purelib.Data.Fin (divNat divNat_mkDivMod modNat modNat_mkDivMod)
open Purelib.Data.List.OfFn
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Polygons.SignedArea
open Purelib.Geometry.Triangles
open Purelib.Geometry.Triangles.ClippedTriangle.Fan (PreparedOverlaps)
open Purelib.Integration.Energy.AffineTriangle (coordinateTriangleArea)
open Purelib.Integration.Partition renaming Interval → Cell
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

variable {box : Space.Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {index : Fin prepared.flat.faceCount} {weights : Fin 3 → Rational}
  {seed : FaceLift prepared index weights} {spatialDepth extraDepth : Nat} {quarter : QuarterPeriod.Quadrature}

/-- The two ordered plane triangles on the original cell's four radial corner images. -/
public def radialCellTriangles (original : CurvatureObservation seed spatialDepth extraDepth quarter)
    (row column : Fin original.cells.length) : List CoordinateTriangle :=
  let scale := original.cells.get row
  let chord := original.cells.get column
  let first := Radial.map.eval ⟨scale.start, chord.start⟩
  let second := Radial.map.eval ⟨scale.finish, chord.start⟩
  let third := Radial.map.eval ⟨scale.finish, chord.finish⟩
  let fourth := Radial.map.eval ⟨scale.start, chord.finish⟩
  [CoordinateFan.triangle first second third, CoordinateFan.triangle first third fourth]

/-- The two exact radial triangles have the original weight at the original midpoint. -/
public theorem radialCellTriangles_area (original : CurvatureObservation seed spatialDepth extraDepth quarter)
    (row column : Fin original.cells.length) :
    CoordinateFan.areaSum (original.radialCellTriangles row column) = original.spatialWeight row column := by
  unfold radialCellTriangles
  rw [original.spatialWeight_eq, ((original.samples.get row).get column).parameter_eq, tag_eq]
  dsimp only [CoordinateFan.areaSum, CoordinateFan.triangle, CoordinateFan.coordinate, coordinateTriangleArea,
    Cell.signedLength]
  rw [Cell.midpoint_eq]
  simp only [-eq_self, -iff_self, Radial.eval, Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- The stored signed term is the plane area of its original radial cell times its original quarter reading. -/
public theorem term_eq_radialCellTriangles_area
    (original : CurvatureObservation seed spatialDepth extraDepth quarter) (row column : Fin original.cells.length) :
    ((original.samples.get row).get column).term =
      CoordinateFan.areaSum (original.radialCellTriangles row column) *
        ((original.samples.get row).get column).quarterRead :=
  (original.term_eq_spatialWeight row column).trans
    (congrArg (fun area => area * ((original.samples.get row).get column).quarterRead)
      (original.radialCellTriangles_area row column).symm)


/-- Each of the two original fan triangles lies in the fixed enclosing unit square at its vertices. -/
public theorem radialCellTriangles_in_unit (original : CurvatureObservation seed spatialDepth extraDepth quarter)
    (row column : Fin original.cells.length) (triangle : CoordinateTriangle)
    (member : triangle ∈ original.radialCellTriangles row column) :
    Box.unit.Contains triangle.first ∧ Box.unit.Contains triangle.second ∧ Box.unit.Contains triangle.third := by
  let scale := original.cells.get row
  let chord := original.cells.get column
  have scaleIn := Cell.dyadic_contained QuarterPeriod.span spatialDepth (interval := scale)
    (original.cells_eq ▸ List.getElem_mem row.isLt)
  have chordIn := Cell.dyadic_contained QuarterPeriod.span spatialDepth (interval := chord)
    (original.cells_eq ▸ List.getElem_mem column.isLt)
  have enclosed (s t : Rational) (hs : QuarterPeriod.span.Contains s) (ht : QuarterPeriod.span.Contains t) :
      Box.unit.Contains (CoordinateFan.coordinate (Radial.map.eval ⟨s, t⟩)) := by
    let image := Radial.map.eval ⟨s, t⟩
    have triangleIn := (Radial.contains_iff image).mp
      (Radial.contains ⟨s, t⟩ hs.1 hs.2 ht.1 ht.2)
    have first := Arithmetic.add_le_add_direct (le_refl image.x) triangleIn.2.1
    have last := Arithmetic.add_le_add_direct triangleIn.1 (le_refl image.y)
    rw [show image.x + 0 = image.x by ring1] at first
    rw [show (0 : Rational) + image.y = image.y by ring1] at last
    exact ⟨triangleIn.1, first.trans triangleIn.2.2, triangleIn.2.1, last.trans triangleIn.2.2⟩
  have first := enclosed scale.start chord.start scaleIn.1 chordIn.1
  have second := enclosed scale.finish chord.start scaleIn.2 chordIn.1
  have third := enclosed scale.finish chord.finish scaleIn.2 chordIn.2
  have fourth := enclosed scale.start chord.finish scaleIn.1 chordIn.2
  unfold radialCellTriangles at member
  dsimp only at member
  cases member with
  | head => exact ⟨first, second, third⟩
  | tail _ tail =>
    cases tail with
    | head => exact ⟨first, third, fourth⟩
    | tail _ empty => cases empty


/-- The exact original ordered grid indices as a row-major list of source slots. -/
public def radialSlots (original : CurvatureObservation seed spatialDepth extraDepth quarter) :
    List (Fin (original.cells.length * original.cells.length)) :=
  List.ofFn id

/-- The original radial fans clipped against all retained rectangles of the independent target grid. -/
public def radialClips (original : CurvatureObservation seed spatialDepth extraDepth quarter)
    (targetDepth : Nat) :
    PreparedOverlaps original.radialSlots (fun slot => original.radialCellTriangles (divNat slot) (modNat slot))
      Box.unit targetDepth :=
  PreparedOverlaps.build original.radialSlots _ Box.unit targetDepth

/-- Read the signed quarter value at the exact source cell indexed in row-major order. -/
private def slotQuarterRead (original : CurvatureObservation seed spatialDepth extraDepth quarter)
    (slot : Fin (original.cells.length * original.cells.length)) : Rational :=
  ((original.samples.get (divNat slot)).get (modNat slot)).quarterRead

/-- The original normalized reading is the exact signed clipped sum over the independent rectangular partition.

Each original dyadic radial cell keeps its signed auxiliary observation.
Clipping only splits its exact plane area across the actual target
rectangles, without choosing a new density tag.
-/
public theorem value_eq_radialClipFold (original : CurvatureObservation seed spatialDepth extraDepth quarter)
    (targetDepth : Nat) :
    original.value = sumFin ((original.radialClips targetDepth).weightedAtom
      (fun slot => ((original.samples.get (divNat (original.radialSlots.get slot))).get
        (modNat (original.radialSlots.get slot))).quarterRead)) / quarter.fullTurnDenominator := by
  let clips := original.radialClips targetDepth
  let density := original.slotQuarterRead
  change _ = sumFin (clips.weightedAtom (fun slot => density (original.radialSlots.get slot))) /
    quarter.fullTurnDenominator
  rw [clips.sum_weightedAtoms _ (fun slot =>
    original.radialCellTriangles_in_unit (divNat (original.radialSlots.get slot))
      (modNat (original.radialSlots.get slot)))]
  rw [original.value_eq_grid]
  apply congrArg (fun value : Rational => value / quarter.fullTurnDenominator)
  let reading := fun slot : Fin (original.cells.length * original.cells.length) =>
    original.spatialWeight (divNat slot) (modNat slot) * density slot
  have slots : original.radialSlots.length = original.cells.length * original.cells.length := Basic.length_ofFn
  have slot_read (slot : Fin original.radialSlots.length) :
      original.radialSlots.get slot = Fin.cast slots slot := by
    let originalSlot := Fin.cast slots slot
    change (List.ofFn id)[originalSlot.val]'slot.isLt = originalSlot
    exact Basic.getElem_ofFn id originalSlot slot.isLt
  calc
    _ = sumFin reading := by
      rw [original.sumGrid_eq, sumFin_product]
      apply sumFin_congr
      intro row
      apply sumFin_congr
      intro column
      dsimp only [reading, density, slotQuarterRead]
      rw [divNat_mkDivMod, modNat_mkDivMod]
    _ = sumFin (fun slot : Fin original.radialSlots.length => reading (Fin.cast slots slot)) :=
      (sumFin_cast slots reading).symm
    _ = _ := by
      apply sumFin_congr
      intro slot
      rw [slot_read slot, original.radialCellTriangles_area]

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift.CurvatureObservation
