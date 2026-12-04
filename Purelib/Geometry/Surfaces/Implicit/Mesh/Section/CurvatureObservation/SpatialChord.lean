module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.CurvatureObservation.SpatialProjective
public import Purelib.Geometry.Surfaces.Implicit.GaussMap.Area.Chord
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Algebra.FiniteSum.Fin.Rational
import Purelib.Algebra.FiniteSum.Rational.Order
public import Purelib.Data.Vector.Dependent
public import Purelib.Geometry.Rectangle.Partition.PreparedRectangleCuts
import Purelib.Geometry.Space.Tetrahedron.Fiber.Stability

/-! # Signed area of the actual whole-cell normal fan of a radial section -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift.CurvatureObservation

open GaussMap (chordDeterminant graphChord normalChordArea normalChordAllowance projectiveGraphJacobian
  abs_normalChordArea_sub_le originalNormal_eq)
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_mul_left sumFin_sub)
open Purelib.Algebra.FiniteSum.Fin.Rational (maximum le_maximum)
open Purelib.Algebra.FiniteSum.Rational.Order.IndexedBudget (sumFin_le)
open Purelib.Data.Fin (divNat)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction renaming abs → ratAbs
open Fraction.Order
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rectangle.Partition.PreparedRectangleCuts (corner)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Space.Tetrahedron (abs_sumFin_le)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

variable {ambient : Space.Box} {input : SectionInput ambient} {equation : Sparse Rational 3}
variable {prepared : Prepared input equation} {index : Fin prepared.flat.faceCount} {weights : Fin 3 → Rational}
variable {seed : FaceLift prepared index weights} {spatialDepth extraDepth : Nat} {quarter : QuarterPeriod.Quadrature}
variable {original : CurvatureObservation seed spatialDepth extraDepth quarter}
variable {row column : Fin original.cells.length}

/-- The actual original radial cell's four corners, ordered along its positively oriented perimeter. -/
@[expose] public def cornerParameter (cell : Box) (slot : Fin 4) : Point Rational :=
  let read := corner cell (slot.val == 1 || slot.val == 2) (2 ≤ slot.val)
  ⟨read.re, read.im⟩

/-- A retained corner uses both exact endpoints of its original closed cell. -/
public theorem cornerParameter_inside (cell : Box) (slot : Fin 4) :
    cell.Contains ⟨(cornerParameter cell slot).x, (cornerParameter cell slot).y⟩ := by
  unfold cornerParameter
  let xHigh := slot.val == 1 || slot.val == 2
  let yHigh : Bool := 2 ≤ slot.val
  change cell.Contains (corner cell xHigh yHigh)
  cases xHigh <;> cases yHigh
  · exact ⟨le_rfl, cell.x_valid, le_rfl, cell.y_valid⟩
  · exact ⟨le_rfl, cell.x_valid, cell.y_valid, le_rfl⟩
  · exact ⟨cell.x_valid, le_rfl, le_rfl, cell.y_valid⟩
  · exact ⟨cell.x_valid, le_rfl, cell.y_valid, le_rfl⟩

/-- Each perimeter corner queries the unchanged original radial lift. -/
@[expose] public def cornerLift (original : CurvatureObservation seed spatialDepth extraDepth quarter)
    (row column : Fin original.cells.length) (slot : Fin 4) :=
  let cell := original.parameterBox row column
  original.cellLift row column (cornerParameter cell slot) (cornerParameter_inside cell slot)

/-- The four materialized original crossing samples of a single original section cell. -/
public abbrev CornerCrossings (original : CurvatureObservation seed spatialDepth extraDepth quarter)
    (row column : Fin original.cells.length) (depth : Nat) :=
  DependentVector fun slot : Fin 4 => (original.cornerLift row column slot).CrossingSample depth

namespace CornerCrossings

variable {depth : Nat}

/-- A common recorded convex weight family gives the same dependent original sample. -/
private theorem crossingSample_heq_of_weights {first last : ConvexWeights}
    (same : first = last) (depth : Nat) :
    HEq ((seed.withWeights first).crossingSample depth) ((seed.withWeights last).crossingSample depth) := by
  cases same
  rfl

/-- The two scale-zero perimeter corners use the same exact original crossing fiber. -/
private theorem collapsedCornerSample (original : CurvatureObservation seed spatialDepth extraDepth quarter)
    (row column : Fin original.cells.length) (depth : Nat) (collapsed : (original.parameterBox row column).xLower = 0) :
    HEq ((original.cornerLift row column 0).crossingSample depth)
      ((original.cornerLift row column 3).crossingSample depth) := by
  let cell := original.parameterBox row column
  have first : (cornerParameter cell 0).x = 0 := collapsed
  have last : (cornerParameter cell 3).x = 0 := collapsed
  unfold cornerLift cellLift
  dsimp only
  apply crossingSample_heq_of_weights
  apply Subtype.ext
  exact radialWeights_eq_of_zero _ _ first last

/-- Moving a dependent sample across its type equality reads its original observation. -/
private theorem cast_eq_of_heq {firstType lastType : Type} {first : firstType} {last : lastType}
    (same : HEq first last) : cast (type_eq_of_heq same) first = last := by
  cases same
  rfl

/-- Read all original corners in order, sharing the crossing at a collapsed radial edge.

The edge at scale zero maps both endpoint parameters to the same
original triangle vertex. The fourth slot keeps that exact first
crossing with its own original dependent type.
-/
public def build (original : CurvatureObservation seed spatialDepth extraDepth quarter)
    (row column : Fin original.cells.length) (depth : Nat) : CornerCrossings original row column depth :=
  let first := (original.cornerLift row column 0).crossingSample depth
  let second := (original.cornerLift row column 1).crossingSample depth
  let third := (original.cornerLift row column 2).crossingSample depth
  let last := if collapsed : (original.parameterBox row column).xLower = 0 then
    cast (type_eq_of_heq (collapsedCornerSample original row column depth collapsed)) first
  else (original.cornerLift row column 3).crossingSample depth
  .cons first (.cons second (.cons third (.cons last .nil)))

/-- Each sample in the corner table is the same original reweighted crossing at its original perimeter slot. -/
public theorem build_get (original : CurvatureObservation seed spatialDepth extraDepth quarter)
    (row column : Fin original.cells.length) (depth : Nat) (slot : Fin 4) :
    (build original row column depth).get slot = (original.cornerLift row column slot).crossingSample depth := by
  have cases : ∀ slot : Fin 4, slot = 0 ∨ slot = 1 ∨ slot = 2 ∨ slot = 3 := by decide +kernel
  rcases cases slot with rfl | rfl | rfl | rfl
  · rfl
  · rfl
  · rfl
  · change (if collapsed : (original.parameterBox row column).xLower = 0 then
      cast (type_eq_of_heq (collapsedCornerSample original row column depth collapsed))
        ((original.cornerLift row column 0).crossingSample depth)
      else (original.cornerLift row column 3).crossingSample depth) = _
    by_cases collapsed : (original.parameterBox row column).xLower = 0
    · rw [dite_eq_left collapsed]
      exact cast_eq_of_heq (collapsedCornerSample original row column depth collapsed)
    · rw [dite_eq_right collapsed]

/-- The next actual perimeter occurrence, including the closing edge. -/
@[expose] public def next (slot : Fin 4) : Fin 4 :=
  Fin.ofNat 4 (slot.val + 1)

/-- The original center crossing is the stored quadrature sample of the same radial cell. -/
@[expose] public def anchorPoint (original : CurvatureObservation seed spatialDepth extraDepth quarter)
    (row column : Fin original.cells.length) : Fin 3 → Rational :=
  ((original.samples.get row).get column).crossing.point

/-- The directed doubled area in the physical transverse coordinates of the original lifted perimeter. -/
public def physicalArea (corners : CornerCrossings original row column depth) : Rational :=
  let center := anchorPoint original row column
  sumFin fun slot : Fin 4 => chordDeterminant (graphChord center (corners.get slot).point)
    (graphChord center (corners.get (next slot)).point)

/-- The physical fan is the exact signed sum at the original ordered perimeter occurrences. -/
public theorem physicalArea_eq (corners : CornerCrossings original row column depth) :
    let center := anchorPoint original row column
    corners.physicalArea = sumFin (fun slot : Fin 4 => chordDeterminant
      (graphChord center (corners.get slot).point) (graphChord center (corners.get (next slot)).point)) := (rfl)

/-- The directed doubled area of the corresponding original projected normal perimeter. -/
public def projectedArea (corners : CornerCrossings original row column depth) : Rational :=
  let center := anchorPoint original row column
  sumFin fun slot : Fin 4 => normalChordArea original.first center (corners.get slot).point
    (corners.get (next slot)).point

/-- Read the exact four original normal chord determinants in the projected area. -/
public theorem projectedArea_eq (corners : CornerCrossings original row column depth) :
    let center := anchorPoint original row column
    corners.projectedArea = sumFin (fun slot : Fin 4 =>
      normalChordArea original.first center (corners.get slot).point (corners.get (next slot)).point) := (rfl)

/-- The enclosing ambient magnitude bound comes from the original leaf. -/
public def ambientRadius (seed : FaceLift prepared index weights) : Rational :=
  maximum (fun axis => ((input.partition.leaves.get (divNat seed.cell)).axis axis).magnitude)

/-- The original leaf's ambient radius encloses the magnitude of each original axis. -/
public theorem axisMagnitude_le_ambientRadius (seed : FaceLift prepared index weights) (axis : Fin 3) :
    ((input.partition.leaves.get (divNat seed.cell)).axis axis).magnitude ≤ ambientRadius seed :=
  le_maximum (fun a => ((input.partition.leaves.get (divNat seed.cell)).axis a).magnitude) axis

/-- Add the four original quadratic chord allowances in the exact same area units. -/
public def allowance (corners : CornerCrossings original row column depth)
    (image : ProjectiveImage original row column) : Rational :=
  let center := anchorPoint original row column
  let centerResidual := ratAbs (equation.eval center)
  let radius := ambientRadius seed
  let diameter := coordinateMotion seed spatialDepth
  sumFin fun slot : Fin 4 =>
    let first := (corners.get slot).point
    let last := (corners.get (next slot)).point
    normalChordAllowance original.jet center first last radius diameter image.pivotFloor
      (ratAbs (equation.eval first) + centerResidual) (ratAbs (equation.eval last) + centerResidual)

/-- The actual nonlinear whole-cell projected chord area has a signed Jacobian comparison.

The two area readings use the same original perimeter occurrences and
the same original center crossing. Their difference is paid by the four
original graph Hessian estimates, including both endpoint residuals.
-/
public theorem abs_projectedArea_sub_jacobian_le (corners : CornerCrossings original row column depth)
    (image : ProjectiveImage original row column) (sameAxis : image.chart.axis = 2)
    (positive : 0 < image.pivotFloor) (early : spatialDepth ≤ extraDepth) (late : spatialDepth ≤ depth) :
    let center := anchorPoint original row column
    let jacobian := projectiveGraphJacobian (PolynomialJet.gradient original.first 2 center)
      (original.jet.hessian 2 center)
    ratAbs (corners.projectedArea - jacobian * corners.physicalArea) ≤ corners.allowance image := by
  let observation := (original.samples.get row).get column
  let center := anchorPoint original row column
  let gradient := PolynomialJet.gradient original.first 2 center
  let radius := ambientRadius seed
  let diameter := coordinateMotion seed spatialDepth
  let jacobian := projectiveGraphJacobian gradient (original.jet.hessian 2 center)
  let leaf := input.partition.leaves.get (divNat seed.cell)
  have centerInside : leaf.Contains center := by
    have ready := observation.crossing.in_leaf
    rw [observation.cell_eq] at ready
    exact ready
  have atCenter : image.pivotFloor ≤ ratAbs gradient.s := by
    have bound := image.pivotFloor_le_anchor
    rw [sameAxis, image.anchor_eq] at bound
    exact bound
  have gains (slot : Fin 4) :
      image.pivotFloor ≤ ratAbs (PolynomialJet.gradient original.first 2 (corners.get slot).point).s := by
    let cell := original.parameterBox row column
    have regular := (image.preservesPivot positive (cornerParameter_inside cell slot) (corners.get slot) late).1
    rw [sameAxis, originalNormal_eq] at regular
    rw [PolynomialJet.gradient_pivot]
    exact regular
  have motion (slot : Fin 4) (axis : Fin 3) :
      ratAbs ((corners.get slot).point axis - center axis) ≤ diameter :=
    original.cellLift_gap_le row column early (cornerParameter_inside _ slot) (corners.get slot) late axis
  unfold projectedArea physicalArea allowance
  change ratAbs (sumFin _ - jacobian * sumFin _) ≤ sumFin _
  rw [← sumFin_mul_left, ← sumFin_sub]
  refine (abs_sumFin_le _).trans (sumFin_le fun slot => ?_)
  let first := corners.get slot
  let last := corners.get (next slot)
  exact abs_normalChordArea_sub_le original.jet centerInside first.in_leaf last.in_leaf
    (fun axis => le_maximum (fun a => (leaf.axis a).magnitude) axis)
    (motion slot) (motion (next slot)) le_rfl le_rfl le_rfl positive atCenter (gains slot) (gains (next slot))

end CornerCrossings
end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift.CurvatureObservation
