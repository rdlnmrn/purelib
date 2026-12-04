module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.CurvatureObservation.SpatialChordInverse
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Geometry.Polygons.SignedArea.Fan
import Purelib.Integration.Partition.Interval.Chain
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Tactic.Ring

/-! # Exact edge cancellation between neighboring retained source fans -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift.CurvatureObservation.CornerCrossings

open GaussMap (NormalEquations NamedPreimage chordDeterminant normalChord normalChordArea projectiveCoordinates
  slope_eq_neg_projective)
open GaussMap.Census (Named)
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr sumFin_succ)
open Purelib.Data.Fin (divNat)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Polygons.SignedArea
open Purelib.Geometry.Triangles.SignedArea (triangleDoubleSignedArea)
open Purelib.Integration.Partition renaming Interval → Cell
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

variable {ambient : Space.Box} {input : SectionInput ambient} {equation : Sparse Rational 3}
variable {prepared : Prepared input equation} {index : Fin prepared.flat.faceCount} {weights : Fin 3 → Rational}
variable {seed : FaceLift prepared index weights} {spatialDepth extraDepth : Nat} {quarter : QuarterPeriod.Quadrature}
variable {original : CurvatureObservation seed spatialDepth extraDepth quarter}
variable {row column : Fin original.cells.length} {depth : Nat}

/-- The exact original inverse query ray also reads directly from the original crossing coordinates. -/
public theorem ray_eq_crossing (corners : CornerCrossings original row column depth) (slot : Fin 4) :
    corners.ray slot = projectiveCoordinates (PolynomialJet.gradient original.first 2 (corners.get slot).point) := by
  rw [ray, PolynomialJet.gradient_original, PolynomialJet.gradient_original]
  apply congrArg projectiveCoordinates
  apply Vector3.ext
  · exact (equation.coordinateDerivative 0).eval_congr _ _ (corners.point_coordinate slot)
  · exact (equation.coordinateDerivative 1).eval_congr _ _ (corners.point_coordinate slot)
  · exact (equation.coordinateDerivative 2).eval_congr _ _ (corners.point_coordinate slot)

/-- Read the same ordered source perimeter as its exact original projective edge contribution. -/
@[expose] public def projectedEdge (corners : CornerCrossings original row column depth) (slot : Fin 4) : Rational :=
  chordDeterminant (corners.ray slot) (corners.ray (next slot))

/-- The physical fan's translated chord determinants give the same cyclic shoelace area. -/
private theorem fan_eq_edges (center : Point Rational) (perimeter : Fin 4 → Point Rational) :
    sumFin (fun slot : Fin 4 =>
      let p := perimeter slot
      let q := perimeter (next slot)
      chordDeterminant ⟨center.x - p.x, center.y - p.y⟩ ⟨center.x - q.x, center.y - q.y⟩) =
    sumFin (fun slot : Fin 4 => chordDeterminant (perimeter slot) (perimeter (next slot))) := by
  let vertices := [perimeter 0, perimeter 1, perimeter 2, perimeter 3]
  calc
    _ = Fan.fanDoubleSignedArea center vertices := by
      repeat rw [sumFin_succ]
      dsimp only [vertices, Fan.fanDoubleSignedArea, Fan.fanDoubleSignedAreaAux, triangleDoubleSignedArea]
      change
        chordDeterminant ⟨center.x - (perimeter 0).x, center.y - (perimeter 0).y⟩
          ⟨center.x - (perimeter 1).x, center.y - (perimeter 1).y⟩ +
        (chordDeterminant ⟨center.x - (perimeter 1).x, center.y - (perimeter 1).y⟩
          ⟨center.x - (perimeter 2).x, center.y - (perimeter 2).y⟩ +
        (chordDeterminant ⟨center.x - (perimeter 2).x, center.y - (perimeter 2).y⟩
          ⟨center.x - (perimeter 3).x, center.y - (perimeter 3).y⟩ +
        (chordDeterminant ⟨center.x - (perimeter 3).x, center.y - (perimeter 3).y⟩
          ⟨center.x - (perimeter 0).x, center.y - (perimeter 0).y⟩ + 0))) = _
      dsimp only [chordDeterminant, Point.Determinant.positionDeterminant]
      ring1
    _ = Basic.polygonDoubleSignedArea vertices := Fan.fan_double_signed_area center vertices
    _ = _ := by
      repeat rw [sumFin_succ]
      dsimp only [vertices, Basic.polygonDoubleSignedArea, Basic.polygonDoubleSignedAreaAux,
        Point.Determinant.positionDeterminant]
      change _ = chordDeterminant (perimeter 0) (perimeter 1) +
        (chordDeterminant (perimeter 1) (perimeter 2) +
        (chordDeterminant (perimeter 2) (perimeter 3) +
        (chordDeterminant (perimeter 3) (perimeter 0) + 0)))
      dsimp only [chordDeterminant]
      ring1

/-- The original projected fan has the exact directed boundary sum independent of its original center. -/
public theorem projectedArea_eq_edgeSum (corners : CornerCrossings original row column depth) :
    corners.projectedArea = sumFin corners.projectedEdge := by
  let projected := projectiveCoordinates (PolynomialJet.gradient original.first 2 (anchorPoint original row column))
  have reading (slot : Fin 4) :
      normalChord original.first (anchorPoint original row column) (corners.get slot).point =
        ⟨projected.x - (corners.ray slot).x, projected.y - (corners.ray slot).y⟩ := by
    dsimp only [normalChord]
    rw [slope_eq_neg_projective, slope_eq_neg_projective, corners.ray_eq_crossing slot]
    apply Point.ext <;> dsimp only [projected] <;> ring1
  rw [corners.projectedArea_eq]
  calc
    _ = sumFin (fun slot : Fin 4 =>
      let p := corners.ray slot
      let q := corners.ray (next slot)
      chordDeterminant ⟨projected.x - p.x, projected.y - p.y⟩ ⟨projected.x - q.x, projected.y - q.y⟩) := by
      apply sumFin_congr
      intro slot
      dsimp only [normalChordArea]
      rw [reading slot, reading (next slot)]
    _ = _ := fan_eq_edges projected corners.ray

/-- Original reweighting at the same parameter ignores only the proof of membership in a particular cell. -/
private theorem sameQuery_coordinate
    {rowFirst colFirst rowLast colLast : Fin original.cells.length} {first last : Point Rational}
    (insideFirst : (original.parameterBox rowFirst colFirst).Contains ⟨first.x, first.y⟩)
    (insideLast : (original.parameterBox rowLast colLast).Contains ⟨last.x, last.y⟩)
    (same : first = last) (depth : Nat) (axis : Fin 3) :
    ((original.cellLift rowFirst colFirst first insideFirst).crossingSample depth).point axis =
      ((original.cellLift rowLast colLast last insideLast).crossingSample depth).point axis := by
  cases same
  rfl

/-- Two exact original corner addresses with the same parameter reuse the same original rational ray. -/
public theorem build_ray_eq_of_parameter_eq
    (rowFirst colFirst rowLast colLast : Fin original.cells.length) (left right : Fin 4)
    (same : cornerParameter (original.parameterBox rowFirst colFirst) left =
      cornerParameter (original.parameterBox rowLast colLast) right) (depth : Nat) :
    (build original rowFirst colFirst depth).ray left = (build original rowLast colLast depth).ray right := by
  rw [ray_eq_crossing, ray_eq_crossing, build_get, build_get,
    PolynomialJet.gradient_original, PolynomialJet.gradient_original]
  apply congrArg projectiveCoordinates
  have agreed := sameQuery_coordinate (original := original) (cornerParameter_inside _ _) (cornerParameter_inside _ _)
    same depth
  exact Vector3.ext ((equation.coordinateDerivative 0).eval_congr _ _ agreed)
    ((equation.coordinateDerivative 1).eval_congr _ _ agreed) ((equation.coordinateDerivative 2).eval_congr _ _ agreed)

private theorem consecutive (original : CurvatureObservation seed spatialDepth extraDepth quarter)
    (axis : Fin original.cells.length) (adjacent : axis.val + 1 < original.cells.length) :
    (original.cells.get axis).finish = (original.cells.get ⟨axis.val + 1, adjacent⟩).start := by
  have chain : Cell.Chain 0 1 original.cells :=
    original.cells_eq.symm ▸ Cell.dyadic_chain QuarterPeriod.span spatialDepth
  exact chain.adjacent axis.val adjacent

/-- The adjacent original projected edges have the same endpoints in opposite directions. -/
public theorem horizontal_projectedRays_reverse (original : CurvatureObservation seed spatialDepth extraDepth quarter)
    (row column : Fin original.cells.length) (adjacent : row.val + 1 < original.cells.length) (depth : Nat) :
    let nextRow : Fin original.cells.length := ⟨row.val + 1, adjacent⟩
    (build original row column depth).ray 1 = (build original nextRow column depth).ray 0 ∧
      (build original row column depth).ray 2 = (build original nextRow column depth).ray 3 := by
  let nextRow : Fin original.cells.length := ⟨row.val + 1, adjacent⟩
  let left := original.parameterBox row column
  let right := original.parameterBox nextRow column
  have leftEnds := original.parameterBox_endpoints row column
  have rightEnds := original.parameterBox_endpoints nextRow column
  have boundary : left.xUpper = right.xLower :=
    leftEnds.2.1.trans ((consecutive original row adjacent).trans rightEnds.1.symm)
  have below : cornerParameter left 1 = cornerParameter right 0 := by
    apply Point.ext
    · exact boundary
    · exact leftEnds.2.2.1.trans rightEnds.2.2.1.symm
  have above : cornerParameter left 2 = cornerParameter right 3 := by
    apply Point.ext
    · exact boundary
    · exact leftEnds.2.2.2.trans rightEnds.2.2.2.symm
  exact ⟨build_ray_eq_of_parameter_eq row column nextRow column 1 0 below depth,
    build_ray_eq_of_parameter_eq row column nextRow column 2 3 above depth⟩

/-- The right edge of the first original radial cell and the left edge of its neighbor cancel exactly. -/
public theorem horizontal_projectedEdges_cancel (original : CurvatureObservation seed spatialDepth extraDepth quarter)
    (row column : Fin original.cells.length) (adjacent : row.val + 1 < original.cells.length) (depth : Nat) :
    let nextRow : Fin original.cells.length := ⟨row.val + 1, adjacent⟩
    (build original row column depth).projectedEdge 1 + (build original nextRow column depth).projectedEdge 3 = 0 := by
  obtain ⟨first, last⟩ := horizontal_projectedRays_reverse original row column adjacent depth
  change chordDeterminant ((build original row column depth).ray 1) ((build original row column depth).ray 2) +
    chordDeterminant ((build original ⟨row.val + 1, adjacent⟩ column depth).ray 3)
      ((build original ⟨row.val + 1, adjacent⟩ column depth).ray 0) = 0
  rw [first, last]
  dsimp only [chordDeterminant]
  ring1

/-- The adjacent original projected edges have the same endpoints in opposite directions. -/
public theorem vertical_projectedRays_reverse (original : CurvatureObservation seed spatialDepth extraDepth quarter)
    (row column : Fin original.cells.length) (adjacent : column.val + 1 < original.cells.length) (depth : Nat) :
    let nextColumn : Fin original.cells.length := ⟨column.val + 1, adjacent⟩
    (build original row column depth).ray 2 = (build original row nextColumn depth).ray 1 ∧
      (build original row column depth).ray 3 = (build original row nextColumn depth).ray 0 := by
  let nextColumn : Fin original.cells.length := ⟨column.val + 1, adjacent⟩
  let bottom := original.parameterBox row column
  let top := original.parameterBox row nextColumn
  have bottomEnds := original.parameterBox_endpoints row column
  have topEnds := original.parameterBox_endpoints row nextColumn
  have boundary : bottom.yUpper = top.yLower :=
    bottomEnds.2.2.2.trans ((consecutive original column adjacent).trans topEnds.2.2.1.symm)
  have right : cornerParameter bottom 2 = cornerParameter top 1 := by
    apply Point.ext
    · exact bottomEnds.2.1.trans topEnds.2.1.symm
    · exact boundary
  have left : cornerParameter bottom 3 = cornerParameter top 0 := by
    apply Point.ext
    · exact bottomEnds.1.trans topEnds.1.symm
    · exact boundary
  exact ⟨build_ray_eq_of_parameter_eq row column row nextColumn 2 1 right depth,
    build_ray_eq_of_parameter_eq row column row nextColumn 3 0 left depth⟩

/-- The top edge of the first original radial cell and the bottom edge of its neighbor cancel exactly. -/
public theorem vertical_projectedEdges_cancel (original : CurvatureObservation seed spatialDepth extraDepth quarter)
    (row column : Fin original.cells.length) (adjacent : column.val + 1 < original.cells.length) (depth : Nat) :
    let nextColumn : Fin original.cells.length := ⟨column.val + 1, adjacent⟩
    (build original row column depth).projectedEdge 2 + (build original row nextColumn depth).projectedEdge 0 = 0 := by
  obtain ⟨first, last⟩ := vertical_projectedRays_reverse original row column adjacent depth
  change chordDeterminant ((build original row column depth).ray 2) ((build original row column depth).ray 3) +
    chordDeterminant ((build original row ⟨column.val + 1, adjacent⟩ depth).ray 0)
      ((build original row ⟨column.val + 1, adjacent⟩ depth).ray 1) = 0
  rw [first, last]
  dsimp only [chordDeterminant]
  ring1

variable {base : Point Rational} {system : NormalEquations equation base}
variable {census : Named system input.partition} {continued : Named.Continuation census}
variable {name : NamedPreimage system (input.partition.leaves.get (divNat seed.cell))}
variable {same : census.leaf (divNat seed.cell) = .inr name}

/-- The same original projected corner reads the same cached inverse on the same original continuation.

This compares two retained corner banks with independent target
containment proofs. The exact original queried ray, continuation, name
and requested residual determine the readback.
-/
public theorem InverseCorners.point_eq_of_ray_eq
    {firstRow firstCol lastRow lastCol : Fin original.cells.length} {firstDepth lastDepth : Nat}
    {first : CornerCrossings original firstRow firstCol firstDepth}
    {last : CornerCrossings original lastRow lastCol lastDepth} {request : Rational}
    (left : InverseCorners first continued same request) (right : InverseCorners last continued same request)
    (start finish : Fin 4) (agrees : first.ray start = last.ray finish) :
    left.points.get start = right.points.get finish := by
  have read {first last : Point Rational}
      (insideFirst : continued.target.Contains ⟨first.x, first.y⟩)
      (insideLast : continued.target.Contains ⟨last.x, last.y⟩) (agrees : first = last) :
      continued.read insideFirst same request = continued.read insideLast same request := by
    cases agrees
    rfl
  rw [left.points_eq, right.points_eq]
  exact read (left.covered start) (right.covered finish) agrees

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift.CurvatureObservation.CornerCrossings
