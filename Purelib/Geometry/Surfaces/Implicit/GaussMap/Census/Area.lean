module

public import Purelib.Geometry.Surfaces.Implicit.GaussMap.Census.Continuation
public import Purelib.Geometry.Surfaces.Implicit.GaussMap.Area.Chord
public import Purelib.Geometry.Rational.Box.Content
import Purelib.Data.Fin.Cases
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Finite inverse chord areas on an original signed normal census -/

namespace Purelib.Geometry.Surfaces.Implicit.GaussMap.Census.Named

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Data.Rat.Bounds.Abs (abs_add_le_direct abs_sub_comm_direct)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Rational renaming Box → RayBox
open Purelib.Geometry.Rational.Box.Content (boxContent)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)

variable {equation : Sparse Rational 3} {ray : Point Rational} {box : Box}
variable {system : NormalEquations equation ray} {partition : box.Partition} {census : Named system partition}
variable {continued : Continuation census} {index : Fin partition.leaves.length}
variable {name : NamedPreimage system (partition.leaves.get index)} {same : census.leaf index = .inr name}

/-- The two positively ordered triangular halves of the exact displayed projective rectangle. -/
@[expose] public def cellTriangle (cell : RayBox) (upper : Bool) : Vector3 (Point Rational) :=
  match upper with
  | true => ⟨⟨cell.xUpper, cell.yUpper⟩, ⟨cell.xLower, cell.yUpper⟩, ⟨cell.xUpper, cell.yLower⟩⟩
  | false => ⟨⟨cell.xLower, cell.yLower⟩, ⟨cell.xUpper, cell.yLower⟩, ⟨cell.xLower, cell.yUpper⟩⟩

/-- All three exact target vertices belong to their original grid cell. -/
public theorem cellTriangle_inside (cell : RayBox) (upper : Bool) :
    let vertices := cellTriangle cell upper
    cell.Contains ⟨vertices.t.x, vertices.t.y⟩ ∧ cell.Contains ⟨vertices.r.x, vertices.r.y⟩ ∧
      cell.Contains ⟨vertices.s.x, vertices.s.y⟩ := by
  cases upper
  · exact ⟨⟨le_rfl, cell.x_valid, le_rfl, cell.y_valid⟩, ⟨cell.x_valid, le_rfl, le_rfl, cell.y_valid⟩,
      ⟨le_rfl, cell.x_valid, cell.y_valid, le_rfl⟩⟩
  · exact ⟨⟨cell.x_valid, le_rfl, cell.y_valid, le_rfl⟩, ⟨le_rfl, cell.x_valid, cell.y_valid, le_rfl⟩,
      ⟨cell.x_valid, le_rfl, le_rfl, cell.y_valid⟩⟩

/-- Differences are expressed in the graph slope convention, the negative of the projective normal coordinates. -/
@[expose] public def slopeChord (anchor last : Point Rational) : Point Rational :=
  ⟨anchor.x - last.x, anchor.y - last.y⟩

/-- The same two target vertices and their third vertex read exactly the doubled area of their half rectangle. -/
public theorem cellTriangle_area (cell : RayBox) (upper : Bool) :
    let q := cellTriangle cell upper
    chordDeterminant (slopeChord q.t q.r) (slopeChord q.t q.s) = boxContent cell := by
  cases upper <;>
    dsimp only [cellTriangle, slopeChord, chordDeterminant, boxContent, RayBox.widthX, RayBox.widthY] <;> ring1

/-- The original source chord projected to the two graph coordinates. -/
@[expose] public def horizontalChord (anchor last : Vector3 Rational) : Point Rational :=
  ⟨last.t - anchor.t, last.r - anchor.r⟩

set_option genInjectivity false in
/-- The three actual inverse readings of one original target half rectangle in one original named sheet.

The target box, triangle orientation, named owner and common request
remain fixed. Every cached position has its exact positive-depth
correction identity and pays the corresponding original residual request.
-/
public structure TriangleRead (continued : Continuation census) {index : Fin partition.leaves.length}
    {name : NamedPreimage system (partition.leaves.get index)} (same : census.leaf index = .inr name)
    (cell : RayBox) (upper : Bool) (request : Rational) where
  /-- The unchanged target grid cell is covered by the original common continuation. -/
  fits : cell.Refines continued.target
  /-- The actual ambient observations at the three target vertices. -/
  points : Vector3 {p : Vector3 Rational // (partition.leaves.get index).Contains (spatialCoordinate p)}
  /-- Each point is the original prescribed iterate or pays its original residual directly. -/
  payment :
    (points.t = continued.read (fits.contains (cellTriangle_inside cell upper).1) same request ∧
      points.r = continued.read (fits.contains (cellTriangle_inside cell upper).2.1) same request ∧
      points.s = continued.read (fits.contains (cellTriangle_inside cell upper).2.2) same request) ∨
    ((NormalEquations.build equation (cellTriangle cell upper).t).ResidualWithin points.t.val request ∧
      (NormalEquations.build equation (cellTriangle cell upper).r).ResidualWithin points.r.val request ∧
      (NormalEquations.build equation (cellTriangle cell upper).s).ResidualWithin points.s.val request)
  /-- Every cached point is an actual positive-depth correction for its own original target vertex. -/
  iterates :
    continued.IsPositiveIterate same (fits.contains (cellTriangle_inside cell upper).1) points.t ∧
    continued.IsPositiveIterate same (fits.contains (cellTriangle_inside cell upper).2.1) points.r ∧
    continued.IsPositiveIterate same (fits.contains (cellTriangle_inside cell upper).2.2) points.s

namespace TriangleRead

variable {cell : RayBox} {upper : Bool} {request : Rational}

/-- Materialize the actual three original inverse readings on an admitted target cell. -/
public def build (continued : Continuation census) (same : census.leaf index = .inr name) (cell : RayBox)
    (fits : cell.Refines continued.target) (upper : Bool) (request : Rational) :
    TriangleRead continued same cell upper request :=
  let inside := cellTriangle_inside cell upper
  let first := continued.read (fits.contains inside.1) same request
  let second := continued.read (fits.contains inside.2.1) same request
  let third := continued.read (fits.contains inside.2.2) same request
  ⟨fits, ⟨first, second, third⟩, Or.inl ⟨rfl, rfl, rfl⟩,
    ⟨continued.read_isPositiveIterate same (fits.contains inside.1) request,
      continued.read_isPositiveIterate same (fits.contains inside.2.1) request,
      continued.read_isPositiveIterate same (fits.contains inside.2.2) request⟩⟩

/-- The prescribed constructor reads exactly the three original sufficient-depth iterates. -/
public theorem build_points_eq (continued : Continuation census) (same : census.leaf index = .inr name)
    (cell : RayBox) (fits : cell.Refines continued.target) (upper : Bool) (request : Rational) :
    (build continued same cell fits upper request).points =
      ⟨continued.read (fits.contains (cellTriangle_inside cell upper).1) same request,
        continued.read (fits.contains (cellTriangle_inside cell upper).2.1) same request,
        continued.read (fits.contains (cellTriangle_inside cell upper).2.2) same request⟩ := (rfl)

/-- Each stored original point pays all three original equations for its own target vertex. -/
public theorem residuals (saved : TriangleRead continued same cell upper request) (positive : 0 < request) :
    let q := cellTriangle cell upper
    (NormalEquations.build equation q.t).ResidualWithin saved.points.t.val request ∧
    (NormalEquations.build equation q.r).ResidualWithin saved.points.r.val request ∧
    (NormalEquations.build equation q.s).ResidualWithin saved.points.s.val request := by
  match saved.payment with
  | .inr checked => exact checked
  | .inl ⟨anchor, first, last⟩ =>
    constructor
    · rw [anchor]
      exact continued.read_residual (saved.fits.contains (cellTriangle_inside cell upper).1) same positive
    constructor
    · rw [first]
      exact continued.read_residual (saved.fits.contains (cellTriangle_inside cell upper).2.1) same positive
    · rw [last]
      exact continued.read_residual (saved.fits.contains (cellTriangle_inside cell upper).2.2) same positive

/-- The largest of the three original ambient coordinate magnitudes of the retained leaf. -/
public def sourceRadius (_saved : TriangleRead continued same cell upper request) : Rational :=
  let source := partition.leaves.get index
  max (source.axis 0).magnitude (max (source.axis 1).magnitude (source.axis 2).magnitude)

/-- The original source radius bounds every ambient coordinate interval. -/
public theorem sourceRadius_ge (saved : TriangleRead continued same cell upper request) (axis : Fin 3) :
    ((partition.leaves.get index).axis axis).magnitude ≤ saved.sourceRadius := by
  rcases Purelib.Data.Fin.Cases.three axis with rfl | rfl | rfl
  · exact Basic.le_max_left _ _
  · exact (Basic.le_max_left _ _).trans (Basic.le_max_right _ _)
  · exact (Basic.le_max_right _ _).trans (Basic.le_max_right _ _)

private theorem abs_span {left right : Rational} (ordered : left ≤ right) :
    Fraction.abs (right - left) = right - left :=
  Purelib.Data.Rat.Bounds.Abs.abs_of_nonnegative (Arithmetic.sub_nonneg_direct ordered)

private theorem cellTriangle_distance (cell : RayBox) (upper : Bool) :
    let q := cellTriangle cell upper
    let width := max cell.widthX cell.widthY
    (Fraction.abs (q.r.x - q.t.x) ≤ width ∧ Fraction.abs (q.r.y - q.t.y) ≤ width) ∧
      (Fraction.abs (q.s.x - q.t.x) ≤ width ∧ Fraction.abs (q.s.y - q.t.y) ≤ width) := by
  let width := max cell.widthX cell.widthY
  have lower : 0 ≤ width := cell.widthX_nonneg.trans (Basic.le_max_left _ _)
  have zero (a : Rational) : Fraction.abs (a - a) ≤ width := by
    rw [show a - a = 0 by ring1, Purelib.Data.Rat.Bounds.Abs.abs_of_nonnegative (le_rfl : (0 : Rational) ≤ 0)]
    exact lower
  have x : Fraction.abs (cell.xUpper - cell.xLower) ≤ width :=
    (abs_span cell.x_valid).trans_le (Basic.le_max_left _ _)
  have y : Fraction.abs (cell.yUpper - cell.yLower) ≤ width :=
    (abs_span cell.y_valid).trans_le (Basic.le_max_right _ _)
  have reverseX := (abs_sub_comm_direct cell.xLower cell.xUpper).trans_le x
  have reverseY := (abs_sub_comm_direct cell.yLower cell.yUpper).trans_le y
  cases upper
  · exact ⟨⟨x, zero cell.yLower⟩, ⟨zero cell.xLower, y⟩⟩
  · exact ⟨⟨reverseX, zero cell.yUpper⟩, ⟨zero cell.xUpper, reverseY⟩⟩

/-- The original inverse stability pays the ambient lengths of both chords. -/
public def displacement (saved : TriangleRead continued same cell upper request) : Rational :=
  let localSheet := continued.sheet same
  let member := continued.sheet_contains same (saved.fits.contains (cellTriangle_inside cell upper).1)
  (localSheet.certify member).correctionMagnitude *
    (request + request + name.pivot.range.magnitude * max cell.widthX cell.widthY) / (1 - localSheet.rate)

/-- The two actual ambient vertex displacements obey the same explicit target-width bound. -/
public theorem displacement_le (saved : TriangleRead continued same cell upper request) (positive : 0 < request)
    (axis : Fin 3) :
    Fraction.abs (spatialCoordinate saved.points.r.val axis - spatialCoordinate saved.points.t.val axis) ≤
      saved.displacement ∧
    Fraction.abs (spatialCoordinate saved.points.s.val axis - spatialCoordinate saved.points.t.val axis) ≤
      saved.displacement := by
  let q := cellTriangle cell upper
  let localSheet := continued.sheet same
  let localMember := continued.sheet_contains same (saved.fits.contains (cellTriangle_inside cell upper).1)
  have measured := saved.residuals positive
  have widths := cellTriangle_distance cell upper
  have widthNonneg : 0 ≤ max cell.widthX cell.widthY := cell.widthX_nonneg.trans (Basic.le_max_left _ _)
  have transfer (target : Point Rational) {point : Vector3 Rational}
      (paid : (NormalEquations.build equation target).ResidualWithin point request) :
      (localSheet.equations target).ResidualWithin point request := by
    have rows := (localSheet.equations target).rows_eq (NormalEquations.build equation target)
    intro axis
    rw [rows]
    exact paid axis
  have common := transfer q.t measured.1
  exact ⟨localSheet.abs_sub_le_of_residuals localMember saved.points.t.property saved.points.r.property
      positive.le positive.le widthNonneg widths.1.1 widths.1.2 common (transfer q.r measured.2.1) axis,
    localSheet.abs_sub_le_of_residuals localMember saved.points.t.property saved.points.s.property
      positive.le positive.le widthNonneg widths.2.1 widths.2.2 common (transfer q.s measured.2.2) axis⟩

/-- The exact original cached gradient at the retained triangle anchor. -/
public def gradient (saved : TriangleRead continued same cell upper request) : Vector3 Rational :=
  PolynomialJet.gradient (continued.sheet same).derivatives 2 (spatialCoordinate saved.points.t.val)

/-- The anchor's gradient is the exact original derivative cache reading. -/
public theorem gradient_eq (saved : TriangleRead continued same cell upper request) :
    saved.gradient =
      PolynomialJet.gradient (continued.sheet same).derivatives 2 (spatialCoordinate saved.points.t.val) := (rfl)

/-- The two actual source chords determine the signed doubled horizontal triangle area. -/
public def doubledSourceArea (saved : TriangleRead continued same cell upper request) : Rational :=
  chordDeterminant (horizontalChord saved.points.t.val saved.points.r.val)
    (horizontalChord saved.points.t.val saved.points.s.val)

/-- Read the same two original horizontal chords of the cached ambient triangle. -/
public theorem doubledSourceArea_eq (saved : TriangleRead continued same cell upper request) :
    saved.doubledSourceArea = chordDeterminant
      (horizontalChord saved.points.t.val saved.points.r.val) (horizontalChord saved.points.t.val saved.points.s.val) :=
  (rfl)

/-- The original implicit graph Hessian at the retained anchor, using its exact second derivative cache. -/
public def graphHessian (saved : TriangleRead continued same cell upper request)
    (jet : PolynomialJet (continued.sheet same).derivatives) : Matrix Rational :=
  Graph.hessian saved.gradient.s (jet.hessian 2 (spatialCoordinate saved.points.t.val)) (Graph.slope saved.gradient)

/-- The two original graph Hessian predictions follow the retained horizontal chord displacements. -/
public def predictions (saved : TriangleRead continued same cell upper request)
    (jet : PolynomialJet (continued.sheet same).derivatives) : Point Rational × Point Rational :=
  let matrix := saved.graphHessian jet
  let first := horizontalChord saved.points.t.val saved.points.r.val
  let last := horizontalChord saved.points.t.val saved.points.s.val
  ⟨Graph.hessianPrediction matrix first.x first.y, Graph.hessianPrediction matrix last.x last.y⟩

/-- The ambient chord and level errors plus the two original ray errors pay either predicted target edge. -/
public def predictionAllowance (saved : TriangleRead continued same cell upper request)
    (jet : PolynomialJet (continued.sheet same).derivatives) : Point Rational :=
  let quotient := request / name.pivotSign.margin
  let slope := Graph.slopeSampleBudget jet 2 (spatialCoordinate saved.points.t.val)
    saved.sourceRadius saved.displacement name.pivotSign.margin (request + request)
  ⟨slope.x + quotient + quotient, slope.y + quotient + quotient⟩

/-- The error bound for comparing the original triangle's Jacobian area with its exact target area. -/
public def areaAllowance (saved : TriangleRead continued same cell upper request)
    (jet : PolynomialJet (continued.sheet same).derivatives) : Rational :=
  let q := cellTriangle cell upper
  let predicted := saved.predictions jet
  let error := saved.predictionAllowance jet
  chordDeterminantAllowance (slopeChord q.t q.r) (slopeChord q.t q.s) predicted.1 predicted.2 error error

private theorem pivot_eq (point : Vector3 Rational) :
    (PolynomialJet.gradient (continued.sheet same).derivatives 2 (spatialCoordinate point)).s =
      system.pivot.eval (spatialCoordinate point) := by
  rw [PolynomialJet.gradient_pivot, system.pivot_eq]

/-- The retained anchor gradient lies in the original strict projective chart. -/
public theorem gradient_regular (saved : TriangleRead continued same cell upper request) : saved.gradient.s ≠ 0 := by
  unfold gradient
  rw [pivot_eq (same := same)]
  exact name.pivotSign.ne_zero (name.pivot.contains saved.points.t.property)

private theorem abs_querySlopeError {q0 q1 a0 a1 prediction residual error : Rational}
    (initial : Fraction.abs (a0 - q0) ≤ residual) (last : Fraction.abs (a1 - q1) ≤ residual)
    (slope : Fraction.abs (-a1 - -a0 - prediction) ≤ error) :
    Fraction.abs (q0 - q1 - prediction) ≤ error + residual + residual := by
  rw [show q0 - q1 - prediction = (-a1 - -a0 - prediction) + -(a0 - q0) + (a1 - q1) by ring1]
  apply (abs_add_le_direct _ _).trans
  apply Arithmetic.add_le_add_direct _ last
  apply (abs_add_le_direct _ _).trans
  rw [Purelib.Data.Rat.Bounds.Abs.abs_neg_direct]
  exact Arithmetic.add_le_add_direct slope initial

private theorem abs_projectiveSlopeError {q0 q1 a0 a1 s0 s1 prediction residual error : Rational}
    (initial : Fraction.abs (a0 - q0) ≤ residual) (last : Fraction.abs (a1 - q1) ≤ residual)
    (firstSlope : s0 = -a0) (lastSlope : s1 = -a1)
    (paid : Fraction.abs (s1 - s0 - prediction) ≤ error) :
    Fraction.abs (q0 - q1 - prediction) ≤ error + residual + residual :=
  abs_querySlopeError initial last (by rw [← firstSlope, ← lastSlope]; exact paid)

private theorem quotientResidual (target : Point Rational)
    {point : Vector3 Rational} (inside : (partition.leaves.get index).Contains (spatialCoordinate point))
    (residual : (NormalEquations.build equation target).ResidualWithin point request) :
    let actual := projectiveCoordinates (PolynomialJet.gradient (continued.sheet same).derivatives 2
      (spatialCoordinate point))
    Fraction.abs (equation.eval (spatialCoordinate point)) ≤ request ∧
      Fraction.abs (actual.x - target.x) ≤ request / name.pivotSign.margin ∧
      Fraction.abs (actual.y - target.y) ≤ request / name.pivotSign.margin := by
  let localSheet := continued.sheet same
  have rows := (localSheet.equations target).rows_eq (NormalEquations.build equation target)
  have transfer : (localSheet.equations target).ResidualWithin point request := by
    intro axis
    rw [rows]
    exact residual axis
  dsimp only
  rw [projectiveCoordinates_eq]
  exact localSheet.normalResidual_le target inside transfer

/-- The actual projected anchor retains the two original normal ratio error bounds. -/
public theorem projectiveAnchor_sub_le (saved : TriangleRead continued same cell upper request)
    (positive : 0 < request) :
    let actual := projectiveCoordinates saved.gradient
    let target := (cellTriangle cell upper).t
    Fraction.abs (actual.x - target.x) ≤ request / name.pivotSign.margin ∧
      Fraction.abs (actual.y - target.y) ≤ request / name.pivotSign.margin := by
  rw [saved.gradient_eq]
  exact (quotientResidual (continued := continued) (same := same) (cellTriangle cell upper).t
    saved.points.t.property (saved.residuals positive).1).2

/-- The original Hessian predictions control both actual finite target chord displacements. -/
public theorem predictions_le (saved : TriangleRead continued same cell upper request)
    (jet : PolynomialJet (continued.sheet same).derivatives) (positive : 0 < request) :
    let q := cellTriangle cell upper
    let first := slopeChord q.t q.r
    let last := slopeChord q.t q.s
    let predicted := saved.predictions jet
    let error := saved.predictionAllowance jet
    (Fraction.abs (first.x - predicted.1.x) ≤ error.x ∧ Fraction.abs (first.y - predicted.1.y) ≤ error.y) ∧
      (Fraction.abs (last.x - predicted.2.x) ≤ error.x ∧ Fraction.abs (last.y - predicted.2.y) ≤ error.y) := by
  let q := cellTriangle cell upper
  let point := saved.points.t
  let p := saved.points.r
  let r := saved.points.s
  let difference := saved.displacement_le positive
  have residual := saved.residuals positive
  have atPoint := quotientResidual (continued := continued) (same := same) q.t point.property residual.1
  have atFirst := quotientResidual (continued := continued) (same := same) q.r p.property residual.2.1
  have atLast := quotientResidual (continued := continued) (same := same) q.s r.property residual.2.2
  have floor {sample : Vector3 Rational} (inside : (partition.leaves.get index).Contains (spatialCoordinate sample)) :
      name.pivotSign.margin ≤ Fraction.abs
        (PolynomialJet.gradient (continued.sheet same).derivatives 2 (spatialCoordinate sample)).s := by
    rw [pivot_eq (same := same)]
    exact name.pivotSign.margin_le_abs (name.pivot.contains inside)
  have firstPaid := Graph.abs_slopeSampleError_le_of_pivots jet 2 point.property p.property saved.sourceRadius_ge
    (fun axis => (difference axis).1) atPoint.1 atFirst.1 name.pivotSign.margin_pos (floor point.property)
    (floor p.property)
  have lastPaid := Graph.abs_slopeSampleError_le_of_pivots jet 2 point.property r.property saved.sourceRadius_ge
    (fun axis => (difference axis).2) atPoint.1 atLast.1 name.pivotSign.margin_pos (floor point.property)
    (floor r.property)
  dsimp only [Graph.slopeSampleError] at firstPaid lastPaid
  have slopeP := slope_eq_neg_projective (PolynomialJet.gradient (continued.sheet same).derivatives 2
    (spatialCoordinate point.val))
  have slopeFirst := slope_eq_neg_projective (PolynomialJet.gradient (continued.sheet same).derivatives 2
    (spatialCoordinate p.val))
  have slopeLast := slope_eq_neg_projective (PolynomialJet.gradient (continued.sheet same).derivatives 2
    (spatialCoordinate r.val))
  have firstX := abs_projectiveSlopeError atPoint.2.1 atFirst.2.1 (congrArg Point.x slopeP)
    (congrArg Point.x slopeFirst) firstPaid.1
  have firstY := abs_projectiveSlopeError atPoint.2.2 atFirst.2.2 (congrArg Point.y slopeP)
    (congrArg Point.y slopeFirst) firstPaid.2
  have lastX := abs_projectiveSlopeError atPoint.2.1 atLast.2.1 (congrArg Point.x slopeP)
    (congrArg Point.x slopeLast) lastPaid.1
  have lastY := abs_projectiveSlopeError atPoint.2.2 atLast.2.2 (congrArg Point.y slopeP)
    (congrArg Point.y slopeLast) lastPaid.2
  exact ⟨⟨firstX, firstY⟩, ⟨lastX, lastY⟩⟩

/-- The original project's signed Jacobian sends the actual inverse chord area to its exact target grid area. -/
public theorem abs_jacobian_area_sub_le (saved : TriangleRead continued same cell upper request)
    (jet : PolynomialJet (continued.sheet same).derivatives) (positive : 0 < request) :
    Fraction.abs (projectiveGraphJacobian saved.gradient (jet.hessian 2 (spatialCoordinate saved.points.t.val)) *
      saved.doubledSourceArea - boxContent cell) ≤ saved.areaAllowance jet := by
  let q := cellTriangle cell upper
  let a := horizontalChord saved.points.t.val saved.points.r.val
  let b := horizontalChord saved.points.t.val saved.points.s.val
  let matrix := saved.graphHessian jet
  have paid := saved.predictions_le jet positive
  have area := abs_chordDeterminant_sub_le paid.1.1 paid.1.2 paid.2.1 paid.2.2
  change Fraction.abs (chordDeterminant (slopeChord q.t q.r) (slopeChord q.t q.s) -
    chordDeterminant (Graph.hessianPrediction matrix a.x a.y) (Graph.hessianPrediction matrix b.x b.y)) ≤
      saved.areaAllowance jet at area
  rw [cellTriangle_area, chordDeterminant_hessianPrediction, abs_sub_comm_direct] at area
  rw [projectiveGraphJacobian_eq_hessian _ _ saved.gradient_regular]
  exact area

end TriangleRead

end Purelib.Geometry.Surfaces.Implicit.GaussMap.Census.Named
