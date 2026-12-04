module

public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Loop.TangentFrame
public import Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid
-- The clearing reads the existing physical chord, tangent and matrix at their original tags.
import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Connection.AngularFrameDirection
import Purelib.Geometry.Surfaces.Implicit.Graph.Polynomial
import Purelib.Geometry.Plane.Metric.Connection.Geodesic.Period
import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Rational.Box.Gaussian.Corners
import Purelib.Geometry.Rational.Box.Segment
public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip
import Purelib.Geometry.Rational.Plane.Turn.Lifted
import Purelib.Geometry.Rational.Plane.Turn.Path.CoordinateBound
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
import Purelib.Data.Vector.Basic
import Purelib.Data.Vector.Dependent
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Polynomial.Multivariate.Rational.Bounds
import Purelib.Polynomial.Multivariate.Rational.Enclosure
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Positively cleared winding polygons on the original contact frame interpolation -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph

open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Gaussian
open Basic (Canonical)
open Purelib.Data.Rat
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point.Vector
open Purelib.Geometry.Plane.Metric (Connection Field Gram)
open Purelib.Geometry.Plane.Metric.Connection.Geodesic (calibratedDensity calibratedDensity_readings)
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Box.Gaussian
open Purelib.Geometry.Rational.Plane.Turn (Lifted)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged
open Mesh
open Purelib.Geometry.Rational.Plane.Turn.Path (CoordinateBound Cover coordinate value)
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison Reversal)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Geometry.Rational.Plane.Turn.Path.Filling
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Polynomial.Bounds (Horner)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

variable {level : Sparse Rational 2} {source} {cell : ClipCell level source} {depth : Nat}

/-- The ordinary original chord interpolation depends on the second box coordinate. -/
private def chordCoordinate (first last : Rational) : Sparse Rational 2 :=
  (Sparse.constant first).add ((Sparse.atom 1).mul (Sparse.constant (last - first)))

/-- Restrict the same affine chord coordinate to one actual frame/chord parameter tag. -/
private theorem chordCoordinate_eval (first last : Rational) (parameters : Point Rational) :
    (chordCoordinate first last).eval parameters.environment =
      (1 - parameters.y) * first + parameters.y * last := by
  unfold chordCoordinate
  rw [Sparse.eval_add, Sparse.eval_mul, Sparse.eval_constant, Sparse.eval_constant, Sparse.eval_atom,
    Point.environment_one]
  ring1

/-- The two original physical port coordinates in the original frame grid. -/
private def contactChordTables (piece : ContactPiece cell depth) (axis : Fin 2) : Sparse Rational 2 :=
  let first := (piece.port false).tag
  let last := (piece.port true).tag
  if axis = 0 then chordCoordinate first.re last.re else chordCoordinate first.im last.im

/-- The literal original chord point is the common input to the original graph frame expressions. -/
private theorem contactChordTables_eval (piece : ContactPiece cell depth) (parameters : Point Rational) :
    ∀ axis, (contactChordTables piece axis).eval parameters.environment =
      (⟨(contactChordPoint piece parameters.y).re, (contactChordPoint piece parameters.y).im⟩ :
        Point Rational).environment axis := by
  intro axis
  refine Fin.cases ?_ (fun index => Fin.cases ?_ (fun empty => Fin.elim0 empty) index) axis
  · unfold contactChordTables
    rw [ite_eq_left rfl, chordCoordinate_eval, Point.environment_zero]
    rfl
  · change (contactChordTables piece (1 : Fin 2)).eval parameters.environment =
      (⟨(contactChordPoint piece parameters.y).re, (contactChordPoint piece parameters.y).im⟩ :
        Point Rational).environment 1
    unfold contactChordTables
    rw [ite_eq_right (by decide +kernel : ¬ (1 : Fin 2) = 0), chordCoordinate_eval, Point.environment_one]
    rfl

/-- The actual original native tangent chord entries on the same second coordinate. -/
private def contactTangentTables (piece : ContactPiece cell depth) : Sparse Rational 2 × Sparse Rational 2 :=
  let first := clipTangent level (piece.port false).tag
  let last := clipTangent level (piece.port true).tag
  (chordCoordinate first.re last.re, chordCoordinate first.im last.im)

/-- The two restricted tangent polynomials read exactly the original retained tangent chord. -/
private theorem contactTangentTables_eval (piece : ContactPiece cell depth) (parameters : Point Rational) :
    let tables := contactTangentTables piece
    let tangent := contactChordTangent piece parameters.y
    tables.1.eval parameters.environment = tangent.x ∧ tables.2.eval parameters.environment = tangent.y := by
  unfold contactTangentTables contactChordTangent
  dsimp only [value]
  rw [chordCoordinate_eval, chordCoordinate_eval]
  exact ⟨(contactTangentEdge_read piece parameters.y).1.symm, (contactTangentEdge_read piece parameters.y).2.symm⟩

/-- One shared positive clearing and its two original frame interpolation polynomials.

The first coordinate is frame interpolation time. The second is the
clock of the original physical and tangent chords. The same square
of the original calibrated density denominator multiplies the identity
and framed terms before either coordinate is read.
-/
public def contactFrameGridCoefficients (piece : ContactPiece cell depth) (height : Sparse Rational 2)
    (grid : Quadrature) : Sparse Rational 2 × Sparse Rational 2 × Sparse Rational 2 :=
  let point := contactChordTables piece
  let tangent := contactTangentTables piece
  let metric := polynomialMetric height
  let density := calibratedDensity metric grid (grid.read 1)
  let a := metric.xx.numerator.compose point
  let b := metric.xy.numerator.compose point
  let u := density.numerator.compose point
  let v := density.denominator.compose point
  let scale := v.mul v
  let time := Sparse.atom (0 : Fin 2)
  let complement := (Sparse.constant 1).sub time
  let horizontal := scale.mul ((complement.mul tangent.1).add
    (time.mul ((a.mul tangent.1).add (b.mul tangent.2))))
  let vertical := ((complement.mul scale).add (time.mul (u.mul v))).mul tangent.2
  (scale, horizontal, vertical)

/-- The actual induced determinant expression has its literal unit denominator. -/
private theorem graphDeterminantDenominator (height : Sparse Rational 2) (point : Point Rational) :
    (polynomialMetric height).determinant.denominator.eval point.environment = 1 := by
  unfold Field.determinant RationalFunction.sub RationalFunction.add RationalFunction.neg RationalFunction.mul
    polynomialMetric RationalFunction.ofPolynomial
  dsimp only
  simp only [-eq_self, -iff_self, Sparse.eval_mul, Sparse.eval_constant, Fraction.Field.one_mul]
  rfl

/-- The original period law gives a uniform positive square of the original calibrated density denominator. -/
private def gridClearingFloor (height : Sparse Rational 2) (grid : Quadrature) :
    {floor : Rational // 0 < floor ∧ ∀ point : Point Rational,
      floor ≤ (calibratedDensity (polynomialMetric height) grid (grid.read 1)).denominator.eval
        point.environment ^ 2} :=
  let metric := polynomialMetric height
  let onePositive : (0 : Rational) < 1 := by decide +kernel
  let saved := grid.densityExpressionDenominatorFloor metric.determinant 1 1 onePositive onePositive
  ⟨saved.val, saved.property.1, fun point => by
    have original := (polynomialConnection height).determinant_eval point (polynomialMetric_admitted height point).1
    rw [(polynomialConnection height).determinant_eq] at original
    have positive : 1 ≤ metric.determinant.eval point.environment := by
      rw [original, polynomialMetric_formAt]
      exact gram_determinant_floor _
    have denominator : 1 ≤ metric.determinant.denominator.eval point.environment ^ 2 := by
      rw [graphDeterminantDenominator]
      decide +kernel
    have paid := saved.property.2 point.environment positive denominator
    change saved.val ≤ (Sparse.mul (Sparse.constant 1) (grid.densityExpression metric.determinant).denominator).eval
      point.environment ^ 2
    rw [Sparse.eval_mul, Sparse.eval_constant, Fraction.Field.one_mul]
    exact paid⟩

/-- The original shared scale bounds every parameter tag using only the exact retained period grid. -/
private theorem contactFrameGridClearing_lower (piece : ContactPiece cell depth) (height : Sparse Rational 2)
    (grid : Quadrature) (parameters : Point Rational) :
    (gridClearingFloor height grid).val ≤
      (contactFrameGridCoefficients piece height grid).1.eval parameters.environment := by
  let density := calibratedDensity (polynomialMetric height) grid (grid.read 1)
  let point : Point Rational := ⟨(contactChordPoint piece parameters.y).re, (contactChordPoint piece parameters.y).im⟩
  unfold contactFrameGridCoefficients
  dsimp only
  rw [Sparse.eval_mul, Sparse.eval_compose]
  have reading : density.denominator.eval (fun i =>
      (contactChordTables piece i).eval parameters.environment) = density.denominator.eval point.environment :=
    Sparse.eval_congr _ _ _ (contactChordTables_eval piece parameters)
  change (gridClearingFloor height grid).val ≤
    density.denominator.eval (fun i => (contactChordTables piece i).eval parameters.environment) *
      density.denominator.eval (fun i => (contactChordTables piece i).eval parameters.environment)
  rw [reading]
  exact ((gridClearingFloor height grid).property.2 point).trans_eq (by ring1)

/-- Composing a polynomial with the original chord tables reads its value on that exact physical chord. -/
private theorem contactChordCompose_eval (piece : ContactPiece cell depth) (polynomial : Sparse Rational 2)
    (parameters : Point Rational) :
    let tag := contactChordPoint piece parameters.y
    (polynomial.compose (contactChordTables piece)).eval parameters.environment =
      polynomial.eval (⟨tag.re, tag.im⟩ : Point Rational).environment := by
  dsimp only
  rw [Sparse.eval_compose]
  exact Sparse.eval_congr _ _ _ (contactChordTables_eval piece parameters)

/-- The two polynomials are one positive multiple of the actual retained physical frame interpolation.

Both original affine tangent coordinates and the varying metric are read
at their original chord clock. At zero frame time the exact raw chord is
retained. At unit frame time the exact calibrated direction is retained.
-/
public theorem contactFrameGridCoefficients_read (piece : ContactPiece cell depth) (height : Sparse Rational 2)
    (grid : Quadrature) (tag : Canonical) :
    let tables := contactFrameGridCoefficients piece height grid
    let scale := tables.1.eval (⟨tag.re, tag.im⟩ : Point Rational).environment
    0 < scale ∧ Grid.image tables.2.1 tables.2.2 tag =
      Point.Vector.scale scale (contactTangentFrameInterpolation piece height grid tag.im tag.re) := by
  let parameters : Point Rational := ⟨tag.re, tag.im⟩
  let physical := contactChordPoint piece tag.im
  let point : Point Rational := ⟨physical.re, physical.im⟩
  let tangent := contactChordTangent piece tag.im
  let metric := polynomialMetric height
  let form := metric.formAt point
  let density := calibratedDensity metric grid (grid.read 1)
  let numerator := density.numerator.eval point.environment
  let denominator := density.denominator.eval point.environment
  let tables := contactFrameGridCoefficients piece height grid
  let scale := tables.1.eval parameters.environment
  have clearing := contactFrameGridClearing_lower piece height grid parameters
  have scalePositive : 0 < scale := (gridClearingFloor height grid).property.1.trans_le clearing
  have denNonzero : denominator ≠ 0 := by
    intro zero
    have known := (gridClearingFloor height grid).property.2 point
    change _ ≤ denominator ^ 2 at known
    rw [zero, show (0 : Rational) ^ 2 = 0 by decide +kernel] at known
    exact ((gridClearingFloor height grid).property.1.trans_le known).false
  have atA : metric.xx.numerator.eval point.environment = form.matrix.a := by
    unfold form Field.formAt
    rw [Gram.ofCoefficients_matrix]
    change metric.xx.numerator.eval point.environment = metric.xx.eval point.environment
    unfold metric polynomialMetric
    rw [RationalFunction.eval_ofPolynomial]
    rfl
  have atB : metric.xy.numerator.eval point.environment = form.matrix.b := by
    unfold form Field.formAt
    rw [Gram.ofCoefficients_matrix]
    change metric.xy.numerator.eval point.environment = metric.xy.eval point.environment
    unfold metric polynomialMetric
    rw [RationalFunction.eval_ofPolynomial]
    rfl
  have atDensity : density.eval point.environment = grid.density form.determinant / grid.read 1 := by
    have observed := (calibratedDensity_readings (polynomialConnection height) grid (grid.read 1)
      point (polynomialMetric_admitted height point) 0).2.1
    change density.eval point.environment = (grid.read 1)⁻¹ * grid.density form.determinant at observed
    rw [observed, Fraction.Field.div_eq_mul_inv_direct]
    ring1
  have scaledDensity : numerator * denominator =
      (denominator * denominator) * (grid.density form.determinant / grid.read 1) := by
    rw [← atDensity]
    have eval : density.eval point.environment = numerator / denominator := rfl
    rw [eval]
    calc
      _ = ((numerator / denominator) * denominator) * denominator := by
        rw [Fraction.Field.div_mul_cancel_of_ne _ _ denNonzero]
      _ = _ := by ring1
  have exactScale : scale = denominator * denominator := by
    unfold scale tables contactFrameGridCoefficients
    dsimp only
    rw [Sparse.eval_mul, contactChordCompose_eval piece]
  have rays := contactTangentTables_eval piece parameters
  dsimp only at rays
  refine ⟨scalePositive, ?_⟩
  apply Point.ext
  · change tables.2.1.eval parameters.environment =
      (Point.Vector.scale scale (contactTangentFrameInterpolation piece height grid tag.im tag.re)).x
    unfold tables contactFrameGridCoefficients
    dsimp only
    simp only [Sparse.eval_mul, Sparse.eval_add, Sparse.eval_sub, Sparse.eval_constant]
    rw [Sparse.eval_atom, Point.environment_zero, contactChordCompose_eval piece,
      contactChordCompose_eval piece, contactChordCompose_eval piece, rays.1, rays.2, atA, atB, exactScale]
    dsimp only [contactTangentFrameInterpolation, graphCalibratedFrame, Matrix.identityInterpolation,
      Matrix.add, Matrix.scalarScale, Matrix.identity, Point.Vector.transform, Point.Vector.scale,
      form, tangent, parameters, point, physical, metric, denominator, density]
    ring1
  · change tables.2.2.eval parameters.environment =
      (Point.Vector.scale scale (contactTangentFrameInterpolation piece height grid tag.im tag.re)).y
    unfold tables contactFrameGridCoefficients
    dsimp only
    simp only [Sparse.eval_mul, Sparse.eval_add, Sparse.eval_sub, Sparse.eval_constant]
    rw [Sparse.eval_atom, Point.environment_zero, contactChordCompose_eval piece, contactChordCompose_eval piece,
      scaledDensity, rays.2, exactScale]
    dsimp only [contactTangentFrameInterpolation, graphCalibratedFrame, Matrix.identityInterpolation,
      Matrix.add, Matrix.scalarScale, Matrix.identity, Point.Vector.transform, Point.Vector.scale,
      form, tangent, parameters, point, physical, metric, denominator, density]
    ring1

/-- The original shared scale reads the denominator square on the physical port chord. -/
private theorem contactFrameGridScaleAt (piece : ContactPiece cell depth) (height : Sparse Rational 2)
    (grid : Quadrature) (parameters : Point Rational) :
    let density := calibratedDensity (polynomialMetric height) grid (grid.read 1)
    let physical := contactChordPoint piece parameters.y
    let point : Point Rational := ⟨physical.re, physical.im⟩
    (contactFrameGridCoefficients piece height grid).1.eval parameters.environment =
      density.denominator.eval point.environment ^ 2 := by
  unfold contactFrameGridCoefficients
  dsimp only
  rw [Sparse.eval_mul, contactChordCompose_eval piece]
  ring1

/-- The original chord uses its actual retained physical port at both endpoint clocks. -/
private theorem contactChordPoint_port (piece : ContactPiece cell depth) (port : Bool) :
    contactChordPoint piece (if port then 1 else 0) = (piece.port port).tag := by
  cases port
  · rw [ite_eq_right Bool.false_ne_true]
    apply Basic.ext <;> dsimp only [contactChordPoint, Point.Affine.affineCombination] <;> ring1
  · rw [ite_eq_left (rfl : true = true)]
    apply Basic.ext <;> dsimp only [contactChordPoint, Point.Affine.affineCombination] <;> ring1

/-- Actual matching ports have exactly the same positively cleared connector at every blend tag.

The shared unscaled frame value and the shared denominator are both read
at the original common physical port. The equality preserves the literal
cleared coordinate pair, so whole-side restrictions can meet or reverse
through their real original readings.
-/
public theorem contactFrameGrid_ports_eq {other : ClipCell level source} {nextDepth : Nat}
    (first : ContactPiece cell depth) (last : ContactPiece other nextDepth)
    (firstPort lastPort : Bool) (same : (first.port firstPort).tag = (last.port lastPort).tag)
    (height : Sparse Rational 2) (grid : Quadrature) (time : Rational) :
    let firstTables := contactFrameGridCoefficients first height grid
    let lastTables := contactFrameGridCoefficients last height grid
    Grid.image firstTables.2.1 firstTables.2.2 ⟨time, if firstPort then 1 else 0⟩ =
      Grid.image lastTables.2.1 lastTables.2.2 ⟨time, if lastPort then 1 else 0⟩ := by
  have firstRead := (contactFrameGridCoefficients_read first height grid ⟨time, if firstPort then 1 else 0⟩).2
  have lastRead := (contactFrameGridCoefficients_read last height grid ⟨time, if lastPort then 1 else 0⟩).2
  have firstScale := contactFrameGridScaleAt first height grid ⟨time, if firstPort then 1 else 0⟩
  have lastScale := contactFrameGridScaleAt last height grid ⟨time, if lastPort then 1 else 0⟩
  dsimp only at firstRead lastRead firstScale lastScale ⊢
  rw [firstRead, lastRead, firstScale, lastScale,
    contactTangentFrameInterpolation_port, contactTangentFrameInterpolation_port,
    contactChordPoint_port, contactChordPoint_port, same]

/-- Squared clearance of the original interpolation after its common positive clearing. -/
public def contactFrameGridImageFloor (piece : ContactPiece cell depth) (height : Sparse Rational 2)
    (grid : Quadrature) :
    let tables := contactFrameGridCoefficients piece height grid
    {floor : Rational // 0 < floor ∧ Grid.ImageFloor tables.2.1 tables.2.2 Box.unit floor} := by
  let native := contactTangentFrameFloor piece height
  let scale := gridClearingFloor height grid
  let floor := scale.val ^ 2 * native.val
  have positive := Arithmetic.mul_pos_direct (Arithmetic.pow_pos_direct scale.property.1 2) native.property.1
  refine ⟨floor, positive, ?_⟩
  intro tag inside
  let parameters : Point Rational := ⟨tag.re, tag.im⟩
  let tables := contactFrameGridCoefficients piece height grid
  let clearing := tables.1.eval parameters.environment
  let original := contactTangentFrameInterpolation piece height grid tag.im tag.re
  have scaleLe : scale.val ≤ clearing := contactFrameGridClearing_lower piece height grid parameters
  have scaleSquare := Arithmetic.pow_le_pow_direct scale.property.1.le scaleLe 2
  have nativeLe := native.property.2 grid tag.im tag.re inside.2.2.1 inside.2.2.2 inside.1 inside.2.1
  have same := (contactFrameGridCoefficients_read piece height grid tag).2
  dsimp only at nativeLe same
  change floor ≤ (Grid.image tables.2.1 tables.2.2 tag).x ^ 2 +
    (Grid.image tables.2.1 tables.2.2 tag).y ^ 2
  rw [same]
  calc
    floor ≤ clearing ^ 2 * (original.x ^ 2 + original.y ^ 2) :=
      Arithmetic.mul_le_mul_direct scaleSquare nativeLe native.property.1.le (Arithmetic.sq_nonneg_direct _)
    _ = _ := by
      dsimp only [Point.Vector.scale, original, clearing, parameters, tables]
      ring1

/-- The original cleared tables, its selected clearance and the same checked canonical preparation.

The retained polynomial tuple carries the exact equality to the original
contact-frame construction. A separately certified one-leaf preparation
and the standard dyadic preparation use this same container.
-/
public abbrev ContactFrameGrid (piece : ContactPiece cell depth) (height : Sparse Rational 2)
    (grid : Quadrature) :=
  (tables : {actual // actual = contactFrameGridCoefficients piece height grid}) ×
    let horizontal := Sparse.Bounds.bounds tables.val.2.1 Box.unit.normSqBound
    let vertical := Sparse.Bounds.bounds tables.val.2.2 Box.unit.normSqBound
    (floor : {value : Rational // 0 < value ∧ Grid.ImageFloor tables.val.2.1 tables.val.2.2 Box.unit value}) ×
    {prepared : Grid.Prepared Box.unit tables.val.2.1 tables.val.2.2 horizontal vertical floor.val //
      Grid.CanonicalVertices prepared} ×
    Option (Grid.WholeSides tables.val.2.1 tables.val.2.2 Box.unit)

namespace ContactFrameGrid

variable {piece : ContactPiece cell depth} {height : Sparse Rational 2} {grid : Quadrature}

/-- The actual cached positive clearance on the original cleared parameter image. -/
public abbrev floor (actual : ContactFrameGrid piece height grid) := actual.2.1

/-- The actual prepared grid and its genuine canonical vertices. -/
public abbrev prepared (actual : ContactFrameGrid piece height grid) := actual.2.2.1

/-- The signed coordinate route retains the actual four side scans using its original half-plane cover. -/
public abbrev whole (actual : ContactFrameGrid piece height grid) := actual.2.2.2

end ContactFrameGrid

set_option genInjectivity false in
/-- A bounded checked preparation or an unresolved positive grid requiring more uniform depth.

An unresolved result retains the original tables, the exact selected
coordinate interval containing zero, the uniform positive image floor,
both coefficient budgets and the resulting required depth.
-/
public inductive ContactFrameGridAttempt (piece : ContactPiece cell depth) (height : Sparse Rational 2)
    (grid : Quadrature) (maxUniformDepth : Nat)
  | prepared (actual : ContactFrameGrid piece height grid)
  | unresolved
      (tables : {actual // actual = contactFrameGridCoefficients piece height grid})
      (pivot : Bool) (selected : pivot = Pivot.axis (Grid.image tables.val.2.1 tables.val.2.2
        (Grid.vertices Box.unit 0)))
      (range : Bounds)
      (range_eq : range = (if pivot then tables.val.2.2 else tables.val.2.1).enclose (clipCoordinates Box.unit))
      (containsZero : range.Contains 0)
      (floor : {value : Rational // 0 < value ∧ Grid.ImageFloor tables.val.2.1 tables.val.2.2 Box.unit value})
      (horizontal vertical : Horner)
      (horizontal_eq : horizontal = Sparse.Bounds.bounds tables.val.2.1 Box.unit.normSqBound)
      (vertical_eq : vertical = Sparse.Bounds.bounds tables.val.2.2 Box.unit.normSqBound)
      (requiredDepth : Nat) (depth_eq : requiredDepth = Grid.depth Box.unit horizontal vertical floor.val)
      (exceeds : maxUniformDepth < requiredDepth)

/-- The selected polynomial enclosure contains the actual fixed coordinate of the cleared image. -/
private theorem frameGridCoordinate_mem (horizontal vertical : Sparse Rational 2) (axis : Bool)
    (tag : Canonical) (inside : Box.unit.Contains tag) :
    ((if axis then vertical else horizontal).enclose (clipCoordinates Box.unit)).Contains
      (Pivot.coordinate axis (Grid.image horizontal vertical tag)) := by
  cases axis
  · exact horizontal.eval_mem_enclose _ _ (clipCoordinates_mem inside)
  · exact vertical.eval_mem_enclose _ _ (clipCoordinates_mem inside)

/-- A uniform squared bound on either actual coordinate bounds the whole cleared image. -/
private theorem frameGridImageFloor_of_coordinate {horizontal vertical : Sparse Rational 2}
    {margin : Rational} (axis : Bool)
    (bounded : ∀ point, Box.unit.Contains point → margin ≤
      Pivot.coordinate axis (Grid.image horizontal vertical point) ^ 2) :
    Grid.ImageFloor horizontal vertical Box.unit margin := by
  intro point inside
  let image := Grid.image horizontal vertical point
  have paid := bounded point inside
  cases axis
  · change margin ≤ image.x ^ 2 at paid
    exact (show margin = margin + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct paid (Arithmetic.sq_nonneg_direct _))
  · change margin ≤ image.y ^ 2 at paid
    exact (show margin = 0 + margin by ring1).trans_le
      (Arithmetic.add_le_add_direct (Arithmetic.sq_nonneg_direct _) paid)

/-- Use a paid signed coordinate to scan the actual four whole restrictions directly.

The one-leaf construction and these whole-side scans use the same original
polynomials, sign, norm floor and exact coordinate interval. Each full
restriction supplies its original half-plane cover before the signed scan.
-/
private def frameGridWholeOfCoordinate (horizontal vertical : Sparse Rational 2)
    (axis negative : Bool) (magnitude : Rational) (positive : 0 < magnitude)
    (uniform : Grid.ImageFloor horizontal vertical Box.unit (magnitude ^ 2))
    (bounded : ∀ point, Box.unit.Contains point →
      let coordinate := Pivot.coordinate axis (Grid.image horizontal vertical point)
      if negative then coordinate ≤ -magnitude else magnitude ≤ coordinate) :
    Grid.WholeSides horizontal vertical Box.unit :=
  let segment (side : Fin 4) := Grid.segment horizontal vertical
    (Grid.WholeSides.start Box.unit side) (Grid.WholeSides.finish Box.unit side)
  let edges : VectorData PolynomialEdge 4 := vectorOfFn segment
  have original (side : Fin 4) : edges side = segment side := vectorOfFn_apply segment side
  let compare (side : Fin 4) : Comparison (edges side) (1 : Rational) := by
    let start := Grid.WholeSides.start Box.unit side
    let finish := Grid.WholeSides.finish Box.unit side
    let edge := edges side
    have same : edge = Grid.segment horizontal vertical start finish := original side
    have unit := Grid.segment_unit horizontal vertical start finish
    rw [← same] at unit
    have proper : edge.start < edge.stop := by rw [unit.1, unit.2]; decide +kernel
    let interval : Bounds := ⟨edge.start, edge.stop, proper.le⟩
    have along (time : Rational) (inside : interval.Contains time) :
        if negative then (coordinate edge axis).eval time ≤ -magnitude
        else magnitude ≤ (coordinate edge axis).eval time := by
      let tag := Affine.line start (finish - start) time
      have covered : Box.unit.Contains tag := Box.contains_line
        (Grid.WholeSides.start_inside Box.unit side) (Grid.WholeSides.finish_inside Box.unit side)
        ⟨unit.1 ▸ inside.1, unit.2 ▸ inside.2⟩
      have paid := bounded tag covered
      dsimp only at paid
      have read := Grid.segment_value horizontal vertical start finish time
      rw [← same] at read
      cases axis
      · have real := congrArg Pair.re read
        change edge.realPart.eval time = (Grid.image horizontal vertical tag).x at real
        change (if negative then edge.realPart.eval time ≤ -magnitude
          else magnitude ≤ edge.realPart.eval time)
        rw [real]
        exact paid
      · have imaginary := congrArg Pair.im read
        change edge.imagPart.eval time = (Grid.image horizontal vertical tag).y at imaginary
        change (if negative then edge.imagPart.eval time ≤ -magnitude
          else magnitude ≤ edge.imagPart.eval time)
        rw [imaginary]
        exact paid
    let bound : CoordinateBound edge interval axis := by
      cases negative
      · exact .lower magnitude positive along
      · exact .upper magnitude positive along
    let cover : Cover edge interval := by
      cases axis
      · exact .cell (.realBound bound)
      · exact .cell (.imaginaryBound bound)
    let clearance := Grid.segment_clearance horizontal vertical Box.unit start finish edge same proper
      (Grid.WholeSides.start_inside Box.unit side) (Grid.WholeSides.finish_inside Box.unit side)
      (magnitude ^ 2) (Arithmetic.pow_pos_direct positive 2) uniform
    exact Comparison.ofCoordinateCover (by decide +kernel) proper cover clearance
  let comparisons : DependentVector (fun side => Comparison (edges side) (1 : Rational)) :=
    DependentVector.ofFn compare
  let backward := Reversal.ofComparison (comparisons.get 3)
  Grid.WholeSides.ofComparisons horizontal vertical Box.unit edges comparisons backward rfl original

/-- Try the exact one-leaf certificate before allocating a bounded uniform grid.

The selected coordinate is the actual lower-left pivot of the original
cleared image. A signed coordinate enclosure builds a single original leaf.
If that interval includes zero, the existing displacement construction
runs only when its computed depth fits the supplied budget.
-/
public def prepareContactFrameGrid (piece : ContactPiece cell depth) (height : Sparse Rational 2)
    (grid : Quadrature) (maxUniformDepth : Nat) : ContactFrameGridAttempt piece height grid maxUniformDepth :=
  let tables := contactFrameGridCoefficients piece height grid
  let horizontal := tables.2.1
  let vertical := tables.2.2
  let horizontalBounds := Sparse.Bounds.bounds horizontal Box.unit.normSqBound
  let verticalBounds := Sparse.Bounds.bounds vertical Box.unit.normSqBound
  let axis := Pivot.axis (Grid.image horizontal vertical (Grid.vertices Box.unit 0))
  let range := (if axis then vertical else horizontal).enclose (clipCoordinates Box.unit)
  let casesOfSign (negative : Bool) (magnitude : Rational) (positive : 0 < magnitude)
      (bounded : ∀ point, Box.unit.Contains point →
        let coordinate := Pivot.coordinate axis (Grid.image horizontal vertical point)
        if negative then coordinate ≤ -magnitude else magnitude ≤ coordinate)
      (squared : ∀ point, Box.unit.Contains point → magnitude ^ 2 ≤
        Pivot.coordinate axis (Grid.image horizontal vertical point) ^ 2)
      (leaf : Grid.LeafData horizontal vertical Box.unit (magnitude ^ 2))
      (canonical : leaf.vertices = Grid.vertices Box.unit) :
      ContactFrameGridAttempt piece height grid maxUniformDepth :=
    let uniform := frameGridImageFloor_of_coordinate axis squared
    .prepared ⟨⟨tables, rfl⟩, ⟨magnitude ^ 2, Arithmetic.pow_pos_direct positive 2, uniform⟩,
      ⟨Grid.ofSingleLeaf Box.unit horizontal vertical horizontalBounds verticalBounds (magnitude ^ 2) leaf,
        Grid.ofSingleLeaf_vertices Box.unit horizontal vertical horizontalBounds verticalBounds
          (magnitude ^ 2) leaf canonical⟩,
      some (frameGridWholeOfCoordinate horizontal vertical axis negative magnitude positive uniform bounded)⟩
  if positive : 0 < range.lower then
    let bounded (point : Canonical) (inside : Box.unit.Contains point) :=
      (frameGridCoordinate_mem horizontal vertical axis point inside).1
    casesOfSign false range.lower positive bounded
      (fun point inside => Arithmetic.pow_le_pow_direct positive.le (bounded point inside) 2)
      (Grid.ofCoordinateLower horizontal vertical Box.unit axis range.lower positive rfl bounded)
      (Grid.ofCoordinateLower_vertices horizontal vertical Box.unit axis range.lower positive rfl bounded)
  else if negative : range.upper < 0 then
    let magnitude := -range.upper
    have positive : 0 < magnitude :=
      (show (0 : Rational) = -0 by decide +kernel).trans_lt (Arithmetic.neg_lt_neg_direct negative)
    let bounded (point : Canonical) (inside : Box.unit.Contains point) :
        Pivot.coordinate axis (Grid.image horizontal vertical point) ≤ -magnitude :=
      (frameGridCoordinate_mem horizontal vertical axis point inside).2.trans_eq (by dsimp only [magnitude]; ring1)
    casesOfSign true magnitude positive bounded (fun point inside => by
      have scaled := Arithmetic.neg_le_neg_direct (bounded point inside)
      have paid := (show magnitude = -(-magnitude) by ring1).trans_le scaled
      exact (Arithmetic.pow_le_pow_direct positive.le paid 2).trans_eq (by ring1))
      (Grid.ofCoordinateUpper horizontal vertical Box.unit axis magnitude positive rfl bounded)
      (Grid.ofCoordinateUpper_vertices horizontal vertical Box.unit axis magnitude positive rfl bounded)
  else
    let floor := contactFrameGridImageFloor piece height grid
    let required := Grid.depth Box.unit horizontalBounds verticalBounds floor.val
    if exceeds : maxUniformDepth < required then
      .unresolved ⟨tables, rfl⟩ axis rfl range rfl
        ⟨Arithmetic.le_of_not_gt_direct positive, Arithmetic.le_of_not_gt_direct negative⟩ floor
        horizontalBounds verticalBounds rfl rfl required rfl exceeds
    else
      .prepared ⟨⟨tables, rfl⟩, floor,
        ⟨Grid.ofBounds Box.unit horizontal vertical horizontalBounds verticalBounds rfl rfl floor.val
            floor.property.1 floor.property.2,
          Grid.ofBounds_vertices Box.unit horizontal vertical horizontalBounds verticalBounds rfl rfl floor.val
            floor.property.1 floor.property.2⟩,
        none⟩

/-- The parameter square of the original contact frame interpolation is proper. -/
public theorem contactFrameGridProper : Box.unit.Proper :=
  ⟨by decide +kernel, by decide +kernel⟩

/-- Fill the supplied original frame grid and retain its four directed whole sides.

The same prepared grid supplies the leaf geometry and canonical vertices.
The existing filling machinery adopts its leaf scans, builds their exact
incidence and retains the original whole-side comparisons.
-/
public def fillContactFrameGrid (piece : ContactPiece cell depth) (height : Sparse Rational 2)
    (grid : Quadrature) (prepared : ContactFrameGrid piece height grid) :
    Grid.FilledBoundary prepared.prepared.val contactFrameGridProper prepared.prepared.property :=
  let floor := prepared.floor
  Grid.FilledBoundary.prepare prepared.prepared.val contactFrameGridProper prepared.prepared.property
    none none none (fun _ => none) (fun _ _ _ => none) prepared.whole floor.property.1 floor.property.2

/-- Each actual whole side reads the same calibrated interpolation with the same positive scale.

Side zero follows the entering port from raw to framed. Side one follows
the framed chord. Side two returns from framed to raw at the exiting port.
Side three retains the forward raw chord before its stored reversal.
-/
public theorem contactFrameGrid_value (piece : ContactPiece cell depth) (height : Sparse Rational 2)
    (grid : Quadrature) (prepared : ContactFrameGrid piece height grid)
    (filled : Grid.FilledBoundary prepared.prepared.val contactFrameGridProper prepared.prepared.property)
    (side : Fin 4) (time : Rational) :
    let whole := filled.whole
    let tag := Affine.line (Grid.WholeSides.start Box.unit side)
      (Grid.WholeSides.finish Box.unit side - Grid.WholeSides.start Box.unit side) time
    let tables := contactFrameGridCoefficients piece height grid
    let scale := tables.1.eval (⟨tag.re, tag.im⟩ : Point Rational).environment
    let original := contactTangentFrameInterpolation piece height grid tag.im tag.re
    0 < scale ∧ value (whole.edges side) (1 : Rational) time =
      (⟨scale * original.x, scale * original.y⟩ : Pair Rational 1) := by
  let tag := Affine.line (Grid.WholeSides.start Box.unit side)
    (Grid.WholeSides.finish Box.unit side - Grid.WholeSides.start Box.unit side) time
  have read := contactFrameGridCoefficients_read piece height grid tag
  exact ⟨read.1, (filled.whole.value side time).trans
    (by
      rw [prepared.1.property]
      exact congrArg (fun point : Point Rational => (⟨point.x, point.y⟩ : Pair Rational 1)) read.2)⟩

/-- The cached reversal of the original forward raw boundary uses the exact descending clock. -/
private theorem contactFrameGrid_rawReverseValue (piece : ContactPiece cell depth) (height : Sparse Rational 2)
    (grid : Quadrature) (prepared : ContactFrameGrid piece height grid)
    (filled : Grid.FilledBoundary prepared.prepared.val contactFrameGridProper prepared.prepared.property)
    (time : Rational) :
    value (filled.whole.edges 3).reverse (1 : Rational) time =
      let tag := Affine.line (Corners.sideStart Box.unit 3)
        (Corners.sideFinish Box.unit 3 - Corners.sideStart Box.unit 3) (1 - time)
      let tables := prepared.1.val
      let image := Grid.image tables.2.1 tables.2.2 tag
      (⟨image.x, image.y⟩ : Pair Rational 1) := by
  change value (filled.whole.edges 3) (1 : Rational) time = _
  have actual := filled.whole.value 3 time
  have parameters := Grid.WholeSides.unit_parameters
  rw [parameters.2.2.2.2.2.2.1, parameters.2.2.2.2.2.2.2] at actual
  exact actual.trans (congrArg (fun tag : Canonical =>
    let tables := prepared.1.val
    let image := Grid.image tables.2.1 tables.2.2 tag
    (⟨image.x, image.y⟩ : Pair Rational 1))
      (Affine.line_reverse (⟨0, 1⟩ : Canonical) ⟨0, 0⟩ time))

/-- The entering connector, framed side and exiting connector compose to the raw side turn.

All four paths, scans and the raw reversal are the same comparisons stored
by the positively cleared filling. The original leaf incidence supplies
cancellation across the complete parameter square.
-/
public theorem contactFrameGrid_connector_turn (piece : ContactPiece cell depth) (height : Sparse Rational 2)
    (grid : Quadrature) (prepared : ContactFrameGrid piece height grid)
    (filled : Grid.FilledBoundary prepared.prepared.val contactFrameGridProper prepared.prepared.property) :
    let whole := filled.whole
    Lifted.compose (whole.comparisons.get 0).traversal.turn
      (Lifted.compose (whole.comparisons.get 1).traversal.turn (whole.comparisons.get 2).traversal.turn) =
        (whole.comparisons.get 3).traversal.turn := by
  let whole := filled.whole
  exact Grid.Filled.connector_turn filled.filled contactFrameGridProper prepared.prepared.property
    filled.decomposed.val filled.decomposed.property filled.coded.val filled.coded.property
    filled.slots.val filled.selected
    (whole.comparisons.get 0) (whole.comparisons.get 1) (whole.comparisons.get 2) (whole.comparisons.get 3)
    whole.backward (whole.unit 0) (whole.unit 1) (whole.unit 2) (whole.unit 3)
    (whole.value 0) (whole.value 1) (whole.value 2)
    (contactFrameGrid_rawReverseValue piece height grid prepared filled) whole.backward_original

end Purelib.Geometry.Surfaces.Implicit.Graph
