module
import Purelib.Geometry.Surfaces.Implicit.GaussMap.Contraction.Continuation.Projected

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.CurvatureObservation.SpatialChordInverse
public import Purelib.Geometry.Surfaces.Implicit.GaussMap.Preimages.Partition
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Algebra.FiniteSum.Fin.Rational
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Geometry.Space.Tetrahedron.Fiber.Stability
import Purelib.Tactic.Ring

/-! # The same physical corner comparison in the selected cyclic normal chart -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift.CurvatureObservation.CornerCrossings

open GaussMap
open GaussMap.Census (Named)
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr sumFin_sub sumFin_mul_left)
open Purelib.Algebra.FiniteSum.Fin.Rational (sum_constant)
open Purelib.Algebra.FiniteSum.Rational.Order.IndexedBudget (sumFin_le)
open Purelib.Data.Fin (divNat)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction renaming abs → ratAbs
open Fraction.Order
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Space.Tetrahedron (abs_sumFin_le)
open Purelib.LinearAlgebra.Coordinates3 (Matrix3)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

variable {ambient : Space.Box} {input : SectionInput ambient} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {index : Fin prepared.flat.faceCount} {weights : Fin 3 → Rational}
  {seed : FaceLift prepared index weights} {spatialDepth extraDepth : Nat} {quarter : QuarterPeriod.Quadrature}
  {original : CurvatureObservation seed spatialDepth extraDepth quarter}
  {row column : Fin original.cells.length} {depth : Nat}
  {corners : CornerCrossings original row column depth}

/-- The retained original face leaf index in its cyclic chart's census. -/
public abbrev chartLeafIndex (seed : FaceLift prepared index weights) (axis : Fin 3) :
    Fin (chartPartition axis input.partition).partition.leaves.length :=
  (chartPartition axis input.partition).leaf (divNat seed.cell)

/-- The same original face leaf is taken at its retained occurrence in the actual charted partition. -/
public abbrev chartLeaf (seed : FaceLift prepared index weights) (axis : Fin 3) : Space.Box :=
  (chartPartition axis input.partition).partition.leaves.get (chartLeafIndex seed axis)

/-- Assemble the original center crossing in its original ambient point order. -/
public def originalAnchor (original : CurvatureObservation seed spatialDepth extraDepth quarter)
    (row column : Fin original.cells.length) : Vector3 Rational :=
  let point := anchorPoint original row column
  ⟨point 0, point 1, point 2⟩

/-- The original center coordinates read the original stored radial sample. -/
private theorem originalAnchor_coordinate (original : CurvatureObservation seed spatialDepth extraDepth quarter)
    (row column : Fin original.cells.length) (direction : Fin 3) :
    spatialCoordinate (originalAnchor original row column) direction = anchorPoint original row column direction :=
  spatialCoordinate_assembled _ direction

set_option genInjectivity false in
/-- The original ordered radial samples expressed in one cyclic chart of their actual original leaf.

Both the enclosing chart leaf and every sample are indexed by their
original occurrences. The new derivative bank differentiates the
renamed original polynomial on that exact chart leaf.
-/
public structure ChartedCorners (corners : CornerCrossings original row column depth) (axis : Fin 3) where
  /-- The original polynomial's derivative bank in the charted leaf. -/
  first : DerivativeRanges (chartEquation axis equation) (chartLeaf seed axis)
  /-- The original polynomial's second derivative bank in the same charted leaf. -/
  jet : PolynomialJet first
  /-- The actual radial anchor rotated into the same chart. -/
  anchor : {value : Vector3 Rational // (chartLeaf seed axis).Contains (spatialCoordinate value)}
  /-- The dynamic anchor is the cyclic reordering of the exact original stored crossing. -/
  anchor_eq : anchor.val = chartPoint axis (originalAnchor original row column)
  /-- The corresponding actual rotated corners stay on this same original leaf occurrence. -/
  points : DependentVector fun _ : Fin 4 =>
    {value : Vector3 Rational // (chartLeaf seed axis).Contains (spatialCoordinate value)}
  /-- Each retained slot is the actual rotated original corner sample. -/
  points_eq : ∀ slot, (points.get slot).val = chartPoint axis (corners.point slot)

namespace ChartedCorners

variable {axis : Fin 3}

/-- The original anchor belongs to the original face's stored leaf. -/
private theorem anchor_inside :
    (input.partition.leaves.get (divNat seed.cell)).Contains
      (spatialCoordinate (originalAnchor original row column)) := by
  intro coordinate
  rw [originalAnchor_coordinate]
  let sample := (original.samples.get row).get column
  have inside := sample.crossing.in_leaf
  rw [sample.cell_eq] at inside
  exact inside coordinate

/-- Rotate the original samples on the same leaf using the supplied original chart derivative caches. -/
public def ofJet (corners : CornerCrossings original row column depth) (axis : Fin 3)
    (first : DerivativeRanges (chartEquation axis equation) (chartLeaf seed axis)) (jet : PolynomialJet first) :
    ChartedCorners corners axis :=
  let point (slot : Fin 4) : {value : Vector3 Rational // (chartLeaf seed axis).Contains (spatialCoordinate value)} :=
    ⟨chartPoint axis (corners.point slot),
      (chartPartition_leaf_contains axis input.partition (divNat seed.cell) (corners.point slot)).mpr (by
        intro coordinate
        rw [corners.point_coordinate]
        exact (corners.get slot).in_leaf coordinate)⟩
  ⟨first, jet,
    ⟨chartPoint axis (originalAnchor original row column),
      (chartPartition_leaf_contains axis input.partition (divNat seed.cell) _).mpr anchor_inside⟩,
    rfl, DependentVector.ofFn point, fun slot => congrArg Subtype.val (DependentVector.ofFn_get point slot)⟩

/-- Rotate the original samples and compute the original chart jet once on their actual leaf. -/
public def build (corners : CornerCrossings original row column depth) (axis : Fin 3) : ChartedCorners corners axis :=
  let first := DerivativeRanges.ofEquation (chartEquation axis equation) (chartLeaf seed axis)
  ofJet corners axis first (PolynomialJet.ofRanges first)

/-- Read a rotated corner coordinate as the same original coordinate at its stored occurrence. -/
public theorem point_coordinate (saved : ChartedCorners corners axis) (slot : Fin 4) (coordinate : Fin 3) :
    spatialCoordinate (saved.points.get slot).val coordinate =
      (corners.get slot).point ((coordinateOrder axis).forward coordinate) := by
  rw [saved.points_eq, chartPoint_coordinate, corners.point_coordinate]

/-- Read the rotated anchor coordinate as the same original cached sample coordinate. -/
public theorem anchor_coordinate (saved : ChartedCorners corners axis) (coordinate : Fin 3) :
    spatialCoordinate saved.anchor.val coordinate = anchorPoint original row column
      ((coordinateOrder axis).forward coordinate) := by
  rw [saved.anchor_eq, chartPoint_coordinate, originalAnchor_coordinate]

/-- The chart gradient on an actual chart leaf reads the same three original ambient derivative entries. -/
private theorem gradient_read (saved : ChartedCorners corners axis) (point : Vector3 Rational)
    (originalPoint : Fin 3 → Rational) (reads : ∀ i, spatialCoordinate point i = originalPoint i) :
    PolynomialJet.gradient saved.first 2 (spatialCoordinate (chartPoint axis point)) =
      ⟨originalNormal original.first originalPoint (graphAxes axis).t,
        originalNormal original.first originalPoint (graphAxes axis).r,
        originalNormal original.first originalPoint axis⟩ := by
  let source := input.partition.leaves.get (divNat seed.cell)
  let charted := DerivativeRanges.ofEquation (chartEquation axis equation) (chartBox axis source)
  have same : PolynomialJet.gradient saved.first 2 (spatialCoordinate (chartPoint axis point)) =
      PolynomialJet.gradient charted 2 (spatialCoordinate (chartPoint axis point)) := by
    rw [PolynomialJet.gradient_original, PolynomialJet.gradient_original]
  rw [same, chartGradient axis original.first charted, PolynomialJet.gradient_original]
  apply Vector3.ext
  · change (equation.coordinateDerivative (graphAxes axis).t).eval (spatialCoordinate point) =
      originalNormal original.first originalPoint (graphAxes axis).t
    rw [originalNormal_eq]
    exact ((equation.coordinateDerivative (graphAxes axis).t).eval_congr _ _ reads)
  · change (equation.coordinateDerivative (graphAxes axis).r).eval (spatialCoordinate point) =
      originalNormal original.first originalPoint (graphAxes axis).r
    rw [originalNormal_eq]
    exact ((equation.coordinateDerivative (graphAxes axis).r).eval_congr _ _ reads)
  · change (equation.coordinateDerivative axis).eval (spatialCoordinate point) =
      originalNormal original.first originalPoint axis
    rw [originalNormal_eq]
    exact ((equation.coordinateDerivative axis).eval_congr _ _ reads)

/-- The chart pivot at a perimeter sample is its original selected ambient derivative. -/
public theorem pivot_eq (saved : ChartedCorners corners axis) (slot : Fin 4) :
    (PolynomialJet.gradient saved.first 2 (spatialCoordinate (saved.points.get slot).val)).s =
      originalNormal original.first (corners.get slot).point axis := by
  rw [saved.points_eq, saved.gradient_read (corners.point slot) _ (corners.point_coordinate slot)]

/-- The charted anchor gradient reads the same original three derivative entries in cyclic order. -/
public theorem anchorGradient_eq (saved : ChartedCorners corners axis) :
    PolynomialJet.gradient saved.first 2 (spatialCoordinate saved.anchor.val) =
      PolynomialJet.gradient original.first axis (anchorPoint original row column) := by
  rw [saved.anchor_eq, saved.gradient_read _ _ (originalAnchor_coordinate original row column),
    PolynomialJet.gradient_original]
  repeat rw [originalNormal_eq]

/-- The charted anchor has the original selected ambient derivative in the third coordinate. -/
private theorem anchorPivot_eq (saved : ChartedCorners corners axis) :
    (PolynomialJet.gradient saved.first 2 (spatialCoordinate saved.anchor.val)).s =
      spatialCoordinate (PolynomialJet.gradient original.first 2 (anchorPoint original row column)) axis := by
  rw [saved.anchor_eq, saved.gradient_read _ _ (originalAnchor_coordinate original row column)]
  change originalNormal original.first (anchorPoint original row column) axis = _
  rw [originalNormal_eq, PolynomialJet.gradient_original]
  exact (spatialCoordinate_assembled
    (fun coordinate => (equation.coordinateDerivative coordinate).eval (anchorPoint original row column))
    axis).symm

/-- The rotated point has the same original polynomial residual as its actual source corner. -/
public theorem residual_eq (saved : ChartedCorners corners axis) (slot : Fin 4) :
    (chartEquation axis equation).eval (spatialCoordinate (saved.points.get slot).val) =
      equation.eval (corners.get slot).point := by
  rw [saved.points_eq, chartEquation_eval]
  exact equation.eval_congr _ _ (corners.point_coordinate slot)

/-- The actual nonlinear projected ray at an original perimeter occurrence. -/
@[expose] public def ray (saved : ChartedCorners corners axis) (slot : Fin 4) : Point Rational :=
  projectiveCoordinates (PolynomialJet.gradient saved.first 2 (spatialCoordinate (saved.points.get slot).val))

/-- The continued ray is exactly the original retained dominant-chart reading. -/
public theorem ray_eq (saved : ChartedCorners corners axis) (image : ProjectiveImage original row column)
    (sameAxis : image.chart.axis = axis) (slot : Fin 4) :
    saved.ray slot = image.chart.read (originalNormal original.first (corners.get slot).point) := by
  rw [ray, saved.points_eq, saved.gradient_read (corners.point slot) _ (corners.point_coordinate slot),
    projectiveCoordinates_eq, DominantChart.read, sameAxis]

/-- The original anchor ray agrees with the selected dominant chart at the same sample. -/
private theorem anchorRay_eq (saved : ChartedCorners corners axis) (image : ProjectiveImage original row column)
    (sameAxis : image.chart.axis = axis) :
    projectiveCoordinates (PolynomialJet.gradient saved.first 2 (spatialCoordinate saved.anchor.val)) =
      image.chart.point := by
  have coordinate (a : Fin 3) : spatialCoordinate image.anchor a =
      originalNormal original.first (anchorPoint original row column) a := by
    rw [image.anchor_eq, PolynomialJet.gradient_original, originalNormal_eq]
    rw [show (graphAxes 2).t = 0 by decide +kernel, show (graphAxes 2).r = 1 by decide +kernel]
    exact spatialCoordinate_assembled
      (fun direction => (equation.coordinateDerivative direction).eval (anchorPoint original row column)) a
  rw [saved.anchorGradient_eq, image.chart.point_eq_ratios, projectiveCoordinates_eq, sameAxis,
    PolynomialJet.gradient_original]
  dsimp only
  repeat rw [coordinate]
  repeat rw [originalNormal_eq]

/-- Both actual normal chord components are paid by the retained positive-pivot image radius. -/
public theorem normalChord_le_imageRadius (saved : ChartedCorners corners axis)
    (image : ProjectiveImage original row column) (sameAxis : image.chart.axis = axis)
    (positive : 0 < image.pivotFloor) (late : spatialDepth ≤ depth) (slot : Fin 4) :
    let chord := normalChord saved.first (spatialCoordinate saved.anchor.val)
      (spatialCoordinate (saved.points.get slot).val)
    ratAbs chord.x ≤ image.radius ∧ ratAbs chord.y ≤ image.radius := by
  let inside := cornerParameter_inside (original.parameterBox row column) slot
  let query := corners.get slot
  have shifted := image.chart.read_shift_le_of_floor (image.paid inside query late) positive
    (image.preservesPivot positive inside query late).1
  rw [← saved.ray_eq image sameAxis slot, ← saved.anchorRay_eq image sameAxis] at shifted
  dsimp only [normalChord]
  rw [slope_eq_neg_projective, slope_eq_neg_projective]
  change ratAbs (-(saved.ray slot).x -
      -(projectiveCoordinates (PolynomialJet.gradient saved.first 2 (spatialCoordinate saved.anchor.val))).x) ≤
        image.radius ∧
    ratAbs (-(saved.ray slot).y -
      -(projectiveCoordinates (PolynomialJet.gradient saved.first 2 (spatialCoordinate saved.anchor.val))).y) ≤
        image.radius
  let initial := projectiveCoordinates (PolynomialJet.gradient saved.first 2 (spatialCoordinate saved.anchor.val))
  rw [show -(saved.ray slot).x - -initial.x = -((saved.ray slot).x - initial.x) by ring1,
    show -(saved.ray slot).y - -initial.y = -((saved.ray slot).y - initial.y) by ring1,
    Bounds.Abs.abs_neg_direct, Bounds.Abs.abs_neg_direct]
  exact shifted

/-- The whole-cell pivot floor and signed sheet are retained at each actual charted corner. -/
public theorem pivotSign (saved : ChartedCorners corners axis) (image : ProjectiveImage original row column)
    (sameAxis : image.chart.axis = axis) (positive : 0 < image.pivotFloor) (late : spatialDepth ≤ depth)
    (slot : Fin 4) :
    let pivot := (PolynomialJet.gradient saved.first 2 (spatialCoordinate (saved.points.get slot).val)).s
    image.pivotFloor ≤ ratAbs pivot ∧
      (0 < pivot ↔ 0 < spatialCoordinate image.anchor image.chart.axis) := by
  dsimp only
  rw [saved.pivot_eq, ← sameAxis]
  exact image.preservesPivot positive (cornerParameter_inside _ slot) (corners.get slot) late

/-- The whole-cell pivot floor certifies that this original projected ray is defined. -/
public theorem regular (saved : ChartedCorners corners axis) (image : ProjectiveImage original row column)
    (sameAxis : image.chart.axis = axis) (positive : 0 < image.pivotFloor) (late : spatialDepth ≤ depth)
    (slot : Fin 4) :
    (PolynomialJet.gradient saved.first 2 (spatialCoordinate (saved.points.get slot).val)).s ≠ 0 := by
  have floor := (saved.pivotSign image sameAxis positive late slot).1
  intro vanished
  rw [vanished, Bounds.Abs.abs_of_nonnegative (le_rfl : (0 : Rational) ≤ 0)] at floor
  exact positive.2 floor

/-- The original named sheet sign is the actual retained source pivot sign at every compared corner. -/
public theorem originalPivotSign (source : ChartedCorners corners axis) {base : Point Rational}
    {system : NormalEquations (chartEquation axis equation) base} (name : NamedPreimage system (chartLeaf seed axis))
    (image : ProjectiveImage original row column) (sameAxis : image.chart.axis = axis)
    (positive : 0 < image.pivotFloor) (late : spatialDepth ≤ depth) (slot : Fin 4) :
    name.positiveRay = true ↔ 0 < spatialCoordinate image.anchor image.chart.axis := by
  have named := name.positiveRay_eq (source.points.get slot).property
  rw [system.pivot_eq, ← PolynomialJet.gradient_pivot] at named
  rw [named]
  exact (show decide (0 < (PolynomialJet.gradient source.first 2 (spatialCoordinate
    (source.points.get slot).val)).s) = true ↔ _ from
      ⟨of_decide_eq_true, decide_eq_true⟩).trans (source.pivotSign image sameAxis positive late slot).2

/-- The projective Jacobian of the original equation at the retained charted anchor. -/
public def jacobian (saved : ChartedCorners corners axis) : Rational :=
  let center := spatialCoordinate saved.anchor.val
  projectiveGraphJacobian (PolynomialJet.gradient saved.first 2 center) (saved.jet.hessian 2 center)

/-- The charted Jacobian reads the original ambient gradient and Hessian at the original stored center. -/
public theorem jacobian_eq_original (saved : ChartedCorners corners axis) :
    saved.jacobian = projectiveGraphJacobian
      (PolynomialJet.gradient original.first axis (anchorPoint original row column))
      (original.jet.hessian axis (anchorPoint original row column)) := by
  let point := originalAnchor original row column
  let env := spatialCoordinate (chartPoint axis point)
  let leaf := input.partition.leaves.get (divNat seed.cell)
  let charted := DerivativeRanges.ofEquation (chartEquation axis equation) (chartBox axis leaf)
  let jet := PolynomialJet.ofRanges charted
  have chartFirst : PolynomialJet.gradient saved.first 2 env = PolynomialJet.gradient charted 2 env := by
    rw [PolynomialJet.gradient_original, PolynomialJet.gradient_original]
  have chartSecond : saved.jet.hessian 2 env = jet.hessian 2 env := by
    rw [PolynomialJet.hessian_original, PolynomialJet.hessian_original]
  have first (coordinate : Fin 3) :=
    (equation.coordinateDerivative coordinate).eval_congr (spatialCoordinate point) (anchorPoint original row column)
      (originalAnchor_coordinate original row column)
  have second (a b : Fin 3) :=
    ((equation.coordinateDerivative a).coordinateDerivative b).eval_congr
      (spatialCoordinate point) (anchorPoint original row column) (originalAnchor_coordinate original row column)
  have readFirst : PolynomialJet.gradient original.first axis (spatialCoordinate point) =
      PolynomialJet.gradient original.first axis (anchorPoint original row column) := by
    rw [PolynomialJet.gradient_original, PolynomialJet.gradient_original]
    exact Vector3.ext (first _) (first _) (first _)
  have readSecond : original.jet.hessian axis (spatialCoordinate point) =
      original.jet.hessian axis (anchorPoint original row column) := by
    rw [PolynomialJet.hessian_original, PolynomialJet.hessian_original]
    exact Matrix3.ext (second _ _) (second _ _) (second _ _) (second _ _) (second _ _) (second _ _)
      (second _ _) (second _ _) (second _ _)
  unfold jacobian
  rw [saved.anchor_eq]
  change projectiveGraphJacobian (PolynomialJet.gradient saved.first 2 env) (saved.jet.hessian 2 env) = _
  rw [chartFirst, chartSecond, chartGradient axis original.first charted, chartHessian axis original.jet jet,
    readFirst, readSecond]

/-- The doubled signed physical area of this original perimeter triangle in the selected chart. -/
@[expose] public def doubledPhysicalTriangle (saved : ChartedCorners corners axis) (slot : Fin 4) : Rational :=
  let center := spatialCoordinate saved.anchor.val
  chordDeterminant (graphChord center (spatialCoordinate (saved.points.get slot).val))
    (graphChord center (spatialCoordinate (saved.points.get (next slot)).val))

/-- The original ordered perimeter's doubled area in this chart's physical plane. -/
public def physicalArea (saved : ChartedCorners corners axis) : Rational :=
  sumFin saved.doubledPhysicalTriangle

/-- The charted physical area is the retained ordered sum of the original charted chords. -/
public theorem physicalArea_eq (saved : ChartedCorners corners axis) :
    let center := spatialCoordinate saved.anchor.val
    saved.physicalArea = sumFin (fun slot : Fin 4 => chordDeterminant
      (graphChord center (spatialCoordinate (saved.points.get slot).val))
      (graphChord center (spatialCoordinate (saved.points.get (next slot)).val))) := (rfl)

/-- The doubled signed projected area of this exact original radial triangle. -/
@[expose] public def doubledProjectedTriangle (saved : ChartedCorners corners axis) (slot : Fin 4) : Rational :=
  let center := spatialCoordinate saved.anchor.val
  normalChordArea saved.first center (spatialCoordinate (saved.points.get slot).val)
    (spatialCoordinate (saved.points.get (next slot)).val)

/-- The original nonlinear projected normal fan, in the cyclic chart of its actual pivot. -/
public def projectedArea (saved : ChartedCorners corners axis) : Rational :=
  sumFin saved.doubledProjectedTriangle

/-- Read this actual original doubled triangle area from the retained nonlinear projected rays. -/
public theorem doubledProjectedTriangle_eq (saved : ChartedCorners corners axis) (slot : Fin 4) :
    let center := projectiveCoordinates (PolynomialJet.gradient saved.first 2 (spatialCoordinate saved.anchor.val))
    let chord (point : Point Rational) : Point Rational := ⟨point.x - center.x, point.y - center.y⟩
    saved.doubledProjectedTriangle slot =
      chordDeterminant (chord (saved.ray slot)) (chord (saved.ray (next slot))) := by
  dsimp only [doubledProjectedTriangle, normalChordArea, normalChord, ray]
  repeat rw [slope_eq_neg_projective]
  dsimp only [chordDeterminant]
  ring1

/-- Projected area uses exactly the same ordered rays sent to the nonlinear inverse reader. -/
public theorem projectedArea_eq (saved : ChartedCorners corners axis) :
    let center := projectiveCoordinates (PolynomialJet.gradient saved.first 2 (spatialCoordinate saved.anchor.val))
    let chord (point : Point Rational) : Point Rational := ⟨point.x - center.x, point.y - center.y⟩
    saved.projectedArea = sumFin (fun slot : Fin 4 => chordDeterminant (chord (saved.ray slot))
      (chord (saved.ray (next slot)))) :=
  sumFin_congr saved.doubledProjectedTriangle_eq

/-- The Taylor error of the actual charted triangle, using both original endpoint residuals. -/
public def chordAllowance (saved : ChartedCorners corners axis) (image : ProjectiveImage original row column)
    (slot : Fin 4) : Rational :=
  let center := spatialCoordinate saved.anchor.val
  let residual := ratAbs ((chartEquation axis equation).eval center)
  let radius := ambientRadius seed
  let diameter := coordinateMotion seed spatialDepth
  let first := spatialCoordinate (saved.points.get slot).val
  let last := spatialCoordinate (saved.points.get (next slot)).val
  normalChordAllowance saved.jet center first last radius diameter image.pivotFloor
    (ratAbs ((chartEquation axis equation).eval first) + residual)
    (ratAbs ((chartEquation axis equation).eval last) + residual)

/-- A nonlinear chord's two original polynomial residuals have the exact squared dyadic rate. -/
public theorem chordResidual_le_square (saved : ChartedCorners corners axis)
    (early : spatialDepth + spatialDepth ≤ extraDepth) (late : spatialDepth + spatialDepth ≤ depth) (slot : Fin 4) :
    ratAbs ((chartEquation axis equation).eval (spatialCoordinate (saved.points.get slot).val)) +
      ratAbs ((chartEquation axis equation).eval (spatialCoordinate saved.anchor.val)) ≤
      ((original.cornerLift row column slot).attempt.slope.magnitude +
        ((original.samples.get row).get column).lift.attempt.slope.magnitude) *
        ((1 / 2 : Rational) ^ spatialDepth) ^ 2 := by
  let current := corners.get slot
  let anchor := (original.samples.get row).get column
  have anchorRead : (chartEquation axis equation).eval (spatialCoordinate saved.anchor.val) =
      anchor.crossing.bracket.lowerValue := by
    rw [saved.anchor_eq, chartEquation_eval]
    exact (equation.eval_congr _ _ (originalAnchor_coordinate original row column)).trans anchor.crossing.value_eq.symm
  rw [saved.residual_eq, ← current.value_eq, anchorRead]
  have last := current.residual_abs_le_halfPower (spatialDepth + spatialDepth) late
  have first := anchor.crossing.residual_abs_le_halfPower (spatialDepth + spatialDepth)
    (early.trans (Nat.le_add_left extraDepth anchor.lift.interiorDepth))
  refine (Arithmetic.add_le_add_direct last first).trans_eq ?_
  rw [pow_add, pow_two]
  ring1

/-- The actual slope budget is paid by the same anchor's coarse budget times squared dyadic width. -/
public theorem chordSlopeBudget_le_square (saved : ChartedCorners corners axis)
    (image : ProjectiveImage original row column) (positive : 0 < image.pivotFloor)
    (early : spatialDepth + spatialDepth ≤ extraDepth) (late : spatialDepth + spatialDepth ≤ depth) (slot : Fin 4) :
    let center := spatialCoordinate saved.anchor.val
    let residual := ratAbs ((chartEquation axis equation).eval (spatialCoordinate (saved.points.get slot).val)) +
      ratAbs ((chartEquation axis equation).eval center)
    let coefficient := (original.cornerLift row column slot).attempt.slope.magnitude +
      ((original.samples.get row).get column).lift.attempt.slope.magnitude
    let coarse := Graph.slopeSampleBudget saved.jet 2 center (ambientRadius seed) (coordinateMotion seed 0)
      image.pivotFloor coefficient
    let actual := Graph.slopeSampleBudget saved.jet 2 center (ambientRadius seed) (coordinateMotion seed spatialDepth)
      image.pivotFloor residual
    actual.x ≤ coarse.x * ((1 / 2 : Rational) ^ spatialDepth) ^ 2 ∧
      actual.y ≤ coarse.y * ((1 / 2 : Rational) ^ spatialDepth) ^ 2 := by
  dsimp only
  have paid := Graph.slopeSampleBudget_mono_residual saved.jet 2 (spatialCoordinate saved.anchor.val)
    (ambientRadius seed) (coordinateMotion seed spatialDepth) image.pivotFloor positive
    (saved.chordResidual_le_square early late slot)
  dsimp only at paid
  rw [coordinateMotion_eq_coarse_mul, Graph.slopeSampleBudget_scale] at paid
  rw [coordinateMotion_eq_coarse_mul]
  exact paid

/-- The four original charted Taylor errors, retaining both endpoint residuals and the original pivot floor. -/
public def allowance (saved : ChartedCorners corners axis) (image : ProjectiveImage original row column) : Rational :=
  sumFin (saved.chordAllowance image)

/-- The allowance sums the four exact individual triangle errors in original order. -/
public theorem allowance_eq (saved : ChartedCorners corners axis) (image : ProjectiveImage original row column) :
    saved.allowance image = sumFin (saved.chordAllowance image) := (rfl)

/-- The original chart pivot floor also pays the selected derivative at the actual retained center. -/
public theorem anchorPivotFloor (saved : ChartedCorners corners axis) (image : ProjectiveImage original row column)
    (sameAxis : image.chart.axis = axis) :
    image.pivotFloor ≤ ratAbs (PolynomialJet.gradient saved.first 2 (spatialCoordinate saved.anchor.val)).s := by
  rw [saved.anchorPivot_eq, ← sameAxis]
  change image.pivotFloor ≤ ratAbs (spatialCoordinate
    (PolynomialJet.gradient original.first 2 ((original.samples.get row).get column).crossing.point)
      image.chart.axis)
  rw [← image.anchor_eq]
  exact image.pivotFloor_le_anchor

/-- The actual charted perimeter chord pays the original cell motion on every original coordinate. -/
public theorem chordMotion (saved : ChartedCorners corners axis)
    (early : spatialDepth ≤ extraDepth) (late : spatialDepth ≤ depth) (slot : Fin 4) (coordinate : Fin 3) :
    ratAbs (spatialCoordinate (saved.points.get slot).val coordinate -
      spatialCoordinate saved.anchor.val coordinate) ≤ coordinateMotion seed spatialDepth := by
  rw [saved.point_coordinate, saved.anchor_coordinate]
  exact original.cellLift_gap_le row column early (cornerParameter_inside _ slot) (corners.get slot) late _

/-- Common bounds on the actual cyclic graph data pay the original four chord errors cubically. -/
public theorem allowance_le_dyadic_cube (saved : ChartedCorners corners axis)
    (image : ProjectiveImage original row column) (sameAxis : image.chart.axis = axis)
    (positive : 0 < image.pivotFloor)
    (early : spatialDepth + spatialDepth ≤ extraDepth) (late : spatialDepth + spatialDepth ≤ depth)
    {linear quadratic : Rational} (quadraticNonnegative : 0 ≤ quadratic)
    (projection : image.radius ≤ linear * (1 / 2 : Rational) ^ spatialDepth) :
    let center := spatialCoordinate saved.anchor.val
    let gradient := PolynomialJet.gradient saved.first 2 center
    let matrix := Graph.hessian gradient.s (saved.jet.hessian 2 center) (Graph.slope gradient)
    let radius := ambientRadius seed
    let coarse := coordinateMotion seed 0
    let coefficient (slot : Fin 4) := (original.cornerLift row column slot).attempt.slope.magnitude +
      ((original.samples.get row).get column).lift.attempt.slope.magnitude
    (ratAbs matrix.a + ratAbs matrix.b) * coarse ≤ linear →
    (∀ slot,
      let budget := Graph.slopeSampleBudget saved.jet 2 center radius coarse
        image.pivotFloor (coefficient slot)
      budget.x ≤ quadratic ∧ budget.y ≤ quadratic) →
    saved.allowance image ≤ 16 * linear * quadratic * ((1 / 2 : Rational) ^ spatialDepth) ^ 3 := by
  dsimp only
  intro hessianBound budgetBound
  let half := (1 / 2 : Rational) ^ spatialDepth
  let center := spatialCoordinate saved.anchor.val
  let point (slot : Fin 4) := spatialCoordinate (saved.points.get slot).val
  let gradient := PolynomialJet.gradient saved.first 2 center
  let matrix := Graph.hessian gradient.s (saved.jet.hessian 2 center) (Graph.slope gradient)
  let motion := coordinateMotion seed spatialDepth
  let residual (slot : Fin 4) := ratAbs ((chartEquation axis equation).eval (point slot)) +
    ratAbs ((chartEquation axis equation).eval center)
  let error (slot : Fin 4) := Graph.slopeSampleBudget saved.jet 2 center (ambientRadius seed) motion
    image.pivotFloor (residual slot)
  have halfNonnegative : 0 ≤ half := Arithmetic.pow_nonneg_direct (by decide +kernel) _
  have earlyDepth := (Nat.le_add_right spatialDepth spatialDepth).trans early
  have lateDepth := (Nat.le_add_right spatialDepth spatialDepth).trans late
  have predicted (slot : Fin 4) :
      let chord := graphChord center (point slot)
      ratAbs (Graph.hessianPrediction matrix chord.x chord.y).x ≤ linear * half := by
    dsimp only [Graph.hessianPrediction]
    have x := saved.chordMotion earlyDepth lateDepth slot 0
    have y := saved.chordMotion earlyDepth lateDepth slot 1
    apply (Bounds.Abs.abs_add_le_direct _ _).trans
    rw [Bounds.Abs.abs_mul_direct, Bounds.Abs.abs_mul_direct]
    have bound := Arithmetic.add_le_add_direct
      (Arithmetic.mul_le_mul_of_nonneg_left_direct x (Arithmetic.abs_nonneg_direct matrix.a))
      (Arithmetic.mul_le_mul_of_nonneg_left_direct y (Arithmetic.abs_nonneg_direct matrix.b))
    apply bound.trans
    rw [show ratAbs matrix.a * motion + ratAbs matrix.b * motion =
      (ratAbs matrix.a + ratAbs matrix.b) * motion by ring1]
    unfold motion
    rw [coordinateMotion_eq_coarse_mul,
      show (ratAbs matrix.a + ratAbs matrix.b) * (coordinateMotion seed 0 * half) =
        ((ratAbs matrix.a + ratAbs matrix.b) * coordinateMotion seed 0) * half by ring1]
    exact Arithmetic.mul_le_mul_of_nonneg_right_direct hessianBound halfNonnegative
  have budget (slot : Fin 4) : (error slot).x ≤ quadratic * half ^ 2 ∧ (error slot).y ≤ quadratic * half ^ 2 := by
    have localBound := saved.chordSlopeBudget_le_square image positive early late slot
    have scaled := budgetBound slot
    exact ⟨localBound.1.trans (Arithmetic.mul_le_mul_of_nonneg_right_direct scaled.1
        (Arithmetic.sq_nonneg_direct half)),
      localBound.2.trans (Arithmetic.mul_le_mul_of_nonneg_right_direct scaled.2 (Arithmetic.sq_nonneg_direct half))⟩
  have chord (slot : Fin 4) : saved.chordAllowance image slot ≤ 4 * linear * quadratic * half ^ 3 := by
    unfold chordAllowance
    apply normalChordAllowance_le_cubic _ _ _ _ _ _ _ _ _ quadraticNonnegative
    · exact (saved.normalChord_le_imageRadius image sameAxis positive lateDepth slot).2.trans projection
    · exact (saved.normalChord_le_imageRadius image sameAxis positive lateDepth (next slot)).2.trans projection
    · exact predicted slot
    · exact predicted (next slot)
    · exact budget slot
    · exact budget (next slot)
  rw [saved.allowance_eq]
  calc
    _ ≤ sumFin (fun _ : Fin 4 => 4 * linear * quadratic * half ^ 3) := sumFin_le chord
    _ = _ := by rw [sum_constant, show ((4 : Nat) : Rational) = 4 by decide +kernel]; ring1

/-- One original signed projected triangle is paid against the local linear Jacobian before cancellation. -/
public theorem abs_doubledProjectedTriangle_sub_jacobian_le (saved : ChartedCorners corners axis)
    (image : ProjectiveImage original row column) (sameAxis : image.chart.axis = axis)
    (positive : 0 < image.pivotFloor) (early : spatialDepth ≤ extraDepth) (late : spatialDepth ≤ depth) (slot : Fin 4) :
    ratAbs (saved.doubledProjectedTriangle slot - saved.jacobian * saved.doubledPhysicalTriangle slot) ≤
      saved.chordAllowance image slot := by
  have magnitude (coordinate : Fin 3) :
      ((chartLeaf seed axis).axis coordinate).magnitude ≤ ambientRadius seed := by
    have read := (chartPartition axis input.partition).leaf_axes (divNat seed.cell) coordinate
    change (chartLeaf seed axis).axis coordinate =
      (input.partition.leaves.get (divNat seed.cell)).axis ((coordinateOrder axis).forward coordinate) at read
    rw [read]
    exact axisMagnitude_le_ambientRadius seed ((coordinateOrder axis).forward coordinate)
  exact abs_normalChordArea_sub_le saved.jet saved.anchor.property (saved.points.get slot).property
    (saved.points.get (next slot)).property magnitude (saved.chordMotion early late slot)
    (saved.chordMotion early late (next slot)) le_rfl le_rfl le_rfl positive (saved.anchorPivotFloor image sameAxis)
    (saved.pivotSign image sameAxis positive late slot).1 (saved.pivotSign image sameAxis positive late (next slot)).1

/-- The original nonlinear normal fan pays its forward Jacobian comparison in the actual selected chart. -/
public theorem abs_projectedArea_sub_jacobian_le (saved : ChartedCorners corners axis)
    (image : ProjectiveImage original row column) (sameAxis : image.chart.axis = axis)
    (positive : 0 < image.pivotFloor) (early : spatialDepth ≤ extraDepth) (late : spatialDepth ≤ depth) :
    ratAbs (saved.projectedArea - saved.jacobian * saved.physicalArea) ≤ saved.allowance image := by
  unfold projectedArea physicalArea allowance
  rw [← sumFin_mul_left, ← sumFin_sub]
  exact (abs_sumFin_le _).trans
    (sumFin_le (saved.abs_doubledProjectedTriangle_sub_jacobian_le image sameAxis positive early late))

end ChartedCorners

variable {axis : Fin 3} {base : Point Rational}
  {system : NormalEquations (chartEquation axis equation) base}
  {census : Named system (chartPartition axis input.partition).partition}
  {name : NamedPreimage system (chartLeaf seed axis)}

set_option genInjectivity false in
/-- The actual chart inverse readings at the same ordered nonlinear source rays.

The leaf transport fixes the original spatial occurrence of the name.
Each inverse point is retained once through the actual continuation reader
at the original charted corner's projected ray.
-/
public structure ChartedInverse (source : ChartedCorners corners axis) (continued : Named.Continuation census)
    (same : census.leaf (chartLeafIndex seed axis) = .inr name) (request : Rational) where
  /-- Every actual original nonlinear ray belongs to the same retained total inverse target. -/
  covered : ∀ slot, continued.target.Contains ⟨(source.ray slot).x, (source.ray slot).y⟩
  /-- The retained inverse samples rest in the original face leaf's chart. -/
  points : DependentVector fun _ : Fin 4 =>
    {value : Vector3 Rational // (chartLeaf seed axis).Contains (spatialCoordinate value)}
  /-- Each actual inverse sample uses the same covering evidence, name, and request. -/
  points_eq : ∀ slot, points.get slot = continued.read (covered slot) same request

namespace ChartedInverse

variable {source : ChartedCorners corners axis} {continued : Named.Continuation census}
  {same : census.leaf (chartLeafIndex seed axis) = .inr name} {request : Rational}

/-- Run the actual inverse reader once per original projected ray in the selected cyclic chart. -/
public def build (source : ChartedCorners corners axis) (image : ProjectiveImage original row column)
    (sameAxis : image.chart.axis = axis) (positive : 0 < image.pivotFloor) (late : spatialDepth ≤ depth)
    (continued : Named.Continuation census) (same : census.leaf (chartLeafIndex seed axis) = .inr name)
    (fits : (image.imageBox positive).Refines continued.target) (request : Rational) :
    ChartedInverse source continued same request :=
  let covered (slot : Fin 4) : continued.target.Contains ⟨(source.ray slot).x, (source.ray slot).y⟩ := by
    rw [source.ray_eq image sameAxis]
    exact fits.contains (image.contains positive (cornerParameter_inside _ slot) (corners.get slot) late)
  let point := fun slot => continued.read (covered slot) same request
  ⟨covered, DependentVector.ofFn point, DependentVector.ofFn_get point⟩

/-- Recover the original ambient reading of an actual inverse at its original perimeter slot. -/
@[expose] public def ambientReading (saved : ChartedInverse source continued same request) (slot : Fin 4) :
    Vector3 Rational :=
  ambientPoint axis (saved.points.get slot).val

/-- The actual inverse reconstructs a point of the same original ambient face leaf. -/
public theorem ambient_inside (saved : ChartedInverse source continued same request) (slot : Fin 4) :
    (input.partition.leaves.get (divNat seed.cell)).Contains (spatialCoordinate (saved.ambientReading slot)) := by
  apply (chartPartition_leaf_contains axis input.partition (divNat seed.cell) (saved.ambientReading slot)).mp
  rw [ambientReading, chartPoint_ambientPoint]
  exact (saved.points.get slot).property

/-- The actual original level residual and the retained inverse request pay the chart offset. -/
public def error (saved : ChartedInverse source continued same request) (slot : Fin 4) : Rational :=
  let localSheet := continued.sheet same
  let member := continued.sheet_contains same (saved.covered slot)
  (localSheet.certify member).correctionMagnitude *
    (ratAbs (equation.eval (corners.get slot).point) + request) / (1 - localSheet.rate)

/-- Compare the original source and inverse in each corresponding coordinate of their actual chart. -/
public theorem point_gap_le (saved : ChartedInverse source continued same request)
    (image : ProjectiveImage original row column) (sameAxis : image.chart.axis = axis)
    (positive : 0 < image.pivotFloor) (late : spatialDepth ≤ depth) (paid : 0 < request)
    (slot : Fin 4) (coordinate : Fin 3) :
    ratAbs (spatialCoordinate (saved.points.get slot).val coordinate -
      spatialCoordinate (source.points.get slot).val coordinate) ≤ saved.error slot := by
  rw [saved.points_eq, continued.read_eq_sheet]
  have compared := (continued.sheet same).abs_read_sub_projected_le source.first (source.points.get slot).property
    (source.regular image sameAxis positive late slot) (continued.sheet_contains same (saved.covered slot))
    paid coordinate
  rw [source.residual_eq] at compared
  exact compared

/-- The same paid coordinate gap holds in the original ambient order. -/
public theorem ambient_gap_le (saved : ChartedInverse source continued same request)
    (image : ProjectiveImage original row column) (sameAxis : image.chart.axis = axis)
    (positive : 0 < image.pivotFloor) (late : spatialDepth ≤ depth) (paid : 0 < request)
    (slot : Fin 4) (coordinate : Fin 3) :
    ratAbs (spatialCoordinate (saved.ambientReading slot) coordinate - (corners.get slot).point coordinate) ≤
      saved.error slot := by
  rw [ambientReading, ambientPoint_coordinate]
  have compared := saved.point_gap_le image sameAxis positive late paid slot
    ((coordinateOrder axis).backward coordinate)
  rw [source.point_coordinate, (coordinateOrder axis).forward_backward] at compared
  exact compared

/-- The actual inverse fan's physical area uses the same charted anchor and original perimeter order. -/
public def physicalArea (saved : ChartedInverse source continued same request) : Rational :=
  let center := spatialCoordinate source.anchor.val
  sumFin fun slot : Fin 4 =>
    chordDeterminant (graphChord center (spatialCoordinate (saved.points.get slot).val))
      (graphChord center (spatialCoordinate (saved.points.get (next slot)).val))

/-- The original paired inverse offsets pay the signed area discrepancy in the same chart. -/
public def areaAllowance (saved : ChartedInverse source continued same request) : Rational :=
  let center := spatialCoordinate source.anchor.val
  sumFin fun slot : Fin 4 =>
    let first := graphChord center (spatialCoordinate (saved.points.get slot).val)
    let last := graphChord center (spatialCoordinate (saved.points.get (next slot)).val)
    let sourceFirst := graphChord center (spatialCoordinate (source.points.get slot).val)
    let sourceLast := graphChord center (spatialCoordinate (source.points.get (next slot)).val)
    let firstError := saved.error slot
    let lastError := saved.error (next slot)
    chordDeterminantAllowance first last sourceFirst sourceLast ⟨firstError, firstError⟩ ⟨lastError, lastError⟩

/-- The actual forward and inverse physical fans have a paid area discrepancy in any cyclic chart. -/
public theorem abs_physicalArea_sub_le (saved : ChartedInverse source continued same request)
    (image : ProjectiveImage original row column) (sameAxis : image.chart.axis = axis)
    (positive : 0 < image.pivotFloor) (late : spatialDepth ≤ depth) (paid : 0 < request) :
    ratAbs (saved.physicalArea - source.physicalArea) ≤ saved.areaAllowance := by
  let center := spatialCoordinate source.anchor.val
  have gap (slot : Fin 4) (coordinate : Fin 3) :
      ratAbs ((spatialCoordinate (saved.points.get slot).val coordinate - center coordinate) -
        (spatialCoordinate (source.points.get slot).val coordinate - center coordinate)) ≤ saved.error slot := by
    rw [show (spatialCoordinate (saved.points.get slot).val coordinate - center coordinate) -
        (spatialCoordinate (source.points.get slot).val coordinate - center coordinate) =
      spatialCoordinate (saved.points.get slot).val coordinate -
        spatialCoordinate (source.points.get slot).val coordinate by ring1]
    exact saved.point_gap_le image sameAxis positive late paid slot coordinate
  unfold physicalArea ChartedCorners.physicalArea areaAllowance
  rw [← sumFin_sub]
  refine (abs_sumFin_le _).trans (sumFin_le fun slot => ?_)
  exact abs_chordDeterminant_sub_le (gap slot 0) (gap slot 1) (gap (next slot) 0) (gap (next slot) 1)

/-- The actual nonlinear normal fan pays its comparison to the actual inverse fan in the selected cyclic chart.

The Taylor contribution pays forward projection on the same original
source cell. The other contribution pays the finite inverse movement of
the same four original nonlinear target rays in the same named leaf.
-/
public theorem abs_projectedArea_sub_inverseJacobian_le (saved : ChartedInverse source continued same request)
    (image : ProjectiveImage original row column) (sameAxis : image.chart.axis = axis)
    (positive : 0 < image.pivotFloor) (early : spatialDepth ≤ extraDepth) (late : spatialDepth ≤ depth)
    (paid : 0 < request) :
    ratAbs (source.projectedArea - source.jacobian * saved.physicalArea) ≤
      source.allowance image + ratAbs source.jacobian * saved.areaAllowance := by
  have forward := source.abs_projectedArea_sub_jacobian_le image sameAxis positive early late
  have inverse := saved.abs_physicalArea_sub_le image sameAxis positive late paid
  rw [Bounds.Abs.abs_sub_comm_direct] at inverse
  rw [show source.projectedArea - source.jacobian * saved.physicalArea =
    (source.projectedArea - source.jacobian * source.physicalArea) +
      source.jacobian * (source.physicalArea - saved.physicalArea) by ring1]
  apply (Bounds.Abs.abs_add_le_direct _ _).trans
  rw [Bounds.Abs.abs_mul_direct]
  exact Arithmetic.add_le_add_direct forward
    (Arithmetic.mul_le_mul_of_nonneg_left_direct inverse (Arithmetic.abs_nonneg_direct _))

end ChartedInverse
end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift.CurvatureObservation.CornerCrossings
