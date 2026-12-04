module

public import Purelib.Geometry.Surfaces.Implicit.GaussMap.Census.Area
public import Purelib.Geometry.Surfaces.Implicit.GaussMap.Area.Quarter
import Purelib.Data.List.Rat.Linear
import Purelib.Data.List.Map
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Integration.Partition.Interval.Reading
import Purelib.Tactic.Ring

/-! # Original curvature and projective quarter area on the same finite inverse triangle -/

namespace Purelib.Geometry.Surfaces.Implicit.GaussMap.Census.Named.TriangleRead

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Data.Rat.Bounds.Abs (abs_add_le_direct abs_mul_direct)
open Purelib.Geometry.Plane (Point)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Rational renaming Box → RayBox
open Purelib.Geometry.Rational.Box.Content (boxContent boxContent_nonneg)
open Purelib.Integration.Partition renaming Interval → Cell
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

variable {equation : Sparse Rational 3} {ray : Point Rational} {box : Box}
variable {system : NormalEquations equation ray} {partition : box.Partition} {census : Named system partition}
variable {continued : Continuation census} {index : Fin partition.leaves.length}
variable {name : NamedPreimage system (partition.leaves.get index)} {same : census.leaf index = .inr name}
variable {cell : RayBox} {upper : Bool} {request : Rational}

/-- Read the original graph curvature against doubled signed horizontal area on the same auxiliary tags. -/
public def sourceQuarter (saved : TriangleRead continued same cell upper request)
    (jet : PolynomialJet (continued.sheet same).derivatives) (grid : QuarterPeriod.Quadrature) : Rational :=
  let gradient := saved.gradient
  let ambient := jet.hessian 2 (spatialCoordinate saved.points.t.val)
  let area := saved.doubledSourceArea
  Cell.taggedReading grid.cells (fun time => area * Implicit.periodDensity gradient ambient time)

/-- Read the original target cell area with the exact queried anchor and the unchanged quarter tags. -/
public def targetQuarter (cell : RayBox) (upper : Bool) (grid : QuarterPeriod.Quadrature) : Rational :=
  let point := (cellTriangle cell upper).t
  Cell.taggedReading grid.cells (fun time => boxContent cell * projectiveAreaSlice point time)

/-- Read the actual original density on the same retained quarter and inverse-source coordinates. -/
public theorem sourceQuarter_eq (saved : TriangleRead continued same cell upper request)
    (jet : PolynomialJet (continued.sheet same).derivatives) (grid : QuarterPeriod.Quadrature) :
    saved.sourceQuarter jet grid = Cell.taggedReading grid.cells (fun time => saved.doubledSourceArea *
      Implicit.periodDensity saved.gradient (jet.hessian 2 (spatialCoordinate saved.points.t.val)) time) :=
  (rfl)

/-- The target reading uses the exact content of the same grid cell at its selected anchor. -/
public theorem targetQuarter_eq (cell : RayBox) (upper : Bool) (grid : QuarterPeriod.Quadrature) :
    targetQuarter cell upper grid = Cell.taggedReading grid.cells (fun time =>
      boxContent cell * projectiveAreaSlice (cellTriangle cell upper).t time) := (rfl)

/-- The determinant allowance and actual anchor projection error pay the whole quarter comparison. -/
public def quarterAllowance (saved : TriangleRead continued same cell upper request)
    (jet : PolynomialJet (continued.sheet same).derivatives) : Rational :=
  2 * saved.areaAllowance jet +
    boxContent cell * projectiveAreaVariation (projectiveCoordinates saved.gradient) (cellTriangle cell upper).t

private theorem abs_weighted_sub_le {actual reference first last gap variation : Rational}
    (referenceNonneg : 0 ≤ reference) (firstNonneg : 0 ≤ first) (firstBound : first ≤ 2)
    (areaError : Fraction.abs (actual - reference) ≤ gap)
    (variationError : Fraction.abs (first - last) ≤ variation) :
    Fraction.abs (actual * first - reference * last) ≤ 2 * gap + reference * variation := by
  rw [show actual * first - reference * last = (actual - reference) * first + reference * (first - last) by ring1]
  apply (abs_add_le_direct _ _).trans
  rw [abs_mul_direct, abs_mul_direct, Bounds.Abs.abs_of_nonnegative firstNonneg,
    Bounds.Abs.abs_of_nonnegative referenceNonneg]
  exact (Arithmetic.add_le_add_direct
    ((Arithmetic.mul_le_mul_direct areaError firstBound firstNonneg
      ((Arithmetic.abs_nonneg_direct _).trans areaError)).trans_eq (by ring1))
    (Arithmetic.mul_le_mul_of_nonneg_left_direct variationError referenceNonneg))

/-- The actual original signed chord curvature reading approximates the target cell quarter reading.

Both readings use the same quarter tags. The source coefficient is the
actual graph period density at the same retained ambient inverse reading;
the target coefficient uses the exact grid anchor.
-/
public theorem abs_sourceQuarter_sub_targetQuarter_le (saved : TriangleRead continued same cell upper request)
    (jet : PolynomialJet (continued.sheet same).derivatives) (grid : QuarterPeriod.Quadrature)
    (positive : 0 < request) :
    Fraction.abs (saved.sourceQuarter jet grid - targetQuarter cell upper grid) ≤ saved.quarterAllowance jet := by
  let gradient := saved.gradient
  let ambient := jet.hessian 2 (spatialCoordinate saved.points.t.val)
  let actual := projectiveCoordinates gradient
  let requested := (cellTriangle cell upper).t
  let source := fun time => saved.doubledSourceArea * Implicit.periodDensity gradient ambient time
  let target := fun time => boxContent cell * projectiveAreaSlice requested time
  have error := saved.abs_jacobian_area_sub_le jet positive
  have atTag (tag : Cell) (belongs : tag ∈ grid.cells) :
      Fraction.abs (source tag.start - target tag.start) ≤ saved.quarterAllowance jet := by
    let time := tag.start
    have contained := (grid.contained belongs).1
    have bounds := projectiveAreaSlice_bounds actual time
    have variation := abs_projectiveAreaSlice_sub_le actual requested contained.1 contained.2
    dsimp only [source, target]
    rw [graphPeriodDensity_eq_projective _ _ _ saved.gradient_regular]
    rw [show saved.doubledSourceArea * (projectiveGraphJacobian gradient ambient * projectiveAreaSlice actual time) =
      (projectiveGraphJacobian gradient ambient * saved.doubledSourceArea) * projectiveAreaSlice actual time by ring1]
    exact abs_weighted_sub_le (boxContent_nonneg cell) bounds.1.le bounds.2 error variation
  have sum := grid.chain.weightedReading_sub_le grid.ordered (fun tag => source tag.start)
    (fun tag => target tag.start) atTag
  rw [show (1 : Rational) - 0 = 1 by decide +kernel, Fraction.Field.one_mul] at sum
  exact sum

/-- The sign of the original graph Jacobian at the retained source anchor. -/
public def orientationWeight (saved : TriangleRead continued same cell upper request)
    (jet : PolynomialJet (continued.sheet same).derivatives) : Rational :=
  if 0 < projectiveGraphJacobian saved.gradient (jet.hessian 2 (spatialCoordinate saved.points.t.val)) then 1 else -1

/-- Read the original signed curvature against the unsigned horizontal area of the actual source triangle. -/
public def signedSourceQuarter (saved : TriangleRead continued same cell upper request)
    (jet : PolynomialJet (continued.sheet same).derivatives) (grid : QuarterPeriod.Quadrature) : Rational :=
  let gradient := saved.gradient
  let ambient := jet.hessian 2 (spatialCoordinate saved.points.t.val)
  let area := Fraction.abs saved.doubledSourceArea
  Cell.taggedReading grid.cells (fun time => area * Implicit.periodDensity gradient ambient time)

/-- Read the target cell with the actual signed original curvature orientation at the cached anchor. -/
public def signedTargetQuarter (saved : TriangleRead continued same cell upper request)
    (jet : PolynomialJet (continued.sheet same).derivatives) (grid : QuarterPeriod.Quadrature) : Rational :=
  let sign := saved.orientationWeight jet
  let point := (cellTriangle cell upper).t
  Cell.taggedReading grid.cells (fun time => sign * (boxContent cell * projectiveAreaSlice point time))

private theorem abs_abs_sub_le {value reference : Rational} (nonnegative : 0 ≤ reference) :
    Fraction.abs (Fraction.abs value - reference) ≤ Fraction.abs (value - reference) := by
  by_cases positive : 0 ≤ value
  · rw [Bounds.Abs.abs_of_nonnegative positive]
  · have negative := (Arithmetic.lt_of_not_ge_direct positive).le
    have difference : value - reference ≤ 0 :=
      Arithmetic.sub_le_iff_le_add_direct.mpr ((negative.trans nonnegative).trans_eq (by ring1))
    calc
      _ = Fraction.abs (-value + -reference) := by
        rw [Bounds.Abs.abs_of_nonpositive negative]
        rfl
      _ ≤ Fraction.abs (-value) + Fraction.abs (-reference) := abs_add_le_direct _ _
      _ = _ := by
        rw [Bounds.Abs.abs_neg_direct value, Bounds.Abs.abs_neg_direct reference,
          Bounds.Abs.abs_of_nonpositive negative,
          Bounds.Abs.abs_of_nonnegative nonnegative,
          Bounds.Abs.abs_of_nonpositive difference]
        ring1

private theorem signed_area_eq (jacobian area : Rational) :
    Fraction.abs area * jacobian =
      (if 0 < jacobian then 1 else -1) * Fraction.abs (jacobian * area) := by
  rw [abs_mul_direct]
  by_cases positive : 0 < jacobian
  · rw [ite_eq_left positive, Bounds.Abs.abs_of_nonnegative positive.le]
    ring1
  · have negative := Arithmetic.le_of_not_gt_direct positive
    rw [ite_eq_right positive, Bounds.Abs.abs_of_nonpositive negative]
    ring1

private theorem orientationWeight_abs (saved : TriangleRead continued same cell upper request)
    (jet : PolynomialJet (continued.sheet same).derivatives) :
    Fraction.abs (saved.orientationWeight jet) = 1 := by
  unfold orientationWeight
  split
  · decide +kernel
  · decide +kernel

/-- The unsigned horizontal source area transports the sign of the original curvature to the target reading. -/
public theorem abs_signedSourceQuarter_sub_signedTargetQuarter_le
    (saved : TriangleRead continued same cell upper request)
    (jet : PolynomialJet (continued.sheet same).derivatives) (grid : QuarterPeriod.Quadrature)
    (positive : 0 < request) :
    Fraction.abs (saved.signedSourceQuarter jet grid - saved.signedTargetQuarter jet grid) ≤
      saved.quarterAllowance jet := by
  let gradient := saved.gradient
  let ambient := jet.hessian 2 (spatialCoordinate saved.points.t.val)
  let actual := projectiveCoordinates gradient
  let requested := (cellTriangle cell upper).t
  let j := projectiveGraphJacobian gradient ambient
  let area := saved.doubledSourceArea
  let sign := saved.orientationWeight jet
  let source := fun time => Fraction.abs area * Implicit.periodDensity gradient ambient time
  let target := fun time => sign * (boxContent cell * projectiveAreaSlice requested time)
  have error := (abs_abs_sub_le (boxContent_nonneg cell)).trans (saved.abs_jacobian_area_sub_le jet positive)
  have atTag (tag : Cell) (belongs : tag ∈ grid.cells) :
      Fraction.abs (source tag.start - target tag.start) ≤ saved.quarterAllowance jet := by
    let time := tag.start
    have contained := (grid.contained belongs).1
    have bounds := projectiveAreaSlice_bounds actual time
    have variation := abs_projectiveAreaSlice_sub_le actual requested contained.1 contained.2
    dsimp only [source, target]
    rw [graphPeriodDensity_eq_projective _ _ _ saved.gradient_regular]
    have areaRead : Fraction.abs area * (j * projectiveAreaSlice actual time) -
        sign * (boxContent cell * projectiveAreaSlice requested time) =
      sign * (Fraction.abs (j * area) * projectiveAreaSlice actual time -
        boxContent cell * projectiveAreaSlice requested time) := by
      rw [show Fraction.abs area * (j * projectiveAreaSlice actual time) =
        (Fraction.abs area * j) * projectiveAreaSlice actual time by ring1, signed_area_eq]
      change sign * Fraction.abs (j * area) * projectiveAreaSlice actual time - _ = _
      ring1
    change Fraction.abs (Fraction.abs area * (j * projectiveAreaSlice actual time) -
      sign * (boxContent cell * projectiveAreaSlice requested time)) ≤ _
    rw [areaRead, abs_mul_direct, saved.orientationWeight_abs jet, Fraction.Field.one_mul]
    exact abs_weighted_sub_le (boxContent_nonneg cell) bounds.1.le bounds.2 error variation
  have sum := grid.chain.weightedReading_sub_le grid.ordered (fun tag => source tag.start)
    (fun tag => target tag.start) atTag
  rw [show (1 : Rational) - 0 = 1 by decide +kernel, Fraction.Field.one_mul] at sum
  exact sum

/-- The projected anchor stays in the same certified target if the original ray error fits its clearance. -/
public theorem projectedAnchor_inside (saved : TriangleRead continued same cell upper request)
    (positive : 0 < request)
    (paid : request / name.pivotSign.margin +
      max (Fraction.abs ((cellTriangle cell upper).t.x - ray.x))
        (Fraction.abs ((cellTriangle cell upper).t.y - ray.y)) ≤ (continued.sheet same).radius) :
    let q := projectiveCoordinates saved.gradient
    (continued.sheet same).target.Contains ⟨q.x, q.y⟩ := by
  let actual := projectiveCoordinates saved.gradient
  let requested := (cellTriangle cell upper).t
  have offset {a b c : Rational} : Fraction.abs (a - c) ≤ Fraction.abs (a - b) + Fraction.abs (b - c) :=
    (show Fraction.abs (a - c) = Fraction.abs ((a - b) + (b - c)) by congr 1; ring1).trans_le
      (abs_add_le_direct _ _)
  have sampled := saved.projectiveAnchor_sub_le positive
  apply (continued.sheet same).member_of_offsets
  · exact (offset (a := actual.x) (b := requested.x) (c := ray.x)).trans
      ((Arithmetic.add_le_add_direct sampled.1 (Basic.le_max_left _ _)).trans paid)
  · exact (offset (a := actual.y) (b := requested.y) (c := ray.y)).trans
      ((Arithmetic.add_le_add_direct sampled.2 (Basic.le_max_right _ _)).trans paid)

/-- With the actual projected anchor in the same certified sheet, the curvature sign is the retained census sign.

The point may have a nonzero level residual. Its cleared Jacobian is
evaluated at its own actual projective normal, so the cofactor identity
uses exact gradient alignment rather than a pretended exact root.
-/
public theorem orientationWeight_eq_name (saved : TriangleRead continued same cell upper request)
    (jet : PolynomialJet (continued.sheet same).derivatives)
    (projectedInside : let q := projectiveCoordinates saved.gradient
      (continued.sheet same).target.Contains ⟨q.x, q.y⟩) :
    saved.orientationWeight jet = (if name.orientationPositive then 1 else -1) := by
  let localSheet := continued.sheet same
  let point := saved.points.t.val
  let env := spatialCoordinate point
  let g := saved.gradient
  let h := jet.hessian 2 env
  let q := projectiveCoordinates g
  let queried := localSheet.equations q
  let j := projectiveGraphJacobian g h
  have gradientRead : g = PolynomialJet.gradient localSheet.derivatives 2 env := saved.gradient_eq
  have pivot : queried.pivot.eval env = g.s := by
    change (localSheet.equations q).pivot.eval env = g.s
    rw [localSheet.equations_pivot q, gradientRead, PolynomialJet.gradient_pivot, system.pivot_eq]
  have aligned : g = Vector3.scale (queried.pivot.eval env) ⟨q.x, q.y, 1⟩ := by
    rw [pivot]
    dsimp only [q]
    rw [projectiveCoordinates_eq]
    apply Vector3.ext
    · change g.t = g.s * (g.t / g.s)
      rw [Fraction.Field.mul_comm g.s, Fraction.Field.div_mul_cancel_of_ne _ _ saved.gradient_regular]
    · change g.r = g.s * (g.r / g.s)
      rw [Fraction.Field.mul_comm g.s, Fraction.Field.div_mul_cancel_of_ne _ _ saved.gradient_regular]
    · change g.s = g.s * 1
      rw [Fraction.Field.mul_one_direct]
  have area : j * g.s ^ 4 = queried.pivot.eval env * (PolynomialSystem.jacobian queried.rows point).determinant := by
    have oriented := aligned
    rw [gradientRead] at oriented
    have original := queried.cofactor_eq_pivot_mul_jacobian_of_aligned jet (point := point) oriented
    rw [NormalEquations.cofactor_eq, ← gradientRead] at original
    exact (projectiveGraphJacobian_mul_four g h saved.gradient_regular).trans original
  have square := Arithmetic.exact_rational_sq_pos saved.gradient_regular
  have fourth : 0 < g.s ^ 4 :=
    (Arithmetic.mul_pos_direct square square).trans_eq (by ring1)
  have retained := localSheet.orientationPositive_eq projectedInside saved.points.t.property
  change name.orientationPositive = decide
    (0 < queried.pivot.eval env * (PolynomialSystem.jacobian queried.rows point).determinant) at retained
  rw [← area] at retained
  unfold orientationWeight
  change (if 0 < j then 1 else -1) = (if name.orientationPositive then 1 else -1)
  by_cases positive : 0 < j
  · rw [ite_eq_left positive, retained.trans (decide_eq_true (Arithmetic.mul_pos_direct positive fourth))]
    rfl
  · have nonpositive : ¬ 0 < j * g.s ^ 4 := fun contrary =>
      positive (Arithmetic.pos_of_mul_pos_right_direct
        (contrary.trans_eq (Fraction.Field.mul_comm _ _)) fourth.le)
    rw [ite_eq_right positive, retained.trans (decide_eq_false nonpositive)]
    rfl

/-- The exact target tag sum is multiplied by the original name's count over both oriented rays. -/
public theorem signedTargetQuarter_eq_count (saved : TriangleRead continued same cell upper request)
    (jet : PolynomialJet (continued.sheet same).derivatives) (grid : QuarterPeriod.Quadrature)
    (inside : let q := projectiveCoordinates saved.gradient
      (continued.sheet same).target.Contains ⟨q.x, q.y⟩) :
    saved.signedTargetQuarter jet grid =
      ((name.contribution true + name.contribution false : Int) : Rational) * targetQuarter cell upper grid := by
  let factor := saved.orientationWeight jet
  let term := fun tag : Cell => boxContent cell * projectiveAreaSlice (cellTriangle cell upper).t tag.start
  have scalar : factor = ((name.contribution true + name.contribution false : Int) : Rational) := by
    change saved.orientationWeight jet = _
    rw [saved.orientationWeight_eq_name jet inside, name.contribution_both]
    cases name.orientationPositive <;> decide +kernel
  calc
    _ = (grid.cells.map (fun tag => (tag.signedLength * term tag) * factor)).sum := by
      apply congrArg List.sum
      exact Purelib.Data.List.Map.map_congr_left (fun tag _ => by
        change tag.signedLength * (factor * term tag) = (tag.signedLength * term tag) * factor
        ring1)
    _ = targetQuarter cell upper grid * factor :=
      Purelib.Data.List.Rat.Linear.sum_mul_right (fun tag => tag.signedLength * term tag) factor grid.cells
    _ = _ := by rw [scalar]; exact Fraction.Field.mul_comm _ _

end Purelib.Geometry.Surfaces.Implicit.GaussMap.Census.Named.TriangleRead
