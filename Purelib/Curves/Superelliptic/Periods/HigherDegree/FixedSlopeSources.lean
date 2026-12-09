module

public import Purelib.Curves.Superelliptic.Periods.HigherDegree.CornerLinearity
import Purelib.Curves.Superelliptic.Periods.HigherDegree.PatchLinearity
public import Purelib.Curves.Superelliptic.Branches.Caps.CornerTables.FixedSlope.Selection
public import Purelib.Topology.Surface.DiskClosure.NativePaths.Refinement.Sources
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.Input.Restaging
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Nat.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Rational.Box.Segment
import Purelib.Integration.Polynomial.Gaussian.Cell.Spatial
import Purelib.Integration.Polynomial.Gaussian.Path.Allowance
import Purelib.Integration.Polynomial.Gaussian.Path.Basic
import Purelib.Polynomial.Dense.Gaussian.Derivative.Bounds
import Purelib.Polynomial.Dense.Gaussian.Primitive.Segment.Comparison
import Purelib.Tactic.Ring

/-! # Coherent chart source families for fixed-slope branch caps

Builds a shared-bank fixed-slope cap table constructor and a coherent
`ChartSourceFamily` at arbitrary monotone observation and model-depth clocks.
-/

namespace Purelib.Curves.Superelliptic.Periods.HigherDegree

open Purelib
open Purelib.Data.Rat.Geometric.QuarterRadius
  (quarterRadius quarterRadius_antitone quarterRadius_eq_mul_pow quarterRadius_nonneg)
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_eq_canonical)
open Purelib.Data.Gaussian.Norm.Bounds (normSq_sub_le_via normSq_sub_symm)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational
open Purelib.Integration.Polynomial.Gaussian.Cell.Spatial (Coordinate Pullback)
open Purelib.Integration.Polynomial.Gaussian.Path.Basic (PathModel)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate (DensePrimitive)
open Purelib.Topology.Surface.Boundary.BoundaryCaps.DiskClosure.NativePath (ChartSourceFamily)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (SourceEdge)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid (LiftedMeshes)
open BranchGrid.Framed (FixedSlopeFrame)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars (Caps)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars.Caps
  (FixedSlopeSupportRadii FixedSlopeTables rowTriangles)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle
open BranchOverlaps.ParameterPath.Polygon.Collar.SeparatedBalancedPreparation (FaceQuery)

/-- Standalone depth-comparison bound for fixed-slope polynomial primitives on a segment. -/
private theorem fixedSlope_depth_segment_gap {sheets : Nat} {curve : Curve sheets}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    {branch : Fin curve.polynomial.natDegree} {cap : Cap neighborhoods branch}
    (support : cap.FixedSlopeSupport higher)
    {coefficients : GaussianVector curve.differentialDimension}
    (rows : curve.RowPolynomials coefficients)
    (depthClock : Nat → Nat) (depthFloor : ∀ stage, stage ≤ depthClock stage)
    {earlier later : Nat} (ordered : earlier ≤ later)
    {first last : Canonical} (firstIn : support.cap.box.Contains first) (lastIn : support.cap.box.Contains last) :
    let dScale := max 1 (rows.polynomialDensityError support.anchor support.cap.box 0 0 0)
    let p (d : Nat) := DensePrimitive.ofPolynomial
      (rows.polynomialDensity support.anchor support.cap.neighborhoods.sheetsPositive (2 * d) d) support.cap.box
    normSq (((p (depthClock later)).value.eval last - (p (depthClock later)).value.eval first) -
      ((p (depthClock earlier)).value.eval last - (p (depthClock earlier)).value.eval first)) ≤
      8 * quarterRadius dScale earlier * support.cap.box.diagonalSq := by
  intro dScale p
  have dScaleNonneg : 0 ≤ dScale := (show (0 : Rational) ≤ 1 by decide).trans (Basic.le_max_left _ _)
  let interval : Purelib.Data.Rat.Interval.Bounds := ⟨0, 1, by decide⟩
  let dir := last - first
  have lineIn (t : Rational) (ht : interval.Contains t) :
      support.cap.box.Contains (Affine.line first dir t) :=
    Box.contains_line firstIn lastIn ht
  have hDiff (t : Rational) (ht : interval.Contains t) :
      normSq ((rows.polynomialDensity support.anchor support.cap.neighborhoods.sheetsPositive
          (2 * depthClock later) (depthClock later)).eval (Affine.line first dir t) -
        (rows.polynomialDensity support.anchor support.cap.neighborhoods.sheetsPositive
          (2 * depthClock earlier) (depthClock earlier)).eval (Affine.line first dir t)) ≤
      4 * quarterRadius dScale earlier := by
    let z := Affine.line first dir t
    have zIn : support.cap.box.Contains z := lineIn t ht
    let coord := (support.cap.point z zIn).coordinate
    let st := max (max (depthClock later) (depthClock earlier)) support.anchor.stage
    let actual := (sheets : Canonical) *
      ((curve.clearedPolynomial coefficients rows (coord.paidReading st)).eval z /
        (GCD.derivative curve.polynomial).eval (coord.paidReading st))
    have paid : quarterRadius 1 st ≤ support.anchor.targetBudget :=
      (quarterRadius_antitone (by decide) (Data.Nat.Order.le_max_right _ _)).trans support.anchor.paid
    have cmp (d : Nat) (leSt : d ≤ st) :
        normSq ((rows.polynomialDensity support.anchor support.cap.neighborhoods.sheetsPositive (2 * d) d).eval z -
          actual) ≤ quarterRadius dScale d := by
      have bnd := (support.density_error_le rows zIn coord (2 * d) d st paid).trans
        (rows.polynomialDensityError_le_quarter support.anchor support.cap.box leSt)
      exact bnd.trans ((Arithmetic.mul_le_mul_of_nonneg_right_direct (Basic.le_max_right (1 : Rational) _)
        (quarterRadius_nonneg (by decide) d)).trans_eq (by
          rw [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow, Rat.Fraction.Field.one_mul]))
    have hL := (cmp (depthClock later)
      ((Data.Nat.Order.le_max_left _ _).trans (Data.Nat.Order.le_max_left _ _))).trans
      (quarterRadius_antitone dScaleNonneg (ordered.trans (depthFloor later)))
    have hE := (cmp (depthClock earlier)
      ((Data.Nat.Order.le_max_right _ _).trans (Data.Nat.Order.le_max_left _ _))).trans
      (quarterRadius_antitone dScaleNonneg (depthFloor earlier))
    exact (normSq_sub_le_via _ actual _).trans
      ((Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Arithmetic.add_le_add_direct hL ((normSq_sub_symm _ _).trans_le hE))
        (by decide)).trans_eq (by ring1))
  have seg := Primitive.Segment.Comparison.DensePrimitive.difference_increment_le
    (p (depthClock later)) (p (depthClock earlier)) (1 : Canonical) first dir Gaussian.Norm.Basic.normSq_one
    interval lineIn lineIn (4 * quarterRadius dScale earlier)
    (fun t ht => by
      rw [Gaussian.Basic.one_mul]
      exact hDiff t ht)
    (first := 1) (last := 0) (by decide) (by decide)
  rw [Affine.line_one, Affine.line_zero, Gaussian.Basic.one_mul] at seg
  have hChord : normSq dir ≤ support.cap.box.diagonalSq :=
    support.cap.box.normSq_sub_le_diagonalSq lastIn firstIn
  have hCoeffNonneg : 0 ≤ 2 * (4 * quarterRadius dScale earlier) :=
    Arithmetic.mul_nonneg_direct (by decide)
      (Arithmetic.mul_nonneg_direct (by decide) (quarterRadius_nonneg dScaleNonneg earlier))
  exact seg.trans ((Arithmetic.mul_le_mul_of_nonneg_right_direct
    (Arithmetic.mul_le_mul_of_nonneg_left_direct hChord hCoeffNonneg) (by decide)).trans_eq (by ring1))

/-- Standalone `RefinementProgram` for a fixed-slope support on arbitrary moving endpoints and model depths. -/
private def prepareFixedSlopeSegmentProgram {sheets : Nat} {curve : Curve sheets}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    {branch : Fin curve.polynomial.natDegree} {cap : Cap neighborhoods branch}
    (support : cap.FixedSlopeSupport higher)
    {coefficients : GaussianVector curve.differentialDimension}
    (rows : curve.RowPolynomials coefficients)
    (depthClock : Nat → Nat) (depthFloor : ∀ stage, stage ≤ depthClock stage)
    (origin finish : Nat → Canonical)
    (originIn : ∀ stage, support.cap.box.Contains (origin stage))
    (finishIn : ∀ stage, support.cap.box.Contains (finish stage))
    (originPaid : Integration.Program.Gaussian.ParameterObservation origin)
    (finishPaid : Integration.Program.Gaussian.ParameterObservation finish) :
    {program : RefinementProgram // ∀ stage,
      (program.model stage).aggregateAllowance = 0 ∧
      (program.model stage).integralSample =
        (DensePrimitive.ofPolynomial
          (rows.polynomialDensity support.anchor support.cap.neighborhoods.sheetsPositive
            (2 * depthClock stage) (depthClock stage)) support.cap.box).value.eval (finish stage) -
        (DensePrimitive.ofPolynomial
          (rows.polynomialDensity support.anchor support.cap.neighborhoods.sheetsPositive
            (2 * depthClock stage) (depthClock stage)) support.cap.box).value.eval (origin stage)} := by
  let density (stage : Nat) :=
    rows.polynomialDensity support.anchor support.cap.neighborhoods.sheetsPositive
      (2 * depthClock stage) (depthClock stage)
  let prim (stage : Nat) := DensePrimitive.ofPolynomial (density stage) support.cap.box
  let cellAt (stage : Nat) :=
    Pullback.build (Coordinate.build (origin stage) (finish stage)) (density stage) 0 (Basic.le_refl 0)
  let modelAt (stage : Nat) : PathModel := ⟨[(cellAt stage).model]⟩
  have sampleEq (stage : Nat) :
      (modelAt stage).integralSample =
        (prim stage).value.eval (finish stage) - (prim stage).value.eval (origin stage) :=
    (PathModel.singleton_integralSample (cellAt stage).model).trans
      ((cellAt stage).integralSample_primitive (prim stage).value (prim stage).derivative_eq)
  have allowanceZero (stage : Nat) : (modelAt stage).aggregateAllowance = 0 :=
    (PathModel.singleton_aggregateAllowance (cellAt stage).model).trans
      ((cellAt stage).weightedAllowance_eq.trans (Rat.Fraction.Field.mul_zero_direct _))
  let ceiling := support.densityValueCeiling rows
  have ceilingNonneg : 0 ≤ ceiling := support.densityValueCeiling_nonnegative rows
  let diam := support.cap.box.diagonalSq
  have diamNonneg : 0 ≤ diam := support.cap.box.diagonalSq_nonneg
  let dScale := max 1 (rows.polynomialDensityError support.anchor support.cap.box 0 0 0)
  have dScaleNonneg : 0 ≤ dScale := (show (0 : Rational) ≤ 1 by decide).trans (Basic.le_max_left _ _)
  let errScale :=
    2 * (4 * ceiling * (originPaid.val + finishPaid.val) + 8 * dScale * diam)
  have errScaleNonneg : 0 ≤ errScale :=
    Arithmetic.mul_nonneg_direct (by decide)
      (add_nonneg
        (Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct (by decide) ceilingNonneg)
          (add_nonneg originPaid.property.1 finishPaid.property.1))
        (Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct (by decide) dScaleNonneg) diamNonneg))
  let centerBound := 2 * ceiling * diam
  have centerNonneg : 0 ≤ centerBound :=
    Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct (by decide) ceilingNonneg) diamNonneg
  have laterClose {earlier later : Nat} (ordered : earlier ≤ later) :
      normSq ((modelAt later).integralSample - (modelAt earlier).integralSample) ≤ quarterRadius errScale earlier := by
    rw [sampleEq later, sampleEq earlier]
    let pL := (prim later).value
    let pE := (prim earlier).value
    have split :
        (pL.eval (finish later) - pL.eval (origin later)) - (pE.eval (finish earlier) - pE.eval (origin earlier)) =
          ((pL.eval (finish later) - pL.eval (finish earlier)) - (pL.eval (origin later) - pL.eval (origin earlier))) +
            ((pL.eval (finish earlier) - pL.eval (origin earlier)) -
              (pE.eval (finish earlier) - pE.eval (origin earlier))) := by ring1
    have hFinMove :
        normSq (pL.eval (finish later) - pL.eval (finish earlier)) ≤
          2 * ceiling * quarterRadius finishPaid.val earlier := by
      have est := Derivative.Bounds.eval_sub_eval_le_of_derivative_bound pL
        (finishIn earlier) (finishIn later) ceiling fun z zIn =>
          (congrArg normSq ((prim later).derivative_eq z)).trans_le (support.density_value_le rows zIn _)
      exact est.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct (finishPaid.property.2 earlier later ordered)
        (Arithmetic.mul_nonneg_direct (by decide) ceilingNonneg))
    have hOrigMove :
        normSq (pL.eval (origin later) - pL.eval (origin earlier)) ≤
          2 * ceiling * quarterRadius originPaid.val earlier := by
      have est := Derivative.Bounds.eval_sub_eval_le_of_derivative_bound pL
        (originIn earlier) (originIn later) ceiling fun z zIn =>
          (congrArg normSq ((prim later).derivative_eq z)).trans_le (support.density_value_le rows zIn _)
      exact est.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct (originPaid.property.2 earlier later ordered)
        (Arithmetic.mul_nonneg_direct (by decide) ceilingNonneg))
    have hEndMove :
        normSq ((pL.eval (finish later) - pL.eval (finish earlier)) -
          (pL.eval (origin later) - pL.eval (origin earlier))) ≤
          4 * ceiling * (quarterRadius originPaid.val earlier + quarterRadius finishPaid.val earlier) :=
      (Gaussian.Norm.Bounds.normSq_sub_le_two _ _).trans
        ((Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct hFinMove hOrigMove)
          (by decide)).trans_eq (by ring1))
    have hDepth := fixedSlope_depth_segment_gap support rows depthClock depthFloor ordered
      (originIn earlier) (finishIn earlier)
    rw [split]
    exact (Gaussian.Norm.Bounds.normSq_add_le_two _ _).trans
      ((Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct hEndMove hDepth)
        (by decide)).trans_eq (by
          rw [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]
          dsimp only [errScale]; ring1))
  have sampleBounded (stage : Nat) : normSq (modelAt stage).integralSample ≤ centerBound := by
    rw [sampleEq stage]
    have est := Derivative.Bounds.eval_sub_eval_le_of_derivative_bound (prim stage).value
      (originIn stage) (finishIn stage) ceiling fun z zIn =>
        (congrArg normSq ((prim stage).derivative_eq z)).trans_le (support.density_value_le rows zIn _)
    exact est.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct
      (support.cap.box.normSq_sub_le_diagonalSq (finishIn stage) (originIn stage))
      (Arithmetic.mul_nonneg_direct (by decide) ceilingNonneg))
  exact ⟨{
    model := modelAt
    errorScale := errScale
    errorScale_nonneg := errScaleNonneg
    modelAllowance_le := fun stage => (allowanceZero stage).trans_le (quarterRadius_nonneg errScaleNonneg stage)
    later_close := fun ordered => (normSq_eq_canonical _).symm.trans_le (laterClose ordered)
    centerBound := centerBound
    centerBound_nonneg := centerNonneg
    sample_bounded := fun stage => (normSq_eq_canonical _).symm.trans_le (sampleBounded stage)
  }, fun stage => ⟨allowanceZero stage, sampleEq stage⟩⟩

/-- Construct one fixed-slope cap row from a shared `CornerBanks` and `prepareCornerPrimitive`. -/
private def prepareFixedSlopeRowOnBanks {sheets : Nat} {curve : Curve sheets}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    {original : BranchGrid neighborhoods higher} (frame : FixedSlopeFrame original)
    {prepared : LiftedMeshes frame.domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
    {realized : prepared.VertexPreparation} {start : Nat} {requested : Rational}
    {squareAt : Fin prepared.faces.holes.length → Box}
    {saved : realized.Collars start requested squareAt} {fine : saved.Refinement}
    {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
    (caps : Caps saved fine fineRealized) (banks : caps.CornerBanks)
    (radiusBound : FixedSlopeSupportRadii frame saved)
    {coefficients : GaussianVector curve.differentialDimension}
    (rows : curve.RowPolynomials coefficients) (sampleStage depth : Nat)
    (hole : Fin prepared.faces.holes.length) :
    Caps.FixedSlopeRow frame banks rows sampleStage depth hole :=
  let branch := (prepared.faces.holes[hole.val]'hole.isLt).index
  let support := (frame.get branch).support
  let geometry := (saved.2.2.get hole).geometry
  let cap := caps.get hole
  let readings := FaceQuery.CornerBank.supportedReadings geometry cap (banks.get hole) support
    (radiusBound hole) sampleStage
  ⟨readings, (support.prepareCornerPrimitive rows depth |>.fill support readings.val.val).val⟩

set_option cleanup.letToHave false in
/-- Materialize the row vector of fixed-slope cap tables sharing one precomputed `CornerBanks`. -/
public def prepareFixedSlopeRowsOnBanks {sheets : Nat} {curve : Curve sheets}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    {original : BranchGrid neighborhoods higher} (frame : FixedSlopeFrame original)
    {prepared : LiftedMeshes frame.domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
    {realized : prepared.VertexPreparation} {start : Nat} {requested : Rational}
    {squareAt : Fin prepared.faces.holes.length → Box}
    {saved : realized.Collars start requested squareAt} {fine : saved.Refinement}
    {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
    (caps : Caps saved fine fineRealized) (banks : caps.CornerBanks)
    (radiusBound : FixedSlopeSupportRadii frame saved)
    {coefficients : GaussianVector curve.differentialDimension}
    (rows : curve.RowPolynomials coefficients) (sampleStage depth : Nat) :
    Data.Vector.DependentVector (Caps.FixedSlopeRow frame banks rows sampleStage depth) :=
  Data.Vector.DependentVector.ofFn (size := prepared.faces.holes.length)
    (prepareFixedSlopeRowOnBanks frame caps banks radiusBound rows sampleStage depth)

set_option cleanup.letToHave false in
/-- Materialize fixed-slope cap tables sharing one fixed precomputed `CornerBanks` across stages and differentials. -/
@[expose] public def prepareFixedSlopeTablesOnBanks {sheets : Nat} {curve : Curve sheets}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    {original : BranchGrid neighborhoods higher} (frame : FixedSlopeFrame original)
    {prepared : LiftedMeshes frame.domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
    {realized : prepared.VertexPreparation} {start : Nat} {requested : Rational}
    {squareAt : Fin prepared.faces.holes.length → Box}
    {saved : realized.Collars start requested squareAt} {fine : saved.Refinement}
    {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
    (caps : Caps saved fine fineRealized) (banks : caps.CornerBanks)
    (radiusBound : FixedSlopeSupportRadii frame saved)
    {coefficients : GaussianVector curve.differentialDimension}
    (rows : curve.RowPolynomials coefficients) (sampleStage depth : Nat) :
    FixedSlopeTables frame caps rows sampleStage depth :=
  ⟨banks, prepareFixedSlopeRowsOnBanks frame caps banks radiusBound rows sampleStage depth⟩

set_option cleanup.letToHave false in
/-- Every row of `prepareFixedSlopeRowsOnBanks` uses the canonical `prepareCornerPrimitive` primitive. -/
public theorem prepareFixedSlopeRowsOnBanks_primitive {sheets : Nat} {curve : Curve sheets}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    {original : BranchGrid neighborhoods higher} (frame : FixedSlopeFrame original)
    {prepared : LiftedMeshes frame.domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
    {realized : prepared.VertexPreparation} {start : Nat} {requested : Rational}
    {squareAt : Fin prepared.faces.holes.length → Box}
    {saved : realized.Collars start requested squareAt} {fine : saved.Refinement}
    {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
    (caps : Caps saved fine fineRealized) (banks : caps.CornerBanks)
    (radiusBound : FixedSlopeSupportRadii frame saved)
    {coefficients : GaussianVector curve.differentialDimension}
    (rows : curve.RowPolynomials coefficients) (sampleStage depth : Nat)
    (hole : Fin prepared.faces.holes.length) :
    ((prepareFixedSlopeRowsOnBanks frame caps banks radiusBound rows sampleStage depth).get hole).2.primitive =
      ((frame.get (prepared.faces.holes[hole.val]'hole.isLt).index).support.prepareCornerPrimitive rows depth).1 := by
  let branch := (prepared.faces.holes[hole.val]'hole.isLt).index
  let support := (frame.get branch).support
  let geometry := (saved.2.2.get hole).geometry
  let cap := caps.get hole
  let readings := FaceQuery.CornerBank.supportedReadings geometry cap (banks.get hole) support
    (radiusBound hole) sampleStage
  have hRow :
      (prepareFixedSlopeRowOnBanks frame caps banks radiusBound rows sampleStage depth hole).2.primitive =
        (support.prepareCornerPrimitive rows depth).1 :=
    (support.prepareCornerPrimitive rows depth |>.fill support readings.val.val).property
  have hGet :
      (prepareFixedSlopeRowsOnBanks frame caps banks radiusBound rows sampleStage depth).get hole =
        prepareFixedSlopeRowOnBanks frame caps banks radiusBound rows sampleStage depth hole :=
    Data.Vector.DependentVector.ofFn_get
      (prepareFixedSlopeRowOnBanks frame caps banks radiusBound rows sampleStage depth) hole
  exact (congrArg (fun row : Caps.FixedSlopeRow frame banks rows sampleStage depth hole => row.2.primitive) hGet).trans
    hRow

/-- Scalar cancellation `(a - c) - (b - c) = a - b` outside dependent telescopes. -/
private theorem sub_shifted_cancel (a b c : Canonical) : (a - c) - (b - c) = a - b := by ring1

set_option cleanup.letToHave false in
/-- Corner parameters of a fixed-slope table lie inside its branch support box. -/
private theorem fixedSlopeTable_corner_inside {sheets : Nat} {curve : Curve sheets}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    {original : BranchGrid neighborhoods higher} (frame : FixedSlopeFrame original)
    {prepared : LiftedMeshes frame.domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
    {realized : prepared.VertexPreparation} {start : Nat} {requested : Rational}
    {squareAt : Fin prepared.faces.holes.length → Box}
    {saved : realized.Collars start requested squareAt} {fine : saved.Refinement}
    {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
    (caps : Caps saved fine fineRealized) (banks : caps.CornerBanks)
    (radiusBound : FixedSlopeSupportRadii frame saved)
    {coefficients : GaussianVector curve.differentialDimension}
    (rows : curve.RowPolynomials coefficients) (sampleStage depth : Nat)
    (row : Fin caps.counts.count) (face : Fin (rowTriangles fineRealized caps row).length) (slot : Fin 3) :
    let hole := Fin.cast caps.counts.count_eq row
    let branch := (prepared.faces.holes[hole.val]'hole.isLt).index
    let support := (frame.get branch).support
    let geom := (saved.2.2.get hole).geometry
    let cap := caps.get hole
    support.cap.box.Contains
      (FaceQuery.chartParameter geom cap (FaceQuery.CornerBank.queries geom cap (banks.get hole) face slot)
        sampleStage) := by
  intro hole branch support geom cap
  let tbl := prepareFixedSlopeTablesOnBanks frame caps banks radiusBound rows sampleStage depth
  have hEq : (tbl.get hole).1.val.val.get face slot =
      FaceQuery.chartParameter geom cap (FaceQuery.CornerBank.queries geom cap (banks.get hole) face slot)
        sampleStage :=
    (tbl.get hole).1.val.property face slot
  exact hEq ▸ (tbl.get hole).1.property face slot

set_option cleanup.letToHave false in
/-- Exact readback matching a fixed-slope table increment to its canonical antiderivative increment. -/
private theorem fixedSlopeTable_increment_eq {sheets : Nat} {curve : Curve sheets}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    {original : BranchGrid neighborhoods higher} (frame : FixedSlopeFrame original)
    {prepared : LiftedMeshes frame.domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
    {realized : prepared.VertexPreparation} {start : Nat} {requested : Rational}
    {squareAt : Fin prepared.faces.holes.length → Box}
    {saved : realized.Collars start requested squareAt} {fine : saved.Refinement}
    {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
    (caps : Caps saved fine fineRealized) (banks : caps.CornerBanks)
    (radiusBound : FixedSlopeSupportRadii frame saved)
    {coefficients : GaussianVector curve.differentialDimension}
    (rows : curve.RowPolynomials coefficients) (sampleStage depth : Nat)
    (row : Fin caps.counts.count)
    (edge : Topology.Surface.Sewing.SewnPrimitiveContacts.SourceEdge (rowTriangles fineRealized caps row).length) :
    let hole := Fin.cast caps.counts.count_eq row
    let branch := (prepared.faces.holes[hole.val]'hole.isLt).index
    let support := (frame.get branch).support
    let geom := (saved.2.2.get hole).geometry
    let cap := caps.get hole
    let orig := FaceQuery.chartParameter geom cap
      (FaceQuery.CornerBank.queries geom cap (banks.get hole) edge.source edge.first) sampleStage
    let fin := FaceQuery.chartParameter geom cap
      (FaceQuery.CornerBank.queries geom cap (banks.get hole) edge.source edge.last) sampleStage
    let prim := DensePrimitive.ofPolynomial
      (rows.polynomialDensity support.anchor support.cap.neighborhoods.sheetsPositive (2 * depth) depth)
      support.cap.box
    let tbl := prepareFixedSlopeTablesOnBanks frame caps banks radiusBound rows sampleStage depth
    prim.value.eval fin - prim.value.eval orig =
      edge.increment (tbl.primitiveTables.get row) := by
  intro hole branch support geom cap orig fin prim tbl
  have origIn := fixedSlopeTable_corner_inside frame caps banks radiusBound rows sampleStage depth
    row edge.source edge.first
  have finIn := fixedSlopeTable_corner_inside frame caps banks radiusBound rows sampleStage depth
    row edge.source edge.last
  have hOrigPt : (tbl.get hole).1.val.val.get edge.source edge.first = orig :=
    (tbl.get hole).1.val.property edge.source edge.first
  have hFinPt : (tbl.get hole).1.val.val.get edge.source edge.last = fin :=
    (tbl.get hole).1.val.property edge.source edge.last
  have hRhs :
      edge.increment (tbl.primitiveTables.get row) =
        (tbl.get hole).2.primitive.value.eval fin - (tbl.get hole).2.primitive.value.eval orig := by
    change tbl.primitiveTables.get row edge.source edge.last - tbl.primitiveTables.get row edge.source edge.first = _
    rw [tbl.primitiveTables_get row edge.source,
      (tbl.get hole).2.value_eq edge.source edge.last,
      (tbl.get hole).2.value_eq edge.source edge.first, hFinPt, hOrigPt]
    exact sub_shifted_cancel _ _ _
  have hSame := densePrimitive_increment_eq_antiderivative (tbl.get hole).2.primitive origIn finIn
  exact hSame.symm.trans hRhs.symm

set_option cleanup.letToHave false in
/-- Source-edge refinement models for one fixed-slope cap row (opaque body behind `prepareFixedSlopeChartSources`). -/
public def prepareFixedSlopeChartSources_models {sheets : Nat} {curve : Curve sheets}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    {original : BranchGrid neighborhoods higher} (frame : FixedSlopeFrame original)
    {prepared : LiftedMeshes frame.domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
    {realized : prepared.VertexPreparation} {start : Nat} {requested : Rational}
    {squareAt : Fin prepared.faces.holes.length → Box}
    {saved : realized.Collars start requested squareAt} {fine : saved.Refinement}
    {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
    (caps : Caps saved fine fineRealized) (banks : caps.CornerBanks)
    (radiusBound : FixedSlopeSupportRadii frame saved)
    {coefficients : GaussianVector curve.differentialDimension}
    (rows : curve.RowPolynomials coefficients)
    (sampleClock depthClock : Nat → Nat)
    (sampleFloor : ∀ stage, stage ≤ sampleClock stage)
    (depthFloor : ∀ stage, stage ≤ depthClock stage)
    (row : Fin caps.counts.count)
    (edge : SourceEdge (rowTriangles fineRealized caps row).length) :
    { program : RefinementProgram //
      ∀ stage, (program.model stage).aggregateAllowance = 0 ∧
        (program.model stage).integralSample =
          edge.increment (fun face =>
            (prepareFixedSlopeTablesOnBanks frame caps banks radiusBound rows
              (sampleClock stage) (depthClock stage)).primitiveTables.get row face) } :=
  let hole := Fin.cast caps.counts.count_eq row
  let branch := (prepared.faces.holes[hole.val]'hole.isLt).index
  let support := (frame.get branch).support
  let geom := (saved.2.2.get hole).geometry
  let cap := caps.get hole
  let originQuery := FaceQuery.CornerBank.queries geom cap (banks.get hole) edge.source edge.first
  let finishQuery := FaceQuery.CornerBank.queries geom cap (banks.get hole) edge.source edge.last
  let originPaid := (FaceQuery.parameterObservation geom cap originQuery).atStages sampleClock sampleFloor
  let finishPaid := (FaceQuery.parameterObservation geom cap finishQuery).atStages sampleClock sampleFloor
  let origin (stage : Nat) := FaceQuery.chartParameter geom cap originQuery (sampleClock stage)
  let finish (stage : Nat) := FaceQuery.chartParameter geom cap finishQuery (sampleClock stage)
  let segProg := prepareFixedSlopeSegmentProgram support rows depthClock depthFloor
    origin finish
    (fun stage => fixedSlopeTable_corner_inside frame caps banks radiusBound rows
      (sampleClock stage) (depthClock stage) row edge.source edge.first)
    (fun stage => fixedSlopeTable_corner_inside frame caps banks radiusBound rows
      (sampleClock stage) (depthClock stage) row edge.source edge.last)
    originPaid finishPaid
  ⟨segProg.val, fun stage => ⟨(segProg.property stage).1,
    (segProg.property stage).2.trans
      (fixedSlopeTable_increment_eq frame caps banks radiusBound rows
        (sampleClock stage) (depthClock stage) row edge)⟩⟩

set_option cleanup.letToHave false in
/-- Build a coherent `ChartSourceFamily` for one fixed-slope cap row at monotone observation and depth clocks. -/
@[expose] public def prepareFixedSlopeChartSources {sheets : Nat} {curve : Curve sheets}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    {original : BranchGrid neighborhoods higher} (frame : FixedSlopeFrame original)
    {prepared : LiftedMeshes frame.domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
    {realized : prepared.VertexPreparation} {start : Nat} {requested : Rational}
    {squareAt : Fin prepared.faces.holes.length → Box}
    {saved : realized.Collars start requested squareAt} {fine : saved.Refinement}
    {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
    (caps : Caps saved fine fineRealized) (banks : caps.CornerBanks)
    (radiusBound : FixedSlopeSupportRadii frame saved)
    {coefficients : GaussianVector curve.differentialDimension}
    (rows : curve.RowPolynomials coefficients)
    (sampleClock depthClock : Nat → Nat)
    (sampleFloor : ∀ stage, stage ≤ sampleClock stage)
    (depthFloor : ∀ stage, stage ≤ depthClock stage)
    (row : Fin caps.counts.count) :
    ChartSourceFamily (rowTriangles fineRealized caps row).length :=
  ⟨fun stage face => (prepareFixedSlopeTablesOnBanks frame caps banks radiusBound rows
      (sampleClock stage) (depthClock stage)).primitiveTables.get row face,
    prepareFixedSlopeChartSources_models frame caps banks radiusBound rows sampleClock depthClock
      sampleFloor depthFloor row⟩

end Purelib.Curves.Superelliptic.Periods.HigherDegree
