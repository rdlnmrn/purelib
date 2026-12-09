module
import Purelib.Data.List.Map
public import Purelib.Geometry.Plane.Metric.Connection.Transport.Step.Coframe

public import Purelib.Geometry.Plane.Metric.Connection.Transport.Word.Path
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
import Purelib.Geometry.Plane.Point.RationalMap.Curve
import Purelib.Data.Rat.Interval.Partition.Chain
import Purelib.RationalFunctions.Curve.Turning
import Purelib.RationalFunctions.Curve.Differential
import Purelib.Algebra.Quadratic.Pair.Norm.Positive
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-!
# Genuine coframe jets of retained finite physical words

The original normalizer, rotation, physical inverse action and quotient
Differentials remain distinct cached operands. Their actual map domains and
first banks derive the frame variation term. Positive scalar readings certify
the same saved prefixes, without a conformal scale-ratio or isometry premise.
-/

public section

namespace Purelib.Geometry.Plane.Metric.Connection.Transport.Word.Path

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Point.Vector (transform)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Geometry.Rational.Plane
open Purelib.Integration

variable {scalar : RationalFunction 2} {base : RationalMap}
  {path : RationalMap.Horizontal base 0} {source : path.curve.Differential}
  {coefficient : Rational → Rational} {parameter : Rational}
  {normalizerFamily : Rational → RationalMap}
  {bank : Bank scalar path source coefficient (Step.Gram.rotation parameter)
    (Quadratic.multiply parameter) normalizerFamily}

section FieldPreparations

open Purelib.Data.Vector (DependentVector)
open Purelib.RationalFunctions.Curve (RationalCurve)

variable {metric : Field} {density : RationalFunction 2}
  (reading : Path bank) (normalizers : Normalizers reading)
  {preparations : Preparations reading} (rotations : Rotations reading preparations) (initial : Point Rational)
  (fields : Fields reading metric density normalizers rotations initial)

/-- Each coordinate restriction is indexed by its actual stored physical field and occurrence. -/
abbrev Fields.Coordinates :=
  DependentVector (fun index : Index bank => RationalMap.Horizontal (fields.get index).coordinate.val 0)

/-- Adopt saved coordinate restrictions or construct the missing restrictions from the original coordinate maps. -/
def Fields.prepareCoordinates
    (rows : DependentVector (fun index : Index bank =>
      Option (RationalMap.Horizontal (fields.get index).coordinate.val 0)))
    (cached : Option (Fields.Coordinates reading normalizers rotations initial fields)) :
    Fields.Coordinates reading normalizers rotations initial fields :=
  match cached with
  | some actual => actual
  | none => DependentVector.ofFn fun index =>
      match rows.get index with
      | some actual => actual
      | none => RationalMap.Horizontal.ofMap (fields.get index).coordinate.val 0

/-- A saved coordinate restriction column is adopted literally. -/
theorem Fields.prepareCoordinates_some
    (rows : DependentVector (fun index : Index bank =>
      Option (RationalMap.Horizontal (fields.get index).coordinate.val 0)))
    (cached : Fields.Coordinates reading normalizers rotations initial fields) :
    Fields.prepareCoordinates reading normalizers rotations initial fields rows (some cached) = cached := by rfl

/-- A saved coordinate row is adopted without reconstructing its restriction. -/
theorem Fields.prepareCoordinates_row
    (rows : DependentVector (fun index : Index bank =>
      Option (RationalMap.Horizontal (fields.get index).coordinate.val 0)))
    (index : Index bank) (actual : RationalMap.Horizontal (fields.get index).coordinate.val 0)
    (saved : rows.get index = some actual) :
    (Fields.prepareCoordinates reading normalizers rotations initial fields rows none).get index = actual := by
  change (DependentVector.ofFn (fun index : Index bank => match rows.get index with
    | some actual => actual
    | none => RationalMap.Horizontal.ofMap (fields.get index).coordinate.val 0)).get index = actual
  rewrite (config := {transparency := .default}) [DependentVector.ofFn_get, saved]
  rfl

/-- Each coordinate image retains its same original restriction and interval. -/
abbrev Fields.Images (coordinates : Fields.Coordinates reading normalizers rotations initial fields) :=
  DependentVector (fun index : Index bank => Prepared (coordinates.get index).curve
    (reading.entry index).interval.start (reading.entry index).interval.finish)

/-- Adopt saved coordinate images or construct only missing derivative and edge caches. -/
def Fields.prepareImages (coordinates : Fields.Coordinates reading normalizers rotations initial fields)
    (rows : DependentVector (fun index : Index bank => Option (Prepared (coordinates.get index).curve
      (reading.entry index).interval.start (reading.entry index).interval.finish)))
    (cached : Option (Fields.Images reading normalizers rotations initial fields coordinates)) :
    Fields.Images reading normalizers rotations initial fields coordinates :=
  match cached with
  | some actual => actual
  | none => DependentVector.ofFn fun index =>
      match rows.get index with
      | some actual => actual
      | none => Prepared.ofCurve (coordinates.get index).curve (reading.entry index).interval.start
          (reading.entry index).interval.finish

/-- A saved coordinate-image column is adopted literally. -/
theorem Fields.prepareImages_some (coordinates : Fields.Coordinates reading normalizers rotations initial fields)
    (rows : DependentVector (fun index : Index bank => Option (Prepared (coordinates.get index).curve
      (reading.entry index).interval.start (reading.entry index).interval.finish)))
    (cached : Fields.Images reading normalizers rotations initial fields coordinates) :
    Fields.prepareImages reading normalizers rotations initial fields coordinates rows (some cached) = cached := by rfl

/-- A saved coordinate-image row is adopted without rebuilding its derivative or edge. -/
theorem Fields.prepareImages_row (coordinates : Fields.Coordinates reading normalizers rotations initial fields)
    (rows : DependentVector (fun index : Index bank => Option (Prepared (coordinates.get index).curve
      (reading.entry index).interval.start (reading.entry index).interval.finish)))
    (index : Index bank)
    (actual : Prepared (coordinates.get index).curve (reading.entry index).interval.start
      (reading.entry index).interval.finish) (saved : rows.get index = some actual) :
    (Fields.prepareImages reading normalizers rotations initial fields coordinates rows none).get index = actual := by
  change (DependentVector.ofFn (fun index : Index bank => match rows.get index with
    | some actual => actual
    | none => Prepared.ofCurve (coordinates.get index).curve (reading.entry index).interval.start
        (reading.entry index).interval.finish)).get index = actual
  rewrite (config := {transparency := .default}) [DependentVector.ofFn_get, saved]
  rfl

/-- Each physical image retains its original field curve and its exact stored differential. -/
abbrev Fields.PhysicalImages :=
  {actual : DependentVector (fun index : Index bank => Prepared (fields.get index).horizontal.curve
      (reading.entry index).interval.start (reading.entry index).interval.finish) //
    ∀ index, (actual.get index).differential = (fields.get index).differential}

/-- Adopt physical images carrying the original derivative, or construct only missing cleared edges. -/
def Fields.preparePhysical
    (rows : DependentVector (fun index : Index bank => Option
      {actual : Prepared (fields.get index).horizontal.curve
        (reading.entry index).interval.start (reading.entry index).interval.finish //
          actual.differential = (fields.get index).differential}))
    (cached : Option (Fields.PhysicalImages reading normalizers rotations initial fields)) :
    Fields.PhysicalImages reading normalizers rotations initial fields :=
  match cached with
  | some actual => actual
  | none =>
    let row := fun index : Index bank =>
      match rows.get index with
      | some actual => actual
      | none => ⟨Prepared.ofDifferential (fields.get index).differential
          (reading.entry index).interval.start (reading.entry index).interval.finish, rfl⟩
    ⟨DependentVector.ofFn (fun index => (row index).val), by
      intro index
      rewrite (config := {transparency := .default}) [DependentVector.ofFn_get]
      exact (row index).property⟩

/-- A saved physical-image column is adopted literally. -/
theorem Fields.preparePhysical_some
    (rows : DependentVector (fun index : Index bank => Option
      {actual : Prepared (fields.get index).horizontal.curve
        (reading.entry index).interval.start (reading.entry index).interval.finish //
          actual.differential = (fields.get index).differential}))
    (cached : Fields.PhysicalImages reading normalizers rotations initial fields) :
    Fields.preparePhysical reading normalizers rotations initial fields rows (some cached) = cached := by rfl

/-- A saved physical-image row is adopted without reconstructing its edge or differential. -/
theorem Fields.preparePhysical_row
    (rows : DependentVector (fun index : Index bank => Option
      {actual : Prepared (fields.get index).horizontal.curve
        (reading.entry index).interval.start (reading.entry index).interval.finish //
          actual.differential = (fields.get index).differential}))
    (index : Index bank)
    (actual : {value : Prepared (fields.get index).horizontal.curve
      (reading.entry index).interval.start (reading.entry index).interval.finish //
        value.differential = (fields.get index).differential}) (saved : rows.get index = some actual) :
    (Fields.preparePhysical reading normalizers rotations initial fields rows none).val.get index = actual.val := by
  change (DependentVector.ofFn (fun index : Index bank =>
    (match rows.get index with
      | some actual => actual
      | none => ⟨Prepared.ofDifferential (fields.get index).differential
          (reading.entry index).interval.start (reading.entry index).interval.finish, rfl⟩).val)).get index = actual.val
  rewrite (config := {transparency := .default}) [DependentVector.ofFn_get, saved]
  rfl

end FieldPreparations

/-- Positive actual scalar readings make every original physical prefix have positive quadratic norm.

The proof follows the retained chronological prefix recurrence. Each
original factor norm is read from its same normalizer and rotation caches;
neither a factor product nor a prefix scan is reconstructed.
-/
theorem Normalizers.prefix_norm_positive (reading : Path bank) (normalizers : Normalizers reading)
    (positive : 0 < parameter)
    (defined : ∀ index : Index bank, (normalizers.get index).val.Defined
      (Point.environment (⟨(reading.entry index).interval.finish, 0⟩ : Point Rational)))
    (normalizerPositive : ∀ index : Index bank, 0 < (normalizers.get index).val.eval
      (Point.environment (⟨(reading.entry index).interval.finish, 0⟩ : Point Rational))) :
    ∀ (count : Nat) (bound : count ≤ bank.entries.length),
      0 < (⟨(reading.physicalPrefix count bound).re,
        (reading.physicalPrefix count bound).im⟩ : Pair Rational parameter).norm
  | 0, _ => by
      rewrite [reading.physicalPrefix_zero]
      exact (show (0 : Rational) < 1 by decide).trans_eq (by
        change (1 : Rational) = 1 * 1 + parameter * 0 * 0
        ring1)
  | count + 1, bound => by
      let index : Index bank := ⟨count, bound⟩
      have previous := normalizers.prefix_norm_positive reading positive defined normalizerPositive count
        ((Nat.le_succ count).trans bound)
      have next := (Arithmetic.pow_pos_direct (normalizerPositive index) 2).trans_eq
        (normalizers.factor_norm reading index positive (defined index)).symm
      have actual := congrArg (fun value : Canonical =>
        (⟨value.re, value.im⟩ : Pair Rational parameter).norm) (reading.physicalPrefix_succ index)
      rewrite [Quadratic.multiply_pair, Pair.norm_mul] at actual
      exact (Arithmetic.mul_pos_direct previous next).trans_eq actual.symm

/-- The same retained quotient Differential reads the supplied map's actual first partials. -/
private theorem horizontal_jet {map : RationalMap} (actual : RationalMap.Horizontal map 0)
    (differential : actual.curve.Differential) (first : RationalMap.FirstDerivatives)
    (equations : RationalMap.FirstDerivatives.Equations map first) (time : Rational)
    (defined : map.Defined (⟨time, 0⟩ : Point Rational)) :
    (⟨(differential.tangent time).re, (differential.tangent time).im⟩ : Point Rational) =
      ⟨(map.x.derivative 0).eval (Point.environment (⟨time, 0⟩ : Point Rational)),
        (map.y.derivative 0).eval (Point.environment (⟨time, 0⟩ : Point Rational))⟩ := by
  have jet := actual.tangent_of_partials differential first equations time defined
  rewrite [equations 0 0, equations 0 1] at jet
  exact Point.ext (congrArg Canonical.re jet) (congrArg Canonical.im jet)

/-- The actual inverse-field Differential has its full original frame jet, including the frame variation term.

The original base, coordinate and physical maps use independently supplied
first banks and the same quotient Differentials. Genuine metric and density
domains derive the inverse action; no pointwise derivative or coefficient
correspondence is supplied as an assumption.
-/
theorem Fields.frame_tangent {metric : Field} {density : RationalFunction 2}
    (factor : Field.DeterminantFactor.Factorization metric parameter density)
    (reading : Path bank) (normalizers : Normalizers reading)
    {preparations : Preparations reading} (rotations : Rotations reading preparations) (initial : Point Rational)
    (fields : Fields reading metric density normalizers rotations initial) (index : Index bank)
    (coordinate : RationalMap.Horizontal (fields.get index).coordinate.val 0)
    (coordinateDifferential : coordinate.curve.Differential)
    (baseFirst coordinateFirst physicalFirst : RationalMap.FirstDerivatives)
    (baseEquations : RationalMap.FirstDerivatives.Equations base baseFirst)
    (coordinateEquations : RationalMap.FirstDerivatives.Equations (fields.get index).coordinate.val coordinateFirst)
    (physicalEquations : RationalMap.FirstDerivatives.Equations (fields.get index).field.val physicalFirst)
    (time : Rational) (baseDefined : base.Defined ⟨time, 0⟩)
    (normalizerDefined : (normalizers.get index).val.Defined
      (Point.environment (⟨time, 0⟩ : Point Rational)))
    {admitted : metric.Admitted (base.eval ⟨time, 0⟩)}
    (data : Field.Differential metric (base.eval ⟨time, 0⟩) admitted) (connection : Connection data)
    (parameterMap : Pair.ParameterMap Rational data.form.determinant parameter)
    (frame : Gram.Frame data.form parameterMap (⟨1, 0⟩ : Point Rational))
    (densityOriginal : parameterMap.factor = density.eval (Point.environment (base.eval ⟨time, 0⟩)))
    (densityDefined : density.Defined (Point.environment (base.eval ⟨time, 0⟩))) :
    let velocity : Point Rational := ⟨(source.tangent time).re, (source.tangent time).im⟩
    let value : Point Rational :=
      ⟨((fields.get index).horizontal.curve.point time).re, ((fields.get index).horizontal.curve.point time).im⟩
    let derivative : Point Rational :=
      ⟨((fields.get index).differential.tangent time).re, ((fields.get index).differential.tangent time).im⟩
    let coordinateJet : Point Rational :=
      ⟨(coordinateDifferential.tangent time).re, (coordinateDifferential.tangent time).im⟩
    let correction := transform (Frame.variation connection frame velocity) value
    transform frame.map.matrix derivative =
      ⟨coordinateJet.x - correction.x, coordinateJet.y - correction.y⟩ := by
  let actual := fields.get index
  let input : Point Rational := ⟨time, 0⟩
  have rotationDomain : (reading.entry index).values.rotation.denominatorAt time ≠ 0 := by
    rewrite [(reading.entry index).values.rotation_eq]
    exact Step.Gram.rotation_defined factor.parameter_positive _ _ _
  have rotationDefined : (rotations.get index).val.Defined input := by
    rewrite [(rotations.get index).property]
    exact (preparations.get index).rationalMap_defined 0 input rotationDomain
  have coordinateDefined : actual.coordinate.val.Defined input := by
    rewrite [actual.coordinate.property]
    exact Step.Coframe.coordinates_defined parameter (normalizers.get index).val
      (rotations.get index).val (reading.coframeInitial index initial) input normalizerDefined rotationDefined
  have rawDefined := (Step.Coframe.inverse_field_point base actual.coordinate.val input baseDefined coordinateDefined
    data parameterMap frame densityOriginal densityDefined actual.inverse.val actual.inverse.property).1
  have fieldDefined : actual.field.val.Defined input := by
    rewrite [actual.field.property]
    exact rawDefined
  have jet := Step.Coframe.inverse_field_jet factor base actual.coordinate.val input baseDefined coordinateDefined
    data connection parameterMap frame densityOriginal densityDefined actual.inverse.val actual.inverse.property 0
  have fieldOriginal : actual.field.val =
      RationalMap.matrixAction actual.inverse.val actual.coordinate.val := actual.field.property
  have fieldValue := congrArg (fun field : RationalMap => field.eval input) fieldOriginal
  have fieldJet := congrArg (fun field : RationalMap =>
    (⟨(field.x.derivative 0).eval input.environment,
      (field.y.derivative 0).eval input.environment⟩ : Point Rational)) fieldOriginal
  dsimp only at jet ⊢
  rewrite [← fieldValue, ← fieldJet] at jet
  have baseJet := horizontal_jet path source baseFirst baseEquations time baseDefined
  have physicalJet := horizontal_jet actual.horizontal actual.differential
    physicalFirst physicalEquations time fieldDefined
  have coordinateJet := horizontal_jet coordinate coordinateDifferential
    coordinateFirst coordinateEquations time coordinateDefined
  have point := actual.horizontal.point time fieldDefined
  have physicalValue : (⟨(actual.horizontal.curve.point time).re,
      (actual.horizontal.curve.point time).im⟩ : Point Rational) = actual.field.val.eval input :=
    Point.ext (congrArg Canonical.re point) (congrArg Canonical.im point)
  change (⟨(coordinateDifferential.tangent time).re,
      (coordinateDifferential.tangent time).im⟩ : Point Rational) =
    ⟨(actual.coordinate.val.x.derivative 0).eval input.environment,
      (actual.coordinate.val.y.derivative 0).eval input.environment⟩ at coordinateJet
  have coordinateX := congrArg Point.x coordinateJet
  have coordinateY := congrArg Point.y coordinateJet
  change (coordinateDifferential.tangent time).re =
    (actual.coordinate.val.x.derivative 0).eval input.environment at coordinateX
  change (coordinateDifferential.tangent time).im =
    (actual.coordinate.val.y.derivative 0).eval input.environment at coordinateY
  rewrite [← baseJet, ← physicalJet, ← coordinateX, ← coordinateY, ← physicalValue] at jet
  exact jet

/-- The actual field's coframe norm reads its retained prefix, scalar and original input norm.

This is a pointwise identity on the entire admitted path domain. It
retains the actual finite normalizer value, without replacing it by an
exact metric scale ratio or a completed square root.
-/
theorem Fields.coframe_norm {metric : Field} {density : RationalFunction 2}
    (factor : Field.DeterminantFactor.Factorization metric parameter density)
    (reading : Path bank) (normalizers : Normalizers reading)
    {preparations : Preparations reading} (rotations : Rotations reading preparations) (initial : Point Rational)
    (fields : Fields reading metric density normalizers rotations initial) (index : Index bank) (time : Rational)
    (baseDefined : base.Defined ⟨time, 0⟩)
    (normalizerDefined : (normalizers.get index).val.Defined
      (Point.environment (⟨time, 0⟩ : Point Rational)))
    {admitted : metric.Admitted (base.eval ⟨time, 0⟩)}
    (data : Field.Differential metric (base.eval ⟨time, 0⟩) admitted)
    (parameterMap : Pair.ParameterMap Rational data.form.determinant parameter)
    (frame : Gram.Frame data.form parameterMap (⟨1, 0⟩ : Point Rational))
    (densityOriginal : parameterMap.factor = density.eval (Point.environment (base.eval ⟨time, 0⟩)))
    (densityDefined : density.Defined (Point.environment (base.eval ⟨time, 0⟩))) :
    let actual := transform frame.map.matrix
      (⟨((fields.get index).horizontal.curve.point time).re,
        ((fields.get index).horizontal.curve.point time).im⟩ : Point Rational)
    (⟨actual.x, actual.y⟩ : Pair Rational parameter).norm =
      (⟨(reading.physicalPrefix index.val index.isLt.le).re,
        (reading.physicalPrefix index.val index.isLt.le).im⟩ : Pair Rational parameter).norm *
          (normalizers.get index).val.eval (Point.environment (⟨time, 0⟩ : Point Rational)) ^ 2 *
            (⟨initial.x, initial.y⟩ : Pair Rational parameter).norm := by
  have actual := fields.point factor reading normalizers rotations initial index time baseDefined normalizerDefined
    data parameterMap frame densityOriginal densityDefined
  have rotationDomain : (reading.entry index).values.rotation.denominatorAt time ≠ 0 := by
    rewrite [(reading.entry index).values.rotation_eq]
    exact Step.Gram.rotation_defined factor.parameter_positive _ _ _
  have scalar := (reading.entry index).values.point_of_scalar (normalizers.get index).val
    (normalizers.get index).property time normalizerDefined rotationDomain
  have unit : (⟨((reading.entry index).values.rotation.point time).re,
      ((reading.entry index).values.rotation.point time).im⟩ : Pair Rational parameter).norm = 1 := by
    rewrite [(reading.entry index).values.rotation_eq]
    exact Step.Gram.rotation_norm factor.parameter_positive _ _ _
  have norm := congrArg (fun value : Point Rational => (⟨value.x, value.y⟩ : Pair Rational parameter).norm) actual.2
  dsimp only at norm ⊢
  change _ = (⟨(Quadratic.multiply parameter
    (Quadratic.multiply parameter (reading.physicalPrefix index.val index.isLt.le)
      ((reading.entry index).values.curve.point time)) ⟨initial.x, initial.y⟩).re,
    (Quadratic.multiply parameter
      (Quadratic.multiply parameter (reading.physicalPrefix index.val index.isLt.le)
        ((reading.entry index).values.curve.point time))
          ⟨initial.x, initial.y⟩).im⟩ : Pair Rational parameter).norm at norm
  rewrite [Quadratic.multiply_pair, Pair.norm_mul, Quadratic.multiply_pair, Pair.norm_mul, scalar.2] at norm
  have stepNorm : (⟨(((⟨(normalizers.get index).val.eval
      (Point.environment (⟨time, 0⟩ : Point Rational)), 0⟩ : Canonical) *
        (reading.entry index).values.rotation.point time)).re,
      (((⟨(normalizers.get index).val.eval
        (Point.environment (⟨time, 0⟩ : Point Rational)), 0⟩ : Canonical) *
          (reading.entry index).values.rotation.point time)).im⟩ : Pair Rational parameter).norm =
        (normalizers.get index).val.eval (Point.environment (⟨time, 0⟩ : Point Rational)) ^ 2 := by
    calc
      _ = (normalizers.get index).val.eval (Point.environment (⟨time, 0⟩ : Point Rational)) ^ 2 *
          (⟨((reading.entry index).values.rotation.point time).re,
            ((reading.entry index).values.rotation.point time).im⟩ : Pair Rational parameter).norm := by
        dsimp only [Pair.norm, Gaussian.Basic.mul_re, Gaussian.Basic.mul_im]
        ring1
      _ = _ := by rewrite [unit]; ring1
  exact norm.trans (by rewrite [stepNorm]; rfl)

/-- Genuine positive scalar domains exclude zero on every admitted point of the same physical word.

Positive endpoint scalars pay the original saved prefix. The current
positive scalar and nonzero input then give a positive actual coframe
norm. No endpoint-only nonvanishing or desired winding is assumed.
-/
theorem Fields.nonzero {metric : Field} {density : RationalFunction 2}
    (factor : Field.DeterminantFactor.Factorization metric parameter density)
    (reading : Path bank) (normalizers : Normalizers reading)
    {preparations : Preparations reading} (rotations : Rotations reading preparations) (initial : Point Rational)
    (initialNonzero : initial ≠ ⟨0, 0⟩)
    (fields : Fields reading metric density normalizers rotations initial) (index : Index bank) (time : Rational)
    (endpointDefined : ∀ index : Index bank, (normalizers.get index).val.Defined
      (Point.environment (⟨(reading.entry index).interval.finish, 0⟩ : Point Rational)))
    (endpointPositive : ∀ index : Index bank, 0 < (normalizers.get index).val.eval
      (Point.environment (⟨(reading.entry index).interval.finish, 0⟩ : Point Rational)))
    (baseDefined : base.Defined ⟨time, 0⟩)
    (normalizerDefined : (normalizers.get index).val.Defined
      (Point.environment (⟨time, 0⟩ : Point Rational)))
    (normalizerPositive : 0 < (normalizers.get index).val.eval
      (Point.environment (⟨time, 0⟩ : Point Rational)))
    {admitted : metric.Admitted (base.eval ⟨time, 0⟩)}
    (data : Field.Differential metric (base.eval ⟨time, 0⟩) admitted)
    (parameterMap : Pair.ParameterMap Rational data.form.determinant parameter)
    (frame : Gram.Frame data.form parameterMap (⟨1, 0⟩ : Point Rational))
    (densityOriginal : parameterMap.factor = density.eval (Point.environment (base.eval ⟨time, 0⟩)))
    (densityDefined : density.Defined (Point.environment (base.eval ⟨time, 0⟩))) :
    (⟨((fields.get index).horizontal.curve.point time).re,
      ((fields.get index).horizontal.curve.point time).im⟩ : Point Rational) ≠ ⟨0, 0⟩ := by
  have initialPair : (⟨initial.x, initial.y⟩ : Pair Rational parameter) ≠ 0 := by
    intro zero
    exact initialNonzero (Point.ext (congrArg Pair.re zero) (congrArg Pair.im zero))
  have prefixPositive := normalizers.prefix_norm_positive reading factor.parameter_positive
    endpointDefined endpointPositive
    index.val index.isLt.le
  have positive := Arithmetic.mul_pos_direct
    (Arithmetic.mul_pos_direct prefixPositive (Arithmetic.pow_pos_direct normalizerPositive 2))
    (Pair.norm_pos factor.parameter_positive _ initialPair)
  have norm := fields.coframe_norm factor reading normalizers rotations initial index time baseDefined
    normalizerDefined data parameterMap frame densityOriginal densityDefined
  intro zero
  dsimp only at norm
  rewrite [zero] at norm
  have scalarZero : (⟨(transform frame.map.matrix (⟨0, 0⟩ : Point Rational)).x,
      (transform frame.map.matrix (⟨0, 0⟩ : Point Rational)).y⟩ : Pair Rational parameter).norm = 0 := by
    dsimp only [transform, Pair.norm]
    ring1
  exact positive.ne' (norm.symm.trans scalarZero)

/-- Independent denominator clearings preserve the same actual upper-triangular action by their positive ratio. -/
private theorem cleared_frame (point image : Pair Rational parameter) (first mixed last source target : Rational)
    (sourceNonzero : source ≠ 0)
    (original : image = ⟨first * point.re + mixed * point.im, last * point.im⟩) :
    Pair.scale target image = Pair.scale (target / source)
      ⟨first * (Pair.scale source point).re + mixed * (Pair.scale source point).im,
        last * (Pair.scale source point).im⟩ := by
  rewrite [original]
  have cancelled := Fraction.Field.div_mul_cancel_of_ne target source sourceNonzero
  apply Pair.ext
  · dsimp only [Pair.scale]
    calc
      _ = ((target / source) * source) * (first * point.re + mixed * point.im) :=
        congrArg (fun value : Rational => value * (first * point.re + mixed * point.im)) cancelled.symm
      _ = _ := by ring1
  · dsimp only [Pair.scale]
    calc
      _ = ((target / source) * source) * (last * point.im) :=
        congrArg (fun value : Rational => value * (last * point.im)) cancelled.symm
      _ = _ := by ring1

/-- Original physical and coframe-coordinate scans retain their exact raw winding and open endpoint carries.

The varying coframe comes from the original metric, density and actual
pointwise frames. Its genuine finite diagonal floors and mixed bound pay
the existing triangular comparison theorem. Both original preparations,
denominator clearings and independent scans remain operands; equal open
full lifts are not inferred from equal crossings.
-/
theorem Fields.frame_readings {metric : Field} {density : RationalFunction 2}
    (factor : Field.DeterminantFactor.Factorization metric parameter density)
    (reading : Path bank) (normalizers : Normalizers reading)
    {preparations : Preparations reading} (rotations : Rotations reading preparations) (initial : Point Rational)
    (fields : Fields reading metric density normalizers rotations initial) (index : Index bank)
    (coordinate : RationalMap.Horizontal (fields.get index).coordinate.val 0)
    (start stop : Rational) (physical : Prepared (fields.get index).horizontal.curve start stop)
    (coordinates : Prepared coordinate.curve start stop)
    (physicalScan : Comparison physical.edge parameter) (coordinateScan : Comparison coordinates.edge parameter)
    (interval : coordinateScan.interval = physicalScan.interval)
    (proper : physicalScan.interval.lower < physicalScan.interval.upper)
    (admitted : ∀ time, physicalScan.interval.Contains time → metric.Admitted (base.eval ⟨time, 0⟩))
    (numeric : ∀ time inside, Field.Differential metric (base.eval ⟨time, 0⟩) (admitted time inside))
    (parameterMaps : ∀ time inside, Pair.ParameterMap Rational (numeric time inside).form.determinant parameter)
    (frames : ∀ time inside, Gram.Frame (numeric time inside).form (parameterMaps time inside)
      (⟨1, 0⟩ : Point Rational))
    (baseDefined : ∀ time, physicalScan.interval.Contains time → base.Defined ⟨time, 0⟩)
    (normalizerDefined : ∀ time, physicalScan.interval.Contains time → (normalizers.get index).val.Defined
      (Point.environment (⟨time, 0⟩ : Point Rational)))
    (densityOriginal : ∀ time inside, (parameterMaps time inside).factor =
      density.eval (Point.environment (base.eval ⟨time, 0⟩)))
    (densityDefined : ∀ time, physicalScan.interval.Contains time → density.Defined
      (Point.environment (base.eval ⟨time, 0⟩)))
    (lowerA lowerD ceiling : Rational) (positiveA : 0 < lowerA) (positiveD : 0 < lowerD)
    (ceilingNonnegative : 0 ≤ ceiling)
    (bounds : ∀ time, physicalScan.interval.Contains time →
      lowerA ≤ metric.xx.eval (Point.environment (base.eval ⟨time, 0⟩)) ∧
        lowerD ≤ density.eval (Point.environment (base.eval ⟨time, 0⟩)) ∧
          metric.xy.eval (Point.environment (base.eval ⟨time, 0⟩)) ^ 2 ≤ ceiling) :
    coordinateScan.traversal.crossings = physicalScan.traversal.crossings ∧
      coordinates.edge.doubledWinding = physical.edge.doubledWinding ∧
      coordinateScan.traversal.turn.winding - physicalScan.traversal.turn.winding =
        Turn.Direction.branchCarry physicalScan.traversal.initial.direction physicalScan.traversal.terminal.direction -
          Turn.Direction.branchCarry coordinateScan.traversal.initial.direction
            coordinateScan.traversal.terminal.direction ∧
      (physicalScan.traversal.terminal.direction = physicalScan.traversal.initial.direction →
        coordinateScan.traversal.terminal.direction = coordinateScan.traversal.initial.direction →
        coordinateScan.traversal.turn = physicalScan.traversal.turn) := by
  let input (time : Rational) : Point Rational := ⟨time, 0⟩
  let first (time : Rational) := metric.xx.eval (Point.environment (base.eval (input time)))
  let mixed (time : Rational) := metric.xy.eval (Point.environment (base.eval (input time)))
  let last (time : Rational) := density.eval (Point.environment (base.eval (input time)))
  let physicalScale (time : Rational) := ((fields.get index).horizontal.curve.denominatorAt time).normSq
  let coordinateScale (time : Rational) := (coordinate.curve.denominatorAt time).normSq
  have domains (time : Rational) (inside : physicalScan.interval.Contains time) :
      (fields.get index).horizontal.curve.denominatorAt time ≠ 0 ∧ coordinate.curve.denominatorAt time ≠ 0 := by
    have rotationDomain : (reading.entry index).values.rotation.denominatorAt time ≠ 0 := by
      rewrite [(reading.entry index).values.rotation_eq]
      exact Step.Gram.rotation_defined factor.parameter_positive _ _ _
    have rotationDefined : (rotations.get index).val.Defined (input time) := by
      rewrite [(rotations.get index).property]
      exact (preparations.get index).rationalMap_defined 0 (input time) rotationDomain
    have actual := (fields.get index).point time (baseDefined time inside) (normalizerDefined time inside)
      rotationDefined (numeric time inside) (parameterMaps time inside) (frames time inside)
      (densityOriginal time inside) (densityDefined time inside)
    have coordinateDefined : (fields.get index).coordinate.val.Defined (input time) := by
      rewrite [(fields.get index).coordinate.property]
      exact Step.Coframe.coordinates_defined parameter (normalizers.get index).val (rotations.get index).val
        (reading.coframeInitial index initial) (input time) (normalizerDefined time inside) rotationDefined
    exact ⟨actual.1, coordinate.defined time coordinateDefined⟩
  have scales (time : Rational) (inside : physicalScan.interval.Contains time) :
      0 < physicalScale time ∧ 0 < coordinateScale time :=
    ⟨physical.scale_positive time (domains time inside).1, coordinates.scale_positive time (domains time inside).2⟩
  apply Comparison.positive_triangular_readings physicalScan coordinateScan interval proper
    first mixed last (fun time => coordinateScale time / physicalScale time)
    lowerA lowerD ceiling positiveA positiveD ceilingNonnegative bounds
    (fun time inside => Fraction.Order.Field.div_pos_direct (scales time inside).2 (scales time inside).1)
  intro time inside
  let data := numeric time inside
  let frame := frames time inside
  have rotationDomain : (reading.entry index).values.rotation.denominatorAt time ≠ 0 := by
    rewrite [(reading.entry index).values.rotation_eq]
    exact Step.Gram.rotation_defined factor.parameter_positive _ _ _
  have rotationDefined : (rotations.get index).val.Defined (input time) := by
    rewrite [(rotations.get index).property]
    exact (preparations.get index).rationalMap_defined 0 (input time) rotationDomain
  have actual := (fields.get index).point time (baseDefined time inside) (normalizerDefined time inside)
    rotationDefined data (parameterMaps time inside) frame (densityOriginal time inside) (densityDefined time inside)
  have coordinateDefined : (fields.get index).coordinate.val.Defined (input time) := by
    rewrite [(fields.get index).coordinate.property]
    exact Step.Coframe.coordinates_defined parameter (normalizers.get index).val (rotations.get index).val
      (reading.coframeInitial index initial) (input time) (normalizerDefined time inside) rotationDefined
  have point := coordinate.point time coordinateDefined
  have coordinatePoint : (⟨(coordinate.curve.point time).re, (coordinate.curve.point time).im⟩ : Point Rational) =
      transform frame.map.matrix
        ⟨((fields.get index).horizontal.curve.point time).re,
          ((fields.get index).horizontal.curve.point time).im⟩ :=
    (Point.ext (congrArg Canonical.re point) (congrArg Canonical.im point)).trans actual.2.symm
  have xx : first time = data.form.matrix.a :=
    (congrArg (fun form : Gram Rational => form.matrix.a) data.form_eq).symm
  have xy : mixed time = data.form.matrix.b :=
    (congrArg (fun form : Gram Rational => form.matrix.b) data.form_eq).symm
  have frameValue := frame.first_axis_matrix
  have original : coordinates.position parameter time =
      (⟨first time * (physical.position parameter time).re + mixed time * (physical.position parameter time).im,
        last time * (physical.position parameter time).im⟩ : Pair Rational parameter) := by
    rewrite [frameValue, ← xx, ← xy, densityOriginal time inside] at coordinatePoint
    dsimp only [Prepared.position]
    apply Pair.ext
    · exact (congrArg Point.x coordinatePoint).trans (by dsimp only [transform])
    · exact (congrArg Point.y coordinatePoint).trans (by dsimp only [transform, last, input]; ring1)
  rewrite [physical.value_eq parameter time (domains time inside).1,
    coordinates.value_eq parameter time (domains time inside).2]
  exact cleared_frame (physical.position parameter time) (coordinates.position parameter time)
    (first time) (mixed time) (last time) (physicalScale time) (coordinateScale time)
    (scales time inside).1.ne' original

namespace Fields

variable {metric : Field} {density : RationalFunction 2}
  (factor : Field.DeterminantFactor.Factorization metric parameter density)
  (reading : Path bank) (normalizers : Normalizers reading)
  {preparations : Preparations reading} (rotations : Rotations reading preparations)
  (initial : Point Rational) (fields : Fields reading metric density normalizers rotations initial)
  (coordinates : ∀ index : Index bank, RationalMap.Horizontal (fields.get index).coordinate.val 0)
  (endpointDefined : ∀ index : Index bank, (normalizers.get index).val.Defined
    (Point.environment (⟨(reading.entry index).interval.finish, 0⟩ : Point Rational)))

include factor in
/-- Retained map domains give the actual coordinate curve its denominator exclusion.

The positive quadratic parameter certifies the saved rotation domain.
The original coordinate factory then combines that domain with the supplied
normalizer domain, without reconstructing either map.
-/
theorem coordinate_domain (index : Index bank) (time : Rational)
    (defined : (normalizers.get index).val.Defined (Point.environment (⟨time, 0⟩ : Point Rational))) :
    (coordinates index).curve.denominatorAt time ≠ 0 := by
  have rotationDomain : (reading.entry index).values.rotation.denominatorAt time ≠ 0 := by
    rewrite [(reading.entry index).values.rotation_eq]
    exact Step.Gram.rotation_defined factor.parameter_positive _ _ _
  have rotationDefined : (rotations.get index).val.Defined (⟨time, 0⟩ : Point Rational) := by
    rewrite [(rotations.get index).property]
    exact (preparations.get index).rationalMap_defined 0 _ rotationDomain
  apply (coordinates index).defined time
  rewrite [(fields.get index).coordinate.property]
  exact Step.Coframe.coordinates_defined parameter (normalizers.get index).val (rotations.get index).val
    (reading.coframeInitial index initial) _ defined rotationDefined

include factor in
/-- The same current frame relates the retained coordinate and physical curve points.

The original horizontal readback and physical-field equation use the same
base time, admitted metric, density and frame. Both original curve owners
remain in the resulting equality.
-/
theorem coordinate_frame (index : Index bank) (time : Rational)
    (baseDefined : base.Defined ⟨time, 0⟩)
    (defined : (normalizers.get index).val.Defined (Point.environment (⟨time, 0⟩ : Point Rational)))
    {admitted : metric.Admitted (base.eval ⟨time, 0⟩)}
    (data : Field.Differential metric (base.eval ⟨time, 0⟩) admitted)
    (parameterMap : Pair.ParameterMap Rational data.form.determinant parameter)
    (frame : Gram.Frame data.form parameterMap (⟨1, 0⟩ : Point Rational))
    (densityOriginal : parameterMap.factor = density.eval (Point.environment (base.eval ⟨time, 0⟩)))
    (densityDefined : density.Defined (Point.environment (base.eval ⟨time, 0⟩))) :
    (⟨((coordinates index).curve.point time).re, ((coordinates index).curve.point time).im⟩ : Point Rational) =
      transform frame.map.matrix
        ⟨((fields.get index).horizontal.curve.point time).re, ((fields.get index).horizontal.curve.point time).im⟩ := by
  have rotationDomain : (reading.entry index).values.rotation.denominatorAt time ≠ 0 := by
    rewrite [(reading.entry index).values.rotation_eq]
    exact Step.Gram.rotation_defined factor.parameter_positive _ _ _
  have rotationDefined : (rotations.get index).val.Defined (⟨time, 0⟩ : Point Rational) := by
    rewrite [(rotations.get index).property]
    exact (preparations.get index).rationalMap_defined 0 _ rotationDomain
  have actual := (fields.get index).point time baseDefined defined rotationDefined data parameterMap frame
    densityOriginal densityDefined
  have coordinateDefined : (fields.get index).coordinate.val.Defined (⟨time, 0⟩ : Point Rational) := by
    rewrite [(fields.get index).coordinate.property]
    exact Step.Coframe.coordinates_defined parameter (normalizers.get index).val (rotations.get index).val
      (reading.coframeInitial index initial) _ defined rotationDefined
  have position := (coordinates index).point time coordinateDefined
  exact (Point.ext (congrArg Canonical.re position) (congrArg Canonical.im position)).trans actual.2.symm

variable
  {start finish : Rational}
  (chain : Partition.Interval.Chain start finish (bank.entries.map Entry.interval))
  (baseStartDefined : ∀ index : Index bank, base.Defined ⟨(reading.entry index).interval.start, 0⟩)
  (startAdmitted : ∀ index : Index bank, metric.Admitted (base.eval ⟨(reading.entry index).interval.start, 0⟩))
  (startData : (index : Index bank) →
    Field.Differential metric (base.eval ⟨(reading.entry index).interval.start, 0⟩) (startAdmitted index))
  (startMaps : ∀ index, Pair.ParameterMap Rational (startData index).form.determinant parameter)
  (startFrames : ∀ index, Gram.Frame (startData index).form (startMaps index) (⟨1, 0⟩ : Point Rational))
  (startDensityOriginal : ∀ index, (startMaps index).factor =
    density.eval (Point.environment (base.eval ⟨(reading.entry index).interval.start, 0⟩)))
  (startDensityDefined : ∀ index, density.Defined
    (Point.environment (base.eval ⟨(reading.entry index).interval.start, 0⟩)))
  (targets : Index bank → RationalFunction 2)
  (targetOriginal : ∀ index, targets index =
    Step.Coframe.normalizerTarget metric base (startData index).form.matrix.a)
  (counts : Index bank → Nat)
  (normalizerOriginal : ∀ index, (normalizers.get index).val =
    RationalFunction.SquareRoot.refine (targets index) (counts index)
      (RationalFunction.SquareRoot.step (targets index) (RationalFunction.constant 1)))

include factor chain baseStartDefined endpointDefined startData startMaps startFrames
  startDensityOriginal startDensityDefined targetOriginal normalizerOriginal in
/-- Adjacent finite Newton fields give their coordinate curves chronological endpoint meetings.

The original interval chain identifies their endpoint times. The retained
unit-seeded Newton factory and saved prefix recurrence give the physical
meeting, which the same current frame transports to the coordinate curves.
-/
theorem coordinate_meetings (left right : Index bank) (adjacent : left.val + 1 = right.val) :
    (coordinates left).curve.point (reading.entry left).interval.finish =
      (coordinates right).curve.point (reading.entry right).interval.start := by
  have bound := adjacent.trans_lt right.isLt
  have sameIndex : (⟨left.val + 1, bound⟩ : Index bank) = right := Fin.ext adjacent
  have times := chain.adjacent left.val (by rewrite [List.Map.length_map]; exact bound)
  rewrite [List.Map.getElem_map Entry.interval bank.entries left.val left.isLt _,
    List.Map.getElem_map Entry.interval bank.entries (left.val + 1) bound _] at times
  change (reading.entry left).interval.finish = (reading.entry ⟨left.val + 1, bound⟩).interval.start at times
  rewrite [sameIndex] at times
  have firstDefined := RationalFunction.defined_congr (normalizers.get left).val
    (Point.environment (⟨(reading.entry left).interval.finish, 0⟩ : Point Rational))
    (Point.environment (⟨(reading.entry right).interval.start, 0⟩ : Point Rational))
    (fun coordinate => congrArg (fun time : Rational =>
      Point.environment (⟨time, 0⟩ : Point Rational) coordinate) times) (endpointDefined left)
  have rightNormalizer := Step.Coframe.normalizer_initial base (reading.entry right).interval.start
    (baseStartDefined right) (startData right) (targets right) (targetOriginal right)
    (counts right) (normalizers.get right).val (normalizerOriginal right)
  have firstCoordinate := coordinate_frame factor reading normalizers rotations initial fields coordinates left
    (reading.entry right).interval.start (baseStartDefined right) firstDefined
    (startData right) (startMaps right) (startFrames right) (startDensityOriginal right) (startDensityDefined right)
  have lastCoordinate := coordinate_frame factor reading normalizers rotations initial fields coordinates right
    (reading.entry right).interval.start (baseStartDefined right) rightNormalizer.1
    (startData right) (startMaps right) (startFrames right) (startDensityOriginal right) (startDensityDefined right)
  have actual := fields.continuous factor reading normalizers rotations initial left right adjacent start finish chain
    (baseStartDefined right) (endpointDefined left) (startData right) (startMaps right) (startFrames right)
    (startDensityOriginal right) (startDensityDefined right) (targets right) (targetOriginal right)
    (counts right) (normalizerOriginal right)
  have atTime := congrArg (fun time : Rational =>
    (fields.get left).horizontal.curve.point time) times
  have physical := atTime.symm.trans actual.2.2
  have framed := congrArg (fun value : Canonical => transform (startFrames right).map.matrix
    (⟨value.re, value.im⟩ : Point Rational)) physical
  have joined := firstCoordinate.trans (framed.trans lastCoordinate.symm)
  have atCoordinate := congrArg (fun time : Rational => (coordinates left).curve.point time) times
  exact atCoordinate.trans (Canonical.ext (congrArg Point.x joined) (congrArg Point.y joined))

variable (images : ∀ index : Index bank, Prepared (coordinates index).curve
    (reading.entry index).interval.start (reading.entry index).interval.finish)
  (scans : ∀ index : Index bank, Comparison (images index).edge parameter)
  (normalizerDefined : ∀ index time, (reading.entry index).interval.start ≤ time →
    time ≤ (reading.entry index).interval.finish → (normalizers.get index).val.Defined
      (Point.environment (⟨time, 0⟩ : Point Rational)))
  (proper : ∀ index : Index bank, (reading.entry index).interval.start < (reading.entry index).interval.finish)

include factor normalizerDefined proper in
/-- The original adjacent coordinate scans meet through their retained Newton fields.

The supplied adjacent coordinate points and true normalizer domains concern the same retained fields.
The original prepared images and their independent scans transport those points to their stored directions.
-/
theorem scan_meetings
    (pointMeetings : ∀ left right : Index bank, left.val + 1 = right.val →
      (coordinates left).curve.point (reading.entry left).interval.finish =
        (coordinates right).curve.point (reading.entry right).interval.start)
    (left right : Index bank) (adjacent : left.val + 1 = right.val) :
    (scans left).traversal.terminal.direction = (scans right).traversal.initial.direction := by
  let domains := fun (index : Index bank) (time : Rational)
      (inside : (scans index).interval.Contains time) => by
    have start : (scans index).interval.lower = (reading.entry index).interval.start :=
      (scans index).start_eq.trans (images index).edge_start
    have finish : (scans index).interval.upper = (reading.entry index).interval.finish :=
      (scans index).stop_eq.trans (images index).edge_stop
    exact coordinate_domain factor reading normalizers rotations initial fields coordinates index time
      (normalizerDefined index time (start.symm.trans_le inside.1) (inside.2.trans_eq finish))
  have start (index : Index bank) : (scans index).interval.lower = (reading.entry index).interval.start :=
    (scans index).start_eq.trans (images index).edge_start
  have finish (index : Index bank) : (scans index).interval.upper = (reading.entry index).interval.finish :=
    (scans index).stop_eq.trans (images index).edge_stop
  have leftDomain : (coordinates left).curve.denominatorAt (scans left).interval.upper ≠ 0 := by
    apply domains left
    change (scans left).interval.lower ≤ _ ∧ _ ≤ (scans left).interval.upper
    rewrite [start, finish]
    exact ⟨(proper left).le, Basic.le_refl _⟩
  have rightDomain : (coordinates right).curve.denominatorAt (scans right).interval.lower ≠ 0 := by
    apply domains right
    change (scans right).interval.lower ≤ _ ∧ _ ≤ (scans right).interval.upper
    rewrite [start, finish]
    exact ⟨Basic.le_refl _, (proper right).le⟩
  apply (images left).sample_direction_eq_of_point_eq (images right) parameter _ _
    (scans left).traversal.terminal (scans right).traversal.initial leftDomain rightDomain
  rewrite [start, finish]
  exact pointMeetings left right adjacent

end Fields

section SeparateWords

open Purelib.Geometry.Plane.Point.Vector (transform)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Integration.Partition (Interval)

variable {leftScalar rightScalar : RationalFunction 2} {leftBase rightBase : RationalMap}
  {leftPath : RationalMap.Horizontal leftBase 0} {rightPath : RationalMap.Horizontal rightBase 0}
  {leftSource : leftPath.curve.Differential} {rightSource : rightPath.curve.Differential}
  {leftCoefficient rightCoefficient : Rational → Rational} {parameter : Rational}
  {leftFamily rightFamily : Rational → RationalMap}
  {leftBank : Bank leftScalar leftPath leftSource leftCoefficient (Step.Gram.rotation parameter)
    (Quadratic.multiply parameter) leftFamily}
  {rightBank : Bank rightScalar rightPath rightSource rightCoefficient (Step.Gram.rotation parameter)
    (Quadratic.multiply parameter) rightFamily}
  {leftMetric rightMetric : Field} {leftDensity rightDensity : RationalFunction 2}
  (leftFactor : Field.DeterminantFactor.Factorization leftMetric parameter leftDensity)
  (rightFactor : Field.DeterminantFactor.Factorization rightMetric parameter rightDensity)
  (left : Path leftBank) (right : Path rightBank)
  (leftNormalizers : Normalizers left) (rightNormalizers : Normalizers right)
  {leftPreparations : Preparations left} {rightPreparations : Preparations right}
  (leftRotations : Rotations left leftPreparations) (rightRotations : Rotations right rightPreparations)
  (leftInitial rightInitial : Point Rational)
  (leftFields : Fields left leftMetric leftDensity leftNormalizers leftRotations leftInitial)
  (rightFields : Fields right rightMetric rightDensity rightNormalizers rightRotations rightInitial)
  (leftCoordinates : ∀ index, RationalMap.Horizontal (leftFields.get index).coordinate.val 0)
  (rightCoordinates : ∀ index, RationalMap.Horizontal (rightFields.get index).coordinate.val 0)
  (last : Index leftBank) (lastOriginal : last.val + 1 = leftBank.entries.length)
  (first : Index rightBank) (firstOriginal : first.val = 0)
  (leftStart leftFinish : Rational)
  (chain : Interval.Chain leftStart leftFinish (leftBank.entries.map Entry.interval))
  (leftBaseDefined : leftBase.Defined ⟨leftFinish, 0⟩)
  (rightBaseDefined : rightBase.Defined ⟨(right.entry first).interval.start, 0⟩)
  (leftDefined : (leftNormalizers.get last).val.Defined (Point.environment (⟨leftFinish, 0⟩ : Point Rational)))
  {leftAdmitted : leftMetric.Admitted (leftBase.eval ⟨leftFinish, 0⟩)}
  {rightAdmitted : rightMetric.Admitted (rightBase.eval ⟨(right.entry first).interval.start, 0⟩)}
  (leftData : Field.Differential leftMetric (leftBase.eval ⟨leftFinish, 0⟩) leftAdmitted)
  (rightData : Field.Differential rightMetric (rightBase.eval ⟨(right.entry first).interval.start, 0⟩) rightAdmitted)
  (leftMap : Pair.ParameterMap Rational leftData.form.determinant parameter)
  (rightMap : Pair.ParameterMap Rational rightData.form.determinant parameter)
  (leftFrame : Gram.Frame leftData.form leftMap (⟨1, 0⟩ : Point Rational))
  (rightFrame : Gram.Frame rightData.form rightMap (⟨1, 0⟩ : Point Rational))
  (leftDensityOriginal : leftMap.factor = leftDensity.eval (Point.environment (leftBase.eval ⟨leftFinish, 0⟩)))
  (rightDensityOriginal : rightMap.factor = rightDensity.eval
    (Point.environment (rightBase.eval ⟨(right.entry first).interval.start, 0⟩)))
  (leftDensityDefined : leftDensity.Defined (Point.environment (leftBase.eval ⟨leftFinish, 0⟩)))
  (rightDensityDefined : rightDensity.Defined
    (Point.environment (rightBase.eval ⟨(right.entry first).interval.start, 0⟩)))
  (target : RationalFunction 2)
  (targetOriginal : target = Step.Coframe.normalizerTarget rightMetric rightBase rightData.form.matrix.a)
  (count : Nat)
  (normalizerOriginal : (rightNormalizers.get first).val = RationalFunction.SquareRoot.refine target count
    (RationalFunction.SquareRoot.step target (RationalFunction.constant 1)))
  (leftImage : Prepared (leftCoordinates last).curve (left.entry last).interval.start
    (left.entry last).interval.finish)
  (rightImage : Prepared (rightCoordinates first).curve (right.entry first).interval.start
    (right.entry first).interval.finish)
  (leftScan : Comparison leftImage.edge parameter) (rightScan : Comparison rightImage.edge parameter)

include leftFactor rightFactor lastOriginal firstOriginal leftStart chain leftBaseDefined rightBaseDefined leftDefined
  leftFrame rightFrame leftDensityOriginal rightDensityOriginal leftDensityDefined rightDensityDefined
  target targetOriginal count normalizerOriginal in
/-- The two original fields and scans retain their own terminal and initial coframe readings. -/
private theorem seam_readings :
    let leftPhysical :=
      (⟨((leftFields.get last).horizontal.curve.point (left.entry last).interval.finish).re,
        ((leftFields.get last).horizontal.curve.point (left.entry last).interval.finish).im⟩ : Point Rational)
    let rightPhysical :=
      (⟨((rightFields.get first).horizontal.curve.point (right.entry first).interval.start).re,
        ((rightFields.get first).horizontal.curve.point (right.entry first).interval.start).im⟩ : Point Rational)
    let leftEnd := left.coframeEndpoint leftInitial
    (transform leftFrame.map.matrix leftPhysical = leftEnd ∧
      transform rightFrame.map.matrix rightPhysical = rightInitial) ∧
    (leftImage.position parameter leftScan.interval.upper = ⟨leftEnd.x, leftEnd.y⟩ ∧
      rightImage.position parameter rightScan.interval.lower = ⟨rightInitial.x, rightInitial.y⟩) ∧
    (leftCoordinates last).curve.denominatorAt leftScan.interval.upper ≠ 0 ∧
    (rightCoordinates first).curve.denominatorAt rightScan.interval.lower ≠ 0 := by
  have leftEndpoint := leftFields.endpoint leftFactor left leftNormalizers leftRotations leftInitial last
    lastOriginal leftStart leftFinish chain leftBaseDefined leftDefined leftData leftMap leftFrame
    leftDensityOriginal leftDensityDefined
  have rightStart := rightFields.start rightFactor right rightNormalizers rightRotations rightInitial first
    rightBaseDefined rightData rightMap rightFrame rightDensityOriginal rightDensityDefined target targetOriginal
    count normalizerOriginal
  have normalizer := Step.Coframe.normalizer_initial rightBase (right.entry first).interval.start rightBaseDefined
    rightData target targetOriginal count (rightNormalizers.get first).val normalizerOriginal
  have leftCoordinate := leftFields.coordinate_frame leftFactor left leftNormalizers leftRotations leftInitial
    leftCoordinates last leftFinish leftBaseDefined leftDefined leftData leftMap leftFrame
    leftDensityOriginal leftDensityDefined
  have rightCoordinate := rightFields.coordinate_frame rightFactor right rightNormalizers rightRotations rightInitial
    rightCoordinates first (right.entry first).interval.start rightBaseDefined normalizer.1 rightData rightMap
    rightFrame rightDensityOriginal rightDensityDefined
  have prefixOriginal := right.physicalPrefix_congr first.val 0 first.isLt.le (Nat.zero_le _) firstOriginal
  have rightInitialOriginal : right.coframeInitial first rightInitial = rightInitial := by
    dsimp only [coframeInitial]
    rewrite [prefixOriginal, right.physicalPrefix_zero]
    apply Point.ext
    · change 1 * _ - parameter * 0 * _ = _; ring1
    · change 1 * _ + 0 * _ = _; ring1
  have leftPoint := leftCoordinate.trans leftEndpoint.2
  have rightPoint := rightCoordinate.trans (rightStart.2.trans rightInitialOriginal)
  have endpoint := chain.last_finish last.val (by rewrite [List.Map.length_map]; exact last.isLt)
    (by rewrite [List.Map.length_map]; exact lastOriginal)
  rewrite [List.Map.getElem_map Entry.interval leftBank.entries last.val last.isLt _] at endpoint
  change (left.entry last).interval.finish = leftFinish at endpoint
  have leftCoordinateDefined := leftFields.coordinate_domain leftFactor left leftNormalizers leftRotations leftInitial
    leftCoordinates last leftFinish leftDefined
  have rightCoordinateDefined := rightFields.coordinate_domain rightFactor right rightNormalizers rightRotations
    rightInitial rightCoordinates first (right.entry first).interval.start normalizer.1
  have leftTime : leftScan.interval.upper = (left.entry last).interval.finish :=
    leftScan.stop_eq.trans leftImage.edge_stop
  have rightTime : rightScan.interval.lower = (right.entry first).interval.start :=
    rightScan.start_eq.trans rightImage.edge_start
  have leftDenominator : (leftCoordinates last).curve.denominatorAt leftScan.interval.upper ≠ 0 := fun zero =>
    leftCoordinateDefined ((congrArg (fun time => (leftCoordinates last).curve.denominatorAt time)
      (leftTime.trans endpoint)).symm.trans zero)
  have rightDenominator : (rightCoordinates first).curve.denominatorAt rightScan.interval.lower ≠ 0 := fun zero =>
    rightCoordinateDefined ((congrArg (fun time => (rightCoordinates first).curve.denominatorAt time)
      rightTime).symm.trans zero)
  have leftScanTime := leftTime.trans endpoint
  dsimp only
  refine ⟨⟨?_, rightStart.2.trans rightInitialOriginal⟩, ⟨?_, ?_⟩, leftDenominator, rightDenominator⟩
  · exact (congrArg (fun time => transform leftFrame.map.matrix
      ⟨((leftFields.get last).horizontal.curve.point time).re,
        ((leftFields.get last).horizontal.curve.point time).im⟩) endpoint).trans leftEndpoint.2
  · change (⟨((leftCoordinates last).curve.point leftScan.interval.upper).re,
        ((leftCoordinates last).curve.point leftScan.interval.upper).im⟩ : Pair Rational parameter) = _
    rewrite [leftScanTime]
    exact Pair.ext (congrArg Point.x leftPoint) (congrArg Point.y leftPoint)
  · change (⟨((rightCoordinates first).curve.point rightScan.interval.lower).re,
        ((rightCoordinates first).curve.point rightScan.interval.lower).im⟩ : Pair Rational parameter) = _
    rewrite [rightTime]
    exact Pair.ext (congrArg Point.x rightPoint) (congrArg Point.y rightPoint)

include leftFactor rightFactor lastOriginal firstOriginal leftStart chain leftBaseDefined rightBaseDefined leftDefined
  leftFrame rightFrame leftDensityOriginal rightDensityOriginal leftDensityDefined rightDensityDefined
  target targetOriginal count normalizerOriginal in
/-- Original word fields join across a same-chart boundary through their saved endpoint and frames.

Both distinct paths, field and image caches remain operands. Their actual base points and frame matrices agree,
and the second word adopts the first saved terminal coframe vector. The resulting coordinate and physical
points and the original scan directions meet without an assumed endpoint-direction equality.
-/
theorem Fields.seam
    (baseOriginal : leftBase.eval ⟨leftFinish, 0⟩ =
      rightBase.eval ⟨(right.entry first).interval.start, 0⟩)
    (firstMetricOriginal : leftData.form.matrix.a = rightData.form.matrix.a)
    (mixedMetricOriginal : leftData.form.matrix.b = rightData.form.matrix.b)
    (parameterMapOriginal : leftMap.factor = rightMap.factor)
    (initialOriginal : rightInitial = left.coframeEndpoint leftInitial) :
    leftBase.eval ⟨leftFinish, 0⟩ = rightBase.eval ⟨(right.entry first).interval.start, 0⟩ ∧
    (leftCoordinates last).curve.point (left.entry last).interval.finish =
      (rightCoordinates first).curve.point (right.entry first).interval.start ∧
    (leftFields.get last).horizontal.curve.point (left.entry last).interval.finish =
      (rightFields.get first).horizontal.curve.point (right.entry first).interval.start ∧
    leftScan.traversal.terminal.direction = rightScan.traversal.initial.direction := by
  have frameOriginal : leftFrame.map.matrix = rightFrame.map.matrix := by
    rewrite [leftFrame.first_axis_matrix, rightFrame.first_axis_matrix,
      firstMetricOriginal, mixedMetricOriginal, parameterMapOriginal]
    rfl
  obtain ⟨⟨before, after⟩, ⟨sourcePoint, targetPoint⟩, leftDenominator, rightDenominator⟩ :=
    seam_readings leftFactor rightFactor left right leftNormalizers rightNormalizers leftRotations rightRotations
      leftInitial rightInitial leftFields rightFields leftCoordinates rightCoordinates
      last lastOriginal first firstOriginal
      leftStart leftFinish chain leftBaseDefined rightBaseDefined leftDefined leftData rightData leftMap rightMap
      leftFrame rightFrame leftDensityOriginal rightDensityOriginal leftDensityDefined rightDensityDefined
      target targetOriginal count normalizerOriginal leftImage rightImage leftScan rightScan
  have samePhysical := before.trans (initialOriginal.symm.trans after.symm)
  rewrite [← frameOriginal] at samePhysical
  have physical := congrArg (transform leftFrame.map.inverse.matrix) samePhysical
  rewrite [Point.Vector.transform_inverse_after, Point.Vector.transform_inverse_after] at physical
  have physicalOriginal :
      (leftFields.get last).horizontal.curve.point (left.entry last).interval.finish =
        (rightFields.get first).horizontal.curve.point (right.entry first).interval.start :=
    Canonical.ext (congrArg Point.x physical) (congrArg Point.y physical)
  have same : leftImage.position parameter leftScan.interval.upper =
      rightImage.position parameter rightScan.interval.lower :=
    sourcePoint.trans ((congrArg (fun point : Point Rational => (⟨point.x, point.y⟩ : Pair Rational parameter))
      initialOriginal.symm).trans targetPoint.symm)
  have scannedPoints : (leftCoordinates last).curve.point leftScan.interval.upper =
      (rightCoordinates first).curve.point rightScan.interval.lower :=
    Canonical.ext (congrArg Pair.re same) (congrArg Pair.im same)
  have leftTime := leftScan.stop_eq.trans leftImage.edge_stop
  have rightTime := rightScan.start_eq.trans rightImage.edge_start
  have coordinates :
      (leftCoordinates last).curve.point (left.entry last).interval.finish =
        (rightCoordinates first).curve.point (right.entry first).interval.start :=
    (congrArg (fun time => (leftCoordinates last).curve.point time) leftTime).symm.trans
      (scannedPoints.trans (congrArg (fun time => (rightCoordinates first).curve.point time) rightTime))
  have direction := leftImage.sample_direction_eq_of_point_eq rightImage parameter leftScan.interval.upper
    rightScan.interval.lower leftScan.traversal.terminal rightScan.traversal.initial leftDenominator
    rightDenominator scannedPoints
  exact ⟨baseOriginal, coordinates, physicalOriginal, direction⟩

include leftFactor rightFactor lastOriginal firstOriginal leftStart chain leftBaseDefined rightBaseDefined leftDefined
  leftFrame rightFrame leftDensityOriginal rightDensityOriginal leftDensityDefined rightDensityDefined
  target targetOriginal count normalizerOriginal in
/-- The original chart Jacobian transports the saved physical endpoint and its coframe direction.

Both original words, coordinate restrictions, preparations and scans remain
operands. The matching chart point and oriented metric isometry identify
the retained Jacobian. The next word starts with the saved endpoint acted
on by the original frame multiplier. The resulting projected direction
relation records the multiplier for use with a separately retained transition path.
-/
theorem Fields.mapped_seam
    {chartMap : RationalMap} {expressions : RationalMap.Expressions chartMap}
    {mapAdmitted : expressions.Admitted (leftBase.eval ⟨leftFinish, 0⟩)}
    (mapData : RationalMap.Differential expressions (leftBase.eval ⟨leftFinish, 0⟩) mapAdmitted)
    (baseOriginal : mapData.image = rightBase.eval ⟨(right.entry first).interval.start, 0⟩)
    (isometry : Gram.Isometry leftData.form rightData.form mapData.invertible)
    (leftPositive : 0 < leftMap.factor) (rightPositive : 0 < rightMap.factor)
    (initialOriginal : rightInitial =
      leftFrame.mappedCoordinates rightFrame mapData.invertible (left.coframeEndpoint leftInitial)) :
    chartMap.eval (leftBase.eval ⟨leftFinish, 0⟩) = rightBase.eval ⟨(right.entry first).interval.start, 0⟩ ∧
    (⟨((rightFields.get first).horizontal.curve.point (right.entry first).interval.start).re,
      ((rightFields.get first).horizontal.curve.point (right.entry first).interval.start).im⟩ : Point Rational) =
      transform mapData.jacobian
        ⟨((leftFields.get last).horizontal.curve.point (left.entry last).interval.finish).re,
          ((leftFields.get last).horizontal.curve.point (left.entry last).interval.finish).im⟩ ∧
    rightScan.traversal.initial.direction = Turn.Direction.multiply leftFactor.parameter_positive
      (Turn.Direction.ofPair (leftFrame.mappedReexpression rightFrame mapData.invertible)
        (leftFrame.mappedReexpression_nonzero rightFrame mapData.invertible isometry))
      leftScan.traversal.terminal.direction := by
  obtain ⟨⟨before, after⟩, ⟨sourcePoint, targetPoint⟩, leftDenominator, rightDenominator⟩ :=
    seam_readings leftFactor rightFactor left right leftNormalizers rightNormalizers leftRotations rightRotations
      leftInitial rightInitial leftFields rightFields leftCoordinates rightCoordinates
      last lastOriginal first firstOriginal
      leftStart leftFinish chain leftBaseDefined rightBaseDefined leftDefined leftData rightData leftMap rightMap
      leftFrame rightFrame leftDensityOriginal rightDensityOriginal leftDensityDefined rightDensityDefined
      target targetOriginal count normalizerOriginal leftImage rightImage leftScan rightScan
  let phase := leftFrame.mappedReexpression rightFrame mapData.invertible
  have factorOriginal : leftMap.factor = rightMap.factor * isometry.factor :=
    (congrArg Pair.ParameterMap.factor (isometry.parameterMap_compose_of_positive leftMap rightMap
      leftFactor.parameter_positive leftPositive rightPositive)).symm
  let leftVector : Point Rational :=
    ⟨((leftFields.get last).horizontal.curve.point (left.entry last).interval.finish).re,
      ((leftFields.get last).horizontal.curve.point (left.entry last).interval.finish).im⟩
  have mapped := leftFrame.mappedReexpression_value rightFrame mapData.invertible isometry
    factorOriginal leftVector
  let pair (vector : Point Rational) : Pair Rational parameter := ⟨vector.x, vector.y⟩
  have initialProduct : pair rightInitial = phase * pair (left.coframeEndpoint leftInitial) :=
    congrArg pair initialOriginal
  have expected := (congrArg pair after).trans initialProduct
  have phased := mapped.trans (congrArg (fun value => phase * pair value) before)
  have same := expected.trans phased.symm
  have framed := Point.ext (congrArg Pair.re same) (congrArg Pair.im same)
  have physical := congrArg (transform rightFrame.map.inverse.matrix) framed
  rewrite [Point.Vector.transform_inverse_after, Point.Vector.transform_inverse_after] at physical
  have product := targetPoint.trans (initialProduct.trans (congrArg (phase * ·) sourcePoint.symm))
  have direction := leftImage.sample_direction_mul_of_position_eq rightImage parameter
    leftScan.interval.upper rightScan.interval.lower leftFactor.parameter_positive
    leftScan.traversal.terminal rightScan.traversal.initial leftDenominator rightDenominator phase
    (leftFrame.mappedReexpression_nonzero rightFrame mapData.invertible isometry) product
  exact ⟨mapData.image_eq.symm.trans baseOriginal, physical, direction⟩

end SeparateWords

section EndpointNonzero

open Purelib.Integration.Partition (Interval)

/-- Positive retained normalizers send a nonzero coframe vector to a nonzero word endpoint.

Each original factor has nonzero quadratic norm by its saved positive normalizer.
The stored prefix recurrence proves the saved terminal product nonzero without
constructing another word, inverse or runtime factor fold.
-/
theorem coframeEndpoint_nonzero (reading : Path bank) (positive : 0 < parameter)
    (normalizers : Normalizers reading)
    (defined : ∀ index : Index bank, (normalizers.get index).val.Defined
      (Point.environment (⟨(reading.entry index).interval.finish, 0⟩ : Point Rational)))
    (normalizerPositive : ∀ index : Index bank, 0 < (normalizers.get index).val.eval
      (Point.environment (⟨(reading.entry index).interval.finish, 0⟩ : Point Rational)))
    (initial : Point Rational) (initialNonzero : initial ≠ ⟨0, 0⟩) :
    reading.coframeEndpoint initial ≠ ⟨0, 0⟩ := by
  have zeroNorm : (0 : Pair Rational parameter).norm = 0 := by
    change (0 : Rational) * 0 + parameter * 0 * 0 = 0
    ring1
  have prefixNonzero (index : Nat) (bound : index ≤ bank.entries.length) :
      (⟨(reading.physicalPrefix index bound).re, (reading.physicalPrefix index bound).im⟩ :
        Pair Rational parameter) ≠ 0 := by
    induction index with
    | zero =>
        rewrite [reading.physicalPrefix_zero]
        intro same
        have impossible := congrArg (fun value : Pair Rational parameter => value.re) same
        change (1 : Rational) = 0 at impossible
        exact (by decide : (1 : Rational) ≠ 0) impossible
    | succ index induction =>
        have within : index < bank.entries.length := Nat.lt_of_succ_le bound
        let slot : Index bank := ⟨index, within⟩
        have prior := induction within.le
        have factorNorm := normalizers.factor_norm reading slot positive (defined slot)
        have factorNonzero : (⟨(reading.entry slot).physical.re, (reading.entry slot).physical.im⟩ :
            Pair Rational parameter) ≠ 0 := by
          intro zero
          have same := congrArg (fun value : Pair Rational parameter => value.norm) zero
          have paid := (Arithmetic.pow_pos_direct (normalizerPositive slot) 2).ne'
          apply paid
          exact factorNorm.symm.trans (same.trans zeroNorm)
        have recurrence := congrArg (fun value : Canonical =>
          (⟨value.re, value.im⟩ : Pair Rational parameter)) (reading.physicalPrefix_succ slot)
        rewrite [Quadratic.multiply_pair] at recurrence
        have kept := Pair.mul_ne_zero_of_pos_parameter positive _ _ prior factorNonzero
        intro zero
        apply kept
        exact recurrence.symm.trans zero
  have productPairNonzero := prefixNonzero bank.entries.length (Nat.le_refl _)
  rewrite [reading.quadratic_physicalPrefix_last] at productPairNonzero
  have initialPairNonzero : (⟨initial.x, initial.y⟩ : Pair Rational parameter) ≠ 0 := by
    intro equal
    apply initialNonzero
    apply Point.ext
    · exact congrArg (fun value : Pair Rational parameter => value.re) equal
    · exact congrArg (fun value : Pair Rational parameter => value.im) equal
  have multiplied := Pair.mul_ne_zero_of_pos_parameter positive
    (⟨bank.cached.physicalProduct.re, bank.cached.physicalProduct.im⟩ : Pair Rational parameter)
    ⟨initial.x, initial.y⟩ productPairNonzero initialPairNonzero
  intro zero
  apply multiplied
  have same : (⟨(reading.coframeEndpoint initial).x, (reading.coframeEndpoint initial).y⟩ :
      Pair Rational parameter) = 0 := by
    apply Pair.ext
    · exact congrArg Point.x zero
    · exact congrArg Point.y zero
  change (⟨(Quadratic.multiply parameter bank.cached.physicalProduct ⟨initial.x, initial.y⟩).re,
    (Quadratic.multiply parameter bank.cached.physicalProduct ⟨initial.x, initial.y⟩).im⟩ :
      Pair Rational parameter) = 0 at same
  exact (Quadratic.multiply_pair parameter bank.cached.physicalProduct ⟨initial.x, initial.y⟩).symm.trans same

end EndpointNonzero

end Purelib.Geometry.Plane.Metric.Connection.Transport.Word.Path

end
