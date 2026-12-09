module

public import Purelib.RootIsolation.Power.MeshCoords.Evaluation.Bounds
public import Purelib.RootIsolation.Power.MeshCoords.Evaluation.Probes
import Purelib.RootIsolation.Power.MeshCoords.Evaluation.Probes.Bounds
public import Purelib.RootIsolation.Power.MeshCoords.Value
public import Purelib.Approximation.Gaussian.Geometric
public import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Approximation.Gaussian.Geometric.Equivalence
import Purelib.Approximation.Gaussian.Geometric.Inverse
import Purelib.Approximation.Gaussian.Geometric.Tail
import Purelib.Approximation.Gaussian.Sequence.Name.Equivalence
import Purelib.Data.Nat.Order
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Tactic.Ring

/-! # Coherent coefficient readings on an original three-sheet affine probe -/

namespace Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.Coordinates.ProbeQueries

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial

/-- One coherent divided difference uses the original uniform separation to invert every same-index gap. -/
private def dividedDifference (first last firstValue lastValue : GeometricApproximation)
    (separation : Rational) (positive : 0 < separation)
    (separated : ∀ stage, separation ≤ normSq (last.sample stage - first.sample stage)) :
    GeometricApproximation :=
  (lastValue.sub firstValue).mul ((last.sub first).inverse separation positive
    (fun stage => (separated stage).trans_eq (congrArg normSq (last.sub_sample first stage)).symm))

/-- A divided difference pays exactly the same original sample increment. -/
private theorem dividedDifference_sample_mul (first last firstValue lastValue : GeometricApproximation)
    (separation : Rational) (positive : 0 < separation)
    (separated : ∀ stage, separation ≤ normSq (last.sample stage - first.sample stage)) (stage : Nat) :
    (dividedDifference first last firstValue lastValue separation positive separated).sample stage *
      (last.sample stage - first.sample stage) = lastValue.sample stage - firstValue.sample stage := by
  let gap := last.sample stage - first.sample stage
  have nonzero : gap ≠ 0 := by
    intro zero
    have below := positive.trans_le (separated stage)
    change 0 < normSq gap at below
    rw [zero, Gaussian.Norm.Basic.normSq_zero] at below
    exact (lt_irrefl _ below).elim
  unfold dividedDifference
  rw [GeometricApproximation.mul_sample, GeometricApproximation.inverse_sample,
    GeometricApproximation.sub_sample, GeometricApproximation.sub_sample]
  change ((lastValue.sample stage - firstValue.sample stage) * gap⁻¹) * gap = _
  rw [mul_assoc, mul_comm gap⁻¹ gap, Gaussian.Basic.Canonical.mul_inv_cancel gap nonzero,
    Gaussian.Basic.mul_one]

/-- Convert the quadratic Newton interpolation of three original programs to descending coefficients.

Each of the three inverses is paid by the same node separation. The
two first differences and next difference are retained before producing
the original square, linear and constant coefficients.
-/
private def quadraticCoefficients (first middle last firstValue middleValue lastValue : GeometricApproximation)
    (separation : Rational) (positive : 0 < separation)
    (firstGap : ∀ stage, separation ≤ normSq (middle.sample stage - first.sample stage))
    (middleGap : ∀ stage, separation ≤ normSq (last.sample stage - middle.sample stage))
    (lastGap : ∀ stage, separation ≤ normSq (last.sample stage - first.sample stage)) :
    Data.Vector GeometricApproximation 3 :=
  let left := dividedDifference first middle firstValue middleValue separation positive firstGap
  let right := dividedDifference middle last middleValue lastValue separation positive middleGap
  let quadratic := dividedDifference first last left right separation positive lastGap
  let linear := left.sub (quadratic.mul (first.add middle))
  let constant := (firstValue.add (quadratic.mul (first.mul middle))).sub (left.mul first)
  .cons quadratic (.cons linear (.cons constant .nil))

/-- Evaluate the descending square, linear and constant channels through their original Horner operations. -/
private def quadraticValue (coefficients : Data.Vector GeometricApproximation 3)
    (point : GeometricApproximation) : GeometricApproximation :=
  (((coefficients 0).mul point).add (coefficients 1)).mul point |>.add (coefficients 2)

/-- The coherent evaluation reads the same three scalar coefficient samples at the supplied stage. -/
private theorem quadraticValue_sample (coefficients : Data.Vector GeometricApproximation 3)
    (point : GeometricApproximation) (stage : Nat) :
    (quadraticValue coefficients point).sample stage =
      ((coefficients 0).sample stage * point.sample stage + (coefficients 1).sample stage) * point.sample stage +
        (coefficients 2).sample stage := by
  unfold quadraticValue
  rw [GeometricApproximation.add_sample, GeometricApproximation.mul_sample,
    GeometricApproximation.add_sample, GeometricApproximation.mul_sample]

/-- Select the exact supplied proposition at its original index among three cases. -/
private theorem selectThree {property : Fin 3 → Prop}
    (first : property 0) (second : property 1) (third : property 2) (index : Fin 3) : property index :=
  Fin.cases first (fun remaining => Fin.cases second
    (fun remaining => Fin.cases third (fun impossible => Fin.elim0 impossible) remaining) remaining) index

/-- The coherent quadratic takes the exact three original values at the same stage and nodes. -/
private theorem quadraticValue_samples (first middle last firstValue middleValue lastValue : GeometricApproximation)
    (separation : Rational) (positive : 0 < separation)
    (firstGap : ∀ stage, separation ≤ normSq (middle.sample stage - first.sample stage))
    (middleGap : ∀ stage, separation ≤ normSq (last.sample stage - middle.sample stage))
    (lastGap : ∀ stage, separation ≤ normSq (last.sample stage - first.sample stage)) (stage : Nat) :
    let coefficients :=
      quadraticCoefficients first middle last firstValue middleValue lastValue
        separation positive firstGap middleGap lastGap
    (quadraticValue coefficients first).sample stage = firstValue.sample stage ∧
      (quadraticValue coefficients middle).sample stage = middleValue.sample stage ∧
      (quadraticValue coefficients last).sample stage = lastValue.sample stage := by
  let left := dividedDifference first middle firstValue middleValue separation positive firstGap
  let right := dividedDifference middle last middleValue lastValue separation positive middleGap
  let quadratic := dividedDifference first last left right separation positive lastGap
  let coefficients := quadraticCoefficients first middle last firstValue middleValue lastValue
    separation positive firstGap middleGap lastGap
  let x := first.sample stage
  let y := middle.sample stage
  let z := last.sample stage
  let a := firstValue.sample stage
  let b := middleValue.sample stage
  let c := lastValue.sample stage
  let p := left.sample stage
  let q := right.sample stage
  let r := quadratic.sample stage
  have firstRead : p * (y - x) = b - a :=
    dividedDifference_sample_mul first middle firstValue middleValue separation positive firstGap stage
  have middleRead : q * (z - y) = c - b :=
    dividedDifference_sample_mul middle last middleValue lastValue separation positive middleGap stage
  have lastRead : r * (z - x) = q - p :=
    dividedDifference_sample_mul first last left right separation positive lastGap stage
  have newton (point : GeometricApproximation) :
      (quadraticValue coefficients point).sample stage =
        a + (p + r * (point.sample stage - y)) * (point.sample stage - x) := by
    unfold quadraticValue
    simp only [GeometricApproximation.add_sample, GeometricApproximation.mul_sample]
    change (r * point.sample stage + (left.sub (quadratic.mul (first.add middle))).sample stage) *
      point.sample stage + ((firstValue.add (quadratic.mul (first.mul middle))).sub (left.mul first)).sample stage = _
    simp only [GeometricApproximation.sub_sample, GeometricApproximation.add_sample, GeometricApproximation.mul_sample]
    change (r * point.sample stage + (p - r * (x + y))) * point.sample stage + (a + r * (x * y) - p * x) = _
    ring1
  have second : a + p * (y - x) = b := by rw [firstRead]; ring1
  refine ⟨(newton first).trans ?_, (newton middle).trans ?_, (newton last).trans ?_⟩
  · change a + (p + r * (x - y)) * (x - x) = a
    ring1
  · change a + (p + r * (y - y)) * (y - x) = b
    calc
      _ = a + p * (y - x) := by ring1
      _ = b := second
  · change a + (p + r * (z - y)) * (z - x) = c
    calc
      _ = (a + p * (y - x)) + (p + r * (z - x)) * (z - y) := by ring1
      _ = b + (p + (q - p)) * (z - y) := by rw [second, lastRead]
      _ = b + q * (z - y) := by ring1
      _ = c := by rw [middleRead]; ring1

variable {polynomial : Geometry.ClearPath.GaussianPolynomial} {ambient : Box}
  {degree : Nat.Positive.RootDegree} {cell : Geometry.Grid.ClearGrid.Cell polynomial ambient}
  {clearance : Clearance.Box.Region.RegionClearance polynomial cell.box}
  {budget : Budget cell clearance degree} {mesh : Mesh budget} {coordinates : Coordinates mesh}
  {count : Nat}

/-- Read the original physical sheet sampler at this original probe. -/
private def cubicNode (queries : ProbeQueries mesh coordinates count) (cubic : degree.value = 3)
    (probe : Fin count) (index : Fin 3) : GeometricApproximation :=
  (queries.get probe (Fin.cast cubic.symm index)).geometric

/-- The original saved probe boxes pay each increasing pair's backwards difference at all stages. -/
private theorem cubicNode_gap (queries : ProbeQueries mesh coordinates count)
    (bounds : Evaluations.Bounds mesh coordinates) (cubic : degree.value = 3)
    (probe : Fin count) (first last : Fin 3) (ordered : first < last) (stage : Nat) :
    bounds.separation ≤ normSq
      ((cubicNode queries cubic probe last).sample stage - (cubicNode queries cubic probe first).sample stage) :=
  (queries.sample_separated bounds probe stage (Fin.cast cubic.symm first) (Fin.cast cubic.symm last) ordered).trans_eq
    (Gaussian.Norm.Bounds.normSq_sub_symm _ _)

/-- Interpolate the original three sheet readings into coherent affine coefficient channels.

The readings may be arbitrary names on the supplied physical fibre.
Each is cleared by the square of that same original sheet sampler.
The result is ordered by denominator powers zero, one and two. The
original probe separation pays all divisions at every synchronized stage.
-/
public def cubicFibreCoefficients (queries : ProbeQueries mesh coordinates count)
    (bounds : Evaluations.Bounds mesh coordinates) (cubic : degree.value = 3)
    (probe : Fin count) (readings : Fin degree.value → CoherentNamed) : Data.Vector GeometricApproximation 3 :=
  let nodes := cubicNode queries cubic probe
  let cleared := fun index : Fin 3 =>
    (GeometricApproximation.ofNamed (readings (Fin.cast cubic.symm index)).name).mul ((nodes index).pow 2)
  quadraticCoefficients (nodes 0) (nodes 1) (nodes 2) (cleared 0) (cleared 1) (cleared 2)
    bounds.separation bounds.separation_positive
    (cubicNode_gap queries bounds cubic probe 0 1 (by decide))
    (cubicNode_gap queries bounds cubic probe 1 2 (by decide))
    (cubicNode_gap queries bounds cubic probe 0 2 (by decide))

/-- The resulting coefficients give the cleared original reading at each original physical sheet.

The exact equality is simultaneous at every stage. The first coefficient
multiplies the sheet square, so it is the invariant coefficient after
removing the displayed denominator clearing.
-/
public theorem cubicFibreCoefficients_sample (queries : ProbeQueries mesh coordinates count)
    (bounds : Evaluations.Bounds mesh coordinates) (cubic : degree.value = 3)
    (probe : Fin count) (readings : Fin degree.value → CoherentNamed) (index : Fin 3) (stage : Nat) :
    let sheet := Fin.cast cubic.symm index
    let node := (queries.get probe sheet).geometric.sample stage
    let coefficients := queries.cubicFibreCoefficients bounds cubic probe readings
    ((coefficients 0).sample stage * node + (coefficients 1).sample stage) * node +
      (coefficients 2).sample stage =
        (GeometricApproximation.ofNamed (readings sheet).name).sample stage * node ^ 2 := by
  let nodes := cubicNode queries cubic probe
  let cleared := fun index : Fin 3 =>
    (GeometricApproximation.ofNamed (readings (Fin.cast cubic.symm index)).name).mul ((nodes index).pow 2)
  let firstGap := cubicNode_gap queries bounds cubic probe 0 1 (by decide)
  let middleGap := cubicNode_gap queries bounds cubic probe 1 2 (by decide)
  let lastGap := cubicNode_gap queries bounds cubic probe 0 2 (by decide)
  let coefficients := quadraticCoefficients (nodes 0) (nodes 1) (nodes 2)
    (cleared 0) (cleared 1) (cleared 2) bounds.separation bounds.separation_positive firstGap middleGap lastGap
  let holds := fun index : Fin 3 =>
    (quadraticValue coefficients (nodes index)).sample stage = (cleared index).sample stage
  have allRead : holds 0 ∧ holds 1 ∧ holds 2 :=
    quadraticValue_samples (nodes 0) (nodes 1) (nodes 2) (cleared 0) (cleared 1) (cleared 2)
      bounds.separation bounds.separation_positive firstGap middleGap lastGap stage
  have read := selectThree (property := holds) allRead.1 allRead.2.1 allRead.2.2 index
  have same : queries.cubicFibreCoefficients bounds cubic probe readings = coefficients := rfl
  have original :=
    congrArg (fun value => (quadraticValue value (nodes index)).sample stage) same
  have inputRead : (cleared index).sample stage =
      (GeometricApproximation.ofNamed (readings (Fin.cast cubic.symm index)).name).sample stage *
        (nodes index).sample stage ^ 2 := by
    dsimp only [cleared]
    rw [GeometricApproximation.mul_sample, GeometricApproximation.pow_sample]
  exact (quadraticValue_sample _ (nodes index) stage).symm.trans (original.trans (read.trans inputRead))

/-- Past the original paid sheet floor, the same three channels represent the affine coefficient on every sheet.

The denominator clearing cancels at the same observation stage and sample.
The region's already prepared uniform payment gives the required
nonvanishing for this exact original probe query.
-/
public theorem cubicFibreCoefficients_affine_sample (queries : ProbeQueries mesh coordinates count)
    (bounds : Evaluations.Bounds mesh coordinates) (cubic : degree.value = 3)
    (probe : Fin count) (readings : Fin degree.value → CoherentNamed) (index : Fin 3)
    {current : Nat} (payment : QueryAt.UniformPayment clearance current)
    (stage : Nat) (later : payment.selection.stage ≤ stage) :
    let sheet := Fin.cast cubic.symm index
    let node := (queries.get probe sheet).geometric.sample stage
    let coefficients := queries.cubicFibreCoefficients bounds cubic probe readings
    (coefficients 0).sample stage + (coefficients 1).sample stage * node⁻¹ +
      (coefficients 2).sample stage * (node⁻¹) ^ 2 =
        (GeometricApproximation.ofNamed (readings sheet).name).sample stage := by
  let sheet := Fin.cast cubic.symm index
  let query := queries.get probe sheet
  let node := query.geometric.sample stage
  let coefficients := queries.cubicFibreCoefficients bounds cubic probe readings
  let leading := (coefficients 0).sample stage
  let linear := (coefficients 1).sample stage
  let constant := (coefficients 2).sample stage
  let observed := (GeometricApproximation.ofNamed (readings sheet).name).sample stage
  have nonzero : node ≠ 0 := by
    intro zero
    have lower : 0 < normSq node := payment.lower_positive.trans_le (payment.query_lower query stage later)
    rw [zero, Gaussian.Norm.Basic.normSq_zero] at lower
    exact (lt_irrefl _ lower).elim
  have cancel := Gaussian.Basic.Canonical.mul_inv_cancel node nonzero
  have cleared : (leading * node + linear) * node + constant = observed * node ^ 2 :=
    queries.cubicFibreCoefficients_sample bounds cubic probe readings index stage
  change leading + linear * node⁻¹ + constant * (node⁻¹) ^ 2 = observed
  calc
    _ = leading * (node * node⁻¹) * (node * node⁻¹) +
          linear * (node * node⁻¹) * node⁻¹ + constant * (node⁻¹) ^ 2 := by rw [cancel]; ring1
    _ = ((leading * node + linear) * node + constant) * node⁻¹ * node⁻¹ := by ring1
    _ = observed * (node * node⁻¹) * (node * node⁻¹) := by rw [cleared]; ring1
    _ = observed := by rw [cancel]; ring1

/-- Evaluate the three retained coefficient streams at the same original paid affine probe sheet.

All streams are read at a shared clamped stage. The original region
payment supplies the reciprocal floor for the same sheet sampler.
-/
public def cubicFibreAffineValue (queries : ProbeQueries mesh coordinates count) (cubic : degree.value = 3)
    (probe : Fin count) (index : Fin 3) {current : Nat} (payment : QueryAt.UniformPayment clearance current)
    (coefficients : Data.Vector GeometricApproximation 3) : GeometricApproximation :=
  let query := queries.get probe (Fin.cast cubic.symm index)
  let floor := payment.selection.stage
  let node := query.geometric.tail floor
  let inverse := node.inverse payment.lower payment.lower_positive
    (fun stage => payment.query_lower query (max floor stage) (Purelib.Data.Nat.Order.le_max_left _ _))
  (((coefficients 0).tail floor).add (((coefficients 1).tail floor).mul inverse)).add
    (((coefficients 2).tail floor).mul (inverse.pow 2))

/-- Evaluate the retained coefficient streams on the same clamped original sample. -/
private theorem cubicFibreAffineValue_sample (queries : ProbeQueries mesh coordinates count)
    (cubic : degree.value = 3) (probe : Fin count) (index : Fin 3)
    {current : Nat} (payment : QueryAt.UniformPayment clearance current)
    (coefficients : Data.Vector GeometricApproximation 3) (stage : Nat) :
    let later := max payment.selection.stage stage
    let node := (queries.get probe (Fin.cast cubic.symm index)).geometric.sample later
    (queries.cubicFibreAffineValue cubic probe index payment coefficients).sample stage =
      (coefficients 0).sample later + (coefficients 1).sample later * node⁻¹ +
        (coefficients 2).sample later * (node⁻¹) ^ 2 := by
  let query := queries.get probe (Fin.cast cubic.symm index)
  let floor := payment.selection.stage
  let node := query.geometric.tail floor
  let bounded (index : Nat) : payment.lower ≤ normSq (node.sample index) :=
    payment.query_lower query (max floor index) (Purelib.Data.Nat.Order.le_max_left _ _)
  let inverse := node.inverse payment.lower payment.lower_positive bounded
  have read : inverse.sample stage = (query.geometric.sample (max floor stage))⁻¹ :=
    (node.inverse_sample payment.lower payment.lower_positive bounded stage).trans
      (congrArg Inv.inv (query.geometric.tail_sample floor stage))
  unfold cubicFibreAffineValue
  simp only [GeometricApproximation.add_sample, GeometricApproximation.mul_sample,
    GeometricApproximation.pow_sample, GeometricApproximation.tail_sample]
  change (coefficients 0).sample (max floor stage) + (coefficients 1).sample (max floor stage) *
    inverse.sample stage + (coefficients 2).sample (max floor stage) * inverse.sample stage ^ 2 = _
  rw [read]

/-- The recovered channels reproduce the entire original affine coefficient name on its physical sheet.

The supplied coefficient channels and evaluation are retained values
of their original preparations. The scalar identity on the common paid
tail yields operational agreement to the original supplied name.
-/
public def cubicFibreAffineValue_equivalent (queries : ProbeQueries mesh coordinates count)
    (bounds : Evaluations.Bounds mesh coordinates) (cubic : degree.value = 3) (probe : Fin count)
    (readings : Fin degree.value → CoherentNamed) (index : Fin 3)
    {current : Nat} (payment : QueryAt.UniformPayment clearance current)
    (coefficients : Data.Vector GeometricApproximation 3)
    (coefficients_eq : coefficients = queries.cubicFibreCoefficients bounds cubic probe readings)
    (value : GeometricApproximation) (value_eq : value = queries.cubicFibreAffineValue cubic probe index payment
      coefficients) :
    NamedEquivalent value.toApproximation.toNamed (readings (Fin.cast cubic.symm index)).name :=
  let original := (readings (Fin.cast cubic.symm index)).name
  let source := GeometricApproximation.ofNamed original
  let floor := payment.selection.stage
  let tail := source.tail floor
  let same : ∀ stage, value.sample stage = tail.sample stage := fun stage => by
    let later := max floor stage
    let node := (queries.get probe (Fin.cast cubic.symm index)).geometric.sample later
    have fromValue := congrArg (fun result : GeometricApproximation => result.sample stage) value_eq
    have fromCoefficients := congrArg (fun values : Data.Vector GeometricApproximation 3 =>
      (values 0).sample later + (values 1).sample later * node⁻¹ + (values 2).sample later * (node⁻¹) ^ 2)
      coefficients_eq
    have affine := queries.cubicFibreCoefficients_affine_sample bounds cubic probe readings index payment
      later (Purelib.Data.Nat.Order.le_max_left _ _)
    exact fromValue.trans ((cubicFibreAffineValue_sample queries cubic probe index payment coefficients stage).trans
      (fromCoefficients.trans (affine.trans (source.tail_sample floor stage).symm)))
  let comparison := Sequence.Equivalence.approximationEquivalentOfSamplesEq
    value.toApproximation tail.toApproximation (fun stage => same stage)
  (Sequence.Name.Equivalence.approximationEquivalent_toNamed comparison).trans
    ((Sequence.Name.Equivalence.approximationEquivalent_toNamed (source.tail_equivalent floor)).symm.trans
      (GeometricApproximation.ofNamed_equivalent original))

end Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.Coordinates.ProbeQueries
