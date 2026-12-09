module

public import Purelib.Curves.Superelliptic.Differentials.Polynomial.Face
public import Purelib.RootIsolation.Power.MeshCoords.Evaluation.Bounds
public import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Geometric
public import Purelib.Polynomial.Dense.Gaussian.Interpolation.Selection
public import Purelib.Approximation.Gaussian.Geometric.Apart
public import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Vector.Basic
import Purelib.Polynomial.Dense.Gaussian.NonzeroEvaluation.Interval
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Rat.List.Maximum
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Order.Field

open Purelib.Data.Rat.Geometric.QuarterRadius
/-!
# One paid full-fibre observation of the saved mixed numerator

The original face queries supply one node per original sheet. The same
retained H coefficient list determines one geometric program per query.
One payment precedes all observations; the node vector is sampled once,
and scalar evaluation of H on those saved nodes supplies the reading
vector. The original interpolation selector retains its physical sheet
occurrence, and its saved reading certifies the same program's tail.
-/

public section

namespace Purelib.Curves.Superelliptic.Curve.RowPolynomials.FaceEvaluation

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.List
open Purelib.Data.Rat.List
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Polynomial
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Polynomial.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Rational.Geometric
open Purelib.Geometry.Rational
open Purelib.RootIsolation.Power.Frame.Preparation
open Region.Budget
open Region.Budget.Mesh
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector NonzeroGaussianVector)

variable {degree : Nat.Positive.RootDegree} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve degree.value DegreeShape} {coefficients : GaussianVector curve.differentialDimension}
  {baseAmbient : Box} {cell : Geometry.Grid.ClearGrid.Cell curve.polynomial baseAmbient}
  {clearance : Clearance.Box.Region.RegionClearance curve.polynomial cell.box}
  {budget : Region.Budget cell clearance degree} {mesh : Mesh budget}
  {coordinates : Coordinates mesh} {rows : curve.RowPolynomials coefficients}
  {nonzero : NonzeroGaussianVector coefficients}

namespace Sampling

variable {target : CoefficientPolynomial}
  {evaluation : NonzeroEvaluation.SegmentEvaluation target
    (Coordinates.probeOrigin mesh coordinates) (Coordinates.probeDirection mesh coordinates)}

/-- The original H programs in original sheet order, with their exact saved-query readbacks. -/
@[expose] def Programs (polynomial : CoefficientPolynomial)
    (queries : Coordinates.Evaluations budget mesh coordinates target evaluation) : Type :=
  {values : Data.Vector GeometricApproximation degree.value //
    ∀ sheet : Fin degree.value, values.get sheet =
      Evaluation.Geometric.polynomialEval polynomial
        (Coordinates.Evaluations.get queries sheet).geometric}

/-- Materialize H programs once from the supplied coefficient list and the same original query bank. -/
private def preparePrograms (polynomial : CoefficientPolynomial)
    (queries : Coordinates.Evaluations budget mesh coordinates target evaluation) : Programs polynomial queries :=
  let values := Data.Vector.Basic.vectorOfFn fun sheet : Fin degree.value =>
    Evaluation.Geometric.polynomialEval polynomial
      (Coordinates.Evaluations.get queries sheet).geometric
  ⟨values, fun sheet => Data.Vector.Basic.vectorOfFn_apply _ sheet⟩

/-- One original first-success unit evaluation, its cached value and its positive cached quadrance.

The unit point is used only to pay the interpolation bound. It is distinct
from the actual face point at which the original sheet queries were built.
-/
@[expose] def Witness (polynomial : CoefficientPolynomial) : Type :=
  (evaluation : NonzeroEvaluation.UnitEvaluation polynomial) ×
  (value : {value : Canonical // value = polynomial.eval evaluation.val.point}) ×
    {beta : Fraction.Rational // beta = normSq value.val ∧ 0 < beta}

/-- Retain one original unit search and cache its successful value and quadrance once. -/
private def prepareWitness (polynomial : CoefficientPolynomial) (nonzero : polynomial.isZero = false) :
    Witness polynomial :=
  let evaluation := NonzeroEvaluation.findUnitEvaluation polynomial nonzero
  let value := polynomial.eval evaluation.val.point
  let beta := normSq value
  ⟨evaluation, ⟨value, rfl⟩, ⟨beta, rfl, Gaussian.Norm.Basic.normSq_pos evaluation.val.valueNonzero⟩⟩

/-- The cached positive quadrance belongs to the identical original unit evaluation point. -/
private theorem Witness.beta_eq {polynomial : CoefficientPolynomial} (witness : Witness polynomial) :
    witness.2.2.val = normSq (polynomial.eval witness.1.val.point) :=
  witness.2.2.property.1.trans (congrArg normSq witness.2.1.property)

/-- The saved positive threshold, common error scale and original paid stage search.

The original scale maximum is computed from the saved H programs. The
stage search targets one quarter of the same interpolation threshold and
precedes every root-node observation.
-/
@[expose] def Payment (polynomial : CoefficientPolynomial)
    (queries : Coordinates.Evaluations budget mesh coordinates target evaluation)
    (bounds : Coordinates.Evaluations.Bounds mesh coordinates) (programs : Programs polynomial queries)
    (witness : Witness polynomial) (current : Nat) : Type :=
  (threshold : {value : Fraction.Rational //
    value = Interpolation.nodeThreshold witness.2.2.val bounds.radius bounds.separation degree.value ∧
      0 < value}) ×
  (scale : {value : Fraction.Rational //
    value = Maximum.nonnegativeMaximum
      (List.ofFn fun sheet : Fin degree.value => (programs.val.get sheet).errorScale) ∧ 0 ≤ value}) ×
    Search.Selection scale.val current (threshold.val / 4)

/-- Compute the common payment from retained programs and bounds before sampling any query. -/
private def preparePayment (polynomial : CoefficientPolynomial)
    (queries : Coordinates.Evaluations budget mesh coordinates target evaluation)
    (bounds : Coordinates.Evaluations.Bounds mesh coordinates) (programs : Programs polynomial queries)
    (witness : Witness polynomial) (current : Nat) : Payment polynomial queries bounds programs witness current :=
  let threshold := Interpolation.nodeThreshold witness.2.2.val bounds.radius bounds.separation degree.value
  have thresholdPositive : 0 < threshold := Interpolation.nodeThreshold_positive
    bounds.radius_nonnegative bounds.separation_positive witness.2.2.property.2 degree.value
  let scale := Maximum.nonnegativeMaximum
    (List.ofFn fun sheet : Fin degree.value => (programs.val.get sheet).errorScale)
  have scaleNonnegative : 0 ≤ scale := Maximum.nonnegativeMaximum_nonneg _
  let selection := Search.Selection.build scale scaleNonnegative current (threshold / 4)
    (Fraction.Order.Field.div_pos_direct thresholdPositive (by decide))
  ⟨⟨threshold, rfl, thresholdPositive⟩, ⟨scale, rfl, scaleNonnegative⟩, selection⟩

/-- Every saved H program meets the same quarter-threshold payment at the original selected stage. -/
theorem Payment.paid {polynomial : CoefficientPolynomial}
    {queries : Coordinates.Evaluations budget mesh coordinates target evaluation}
    {bounds : Coordinates.Evaluations.Bounds mesh coordinates} {programs : Programs polynomial queries}
    {witness : Witness polynomial} {current : Nat}
    (payment : Payment polynomial queries bounds programs witness current) (sheet : Fin degree.value) :
    quarterRadius (programs.val.get sheet).errorScale payment.2.2.stage ≤ payment.1.val / 4 := by
  have member : (programs.val.get sheet).errorScale ∈
      (List.ofFn fun index : Fin degree.value => (programs.val.get index).errorScale) :=
    OfFn.Basic.mem_ofFn.mpr ⟨sheet, rfl⟩
  have scaleBound : (programs.val.get sheet).errorScale ≤ payment.2.1.val :=
    (Maximum.le_nonnegativeMaximum_of_mem member).trans_eq payment.2.1.property.1.symm
  exact (quarterRadius_scale_mono scaleBound payment.2.2.stage).trans
    (payment.2.2.allowance_eq.symm.trans_le payment.2.2.accurate.le)

/-- Actual original root-node samples at one already paid stage, in physical sheet order. -/
@[expose] def Nodes (queries : Coordinates.Evaluations budget mesh coordinates target evaluation)
    (stage : Nat) : Type :=
  {values : Data.Vector Canonical degree.value //
    ∀ sheet : Fin degree.value, values.get sheet =
      (Coordinates.Evaluations.get queries sheet).geometric.sample stage}

/-- Observe each original sheet query once at the supplied already paid common stage. -/
private def observeNodes (queries : Coordinates.Evaluations budget mesh coordinates target evaluation)
    (stage : Nat) : Nodes queries stage :=
  let values := Data.Vector.Basic.vectorOfFn fun sheet : Fin degree.value =>
    (Coordinates.Evaluations.get queries sheet).geometric.sample stage
  ⟨values, fun sheet => Data.Vector.Basic.vectorOfFn_apply _ sheet⟩

/-- The saved nodes' ordered list view retains the original sheet count and every occurrence. -/
@[expose] def NodeList {queries : Coordinates.Evaluations budget mesh coordinates target evaluation}
    {stage : Nat} (nodes : Nodes queries stage) : Type :=
  {values : List Canonical //
    values = List.ofFn (fun sheet : Fin degree.value => nodes.val.get sheet) ∧ values.length = degree.value}

/-- Materialize only a list view of saved scalar nodes, without sampling their programs again. -/
private def listNodes {queries : Coordinates.Evaluations budget mesh coordinates target evaluation}
    {stage : Nat} (nodes : Nodes queries stage) : NodeList nodes :=
  ⟨List.ofFn (fun sheet : Fin degree.value => nodes.val.get sheet), rfl, OfFn.Basic.length_ofFn⟩

/-- A listed node occurrence reads the same physical sheet of the original saved vector. -/
theorem NodeList.get {queries : Coordinates.Evaluations budget mesh coordinates target evaluation}
    {stage : Nat} {nodes : Nodes queries stage} (listed : NodeList nodes) (index : Fin listed.val.length) :
    listed.val[index.val]'index.isLt = nodes.val.get (Fin.cast listed.property.2 index) := by
  have read := getElem_congr listed.property.1 (Eq.refl index.val) index.isLt
  exact read.trans (OfFn.Basic.getElem_ofFn _ (Fin.cast listed.property.2 index) _)

/-- H readings computed from the same saved scalar node vector, retaining its original list occurrences. -/
@[expose] def Readings (polynomial : CoefficientPolynomial)
    {queries : Coordinates.Evaluations budget mesh coordinates target evaluation}
    {stage : Nat} (nodes : Nodes queries stage) (listed : NodeList nodes) : Type :=
  {values : Data.Vector Canonical listed.val.length //
    ∀ index : Fin listed.val.length, values.get index =
      polynomial.eval (nodes.val.get (Fin.cast listed.property.2 index))}

/-- Evaluate H once at each saved node, with no second root-program observation. -/
private def observeReadings (polynomial : CoefficientPolynomial)
    {queries : Coordinates.Evaluations budget mesh coordinates target evaluation}
    {stage : Nat} (nodes : Nodes queries stage) (listed : NodeList nodes) : Readings polynomial nodes listed :=
  let values := Data.Vector.Basic.vectorOfFn fun index : Fin listed.val.length =>
    polynomial.eval (nodes.val.get (Fin.cast listed.property.2 index))
  ⟨values, fun index => Data.Vector.Basic.vectorOfFn_apply _ index⟩

/-- Every saved H reading belongs to the identical actual listed interpolation node. -/
theorem Readings.eval_eq {polynomial : CoefficientPolynomial}
    {queries : Coordinates.Evaluations budget mesh coordinates target evaluation}
    {stage : Nat} {nodes : Nodes queries stage} {listed : NodeList nodes}
    (readings : Readings polynomial nodes listed) (index : Fin listed.val.length) :
    readings.val.get index = polynomial.eval (listed.val[index.val]'index.isLt) :=
  (readings.property index).trans (congrArg polynomial.eval (listed.get index).symm)

/-- A saved scalar H reading is the same stage's reading of the identical saved geometric H program. -/
theorem Readings.sample_eq {polynomial : CoefficientPolynomial}
    {queries : Coordinates.Evaluations budget mesh coordinates target evaluation}
    {stage : Nat} {nodes : Nodes queries stage} {listed : NodeList nodes}
    (programs : Programs polynomial queries) (readings : Readings polynomial nodes listed)
    (index : Fin listed.val.length) :
    readings.val.get index = (programs.val.get (Fin.cast listed.property.2 index)).sample stage := by
  let sheet := Fin.cast listed.property.2 index
  exact (readings.property index).trans
    ((congrArg polynomial.eval (nodes.property sheet)).trans
      ((Evaluation.Geometric.polynomialEval_sample polynomial
        (Coordinates.Evaluations.get queries sheet).geometric stage).symm.trans
          (congrArg (fun program : GeometricApproximation => program.sample stage)
            (programs.property sheet)).symm))

/-- The original selector's exact first accepted bounded occurrence and saved-reading comparison. -/
@[expose] def Chosen (listed : List Canonical)
    (polynomial : CoefficientPolynomial) (readings : Data.Vector Canonical listed.length)
    (threshold : Fraction.Rational) : Type :=
  {index : Fin listed.length //
    threshold < normSq (readings.get index) ∧
    readings.get index = polynomial.eval (listed[index.val]'index.isLt) ∧
    (List.ofFn fun position : Fin listed.length => position).find?
      (fun candidate => decide (threshold < normSq (readings.get candidate))) = some index}

/-- One original expansion, one original first-success occurrence and its same-program apartness tail.

The selected physical sheet is the count-preserving cast of the selector's
actual list index. Apartness uses the saved reading and common payment,
without resampling or preparing another root or polynomial program.
-/
@[expose] def Conclusion (polynomial : CoefficientPolynomial)
    (queries : Coordinates.Evaluations budget mesh coordinates target evaluation)
    (bounds : Coordinates.Evaluations.Bounds mesh coordinates) (programs : Programs polynomial queries)
    (witness : Witness polynomial) (current : Nat)
    (payment : Payment polynomial queries bounds programs witness current)
    (nodes : Nodes queries payment.2.2.stage) (listed : NodeList nodes)
    (readings : Readings polynomial nodes listed) : Type :=
  (_expansion : Interpolation.Expansion polynomial listed.val) ×
  (selected : Chosen listed.val polynomial readings.val payment.1.val) ×
    {tail : GeometricApproximation.ApartTail
      (programs.val.get (Fin.cast listed.property.2 selected.val)) //
      tail.1 = payment.2.2.stage ∧ tail.2.lowerSq = payment.1.val / 4}

/-- Finish interpolation and apartness from supplied retained values without executing any observation again. -/
private def conclude (polynomial : CoefficientPolynomial)
    (queries : Coordinates.Evaluations budget mesh coordinates target evaluation)
    (bounds : Coordinates.Evaluations.Bounds mesh coordinates) (programs : Programs polynomial queries)
    (witness : Witness polynomial) (current : Nat)
    (payment : Payment polynomial queries bounds programs witness current)
    (nodes : Nodes queries payment.2.2.stage) (listed : NodeList nodes)
    (readings : Readings polynomial nodes listed) (lengthBound : polynomial.coeffs.length ≤ degree.value) :
    Conclusion polynomial queries bounds programs witness current payment nodes listed readings := by
  have nodeBounds : ∀ node ∈ listed.val, normSq node ≤ bounds.radius := by
    intro node member
    have actualMember : node ∈ List.ofFn (fun sheet : Fin degree.value => nodes.val.get sheet) :=
      listed.property.1 ▸ member
    rcases OfFn.Basic.mem_ofFn.mp actualMember with ⟨sheet, same⟩
    exact (congrArg normSq same).symm.trans_le
      (bounds.nodes_radius queries payment.2.2.stage nodes.val nodes.property sheet)
  have separated : listed.val.Pairwise
      (fun first last => bounds.separation ≤ normSq (first - last)) :=
    (congrArg (fun values : List Canonical => values.Pairwise
      (fun first last => bounds.separation ≤ normSq (first - last))) listed.property.1).mpr
        (bounds.nodes_separated queries payment.2.2.stage nodes.val nodes.property)
  have thresholdEq : payment.1.val = Interpolation.nodeThreshold witness.2.2.val
      bounds.radius bounds.separation listed.val.length :=
    payment.1.property.1.trans (congrArg
      (Interpolation.nodeThreshold witness.2.2.val bounds.radius bounds.separation) listed.property.2.symm)
  let expansion := Interpolation.Expansion.prepare polynomial listed.val
  let selected := Interpolation.Expansion.selectNodeAboveThreshold polynomial listed.val expansion readings.val
    readings.eval_eq witness.2.2.val payment.1.val bounds.radius bounds.separation
    bounds.radius_nonnegative bounds.separation_positive (lengthBound.trans_eq listed.property.2.symm)
    nodeBounds separated witness.1.val.point witness.1.normSq_lt_one.le witness.beta_eq
    witness.2.2.property.2 thresholdEq
  let sheet := Fin.cast listed.property.2 selected.val
  let program := programs.val.get sheet
  let reading := readings.val.get selected.val
  have readingEq : reading = program.sample payment.2.2.stage := Readings.sample_eq programs readings selected.val
  have readingLower : payment.1.val ≤ normSq reading := selected.property.1.le
  let tail := GeometricApproximation.ApartTail.ofReading program payment.2.2.stage reading readingEq
    payment.1.val payment.1.property.2 readingLower (payment.paid sheet)
  exact ⟨expansion, selected, ⟨tail,
    GeometricApproximation.ApartTail.ofReading_floor program payment.2.2.stage reading readingEq
      payment.1.val payment.1.property.2 readingLower (payment.paid sheet),
    GeometricApproximation.ApartTail.ofReading_lowerSq program payment.2.2.stage reading readingEq
      payment.1.val payment.1.property.2 readingLower (payment.paid sheet)⟩⟩

set_option genInjectivity false in
/-- The same saved node vector, its list view, its H reading vector and its original selector conclusion. -/
structure Observations (polynomial : CoefficientPolynomial)
    (queries : Coordinates.Evaluations budget mesh coordinates target evaluation)
    (bounds : Coordinates.Evaluations.Bounds mesh coordinates) (programs : Programs polynomial queries)
    (witness : Witness polynomial) (current : Nat)
    (payment : Payment polynomial queries bounds programs witness current) : Type where
  /-- The once-observed original sheet-node vector. -/
  nodes : Nodes queries payment.2.2.stage
  /-- The ordered list view of the observed root nodes. -/
  listed : NodeList nodes
  /-- The H readings evaluated once on the saved nodes. -/
  readings : Readings polynomial nodes listed
  /-- The interpolation expansion, selected occurrence and certified tail. -/
  conclusion : Conclusion polynomial queries bounds programs witness current payment nodes listed readings

/-- Observe only after payment, then finish with the identical nodes and H readings. -/
private def observe (polynomial : CoefficientPolynomial)
    (queries : Coordinates.Evaluations budget mesh coordinates target evaluation)
    (bounds : Coordinates.Evaluations.Bounds mesh coordinates) (programs : Programs polynomial queries)
    (witness : Witness polynomial) (current : Nat)
    (payment : Payment polynomial queries bounds programs witness current)
    (lengthBound : polynomial.coeffs.length ≤ degree.value) :
    Observations polynomial queries bounds programs witness current payment :=
  let nodes := observeNodes queries payment.2.2.stage
  let listed := listNodes nodes
  let readings := observeReadings polynomial nodes listed
  let conclusion := conclude polynomial queries bounds programs witness current payment
    nodes listed readings lengthBound
  ⟨nodes, listed, readings, conclusion⟩

end Sampling

set_option genInjectivity false in
/-- The original face family's common paid observation and physical-sheet selection for a supplied numerator.

The factory identifies the supplied coefficient value with the face's
cached H. This view retains original containers, exact cache identities
and the original search and apartness owners, without another root family.
-/
structure Sampling (prepared : FaceEvaluation rows nonzero budget mesh coordinates)
    (polynomial : CoefficientPolynomial) (current : Nat) : Type where
  /-- The original retained inverse source-box bounds. -/
  bounds : Coordinates.Evaluations.Bounds mesh coordinates
  /-- The materialized H program vector in original sheet order. -/
  programs : Sampling.Programs polynomial prepared.queries
  /-- The original retained unit witness and its cached interpolation budget. -/
  witness : Sampling.Witness polynomial
  /-- The original threshold, scale and paid stage search. -/
  payment : Sampling.Payment polynomial prepared.queries bounds programs witness current
  /-- The original saved node and H-reading observations with their selector conclusion. -/
  observations : Sampling.Observations polynomial prepared.queries bounds programs witness current payment

/-- Pay and sample the same actual face's complete sheet family, then retain one named nonvanishing H tail.

The caller supplies the already retained H value and its original readback,
so no H coefficient or row construction occurs here. Programs, the common
stage, root nodes and H readings are each bound once in that order.
-/
def prepareSampling (prepared : FaceEvaluation rows nonzero budget mesh coordinates)
    (polynomial : CoefficientPolynomial) (polynomial_eq : polynomial = prepared.polynomial) (current : Nat) :
    Sampling prepared polynomial current := by
  have nonzero : polynomial.isZero = false :=
    (congrArg (fun value : CoefficientPolynomial => value.isZero) polynomial_eq).trans prepared.polynomial_nonzero
  have coefficientLength : polynomial.coeffs.length = degree.value - 1 :=
    (congrArg (fun value : CoefficientPolynomial => value.coeffs.length) polynomial_eq).trans
      ((congrArg List.length prepared.polynomial_coeffs).trans OfFn.Basic.length_ofFn)
  have lengthBound : polynomial.coeffs.length ≤ degree.value :=
    coefficientLength.trans_le (Nat.sub_le degree.value 1)
  let queries := prepared.queries
  let bounds := Coordinates.Evaluations.prepareBounds mesh coordinates
  let programs := Sampling.preparePrograms polynomial queries
  let witness := Sampling.prepareWitness polynomial nonzero
  let payment := Sampling.preparePayment polynomial queries bounds programs witness current
  let observations := Sampling.observe polynomial queries bounds programs witness current payment lengthBound
  exact ⟨bounds, programs, witness, payment, observations⟩

namespace Sampling

variable {prepared : FaceEvaluation rows nonzero budget mesh coordinates}
  {polynomial : CoefficientPolynomial} {current : Nat}

/-- Read the one common paid stage that preceded all original root-node observations. -/
@[expose] def stage (sampled : Sampling prepared polynomial current) : Nat := sampled.payment.2.2.stage

/-- Read the same once-observed original sheet-node vector. -/
@[expose] def nodes (sampled : Sampling prepared polynomial current) : Nodes prepared.queries sampled.stage :=
  sampled.observations.nodes

/-- Read the same ordered list view of the once-observed root nodes. -/
@[expose] def listed (sampled : Sampling prepared polynomial current) : NodeList sampled.nodes :=
  sampled.observations.listed

/-- Read the same H values computed from the saved nodes, without evaluating H again. -/
@[expose] def readings (sampled : Sampling prepared polynomial current) :
    Readings polynomial sampled.nodes sampled.listed := sampled.observations.readings

/-- Read the same original expansion, successful occurrence and same-program tail certificate. -/
@[expose] def conclusion (sampled : Sampling prepared polynomial current) :
    Conclusion polynomial prepared.queries sampled.bounds sampled.programs sampled.witness current sampled.payment
      sampled.nodes sampled.listed sampled.readings := sampled.observations.conclusion

/-- Read the original first accepted interpolation-node occurrence, with no value-to-index search. -/
@[expose] def selected (sampled : Sampling prepared polynomial current) :
    Chosen sampled.listed.val polynomial sampled.readings.val sampled.payment.1.val := sampled.conclusion.2.1

/-- Recover the physical sheet by the original node-list count equality alone.

The cast preserves the selected occurrence's natural index; no decoding,
root matching, existential extraction or second search is performed.
-/
@[expose] def physicalSheet (sampled : Sampling prepared polynomial current) : Fin degree.value :=
  Fin.cast sampled.listed.property.2 sampled.selected.val

/-- Read the same saved H geometric program at the original selected physical sheet. -/
@[expose] def selectedProgram (sampled : Sampling prepared polynomial current) : GeometricApproximation :=
  sampled.programs.val.get sampled.physicalSheet

/-- Read the same selected program's certified original tail, with no sampling or preparation replay. -/
@[expose] def apartTail (sampled : Sampling prepared polynomial current) :
    GeometricApproximation.ApartTail sampled.selectedProgram := sampled.conclusion.2.2.val

/-- The selected program's original tail starts at the same already paid common observation stage. -/
theorem apartTail_floor (sampled : Sampling prepared polynomial current) :
    sampled.apartTail.1 = sampled.stage := sampled.conclusion.2.2.property.1

/-- The same selected tail retains one quarter of the same saved positive interpolation threshold. -/
theorem apartTail_lowerSq (sampled : Sampling prepared polynomial current) :
    sampled.apartTail.2.lowerSq = sampled.payment.1.val / 4 := sampled.conclusion.2.2.property.2

/-- The selected saved H reading is the original selected program's same-stage reading. -/
theorem selected_sample (sampled : Sampling prepared polynomial current) :
    sampled.readings.val.get sampled.selected.val = sampled.selectedProgram.sample sampled.stage :=
  Readings.sample_eq sampled.programs sampled.readings sampled.selected.val

end Sampling

end Purelib.Curves.Superelliptic.Curve.RowPolynomials.FaceEvaluation
