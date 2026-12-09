module

public import Purelib.Geometry.Rational.Box.Polynomial.Rational.Source
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.Frame
public import Purelib.Approximation.Gaussian.Equivalence.Observation
public import Purelib.Approximation.Gaussian.Division.Prepared.Quotient
import Purelib.Approximation.Gaussian.Division.Prepared.Quotient.Additive
import Purelib.Approximation.Gaussian.Division.Cancellation
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Laws
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Approximation.Gaussian.Arithmetic.Add
import Purelib.Approximation.Gaussian.Arithmetic.Neg
import Purelib.Approximation.Gaussian.Arithmetic.Mul
public import Purelib.Integration.Program.Gaussian.Admission
import Purelib.Integration.Program.Gaussian.Combination
import Purelib.Integration.Program.Gaussian.Arithmetic
public import Purelib.Approximation.Gaussian.Coherent.Additive.Sum.Observation
import Purelib.Data.List.Permutation
public import Purelib.Data.Vector.Dependent
import Purelib.Data.List.Map

/-! # Normalize the original regular-strip curvature and boundary total -/

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence (coherentAdd_respects)
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Laws (coherentMul_comm)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Data.List
open Purelib.Approximation.Gaussian.Arithmetic
open Purelib.Approximation.Gaussian.Division.Prepared (Quotient)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational.Box.PolynomialBoundary (Family)
open Purelib.Integration.Program.Gaussian.Cached.Basic (CachedProgram)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)

/-- The four side positions of the original alternating boundary scan. -/
private def sidePositions : List (Fin 8) := [0, 2, 4, 6]

/-- The four corner positions of the original alternating boundary scan. -/
private def cornerPositions : List (Fin 8) := [1, 3, 5, 7]

/-- Group the original angular heads by side and corner while keeping both certified folds.

Every entry reads the supplied observation at its actual alternating
position. The same supplied whole comparison and geometric samples justify
the reordering; the grouped folds never remake a source head or program.
-/
private def groupAngular (heads : Fin 8 → CoherentNamed) (views : Fin 8 → GeometricApproximation)
    (observations : ∀ item, NamedEquivalent (heads item).name (views item).toApproximation.toNamed)
    (whole : Sum.ObservedFold heads views (List.ofFn fun index : Fin 8 => index)) :
    (sides : CoherentNamed) × (corners : CoherentNamed) ×
      { _grouping : NamedEquivalent (sides.add corners).name whole.value.name //
        sides = Sum.sumList (sidePositions.map heads) ∧ corners = Sum.sumList (cornerPositions.map heads) } := by
  let sides := Sum.observedFold heads views observations sidePositions
  let corners := Sum.observedFold heads views observations cornerPositions
  let grouped := Sum.observedFold heads views observations (sidePositions ++ cornerPositions)
  have order : List.Perm (List.ofFn fun index : Fin 8 => index) (sidePositions ++ cornerPositions) := by
    let checked := Permutation.certify (List.ofFn fun index : Fin 8 => index) (sidePositions ++ cornerPositions)
    have success : (match checked with | .ok _ => true | .error _ => false) = true := by decide +kernel
    cases outcome : checked with
    | ok certificate => exact certificate.permutation
    | error invalid => rewrite [outcome] at success; cases success
  let reordered := Sum.reordering_ofComparisons heads views order whole.value grouped.value whole.geometric
    grouped.geometric whole.value_eq grouped.value_eq whole.geometric_eq grouped.geometric_eq
    whole.relation grouped.relation
  let split := Sum.append_ofObservations heads sidePositions cornerPositions sides.value corners.value grouped.value
    sides.value_eq corners.value_eq grouped.value_eq
  exact ⟨sides.value, corners.value, ⟨split.symm.trans reordered.symm, sides.value_eq, corners.value_eq⟩⟩

set_option genInjectivity false in
/-- One side's retained intrinsic program, observation, comparison, and admission. -/
public structure IntrinsicSource {angular connection : RefinementProgram}
    (angle : angular.Observation) (side : connection.Observation)
    (intrinsicCoefficient : Rational → Canonical) where
  /-- The constructed intrinsic refinement program for this side. -/
  program : RefinementProgram
  /-- The prepared observation of that intrinsic program. -/
  original : program.Observation
  /-- Operational equivalence comparing the intrinsic output to the angular and connection sum. -/
  compared : NamedEquivalent original.output.name (angle.output.add side.output).name
  /-- Proof that the intrinsic program admits the side's intrinsic coefficient. -/
  admitted : program.Admits intrinsicCoefficient

/-- A framed side's original angular and connection admissions construct the genuine intrinsic program.

The coefficient equality is the moving-frame identity at the actual
parameter. Each sum stage reads the same two original singleton models and
joins their certified cells. The original angular and connection
observations remain the operands of the returned comparison.
-/
private def prepareIntrinsic {angular connection : RefinementProgram}
    {angularCoefficient connectionCoefficient intrinsicCoefficient : Rational → Canonical}
    (angularAdmitted : angular.Admits angularCoefficient)
    (connectionAdmitted : connection.Admits connectionCoefficient)
    (angle : angular.Observation) (side : connection.Observation)
    (coefficient : ∀ time, 0 ≤ time → time ≤ 1 →
      intrinsicCoefficient time = angularCoefficient time + connectionCoefficient time) :
    IntrinsicSource angle side intrinsicCoefficient := by
  let angularCells stage := angularAdmitted.cellOfModel stage (angular.model stage) rfl
  let connectionCells stage := connectionAdmitted.cellOfModel stage (connection.model stage) rfl
  let angularOriginal stage := angularAdmitted.cellOfModel_original stage (angular.model stage) rfl
  let connectionOriginal stage := connectionAdmitted.cellOfModel_original stage (connection.model stage) rfl
  let models := RefinementProgram.SumModels.ofCells angular connection angularCells connectionCells
    angularOriginal connectionOriginal
  let program := RefinementProgram.add angular connection models
  have admitted : program.Admits intrinsicCoefficient :=
    (angularAdmitted.add connectionAdmitted angularCells connectionCells angularOriginal connectionOriginal).congr
      (fun time lower upper => (coefficient time lower upper).symm)
  let original := RefinementProgram.Observation.prepare program
  let compared := admitted.add_output_equivalent_ofObservations angularAdmitted connectionAdmitted coefficient
    original angle side
  exact ⟨program, original, compared, admitted⟩

/-- Actual Stokes and intrinsic source addition cancel the connection from the original physical total.

The signed area and side observations are the retained original Stokes
pair. The intrinsic and corner observations stay separate. The supplied
angular grouping and period comparisons refer to their original source
word and the same chosen period.
-/
private def eulerPeriod {area : CachedProgram} {programs : VectorData RefinementProgram 4}
    (stokes : Family.SourceComparison area programs)
    (intrinsic angular corners angularWhole period total : CoherentNamed)
    (actual : total = CoherentNamed.add (CoherentNamed.add stokes.area.neg intrinsic) corners)
    (intrinsicOriginal : NamedEquivalent intrinsic.name (angular.add stokes.sides).name)
    (angularOriginal : NamedEquivalent (angular.add corners).name angularWhole.name)
    (periodOriginal : NamedEquivalent angularWhole.name period.name) : NamedEquivalent total.name period.name := by
  let negative := stokes.area.neg
  let connection := stokes.sides
  have zero := (coherentAdd_respects negative negative connection stokes.area (NamedEquivalent.refl _)
    stokes.comparison.symm).trans (Neg.coherentAdd_neg_left stokes.area)
  have swapped := coherentAdd_respects negative negative (angular.add connection) (connection.add angular)
    (NamedEquivalent.refl _) (Add.coherentAdd_comm angular connection)
  have trimmed := (coherentAdd_respects (negative.add connection) (CoherentNamed.Coherence.exact 0) angular
    angular zero (NamedEquivalent.refl _)).trans (Add.coherentAdd_zero_left angular)
  have sides := (coherentAdd_respects negative negative intrinsic (angular.add connection)
    (NamedEquivalent.refl _) intrinsicOriginal).trans (swapped.trans
      ((Add.coherentAdd_assoc negative connection angular).symm.trans trimmed))
  have compared := (coherentAdd_respects (negative.add intrinsic) angular corners corners sides
    (NamedEquivalent.refl _)).trans (angularOriginal.trans periodOriginal)
  exact actual.symm ▸ compared

/-- Original period cancellation normalizes the supplied source relation against one. -/
private def eulerQuotientCompared {total period : CoherentNamed} (quotient : Quotient total period)
    (original : NamedEquivalent total.name period.name) :
    NamedEquivalent quotient.output.name (CoherentNamed.Coherence.exact 1).name := by
  let prepared := quotient.prepared
  let one := CoherentNamed.Coherence.exact 1
  have cancelled := Division.Cancellation.coherentDiv_mul_cancel_ofOutput total prepared.denominator prepared.apart
    quotient.output quotient.output_eq
  have equivalent := (coherentMul_comm prepared.denominator quotient.output).trans (cancelled.trans
    (original.trans (prepared.equivalent.trans (Mul.coherentMul_one_right prepared.denominator).symm)))
  exact Division.Cancellation.coherentMul_cancel_left prepared.denominator quotient.output one
    prepared.apart equivalent

/-- The actual total divided by the same prepared period gives a paid reading of Euler value one.

The operational period proof pays the supplied original quotient. The
same apart representative and quotient cache justify cancellation and
the final independent observation at the requested positive tolerance.
-/
private def requestEuler {total period : CoherentNamed} (quotient : Quotient total period)
    (original : NamedEquivalent total.name period.name) (target : Rational) (positive : 0 < target) :
    Equivalence.Observation.PaidPair quotient.output (CoherentNamed.Coherence.exact 1) target :=
  Equivalence.Observation.PaidPair.requestExact 1 (eulerQuotientCompared quotient original) target positive

/-- Read the original angular heading of each directed side in the alternating word. -/
@[expose] public def angularSide (side : Fin 4) : Fin 8 := Frame.ordinal (.inl side)

/-- The native positive side word selects the same original four angular occurrences. -/
private theorem angularSide_word : ([0, 1, 2, 3] : List (Fin 4)).map angularSide = sidePositions :=
  by decide +kernel

/-- Retain the original intrinsic programs and complete occurrence observations. -/
public abbrev IntrinsicSources {angular : Fin 8 → RefinementProgram} {connections : VectorData RefinementProgram 4}
    (angles : ∀ item, (angular item).Observation) (sides : ∀ side, (connections.get side).Observation)
    (intrinsicCoefficient : Fin 4 → Rational → Canonical) :=
  DependentVector fun side : Fin 4 =>
    IntrinsicSource (angles (angularSide side)) (sides side) (intrinsicCoefficient side)

set_option genInjectivity false in
/-- Retain the actual intrinsic side programs, physical numerator and paid original period quotient. -/
public structure EulerSources {angular : Fin 8 → RefinementProgram} {connections : VectorData RefinementProgram 4}
    (angles : ∀ item, (angular item).Observation)
    (sides : ∀ side, (connections.get side).Observation) (intrinsicCoefficient : Fin 4 → Rational → Canonical)
    (period : CoherentNamed) (target : Rational) where
  /-- Original intrinsic side programs and observations. -/
  intrinsic : IntrinsicSources angles sides intrinsicCoefficient
  /-- The physical signed total numerator. -/
  total : CoherentNamed
  /-- The quotient of the physical total by the supplied period. -/
  quotient : Quotient total period
  /-- The paid reading comparing the quotient output to Euler value one. -/
  paid : Equivalence.Observation.PaidPair quotient.output (CoherentNamed.Coherence.exact 1) target

set_option genInjectivity false in
/-- Original intrinsic and corner folds complete the signed area and period comparison.

The actual area head remains a separate indexed operand. The original
whole-to-period comparison is derived from the retained side and corner
programmes and their signed cancellation.
-/
public structure EulerTerms {angular : Fin 8 → RefinementProgram} {connections : VectorData RefinementProgram 4}
    (angles : ∀ item, (angular item).Observation) (sides : ∀ side, (connections.get side).Observation)
    (intrinsicCoefficient : Fin 4 → Rational → Canonical) (area period : CoherentNamed) where
  /-- Original intrinsic side programmes and observations. -/
  intrinsic : IntrinsicSources angles sides intrinsicCoefficient
  /-- Their original ordered observed fold. -/
  sidesHead : CoherentNamed
  /-- The original ordered angular corner fold. -/
  cornersHead : CoherentNamed
  /-- Native signed area followed by original side and corner words compares to the supplied period. -/
  compared : NamedEquivalent ((area.neg.add sidesHead).add cornersHead).name period.name

/-- Request the original native quotient from its original separate terms and prepared period. -/
public def EulerTerms.request {angular : Fin 8 → RefinementProgram} {connections : VectorData RefinementProgram 4}
    {angles : ∀ item, (angular item).Observation} {sides : ∀ side, (connections.get side).Observation}
    {intrinsicCoefficient : Fin 4 → Rational → Canonical} {area period : CoherentNamed}
    (terms : EulerTerms angles sides intrinsicCoefficient area period) (prepared : Division.Prepared period)
    (target : Rational) (positive : 0 < target) : EulerSources angles sides intrinsicCoefficient period target :=
  let total := (area.neg.add terms.sidesHead).add terms.cornersHead
  let quotient := Quotient.quotient total prepared
  ⟨terms.intrinsic, total, quotient, requestEuler quotient terms.compared target positive⟩

/-- Normalize the original retained side and corner terms with the curvature quotient's own prepared period.

The unnormalized whole already reads the period by the original side
admissions and Stokes cancellation. Addition of the exact three source
quotients transfers that same relation to their separate normalized
outputs. The chosen original curvature quotient is consumed directly.
-/
public def EulerTerms.normalized {angular : Fin 8 → RefinementProgram} {connections : VectorData RefinementProgram 4}
    {angles : ∀ item, (angular item).Observation} {sides : ∀ side, (connections.get side).Observation}
    {intrinsicCoefficient : Fin 4 → Rational → Canonical} {area period : CoherentNamed}
    (terms : EulerTerms angles sides intrinsicCoefficient area period) (curvature : Quotient area.neg period) :
    (sides : Quotient terms.sidesHead period) × (corners : Quotient terms.cornersHead period) ×
      NamedEquivalent ((curvature.output.add sides.output).add corners.output).name
        (CoherentNamed.Coherence.exact 1).name :=
  let sides := Quotient.quotient terms.sidesHead curvature.prepared
  let corners := Quotient.quotient terms.cornersHead curvature.prepared
  let firstTwo := Quotient.quotient (area.neg.add terms.sidesHead) curvature.prepared
  let total := Quotient.quotient ((area.neg.add terms.sidesHead).add terms.cornersHead) curvature.prepared
  let first := firstTwo.add curvature sides (NamedEquivalent.refl _) _ rfl
  let last := total.add firstTwo corners (NamedEquivalent.refl _) _ rfl
  let compared := last.trans (coherentAdd_respects _ _ _ _ first (NamedEquivalent.refl _))
  ⟨sides, corners, compared.symm.trans (eulerQuotientCompared total terms.compared)⟩

/-- Select exactly the original or supplied equivalent signed area. -/
@[expose] public def selectedArea (original : CoherentNamed)
    (alternative : Option ((head : CoherentNamed) × NamedEquivalent head.name original.name)) : CoherentNamed :=
  match alternative with
  | none => original
  | some selected => selected.1

/-- Assemble the original signed Euler terms and derive their same canonical period.

The actual Stokes, intrinsic and angular admissions derive the signed
comparison using their original observations. The supplied signed area
is retained separately from both directional boundary folds.
-/
@[noinline] public def prepareEulerTerms {area : CachedProgram} {connections : VectorData RefinementProgram 4}
    (stokes : Family.SourceComparison area connections)
    (angular : Fin 8 → RefinementProgram) (angles : ∀ item, (angular item).Observation)
    (sides : ∀ side, (connections.get side).Observation)
    (whole : Sum.ObservedFold (fun item => (angles item).output) (fun item => (angles item).geometric)
      (List.ofFn fun position : Fin 8 => position))
    (period : CoherentNamed)
    (full : NamedEquivalent whole.value.name period.name)
    {angularCoefficient connectionCoefficient intrinsicCoefficient : Fin 4 → Rational → Canonical}
    (angleAdmitted : ∀ side, (angular (angularSide side)).Admits (angularCoefficient side))
    (connectionAdmitted : ∀ side, (connections.get side).Admits (connectionCoefficient side))
    (coefficient : ∀ side time, 0 ≤ time → time ≤ 1 →
      intrinsicCoefficient side time = angularCoefficient side time + connectionCoefficient side time)
    (alternative : Option ((head : CoherentNamed) × NamedEquivalent head.name stokes.area.name))
    : EulerTerms angles sides intrinsicCoefficient (selectedArea stokes.area alternative) period := by
  let word : List (Fin 4) := [0, 1, 2, 3]
  let heads (item : Fin 8) := (angles item).output
  let views (item : Fin 8) := (angles item).geometric
  let grouped := groupAngular heads views (fun item => (angles item).comparison) whole
  let intrinsic := DependentVector.ofFn fun side : Fin 4 =>
    prepareIntrinsic (angleAdmitted side) (connectionAdmitted side) (angles (angularSide side))
      (sides side) (coefficient side)
  let program (side : Fin 4) := (intrinsic.get side).program
  let observed (side : Fin 4) := (intrinsic.get side).original
  let fold := Sum.observedFold (fun side => (observed side).output) (fun side => (observed side).geometric)
    (fun side => (observed side).comparison) word
  have original := RefinementProgram.observedFold_output program observed word fold
  have sideOriginal : grouped.1 = RefinementProgram.outputSum (word.map (fun side => angular (angularSide side))) := by
    have headsOriginal : (sidePositions.map heads) =
        word.map (fun side => (angular (angularSide side)).output) := by
      rw [← angularSide_word, Map.map_map]
      exact Map.map_congr_left (fun side _ => (angles (angularSide side)).output_original)
    exact grouped.2.2.property.1.trans ((congrArg Sum.sumList headsOriginal).trans
      ((congrArg Sum.sumList (Map.map_map (fun program : RefinementProgram => program.output)
        (fun side => angular (angularSide side)) word).symm).trans (RefinementProgram.outputSum_eq_sumList _).symm))
  have connectionOriginal : stokes.sides = RefinementProgram.outputSum (word.map connections.get) := stokes.sides_eq
  let add := RefinementProgram.outputSum_add_ofWholeObservations program (fun side => angular (angularSide side))
    connections.get (fun side => (observed side).output) (fun side => (angles (angularSide side)).output)
    (fun side => (sides side).output) (fun side => (observed side).output_original)
    (fun side => (angles (angularSide side)).output_original) (fun side => (sides side).output_original)
    word (fun side _ => (intrinsic.get side).compared) fold.value grouped.1 stokes.sides original sideOriginal
    connectionOriginal
  have outputs := RefinementProgram.outputSum_add_ofWholeObservations_outputs
    program (fun side => angular (angularSide side)) connections.get
    (fun side => (observed side).output) (fun side => (angles (angularSide side)).output)
    (fun side => (sides side).output) (fun side => (observed side).output_original)
    (fun side => (angles (angularSide side)).output_original) (fun side => (sides side).output_original)
    word (fun side _ => (intrinsic.get side).compared) fold.value grouped.1 stokes.sides original sideOriginal
    connectionOriginal
  have added : NamedEquivalent fold.value.name (grouped.1.add stokes.sides).name :=
    Eq.mp (congrArg₂ (fun first last : CoherentNamed => NamedEquivalent first.name last.name)
      outputs.1 (congrArg₂ CoherentNamed.add outputs.2.1 outputs.2.2)) add.equivalent
  let wholeTotal := (stokes.area.neg.add fold.value).add grouped.2.1
  let compared := eulerPeriod stokes fold.value grouped.1 grouped.2.1 whole.value period wholeTotal rfl
    added grouped.2.2.val full
  match alternative with
  | none => exact ⟨intrinsic, fold.value, grouped.2.1, compared⟩
  | some selected =>
      let related := coherentAdd_respects (selected.1.neg.add fold.value) (stokes.area.neg.add fold.value)
        grouped.2.1 grouped.2.1
        (coherentAdd_respects selected.1.neg stokes.area.neg fold.value fold.value
          (coherentNeg_respects selected.1 stokes.area selected.2) (NamedEquivalent.refl _))
        (NamedEquivalent.refl _)
      exact ⟨intrinsic, fold.value, grouped.2.1, related.trans compared⟩

/-- The original strip source programs compute a normalized Gauss–Bonnet reading at the requested tolerance.

The Stokes pair uses the actual signed area and its original four connection
programs. The angular period uses the actual independent moving-frame scans.
The separately retained angular, intrinsic, connection and corner sources
produce their physical total before division by the original prepared period.
A supplied area comparison replaces the original signed area's head before
the physical total and its quotient are built.
-/
@[noinline] public def readEulerOfArea {area : CachedProgram} {connections : VectorData RefinementProgram 4}
    (stokes : Family.SourceComparison area connections)
    (angular : Fin 8 → RefinementProgram) (angles : ∀ item, (angular item).Observation)
    (sides : ∀ side, (connections.get side).Observation)
    (whole : Sum.ObservedFold (fun item => (angles item).output) (fun item => (angles item).geometric)
      (List.ofFn fun position : Fin 8 => position))
    (period : CoherentNamed) (prepared : Division.Prepared period)
    (full : NamedEquivalent whole.value.name period.name)
    {angularCoefficient connectionCoefficient intrinsicCoefficient : Fin 4 → Rational → Canonical}
    (angleAdmitted : ∀ side, (angular (angularSide side)).Admits (angularCoefficient side))
    (connectionAdmitted : ∀ side, (connections.get side).Admits (connectionCoefficient side))
    (coefficient : ∀ side time, 0 ≤ time → time ≤ 1 →
      intrinsicCoefficient side time = angularCoefficient side time + connectionCoefficient side time)
    (alternative : Option ((head : CoherentNamed) × NamedEquivalent head.name stokes.area.name))
    (target : Rational) (positive : 0 < target) :
    EulerSources angles sides intrinsicCoefficient period target :=
  let terms := prepareEulerTerms stokes angular angles sides whole period full angleAdmitted
    connectionAdmitted coefficient alternative
  terms.request prepared target positive

/-- Use the original signed area in the normalized curvature, side and corner reading. -/
@[noinline] public def readEuler {area : CachedProgram} {connections : VectorData RefinementProgram 4}
    (stokes : Family.SourceComparison area connections)
    (angular : Fin 8 → RefinementProgram) (angles : ∀ item, (angular item).Observation)
    (sides : ∀ side, (connections.get side).Observation)
    (whole : Sum.ObservedFold (fun item => (angles item).output) (fun item => (angles item).geometric)
      (List.ofFn fun position : Fin 8 => position))
    (period : CoherentNamed) (prepared : Division.Prepared period)
    (full : NamedEquivalent whole.value.name period.name)
    {angularCoefficient connectionCoefficient intrinsicCoefficient : Fin 4 → Rational → Canonical}
    (angleAdmitted : ∀ side, (angular (angularSide side)).Admits (angularCoefficient side))
    (connectionAdmitted : ∀ side, (connections.get side).Admits (connectionCoefficient side))
    (coefficient : ∀ side time, 0 ≤ time → time ≤ 1 →
      intrinsicCoefficient side time = angularCoefficient side time + connectionCoefficient side time)
    (target : Rational) (positive : 0 < target) :
    EulerSources angles sides intrinsicCoefficient period target :=
  readEulerOfArea stokes angular angles sides whole period prepared full angleAdmitted connectionAdmitted coefficient
    none target positive

end Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary
