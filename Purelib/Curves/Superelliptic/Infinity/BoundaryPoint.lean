module

public import Purelib.Curves.Superelliptic.Infinity.BoundaryComponents.Observations.SourceComparison
import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.Curves.Superelliptic.Basic
import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Fin.Bijection.Decomposition.Positions
import Purelib.Data.Rat.Fraction
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Curves.Superelliptic.Infinity.Parameters.Bounds
import Purelib.Curves.Superelliptic.Infinity.Parameters.Inputs
import Purelib.Curves.Superelliptic.Infinity.Parameters.Reciprocal
import Purelib.Curves.Superelliptic.Infinity.Parameters.Realization.Reciprocal
import Purelib.Curves.Superelliptic.Infinity.FibreMatching
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Approximation.Gaussian.Process.Apart.Possible
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Nat.Positive
import Purelib.Data.Gaussian.Field

/-!
# Original parameter and unit inputs of a signed boundary point

Retain the actual reciprocal or higher root data and the point’s original input,
matching and signed comparison types. Readbacks preserve the original component
and native positions of those supplied programs.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open OuterRadius
open OuterRadius.ReciprocalInputs
open Purelib
open Purelib.Data
open Purelib.Data.Fin.Bijection.CompleteDecomposition (Position)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_nonneg)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates (Progressive)

section PointSetup

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}

namespace ComponentPoint

/-- The actual boundary point with its same occurrence equality and paid radius bound. -/
@[expose] def Point
    (saved : BoundaryGrid retained neighborhoods higher movementStart)
    {extra : Option (List Rational)} (payment : OuterRadius retained extra)
    (source : Fin saved.sources.positions.length) (endpoint : Subdivision.Endpoint) : Type :=
  {value : Canonical // value = (saved.occurrences.get source).point endpoint.parameter ∧
    payment.radius.val ^ 2 ≤ normSq value}

variable {saved : BoundaryGrid retained neighborhoods higher movementStart}
  {extra : Option (List Rational)} {payment : OuterRadius retained extra}
  {source : Fin saved.sources.positions.length}
  {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets}
  {requested : Nat} {endpoint : Subdivision.Endpoint}

/-- The actual reciprocal degree or the original complete higher-root parent at this saved point.

The reciprocal tag retains the original scalar branch and a real positive
RootDegree value. It introduces no root isolation: its prepared q fibre is
retained in the realization field. The higher branch is the original bank.
-/
@[expose] def Roots (point : Point saved payment source endpoint) : Type _ :=
  PSum
    (PSigma fun _one : curve.infinityBasePower = 1 =>
      {value : Nat.Positive.RootDegree // value.value = curve.infinityBasePower})
    (payment.ParameterRoots point.val point.property.2 requested)

namespace Roots

/-- Read the actual positive degree retained by the original parameter branch. -/
@[expose] def degree {point : Point saved payment source endpoint}
    (roots : Roots (requested := requested) point) :
    {value : Nat.Positive.RootDegree // value.value = curve.infinityBasePower} :=
  PSum.casesOn (motive := fun _ =>
      {value : Nat.Positive.RootDegree // value.value = curve.infinityBasePower}) roots
    (fun linear => linear.2)
    (fun original => OuterRadius.ParameterRoots.degree original)

/-- The original scalar degree readbacks identify two retained positive parameter degrees. -/
theorem degree_eq
    {firstEndpoint lastEndpoint : Subdivision.Endpoint}
    {firstPoint : Point saved payment source firstEndpoint} {lastPoint : Point saved payment source lastEndpoint}
    {firstRequested lastRequested : Nat}
    (first : Roots (requested := firstRequested) firstPoint)
    (last : Roots (requested := lastRequested) lastPoint) : first.degree.val = last.degree.val := by
  have same : first.degree.val.value = last.degree.val.value :=
    first.degree.property.trans last.degree.property.symm
  exact (Nat.Positive.RootDegree.mk.injEq first.degree.val.value first.degree.val.positive
    last.degree.val.value last.degree.val.positive).mpr same

/-- Cast the same original component occurrence to its retained positive parameter degree.

The component-length and degree readbacks preserve its numerical local
label. This scalar index operation neither compares physical sheets nor
constructs a root program; it applies equally to the genuine linear case.
-/
@[expose] def nativeIndex {point : Point saved payment source endpoint}
    (roots : Roots (requested := requested) point)
    (component : Fin prepared.components.components.length)
    (position : Fin (prepared.components.component component).2.labels.length) : Fin roots.degree.val.value :=
  Fin.cast roots.degree.property.symm (Fin.cast (prepared.components.component_length component) position)

end Roots

/-- The same actual input preparations indexed by their original retained branch. -/
@[expose] def Inputs {point : Point saved payment source endpoint}
    (roots : Roots (requested := requested) point) : Type 3 :=
  PSum.casesOn (motive := fun _ => Type 3) roots
    (fun linear => ULift.{3, 2} (payment.ReciprocalInputs point.val point.property.2 linear.1))
    (fun original => original.Inputs)

namespace Inputs

/-- Read the same retained parameter program at an original positive-degree index.

The reciprocal branch returns its one actual cached inverse stream. The
higher branch reads its original paid root entry at the supplied index;
no approximation, isolation or parameter preparation is evaluated.
-/
@[expose] def parameter {point : Point saved payment source endpoint}
    {roots : Roots (requested := requested) point} (inputs : Inputs (point := point) roots)
    (index : Fin roots.degree.val.value) : GeometricApproximation :=
  PSum.casesOn (motive := fun roots =>
      Inputs (point := point) roots → Fin (Roots.degree roots).val.value → GeometricApproximation) roots
    (fun _linear inputs _index => inputs.down.parameter.val)
    (fun original _inputs index => original.parameter index)
    inputs index

/-- Read apartness of that same retained reciprocal or higher parameter program. -/
@[expose] def apart {point : Point saved payment source endpoint}
    {roots : Roots (requested := requested) point} (inputs : Inputs (point := point) roots)
    (index : Fin roots.degree.val.value) : Process.Apart.Possible.PossibleApart
      (CoherentNamed.ofApproximation (parameter inputs index).toApproximation).name.process :=
  PSum.casesOn (motive := fun roots =>
      (inputs : Inputs (point := point) roots) → (index : Fin (Roots.degree roots).val.value) →
        Process.Apart.Possible.PossibleApart
          (CoherentNamed.ofApproximation (parameter inputs index).toApproximation).name.process) roots
    (fun _linear inputs _index => inputs.down.apart)
    (fun original _inputs index => original.apart index)
    inputs index

/-- Every original parameter sample remains in its same retained component input box. -/
theorem inside {point : Point saved payment source endpoint}
    {roots : Roots (requested := requested) point} (inputs : Inputs (point := point) roots)
    (index : Fin roots.degree.val.value) (component : Fin prepared.components.components.length) :
    ∀ stage, (charts.coordinates component).box.Contains ((parameter inputs index).sample stage) :=
  PSum.casesOn (motive := fun roots =>
      (inputs : Inputs (point := point) roots) → (index : Fin (Roots.degree roots).val.value) →
        (component : Fin prepared.components.components.length) →
          ∀ stage, (charts.coordinates component).box.Contains ((parameter inputs index).sample stage)) roots
    (fun linear inputs _index component =>
      OuterRadius.reciprocal_input_inside payment point.property.2 linear.1 inputs.down.parameter component)
    (fun original _inputs index component => original.input_inside index component)
    inputs index component

/-- Read the same original unit-input preparation at its retained component and native occurrence.

Both branches return the actual saved preparation. The reciprocal branch
has one original input per component; the higher branch retains its
original native-position lookup and source separation certificate.
-/
@[expose] def preparation {point : Point saved payment source endpoint}
    {roots : Roots (requested := requested) point} (inputs : Inputs (point := point) roots)
    (component : Fin prepared.components.components.length)
    (position : Fin (prepared.components.component component).2.labels.length) :
    RootIsolation.Power.Track.Neighborhood.Coordinates.Progressive.InputPreparation
      (charts.coordinates component) (parameter inputs (Roots.nativeIndex roots component position))
      (inside inputs (Roots.nativeIndex roots component position) component) :=
  PSum.casesOn (motive := fun roots =>
      (inputs : Inputs (point := point) roots) → (component : Fin prepared.components.components.length) →
        (position : Fin (prepared.components.component component).2.labels.length) →
          Progressive.InputPreparation (charts.coordinates component)
            (parameter inputs (Roots.nativeIndex roots component position))
            (inside inputs (Roots.nativeIndex roots component position) component)) roots
    (fun _linear inputs component _position => OuterRadius.ReciprocalInputs.preparation inputs.down component)
    (fun _original inputs component position => OuterRadius.ParameterRoots.Inputs.preparation inputs component position)
    inputs component position

/-- The exact original progressive output type on supplied actual parameter and component caches. -/
@[expose] def UnitOutput {point : Point saved payment source endpoint}
    {roots : Roots (requested := requested) point} (inputs : Inputs (point := point) roots)
    (component : Fin prepared.components.components.length) (index : Fin roots.degree.val.value) :=
  (charts.coordinates component).Progressive (parameter inputs index) (inside inputs index component)

/-- Read the same complete original unit output at its bounded component/native position. -/
@[expose] def get {point : Point saved payment source endpoint}
    {roots : Roots (requested := requested) point} (inputs : Inputs (point := point) roots)
    (component : Fin prepared.components.components.length)
    (position : Fin (prepared.components.component component).2.labels.length) :
    UnitOutput inputs component (Roots.nativeIndex roots component position) :=
  PSum.casesOn (motive := fun roots =>
      (inputs : Inputs (point := point) roots) → (component : Fin prepared.components.components.length) →
        (position : Fin (prepared.components.component component).2.labels.length) →
          UnitOutput inputs component (Roots.nativeIndex roots component position)) roots
    (fun _linear inputs component _position => OuterRadius.ReciprocalInputs.get inputs.down component)
    (fun _original inputs component position => OuterRadius.ParameterRoots.Inputs.get inputs component position)
    inputs component position

/-- The original actual base-image comparison for two supplied positive-degree unit outputs. -/
@[expose] def BaseAgreement {point : Point saved payment source endpoint}
    {roots : Roots (requested := requested) point} (inputs : Inputs (point := point) roots)
    (component : Fin prepared.components.components.length) (first last : Fin roots.degree.val.value)
    (firstOutput : UnitOutput inputs component first) (lastOutput : UnitOutput inputs component last) :=
  NamedEquivalent (charts.image component (parameter inputs first) firstOutput (apart inputs first)).1.name
    (charts.image component (parameter inputs last) lastOutput (apart inputs last)).1.name

/-- The original actual y-image comparison for those same retained parameter and unit values. -/
@[expose] def ValueAgreement {point : Point saved payment source endpoint}
    {roots : Roots (requested := requested) point} (inputs : Inputs (point := point) roots)
    (component : Fin prepared.components.components.length) (first last : Fin roots.degree.val.value)
    (firstOutput : UnitOutput inputs component first) (lastOutput : UnitOutput inputs component last) :=
  NamedEquivalent (charts.image component (parameter inputs first) firstOutput (apart inputs first)).2.name
    (charts.image component (parameter inputs last) lastOutput (apart inputs last)).2.name

/-- Paired images in one actual component identify the retained positive-degree local index.

The higher branch invokes its original parameter-root uniqueness theorem
with the same supplied outputs and comparisons. In the reciprocal branch
the actual degree-one readback identifies only these local indices. This
same-component law establishes neither cross-component constancy nor
physical sheet or native-W continuation.
-/
theorem index_eq_of_images {point : Point saved payment source endpoint}
    {roots : Roots (requested := requested) point} (inputs : Inputs (point := point) roots)
    (component : Fin prepared.components.components.length) (first last : Fin roots.degree.val.value)
    (firstOutput : UnitOutput inputs component first) (lastOutput : UnitOutput inputs component last)
    (bases : BaseAgreement inputs component first last firstOutput lastOutput)
    (values : ValueAgreement inputs component first last firstOutput lastOutput) : first = last := by
  cases roots with
  | inl linear =>
    have one : linear.2.val.value = 1 := linear.2.property.trans linear.1
    have firstBound : first.val < 1 :=
      Eq.mp (congrArg (fun count : Nat => first.val < count) one) first.isLt
    have lastBound : last.val < 1 :=
      Eq.mp (congrArg (fun count : Nat => last.val < count) one) last.isLt
    have firstZero : first.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ firstBound)
    have lastZero : last.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ lastBound)
    exact Fin.ext (firstZero.trans lastZero.symm)
  | inr original =>
    exact OuterRadius.ParameterRoots.index_eq_of_images original component first last
      firstOutput lastOutput bases values

/-- A common radicand floor bounds every sample of the same retained parameter input.

The higher branch reuses its original paid power-root bound. The genuine
reciprocal branch uses its exact cached parameter sample and the same
clipped scalar floor, without preparing or replacing the input stream.
-/
theorem sample_lower_of_parameter_floor {point : Point saved payment source endpoint}
    {roots : Roots (requested := requested) point} (inputs : Inputs (point := point) roots)
    (lower : Rational) (paid : lower ≤ normSq point.val⁻¹)
    (index : Fin roots.degree.val.value) (stage : Nat) :
    min 1 (lower / 4) ≤ normSq ((parameter inputs index).sample stage) := by
  cases roots with
  | inl linear =>
    have divided : lower / 4 ≤ normSq point.val⁻¹ / 4 :=
      (Field.div_le_iff_pos (by decide : (0 : Rational) < 4)).mpr
        (paid.trans_eq (Fraction.Field.div_mul_cancel_of_ne _ _
          (by decide : (4 : Rational) ≠ 0)).symm)
    have scaled : normSq point.val⁻¹ ≤ normSq point.val⁻¹ * 4 :=
      (Fraction.Field.mul_one_direct _).symm.trans_le
        (Arithmetic.mul_le_mul_of_nonneg_left_direct
          (by decide : (1 : Rational) ≤ 4) (normSq_nonneg point.val⁻¹))
    have clipped : min 1 (lower / 4) ≤ normSq point.val⁻¹ :=
      (Basic.min_le_right _ _).trans
        (divided.trans ((Field.div_le_iff_pos (by decide : (0 : Rational) < 4)).mpr scaled))
    exact clipped.trans_eq (congrArg normSq
      (OuterRadius.ReciprocalInputs.parameter_sample inputs.down stage)).symm
  | inr original =>
    exact OuterRadius.ParameterRoots.sample_lower_of_parameter_floor original lower paid index stage

end Inputs

/-- The original ordinary-fibre matching on those same actual inputs. -/
@[expose] def Matching {point : Point saved payment source endpoint}
    (roots : Roots (requested := requested) point) (inputs : Inputs (point := point) roots) : Type _ :=
  PSum.casesOn (motive := fun roots => Inputs (point := point) roots → Type 2) roots
    (fun _linear inputs => ReciprocalInputs.FibreMatchingAt inputs.down)
    (fun original inputs => ParameterRoots.FibreMatchingAt original inputs)
    inputs

/-- The actual signed samples at the same occurrence, sheet and endpoint. -/
@[expose] def Readings : Type _ :=
  Occurrence.Samples (saved.occurrences.get source) coordinates sheet endpoint.parameter endpoint.inside

/-- The same signed comparison, preserving both image channels of its actual matching branch. -/
@[expose] def Compared {point : Point saved payment source endpoint}
    (roots : Roots (requested := requested) point) (inputs : Inputs (point := point) roots)
    (matched : Matching (point := point) roots inputs)
    (readings : Readings (saved := saved) (source := source) (coordinates := coordinates)
      (sheet := sheet) (endpoint := endpoint)) : Type _ :=
  PSum.casesOn (motive := fun roots =>
      (inputs : Inputs (point := point) roots) →
        Matching (point := point) roots inputs → Type 2) roots
    (fun _linear inputs matched =>
      let occurrence := saved.occurrences.get source
      let original := saved.meshes.cells.get occurrence.face
      FibreMatchingAt.SignedComparison
        (curve := curve) (prepared := prepared) (charts := charts) (rows := rows) (retained := retained)
        (payment := payment) (point := point.val) (outside := point.property.2)
        (inputs := inputs.down) (one := _linear.1)
        (budget := original.budget.withDepthFloor original.comparison.floor
          |>.withDepthFloor saved.meshes.refined.depth)
        (mesh := saved.meshes.refined.mesh occurrence.face)
        (edgeBank := saved.meshes.refined.moves occurrence.face)
        (entry := occurrence.entry.1) (member := occurrence.bank_member) (coordinates := coordinates)
        (reversed := occurrence.entry.2) (sheet := sheet) (time := endpoint.parameter)
        (inside := endpoint.inside) matched readings)
    (fun original inputs matched =>
      SourceComparison saved payment source coordinates sheet
        (time := endpoint.parameter) (inside := endpoint.inside)
        (point := point.val) (outside := point.property.2) (requested := requested) original inputs matched readings)
    inputs matched

/-- A selected reciprocal component retains its original unique local occurrence.

The component is the actual signed comparison's selected owner. Its local
bound comes from the same saved component orbit; no native-W comparison
or physical transport is inferred from this scalar position.
-/
@[expose] def reciprocalPosition (one : curve.infinityBasePower = 1)
    (component : Fin prepared.components.components.length) : Position prepared.components.decomposition :=
  ⟨component, ⟨0, Eq.mpr
    (congrArg (fun count : Nat => 0 < count) ((prepared.components.component_length component).trans one))
      (Nat.zero_lt_succ 0)⟩⟩

end ComponentPoint

end PointSetup

end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
