module

public import
  Purelib.Curves.Superelliptic.Branches.MeshBoundary.FibreGrid.Moves.Trace
public import Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Loop.Intervals
import Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision.Dyadic
import Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision.Interpolation
import Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision.Interpolation.Words
import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Transport
import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Coordinates
import Purelib.RootIsolation.Power.Track.Value
import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Rational.Affine.Segment.HalfPlane
import Purelib.Polynomial.Geometry.Grid.CellBoundary.Sides
import Purelib.Polynomial.Geometry.Grid.Walks.Refinement.Paths
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Gaussian.Power.Bounds
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Approximation.Gaussian.Geometric.Equivalence
import Purelib.Approximation.Gaussian.Name.Coherent.Power
import Purelib.Approximation.Gaussian.Provenance.Power
import Purelib.Topology.Chain.PathBoundary.Cyclic
import Purelib.Geometry.Rational.Box.Subdivision
import Purelib.Geometry.Rational.Box.Square.Symmetric.Norm
import Purelib.Tactic.Ring

/-!
# Actual reflected frame rows and retained circuit quarters

The original native side determines a clockwise quarter after conjugate
normalization at the same saved lower-left anchor. Its supporting line
and the original retained circuit quarter share a quantitative half-plane.
Their straight scalar comparison has quadrance at least one half. This
bound does not construct a common refinement or identify their root transports.
-/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Gaussian.Power.Bounds (inverseSlope)
open Purelib.Geometry.Rational
open Purelib.Geometry.Gaussian.UnitCircle
open Purelib.Geometry.Gaussian.UnitCircle.Quarter (UnitCircuitQuarter)
open Purelib.Polynomial
open Purelib.Polynomial.Power
open Purelib.Polynomial.Geometry.Grid
open Purelib.Polynomial.Geometry.Grid.FramedClearGrid (AmbientFrame)
open Purelib.Data.Gaussian.Components.Basic (point)
open Purelib.Approximation.Rational.Geometric
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius quarterRadius_eq_mul_pow)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.RootIsolation
open Purelib.RootIsolation.Residual.Global
open Purelib.RootIsolation.Power.Frame
open Purelib.RootIsolation.Power.Frame.Preparation.Budget (FibreAt)
open Purelib.RootIsolation.Progressive.Power.Unit.Circuit
open Purelib.RootIsolation.Power.Unit.Circuit
open Purelib.Geometry.Rectangle.Partition
open Purelib.Topology.Surface.Sewing
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)
open Purelib.Riemann.Branches
open Purelib.Riemann.RootContinuation
open Purelib.Riemann.Meshes.GridLiftedDualSteps (GridSide)

variable {chosenDepth sheets : Nat}
  {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors

variable {faces : PuncturedFaces bank} {degree : Nat.Positive.RootDegree}
  {frames : Power.Grid.FrameBank bank.grid degree}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : Refinement cells chosenDepth} {exteriors : Exteriors refined}
  {sewing : exteriors.Sewing} {vertices : VertexBank refined} {identified : sewing.Vertices vertices}
  {meshes : identified.Meshes}

namespace Sewing.Vertices.Meshes.Incidence.BoundaryPreparation.FrameSources.SourceOccurrences

variable {assembly : Incidence meshes} {neighbors : faces.NeighborBank} {sides : sewing.Sides neighbors}
  {prepared : assembly.BoundaryPreparation sides} {frame : AmbientFrame bank.grid}
  {walk : Walks.Walk bank.grid
    (Gaussian.Components.Basic.point bank.ambient.xLower bank.ambient.yLower)
    (Gaussian.Components.Basic.point bank.ambient.xLower bank.ambient.yLower)}
  {saved : prepared.FrameSources frame walk} {occurrences : saved.SourceOccurrences}

namespace ReciprocalReflection

open Loop.Prepared

/-- The original saved reflection anchor is the same retained ambient lower-left corner. -/
theorem base_corner (entry : ReciprocalReflection occurrences) :
    entry.base = Gaussian.Components.Basic.point bank.ambient.xLower bank.ambient.yLower := by
  let corner := Gaussian.Components.Basic.point bank.ambient.xLower bank.ambient.yLower
  have path : PathEndpoints Prod.fst Prod.snd saved.keys corner corner :=
    Eq.mpr (congrArg (fun keys => PathEndpoints Prod.fst Prod.snd keys corner corner) saved.keys_walk)
      (walk.refinedKeys_endpoints chosenDepth)
  have first := path.get_first ⟨0, saved.keys_positive⟩ rfl
  exact entry.base_eq.trans (((occurrences.get occurrences.firstSource).point_eq 0).trans
    ((Affine.line_zero _ _).trans
      ((congrArg Prod.fst (occurrences.key_eq occurrences.firstSource)).trans first)))

/-- The same original reflection base has both negative coordinates of the retained symmetric radius. -/
theorem base_symmetric (entry : ReciprocalReflection occurrences) :
    entry.base = (⟨-bank.radius, -bank.radius⟩ : Canonical) :=
  entry.base_corner.trans
    (congrArg (fun box : Box => Gaussian.Components.Basic.point box.xLower box.yLower) bank.ambient_eq)

/-- The retained bottom-right source endpoint is fixed by the same original reflection.

Its native occurrence reads the actual symmetric ambient corner. That
corner and the original lower-left anchor have equal quadrances, so the
same cached reciprocal applies at every mixing clock.
-/
theorem bottomRight_fixed (entry : ReciprocalReflection occurrences) (row : saved.BottomRightRow)
    (width : Nat) (width_eq : width = 2 ^ chosenDepth) (mix : Fraction.Rational) :
    entry.point (row.source width width_eq) 1 mix =
      ((occurrences.get (row.source width width_eq)).point 1)⁻¹ := by
  have cornerRead : (occurrences.get (row.source width width_eq)).point 1 =
      (⟨bank.radius, -bank.radius⟩ : Canonical) :=
    (occurrences.bottomRight_point row width width_eq).trans
      (congrArg (fun box : Box => (⟨box.xUpper, box.yLower⟩ : Canonical)) bank.ambient_eq)
  have same : normSq ((occurrences.get (row.source width width_eq)).point 1) = normSq entry.base := by
    rewrite [cornerRead, entry.base_symmetric]
    change bank.radius ^ 2 + (-bank.radius) ^ 2 = (-bank.radius) ^ 2 + (-bank.radius) ^ 2
    ring1
  exact entry.fixed_of_norm_eq (row.source width width_eq) 1 mix same

/-- The original fourth-quarter multiplier sends the reciprocal anchor to the retained bottom-right reciprocal.

The native row supplies the actual bottom-right point. Both scalar
inverses refer to that point and the original symmetric base corner.
-/
theorem bottomRight_reciprocal (entry : ReciprocalReflection occurrences) (row : saved.BottomRightRow)
    (width : Nat) (width_eq : width = 2 ^ chosenDepth) :
    entry.base⁻¹ * Quarter.unitCircuitMultiplier .fourth =
      ((occurrences.get (row.source width width_eq)).point 1)⁻¹ := by
  let corner : Canonical := ⟨bank.ambient.xUpper, bank.ambient.yLower⟩
  have cornerRead : corner = (⟨bank.radius, -bank.radius⟩ : Canonical) :=
    congrArg (fun box : Box => (⟨box.xUpper, box.yLower⟩ : Canonical)) bank.ambient_eq
  have cornerProduct : Quarter.unitCircuitMultiplier .fourth * corner = entry.base := by
    rewrite [cornerRead, entry.base_symmetric]
    apply Gaussian.Basic.ext
    · change 0 * bank.radius - (-1) * (-bank.radius) = -bank.radius
      ring1
    · change 0 * (-bank.radius) + (-1) * bank.radius = -bank.radius
      ring1
  have nonzero : corner ≠ 0 := by
    intro zero
    exact entry.base_nonzero (cornerProduct.symm.trans
      ((congrArg (Quarter.unitCircuitMultiplier .fourth * ·) zero).trans (Gaussian.Basic.mul_zero _)))
  have reciprocal : entry.base⁻¹ * Quarter.unitCircuitMultiplier .fourth = corner⁻¹ := by
    apply Gaussian.Field.mul_right_cancel_of_ne nonzero
    exact (Gaussian.Basic.mul_assoc _ _ _).trans
      ((congrArg (entry.base⁻¹ * ·) cornerProduct).trans
        ((Gaussian.Basic.Canonical.inv_mul_cancel _ entry.base_nonzero).trans
          (Gaussian.Basic.Canonical.inv_mul_cancel _ nonzero).symm))
  exact reciprocal.trans
    (congrArg (fun point : Canonical => point⁻¹) (occurrences.bottomRight_point row width width_eq).symm)

/-- The reflection's saved lower budget is exactly half its saved reciprocal normalizer.

The original first corner has the same quadrance as the symmetric
ambient square's retained norm bound. Both values therefore use the same
positive denominator in the existing floor and reciprocal definitions.
-/
theorem floor_eq_half_reciprocal (entry : ReciprocalReflection occurrences) :
    entry.floor = (1 / 2 : Fraction.Rational) * entry.reciprocal := by
  have ambient : bank.ambient.normSqBound = 2 * bank.radius ^ 2 :=
    (congrArg Box.normSqBound bank.ambient_eq).trans
      (Box.Square.Symmetric.Norm.symmetric_normSqBound bank.radius bank.radius_positive.le)
  have baseNorm : normSq entry.base = 2 * bank.radius ^ 2 := by
    rewrite [entry.base_symmetric]
    change (-bank.radius) ^ 2 + (-bank.radius) ^ 2 = 2 * bank.radius ^ 2
    ring1
  have baseBound : normSq entry.base = bank.ambient.normSqBound := baseNorm.trans ambient.symm
  have positive : 0 < bank.ambient.normSqBound :=
    (Gaussian.Norm.Basic.normSq_pos entry.base_nonzero).trans_eq baseBound
  have cancel : bank.ambient.normSqBound⁻¹ * bank.ambient.normSqBound = 1 :=
    Fraction.Field.inv_mul_cancel bank.ambient.normSqBound positive.ne'
  have radiusRead : bank.radius ^ 2 = bank.ambient.normSqBound * (1 / 2) := by
    rewrite [ambient]
    have half : (2 : Fraction.Rational) * (1 / 2) = 1 := by decide
    calc
      bank.radius ^ 2 = bank.radius ^ 2 * 1 := (Fraction.Field.mul_one_direct _).symm
      _ = bank.radius ^ 2 * (2 * (1 / 2)) := congrArg (bank.radius ^ 2 * ·) half.symm
      _ = 2 * bank.radius ^ 2 * (1 / 2) := by ring1
  have reciprocalRead : entry.reciprocal = bank.ambient.normSqBound⁻¹ :=
    entry.reciprocal_spec.1.trans
      (congrArg (fun value : Fraction.Rational => value⁻¹) (entry.normalizer_spec.1.trans baseBound))
  calc
    entry.floor = bank.ambient.normSqBound⁻¹ ^ 2 * bank.radius ^ 2 := entry.floor_spec.1
    _ = bank.ambient.normSqBound⁻¹ ^ 2 * (bank.ambient.normSqBound * (1 / 2)) :=
      congrArg (bank.ambient.normSqBound⁻¹ ^ 2 * ·) radiusRead
    _ = (bank.ambient.normSqBound⁻¹ * bank.ambient.normSqBound) *
        bank.ambient.normSqBound⁻¹ * (1 / 2) := by ring1
    _ = (1 / 2) * bank.ambient.normSqBound⁻¹ := by rewrite [cancel]; ring1
    _ = (1 / 2) * entry.reciprocal := congrArg ((1 / 2) * ·) reciprocalRead.symm

/-- A circuit point within the saved quadrance range pays the original reflection budget.

The retained inverse and reciprocal normalizer are unchanged. The lower and
upper quadrance bounds apply to the actual point, including chord interiors;
scaling it by the same inverse pays the existing floor and ceiling.
-/
theorem source_bounds (entry : ReciprocalReflection occurrences)
    (inverse : {value : Canonical // value = entry.base⁻¹}) (point : Canonical)
    (lower : (1 / 2 : Fraction.Rational) ≤ normSq point)
    (upper : normSq point ≤ 1) :
    entry.floor ≤ normSq (inverse.val * point) ∧ normSq (inverse.val * point) ≤ entry.ceiling := by
  have inverseRead : normSq entry.base⁻¹ = entry.reciprocal :=
    (congrArg normSq (Gaussian.Field.inv_eq entry.base)).trans
      ((Gaussian.Field.normSq_inv entry.base entry.base_nonzero).trans
        (entry.reciprocal_spec.1.trans
          (congrArg (fun value : Fraction.Rational => value⁻¹) entry.normalizer_spec.1)).symm)
  have scaled : normSq (inverse.val * point) = entry.reciprocal * normSq point :=
    (Gaussian.Norm.Basic.normSq_mul _ _).trans
      (congrArg (fun value : Fraction.Rational => value * normSq point)
        ((congrArg normSq inverse.property).trans inverseRead))
  have lowerPaid := Arithmetic.mul_le_mul_of_nonneg_left_direct lower entry.reciprocal_positive.le
  have upperPaid := Arithmetic.mul_le_mul_of_nonneg_left_direct upper entry.reciprocal_positive.le
  have halfComm : entry.reciprocal * (1 / 2 : Fraction.Rational) = (1 / 2) * entry.reciprocal := by ring1
  have upperBound : normSq (inverse.val * point) ≤ entry.reciprocal :=
    (scaled.trans_le upperPaid).trans_eq (Fraction.Field.mul_one_direct _)
  exact ⟨(entry.floor_eq_half_reciprocal.trans halfComm.symm).trans_le (lowerPaid.trans_eq scaled.symm),
    upperBound.trans entry.reciprocal_le_ceiling⟩

/-- An original unit-circuit source scaled by the saved anchor pays the original reflection budget.

The same source-output occurrence supplies its unit quadrance. Scaling by
the retained base inverse gives exactly the cached reciprocal normalizer,
which lies between the original floor and ceiling.
-/
theorem unitSource_bounds (entry : ReciprocalReflection occurrences)
    (inverse : {value : Canonical // value = entry.base⁻¹})
    {referenceDegree : Nat.Positive.RootDegree} {referenceTwo : 2 ≤ referenceDegree.value}
    (actual : Loop.Prepared referenceDegree referenceTwo) {sourceParameter : Canonical}
    (source : SourceOutputs actual sourceParameter) :
    entry.floor ≤ normSq (inverse.val * sourceParameter) ∧
      normSq (inverse.val * sourceParameter) ≤ entry.ceiling := by
  have sourceUnit : normSq sourceParameter = 1 :=
    (congrArg normSq source.parameter_read).symm.trans (actual.frames.vertex source.occurrence).unit
  apply entry.source_bounds inverse sourceParameter
  · rewrite [sourceUnit]
    decide
  · rewrite [sourceUnit]
    exact Fraction.Order.Basic.le_refl _

/-- The saved anchor-scaled circuit source is nonzero using the same original floor. -/
theorem unitSource_nonzero (entry : ReciprocalReflection occurrences)
    (inverse : {value : Canonical // value = entry.base⁻¹})
    {referenceDegree : Nat.Positive.RootDegree} {referenceTwo : 2 ≤ referenceDegree.value}
    (actual : Loop.Prepared referenceDegree referenceTwo) {sourceParameter : Canonical}
    (source : SourceOutputs actual sourceParameter) : inverse.val * sourceParameter ≠ 0 := by
  have positive := entry.floor_spec.2.trans_le (entry.unitSource_bounds inverse actual source).1
  intro vanished
  exact positive.ne' ((congrArg normSq vanished).trans Gaussian.Norm.Basic.normSq_zero)

/-- Prepare one original unit-circuit source's target fibre with its single retained localization.

The actual source occurrence and saved reflection determine the radicand
and both budget bounds. One input and localization are materialized and
retained with the exact fibre constructed from those same caches.
-/
def prepareUnitSourceFibre (entry : ReciprocalReflection occurrences) {parameterDegree : Nat.Positive.RootDegree}
    (budget : Preparation.Budget entry.floor entry.ceiling parameterDegree)
    (inverse : {value : Canonical // value = entry.base⁻¹}) {referenceTwo : 2 ≤ parameterDegree.value}
    (actual : Loop.Prepared parameterDegree referenceTwo) {sourceParameter : Canonical}
    (source : SourceOutputs actual sourceParameter) :
    let parameter := inverse.val * sourceParameter
    let paid := entry.unitSource_bounds inverse actual source
    let nonzero := entry.unitSource_nonzero inverse actual source
    (input : {value : FTA.Squarefree.Input (Gaussian.rootPolynomial parameter parameterDegree) //
      value = Power.Isolation.isolationInput nonzero parameterDegree referenceTwo}) ×
      (localized : {value : Assignment.Preparation input.val //
        value = Assignment.Preparation.ofInput input.val}) ×
        {value : FibreAt budget parameter paid.1 //
          value = FibreAt.ofLocalization budget parameter paid.1
            (paid.2.trans_eq budget.upper_eq.symm) nonzero referenceTwo input.val input.property localized.val} :=
  FibreAt.prepareLocalized budget (inverse.val * sourceParameter)
    (entry.unitSource_bounds inverse actual source).1
    ((entry.unitSource_bounds inverse actual source).2.trans_eq budget.upper_eq.symm)
    (entry.unitSource_nonzero inverse actual source) referenceTwo

/-- Select one cached anchored circuit product in the same retained source fibre.

The original input, localization, fibre and named sampler are supplied
values. One root selection is classified in that fibre's actual prepared
frame, retaining both the localization result and its finite frame label.
-/
def selectUnitSourceProduct (entry : ReciprocalReflection occurrences) {parameterDegree : Nat.Positive.RootDegree}
    (budget : Preparation.Budget entry.floor entry.ceiling parameterDegree)
    (inverse : {value : Canonical // value = entry.base⁻¹}) {referenceTwo : 2 ≤ parameterDegree.value}
    (actual : Loop.Prepared parameterDegree referenceTwo) {sourceParameter : Canonical}
    (source : SourceOutputs actual sourceParameter)
    (input : {value : FTA.Squarefree.Input
      (Gaussian.rootPolynomial (inverse.val * sourceParameter) parameterDegree) //
      value = Power.Isolation.isolationInput (entry.unitSource_nonzero inverse actual source)
        parameterDegree referenceTwo})
    (localized : Assignment.Preparation input.val)
    (fibre : FibreAt budget (inverse.val * sourceParameter)
      (entry.unitSource_bounds inverse actual source).1)
    (product : CoherentNamed)
    (productEquation : Provenance.Power.PowerIdentity product parameterDegree.value (inverse.val * sourceParameter))
    (sampler : {value : GeometricApproximation // value = GeometricApproximation.ofNamed product.name}) :
    let canonical := Eq.mp (congrArg (fun value : FTA.Squarefree.Input
      (Gaussian.rootPolynomial (inverse.val * sourceParameter) parameterDegree) =>
        Assignment.Preparation value) input.property) localized
    (_selected : canonical.RootSelection sampler.val) ×
      RootOwnerFrames.NameSelection
        (fun index => ((fibre.frame.owners index).value fibre.original.1).name)
        sampler.val.toApproximation.toNamed := by
  have sampledEquation : Provenance.Power.PowerIdentity (CoherentNamed.ofApproximation sampler.val.toApproximation)
      parameterDegree.value (inverse.val * sourceParameter) :=
    productEquation.transport (GeometricApproximation.ofNamed_equivalent_of_value product.name sampler)
  exact fibre.selectPower referenceTwo input.val input.property localized sampler.val sampledEquation

section

attribute [local irreducible] SourceOutputs.ToEnd Gaussian.rootPolynomial Power.Isolation.isolationInput
  Assignment.Preparation Assignment.Preparation.RootSelection
  FibreAt FibreAt.original FibreAt.frame

variable (entry : ReciprocalReflection occurrences) {parameterDegree : Nat.Positive.RootDegree}
  (budget : Preparation.Budget entry.floor entry.ceiling parameterDegree)
  (inverse : {value : Canonical // value = entry.base⁻¹}) {referenceTwo : 2 ≤ parameterDegree.value}
  (actual : Loop.Prepared parameterDegree referenceTwo)

set_option genInjectivity false in
/-- The retained product and both selections for one original circuit-source label.

This nominal record keeps the supplied source, anchor and target fibre as
its owners. The product, sampler and original localization selection are
the same values returned by the source-selection operation.
-/
structure UnitSourceSelection {sourceParameter terminalParameter : Canonical}
    (source : SourceOutputs actual sourceParameter) (terminal : SourceOutputs actual terminalParameter)
    (suffix : SourceOutputs.ToEnd terminal) (label : Fin parameterDegree.value)
    (normalization : SourceOutputs.NormalizedToEnd terminal suffix label)
    (anchor : CoherentNamed) (normalized : {value : CoherentNamed // value = normalization.normalizedSource source})
    (input : {value : FTA.Squarefree.Input
      (Gaussian.rootPolynomial (inverse.val * sourceParameter) parameterDegree) //
      value = Power.Isolation.isolationInput (entry.unitSource_nonzero inverse actual source)
        parameterDegree referenceTwo})
    (localized : Assignment.Preparation input.val)
    (fibre : FibreAt budget (inverse.val * sourceParameter)
      (entry.unitSource_bounds inverse actual source).1) where
  /-- The retained anchored normalized source product with its multiplication identity. -/
  product : {value : CoherentNamed // value = CoherentNamed.mul anchor normalized.val}
  /-- The retained power identity certificate for the anchored product. -/
  equation : Provenance.Power.PowerIdentity product.val parameterDegree.value (inverse.val * sourceParameter)
  /-- The retained canonical geometric sampler of the product. -/
  sampler : {value : GeometricApproximation // value = GeometricApproximation.ofNamed product.val.name}
  /-- The retained localization root selection on the canonical preparation. -/
  rootSelection :
    let canonical := Eq.mp (congrArg (fun value : FTA.Squarefree.Input
      (Gaussian.rootPolynomial (inverse.val * sourceParameter) parameterDegree) =>
        Assignment.Preparation value) input.property) localized
    canonical.RootSelection sampler.val
  /-- The retained prepared-frame name selection for the sampled product. -/
  nameSelection : RootOwnerFrames.NameSelection
    (fun index => ((fibre.frame.owners index).value fibre.original.1).name)
    sampler.val.toApproximation.toNamed

end

/-- Select an anchored normalized source product in its same retained circuit fibre.

The original normalized source, anchor, denominator comparison, target
input, localization and fibre are supplied caches. The product and its
sampler are each retained once, alongside the actual localization and
prepared-frame selections for that same product.
-/
def selectNormalizedUnitSource (entry : ReciprocalReflection occurrences) {parameterDegree : Nat.Positive.RootDegree}
    (budget : Preparation.Budget entry.floor entry.ceiling parameterDegree)
    (inverse : {value : Canonical // value = entry.base⁻¹}) {referenceTwo : 2 ≤ parameterDegree.value}
    (actual : Loop.Prepared parameterDegree referenceTwo) {sourceParameter terminalParameter : Canonical}
    (source : SourceOutputs actual sourceParameter) (terminal : SourceOutputs actual terminalParameter)
    (suffix : SourceOutputs.ToEnd terminal) (label : Fin parameterDegree.value)
    (normalization : SourceOutputs.NormalizedToEnd terminal suffix label)
    (denominatorUnit : Provenance.Power.PowerIdentity normalization.denominator.1 parameterDegree.value 1)
    (anchor : CoherentNamed) (anchorEquation : Provenance.Power.PowerIdentity anchor parameterDegree.value inverse.val)
    (normalized : {value : CoherentNamed // value = normalization.normalizedSource source})
    (input : {value : FTA.Squarefree.Input
      (Gaussian.rootPolynomial (inverse.val * sourceParameter) parameterDegree) //
      value = Power.Isolation.isolationInput (entry.unitSource_nonzero inverse actual source)
        parameterDegree referenceTwo})
    (localized : Assignment.Preparation input.val)
    (fibre : Preparation.Budget.FibreAt budget (inverse.val * sourceParameter)
      (entry.unitSource_bounds inverse actual source).1) :
    entry.UnitSourceSelection budget inverse actual source terminal suffix label
      normalization anchor normalized input localized fibre := by
  let product := normalization.prepareNormalizedSourceProduct denominatorUnit anchor anchorEquation source normalized
  let sampler := GeometricApproximation.ofNamed product.1.val.name
  let selected := entry.selectUnitSourceProduct budget inverse actual source input localized fibre
    product.1.val product.2 ⟨sampler, rfl⟩
  exact ⟨product.1, product.2, ⟨sampler, rfl⟩, selected.1, selected.2⟩

/-- Prepare the original anchor frame's root programs and their power equations once.

Each entry keeps the same original frame index and uses its actual retained
occurrence. The whole ordered bank is available to the source selections and
its readback identifies every program with that same frame occurrence.
-/
def prepareAnchorPrograms (entry : ReciprocalReflection occurrences)
    {parameterDegree : Nat.Positive.RootDegree} (budget : Preparation.Budget entry.floor entry.ceiling parameterDegree)
    (inverse : {value : Canonical // value = entry.base⁻¹}) (lower : entry.floor ≤ normSq inverse.val)
    (fibre : Preparation.Budget.FibreAt budget inverse.val lower) :
    {anchors : DependentVector fun _ : Fin parameterDegree.value =>
      (anchor : CoherentNamed) × Provenance.Power.PowerIdentity anchor parameterDegree.value inverse.val //
        ∀ index, (anchors.get index).1 = (fibre.frame.owners index).value fibre.original.1} := by
  let programAt (index : Fin parameterDegree.value) :
      (anchor : CoherentNamed) × Provenance.Power.PowerIdentity anchor parameterDegree.value inverse.val :=
    let occurrence := fibre.frame.owners index
    let source := occurrence.2.approximation
    let raw := CoherentNamed.ofApproximation source
    let anchor := Power.Track.prepareRoot fibre.original.1 occurrence.2 source rfl raw rfl
    let powered := Power.Track.root_power_of_values fibre.original.1 occurrence.2 source rfl raw rfl
      anchor.val anchor.property
    have positive := Name.Coherent.Power.positivePower_equivalent_namedPower anchor.val (parameterDegree.value - 1)
    have degreeRead : parameterDegree.value - 1 + 1 = parameterDegree.value :=
      Nat.sub_add_cancel parameterDegree.positive
    ⟨anchor.val, (positive.transport rfl (congrArg (fun count : Nat =>
      (Name.Coherent.Power.namedPower anchor.val count).name) degreeRead)).symm.trans powered⟩
  let anchors := DependentVector.ofFn programAt
  refine ⟨anchors, ?_⟩
  intro index
  have read := congrArg (fun value : (anchor : CoherentNamed) ×
    Provenance.Power.PowerIdentity anchor parameterDegree.value inverse.val => value.1)
      (DependentVector.ofFn_get programAt index)
  have original : (programAt index).1 = (fibre.frame.owners index).value fibre.original.1 :=
    (Power.Track.prepareRoot fibre.original.1 (fibre.frame.owners index).2
      (fibre.frame.owners index).2.approximation rfl
      (CoherentNamed.ofApproximation (fibre.frame.owners index).2.approximation) rfl).property
  exact read.trans original

/-- Compare a saved anchor program with its same original, unprepared frame occurrence.

The comparison is the supplied fibre's retained preparation-row agreement.
The bank readback identifies the prepared side at the same index, without
selecting a new root or preparing another frame.
-/
def anchorProgram_original (entry : ReciprocalReflection occurrences)
    {parameterDegree : Nat.Positive.RootDegree} (budget : Preparation.Budget entry.floor entry.ceiling parameterDegree)
    (inverse : {value : Canonical // value = entry.base⁻¹}) (lower : entry.floor ≤ normSq inverse.val)
    (fibre : Preparation.Budget.FibreAt budget inverse.val lower)
    (anchors : {values : DependentVector fun _ : Fin parameterDegree.value =>
      (anchor : CoherentNamed) × Provenance.Power.PowerIdentity anchor parameterDegree.value inverse.val //
        ∀ position, (values.get position).1 = (fibre.frame.owners position).value fibre.original.1})
    (index : Fin parameterDegree.value) :
    NamedEquivalent ((fibre.original.2.val.owners index).value fibre.original.1).name
      (anchors.val.get index).1.name :=
  (fibre.original_equivalent index).transport rfl (congrArg CoherentNamed.name (anchors.property index)).symm

/-- Select the normalized suffix's first endpoint in the original anchor fibre.

The supplied localization, complete fibre and anchor bank are reused. The
anchor is the actual retained frame occurrence at the requested index, and
the quotient at the suffix's terminal endpoint is equivalent to one. The
resulting classification therefore recovers that same original index.
-/
def selectNormalizedUnitStart (entry : ReciprocalReflection occurrences)
    {parameterDegree : Nat.Positive.RootDegree} (budget : Preparation.Budget entry.floor entry.ceiling parameterDegree)
    (inverse : {value : Canonical // value = entry.base⁻¹}) {referenceTwo : 2 ≤ parameterDegree.value}
    (actual : Loop.Prepared parameterDegree referenceTwo) {terminalParameter : Canonical}
    (terminal : SourceOutputs actual terminalParameter) (suffix : SourceOutputs.ToEnd terminal)
    (label : Fin parameterDegree.value) (normalization : SourceOutputs.NormalizedToEnd terminal suffix label)
    (lower : entry.floor ≤ normSq inverse.val)
    (fibre : Preparation.Budget.FibreAt budget inverse.val lower)
    (input : {value : FTA.Squarefree.Input (Gaussian.rootPolynomial inverse.val parameterDegree) //
      value = Power.Isolation.isolationInput fibre.original.1 parameterDegree referenceTwo})
    (localized : Assignment.Preparation input.val) (index : Fin parameterDegree.value)
    (anchors : {values : DependentVector fun _ : Fin parameterDegree.value =>
      (anchor : CoherentNamed) × Provenance.Power.PowerIdentity anchor parameterDegree.value inverse.val //
        ∀ position, (values.get position).1 = (fibre.frame.owners position).value fibre.original.1}) :
    (anchor : {value : CoherentNamed // value = (fibre.frame.owners index).value fibre.original.1}) ×
      (product : {value : CoherentNamed // value = CoherentNamed.mul anchor.val normalization.first}) ×
        (sampler : {value : GeometricApproximation // value = GeometricApproximation.ofNamed product.val.name}) ×
          let canonical := Eq.mp (congrArg (fun value : FTA.Squarefree.Input
            (Gaussian.rootPolynomial inverse.val parameterDegree) =>
              Assignment.Preparation value) input.property) localized
          (_selected : canonical.RootSelection sampler.val) ×
            {selected : RootOwnerFrames.NameSelection
              (fun position => ((fibre.frame.owners position).value fibre.original.1).name)
              sampler.val.toApproximation.toNamed // selected.index = index} := by
  let anchorEntry := anchors.val.get index
  let anchor : {value : CoherentNamed // value = (fibre.frame.owners index).value fibre.original.1} :=
    ⟨anchorEntry.1, anchors.property index⟩
  let product := CoherentNamed.mul anchor.val normalization.first
  have same : NamedEquivalent product.name anchor.val.name :=
    (Congruence.coherentMul_respects anchor.val anchor.val normalization.first (CoherentNamed.Coherence.exact 1)
      (NamedEquivalent.refl _) normalization.first_unit).trans (Arithmetic.Mul.coherentMul_one_right anchor.val)
  have equation : Provenance.Power.PowerIdentity product parameterDegree.value inverse.val :=
    anchorEntry.2.transport same
  let sampler := GeometricApproximation.ofNamed product.name
  let sampledComparison := GeometricApproximation.ofNamed_equivalent_of_value product.name ⟨sampler, rfl⟩
  have sampled : Provenance.Power.PowerIdentity (CoherentNamed.ofApproximation sampler.toApproximation)
      parameterDegree.value inverse.val :=
    equation.transport sampledComparison
  let selected := fibre.selectPower referenceTwo input.val input.property localized sampler sampled
  have sameOwner : NamedEquivalent product.name ((fibre.frame.owners index).value fibre.original.1).name :=
    same.transport rfl (congrArg CoherentNamed.name anchor.property)
  have selectedIndex : selected.2.index = index :=
    fibre.frame.distinguish selected.2.index index
      (selected.2.equivalent.symm.trans (sampledComparison.trans sameOwner))
  exact ⟨anchor, ⟨product, rfl⟩, ⟨sampler, rfl⟩, selected.1, ⟨selected.2, selectedIndex⟩⟩

/-- Compare the selected source product with its actual original fibre occurrence.

The saved sampler comparison and frame classification identify the
prepared occurrence. The fibre's original preparation row then supplies
the comparison to the same index in the original frame; no selection or
root preparation is repeated.
-/
def UnitSourceSelection.original_equivalent (entry : ReciprocalReflection occurrences)
    {parameterDegree : Nat.Positive.RootDegree} (budget : Preparation.Budget entry.floor entry.ceiling parameterDegree)
    (inverse : {value : Canonical // value = entry.base⁻¹}) {referenceTwo : 2 ≤ parameterDegree.value}
    (actual : Loop.Prepared parameterDegree referenceTwo) {sourceParameter terminalParameter : Canonical}
    (source : SourceOutputs actual sourceParameter) (terminal : SourceOutputs actual terminalParameter)
    (suffix : SourceOutputs.ToEnd terminal) (label : Fin parameterDegree.value)
    (normalization : SourceOutputs.NormalizedToEnd terminal suffix label)
    (anchor : CoherentNamed) (normalized : {value : CoherentNamed // value = normalization.normalizedSource source})
    (input : {value : FTA.Squarefree.Input
      (Gaussian.rootPolynomial (inverse.val * sourceParameter) parameterDegree) //
      value = Power.Isolation.isolationInput (entry.unitSource_nonzero inverse actual source)
        parameterDegree referenceTwo})
    (localized : Assignment.Preparation input.val)
    (fibre : Preparation.Budget.FibreAt budget (inverse.val * sourceParameter)
      (entry.unitSource_bounds inverse actual source).1)
    (selected : entry.UnitSourceSelection budget inverse actual source terminal suffix label
      normalization anchor normalized input localized fibre) :
    NamedEquivalent selected.product.val.name
      ((fibre.original.2.val.owners selected.nameSelection.index).value fibre.original.1).name := by
  have sampled : NamedEquivalent selected.sampler.val.toApproximation.toNamed selected.product.val.name :=
    GeometricApproximation.ofNamed_equivalent_of_value selected.product.val.name selected.sampler
  exact sampled.symm.trans
    (selected.nameSelection.equivalent.trans (fibre.original_equivalent selected.nameSelection.index).symm)

/-- Select every original circuit label in one supplied target fibre and localization.

The same input, localization and complete prepared fibre are captured as
values before the bounded label callbacks. Each callback consumes its
own retained normalization, denominator comparison, anchor and source
program, preserving their original order and selected frame labels.
-/
def selectNormalizedUnitSources (entry : ReciprocalReflection occurrences)
    {parameterDegree : Nat.Positive.RootDegree} (budget : Preparation.Budget entry.floor entry.ceiling parameterDegree)
    (inverse : {value : Canonical // value = entry.base⁻¹}) {referenceTwo : 2 ≤ parameterDegree.value}
    (actual : Loop.Prepared parameterDegree referenceTwo) {sourceParameter terminalParameter : Canonical}
    (source : SourceOutputs actual sourceParameter) (terminal : SourceOutputs actual terminalParameter)
    (suffix : SourceOutputs.ToEnd terminal)
    (normalizations : DependentVector fun label : Fin parameterDegree.value =>
      SourceOutputs.NormalizedToEnd terminal suffix label)
    (denominatorUnits : DependentVector fun label : Fin parameterDegree.value =>
      Provenance.Power.PowerIdentity (normalizations.get label).denominator.1 parameterDegree.value 1)
    (anchors : DependentVector fun _ : Fin parameterDegree.value =>
      (anchor : CoherentNamed) × Provenance.Power.PowerIdentity anchor parameterDegree.value inverse.val)
    (normalized : DependentVector fun label : Fin parameterDegree.value =>
      {value : CoherentNamed // value = (normalizations.get label).normalizedSource source})
    (input : {value : FTA.Squarefree.Input
      (Gaussian.rootPolynomial (inverse.val * sourceParameter) parameterDegree) //
      value = Power.Isolation.isolationInput (entry.unitSource_nonzero inverse actual source)
        parameterDegree referenceTwo})
    (localized : Assignment.Preparation input.val)
    (fibre : Preparation.Budget.FibreAt budget (inverse.val * sourceParameter)
      (entry.unitSource_bounds inverse actual source).1) :
    DependentVector fun label : Fin parameterDegree.value =>
      entry.UnitSourceSelection budget inverse actual source terminal suffix label (normalizations.get label)
        (anchors.get label).1 (normalized.get label) input localized fibre :=
  DependentVector.ofFn fun label =>
    entry.selectNormalizedUnitSource budget inverse actual source terminal suffix label
      (normalizations.get label) (denominatorUnits.get label) (anchors.get label).1 (anchors.get label).2
      (normalized.get label) input localized fibre

/-- Prepare and select all anchored source labels using one retained target isolation.

The original source and its complete normalization, denominator and anchor
vectors are supplied values. The normalized source programs are built once
from the saved terminal bank. One target input and localization build the
same stored fibre before all label callbacks. The complete source and target
caches and ordered selections remain available to later edge construction.
-/
def prepareSelectedUnitSources (entry : ReciprocalReflection occurrences) {parameterDegree : Nat.Positive.RootDegree}
    (budget : Preparation.Budget entry.floor entry.ceiling parameterDegree)
    (inverse : {value : Canonical // value = entry.base⁻¹}) {referenceTwo : 2 ≤ parameterDegree.value}
    (actual : Loop.Prepared parameterDegree referenceTwo) {sourceParameter terminalParameter : Canonical}
    (source : SourceOutputs actual sourceParameter) (terminal : SourceOutputs actual terminalParameter)
    (suffix : SourceOutputs.ToEnd terminal)
    (normalizations : DependentVector fun label : Fin parameterDegree.value =>
      SourceOutputs.NormalizedToEnd terminal suffix label)
    (denominatorUnits : DependentVector fun label : Fin parameterDegree.value =>
      Provenance.Power.PowerIdentity (normalizations.get label).denominator.1 parameterDegree.value 1)
    (anchors : DependentVector fun _ : Fin parameterDegree.value =>
      (anchor : CoherentNamed) × Provenance.Power.PowerIdentity anchor parameterDegree.value inverse.val) :
    let parameter := inverse.val * sourceParameter
    let paid := entry.unitSource_bounds inverse actual source
    let nonzero := entry.unitSource_nonzero inverse actual source
    (normalized : DependentVector fun label : Fin parameterDegree.value =>
      {value : CoherentNamed // value = (normalizations.get label).normalizedSource source}) ×
      (input : {value : FTA.Squarefree.Input (Gaussian.rootPolynomial parameter parameterDegree) //
        value = Power.Isolation.isolationInput nonzero parameterDegree referenceTwo}) ×
        (localized : {value : Assignment.Preparation input.val //
          value = Assignment.Preparation.ofInput input.val}) ×
          (fibre : {value : Preparation.Budget.FibreAt budget parameter paid.1 //
            value = Preparation.Budget.FibreAt.ofLocalization budget parameter paid.1
              (paid.2.trans_eq budget.upper_eq.symm) nonzero referenceTwo input.val input.property localized.val}) ×
            DependentVector fun label : Fin parameterDegree.value =>
              entry.UnitSourceSelection budget inverse actual source terminal suffix label (normalizations.get label)
                (anchors.get label).1 (normalized.get label) input localized.val fibre.val := by
  let normalized := SourceOutputs.prepareNormalizedSources normalizations source
  let prepared := entry.prepareUnitSourceFibre budget inverse actual source
  let selected := entry.selectNormalizedUnitSources budget inverse actual source terminal suffix
    normalizations denominatorUnits anchors normalized prepared.1 prepared.2.1.val prepared.2.2.val
  exact ⟨normalized, prepared.1, prepared.2.1, prepared.2.2, selected⟩

/-- The original exterior side chooses the corresponding quarter before the reflected orientation is conjugated. -/
@[expose] def sourceQuarter : GridSide → UnitCircuitQuarter
  | .bottom => .first
  | .right => .second
  | .top => .third
  | .left => .fourth

/-- A side's fixed supporting coordinate persists along its original complete affine line. -/
private theorem frame_line (side : GridSide) {ambient : Box} {key : PreparedBoxBoundary.Edge}
    (same : side.FrameEdge ambient key) (time : Fraction.Rational) :
    side.OnLine ambient (Affine.line key.1 (key.2 - key.1) time) := by
  cases side with
  | bottom => exact (Affine.Segment.line_im_of_eq key.1 key.2 (same.1.trans same.2.symm) time).trans same.1
  | right => exact (Affine.Segment.line_re_of_eq key.1 key.2 (same.1.trans same.2.symm) time).trans same.1
  | top => exact (Affine.Segment.line_im_of_eq key.1 key.2 (same.1.trans same.2.symm) time).trans same.1
  | left => exact (Affine.Segment.line_re_of_eq key.1 key.2 (same.1.trans same.2.symm) time).trans same.1

/-- Every same cached native source point retains its actual original exterior supporting side.

The original row and child read the same occurrence cache. Its signed key
belongs to that row's original dyadic side, whose exterior witness fixes
both supporting coordinates before the original point program is read.
-/
theorem native_onLine (occurrences : saved.SourceOccurrences) (width : Nat)
    (width_eq : width = 2 ^ chosenDepth) (row : Fin saved.entries.length) (child : Fin width)
    (time : Fraction.Rational) :
    (saved.entries[row.val]'row.isLt).2.OnLine bank.ambient
      ((occurrences.get (saved.sourceIndex width width_eq row child)).point time) := by
  let source := saved.sourceIndex width width_eq row child
  let coarse := saved.entries[row.val]'row.isLt
  have same : occurrences.get source = saved.occurrenceAt width width_eq row child := occurrences.get_eq source
  have keyMember : (occurrences.get source).key ∈ coarse.2.edges chosenDepth coarse.1.box :=
    Eq.mpr (congrArg (fun value : exteriors.Occurrence =>
      value.key ∈ coarse.2.edges chosenDepth coarse.1.box) same) (saved.occurrenceAt_member width width_eq row child)
  have exterior := ((saved.mem_entries coarse).mp (List.getElem_mem row.isLt)).2
  have frame := coarse.2.edges_on_frame chosenDepth coarse.1.box_proper keyMember exterior
  exact Eq.mpr (congrArg (coarse.2.OnLine bank.ambient) ((occurrences.get source).point_eq time))
    (frame_line coarse.2 frame time)

/-- Normalizing an actual source on one original side gives its quarter's exact supporting projection.

The same retained base recomposes the original point. Its two scalar
coordinates, rather than a new inverse formula or normalization cache,
identify the rotated real projection with one.
-/
private theorem source_projection (entry : ReciprocalReflection occurrences) (side : GridSide)
    (value : Canonical) (onLine : side.OnLine bank.ambient value) :
    (Quarter.unitCircuitRotation (sourceQuarter side) * (value * entry.base⁻¹)).re = 1 := by
  have originalRestore : (value * entry.base⁻¹) * entry.base = value :=
    (Gaussian.Basic.mul_assoc value entry.base⁻¹ entry.base).trans
      ((congrArg (value * ·) (Gaussian.Basic.Canonical.inv_mul_cancel entry.base entry.base_nonzero)).trans
        (Gaussian.Basic.mul_one value))
  generalize normalizedRead : value * entry.base⁻¹ = normalized
  have restored : normalized * entry.base = value :=
    (congrArg (· * entry.base) normalizedRead).symm.trans originalRestore
  have realRead := congrArg Canonical.re restored
  have imagRead := congrArg Canonical.im restored
  have onSymmetric : side.OnLine (Box.symmetric bank.radius bank.radius_positive.le) value :=
    Eq.mp (congrArg (fun box : Box => side.OnLine box value) bank.ambient_eq) onLine
  rewrite [entry.base_symmetric] at realRead imagRead
  apply Fraction.mul_left_cancel_of_nonzero bank.radius_positive.ne'
  cases side with
  | bottom =>
      calc
        _ = -((normalized * (⟨-bank.radius, -bank.radius⟩ : Canonical)).im) := by
          simp only [-eq_self, -iff_self, sourceQuarter, Quarter.unitCircuitRotation,
            Gaussian.Basic.mul_re, Gaussian.Basic.mul_im]
          ring1
        _ = -value.im := congrArg Neg.neg imagRead
        _ = bank.radius * 1 := by change value.im = -bank.radius at onSymmetric; rewrite [onSymmetric]; ring1
  | right =>
      calc
        _ = (normalized * (⟨-bank.radius, -bank.radius⟩ : Canonical)).re := by
          simp only [-eq_self, -iff_self, sourceQuarter, Quarter.unitCircuitRotation, Gaussian.Basic.mul_re]
          ring1
        _ = value.re := realRead
        _ = bank.radius * 1 := by change value.re = bank.radius at onSymmetric; rewrite [onSymmetric]; ring1
  | top =>
      calc
        _ = (normalized * (⟨-bank.radius, -bank.radius⟩ : Canonical)).im := by
          simp only [-eq_self, -iff_self, sourceQuarter, Quarter.unitCircuitRotation,
            Gaussian.Basic.mul_re, Gaussian.Basic.mul_im]
          ring1
        _ = value.im := imagRead
        _ = bank.radius * 1 := by change value.im = bank.radius at onSymmetric; rewrite [onSymmetric]; ring1
  | left =>
      calc
        _ = -((normalized * (⟨-bank.radius, -bank.radius⟩ : Canonical)).re) := by
          simp only [-eq_self, -iff_self, sourceQuarter, Quarter.unitCircuitRotation, Gaussian.Basic.mul_re]
          ring1
        _ = -value.re := congrArg Neg.neg realRead
        _ = bank.radius * 1 := by change value.re = -bank.radius at onSymmetric; rewrite [onSymmetric]; ring1

/-- Conjugating both factors preserves the same real product projection. -/
private theorem conjugate_projection (first last : Canonical) :
    (Gaussian.Basic.conj first * Gaussian.Basic.conj last).re = (first * last).re :=
  (congrArg Canonical.re (Gaussian.Basic.conj_mul first last).symm).trans (rfl)

/-- The saved source and directed circuit chord supply one comparison-clock coefficient. -/
@[expose] def comparisonClockCoefficient (entry : ReciprocalReflection occurrences)
    (source : Fin saved.positions.length) (reciprocalScale : Fraction.Rational)
    (first finish : Canonical) : Fraction.Rational :=
  2 * (entry.spatialCoefficient source reciprocalScale +
    normSq (finish * entry.base⁻¹ - first * entry.base⁻¹) + 4 * entry.ceiling)

/-- Select a finite comparison depth from the saved source, chord and original budget.

The original reciprocal variation scale and both directed chord endpoints
determine one retained search. Its request is the existing budget bound.
-/
def prepareComparisonClocks (entry : ReciprocalReflection occurrences)
    (source : Fin saved.positions.length) (reciprocalScale : Fraction.Rational)
    (scaleRead : reciprocalScale = inverseSlope bank.ambient.normSqBound (bank.radius ^ 2) 1 *
      normSq ((occurrences.get source).key.2 - (occurrences.get source).key.1))
    (first finish : Canonical) {parameterDegree : Nat.Positive.RootDegree}
    (budget : Preparation.Budget entry.floor entry.ceiling parameterDegree) (initial : Nat) :
    Search.Selection (entry.comparisonClockCoefficient source reciprocalScale first finish) initial budget.bound := by
  have firstNonnegative := entry.spatialCoefficient_nonnegative source reciprocalScale scaleRead
  have secondNonnegative := Gaussian.Norm.Basic.normSq_nonneg (finish * entry.base⁻¹ - first * entry.base⁻¹)
  have ceilingNonnegative := Arithmetic.mul_nonneg_direct
    (Fraction.Cast.Order.natCast_pos_direct (n := 4) (by decide)).le entry.ceiling_spec.2.le
  have sumNonnegative : 0 ≤ entry.spatialCoefficient source reciprocalScale +
      normSq (finish * entry.base⁻¹ - first * entry.base⁻¹) + 4 * entry.ceiling :=
    (show (0 : Fraction.Rational) = 0 + 0 + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct firstNonnegative secondNonnegative)
        ceilingNonnegative)
  have coefficientNonnegative : 0 ≤ entry.comparisonClockCoefficient source reciprocalScale first finish :=
    Arithmetic.mul_nonneg_direct (Fraction.Cast.Order.natCast_pos_direct (n := 2) (by decide)).le sumNonnegative
  exact Search.Selection.build _ coefficientNonnegative initial budget.bound budget.bound_positive

/-- Select a chord subdivision that pays both the original move and inverse-coordinate radii.

The directed chord and the saved reciprocal anchor determine the exact
scaled displacement coefficient. The finite search starts at the supplied
depth and retains the same scalar budget used by the prepared fibres.
-/
def prepareChordCoordinateClocks (entry : ReciprocalReflection occurrences)
    {parameterDegree : Nat.Positive.RootDegree} (budget : Preparation.Budget entry.floor entry.ceiling parameterDegree)
    (inverse : {value : Canonical // value = entry.base⁻¹}) (first finish : Canonical) (initial : Nat) :
    Search.Selection (normSq (finish * inverse.val - first * inverse.val)) initial
      (min budget.bound (budget.coordinateRadius ^ 2)) :=
  Search.Selection.build _ (Gaussian.Norm.Basic.normSq_nonneg _) initial _
    (Basic.lt_min budget.bound_positive (Arithmetic.pow_pos_direct budget.coordinateRadius_positive 2))

/-- Each later dyadic chord edge pays both the move and inverse-coordinate bounds.

Both points lie in the same original subdivision edge. Its scalar
parameter gap and the exact affine displacement formula pay the saved
coordinate radius without preparing or replacing a fibre.
-/
theorem chord_coordinate_distance (entry : ReciprocalReflection occurrences)
    {parameterDegree : Nat.Positive.RootDegree} (budget : Preparation.Budget entry.floor entry.ceiling parameterDegree)
    (inverse : {value : Canonical // value = entry.base⁻¹}) (first finish : Canonical) {initial : Nat}
    (clocks : Search.Selection (normSq (finish * inverse.val - first * inverse.val)) initial
      (min budget.bound (budget.coordinateRadius ^ 2)))
    (depth : Nat) (later : clocks.stage ≤ depth) (edge : Subdivision.ParameterEdge)
    (member : edge ∈ Subdivision.dyadicEdges depth
      ⟨0, by constructor <;> decide⟩ ⟨1, by constructor <;> decide⟩)
    (time other : Subdivision.Endpoint)
    (timeInside : edge.left.parameter ≤ time.parameter ∧ time.parameter ≤ edge.right.parameter)
    (otherInside : edge.left.parameter ≤ other.parameter ∧ other.parameter ≤ edge.right.parameter) :
    normSq (Affine.line (first * inverse.val) (finish * inverse.val - first * inverse.val) time.parameter -
      Affine.line (first * inverse.val) (finish * inverse.val - first * inverse.val) other.parameter) <
        min budget.bound (budget.coordinateRadius ^ 2) := by
  exact (Subdivision.dyadicEdges_affine_distance_le depth (first * inverse.val)
    (finish * inverse.val - first * inverse.val) edge member time other timeInside otherInside).trans_lt
      (clocks.later_accurate later)

/-- The same chord payment supplies the retained source fibre's inverse-coordinate request.

The source is the actual first chord point and the target is the actual
second point. The coordinate bank's radius is its saved budget radius;
the resulting bound can be passed directly to its constant-move inverse
constructor together with the original frame move.
-/
theorem chord_coordinate_displacement (entry : ReciprocalReflection occurrences)
    {parameterDegree : Nat.Positive.RootDegree} (budget : Preparation.Budget entry.floor entry.ceiling parameterDegree)
    (inverse : {value : Canonical // value = entry.base⁻¹}) (first finish : Canonical) {initial : Nat}
    (clocks : Search.Selection (normSq (finish * inverse.val - first * inverse.val)) initial
      (min budget.bound (budget.coordinateRadius ^ 2)))
    (depth : Nat) (later : clocks.stage ≤ depth) (edge : Subdivision.ParameterEdge)
    (member : edge ∈ Subdivision.dyadicEdges depth
      ⟨0, by constructor <;> decide⟩ ⟨1, by constructor <;> decide⟩)
    (time other : Subdivision.Endpoint)
    (timeInside : edge.left.parameter ≤ time.parameter ∧ time.parameter ≤ edge.right.parameter)
    (otherInside : edge.left.parameter ≤ other.parameter ∧ other.parameter ≤ edge.right.parameter)
    {lower : entry.floor ≤ normSq
      (Affine.line (first * inverse.val) (finish * inverse.val - first * inverse.val) time.parameter)}
    (fibre : Preparation.Budget.FibreAt budget
      (Affine.line (first * inverse.val) (finish * inverse.val - first * inverse.val) time.parameter) lower)
    (coordinates : Preparation.Budget.FibreAt.Coordinates fibre) :
    normSq (Affine.line (first * inverse.val) (finish * inverse.val - first * inverse.val) other.parameter -
      Affine.line (first * inverse.val) (finish * inverse.val - first * inverse.val) time.parameter) ≤
        coordinates.radius ^ 2 := by
  have close := (entry.chord_coordinate_distance budget inverse first finish clocks depth later edge member
    time other timeInside otherInside).trans_le (Basic.min_le_right _ _)
  exact ((Gaussian.Norm.Bounds.normSq_sub_symm _ _).trans_le close.le).trans_eq
    (congrArg (fun value : Fraction.Rational => value ^ 2) coordinates.radius_eq.symm)

namespace RowPair

open ReciprocalChordSampling.HomotopyPayment

variable {entry : ReciprocalReflection occurrences} {source : Fin saved.positions.length}
  {parameterDegree : Nat.Positive.RootDegree}
  {budget : Preparation.Budget entry.floor entry.ceiling parameterDegree} {depth : Nat}
  {first : Column budget depth (fun mix => entry.point source 0 mix.parameter)}
  {last : Column budget depth (fun mix => entry.point source 1 mix.parameter)}
  {grid : FibreGrid budget depth (fun time mix => entry.point source time.parameter mix.parameter) first last}
  {moves : FibreGrid.Moves grid}

/-- The original native row compared with one directed circuit chord at the saved radicand scale.

The spatial clock reads both paths, and the mixing clock interpolates
between their original values using the saved reflection anchor.
-/
@[expose] def comparisonParameter (rows : RowPair entry source moves) (first finish : Canonical)
    (time mix : Subdivision.Endpoint) : Canonical :=
  Affine.line (rows.2.val.program time.parameter)
    (Affine.line first (finish - first) time.parameter * entry.base⁻¹ -
      rows.2.val.program time.parameter) mix.parameter

/-- Compare the original native row and circuit chord at their own retained parameter edges.

Both clock edges are supplied values. Each interpolates the same spatial
input independently, so equal endpoints keep that path stationary; the
original row, chord and reciprocal anchor remain unchanged. The supplied
inverse and chord direction are reused by every point query.
-/
@[expose] def comparisonParameterWithClocks (rows : RowPair entry source moves)
    (first inverse delta : Canonical)
    (nativeClock circuitClock : Subdivision.ParameterEdge) (time mix : Subdivision.Endpoint) : Canonical :=
  let native := nativeClock.interpolate time.parameter time.inside
  let circuit := circuitClock.interpolate time.parameter time.inside
  let nativeValue := rows.2.val.program native.parameter
  let circuitValue := Affine.line first delta circuit.parameter * inverse
  Affine.line nativeValue (circuitValue - nativeValue) mix.parameter

/-- The initial mixing endpoint reads the same native row at its selected clock. -/
theorem comparisonParameterWithClocks_zero (rows : RowPair entry source moves)
    (first inverse delta : Canonical)
    (nativeClock circuitClock : Subdivision.ParameterEdge) (time : Subdivision.Endpoint) :
    rows.comparisonParameterWithClocks first inverse delta nativeClock circuitClock time Subdivision.Endpoint.first =
      rows.2.val.program (nativeClock.interpolate time.parameter time.inside).parameter :=
  Affine.line_zero _ _

/-- The final mixing endpoint reads the same scaled circuit chord at its selected clock. -/
theorem comparisonParameterWithClocks_one (rows : RowPair entry source moves)
    (first inverse delta : Canonical)
    (nativeClock circuitClock : Subdivision.ParameterEdge) (time : Subdivision.Endpoint) :
    rows.comparisonParameterWithClocks first inverse delta nativeClock circuitClock time Subdivision.Endpoint.last =
      Affine.line first delta (circuitClock.interpolate time.parameter time.inside).parameter * inverse :=
  Affine.Segment.line_segment_one _ _

/-- A reversed suffix comparison clock reads its original forward chord at the complementary clock.

The actual suffix supplies both original chord endpoints and its reversed
occurrence. The two readings use the same retained inverse and the supplied
chord direction. The native clock is unchanged on the comparison's other row.
-/
theorem clockedSuffix_circuit_forward (rows : RowPair entry source moves)
    {referenceDegree : Nat.Positive.RootDegree} {referenceTwo : 2 ≤ referenceDegree.value}
    (actual : Loop.Prepared referenceDegree referenceTwo)
    (lower : SourceOutputs actual (Quarter.unitCircuitMultiplier .fourth)) (suffix : SourceOutputs.ToEnd lower)
    (index : Fin (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex lower.occurrence)).value
      suffix.chain.liftParameterVertices).length)
    (inverse delta : Canonical)
    (deltaRead : let edge := (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex lower.occurrence)).value
      suffix.chain.liftParameterVertices).get index.rev
      delta = edge.1 - edge.2)
    (nativeClock circuitClock : Subdivision.ParameterEdge) (time : Subdivision.Endpoint) :
    let edge := (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex lower.occurrence)).value
      suffix.chain.liftParameterVertices).get index.rev
    let reverseClock := (circuitClock.interpolate time.parameter time.inside).parameter
    rows.comparisonParameterWithClocks edge.2 inverse delta nativeClock circuitClock time Subdivision.Endpoint.last =
      Affine.line edge.1 (edge.2 - edge.1) (1 - reverseClock) * inverse := by
  let edge := (Polygon.Chain.edges
    (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex lower.occurrence)).value
    suffix.chain.liftParameterVertices).get index.rev
  let reverseClock := (circuitClock.interpolate time.parameter time.inside).parameter
  have direction := congrArg (fun value => Affine.line edge.2 value reverseClock) deltaRead
  exact Eq.trans (rows.comparisonParameterWithClocks_one edge.2 inverse delta nativeClock circuitClock time)
    (congrArg (fun point : Canonical => point * inverse)
      (Eq.trans direction (Affine.line_reverse edge.1 edge.2 reverseClock)))

/-- The two original unit edges recover the unmodified diagonal comparison.

Each interpolated unit edge has the same scalar value as the supplied
spatial clock. The supplied inverse and direction retain their original
scalar readbacks, and the original diagonal construction is unchanged.
-/
theorem comparisonParameterWithClocks_unit (rows : RowPair entry source moves) (first finish inverse delta : Canonical)
    (inverseRead : inverse = entry.base⁻¹) (deltaRead : delta = finish - first)
    (time mix : Subdivision.Endpoint) :
    let unit : Subdivision.ParameterEdge := ⟨Subdivision.Endpoint.first, Subdivision.Endpoint.last⟩
    rows.comparisonParameterWithClocks first inverse delta unit unit time mix =
      rows.comparisonParameter first finish time mix := by
  cases inverseRead
  cases deltaRead
  let unit : Subdivision.ParameterEdge := ⟨Subdivision.Endpoint.first, Subdivision.Endpoint.last⟩
  have read : (unit.interpolate time.parameter time.inside).parameter = time.parameter := by
    rw [Subdivision.ParameterEdge.interpolate_parameter]
    change (1 - time.parameter) * 0 + time.parameter * 1 = time.parameter
    ring1
  change Affine.line (rows.2.val.program (unit.interpolate time.parameter time.inside).parameter)
      (Affine.line first (finish - first) (unit.interpolate time.parameter time.inside).parameter * entry.base⁻¹ -
        rows.2.val.program (unit.interpolate time.parameter time.inside).parameter) mix.parameter =
    rows.comparisonParameter first finish time mix
  rewrite [read]
  rfl

/-- The initial comparison clock is the same retained native-row point. -/
theorem comparisonParameter_zero (rows : RowPair entry source moves) (first finish : Canonical)
    (time : Subdivision.Endpoint) :
    rows.comparisonParameter first finish time ⟨0, by constructor <;> decide⟩ =
      rows.2.val.program time.parameter :=
  Affine.line_zero _ _

/-- The final comparison clock is the same directed circuit point at the saved radicand scale. -/
theorem comparisonParameter_one (rows : RowPair entry source moves) (first finish : Canonical)
    (time : Subdivision.Endpoint) :
    rows.comparisonParameter first finish time ⟨1, by constructor <;> decide⟩ =
      Affine.line first (finish - first) time.parameter * entry.base⁻¹ :=
  Affine.Segment.line_segment_one _ _

/-- The final comparison row uses the same supplied reciprocal-anchor value on its directed chord. -/
theorem comparisonParameter_one_cached (rows : RowPair entry source moves)
    (inverse : {value : Canonical // value = entry.base⁻¹}) (first finish : Canonical)
    (time : Subdivision.Endpoint) :
    rows.comparisonParameter first finish time ⟨1, by constructor <;> decide⟩ =
      Affine.line (first * inverse.val) (finish * inverse.val - first * inverse.val) time.parameter := by
  exact (rows.comparisonParameter_one first finish time).trans
    ((congrArg (fun value : Canonical => Affine.line first (finish - first) time.parameter * value)
      inverse.property.symm).trans (Affine.Segment.line_mul_right first finish inverse.val time.parameter).symm)

/-- The original target row's first fibre, retaining its saved point and complete fibre data. -/
def targetFirstFibre (rows : RowPair entry source moves) : PointFibre budget (rows.2.val.program 0) :=
  PointFibre.ofFibre budget _ (rows.2.val.parameter_lower 0 (by constructor <;> decide)) (rows.2.val.nodes.get 0)

/-- The first target-row fibre has the complete original first-column data. -/
theorem targetFirstFibre_data (rows : RowPair entry source moves) :
    rows.targetFirstFibre.data = (first moves.original.word moves.original.word.last).data :=
  rows.2.property.1

/-- The original target row's final fibre, transported along its own unit-endpoint readback.

The whole retained final fibre is reused. Only the displayed point index
changes from the original trace endpoint to its proved value one.
-/
def targetLastFibre (rows : RowPair entry source moves) : PointFibre budget (rows.2.val.program 1) := by
  let row := rows.2.val
  let original := PointFibre.ofFibre budget (row.program row.actual.endpoint.parameter)
    (row.parameter_lower row.actual.endpoint.parameter row.actual.endpoint.inside) row.actual.lastFibre
  have same : row.program row.actual.endpoint.parameter = row.program 1 :=
    congrArg row.program (congrArg Subdivision.Endpoint.parameter row.endpoint_one)
  exact Eq.mp (congrArg (PointFibre budget) same) original

/-- The final target-row fibre has the complete original final-column data. -/
theorem targetLastFibre_data (rows : RowPair entry source moves) :
    rows.targetLastFibre.data = (last moves.original.word moves.original.word.last).data := by
  have transport {a b : Canonical} (same : a = b) (value : PointFibre budget a) :
      (Eq.mp (congrArg (PointFibre budget) same) value).data = value.data := by
    cases same
    rfl
  have same : rows.2.val.program rows.2.val.actual.endpoint.parameter = rows.2.val.program 1 :=
    congrArg rows.2.val.program (congrArg Subdivision.Endpoint.parameter rows.2.val.endpoint_one)
  exact (transport same _).trans rows.2.property.2

/-- The first native target-row point is the same retained reciprocal anchor. -/
theorem targetFirst_anchor (rows : RowPair entry source moves) (sourceFirst : source = occurrences.firstSource) :
    rows.2.val.program 0 = entry.base⁻¹ :=
  ((rows.2.val.program_eq 0).trans (entry.target source 0).symm).trans
    ((congrArg (fun original => entry.point original 0 1) sourceFirst).trans (entry.base_fixed 1))

/-- The first reversed suffix comparison stays at the actual original anchor along its first column.

The reversed suffix starts at the separately retained terminal one, and
the native row starts at the same saved reciprocal base point. Both
equalities preserve the original source and edge occurrences.
-/
theorem firstSuffix_anchor_parameter (rows : RowPair entry source moves)
    (sourceFirst : source = occurrences.firstSource)
    {referenceDegree : Nat.Positive.RootDegree} {referenceTwo : 2 ≤ referenceDegree.value}
    (actual : Loop.Prepared referenceDegree referenceTwo) {parameter : Canonical}
    (outputs : SourceOutputs actual parameter) (suffix : SourceOutputs.ToEnd outputs)
    (index : Fin (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex outputs.occurrence)).value
      suffix.chain.liftParameterVertices).length) (firstIndex : index.val = 0) (mix : Subdivision.Endpoint) :
    let edge := (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex outputs.occurrence)).value
      suffix.chain.liftParameterVertices).get index.rev
    rows.comparisonParameter edge.2 edge.1 ⟨0, by constructor <;> decide⟩ mix = rows.2.val.program 0 := by
  let edge := (Polygon.Chain.edges
    (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex outputs.occurrence)).value
    suffix.chain.liftParameterVertices).get index.rev
  have edgeRead : edge.2 = 1 := outputs.toEnd_reversed_first_parameter suffix index firstIndex
  have pointRead : Affine.line edge.2 (edge.1 - edge.2) 0 * entry.base⁻¹ = rows.2.val.program 0 :=
    (congrArg (· * entry.base⁻¹) (Affine.Segment.line_segment_zero edge.2 edge.1)).trans
      ((congrArg (· * entry.base⁻¹) edgeRead).trans
        ((Gaussian.Basic.one_mul entry.base⁻¹).trans (rows.targetFirst_anchor sourceFirst).symm))
  exact (congrArg (fun finish : Canonical =>
    Affine.line (rows.2.val.program 0) (finish - rows.2.val.program 0) mix.parameter) pointRead).trans
      (Affine.Segment.line_self (rows.2.val.program 0) mix.parameter)

/-- Reuse the original complete anchor fibre throughout the first reversed suffix comparison column.

The fixed column reads the already owned target-row fibre at every clock;
no endpoint frame or intermediate fibre is prepared again.
-/
def firstSuffixAnchorColumn (rows : RowPair entry source moves)
    (sourceFirst : source = occurrences.firstSource)
    (anchor : {value : PointFibre budget (rows.2.val.program 0) // value = rows.targetFirstFibre})
    {referenceDegree : Nat.Positive.RootDegree} {referenceTwo : 2 ≤ referenceDegree.value}
    (actual : Loop.Prepared referenceDegree referenceTwo) {parameter : Canonical}
    (outputs : SourceOutputs actual parameter) (suffix : SourceOutputs.ToEnd outputs)
    (index : Fin (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex outputs.occurrence)).value
      suffix.chain.liftParameterVertices).length) (firstIndex : index.val = 0) {comparisonDepth : Nat} :
    let edge := (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex outputs.occurrence)).value
      suffix.chain.liftParameterVertices).get index.rev
    Column budget comparisonDepth (fun mix => rows.comparisonParameter edge.2 edge.1
      ⟨0, by constructor <;> decide⟩ mix) :=
  Column.constant _ anchor.val
    (fun mix => rows.firstSuffix_anchor_parameter sourceFirst actual outputs suffix index firstIndex mix)

/-- Every clock of the anchored suffix column retains the same complete original fibre. -/
theorem firstSuffixAnchorColumn_data (rows : RowPair entry source moves)
    (sourceFirst : source = occurrences.firstSource)
    (anchor : {value : PointFibre budget (rows.2.val.program 0) // value = rows.targetFirstFibre})
    {referenceDegree : Nat.Positive.RootDegree} {referenceTwo : 2 ≤ referenceDegree.value}
    (actual : Loop.Prepared referenceDegree referenceTwo) {parameter : Canonical}
    (outputs : SourceOutputs actual parameter) (suffix : SourceOutputs.ToEnd outputs)
    (index : Fin (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex outputs.occurrence)).value
      suffix.chain.liftParameterVertices).length) (firstIndex : index.val = 0)
    {comparisonDepth : Nat} (word : ClockWord comparisonDepth) (mix : Fin word.val.length) :
    HEq (rows.firstSuffixAnchorColumn sourceFirst anchor actual outputs suffix index firstIndex word mix)
      rows.targetFirstFibre :=
  (Column.constant_data _ anchor.val
    (fun clock => rows.firstSuffix_anchor_parameter sourceFirst actual outputs suffix index firstIndex clock)
      word mix).trans (heq_of_eq anchor.property)

/-- The first reversed suffix's retained anchor column has stationary matching.

The supplied directed moves use the original constant column and its complete
target-row fibre. The ordered action is the identity at every root label;
no physical-sheet identity or matching to a different path is assumed.
-/
theorem firstSuffixAnchorColumn_matching (rows : RowPair entry source moves)
    (sourceFirst : source = occurrences.firstSource)
    (anchor : {value : PointFibre budget (rows.2.val.program 0) // value = rows.targetFirstFibre})
    {referenceDegree : Nat.Positive.RootDegree} {referenceTwo : 2 ≤ referenceDegree.value}
    (actual : Loop.Prepared referenceDegree referenceTwo) {parameter : Canonical}
    (outputs : SourceOutputs actual parameter) (suffix : SourceOutputs.ToEnd outputs)
    (index : Fin (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex outputs.occurrence)).value
      suffix.chain.liftParameterVertices).length) (firstIndex : index.val = 0)
    {comparisonDepth : Nat} (word : ClockWord comparisonDepth) (parts : FibreGrid.ClockEdges comparisonDepth)
    (columnMoves : FibreGrid.ColumnMoves word parts _
      (rows.firstSuffixAnchorColumn sourceFirst anchor actual outputs suffix index firstIndex))
    (label : Fin parameterDegree.value) :
    (FibreGrid.ColumnMoves.matching word parts columnMoves).forward label = label :=
  FibreGrid.ColumnMoves.stationary word parts _ _ columnMoves (rows.2.val.program 0) rows.targetFirstFibre
    (rows.firstSuffix_anchor_parameter sourceFirst actual outputs suffix index firstIndex)
    (rows.firstSuffixAnchorColumn_data sourceFirst anchor actual outputs suffix index firstIndex word) label

/-- The retained bottom-right target row ends at its same original reciprocal point. -/
theorem targetLast_bottomRight (rows : RowPair entry source moves) (row : saved.BottomRightRow)
    (width : Nat) (width_eq : width = 2 ^ chosenDepth) (sourceRead : source = row.source width width_eq) :
    rows.2.val.program 1 = ((occurrences.get (row.source width width_eq)).point 1)⁻¹ :=
  ((rows.2.val.program_eq 1).trans (entry.target source 1).symm).trans
    ((congrArg (fun original => entry.point original 1 1) sourceRead).trans
      (entry.bottomRight_fixed row width width_eq 1))

/-- The final reversed suffix comparison stays at the same actual bottom-right row point.

The last reversed edge ends at its original fourth-quarter source, whose
scaled reciprocal is the native bottom-right endpoint. The native row
and both circuit endpoints therefore share one fixed comparison column.
-/
theorem lastSuffix_bottomRight_parameter (rows : RowPair entry source moves) (row : saved.BottomRightRow)
    (width : Nat) (width_eq : width = 2 ^ chosenDepth) (sourceRead : source = row.source width width_eq)
    {referenceDegree : Nat.Positive.RootDegree} {referenceTwo : 2 ≤ referenceDegree.value}
    (actual : Loop.Prepared referenceDegree referenceTwo)
    (lower : SourceOutputs actual (Quarter.unitCircuitMultiplier .fourth)) (suffix : SourceOutputs.ToEnd lower)
    (index : Fin (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex lower.occurrence)).value
      suffix.chain.liftParameterVertices).length)
    (lastIndex : index.val + 1 = (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex lower.occurrence)).value
      suffix.chain.liftParameterVertices).length) (mix : Subdivision.Endpoint) :
    let edge := (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex lower.occurrence)).value
      suffix.chain.liftParameterVertices).get index.rev
    rows.comparisonParameter edge.2 edge.1 ⟨1, by constructor <;> decide⟩ mix = rows.2.val.program 1 := by
  let edge := (Polygon.Chain.edges
    (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex lower.occurrence)).value
    suffix.chain.liftParameterVertices).get index.rev
  have edgeRead : edge.1 = Quarter.unitCircuitMultiplier .fourth :=
    lower.toEnd_reversed_last_parameter suffix index lastIndex
  have pointRead : Affine.line edge.2 (edge.1 - edge.2) 1 * entry.base⁻¹ = rows.2.val.program 1 :=
    (congrArg (· * entry.base⁻¹) (Affine.Segment.line_segment_one edge.2 edge.1)).trans
      ((congrArg (· * entry.base⁻¹) edgeRead).trans
        ((Gaussian.Basic.mul_comm _ _).trans
          ((entry.bottomRight_reciprocal row width width_eq).trans
            (rows.targetLast_bottomRight row width width_eq sourceRead).symm)))
  exact (congrArg (fun finish : Canonical =>
    Affine.line (rows.2.val.program 1) (finish - rows.2.val.program 1) mix.parameter) pointRead).trans
      (Affine.Segment.line_self (rows.2.val.program 1) mix.parameter)

/-- Reuse the original complete bottom-right fibre throughout the final suffix comparison column.

The supplied value is the same retained target-row fibre. Every mixing
clock reads that value without preparing a replacement frame or fibre.
-/
def lastSuffixBottomRightColumn (rows : RowPair entry source moves) (row : saved.BottomRightRow)
    (width : Nat) (width_eq : width = 2 ^ chosenDepth) (sourceRead : source = row.source width width_eq)
    (corner : {value : PointFibre budget (rows.2.val.program 1) // value = rows.targetLastFibre})
    {referenceDegree : Nat.Positive.RootDegree} {referenceTwo : 2 ≤ referenceDegree.value}
    (actual : Loop.Prepared referenceDegree referenceTwo)
    (lower : SourceOutputs actual (Quarter.unitCircuitMultiplier .fourth)) (suffix : SourceOutputs.ToEnd lower)
    (index : Fin (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex lower.occurrence)).value
      suffix.chain.liftParameterVertices).length)
    (lastIndex : index.val + 1 = (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex lower.occurrence)).value
      suffix.chain.liftParameterVertices).length) {comparisonDepth : Nat} :
    let edge := (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex lower.occurrence)).value
      suffix.chain.liftParameterVertices).get index.rev
    Column budget comparisonDepth (fun mix => rows.comparisonParameter edge.2 edge.1
      ⟨1, by constructor <;> decide⟩ mix) :=
  Column.constant _ corner.val
    (fun mix => rows.lastSuffix_bottomRight_parameter row width width_eq sourceRead actual lower suffix
      index lastIndex mix)

/-- Every clock of the fixed bottom-right column retains the complete original target-row fibre. -/
theorem lastSuffixBottomRightColumn_data (rows : RowPair entry source moves) (row : saved.BottomRightRow)
    (width : Nat) (width_eq : width = 2 ^ chosenDepth) (sourceRead : source = row.source width width_eq)
    (corner : {value : PointFibre budget (rows.2.val.program 1) // value = rows.targetLastFibre})
    {referenceDegree : Nat.Positive.RootDegree} {referenceTwo : 2 ≤ referenceDegree.value}
    (actual : Loop.Prepared referenceDegree referenceTwo)
    (lower : SourceOutputs actual (Quarter.unitCircuitMultiplier .fourth)) (suffix : SourceOutputs.ToEnd lower)
    (index : Fin (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex lower.occurrence)).value
      suffix.chain.liftParameterVertices).length)
    (lastIndex : index.val + 1 = (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex lower.occurrence)).value
      suffix.chain.liftParameterVertices).length) {comparisonDepth : Nat}
    (word : ClockWord comparisonDepth) (mix : Fin word.val.length) :
    HEq (rows.lastSuffixBottomRightColumn row width width_eq sourceRead corner actual lower suffix index lastIndex
      word mix) rows.targetLastFibre :=
  (Column.constant_data _ corner.val
    (fun clock => rows.lastSuffix_bottomRight_parameter row width width_eq sourceRead actual lower suffix
      index lastIndex clock) word mix).trans (heq_of_eq corner.property)

/-- The last reversed suffix's retained bottom-right column has stationary matching.

The supplied directed moves use the original constant corner column and its
complete target-row fibre. Their ordered action preserves every root label,
without identifying that label with a physical sheet.
-/
theorem lastSuffixBottomRightColumn_matching (rows : RowPair entry source moves) (row : saved.BottomRightRow)
    (width : Nat) (width_eq : width = 2 ^ chosenDepth) (sourceRead : source = row.source width width_eq)
    (corner : {value : PointFibre budget (rows.2.val.program 1) // value = rows.targetLastFibre})
    {referenceDegree : Nat.Positive.RootDegree} {referenceTwo : 2 ≤ referenceDegree.value}
    (actual : Loop.Prepared referenceDegree referenceTwo)
    (lower : SourceOutputs actual (Quarter.unitCircuitMultiplier .fourth)) (suffix : SourceOutputs.ToEnd lower)
    (index : Fin (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex lower.occurrence)).value
      suffix.chain.liftParameterVertices).length)
    (lastIndex : index.val + 1 = (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex lower.occurrence)).value
      suffix.chain.liftParameterVertices).length)
    {comparisonDepth : Nat} (word : ClockWord comparisonDepth) (parts : FibreGrid.ClockEdges comparisonDepth)
    (columnMoves : FibreGrid.ColumnMoves word parts _
      (rows.lastSuffixBottomRightColumn row width width_eq sourceRead corner actual lower suffix index lastIndex))
    (label : Fin parameterDegree.value) :
    (FibreGrid.ColumnMoves.matching word parts columnMoves).forward label = label :=
  FibreGrid.ColumnMoves.stationary word parts _ _ columnMoves (rows.2.val.program 1) rows.targetLastFibre
    (rows.lastSuffix_bottomRight_parameter row width width_eq sourceRead actual lower suffix index lastIndex)
    (rows.lastSuffixBottomRightColumn_data row width width_eq sourceRead corner actual lower suffix index lastIndex
      word)
    label

/-- The same cached reflected row has its original clockwise quarter's exact supporting projection.

The supplied native ownership identity preserves the actual row and child
index. The row's retained program is read once through its pointwise law;
no frame, fibre, Move, trace or scalar program is prepared again.
-/
theorem target_native_projection (rows : RowPair entry source moves) (width : Nat)
    (width_eq : width = 2 ^ chosenDepth) (row : Fin saved.entries.length) (child : Fin width)
    (sourceRead : source = saved.sourceIndex width width_eq row child) (time : Fraction.Rational) :
    (Gaussian.Basic.conj (Quarter.unitCircuitRotation (sourceQuarter (saved.entries[row.val]'row.isLt).2)) *
      (rows.2.val.program time * entry.base)).re = 1 := by
  have same := source_projection entry (saved.entries[row.val]'row.isLt).2
    ((occurrences.get (saved.sourceIndex width width_eq row child)).point time)
    (native_onLine occurrences width width_eq row child time)
  have pointRead := congrArg (fun source : Fin saved.positions.length =>
    (occurrences.get source).point time * entry.base⁻¹) sourceRead
  exact (congrArg (fun point : Canonical =>
    (Gaussian.Basic.conj (Quarter.unitCircuitRotation (sourceQuarter (saved.entries[row.val]'row.isLt).2)) * point).re)
      (rows.target_normalized time)).trans
    ((conjugate_projection _ _).trans ((congrArg (fun point : Canonical =>
      (Quarter.unitCircuitRotation (sourceQuarter (saved.entries[row.val]'row.isLt).2) * point).re)
        pointRead).trans same))

/-- The same cached reflected row and retained circuit quarter have a common positive comparison floor.

The circuit source is read at its original bounded position, including
stationary corner copies in the original closed quarter range. Conjugate
orientation and the same native row/child ownership remain explicit. The
bound does not select common path clocks or identify root continuation.
-/
theorem target_native_circuit_lower (rows : RowPair entry source moves) (width : Nat)
    (width_eq : width = 2 ^ chosenDepth) (row : Fin saved.entries.length) (child : Fin width)
    (sourceRead : source = saved.sourceIndex width width_eq row child)
    {referenceDegree : Nat.Positive.RootDegree} {referenceTwo : 2 ≤ referenceDegree.value}
    (actual : Loop.Prepared referenceDegree referenceTwo)
    (position : Fin actual.frames.chain.val.sourceVertices.length)
    (inside : let quarter := sourceQuarter (saved.entries[row.val]'row.isLt).2
      let n := Subdivision.unitCircuitStepCount referenceDegree referenceTwo
      (match quarter with
      | .first => 0
      | .second => n
      | .third => 2 * n + 1
      | .fourth => 3 * n + 2) ≤ position.val ∧
      position.val ≤ (match quarter with
      | .first => n + 1
      | .second => 2 * n + 2
      | .third => 3 * n + 3
      | .fourth => 4 * n + 3))
    (time : Fraction.Rational) {mix : Fraction.Rational} (unit : 0 ≤ mix ∧ mix ≤ 1) :
    (1 / 2 : Fraction.Rational) ≤ normSq (Affine.line (rows.2.val.program time * entry.base)
      (Gaussian.Basic.conj (actual.frames.chain.val.sourceVertices.get position).value -
        rows.2.val.program time * entry.base) mix) := by
  let quarter := sourceQuarter (saved.entries[row.val]'row.isLt).2
  let rotation := Gaussian.Basic.conj (Quarter.unitCircuitRotation quarter)
  let native := rows.2.val.program time * entry.base
  let circuit := Gaussian.Basic.conj (actual.frames.chain.val.sourceVertices.get position).value
  have nativeProjection := rows.target_native_projection width width_eq row child sourceRead time
  have nativeBound : (1 : Fraction.Rational) ≤ (rotation * native).re :=
    Eq.mpr (congrArg (fun value : Fraction.Rational => 1 ≤ value) nativeProjection)
      (Fraction.Order.Basic.le_refl _)
  have circuitBound : (1 : Fraction.Rational) ≤ (rotation * circuit).re :=
    (actual.frames.chain_source_rotation_bound quarter position inside).trans_eq
      (conjugate_projection _ _).symm
  have rotationNorm : normSq rotation = 2 :=
    (Gaussian.Norm.Basic.normSq_conj _).trans (Quarter.unitCircuitRotation_normSq quarter)
  have original := Affine.Segment.normSq_line_lower_of_rotated_real rotation native circuit
    (Gaussian.Basic.Canonical.conj_ne_zero (Quarter.unitCircuitRotation_ne_zero quarter))
    (by decide : (0 : Fraction.Rational) ≤ 1) nativeBound circuitBound unit
  rewrite [rotationNorm] at original
  exact original

open Purelib.RootIsolation.Power.Unit.Chain.Basic (UnitChain)

/-- A saved native row and a same-quarter circuit reading share a positive comparison floor. -/
private theorem target_native_quarter_lower (rows : RowPair entry source moves) (width : Nat)
    (width_eq : width = 2 ^ chosenDepth) (row : Fin saved.entries.length) (child : Fin width)
    (sourceRead : source = saved.sourceIndex width width_eq row child) (quarter : UnitCircuitQuarter)
    (rotationRead : Gaussian.Basic.conj (Quarter.unitCircuitRotation
      (sourceQuarter (saved.entries[row.val]'row.isLt).2)) = Quarter.unitCircuitRotation quarter)
    (circuit : Canonical) (circuitBound : (1 : Fraction.Rational) ≤
      (Quarter.unitCircuitRotation quarter * circuit).re) (time : Fraction.Rational)
    {mix : Fraction.Rational} (mixUnit : 0 ≤ mix ∧ mix ≤ 1) :
    (1 / 2 : Fraction.Rational) ≤ normSq (Affine.line (rows.2.val.program time * entry.base)
      (circuit - rows.2.val.program time * entry.base) mix) := by
  let native := rows.2.val.program time * entry.base
  have nativeProjection := rows.target_native_projection width width_eq row child sourceRead time
  rewrite [rotationRead] at nativeProjection
  have nativeBound : (1 : Fraction.Rational) ≤ (Quarter.unitCircuitRotation quarter * native).re :=
    Eq.mpr (congrArg (fun value : Fraction.Rational => 1 ≤ value) nativeProjection)
      (Fraction.Order.Basic.le_refl _)
  have original := Affine.Segment.normSq_line_lower_of_rotated_real
    (Quarter.unitCircuitRotation quarter) native circuit (Quarter.unitCircuitRotation_ne_zero quarter)
    (by decide : (0 : Fraction.Rational) ≤ 1) nativeBound circuitBound mixUnit
  rewrite [Quarter.unitCircuitRotation_normSq] at original
  exact original

/-- The saved native right row stays apart from the reversed midpoint-to-lower circuit chord.

The chord uses the original interval and its bounded reversed edge index.
Both clocks retain the same source and endpoint occurrences; no root-frame
or continuation identification is asserted.
-/
theorem target_native_reversed_right_chord_lower (rows : RowPair entry source moves) (width : Nat)
    (width_eq : width = 2 ^ chosenDepth) (row : Fin saved.entries.length) (child : Fin width)
    (sourceRead : source = saved.sourceIndex width width_eq row child)
    (right : (saved.entries[row.val]'row.isLt).2 = .right)
    {referenceDegree : Nat.Positive.RootDegree} {referenceTwo : 2 ≤ referenceDegree.value}
    (actual : Loop.Prepared referenceDegree referenceTwo)
    (middle : SourceOutputs actual (Quarter.unitCircuitMultiplier .third))
    (lower : SourceOutputs actual (Quarter.unitCircuitMultiplier .fourth))
    (ordered : middle.occurrence.val ≤ lower.occurrence.val)
    (interval : UnitChain.EdgeEntries.Interval actual.frames.chain.val actual.frames.chainEntries actual.frames.last
      actual.path.1.edges (actual.frames.chainIndex middle.occurrence)
        (actual.frames.chainIndex lower.occurrence) ordered)
    (index : Fin (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex middle.occurrence)).value
      interval.chain.liftParameterVertices).length)
    (time : Fraction.Rational) {circuitTime mix : Fraction.Rational}
    (circuitUnit : 0 ≤ circuitTime ∧ circuitTime ≤ 1) (mixUnit : 0 ≤ mix ∧ mix ≤ 1) :
    let edge := (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex middle.occurrence)).value
      interval.chain.liftParameterVertices).get index.rev
    (1 / 2 : Fraction.Rational) ≤ normSq (Affine.line (rows.2.val.program time * entry.base)
      (Affine.line edge.2 (edge.1 - edge.2) circuitTime - rows.2.val.program time * entry.base) mix) := by
  let edge := (Polygon.Chain.edges
    (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex middle.occurrence)).value
    interval.chain.liftParameterVertices).get index.rev
  have rotationRead : Gaussian.Basic.conj (Quarter.unitCircuitRotation
      (sourceQuarter (saved.entries[row.val]'row.isLt).2)) = Quarter.unitCircuitRotation .third := by
    rewrite [right]
    decide
  exact target_native_quarter_lower rows width width_eq row child sourceRead .third rotationRead
    (Affine.line edge.2 (edge.1 - edge.2) circuitTime)
    (middle.midpoint_lower_reversed_chord_bound lower ordered interval index circuitUnit) time mixUnit

/-- The saved native top row stays apart from the reversed upper-to-midpoint circuit chord.

The chord uses the original interval and its bounded reversed edge index.
Both clocks retain the same source and endpoint occurrences; no root-frame
or continuation identification is asserted.
-/
theorem target_native_reversed_top_chord_lower (rows : RowPair entry source moves) (width : Nat)
    (width_eq : width = 2 ^ chosenDepth) (row : Fin saved.entries.length) (child : Fin width)
    (sourceRead : source = saved.sourceIndex width width_eq row child)
    (top : (saved.entries[row.val]'row.isLt).2 = .top)
    {referenceDegree : Nat.Positive.RootDegree} {referenceTwo : 2 ≤ referenceDegree.value}
    (actual : Loop.Prepared referenceDegree referenceTwo)
    (upper : SourceOutputs actual (Quarter.unitCircuitMultiplier .second))
    (middle : SourceOutputs actual (Quarter.unitCircuitMultiplier .third))
    (ordered : upper.occurrence.val ≤ middle.occurrence.val)
    (interval : UnitChain.EdgeEntries.Interval actual.frames.chain.val actual.frames.chainEntries actual.frames.last
      actual.path.1.edges (actual.frames.chainIndex upper.occurrence)
        (actual.frames.chainIndex middle.occurrence) ordered)
    (index : Fin (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex upper.occurrence)).value
      interval.chain.liftParameterVertices).length)
    (time : Fraction.Rational) {circuitTime mix : Fraction.Rational}
    (circuitUnit : 0 ≤ circuitTime ∧ circuitTime ≤ 1) (mixUnit : 0 ≤ mix ∧ mix ≤ 1) :
    let edge := (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex upper.occurrence)).value
      interval.chain.liftParameterVertices).get index.rev
    (1 / 2 : Fraction.Rational) ≤ normSq (Affine.line (rows.2.val.program time * entry.base)
      (Affine.line edge.2 (edge.1 - edge.2) circuitTime - rows.2.val.program time * entry.base) mix) := by
  let edge := (Polygon.Chain.edges
    (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex upper.occurrence)).value
    interval.chain.liftParameterVertices).get index.rev
  have rotationRead : Gaussian.Basic.conj (Quarter.unitCircuitRotation
      (sourceQuarter (saved.entries[row.val]'row.isLt).2)) = Quarter.unitCircuitRotation .second := by
    rewrite [top]
    decide
  exact target_native_quarter_lower rows width width_eq row child sourceRead .second rotationRead
    (Affine.line edge.2 (edge.1 - edge.2) circuitTime)
    (upper.upper_midpoint_reversed_chord_bound middle ordered interval index circuitUnit) time mixUnit

/-- The saved native left row stays apart from the reversed zero-to-upper circuit chord.

The chord uses the original interval and its bounded reversed edge index.
Both clocks retain the same source and endpoint occurrences; no root-frame
or continuation identification is asserted.
-/
theorem target_native_reversed_left_chord_lower (rows : RowPair entry source moves) (width : Nat)
    (width_eq : width = 2 ^ chosenDepth) (row : Fin saved.entries.length) (child : Fin width)
    (sourceRead : source = saved.sourceIndex width width_eq row child)
    (left : (saved.entries[row.val]'row.isLt).2 = .left)
    {referenceDegree : Nat.Positive.RootDegree} {referenceTwo : 2 ≤ referenceDegree.value}
    (actual : Loop.Prepared referenceDegree referenceTwo)
    (upper : SourceOutputs actual (Quarter.unitCircuitMultiplier .second)) (interval : SourceOutputs.FromZero upper)
    (index : Fin (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex actual.frames.zero)).value
      interval.chain.liftParameterVertices).length)
    (time : Fraction.Rational) {circuitTime mix : Fraction.Rational}
    (circuitUnit : 0 ≤ circuitTime ∧ circuitTime ≤ 1) (mixUnit : 0 ≤ mix ∧ mix ≤ 1) :
    let edge := (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex actual.frames.zero)).value
      interval.chain.liftParameterVertices).get index.rev
    (1 / 2 : Fraction.Rational) ≤ normSq (Affine.line (rows.2.val.program time * entry.base)
      (Affine.line edge.2 (edge.1 - edge.2) circuitTime - rows.2.val.program time * entry.base) mix) := by
  let edge := (Polygon.Chain.edges
    (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex actual.frames.zero)).value
    interval.chain.liftParameterVertices).get index.rev
  have rotationRead : Gaussian.Basic.conj (Quarter.unitCircuitRotation
      (sourceQuarter (saved.entries[row.val]'row.isLt).2)) = Quarter.unitCircuitRotation .first := by
    rewrite [left]
    decide
  exact target_native_quarter_lower rows width width_eq row child sourceRead .first rotationRead
    (Affine.line edge.2 (edge.1 - edge.2) circuitTime)
    (upper.fromZero_upper_reversed_chord_bound interval index circuitUnit) time mixUnit

/-- The same native bottom row and original reversed terminal quarter have a common positive comparison floor.

The circuit chord reads the complementary bounded edge of the supplied
original lower-to-terminal suffix. Its endpoint swap retains the clockwise
direction and its separately saved terminal. Both affine clocks enter the
same two-clock scalar comparison; no endpoint frame or continuation
agreement is assumed or concluded.
-/
theorem target_native_reversed_lower_chord_lower (rows : RowPair entry source moves) (width : Nat)
    (width_eq : width = 2 ^ chosenDepth) (row : Fin saved.entries.length) (child : Fin width)
    (sourceRead : source = saved.sourceIndex width width_eq row child)
    (bottom : (saved.entries[row.val]'row.isLt).2 = .bottom)
    {referenceDegree : Nat.Positive.RootDegree} {referenceTwo : 2 ≤ referenceDegree.value}
    (actual : Loop.Prepared referenceDegree referenceTwo)
    (lower : SourceOutputs actual (Quarter.unitCircuitMultiplier .fourth)) (cache : SourceOutputs.ToEnd lower)
    (index : Fin (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex lower.occurrence)).value
      cache.chain.liftParameterVertices).length)
    (time : Fraction.Rational) {circuitTime mix : Fraction.Rational}
    (circuitUnit : 0 ≤ circuitTime ∧ circuitTime ≤ 1) (mixUnit : 0 ≤ mix ∧ mix ≤ 1) :
    let edge := (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex lower.occurrence)).value
      cache.chain.liftParameterVertices).get index.rev
    (1 / 2 : Fraction.Rational) ≤ normSq (Affine.line (rows.2.val.program time * entry.base)
      (Affine.line edge.2 (edge.1 - edge.2) circuitTime - rows.2.val.program time * entry.base) mix) := by
  let native := rows.2.val.program time * entry.base
  let edge := (Polygon.Chain.edges
    (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex lower.occurrence)).value
    cache.chain.liftParameterVertices).get index.rev
  let circuit := Affine.line edge.2 (edge.1 - edge.2) circuitTime
  have nativeProjection := rows.target_native_projection width width_eq row child sourceRead time
  have rotationRead : Gaussian.Basic.conj (Quarter.unitCircuitRotation (sourceQuarter .bottom)) =
      Quarter.unitCircuitRotation .fourth := by decide
  rewrite [bottom, rotationRead] at nativeProjection
  have nativeBound : (1 : Fraction.Rational) ≤ (Quarter.unitCircuitRotation .fourth * native).re :=
    Eq.mpr (congrArg (fun value : Fraction.Rational => 1 ≤ value) nativeProjection)
      (Fraction.Order.Basic.le_refl _)
  have circuitBound : (1 : Fraction.Rational) ≤ (Quarter.unitCircuitRotation .fourth * circuit).re :=
    lower.toEnd_lower_reversed_chord_bound cache index circuitUnit
  have original := Affine.Segment.normSq_line_lower_of_rotated_real
    (Quarter.unitCircuitRotation .fourth) native circuit (Quarter.unitCircuitRotation_ne_zero .fourth)
    (by decide : (0 : Fraction.Rational) ≤ 1) nativeBound circuitBound mixUnit
  rewrite [Quarter.unitCircuitRotation_normSq] at original
  exact original

/-- Transport a normalized native-row comparison to its original radicand scale.

The supplied circuit reading remains the same value. Its original segment
is scaled by the saved base inverse, and the positive floor reads the same
cached reciprocal normalizer without preparing another source or path.
-/
theorem target_native_unscaled_lower (rows : RowPair entry source moves)
    (circuit : Canonical) (time mix : Fraction.Rational)
    (normalized : (1 / 2 : Fraction.Rational) ≤ normSq
      (Affine.line (rows.2.val.program time * entry.base)
        (circuit - rows.2.val.program time * entry.base) mix)) :
    (0 : Fraction.Rational) < (1 / 2) * entry.reciprocal ∧
      (1 / 2 : Fraction.Rational) * entry.reciprocal ≤ normSq
        (Affine.line (rows.2.val.program time)
          (circuit * entry.base⁻¹ - rows.2.val.program time) mix) := by
  let original := rows.2.val.program time
  have cancel : entry.base * entry.base⁻¹ = 1 :=
    (Gaussian.Basic.mul_comm _ _).trans (Gaussian.Basic.Canonical.inv_mul_cancel entry.base entry.base_nonzero)
  have firstRead : (original * entry.base) * entry.base⁻¹ = original :=
    (Gaussian.Basic.mul_assoc original entry.base entry.base⁻¹).trans
      ((congrArg (original * ·) cancel).trans (Gaussian.Basic.mul_one original))
  have lineRead :
      Affine.line ((original * entry.base) * entry.base⁻¹)
          (circuit * entry.base⁻¹ - (original * entry.base) * entry.base⁻¹) mix =
        Affine.line original (circuit * entry.base⁻¹ - original) mix :=
    congrArg (fun value : Canonical => Affine.line value (circuit * entry.base⁻¹ - value) mix) firstRead
  exact ⟨Fraction.Order.Arithmetic.mul_pos_direct (by decide) entry.reciprocal_positive,
    (entry.line_mul_inv_lower (original * entry.base) circuit mix (1 / 2) normalized).trans_eq
      (congrArg normSq lineRead)⟩

/-- The original reflection budget pays a normalized native-row comparison at the radicand scale.

The same saved floor equals half the cached reciprocal. The supplied
normalized comparison and its original circuit reading are transported
without changing the existing reflection budget.
-/
theorem target_native_budget_lower (rows : RowPair entry source moves)
    (circuit : Canonical) (time mix : Fraction.Rational)
    (normalized : (1 / 2 : Fraction.Rational) ≤ normSq
      (Affine.line (rows.2.val.program time * entry.base)
        (circuit - rows.2.val.program time * entry.base) mix)) :
    entry.floor ≤ normSq (Affine.line (rows.2.val.program time)
      (circuit * entry.base⁻¹ - rows.2.val.program time) mix) :=
  entry.floor_eq_half_reciprocal.trans_le (rows.target_native_unscaled_lower circuit time mix normalized).2

/-- A native-row comparison stays below the same original reflection ceiling.

The normalized circuit point is bounded by its original unit-disk
certificate. Scaling it by the saved base inverse and interpolating from
the original row reuse the retained reciprocal and ceiling unchanged.
-/
theorem target_native_budget_upper (rows : RowPair entry source moves)
    (circuit : Canonical) {time mix : Fraction.Rational}
    (timeUnit : 0 ≤ time ∧ time ≤ 1) (mixUnit : 0 ≤ mix ∧ mix ≤ 1)
    (circuitBound : normSq circuit ≤ 1) :
    normSq (Affine.line (rows.2.val.program time)
      (circuit * entry.base⁻¹ - rows.2.val.program time) mix) ≤ entry.ceiling := by
  have nativeRead : rows.2.val.program time = entry.point source time 1 :=
    (rows.2.val.program_eq time).trans (entry.target source time).symm
  have nativeBound : normSq (rows.2.val.program time) ≤ entry.ceiling :=
    (congrArg normSq nativeRead).trans_le (entry.bounds source timeUnit (by constructor <;> decide)).2
  have inverseRead : normSq entry.base⁻¹ = entry.reciprocal :=
    (congrArg normSq (Gaussian.Field.inv_eq entry.base)).trans
      ((Gaussian.Field.normSq_inv entry.base entry.base_nonzero).trans
        (entry.reciprocal_spec.1.trans
          (congrArg (fun value : Fraction.Rational => value⁻¹) entry.normalizer_spec.1)).symm)
  have scaled := Arithmetic.mul_le_mul_of_nonneg_right_direct circuitBound entry.reciprocal_positive.le
  have scaledBound : normSq (circuit * entry.base⁻¹) ≤ entry.ceiling := by
    calc
      normSq (circuit * entry.base⁻¹) = normSq circuit * entry.reciprocal :=
        (Gaussian.Norm.Basic.normSq_mul circuit entry.base⁻¹).trans
          (congrArg (normSq circuit * ·) inverseRead)
      _ ≤ 1 * entry.reciprocal := scaled
      _ = entry.reciprocal := by ring1
      _ ≤ entry.ceiling := entry.reciprocal_le_ceiling
  exact Affine.Segment.normSq_line_le_of_endpoint_bounds _ _ nativeBound scaledBound mixUnit

/-- The original saved reflection budget bounds a native-row comparison on both sides.

The same circuit value and both clocks are used for the normalized lower
bound, the unit-disk upper bound and the resulting original-scale segment.
-/
theorem target_native_budget_bounds (rows : RowPair entry source moves)
    (circuit : Canonical) {time mix : Fraction.Rational}
    (timeUnit : 0 ≤ time ∧ time ≤ 1) (mixUnit : 0 ≤ mix ∧ mix ≤ 1)
    (normalized : (1 / 2 : Fraction.Rational) ≤ normSq
      (Affine.line (rows.2.val.program time * entry.base)
        (circuit - rows.2.val.program time * entry.base) mix))
    (circuitBound : normSq circuit ≤ 1) :
    entry.floor ≤ normSq (Affine.line (rows.2.val.program time)
      (circuit * entry.base⁻¹ - rows.2.val.program time) mix) ∧
    normSq (Affine.line (rows.2.val.program time)
      (circuit * entry.base⁻¹ - rows.2.val.program time) mix) ≤ entry.ceiling :=
  ⟨rows.target_native_budget_lower circuit time mix normalized,
    rows.target_native_budget_upper circuit timeUnit mixUnit circuitBound⟩

/-- The retained native row and circuit chord admit independently timed variation.

The two original endpoint paths may be read at different spatial clocks.
A common bound on both squared clock displacements pays the same spatial
coefficient, and the mixing displacement uses the original reflection ceiling.
-/
theorem target_native_independent_clock_variation (rows : RowPair entry source moves)
    (reciprocalScale : Fraction.Rational)
    (scaleRead : reciprocalScale = inverseSlope bank.ambient.normSqBound (bank.radius ^ 2) 1 *
      normSq ((occurrences.get source).key.2 - (occurrences.get source).key.1))
    (first finish : Canonical)
    (circuitBound : ∀ {time : Fraction.Rational}, 0 ≤ time ∧ time ≤ 1 →
      normSq (Affine.line first (finish - first) time) ≤ 1)
    {time otherTime circuitTime otherCircuitTime mix otherMix distance : Fraction.Rational}
    (timeUnit : 0 ≤ time ∧ time ≤ 1) (otherTimeUnit : 0 ≤ otherTime ∧ otherTime ≤ 1)
    (otherCircuitTimeUnit : 0 ≤ otherCircuitTime ∧ otherCircuitTime ≤ 1)
    (nativeDistance : (time - otherTime) ^ 2 ≤ distance)
    (circuitDistance : (circuitTime - otherCircuitTime) ^ 2 ≤ distance)
    (mixUnit : 0 ≤ mix ∧ mix ≤ 1) :
    let compared := fun native circuit mix => Affine.line (rows.2.val.program native)
      (Affine.line first (finish - first) circuit * entry.base⁻¹ - rows.2.val.program native) mix
    normSq (compared time circuitTime mix - compared otherTime otherCircuitTime otherMix) ≤
      2 * ((entry.spatialCoefficient source reciprocalScale +
        normSq (finish * entry.base⁻¹ - first * entry.base⁻¹)) * distance +
        (4 * entry.ceiling) * (mix - otherMix) ^ 2) := by
  let native := rows.2.val.program
  let circuit := fun t => Affine.line first (finish - first) t * entry.base⁻¹
  let compared := fun t u s => Affine.line (native t) (circuit u - native t) s
  let nativeScale := entry.spatialCoefficient source reciprocalScale
  let circuitScale := normSq (finish * entry.base⁻¹ - first * entry.base⁻¹)
  have nativeNonnegative : 0 ≤ nativeScale :=
    entry.spatialCoefficient_nonnegative source reciprocalScale scaleRead
  have circuitNonnegative : 0 ≤ circuitScale := Gaussian.Norm.Basic.normSq_nonneg _
  have nativeLe : nativeScale ≤ nativeScale + circuitScale :=
    (show nativeScale = nativeScale + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct le_rfl circuitNonnegative)
  have circuitLe : circuitScale ≤ nativeScale + circuitScale :=
    (show circuitScale = 0 + circuitScale by ring1).trans_le
      (Arithmetic.add_le_add_direct nativeNonnegative le_rfl)
  have totalNonnegative : 0 ≤ nativeScale + circuitScale := nativeNonnegative.trans nativeLe
  have nativeRead (t : Fraction.Rational) : native t = entry.point source t 1 :=
    (rows.2.val.program_eq t).trans (entry.target source t).symm
  have nativeVariation : normSq (native time - native otherTime) ≤
      (nativeScale + circuitScale) * distance :=
    ((congrArg₂ (fun a b : Canonical => normSq (a - b)) (nativeRead time) (nativeRead otherTime)).trans_le
      (entry.spatial_variation source reciprocalScale scaleRead timeUnit otherTimeUnit
        (by constructor <;> decide))).trans
      ((Arithmetic.mul_le_mul_of_nonneg_right_direct nativeLe (Arithmetic.sq_nonneg_direct _)).trans
        (Arithmetic.mul_le_mul_of_nonneg_left_direct nativeDistance totalNonnegative))
  have circuitRead (t : Fraction.Rational) : circuit t =
      Affine.line (first * entry.base⁻¹) (finish * entry.base⁻¹ - first * entry.base⁻¹) t :=
    (Affine.Segment.line_mul_right first finish entry.base⁻¹ t).symm
  have circuitVariation : normSq (circuit circuitTime - circuit otherCircuitTime) ≤
      (nativeScale + circuitScale) * distance :=
    ((congrArg₂ (fun a b : Canonical => normSq (a - b))
      (circuitRead circuitTime) (circuitRead otherCircuitTime)).trans
      (Affine.normSq_line_sub _ _ circuitTime otherCircuitTime)).trans_le
      ((Arithmetic.mul_le_mul_of_nonneg_right_direct circuitLe (Arithmetic.sq_nonneg_direct _)).trans
        (Arithmetic.mul_le_mul_of_nonneg_left_direct circuitDistance totalNonnegative))
  have spatial : normSq (compared time circuitTime mix - compared otherTime otherCircuitTime mix) ≤
      (nativeScale + circuitScale) * distance :=
    Affine.Segment.normSq_line_sub_line_le_of_endpoint_bounds
      (native time) (circuit circuitTime) (native otherTime) (circuit otherCircuitTime)
      nativeVariation circuitVariation mixUnit
  have nativeBound : normSq (native otherTime) ≤ entry.ceiling :=
    (congrArg normSq (nativeRead otherTime)).trans_le
      (entry.bounds source otherTimeUnit (by constructor <;> decide)).2
  have circuitCeiling : normSq (circuit otherCircuitTime) ≤ entry.ceiling := by
    have paid := rows.target_native_budget_upper (Affine.line first (finish - first) otherCircuitTime)
      otherTimeUnit (show (0 : Fraction.Rational) ≤ 1 ∧ 1 ≤ 1 from by constructor <;> decide)
      (circuitBound otherCircuitTimeUnit)
    exact (congrArg normSq
      (Affine.Segment.line_segment_one (native otherTime) (circuit otherCircuitTime))).symm.trans_le paid
  have directionBound : normSq (circuit otherCircuitTime - native otherTime) ≤ 4 * entry.ceiling :=
    (Gaussian.Norm.Bounds.normSq_sub_le_two (circuit otherCircuitTime) (native otherTime)).trans
      ((Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct circuitCeiling nativeBound)
        (Fraction.Cast.Order.natCast_le_direct (m := 0) (n := 2) (by decide))).trans_eq (by ring1))
  have mixing : normSq (compared otherTime otherCircuitTime mix - compared otherTime otherCircuitTime otherMix) ≤
      (4 * entry.ceiling) * (mix - otherMix) ^ 2 :=
    (Affine.normSq_line_sub (native otherTime) (circuit otherCircuitTime - native otherTime) mix otherMix).trans_le
      (Arithmetic.mul_le_mul_of_nonneg_right_direct directionBound (Arithmetic.sq_nonneg_direct _))
  exact (Gaussian.Norm.Bounds.normSq_sub_le_via (compared time circuitTime mix)
    (compared otherTime otherCircuitTime mix) (compared otherTime otherCircuitTime otherMix)).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct spatial mixing)
        (Fraction.Cast.Order.natCast_le_direct (m := 0) (n := 2) (by decide)))

/-- Independent retained parameter edges preserve the original comparison variation budget.

Each edge interpolates the same spatial input without increasing its squared
displacement. The original native row, circuit chord and mixing clocks
therefore use the same paid coefficient, including for held or reversed clocks.
-/
theorem comparisonParameterWithClocks_variation (rows : RowPair entry source moves)
    (reciprocalScale : Fraction.Rational)
    (scaleRead : reciprocalScale = inverseSlope bank.ambient.normSqBound (bank.radius ^ 2) 1 *
      normSq ((occurrences.get source).key.2 - (occurrences.get source).key.1))
    (first finish inverse delta : Canonical)
    (inverseRead : inverse = entry.base⁻¹) (deltaRead : delta = finish - first)
    (circuitBound : ∀ {time : Fraction.Rational}, 0 ≤ time ∧ time ≤ 1 →
      normSq (Affine.line first (finish - first) time) ≤ 1)
    (nativeClock circuitClock : Subdivision.ParameterEdge) (time otherTime mix otherMix : Subdivision.Endpoint) :
    normSq (rows.comparisonParameterWithClocks first inverse delta nativeClock circuitClock time mix -
      rows.comparisonParameterWithClocks first inverse delta nativeClock circuitClock otherTime otherMix) ≤
      2 * ((entry.spatialCoefficient source reciprocalScale +
        normSq (finish * entry.base⁻¹ - first * entry.base⁻¹)) * (time.parameter - otherTime.parameter) ^ 2 +
        (4 * entry.ceiling) * (mix.parameter - otherMix.parameter) ^ 2) := by
  cases inverseRead
  cases deltaRead
  let native := nativeClock.interpolate time.parameter time.inside
  let otherNative := nativeClock.interpolate otherTime.parameter otherTime.inside
  let circuit := circuitClock.interpolate time.parameter time.inside
  let otherCircuit := circuitClock.interpolate otherTime.parameter otherTime.inside
  exact rows.target_native_independent_clock_variation reciprocalScale scaleRead first finish circuitBound
    (time := native.parameter) (otherTime := otherNative.parameter)
    (circuitTime := circuit.parameter) (otherCircuitTime := otherCircuit.parameter)
    (mix := mix.parameter) (otherMix := otherMix.parameter) (distance := (time.parameter - otherTime.parameter) ^ 2)
    native.inside otherNative.inside otherCircuit.inside
    (nativeClock.interpolate_sq_difference_le time.parameter otherTime.parameter time.inside otherTime.inside)
    (circuitClock.interpolate_sq_difference_le time.parameter otherTime.parameter time.inside otherTime.inside)
    mix.inside

/-- The original diagonal comparison retains its two-clock variation bound.

Both endpoint paths use the same spatial clock, while the mixing clock is
independent. The estimate is the diagonal case of the retained independent
endpoint-clock comparison.
-/
theorem target_native_two_clock_variation (rows : RowPair entry source moves)
    (reciprocalScale : Fraction.Rational)
    (scaleRead : reciprocalScale = inverseSlope bank.ambient.normSqBound (bank.radius ^ 2) 1 *
      normSq ((occurrences.get source).key.2 - (occurrences.get source).key.1))
    (first finish : Canonical)
    (circuitBound : ∀ {time : Fraction.Rational}, 0 ≤ time ∧ time ≤ 1 →
      normSq (Affine.line first (finish - first) time) ≤ 1)
    {time otherTime mix otherMix : Fraction.Rational}
    (timeUnit : 0 ≤ time ∧ time ≤ 1) (otherTimeUnit : 0 ≤ otherTime ∧ otherTime ≤ 1)
    (mixUnit : 0 ≤ mix ∧ mix ≤ 1) :
    let compared := fun time mix => Affine.line (rows.2.val.program time)
      (Affine.line first (finish - first) time * entry.base⁻¹ - rows.2.val.program time) mix
    normSq (compared time mix - compared otherTime otherMix) ≤
      2 * ((entry.spatialCoefficient source reciprocalScale +
        normSq (finish * entry.base⁻¹ - first * entry.base⁻¹)) * (time - otherTime) ^ 2 +
        (4 * entry.ceiling) * (mix - otherMix) ^ 2) :=
  rows.target_native_independent_clock_variation reciprocalScale scaleRead first finish circuitBound
    (circuitTime := time) (otherCircuitTime := otherTime) (distance := (time - otherTime) ^ 2)
    timeUnit otherTimeUnit otherTimeUnit le_rfl le_rfl mixUnit

/-- Pay the original comparison-grid cells from a supplied two-clock variation bound.

The existing selection controls both dyadic clock gaps at its actual later
depth. The same scalar payment applies to any comparison retaining the
original spatial and mixing coefficients.
-/
private theorem comparison_cell_small_of_variation
    (reciprocalScale : Fraction.Rational)
    (scaleRead : reciprocalScale = inverseSlope bank.ambient.normSqBound (bank.radius ^ 2) 1 *
      normSq ((occurrences.get source).key.2 - (occurrences.get source).key.1))
    (first finish : Canonical) (parameterAt : Subdivision.Endpoint → Subdivision.Endpoint → Canonical)
    (variation : ∀ time otherTime mix otherMix,
      normSq (parameterAt time mix - parameterAt otherTime otherMix) ≤
        2 * ((entry.spatialCoefficient source reciprocalScale +
          normSq (finish * entry.base⁻¹ - first * entry.base⁻¹)) * (time.parameter - otherTime.parameter) ^ 2 +
          (4 * entry.ceiling) * (mix.parameter - otherMix.parameter) ^ 2))
    {initial : Nat}
    (clocks : Search.Selection (entry.comparisonClockCoefficient source reciprocalScale first finish)
      initial budget.bound) (comparisonDepth : Nat) (later : clocks.stage ≤ comparisonDepth) :
    FibreGrid.CellSmall budget comparisonDepth parameterAt := by
  intro timeEdge mixEdge timeMember mixMember time otherTime mix otherMix
    timeInside otherTimeInside mixInside otherMixInside
  have timeGap := (timeEdge.squared_between_le time.parameter otherTime.parameter
    timeInside otherTimeInside).trans_eq
      ((Subdivision.dyadicEdges_displacement comparisonDepth
        (⟨0, by constructor <;> decide⟩ : Subdivision.Endpoint) ⟨1, by constructor <;> decide⟩ timeMember).trans
          (congrArg (fun value : Fraction.Rational => quarterRadius value comparisonDepth)
            (show ((0 : Fraction.Rational) - 1) ^ 2 = 1 by decide)))
  have mixGap := (mixEdge.squared_between_le mix.parameter otherMix.parameter
    mixInside otherMixInside).trans_eq
      ((Subdivision.dyadicEdges_displacement comparisonDepth
        (⟨0, by constructor <;> decide⟩ : Subdivision.Endpoint) ⟨1, by constructor <;> decide⟩ mixMember).trans
          (congrArg (fun value : Fraction.Rational => quarterRadius value comparisonDepth)
            (show ((0 : Fraction.Rational) - 1) ^ 2 = 1 by decide)))
  have spatialNonnegative : 0 ≤ entry.spatialCoefficient source reciprocalScale +
      normSq (finish * entry.base⁻¹ - first * entry.base⁻¹) :=
    (show (0 : Fraction.Rational) = 0 + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct (entry.spatialCoefficient_nonnegative source reciprocalScale scaleRead)
        (Gaussian.Norm.Basic.normSq_nonneg _))
  have mixingNonnegative := Arithmetic.mul_nonneg_direct
    (Fraction.Cast.Order.natCast_pos_direct (n := 4) (by decide)).le entry.ceiling_spec.2.le
  have paid := Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Arithmetic.add_le_add_direct
      (Arithmetic.mul_le_mul_of_nonneg_left_direct timeGap spatialNonnegative)
      (Arithmetic.mul_le_mul_of_nonneg_left_direct mixGap mixingNonnegative))
    (Fraction.Cast.Order.natCast_pos_direct (n := 2) (by decide)).le
  have scalar : 2 * ((entry.spatialCoefficient source reciprocalScale +
      normSq (finish * entry.base⁻¹ - first * entry.base⁻¹)) * quarterRadius 1 comparisonDepth +
      (4 * entry.ceiling) * quarterRadius 1 comparisonDepth) =
      quarterRadius (entry.comparisonClockCoefficient source reciprocalScale first finish) comparisonDepth := by
    simp only [-eq_self, -iff_self, quarterRadius_eq_mul_pow, comparisonClockCoefficient]
    ring1
  exact ((variation time otherTime mix otherMix).trans (paid.trans_eq scalar)).trans_lt
    (clocks.later_accurate later)

/-- The retained finite comparison search pays every cell of the same directed comparison grid.

The two original clock words are refined to any later depth. Each cell
uses the same native row, circuit endpoints and saved power-frame budget.
-/
theorem target_native_comparison_cell_small (rows : RowPair entry source moves)
    (reciprocalScale : Fraction.Rational)
    (scaleRead : reciprocalScale = inverseSlope bank.ambient.normSqBound (bank.radius ^ 2) 1 *
      normSq ((occurrences.get source).key.2 - (occurrences.get source).key.1))
    (first finish : Canonical)
    (circuitBound : ∀ {time : Fraction.Rational}, 0 ≤ time ∧ time ≤ 1 →
      normSq (Affine.line first (finish - first) time) ≤ 1)
    {initial : Nat}
    (clocks : Search.Selection (entry.comparisonClockCoefficient source reciprocalScale first finish)
      initial budget.bound) (comparisonDepth : Nat) (later : clocks.stage ≤ comparisonDepth) :
    FibreGrid.CellSmall budget comparisonDepth (fun time mix =>
      Affine.line (rows.2.val.program time.parameter)
        (Affine.line first (finish - first) time.parameter * entry.base⁻¹ -
          rows.2.val.program time.parameter) mix.parameter) :=
  comparison_cell_small_of_variation reciprocalScale scaleRead first finish
    (rows.comparisonParameter first finish)
    (fun time otherTime mix otherMix =>
      rows.target_native_two_clock_variation reciprocalScale scaleRead first finish circuitBound
        (otherMix := otherMix.parameter) time.inside otherTime.inside mix.inside)
    clocks comparisonDepth later

/-- The original finite comparison search pays cells with independent retained parameter-edge clocks.

Both supplied clock edges keep their original endpoints. Their nonexpansive
variation uses the same selection, coefficient and later grid depth as the
diagonal comparison, including stationary and reversed clock edges.
-/
theorem comparisonParameterWithClocks_cell_small (rows : RowPair entry source moves)
    (reciprocalScale : Fraction.Rational)
    (scaleRead : reciprocalScale = inverseSlope bank.ambient.normSqBound (bank.radius ^ 2) 1 *
      normSq ((occurrences.get source).key.2 - (occurrences.get source).key.1))
    (first finish inverse delta : Canonical)
    (inverseRead : inverse = entry.base⁻¹) (deltaRead : delta = finish - first)
    (circuitBound : ∀ {time : Fraction.Rational}, 0 ≤ time ∧ time ≤ 1 →
      normSq (Affine.line first (finish - first) time) ≤ 1)
    (nativeClock circuitClock : Subdivision.ParameterEdge) {initial : Nat}
    (clocks : Search.Selection (entry.comparisonClockCoefficient source reciprocalScale first finish)
      initial budget.bound) (comparisonDepth : Nat) (later : clocks.stage ≤ comparisonDepth) :
    FibreGrid.CellSmall budget comparisonDepth
      (rows.comparisonParameterWithClocks first inverse delta nativeClock circuitClock) :=
  comparison_cell_small_of_variation reciprocalScale scaleRead first finish
    (rows.comparisonParameterWithClocks first inverse delta nativeClock circuitClock)
    (fun time otherTime mix otherMix =>
      rows.comparisonParameterWithClocks_variation reciprocalScale scaleRead first finish inverse delta
        inverseRead deltaRead circuitBound
        nativeClock circuitClock time otherTime mix otherMix)
    clocks comparisonDepth later

/-- The same finite comparison search pays cells for an actual reversed retained interval edge.

Both directed endpoints and the unit-disk certificate come from the
original interval and its bounded edge index, including repeated vertices.
-/
theorem target_native_interval_cell_small (rows : RowPair entry source moves)
    (reciprocalScale : Fraction.Rational)
    (scaleRead : reciprocalScale = inverseSlope bank.ambient.normSqBound (bank.radius ^ 2) 1 *
      normSq ((occurrences.get source).key.2 - (occurrences.get source).key.1))
    {referenceDegree : Nat.Positive.RootDegree} {referenceTwo : 2 ≤ referenceDegree.value}
    (actual : Loop.Prepared referenceDegree referenceTwo)
    (first last : Fin actual.frames.chain.val.sourceVertices.length) (ordered : first.val ≤ last.val)
    (interval : UnitChain.EdgeEntries.Interval actual.frames.chain.val actual.frames.chainEntries actual.frames.last
      actual.path.1.edges first last ordered)
    (index : Fin (Polygon.Chain.edges (actual.frames.chain.val.sourceVertices.get first).value
      interval.chain.liftParameterVertices).length)
    {initial : Nat}
    (clocks : let edge := (Polygon.Chain.edges (actual.frames.chain.val.sourceVertices.get first).value
      interval.chain.liftParameterVertices).get index.rev
      Search.Selection (entry.comparisonClockCoefficient source reciprocalScale edge.2 edge.1) initial budget.bound)
    (comparisonDepth : Nat) (later : clocks.stage ≤ comparisonDepth) :
    let edge := (Polygon.Chain.edges (actual.frames.chain.val.sourceVertices.get first).value
      interval.chain.liftParameterVertices).get index.rev
    FibreGrid.CellSmall budget comparisonDepth (fun time mix =>
      Affine.line (rows.2.val.program time.parameter)
        (Affine.line edge.2 (edge.1 - edge.2) time.parameter * entry.base⁻¹ -
          rows.2.val.program time.parameter) mix.parameter) := by
  let edge := (Polygon.Chain.edges (actual.frames.chain.val.sourceVertices.get first).value
    interval.chain.liftParameterVertices).get index.rev
  exact rows.target_native_comparison_cell_small reciprocalScale scaleRead edge.2 edge.1
    (fun inside => SourceOutputs.interval_reversed_chord_norm_le first last ordered interval index inside)
    clocks comparisonDepth later

/-- The same finite comparison search pays cells for an actual reversed terminal-suffix edge.

The separately retained terminal and every repeated source vertex keep
their original positions in the suffix and its directed edge.
-/
theorem target_native_suffix_cell_small (rows : RowPair entry source moves)
    (reciprocalScale : Fraction.Rational)
    (scaleRead : reciprocalScale = inverseSlope bank.ambient.normSqBound (bank.radius ^ 2) 1 *
      normSq ((occurrences.get source).key.2 - (occurrences.get source).key.1))
    {referenceDegree : Nat.Positive.RootDegree} {referenceTwo : 2 ≤ referenceDegree.value}
    (actual : Loop.Prepared referenceDegree referenceTwo) {parameter : Canonical}
    (outputs : SourceOutputs actual parameter) (suffix : SourceOutputs.ToEnd outputs)
    (index : Fin (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex outputs.occurrence)).value
      suffix.chain.liftParameterVertices).length)
    {initial : Nat}
    (clocks : let edge := (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex outputs.occurrence)).value
      suffix.chain.liftParameterVertices).get index.rev
      Search.Selection (entry.comparisonClockCoefficient source reciprocalScale edge.2 edge.1) initial budget.bound)
    (comparisonDepth : Nat) (later : clocks.stage ≤ comparisonDepth) :
    let edge := (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex outputs.occurrence)).value
      suffix.chain.liftParameterVertices).get index.rev
    FibreGrid.CellSmall budget comparisonDepth (fun time mix =>
      Affine.line (rows.2.val.program time.parameter)
        (Affine.line edge.2 (edge.1 - edge.2) time.parameter * entry.base⁻¹ -
          rows.2.val.program time.parameter) mix.parameter) := by
  let edge := (Polygon.Chain.edges
    (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex outputs.occurrence)).value
    suffix.chain.liftParameterVertices).get index.rev
  exact rows.target_native_comparison_cell_small reciprocalScale scaleRead edge.2 edge.1
    (fun inside => outputs.toEnd_reversed_chord_norm_le suffix index inside) clocks comparisonDepth later

/-- Prepare one original suffix-comparison column's directed moves from its retained cell payment.

The selected word position fixes the original spatial clock. The supplied
complete fibre column is reused, and the returned move vector can itself
be passed unchanged to neighboring comparison grids.
-/
def prepareSuffixComparisonColumnMoves (rows : RowPair entry source moves)
    (reciprocalScale : Fraction.Rational)
    (scaleRead : reciprocalScale = inverseSlope bank.ambient.normSqBound (bank.radius ^ 2) 1 *
      normSq ((occurrences.get source).key.2 - (occurrences.get source).key.1))
    {referenceDegree : Nat.Positive.RootDegree} {referenceTwo : 2 ≤ referenceDegree.value}
    (actual : Loop.Prepared referenceDegree referenceTwo) {parameter : Canonical}
    (outputs : SourceOutputs actual parameter) (suffix : SourceOutputs.ToEnd outputs)
    (index : Fin (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex outputs.occurrence)).value
      suffix.chain.liftParameterVertices).length)
    {initial comparisonDepth : Nat}
    (clocks : let edge := (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex outputs.occurrence)).value
      suffix.chain.liftParameterVertices).get index.rev
      Search.Selection (entry.comparisonClockCoefficient source reciprocalScale edge.2 edge.1) initial budget.bound)
    (later : clocks.stage ≤ comparisonDepth) (word : ClockWord comparisonDepth)
    (parts : FibreGrid.ClockEdges comparisonDepth) (position : Fin word.val.length)
    (clock : Subdivision.Endpoint) (clockRead : word.get position = clock)
    (column : let edge := (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex outputs.occurrence)).value
      suffix.chain.liftParameterVertices).get index.rev
      Column budget comparisonDepth (fun mix => rows.comparisonParameter edge.2 edge.1 clock mix)) :
    let edge := (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex outputs.occurrence)).value
      suffix.chain.liftParameterVertices).get index.rev
    FibreGrid.ColumnMoves word parts (fun mix => rows.comparisonParameter edge.2 edge.1 clock mix) column := by
  let edge := (Polygon.Chain.edges
    (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex outputs.occurrence)).value
    suffix.chain.liftParameterVertices).get index.rev
  have paid := rows.target_native_suffix_cell_small reciprocalScale scaleRead actual outputs suffix index
    clocks comparisonDepth later
  exact FibreGrid.prepareColumnMovesOfCell word parts (rows.comparisonParameter edge.2 edge.1)
    paid position clock clockRead column

/-- Prepare the remaining directed moves of a retained suffix comparison grid.

The actual suffix edge and retained finite search pay every cell. Both
complete supplied boundary-move columns are passed to the original grid
operation and retain their original fibres and matching data.
-/
def prepareSuffixComparisonMoves (rows : RowPair entry source moves)
    (reciprocalScale : Fraction.Rational)
    (scaleRead : reciprocalScale = inverseSlope bank.ambient.normSqBound (bank.radius ^ 2) 1 *
      normSq ((occurrences.get source).key.2 - (occurrences.get source).key.1))
    {referenceDegree : Nat.Positive.RootDegree} {referenceTwo : 2 ≤ referenceDegree.value}
    (actual : Loop.Prepared referenceDegree referenceTwo) {parameter : Canonical}
    (outputs : SourceOutputs actual parameter) (suffix : SourceOutputs.ToEnd outputs)
    (index : Fin (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex outputs.occurrence)).value
      suffix.chain.liftParameterVertices).length)
    {initial comparisonDepth : Nat}
    (clocks : let edge := (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex outputs.occurrence)).value
      suffix.chain.liftParameterVertices).get index.rev
      Search.Selection (entry.comparisonClockCoefficient source reciprocalScale edge.2 edge.1) initial budget.bound)
    (later : clocks.stage ≤ comparisonDepth)
    (first : let edge := (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex outputs.occurrence)).value
      suffix.chain.liftParameterVertices).get index.rev
      Column budget comparisonDepth (fun mix => rows.comparisonParameter edge.2 edge.1
        ⟨0, by constructor <;> decide⟩ mix))
    (last : let edge := (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex outputs.occurrence)).value
      suffix.chain.liftParameterVertices).get index.rev
      Column budget comparisonDepth (fun mix => rows.comparisonParameter edge.2 edge.1
        ⟨1, by constructor <;> decide⟩ mix))
    (comparisonGrid : let edge := (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex outputs.occurrence)).value
      suffix.chain.liftParameterVertices).get index.rev
      FibreGrid budget comparisonDepth (rows.comparisonParameter edge.2 edge.1) first last)
    (parts : FibreGrid.ClockEdges comparisonDepth)
    (firstMoves : let edge := (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex outputs.occurrence)).value
      suffix.chain.liftParameterVertices).get index.rev
      FibreGrid.ColumnMoves comparisonGrid.word parts
        (fun mix => rows.comparisonParameter edge.2 edge.1 ⟨0, by constructor <;> decide⟩ mix) first)
    (lastMoves : let edge := (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex outputs.occurrence)).value
      suffix.chain.liftParameterVertices).get index.rev
      FibreGrid.ColumnMoves comparisonGrid.word parts
        (fun mix => rows.comparisonParameter edge.2 edge.1 ⟨1, by constructor <;> decide⟩ mix) last) :
    FibreGrid.Moves comparisonGrid := by
  exact FibreGrid.prepareWithColumns comparisonGrid parts firstMoves lastMoves
    (rows.target_native_suffix_cell_small reciprocalScale scaleRead actual outputs suffix index
      clocks comparisonDepth later)

/-- The actual reversed terminal-quarter chord and native bottom row stay apart at their original radicand scale.

The same saved suffix edge, including its separate terminal occurrence,
feeds the normalized comparison. The resulting floor uses the original
reflection's cached reciprocal and retains both interpolation clocks.
-/
theorem target_native_reversed_lower_unscaled (rows : RowPair entry source moves) (width : Nat)
    (width_eq : width = 2 ^ chosenDepth) (row : Fin saved.entries.length) (child : Fin width)
    (sourceRead : source = saved.sourceIndex width width_eq row child)
    (bottom : (saved.entries[row.val]'row.isLt).2 = .bottom)
    {referenceDegree : Nat.Positive.RootDegree} {referenceTwo : 2 ≤ referenceDegree.value}
    (actual : Loop.Prepared referenceDegree referenceTwo)
    (lower : SourceOutputs actual (Quarter.unitCircuitMultiplier .fourth)) (cache : SourceOutputs.ToEnd lower)
    (index : Fin (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex lower.occurrence)).value
      cache.chain.liftParameterVertices).length)
    (time : Fraction.Rational) {circuitTime mix : Fraction.Rational}
    (circuitUnit : 0 ≤ circuitTime ∧ circuitTime ≤ 1) (mixUnit : 0 ≤ mix ∧ mix ≤ 1) :
    let edge := (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex lower.occurrence)).value
      cache.chain.liftParameterVertices).get index.rev
    (1 / 2 : Fraction.Rational) * entry.reciprocal ≤ normSq
      (Affine.line (rows.2.val.program time)
        (Affine.line edge.2 (edge.1 - edge.2) circuitTime * entry.base⁻¹ - rows.2.val.program time) mix) := by
  let edge := (Polygon.Chain.edges
    (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex lower.occurrence)).value
    cache.chain.liftParameterVertices).get index.rev
  exact (rows.target_native_unscaled_lower (Affine.line edge.2 (edge.1 - edge.2) circuitTime) time mix
    (rows.target_native_reversed_lower_chord_lower width width_eq row child sourceRead bottom
      actual lower cache index time circuitUnit mixUnit)).2

/-- The original reflection budget pays the saved bottom-row and reversed terminal-quarter comparison.

The retained native source, original suffix edge and both clocks feed the
existing unscaled comparison. Its lower bound is the exact floor already
used by the reflection's original continuation budget.
-/
theorem target_native_reversed_lower_budget (rows : RowPair entry source moves) (width : Nat)
    (width_eq : width = 2 ^ chosenDepth) (row : Fin saved.entries.length) (child : Fin width)
    (sourceRead : source = saved.sourceIndex width width_eq row child)
    (bottom : (saved.entries[row.val]'row.isLt).2 = .bottom)
    {referenceDegree : Nat.Positive.RootDegree} {referenceTwo : 2 ≤ referenceDegree.value}
    (actual : Loop.Prepared referenceDegree referenceTwo)
    (lower : SourceOutputs actual (Quarter.unitCircuitMultiplier .fourth)) (cache : SourceOutputs.ToEnd lower)
    (index : Fin (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex lower.occurrence)).value
      cache.chain.liftParameterVertices).length)
    (time : Fraction.Rational) {circuitTime mix : Fraction.Rational}
    (circuitUnit : 0 ≤ circuitTime ∧ circuitTime ≤ 1) (mixUnit : 0 ≤ mix ∧ mix ≤ 1) :
    let edge := (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex lower.occurrence)).value
      cache.chain.liftParameterVertices).get index.rev
    entry.floor ≤ normSq (Affine.line (rows.2.val.program time)
      (Affine.line edge.2 (edge.1 - edge.2) circuitTime * entry.base⁻¹ - rows.2.val.program time) mix) := by
  exact entry.floor_eq_half_reciprocal.trans_le
    (rows.target_native_reversed_lower_unscaled width width_eq row child sourceRead bottom
      actual lower cache index time circuitUnit mixUnit)

/-- The saved budget bounds the original bottom-row and reversed terminal-quarter comparison.

The lower and upper inequalities concern the same retained suffix edge,
native row and three unit clocks, including the original terminal point.
-/
theorem target_native_reversed_lower_bounds (rows : RowPair entry source moves) (width : Nat)
    (width_eq : width = 2 ^ chosenDepth) (row : Fin saved.entries.length) (child : Fin width)
    (sourceRead : source = saved.sourceIndex width width_eq row child)
    (bottom : (saved.entries[row.val]'row.isLt).2 = .bottom)
    {referenceDegree : Nat.Positive.RootDegree} {referenceTwo : 2 ≤ referenceDegree.value}
    (actual : Loop.Prepared referenceDegree referenceTwo)
    (lower : SourceOutputs actual (Quarter.unitCircuitMultiplier .fourth)) (cache : SourceOutputs.ToEnd lower)
    (index : Fin (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex lower.occurrence)).value
      cache.chain.liftParameterVertices).length)
    {time circuitTime mix : Fraction.Rational}
    (timeUnit : 0 ≤ time ∧ time ≤ 1) (circuitUnit : 0 ≤ circuitTime ∧ circuitTime ≤ 1)
    (mixUnit : 0 ≤ mix ∧ mix ≤ 1) :
    let edge := (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex lower.occurrence)).value
      cache.chain.liftParameterVertices).get index.rev
    entry.floor ≤ normSq (Affine.line (rows.2.val.program time)
      (Affine.line edge.2 (edge.1 - edge.2) circuitTime * entry.base⁻¹ - rows.2.val.program time) mix) ∧
    normSq (Affine.line (rows.2.val.program time)
      (Affine.line edge.2 (edge.1 - edge.2) circuitTime * entry.base⁻¹ - rows.2.val.program time) mix) ≤
      entry.ceiling := by
  let edge := (Polygon.Chain.edges
    (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex lower.occurrence)).value
    cache.chain.liftParameterVertices).get index.rev
  exact rows.target_native_budget_bounds (Affine.line edge.2 (edge.1 - edge.2) circuitTime)
    timeUnit mixUnit
    (rows.target_native_reversed_lower_chord_lower width width_eq row child sourceRead bottom
      actual lower cache index time circuitUnit mixUnit)
    (lower.toEnd_reversed_chord_norm_le cache index circuitUnit)

/-- The original bottom row and reversed suffix retain their budget at independent parameter-edge clocks.

The two supplied parameter edges select unit-interval readings of the same
native row and retained suffix occurrence. Both bounds use the original
reflection floor and ceiling, including stationary and reversed clocks.
-/
theorem target_native_reversed_lower_clock_bounds (rows : RowPair entry source moves) (width : Nat)
    (width_eq : width = 2 ^ chosenDepth) (row : Fin saved.entries.length) (child : Fin width)
    (sourceRead : source = saved.sourceIndex width width_eq row child)
    (bottom : (saved.entries[row.val]'row.isLt).2 = .bottom)
    {referenceDegree : Nat.Positive.RootDegree} {referenceTwo : 2 ≤ referenceDegree.value}
    (actual : Loop.Prepared referenceDegree referenceTwo)
    (lower : SourceOutputs actual (Quarter.unitCircuitMultiplier .fourth)) (cache : SourceOutputs.ToEnd lower)
    (index : Fin (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex lower.occurrence)).value
      cache.chain.liftParameterVertices).length)
    (edge : Canonical × Canonical) (edgeRead : edge = (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex lower.occurrence)).value
      cache.chain.liftParameterVertices).get index.rev)
    (inverse : Canonical) (inverseRead : inverse = entry.base⁻¹) (delta : Canonical)
    (deltaRead : delta = edge.1 - edge.2)
    (nativeClock circuitClock : Subdivision.ParameterEdge) (time mix : Subdivision.Endpoint) :
    entry.floor ≤ normSq (rows.comparisonParameterWithClocks edge.2 inverse delta nativeClock circuitClock time mix) ∧
      normSq (rows.comparisonParameterWithClocks edge.2 inverse delta nativeClock circuitClock time mix) ≤
        entry.ceiling := by
  cases edgeRead
  cases inverseRead
  cases deltaRead
  exact rows.target_native_reversed_lower_bounds width width_eq row child sourceRead bottom actual lower cache index
    (time := (nativeClock.interpolate time.parameter time.inside).parameter)
    (circuitTime := (circuitClock.interpolate time.parameter time.inside).parameter) (mix := mix.parameter)
    (nativeClock.interpolate time.parameter time.inside).inside
    (circuitClock.interpolate time.parameter time.inside).inside mix.inside

/-- Prepare a clocked bottom comparison column from its two supplied original fibres.

The actual suffix edge, inverse, direction, parameter clocks and word are
supplied values. Their original bounds pay the interior entries, while
both endpoint entries retain the complete supplied native and circuit fibres.
-/
def prepareClockedBottomComparisonColumn (rows : RowPair entry source moves) (width : Nat)
    (width_eq : width = 2 ^ chosenDepth) (row : Fin saved.entries.length) (child : Fin width)
    (sourceRead : source = saved.sourceIndex width width_eq row child)
    (bottom : (saved.entries[row.val]'row.isLt).2 = .bottom)
    {referenceDegree : Nat.Positive.RootDegree} {referenceTwo : 2 ≤ referenceDegree.value}
    (actual : Loop.Prepared referenceDegree referenceTwo)
    (lower : SourceOutputs actual (Quarter.unitCircuitMultiplier .fourth)) (suffix : SourceOutputs.ToEnd lower)
    (index : Fin (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex lower.occurrence)).value
      suffix.chain.liftParameterVertices).length)
    (edge : Canonical × Canonical) (edgeRead : edge = (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex lower.occurrence)).value
      suffix.chain.liftParameterVertices).get index.rev)
    (inverse : Canonical) (inverseRead : inverse = entry.base⁻¹) (delta : Canonical)
    (deltaRead : delta = edge.1 - edge.2)
    (nativeClock circuitClock : Subdivision.ParameterEdge) {comparisonDepth : Nat}
    (word : ClockWord comparisonDepth) (time : Subdivision.Endpoint)
    (initial : PointFibre budget
      (rows.2.val.program (nativeClock.interpolate time.parameter time.inside).parameter))
    (terminal : PointFibre budget
      (Affine.line edge.2 delta (circuitClock.interpolate time.parameter time.inside).parameter * inverse)) :
    {column : Column budget comparisonDepth
      (fun mix => rows.comparisonParameterWithClocks edge.2 inverse delta nativeClock circuitClock time mix) //
      HEq (column word word.first) initial ∧ HEq (column word word.last) terminal} := by
  let native := nativeClock.interpolate time.parameter time.inside
  let circuit := circuitClock.interpolate time.parameter time.inside
  let nativeValue := rows.2.val.program native.parameter
  let circuitValue := Affine.line edge.2 delta circuit.parameter * inverse
  let direction := circuitValue - nativeValue
  let parameterAt := fun mix : Subdivision.Endpoint => Affine.line nativeValue direction mix.parameter
  have firstRead : parameterAt Subdivision.Endpoint.first =
      rows.2.val.program (nativeClock.interpolate time.parameter time.inside).parameter :=
    rows.comparisonParameterWithClocks_zero edge.2 inverse delta nativeClock circuitClock time
  have lastRead : parameterAt Subdivision.Endpoint.last =
      Affine.line edge.2 delta (circuitClock.interpolate time.parameter time.inside).parameter * inverse :=
    rows.comparisonParameterWithClocks_one edge.2 inverse delta nativeClock circuitClock time
  let first := Eq.mpr (congrArg (PointFibre budget) firstRead) initial
  let last := Eq.mpr (congrArg (PointFibre budget) lastRead) terminal
  have bounds (mix : Subdivision.Endpoint) : entry.floor ≤ normSq (parameterAt mix) ∧
      normSq (parameterAt mix) ≤ budget.upper := by
    have paid := rows.target_native_reversed_lower_clock_bounds width width_eq row child sourceRead bottom
      actual lower suffix index edge edgeRead inverse inverseRead delta deltaRead nativeClock circuitClock time mix
    exact ⟨paid.1, paid.2.trans_eq budget.upper_eq.symm⟩
  let values := Column.prepareWithEnds budget parameterAt word first last bounds
  let column := Column.ofValues word values.val
  have transport {a b : Canonical} (same : a = b) (value : PointFibre budget b) :
      HEq (Eq.mpr (congrArg (PointFibre budget) same) value) value := by
    cases same
    rfl
  have firstData : HEq (column word word.first) initial :=
    (Column.ofValues_data word values.val word.first).trans
      (values.property.1.trans (transport firstRead initial))
  have lastData : HEq (column word word.last) terminal :=
    (Column.ofValues_data word values.val word.last).trans
      (values.property.2.trans (transport lastRead terminal))
  exact ⟨column, firstData, lastData⟩

/-- Prepare one bottom-side comparison column from both retained endpoint fibres.

The saved suffix edge and native occurrence derive every required bound.
Both supplied whole endpoint fibres are reused; only interior entries
are materialized in the existing original column vector.
-/
def prepareBottomComparisonColumn (rows : RowPair entry source moves) (width : Nat)
    (width_eq : width = 2 ^ chosenDepth) (row : Fin saved.entries.length) (child : Fin width)
    (sourceRead : source = saved.sourceIndex width width_eq row child)
    (bottom : (saved.entries[row.val]'row.isLt).2 = .bottom)
    {referenceDegree : Nat.Positive.RootDegree} {referenceTwo : 2 ≤ referenceDegree.value}
    (actual : Loop.Prepared referenceDegree referenceTwo)
    (lower : SourceOutputs actual (Quarter.unitCircuitMultiplier .fourth)) (suffix : SourceOutputs.ToEnd lower)
    (index : Fin (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex lower.occurrence)).value
      suffix.chain.liftParameterVertices).length)
    {comparisonDepth : Nat} (word : ClockWord comparisonDepth) (time : Subdivision.Endpoint)
    (initial : PointFibre budget (rows.2.val.program time.parameter))
    (terminal : let edge := (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex lower.occurrence)).value
      suffix.chain.liftParameterVertices).get index.rev
      PointFibre budget (Affine.line edge.2 (edge.1 - edge.2) time.parameter * entry.base⁻¹)) :
    let edge := (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex lower.occurrence)).value
      suffix.chain.liftParameterVertices).get index.rev
    Column budget comparisonDepth (fun mix => rows.comparisonParameter edge.2 edge.1 time mix) := by
  let edge := (Polygon.Chain.edges
    (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex lower.occurrence)).value
    suffix.chain.liftParameterVertices).get index.rev
  let parameterAt := fun mix => rows.comparisonParameter edge.2 edge.1 time mix
  have pointRead : parameterAt ⟨0, by constructor <;> decide⟩ = rows.2.val.program time.parameter :=
    rows.comparisonParameter_zero edge.2 edge.1 time
  let first := Eq.mpr (congrArg (PointFibre budget) pointRead) initial
  have terminalRead : parameterAt ⟨1, by constructor <;> decide⟩ =
      Affine.line edge.2 (edge.1 - edge.2) time.parameter * entry.base⁻¹ :=
    rows.comparisonParameter_one edge.2 edge.1 time
  let last := Eq.mpr (congrArg (PointFibre budget) terminalRead) terminal
  have bounds (mix : Subdivision.Endpoint) : entry.floor ≤ normSq (parameterAt mix) ∧
      normSq (parameterAt mix) ≤ budget.upper := by
    have paid := rows.target_native_reversed_lower_bounds width width_eq row child sourceRead bottom
      actual lower suffix index time.inside time.inside mix.inside
    exact ⟨paid.1, paid.2.trans_eq budget.upper_eq.symm⟩
  let values := Column.prepareWithEnds budget parameterAt word first last bounds
  exact Column.ofValues word values.val

/-- The prepared comparison column retains the complete supplied first fibre. -/
theorem prepareBottomComparisonColumn_first_data (rows : RowPair entry source moves) (width : Nat)
    (width_eq : width = 2 ^ chosenDepth) (row : Fin saved.entries.length) (child : Fin width)
    (sourceRead : source = saved.sourceIndex width width_eq row child)
    (bottom : (saved.entries[row.val]'row.isLt).2 = .bottom)
    {referenceDegree : Nat.Positive.RootDegree} {referenceTwo : 2 ≤ referenceDegree.value}
    (actual : Loop.Prepared referenceDegree referenceTwo)
    (lower : SourceOutputs actual (Quarter.unitCircuitMultiplier .fourth)) (suffix : SourceOutputs.ToEnd lower)
    (index : Fin (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex lower.occurrence)).value
      suffix.chain.liftParameterVertices).length)
    {comparisonDepth : Nat} (word : ClockWord comparisonDepth) (time : Subdivision.Endpoint)
    (initial : PointFibre budget (rows.2.val.program time.parameter))
    (terminal : let edge := (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex lower.occurrence)).value
      suffix.chain.liftParameterVertices).get index.rev
      PointFibre budget (Affine.line edge.2 (edge.1 - edge.2) time.parameter * entry.base⁻¹)) :
    HEq (rows.prepareBottomComparisonColumn width width_eq row child sourceRead bottom actual lower suffix index
      word time initial terminal word word.first) initial := by
  have transport {first last : Canonical} (same : first = last) (value : PointFibre budget last) :
      HEq (Eq.mpr (congrArg (PointFibre budget) same) value) value := by
    cases same
    rfl
  unfold prepareBottomComparisonColumn
  apply HEq.trans (Column.ofValues_first_data _ _ _)
  apply HEq.trans (Column.prepareWithEnds _ _ _ _ _ _).property.1
  exact transport (rows.comparisonParameter_zero _ _ time) initial

/-- The prepared comparison column retains the complete supplied circuit fibre. -/
theorem prepareBottomComparisonColumn_last_data (rows : RowPair entry source moves) (width : Nat)
    (width_eq : width = 2 ^ chosenDepth) (row : Fin saved.entries.length) (child : Fin width)
    (sourceRead : source = saved.sourceIndex width width_eq row child)
    (bottom : (saved.entries[row.val]'row.isLt).2 = .bottom)
    {referenceDegree : Nat.Positive.RootDegree} {referenceTwo : 2 ≤ referenceDegree.value}
    (actual : Loop.Prepared referenceDegree referenceTwo)
    (lower : SourceOutputs actual (Quarter.unitCircuitMultiplier .fourth)) (suffix : SourceOutputs.ToEnd lower)
    (index : Fin (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex lower.occurrence)).value
      suffix.chain.liftParameterVertices).length)
    {comparisonDepth : Nat} (word : ClockWord comparisonDepth) (time : Subdivision.Endpoint)
    (initial : PointFibre budget (rows.2.val.program time.parameter))
    (terminal : let edge := (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex lower.occurrence)).value
      suffix.chain.liftParameterVertices).get index.rev
      PointFibre budget (Affine.line edge.2 (edge.1 - edge.2) time.parameter * entry.base⁻¹)) :
    HEq (rows.prepareBottomComparisonColumn width width_eq row child sourceRead bottom actual lower suffix index
      word time initial terminal word word.last) terminal := by
  have transport {first last : Canonical} (same : first = last) (value : PointFibre budget last) :
      HEq (Eq.mpr (congrArg (PointFibre budget) same) value) value := by
    cases same
    rfl
  unfold prepareBottomComparisonColumn
  apply HEq.trans (Column.ofValues_data _ _ _)
  apply HEq.trans (Column.prepareWithEnds _ _ _ _ _ _).property.2
  exact transport (rows.comparisonParameter_one _ _ time) terminal

/-- Prepare the first comparison column from the saved row fibre and supplied original circuit fibre. -/
def prepareBottomFirstColumn (rows : RowPair entry source moves) (width : Nat)
    (width_eq : width = 2 ^ chosenDepth) (row : Fin saved.entries.length) (child : Fin width)
    (sourceRead : source = saved.sourceIndex width width_eq row child)
    (bottom : (saved.entries[row.val]'row.isLt).2 = .bottom)
    {referenceDegree : Nat.Positive.RootDegree} {referenceTwo : 2 ≤ referenceDegree.value}
    (actual : Loop.Prepared referenceDegree referenceTwo)
    (lower : SourceOutputs actual (Quarter.unitCircuitMultiplier .fourth)) (suffix : SourceOutputs.ToEnd lower)
    (index : Fin (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex lower.occurrence)).value
      suffix.chain.liftParameterVertices).length)
    {comparisonDepth : Nat} (word : ClockWord comparisonDepth)
    (terminal : let edge := (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex lower.occurrence)).value
      suffix.chain.liftParameterVertices).get index.rev
      PointFibre budget (edge.2 * entry.base⁻¹)) :
    let edge := (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex lower.occurrence)).value
      suffix.chain.liftParameterVertices).get index.rev
    Column budget comparisonDepth (fun mix => rows.comparisonParameter edge.2 edge.1
      ⟨0, by constructor <;> decide⟩ mix) := by
  let edge := (Polygon.Chain.edges
    (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex lower.occurrence)).value
    suffix.chain.liftParameterVertices).get index.rev
  have pointRead : Affine.line edge.2 (edge.1 - edge.2) 0 * entry.base⁻¹ = edge.2 * entry.base⁻¹ :=
    congrArg (· * entry.base⁻¹) (Affine.Segment.line_segment_zero edge.2 edge.1)
  exact rows.prepareBottomComparisonColumn width width_eq row child sourceRead bottom actual lower suffix index word
    ⟨0, by constructor <;> decide⟩ rows.targetFirstFibre
    (Eq.mpr (congrArg (PointFibre budget) pointRead) terminal)

/-- Prepare the last comparison column from the saved row fibre and supplied original circuit fibre. -/
def prepareBottomLastColumn (rows : RowPair entry source moves) (width : Nat)
    (width_eq : width = 2 ^ chosenDepth) (row : Fin saved.entries.length) (child : Fin width)
    (sourceRead : source = saved.sourceIndex width width_eq row child)
    (bottom : (saved.entries[row.val]'row.isLt).2 = .bottom)
    {referenceDegree : Nat.Positive.RootDegree} {referenceTwo : 2 ≤ referenceDegree.value}
    (actual : Loop.Prepared referenceDegree referenceTwo)
    (lower : SourceOutputs actual (Quarter.unitCircuitMultiplier .fourth)) (suffix : SourceOutputs.ToEnd lower)
    (index : Fin (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex lower.occurrence)).value
      suffix.chain.liftParameterVertices).length)
    {comparisonDepth : Nat} (word : ClockWord comparisonDepth)
    (terminal : let edge := (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex lower.occurrence)).value
      suffix.chain.liftParameterVertices).get index.rev
      PointFibre budget (edge.1 * entry.base⁻¹)) :
    let edge := (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex lower.occurrence)).value
      suffix.chain.liftParameterVertices).get index.rev
    Column budget comparisonDepth (fun mix => rows.comparisonParameter edge.2 edge.1
      ⟨1, by constructor <;> decide⟩ mix) := by
  let edge := (Polygon.Chain.edges
    (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex lower.occurrence)).value
    suffix.chain.liftParameterVertices).get index.rev
  have pointRead : Affine.line edge.2 (edge.1 - edge.2) 1 * entry.base⁻¹ = edge.1 * entry.base⁻¹ :=
    congrArg (· * entry.base⁻¹) (Affine.Segment.line_segment_one edge.2 edge.1)
  exact rows.prepareBottomComparisonColumn width width_eq row child sourceRead bottom actual lower suffix index word
    ⟨1, by constructor <;> decide⟩ rows.targetLastFibre
    (Eq.mpr (congrArg (PointFibre budget) pointRead) terminal)

/-- The first comparison column retains its original row and circuit endpoint fibres. -/
theorem prepareBottomFirstColumn_data (rows : RowPair entry source moves) (width : Nat)
    (width_eq : width = 2 ^ chosenDepth) (row : Fin saved.entries.length) (child : Fin width)
    (sourceRead : source = saved.sourceIndex width width_eq row child)
    (bottom : (saved.entries[row.val]'row.isLt).2 = .bottom)
    {referenceDegree : Nat.Positive.RootDegree} {referenceTwo : 2 ≤ referenceDegree.value}
    (actual : Loop.Prepared referenceDegree referenceTwo)
    (lower : SourceOutputs actual (Quarter.unitCircuitMultiplier .fourth)) (suffix : SourceOutputs.ToEnd lower)
    (index : Fin (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex lower.occurrence)).value
      suffix.chain.liftParameterVertices).length)
    {comparisonDepth : Nat} (word : ClockWord comparisonDepth)
    (terminal : let edge := (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex lower.occurrence)).value
      suffix.chain.liftParameterVertices).get index.rev
      PointFibre budget (edge.2 * entry.base⁻¹)) :
    let column := rows.prepareBottomFirstColumn width width_eq row child sourceRead bottom
      actual lower suffix index word terminal
    HEq (column word word.first) rows.targetFirstFibre ∧ HEq (column word word.last) terminal := by
  let edge := (Polygon.Chain.edges
    (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex lower.occurrence)).value
    suffix.chain.liftParameterVertices).get index.rev
  have pointRead : Affine.line edge.2 (edge.1 - edge.2) 0 * entry.base⁻¹ = edge.2 * entry.base⁻¹ :=
    congrArg (· * entry.base⁻¹) (Affine.Segment.line_segment_zero edge.2 edge.1)
  let retagged := Eq.mpr (congrArg (PointFibre budget) pointRead) terminal
  have retained : HEq retagged terminal := by
    have transport {a b : Canonical} (same : a = b) (value : PointFibre budget b) :
        HEq (Eq.mpr (congrArg (PointFibre budget) same) value) value := by
      cases same
      rfl
    exact transport pointRead terminal
  exact ⟨rows.prepareBottomComparisonColumn_first_data width width_eq row child sourceRead bottom
      actual lower suffix index word ⟨0, by constructor <;> decide⟩ rows.targetFirstFibre retagged,
    (rows.prepareBottomComparisonColumn_last_data width width_eq row child sourceRead bottom
      actual lower suffix index word ⟨0, by constructor <;> decide⟩ rows.targetFirstFibre retagged).trans retained⟩

/-- The last comparison column retains its original row and circuit endpoint fibres. -/
theorem prepareBottomLastColumn_data (rows : RowPair entry source moves) (width : Nat)
    (width_eq : width = 2 ^ chosenDepth) (row : Fin saved.entries.length) (child : Fin width)
    (sourceRead : source = saved.sourceIndex width width_eq row child)
    (bottom : (saved.entries[row.val]'row.isLt).2 = .bottom)
    {referenceDegree : Nat.Positive.RootDegree} {referenceTwo : 2 ≤ referenceDegree.value}
    (actual : Loop.Prepared referenceDegree referenceTwo)
    (lower : SourceOutputs actual (Quarter.unitCircuitMultiplier .fourth)) (suffix : SourceOutputs.ToEnd lower)
    (index : Fin (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex lower.occurrence)).value
      suffix.chain.liftParameterVertices).length)
    {comparisonDepth : Nat} (word : ClockWord comparisonDepth)
    (terminal : let edge := (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex lower.occurrence)).value
      suffix.chain.liftParameterVertices).get index.rev
      PointFibre budget (edge.1 * entry.base⁻¹)) :
    let column := rows.prepareBottomLastColumn width width_eq row child sourceRead bottom
      actual lower suffix index word terminal
    HEq (column word word.first) rows.targetLastFibre ∧ HEq (column word word.last) terminal := by
  let edge := (Polygon.Chain.edges
    (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex lower.occurrence)).value
    suffix.chain.liftParameterVertices).get index.rev
  have pointRead : Affine.line edge.2 (edge.1 - edge.2) 1 * entry.base⁻¹ = edge.1 * entry.base⁻¹ :=
    congrArg (· * entry.base⁻¹) (Affine.Segment.line_segment_one edge.2 edge.1)
  let retagged := Eq.mpr (congrArg (PointFibre budget) pointRead) terminal
  have retained : HEq retagged terminal := by
    have transport {a b : Canonical} (same : a = b) (value : PointFibre budget b) :
        HEq (Eq.mpr (congrArg (PointFibre budget) same) value) value := by
      cases same
      rfl
    exact transport pointRead terminal
  exact ⟨rows.prepareBottomComparisonColumn_first_data width width_eq row child sourceRead bottom
      actual lower suffix index word ⟨1, by constructor <;> decide⟩ rows.targetLastFibre retagged,
    (rows.prepareBottomComparisonColumn_last_data width width_eq row child sourceRead bottom
      actual lower suffix index word ⟨1, by constructor <;> decide⟩ rows.targetLastFibre retagged).trans retained⟩

/-- Prepare the original bottom-row and terminal-suffix comparison grid with its retained endpoint columns.

The selected suffix edge and native occurrence derive the full scalar
band internally. The original word and both complete supplied endpoint
columns pass directly to the existing fibre-grid constructor.
-/
def prepareBottomComparisonGrid (rows : RowPair entry source moves) (width : Nat)
    (width_eq : width = 2 ^ chosenDepth) (row : Fin saved.entries.length) (child : Fin width)
    (sourceRead : source = saved.sourceIndex width width_eq row child)
    (bottom : (saved.entries[row.val]'row.isLt).2 = .bottom)
    {referenceDegree : Nat.Positive.RootDegree} {referenceTwo : 2 ≤ referenceDegree.value}
    (actual : Loop.Prepared referenceDegree referenceTwo)
    (lower : SourceOutputs actual (Quarter.unitCircuitMultiplier .fourth)) (suffix : SourceOutputs.ToEnd lower)
    (index : Fin (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex lower.occurrence)).value
      suffix.chain.liftParameterVertices).length)
    {comparisonDepth : Nat} (word : ClockWord comparisonDepth)
    (first : let edge := (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex lower.occurrence)).value
      suffix.chain.liftParameterVertices).get index.rev
      Column budget comparisonDepth (fun mix => rows.comparisonParameter edge.2 edge.1
        ⟨0, by constructor <;> decide⟩ mix))
    (last : let edge := (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex lower.occurrence)).value
      suffix.chain.liftParameterVertices).get index.rev
      Column budget comparisonDepth (fun mix => rows.comparisonParameter edge.2 edge.1
        ⟨1, by constructor <;> decide⟩ mix)) :
    let edge := (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex lower.occurrence)).value
      suffix.chain.liftParameterVertices).get index.rev
    FibreGrid budget comparisonDepth (rows.comparisonParameter edge.2 edge.1) first last := by
  let edge := (Polygon.Chain.edges
    (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex lower.occurrence)).value
    suffix.chain.liftParameterVertices).get index.rev
  have bounds (time mix : Subdivision.Endpoint) :
      entry.floor ≤ normSq (rows.comparisonParameter edge.2 edge.1 time mix) ∧
        normSq (rows.comparisonParameter edge.2 edge.1 time mix) ≤ budget.upper := by
    have paid := rows.target_native_reversed_lower_bounds width width_eq row child sourceRead bottom
      actual lower suffix index time.inside time.inside mix.inside
    exact ⟨paid.1, paid.2.trans_eq budget.upper_eq.symm⟩
  exact FibreGrid.prepare budget (rows.comparisonParameter edge.2 edge.1) word first last bounds

/-- Prepare the original bottom-row comparison grid with independent retained clock edges.

The native row and the supplied original reversed suffix edge determine the
parameter bounds. The edge, cached inverse and chord direction, both boundary
columns and the actual word are supplied values passed to the grid.
-/
def prepareClockedBottomComparisonGrid (rows : RowPair entry source moves) (width : Nat)
    (width_eq : width = 2 ^ chosenDepth) (row : Fin saved.entries.length) (child : Fin width)
    (sourceRead : source = saved.sourceIndex width width_eq row child)
    (bottom : (saved.entries[row.val]'row.isLt).2 = .bottom)
    {referenceDegree : Nat.Positive.RootDegree} {referenceTwo : 2 ≤ referenceDegree.value}
    (actual : Loop.Prepared referenceDegree referenceTwo)
    (lower : SourceOutputs actual (Quarter.unitCircuitMultiplier .fourth)) (suffix : SourceOutputs.ToEnd lower)
    (index : Fin (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex lower.occurrence)).value
      suffix.chain.liftParameterVertices).length)
    (edge : Canonical × Canonical) (edgeRead : edge = (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex lower.occurrence)).value
      suffix.chain.liftParameterVertices).get index.rev)
    (inverse : Canonical) (inverseRead : inverse = entry.base⁻¹) (delta : Canonical)
    (deltaRead : delta = edge.1 - edge.2)
    (nativeClock circuitClock : Subdivision.ParameterEdge) {comparisonDepth : Nat}
    (word : ClockWord comparisonDepth)
    (first : Column budget comparisonDepth (fun mix => rows.comparisonParameterWithClocks edge.2 inverse delta
        nativeClock circuitClock Subdivision.Endpoint.first mix))
    (last : Column budget comparisonDepth (fun mix => rows.comparisonParameterWithClocks edge.2 inverse delta
        nativeClock circuitClock Subdivision.Endpoint.last mix)) :
    {value : FibreGrid budget comparisonDepth
      (rows.comparisonParameterWithClocks edge.2 inverse delta nativeClock circuitClock) first last //
      value.word = word} := by
  have bounds (time mix : Subdivision.Endpoint) :
      entry.floor ≤ normSq (rows.comparisonParameterWithClocks edge.2 inverse delta nativeClock circuitClock time mix) ∧
        normSq (rows.comparisonParameterWithClocks edge.2 inverse delta nativeClock circuitClock time mix) ≤
          budget.upper := by
    have paid := rows.target_native_reversed_lower_clock_bounds width width_eq row child sourceRead bottom
      actual lower suffix index edge edgeRead inverse inverseRead delta deltaRead nativeClock circuitClock time mix
    exact ⟨paid.1, paid.2.trans_eq budget.upper_eq.symm⟩
  let parameterAt := rows.comparisonParameterWithClocks edge.2 inverse delta nativeClock circuitClock
  let result := FibreGrid.prepare budget parameterAt word first last bounds
  exact ⟨result, FibreGrid.prepare_word budget parameterAt word first last bounds⟩

/-- Prepare the clocked comparison moves on the supplied grid and boundary-move columns.

The supplied original suffix edge and its search pay this exact grid depth.
Both supplied column-move vectors are retagged through the saved word equality,
and their complete ordered actions remain the returned boundary actions.
-/
def prepareClockedBottomComparisonMoves (rows : RowPair entry source moves)
    (reciprocalScale : Fraction.Rational)
    (scaleRead : reciprocalScale = inverseSlope bank.ambient.normSqBound (bank.radius ^ 2) 1 *
      normSq ((occurrences.get source).key.2 - (occurrences.get source).key.1))
    {referenceDegree : Nat.Positive.RootDegree} {referenceTwo : 2 ≤ referenceDegree.value}
    (actual : Loop.Prepared referenceDegree referenceTwo)
    (lower : SourceOutputs actual (Quarter.unitCircuitMultiplier .fourth)) (suffix : SourceOutputs.ToEnd lower)
    (index : Fin (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex lower.occurrence)).value
      suffix.chain.liftParameterVertices).length)
    (edge : Canonical × Canonical) (edgeRead : edge = (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex lower.occurrence)).value
      suffix.chain.liftParameterVertices).get index.rev)
    (inverse : Canonical) (inverseRead : inverse = entry.base⁻¹) (delta : Canonical)
    (deltaRead : delta = edge.1 - edge.2)
    (nativeClock circuitClock : Subdivision.ParameterEdge) {initial comparisonDepth : Nat}
    (clocks : Search.Selection (entry.comparisonClockCoefficient source reciprocalScale edge.2 edge.1)
      initial budget.bound)
    (later : clocks.stage ≤ comparisonDepth) (word : ClockWord comparisonDepth)
    (first : Column budget comparisonDepth (fun mix => rows.comparisonParameterWithClocks edge.2 inverse delta
        nativeClock circuitClock Subdivision.Endpoint.first mix))
    (last : Column budget comparisonDepth (fun mix => rows.comparisonParameterWithClocks edge.2 inverse delta
        nativeClock circuitClock Subdivision.Endpoint.last mix))
    (grid : FibreGrid budget comparisonDepth
        (rows.comparisonParameterWithClocks edge.2 inverse delta nativeClock circuitClock) first last)
    (gridWord : grid.word = word)
    (parts : FibreGrid.ClockEdges comparisonDepth)
    (firstMoves : FibreGrid.ColumnMoves word parts _ first)
    (lastMoves : FibreGrid.ColumnMoves word parts _ last) :
    {value : FibreGrid.Moves grid //
      (∀ label, (value.column value.original.word.first).forward label =
        (FibreGrid.ColumnMoves.matching word parts firstMoves).forward label) ∧
      (∀ label, (value.column value.original.word.last).forward label =
        (FibreGrid.ColumnMoves.matching word parts lastMoves).forward label)} := by
  let firstAtGrid := FibreGrid.ColumnMoves.atWord gridWord.symm parts _ _ firstMoves
  let lastAtGrid := FibreGrid.ColumnMoves.atWord gridWord.symm parts _ _ lastMoves
  have circuitBound {time : Fraction.Rational} (inside : 0 ≤ time ∧ time ≤ 1) :
      normSq (Affine.line edge.2 (edge.1 - edge.2) time) ≤ 1 :=
    Eq.mpr (congrArg (fun value : Canonical × Canonical =>
      normSq (Affine.line value.2 (value.1 - value.2) time) ≤ 1) edgeRead)
      (lower.toEnd_reversed_chord_norm_le suffix index inside)
  have small := rows.comparisonParameterWithClocks_cell_small reciprocalScale scaleRead edge.2 edge.1
    inverse delta inverseRead deltaRead circuitBound
    nativeClock circuitClock clocks comparisonDepth later
  let result := FibreGrid.prepareWithColumns grid parts firstAtGrid lastAtGrid small
  have firstRead (label : Fin parameterDegree.value) :
      (result.column result.original.word.first).forward label =
        (FibreGrid.ColumnMoves.matching word parts firstMoves).forward label :=
    (FibreGrid.prepareWithColumns_first_column grid parts firstAtGrid lastAtGrid small label).trans
      (FibreGrid.ColumnMoves.atWord_matching gridWord.symm parts _ _ firstMoves label)
  have lastRead (label : Fin parameterDegree.value) :
      (result.column result.original.word.last).forward label =
        (FibreGrid.ColumnMoves.matching word parts lastMoves).forward label :=
    (FibreGrid.prepareWithColumns_last_column grid parts firstAtGrid lastAtGrid small label).trans
      (FibreGrid.ColumnMoves.atWord_matching gridWord.symm parts _ _ lastMoves label)
  exact ⟨result, firstRead, lastRead⟩

/-- Prepare the first bottom comparison grid with its original fixed anchor column.

The first reversed suffix edge and first native occurrence share the same
reciprocal anchor. The supplied cached anchor is reused for the whole
first column; the last column remains the supplied original value.
-/
def prepareFirstBottomComparisonGrid (rows : RowPair entry source moves) (width : Nat)
    (width_eq : width = 2 ^ chosenDepth) (row : Fin saved.entries.length) (child : Fin width)
    (sourceRead : source = saved.sourceIndex width width_eq row child)
    (sourceFirst : source = occurrences.firstSource)
    (bottom : (saved.entries[row.val]'row.isLt).2 = .bottom)
    (anchor : {value : PointFibre budget (rows.2.val.program 0) // value = rows.targetFirstFibre})
    {referenceDegree : Nat.Positive.RootDegree} {referenceTwo : 2 ≤ referenceDegree.value}
    (actual : Loop.Prepared referenceDegree referenceTwo)
    (lower : SourceOutputs actual (Quarter.unitCircuitMultiplier .fourth)) (suffix : SourceOutputs.ToEnd lower)
    (index : Fin (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex lower.occurrence)).value
      suffix.chain.liftParameterVertices).length) (firstIndex : index.val = 0)
    {comparisonDepth : Nat} (word : ClockWord comparisonDepth)
    (lastColumn : let edge := (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex lower.occurrence)).value
      suffix.chain.liftParameterVertices).get index.rev
      Column budget comparisonDepth (fun mix => rows.comparisonParameter edge.2 edge.1
        ⟨1, by constructor <;> decide⟩ mix)) :
    let edge := (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex lower.occurrence)).value
      suffix.chain.liftParameterVertices).get index.rev
    let anchorColumn := rows.firstSuffixAnchorColumn sourceFirst anchor actual lower suffix index firstIndex
      (comparisonDepth := comparisonDepth)
    FibreGrid budget comparisonDepth (rows.comparisonParameter edge.2 edge.1) anchorColumn lastColumn := by
  let edge := (Polygon.Chain.edges
    (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex lower.occurrence)).value
    suffix.chain.liftParameterVertices).get index.rev
  let anchorColumn : Column budget comparisonDepth (fun mix => rows.comparisonParameter edge.2 edge.1
      ⟨0, by constructor <;> decide⟩ mix) :=
    Column.constant _ anchor.val
      (fun mix => rows.firstSuffix_anchor_parameter sourceFirst actual lower suffix index firstIndex mix)
  exact rows.prepareBottomComparisonGrid width width_eq row child sourceRead bottom
    actual lower suffix index word anchorColumn lastColumn

/-- Prepare the final bottom comparison grid with its original fixed bottom-right column.

The final reversed suffix edge and the saved native bottom-right row
share their reciprocal endpoint. The supplied cached row fibre is reused
throughout the last column; the first column remains the supplied value.
-/
def prepareLastBottomComparisonGrid (rows : RowPair entry source moves) (row : saved.BottomRightRow)
    (width : Nat) (width_eq : width = 2 ^ chosenDepth) (sourceRead : source = row.source width width_eq)
    (corner : {value : PointFibre budget (rows.2.val.program 1) // value = rows.targetLastFibre})
    {referenceDegree : Nat.Positive.RootDegree} {referenceTwo : 2 ≤ referenceDegree.value}
    (actual : Loop.Prepared referenceDegree referenceTwo)
    (lower : SourceOutputs actual (Quarter.unitCircuitMultiplier .fourth)) (suffix : SourceOutputs.ToEnd lower)
    (index : Fin (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex lower.occurrence)).value
      suffix.chain.liftParameterVertices).length)
    (lastIndex : index.val + 1 = (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex lower.occurrence)).value
      suffix.chain.liftParameterVertices).length) {comparisonDepth : Nat} (word : ClockWord comparisonDepth)
    (firstColumn : let edge := (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex lower.occurrence)).value
      suffix.chain.liftParameterVertices).get index.rev
      Column budget comparisonDepth (fun mix => rows.comparisonParameter edge.2 edge.1
        ⟨0, by constructor <;> decide⟩ mix)) :
    let edge := (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex lower.occurrence)).value
      suffix.chain.liftParameterVertices).get index.rev
    let cornerColumn := rows.lastSuffixBottomRightColumn row width width_eq sourceRead corner
      actual lower suffix index lastIndex (comparisonDepth := comparisonDepth)
    FibreGrid budget comparisonDepth (rows.comparisonParameter edge.2 edge.1) firstColumn cornerColumn := by
  have positive : 0 < width := width_eq.symm ▸ Nat.two_pow_pos chosenDepth
  let child : Fin width := ⟨width - 1, Nat.sub_lt positive (by decide : 0 < 1)⟩
  let edge := (Polygon.Chain.edges
    (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex lower.occurrence)).value
    suffix.chain.liftParameterVertices).get index.rev
  let cornerColumn : Column budget comparisonDepth (fun mix => rows.comparisonParameter edge.2 edge.1
      ⟨1, by constructor <;> decide⟩ mix) :=
    Column.constant _ corner.val
      (fun mix => rows.lastSuffix_bottomRight_parameter row width width_eq sourceRead
        actual lower suffix index lastIndex mix)
  exact rows.prepareBottomComparisonGrid width width_eq row.val child sourceRead row.property.1
    actual lower suffix index word firstColumn cornerColumn

/-- The actual reversed midpoint-to-lower chord and native right row stay apart at their original radicand scale.

The same saved interval and reversed edge feed the normalized comparison.
The resulting floor uses the original reflection's cached reciprocal and
retains both interpolation clocks.
-/
theorem target_native_reversed_right_unscaled (rows : RowPair entry source moves) (width : Nat)
    (width_eq : width = 2 ^ chosenDepth) (row : Fin saved.entries.length) (child : Fin width)
    (sourceRead : source = saved.sourceIndex width width_eq row child)
    (right : (saved.entries[row.val]'row.isLt).2 = .right)
    {referenceDegree : Nat.Positive.RootDegree} {referenceTwo : 2 ≤ referenceDegree.value}
    (actual : Loop.Prepared referenceDegree referenceTwo)
    (middle : SourceOutputs actual (Quarter.unitCircuitMultiplier .third))
    (lower : SourceOutputs actual (Quarter.unitCircuitMultiplier .fourth))
    (ordered : middle.occurrence.val ≤ lower.occurrence.val)
    (interval : UnitChain.EdgeEntries.Interval actual.frames.chain.val actual.frames.chainEntries actual.frames.last
      actual.path.1.edges (actual.frames.chainIndex middle.occurrence)
        (actual.frames.chainIndex lower.occurrence) ordered)
    (index : Fin (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex middle.occurrence)).value
      interval.chain.liftParameterVertices).length)
    (time : Fraction.Rational) {circuitTime mix : Fraction.Rational}
    (circuitUnit : 0 ≤ circuitTime ∧ circuitTime ≤ 1) (mixUnit : 0 ≤ mix ∧ mix ≤ 1) :
    let edge := (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex middle.occurrence)).value
      interval.chain.liftParameterVertices).get index.rev
    (1 / 2 : Fraction.Rational) * entry.reciprocal ≤ normSq
      (Affine.line (rows.2.val.program time)
        (Affine.line edge.2 (edge.1 - edge.2) circuitTime * entry.base⁻¹ - rows.2.val.program time) mix) := by
  let edge := (Polygon.Chain.edges
    (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex middle.occurrence)).value
    interval.chain.liftParameterVertices).get index.rev
  exact (rows.target_native_unscaled_lower (Affine.line edge.2 (edge.1 - edge.2) circuitTime) time mix
    (rows.target_native_reversed_right_chord_lower width width_eq row child sourceRead right
      actual middle lower ordered interval index time circuitUnit mixUnit)).2

/-- The actual reversed upper-to-midpoint chord and native top row stay apart at their original radicand scale.

The same saved interval and reversed edge feed the normalized comparison.
The resulting floor uses the original reflection's cached reciprocal and
retains both interpolation clocks.
-/
theorem target_native_reversed_top_unscaled (rows : RowPair entry source moves) (width : Nat)
    (width_eq : width = 2 ^ chosenDepth) (row : Fin saved.entries.length) (child : Fin width)
    (sourceRead : source = saved.sourceIndex width width_eq row child)
    (top : (saved.entries[row.val]'row.isLt).2 = .top)
    {referenceDegree : Nat.Positive.RootDegree} {referenceTwo : 2 ≤ referenceDegree.value}
    (actual : Loop.Prepared referenceDegree referenceTwo)
    (upper : SourceOutputs actual (Quarter.unitCircuitMultiplier .second))
    (middle : SourceOutputs actual (Quarter.unitCircuitMultiplier .third))
    (ordered : upper.occurrence.val ≤ middle.occurrence.val)
    (interval : UnitChain.EdgeEntries.Interval actual.frames.chain.val actual.frames.chainEntries actual.frames.last
      actual.path.1.edges (actual.frames.chainIndex upper.occurrence)
        (actual.frames.chainIndex middle.occurrence) ordered)
    (index : Fin (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex upper.occurrence)).value
      interval.chain.liftParameterVertices).length)
    (time : Fraction.Rational) {circuitTime mix : Fraction.Rational}
    (circuitUnit : 0 ≤ circuitTime ∧ circuitTime ≤ 1) (mixUnit : 0 ≤ mix ∧ mix ≤ 1) :
    let edge := (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex upper.occurrence)).value
      interval.chain.liftParameterVertices).get index.rev
    (1 / 2 : Fraction.Rational) * entry.reciprocal ≤ normSq
      (Affine.line (rows.2.val.program time)
        (Affine.line edge.2 (edge.1 - edge.2) circuitTime * entry.base⁻¹ - rows.2.val.program time) mix) := by
  let edge := (Polygon.Chain.edges
    (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex upper.occurrence)).value
    interval.chain.liftParameterVertices).get index.rev
  exact (rows.target_native_unscaled_lower (Affine.line edge.2 (edge.1 - edge.2) circuitTime) time mix
    (rows.target_native_reversed_top_chord_lower width width_eq row child sourceRead top
      actual upper middle ordered interval index time circuitUnit mixUnit)).2

/-- The actual reversed zero-to-upper chord and native left row stay apart at their original radicand scale.

The same saved interval and reversed edge feed the normalized comparison.
The resulting floor uses the original reflection's cached reciprocal and
retains both interpolation clocks.
-/
theorem target_native_reversed_left_unscaled (rows : RowPair entry source moves) (width : Nat)
    (width_eq : width = 2 ^ chosenDepth) (row : Fin saved.entries.length) (child : Fin width)
    (sourceRead : source = saved.sourceIndex width width_eq row child)
    (left : (saved.entries[row.val]'row.isLt).2 = .left)
    {referenceDegree : Nat.Positive.RootDegree} {referenceTwo : 2 ≤ referenceDegree.value}
    (actual : Loop.Prepared referenceDegree referenceTwo)
    (upper : SourceOutputs actual (Quarter.unitCircuitMultiplier .second)) (interval : SourceOutputs.FromZero upper)
    (index : Fin (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex actual.frames.zero)).value
      interval.chain.liftParameterVertices).length)
    (time : Fraction.Rational) {circuitTime mix : Fraction.Rational}
    (circuitUnit : 0 ≤ circuitTime ∧ circuitTime ≤ 1) (mixUnit : 0 ≤ mix ∧ mix ≤ 1) :
    let edge := (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex actual.frames.zero)).value
      interval.chain.liftParameterVertices).get index.rev
    (1 / 2 : Fraction.Rational) * entry.reciprocal ≤ normSq
      (Affine.line (rows.2.val.program time)
        (Affine.line edge.2 (edge.1 - edge.2) circuitTime * entry.base⁻¹ - rows.2.val.program time) mix) := by
  let edge := (Polygon.Chain.edges
    (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex actual.frames.zero)).value
    interval.chain.liftParameterVertices).get index.rev
  exact (rows.target_native_unscaled_lower (Affine.line edge.2 (edge.1 - edge.2) circuitTime) time mix
    (rows.target_native_reversed_left_chord_lower width width_eq row child sourceRead left
      actual upper interval index time circuitUnit mixUnit)).2

/-- The saved budget bounds the original right-row and reversed midpoint-to-lower comparison. -/
theorem target_native_reversed_right_bounds (rows : RowPair entry source moves) (width : Nat)
    (width_eq : width = 2 ^ chosenDepth) (row : Fin saved.entries.length) (child : Fin width)
    (sourceRead : source = saved.sourceIndex width width_eq row child)
    (right : (saved.entries[row.val]'row.isLt).2 = .right)
    {referenceDegree : Nat.Positive.RootDegree} {referenceTwo : 2 ≤ referenceDegree.value}
    (actual : Loop.Prepared referenceDegree referenceTwo)
    (middle : SourceOutputs actual (Quarter.unitCircuitMultiplier .third))
    (lower : SourceOutputs actual (Quarter.unitCircuitMultiplier .fourth))
    (ordered : middle.occurrence.val ≤ lower.occurrence.val)
    (interval : UnitChain.EdgeEntries.Interval actual.frames.chain.val actual.frames.chainEntries actual.frames.last
      actual.path.1.edges (actual.frames.chainIndex middle.occurrence)
        (actual.frames.chainIndex lower.occurrence) ordered)
    (index : Fin (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex middle.occurrence)).value
      interval.chain.liftParameterVertices).length)
    {time circuitTime mix : Fraction.Rational}
    (timeUnit : 0 ≤ time ∧ time ≤ 1) (circuitUnit : 0 ≤ circuitTime ∧ circuitTime ≤ 1)
    (mixUnit : 0 ≤ mix ∧ mix ≤ 1) :
    let edge := (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex middle.occurrence)).value
      interval.chain.liftParameterVertices).get index.rev
    entry.floor ≤ normSq (Affine.line (rows.2.val.program time)
      (Affine.line edge.2 (edge.1 - edge.2) circuitTime * entry.base⁻¹ - rows.2.val.program time) mix) ∧
    normSq (Affine.line (rows.2.val.program time)
      (Affine.line edge.2 (edge.1 - edge.2) circuitTime * entry.base⁻¹ - rows.2.val.program time) mix) ≤
      entry.ceiling := by
  let edge := (Polygon.Chain.edges
    (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex middle.occurrence)).value
    interval.chain.liftParameterVertices).get index.rev
  exact rows.target_native_budget_bounds (Affine.line edge.2 (edge.1 - edge.2) circuitTime)
    timeUnit mixUnit
    (rows.target_native_reversed_right_chord_lower width width_eq row child sourceRead right
      actual middle lower ordered interval index time circuitUnit mixUnit)
    (SourceOutputs.interval_reversed_chord_norm_le _ _ ordered interval index circuitUnit)

/-- The saved budget bounds the original top-row and reversed upper-to-midpoint comparison. -/
theorem target_native_reversed_top_bounds (rows : RowPair entry source moves) (width : Nat)
    (width_eq : width = 2 ^ chosenDepth) (row : Fin saved.entries.length) (child : Fin width)
    (sourceRead : source = saved.sourceIndex width width_eq row child)
    (top : (saved.entries[row.val]'row.isLt).2 = .top)
    {referenceDegree : Nat.Positive.RootDegree} {referenceTwo : 2 ≤ referenceDegree.value}
    (actual : Loop.Prepared referenceDegree referenceTwo)
    (upper : SourceOutputs actual (Quarter.unitCircuitMultiplier .second))
    (middle : SourceOutputs actual (Quarter.unitCircuitMultiplier .third))
    (ordered : upper.occurrence.val ≤ middle.occurrence.val)
    (interval : UnitChain.EdgeEntries.Interval actual.frames.chain.val actual.frames.chainEntries actual.frames.last
      actual.path.1.edges (actual.frames.chainIndex upper.occurrence)
        (actual.frames.chainIndex middle.occurrence) ordered)
    (index : Fin (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex upper.occurrence)).value
      interval.chain.liftParameterVertices).length)
    {time circuitTime mix : Fraction.Rational}
    (timeUnit : 0 ≤ time ∧ time ≤ 1) (circuitUnit : 0 ≤ circuitTime ∧ circuitTime ≤ 1)
    (mixUnit : 0 ≤ mix ∧ mix ≤ 1) :
    let edge := (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex upper.occurrence)).value
      interval.chain.liftParameterVertices).get index.rev
    entry.floor ≤ normSq (Affine.line (rows.2.val.program time)
      (Affine.line edge.2 (edge.1 - edge.2) circuitTime * entry.base⁻¹ - rows.2.val.program time) mix) ∧
    normSq (Affine.line (rows.2.val.program time)
      (Affine.line edge.2 (edge.1 - edge.2) circuitTime * entry.base⁻¹ - rows.2.val.program time) mix) ≤
      entry.ceiling := by
  let edge := (Polygon.Chain.edges
    (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex upper.occurrence)).value
    interval.chain.liftParameterVertices).get index.rev
  exact rows.target_native_budget_bounds (Affine.line edge.2 (edge.1 - edge.2) circuitTime)
    timeUnit mixUnit
    (rows.target_native_reversed_top_chord_lower width width_eq row child sourceRead top
      actual upper middle ordered interval index time circuitUnit mixUnit)
    (SourceOutputs.interval_reversed_chord_norm_le _ _ ordered interval index circuitUnit)

/-- The saved budget bounds the original left-row and reversed zero-to-upper comparison. -/
theorem target_native_reversed_left_bounds (rows : RowPair entry source moves) (width : Nat)
    (width_eq : width = 2 ^ chosenDepth) (row : Fin saved.entries.length) (child : Fin width)
    (sourceRead : source = saved.sourceIndex width width_eq row child)
    (left : (saved.entries[row.val]'row.isLt).2 = .left)
    {referenceDegree : Nat.Positive.RootDegree} {referenceTwo : 2 ≤ referenceDegree.value}
    (actual : Loop.Prepared referenceDegree referenceTwo)
    (upper : SourceOutputs actual (Quarter.unitCircuitMultiplier .second)) (interval : SourceOutputs.FromZero upper)
    (index : Fin (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex actual.frames.zero)).value
      interval.chain.liftParameterVertices).length)
    {time circuitTime mix : Fraction.Rational}
    (timeUnit : 0 ≤ time ∧ time ≤ 1) (circuitUnit : 0 ≤ circuitTime ∧ circuitTime ≤ 1)
    (mixUnit : 0 ≤ mix ∧ mix ≤ 1) :
    let edge := (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex actual.frames.zero)).value
      interval.chain.liftParameterVertices).get index.rev
    entry.floor ≤ normSq (Affine.line (rows.2.val.program time)
      (Affine.line edge.2 (edge.1 - edge.2) circuitTime * entry.base⁻¹ - rows.2.val.program time) mix) ∧
    normSq (Affine.line (rows.2.val.program time)
      (Affine.line edge.2 (edge.1 - edge.2) circuitTime * entry.base⁻¹ - rows.2.val.program time) mix) ≤
      entry.ceiling := by
  let edge := (Polygon.Chain.edges
    (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex actual.frames.zero)).value
    interval.chain.liftParameterVertices).get index.rev
  exact rows.target_native_budget_bounds (Affine.line edge.2 (edge.1 - edge.2) circuitTime)
    timeUnit mixUnit
    (rows.target_native_reversed_left_chord_lower width width_eq row child sourceRead left
      actual upper interval index time circuitUnit mixUnit)
    (SourceOutputs.interval_reversed_chord_norm_le _ _ (Nat.zero_le _) interval index circuitUnit)

end RowPair

namespace Perimeter

open ReciprocalChordSampling.HomotopyPayment

variable {entry : ReciprocalReflection occurrences} {parameterDegree : Nat.Positive.RootDegree}
  {budget : Preparation.Budget entry.floor entry.ceiling parameterDegree}
  {scales : DependentVector fun index : Fin saved.keys.length =>
    {value : Fraction.Rational // value = inverseSlope bank.ambient.normSqBound (bank.radius ^ 2) 1 *
      normSq ((occurrences.get (sourceAt index)).key.2 - (occurrences.get (sourceAt index)).key.1)}}
  {required : DependentVector fun _ : Fin saved.keys.length => Nat}
  {physical : DependentVector fun index : Fin saved.keys.length =>
    {value : Canonical // value = (occurrences.get (sourceAt index)).point 0}}
  {first : DependentVector fun index : Fin saved.keys.length =>
    PointFibre budget (((occurrences.get (sourceAt index)).point 0)⁻¹)} {initial : Nat}

/-- Adjacent native rows with joined circuit clocks have the same comparison seam.

The native clocks reach the original row endpoints, while the circuit
clocks share their boundary endpoint. Both sides use the same supplied
edge endpoint, inverse and direction.
-/
theorem clocked_adjacent_parameter (value : Perimeter entry budget scales required physical first initial)
    (index : Fin saved.keys.length) (edge : Canonical × Canonical) (inverse delta : Canonical)
    (nativeClock nextNativeClock circuitClock nextCircuitClock : Subdivision.ParameterEdge)
    (nativeEndpoints : nativeClock.right = Subdivision.Endpoint.last ∧
      nextNativeClock.left = Subdivision.Endpoint.first)
    (circuitJoin : circuitClock.right = nextCircuitClock.left) (mix : Subdivision.Endpoint) :
    let next := Fin.Cyclic.Successor.cyclicSuccessor saved.keys_positive index
    (value.rows.get index).comparisonParameterWithClocks edge.2 inverse delta nativeClock circuitClock
        Subdivision.Endpoint.last mix =
      (value.rows.get next).comparisonParameterWithClocks edge.2 inverse delta nextNativeClock nextCircuitClock
        Subdivision.Endpoint.first mix := by
  let next := Fin.Cyclic.Successor.cyclicSuccessor saved.keys_positive index
  have nativeLeft := nativeClock.interpolate_one Subdivision.Endpoint.last.inside
  have nativeRight := nextNativeClock.interpolate_zero Subdivision.Endpoint.first.inside
  have circuitLeft := circuitClock.interpolate_one Subdivision.Endpoint.last.inside
  have circuitRight := nextCircuitClock.interpolate_zero Subdivision.Endpoint.first.inside
  have native := value.target_adjacent_program index
  have circuit :
      (circuitClock.interpolate 1 Subdivision.Endpoint.last.inside).parameter =
        (nextCircuitClock.interpolate 0 Subdivision.Endpoint.first.inside).parameter :=
    congrArg Subdivision.Endpoint.parameter (circuitLeft.trans (circuitJoin.trans circuitRight.symm))
  change Affine.line
      ((value.rows.get index).2.val.program (nativeClock.interpolate 1 Subdivision.Endpoint.last.inside).parameter)
      (Affine.line edge.2 delta (circuitClock.interpolate 1 Subdivision.Endpoint.last.inside).parameter * inverse -
        (value.rows.get index).2.val.program (nativeClock.interpolate 1 Subdivision.Endpoint.last.inside).parameter)
      mix.parameter =
    Affine.line
      ((value.rows.get next).2.val.program (nextNativeClock.interpolate 0 Subdivision.Endpoint.first.inside).parameter)
      (Affine.line edge.2 delta (nextCircuitClock.interpolate 0 Subdivision.Endpoint.first.inside).parameter * inverse -
        (value.rows.get next).2.val.program (nextNativeClock.interpolate 0 Subdivision.Endpoint.first.inside).parameter)
      mix.parameter
  have nativeRead :
      (value.rows.get index).2.val.program (nativeClock.interpolate 1 Subdivision.Endpoint.last.inside).parameter =
        (value.rows.get next).2.val.program
          (nextNativeClock.interpolate 0 Subdivision.Endpoint.first.inside).parameter :=
    (congrArg (fun endpoint => (value.rows.get index).2.val.program endpoint.parameter)
      (nativeLeft.trans nativeEndpoints.1)).trans
      (native.trans (congrArg (fun endpoint => (value.rows.get next).2.val.program endpoint.parameter)
        (nativeRight.trans nativeEndpoints.2)).symm)
  exact congrArg₂ (fun native circuit : Canonical => Affine.line native (circuit - native) mix.parameter)
    nativeRead (congrArg (fun time => Affine.line edge.2 delta time * inverse) circuit)

/-- Retag a supplied whole comparison column at the adjacent native row and joined circuit clock. -/
def clockedAdjacentColumn (value : Perimeter entry budget scales required physical first initial)
    (index : Fin saved.keys.length) (edge : Canonical × Canonical) (inverse delta : Canonical)
    (nativeClock nextNativeClock circuitClock nextCircuitClock : Subdivision.ParameterEdge)
    (nativeEndpoints : nativeClock.right = Subdivision.Endpoint.last ∧
      nextNativeClock.left = Subdivision.Endpoint.first)
    (circuitJoin : circuitClock.right = nextCircuitClock.left) {comparisonDepth : Nat}
    (column : Column budget comparisonDepth (fun mix =>
      (value.rows.get index).comparisonParameterWithClocks edge.2 inverse delta nativeClock circuitClock
        Subdivision.Endpoint.last mix)) :
    let next := Fin.Cyclic.Successor.cyclicSuccessor saved.keys_positive index
    Column budget comparisonDepth (fun mix =>
      (value.rows.get next).comparisonParameterWithClocks edge.2 inverse delta nextNativeClock nextCircuitClock
        Subdivision.Endpoint.first mix) :=
  Column.atParameters column _ (fun mix =>
    value.clocked_adjacent_parameter index edge inverse delta nativeClock nextNativeClock circuitClock
      nextCircuitClock nativeEndpoints circuitJoin mix)

/-- Each retagged clocked-column read is the same complete supplied fibre. -/
theorem clockedAdjacentColumn_data (value : Perimeter entry budget scales required physical first initial)
    (index : Fin saved.keys.length) (edge : Canonical × Canonical) (inverse delta : Canonical)
    (nativeClock nextNativeClock circuitClock nextCircuitClock : Subdivision.ParameterEdge)
    (nativeEndpoints : nativeClock.right = Subdivision.Endpoint.last ∧
      nextNativeClock.left = Subdivision.Endpoint.first)
    (circuitJoin : circuitClock.right = nextCircuitClock.left) {comparisonDepth : Nat}
    (column : Column budget comparisonDepth (fun mix =>
      (value.rows.get index).comparisonParameterWithClocks edge.2 inverse delta nativeClock circuitClock
        Subdivision.Endpoint.last mix)) (word : ClockWord comparisonDepth) (mix : Fin word.val.length) :
    HEq (value.clockedAdjacentColumn index edge inverse delta nativeClock nextNativeClock circuitClock
      nextCircuitClock nativeEndpoints circuitJoin column word mix) (column word mix) :=
  Column.atParameters_data column _ (fun clock =>
    value.clocked_adjacent_parameter index edge inverse delta nativeClock nextNativeClock circuitClock
      nextCircuitClock nativeEndpoints circuitJoin clock) word mix

/-- Retag the supplied clocked-column moves while preserving both original matching actions. -/
def clockedAdjacentColumnMoves (value : Perimeter entry budget scales required physical first initial)
    (index : Fin saved.keys.length) (edge : Canonical × Canonical) (inverse delta : Canonical)
    (nativeClock nextNativeClock circuitClock nextCircuitClock : Subdivision.ParameterEdge)
    (nativeEndpoints : nativeClock.right = Subdivision.Endpoint.last ∧
      nextNativeClock.left = Subdivision.Endpoint.first)
    (circuitJoin : circuitClock.right = nextCircuitClock.left) {comparisonDepth : Nat}
    (column : Column budget comparisonDepth (fun mix =>
      (value.rows.get index).comparisonParameterWithClocks edge.2 inverse delta nativeClock circuitClock
        Subdivision.Endpoint.last mix)) (word : ClockWord comparisonDepth)
    (parts : FibreGrid.ClockEdges comparisonDepth) (moves : FibreGrid.ColumnMoves word parts _ column) :
    {retagged : FibreGrid.ColumnMoves word parts _
      (value.clockedAdjacentColumn index edge inverse delta nativeClock nextNativeClock circuitClock
        nextCircuitClock nativeEndpoints circuitJoin column) //
      ∀ index, (retagged.get index).1.matching = (moves.get index).1.matching ∧
        (retagged.get index).2.matching = (moves.get index).2.matching} :=
  FibreGrid.ColumnMoves.atParameters word parts _ _ column (fun mix =>
    value.clocked_adjacent_parameter index edge inverse delta nativeClock nextNativeClock circuitClock
      nextCircuitClock nativeEndpoints circuitJoin mix) moves

/-- Consecutive reflected rows retain the same complete original endpoint fibre data.

Both row traces read the same saved successor column at its final mixing
clock. The current row's target view changes only the scalar index, and
the original grid-word equalities retain the same bounded column value.
-/
theorem target_adjacent_data (value : Perimeter entry budget scales required physical first initial)
    (index : Fin saved.keys.length) :
    let next := Fin.Cyclic.Successor.cyclicSuccessor saved.keys_positive index
    (value.rows.get index).targetLastFibre.data = (value.rows.get next).targetFirstFibre.data := by
  let next := Fin.Cyclic.Successor.cyclicSuccessor saved.keys_positive index
  let current := (value.moves.get index).val
  let following := (value.moves.get next).val
  let column := value.columns.get next
  have currentWord : current.original.word = value.word :=
    (congrArg (fun original => original.word) current.original_eq).trans (value.grids.get index).property
  have nextWord : following.original.word = value.word :=
    (congrArg (fun original => original.word) following.original_eq).trans (value.grids.get next).property
  have columnData {parameterAt : Subdivision.Endpoint → Canonical} (column : Column budget value.depth parameterAt)
      {a b : ClockWord value.depth} (same : a = b) : (column a a.last).data = (column b b.last).data := by
    cases same
    rfl
  have shared : (entry.targetColumn index column value.word value.word.last).data =
      (column value.word value.word.last).data := by
    have pointRead := entry.cyclic index (value.word.get value.word.last).parameter
    have whole := entry.targetColumn_data index column value.word value.word.last
    exact pointData_of_heq pointRead _ _ whole
  exact (value.rows.get index).targetLastFibre_data.trans
    ((columnData (entry.targetColumn index column) currentWord).trans
      (shared.trans ((columnData column nextWord).symm.trans (value.rows.get next).targetFirstFibre_data.symm)))

/-- Consecutive reflected rows and reversed suffix edges have the same comparison boundary.

Both native and suffix positions advance through their original ordered
occurrences. The shared clock reads the same scalar interpolation at
the retained common endpoints.
-/
theorem suffix_adjacent_parameter (value : Perimeter entry budget scales required physical first initial)
    (index : Fin saved.keys.length)
    {referenceDegree : Nat.Positive.RootDegree} {referenceTwo : 2 ≤ referenceDegree.value}
    (actual : Loop.Prepared referenceDegree referenceTwo) {parameter : Canonical}
    (outputs : SourceOutputs actual parameter) (suffix : SourceOutputs.ToEnd outputs)
    (position following : Fin (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex outputs.occurrence)).value
      suffix.chain.liftParameterVertices).length) (followingRead : following.val = position.val + 1)
    (mix : Subdivision.Endpoint) :
    let edges := Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex outputs.occurrence)).value
      suffix.chain.liftParameterVertices
    let current := edges.get position.rev
    let nextEdge := edges.get following.rev
    let next := Fin.Cyclic.Successor.cyclicSuccessor saved.keys_positive index
    (value.rows.get index).comparisonParameter current.2 current.1 ⟨1, by constructor <;> decide⟩ mix =
      (value.rows.get next).comparisonParameter nextEdge.2 nextEdge.1 ⟨0, by constructor <;> decide⟩ mix := by
  let edges := Polygon.Chain.edges
    (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex outputs.occurrence)).value
    suffix.chain.liftParameterVertices
  let current := edges.get position.rev
  let nextEdge := edges.get following.rev
  let next := Fin.Cyclic.Successor.cyclicSuccessor saved.keys_positive index
  have native := value.target_adjacent_program index
  have circuit := outputs.toEnd_reversed_adjacent suffix position following followingRead
  have firstRead : Affine.line current.2 (current.1 - current.2) 1 * entry.base⁻¹ =
      Affine.line nextEdge.2 (nextEdge.1 - nextEdge.2) 0 * entry.base⁻¹ :=
    (congrArg (· * entry.base⁻¹) (Affine.Segment.line_segment_one current.2 current.1)).trans
      ((congrArg (· * entry.base⁻¹) circuit).trans
        (congrArg (· * entry.base⁻¹) (Affine.Segment.line_segment_zero nextEdge.2 nextEdge.1)).symm)
  exact congrArg₂ (fun native circuit : Canonical => Affine.line native (circuit - native) mix.parameter)
    native firstRead

/-- Retag the same complete comparison column at the next native and suffix occurrence.

The original column remains the only source of every fibre. Its index
changes through the actual adjacent native and circuit endpoint laws.
-/
def suffixAdjacentColumn (value : Perimeter entry budget scales required physical first initial)
    (index : Fin saved.keys.length)
    {referenceDegree : Nat.Positive.RootDegree} {referenceTwo : 2 ≤ referenceDegree.value}
    (actual : Loop.Prepared referenceDegree referenceTwo) {parameter : Canonical}
    (outputs : SourceOutputs actual parameter) (suffix : SourceOutputs.ToEnd outputs)
    (position following : Fin (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex outputs.occurrence)).value
      suffix.chain.liftParameterVertices).length) (followingRead : following.val = position.val + 1)
    {comparisonDepth : Nat}
    (column : let current := (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex outputs.occurrence)).value
      suffix.chain.liftParameterVertices).get position.rev
      Column budget comparisonDepth (fun mix => (value.rows.get index).comparisonParameter current.2 current.1
        ⟨1, by constructor <;> decide⟩ mix)) :
    let edges := Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex outputs.occurrence)).value
      suffix.chain.liftParameterVertices
    let nextEdge := edges.get following.rev
    let next := Fin.Cyclic.Successor.cyclicSuccessor saved.keys_positive index
    Column budget comparisonDepth (fun mix => (value.rows.get next).comparisonParameter nextEdge.2 nextEdge.1
      ⟨0, by constructor <;> decide⟩ mix) :=
  Column.atParameters column _ (fun mix =>
    value.suffix_adjacent_parameter index actual outputs suffix position following followingRead mix)

/-- Every retagged comparison-column read retains the same complete supplied fibre. -/
theorem suffixAdjacentColumn_data (value : Perimeter entry budget scales required physical first initial)
    (index : Fin saved.keys.length)
    {referenceDegree : Nat.Positive.RootDegree} {referenceTwo : 2 ≤ referenceDegree.value}
    (actual : Loop.Prepared referenceDegree referenceTwo) {parameter : Canonical}
    (outputs : SourceOutputs actual parameter) (suffix : SourceOutputs.ToEnd outputs)
    (position following : Fin (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex outputs.occurrence)).value
      suffix.chain.liftParameterVertices).length) (followingRead : following.val = position.val + 1)
    {comparisonDepth : Nat}
    (column : let current := (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex outputs.occurrence)).value
      suffix.chain.liftParameterVertices).get position.rev
      Column budget comparisonDepth (fun mix => (value.rows.get index).comparisonParameter current.2 current.1
        ⟨1, by constructor <;> decide⟩ mix))
    (word : ClockWord comparisonDepth) (mix : Fin word.val.length) :
    HEq (value.suffixAdjacentColumn index actual outputs suffix position following followingRead column word mix)
      (column word mix) :=
  Column.atParameters_data column _
    (fun clock => value.suffix_adjacent_parameter index actual outputs suffix position following followingRead clock)
    word mix

/-- Retain both directed moves while retagging the same adjacent comparison column.

Every move keeps its original source and target fibres. The result reads
the same two matching actions at every retained clock edge.
-/
def suffixAdjacentColumnMoves (value : Perimeter entry budget scales required physical first initial)
    (index : Fin saved.keys.length)
    {referenceDegree : Nat.Positive.RootDegree} {referenceTwo : 2 ≤ referenceDegree.value}
    (actual : Loop.Prepared referenceDegree referenceTwo) {parameter : Canonical}
    (outputs : SourceOutputs actual parameter) (suffix : SourceOutputs.ToEnd outputs)
    (position following : Fin (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex outputs.occurrence)).value
      suffix.chain.liftParameterVertices).length) (followingRead : following.val = position.val + 1)
    {comparisonDepth : Nat}
    (column : let current := (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex outputs.occurrence)).value
      suffix.chain.liftParameterVertices).get position.rev
      Column budget comparisonDepth (fun mix => (value.rows.get index).comparisonParameter current.2 current.1
        ⟨1, by constructor <;> decide⟩ mix))
    (word : ClockWord comparisonDepth) (parts : FibreGrid.ClockEdges comparisonDepth)
    (moves : FibreGrid.ColumnMoves word parts _ column) :
    {retagged : FibreGrid.ColumnMoves word parts _
      (value.suffixAdjacentColumn index actual outputs suffix position following followingRead column) //
      ∀ edge, (retagged.get edge).1.matching = (moves.get edge).1.matching ∧
        (retagged.get edge).2.matching = (moves.get edge).2.matching} :=
  FibreGrid.ColumnMoves.atParameters word parts _ _ column
    (fun clock => value.suffix_adjacent_parameter index actual outputs suffix position following followingRead clock)
    moves

end Perimeter

end ReciprocalReflection
end Sewing.Vertices.Meshes.Incidence.BoundaryPreparation.FrameSources.SourceOccurrences
end PuncturedFaces.CellMeshes.Refinement.Exteriors
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
