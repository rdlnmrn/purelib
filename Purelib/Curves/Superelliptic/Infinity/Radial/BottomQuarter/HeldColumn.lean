module

public import Purelib.Curves.Superelliptic.Infinity.Radial
public import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Parameters.Homotopy.Circuit
public import Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Loop.Intervals
import Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision.Interpolation

/-! # A reflected bottom comparison column with the original reference clock held at one -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.SourcePayments.Radial

open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Gaussian.UnitCircle
open Purelib.Geometry.Rational
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.RootIsolation.Progressive.Power.Unit.Circuit
open Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Loop
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes.Incidence
open BoundaryPreparation.FrameSources
open SourceOccurrences (ReciprocalReflection)
open SourceOccurrences.ReciprocalChordSampling (HomotopyPayment)
open SourceOccurrences.ReciprocalChordSampling.HomotopyPayment (PointFibre Column ClockWord)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart} {initial requested : Nat}
  {payments : SourcePayments saved initial requested}

/-- Retagging an indexed fibre along a scalar equality retains the whole original fibre. -/
private theorem pointFibre_cast_heq {lower upper : Purelib.Data.Rat.Fraction.Rational}
    {degree : Purelib.Data.Nat.Positive.RootDegree}
    {budget : Purelib.RootIsolation.Power.Frame.Preparation.Budget lower upper degree}
    {first last : Canonical} (read : first = last) (fibre : PointFibre budget last) :
    HEq (Eq.mpr (congrArg (PointFibre budget) read) fibre) fibre := by
  cases read
  rfl

/-- The actual row programme with the original reference chord held at its first clock. -/
@[expose] public def heldSuffixParameter (radial : Radial payments) (native : Fin saved.sources.keys.length)
    (edge : Canonical × Canonical) (inverse delta : Canonical) :
    Subdivision.Endpoint → Subdivision.Endpoint → Canonical :=
  (radial.perimeter.rows.get native).comparisonParameterWithClocks edge.2 inverse delta
    ⟨Subdivision.Endpoint.first, Subdivision.Endpoint.last⟩
    ⟨Subdivision.Endpoint.first, Subdivision.Endpoint.first⟩

/-- The held comparison column with both exact original endpoint fibres. -/
@[expose] public def HeldSuffixFinishColumn (radial : Radial payments) (native : Fin saved.sources.keys.length)
    (edge : Canonical × Canonical) (inverse delta : Canonical) {depth : Nat} (word : ClockWord depth) : Type _ :=
  let anchor := radial.perimeter.rows.get ⟨0, saved.sources.keys_positive⟩
  {column : Column radial.budget depth
      (radial.heldSuffixParameter native edge inverse delta Subdivision.Endpoint.last) //
    HEq (column word word.first) (radial.perimeter.rows.get native).targetLastFibre ∧
      HEq (column word word.last) anchor.targetFirstFibre}

/-- Prepare the held finishing column using a supplied original reference edge, inverse and direction.

The same retained reversed edge fixes the reference clock at one. The
original native finishing fibre and the reflected anchor fibre remain the
column's complete endpoint values.
-/
public def prepareHeldSuffixFinishColumnUsing (radial : Radial payments) (native : Fin saved.sources.keys.length)
    (below : native.val < (2 ^ saved.meshes.refined.depth) * saved.framed.bank.grid.xIntervals.length)
    (lower : Prepared.SourceOutputs prepared.components.loop (Quarter.unitCircuitMultiplier .fourth))
    (suffix : Prepared.SourceOutputs.ToEnd lower)
    (index : Fin (Polygon.Chain.edges
      (prepared.components.loop.frames.chain.val.sourceVertices.get
        (prepared.components.loop.frames.chainIndex lower.occurrence)).value
      suffix.chain.liftParameterVertices).length)
    (firstIndex : index.val = 0)
    (edge : Canonical × Canonical) (edgeRead : edge = (Polygon.Chain.edges
      (prepared.components.loop.frames.chain.val.sourceVertices.get
        (prepared.components.loop.frames.chainIndex lower.occurrence)).value
      suffix.chain.liftParameterVertices).get index.rev)
    (inverse : Canonical) (inverseRead : inverse = radial.reflection.base⁻¹)
    (delta : Canonical) (deltaRead : delta = edge.1 - edge.2) {depth : Nat} (word : ClockWord depth) :
    radial.HeldSuffixFinishColumn native edge inverse delta word := by
  let actual := prepared.components.loop
  let source := ReciprocalReflection.sourceAt native
  let width := 2 ^ saved.meshes.refined.depth
  let coordinate := saved.sources.coordinate width rfl source
  let row := radial.perimeter.rows.get native
  let zero : Fin saved.sources.keys.length := ⟨0, saved.sources.keys_positive⟩
  let anchor := radial.perimeter.rows.get zero
  let nativeClock : Subdivision.ParameterEdge := ⟨Subdivision.Endpoint.first, Subdivision.Endpoint.last⟩
  let circuitClock : Subdivision.ParameterEdge := ⟨Subdivision.Endpoint.first, Subdivision.Endpoint.first⟩
  let time := Subdivision.Endpoint.last
  have firstSource : ReciprocalReflection.sourceAt zero = saved.occurrences.firstSource := Fin.ext rfl
  have nativeTime : (nativeClock.interpolate time.parameter time.inside).parameter = 1 :=
    (nativeClock.interpolate_parameter time.parameter time.inside).trans (by decide)
  have circuitTime : (circuitClock.interpolate time.parameter time.inside).parameter = 0 :=
    (circuitClock.interpolate_parameter time.parameter time.inside).trans (by decide)
  have edgeFirst : edge.2 = 1 := (congrArg Prod.snd edgeRead).trans
    (lower.toEnd_reversed_first_parameter suffix index firstIndex)
  have circuitPoint :
      Affine.line edge.2 delta (circuitClock.interpolate time.parameter time.inside).parameter * inverse =
        radial.reflection.base⁻¹ :=
    (congrArg (fun clock => Affine.line edge.2 delta clock * inverse) circuitTime).trans
      ((congrArg (· * inverse) ((Affine.line_zero _ _).trans edgeFirst)).trans
        ((Purelib.Data.Gaussian.Basic.one_mul inverse).trans inverseRead))
  have anchorPoint : anchor.2.val.program 0 = radial.reflection.base⁻¹ :=
    ((anchor.2.val.program_eq 0).trans (radial.reflection.target (ReciprocalReflection.sourceAt zero) 0).symm).trans
      ((congrArg (fun source => radial.reflection.point source 0 1) firstSource).trans
        (radial.reflection.base_fixed 1))
  let firstRead := congrArg row.2.val.program nativeTime
  let lastRead := circuitPoint.trans anchorPoint.symm
  let initial := Eq.mpr (congrArg (PointFibre radial.budget) firstRead) row.targetLastFibre
  let terminal := Eq.mpr (congrArg (PointFibre radial.budget) lastRead) anchor.targetFirstFibre
  let column := row.prepareClockedBottomComparisonColumn width rfl coordinate.1 coordinate.2
    (saved.sources.sourceIndex_coordinate width rfl source).symm
    (saved.sources.coordinate_bottom_of_lt width rfl source below) actual lower suffix index edge edgeRead
    inverse inverseRead delta deltaRead nativeClock circuitClock word time initial terminal
  exact ⟨column.val, column.property.1.trans (pointFibre_cast_heq firstRead row.targetLastFibre),
    column.property.2.trans (pointFibre_cast_heq lastRead anchor.targetFirstFibre)⟩

/-- Prepare a real bottom row's finishing comparison column with the original suffix clock held at one.

The original reversed suffix and first retained seed supply the edge and
inverse. The finishing reflected row and the first reflected row supply
the two complete endpoint fibres.
-/
public def prepareHeldSuffixFinishColumn (radial : Radial payments) (native : Fin saved.sources.keys.length)
    (below : native.val < (2 ^ saved.meshes.refined.depth) * saved.framed.bank.grid.xIntervals.length)
    (lower : Prepared.SourceOutputs prepared.components.loop (Quarter.unitCircuitMultiplier .fourth))
    (suffix : Prepared.SourceOutputs.ToEnd lower)
    (index : Fin (Polygon.Chain.edges
      (prepared.components.loop.frames.chain.val.sourceVertices.get
        (prepared.components.loop.frames.chainIndex lower.occurrence)).value
      suffix.chain.liftParameterVertices).length)
    (firstIndex : index.val = 0) {depth : Nat} (word : ClockWord depth) :
    let actual := prepared.components.loop
    let edge := (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex lower.occurrence)).value
      suffix.chain.liftParameterVertices).get index.rev
    let inverse := (radial.first.get ⟨0, saved.sources.keys_positive⟩).point
    radial.HeldSuffixFinishColumn native edge inverse (edge.1 - edge.2) word := by
  let actual := prepared.components.loop
  let edge := (Polygon.Chain.edges
    (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex lower.occurrence)).value
    suffix.chain.liftParameterVertices).get index.rev
  let zero : Fin saved.sources.keys.length := ⟨0, saved.sources.keys_positive⟩
  let inverse := (radial.first.get zero).point
  have firstSource : ReciprocalReflection.sourceAt zero = saved.occurrences.firstSource := Fin.ext rfl
  have inverseRead : inverse = radial.reflection.base⁻¹ :=
    (radial.first.get zero).point_eq.trans
      ((congrArg (fun source => ((saved.occurrences.get source).point 0)⁻¹) firstSource).trans
        (congrArg (fun value : Canonical => value⁻¹) radial.reflection.base_eq).symm)
  exact radial.prepareHeldSuffixFinishColumnUsing native below lower suffix index firstIndex edge rfl
    inverse inverseRead (edge.1 - edge.2) rfl word

end BoundaryGrid.SourcePayments.Radial
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
