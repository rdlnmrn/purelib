module

public import Purelib.Curves.Superelliptic.Infinity.BottomRight.Selection
import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter
import Purelib.Curves.Superelliptic.Infinity.Radial
import Purelib.Curves.Superelliptic.Basic
import Purelib.Curves.Superelliptic.Charts.Infinity.Components
import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Frame
import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Parameters.Homotopy
public import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Parameters.Homotopy.Circuit
import Purelib.Curves.Superelliptic.Branches.MeshBoundary.FibreGrid.Moves.Trace
import Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Loop.Intervals
import Purelib.RootIsolation.Power.Frame.Preparation.Budget
import Purelib.Geometry.Gaussian.UnitCircle.Quarter
import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Rational.Polygon.Chain.Edges
import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision.Interpolation
import Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision.EndpointWord
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Nat.Positive
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Field
import Purelib.Data.Rat.Fraction
import Purelib.Data.Vector.Dependent
import Purelib.LinearAlgebra.Gaussian.Energy

/-!
# The original fibres of the first bottom-right comparison column

The retained row, reversed suffix edge and clock word identify both
endpoint fibres and their actual column.
-/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open Purelib.Geometry.Rational
open Purelib.Geometry.Gaussian.UnitCircle
open Purelib.Approximation.Rational.Geometric
open Purelib.RootIsolation.Progressive.Power.Unit.Circuit
open Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Loop
open Purelib.RootIsolation.Power.Frame.Preparation renaming Budget -> ParameterBudget
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes.Incidence
open BoundaryPreparation.FrameSources
open SourceOccurrences (ReciprocalReflection)
open SourceOccurrences.ReciprocalChordSampling (HomotopyPayment)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart} {initial requested : Nat}

namespace SourcePayments.Radial

namespace BottomRightFirstClockedColumn

/-- The two original endpoint fibres and the column on their retained clocks.

The saved row is read at the supplied key. The original edge, inverse,
clock word and endpoint fibres are the same ones used by column preparation.
-/
@[expose] public def FibresAndColumn {payments : SourcePayments saved initial requested}
    (radial : Radial payments) (key : Fin saved.sources.keys.length)
    (edge : Canonical × Canonical) (inverse delta : Canonical) (depth : Nat)
    (word : HomotopyPayment.ClockWord depth) : Type _ :=
  let rows := radial.perimeter.rows.get key
  let zero : Fin saved.sources.keys.length := ⟨0, saved.sources.keys_positive⟩
  let time := Subdivision.Endpoint.first
  let nativeClock : Subdivision.ParameterEdge := ⟨Subdivision.Endpoint.first, Subdivision.Endpoint.last⟩
  let circuitClock : Subdivision.ParameterEdge := ⟨Subdivision.Endpoint.first, Subdivision.Endpoint.first⟩
  (initial : {value : HomotopyPayment.PointFibre radial.budget
    (rows.2.val.program (nativeClock.interpolate time.parameter time.inside).parameter) //
      HEq value rows.targetFirstFibre}) ×
  (terminal : {value : HomotopyPayment.PointFibre radial.budget
    (Affine.line edge.2 delta (circuitClock.interpolate time.parameter time.inside).parameter * inverse) //
      HEq value (radial.first.get zero)}) ×
  {column : HomotopyPayment.Column radial.budget depth
    (fun mix => rows.comparisonParameterWithClocks edge.2 inverse delta
      nativeClock circuitClock time mix) //
      HEq (column word word.first) initial.val ∧ HEq (column word word.last) terminal.val}

set_option genInjectivity false in
/-- The original column type at its selected width and bottom-right row.

The selected width certificate fixes the original signed source index.
The edge word, stage bounds and endpoint fibres use that same row and
supplied suffix cache throughout the column.
-/
public structure AtSource {payments : SourcePayments saved initial requested}
    (radial : Radial payments)
    (lower : Prepared.SourceOutputs prepared.components.loop (Quarter.unitCircuitMultiplier .fourth))
    (cache : Prepared.SourceOutputs.ToEnd lower) (comparisonStart : Nat)
    (width : {value : Nat // value = 2 ^ saved.meshes.refined.depth}) (row : saved.sources.BottomRightRow) where
  /-- The original lifted parameter-vertex edges of the suffix chain. -/
  edgeWord : {value : List (Canonical × Canonical) // value = Polygon.Chain.edges
    (prepared.components.loop.frames.chain.val.sourceVertices.get
      (prepared.components.loop.frames.chainIndex lower.occurrence)).value cache.chain.liftParameterVertices}
  /-- The index of the first reversed edge in the retained edge word. -/
  edgeIndex : {value : Fin edgeWord.val.length // value.val = 0}
  /-- The selected reversed suffix edge from the retained edge word. -/
  edge : {value : Canonical × Canonical // value = edgeWord.val.get edgeIndex.val.rev}
  /-- The cached reciprocal base point read from the first radial fibre. -/
  inverse : {value : Canonical // value = (radial.first.get ⟨0, saved.sources.keys_positive⟩).point}
  /-- The affine direction vector of the retained reversed suffix edge. -/
  delta : {value : Canonical // value = edge.val.1 - edge.val.2}
  /-- The independent comparison-clock search selection on the retained row. -/
  clocks : Search.Selection (radial.reflection.comparisonClockCoefficient
    (ReciprocalReflection.sourceAt (Fin.cast saved.sources.positions_length (row.source width.val width.property)))
    (radial.scales.get (Fin.cast saved.sources.positions_length (row.source width.val width.property))).val
    edge.val.2 edge.val.1) comparisonStart radial.budget.bound
  /-- The common clock depth dominating both the perimeter depth and comparison stage. -/
  depth : {value : Nat // radial.perimeter.depth ≤ value ∧ clocks.stage ≤ value}
  /-- The dyadic clock word at the retained common depth. -/
  word : HomotopyPayment.ClockWord depth.val
  /-- The retained endpoint fibres and comparison column on that clock word. -/
  fibres : BottomRightFirstClockedColumn.FibresAndColumn radial
    (Fin.cast saved.sources.positions_length (row.source width.val width.property))
    edge.val inverse.val delta.val depth.val word

end BottomRightFirstClockedColumn

end SourcePayments.Radial

end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
