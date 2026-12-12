module

public import Purelib.Curves.Superelliptic.Infinity.Orbit
public import Purelib.Curves.Superelliptic.Basic
public import Purelib.Curves.Superelliptic.Infinity.Coordinates
public import Purelib.Curves.Superelliptic.Infinity.Reciprocal.Preparation
public import Purelib.Curves.Superelliptic.Infinity.Boundary.Grid
public import Purelib.Curves.Superelliptic.Infinity.Boundary.ChartDomains
public import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter.Preparation
public import Purelib.Curves.Superelliptic.Branches.Attachment.Frame
public import Purelib.Curves.Superelliptic.Branches.Closure
public import Purelib.Curves.Superelliptic.Branches.Caps
public import Purelib.Curves.Superelliptic.Branches.Collars.Refinement
public import Purelib.Curves.Superelliptic.Differentials.Polynomial
public import Purelib.LinearAlgebra.Gaussian.Energy
public import Purelib.Curves.Hyperelliptic.Periods.PeriodCurves
public import Purelib.Curves.Superelliptic.Infinity.Parameters.Radius
public import Purelib.Curves.Superelliptic.Infinity.OrbitAnchor.Collars
public import Purelib.Curves.Superelliptic.Infinity.CapFrame
public import Purelib.Data.Rat.Fraction.Order.Basic
public import Purelib.Data.Vector.Basic

/-! # The retained three-sheet cubic fixture

The rim, exterior and surface regressions use these same prepared chart,
ordinary mesh, branch cap and compact-closure owners.
-/

namespace TestPurelib.Curves.Superelliptic.Infinity.ClosedCubic

open Purelib.Curves.Superelliptic
open Purelib.Curves.Superelliptic.Charts.Infinity
open RootProducts.ComponentCoordinates
open Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
open LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter
open Purelib.Curves.Superelliptic.Branches.Neighborhoods (BranchGrid)
open LiftedMeshes.VertexPreparation (prepareRefinedVertices)
open LiftedMeshes.VertexPreparation.Collars (prepareCaps)
open LiftedMeshes.VertexPreparation.Collars.Caps (prepareFrameAttachment)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector.Basic (vectorOfFn)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Curves.Hyperelliptic.Periods

/-- The original squarefree cubic polynomial on three sheets.

The polynomial, nonzeroness and squarefree witness are the existing cubic
period fixture's respective fields. The general positive degree shape
allows the original three-sheet return to have multiple components.
-/
@[expose] public def cubicInput : Curve 3 where
  polynomial := PeriodCurves.cubicCurve.polynomial
  nonzero := PeriodCurves.cubicCurve.nonzero
  squarefree := PeriodCurves.cubicCurve.squarefree
  degreeShape := ⟨PeriodCurves.cubicCurve.degreePositive, by decide⟩

/-- The original period fixture's displayed polynomial degree. -/
public theorem cubicDegree : cubicInput.polynomial.natDegree = 3 := PeriodCurves.cubic_degree

/-- The retained branch chart preparation needs the actual higher-degree branch. -/
public theorem higher : 1 < cubicInput.polynomial.natDegree :=
  Eq.mpr (congrArg (fun degree : Nat => 1 < degree) cubicDegree) (by decide)

/-- Prepare the original saved cubic infinity roots once. -/
@[expose] public def products := RootProducts.ofCurve cubicInput

/-- The component charts consume that same cubic root bank. -/
@[expose] public def charts := RootProducts.ComponentCoordinates.ofProducts products

/-- The complete fixed coefficient vector of the existing cubic fixture. -/
@[expose] public def coefficients : GaussianVector cubicInput.differentialDimension := vectorOfFn (fun _ => 1)

/-- The retained ordered row family on the original fixture's coefficients. -/
@[expose] public def rows := cubicInput.prepareRowPolynomials coefficients

/-- The original cubic charts retain their reciprocal preparation. -/
@[expose] public def reciprocal : ReciprocalPreparation charts rows 3 := prepareReciprocals charts rows 3

/-- The original branch neighborhoods of the fixed cubic. -/
@[expose] public def neighborhoods := cubicInput.branchNeighborhoods

/-- The original general-curve production radius selected by the retained cubic charts. -/
@[expose] public def radius := prepareParameterRadius cubicInput products charts rows 3 reciprocal 7

/-- The original branch grid is selected at that same paid radius. -/
@[expose] public def source := BranchGrid.ofRadius cubicInput neighborhoods higher radius.payment.radius.val
  radius.payment.radius.property.2.1

/-- The actual selected branch grid retains the original paid radius. -/
public theorem sourceRadius : source.radius = radius.payment.radius.val :=
  BranchGrid.ofRadius_radius cubicInput neighborhoods higher radius.payment.radius.val
    radius.payment.radius.property.2.1

/-- Prepare the original branch chart domains on the actual paid grid. -/
@[expose] public def domains := Framed.ofBranchCharts source

/-- Retain the actual paid ordinary frame, original fibre cache and both physical endpoint tables. -/
@[expose] public def frame := BoundaryGrid.prepareChartFrameFibres radius source domains sourceRadius 11

/-- Recover the same ordinary mesh and vertex realization for the original chart domains. -/
@[expose] public def ordinary := BoundaryGrid.chartRealization frame.1.val domains frame.1.property

/-- Prepare the original branch collars and their common retained refinement. -/
@[expose] public def refined := prepareRefinedVertices domains ordinary.1 ordinary.2 3 (1 : Rational) (by decide)

/-- Pay the original coarse source occurrences at the actual fine collar depth. -/
@[expose] public def payments := BoundaryGrid.prepareSourcePayments cubicInput products charts rows reciprocal
  frame.1.val (Nat.max 7 refined.2.1.1) 11 frame.2.1 frame.2.2

/-- The original caps use the actual refined vertices and retained collar values. -/
@[expose] public def caps := prepareCaps ordinary.1 refined.1 refined.2.1 refined.2.2 (by decide)

/-- Attach the branch caps on the same fine ordinary realization. -/
@[expose] public def capped := prepareFrameAttachment refined.2.2 caps

/-- Read the original fine return and signed words from the actual capped frame. -/
@[expose] public def perimeter := capped.preparePerimeter

/-- Attach one original disk fan per retained component of the exact cubic boundary. -/
@[expose] public def closed : perimeter.Closure := perimeter.prepareClosure

/-- The two owner types used by the chart realization's exact dependent identity. -/
public abbrev FrameOwner := (source : BoundaryGrid.Source neighborhoods higher) × BoundaryGrid.Framing source

/-- The original framed mesh and its retained realized vertex data. -/
public abbrev Ordinary := (owner : FrameOwner) ×
  (meshes : BoundaryGrid.Meshes owner.2) × BoundaryGrid.Realized meshes

/-- Retain the exact framed ordinary mesh when comparing chart realizations. -/
@[expose] public def meshOwner (ordinary : Ordinary) : (owner : FrameOwner) × BoundaryGrid.Meshes owner.2 :=
  ⟨ordinary.1, ordinary.2.1⟩

/-- The paid frame and the chart domain carry the same original framed ordinary mesh. -/
public theorem sameOwner :
    (⟨⟨frame.1.val.source, frame.1.val.framed⟩, frame.1.val.meshes⟩ :
      (owner : FrameOwner) × BoundaryGrid.Meshes owner.2) = ⟨⟨source, domains.val⟩, ordinary.1⟩ :=
  congrArg meshOwner (BoundaryGrid.chartRealization_owner_eq frame.1.val domains frame.1.property)

/-- Read the existing geometric component matching on the actual retained cubic boundary. -/
@[expose] public def attachedMatch :=
  BoundaryGrid.SourcePayments.attachedComponentBijection payments sameOwner perimeter

end TestPurelib.Curves.Superelliptic.Infinity.ClosedCubic
